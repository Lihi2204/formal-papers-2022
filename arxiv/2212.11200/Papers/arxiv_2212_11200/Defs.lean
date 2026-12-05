module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, "A simplified
   counterexample to the integral representation of the relaxation of double integrals",
   arXiv:2212.11200, https://arxiv.org/abs/2212.11200, DOI: https://doi.org/10.5802/crmath.558.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Function.Lp.Exponent
public import TauCeti.MeasureTheory.Function.Lp.Restriction
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import PaperLib.Topology.Semicontinuity.Envelope
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Triple-well double-integral functional and weak-$L^p$ lower-semicontinuous envelopes

This module sets up the domain `(0, 1)` equipped with its probability Lebesgue measure
`unitLebesgue`, the triple-well integrand `braidesIntegrand` (`0` at `±1`, `1` at `0`, `+∞`
elsewhere), the double-integral functional `doubleIntegral` and specialized energy `braidesEnergy`
on `L¹(0, 1)`, and both the topological and sequential weak-$L^p$ (`1 ≤ p`) lower-semicontinuous
envelopes (`weakLscEnvelopeLp`, `weakLscEnvelope`, `weakSeqLscEnvelopeLp`, `weakSeqLscEnvelope`).

## Main declarations

* Domain and measure: `unitIntervalOpen`, `unitIntervalOpen_def`, `mem_unitIntervalOpen_iff`,
  `measurableSet_unitIntervalOpen`, `unitLebesgue`, `unitLebesgue_def`, `unitLebesgue_apply`,
  `instIsProbabilityMeasureUnitLebesgue`, `ae_unitLebesgue_mem_unitIntervalOpen`,
  `tendsto_integral_of_tendsto_toWeakSpace`.
* Integrand and double integrals: `braidesIntegrand`, `braidesIntegrand_def`,
  `braidesIntegrand_zero`, `braidesIntegrand_one`, `braidesIntegrand_neg_one`,
  `braidesIntegrand_of_ne`, `measurable_braidesIntegrand`, `braidesIntegrand_neg`,
  `doubleIntegral`, `doubleIntegral_def`, `doubleIntegral_nonneg`, `doubleIntegral_mono`,
  `doubleIntegral_eq_coe_lintegral`, `doubleIntegral_congr_fun_ae`, `doubleIntegral_congr_ae`,
  `doubleIntegral_le_of_le_const`, `braidesEnergy`, `braidesEnergy_def`,
  `braidesEnergy_eq_doubleIntegral`, `braidesEnergy_nonneg`.
* Topological and sequential weak-$L^p$ envelopes: `weakLscEnvelopeLp`, `weakLscEnvelopeLp_def`,
  `isGreatest_weakLscEnvelopeLp`, `weakLscEnvelopeLp_le`,
  `le_weakLscEnvelopeLp_of_lowerSemicontinuous`, `weakLscEnvelopeLp_mono`,
  `lowerSemicontinuous_weakSpace_weakLscEnvelopeLp`, `weakLscEnvelope`, `weakLscEnvelope_def`,
  `weakLscEnvelope_eq_weakLscEnvelopeLp_one`, `weakLscEnvelope_eq_iSup_nhds`,
  `isGreatest_weakLscEnvelope`, `weakLscEnvelope_le`,
  `le_weakLscEnvelope_of_lowerSemicontinuous`, `weakLscEnvelope_mono`,
  `lowerSemicontinuous_weakSpace_weakLscEnvelope`, `weakLscEnvelope_le_weakLscEnvelopeLp_comp`,
  `weakSeqLscEnvelopeLp`, `weakSeqLscEnvelope`, `weakSeqLscEnvelopeLp_def`,
  `weakSeqLscEnvelope_def`, `weakSeqLscEnvelopeLp_le_of_tendsto`, `le_weakSeqLscEnvelopeLp`,
  `weakLscEnvelopeLp_le_weakSeqLscEnvelopeLp`, `weakLscEnvelope_le_weakSeqLscEnvelope`,
  `weakSeqLscEnvelope_mono`, `weakSeqLscEnvelopeLp_ge_weakSeqLscEnvelope_of_comp`.

## Source correspondence

* Source paper: `main.tex` (`arXiv:2212.11200`):
  - Lines 58–70, Eq. (1), and `\eqref{f}`: `unitIntervalOpen`, `unitLebesgue`, `braidesIntegrand`,
    `doubleIntegral`, `braidesEnergy`, `weakLscEnvelopeLp`, `weakSeqLscEnvelopeLp`.
  - Line 78: `weakLscEnvelope`, `weakSeqLscEnvelope`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11200

open MeasureTheory Filter Set Topology
open scoped ENNReal

/-! ### Domain and probability measure on `(0, 1)` -/

/-- The open unit interval `(0, 1) ⊆ ℝ`. -/
def unitIntervalOpen : Set ℝ := Set.Ioo (0 : ℝ) 1

/-- Definitional unfolding of `unitIntervalOpen`. -/
theorem unitIntervalOpen_def : unitIntervalOpen = Set.Ioo (0 : ℝ) 1 := by rfl

/-- Membership characterization for `unitIntervalOpen`. -/
@[simp, grind =]
theorem mem_unitIntervalOpen_iff {x : ℝ} : x ∈ unitIntervalOpen ↔ 0 < x ∧ x < 1 := by rfl

/-- `unitIntervalOpen` is Borel measurable. -/
theorem measurableSet_unitIntervalOpen : MeasurableSet unitIntervalOpen := by
  rw [unitIntervalOpen_def]; exact measurableSet_Ioo

/-- Lebesgue measure restricted to the open unit interval `(0, 1)`. -/
def unitLebesgue : Measure ℝ := volume.restrict unitIntervalOpen

/-- Definitional unfolding of `unitLebesgue`. -/
theorem unitLebesgue_def : unitLebesgue = volume.restrict unitIntervalOpen := by rfl

/-- Evaluation of `unitLebesgue` on any set `s ⊆ ℝ`. -/
@[simp, grind =]
theorem unitLebesgue_apply (s : Set ℝ) : unitLebesgue s = volume (s ∩ unitIntervalOpen) := by
  rw [unitLebesgue_def, Measure.restrict_apply' measurableSet_unitIntervalOpen]

/-- `unitLebesgue` is a probability measure on `ℝ` supported on `(0, 1)`. -/
instance instIsProbabilityMeasureUnitLebesgue : IsProbabilityMeasure unitLebesgue := by
  refine ⟨?_⟩
  rw [unitLebesgue_apply, Set.univ_inter, unitIntervalOpen_def, Real.volume_Ioo]
  norm_num

/-- Points are almost surely in `(0, 1)` under `unitLebesgue`. -/
theorem ae_unitLebesgue_mem_unitIntervalOpen : ∀ᵐ x ∂unitLebesgue, x ∈ unitIntervalOpen := by
  rw [unitLebesgue_def]; exact ae_restrict_mem measurableSet_unitIntervalOpen

/-- Weak convergence in `L¹(0, 1)` implies convergence of total integrals. -/
theorem tendsto_integral_of_tendsto_toWeakSpace
    {v : ℕ → Lp ℝ 1 unitLebesgue} {u : Lp ℝ 1 unitLebesgue}
    (hv : Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (v j))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) u))) :
    Tendsto (fun j ↦ ∫ x, v j x ∂unitLebesgue) atTop (𝓝 (∫ x, u x ∂unitLebesgue)) := by
  let φ : StrongDual ℝ (Lp ℝ 1 unitLebesgue) :=
    Set.setIntegralLp (𝕜 := ℝ) Set.univ (measure_lt_top unitLebesgue _)
  simpa only [φ, Set.setIntegralLp_apply, setIntegral_univ] using
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hv φ

/-! ### Integrand and double-integral functionals -/

/-- The triple-well integrand `f(z) = 1` at `0`, `0` at `±1`, and `+∞` otherwise. -/
def braidesIntegrand (z : ℝ) : ℝ≥0∞ :=
  if z = 0 then 1 else if z = 1 ∨ z = -1 then 0 else ⊤

/-- Definitional unfolding of `braidesIntegrand`. -/
theorem braidesIntegrand_def (z : ℝ) :
    braidesIntegrand z = if z = 0 then 1 else if z = 1 ∨ z = -1 then 0 else ⊤ := by rfl

/-- Evaluation of `braidesIntegrand` at `0`. -/
@[simp, grind =]
theorem braidesIntegrand_zero : braidesIntegrand 0 = 1 := by simp [braidesIntegrand_def]

/-- Evaluation of `braidesIntegrand` at `1`. -/
@[simp, grind =]
theorem braidesIntegrand_one : braidesIntegrand 1 = 0 := by norm_num [braidesIntegrand_def]

/-- Evaluation of `braidesIntegrand` at `-1`. -/
@[simp, grind =]
theorem braidesIntegrand_neg_one : braidesIntegrand (-1) = 0 := by norm_num [braidesIntegrand_def]

/-- Outside `{-1, 0, 1}`, `braidesIntegrand` takes the value `⊤`. -/
theorem braidesIntegrand_of_ne {z : ℝ} (h0 : z ≠ 0) (h1 : z ≠ 1) (hn1 : z ≠ -1) :
    braidesIntegrand z = ⊤ := by
  simp [braidesIntegrand_def, h0, h1, hn1]

/-- `braidesIntegrand` is Borel measurable. -/
theorem measurable_braidesIntegrand : Measurable braidesIntegrand := by
  have h0 : MeasurableSet {z : ℝ | z = 0} := measurableSet_singleton (0 : ℝ)
  have h1 : MeasurableSet {z : ℝ | z = (1 : ℝ) ∨ z = (-1 : ℝ)} :=
    (measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton (-1 : ℝ))
  change Measurable (fun z : ℝ ↦ if z = 0 then (1 : ℝ≥0∞) else if z = 1 ∨ z = -1 then 0 else ⊤)
  exact Measurable.ite h0 measurable_const (Measurable.ite h1 measurable_const measurable_const)

/-- `braidesIntegrand` is an even function. -/
theorem braidesIntegrand_neg (z : ℝ) : braidesIntegrand (-z) = braidesIntegrand z := by
  simp only [braidesIntegrand_def, neg_eq_zero]
  by_cases hz : z = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte, neg_eq_iff_eq_neg]
    by_cases h1 : z = 1 <;> by_cases hn1 : z = -1 <;> simp [h1, hn1]

/-- Double-integral functional `u ↦ ∫_{(0,1)×(0,1)} g(u(x) - u(y)) dx dy` valued in `EReal`. -/
def doubleIntegral (g : ℝ → ℝ≥0∞) (u : Lp ℝ 1 unitLebesgue) : EReal :=
  ((∫⁻ p : ℝ × ℝ, g (u p.1 - u p.2) ∂(unitLebesgue.prod unitLebesgue) : ℝ≥0∞) : EReal)

/-- Function-level definitional unfolding of `doubleIntegral`. -/
theorem doubleIntegral_def (g : ℝ → ℝ≥0∞) :
    doubleIntegral g = fun u : Lp ℝ 1 unitLebesgue ↦
      ((∫⁻ p : ℝ × ℝ, g (u p.1 - u p.2) ∂(unitLebesgue.prod unitLebesgue) : ℝ≥0∞) : EReal) := by
  rfl

/-- `doubleIntegral g u` is always nonnegative in `EReal`. -/
theorem doubleIntegral_nonneg (g : ℝ → ℝ≥0∞) (u : Lp ℝ 1 unitLebesgue) :
    0 ≤ doubleIntegral g u :=
  EReal.coe_ennreal_nonneg _

/-- Monotonicity of `doubleIntegral` with respect to the integrand `g`. -/
theorem doubleIntegral_mono {g₁ g₂ : ℝ → ℝ≥0∞} (hg : ∀ z, g₁ z ≤ g₂ z)
    (u : Lp ℝ 1 unitLebesgue) : doubleIntegral g₁ u ≤ doubleIntegral g₂ u := by
  simp only [doubleIntegral_def]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (lintegral_mono fun p ↦ hg _)

/-- Pointwise evaluation of `doubleIntegral` as an `EReal`-coerced Lebesgue integral. -/
theorem doubleIntegral_eq_coe_lintegral (g : ℝ → ℝ≥0∞) (u : Lp ℝ 1 unitLebesgue) :
    doubleIntegral g u =
      ((∫⁻ p : ℝ × ℝ, g (u p.1 - u p.2) ∂(unitLebesgue.prod unitLebesgue) : ℝ≥0∞) : EReal) := by
  rfl

/-- Replacing `⇑u` by an `unitLebesgue`-a.e. equal function `f : ℝ → ℝ` preserves `doubleIntegral`,
for any integrand `g : ℝ → ℝ≥0∞`. -/
theorem doubleIntegral_congr_fun_ae (g : ℝ → ℝ≥0∞) {u : Lp ℝ 1 unitLebesgue} {f : ℝ → ℝ}
    (huf : ⇑u =ᵐ[unitLebesgue] f) :
    doubleIntegral g u =
      ((∫⁻ p : ℝ × ℝ, g (f p.1 - f p.2) ∂(unitLebesgue.prod unitLebesgue) : ℝ≥0∞) : EReal) := by
  rw [doubleIntegral_eq_coe_lintegral]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae huf,
    Measure.quasiMeasurePreserving_snd.ae huf] with p hp1 hp2
  rw [hp1, hp2]

/-- `doubleIntegral g u` depends only on the `unitLebesgue`-a.e. equivalence class of `u`,
for any integrand `g : ℝ → ℝ≥0∞`. -/
theorem doubleIntegral_congr_ae (g : ℝ → ℝ≥0∞) {u v : Lp ℝ 1 unitLebesgue}
    (huv : ⇑u =ᵐ[unitLebesgue] ⇑v) : doubleIntegral g u = doubleIntegral g v :=
  (doubleIntegral_congr_fun_ae g huv).trans (doubleIntegral_eq_coe_lintegral g v).symm

/-- If `g ≤ c` everywhere, then `doubleIntegral g u ≤ c` in `EReal`. -/
theorem doubleIntegral_le_of_le_const {g : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (hc : ∀ z, g z ≤ c)
    (u : Lp ℝ 1 unitLebesgue) : doubleIntegral g u ≤ (c : EReal) := by
  have hconst : doubleIntegral (fun _ ↦ c) u = (c : EReal) := by
    rw [doubleIntegral_eq_coe_lintegral, lintegral_const, measure_univ, mul_one]
  exact (doubleIntegral_mono hc u).trans_eq hconst

/-- The Braides double-integral functional `F(u) = ∫_{(0,1)×(0,1)} f(u(x) - u(y)) dx dy`. -/
def braidesEnergy (u : Lp ℝ 1 unitLebesgue) : EReal :=
  doubleIntegral braidesIntegrand u

/-- Function-level definitional unfolding of `braidesEnergy`. -/
theorem braidesEnergy_def : braidesEnergy = doubleIntegral braidesIntegrand := by rfl

/-- Pointwise evaluation of `braidesEnergy` in terms of `doubleIntegral`. -/
@[simp, grind =]
theorem braidesEnergy_eq_doubleIntegral (u : Lp ℝ 1 unitLebesgue) :
    braidesEnergy u = doubleIntegral braidesIntegrand u := by rfl

/-- `braidesEnergy u` is always nonnegative in `EReal`. -/
theorem braidesEnergy_nonneg (u : Lp ℝ 1 unitLebesgue) : 0 ≤ braidesEnergy u :=
  doubleIntegral_nonneg _ _

/-! ### Topological and sequential weak-$L^p$ semicontinuous envelopes -/

/-- Topological weak-$L^p$ lower-semicontinuous envelope of `F : Lp ℝ p unitLebesgue → EReal`. -/
def weakLscEnvelopeLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Lp ℝ p unitLebesgue → EReal) (u : Lp ℝ p unitLebesgue) : EReal :=
  TauCeti.gammaLiminf (fun (_ : ℕ) (w : WeakSpace ℝ (Lp ℝ p unitLebesgue)) ↦
    F ((toWeakSpace ℝ (Lp ℝ p unitLebesgue)).symm w)) (toWeakSpace ℝ (Lp ℝ p unitLebesgue) u)

/-- Definitional unfolding of `weakLscEnvelopeLp`. -/
theorem weakLscEnvelopeLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Lp ℝ p unitLebesgue → EReal) (u : Lp ℝ p unitLebesgue) :
    weakLscEnvelopeLp p F u =
      TauCeti.gammaLiminf (fun (_ : ℕ) (w : WeakSpace ℝ (Lp ℝ p unitLebesgue)) ↦
        F ((toWeakSpace ℝ (Lp ℝ p unitLebesgue)).symm w))
        (toWeakSpace ℝ (Lp ℝ p unitLebesgue) u) := by
  rfl

/-- `weakLscEnvelopeLp p F` is the greatest weakly lower-semicontinuous minorant of `F` on
`Lᵖ(0, 1)`. -/
theorem isGreatest_weakLscEnvelopeLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Lp ℝ p unitLebesgue → EReal) :
    IsGreatest
      {G : Lp ℝ p unitLebesgue → EReal |
        LowerSemicontinuous (fun w : WeakSpace ℝ (Lp ℝ p unitLebesgue) ↦
          G ((toWeakSpace ℝ (Lp ℝ p unitLebesgue)).symm w)) ∧ G ≤ F}
      (weakLscEnvelopeLp p F) := by
  let e := toWeakSpace ℝ (Lp ℝ p unitLebesgue)
  have hg :=
    isGreatest_gammaLiminf_const (fun w : WeakSpace ℝ (Lp ℝ p unitLebesgue) ↦ F (e.symm w))
  have hcomp :
      (fun w : WeakSpace ℝ (Lp ℝ p unitLebesgue) ↦ weakLscEnvelopeLp p F (e.symm w)) =
        TauCeti.gammaLiminf
          (fun (_ : ℕ) (w : WeakSpace ℝ (Lp ℝ p unitLebesgue)) ↦ F (e.symm w)) := by
    ext w
    rw [weakLscEnvelopeLp_def]
    simp only [e, LinearEquiv.apply_symm_apply]
  refine ⟨⟨hcomp ▸ hg.1.1, fun u ↦ ?_⟩, fun G hG u ↦ ?_⟩
  · simpa only [weakLscEnvelopeLp_def, e, LinearEquiv.symm_apply_apply] using hg.1.2 (e u)
  · have hG' : LowerSemicontinuous (fun w : WeakSpace ℝ (Lp ℝ p unitLebesgue) ↦ G (e.symm w)) ∧
        (fun w : WeakSpace ℝ (Lp ℝ p unitLebesgue) ↦ G (e.symm w)) ≤
          (fun w : WeakSpace ℝ (Lp ℝ p unitLebesgue) ↦ F (e.symm w)) :=
      ⟨hG.1, fun w ↦ hG.2 (e.symm w)⟩
    simpa only [weakLscEnvelopeLp_def, e, LinearEquiv.symm_apply_apply] using hg.2 hG' (e u)

/-- Pointwise upper bound `weakLscEnvelopeLp p F u ≤ F u`. -/
theorem weakLscEnvelopeLp_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Lp ℝ p unitLebesgue → EReal) (u : Lp ℝ p unitLebesgue) :
    weakLscEnvelopeLp p F u ≤ F u :=
  (isGreatest_weakLscEnvelopeLp p F).1.2 u

/-- Every weakly lower-semicontinuous minorant `G ≤ F` on `Lᵖ(0, 1)` lies below
`weakLscEnvelopeLp p F`. -/
theorem le_weakLscEnvelopeLp_of_lowerSemicontinuous {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F G : Lp ℝ p unitLebesgue → EReal}
    (hG : LowerSemicontinuous (fun w : WeakSpace ℝ (Lp ℝ p unitLebesgue) ↦
      G ((toWeakSpace ℝ (Lp ℝ p unitLebesgue)).symm w)))
    (hGF : G ≤ F) : G ≤ weakLscEnvelopeLp p F :=
  (isGreatest_weakLscEnvelopeLp p F).2 ⟨hG, hGF⟩

/-- Monotonicity of `weakLscEnvelopeLp p` with respect to `F`. -/
theorem weakLscEnvelopeLp_mono {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F G : Lp ℝ p unitLebesgue → EReal} (hFG : F ≤ G) :
    weakLscEnvelopeLp p F ≤ weakLscEnvelopeLp p G :=
  le_weakLscEnvelopeLp_of_lowerSemicontinuous (isGreatest_weakLscEnvelopeLp p F).1.1
    ((isGreatest_weakLscEnvelopeLp p F).1.2.trans hFG)

/-- `weakLscEnvelopeLp p F` is lower semicontinuous in the weak topology of `Lᵖ(0, 1)`. -/
theorem lowerSemicontinuous_weakSpace_weakLscEnvelopeLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Lp ℝ p unitLebesgue → EReal) :
    LowerSemicontinuous (fun w : WeakSpace ℝ (Lp ℝ p unitLebesgue) ↦
      weakLscEnvelopeLp p F ((toWeakSpace ℝ (Lp ℝ p unitLebesgue)).symm w)) :=
  (isGreatest_weakLscEnvelopeLp p F).1.1

/-- The topological weak-$L^1$ lower-semicontinuous envelope $\overline{F}$ of `F`. -/
def weakLscEnvelope (F : Lp ℝ 1 unitLebesgue → EReal) (u : Lp ℝ 1 unitLebesgue) : EReal :=
  weakLscEnvelopeLp 1 F u

/-- Definitional unfolding of `weakLscEnvelope` via `TauCeti.gammaLiminf`. -/
theorem weakLscEnvelope_def (F : Lp ℝ 1 unitLebesgue → EReal) (u : Lp ℝ 1 unitLebesgue) :
    weakLscEnvelope F u =
      TauCeti.gammaLiminf (fun (_ : ℕ) (w : WeakSpace ℝ (Lp ℝ 1 unitLebesgue)) ↦
        F ((toWeakSpace ℝ (Lp ℝ 1 unitLebesgue)).symm w))
        (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) u) := by
  rfl

/-- Characterization of `weakLscEnvelope` as `weakLscEnvelopeLp 1`. -/
theorem weakLscEnvelope_eq_weakLscEnvelopeLp_one
    (F : Lp ℝ 1 unitLebesgue → EReal) (u : Lp ℝ 1 unitLebesgue) :
    weakLscEnvelope F u = weakLscEnvelopeLp 1 F u := by rfl

/-- Neighborhood-supremum representation of `weakLscEnvelope F u`. -/
theorem weakLscEnvelope_eq_iSup_nhds (F : Lp ℝ 1 unitLebesgue → EReal)
    (u : Lp ℝ 1 unitLebesgue) :
    weakLscEnvelope F u =
      ⨆ s ∈ 𝓝 (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) u),
        ⨅ w ∈ s, F ((toWeakSpace ℝ (Lp ℝ 1 unitLebesgue)).symm w) := by
  rw [weakLscEnvelope_def, gammaLiminf_const]

/-- `weakLscEnvelope F` is the greatest weakly lower-semicontinuous minorant of `F`. -/
theorem isGreatest_weakLscEnvelope (F : Lp ℝ 1 unitLebesgue → EReal) :
    IsGreatest
      {G : Lp ℝ 1 unitLebesgue → EReal |
        LowerSemicontinuous (fun w : WeakSpace ℝ (Lp ℝ 1 unitLebesgue) ↦
          G ((toWeakSpace ℝ (Lp ℝ 1 unitLebesgue)).symm w)) ∧ G ≤ F}
      (weakLscEnvelope F) :=
  isGreatest_weakLscEnvelopeLp 1 F

/-- Pointwise upper bound `weakLscEnvelope F u ≤ F u`. -/
theorem weakLscEnvelope_le (F : Lp ℝ 1 unitLebesgue → EReal) (u : Lp ℝ 1 unitLebesgue) :
    weakLscEnvelope F u ≤ F u :=
  weakLscEnvelopeLp_le 1 F u

/-- Every weakly lower-semicontinuous minorant `G ≤ F` lies below `weakLscEnvelope F`. -/
theorem le_weakLscEnvelope_of_lowerSemicontinuous {F G : Lp ℝ 1 unitLebesgue → EReal}
    (hG : LowerSemicontinuous (fun w : WeakSpace ℝ (Lp ℝ 1 unitLebesgue) ↦
      G ((toWeakSpace ℝ (Lp ℝ 1 unitLebesgue)).symm w)))
    (hGF : G ≤ F) : G ≤ weakLscEnvelope F :=
  le_weakLscEnvelopeLp_of_lowerSemicontinuous hG hGF

/-- Monotonicity of `weakLscEnvelope` with respect to `F`. -/
theorem weakLscEnvelope_mono {F G : Lp ℝ 1 unitLebesgue → EReal} (hFG : F ≤ G) :
    weakLscEnvelope F ≤ weakLscEnvelope G :=
  weakLscEnvelopeLp_mono hFG

/-- `weakLscEnvelope F` is lower semicontinuous in the weak topology of `L¹(0, 1)`. -/
theorem lowerSemicontinuous_weakSpace_weakLscEnvelope (F : Lp ℝ 1 unitLebesgue → EReal) :
    LowerSemicontinuous (fun w : WeakSpace ℝ (Lp ℝ 1 unitLebesgue) ↦
      weakLscEnvelope F ((toWeakSpace ℝ (Lp ℝ 1 unitLebesgue)).symm w)) :=
  lowerSemicontinuous_weakSpace_weakLscEnvelopeLp 1 F

/-- Pulling back `weakLscEnvelope F` along `Measure.LpToL1CLM unitLebesgue p` gives a lower bound
on `weakLscEnvelopeLp p (F ∘ LpToL1CLM p)`. -/
theorem weakLscEnvelope_le_weakLscEnvelopeLp_comp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Lp ℝ 1 unitLebesgue → EReal) (u : Lp ℝ p unitLebesgue) :
    weakLscEnvelope F (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) u) ≤
      weakLscEnvelopeLp p (fun w ↦ F (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) w)) u := by
  let ι : Lp ℝ p unitLebesgue →L[ℝ] Lp ℝ 1 unitLebesgue :=
    Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p)
  let ep := toWeakSpace ℝ (Lp ℝ p unitLebesgue)
  let e1 := toWeakSpace ℝ (Lp ℝ 1 unitLebesgue)
  have hcont : Continuous (fun w : WeakSpace ℝ (Lp ℝ p unitLebesgue) ↦ e1 (ι (ep.symm w))) := by
    refine continuous_iff_continuousAt.mpr fun w₀ ↦ ?_
    change Tendsto (fun w ↦ e1 (ι (ep.symm w))) (𝓝 w₀) (𝓝 (e1 (ι (ep.symm w₀))))
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro φ
    have hid : Tendsto (fun w ↦ ep (ep.symm w)) (𝓝 w₀) (𝓝 (ep (ep.symm w₀))) := by
      simpa only [ep, LinearEquiv.apply_symm_apply] using continuous_id'.continuousAt.tendsto
    exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hid (φ.comp ι)
  have hlsc : LowerSemicontinuous (fun w : WeakSpace ℝ (Lp ℝ p unitLebesgue) ↦
      weakLscEnvelope F (ι (ep.symm w))) := by
    have hcomp := (lowerSemicontinuous_weakSpace_weakLscEnvelope F).comp hcont
    simpa only [Function.comp_def, e1, LinearEquiv.symm_apply_apply] using hcomp
  exact le_weakLscEnvelopeLp_of_lowerSemicontinuous hlsc
    (fun w ↦ weakLscEnvelope_le F (ι w)) u

/-- The sequential weak-$L^p$ lower-semicontinuous envelope of `F : Lp ℝ p unitLebesgue → EReal`. -/
def weakSeqLscEnvelopeLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Lp ℝ p unitLebesgue → EReal)
    (u : Lp ℝ p unitLebesgue) : EReal :=
  sInf ((fun v : ℕ → Lp ℝ p unitLebesgue ↦ Filter.liminf (fun j ↦ F (v j)) Filter.atTop) ''
    {v | Filter.Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ p unitLebesgue) (v j))
      Filter.atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p unitLebesgue) u))})

/-- The sequential weak-$L^1$ lower-semicontinuous envelope of `F : Lp ℝ 1 unitLebesgue → EReal`. -/
def weakSeqLscEnvelope (F : Lp ℝ 1 unitLebesgue → EReal)
    (u : Lp ℝ 1 unitLebesgue) : EReal :=
  weakSeqLscEnvelopeLp 1 F u

/-- Definitional unfolding of `weakSeqLscEnvelopeLp`. -/
theorem weakSeqLscEnvelopeLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Lp ℝ p unitLebesgue → EReal)
    (u : Lp ℝ p unitLebesgue) :
    weakSeqLscEnvelopeLp p F u =
      sInf ((fun v : ℕ → Lp ℝ p unitLebesgue ↦ Filter.liminf (fun j ↦ F (v j)) Filter.atTop) ''
        {v | Filter.Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ p unitLebesgue) (v j))
          Filter.atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p unitLebesgue) u))}) := by
  rfl

/-- Definitional unfolding of `weakSeqLscEnvelope`. -/
theorem weakSeqLscEnvelope_def (F : Lp ℝ 1 unitLebesgue → EReal)
    (u : Lp ℝ 1 unitLebesgue) :
    weakSeqLscEnvelope F u = weakSeqLscEnvelopeLp 1 F u := by rfl

/-- Upper bound on `weakSeqLscEnvelopeLp` by the `liminf` along any weakly convergent sequence. -/
theorem weakSeqLscEnvelopeLp_le_of_tendsto {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F : Lp ℝ p unitLebesgue → EReal} {u : Lp ℝ p unitLebesgue} {v : ℕ → Lp ℝ p unitLebesgue}
    (hv : Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ p unitLebesgue) (v j))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p unitLebesgue) u))) :
    weakSeqLscEnvelopeLp p F u ≤ Filter.liminf (fun j ↦ F (v j)) Filter.atTop :=
  sInf_le ⟨v, hv, rfl⟩

/-- Lower bound on `weakSeqLscEnvelopeLp` from a uniform `liminf` bound along weakly convergent
sequences. -/
theorem le_weakSeqLscEnvelopeLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F : Lp ℝ p unitLebesgue → EReal} {u : Lp ℝ p unitLebesgue} {a : EReal}
    (ha : ∀ v : ℕ → Lp ℝ p unitLebesgue,
      Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ p unitLebesgue) (v j))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p unitLebesgue) u)) →
      a ≤ Filter.liminf (fun j ↦ F (v j)) Filter.atTop) :
    a ≤ weakSeqLscEnvelopeLp p F u := by
  refine le_sInf ?_
  rintro r ⟨v, hv, rfl⟩
  exact ha v hv

/-- The topological weak-$L^p$ envelope is bounded above by the sequential weak-$L^p$ envelope. -/
theorem weakLscEnvelopeLp_le_weakSeqLscEnvelopeLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Lp ℝ p unitLebesgue → EReal) (u : Lp ℝ p unitLebesgue) :
    weakLscEnvelopeLp p F u ≤ weakSeqLscEnvelopeLp p F u := by
  refine le_weakSeqLscEnvelopeLp fun v hv ↦ ?_
  rw [weakLscEnvelopeLp_def]
  simpa only [LinearEquiv.symm_apply_apply] using TauCeti.gammaLiminf_le_liminf
    (F := fun (_ : ℕ) (w : WeakSpace ℝ (Lp ℝ p unitLebesgue)) ↦
      F ((toWeakSpace ℝ (Lp ℝ p unitLebesgue)).symm w)) hv

/-- The topological weak-$L^1$ envelope is bounded above by the sequential weak-$L^1$ envelope. -/
theorem weakLscEnvelope_le_weakSeqLscEnvelope (F : Lp ℝ 1 unitLebesgue → EReal)
    (u : Lp ℝ 1 unitLebesgue) : weakLscEnvelope F u ≤ weakSeqLscEnvelope F u :=
  weakLscEnvelopeLp_le_weakSeqLscEnvelopeLp 1 F u

/-- Monotonicity of `weakSeqLscEnvelope` with respect to `F`. -/
theorem weakSeqLscEnvelope_mono {F G : Lp ℝ 1 unitLebesgue → EReal} (hFG : F ≤ G) :
    weakSeqLscEnvelope F ≤ weakSeqLscEnvelope G := by
  intro u
  refine le_weakSeqLscEnvelopeLp fun v hv ↦ ?_
  exact (weakSeqLscEnvelopeLp_le_of_tendsto hv).trans
    (liminf_le_liminf (Eventually.of_forall fun j ↦ hFG (v j)))

/-- Pushing forward along the continuous embedding `Lᵖ → L¹` for `1 ≤ p` gives an upper bound on
the weak-$L^1$ sequential envelope in terms of the weak-$L^p$ sequential envelope. -/
theorem weakSeqLscEnvelopeLp_ge_weakSeqLscEnvelope_of_comp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Lp ℝ 1 unitLebesgue → EReal) (u : Lp ℝ p unitLebesgue) :
    weakSeqLscEnvelope F (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) u) ≤
      weakSeqLscEnvelopeLp p (fun w ↦ F (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) w)) u := by
  let ι : Lp ℝ p unitLebesgue →L[ℝ] Lp ℝ 1 unitLebesgue :=
    Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p)
  refine le_weakSeqLscEnvelopeLp fun v hv ↦ ?_
  have hv₁ : Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (ι (v j)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (ι u))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hv ⊢
    exact fun φ ↦ hv (φ.comp ι)
  exact weakSeqLscEnvelopeLp_le_of_tendsto hv₁

end Papers.arxiv_2212_11200

end

end
