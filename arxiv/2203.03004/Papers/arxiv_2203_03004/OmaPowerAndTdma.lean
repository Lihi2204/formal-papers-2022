module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasaman Omid, S. M. Mahdi Shahabi, Cunhua
   Pan, Yansha Deng, Arumugam Nallanathan, "Low-Complexity Beamforming Design for IRS-Aided NOMA
   Communication System with Imperfect CSI", arXiv:2203.03004 (v2),
   https://arxiv.org/abs/2203.03004. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2203_03004.OmaFdma
public import Papers.arxiv_2203_03004.SumRateTheorem
public import Papers.arxiv_2203_03004.SystemModel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IRS-Aided OMA Power Allocation, TDMA Mode, and TDMA-over-FDMA Dominance

Formalization of Sections V.A (power allocation) and V.B
(`main.tex:805-895`) of `arXiv:2203.03004v2`: strict concavity of
power allocation (`fdmaPowerObj_strictConcaveOn`),
repaired Citardauq closed-form optimum (`fdmaPowerP1Opt_isMax`) and eq. (61) erratum
(`fdmaPowerP1_literal_counterexample`), TDMA achievable sum rates and slot-wise phase updates, and
dominance of TDMA over FDMA (`tdma_dominates_fdma`, `sSup_fdma_le_sSup_tdma`,
`tdma_strictly_beats_fdma_witness`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex
open scoped BigOperators Matrix ComplexOrder ENNReal RealInnerProductSpace

namespace Papers.arxiv_2203_03004

/-! ### 1. FDMA/TDMA Power Allocation: Monotonicity, Strict Concavity, Erratum, and Repair -/

/-- Strict monotonicity of `fdmaPowerTerm g σh_sq σn_sq` on `[0, ∞)` for `0 < g`. -/
theorem fdmaPowerTerm_strictMonoOn_nonneg {g σh_sq σn_sq : ℝ}
    (hg : 0 < g) (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq) :
    StrictMonoOn (fdmaPowerTerm g σh_sq σn_sq) (Set.Ici 0) := by
  intro x hx y hy hxy; rw [Set.mem_Ici] at hx hy; rw [fdmaPowerTerm_def, fdmaPowerTerm_def]
  have hdx : 0 < (1 / 2) * x * σh_sq + (1 / 2) * σn_sq := by positivity
  have hdy : 0 < (1 / 2) * y * σh_sq + (1 / 2) * σn_sq := by positivity
  have hlt : x * g / ((1 / 2) * x * σh_sq + (1 / 2) * σn_sq) <
      y * g / ((1 / 2) * y * σh_sq + (1 / 2) * σn_sq) := by
    rw [div_lt_div_iff₀ hdx hdy]
    have hdiff : y * g * ((1 / 2) * x * σh_sq + (1 / 2) * σn_sq) -
        x * g * ((1 / 2) * y * σh_sq + (1 / 2) * σn_sq) = (1 / 2) * g * σn_sq * (y - x) := by ring
    have hpos : 0 < (1 / 2) * g * σn_sq * (y - x) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hg) hσn) (sub_pos.mpr hxy)
    linarith
  exact mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two (by positivity) (by linarith))
    (by norm_num)

/-- Monotonicity of `fdmaPowerTerm g σh_sq σn_sq` on `[0, ∞)` for `0 ≤ g`. -/
theorem fdmaPowerTerm_monoOn_nonneg {g σh_sq σn_sq : ℝ}
    (hg : 0 ≤ g) (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq) :
    MonotoneOn (fdmaPowerTerm g σh_sq σn_sq) (Set.Ici 0) := by
  rcases eq_or_lt_of_le hg with rfl | hgpos
  · intro x _ y _ _; simp [fdmaPowerTerm_def]
  · exact (fdmaPowerTerm_strictMonoOn_nonneg hgpos hσh hσn).monotoneOn

/-- Full power budget `P' = P` maximizes `fdmaPowerObj g1 g2 σh_sq σn_sq p1 (P' - p1)`. -/
theorem fdmaPowerObj_mono_total {g1 g2 σh_sq σn_sq p1 P' P : ℝ}
    (hg2 : 0 ≤ g2) (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq) (hP' : p1 ≤ P') (hP : P' ≤ P) :
    fdmaPowerObj g1 g2 σh_sq σn_sq p1 (P' - p1) ≤ fdmaPowerObj g1 g2 σh_sq σn_sq p1 (P - p1) := by
  rw [fdmaPowerObj_def, fdmaPowerObj_def]
  exact add_le_add le_rfl (fdmaPowerTerm_monoOn_nonneg hg2 hσh hσn
    (Set.mem_Ici.mpr (sub_nonneg.mpr hP')) (Set.mem_Ici.mpr (sub_nonneg.mpr (hP'.trans hP)))
    (sub_le_sub_right hP p1))

section PowerDeriv

private def fdmaPowerTermDeriv (g σh_sq σn_sq x : ℝ) : ℝ :=
  (g * σn_sq / Real.log 2) / (((2 * g + σh_sq) * x + σn_sq) * (σh_sq * x + σn_sq))

private lemma hasDerivAt_fdmaPowerTerm {g σh_sq σn_sq x : ℝ}
    (hg : 0 ≤ g) (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq) (hx : 0 ≤ x) :
    HasDerivAt (fdmaPowerTerm g σh_sq σn_sq) (fdmaPowerTermDeriv g σh_sq σn_sq x) x := by
  let u1 : ℝ → ℝ := fun y ↦ (2 * g + σh_sq) * y + σn_sq
  let u2 : ℝ → ℝ := fun y ↦ σh_sq * y + σn_sq
  let fLog : ℝ → ℝ := fun y ↦ (1 / (2 * Real.log 2)) * (Real.log (u1 y) - Real.log (u2 y))
  have hu1_pos : 0 < u1 x := by dsimp only [u1]; positivity
  have hu2_pos : 0 < u2 x := by dsimp only [u2]; positivity
  have hnhds : ∀ᶠ y in nhds x, 0 < u1 y ∧ 0 < u2 y :=
    ((by fun_prop : Continuous u1).continuousAt.eventually (lt_mem_nhds hu1_pos)).and
      ((by fun_prop : Continuous u2).continuousAt.eventually (lt_mem_nhds hu2_pos))
  have hev : fdmaPowerTerm g σh_sq σn_sq =ᶠ[nhds x] fLog := hnhds.mono fun y ⟨hy1, hy2⟩ ↦ by
    have hden : (1 / 2) * y * σh_sq + (1 / 2) * σn_sq ≠ 0 := by
      rw [show (1 / 2) * y * σh_sq + (1 / 2) * σn_sq = u2 y / 2 by dsimp only [u2]; ring]
      exact div_ne_zero hy2.ne' two_ne_zero
    have hfrac : 1 + y * g / ((1 / 2) * y * σh_sq + (1 / 2) * σn_sq) = u1 y / u2 y := by
      rw [one_add_div hden]; dsimp only [u1, u2]; field_simp [hden, hy2.ne']; ring
    rw [fdmaPowerTerm_def, hfrac, Real.logb, Real.log_div hy1.ne' hy2.ne']; dsimp only [fLog]; ring
  have hd1 : HasDerivAt u1 (2 * g + σh_sq) x := by
    simpa [u1] using ((hasDerivAt_id x).const_mul (2 * g + σh_sq)).add_const σn_sq
  have hd2 : HasDerivAt u2 σh_sq x := by
    simpa [u2] using ((hasDerivAt_id x).const_mul σh_sq).add_const σn_sq
  have hfLog : HasDerivAt fLog (fdmaPowerTermDeriv g σh_sq σn_sq x) x := by
    have hmul := ((hd1.log hu1_pos.ne').sub (hd2.log hu2_pos.ne')).const_mul (1 / (2 * Real.log 2))
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hval : (1 / (2 * Real.log 2)) * ((2 * g + σh_sq) / u1 x - σh_sq / u2 x) =
        fdmaPowerTermDeriv g σh_sq σn_sq x := by
      dsimp only [fdmaPowerTermDeriv, u1, u2]; field_simp [hu1_pos.ne', hu2_pos.ne', hlog2]; ring
    exact hval ▸ hmul
  exact hfLog.congr_of_eventuallyEq hev

private lemma fdmaPowerTermDeriv_strictAntiOn {g σh_sq σn_sq : ℝ}
    (hg : 0 < g) (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq) :
    StrictAntiOn (fdmaPowerTermDeriv g σh_sq σn_sq) (Set.Ici 0) := by
  intro x hx y hy hxy; rw [Set.mem_Ici] at hx hy; rw [fdmaPowerTermDeriv, fdmaPowerTermDeriv]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha1 : 0 < (2 * g + σh_sq) * x + σn_sq := by positivity
  have hb1 : 0 < σh_sq * x + σn_sq := by positivity
  have ha_lt : (2 * g + σh_sq) * x + σn_sq < (2 * g + σh_sq) * y + σn_sq := by nlinarith
  have hb_le : σh_sq * x + σn_sq ≤ σh_sq * y + σn_sq := by nlinarith
  have hden_lt : ((2 * g + σh_sq) * x + σn_sq) * (σh_sq * x + σn_sq) <
      ((2 * g + σh_sq) * y + σn_sq) * (σh_sq * y + σn_sq) := by
    nlinarith [mul_pos (sub_pos.mpr ha_lt) hb1,
      mul_nonneg (ha1.trans ha_lt).le (sub_nonneg.mpr hb_le)]
  exact div_lt_div_of_pos_left (div_pos (mul_pos hg hσn) hlog2) (mul_pos ha1 hb1) hden_lt

private lemma fdmaPowerTermDeriv_antitoneOn {g σh_sq σn_sq : ℝ}
    (hg : 0 ≤ g) (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq) :
    AntitoneOn (fdmaPowerTermDeriv g σh_sq σn_sq) (Set.Ici 0) := by
  rcases eq_or_lt_of_le hg with rfl | hgpos
  · intro x _ y _ _; simp [fdmaPowerTermDeriv]
  · exact (fdmaPowerTermDeriv_strictAntiOn hgpos hσh hσn).antitoneOn

private lemma hasDerivAt_fdmaPowerObj {P g1 g2 σh_sq σn_sq x : ℝ}
    (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq) (hx : x ∈ Set.Icc 0 P) :
    HasDerivAt (fun t ↦ fdmaPowerObj g1 g2 σh_sq σn_sq t (P - t))
      (fdmaPowerTermDeriv g1 σh_sq σn_sq x - fdmaPowerTermDeriv g2 σh_sq σn_sq (P - x)) x := by
  have h1 := hasDerivAt_fdmaPowerTerm hg1 hσh hσn hx.1
  have h2 := (hasDerivAt_fdmaPowerTerm hg2 hσh hσn (sub_nonneg.mpr hx.2)).comp x
    ((hasDerivAt_id x).const_sub P)
  simp_rw [fdmaPowerObj_def]
  exact ((h1.add h2).congr_deriv (by ring))

end PowerDeriv

/-- **Strict concavity of FDMA/TDMA power allocation** on `[0, P]` (`main.tex:842`). -/
theorem fdmaPowerObj_strictConcaveOn {P g1 g2 σh_sq σn_sq : ℝ}
    (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hg : 0 < g1 ∨ 0 < g2) (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq) :
    StrictConcaveOn ℝ (Set.Icc 0 P) (fun p1 ↦ fdmaPowerObj g1 g2 σh_sq σn_sq p1 (P - p1)) := by
  let f : ℝ → ℝ := fun p1 ↦ fdmaPowerObj g1 g2 σh_sq σn_sq p1 (P - p1)
  have hf_cont : ContinuousOn f (Set.Icc 0 P) := fun x hx ↦
    (hasDerivAt_fdmaPowerObj hg1 hg2 hσh hσn hx).continuousAt.continuousWithinAt
  have hf'_anti : StrictAntiOn (deriv f) (interior (Set.Icc 0 P)) := fun x hx y hy hxy ↦ by
    have hx' := interior_subset hx; have hy' := interior_subset hy
    rw [(hasDerivAt_fdmaPowerObj hg1 hg2 hσh hσn hx').deriv,
      (hasDerivAt_fdmaPowerObj hg1 hg2 hσh hσn hy').deriv]
    rcases hg with hg1p | hg2p
    · have := fdmaPowerTermDeriv_strictAntiOn hg1p hσh hσn hx'.1 hy'.1 hxy
      have := fdmaPowerTermDeriv_antitoneOn hg2 hσh hσn
        (sub_nonneg.mpr hy'.2) (sub_nonneg.mpr hx'.2) (sub_le_sub_left hxy.le P); linarith
    · have := fdmaPowerTermDeriv_antitoneOn hg1 hσh hσn hx'.1 hy'.1 hxy.le
      have := fdmaPowerTermDeriv_strictAntiOn hg2p hσh hσn
        (sub_nonneg.mpr hy'.2) (sub_nonneg.mpr hx'.2) (sub_lt_sub_left hxy P); linarith
  exact hf'_anti.strictConcaveOn_of_deriv (convex_Icc 0 P) hf_cont

/-- Literal quadratic coefficient `A` printed in `main.tex:829` (erroneous `+` sign). -/
def fdmaQuadALit (g1 g2 σh_sq : ℝ) : ℝ := (1 / 4) * σh_sq ^ 2 * (g1 + g2)

/-- Definitional unfolding of `fdmaQuadALit`. -/
theorem fdmaQuadALit_def (g1 g2 σh_sq : ℝ) :
    fdmaQuadALit g1 g2 σh_sq = (1 / 4) * σh_sq ^ 2 * (g1 + g2) := (rfl)

/-- Repaired quadratic coefficient `A = (1/4) * σh_sq^2 * (g2 - g1)`. -/
def fdmaQuadARep (g1 g2 σh_sq : ℝ) : ℝ := (1 / 4) * σh_sq ^ 2 * (g2 - g1)

/-- Definitional unfolding of `fdmaQuadARep`. -/
theorem fdmaQuadARep_def (g1 g2 σh_sq : ℝ) :
    fdmaQuadARep g1 g2 σh_sq = (1 / 4) * σh_sq ^ 2 * (g2 - g1) := (rfl)

/-- Quadratic coefficient `B` from `main.tex:832`. -/
def fdmaQuadB (P g1 g2 σh_sq σn_sq : ℝ) : ℝ :=
  (1 / 2) * g2 * σh_sq * σn_sq + g1 * g2 * σn_sq + (P / 2) * σh_sq ^ 2 * g1 +
    P * σh_sq * g1 * g2 + (1 / 2) * g1 * σh_sq * σn_sq

/-- Definitional unfolding of `fdmaQuadB`. -/
theorem fdmaQuadB_def (P g1 g2 σh_sq σn_sq : ℝ) : fdmaQuadB P g1 g2 σh_sq σn_sq =
    (1 / 2) * g2 * σh_sq * σn_sq + g1 * g2 * σn_sq + (P / 2) * σh_sq ^ 2 * g1 +
      P * σh_sq * g1 * g2 + (1 / 2) * g1 * σh_sq * σn_sq := (rfl)

/-- Quadratic constant `C` from `main.tex:835`. -/
def fdmaQuadC (P g1 g2 σh_sq σn_sq : ℝ) : ℝ :=
  (1 / 4) * σn_sq ^ 2 * g2 - (1 / 4) * σn_sq ^ 2 * g1 - (P ^ 2 / 2) * σh_sq * g1 * g2 -
    (P / 2) * σn_sq * σh_sq * g1 - (P ^ 2 / 4) * σh_sq ^ 2 * g1 - (P / 2) * σn_sq * g1 * g2

/-- Definitional unfolding of `fdmaQuadC`. -/
theorem fdmaQuadC_def (P g1 g2 σh_sq σn_sq : ℝ) : fdmaQuadC P g1 g2 σh_sq σn_sq =
    (1 / 4) * σn_sq ^ 2 * g2 - (1 / 4) * σn_sq ^ 2 * g1 - (P ^ 2 / 2) * σh_sq * g1 * g2 -
      (P / 2) * σn_sq * σh_sq * g1 - (P ^ 2 / 4) * σh_sq ^ 2 * g1 - (P / 2) * σn_sq * g1 * g2 :=
  (rfl)

/-- Exact polynomial identity matching the derivative numerator of `fdmaPowerObj`. -/
theorem fdmaQuad_deriv_numerator_identity (P g1 g2 σh_sq σn_sq p1 : ℝ) :
    (1 / 4) * (g1 * ((2 * g2 + σh_sq) * (P - p1) + σn_sq) * (σh_sq * (P - p1) + σn_sq) -
        g2 * ((2 * g1 + σh_sq) * p1 + σn_sq) * (σh_sq * p1 + σn_sq)) =
      -(fdmaQuadARep g1 g2 σh_sq * p1 ^ 2 + fdmaQuadB P g1 g2 σh_sq σn_sq * p1 +
        fdmaQuadC P g1 g2 σh_sq σn_sq) := by
  rw [fdmaQuadARep_def, fdmaQuadB_def, fdmaQuadC_def]; ring

/-- Exact discriminant factorization `B^2 - 4 A_rep C`. -/
theorem fdmaQuad_discriminant_eq (P g1 g2 σh_sq σn_sq : ℝ) :
    fdmaQuadB P g1 g2 σh_sq σn_sq ^ 2 -
        4 * fdmaQuadARep g1 g2 σh_sq * fdmaQuadC P g1 g2 σh_sq σn_sq =
      g1 * g2 * (2 * P * g1 * σh_sq + P * σh_sq ^ 2 + 2 * g1 * σn_sq + 2 * σh_sq * σn_sq) *
        (2 * P * g2 * σh_sq + P * σh_sq ^ 2 + 2 * g2 * σn_sq + 2 * σh_sq * σn_sq) / 4 := by
  rw [fdmaQuadARep_def, fdmaQuadB_def, fdmaQuadC_def]; ring

/-- Literal clamped power allocation `P_1` using `fdmaQuadALit` (`main.tex:825, 837-841`). -/
def fdmaPowerP1Lit (P g1 g2 σh_sq σn_sq : ℝ) : ℝ :=
  let A := fdmaQuadALit g1 g2 σh_sq; let B := fdmaQuadB P g1 g2 σh_sq σn_sq
  let C := fdmaQuadC P g1 g2 σh_sq σn_sq
  max 0 (min P ((-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)))

/-- Definitional unfolding of `fdmaPowerP1Lit`. -/
theorem fdmaPowerP1Lit_def (P g1 g2 σh_sq σn_sq : ℝ) : fdmaPowerP1Lit P g1 g2 σh_sq σn_sq =
    let A := fdmaQuadALit g1 g2 σh_sq; let B := fdmaQuadB P g1 g2 σh_sq σn_sq
    let C := fdmaQuadC P g1 g2 σh_sq σn_sq
    max 0 (min P ((-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A))) := (rfl)

/-- Repaired, division-safe Citardauq global maximizer `fdmaPowerP1Opt` for `p1 ∈ [0, P]`. -/
def fdmaPowerP1Opt (P g1 g2 σh_sq σn_sq : ℝ) : ℝ :=
  if g1 ≤ 0 then 0 else if g2 ≤ 0 then P else
    let A := fdmaQuadARep g1 g2 σh_sq; let B := fdmaQuadB P g1 g2 σh_sq σn_sq
    let C := fdmaQuadC P g1 g2 σh_sq σn_sq
    max 0 (min P (-2 * C / (B + Real.sqrt (B ^ 2 - 4 * A * C))))

/-- Definitional unfolding of `fdmaPowerP1Opt`. -/
theorem fdmaPowerP1Opt_def (P g1 g2 σh_sq σn_sq : ℝ) : fdmaPowerP1Opt P g1 g2 σh_sq σn_sq =
    if g1 ≤ 0 then 0 else if g2 ≤ 0 then P else
      let A := fdmaQuadARep g1 g2 σh_sq; let B := fdmaQuadB P g1 g2 σh_sq σn_sq
      let C := fdmaQuadC P g1 g2 σh_sq σn_sq
      max 0 (min P (-2 * C / (B + Real.sqrt (B ^ 2 - 4 * A * C)))) := (rfl)

/-- `fdmaPowerP1Opt` always lies in `Set.Icc 0 P` when `0 ≤ P`. -/
theorem fdmaPowerP1Opt_mem_Icc {P : ℝ} (hP : 0 ≤ P) (g1 g2 σh_sq σn_sq : ℝ) :
    fdmaPowerP1Opt P g1 g2 σh_sq σn_sq ∈ Set.Icc 0 P := by
  rw [fdmaPowerP1Opt_def]
  split_ifs <;> exact ⟨by first | exact le_rfl | exact hP | exact le_max_left _ _,
    by first | exact hP | exact le_rfl | exact max_le hP (min_le_left _ _)⟩

/-- **Global optimality of `fdmaPowerP1Opt`** on `[0, P]` for all `0 ≤ P, 0 ≤ g1, g2, σh_sq`,
`0 < σn_sq`. -/
theorem fdmaPowerP1Opt_isMax {P g1 g2 σh_sq σn_sq p1 : ℝ}
    (hP : 0 ≤ P) (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq)
    (hp1 : p1 ∈ Set.Icc 0 P) :
    fdmaPowerObj g1 g2 σh_sq σn_sq p1 (P - p1) ≤
      fdmaPowerObj g1 g2 σh_sq σn_sq (fdmaPowerP1Opt P g1 g2 σh_sq σn_sq)
        (P - fdmaPowerP1Opt P g1 g2 σh_sq σn_sq) := by
  rw [fdmaPowerP1Opt_def]; have hz : ∀ x, fdmaPowerTerm 0 σh_sq σn_sq x = 0 := fun x ↦ by
    simp [fdmaPowerTerm_def]
  rcases eq_or_lt_of_le hg1 with rfl | hg1_pos
  · simp only [le_refl, ↓reduceIte, sub_zero, fdmaPowerObj_def, hz, zero_add]
    exact fdmaPowerTerm_monoOn_nonneg hg2 hσh hσn (Set.mem_Ici.mpr (sub_nonneg.mpr hp1.2))
      (Set.mem_Ici.mpr hP) (sub_le_self P hp1.1)
  rcases eq_or_lt_of_le hg2 with rfl | hg2_pos
  · simp only [not_le.mpr hg1_pos, ↓reduceIte, le_refl, sub_self, fdmaPowerObj_def, hz, add_zero]
    exact fdmaPowerTerm_monoOn_nonneg hg1_pos.le hσh hσn (Set.mem_Ici.mpr hp1.1)
      (Set.mem_Ici.mpr hP) hp1.2
  simp only [not_le.mpr hg1_pos, not_le.mpr hg2_pos, ↓reduceIte]
  set A := fdmaQuadARep g1 g2 σh_sq; set B := fdmaQuadB P g1 g2 σh_sq σn_sq
  set C := fdmaQuadC P g1 g2 σh_sq σn_sq; set Δ := B ^ 2 - 4 * A * C
  set r := -2 * C / (B + Real.sqrt Δ); set pOpt := max 0 (min P r)
  have hB : 0 < B := by dsimp only [B]; rw [fdmaQuadB_def]; positivity
  have hΔ : 0 ≤ Δ := by dsimp only [Δ, A, B, C]; rw [fdmaQuad_discriminant_eq]; positivity
  have hBsqrt : 0 < B + Real.sqrt Δ := add_pos_of_pos_of_nonneg hB (Real.sqrt_nonneg Δ)
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
  have hqr : A * r ^ 2 + B * r + C = 0 := by
    have hnum : 4 * A * C ^ 2 - 2 * B * C * (B + Real.sqrt Δ) + C * (B + Real.sqrt Δ) ^ 2 = 0 := by
      have h1 : 4 * A * C ^ 2 - 2 * B * C * (B + Real.sqrt Δ) + C * (B + Real.sqrt Δ) ^ 2 =
          C * (4 * A * C - B ^ 2 + Real.sqrt Δ ^ 2) := by ring
      rw [h1, hsq]; dsimp only [Δ]; ring
    rw [show A * r ^ 2 + B * r + C = (4 * A * C ^ 2 - 2 * B * C * (B + Real.sqrt Δ) +
        C * (B + Real.sqrt Δ) ^ 2) / (B + Real.sqrt Δ) ^ 2 by
      dsimp only [r]; field_simp [hBsqrt.ne']; ring, hnum, zero_div]
  have hq'r : 2 * A * r + B = Real.sqrt Δ := by
    have hzero : (B ^ 2 - 4 * A * C) - Real.sqrt Δ ^ 2 = 0 := by rw [hsq]; dsimp only [Δ]; ring
    have hnum : -4 * A * C + B * (B + Real.sqrt Δ) = Real.sqrt Δ * (B + Real.sqrt Δ) := by
      linear_combination hzero
    rw [show 2 * A * r + B = (-4 * A * C + B * (B + Real.sqrt Δ)) / (B + Real.sqrt Δ) by
      dsimp only [r]; field_simp [hBsqrt.ne']; ring, hnum, mul_div_cancel_right₀ _ hBsqrt.ne']
  have hq'x_pos : ∀ x ∈ Set.Icc 0 P, 0 < 2 * A * x + B := fun x hx ↦ by
    have hP' : 0 < 2 * A * P + B := by
      dsimp only [A, B]; rw [fdmaQuadARep_def, fdmaQuadB_def]
      rw [show 2 * ((1 / 4) * σh_sq ^ 2 * (g2 - g1)) * P +
          ((1 / 2) * g2 * σh_sq * σn_sq + g1 * g2 * σn_sq + (P / 2) * σh_sq ^ 2 * g1 +
            P * σh_sq * g1 * g2 + (1 / 2) * g1 * σh_sq * σn_sq) =
          (P / 2) * σh_sq ^ 2 * g2 + (1 / 2) * g2 * σh_sq * σn_sq + g1 * g2 * σn_sq +
            P * σh_sq * g1 * g2 + (1 / 2) * g1 * σh_sq * σn_sq by ring]; positivity
    rcases eq_or_lt_of_le hP with rfl | hPpos
    · rw [le_antisymm hx.2 hx.1]; simpa using hB
    · have hlin : 2 * A * x + B = ((P - x) * B + x * (2 * A * P + B)) / P := by
        field_simp [hPpos.ne']; ring
      have hx1 : 0 ≤ P - x := sub_nonneg.mpr hx.2; rw [hlin]
      by_cases hx0 : x = 0
      · subst hx0; simp [hPpos.ne', hB]
      · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0); exact div_pos (by nlinarith) hPpos
  have hq_sign : ∀ x ∈ Set.Icc 0 P, (x ≤ r → A * x ^ 2 + B * x + C ≤ 0) ∧
      (r ≤ x → 0 ≤ A * x ^ 2 + B * x + C) := fun x hx ↦ by
    have hfac : A * x ^ 2 + B * x + C = (x - r) * (((2 * A * x + B) + (2 * A * r + B)) / 2) := by
      rw [show A * x ^ 2 + B * x + C = (A * x ^ 2 + B * x + C) - (A * r ^ 2 + B * r + C) by
        rw [hqr, sub_zero]]; ring
    have hmid : 0 < ((2 * A * x + B) + (2 * A * r + B)) / 2 := by
      rw [hq'r]; linarith [hq'x_pos x hx, Real.sqrt_nonneg Δ]
    rw [hfac]; exact ⟨fun hxr ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxr) hmid.le,
      fun hrx ↦ mul_nonneg (sub_nonneg.mpr hrx) hmid.le⟩
  let f : ℝ → ℝ := fun x ↦ fdmaPowerObj g1 g2 σh_sq σn_sq x (P - x)
  have hf_deriv_rel : ∀ x ∈ Set.Icc 0 P, ∃ c > 0, deriv f x = -c * (A * x ^ 2 + B * x + C) :=
      fun x hx ↦ by
    rw [(hasDerivAt_fdmaPowerObj hg1_pos.le hg2_pos.le hσh hσn hx).deriv]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    set D1 := ((2 * g1 + σh_sq) * x + σn_sq) * (σh_sq * x + σn_sq)
    set D2 := ((2 * g2 + σh_sq) * (P - x) + σn_sq) * (σh_sq * (P - x) + σn_sq)
    have hd1 : 0 < D1 := by have := hx.1; positivity
    have hd2 : 0 < D2 := by have := sub_nonneg.mpr hx.2; positivity
    let c : ℝ := 4 * σn_sq / (Real.log 2 * D1 * D2)
    refine ⟨c, by positivity, ?_⟩
    have hid := fdmaQuad_deriv_numerator_identity P g1 g2 σh_sq σn_sq x
    change (g1 * σn_sq / Real.log 2) / D1 - (g2 * σn_sq / Real.log 2) / D2 =
      -c * (A * x ^ 2 + B * x + C)
    have hfrac : (g1 * σn_sq / Real.log 2) / D1 - (g2 * σn_sq / Real.log 2) / D2 =
        c * ((1 / 4) * (g1 * D2 - g2 * D1)) := by
      dsimp only [c]; field_simp [hlog2.ne', hd1.ne', hd2.ne']
    rw [hfrac, show (1 / 4) * (g1 * D2 - g2 * D1) = -(A * x ^ 2 + B * x + C) by
      dsimp only [D1, D2, A, B, C]; rw [← hid]; ring]; ring
  have hpOpt_mem : pOpt ∈ Set.Icc 0 P := ⟨le_max_left _ _, max_le hP (min_le_left _ _)⟩
  have hf_cont : ContinuousOn f (Set.Icc 0 P) := fun x hx ↦
    (hasDerivAt_fdmaPowerObj hg1_pos.le hg2_pos.le hσh hσn hx).continuousAt.continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f (Set.Icc 0 P) := fun x hx ↦
    (hasDerivAt_fdmaPowerObj hg1_pos.le hg2_pos.le hσh hσn hx).differentiableAt
      |>.differentiableWithinAt
  rcases le_total p1 pOpt with hp_le | hp_ge
  · by_cases hpOpt0 : pOpt = 0
    · rw [show p1 = 0 by linarith [hp1.1], hpOpt0]
    · have hsub : Set.Icc 0 pOpt ⊆ Set.Icc 0 P := Set.Icc_subset_Icc_right hpOpt_mem.2
      have hpr : pOpt ≤ r := by
        rcases max_cases (0 : ℝ) (min P r) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd (show pOpt = 0 from h1) hpOpt0
        · exact (show pOpt = min P r from h1).symm ▸ min_le_right P r
      refine (monotoneOn_of_deriv_nonneg (convex_Icc 0 pOpt) (hf_cont.mono hsub)
        (hf_diff.mono (interior_subset.trans hsub)) fun x hx ↦ ?_) ⟨hp1.1, hp_le⟩
          ⟨hpOpt_mem.1, le_rfl⟩ hp_le
      obtain ⟨c, hc, hderiv⟩ := hf_deriv_rel x (hsub (interior_subset hx))
      rw [hderiv]; exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc.le)
        ((hq_sign x (hsub (interior_subset hx))).1 ((interior_subset hx).2.trans hpr))
  · by_cases hPr : P < r
    · have hpOptP : pOpt = P := by simp [pOpt, min_eq_left hPr.le, hP]
      rw [hpOptP, le_antisymm hp1.2 (hpOptP ▸ hp_ge)]
    · have hrpOpt : r ≤ pOpt := by
        rw [show pOpt = max 0 r by simp [pOpt, min_eq_right (not_lt.mp hPr)]]
        exact le_max_right 0 r
      have hsub : Set.Icc pOpt P ⊆ Set.Icc 0 P := Set.Icc_subset_Icc_left hpOpt_mem.1
      refine (antitoneOn_of_deriv_nonpos (convex_Icc pOpt P) (hf_cont.mono hsub)
        (hf_diff.mono (interior_subset.trans hsub)) fun x hx ↦ ?_) ⟨le_rfl, hpOpt_mem.2⟩
          ⟨hp_ge, hp1.2⟩ hp_ge
      obtain ⟨c, hc, hderiv⟩ := hf_deriv_rel x (hsub (interior_subset hx))
      rw [hderiv]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
        ((hq_sign x (hsub (interior_subset hx))).2 (hrpOpt.trans (interior_subset hx).1))

/-- **Eq. (61) `A` Sign Erratum Counterexample (`main.tex:824-836`)**: at `P = 1, g1 = 1, g2 = 2,
σh_sq = 1, σn_sq = 1`, `fdmaPowerP1Lit` is strictly suboptimal relative to `fdmaPowerP1Opt`. -/
theorem fdmaPowerP1_literal_counterexample :
    let pLit := fdmaPowerP1Lit 1 1 2 1 1; let pOpt := fdmaPowerP1Opt 1 1 2 1 1
    pLit ∈ Set.Icc 0 1 ∧
      fdmaPowerObj 1 2 1 1 pLit (1 - pLit) < fdmaPowerObj 1 2 1 1 pOpt (1 - pOpt) := by
  intro pLit pOpt
  have hAlit : fdmaQuadALit 1 2 1 = 3 / 4 := by rw [fdmaQuadALit_def]; norm_num
  have hArep : fdmaQuadARep 1 2 1 = 1 / 4 := by rw [fdmaQuadARep_def]; norm_num
  have hB : fdmaQuadB 1 1 2 1 1 = 6 := by rw [fdmaQuadB_def]; norm_num
  have hC : fdmaQuadC 1 1 2 1 1 = -5 / 2 := by rw [fdmaQuadC_def]; norm_num
  have h36 : (6 : ℝ) < Real.sqrt (87 / 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : Real.sqrt (87 / 2) < 33 / 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 33 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpLit_eq : pLit = (-6 + Real.sqrt (87 / 2)) / (3 / 2) := by
    dsimp only [pLit]; rw [fdmaPowerP1Lit_def]; dsimp only; rw [hAlit, hB, hC]
    rw [show (6 : ℝ) ^ 2 - 4 * (3 / 4) * (-5 / 2) = 87 / 2 by norm_num,
      show 2 * (3 / 4 : ℝ) = 3 / 2 by norm_num,
      min_eq_right (by linarith : (-6 + Real.sqrt (87 / 2)) / (3 / 2) ≤ 1),
      max_eq_right (by linarith : (0 : ℝ) ≤ (-6 + Real.sqrt (87 / 2)) / (3 / 2))]
  have hpLit_mem : pLit ∈ Set.Icc 0 1 := by rw [hpLit_eq]; exact ⟨by linarith, by linarith⟩
  have hpLit_lt : pLit < 2 / 5 := by rw [hpLit_eq]; linarith
  let f : ℝ → ℝ := fun x ↦ fdmaPowerObj 1 2 1 1 x (1 - x)
  obtain ⟨c, ⟨hc1, hc2⟩, hc_slope⟩ := exists_hasDerivAt_eq_slope f
    (fun x ↦ fdmaPowerTermDeriv 1 1 1 x - fdmaPowerTermDeriv 2 1 1 (1 - x)) hpLit_lt
    (fun x hx ↦ (hasDerivAt_fdmaPowerObj (by norm_num) (by norm_num) zero_le_one zero_lt_one
      ⟨hpLit_mem.1.trans hx.1, hx.2.trans (by norm_num)⟩).continuousAt.continuousWithinAt)
    (fun x hx ↦ hasDerivAt_fdmaPowerObj (by norm_num) (by norm_num) zero_le_one zero_lt_one
      ⟨hpLit_mem.1.trans hx.1.le, hx.2.le.trans (by norm_num)⟩)
  have hc_pos : 0 < fdmaPowerTermDeriv 1 1 1 c - fdmaPowerTermDeriv 2 1 1 (1 - c) := by
    have hc0 : 0 ≤ c := hpLit_mem.1.trans hc1.le; have h1c : 0 ≤ 1 - c := by linarith
    have hd1 : 0 < ((2 * 1 + 1) * c + 1) * (1 * c + 1) := by positivity
    have hd2 : 0 < ((2 * 2 + 1) * (1 - c) + 1) * (1 * (1 - c) + 1) := by positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hid := fdmaQuad_deriv_numerator_identity 1 1 2 1 1 c; rw [hArep, hB, hC] at hid
    have hnum : 0 < 1 * ((2 * 2 + 1) * (1 - c) + 1) * (1 * (1 - c) + 1) -
        2 * ((2 * 1 + 1) * c + 1) * (1 * c + 1) := by nlinarith
    have hdiff : fdmaPowerTermDeriv 1 1 1 c - fdmaPowerTermDeriv 2 1 1 (1 - c) =
        (1 / Real.log 2) * ((1 * ((2 * 2 + 1) * (1 - c) + 1) * (1 * (1 - c) + 1) -
          2 * ((2 * 1 + 1) * c + 1) * (1 * c + 1)) /
          ((((2 * 1 + 1) * c + 1) * (1 * c + 1)) *
            (((2 * 2 + 1) * (1 - c) + 1) * (1 * (1 - c) + 1)))) := by
      dsimp only [fdmaPowerTermDeriv]; field_simp [hlog2.ne', hd1.ne', hd2.ne']
    rw [hdiff]; positivity
  have hf_lt : f pLit < f (2 / 5) :=
    sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hpLit_lt)).mp (hc_slope ▸ hc_pos))
  exact ⟨hpLit_mem, lt_of_lt_of_le hf_lt (fdmaPowerP1Opt_isMax zero_le_one (by norm_num)
    (by norm_num) zero_le_one zero_lt_one ⟨by norm_num, by norm_num⟩)⟩

/-! ### 2. TDMA Mode, Slot-Wise IRS Optimization, and Dominance over FDMA -/

/-- Half-time-slot achievable rate (bits per channel use) of a single TDMA user. -/
def tdmaUserRate {N : ℕ} (h w : Fin N → ℂ) (σh_sq σn_sq : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2
    (1 + ‖chanInner h w‖ ^ 2 / ((1 / 2) * σh_sq * vecNormSq w + (1 / 2) * σn_sq))

/-- Definitional unfolding of `tdmaUserRate`. -/
theorem tdmaUserRate_def {N : ℕ} (h w : Fin N → ℂ) (σh_sq σn_sq : ℝ) :
    tdmaUserRate h w σh_sq σn_sq = (1 / 2 : ℝ) * Real.logb 2
      (1 + ‖chanInner h w‖ ^ 2 / ((1 / 2) * σh_sq * vecNormSq w + (1 / 2) * σn_sq)) := (rfl)

/-- Equivalence between `tdmaUserRate` and `fdmaUserRate`. -/
theorem tdmaUserRate_eq_fdmaUserRate {N : ℕ} (h w : Fin N → ℂ) (σh_sq σn_sq : ℝ) :
    tdmaUserRate h w σh_sq σn_sq = fdmaUserRate h w σh_sq σn_sq := by
  rw [tdmaUserRate_def, fdmaUserRate_def]

/-- Two-user achievable TDMA sum rate (`main.tex:852`). -/
def tdmaSumRate {N : ℕ} (h1 h2 w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) : ℝ :=
  tdmaUserRate h1 w1 σh_sq σn_sq + tdmaUserRate h2 w2 σh_sq σn_sq

/-- Definitional unfolding of `tdmaSumRate`. -/
theorem tdmaSumRate_def {N : ℕ} (h1 h2 w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) :
    tdmaSumRate h1 h2 w1 w2 σh_sq σn_sq =
      tdmaUserRate h1 w1 σh_sq σn_sq + tdmaUserRate h2 w2 σh_sq σn_sq := (rfl)

/-- Equivalence between `tdmaSumRate` and `fdmaSumRate`. -/
theorem tdmaSumRate_eq_fdmaSumRate {N : ℕ} (h1 h2 w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) :
    tdmaSumRate h1 h2 w1 w2 σh_sq σn_sq = fdmaSumRate h1 h2 w1 w2 σh_sq σn_sq := by
  rw [tdmaSumRate_def, fdmaSumRate_def, tdmaUserRate_eq_fdmaUserRate, tdmaUserRate_eq_fdmaUserRate]

/-- Feasibility predicate for TDMA: independent per-slot `(v1, v2)` and `‖w1‖^2 + ‖w2‖^2 ≤ P`. -/
def IsTdmaFeasible {M N : ℕ} (P : ℝ) (v1 v2 : Fin M → ℂ) (w1 w2 : Fin N → ℂ) : Prop :=
  v1 ∈ continuousPhaseVec M ∧ v2 ∈ continuousPhaseVec M ∧ vecNormSq w1 + vecNormSq w2 ≤ P

/-- Definitional unfolding of `IsTdmaFeasible`. -/
theorem isTdmaFeasible_def {M N : ℕ} (P : ℝ) (v1 v2 : Fin M → ℂ) (w1 w2 : Fin N → ℂ) :
    IsTdmaFeasible P v1 v2 w1 w2 =
      (v1 ∈ continuousPhaseVec M ∧ v2 ∈ continuousPhaseVec M ∧ vecNormSq w1 + vecNormSq w2 ≤ P) :=
  (rfl)

/-- Membership characterization for `IsTdmaFeasible`. -/
theorem isTdmaFeasible_iff {M N : ℕ} (P : ℝ) (v1 v2 : Fin M → ℂ) (w1 w2 : Fin N → ℂ) :
    IsTdmaFeasible P v1 v2 w1 w2 ↔
      v1 ∈ continuousPhaseVec M ∧ v2 ∈ continuousPhaseVec M ∧ vecNormSq w1 + vecNormSq w2 ≤ P :=
  Iff.rfl

/-- Achievable sum-rate bound for TDMA in terms of half the sum of mutual informations. -/
theorem tdmaSumRate_le_half_mutualInfo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (h1 h2 w1 w2 : Fin N → ℂ) {σh_sq σn_sq : ℝ} (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq)
    {s1 s2 n1 n2 Y1 Y2 : Ω → ℂ} {hTilde1 hTilde2 : Ω → Fin N → ℂ}
    (hs1 : HasLaw s1 (InformationTheory.complexGaussian1D 0 1) P)
    (hs2 : HasLaw s2 (InformationTheory.complexGaussian1D 0 1) P)
    (hh1 : HasLaw hTilde1 (effectiveErrorLaw N (σh_sq / 2)) P)
    (hh2 : HasLaw hTilde2 (effectiveErrorLaw N (σh_sq / 2)) P)
    (hn1_mem : MemLp n1 2 P) (hn1_mean : ∫ ω, n1 ω ∂P = 0)
    (hn1_var : ∫ ω, ‖n1 ω - ∫ u, n1 u ∂P‖ ^ 2 ∂P ≤ (1 / 2) * σn_sq)
    (hn2_mem : MemLp n2 2 P) (hn2_mean : ∫ ω, n2 ω ∂P = 0)
    (hn2_var : ∫ ω, ‖n2 ω - ∫ u, n2 u ∂P‖ ^ 2 ∂P ≤ (1 / 2) * σn_sq)
    (hInd_s1 : s1 ⟂ᵢ[P] (fun ω ↦ (hTilde1 ω, n1 ω))) (hInd_hn1 : hTilde1 ⟂ᵢ[P] n1)
    (hInd_s2 : s2 ⟂ᵢ[P] (fun ω ↦ (hTilde2 ω, n2 ω))) (hInd_hn2 : hTilde2 ⟂ᵢ[P] n2)
    (hY1 : Y1 = fun ω ↦ chanInner h1 w1 * s1 ω + (chanInner (hTilde1 ω) w1 * s1 ω + n1 ω))
    (hY2 : Y2 = fun ω ↦ chanInner h2 w2 * s2 ω + (chanInner (hTilde2 ω) w2 * s2 ω + n2 ω)) :
    ENNReal.ofReal (tdmaSumRate h1 h2 w1 w2 σh_sq σn_sq) ≤
      (1 / 2 : ℝ≥0∞) * ((InformationTheory.mutualInfoRV s1 Y1 P +
        InformationTheory.mutualInfoRV s2 Y2 P) / ENNReal.ofReal (Real.log 2)) := by
  rw [tdmaSumRate_eq_fdmaSumRate]
  exact fdmaSumRate_le_half_mutualInfo h1 h2 w1 w2 hσh hσn hs1 hs2 hh1 hh2 hn1_mem hn1_mean
    hn1_var hn2_mem hn2_mean hn2_var hInd_s1 hInd_hn1 hInd_s2 hInd_hn2 hY1 hY2

/-- Per-slot Hermitian matrix `A^[k] = Hc^[k] * (Hc^[k])^H` in TDMA (`main.tex:894`). -/
def tdmaMatA {M N : ℕ} (Hc : Matrix (Fin M) (Fin N) ℂ) : Matrix (Fin M) (Fin M) ℂ := Hc * Hcᴴ

/-- Definitional unfolding of `tdmaMatA`. -/
theorem tdmaMatA_def {M N : ℕ} (Hc : Matrix (Fin M) (Fin N) ℂ) : tdmaMatA Hc = Hc * Hcᴴ := (rfl)

/-- `tdmaMatA` is Hermitian. -/
theorem tdmaMatA_conjTranspose {M N : ℕ} (Hc : Matrix (Fin M) (Fin N) ℂ) :
    (tdmaMatA Hc)ᴴ = tdmaMatA Hc := by
  rw [tdmaMatA_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Per-slot linear vector `c^[k] = hAU^[k] * (Hc^[k])^H` in TDMA (`main.tex:887, 892`). -/
def tdmaVecC {M N : ℕ} (hAU : Fin N → ℂ) (Hc : Matrix (Fin M) (Fin N) ℂ) : Fin M → ℂ := hAU ᵥ* Hcᴴ

/-- Definitional unfolding of `tdmaVecC`. -/
theorem tdmaVecC_def {M N : ℕ} (hAU : Fin N → ℂ) (Hc : Matrix (Fin M) (Fin N) ℂ) :
    tdmaVecC hAU Hc = hAU ᵥ* Hcᴴ := (rfl)

/-- Coordinate-wise phase update for a single TDMA time slot (`main.tex:891-893`). -/
def tdmaPhaseCoordUpdate {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c v : Fin M → ℂ) (k : Fin M) :
    Fin M → ℂ := fdmaPhaseCoordUpdate A c v k

/-- Definitional unfolding of `tdmaPhaseCoordUpdate`. -/
theorem tdmaPhaseCoordUpdate_def {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c v : Fin M → ℂ)
    (k : Fin M) : tdmaPhaseCoordUpdate A c v k = fdmaPhaseCoordUpdate A c v k := (rfl)

/-- `tdmaPhaseCoordUpdate` preserves `continuousPhaseVec M`. -/
theorem tdmaPhaseCoordUpdate_mem_continuousPhaseVec {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (c v : Fin M → ℂ) (hv : v ∈ continuousPhaseVec M) (k : Fin M) :
    tdmaPhaseCoordUpdate A c v k ∈ continuousPhaseVec M :=
  fdmaPhaseCoordUpdate_mem_continuousPhaseVec A c v hv k

/-- Exact quadratic expansion of `‖effectiveChannel hAU hIU GAI v‖^2` for TDMA
(`main.tex:885-894`). -/
theorem tdma_phase_quadratic_equiv {M N : ℕ} (hAU : Fin N → ℂ) (hIU : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) :
    let Hc := cascadedChannel hIU GAI
    vecNormSq (effectiveChannel hAU hIU GAI v) =
      vecNormSq hAU + ((v ᵥ* tdmaMatA Hc) ⬝ᵥ star v).re + 2 * (tdmaVecC hAU Hc ⬝ᵥ star v).re := by
  rw [effectiveChannel_def]; exact single_user_phase_quad hAU (cascadedChannel hIU GAI) v

/-- Coordinate-wise global optimality of `tdmaPhaseCoordUpdate` for Hermitian `A`. -/
theorem tdmaPhaseCoordUpdate_isMax {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : Aᴴ = A)
    (c v : Fin M → ℂ) (hv : v ∈ continuousPhaseVec M) (k : Fin M) (θ : ℂ) (hθ : ‖θ‖ = 1) :
    let vOpt := tdmaPhaseCoordUpdate A c v k; let vAlt := Function.update v k θ
    ((vAlt ᵥ* A) ⬝ᵥ star vAlt).re + 2 * (c ⬝ᵥ star vAlt).re ≤
      ((vOpt ᵥ* A) ⬝ᵥ star vOpt).re + 2 * (c ⬝ᵥ star vOpt).re :=
  fdmaPhaseCoordUpdate_isMax hA c v hv k θ hθ

/-- Coordinate-wise optimality of `tdmaPhaseCoordUpdate` on `vecNormSq (effectiveChannel ...)`. -/
theorem tdmaPhaseCoordUpdate_channel_isMax {M N : ℕ} (hAU : Fin N → ℂ) (hIU : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (v : Fin M → ℂ) (hv : v ∈ continuousPhaseVec M)
    (k : Fin M) (θ : ℂ) (hθ : ‖θ‖ = 1) :
    let Hc := cascadedChannel hIU GAI
    let vOpt := tdmaPhaseCoordUpdate (tdmaMatA Hc) (tdmaVecC hAU Hc) v k
    vecNormSq (effectiveChannel hAU hIU GAI (Function.update v k θ)) ≤
      vecNormSq (effectiveChannel hAU hIU GAI vOpt) := by
  intro Hc vOpt; rw [tdma_phase_quadratic_equiv, tdma_phase_quadratic_equiv]
  linarith [tdmaPhaseCoordUpdate_isMax (tdmaMatA_conjTranspose Hc) (tdmaVecC hAU Hc) v hv k θ hθ]

/-- Optimal power allocation for TDMA using `fdmaPowerP1Opt` (`main.tex:876-883, 895`). -/
theorem tdmaPowerP1Opt_isMax {N : ℕ} (hN : 0 < N) (h1 h2 : Fin N → ℂ)
    {P σh_sq σn_sq p1 : ℝ} (hP : 0 ≤ P) (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq)
    (hp1 : p1 ∈ Set.Icc 0 P) :
    let pOpt := fdmaPowerP1Opt P (vecNormSq h1) (vecNormSq h2) σh_sq σn_sq
    tdmaSumRate h1 h2 (mrtBeamformer h1 p1) (mrtBeamformer h2 (P - p1)) σh_sq σn_sq ≤
      tdmaSumRate h1 h2 (mrtBeamformer h1 pOpt) (mrtBeamformer h2 (P - pOpt)) σh_sq σn_sq := by
  intro pOpt; have hpOpt := fdmaPowerP1Opt_mem_Icc hP (vecNormSq h1) (vecNormSq h2) σh_sq σn_sq
  rw [tdmaSumRate_eq_fdmaSumRate, tdmaSumRate_eq_fdmaSumRate,
    fdmaSumRate_mrtBeamformer hN h1 h2 σh_sq σn_sq hp1.1 (sub_nonneg.mpr hp1.2),
    fdmaSumRate_mrtBeamformer hN h1 h2 σh_sq σn_sq hpOpt.1 (sub_nonneg.mpr hpOpt.2)]
  exact fdmaPowerP1Opt_isMax hP (vecNormSq_nonneg h1) (vecNormSq_nonneg h2) hσh hσn hp1

/-- **TDMA dominates FDMA**: every FDMA-feasible tuple `(v, w1, w2)` yields a TDMA-feasible
tuple `(v, v, w1, w2)` achieving the exact same sum rate. -/
theorem tdma_dominates_fdma {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (P σh_sq σn_sq : ℝ) (v : Fin M → ℂ) (w1 w2 : Fin N → ℂ)
    (hfeas : IsFdmaFeasible P v w1 w2) : IsTdmaFeasible P v v w1 w2 ∧
      fdmaSumRate (effectiveChannel hAU1 hIU1 GAI v) (effectiveChannel hAU2 hIU2 GAI v)
          w1 w2 σh_sq σn_sq =
        tdmaSumRate (effectiveChannel hAU1 hIU1 GAI v) (effectiveChannel hAU2 hIU2 GAI v)
          w1 w2 σh_sq σn_sq := by
  rcases (isFdmaFeasible_iff P v w1 w2).mp hfeas with ⟨hv, hw⟩
  exact ⟨⟨hv, hv, hw⟩, (tdmaSumRate_eq_fdmaSumRate _ _ w1 w2 σh_sq σn_sq).symm⟩

/-- Supremum dominance: optimal FDMA sum rate is at most optimal TDMA sum rate. -/
theorem sSup_fdma_le_sSup_tdma {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) {P σh_sq σn_sq : ℝ}
    (hP : 0 ≤ P) (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq) :
    sSup {r : ℝ | ∃ v w1 w2, IsFdmaFeasible P v w1 w2 ∧
        r = fdmaSumRate (effectiveChannel hAU1 hIU1 GAI v) (effectiveChannel hAU2 hIU2 GAI v)
          w1 w2 σh_sq σn_sq} ≤
      sSup {r : ℝ | ∃ v1 v2 w1 w2, IsTdmaFeasible P v1 v2 w1 w2 ∧
        r = tdmaSumRate (effectiveChannel hAU1 hIU1 GAI v1) (effectiveChannel hAU2 hIU2 GAI v2)
          w1 w2 σh_sq σn_sq} := by
  let S_fdma : Set ℝ := {r | ∃ v w1 w2, IsFdmaFeasible P v w1 w2 ∧
    r = fdmaSumRate (effectiveChannel hAU1 hIU1 GAI v) (effectiveChannel hAU2 hIU2 GAI v)
      w1 w2 σh_sq σn_sq}
  let S_tdma : Set ℝ := {r | ∃ v1 v2 w1 w2, IsTdmaFeasible P v1 v2 w1 w2 ∧
    r = tdmaSumRate (effectiveChannel hAU1 hIU1 GAI v1) (effectiveChannel hAU2 hIU2 GAI v2)
      w1 w2 σh_sq σn_sq}
  have hsub : S_fdma ⊆ S_tdma := by
    rintro r ⟨v, w1, w2, hfeas, rfl⟩
    have hd := tdma_dominates_fdma hAU1 hAU2 hIU1 hIU2 GAI P σh_sq σn_sq v w1 w2 hfeas
    exact ⟨v, v, w1, w2, hd.1, hd.2⟩
  have hne : S_fdma.Nonempty := ⟨_, fun _ ↦ 1, 0, 0,
    (isFdmaFeasible_iff _ _ _ _).mpr
      ⟨(mem_continuousPhaseVec_iff _).mpr fun _ ↦ by simp, by simp [hP]⟩, rfl⟩
  have hchan : ∀ (hAU : Fin N → ℂ) (hIU : Fin M → ℂ) (v : Fin M → ℂ),
      v ∈ continuousPhaseVec M → vecNormSq (effectiveChannel hAU hIU GAI v) ≤
        2 * vecNormSq hAU + 2 * (M : ℝ) * ∑ m : Fin M, ∑ n : Fin N, ‖hIU m * GAI m n‖ ^ 2 := by
    intro hAU hIU v hv
    have hv_norm : vecNormSq v = M := by simp [vecNormSq_def, (mem_continuousPhaseVec_iff v).mp hv]
    have hterm : ∀ n : Fin N, ‖effectiveChannel hAU hIU GAI v n‖ ^ 2 ≤
          2 * ‖hAU n‖ ^ 2 + 2 * (M : ℝ) * ∑ m : Fin M, ‖hIU m * GAI m n‖ ^ 2 := fun n ↦ by
      rw [effectiveChannel_apply]
      have hcs : ‖∑ m : Fin M, v m * (hIU m * GAI m n)‖ ^ 2 ≤
          (M : ℝ) * ∑ m : Fin M, ‖hIU m * GAI m n‖ ^ 2 := by
        simpa [chanInner_def, dotProduct, mul_comm, hv_norm, vecNormSq_def] using
          norm_sq_chanInner_le_vecNormSq (fun m ↦ hIU m * GAI m n) v
      have := norm_add_le (hAU n) (∑ m : Fin M, v m * (hIU m * GAI m n))
      have hsq : ‖hAU n + ∑ m : Fin M, v m * (hIU m * GAI m n)‖ ^ 2 ≤
          2 * ‖hAU n‖ ^ 2 + 2 * ‖∑ m : Fin M, v m * (hIU m * GAI m n)‖ ^ 2 := by
        nlinarith [sq_nonneg (‖hAU n‖ - ‖∑ m : Fin M, v m * (hIU m * GAI m n)‖),
          norm_nonneg (hAU n + ∑ m : Fin M, v m * (hIU m * GAI m n))]
      linarith
    rw [vecNormSq_def, vecNormSq_def]
    calc ∑ n : Fin N, ‖effectiveChannel hAU hIU GAI v n‖ ^ 2
        ≤ ∑ n : Fin N, (2 * ‖hAU n‖ ^ 2 + 2 * (M : ℝ) * ∑ m : Fin M, ‖hIU m * GAI m n‖ ^ 2) :=
          Finset.sum_le_sum fun n _ ↦ hterm n
      _ = 2 * ∑ n : Fin N, ‖hAU n‖ ^ 2 +
            2 * (M : ℝ) * ∑ m : Fin M, ∑ n : Fin N, ‖hIU m * GAI m n‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  let B1 := 2 * vecNormSq hAU1 + 2 * (M : ℝ) * ∑ m : Fin M, ∑ n : Fin N, ‖hIU1 m * GAI m n‖ ^ 2
  let B2 := 2 * vecNormSq hAU2 + 2 * (M : ℝ) * ∑ m : Fin M, ∑ n : Fin N, ‖hIU2 m * GAI m n‖ ^ 2
  have hB1 : 0 ≤ B1 := by dsimp only [B1]; have := vecNormSq_nonneg hAU1; positivity
  have hB2 : 0 ≤ B2 := by dsimp only [B2]; have := vecNormSq_nonneg hAU2; positivity
  have hbdd : BddAbove S_tdma := by
    refine ⟨(1 / 2) * Real.logb 2 (1 + P * B1 / ((1 / 2) * σn_sq)) +
        (1 / 2) * Real.logb 2 (1 + P * B2 / ((1 / 2) * σn_sq)), ?_⟩
    rintro r ⟨v1, v2, w1, w2, ⟨hv1, hv2, hw⟩, rfl⟩
    have hrate : ∀ (hAU : Fin N → ℂ) (hIU : Fin M → ℂ) (v : Fin M → ℂ) (w : Fin N → ℂ) (B : ℝ),
        vecNormSq w ≤ P → 0 ≤ B → vecNormSq (effectiveChannel hAU hIU GAI v) ≤ B →
        tdmaUserRate (effectiveChannel hAU hIU GAI v) w σh_sq σn_sq ≤
          (1 / 2) * Real.logb 2 (1 + P * B / ((1 / 2) * σn_sq)) := fun hAU hIU v w B hwp hB hch ↦ by
      rw [tdmaUserRate_def]; have hw_nn := vecNormSq_nonneg w
      have hden2 : 0 < (1 / 2) * σn_sq := by positivity
      have hnum : ‖chanInner (effectiveChannel hAU hIU GAI v) w‖ ^ 2 ≤ P * B :=
        (norm_sq_chanInner_le_mrtBeamformer _ w hwp).trans (mul_le_mul_of_nonneg_left hch hP)
      have hfrac : ‖chanInner (effectiveChannel hAU hIU GAI v) w‖ ^ 2 /
          ((1 / 2) * σh_sq * vecNormSq w + (1 / 2) * σn_sq) ≤ P * B / ((1 / 2) * σn_sq) :=
        div_le_div₀ (by positivity) hnum hden2 (by nlinarith)
      have hden1 : 0 < (1 / 2) * σh_sq * vecNormSq w + (1 / 2) * σn_sq := by positivity
      exact mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)) (by norm_num)
    rw [tdmaSumRate_def]; exact add_le_add
      (hrate hAU1 hIU1 v1 w1 B1 (by linarith [vecNormSq_nonneg w2]) hB1 (hchan _ _ _ hv1))
      (hrate hAU2 hIU2 v2 w2 B2 (by linarith [vecNormSq_nonneg w1]) hB2 (hchan _ _ _ hv2))
  exact csSup_le_csSup hbdd hne hsub

/-- **Strict TDMA-over-FDMA gap witness**: on `M = 1, N = 1, P = 2, σh_sq = 0, σn_sq = 1,
hAU1 = ![1], hAU2 = ![-1], hIU1 = hIU2 = ![1], GAI = 1`, TDMA achieves `(1/2) * log2 81`,
strictly exceeding every FDMA-feasible sum rate (`≤ (1/2) * log2 33`). -/
theorem tdma_strictly_beats_fdma_witness :
    let hAU1 : Fin 1 → ℂ := ![1]; let hAU2 : Fin 1 → ℂ := ![-1]
    let hIU1 : Fin 1 → ℂ := ![1]; let hIU2 : Fin 1 → ℂ := ![1]
    let GAI : Matrix (Fin 1) (Fin 1) ℂ := 1
    let v1T : Fin 1 → ℂ := ![1]; let v2T : Fin 1 → ℂ := ![-1]
    let w1T : Fin 1 → ℂ := ![1]; let w2T : Fin 1 → ℂ := ![1]
    IsTdmaFeasible 2 v1T v2T w1T w2T ∧
      ∀ (v : Fin 1 → ℂ) (w1 w2 : Fin 1 → ℂ), IsFdmaFeasible 2 v w1 w2 →
        fdmaSumRate (effectiveChannel hAU1 hIU1 GAI v) (effectiveChannel hAU2 hIU2 GAI v)
            w1 w2 0 1 <
          tdmaSumRate (effectiveChannel hAU1 hIU1 GAI v1T) (effectiveChannel hAU2 hIU2 GAI v2T)
            w1T w2T 0 1 := by
  intro hAU1 hAU2 hIU1 hIU2 GAI v1T v2T w1T w2T
  have hfeasT : IsTdmaFeasible 2 v1T v2T w1T w2T :=
    ⟨(mem_continuousPhaseVec_iff v1T).mpr fun m ↦ by fin_cases m; simp [v1T],
      (mem_continuousPhaseVec_iff v2T).mpr fun m ↦ by fin_cases m; simp [v2T],
      by simp [w1T, w2T, vecNormSq_def]; norm_num⟩
  have htdma_val : tdmaSumRate (effectiveChannel hAU1 hIU1 GAI v1T)
      (effectiveChannel hAU2 hIU2 GAI v2T) w1T w2T 0 1 = (1 / 2 : ℝ) * Real.logb 2 81 := by
    have hc1 : chanInner (effectiveChannel hAU1 hIU1 GAI v1T) w1T = 2 := by
      simp [chanInner_def, dotProduct, effectiveChannel_apply, hAU1, hIU1, GAI, v1T, w1T]; norm_num
    have hc2 : chanInner (effectiveChannel hAU2 hIU2 GAI v2T) w2T = -2 := by
      simp [chanInner_def, dotProduct, effectiveChannel_apply, hAU2, hIU2, GAI, v2T, w2T]; norm_num
    rw [tdmaSumRate_def, tdmaUserRate_def, tdmaUserRate_def, hc1, hc2]
    have hlog : Real.logb 2 9 + Real.logb 2 9 = Real.logb 2 81 := by
      rw [← Real.logb_mul (by norm_num) (by norm_num)]; norm_num
    norm_num; linarith
  refine ⟨hfeasT, fun v w1 w2 hfeasF ↦ ?_⟩
  rcases (isFdmaFeasible_iff 2 v w1 w2).mp hfeasF with ⟨hv, hw⟩
  have hv0 : ‖v 0‖ = 1 := (mem_continuousPhaseVec_iff v).mp hv 0
  have hv_normSq : (v 0).re ^ 2 + (v 0).im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hv0, one_pow]
  set p1 := vecNormSq w1; set p2 := vecNormSq w2
  set g1 := vecNormSq (effectiveChannel hAU1 hIU1 GAI v)
  set g2 := vecNormSq (effectiveChannel hAU2 hIU2 GAI v)
  have hp1 : 0 ≤ p1 := vecNormSq_nonneg w1; have hp2 : 0 ≤ p2 := vecNormSq_nonneg w2
  have hg1_eq : g1 = 2 + 2 * (v 0).re := by
    simp only [g1, vecNormSq_def, Fin.sum_univ_one, effectiveChannel_apply, hAU1, hIU1, GAI,
      Matrix.one_apply, ↓reduceIte, Matrix.cons_val_zero, mul_one, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    nlinarith [hv_normSq]
  have hg2_eq : g2 = 2 - 2 * (v 0).re := by
    simp only [g2, vecNormSq_def, Fin.sum_univ_one, effectiveChannel_apply, hAU2, hIU2, GAI,
      Matrix.one_apply, ↓reduceIte, Matrix.cons_val_zero, mul_one, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im]
    nlinarith [hv_normSq]
  have hg1_nn : 0 ≤ g1 := vecNormSq_nonneg _; have hg2_nn : 0 ≤ g2 := vecNormSq_nonneg _
  have hg_sum : g1 + g2 = 4 := by linarith [hg1_eq, hg2_eq]
  have hg_prod : g1 * g2 ≤ 4 := by rw [hg1_eq, hg2_eq]; nlinarith [sq_nonneg (v 0).re]
  have hp_prod : p1 * p2 ≤ 1 := by nlinarith [sq_nonneg (p1 - p2)]
  have hprod_le : (1 + 2 * (g1 * p1)) * (1 + 2 * (g2 * p2)) ≤ 33 := by
    have : g1 * p1 + g2 * p2 ≤ 8 := by nlinarith
    have : 4 * (g1 * g2) * (p1 * p2) ≤ 16 := by
      have := mul_nonneg hg1_nn hg2_nn; have := mul_nonneg hp1 hp2; nlinarith
    nlinarith
  have hc1 : ‖chanInner (effectiveChannel hAU1 hIU1 GAI v) w1‖ ^ 2 ≤ g1 * p1 := by
    simpa [mul_comm] using norm_sq_chanInner_le_vecNormSq (effectiveChannel hAU1 hIU1 GAI v) w1
  have hc2 : ‖chanInner (effectiveChannel hAU2 hIU2 GAI v) w2‖ ^ 2 ≤ g2 * p2 := by
    simpa [mul_comm] using norm_sq_chanInner_le_vecNormSq (effectiveChannel hAU2 hIU2 GAI v) w2
  have ha1 : 0 < 1 + 2 * ‖chanInner (effectiveChannel hAU1 hIU1 GAI v) w1‖ ^ 2 := by positivity
  have ha2 : 0 < 1 + 2 * ‖chanInner (effectiveChannel hAU2 hIU2 GAI v) w2‖ ^ 2 := by positivity
  have hfdma_eq : fdmaSumRate (effectiveChannel hAU1 hIU1 GAI v)
      (effectiveChannel hAU2 hIU2 GAI v) w1 w2 0 1 = (1 / 2 : ℝ) * Real.logb 2
        ((1 + 2 * ‖chanInner (effectiveChannel hAU1 hIU1 GAI v) w1‖ ^ 2) *
          (1 + 2 * ‖chanInner (effectiveChannel hAU2 hIU2 GAI v) w2‖ ^ 2)) := by
    rw [fdmaSumRate_def, fdmaUserRate_def, fdmaUserRate_def, Real.logb_mul ha1.ne' ha2.ne']
    norm_num; ring_nf
  have hprod_bound : (1 + 2 * ‖chanInner (effectiveChannel hAU1 hIU1 GAI v) w1‖ ^ 2) *
      (1 + 2 * ‖chanInner (effectiveChannel hAU2 hIU2 GAI v) w2‖ ^ 2) ≤ 33 :=
    (mul_le_mul (by linarith) (by linarith) ha2.le (by positivity)).trans hprod_le
  rw [hfdma_eq, htdma_val]
  exact mul_lt_mul_of_pos_left
    (Real.logb_lt_logb one_lt_two (mul_pos ha1 ha2) (lt_of_le_of_lt hprod_bound (by norm_num)))
    (by norm_num)

end Papers.arxiv_2203_03004
