module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoshu Zeng, Roger Ghanem, "Projection
   pursuit adaptation on polynomial chaos expansions", arXiv:2211.13420,
   https://arxiv.org/abs/2211.13420, DOI: https://doi.org/10.1016/j.cma.2022.115845. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13420.IsoprobabilisticAndConvergence

/-!
# Analytical Benchmark Models (`arXiv:2211.13420`, Section 4)

Formalization of the physical and engineering benchmark parameterizations in Section 4
("Applications", lines 569–925) of Xiaoshu Zeng and Roger Ghanem, *Projection pursuit adaptation
on polynomial chaos expansions* (`arXiv:2211.13420`, `PPA.tex`):

## Main declarations

1. **Borehole water-flow model (Section 4.1, `\eqref{eq:borehole}`, Table `\ref{tab:borehole}`,
   lines 571–704)**:
   - `Papers.«arxiv-2211.13420».boreholeRw`, `Papers.«arxiv-2211.13420».boreholeFlow`,
     `Papers.«arxiv-2211.13420».boreholeDomain`,
     `Papers.«arxiv-2211.13420».isOpen_boreholeDomain`,
     `Papers.«arxiv-2211.13420».boreholeFlow_eq_simplified`,
     `Papers.«arxiv-2211.13420».boreholeFlow_pos`: analytical flow formula, open physical domain,
     algebraic simplification, and strict positivity.
   - `Papers.«arxiv-2211.13420».strictMono_boreholeFlow_Hu`,
     `Papers.«arxiv-2211.13420».strictAnti_boreholeFlow_Hl`,
     `Papers.«arxiv-2211.13420».strictAntiOn_boreholeFlow_L`,
     `Papers.«arxiv-2211.13420».strictAntiOn_boreholeFlow_r`,
     `Papers.«arxiv-2211.13420».strictMonoOn_boreholeFlow_Kw`,
     `Papers.«arxiv-2211.13420».strictMonoOn_boreholeFlow_Tl`,
     `Papers.«arxiv-2211.13420».strictMonoOn_boreholeFlow_Tu`,
     `Papers.«arxiv-2211.13420».contDiffOn_boreholeFlow`: strict monotonicity/antitonicity in all
     7 inputs and $C^\infty$ smoothness on `boreholeDomain`.
   - `Papers.«arxiv-2211.13420».boreholeMarginal`,
     `Papers.«arxiv-2211.13420».boreholeGaussianTransform`,
     `Papers.«arxiv-2211.13420».map_boreholeGaussianTransform`,
     `Papers.«arxiv-2211.13420».boreholeGaussianTransform_bounds`,
     `Papers.«arxiv-2211.13420».boreholeGaussianTransform_zero_mem_domain_and_pos`: Table 1
     isoprobabilistic pushforward and physical head ordering `Hl < Hu`.
2. **Space structure 24D parameter model (Section 4.2, Table `\ref{tab2}`, lines 746–768)**:
   - `Papers.«arxiv-2211.13420».spaceStructureMeans`,
     `Papers.«arxiv-2211.13420».spaceStructureCVs`,
     `Papers.«arxiv-2211.13420».spaceStructure_component_counts`,
     `Papers.«arxiv-2211.13420».spaceStructureGaussianTransform`,
     `Papers.«arxiv-2211.13420».map_spaceStructureGaussianTransform`,
     `Papers.«arxiv-2211.13420».pilotQuadraturePoints`,
     `Papers.«arxiv-2211.13420».pilotQuadraturePoints_spaceStructure`: 24-dimensional lognormal
     transformation with verified component counts, means, variances, and level-1 quadrature
     count (`49`).

## Source correspondence

From `PPA.tex` (compiled text before `\end{document}`):
- Section 4.1 (`\label{sec:application}`, `\eqref{eq:borehole}`, Table `\ref{tab:borehole}`,
  lines 571–704): `boreholeRw`, `boreholeFlow`, `boreholeDomain`, `boreholeFlow_eq_simplified`,
  `boreholeFlow_pos`, monotonicity lemmas, `contDiffOn_boreholeFlow`,
  `borehole_head_lt_of_mem_Icc`, `boreholeGaussianTransform`.
- Section 4.2 (Table `\ref{tab2}`, lines 746–768): `spaceStructureMeans`, `spaceStructureCVs`,
  `spaceStructure_component_counts`, `spaceStructureGaussianTransform`,
  `map_spaceStructureGaussianTransform`, `pilotQuadraturePoints`,
  `pilotQuadraturePoints_spaceStructure`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2211_13420

/-! ### 1. Borehole model (Section 4.1, `\eqref{eq:borehole}` and Table `\ref{tab:borehole}`) -/

section BoreholeModel

/-- Reference borehole radius `r_w = 0.1` (m). -/
def boreholeRw : ℝ := 1 / 10

/-- Definitional value of `boreholeRw`. -/
lemma boreholeRw_def : boreholeRw = 1 / 10 := rfl

/-- Borehole water flow rate model `f(rw, r, Tu, Hu, Tl, Hl, L, Kw)`. -/
def boreholeFlow (rw r Tu Hu Tl Hl L Kw : ℝ) : ℝ :=
  (2 * π * Tu * (Hu - Hl)) /
    (Real.log (r / rw) * (1 + (2 * L * Tu) / (Real.log (r / rw) * rw ^ 2 * Kw) + Tu / Tl))

/-- Definitional expansion of `boreholeFlow`. -/
lemma boreholeFlow_def (rw r Tu Hu Tl Hl L Kw : ℝ) :
    boreholeFlow rw r Tu Hu Tl Hl L Kw =
      (2 * π * Tu * (Hu - Hl)) /
        (Real.log (r / rw) * (1 + (2 * L * Tu) / (Real.log (r / rw) * rw ^ 2 * Kw) + Tu / Tl)) :=
  rfl

/-- Open physical domain `{p : Fin 7 → ℝ | rw < p 0 ∧ 0 < p 1 ∧ 0 < p 3 ∧ 0 < p 5 ∧ 0 < p 6}` for
the 7 randomized borehole parameters `(r, Tu, Hu, Tl, Hl, L, Kw)`. -/
def boreholeDomain (rw : ℝ) : Set (Fin 7 → ℝ) :=
  {p : Fin 7 → ℝ | rw < p 0 ∧ 0 < p 1 ∧ 0 < p 3 ∧ 0 < p 5 ∧ 0 < p 6}

/-- Definitional characterization of `boreholeDomain`. -/
lemma boreholeDomain_def (rw : ℝ) :
    boreholeDomain rw =
      {p : Fin 7 → ℝ | rw < p 0 ∧ 0 < p 1 ∧ 0 < p 3 ∧ 0 < p 5 ∧ 0 < p 6} := rfl

/-- Membership characterization for `boreholeDomain`. -/
@[simp, grind =]
lemma mem_boreholeDomain_iff {rw : ℝ} {p : Fin 7 → ℝ} :
    p ∈ boreholeDomain rw ↔ rw < p 0 ∧ 0 < p 1 ∧ 0 < p 3 ∧ 0 < p 5 ∧ 0 < p 6 := Iff.rfl

/-- The physical domain `boreholeDomain rw` is open in `Fin 7 → ℝ`. -/
theorem isOpen_boreholeDomain (rw : ℝ) : IsOpen (boreholeDomain rw) := by
  have h0 : IsOpen {p : Fin 7 → ℝ | rw < p 0} := isOpen_lt continuous_const (continuous_apply 0)
  have h1 : IsOpen {p : Fin 7 → ℝ | 0 < p 1} := isOpen_lt continuous_const (continuous_apply 1)
  have h3 : IsOpen {p : Fin 7 → ℝ | 0 < p 3} := isOpen_lt continuous_const (continuous_apply 3)
  have h5 : IsOpen {p : Fin 7 → ℝ | 0 < p 5} := isOpen_lt continuous_const (continuous_apply 5)
  have h6 : IsOpen {p : Fin 7 → ℝ | 0 < p 6} := isOpen_lt continuous_const (continuous_apply 6)
  simpa only [boreholeDomain, Set.ofPred_and] using
    h0.inter (h1.inter (h3.inter (h5.inter h6)))

private lemma log_div_pos_of_lt {rw r : ℝ} (hrw : 0 < rw) (hr : rw < r) :
    0 < Real.log (r / rw) :=
  Real.log_pos ((one_lt_div hrw).mpr hr)

private lemma boreholeFlow_denom_simplify {rw r Tu Tl L Kw : ℝ} (hrw : 0 < rw) (hr : rw < r) :
    Real.log (r / rw) * (1 + (2 * L * Tu) / (Real.log (r / rw) * rw ^ 2 * Kw) + Tu / Tl) =
      Real.log (r / rw) * (1 + Tu / Tl) + (2 * L * Tu) / (rw ^ 2 * Kw) := by
  have hlog : Real.log (r / rw) ≠ 0 := (log_div_pos_of_lt hrw hr).ne'
  rw [mul_add, mul_add, mul_div_assoc', mul_assoc (Real.log (r / rw)) (rw ^ 2) Kw,
    mul_div_mul_left _ _ hlog]
  ring

private lemma boreholeFlow_simplified_denom_pos {rw r Tu Tl L Kw : ℝ}
    (hrw : 0 < rw) (hr : rw < r) (hTu : 0 < Tu) (hTl : 0 < Tl) (hL : 0 < L) (hKw : 0 < Kw) :
    0 < Real.log (r / rw) * (1 + Tu / Tl) + (2 * L * Tu) / (rw ^ 2 * Kw) := by
  have hlog : 0 < Real.log (r / rw) := log_div_pos_of_lt hrw hr
  have h1 : 0 < 1 + Tu / Tl := by positivity
  have h2 : 0 < (2 * L * Tu) / (rw ^ 2 * Kw) := by positivity
  linarith [mul_pos hlog h1]

/-- Simplified algebraic form of `boreholeFlow` on the physical domain `0 < rw`, `rw < r`. -/
theorem boreholeFlow_eq_simplified {rw r Tu Hu Tl Hl L Kw : ℝ} (hrw : 0 < rw) (hr : rw < r) :
    boreholeFlow rw r Tu Hu Tl Hl L Kw =
      (2 * π * Tu * (Hu - Hl)) /
        (Real.log (r / rw) * (1 + Tu / Tl) + (2 * L * Tu) / (rw ^ 2 * Kw)) := by
  rw [boreholeFlow_def, boreholeFlow_denom_simplify hrw hr]

/-- Positivity of `boreholeFlow` on the physical domain when `Hl < Hu`. -/
theorem boreholeFlow_pos {rw r Tu Hu Tl Hl L Kw : ℝ}
    (hrw : 0 < rw) (hr : rw < r) (hTu : 0 < Tu) (hH : Hl < Hu) (hTl : 0 < Tl)
    (hL : 0 < L) (hKw : 0 < Kw) :
    0 < boreholeFlow rw r Tu Hu Tl Hl L Kw := by
  rw [boreholeFlow_eq_simplified hrw hr]
  have hnum : 0 < 2 * π * Tu * (Hu - Hl) := by
    have hdiff : 0 < Hu - Hl := sub_pos.mpr hH
    positivity
  exact div_pos hnum (boreholeFlow_simplified_denom_pos hrw hr hTu hTl hL hKw)

/-- `boreholeFlow` is strictly increasing in the upper potentiometric head `Hu`. -/
theorem strictMono_boreholeFlow_Hu {rw r Tu Tl Hl L Kw : ℝ}
    (hrw : 0 < rw) (hr : rw < r) (hTu : 0 < Tu) (hTl : 0 < Tl) (hL : 0 < L) (hKw : 0 < Kw) :
    StrictMono fun Hu ↦ boreholeFlow rw r Tu Hu Tl Hl L Kw := by
  intro Hu₁ Hu₂ hHu
  dsimp only
  rw [boreholeFlow_eq_simplified hrw hr, boreholeFlow_eq_simplified hrw hr]
  refine div_lt_div_of_pos_right ?_ (boreholeFlow_simplified_denom_pos hrw hr hTu hTl hL hKw)
  have hc : 0 < 2 * π * Tu := by positivity
  nlinarith

/-- `boreholeFlow` is strictly decreasing in the lower potentiometric head `Hl`. -/
theorem strictAnti_boreholeFlow_Hl {rw r Tu Hu Tl L Kw : ℝ}
    (hrw : 0 < rw) (hr : rw < r) (hTu : 0 < Tu) (hTl : 0 < Tl) (hL : 0 < L) (hKw : 0 < Kw) :
    StrictAnti fun Hl ↦ boreholeFlow rw r Tu Hu Tl Hl L Kw := by
  intro Hl₁ Hl₂ hHl
  dsimp only
  rw [boreholeFlow_eq_simplified hrw hr, boreholeFlow_eq_simplified hrw hr]
  refine div_lt_div_of_pos_right ?_ (boreholeFlow_simplified_denom_pos hrw hr hTu hTl hL hKw)
  have hc : 0 < 2 * π * Tu := by positivity
  nlinarith

/-- `boreholeFlow` is strictly decreasing in the borehole length `L` on `(0, ∞)`. -/
theorem strictAntiOn_boreholeFlow_L {rw r Tu Hu Tl Hl Kw : ℝ}
    (hrw : 0 < rw) (hr : rw < r) (hTu : 0 < Tu) (hH : Hl < Hu) (hTl : 0 < Tl) (hKw : 0 < Kw) :
    StrictAntiOn (fun L ↦ boreholeFlow rw r Tu Hu Tl Hl L Kw) (Ioi 0) := by
  intro L₁ hL₁ L₂ hL₂ hL
  dsimp only
  rw [boreholeFlow_eq_simplified hrw hr, boreholeFlow_eq_simplified hrw hr]
  have hnum : 0 < 2 * π * Tu * (Hu - Hl) := by
    have hdiff : 0 < Hu - Hl := sub_pos.mpr hH
    positivity
  have hden₁ : 0 < Real.log (r / rw) * (1 + Tu / Tl) + (2 * L₁ * Tu) / (rw ^ 2 * Kw) :=
    boreholeFlow_simplified_denom_pos hrw hr hTu hTl hL₁ hKw
  refine div_lt_div_of_pos_left hnum hden₁ ?_
  have hrwKw : 0 < rw ^ 2 * Kw := by positivity
  gcongr

/-- `boreholeFlow` is strictly decreasing in the radius of influence `r` on `(rw, ∞)`. -/
theorem strictAntiOn_boreholeFlow_r {rw Tu Hu Tl Hl L Kw : ℝ}
    (hrw : 0 < rw) (hTu : 0 < Tu) (hH : Hl < Hu) (hTl : 0 < Tl) (hL : 0 < L) (hKw : 0 < Kw) :
    StrictAntiOn (fun r ↦ boreholeFlow rw r Tu Hu Tl Hl L Kw) (Ioi rw) := by
  intro r₁ hr₁ r₂ hr₂ hr
  dsimp only
  rw [boreholeFlow_eq_simplified hrw hr₁, boreholeFlow_eq_simplified hrw hr₂]
  have hnum : 0 < 2 * π * Tu * (Hu - Hl) := by
    have hdiff : 0 < Hu - Hl := sub_pos.mpr hH
    positivity
  have hden₁ : 0 < Real.log (r₁ / rw) * (1 + Tu / Tl) + (2 * L * Tu) / (rw ^ 2 * Kw) :=
    boreholeFlow_simplified_denom_pos hrw hr₁ hTu hTl hL hKw
  refine div_lt_div_of_pos_left hnum hden₁ ?_
  have hlog : Real.log (r₁ / rw) < Real.log (r₂ / rw) :=
    Real.log_lt_log (div_pos (hrw.trans hr₁) hrw) (div_lt_div_of_pos_right hr hrw)
  have hfac : 0 < 1 + Tu / Tl := by positivity
  linarith [mul_lt_mul_of_pos_right hlog hfac]

/-- `boreholeFlow` is strictly increasing in the hydraulic conductivity `Kw` on `(0, ∞)`. -/
theorem strictMonoOn_boreholeFlow_Kw {rw r Tu Hu Tl Hl L : ℝ}
    (hrw : 0 < rw) (hr : rw < r) (hTu : 0 < Tu) (hH : Hl < Hu) (hTl : 0 < Tl) (hL : 0 < L) :
    StrictMonoOn (fun Kw ↦ boreholeFlow rw r Tu Hu Tl Hl L Kw) (Ioi 0) := by
  intro Kw₁ hKw₁ Kw₂ hKw₂ hKw
  dsimp only
  rw [boreholeFlow_eq_simplified hrw hr, boreholeFlow_eq_simplified hrw hr]
  have hnum : 0 < 2 * π * Tu * (Hu - Hl) := by
    have hdiff : 0 < Hu - Hl := sub_pos.mpr hH
    positivity
  have hden₂ : 0 < Real.log (r / rw) * (1 + Tu / Tl) + (2 * L * Tu) / (rw ^ 2 * Kw₂) :=
    boreholeFlow_simplified_denom_pos hrw hr hTu hTl hL hKw₂
  refine div_lt_div_of_pos_left hnum hden₂ ?_
  have h2LTu : 0 < 2 * L * Tu := by positivity
  have hKw₁_pos : 0 < Kw₁ := hKw₁
  have hsub : (2 * L * Tu) / (rw ^ 2 * Kw₂) < (2 * L * Tu) / (rw ^ 2 * Kw₁) :=
    div_lt_div_of_pos_left h2LTu (by positivity) (by gcongr)
  linarith

/-- `boreholeFlow` is strictly increasing in the lower-aquifer transmissivity `Tl` on `(0, ∞)`. -/
theorem strictMonoOn_boreholeFlow_Tl {rw r Tu Hu Hl L Kw : ℝ}
    (hrw : 0 < rw) (hr : rw < r) (hTu : 0 < Tu) (hH : Hl < Hu) (hL : 0 < L) (hKw : 0 < Kw) :
    StrictMonoOn (fun Tl ↦ boreholeFlow rw r Tu Hu Tl Hl L Kw) (Ioi 0) := by
  intro Tl₁ hTl₁ Tl₂ hTl₂ hTl
  dsimp only
  rw [boreholeFlow_eq_simplified hrw hr, boreholeFlow_eq_simplified hrw hr]
  have hnum : 0 < 2 * π * Tu * (Hu - Hl) := by
    have hdiff : 0 < Hu - Hl := sub_pos.mpr hH
    positivity
  have hden₂ : 0 < Real.log (r / rw) * (1 + Tu / Tl₂) + (2 * L * Tu) / (rw ^ 2 * Kw) :=
    boreholeFlow_simplified_denom_pos hrw hr hTu hTl₂ hL hKw
  refine div_lt_div_of_pos_left hnum hden₂ ?_
  have hlog : 0 < Real.log (r / rw) := log_div_pos_of_lt hrw hr
  have hdiv : Tu / Tl₂ < Tu / Tl₁ := div_lt_div_of_pos_left hTu hTl₁ hTl
  linarith [mul_lt_mul_of_pos_left (add_lt_add_left hdiv 1) hlog]

/-- `boreholeFlow` is strictly increasing in the upper-aquifer transmissivity `Tu` on `(0, ∞)`. -/
theorem strictMonoOn_boreholeFlow_Tu {rw r Hu Tl Hl L Kw : ℝ}
    (hrw : 0 < rw) (hr : rw < r) (hH : Hl < Hu) (hTl : 0 < Tl) (hL : 0 < L) (hKw : 0 < Kw) :
    StrictMonoOn (fun Tu ↦ boreholeFlow rw r Tu Hu Tl Hl L Kw) (Ioi 0) := by
  have hrewrite : ∀ {Tu : ℝ}, 0 < Tu →
      boreholeFlow rw r Tu Hu Tl Hl L Kw =
        (2 * π * (Hu - Hl)) /
          (Real.log (r / rw) * (1 / Tu + 1 / Tl) + (2 * L) / (rw ^ 2 * Kw)) := by
    intro Tu hTu
    rw [boreholeFlow_eq_simplified hrw hr]
    have hTu_ne : Tu ≠ 0 := hTu.ne'
    have hlog_ne : Real.log (r / rw) ≠ 0 := (log_div_pos_of_lt hrw hr).ne'
    have hTl_ne : Tl ≠ 0 := hTl.ne'
    have hrwKw_ne : rw ^ 2 * Kw ≠ 0 := (by positivity : 0 < rw ^ 2 * Kw).ne'
    have hden_ne : Real.log (r / rw) * (1 / Tu + 1 / Tl) + (2 * L) / (rw ^ 2 * Kw) ≠ 0 := by
      have hlog : 0 < Real.log (r / rw) := log_div_pos_of_lt hrw hr
      positivity
    have hden_orig_ne :
        Real.log (r / rw) * (1 + Tu / Tl) + (2 * L * Tu) / (rw ^ 2 * Kw) ≠ 0 :=
      (boreholeFlow_simplified_denom_pos hrw hr hTu hTl hL hKw).ne'
    rw [div_eq_div_iff hden_orig_ne hden_ne]
    field_simp
  intro Tu₁ hTu₁ Tu₂ hTu₂ hTu
  dsimp only
  rw [hrewrite hTu₁, hrewrite hTu₂]
  have hnum : 0 < 2 * π * (Hu - Hl) := by
    have hdiff : 0 < Hu - Hl := sub_pos.mpr hH
    positivity
  have hlog : 0 < Real.log (r / rw) := log_div_pos_of_lt hrw hr
  have hTu₂_pos : 0 < Tu₂ := hTu₂
  have hden₂ : 0 < Real.log (r / rw) * (1 / Tu₂ + 1 / Tl) + (2 * L) / (rw ^ 2 * Kw) := by
    positivity
  refine div_lt_div_of_pos_left hnum hden₂ ?_
  have hdiv : 1 / Tu₂ < 1 / Tu₁ := one_div_lt_one_div_of_lt hTu₁ hTu
  linarith [mul_lt_mul_of_pos_left (add_lt_add_right hdiv (1 / Tl)) hlog]

/-- Smoothness (`C^∞`) of the borehole flow model on the open physical domain `boreholeDomain rw`
when `0 < rw`. -/
theorem contDiffOn_boreholeFlow {rw : ℝ} (hrw : 0 < rw) :
    ContDiffOn ℝ ⊤
      (fun p : Fin 7 → ℝ ↦ boreholeFlow rw (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6))
      (boreholeDomain rw) := by
  have hp : ∀ i : Fin 7, ContDiffOn ℝ ⊤ (fun p : Fin 7 → ℝ ↦ p i) (boreholeDomain rw) :=
    fun i ↦ contDiffOn_apply ℝ (fun _ : Fin 7 ↦ ℝ) i (boreholeDomain rw)
  have hnum : ContDiffOn ℝ ⊤
      (fun p : Fin 7 → ℝ ↦ 2 * π * p 1 * (p 2 - p 4)) (boreholeDomain rw) :=
    ((contDiffOn_const.mul (hp 1)).mul ((hp 2).sub (hp 4)))
  have hlog_arg : ContDiffOn ℝ ⊤ (fun p : Fin 7 → ℝ ↦ p 0 / rw) (boreholeDomain rw) :=
    (hp 0).div_const rw
  have hlog_ne : ∀ p ∈ boreholeDomain rw, p 0 / rw ≠ 0 := fun p hp ↦
    (div_pos (hrw.trans hp.1) hrw).ne'
  have hlog : ContDiffOn ℝ ⊤ (fun p : Fin 7 → ℝ ↦ Real.log (p 0 / rw)) (boreholeDomain rw) :=
    hlog_arg.log hlog_ne
  have hsub_den : ContDiffOn ℝ ⊤
      (fun p : Fin 7 → ℝ ↦ Real.log (p 0 / rw) * rw ^ 2 * p 6) (boreholeDomain rw) :=
    (hlog.mul contDiffOn_const).mul (hp 6)
  have hsub_den_ne : ∀ p ∈ boreholeDomain rw,
      Real.log (p 0 / rw) * rw ^ 2 * p 6 ≠ 0 := fun p hp ↦ by
    have h1 : 0 < Real.log (p 0 / rw) := log_div_pos_of_lt hrw hp.1
    have h6 : 0 < p 6 := hp.2.2.2.2
    positivity
  have hterm1 : ContDiffOn ℝ ⊤
      (fun p : Fin 7 → ℝ ↦ (2 * p 5 * p 1) / (Real.log (p 0 / rw) * rw ^ 2 * p 6))
      (boreholeDomain rw) :=
    ((contDiffOn_const.mul (hp 5)).mul (hp 1)).div hsub_den hsub_den_ne
  have hterm2 : ContDiffOn ℝ ⊤ (fun p : Fin 7 → ℝ ↦ p 1 / p 3) (boreholeDomain rw) :=
    (hp 1).div (hp 3) fun p hp ↦ hp.2.2.1.ne'
  have hden : ContDiffOn ℝ ⊤
      (fun p : Fin 7 → ℝ ↦
        Real.log (p 0 / rw) * (1 + (2 * p 5 * p 1) / (Real.log (p 0 / rw) * rw ^ 2 * p 6) +
          p 1 / p 3))
      (boreholeDomain rw) :=
    hlog.mul ((contDiffOn_const.add hterm1).add hterm2)
  have hden_ne : ∀ p ∈ boreholeDomain rw,
      Real.log (p 0 / rw) * (1 + (2 * p 5 * p 1) / (Real.log (p 0 / rw) * rw ^ 2 * p 6) +
        p 1 / p 3) ≠ 0 := fun p hp ↦ by
    rw [boreholeFlow_denom_simplify hrw hp.1]
    exact (boreholeFlow_simplified_denom_pos hrw hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
      hp.2.2.2.2).ne'
  simp_rw [boreholeFlow_def]
  exact hnum.div hden hden_ne

/-- Marginal probability measure of the `i`-th randomized borehole parameter. -/
def boreholeMarginal (i : Fin 7) : Measure ℝ :=
  match i with
  | 0 => logNormalMeasure (771 / 100) ⟨(10056 / 10000 : ℝ) ^ 2, sq_nonneg _⟩
  | 1 => uniformMeasure 63070 115600
  | 2 => uniformMeasure 990 1110
  | 3 => uniformMeasure (631 / 10) 116
  | 4 => uniformMeasure 700 820
  | 5 => uniformMeasure 1120 1680
  | 6 => uniformMeasure 9855 12045

/-- Definitional expansion of `boreholeMarginal`. -/
lemma boreholeMarginal_def (i : Fin 7) :
    boreholeMarginal i =
      match i with
      | 0 => logNormalMeasure (771 / 100) ⟨(10056 / 10000 : ℝ) ^ 2, sq_nonneg _⟩
      | 1 => uniformMeasure 63070 115600
      | 2 => uniformMeasure 990 1110
      | 3 => uniformMeasure (631 / 10) 116
      | 4 => uniformMeasure 700 820
      | 5 => uniformMeasure 1120 1680
      | 6 => uniformMeasure 9855 12045 := rfl

@[simp, grind =]
lemma boreholeMarginal_zero :
    boreholeMarginal 0 = logNormalMeasure (771 / 100) ⟨(10056 / 10000 : ℝ) ^ 2, sq_nonneg _⟩ := rfl

@[simp, grind =]
lemma boreholeMarginal_one : boreholeMarginal 1 = uniformMeasure 63070 115600 := rfl

@[simp, grind =]
lemma boreholeMarginal_two : boreholeMarginal 2 = uniformMeasure 990 1110 := rfl

@[simp, grind =]
lemma boreholeMarginal_three : boreholeMarginal 3 = uniformMeasure (631 / 10) 116 := rfl

@[simp, grind =]
lemma boreholeMarginal_four : boreholeMarginal 4 = uniformMeasure 700 820 := rfl

@[simp, grind =]
lemma boreholeMarginal_five : boreholeMarginal 5 = uniformMeasure 1120 1680 := rfl

@[simp, grind =]
lemma boreholeMarginal_six : boreholeMarginal 6 = uniformMeasure 9855 12045 := rfl

/-- Coordinate-wise isoprobabilistic map for the `i`-th randomized borehole parameter. -/
def boreholeCoordTransform (i : Fin 7) (x : ℝ) : ℝ :=
  match i with
  | 0 => normalToLogNormal (771 / 100) (10056 / 10000) x
  | 1 => normalToUniform 63070 115600 x
  | 2 => normalToUniform 990 1110 x
  | 3 => normalToUniform (631 / 10) 116 x
  | 4 => normalToUniform 700 820 x
  | 5 => normalToUniform 1120 1680 x
  | 6 => normalToUniform 9855 12045 x

/-- Definitional expansion of `boreholeCoordTransform`. -/
lemma boreholeCoordTransform_def (i : Fin 7) :
    boreholeCoordTransform i = fun x ↦
      match i with
      | 0 => normalToLogNormal (771 / 100) (10056 / 10000) x
      | 1 => normalToUniform 63070 115600 x
      | 2 => normalToUniform 990 1110 x
      | 3 => normalToUniform (631 / 10) 116 x
      | 4 => normalToUniform 700 820 x
      | 5 => normalToUniform 1120 1680 x
      | 6 => normalToUniform 9855 12045 x := rfl

@[simp, grind =]
lemma boreholeCoordTransform_zero (x : ℝ) :
    boreholeCoordTransform 0 x = normalToLogNormal (771 / 100) (10056 / 10000) x := rfl

@[simp, grind =]
lemma boreholeCoordTransform_one (x : ℝ) :
    boreholeCoordTransform 1 x = normalToUniform 63070 115600 x := rfl

@[simp, grind =]
lemma boreholeCoordTransform_two (x : ℝ) :
    boreholeCoordTransform 2 x = normalToUniform 990 1110 x := rfl

@[simp, grind =]
lemma boreholeCoordTransform_three (x : ℝ) :
    boreholeCoordTransform 3 x = normalToUniform (631 / 10) 116 x := rfl

@[simp, grind =]
lemma boreholeCoordTransform_four (x : ℝ) :
    boreholeCoordTransform 4 x = normalToUniform 700 820 x := rfl

@[simp, grind =]
lemma boreholeCoordTransform_five (x : ℝ) :
    boreholeCoordTransform 5 x = normalToUniform 1120 1680 x := rfl

@[simp, grind =]
lemma boreholeCoordTransform_six (x : ℝ) :
    boreholeCoordTransform 6 x = normalToUniform 9855 12045 x := rfl

/-- Isoprobabilistic map from standard 7-dimensional Gaussian coordinates `ξ : Fin 7 → ℝ` to the
7 borehole parameters `(r, Tu, Hu, Tl, Hl, L, Kw)`. -/
def boreholeGaussianTransform (ξ : Fin 7 → ℝ) (i : Fin 7) : ℝ :=
  boreholeCoordTransform i (ξ i)

/-- Definitional expansion of `boreholeGaussianTransform`. -/
lemma boreholeGaussianTransform_def (ξ : Fin 7 → ℝ) :
    boreholeGaussianTransform ξ = fun i ↦ boreholeCoordTransform i (ξ i) := rfl

@[simp, grind =]
lemma boreholeGaussianTransform_coord (ξ : Fin 7 → ℝ) (i : Fin 7) :
    boreholeGaussianTransform ξ i = boreholeCoordTransform i (ξ i) := rfl

/-- Coordinate-by-coordinate expansion of `boreholeGaussianTransform`. -/
lemma boreholeGaussianTransform_apply (ξ : Fin 7 → ℝ) :
    boreholeGaussianTransform ξ 0 = normalToLogNormal (771 / 100) (10056 / 10000) (ξ 0) ∧
      boreholeGaussianTransform ξ 1 = normalToUniform 63070 115600 (ξ 1) ∧
      boreholeGaussianTransform ξ 2 = normalToUniform 990 1110 (ξ 2) ∧
      boreholeGaussianTransform ξ 3 = normalToUniform (631 / 10) 116 (ξ 3) ∧
      boreholeGaussianTransform ξ 4 = normalToUniform 700 820 (ξ 4) ∧
      boreholeGaussianTransform ξ 5 = normalToUniform 1120 1680 (ξ 5) ∧
      boreholeGaussianTransform ξ 6 = normalToUniform 9855 12045 (ξ 6) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Borel measurability of `boreholeGaussianTransform`. -/
@[fun_prop]
lemma measurable_boreholeGaussianTransform : Measurable boreholeGaussianTransform := by
  refine Measurable.of_eval fun i ↦ ?_
  fin_cases i
  · exact (measurable_normalToLogNormal _ _).comp (measurable_pi_apply 0)
  · exact (measurable_normalToUniform _ _).comp (measurable_pi_apply 1)
  · exact (measurable_normalToUniform _ _).comp (measurable_pi_apply 2)
  · exact (measurable_normalToUniform _ _).comp (measurable_pi_apply 3)
  · exact (measurable_normalToUniform _ _).comp (measurable_pi_apply 4)
  · exact (measurable_normalToUniform _ _).comp (measurable_pi_apply 5)
  · exact (measurable_normalToUniform _ _).comp (measurable_pi_apply 6)

/-- Each coordinate of `boreholeGaussianTransform` under the 7D standard Gaussian product measure
has the marginal law `boreholeMarginal i`. -/
theorem hasLaw_boreholeGaussianTransform_coord (i : Fin 7) :
    HasLaw (fun ξ : Fin 7 → ℝ ↦ boreholeGaussianTransform ξ i) (boreholeMarginal i)
      (Measure.pi fun _ : Fin 7 ↦ gaussianReal 0 1) := by
  have hξ : HasLaw (fun ξ : Fin 7 → ℝ ↦ ξ i) (gaussianReal 0 1)
      (Measure.pi fun _ : Fin 7 ↦ gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : Fin 7 ↦ gaussianReal 0 1) i).hasLaw
  fin_cases i
  · exact hasLaw_normalToLogNormal hξ (771 / 100) (10056 / 10000)
  · exact hasLaw_normalToUniform hξ (by norm_num)
  · exact hasLaw_normalToUniform hξ (by norm_num)
  · exact hasLaw_normalToUniform hξ (by norm_num)
  · exact hasLaw_normalToUniform hξ (by norm_num)
  · exact hasLaw_normalToUniform hξ (by norm_num)
  · exact hasLaw_normalToUniform hξ (by norm_num)

/-- The joint pushforward of the 7D standard Gaussian product measure under
`boreholeGaussianTransform` is the product measure `Measure.pi boreholeMarginal`. -/
theorem map_boreholeGaussianTransform :
    (Measure.pi fun _ : Fin 7 ↦ gaussianReal 0 1).map boreholeGaussianTransform =
      Measure.pi boreholeMarginal := by
  have hmap : ∀ i : Fin 7,
      (gaussianReal 0 1).map (boreholeCoordTransform i) = boreholeMarginal i := fun i ↦ by
    fin_cases i
    · exact map_normalToLogNormal (771 / 100) (10056 / 10000)
    · exact map_normalToUniform (by norm_num)
    · exact map_normalToUniform (by norm_num)
    · exact map_normalToUniform (by norm_num)
    · exact map_normalToUniform (by norm_num)
    · exact map_normalToUniform (by norm_num)
    · exact map_normalToUniform (by norm_num)
  have hmeas : ∀ i : Fin 7, AEMeasurable (boreholeCoordTransform i) (gaussianReal 0 1) :=
    fun i ↦ by
      fin_cases i
      · exact (measurable_normalToLogNormal _ _).aemeasurable
      · exact (measurable_normalToUniform _ _).aemeasurable
      · exact (measurable_normalToUniform _ _).aemeasurable
      · exact (measurable_normalToUniform _ _).aemeasurable
      · exact (measurable_normalToUniform _ _).aemeasurable
      · exact (measurable_normalToUniform _ _).aemeasurable
      · exact (measurable_normalToUniform _ _).aemeasurable
  rw [show boreholeGaussianTransform = fun ξ i ↦ boreholeCoordTransform i (ξ i) from rfl,
    Measure.pi_map_pi hmeas]
  congr 1
  funext i
  exact hmap i

/-- Everywhere on the borehole potentiometric-head boxes `[990, 1110]` and `[700, 820]`, the
lower head `Hl` is strictly below the upper head `Hu`. -/
theorem borehole_head_lt_of_mem_Icc {Hu Hl : ℝ} (hHu : Hu ∈ Icc (990 : ℝ) 1110)
    (hHl : Hl ∈ Icc (700 : ℝ) 820) : Hl < Hu := by
  linarith [hHu.1, hHl.2]

/-- For every 7D standard Gaussian input `ξ`, the transformed lower head is strictly below the
transformed upper head (`Hl < Hu`), and all uniform coordinates lie in their open intervals. -/
theorem boreholeGaussianTransform_bounds (ξ : Fin 7 → ℝ) :
    0 < boreholeGaussianTransform ξ 0 ∧
      boreholeGaussianTransform ξ 1 ∈ Ioo 63070 115600 ∧
      boreholeGaussianTransform ξ 2 ∈ Ioo 990 1110 ∧
      boreholeGaussianTransform ξ 3 ∈ Ioo (631 / 10) 116 ∧
      boreholeGaussianTransform ξ 4 ∈ Ioo 700 820 ∧
      boreholeGaussianTransform ξ 5 ∈ Ioo 1120 1680 ∧
      boreholeGaussianTransform ξ 6 ∈ Ioo 9855 12045 ∧
      boreholeGaussianTransform ξ 4 < boreholeGaussianTransform ξ 2 := by
  have h0 : 0 < boreholeGaussianTransform ξ 0 := normalToLogNormal_pos _ _ _
  have h1 : boreholeGaussianTransform ξ 1 ∈ Ioo 63070 115600 :=
    normalToUniform_mem_Ioo (by norm_num) _
  have h2 : boreholeGaussianTransform ξ 2 ∈ Ioo 990 1110 :=
    normalToUniform_mem_Ioo (by norm_num) _
  have h3 : boreholeGaussianTransform ξ 3 ∈ Ioo (631 / 10) 116 :=
    normalToUniform_mem_Ioo (by norm_num) _
  have h4 : boreholeGaussianTransform ξ 4 ∈ Ioo 700 820 :=
    normalToUniform_mem_Ioo (by norm_num) _
  have h5 : boreholeGaussianTransform ξ 5 ∈ Ioo 1120 1680 :=
    normalToUniform_mem_Ioo (by norm_num) _
  have h6 : boreholeGaussianTransform ξ 6 ∈ Ioo 9855 12045 :=
    normalToUniform_mem_Ioo (by norm_num) _
  exact ⟨h0, h1, h2, h3, h4, h5, h6,
    borehole_head_lt_of_mem_Icc (Ioo_subset_Icc_self h2) (Ioo_subset_Icc_self h4)⟩

/-- Intended-domain witness: at the origin `ξ = 0`, `boreholeGaussianTransform 0` lies inside the
physical domain `boreholeDomain boreholeRw` and yields strictly positive flow. -/
theorem boreholeGaussianTransform_zero_mem_domain_and_pos :
    boreholeGaussianTransform 0 ∈ boreholeDomain boreholeRw ∧
      0 < boreholeFlow boreholeRw
        (boreholeGaussianTransform 0 0) (boreholeGaussianTransform 0 1)
        (boreholeGaussianTransform 0 2) (boreholeGaussianTransform 0 3)
        (boreholeGaussianTransform 0 4) (boreholeGaussianTransform 0 5)
        (boreholeGaussianTransform 0 6) := by
  have hb := boreholeGaussianTransform_bounds 0
  have hrw : 0 < boreholeRw := by rw [boreholeRw_def]; norm_num
  have hr : boreholeRw < boreholeGaussianTransform 0 0 := by
    rw [boreholeRw_def, (boreholeGaussianTransform_apply 0).1, normalToLogNormal_apply]
    simp only [Pi.zero_apply, mul_zero, add_zero]
    have h1 : (1 : ℝ) < Real.exp (771 / 100) := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have hmem : boreholeGaussianTransform 0 ∈ boreholeDomain boreholeRw :=
    ⟨hr, by linarith [hb.2.1.1], by linarith [hb.2.2.2.1.1],
      by linarith [hb.2.2.2.2.2.1.1], by linarith [hb.2.2.2.2.2.2.1.1]⟩
  exact ⟨hmem, boreholeFlow_pos hrw hmem.1 hmem.2.1 hb.2.2.2.2.2.2.2
    hmem.2.2.1 hmem.2.2.2.1 hmem.2.2.2.2⟩

end BoreholeModel

/-! ### 2. Space structure 24D parameter model -/

section SpaceStructureModel

/-- Component means (in psi / lbs/in) of the 24 lognormal structural parameters: 3 upper
components (`1.6 × 10^7`), 3 mounting pedestals (`5.7 × 10^7`), and 18 lower components
(`14 × 1.0 × 10^7`, `2 × 9.76 × 10^7`, `1 × 2.93 × 10^7`, `1 × 8829`). -/
def spaceStructureMeans (i : Fin 24) : ℝ :=
  if i.val < 3 then 16000000
  else if i.val < 6 then 57000000
  else if i.val < 20 then 10000000
  else if i.val < 22 then 97600000
  else if i.val = 22 then 29300000
  else 8829

/-- Coefficients of variation of the 24 lognormal structural parameters: `10%` (`0.1`) for the
3 upper components and `20%` (`0.2`) for the remaining 21 components. -/
def spaceStructureCVs (i : Fin 24) : ℝ :=
  if i.val < 3 then 1 / 10 else 1 / 5

/-- Definitional expansion of `spaceStructureMeans`. -/
lemma spaceStructureMeans_def (i : Fin 24) :
    spaceStructureMeans i =
      if i.val < 3 then 16000000
      else if i.val < 6 then 57000000
      else if i.val < 20 then 10000000
      else if i.val < 22 then 97600000
      else if i.val = 22 then 29300000
      else 8829 := rfl

/-- Definitional expansion of `spaceStructureCVs`. -/
lemma spaceStructureCVs_def (i : Fin 24) :
    spaceStructureCVs i = if i.val < 3 then 1 / 10 else 1 / 5 := rfl

/-- All 24 component means `spaceStructureMeans i` are strictly positive. -/
theorem spaceStructureMeans_pos (i : Fin 24) : 0 < spaceStructureMeans i := by
  rw [spaceStructureMeans_def]
  split_ifs <;> norm_num

/-- All 24 component coefficients of variation `spaceStructureCVs i` are strictly positive. -/
theorem spaceStructureCVs_pos (i : Fin 24) : 0 < spaceStructureCVs i := by
  rw [spaceStructureCVs_def]
  split_ifs <;> norm_num

/-- Exact component-group counts (`3` upper, `3` pedestals, `14 + 2 + 1 + 1 = 18` lower, totaling
`24` independent random parameters), together with the corresponding group values of
`spaceStructureMeans` and `spaceStructureCVs`. -/
theorem spaceStructure_component_counts :
    (Finset.univ.filter fun i : Fin 24 ↦ i.val < 3).card = 3 ∧
      (Finset.univ.filter fun i : Fin 24 ↦ 3 ≤ i.val ∧ i.val < 6).card = 3 ∧
      (Finset.univ.filter fun i : Fin 24 ↦ 6 ≤ i.val ∧ i.val < 20).card = 14 ∧
      (Finset.univ.filter fun i : Fin 24 ↦ 20 ≤ i.val ∧ i.val < 22).card = 2 ∧
      (Finset.univ.filter fun i : Fin 24 ↦ i.val = 22).card = 1 ∧
      (Finset.univ.filter fun i : Fin 24 ↦ i.val = 23).card = 1 ∧
      (∀ i : Fin 24, i.val < 3 → spaceStructureMeans i = 16000000 ∧ spaceStructureCVs i = 1 / 10) ∧
      (∀ i : Fin 24, 3 ≤ i.val ∧ i.val < 6 →
        spaceStructureMeans i = 57000000 ∧ spaceStructureCVs i = 1 / 5) ∧
      (∀ i : Fin 24, 6 ≤ i.val ∧ i.val < 20 →
        spaceStructureMeans i = 10000000 ∧ spaceStructureCVs i = 1 / 5) ∧
      (∀ i : Fin 24, 20 ≤ i.val ∧ i.val < 22 →
        spaceStructureMeans i = 97600000 ∧ spaceStructureCVs i = 1 / 5) ∧
      (∀ i : Fin 24, i.val = 22 →
        spaceStructureMeans i = 29300000 ∧ spaceStructureCVs i = 1 / 5) ∧
      (∀ i : Fin 24, i.val = 23 →
        spaceStructureMeans i = 8829 ∧ spaceStructureCVs i = 1 / 5) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [spaceStructureMeans_def, spaceStructureCVs_def, ite_eq_left hi, ite_eq_left hi]
    exact ⟨rfl, rfl⟩
  · intro i ⟨hi3, hi6⟩
    rw [spaceStructureMeans_def, spaceStructureCVs_def, ite_eq_right (not_lt.mpr hi3),
      ite_eq_left hi6, ite_eq_right (not_lt.mpr hi3)]
    exact ⟨rfl, rfl⟩
  · intro i ⟨hi6, hi20⟩
    rw [spaceStructureMeans_def, spaceStructureCVs_def,
      ite_eq_right (not_lt.mpr (by omega)), ite_eq_right (not_lt.mpr hi6),
      ite_eq_left hi20, ite_eq_right (not_lt.mpr (by omega))]
    exact ⟨rfl, rfl⟩
  · intro i ⟨hi20, hi22⟩
    rw [spaceStructureMeans_def, spaceStructureCVs_def,
      ite_eq_right (not_lt.mpr (by omega)), ite_eq_right (not_lt.mpr (by omega)),
      ite_eq_right (not_lt.mpr hi20), ite_eq_left hi22,
      ite_eq_right (not_lt.mpr (by omega))]
    exact ⟨rfl, rfl⟩
  · intro i hi22
    rw [spaceStructureMeans_def, spaceStructureCVs_def,
      ite_eq_right (not_lt.mpr (by omega)), ite_eq_right (not_lt.mpr (by omega)),
      ite_eq_right (not_lt.mpr (by omega)), ite_eq_right (not_lt.mpr (by omega)),
      ite_eq_left hi22, ite_eq_right (not_lt.mpr (by omega))]
    exact ⟨rfl, rfl⟩
  · intro i hi23
    rw [spaceStructureMeans_def, spaceStructureCVs_def,
      ite_eq_right (not_lt.mpr (by omega)), ite_eq_right (not_lt.mpr (by omega)),
      ite_eq_right (not_lt.mpr (by omega)), ite_eq_right (not_lt.mpr (by omega)),
      ite_eq_right (by omega : i.val ≠ 22), ite_eq_right (not_lt.mpr (by omega))]
    exact ⟨rfl, rfl⟩

/-- 24-dimensional Gaussian-to-lognormal isoprobabilistic map realizing the structural parameter
means and coefficients of variation. -/
def spaceStructureGaussianTransform (ξ : Fin 24 → ℝ) (i : Fin 24) : ℝ :=
  normalToLogNormal
    (logNormalLocationFromMeanCV (spaceStructureMeans i) (spaceStructureCVs i))
    (Real.sqrt (logNormalVarianceFromCV (spaceStructureCVs i) : ℝ))
    (ξ i)

/-- Definitional expansion of `spaceStructureGaussianTransform`. -/
lemma spaceStructureGaussianTransform_def (ξ : Fin 24 → ℝ) :
    spaceStructureGaussianTransform ξ = fun i ↦
      normalToLogNormal
        (logNormalLocationFromMeanCV (spaceStructureMeans i) (spaceStructureCVs i))
        (Real.sqrt (logNormalVarianceFromCV (spaceStructureCVs i) : ℝ))
        (ξ i) := rfl

/-- Pointwise coordinate evaluation of `spaceStructureGaussianTransform`. -/
@[simp, grind =]
lemma spaceStructureGaussianTransform_apply (ξ : Fin 24 → ℝ) (i : Fin 24) :
    spaceStructureGaussianTransform ξ i =
      normalToLogNormal
        (logNormalLocationFromMeanCV (spaceStructureMeans i) (spaceStructureCVs i))
        (Real.sqrt (logNormalVarianceFromCV (spaceStructureCVs i) : ℝ))
        (ξ i) := rfl

/-- Borel measurability of `spaceStructureGaussianTransform`. -/
@[fun_prop]
lemma measurable_spaceStructureGaussianTransform :
    Measurable spaceStructureGaussianTransform := by
  refine Measurable.of_eval fun i ↦ ?_
  simp_rw [spaceStructureGaussianTransform_apply]
  exact (measurable_normalToLogNormal _ _).comp (measurable_pi_apply i)

/-- Every coordinate of `spaceStructureGaussianTransform` is strictly positive. -/
theorem spaceStructureGaussianTransform_pos (ξ : Fin 24 → ℝ) (i : Fin 24) :
    0 < spaceStructureGaussianTransform ξ i := by
  rw [spaceStructureGaussianTransform_apply]
  exact normalToLogNormal_pos _ _ _

/-- Under the 24-dimensional standard Gaussian product measure, the `i`-th coordinate of
`spaceStructureGaussianTransform` has the exact lognormal law matching `(spaceStructureMeans i,
spaceStructureCVs i)`. -/
theorem hasLaw_spaceStructureGaussianTransform_coord (i : Fin 24) :
    HasLaw (fun ξ : Fin 24 → ℝ ↦ spaceStructureGaussianTransform ξ i)
      (logNormalMeasure
        (logNormalLocationFromMeanCV (spaceStructureMeans i) (spaceStructureCVs i))
        (logNormalVarianceFromCV (spaceStructureCVs i)))
      (Measure.pi fun _ : Fin 24 ↦ gaussianReal 0 1) := by
  have hξ : HasLaw (fun ξ : Fin 24 → ℝ ↦ ξ i) (gaussianReal 0 1)
      (Measure.pi fun _ : Fin 24 ↦ gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : Fin 24 ↦ gaussianReal 0 1) i).hasLaw
  simpa only [spaceStructureGaussianTransform_apply] using
    hasLaw_normalToLogNormal_fromMeanCV hξ (spaceStructureMeans i) (spaceStructureCVs i)

/-- Exact coordinate mean under the 24D standard Gaussian product measure. -/
theorem integral_spaceStructureGaussianTransform_coord (i : Fin 24) :
    ∫ ξ : Fin 24 → ℝ, spaceStructureGaussianTransform ξ i
        ∂(Measure.pi fun _ : Fin 24 ↦ gaussianReal 0 1) =
      spaceStructureMeans i := by
  have hξ : HasLaw (fun ξ : Fin 24 → ℝ ↦ ξ i) (gaussianReal 0 1)
      (Measure.pi fun _ : Fin 24 ↦ gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : Fin 24 ↦ gaussianReal 0 1) i).hasLaw
  simpa only [spaceStructureGaussianTransform_apply] using
    integral_normalToLogNormal_fromMeanCV hξ (spaceStructureMeans_pos i) (spaceStructureCVs i)

/-- Exact coordinate variance `(spaceStructureCVs i * spaceStructureMeans i) ^ 2` under the 24D
standard Gaussian product measure. -/
theorem variance_spaceStructureGaussianTransform_coord (i : Fin 24) :
    Var[fun ξ : Fin 24 → ℝ ↦ spaceStructureGaussianTransform ξ i;
        Measure.pi fun _ : Fin 24 ↦ gaussianReal 0 1] =
      (spaceStructureCVs i * spaceStructureMeans i) ^ 2 := by
  have hξ : HasLaw (fun ξ : Fin 24 → ℝ ↦ ξ i) (gaussianReal 0 1)
      (Measure.pi fun _ : Fin 24 ↦ gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : Fin 24 ↦ gaussianReal 0 1) i).hasLaw
  simpa only [spaceStructureGaussianTransform_apply] using
    variance_normalToLogNormal_fromMeanCV hξ (spaceStructureMeans_pos i) (spaceStructureCVs i)

/-- The joint pushforward of the 24-dimensional standard Gaussian product measure under
`spaceStructureGaussianTransform` is the product of the 24 moment-matched lognormal laws. -/
theorem map_spaceStructureGaussianTransform :
    (Measure.pi fun _ : Fin 24 ↦ gaussianReal 0 1).map spaceStructureGaussianTransform =
      Measure.pi fun i : Fin 24 ↦ logNormalMeasure
        (logNormalLocationFromMeanCV (spaceStructureMeans i) (spaceStructureCVs i))
        (logNormalVarianceFromCV (spaceStructureCVs i)) := by
  have hmeas : ∀ i : Fin 24, AEMeasurable
      (fun x : ℝ ↦ normalToLogNormal
        (logNormalLocationFromMeanCV (spaceStructureMeans i) (spaceStructureCVs i))
        (Real.sqrt (logNormalVarianceFromCV (spaceStructureCVs i) : ℝ)) x)
      (gaussianReal 0 1) := fun i ↦ (measurable_normalToLogNormal _ _).aemeasurable
  have hmap : ∀ i : Fin 24,
      (gaussianReal 0 1).map (fun x : ℝ ↦ normalToLogNormal
        (logNormalLocationFromMeanCV (spaceStructureMeans i) (spaceStructureCVs i))
        (Real.sqrt (logNormalVarianceFromCV (spaceStructureCVs i) : ℝ)) x) =
      logNormalMeasure
        (logNormalLocationFromMeanCV (spaceStructureMeans i) (spaceStructureCVs i))
        (logNormalVarianceFromCV (spaceStructureCVs i)) := fun i ↦ by
    have hsq : (⟨(Real.sqrt (logNormalVarianceFromCV (spaceStructureCVs i) : ℝ)) ^ 2,
        sq_nonneg _⟩ : ℝ≥0) = logNormalVarianceFromCV (spaceStructureCVs i) := by
      apply NNReal.coe_injective
      exact Real.sq_sqrt (NNReal.coe_nonneg _)
    simpa only [hsq] using map_normalToLogNormal
      (logNormalLocationFromMeanCV (spaceStructureMeans i) (spaceStructureCVs i))
      (Real.sqrt (logNormalVarianceFromCV (spaceStructureCVs i) : ℝ))
  rw [show spaceStructureGaussianTransform = fun ξ i ↦ normalToLogNormal
      (logNormalLocationFromMeanCV (spaceStructureMeans i) (spaceStructureCVs i))
      (Real.sqrt (logNormalVarianceFromCV (spaceStructureCVs i) : ℝ)) (ξ i) from rfl,
    Measure.pi_map_pi hmeas]
  congr 1
  funext i
  exact hmap i

/-- Level-1 pilot quadrature point count `2 * d + 1` in `d` dimensions. -/
def pilotQuadraturePoints (d : ℕ) : ℕ := 2 * d + 1

/-- Definitional equation for `pilotQuadraturePoints`. -/
lemma pilotQuadraturePoints_def (d : ℕ) : pilotQuadraturePoints d = 2 * d + 1 := rfl

/-- Exact level-1 pilot quadrature count `2 * 24 + 1 = 49` and total adaptation evaluation counts
`49 + 2731 = 2780` and `49 + 1708 = 1757` for the 24-dimensional structural benchmark. -/
theorem pilotQuadraturePoints_spaceStructure :
    pilotQuadraturePoints 24 = 49 ∧
      pilotQuadraturePoints 24 + 2731 = 2780 ∧
      pilotQuadraturePoints 24 + 1708 = 1757 := by
  rw [pilotQuadraturePoints_def]
  decide

end SpaceStructureModel

end Papers.arxiv_2211_13420

end
