module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Meerson, G. Oshanin, "Geometrical optics
   of large deviations of fractional Brownian motion", arXiv:2204.01112 (v1),
   https://arxiv.org/abs/2204.01112, DOI: https://doi.org/10.1103/PhysRevE.105.064137. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01112.ActionAndSchilder
public import Papers.arxiv_2204_01112.AreaUnderFbm
public import Papers.arxiv_2204_01112.BridgeExcursionMax
public import Papers.arxiv_2204_01112.FirstPassageArea
public import Papers.arxiv_2204_01112.FirstPassageAreaLDP
public import Papers.arxiv_2204_01112.MultiPointPropagators

/-!
# One-Sided fBM Equivalence (Section 5) and Source Discrepancy Counterexamples

Formalizes Section 5 (`\label{discussion}`, `MO_resubmission1.tex`, lines 510--522,
Eqs. (`\ref{kappa1}`)--(`\ref{inverse1}`)) of `arXiv:2204.01112v1` (B. Meerson and G. Oshanin),
establishing the exact equivalence between optimal paths on `[0, ∞)` and optimal actions for
one-sided fractional Brownian motion (`ScaledOneSidedFbmRKHS D H`, `oneSidedFbmAction`) and
two-sided fractional Brownian motion (`ScaledFbmRKHS D H`, `fbmAction`) across all six variational
problems in Sections 3.1--4.3, together with compiling counterexamples for the two typographical
errors in `MO_resubmission1.tex` (Eq. (`\ref{3point}`), line 244, and Eq. (`\ref{mulambdafp}`),
line 456).

## Main declarations

- `Papers.«arxiv-2204.01112».oneSidedTwoPointOptimalPath`,
  `Papers.«arxiv-2204.01112».oneSidedThreePointOptimalPath`,
  `Papers.«arxiv-2204.01112».oneSidedBridgeMaxOptimalPath`,
  `Papers.«arxiv-2204.01112».oneSidedUnconstrainedAreaOptimalPath`,
  `Papers.«arxiv-2204.01112».oneSidedBridgeAreaOptimalPath`,
  `Papers.«arxiv-2204.01112».oneSidedFpAreaFixedTOptimalPath`: optimal Cameron--Martin paths in
  `ScaledOneSidedFbmRKHS D H`.
- `Papers.«arxiv-2204.01112».scaledOneSidedToTwoSidedRKHS_oneSidedTwoPointOptimalPath`,
  `Papers.«arxiv-2204.01112».oneSidedTwoPointOptimalPath_apply_coe`,
  `Papers.«arxiv-2204.01112».oneSidedFbmAction_oneSidedTwoPointOptimalPath`,
  `Papers.«arxiv-2204.01112».twoPointAction_le_oneSidedFbmAction` (and analogues for 3-point,
  bridge maximum, unconstrained area, bridge area, and first-passage area).
- `Papers.«arxiv-2204.01112».threePointActionSource`,
  `Papers.«arxiv-2204.01112».threePointAction_source_extra_D_negative_witness`,
  `Papers.«arxiv-2204.01112».threePointAction_source_extra_D_counterexample`,
  `Papers.«arxiv-2204.01112».fpAreaFixedTLambda_source_sign_counterexample`: counterexamples
  documented under `## Formalization Notes` in `Papers/arxiv-2204.01112/README.md`.

## Source correspondence (`arXiv:2204.01112v1`, `MO_resubmission1.tex`)

- Sec. 5 (`\label{discussion}`), Eqs. (`\ref{kappa1}`), (`\ref{actiongeneral1}`),
  (`\ref{inverse1}`), lines 510--522.
- Formalization notes: Sec. 3.2 Eq. (`\ref{3point}`), line 244; Sec. 4.3 Eq. (`\ref{mulambdafp}`),
  line 456.
-/

public section

namespace Papers.arxiv_2204_01112

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal RealInnerProductSpace

section OneSidedTwoPoint

/-- One-sided two-point optimal path in `ScaledOneSidedFbmRKHS D H` for `T : ℝ≥0`
(`arXiv:2204.01112v1`, Sec. 3.1 & Sec. 5). -/
@[expose] noncomputable def oneSidedTwoPointOptimalPath (D H X : ℝ) (T : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] : ScaledOneSidedFbmRKHS D H :=
  (twoPointMultiplier D H X (T : ℝ) / 2) • scaledOneSidedFbmKer D H T

theorem oneSidedTwoPointOptimalPath_def (D H X : ℝ) (T : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] :
    oneSidedTwoPointOptimalPath D H X T =
      (twoPointMultiplier D H X (T : ℝ) / 2) • scaledOneSidedFbmKer D H T := rfl

/-- Embedding `oneSidedTwoPointOptimalPath` into `ScaledFbmRKHS D H` yields
`twoPointOptimalPath`. -/
theorem scaledOneSidedToTwoSidedRKHS_oneSidedTwoPointOptimalPath (D H X : ℝ) (T : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    scaledOneSidedToTwoSidedRKHS D H (oneSidedTwoPointOptimalPath D H X T) =
      twoPointOptimalPath D H X (T : ℝ) := by
  rw [oneSidedTwoPointOptimalPath_def, twoPointOptimalPath_def, map_smul,
    scaledOneSidedToTwoSidedRKHS_ker]

/-- Pointwise agreement on `t ≥ 0` between one-sided and two-sided two-point optimal paths. -/
theorem oneSidedTwoPointOptimalPath_apply_coe (D H X : ℝ) (T t : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    oneSidedTwoPointOptimalPath D H X T t = twoPointOptimalPath D H X (T : ℝ) (t : ℝ) := by
  rw [← scaledOneSidedToTwoSidedRKHS_apply_coe,
    scaledOneSidedToTwoSidedRKHS_oneSidedTwoPointOptimalPath]

/-- Exact equality of one-sided and two-sided two-point optimal actions. -/
theorem oneSidedFbmAction_oneSidedTwoPointOptimalPath {D H : ℝ} (hD : 0 < D) (hH : 0 < H)
    (X : ℝ) {T : ℝ≥0} (hT : 0 < T)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    oneSidedFbmAction D H (oneSidedTwoPointOptimalPath D H X T) =
      twoPointAction D H X (T : ℝ) := by
  rw [← fbmAction_oneSidedToTwoSidedRKHS,
    scaledOneSidedToTwoSidedRKHS_oneSidedTwoPointOptimalPath]
  exact fbmAction_twoPointOptimalPath hD hH X (NNReal.coe_pos.mpr hT)

/-- Global variational lower bound for one-sided fBM constrained at `g T = X`. -/
theorem twoPointAction_le_oneSidedFbmAction {D H : ℝ} (hD : 0 < D) (hH : 0 < H) (X : ℝ)
    {T : ℝ≥0} (hT : 0 < T) [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    {g : ScaledOneSidedFbmRKHS D H} (hg : g T = X) :
    twoPointAction D H X (T : ℝ) ≤ oneSidedFbmAction D H g := by
  rw [← fbmAction_oneSidedToTwoSidedRKHS]
  have hg' : (scaledOneSidedToTwoSidedRKHS D H g) (T : ℝ) = X := by
    rw [scaledOneSidedToTwoSidedRKHS_apply_coe, hg]
  exact twoPointAction_le_fbmAction_of_eq hD hH X (NNReal.coe_pos.mpr hT) hg'

end OneSidedTwoPoint

section OneSidedThreePoint

/-- One-sided three-point optimal path in `ScaledOneSidedFbmRKHS D H` for `T₁, T₂ : ℝ≥0`
(`arXiv:2204.01112v1`, Sec. 3.2 & Sec. 5). -/
@[expose] noncomputable def oneSidedThreePointOptimalPath (D H X₁ X₂ : ℝ) (T₁ T₂ : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] : ScaledOneSidedFbmRKHS D H :=
  (threePointLambda D H X₁ X₂ (T₁ : ℝ) (T₂ : ℝ) / 2) • scaledOneSidedFbmKer D H T₁ +
    (threePointMu D H X₁ X₂ (T₁ : ℝ) (T₂ : ℝ) / 2) • scaledOneSidedFbmKer D H T₂

theorem oneSidedThreePointOptimalPath_def (D H X₁ X₂ : ℝ) (T₁ T₂ : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] :
    oneSidedThreePointOptimalPath D H X₁ X₂ T₁ T₂ =
      (threePointLambda D H X₁ X₂ (T₁ : ℝ) (T₂ : ℝ) / 2) • scaledOneSidedFbmKer D H T₁ +
        (threePointMu D H X₁ X₂ (T₁ : ℝ) (T₂ : ℝ) / 2) • scaledOneSidedFbmKer D H T₂ := rfl

/-- Embedding `oneSidedThreePointOptimalPath` into `ScaledFbmRKHS D H` yields
`threePointOptimalPath`. -/
theorem scaledOneSidedToTwoSidedRKHS_oneSidedThreePointOptimalPath (D H X₁ X₂ : ℝ) (T₁ T₂ : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    scaledOneSidedToTwoSidedRKHS D H (oneSidedThreePointOptimalPath D H X₁ X₂ T₁ T₂) =
      threePointOptimalPath D H X₁ X₂ (T₁ : ℝ) (T₂ : ℝ) := by
  rw [oneSidedThreePointOptimalPath_def, threePointOptimalPath_def, map_add, map_smul, map_smul,
    scaledOneSidedToTwoSidedRKHS_ker, scaledOneSidedToTwoSidedRKHS_ker]

/-- Pointwise agreement on `t ≥ 0` between one-sided and two-sided three-point optimal paths. -/
theorem oneSidedThreePointOptimalPath_apply_coe (D H X₁ X₂ : ℝ) (T₁ T₂ t : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    oneSidedThreePointOptimalPath D H X₁ X₂ T₁ T₂ t =
      threePointOptimalPath D H X₁ X₂ (T₁ : ℝ) (T₂ : ℝ) (t : ℝ) := by
  rw [← scaledOneSidedToTwoSidedRKHS_apply_coe,
    scaledOneSidedToTwoSidedRKHS_oneSidedThreePointOptimalPath]

/-- Exact equality of one-sided and two-sided three-point optimal actions. -/
theorem oneSidedFbmAction_oneSidedThreePointOptimalPath {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H)
    (hH1 : H < 1) (X₁ X₂ : ℝ) {T₁ T₂ : ℝ≥0} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    oneSidedFbmAction D H (oneSidedThreePointOptimalPath D H X₁ X₂ T₁ T₂) =
      threePointAction D H X₁ X₂ (T₁ : ℝ) (T₂ : ℝ) := by
  rw [← fbmAction_oneSidedToTwoSidedRKHS,
    scaledOneSidedToTwoSidedRKHS_oneSidedThreePointOptimalPath]
  exact fbmAction_threePointOptimalPath hD hH0 hH1 X₁ X₂
    (NNReal.coe_pos.mpr hT₁) (NNReal.coe_pos.mpr hT₂) (fun h ↦ hT₁₂ (NNReal.coe_injective h))

/-- Global variational lower bound for one-sided fBM constrained at `g T₁ = X₁` and `g T₂ = X₂`. -/
theorem threePointAction_le_oneSidedFbmAction {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1)
    (X₁ X₂ : ℝ) {T₁ T₂ : ℝ≥0} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₁₂ : T₁ ≠ T₂)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    {g : ScaledOneSidedFbmRKHS D H} (hg₁ : g T₁ = X₁) (hg₂ : g T₂ = X₂) :
    threePointAction D H X₁ X₂ (T₁ : ℝ) (T₂ : ℝ) ≤ oneSidedFbmAction D H g := by
  rw [← fbmAction_oneSidedToTwoSidedRKHS]
  have hg₁' : (scaledOneSidedToTwoSidedRKHS D H g) (T₁ : ℝ) = X₁ := by
    rw [scaledOneSidedToTwoSidedRKHS_apply_coe, hg₁]
  have hg₂' : (scaledOneSidedToTwoSidedRKHS D H g) (T₂ : ℝ) = X₂ := by
    rw [scaledOneSidedToTwoSidedRKHS_apply_coe, hg₂]
  exact threePointAction_le_fbmAction hD hH0 hH1 X₁ X₂
    (NNReal.coe_pos.mpr hT₁) (NNReal.coe_pos.mpr hT₂)
    (fun h ↦ hT₁₂ (NNReal.coe_injective h)) hg₁' hg₂'

end OneSidedThreePoint

section OneSidedBridgeMax

/-- One-sided fractional Brownian bridge/excursion maximum optimal path in
`ScaledOneSidedFbmRKHS D H` (`arXiv:2204.01112v1`, Sec. 3.3 & Sec. 5, recovering Delorme--Wiese).
-/
@[expose] noncomputable def oneSidedBridgeMaxOptimalPath (D H M : ℝ) (T : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] : ScaledOneSidedFbmRKHS D H :=
  (bridgeMaxLambda D H M (T : ℝ) / 2) • scaledOneSidedFbmKer D H (T / 2) +
    (bridgeMaxMu D H M (T : ℝ) / 2) • scaledOneSidedFbmKer D H T

theorem oneSidedBridgeMaxOptimalPath_def (D H M : ℝ) (T : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] :
    oneSidedBridgeMaxOptimalPath D H M T =
      (bridgeMaxLambda D H M (T : ℝ) / 2) • scaledOneSidedFbmKer D H (T / 2) +
        (bridgeMaxMu D H M (T : ℝ) / 2) • scaledOneSidedFbmKer D H T := rfl

/-- Embedding `oneSidedBridgeMaxOptimalPath` into `ScaledFbmRKHS D H` yields
`bridgeMaxOptimalPath`. -/
theorem scaledOneSidedToTwoSidedRKHS_oneSidedBridgeMaxOptimalPath (D H M : ℝ) (T : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    scaledOneSidedToTwoSidedRKHS D H (oneSidedBridgeMaxOptimalPath D H M T) =
      bridgeMaxOptimalPath D H M (T : ℝ) := by
  rw [oneSidedBridgeMaxOptimalPath_def, bridgeMaxOptimalPath_def, map_add, map_smul, map_smul,
    scaledOneSidedToTwoSidedRKHS_ker, scaledOneSidedToTwoSidedRKHS_ker, NNReal.coe_div,
    NNReal.coe_ofNat]

/-- Pointwise agreement on `t ≥ 0` between one-sided and two-sided bridge maximum optimal paths. -/
theorem oneSidedBridgeMaxOptimalPath_apply_coe (D H M : ℝ) (T t : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    oneSidedBridgeMaxOptimalPath D H M T t = bridgeMaxOptimalPath D H M (T : ℝ) (t : ℝ) := by
  rw [← scaledOneSidedToTwoSidedRKHS_apply_coe,
    scaledOneSidedToTwoSidedRKHS_oneSidedBridgeMaxOptimalPath]

/-- Exact equality of one-sided and two-sided bridge maximum optimal actions. -/
theorem oneSidedFbmAction_oneSidedBridgeMaxOptimalPath {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H)
    (hH1 : H < 1) (M : ℝ) {T : ℝ≥0} (hT : 0 < T)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    oneSidedFbmAction D H (oneSidedBridgeMaxOptimalPath D H M T) =
      bridgeMaxAction D H M (T : ℝ) := by
  rw [← fbmAction_oneSidedToTwoSidedRKHS,
    scaledOneSidedToTwoSidedRKHS_oneSidedBridgeMaxOptimalPath]
  exact fbmAction_bridgeMaxOptimalPath hD hH0 hH1 M (NNReal.coe_pos.mpr hT)

/-- Global variational lower bound for one-sided bridge maximum (`g T = 0` and `max g ≥ M`). -/
theorem bridgeMaxAction_le_oneSidedFbmAction {D H M : ℝ} {T : ℝ≥0}
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hM : 0 ≤ M) (hT : 0 < T)
    {g : ScaledOneSidedFbmRKHS D H} (hgT : g T = 0)
    (hgM : ∃ u : ℝ≥0, u ≤ T ∧ M ≤ g u) :
    bridgeMaxAction D H M (T : ℝ) ≤ oneSidedFbmAction D H g := by
  rw [← fbmAction_oneSidedToTwoSidedRKHS]
  obtain ⟨u, huT, huM⟩ := hgM
  have hgT' : (scaledOneSidedToTwoSidedRKHS D H g) (T : ℝ) = 0 := by
    rw [scaledOneSidedToTwoSidedRKHS_apply_coe, hgT]
  have huM' : M ≤ (scaledOneSidedToTwoSidedRKHS D H g) (u : ℝ) := by
    rw [scaledOneSidedToTwoSidedRKHS_apply_coe]; exact huM
  exact bridgeMaxAction_le_fbmAction hD hH0 hH1 hM (NNReal.coe_pos.mpr hT) hgT'
    ⟨(u : ℝ), ⟨u.2, huT⟩, huM'⟩

end OneSidedBridgeMax

section OneSidedArea

/-- One-sided unconstrained-area optimal path in `ScaledOneSidedFbmRKHS D H`
(`arXiv:2204.01112v1`, Sec. 4.1 & Sec. 5). -/
@[expose] noncomputable def oneSidedUnconstrainedAreaOptimalPath (D H A : ℝ) (T : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] : ScaledOneSidedFbmRKHS D H :=
  (unconstrainedAreaMu D H A (T : ℝ) / 2) • scaledOneSidedFbmAreaKer D H 0 T

theorem oneSidedUnconstrainedAreaOptimalPath_def (D H A : ℝ) (T : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] :
    oneSidedUnconstrainedAreaOptimalPath D H A T =
      (unconstrainedAreaMu D H A (T : ℝ) / 2) • scaledOneSidedFbmAreaKer D H 0 T := rfl

/-- Embedding `oneSidedUnconstrainedAreaOptimalPath` into `ScaledFbmRKHS D H` yields
`unconstrainedAreaOptimalPath`. -/
theorem scaledOneSidedToTwoSidedRKHS_oneSidedUnconstrainedAreaOptimalPath (D H A : ℝ) (T : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    scaledOneSidedToTwoSidedRKHS D H (oneSidedUnconstrainedAreaOptimalPath D H A T) =
      unconstrainedAreaOptimalPath D H A (T : ℝ) := by
  rw [oneSidedUnconstrainedAreaOptimalPath_def, unconstrainedAreaOptimalPath_def, map_smul,
    scaledOneSidedToTwoSidedRKHS_areaKer, NNReal.coe_zero]

/-- Pointwise agreement on `t ≥ 0` between one-sided and two-sided unconstrained-area optimal
paths. -/
theorem oneSidedUnconstrainedAreaOptimalPath_apply_coe (D H A : ℝ) (T t : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    oneSidedUnconstrainedAreaOptimalPath D H A T t =
      unconstrainedAreaOptimalPath D H A (T : ℝ) (t : ℝ) := by
  rw [← scaledOneSidedToTwoSidedRKHS_apply_coe,
    scaledOneSidedToTwoSidedRKHS_oneSidedUnconstrainedAreaOptimalPath]

/-- Exact equality of one-sided and two-sided unconstrained-area optimal actions. -/
theorem oneSidedFbmAction_oneSidedUnconstrainedAreaOptimalPath {D H : ℝ} (hD : 0 < D) (hH : 0 < H)
    (A : ℝ) {T : ℝ≥0} (hT : 0 < T)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    oneSidedFbmAction D H (oneSidedUnconstrainedAreaOptimalPath D H A T) =
      unconstrainedAreaAction D H A (T : ℝ) := by
  rw [← fbmAction_oneSidedToTwoSidedRKHS,
    scaledOneSidedToTwoSidedRKHS_oneSidedUnconstrainedAreaOptimalPath]
  exact fbmAction_unconstrainedAreaOptimalPath hD hH A (NNReal.coe_pos.mpr hT)

private lemma integral_scaledOneSidedToTwoSidedRKHS_eq (D H : ℝ) (T : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (g : ScaledOneSidedFbmRKHS D H) :
    ∫ t in (0 : ℝ)..(T : ℝ), (scaledOneSidedToTwoSidedRKHS D H g) t =
      ∫ t in (0 : ℝ)..(T : ℝ), g t.toNNReal := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht0 : 0 ≤ t := (Set.uIcc_of_le (show (0 : ℝ) ≤ (T : ℝ) from T.2) ▸ ht).1
  conv_lhs => rw [← Real.coe_toNNReal t ht0, scaledOneSidedToTwoSidedRKHS_apply_coe]

/-- Global variational lower bound for one-sided unconstrained area (`A ≤ ∫_0^T g(t) dt`). -/
theorem unconstrainedAreaAction_le_oneSidedFbmAction {D H A : ℝ} {T : ℝ≥0}
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH : 0 < H) (hA : 0 ≤ A) (hT : 0 < T)
    {g : ScaledOneSidedFbmRKHS D H} (hg : A ≤ ∫ t in (0 : ℝ)..(T : ℝ), g t.toNNReal) :
    unconstrainedAreaAction D H A (T : ℝ) ≤ oneSidedFbmAction D H g := by
  rw [← fbmAction_oneSidedToTwoSidedRKHS]
  exact unconstrainedAreaAction_le_fbmAction hD hH hA (NNReal.coe_pos.mpr hT)
    (by rwa [integral_scaledOneSidedToTwoSidedRKHS_eq])

/-- One-sided bridge/excursion area optimal path in `ScaledOneSidedFbmRKHS D H`
(`arXiv:2204.01112v1`, Sec. 4.2 & Sec. 5). -/
@[expose] noncomputable def oneSidedBridgeAreaOptimalPath (D H A : ℝ) (T : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] : ScaledOneSidedFbmRKHS D H :=
  (bridgeAreaMu D H A (T : ℝ) / 2) • scaledOneSidedFbmAreaKer D H 0 T +
    (bridgeAreaLambda D H A (T : ℝ) / 2) • scaledOneSidedFbmKer D H T

theorem oneSidedBridgeAreaOptimalPath_def (D H A : ℝ) (T : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] :
    oneSidedBridgeAreaOptimalPath D H A T =
      (bridgeAreaMu D H A (T : ℝ) / 2) • scaledOneSidedFbmAreaKer D H 0 T +
        (bridgeAreaLambda D H A (T : ℝ) / 2) • scaledOneSidedFbmKer D H T := rfl

/-- Embedding `oneSidedBridgeAreaOptimalPath` into `ScaledFbmRKHS D H` yields
`bridgeAreaOptimalPath`. -/
theorem scaledOneSidedToTwoSidedRKHS_oneSidedBridgeAreaOptimalPath (D H A : ℝ) (T : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    scaledOneSidedToTwoSidedRKHS D H (oneSidedBridgeAreaOptimalPath D H A T) =
      bridgeAreaOptimalPath D H A (T : ℝ) := by
  rw [oneSidedBridgeAreaOptimalPath_def, bridgeAreaOptimalPath_def, map_add, map_smul, map_smul,
    scaledOneSidedToTwoSidedRKHS_areaKer, scaledOneSidedToTwoSidedRKHS_ker, NNReal.coe_zero]

/-- Pointwise agreement on `t ≥ 0` between one-sided and two-sided bridge-area optimal paths. -/
theorem oneSidedBridgeAreaOptimalPath_apply_coe (D H A : ℝ) (T t : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    oneSidedBridgeAreaOptimalPath D H A T t = bridgeAreaOptimalPath D H A (T : ℝ) (t : ℝ) := by
  rw [← scaledOneSidedToTwoSidedRKHS_apply_coe,
    scaledOneSidedToTwoSidedRKHS_oneSidedBridgeAreaOptimalPath]

/-- Exact equality of one-sided and two-sided bridge-area optimal actions. -/
theorem oneSidedFbmAction_oneSidedBridgeAreaOptimalPath {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H)
    (hH1 : H < 1) (A : ℝ) {T : ℝ≥0} (hT : 0 < T)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    oneSidedFbmAction D H (oneSidedBridgeAreaOptimalPath D H A T) =
      bridgeAreaAction D H A (T : ℝ) := by
  rw [← fbmAction_oneSidedToTwoSidedRKHS,
    scaledOneSidedToTwoSidedRKHS_oneSidedBridgeAreaOptimalPath]
  exact fbmAction_bridgeAreaOptimalPath hD hH0 hH1 A (NNReal.coe_pos.mpr hT)

/-- Global variational lower bound for one-sided bridge/excursion area (`g T = 0` and
`A ≤ ∫_0^T g(t) dt`). -/
theorem bridgeAreaAction_le_oneSidedFbmAction {D H A : ℝ} {T : ℝ≥0}
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hA : 0 ≤ A) (hT : 0 < T)
    {g : ScaledOneSidedFbmRKHS D H} (hgT : g T = 0)
    (hgA : A ≤ ∫ t in (0 : ℝ)..(T : ℝ), g t.toNNReal) :
    bridgeAreaAction D H A (T : ℝ) ≤ oneSidedFbmAction D H g := by
  rw [← fbmAction_oneSidedToTwoSidedRKHS]
  have hgT' : (scaledOneSidedToTwoSidedRKHS D H g) (T : ℝ) = 0 := by
    rw [scaledOneSidedToTwoSidedRKHS_apply_coe, hgT]
  exact bridgeAreaAction_le_fbmAction hD hH0 hH1 hA (NNReal.coe_pos.mpr hT) hgT'
    (by rwa [integral_scaledOneSidedToTwoSidedRKHS_eq])

/-- One-sided fixed-`T` first-passage area optimal path in `ScaledOneSidedFbmRKHS D H`
(`arXiv:2204.01112v1`, Sec. 4.3 & Sec. 5). -/
@[expose] noncomputable def oneSidedFpAreaFixedTOptimalPath (D H A L : ℝ) (T : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] : ScaledOneSidedFbmRKHS D H :=
  (fpAreaFixedTMu D H A L (T : ℝ) / 2) • scaledOneSidedFbmAreaKer D H 0 T +
    (fpAreaFixedTLambda D H A L (T : ℝ) / 2) • scaledOneSidedFbmKer D H T

theorem oneSidedFpAreaFixedTOptimalPath_def (D H A L : ℝ) (T : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] :
    oneSidedFpAreaFixedTOptimalPath D H A L T =
      (fpAreaFixedTMu D H A L (T : ℝ) / 2) • scaledOneSidedFbmAreaKer D H 0 T +
        (fpAreaFixedTLambda D H A L (T : ℝ) / 2) • scaledOneSidedFbmKer D H T := rfl

/-- Embedding `oneSidedFpAreaFixedTOptimalPath` into `ScaledFbmRKHS D H` yields
`fpAreaFixedTOptimalPath`. -/
theorem scaledOneSidedToTwoSidedRKHS_oneSidedFpAreaFixedTOptimalPath (D H A L : ℝ) (T : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    scaledOneSidedToTwoSidedRKHS D H (oneSidedFpAreaFixedTOptimalPath D H A L T) =
      fpAreaFixedTOptimalPath D H A L (T : ℝ) := by
  rw [oneSidedFpAreaFixedTOptimalPath_def, fpAreaFixedTOptimalPath_def, map_add, map_smul, map_smul,
    scaledOneSidedToTwoSidedRKHS_areaKer, scaledOneSidedToTwoSidedRKHS_ker, NNReal.coe_zero]

/-- Pointwise agreement on `t ≥ 0` between one-sided and two-sided first-passage area optimal
paths. -/
theorem oneSidedFpAreaFixedTOptimalPath_apply_coe (D H A L : ℝ) (T t : ℝ≥0)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    oneSidedFpAreaFixedTOptimalPath D H A L T t =
      fpAreaFixedTOptimalPath D H A L (T : ℝ) (t : ℝ) := by
  rw [← scaledOneSidedToTwoSidedRKHS_apply_coe,
    scaledOneSidedToTwoSidedRKHS_oneSidedFpAreaFixedTOptimalPath]

/-- Exact equality of one-sided and two-sided fixed-`T` first-passage area optimal actions. -/
theorem oneSidedFbmAction_oneSidedFpAreaFixedTOptimalPath {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H)
    (hH1 : H < 1) (A L : ℝ) {T : ℝ≥0} (hT : 0 < T)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    oneSidedFbmAction D H (oneSidedFpAreaFixedTOptimalPath D H A L T) =
      fpAreaFixedTAction D H A L (T : ℝ) := by
  rw [← fbmAction_oneSidedToTwoSidedRKHS,
    scaledOneSidedToTwoSidedRKHS_oneSidedFpAreaFixedTOptimalPath]
  exact fbmAction_fpAreaFixedTOptimalPath hD hH0 hH1 A L (NNReal.coe_pos.mpr hT)

/-- Global variational lower bound for one-sided first-passage area across all horizons `T > 0`. -/
theorem fpAreaAction_le_oneSidedFbmAction_of_nonneg {D H A L : ℝ} {T : ℝ≥0}
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hA : 0 < A) (hL : 0 < L) (hT : 0 < T)
    {g : ScaledOneSidedFbmRKHS D H} (hgT : L ≤ g T)
    (hg_nn : ∀ t : ℝ≥0, t ≤ T → 0 ≤ g t)
    (hgA : ∫ t in (0 : ℝ)..(T : ℝ), g t.toNNReal ≤ A) :
    fpAreaAction D H A L ≤ oneSidedFbmAction D H g := by
  rw [← fbmAction_oneSidedToTwoSidedRKHS]
  have hgT' : L ≤ (scaledOneSidedToTwoSidedRKHS D H g) (T : ℝ) := by
    rw [scaledOneSidedToTwoSidedRKHS_apply_coe]; exact hgT
  refine fpAreaAction_le_fbmAction_of_nonneg hD hH0 hH1 hA hL (NNReal.coe_pos.mpr hT) hgT' ?_
    (by rwa [integral_scaledOneSidedToTwoSidedRKHS_eq])
  intro t ht
  conv_rhs => rw [← Real.coe_toNNReal t ht.1, scaledOneSidedToTwoSidedRKHS_apply_coe]
  exact hg_nn t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)

end OneSidedArea

section SourceErrataCounterexamples

/-- Literal three-point action formula as printed in `MO_resubmission1.tex` line 244,
Eq. (`\ref{3point}`), with the extraneous factor of `D` in the denominator of the cross term
`- 2 g X₁ X₂ / (D T₁^H T₂^H)`. -/
@[expose] noncomputable def threePointActionSource (D H X₁ X₂ T₁ T₂ : ℝ) : ℝ :=
  let g := threePointCorr H T₁ T₂
  (1 / (4 * D * (1 - g ^ 2))) *
    (X₁ ^ 2 / T₁ ^ (2 * H) + X₂ ^ 2 / T₂ ^ (2 * H) -
      2 * g * X₁ * X₂ / (D * T₁ ^ H * T₂ ^ H))

theorem threePointActionSource_def (D H X₁ X₂ T₁ T₂ : ℝ) :
    threePointActionSource D H X₁ X₂ T₁ T₂ =
      (1 / (4 * D * (1 - threePointCorr H T₁ T₂ ^ 2))) *
        (X₁ ^ 2 / T₁ ^ (2 * H) + X₂ ^ 2 / T₂ ^ (2 * H) -
          2 * threePointCorr H T₁ T₂ * X₁ * X₂ / (D * T₁ ^ H * T₂ ^ H)) := rfl

/-- Explicit negative witness for `threePointActionSource` (`MO_resubmission1.tex`, line 244,
Eq. (`\ref{3point}`)): at `D = 1 / 4`, `H = 1 / 2`, `X₁ = 1`, `X₂ = 1`, `T₁ = 1`, `T₂ = 2`, the
printed expression evaluates to `-5 < 0` (violating quadratic action nonnegativity `S ≥ 0`),
whereas the true three-point action `threePointAction (1 / 4) (1 / 2) 1 1 1 2` equals `1`. -/
theorem threePointAction_source_extra_D_negative_witness :
    threePointActionSource (1 / 4) (1 / 2) 1 1 1 2 = -5 ∧
      threePointAction (1 / 4) (1 / 2) 1 1 1 2 = 1 := by
  have hg : threePointCorr (1 / 2) 1 2 = 1 / √2 := by
    rw [threePointCorr_apply, abs_of_neg (by norm_num : (1 : ℝ) - 2 < 0)]
    norm_num [Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  have hg2 : threePointCorr (1 / 2) 1 2 ^ 2 = 1 / 2 := by
    rw [hg, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have h1 : (1 : ℝ) ^ ((1 / 2 : ℝ)) = 1 := Real.one_rpow _
  have h2 : (2 : ℝ) ^ ((1 / 2 : ℝ)) = √2 := (Real.sqrt_eq_rpow 2).symm
  constructor
  · rw [threePointActionSource_def, hg2, hg, h1, h2]
    norm_num
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [Real.sq_sqrt (by norm_num)]; ring
  · rw [threePointAction_def, hg2, hg, h1, h2]
    norm_num
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [Real.sq_sqrt (by norm_num)]; ring

/-- Existential counterexample showing that the printed Eq. (`\ref{3point}`) in
`MO_resubmission1.tex` (line 244) can take strictly negative values and disagrees with the true
three-point action `threePointAction` on valid parameters (`0 < D`, `0 < H < 1`, `0 < T₁`,
`0 < T₂`, `T₁ ≠ T₂`). -/
theorem threePointAction_source_extra_D_counterexample :
    ∃ D H X₁ X₂ T₁ T₂ : ℝ, 0 < D ∧ 0 < H ∧ H < 1 ∧ 0 < T₁ ∧ 0 < T₂ ∧ T₁ ≠ T₂ ∧
      threePointActionSource D H X₁ X₂ T₁ T₂ < 0 ∧
      threePointActionSource D H X₁ X₂ T₁ T₂ ≠ threePointAction D H X₁ X₂ T₁ T₂ := by
  refine ⟨1 / 4, 1 / 2, 1, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_⟩
  · rw [threePointAction_source_extra_D_negative_witness.1]; norm_num
  · rw [threePointAction_source_extra_D_negative_witness.1,
      threePointAction_source_extra_D_negative_witness.2]
    norm_num

/-- Counterexample showing that the printed endpoint multiplier
`λ_src = (2 A (1 + H) - 2 L T) / (D (1 - H) T^(1 + 2 H))` in `MO_resubmission1.tex` (line 456,
Eq. (`\ref{mulambdafp}`)) has the wrong sign and violates the boundary condition `x_*(T) = L`
(evaluating to `-7 ≠ 1` at `A = 0, L = 1, T = 1`). -/
theorem fpAreaFixedTLambda_source_sign_counterexample {D : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D (1 / 2)).PosSemidef] (hD : 0 < D) :
    ∃ A L T : ℝ, 0 ≤ A ∧ 0 < L ∧ 0 < T ∧
      let mu_src := fpAreaFixedTMu D (1 / 2) A L T
      let lam_src :=
        (2 * A * (1 + (1 / 2 : ℝ)) - 2 * L * T) /
          (D * (1 - (1 / 2 : ℝ)) * T ^ (1 + 2 * (1 / 2 : ℝ)))
      ((mu_src / 2) • scaledFbmAreaKer D (1 / 2) 0 T +
        (lam_src / 2) • scaledFbmKer D (1 / 2) T) T ≠ L :=
  ⟨0, 1, 1, le_rfl, zero_lt_one, zero_lt_one, (fpAreaFixedTLambda_source_sign_discrepancy hD).2⟩

end SourceErrataCounterexamples

end Papers.arxiv_2204_01112
