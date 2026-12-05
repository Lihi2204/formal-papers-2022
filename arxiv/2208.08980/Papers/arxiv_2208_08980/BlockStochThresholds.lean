module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina,
   "Stabilizing multiple equilibria and cycles with noisy prediction-based control",
   arXiv:2208.08980 (v1), https://arxiv.org/abs/2208.08980, DOI:
   https://doi.org/10.3934/dcdsb.2021281. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08980.BlockCircIndices

import Mathlib.Topology.ContinuousMap.Compact

/-!
# Stochastic Circulation Thresholds $\beta_{2j}$ and Active-Noise Threshold $\beta_3$

Formalizes the intermediate circulation-window thresholds `beta21`..`beta24`, `underBeta2`,
`barBeta2`, `HasActiveBeta2Window`, `beta3`, and their interval characterizations from Appendix
6.3.4 of Elena Braverman and Alexandra Rodkina, *Stabilizing multiple equilibria and cycles with
noisy prediction-based control* (`arXiv:2208.08980v1`,
`2_DCDS-B_201105_for_arXiv.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2208.08980».beta21`, `Papers.«arxiv-2208.08980».beta22`,
  `Papers.«arxiv-2208.08980».beta23`, `Papers.«arxiv-2208.08980».beta24`,
  `Papers.«arxiv-2208.08980».underBeta2`, `Papers.«arxiv-2208.08980».barBeta2`,
  `Papers.«arxiv-2208.08980».HasActiveBeta2Window`, and `Papers.«arxiv-2208.08980».beta3`:
  intermediate circulation window and active-noise threshold definitions.
* `Papers.«arxiv-2208.08980».sInf_upperIcc_blockTheta_eq`: compact reduction for the right
  outer-segment infimum over `[K (2 * θ + 1), equilAt ... (2 * θ + 2)]`.
* `Papers.«arxiv-2208.08980».beta21_bounds`, `Papers.«arxiv-2208.08980».beta23_bounds`, and
  `Papers.«arxiv-2208.08980».rem_beta1234_bounds`: open-interval characterizations and
  degenerate-case bounds.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\eqref{def:beta21}`, `\label{rem:beta1234}`, `\label{as:bet2224}`, `\eqref{cond:notempty}`
    (lines 1458--1493): `beta21`..`beta24`, `underBeta2`, `barBeta2`, `HasActiveBeta2Window`,
    `beta21_bounds`, `beta23_bounds`, `rem_beta1234_bounds`.
  * `\eqref{def:beta3mr}` (lines 1520--1529): `beta3Set`, `beta3`.
-/

public section

namespace Papers.arxiv_2208_08980

open scoped Pointwise

private lemma pbc_bddA {g : ℝ → ℝ} (hg : Continuous g) (β : ℝ) {a b : ℝ} :
    BddAbove (pbcMap g β '' Set.Icc a b) :=
  (isCompact_Icc.image (continuous_pbcMap hg β)).bddAbove

private lemma pbc_bddB {g : ℝ → ℝ} (hg : Continuous g) (β : ℝ) {a b : ℝ} :
    BddBelow (pbcMap g β '' Set.Icc a b) :=
  (isCompact_Icc.image (continuous_pbcMap hg β)).bddBelow

/-! ### 1. Threshold Definitions and Set API -/

/-- Parameter set defining the lower left-trap threshold $\beta_{21}$. -/
noncomputable def beta21Set (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : Set ℝ :=
  let τ := blockTau g m r K Ktop Lminus Lplus; let θ := blockTheta g m r K Ktop Lminus Lplus
  {β ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1 |
    sSup (pbcMap g β '' Set.Icc (K (2 * τ + 1)) (K (2 * m + 1))) < K (2 * m + 3) ∧
    ((sSup (pbcMap g β '' Set.Icc (K (2 * τ)) (K (2 * τ + 1))) : ℝ) : WithTop ℝ) <
      equilAt K (2 * (m + r)) Ktop (2 * θ + 2)}

/-- Threshold $\beta_{21} = \inf \text{beta21Set}$. -/
noncomputable def beta21 (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : ℝ := sInf (beta21Set g m r K Ktop Lminus Lplus)

/-- Parameter set defining the upper left-overshoot threshold $\beta_{22}$. -/
noncomputable def beta22Set (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : Set ℝ :=
  let τ := blockTau g m r K Ktop Lminus Lplus; let θ := blockTheta g m r K Ktop Lminus Lplus
  {β ∈ Set.Ioo (beta21 g m r K Ktop Lminus Lplus) 1 |
    K (2 * θ + 1) < sSup (pbcMap g β '' Set.Icc (K (2 * τ)) (K (2 * τ + 1)))}

/-- Threshold $\beta_{22} = \sup \text{beta22Set}$. -/
noncomputable def beta22 (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : ℝ := sSup (beta22Set g m r K Ktop Lminus Lplus)

/-- Parameter set defining the lower right-trap threshold $\beta_{23}$. -/
noncomputable def beta23Set (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : Set ℝ :=
  let τ := blockTau g m r K Ktop Lminus Lplus; let θ := blockTheta g m r K Ktop Lminus Lplus
  {β ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1 |
    K (2 * τ + 1) < sInf (pbcMap g β '' Set.Icc (K (2 * m + 3)) (K (2 * θ + 1))) ∧
    K (2 * τ) < sInf (pbcMap g β ''
      upperIcc (K (2 * θ + 1)) (equilAt K (2 * (m + r)) Ktop (2 * θ + 2)))}

/-- Threshold $\beta_{23} = \inf \text{beta23Set}$. -/
noncomputable def beta23 (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : ℝ := sInf (beta23Set g m r K Ktop Lminus Lplus)

/-- Parameter set defining the upper right-undershoot threshold $\beta_{24}$. -/
noncomputable def beta24Set (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : Set ℝ :=
  let τ := blockTau g m r K Ktop Lminus Lplus; let θ := blockTheta g m r K Ktop Lminus Lplus
  {β ∈ Set.Ioo (beta23 g m r K Ktop Lminus Lplus) 1 |
    sInf (pbcMap g β ''
      upperIcc (K (2 * θ + 1)) (equilAt K (2 * (m + r)) Ktop (2 * θ + 2))) < K (2 * τ + 1)}

/-- Threshold $\beta_{24} = \sup \text{beta24Set}$. -/
noncomputable def beta24 (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : ℝ := sSup (beta24Set g m r K Ktop Lminus Lplus)

/-- Lower window endpoint $\underline{\beta}_2 = \max\{\beta_{21}, \beta_{23}\}$. -/
noncomputable def underBeta2 (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : ℝ :=
  max (beta21 g m r K Ktop Lminus Lplus) (beta23 g m r K Ktop Lminus Lplus)

/-- Upper window endpoint $\bar{\beta}_2 = \min\{\beta_{22}, \beta_{24}\}$. -/
noncomputable def barBeta2 (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : ℝ :=
  min (beta22 g m r K Ktop Lminus Lplus) (beta24 g m r K Ktop Lminus Lplus)

/-- Active window condition
$(\beta_{21}, \beta_{22}) \cap (\beta_{23}, \beta_{24}) \neq \emptyset$. -/
def HasActiveBeta2Window (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : Prop :=
  (beta21Set g m r K Ktop Lminus Lplus).Nonempty ∧
  (beta22Set g m r K Ktop Lminus Lplus).Nonempty ∧
  (beta23Set g m r K Ktop Lminus Lplus).Nonempty ∧
  (beta24Set g m r K Ktop Lminus Lplus).Nonempty ∧
  underBeta2 g m r K Ktop Lminus Lplus < barBeta2 g m r K Ktop Lminus Lplus

/-- Parameter set in $(\underline{\beta}_2, \bar{\beta}_2)$ defining $\beta_3$. -/
noncomputable def beta3Set (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : Set ℝ :=
  let τ := blockTau g m r K Ktop Lminus Lplus; let θ := blockTheta g m r K Ktop Lminus Lplus
  {β ∈ Set.Ioo (underBeta2 g m r K Ktop Lminus Lplus) (barBeta2 g m r K Ktop Lminus Lplus) |
    sSup (pbcMap g β '' Set.Ioo (K (2 * τ)) (K (2 * τ + 1))) < blockCLim g m K Ktop β ∨
    blockDLim g m K Ktop β < sInf (pbcMap g β '' segIoo K (2 * (m + r)) Ktop (2 * θ + 1))}

/-- Active-noise threshold $\beta_3$, equal to $\inf \text{beta3Set}$ when nonempty and guarded by
`barBeta2` otherwise. -/
noncomputable def beta3 (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : ℝ :=
  @ite ℝ (beta3Set g m r K Ktop Lminus Lplus).Nonempty (Classical.propDecidable _)
    (sInf (beta3Set g m r K Ktop Lminus Lplus)) (barBeta2 g m r K Ktop Lminus Lplus)

section ThresholdAPI
variable (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (Lminus Lplus : ℕ → WithTop ℝ)

/-- Definitional unfolding of `beta21`. -/
lemma beta21_def :
    beta21 g m r K Ktop Lminus Lplus = sInf (beta21Set g m r K Ktop Lminus Lplus) := by rfl

/-- Definitional unfolding of `beta22`. -/
lemma beta22_def :
    beta22 g m r K Ktop Lminus Lplus = sSup (beta22Set g m r K Ktop Lminus Lplus) := by rfl

/-- Definitional unfolding of `beta23`. -/
lemma beta23_def :
    beta23 g m r K Ktop Lminus Lplus = sInf (beta23Set g m r K Ktop Lminus Lplus) := by rfl

/-- Definitional unfolding of `beta24`. -/
lemma beta24_def :
    beta24 g m r K Ktop Lminus Lplus = sSup (beta24Set g m r K Ktop Lminus Lplus) := by rfl

/-- Definitional unfolding of `underBeta2`. -/
lemma underBeta2_def : underBeta2 g m r K Ktop Lminus Lplus =
    max (beta21 g m r K Ktop Lminus Lplus) (beta23 g m r K Ktop Lminus Lplus) := by rfl

/-- Definitional unfolding of `barBeta2`. -/
lemma barBeta2_def : barBeta2 g m r K Ktop Lminus Lplus =
    min (beta22 g m r K Ktop Lminus Lplus) (beta24 g m r K Ktop Lminus Lplus) := by rfl

/-- Definitional unfolding of `HasActiveBeta2Window`. -/
lemma hasActiveBeta2Window_def : HasActiveBeta2Window g m r K Ktop Lminus Lplus =
    ((beta21Set g m r K Ktop Lminus Lplus).Nonempty ∧
    (beta22Set g m r K Ktop Lminus Lplus).Nonempty ∧
    (beta23Set g m r K Ktop Lminus Lplus).Nonempty ∧
    (beta24Set g m r K Ktop Lminus Lplus).Nonempty ∧
    underBeta2 g m r K Ktop Lminus Lplus < barBeta2 g m r K Ktop Lminus Lplus) := by rfl

/-- Definitional unfolding of `beta3`. -/
lemma beta3_def : beta3 g m r K Ktop Lminus Lplus =
    @ite ℝ (beta3Set g m r K Ktop Lminus Lplus).Nonempty (Classical.propDecidable _)
      (sInf (beta3Set g m r K Ktop Lminus Lplus)) (barBeta2 g m r K Ktop Lminus Lplus) := by rfl
end ThresholdAPI

section ThresholdTheorems
variable {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}

@[simp, grind =] lemma mem_beta21Set {β : ℝ} : β ∈ beta21Set g m r K Ktop Lminus Lplus ↔
    β ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1 ∧
    sSup (pbcMap g β '' Set.Icc (K (2 * blockTau g m r K Ktop Lminus Lplus + 1))
      (K (2 * m + 1))) < K (2 * m + 3) ∧
    ((sSup (pbcMap g β '' Set.Icc (K (2 * blockTau g m r K Ktop Lminus Lplus))
      (K (2 * blockTau g m r K Ktop Lminus Lplus + 1))) : ℝ) : WithTop ℝ) <
      equilAt K (2 * (m + r)) Ktop (2 * blockTheta g m r K Ktop Lminus Lplus + 2) := Iff.rfl

@[simp, grind =] lemma mem_beta22Set {β : ℝ} : β ∈ beta22Set g m r K Ktop Lminus Lplus ↔
    β ∈ Set.Ioo (beta21 g m r K Ktop Lminus Lplus) 1 ∧
    K (2 * blockTheta g m r K Ktop Lminus Lplus + 1) <
      sSup (pbcMap g β '' Set.Icc (K (2 * blockTau g m r K Ktop Lminus Lplus))
        (K (2 * blockTau g m r K Ktop Lminus Lplus + 1))) := Iff.rfl

@[simp, grind =] lemma mem_beta23Set {β : ℝ} : β ∈ beta23Set g m r K Ktop Lminus Lplus ↔
    β ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1 ∧
    K (2 * blockTau g m r K Ktop Lminus Lplus + 1) <
      sInf (pbcMap g β '' Set.Icc (K (2 * m + 3))
        (K (2 * blockTheta g m r K Ktop Lminus Lplus + 1))) ∧
    K (2 * blockTau g m r K Ktop Lminus Lplus) <
      sInf (pbcMap g β '' upperIcc (K (2 * blockTheta g m r K Ktop Lminus Lplus + 1))
        (equilAt K (2 * (m + r)) Ktop (2 * blockTheta g m r K Ktop Lminus Lplus + 2))) := Iff.rfl

@[simp, grind =] lemma mem_beta24Set {β : ℝ} : β ∈ beta24Set g m r K Ktop Lminus Lplus ↔
    β ∈ Set.Ioo (beta23 g m r K Ktop Lminus Lplus) 1 ∧
    sInf (pbcMap g β '' upperIcc (K (2 * blockTheta g m r K Ktop Lminus Lplus + 1))
      (equilAt K (2 * (m + r)) Ktop (2 * blockTheta g m r K Ktop Lminus Lplus + 2))) <
      K (2 * blockTau g m r K Ktop Lminus Lplus + 1) := Iff.rfl

@[simp, grind =] lemma hasActiveBeta2Window_iff : HasActiveBeta2Window g m r K Ktop Lminus Lplus ↔
    (beta21Set g m r K Ktop Lminus Lplus).Nonempty ∧
    (beta22Set g m r K Ktop Lminus Lplus).Nonempty ∧
    (beta23Set g m r K Ktop Lminus Lplus).Nonempty ∧
    (beta24Set g m r K Ktop Lminus Lplus).Nonempty ∧
    underBeta2 g m r K Ktop Lminus Lplus < barBeta2 g m r K Ktop Lminus Lplus := Iff.rfl

@[simp, grind =] lemma mem_beta3Set {β : ℝ} : β ∈ beta3Set g m r K Ktop Lminus Lplus ↔
    β ∈ Set.Ioo (underBeta2 g m r K Ktop Lminus Lplus) (barBeta2 g m r K Ktop Lminus Lplus) ∧
    (sSup (pbcMap g β '' Set.Ioo (K (2 * blockTau g m r K Ktop Lminus Lplus))
        (K (2 * blockTau g m r K Ktop Lminus Lplus + 1))) < blockCLim g m K Ktop β ∨
      blockDLim g m K Ktop β < sInf (pbcMap g β '' segIoo K (2 * (m + r)) Ktop
        (2 * blockTheta g m r K Ktop Lminus Lplus + 1))) := Iff.rfl

/-! ### 2. Continuity, Compactness Reduction, and Interval Bounds -/

private lemma csInf_image_closure_eq {f : ℝ → ℝ} (hf : Continuous f) {U : Set ℝ}
    (hne : U.Nonempty) (hbdd : BddBelow (f '' closure U)) :
    sInf (f '' U) = sInf (f '' closure U) :=
  le_antisymm (le_csInf (hne.closure.image f) fun _ ⟨_, hx, he⟩ ↦ he ▸
    (isClosed_le continuous_const hf).closure_subset_iff.mpr
      (fun z hz ↦ csInf_le (hbdd.mono (Set.image_mono subset_closure)) ⟨z, hz, rfl⟩) hx)
    (csInf_le_csInf hbdd (hne.image f) (Set.image_mono subset_closure))

private lemma sInf_pbcMap_eq_neg_sSup (g : ℝ → ℝ) (β a b : ℝ) :
    sInf (pbcMap g β '' Set.Icc a b) =
      -sSup (pbcMap (fun z ↦ -g (-z)) β '' Set.Icc (-b) (-a)) := by
  have heq : pbcMap g β '' Set.Icc a b =
      -(pbcMap (fun z ↦ -g (-z)) β '' Set.Icc (-b) (-a)) := by
    rw [← Set.image_neg_eq_neg]; ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-pbcMap g β x, ⟨-x, ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩, by
        simp [pbcMap_apply]; ring⟩, neg_neg _⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨-u, ⟨le_neg.mp hu.2, neg_le.mp hu.1⟩, by simp [pbcMap_apply]; ring⟩
  rw [heq, Real.sInf_neg]

private lemma continuous_sSup_sInf_pbcMap_Icc (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    Continuous (fun β ↦ sSup (pbcMap g β '' Set.Icc a b)) ∧
    Continuous (fun β ↦ sInf (pbcMap g β '' Set.Icc a b)) := by
  have hsup : ∀ {f : ℝ → ℝ} {u v : ℝ}, Continuous f → u ≤ v →
      Continuous (fun β ↦ sSup (pbcMap f β '' Set.Icc u v)) := fun {f u v} hf huv ↦ by
    have hbM := (isCompact_Icc (a := u) (b := v)).image (hf.sub continuous_id).abs |>.bddAbove
    set M := sSup ((fun x ↦ |f x - x|) '' Set.Icc u v)
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_csSup hbM ⟨u, ⟨le_rfl, huv⟩, rfl⟩)
    refine Metric.continuous_iff.mpr fun β ε hε ↦ ⟨ε / (M + 1), div_pos hε (by linarith), ?_⟩
    intro γ hγ; rw [Real.dist_eq] at hγ ⊢
    have hbd : ∀ β₁ β₂, sSup (pbcMap f β₁ '' Set.Icc u v) -
        sSup (pbcMap f β₂ '' Set.Icc u v) ≤ |β₁ - β₂| * M := fun β₁ β₂ ↦
      sub_le_iff_le_add'.mpr (csSup_le ((Set.nonempty_Icc.mpr huv).image _) fun _ ⟨x, hx, he⟩ ↦ by
        have h1 : |pbcMap f β₁ x - pbcMap f β₂ x| ≤ |β₁ - β₂| * M := by
          rw [show pbcMap f β₁ x - pbcMap f β₂ x = (β₂ - β₁) * (f x - x) by
            simp [pbcMap_apply]; ring, abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (le_csSup hbM ⟨x, hx, rfl⟩) (abs_nonneg _)
        linarith [he, le_csSup (pbc_bddA hf β₂ (a := u) (b := v)) ⟨x, hx, rfl⟩,
          (abs_le.mp h1).2])
    have hlt : |γ - β| * M < ε := lt_of_le_of_lt (by nlinarith [abs_nonneg (γ - β)])
      ((div_mul_cancel₀ ε (by linarith : M + 1 ≠ 0)) ▸ mul_lt_mul_of_pos_right hγ (by linarith))
    have hlt' : |β - γ| * M < ε := abs_sub_comm β γ ▸ hlt
    exact abs_lt.mpr ⟨by linarith [hbd β γ], by linarith [hbd γ β]⟩
  have hc_neg : Continuous (fun z : ℝ ↦ -g (-z)) := (hg.comp continuous_neg).neg
  have heq : (fun β ↦ sInf (pbcMap g β '' Set.Icc a b)) =
      fun β ↦ -sSup (pbcMap (fun z ↦ -g (-z)) β '' Set.Icc (-b) (-a)) :=
    funext fun β ↦ sInf_pbcMap_eq_neg_sSup g β a b
  exact ⟨hsup hg hab, heq ▸ (hsup hc_neg (neg_le_neg hab)).neg⟩

/-- Compact reduction of the infimum over `upperIcc (K (2 * θ + 1)) (equilAt ... (2 * θ + 2))`
and `segIoo ... (2 * θ + 1)` to a compact interval `[K (2 * θ + 1), R]`. -/
theorem sInf_upperIcc_blockTheta_eq (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus) :
    let β₀ := blockBetaZero g m r K Ktop Lminus Lplus
    let θ := blockTheta g m r K Ktop Lminus Lplus
    ∃ R : ℝ, K (2 * θ + 1) < R ∧
      (R : WithTop ℝ) ≤ equilAt K (2 * (m + r)) Ktop (2 * θ + 2) ∧ ∀ β ∈ Set.Icc β₀ 1,
        BddBelow (pbcMap g β '' upperIcc (K (2 * θ + 1))
          (equilAt K (2 * (m + r)) Ktop (2 * θ + 2))) ∧
        sInf (pbcMap g β '' upperIcc (K (2 * θ + 1))
          (equilAt K (2 * (m + r)) Ktop (2 * θ + 2))) =
          sInf (pbcMap g β '' Set.Icc (K (2 * θ + 1)) R) ∧
        sInf (pbcMap g β '' segIoo K (2 * (m + r)) Ktop (2 * θ + 1)) =
          sInf (pbcMap g β '' Set.Icc (K (2 * θ + 1)) R) := by
  dsimp only; set β₀ := blockBetaZero g m r K Ktop Lminus Lplus
  set θ := blockTheta g m r K Ktop Lminus Lplus
  have hmap := h.toArbEquilibriaMap; have hβ₀ := h.blockBetaZero_mem_Ioo
  obtain ⟨_, hθ_lt, hκU_seg⟩ := blockTheta_spec h hcirc; rw [mem_segIoo_iff] at hκU_seg
  cases heq : equilAt K (2 * (m + r)) Ktop (2 * θ + 2) with
  | coe R =>
    have hKR : K (2 * θ + 1) < R := lt_trans hκU_seg.1 (WithTop.coe_lt_coe.mp (heq ▸ hκU_seg.2))
    refine ⟨R, hKR, le_rfl, fun β _ ↦ ?_⟩
    rw [upperIcc_coe, segIoo_eq_upperIoo, heq, upperIoo_coe]
    have hbdd := pbc_bddB hmap.continuous β (a := K (2 * θ + 1)) (b := R)
    exact ⟨hbdd, rfl, (csInf_image_closure_eq (continuous_pbcMap hmap.continuous β)
      (Set.nonempty_Ioo.mpr hKR) (by rw [closure_Ioo hKR.ne]; exact hbdd)).trans
        (by rw [closure_Ioo hKR.ne])⟩
  | top =>
    have hge_mr : 2 * (m + r) ≤ 2 * θ + 2 := by
      by_contra hlt; rw [equilAt_of_lt (not_le.mp hlt)] at heq; exact WithTop.coe_ne_top heq
    obtain ⟨_, b, hb⟩ := hmap.even_and_bdd_of_top (by rwa [equilAt_of_ge hge_mr] at heq)
    set R := max (K (2 * θ + 1) + 1) ((|K (2 * θ + 1)| + |b|) / β₀)
    have hKR : K (2 * θ + 1) < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    refine ⟨R, hKR, le_top, fun β hβ ↦ ?_⟩
    have hf := continuous_pbcMap hmap.continuous β
    have hbddR := pbc_bddB hmap.continuous β (a := K (2 * θ + 1)) (b := R)
    have hmR : sInf (pbcMap g β '' Set.Icc (K (2 * θ + 1)) R) ≤ K (2 * θ + 1) :=
      le_trans (csInf_le hbddR (Set.mem_image_of_mem _ ⟨le_rfl, hKR.le⟩))
        (pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega : 2 * θ + 1 < 2 * (m + r))) β).le
    have hall : ∀ x ∈ Set.Ici (K (2 * θ + 1)),
        sInf (pbcMap g β '' Set.Icc (K (2 * θ + 1)) R) ≤ pbcMap g β x := fun x hx ↦ by
      rcases le_or_gt x R with hxR | hxR
      · exact csInf_le hbddR (Set.mem_image_of_mem _ ⟨hx, hxR⟩)
      · have hgx : -|b| ≤ g x := le_trans (neg_abs_le b)
          (hb x (by rw [show 2 * (m + r) - 1 = 2 * θ + 1 by omega]; exact lt_trans hKR hxR)).1
        have hR0 : 0 ≤ R := le_trans (div_nonneg (by positivity) hβ₀.1.le) (le_max_right _ _)
        have hβx : |K (2 * θ + 1)| + |b| ≤ β * x := le_trans ((mul_div_cancel₀
          (|K (2 * θ + 1)| + |b|) hβ₀.1.ne').symm ▸ mul_le_mul_of_nonneg_left (le_max_right _ _)
          hβ₀.1.le) (mul_le_mul hβ.1 hxR.le hR0 (le_trans hβ₀.1.le hβ.1))
        have h1g : -|b| ≤ (1 - β) * g x := le_trans (by nlinarith [abs_nonneg b, hβ.1, hβ₀.1])
          (mul_le_mul_of_nonneg_left hgx (sub_nonneg.mpr hβ.2))
        exact le_trans hmR (by rw [pbcMap_apply]; linarith [le_abs_self (K (2 * θ + 1))])
    have hbdd_ci : BddBelow (pbcMap g β '' Set.Ici (K (2 * θ + 1))) :=
      ⟨_, fun _ ⟨x, hx, he⟩ ↦ he ▸ hall x hx⟩
    have heq_ci : sInf (pbcMap g β '' Set.Ici (K (2 * θ + 1))) =
        sInf (pbcMap g β '' Set.Icc (K (2 * θ + 1)) R) :=
      le_antisymm (csInf_le_csInf hbdd_ci ((Set.nonempty_Icc.mpr hKR.le).image _)
        (Set.image_mono Set.Icc_subset_Ici_self))
        (le_csInf (Set.nonempty_Ici.image _) fun _ ⟨x, hx, he⟩ ↦ he ▸ hall x hx)
    rw [upperIcc_top, segIoo_eq_upperIoo, heq, upperIoo_top]
    exact ⟨hbdd_ci, heq_ci, (csInf_image_closure_eq hf Set.nonempty_Ioi
      (by rwa [closure_Ioi])).trans (by rw [closure_Ioi]; exact heq_ci)⟩

private lemma open_lt_at {F : ℝ → ℝ} (hF : Continuous F) {x₀ : ℝ} (hx₀ : F x₀ < 0) :
    IsOpen {x : ℝ | F x < 0} ∧ ∃ δ > 0, ∀ x, |x - x₀| < δ → F x < 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hF continuous_const) x₀ hx₀
  exact ⟨isOpen_lt hF continuous_const, δ, hδ,
    fun x hx ↦ hball (by simpa [Metric.mem_ball, Real.dist_eq] using hx)⟩

private lemma sSup_Icc_upward (hg : Continuous g) {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) :
    IsOpen {β : ℝ | sSup (pbcMap g β '' Set.Icc a b) < c} ∧
    (∃ β₁ < 1, ∀ β ∈ Set.Ioo β₁ 1, sSup (pbcMap g β '' Set.Icc a b) < c) ∧
    (∀ {β₁ β₂ : ℝ}, β₁ ≤ β₂ → β₂ < 1 →
      sSup (pbcMap g β₁ '' Set.Icc a b) < c → sSup (pbcMap g β₂ '' Set.Icc a b) < c) := by
  have h1 : sSup (pbcMap g 1 '' Set.Icc a b) - c < 0 := sub_neg.mpr (lt_of_le_of_lt (csSup_le
    ((Set.nonempty_Icc.mpr hab).image _) fun _ ⟨x, hx, he⟩ ↦ by
      rw [← he, pbcMap_apply]; linarith [hx.2]) hbc)
  obtain ⟨ho, δ, hδ, hball⟩ := open_lt_at ((continuous_sSup_sInf_pbcMap_Icc hg hab).1.sub
    continuous_const) h1
  refine ⟨by simpa [sub_neg] using ho, ⟨1 - δ / 2, by linarith, fun β hβ ↦
    sub_neg.mp (hball β (by rw [abs_of_neg (by linarith [hβ.2])]; linarith [hβ.1]))⟩,
    fun {β₁ β₂} hle hβ₂ hlt ↦ ?_⟩
  rcases eq_or_lt_of_le hle with rfl | hlt_β; · exact hlt
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := (isCompact_Icc.image (continuous_pbcMap hg β₂)).sSup_mem
    ((Set.nonempty_Icc.mpr hab).image _)
  have h1x := lt_of_le_of_lt (le_csSup (pbc_bddA hg β₁ (a := a) (b := b))
    (Set.mem_image_of_mem _ hx₀)) hlt
  rcases le_or_gt (g x₀) x₀ with hgx | hgx
  · linarith [hx₀_eq, mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hβ₂).le
      (sub_nonpos.mpr hgx), pbcMap_sub_self g β₂ x₀, hx₀.2, hbc]
  · have hid : pbcMap g β₂ x₀ - pbcMap g β₁ x₀ = (β₂ - β₁) * (x₀ - g x₀) := by
      rw [pbcMap_apply, pbcMap_apply]; ring
    linarith [hx₀_eq, mul_neg_of_pos_of_neg (sub_pos.mpr hlt_β) (sub_neg.mpr hgx), hid]

private lemma lt_sInf_Icc_upward (hg : Continuous g) {d a b : ℝ} (hda : d < a) (hab : a ≤ b) :
    IsOpen {β : ℝ | d < sInf (pbcMap g β '' Set.Icc a b)} ∧
    (∃ β₁ < 1, ∀ β ∈ Set.Ioo β₁ 1, d < sInf (pbcMap g β '' Set.Icc a b)) ∧
    (∀ {β₁ β₂ : ℝ}, β₁ ≤ β₂ → β₂ < 1 →
      d < sInf (pbcMap g β₁ '' Set.Icc a b) → d < sInf (pbcMap g β₂ '' Set.Icc a b)) := by
  have hc_neg : Continuous (fun z : ℝ ↦ -g (-z)) := (hg.comp continuous_neg).neg
  have hs := sSup_Icc_upward hc_neg (neg_le_neg hab) (neg_lt_neg hda)
  have heq : ∀ β, (d < sInf (pbcMap g β '' Set.Icc a b)) =
      (sSup (pbcMap (fun z ↦ -g (-z)) β '' Set.Icc (-b) (-a)) < -d) :=
    fun β ↦ propext (by rw [sInf_pbcMap_eq_neg_sSup, lt_neg])
  simpa only [heq] using hs

private lemma open_upward_inter2 {S : Set ℝ} {b₀ : ℝ} (hb₀ : b₀ < 1) (hsub : S ⊆ Set.Ioo b₀ 1)
    {P₁ P₂ : ℝ → Prop} (hS : ∀ β, β ∈ S ↔ β ∈ Set.Ioo b₀ 1 ∧ P₁ β ∧ P₂ β)
    (h1 : IsOpen {β | P₁ β} ∧ (∃ β₁ < 1, ∀ β ∈ Set.Ioo β₁ 1, P₁ β) ∧
      (∀ {β₁ β₂}, β₁ ≤ β₂ → β₂ < 1 → P₁ β₁ → P₁ β₂))
    (h2 : IsOpen {β | P₂ β} ∧ (∃ β₂ < 1, ∀ β ∈ Set.Ioo β₂ 1, P₂ β) ∧
      (∀ {β₁ β₂}, β₁ ≤ β₂ → β₂ < 1 → P₂ β₁ → P₂ β₂)) :
    S.Nonempty ∧ b₀ ≤ sInf S ∧ sInf S < 1 ∧ S = Set.Ioo (sInf S) 1 := by
  have heq : S = Set.Ioo b₀ 1 ∩ ({β | P₁ β} ∩ {β | P₂ β}) := by ext β; exact hS β
  have hop : IsOpen S := heq ▸ isOpen_Ioo.inter (h1.1.inter h2.1)
  obtain ⟨β₁, hβ₁, hn1⟩ := h1.2.1; obtain ⟨β₂, hβ₂, hn2⟩ := h2.2.1
  set M := max b₀ (max β₁ β₂); have hM1 : M < 1 := max_lt hb₀ (max_lt hβ₁ hβ₂)
  set m₁ := (M + 1) / 2
  have hm₁_mem : m₁ ∈ Set.Ioo b₀ 1 ∧ m₁ ∈ Set.Ioo β₁ 1 ∧ m₁ ∈ Set.Ioo β₂ 1 := by
    have := le_max_left b₀ (max β₁ β₂); have := le_max_right b₀ (max β₁ β₂)
    have := le_max_left β₁ β₂; have := le_max_right β₁ β₂
    exact ⟨⟨by dsimp [m₁]; linarith, by dsimp [m₁]; linarith⟩,
      ⟨by dsimp [m₁]; linarith, by dsimp [m₁]; linarith⟩,
      ⟨by dsimp [m₁]; linarith, by dsimp [m₁]; linarith⟩⟩
  have hm₁ : m₁ ∈ S :=
    (hS m₁).mpr ⟨hm₁_mem.1, hn1 m₁ hm₁_mem.2.1, hn2 m₁ hm₁_mem.2.2⟩
  have hbdd : BddBelow S := ⟨b₀, fun x hx ↦ (hsub hx).1.le⟩
  refine ⟨⟨m₁, hm₁⟩, le_csInf ⟨m₁, hm₁⟩ fun x hx ↦ (hsub hx).1.le,
    lt_of_le_of_lt (csInf_le hbdd hm₁) (hsub hm₁).2, Set.Subset.antisymm
      (fun x hx ↦ ⟨lt_of_le_of_ne (csInf_le hbdd hx) fun he ↦ by
        obtain ⟨δ, _, hball⟩ := Metric.isOpen_iff.mp hop x hx
        linarith [csInf_le hbdd (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg
          (by linarith : x - δ / 2 - x < 0)]; linarith : x - δ / 2 ∈ Metric.ball x δ))],
        (hsub hx).2⟩) fun x hx ↦ ?_⟩
  obtain ⟨y, hyS, hylt⟩ := exists_lt_of_csInf_lt ⟨m₁, hm₁⟩ hx.1; rw [heq] at hyS ⊢
  exact ⟨⟨lt_of_lt_of_le hyS.1.1 hylt.le, hx.2⟩,
    h1.2.2 hylt.le hx.2 hyS.2.1, h2.2.2 hylt.le hx.2 hyS.2.2⟩

private lemma open_downward_Ioo_eq {T : Set ℝ} {b₀ : ℝ} (hsub : T ⊆ Set.Ioo b₀ 1)
    (hop : IsOpen T) (haway : ∃ β₁ < 1, ∀ β ∈ Set.Ioo β₁ 1, β ∉ T)
    (hdown : ∀ {x y : ℝ}, b₀ < x → x ≤ y → y ∈ T → x ∈ T) (hne : T.Nonempty) :
    b₀ < sSup T ∧ sSup T < 1 ∧ T = Set.Ioo b₀ (sSup T) := by
  obtain ⟨β₁, hβ₁, hnot1⟩ := haway
  have hmem_le : ∀ x ∈ T, x ≤ max b₀ β₁ := fun x hx ↦ by
    by_contra! hgt; exact hnot1 x ⟨lt_of_le_of_lt (le_max_right _ _) hgt, (hsub hx).2⟩ hx
  have hbdd : BddAbove T := ⟨max b₀ β₁, hmem_le⟩; obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨lt_of_lt_of_le (hsub hx₀).1 (le_csSup hbdd hx₀),
    lt_of_le_of_lt (csSup_le ⟨x₀, hx₀⟩ hmem_le) (max_lt ((hsub hx₀).1.trans (hsub hx₀).2)
      hβ₁), Set.Subset.antisymm (fun x hx ↦ ⟨(hsub hx).1, lt_of_le_of_ne (le_csSup hbdd hx)
        fun he ↦ ?_⟩) fun x hx ↦ ?_⟩
  · obtain ⟨δ, _, hball⟩ := Metric.isOpen_iff.mp hop x hx
    have hpos : 0 < min (δ / 2) ((1 - x) / 2) := lt_min (by linarith) (by linarith [(hsub hx).2])
    linarith [le_csSup hbdd (hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hpos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith) :
      x + min (δ / 2) ((1 - x) / 2) ∈ Metric.ball x δ))]
  · obtain ⟨y, hyT, hxy⟩ := exists_lt_of_lt_csSup ⟨x₀, hx₀⟩ hx.2; exact hdown hx.1 hxy.le hyT

/-- Well-definedness and interval characterization `beta21Set = Set.Ioo beta21 1`. -/
theorem beta21_bounds (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus) :
    (beta21Set g m r K Ktop Lminus Lplus).Nonempty ∧
    blockBetaZero g m r K Ktop Lminus Lplus ≤ beta21 g m r K Ktop Lminus Lplus ∧
    beta21 g m r K Ktop Lminus Lplus < 1 ∧
    beta21Set g m r K Ktop Lminus Lplus = Set.Ioo (beta21 g m r K Ktop Lminus Lplus) 1 := by
  have hmap := h.toArbEquilibriaMap; have hlt3 := h.two_m_add_three_lt
  obtain ⟨_, _⟩ := blockTau_spec h hcirc; obtain ⟨_, _, hκU_seg⟩ := blockTheta_spec h hcirc
  have h1 := sSup_Icc_upward hmap.continuous (hmap.le_of_le (by omega) (by omega) :
    K (2 * blockTau g m r K Ktop Lminus Lplus + 1) ≤ K (2 * m + 1))
    (hmap.lt_of_lt (by omega) hlt3 : K (2 * m + 1) < K (2 * m + 3))
  rw [beta21_def]
  cases heq : equilAt K (2 * (m + r)) Ktop (2 * blockTheta g m r K Ktop Lminus Lplus + 2) with
  | top =>
    exact open_upward_inter2 h.blockBetaZero_mem_Ioo.2 (fun _ hβ ↦ (mem_beta21Set.mp hβ).1)
      (fun β ↦ by rw [mem_beta21Set, heq]; simp [WithTop.coe_lt_top]) h1
      ⟨isOpen_univ, ⟨0, zero_lt_one, fun _ _ ↦ trivial⟩, fun _ _ _ ↦ trivial⟩
  | coe b =>
    have hKb : K (2 * blockTau g m r K Ktop Lminus Lplus + 1) < b := lt_of_le_of_lt
      (hmap.le_of_le (by omega) (by omega)) (lt_trans (mem_segIoo_iff.mp hκU_seg).1
        (WithTop.coe_lt_coe.mp (heq ▸ (mem_segIoo_iff.mp hκU_seg).2)))
    exact open_upward_inter2 h.blockBetaZero_mem_Ioo.2 (fun _ hβ ↦ (mem_beta21Set.mp hβ).1)
      (fun β ↦ by rw [mem_beta21Set, heq, WithTop.coe_lt_coe]) h1
      (sSup_Icc_upward hmap.continuous (hmap.le_of_le (by omega) (by omega)) hKb)

/-- Well-definedness and interval characterization `beta23Set = Set.Ioo beta23 1`. -/
theorem beta23_bounds (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus) :
    (beta23Set g m r K Ktop Lminus Lplus).Nonempty ∧
    blockBetaZero g m r K Ktop Lminus Lplus ≤ beta23 g m r K Ktop Lminus Lplus ∧
    beta23 g m r K Ktop Lminus Lplus < 1 ∧
    beta23Set g m r K Ktop Lminus Lplus = Set.Ioo (beta23 g m r K Ktop Lminus Lplus) 1 := by
  have hmap := h.toArbEquilibriaMap; have hlt3 := h.two_m_add_three_lt
  obtain ⟨_, _⟩ := blockTau_spec h hcirc; obtain ⟨_, _, _⟩ := blockTheta_spec h hcirc
  obtain ⟨R, hKR, _, hR_eq⟩ := sInf_upperIcc_blockTheta_eq h hcirc; rw [beta23_def]
  exact open_upward_inter2 h.blockBetaZero_mem_Ioo.2 (fun _ hβ ↦ (mem_beta23Set.mp hβ).1)
    (fun β ↦ ⟨fun hβ ↦ let ⟨h1, h2, h3⟩ := mem_beta23Set.mp hβ
        ⟨h1, h2, (hR_eq β ⟨h1.1.le, h1.2.le⟩).2.1 ▸ h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ mem_beta23Set.mpr ⟨h1, h2, (hR_eq β ⟨h1.1.le, h1.2.le⟩).2.1.symm ▸ h3⟩⟩)
    (lt_sInf_Icc_upward hmap.continuous (hmap.lt_of_lt (by omega) hlt3)
      (hmap.le_of_le (by omega) (by omega)))
    (lt_sInf_Icc_upward hmap.continuous (hmap.lt_of_lt (by omega) (by omega)) hKR.le)

/-- Interval characterizations of `beta22Set`, `beta24Set`, and `(underBeta2, barBeta2)` together
with degenerate-case bounds. -/
theorem rem_beta1234_bounds (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus) :
    let τ := blockTau g m r K Ktop Lminus Lplus; let θ := blockTheta g m r K Ktop Lminus Lplus
    let b21 := beta21 g m r K Ktop Lminus Lplus; let b22 := beta22 g m r K Ktop Lminus Lplus
    let b23 := beta23 g m r K Ktop Lminus Lplus; let b24 := beta24 g m r K Ktop Lminus Lplus
    ((beta22Set g m r K Ktop Lminus Lplus).Nonempty →
      b21 < b22 ∧ b22 < 1 ∧ beta22Set g m r K Ktop Lminus Lplus = Set.Ioo b21 b22 ∧
      ∀ β ∈ Set.Ioo b21 b22,
        K (2 * θ + 1) < sSup (pbcMap g β '' Set.Icc (K (2 * τ)) (K (2 * τ + 1))) ∧
        ((sSup (pbcMap g β '' Set.Icc (K (2 * τ)) (K (2 * τ + 1))) : ℝ) : WithTop ℝ) <
          equilAt K (2 * (m + r)) Ktop (2 * θ + 2)) ∧
    ((beta24Set g m r K Ktop Lminus Lplus).Nonempty →
      b23 < b24 ∧ b24 < 1 ∧ beta24Set g m r K Ktop Lminus Lplus = Set.Ioo b23 b24 ∧
      ∀ β ∈ Set.Ioo b23 b24, sInf (pbcMap g β '' upperIcc (K (2 * θ + 1))
        (equilAt K (2 * (m + r)) Ktop (2 * θ + 2))) ∈ Set.Ioo (K (2 * τ)) (K (2 * τ + 1))) ∧
    (beta22Set g m r K Ktop Lminus Lplus = ∅ → ∀ β ∈ Set.Ioo b21 1,
      sSup (pbcMap g β '' Set.Icc (K 0) (K (2 * τ + 1))) ≤ K (2 * θ + 1)) ∧
    (beta24Set g m r K Ktop Lminus Lplus = ∅ → ∀ β ∈ Set.Ioo b23 1, K (2 * τ + 1) ≤
      sInf (pbcMap g β '' upperIcc (K (2 * θ + 1)) (equilAt K (2 * (m + r)) Ktop (2 * θ + 2)))) ∧
    ((beta22Set g m r K Ktop Lminus Lplus).Nonempty → b22 ≤ b23 → ∀ β > b22,
      sSup (pbcMap g β '' Set.Icc (K (2 * τ)) (K (2 * τ + 1))) ≤ K (2 * θ + 1)) ∧
    (HasActiveBeta2Window g m r K Ktop Lminus Lplus →
      blockBetaZero g m r K Ktop Lminus Lplus ≤ underBeta2 g m r K Ktop Lminus Lplus ∧
      barBeta2 g m r K Ktop Lminus Lplus < 1 ∧
      Set.Ioo (underBeta2 g m r K Ktop Lminus Lplus) (barBeta2 g m r K Ktop Lminus Lplus) =
        Set.Ioo b21 b22 ∩ Set.Ioo b23 b24) := by
  dsimp only; set τ := blockTau g m r K Ktop Lminus Lplus
  set θ := blockTheta g m r K Ktop Lminus Lplus; have hmap := h.toArbEquilibriaMap
  obtain ⟨_, _⟩ := blockTau_spec h hcirc; obtain ⟨_, _, _⟩ := blockTheta_spec h hcirc
  obtain ⟨_, hb21_ge, _, hb21_eq⟩ := beta21_bounds h hcirc
  obtain ⟨_, hb23_ge, _, hb23_eq⟩ := beta23_bounds h hcirc
  obtain ⟨R, hKR, hR_le, hR_eq⟩ := sInf_upperIcc_blockTheta_eq h hcirc
  have hτ_le1 : K (2 * τ) ≤ K (2 * τ + 1) := hmap.le_of_le (by omega) (by omega)
  have hτθ : K (2 * τ + 1) < K (2 * θ + 1) := hmap.lt_of_lt (by omega) (by omega)
  have heven_τ : ∀ x ∈ Set.Icc (K (2 * τ)) (K (2 * τ + 1)), 0 ≤ g x - x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · linarith [(hmap.isFixedPt_K (by omega : 2 * τ < 2 * (m + r))).eq]
    · rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · linarith [(hmap.isFixedPt_K (by omega : 2 * τ + 1 < 2 * (m + r))).eq]
      · exact hmap.even_sub_nonneg (by omega : 2 * τ < 2 * (m + r)) ⟨τ, by ring⟩
          (by rw [segIoo_of_add_one_lt (by omega)]; exact ⟨hgt, hlt⟩)
  have hanti_τ : Antitone (fun β ↦ sSup (pbcMap g β '' Set.Icc (K (2 * τ)) (K (2 * τ + 1)))) :=
    fun _ β₁ hle ↦ csSup_le ((Set.nonempty_Icc.mpr hτ_le1).image _) fun _ ⟨x, hx, he⟩ ↦
      le_trans (by rw [← he, pbcMap_apply, pbcMap_apply]; nlinarith [heven_τ x hx, hle])
        (le_csSup (pbc_bddA hmap.continuous _) ⟨x, hx, rfl⟩)
  have hodd_θ : ∀ x ∈ Set.Icc (K (2 * θ + 1)) R, g x - x ≤ 0 := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · linarith [(hmap.isFixedPt_K (by omega : 2 * θ + 1 < 2 * (m + r))).eq]
    · rcases lt_or_eq_of_le (le_trans (WithTop.coe_le_coe.mpr hx.2) hR_le) with hlt | heq_x
      · exact hmap.odd_sub_nonpos (by omega) ⟨θ, rfl⟩ (mem_segIoo_iff.mpr ⟨hgt, hlt⟩)
      · rcases lt_or_ge (2 * θ + 2) (2 * (m + r)) with hlt_mr | hge_mr
        · rw [equilAt_of_lt hlt_mr, WithTop.coe_eq_coe] at heq_x
          linarith [heq_x ▸ (hmap.isFixedPt_K hlt_mr).eq]
        · rw [equilAt_of_ge hge_mr] at heq_x; linarith [hmap.map_of_Ktop_eq heq_x.symm]
  have hmono_R : Monotone (fun β ↦ sInf (pbcMap g β '' Set.Icc (K (2 * θ + 1)) R)) :=
    fun β₁ _ hle ↦ le_csInf ((Set.nonempty_Icc.mpr hKR.le).image _) fun _ ⟨x, hx, he⟩ ↦
      le_trans (csInf_le (pbc_bddB hmap.continuous β₁) ⟨x, hx, rfl⟩)
        (by rw [← he, pbcMap_apply, pbcMap_apply]; nlinarith [hodd_θ x hx, hle])
  obtain ⟨_, ⟨γ₁, hγ₁, hn_τ⟩, _⟩ := sSup_Icc_upward hmap.continuous hτ_le1 hτθ
  obtain ⟨_, ⟨γ₂, hγ₂, hn_θ⟩, _⟩ := lt_sInf_Icc_upward hmap.continuous hτθ hKR.le
  have h22_main : (beta22Set g m r K Ktop Lminus Lplus).Nonempty →
      beta21 g m r K Ktop Lminus Lplus < beta22 g m r K Ktop Lminus Lplus ∧
      beta22 g m r K Ktop Lminus Lplus < 1 ∧ beta22Set g m r K Ktop Lminus Lplus =
        Set.Ioo (beta21 g m r K Ktop Lminus Lplus) (beta22 g m r K Ktop Lminus Lplus) :=
    fun hne ↦ beta22_def g m r K Ktop Lminus Lplus ▸ open_downward_Ioo_eq
      (fun _ hβ ↦ (mem_beta22Set.mp hβ).1) (isOpen_Ioo.inter (isOpen_lt continuous_const
        (continuous_sSup_sInf_pbcMap_Icc hmap.continuous hτ_le1).1))
      ⟨γ₁, hγ₁, fun β hβ hm ↦ not_lt_of_ge (hn_τ β hβ).le (mem_beta22Set.mp hm).2⟩
      (fun hx1 hle hy ↦ mem_beta22Set.mpr ⟨⟨hx1, lt_of_le_of_lt hle (mem_beta22Set.mp hy).1.2⟩,
        lt_of_lt_of_le (mem_beta22Set.mp hy).2 (hanti_τ hle)⟩) hne
  have h24_main : (beta24Set g m r K Ktop Lminus Lplus).Nonempty →
      beta23 g m r K Ktop Lminus Lplus < beta24 g m r K Ktop Lminus Lplus ∧
      beta24 g m r K Ktop Lminus Lplus < 1 ∧ beta24Set g m r K Ktop Lminus Lplus =
        Set.Ioo (beta23 g m r K Ktop Lminus Lplus) (beta24 g m r K Ktop Lminus Lplus) :=
    fun hne ↦ by
      rw [beta24_def]
      have hset : beta24Set g m r K Ktop Lminus Lplus =
          Set.Ioo (beta23 g m r K Ktop Lminus Lplus) 1 ∩
            {β | sInf (pbcMap g β '' Set.Icc (K (2 * θ + 1)) R) < K (2 * τ + 1)} := by
        ext β; simp only [mem_beta24Set, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hβ, h1⟩ ↦ ⟨hβ, (hR_eq β ⟨le_trans hb23_ge hβ.1.le, hβ.2.le⟩).2.1 ▸ h1⟩,
          fun ⟨hβ, h1⟩ ↦ ⟨hβ, (hR_eq β ⟨le_trans hb23_ge hβ.1.le, hβ.2.le⟩).2.1.symm ▸ h1⟩⟩
      refine open_downward_Ioo_eq (fun _ hβ ↦ (mem_beta24Set.mp hβ).1) (hset ▸ isOpen_Ioo.inter
        (isOpen_lt (continuous_sSup_sInf_pbcMap_Icc hmap.continuous hKR.le).2 continuous_const))
        ⟨γ₂, hγ₂, fun β hβ hm ↦ ?_⟩ (fun hx1 hle hy ↦ ?_) hne
      · rw [hset] at hm; exact not_lt_of_ge (hn_θ β hβ).le hm.2
      · rw [hset] at hy ⊢; exact ⟨⟨hx1, lt_of_le_of_lt hle hy.1.2⟩,
          lt_of_le_of_lt (hmono_R hle) hy.2⟩
  refine ⟨fun hne ↦ ?_, fun hne ↦ ?_, fun hemp β hβ ↦ ?_, fun hemp β hβ ↦ ?_,
    fun hne _ β hβ ↦ ?_, fun hwin ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h22_main hne
    exact ⟨h1, h2, h3, fun β hβ ↦ ⟨(mem_beta22Set.mp (h3 ▸ hβ)).2,
      (mem_beta21Set.mp (hb21_eq ▸ ⟨hβ.1, lt_trans hβ.2 h2⟩)).2.2⟩⟩
  · obtain ⟨h1, h2, h3⟩ := h24_main hne
    exact ⟨h1, h2, h3, fun β hβ ↦ ⟨(mem_beta23Set.mp (hb23_eq ▸ ⟨hβ.1, lt_trans hβ.2 h2⟩)).2.2,
      (mem_beta24Set.mp (h3 ▸ hβ)).2⟩⟩
  · have hle_τ : sSup (pbcMap g β '' Set.Icc (K (2 * τ)) (K (2 * τ + 1))) ≤ K (2 * θ + 1) := by
      have hnot : β ∉ beta22Set g m r K Ktop Lminus Lplus := hemp ▸ Set.notMem_empty β
      rw [mem_beta22Set, not_and, not_lt] at hnot; exact hnot hβ
    refine csSup_le ((Set.nonempty_Icc.mpr (hmap.le_of_le (by omega) (by omega))).image _) ?_
    rintro _ ⟨x, hx, rfl⟩; rcases le_or_gt x (K (2 * τ)) with hxτ | hxτ
    · have hdom := pbcMap_lt_blockLowerKappa_of_le_two_tau h hcirc
        ⟨lt_of_le_of_lt hb21_ge hβ.1, hβ.2⟩ ⟨hx.1, hxτ⟩
      exact le_trans (lt_of_lt_of_le hdom.1 hdom.2).le hle_τ
    · exact le_trans (le_csSup (pbc_bddA hmap.continuous β) ⟨x, ⟨hxτ.le, hx.2⟩, rfl⟩) hle_τ
  · have hnot : β ∉ beta24Set g m r K Ktop Lminus Lplus := hemp ▸ Set.notMem_empty β
    rw [mem_beta24Set, not_and, not_lt] at hnot; exact hnot hβ
  · obtain ⟨h1, h2, h3⟩ := h22_main hne
    have hnot : beta22 g m r K Ktop Lminus Lplus ∉ beta22Set g m r K Ktop Lminus Lplus :=
      h3 ▸ fun hm ↦ lt_irrefl _ hm.2
    rw [mem_beta22Set, not_and, not_lt] at hnot; exact le_trans (hanti_τ hβ.le) (hnot ⟨h1, h2⟩)
  · obtain ⟨_, h22_lt1, _⟩ := h22_main (hasActiveBeta2Window_iff.mp hwin).2.1
    refine ⟨le_trans hb21_ge (le_max_left _ _), lt_of_le_of_lt (min_le_left _ _) h22_lt1, ?_⟩
    rw [underBeta2_def, barBeta2_def]; ext β; simp [max_lt_iff, lt_min_iff]; tauto

end ThresholdTheorems

end Papers.arxiv_2208_08980
