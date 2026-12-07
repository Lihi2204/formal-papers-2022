module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea M. Tonello, Nunzio A. Letizia,
   "MIND: Maximum Mutual Information Based Neural Decoder", arXiv:2205.07061 (v2),
   https://arxiv.org/abs/2205.07061. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07061.Defs
public import Papers.arxiv_2205_07061.Discriminator
public import Papers.arxiv_2205_07061.BpskAwgn
public import Papers.arxiv_2205_07061.Supervised

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Supervised MIND Decoding Rules and Figure 2 Comparison

Formalization under standard Lean axioms of the supervised MIND decoding rule (Section 4.2,
Eq. (17) of Andrea M. Tonello and Nunzio A. Letizia, *MIND: Maximum Mutual Information Based
Neural Decoder*, `arXiv:2205.07061v2`), its totalization-safe ratio counterpart, and a formal
comparison between Eq. `\eqref{eq:metric}` and Figure 2 (`pics/ND_supervised_new.pdf`).

## Main declarations

* `supervisedDecoderScore`, `IsSupervisedMINDDecoder`, `supervisedDecoderScore_optimal_eq`,
  `isSupervisedMINDDecoder_optimal_tfae`, `exists_isSupervisedMINDDecoder`.
* `supervisedRatioScore`, `IsRatioSupervisedMINDDecoder`, `supervisedRatioScore_optimal_eq`,
  `isRatioSupervisedMINDDecoder_optimal_iff_isLogMAPDecoder`,
  `isSupervisedMINDDecoder_iff_isRatioSupervisedMINDDecoder`,
  `exists_isRatioSupervisedMINDDecoder`.
* `fig2LabelDiscriminator`, `fig2LabelDiscriminator_eq_optimal_iff`,
  `exists_fig2LabelDiscriminator_ne_optimal`, `not_fig2LabelDiscriminator_optimal`.

## Source correspondence

* `MIND.tex` (`arXiv:2205.07061v2`), Subsection 4.2:
  Eq. (17) and Figure 2 (`pics/ND_supervised_new.pdf`, ) vs.
  Eq. `\eqref{eq:metric}`.

## Formalization notes

* In Figure 2 (`pics/ND_supervised_new.pdf`,  in
  `MIND.tex:329-334`, `arXiv:2205.07061v2`), the output arrow
  labels omit the prior factor $P_X(\mathbf{x}_i)$ present in Eq. `\eqref{eq:metric}`
  (`MIND.tex:300`) and Eq. `\eqref{eq:new_discriminator_function}` (`MIND.tex:324-327`). Theorems
  `fig2LabelDiscriminator_eq_optimal_iff`, `exists_fig2LabelDiscriminator_ne_optimal`, and
  `not_fig2LabelDiscriminator_optimal` establish this separation on BPSK over real AWGN.
-/

@[expose] public section

namespace Papers.arxiv_2205_07061

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### Section 4.2c: Supervised MIND Decoding Rules (Eq. 17) -/

section SupervisedDecoding

/-- Supervised MIND decoding score $\log_2\bigl((1 - D_i(\mathbf{y})) / D_i(\mathbf{y})\bigr)$
for candidate codeword index `i : Fin M` and observation `y`. -/
noncomputable def supervisedDecoderScore {M : ℕ} {β : Type*}
    (D : Fin M → β → ℝ) (i : Fin M) (y : β) : ℝ :=
  Real.logb 2 ((1 - D i y) / D i y)

/-- Definitional unfolding of `supervisedDecoderScore`. -/
theorem supervisedDecoderScore_def {M : ℕ} {β : Type*} (D : Fin M → β → ℝ) :
    supervisedDecoderScore D = fun i y ↦ Real.logb 2 ((1 - D i y) / D i y) := rfl

/-- Pointwise evaluation of `supervisedDecoderScore`. -/
@[simp, grind =] theorem supervisedDecoderScore_apply {M : ℕ} {β : Type*}
    (D : Fin M → β → ℝ) (i : Fin M) (y : β) :
    supervisedDecoderScore D i y = Real.logb 2 ((1 - D i y) / D i y) := rfl

/-- A decoder `g : β → Fin M` is a **supervised MIND decoder** for `D` if
`supervisedDecoderScore D i y ≤ supervisedDecoderScore D (g y) y` for all `y` and `i`. -/
def IsSupervisedMINDDecoder {M : ℕ} {β : Type*}
    (D : Fin M → β → ℝ) (g : β → Fin M) : Prop :=
  ∀ (y : β) (i : Fin M), supervisedDecoderScore D i y ≤ supervisedDecoderScore D (g y) y

/-- Definitional unfolding of `IsSupervisedMINDDecoder`. -/
theorem isSupervisedMINDDecoder_def {M : ℕ} {β : Type*}
    (D : Fin M → β → ℝ) (g : β → Fin M) :
    IsSupervisedMINDDecoder D g =
      ∀ (y : β) (i : Fin M), supervisedDecoderScore D i y ≤ supervisedDecoderScore D (g y) y :=
  rfl

/-- Pointwise characterization of `IsSupervisedMINDDecoder`. -/
@[simp, grind =] theorem isSupervisedMINDDecoder_iff {M : ℕ} {β : Type*}
    (D : Fin M → β → ℝ) (g : β → Fin M) :
    IsSupervisedMINDDecoder D g ↔
      ∀ (y : β) (i : Fin M), supervisedDecoderScore D i y ≤ supervisedDecoderScore D (g y) y :=
  Iff.rfl

/-- At `D*`, `supervisedDecoderScore D* i y` equals `-posteriorInfo pXgivenY i y` whenever
`0 < pY y` and `0 ≤ pX i * pYgivenX i y`. -/
theorem supervisedDecoderScore_optimal_eq {M : ℕ} {β : Type*}
    {pY : β → ℝ} {pX : Fin M → ℝ} {pYgivenX pXgivenY : Fin M → β → ℝ} {i : Fin M} {y : β}
    (hy : 0 < pY y) (hjoint : 0 ≤ pX i * pYgivenX i y)
    (hbayes : pXgivenY i y * pY y = pX i * pYgivenX i y) :
    supervisedDecoderScore (optimalSupervisedDiscriminator pY pX pYgivenX) i y =
      -posteriorInfo pXgivenY i y := by
  rw [supervisedDecoderScore_apply, posteriorInfo_apply, neg_neg,
    ← posterior_eq_of_optimalSupervisedDiscriminator hy hjoint hbayes]

/-- Equivalence of supervised MIND decoding at `D*`, minimum a-posteriori information decoding,
maximum log-posterior decoding, and log-MAP decoding under strict joint positivity. -/
theorem isSupervisedMINDDecoder_optimal_tfae {M : ℕ} {β : Type*}
    (pY : β → ℝ) (pX : Fin M → ℝ) (pYgivenX pXgivenY : Fin M → β → ℝ) (g : β → Fin M)
    (hpY : ∀ y : β, 0 < pY y) (hjoint : ∀ (i : Fin M) (y : β), 0 < pX i * pYgivenX i y)
    (hbayes : ∀ (i : Fin M) (y : β), pXgivenY i y * pY y = pX i * pYgivenX i y) :
    List.TFAE
      [IsSupervisedMINDDecoder (optimalSupervisedDiscriminator pY pX pYgivenX) g,
       IsMinPosteriorInfoDecoder (posteriorInfo pXgivenY) id g,
       IsMaxLogPosteriorDecoder pXgivenY id g, IsLogMAPDecoder pXgivenY id g] := by
  have hpos : ∀ (y : β) (i : Fin M), 0 < pXgivenY (id i) y := fun y i ↦ by
    have hdiv : pXgivenY i y = (pX i * pYgivenX i y) / pY y :=
      eq_div_of_mul_eq (hpY y).ne' (hbayes i y)
    simpa [id, hdiv] using div_pos (hjoint i y) (hpY y)
  have htfae := isLogMAPDecoder_tfae pXgivenY id g hpos
  tfae_have 1 ↔ 2 := by
    rw [isSupervisedMINDDecoder_iff, isMinPosteriorInfoDecoder_iff]
    refine forall₂_congr fun y i ↦ ?_
    rw [supervisedDecoderScore_optimal_eq (hpY y) (hjoint i y).le (hbayes i y),
      supervisedDecoderScore_optimal_eq (hpY y) (hjoint (g y) y).le (hbayes (g y) y),
      id_eq, id_eq, neg_le_neg_iff]
  tfae_have 2 ↔ 3 := htfae.out 1 2
  tfae_have 3 ↔ 4 := htfae.out 2 3
  tfae_finish

/-- Existence of a supervised MIND decoder for any discriminator `D` whenever `[NeZero M]`. -/
theorem exists_isSupervisedMINDDecoder {M : ℕ} [NeZero M] {β : Type*} (D : Fin M → β → ℝ) :
    ∃ g : β → Fin M, IsSupervisedMINDDecoder D g := by
  classical
  choose g hg using fun y : β ↦
    Finset.exists_max_image Finset.univ (fun i : Fin M ↦ supervisedDecoderScore D i y)
      Finset.univ_nonempty
  exact ⟨g, fun y i ↦ (hg y).2 i (Finset.mem_univ i)⟩

/-- Totalization-safe ratio decoding score `(1 - D i y) / D i y` for codeword `i` and `y`. -/
noncomputable def supervisedRatioScore {M : ℕ} {β : Type*}
    (D : Fin M → β → ℝ) (i : Fin M) (y : β) : ℝ :=
  (1 - D i y) / D i y

/-- Definitional unfolding of `supervisedRatioScore`. -/
theorem supervisedRatioScore_def {M : ℕ} {β : Type*} (D : Fin M → β → ℝ) :
    supervisedRatioScore D = fun i y ↦ (1 - D i y) / D i y := rfl

/-- Pointwise evaluation of `supervisedRatioScore`. -/
@[simp, grind =] theorem supervisedRatioScore_apply {M : ℕ} {β : Type*}
    (D : Fin M → β → ℝ) (i : Fin M) (y : β) :
    supervisedRatioScore D i y = (1 - D i y) / D i y := rfl

/-- A decoder `g : β → Fin M` is a **ratio supervised MIND decoder** for `D` if
`supervisedRatioScore D i y ≤ supervisedRatioScore D (g y) y` for all `y` and `i`. -/
def IsRatioSupervisedMINDDecoder {M : ℕ} {β : Type*}
    (D : Fin M → β → ℝ) (g : β → Fin M) : Prop :=
  ∀ (y : β) (i : Fin M), supervisedRatioScore D i y ≤ supervisedRatioScore D (g y) y

/-- Definitional unfolding of `IsRatioSupervisedMINDDecoder`. -/
theorem isRatioSupervisedMINDDecoder_def {M : ℕ} {β : Type*}
    (D : Fin M → β → ℝ) (g : β → Fin M) :
    IsRatioSupervisedMINDDecoder D g =
      ∀ (y : β) (i : Fin M), supervisedRatioScore D i y ≤ supervisedRatioScore D (g y) y := rfl

/-- Pointwise characterization of `IsRatioSupervisedMINDDecoder`. -/
@[simp, grind =] theorem isRatioSupervisedMINDDecoder_iff {M : ℕ} {β : Type*}
    (D : Fin M → β → ℝ) (g : β → Fin M) :
    IsRatioSupervisedMINDDecoder D g ↔
      ∀ (y : β) (i : Fin M), supervisedRatioScore D i y ≤ supervisedRatioScore D (g y) y :=
  Iff.rfl

/-- At `D*`, `supervisedRatioScore D* i y` recovers `pXgivenY i y` for all nonnegative joint
densities `0 ≤ pX i * pYgivenX i y`. -/
theorem supervisedRatioScore_optimal_eq {M : ℕ} {β : Type*}
    {pY : β → ℝ} {pX : Fin M → ℝ} {pYgivenX pXgivenY : Fin M → β → ℝ} {i : Fin M} {y : β}
    (hy : 0 < pY y) (hjoint : 0 ≤ pX i * pYgivenX i y)
    (hbayes : pXgivenY i y * pY y = pX i * pYgivenX i y) :
    supervisedRatioScore (optimalSupervisedDiscriminator pY pX pYgivenX) i y = pXgivenY i y := by
  rw [supervisedRatioScore_apply, ← posterior_eq_of_optimalSupervisedDiscriminator hy hjoint hbayes]

/-- Equivalence between `IsRatioSupervisedMINDDecoder` at `D*` and `IsLogMAPDecoder` for all
nonnegative joint densities `0 ≤ pX i * pYgivenX i y` without `Real.logb 2 0 = 0` inversion. -/
theorem isRatioSupervisedMINDDecoder_optimal_iff_isLogMAPDecoder {M : ℕ} {β : Type*}
    (pY : β → ℝ) (pX : Fin M → ℝ) (pYgivenX pXgivenY : Fin M → β → ℝ) (g : β → Fin M)
    (hpY : ∀ y : β, 0 < pY y) (hjoint : ∀ (i : Fin M) (y : β), 0 ≤ pX i * pYgivenX i y)
    (hbayes : ∀ (i : Fin M) (y : β), pXgivenY i y * pY y = pX i * pYgivenX i y) :
    IsRatioSupervisedMINDDecoder (optimalSupervisedDiscriminator pY pX pYgivenX) g ↔
      IsLogMAPDecoder pXgivenY id g := by
  rw [isRatioSupervisedMINDDecoder_iff, isLogMAPDecoder_iff]
  refine forall₂_congr fun y i ↦ ?_
  rw [supervisedRatioScore_optimal_eq (hpY y) (hjoint i y) (hbayes i y),
    supervisedRatioScore_optimal_eq (hpY y) (hjoint (g y) y) (hbayes (g y) y), id_eq, id_eq]

/-- When `D i y ∈ Set.Ioo (0 : ℝ) 1` everywhere, `IsSupervisedMINDDecoder` and
`IsRatioSupervisedMINDDecoder` coincide. -/
theorem isSupervisedMINDDecoder_iff_isRatioSupervisedMINDDecoder {M : ℕ} {β : Type*}
    (D : Fin M → β → ℝ) (g : β → Fin M)
    (hD : ∀ (y : β) (i : Fin M), D i y ∈ Set.Ioo (0 : ℝ) 1) :
    IsSupervisedMINDDecoder D g ↔ IsRatioSupervisedMINDDecoder D g := by
  rw [isSupervisedMINDDecoder_iff, isRatioSupervisedMINDDecoder_iff]
  refine forall₂_congr fun y i ↦ ?_
  have hpos1 : 0 < supervisedRatioScore D i y := div_pos (sub_pos.mpr (hD y i).2) (hD y i).1
  have hpos2 : 0 < supervisedRatioScore D (g y) y :=
    div_pos (sub_pos.mpr (hD y (g y)).2) (hD y (g y)).1
  rw [supervisedDecoderScore_apply, ← supervisedRatioScore_apply,
    supervisedDecoderScore_apply, ← supervisedRatioScore_apply]
  exact ⟨fun h ↦ le_of_not_gt fun hlt ↦ (Real.logb_lt_logb one_lt_two hpos2 hlt).not_ge h,
    Real.logb_le_logb_of_le one_lt_two hpos1⟩

/-- Existence of a ratio supervised MIND decoder for any discriminator `D` when `[NeZero M]`. -/
theorem exists_isRatioSupervisedMINDDecoder {M : ℕ} [NeZero M] {β : Type*}
    (D : Fin M → β → ℝ) : ∃ g : β → Fin M, IsRatioSupervisedMINDDecoder D g := by
  classical
  choose g hg using fun y : β ↦
    Finset.exists_max_image Finset.univ (fun i : Fin M ↦ supervisedRatioScore D i y)
      Finset.univ_nonempty
  exact ⟨g, fun y i ↦ (hg y).2 i (Finset.mem_univ i)⟩

end SupervisedDecoding

/-! ### Section 4.2d: Figure 2 Output Label Comparison and Disproof -/

section FigureComparison

/-- Unprior-weighted discriminator formula `pY y / (pY y + pYgivenX i y)` printed on the output
arrows of Figure 2 (`pics/ND_supervised_new.pdf`, ). -/
noncomputable def fig2LabelDiscriminator {M : ℕ} {β : Type*}
    (pY : β → ℝ) (pYgivenX : Fin M → β → ℝ) (i : Fin M) (y : β) : ℝ :=
  pY y / (pY y + pYgivenX i y)

/-- Definitional unfolding of `fig2LabelDiscriminator`. -/
theorem fig2LabelDiscriminator_def {M : ℕ} {β : Type*}
    (pY : β → ℝ) (pYgivenX : Fin M → β → ℝ) :
    fig2LabelDiscriminator pY pYgivenX = fun i y ↦ pY y / (pY y + pYgivenX i y) := rfl

/-- Pointwise evaluation of `fig2LabelDiscriminator`. -/
@[simp, grind =] theorem fig2LabelDiscriminator_apply {M : ℕ} {β : Type*}
    (pY : β → ℝ) (pYgivenX : Fin M → β → ℝ) (i : Fin M) (y : β) :
    fig2LabelDiscriminator pY pYgivenX i y = pY y / (pY y + pYgivenX i y) := rfl

/-- Whenever `pY y > 0` and `pYgivenX i y > 0`, `fig2LabelDiscriminator` agrees with
`optimalSupervisedDiscriminator` if and only if `pX i = 1`. -/
theorem fig2LabelDiscriminator_eq_optimal_iff {M : ℕ} {β : Type*}
    {pY : β → ℝ} {pX : Fin M → ℝ} {pYgivenX : Fin M → β → ℝ} {i : Fin M} {y : β}
    (hy : 0 < pY y) (hyx : 0 < pYgivenX i y) :
    fig2LabelDiscriminator pY pYgivenX i y =
        optimalSupervisedDiscriminator pY pX pYgivenX i y ↔ pX i = 1 := by
  rw [fig2LabelDiscriminator_apply, optimalSupervisedDiscriminator_apply]
  constructor
  · intro h
    have hden1 : 0 < pY y + pYgivenX i y := add_pos hy hyx
    have hden2 : pY y + pX i * pYgivenX i y ≠ 0 := fun heq ↦
      (div_pos hy hden1).ne' (by rwa [heq, div_zero] at h)
    have hcross : pY y * (pY y + pX i * pYgivenX i y) = pY y * (pY y + pYgivenX i y) :=
      (div_eq_div_iff hden1.ne' hden2).mp h
    exact mul_right_cancel₀ hyx.ne' (by nlinarith)
  · intro hpX; rw [hpX, one_mul]

private lemma isProbabilityMeasure_gaussianUnit (i : Fin 2) :
    IsProbabilityMeasure (volume.withDensity (fun y : ℝ ↦
      ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal (if i = 0 then 1 else -1) 1 y))) where
  measure_univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hsplit : (fun y : ℝ ↦ ENNReal.ofReal (gaussianPDFReal (if i = 0 then 1 else -1) 1 y)) =
        gaussianPDF (if i = 0 then 1 else -1) 1 := by ext y; rw [gaussianPDF_def]
    rw [hsplit, lintegral_gaussianPDF_eq_one _ one_ne_zero]

/-- Concrete BPSK over AWGN counterexample showing that the unprior-weighted Figure 2 output
label differs from `optimalSupervisedDiscriminator`, violates posterior mass normalization, and
yields strictly smaller supervised objective value `supervisedVectorValue`. -/
theorem exists_fig2LabelDiscriminator_ne_optimal :
    let pX : PMF (Fin 2) := PMF.uniformFintype (Fin 2)
    let pYgivenX : Fin 2 → ℝ → ℝ :=
      fun i y ↦ ProbabilityTheory.gaussianPDFReal (if i = 0 then 1 else -1) 1 y
    let pY : ℝ → ℝ := bpskAwgnOutputDensity 1
    let P_Y : Measure ℝ := bpskAwgnOutputMeasure 1
    let P_YgivenX : Fin 2 → Measure ℝ :=
      fun i ↦ volume.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX i y))
    let Dfig : Fin 2 → ℝ → ℝ := fig2LabelDiscriminator pY pYgivenX
    let Dopt : Fin 2 → ℝ → ℝ :=
      optimalSupervisedDiscriminator pY (fun i ↦ (pX i).toReal) pYgivenX
    Dfig 0 0 ≠ Dopt 0 0 ∧ (∑ i : Fin 2, (1 - Dfig i 0) / Dfig i 0) = 2 ∧
      (∑ i : Fin 2, (1 - Dopt i 0) / Dopt i 0) = 1 ∧
      supervisedVectorValue pX P_Y P_YgivenX Dfig <
        supervisedVectorValue pX P_Y P_YgivenX Dopt := by
  intro pX pYgivenX pY P_Y P_YgivenX Dfig Dopt
  have hg1_pos : 0 < gaussianPDFReal 1 1 0 := gaussianPDFReal_pos 1 1 0 one_ne_zero
  have hg_sym : gaussianPDFReal (-1) 1 0 = gaussianPDFReal 1 1 0 := by simp [gaussianPDFReal_def]
  have hpY0 : pY 0 = gaussianPDFReal 1 1 0 := by
    simp only [pY, bpskAwgnOutputDensity_apply, hg_sym]; ring
  have hne : Dfig 0 0 ≠ Dopt 0 0 := fun heq ↦ by
    have hpX0 : (pX 0).toReal = 1 :=
      (fig2LabelDiscriminator_eq_optimal_iff (hpY0 ▸ hg1_pos) hg1_pos).mp heq
    norm_num [pX, PMF.uniformFintype_apply] at hpX0
  have h0 : pYgivenX 0 0 = gaussianPDFReal 1 1 0 := rfl
  have h1 : pYgivenX 1 0 = gaussianPDFReal (-1) 1 0 := rfl
  have hsum_fig : (∑ i : Fin 2, (1 - Dfig i 0) / Dfig i 0) = 2 := by
    rw [Fin.sum_univ_two]
    simp only [Dfig, fig2LabelDiscriminator_apply, h0, h1, hpY0, hg_sym]
    field_simp [hg1_pos.ne']; norm_num
  have hsum_opt : (∑ i : Fin 2, (1 - Dopt i 0) / Dopt i 0) = 1 := by
    rw [Fin.sum_univ_two]
    simp only [Dopt, optimalSupervisedDiscriminator_apply, pX, PMF.uniformFintype_apply,
      Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      h0, h1, hpY0, hg_sym]
    field_simp [hg1_pos.ne']; norm_num
  have hprobY := isProbabilityMeasure_bpskAwgnOutputMeasure one_ne_zero
  have hprobYX : ∀ i : Fin 2, IsProbabilityMeasure (P_YgivenX i) :=
    isProbabilityMeasure_gaussianUnit
  have hpY_meas : Measurable pY := ((measurable_gaussianPDFReal 1 1).const_mul _).add
    ((measurable_gaussianPDFReal (-1) 1).const_mul _)
  have hpY_on : ∀ y ∈ (Set.univ : Set ℝ), 0 < pY y := fun y _ ↦ add_pos
    (mul_pos (by norm_num) (gaussianPDFReal_pos 1 1 y one_ne_zero))
    (mul_pos (by norm_num) (gaussianPDFReal_pos (-1) 1 y one_ne_zero))
  have hpYX_meas : ∀ i : Fin 2, Measurable (pYgivenX i) := fun _ ↦ measurable_gaussianPDFReal _ 1
  have hpYX_nn : ∀ (i : Fin 2) (y : ℝ), 0 ≤ pYgivenX i y := fun _ y ↦ gaussianPDFReal_nonneg _ 1 y
  have hDfig_Ioo : ∀ (i : Fin 2) (y : ℝ), y ∈ (Set.univ : Set ℝ) → Dfig i y ∈ Set.Ioo (0 : ℝ) 1 :=
    fun i y _ ↦ optimalDiscriminatorRatio_mem_Ioo (hpY_on y trivial)
      (gaussianPDFReal_pos _ 1 y one_ne_zero)
  have hopt_int := fun i : Fin 2 ↦ integrable_optimalSupervisedDiscriminator_log
    (fun _ : Fin 2 ↦ (1 : ℝ)) pYgivenX i zero_le_one hpY_meas hpY_on
    (fun _ hy' ↦ False.elim (hy' trivial)) (bpskAwgnOutputMeasure_def 1) (hpYX_meas i)
    (hpYX_nn i) (fun _ hy' ↦ False.elim (hy' trivial)) rfl
  have hDfig_int1 : ∀ i : Fin 2, Integrable (fun y : ℝ ↦ Real.log (Dfig i y)) P_Y := fun i ↦ by
    simpa [Dfig, fig2LabelDiscriminator_apply, optimalSupervisedDiscriminator_apply] using
      (hopt_int i).1
  have hDfig_int2 : ∀ i : Fin 2, Integrable (fun y : ℝ ↦ Real.log (1 - Dfig i y)) (P_YgivenX i) :=
    fun i ↦ by
      simpa [Dfig, fig2LabelDiscriminator_apply, optimalSupervisedDiscriminator_apply] using
        (hopt_int i).2
  have hle := supervisedVectorValue_le_optimal pX pYgivenX hpY_meas hpY_on
    (fun _ hy' ↦ False.elim (hy' trivial)) (bpskAwgnOutputMeasure_def 1) hpYX_meas hpYX_nn
    (fun _ _ hy' ↦ False.elim (hy' trivial)) (fun _ ↦ rfl) hDfig_Ioo hDfig_int1 hDfig_int2
  refine ⟨hne, hsum_fig, hsum_opt, lt_of_le_of_ne hle fun heq ↦ ?_⟩
  have hae := ((supervisedVectorValue_eq_optimal_iff pX pYgivenX hpY_meas hpY_on
    (fun _ hy' ↦ False.elim (hy' trivial)) (bpskAwgnOutputMeasure_def 1) hpYX_meas hpYX_nn
    (fun _ _ hy' ↦ False.elim (hy' trivial)) (fun _ ↦ rfl) hDfig_Ioo hDfig_int1
    hDfig_int2).mp heq) 0
  rw [Measure.restrict_univ] at hae
  have hne_all : ∀ y : ℝ, Dfig 0 y ≠ Dopt 0 y := fun y hy' ↦ by
    have hpX0 : (pX 0).toReal = 1 :=
      (fig2LabelDiscriminator_eq_optimal_iff (hpY_on y trivial)
        (gaussianPDFReal_pos 1 1 y one_ne_zero)).mp hy'
    norm_num [pX, PMF.uniformFintype_apply] at hpX0
  have hzero : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) = 0 :=
    measure_mono_null (fun y _ ↦ hne_all y) (ae_iff.mp hae)
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at hzero
  exact one_ne_zero hzero

/-- Explicit refutation of Figure 2 (`pics/ND_supervised_new.pdf`): across strictly positive
probability models on `ℝ`, `fig2LabelDiscriminator` neither coincides with
`optimalSupervisedDiscriminator` nor maximizes the supervised objective `supervisedVectorValue`. -/
theorem not_fig2LabelDiscriminator_optimal :
    (¬ ∀ (pX : PMF (Fin 2)) (pYgivenX : Fin 2 → ℝ → ℝ),
      (∀ i : Fin 2, 0 < (pX i).toReal) → (∀ i : Fin 2, Measurable (pYgivenX i)) →
      (∀ (i : Fin 2) (y : ℝ), 0 < pYgivenX i y) → (∀ i : Fin 2,
        IsProbabilityMeasure (volume.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX i y)))) →
      fig2LabelDiscriminator (supervisedMarginalDensity pX pYgivenX) pYgivenX =
        optimalSupervisedDiscriminator (supervisedMarginalDensity pX pYgivenX)
          (fun i ↦ (pX i).toReal) pYgivenX) ∧
    (¬ ∀ (pX : PMF (Fin 2)) (pYgivenX : Fin 2 → ℝ → ℝ),
      (∀ i : Fin 2, 0 < (pX i).toReal) → (∀ i : Fin 2, Measurable (pYgivenX i)) →
      (∀ (i : Fin 2) (y : ℝ), 0 < pYgivenX i y) → (∀ i : Fin 2,
        IsProbabilityMeasure (volume.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX i y)))) →
      ∀ D : Fin 2 → ℝ → ℝ, (∀ (i : Fin 2) (y : ℝ), D i y ∈ Set.Ioo (0 : ℝ) 1) →
        (∀ i : Fin 2, Integrable (fun y : ℝ ↦ Real.log (D i y))
          (supervisedMarginalMeasure volume pX pYgivenX)) →
        (∀ i : Fin 2, Integrable (fun y : ℝ ↦ Real.log (1 - D i y))
          (volume.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX i y)))) →
        supervisedVectorValue pX (supervisedMarginalMeasure volume pX pYgivenX)
            (fun i ↦ volume.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX i y))) D ≤
          supervisedVectorValue pX (supervisedMarginalMeasure volume pX pYgivenX)
            (fun i ↦ volume.withDensity (fun y ↦ ENNReal.ofReal (pYgivenX i y)))
            (fig2LabelDiscriminator (supervisedMarginalDensity pX pYgivenX) pYgivenX)) := by
  let pX : PMF (Fin 2) := PMF.uniformFintype (Fin 2)
  let pYgivenX : Fin 2 → ℝ → ℝ :=
    fun i y ↦ ProbabilityTheory.gaussianPDFReal (if i = 0 then 1 else -1) 1 y
  have hpX_pos : ∀ i : Fin 2, 0 < (pX i).toReal := fun i ↦ by simp [pX, PMF.uniformFintype_apply]
  have hpYX_meas : ∀ i : Fin 2, Measurable (pYgivenX i) := fun _ ↦ measurable_gaussianPDFReal _ 1
  have hpYX_pos : ∀ (i : Fin 2) (y : ℝ), 0 < pYgivenX i y :=
    fun _ y ↦ gaussianPDFReal_pos _ 1 y one_ne_zero
  have hpY_eq : supervisedMarginalDensity pX pYgivenX = bpskAwgnOutputDensity 1 := by
    ext y; rw [supervisedMarginalDensity_apply, Fin.sum_univ_two, bpskAwgnOutputDensity_apply]
    simp [pX, pYgivenX, PMF.uniformFintype_apply]
  have hPY_eq : supervisedMarginalMeasure volume pX pYgivenX = bpskAwgnOutputMeasure 1 := by
    rw [supervisedMarginalMeasure_def, bpskAwgnOutputMeasure_def, hpY_eq]
  obtain ⟨hne, _, _, hlt⟩ := exists_fig2LabelDiscriminator_ne_optimal
  refine ⟨fun h ↦ hne ?_, fun h ↦ ?_⟩
  · have heq := h pX pYgivenX hpX_pos hpYX_meas hpYX_pos isProbabilityMeasure_gaussianUnit
    rw [hpY_eq] at heq; exact congrFun (congrFun heq 0) 0
  · let Dopt := optimalSupervisedDiscriminator (supervisedMarginalDensity pX pYgivenX)
      (fun i ↦ (pX i).toReal) pYgivenX
    have hpY_on : ∀ y ∈ (Set.univ : Set ℝ), 0 < supervisedMarginalDensity pX pYgivenX y :=
      fun y _ ↦ by
        rw [hpY_eq, bpskAwgnOutputDensity_apply]
        exact add_pos (mul_pos (by norm_num) (gaussianPDFReal_pos 1 1 y one_ne_zero))
          (mul_pos (by norm_num) (gaussianPDFReal_pos (-1) 1 y one_ne_zero))
    let _ := isProbabilityMeasure_supervisedMarginalMeasure pX hpYX_meas
      (fun i y ↦ (hpYX_pos i y).le) isProbabilityMeasure_gaussianUnit
    let _ := isProbabilityMeasure_gaussianUnit
    have hDopt_Ioo : ∀ (i : Fin 2) (y : ℝ), Dopt i y ∈ Set.Ioo (0 : ℝ) 1 := fun i y ↦
      optimalSupervisedDiscriminator_mem_Ioo (hpY_on y trivial)
        (mul_pos (hpX_pos i) (hpYX_pos i y))
    have hDopt_int := fun i : Fin 2 ↦ integrable_optimalSupervisedDiscriminator_log
      (fun j ↦ (pX j).toReal) pYgivenX i (hpX_pos i).le
      (measurable_supervisedMarginalDensity pX hpYX_meas) hpY_on
      (fun _ hy' ↦ False.elim (hy' trivial)) (supervisedMarginalMeasure_def volume pX pYgivenX)
      (hpYX_meas i) (fun y ↦ (hpYX_pos i y).le)
      (fun _ hy' ↦ False.elim (hy' trivial)) rfl
    have hle := h pX pYgivenX hpX_pos hpYX_meas hpYX_pos isProbabilityMeasure_gaussianUnit
      Dopt hDopt_Ioo (fun i ↦ (hDopt_int i).1) (fun i ↦ (hDopt_int i).2)
    dsimp only [Dopt] at hle; rw [hpY_eq, hPY_eq] at hle; exact (not_le_of_gt hlt) hle

end FigureComparison

end Papers.arxiv_2205_07061
