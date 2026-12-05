module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Wilkening, Xinyu Zhao, "Spatially
   quasi-periodic bifurcations from periodic traveling water waves and a method for detecting
   bifurcations using signed singular values", arXiv:2208.05954 (v2),
   https://arxiv.org/abs/2208.05954v2, DOI: https://doi.org/10.1016/j.jcp.2023.111954. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05954.BlochBifurcation

import Mathlib.Analysis.Complex.Basic

/-!
# Real/Even Trigonometric Subspace Decompositions and Block-Diagonal Linearization

This module formalizes the real/even trigonometric Fourier coordinates `(a_l, b_l)`, the orthogonal
subspaces `\mathcal{X}_\sigma^{\mathrm{const}}`, `\mathcal{X}_\sigma^{\mathrm{per}}`,
`\mathcal{Y}_\sigma^{\mathrm{per}}`, `\mathcal{X}_\sigma^{(l_2)}`, `\mathcal{Y}_\sigma^{(l_2)}`,
`\mathcal{X}_\sigma^{\mathrm{qua}}`, `\mathcal{Y}_\sigma^{\mathrm{qua}}`, and `\mathcal{X}_\sigma`,
their direct-sum decompositions, and the block-diagonal action and kernel splitting of
`D_q \mathcal{R}[q^{\mathrm{per}}]` from Section 3.1 of Wilkening and Zhao (`arXiv:2208.05954v2`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2208_05954.trigCosCoeff`, `trigSinCoeff`, `evalR_im_eq_zero_iff_trigCoeffs_real`,
  `evalR_neg_eq_self_iff_trigSinCoeff_eq_zero`: real/even trigonometric coordinates and Fourier
  characterizations of real-valued and even torus functions.
* `Papers.arxiv_2208_05954.constSubspace`, `evenPeriodicSubspace`, `oddPeriodicSubspace`,
  `evenQuasiSliceSubspace`, `oddQuasiSliceSubspace`, `evenQuasiSubspace`, `oddQuasiSubspace`,
  `evenZeroMeanSubspace`: orthogonal trigonometric subspaces, pairwise orthogonality, and unique
  direct-sum decompositions (`periodicSubspace_eq_sup`, `sliceSubspace_sup_neg_eq`,
  `top_eq_sup_VXY`, `existsUnique_decomp_VXY`, `evenZeroMeanSubspace_eq_sup`).
* `Papers.arxiv_2208_05954.hasSum_linResidualCLM_varphiMode`, `hasSum_linResidualCLM_psiMode`,
  `linResidualCLM_mem_evenPeriodicSubspace`, `linResidualCLM_mem_evenQuasiSliceSubspace`,
  `linResidualCLM_mem_evenZeroMeanSubspace`, `linResidualCLM_ker_split_evenZeroMean`: Hilbert-space
  action of `D_q \mathcal{R}[q^{\mathrm{per}}]` on `\varphi_l` and `\psi_l`, block invariance, and
  periodic/quasi-periodic kernel splitting on `\mathcal{X}_\sigma`.

## Source correspondence

* `bifurcation.tex` `eq:varphi:def` and lines 1470–1515: `trigCosCoeff`, `trigSinCoeff`,
  `coeff_eq_trigCosCoeff_add_I_mul_trigSinCoeff`, `evalR_im_eq_zero_iff_trigCoeffs_real`,
  `evalR_neg_eq_self_iff_trigSinCoeff_eq_zero`, `trigCoeffs_eq_re_im_of_real`.
* `bifurcation.tex` `eq:XY:spaces`, `eq:VXY`, `eq:Xsig:def`: `constSubspace`,
  `evenPeriodicSubspace`, `oddPeriodicSubspace`, `evenQuasiSliceSubspace`, `oddQuasiSliceSubspace`,
  `evenQuasiSubspace`, `oddQuasiSubspace`, `evenZeroMeanSubspace`, `periodicSubspace_eq_sup`,
  `sliceSubspace_sup_neg_eq`, `top_eq_sup_VXY`, `evenZeroMeanSubspace_eq_sup`.
* `bifurcation.tex` `eq:dot:R:tau:b`, `eq:DqR:phi:psi`, `rmk:X:block`, `rmk:eta:mean`:
  `linResidualCLM_varphiMode_zero`, `linResidualCLM_param_mem_evenPeriodicSubspace`,
  `hasSum_linResidualCLM_varphiMode`, `hasSum_linResidualCLM_psiMode`,
  `linResidualCLM_mem_evenPeriodicSubspace`, `linResidualCLM_mem_evenQuasiSliceSubspace`,
  `linResidualCLM_ker_split_evenZeroMean`.

## Formalization Notes

None.
-/

public section

open Complex MeasureTheory
open scoped ComplexInnerProductSpace InnerProductSpace Real

namespace Papers.arxiv_2208_05954

/-! ### Section 1: Real/Even Trigonometric Coordinates and Orthogonal Subspaces -/

private noncomputable def modeFilter {σ : ℝ} (P : ℤ × ℤ → Prop) [DecidablePred P]
    (f : AnalyticTorusFn σ) : AnalyticTorusFn σ :=
  AnalyticTorusFn.ofCoeffOfSummable (fun j ↦ if P j then f.coeff j else 0)
    ((AnalyticTorusFn.hasSum_norm_sq_coeff f).summable.of_nonneg_of_le
      (fun _ ↦ by positivity) fun j ↦ by
        split_ifs
        · exact le_rfl
        · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
          positivity)

private theorem coeff_modeFilter {σ : ℝ} (P : ℤ × ℤ → Prop) [DecidablePred P]
    (f : AnalyticTorusFn σ) (j : ℤ × ℤ) :
    (modeFilter P f).coeff j = if P j then f.coeff j else 0 :=
  AnalyticTorusFn.coeff_ofCoeffOfSummable _ _ j

/-- Cosine trigonometric Fourier coordinate `a_l = (\hat{f}_l + \hat{f}_{-l}) / 2`. -/
noncomputable def trigCosCoeff {σ : ℝ} (f : AnalyticTorusFn σ) (l : ℤ × ℤ) : ℂ :=
  (f.coeff l + f.coeff (-l)) / 2

theorem trigCosCoeff_def {σ : ℝ} (f : AnalyticTorusFn σ) (l : ℤ × ℤ) :
    trigCosCoeff f l = (f.coeff l + f.coeff (-l)) / 2 := by rw [trigCosCoeff]

/-- Sine trigonometric Fourier coordinate `b_l = (\hat{f}_l - \hat{f}_{-l}) / (2i)`. -/
noncomputable def trigSinCoeff {σ : ℝ} (f : AnalyticTorusFn σ) (l : ℤ × ℤ) : ℂ :=
  (f.coeff l - f.coeff (-l)) / (2 * Complex.I)

theorem trigSinCoeff_def {σ : ℝ} (f : AnalyticTorusFn σ) (l : ℤ × ℤ) :
    trigSinCoeff f l = (f.coeff l - f.coeff (-l)) / (2 * Complex.I) := by rw [trigSinCoeff]

@[simp] theorem trigCosCoeff_zero {σ : ℝ} (f : AnalyticTorusFn σ) :
    trigCosCoeff f (0, 0) = f.coeff (0, 0) := by
  rw [trigCosCoeff_def, show -((0, 0) : ℤ × ℤ) = (0, 0) by decide]; ring

@[simp] theorem trigSinCoeff_zero {σ : ℝ} (f : AnalyticTorusFn σ) :
    trigSinCoeff f (0, 0) = 0 := by
  rw [trigSinCoeff_def, show -((0, 0) : ℤ × ℤ) = (0, 0) by decide]; simp

/-- Recovery of `\hat{f}_l = a_l + i b_l` from trigonometric coordinates. -/
theorem coeff_eq_trigCosCoeff_add_I_mul_trigSinCoeff {σ : ℝ} (f : AnalyticTorusFn σ)
    (l : ℤ × ℤ) : f.coeff l = trigCosCoeff f l + Complex.I * trigSinCoeff f l := by
  rw [trigCosCoeff_def, trigSinCoeff_def]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp; ring

/-- Recovery of `\hat{f}_{-l} = a_l - i b_l` from trigonometric coordinates. -/
theorem coeff_neg_eq_trigCosCoeff_sub_I_mul_trigSinCoeff {σ : ℝ} (f : AnalyticTorusFn σ)
    (l : ℤ × ℤ) : f.coeff (-l) = trigCosCoeff f l - Complex.I * trigSinCoeff f l := by
  rw [trigCosCoeff_def, trigSinCoeff_def]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp; ring

/-- Partition of `ℤ × ℤ` into `(0, 0)`, `modeLattice`, and `-modeLattice`. -/
theorem modeLattice_trichotomy (j : ℤ × ℤ) :
    j = (0, 0) ∨ j ∈ modeLattice ∨ -j ∈ modeLattice := by
  rcases j with ⟨j₁, j₂⟩
  simp only [mem_modeLattice_iff, Prod.fst_neg, Prod.snd_neg, Prod.mk.injEq]
  rcases lt_trichotomy j₂ 0 with hlt | rfl | hgt
  · exact Or.inr (Or.inr (Or.inl (neg_pos.mpr hlt)))
  · rcases lt_trichotomy j₁ 0 with h1lt | rfl | h1gt
    · exact Or.inr (Or.inr (Or.inr ⟨neg_zero, neg_pos.mpr h1lt⟩))
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl (Or.inr ⟨rfl, h1gt⟩))
  · exact Or.inr (Or.inl (Or.inl hgt))

/-- Every element of `modeLattice` is non-zero. -/
theorem ne_zero_of_mem_modeLattice {l : ℤ × ℤ} (hl : l ∈ modeLattice) : l ≠ (0, 0) := by
  intro h0; rw [h0, mem_modeLattice_iff] at hl; omega

/-- Real-valuedness characterization in terms of the trigonometric coordinates `(a_l, b_l)`. -/
theorem evalR_im_eq_zero_iff_trigCoeffs_real {σ : ℝ} (hσ : 0 < σ) (f : AnalyticTorusFn σ) :
    (∀ α : ℝ × ℝ, (f.evalR α).im = 0) ↔
      (f.coeff (0, 0)).im = 0 ∧
        ∀ l ∈ modeLattice, (trigCosCoeff f l).im = 0 ∧ (trigSinCoeff f l).im = 0 := by
  rw [evalR_im_eq_zero_iff_coeff_neg_eq_conj hσ f]
  constructor
  · intro h
    refine ⟨Complex.conj_eq_iff_im.mp (by simpa using (h (0, 0)).symm), fun l _ ↦ ?_⟩
    have hnl : f.coeff l = starRingEnd ℂ (f.coeff (-l)) := by simpa using h (-l)
    refine ⟨?_, ?_⟩
    · rw [← Complex.conj_eq_iff_im, trigCosCoeff_def]
      simp only [map_div₀, map_add, map_ofNat, ← h l, ← hnl, add_comm]
    · rw [← Complex.conj_eq_iff_im, trigSinCoeff_def]
      simp only [map_div₀, map_sub, map_mul, map_ofNat, Complex.conj_I, ← h l, ← hnl]; ring
  · rintro ⟨h0, hlat⟩ j
    rcases modeLattice_trichotomy j with rfl | hj | hnj
    · simpa using (Complex.conj_eq_iff_im.mpr h0).symm
    · obtain ⟨ha, hb⟩ := hlat j hj
      rw [coeff_eq_trigCosCoeff_add_I_mul_trigSinCoeff f j,
        coeff_neg_eq_trigCosCoeff_sub_I_mul_trigSinCoeff f j]
      simp only [map_add, map_mul, Complex.conj_I, Complex.conj_eq_iff_im.mpr ha,
        Complex.conj_eq_iff_im.mpr hb]; ring
    · obtain ⟨ha, hb⟩ := hlat (-j) hnj
      have h2 := coeff_neg_eq_trigCosCoeff_sub_I_mul_trigSinCoeff f (-j)
      rw [neg_neg] at h2
      rw [coeff_eq_trigCosCoeff_add_I_mul_trigSinCoeff f (-j), h2]
      simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_eq_iff_im.mpr ha,
        Complex.conj_eq_iff_im.mpr hb]; ring

/-- Evenness characterization in terms of the vanishing of all sine coordinates `b_l`. -/
theorem evalR_neg_eq_self_iff_trigSinCoeff_eq_zero {σ : ℝ} (hσ : 0 < σ) (f : AnalyticTorusFn σ) :
    (∀ α : ℝ × ℝ, f.evalR (-α) = f.evalR α) ↔ ∀ l ∈ modeLattice, trigSinCoeff f l = 0 := by
  rw [evalR_neg_eq_self_iff_coeff_neg_eq hσ f]
  constructor
  · intro h l _; rw [trigSinCoeff_def, h l, sub_self, zero_div]
  · intro h j
    rcases modeLattice_trichotomy j with rfl | hj | hnj
    · rfl
    · have h0 := h j hj; rw [trigSinCoeff_def, div_eq_zero_iff] at h0
      exact (sub_eq_zero.mp (h0.resolve_right (mul_ne_zero two_ne_zero Complex.I_ne_zero))).symm
    · have h0 := h (-j) hnj; rw [trigSinCoeff_def, neg_neg, div_eq_zero_iff] at h0
      exact sub_eq_zero.mp (h0.resolve_right (mul_ne_zero two_ne_zero Complex.I_ne_zero))

/-- For a real-valued torus function, `a_l = Re \hat{f}_l` and `b_l = Im \hat{f}_l`. -/
theorem trigCoeffs_eq_re_im_of_real {σ : ℝ} (hσ : 0 < σ) (f : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (f.evalR α).im = 0) (l : ℤ × ℤ) :
    trigCosCoeff f l = ((f.coeff l).re : ℂ) ∧ trigSinCoeff f l = ((f.coeff l).im : ℂ) := by
  have h := (evalR_im_eq_zero_iff_coeff_neg_eq_conj hσ f).mp hreal l
  refine ⟨?_, ?_⟩
  · rw [trigCosCoeff_def, h, Complex.add_conj]; push_cast; ring
  · rw [trigSinCoeff_def, h, Complex.sub_conj]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast; field_simp

/-! #### Orthogonal Submodules `\mathcal{X}_\sigma`, `\mathcal{Y}_\sigma` and Decompositions -/

/-- Constant-function subspace `\mathcal{X}_\sigma^{\mathrm{const}}`. -/
def constSubspace (σ : ℝ) : Submodule ℂ (AnalyticTorusFn σ) where
  carrier := {f | ∀ j : ℤ × ℤ, j ≠ (0, 0) → f.coeff j = 0}
  zero_mem' _ _ := AnalyticTorusFn.coeff_zero σ _
  add_mem' hf hg j hj := by simp [hf j hj, hg j hj]
  smul_mem' _ _ hf j hj := by simp [hf j hj]

@[simp] theorem mem_constSubspace_iff {σ : ℝ} {f : AnalyticTorusFn σ} :
    f ∈ constSubspace σ ↔ ∀ j : ℤ × ℤ, j ≠ (0, 0) → f.coeff j = 0 := Iff.rfl

/-- Even zero-mean periodic subspace `\mathcal{X}_\sigma^{\mathrm{per}}`. -/
def evenPeriodicSubspace (σ : ℝ) : Submodule ℂ (AnalyticTorusFn σ) where
  carrier := {f | f ∈ periodicSubspace σ ∧ f.coeff (0, 0) = 0 ∧ ∀ j, f.coeff (-j) = f.coeff j}
  zero_mem' := ⟨Submodule.zero_mem _, by simp, fun _ ↦ by simp⟩
  add_mem' hf hg := ⟨Submodule.add_mem _ hf.1 hg.1, by simp [hf.2.1, hg.2.1],
    fun j ↦ by simp [hf.2.2 j, hg.2.2 j]⟩
  smul_mem' c _ hf := ⟨Submodule.smul_mem _ c hf.1, by simp [hf.2.1],
    fun j ↦ by simp [hf.2.2 j]⟩

@[simp] theorem mem_evenPeriodicSubspace_iff {σ : ℝ} {f : AnalyticTorusFn σ} :
    f ∈ evenPeriodicSubspace σ ↔
      f ∈ periodicSubspace σ ∧ f.coeff (0, 0) = 0 ∧ ∀ j, f.coeff (-j) = f.coeff j := Iff.rfl

/-- Odd periodic subspace `\mathcal{Y}_\sigma^{\mathrm{per}}`. -/
def oddPeriodicSubspace (σ : ℝ) : Submodule ℂ (AnalyticTorusFn σ) where
  carrier := {f | f ∈ periodicSubspace σ ∧ ∀ j, f.coeff (-j) = -f.coeff j}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ ↦ by simp⟩
  add_mem' hf hg := ⟨Submodule.add_mem _ hf.1 hg.1, fun j ↦ by simp [hf.2 j, hg.2 j]; ring⟩
  smul_mem' c _ hf := ⟨Submodule.smul_mem _ c hf.1, fun j ↦ by simp [hf.2 j]⟩

@[simp] theorem mem_oddPeriodicSubspace_iff {σ : ℝ} {f : AnalyticTorusFn σ} :
    f ∈ oddPeriodicSubspace σ ↔
      f ∈ periodicSubspace σ ∧ ∀ j, f.coeff (-j) = -f.coeff j := Iff.rfl

/-- Even quasi-periodic slice subspace `\mathcal{X}_\sigma^{(l_2)}` supported on `j_2 = \pm l_2`. -/
def evenQuasiSliceSubspace (σ : ℝ) (l₂ : ℤ) : Submodule ℂ (AnalyticTorusFn σ) where
  carrier := {f | (∀ j₁ j₂ : ℤ, j₂ ≠ l₂ ∧ j₂ ≠ -l₂ → f.coeff (j₁, j₂) = 0) ∧
    ∀ j, f.coeff (-j) = f.coeff j}
  zero_mem' := ⟨fun _ _ _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' hf hg := ⟨fun j₁ j₂ h ↦ by simp [hf.1 j₁ j₂ h, hg.1 j₁ j₂ h],
    fun j ↦ by simp [hf.2 j, hg.2 j]⟩
  smul_mem' _ _ hf := ⟨fun j₁ j₂ h ↦ by simp [hf.1 j₁ j₂ h], fun j ↦ by simp [hf.2 j]⟩

@[simp] theorem mem_evenQuasiSliceSubspace_iff {σ : ℝ} {l₂ : ℤ} {f : AnalyticTorusFn σ} :
    f ∈ evenQuasiSliceSubspace σ l₂ ↔
      (∀ j₁ j₂ : ℤ, j₂ ≠ l₂ ∧ j₂ ≠ -l₂ → f.coeff (j₁, j₂) = 0) ∧
        ∀ j, f.coeff (-j) = f.coeff j := Iff.rfl

/-- Odd quasi-periodic slice subspace `\mathcal{Y}_\sigma^{(l_2)}` supported on `j_2 = \pm l_2`. -/
def oddQuasiSliceSubspace (σ : ℝ) (l₂ : ℤ) : Submodule ℂ (AnalyticTorusFn σ) where
  carrier := {f | (∀ j₁ j₂ : ℤ, j₂ ≠ l₂ ∧ j₂ ≠ -l₂ → f.coeff (j₁, j₂) = 0) ∧
    ∀ j, f.coeff (-j) = -f.coeff j}
  zero_mem' := ⟨fun _ _ _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' hf hg := ⟨fun j₁ j₂ h ↦ by simp [hf.1 j₁ j₂ h, hg.1 j₁ j₂ h],
    fun j ↦ by simp [hf.2 j, hg.2 j]; ring⟩
  smul_mem' _ _ hf := ⟨fun j₁ j₂ h ↦ by simp [hf.1 j₁ j₂ h], fun j ↦ by simp [hf.2 j]⟩

@[simp] theorem mem_oddQuasiSliceSubspace_iff {σ : ℝ} {l₂ : ℤ} {f : AnalyticTorusFn σ} :
    f ∈ oddQuasiSliceSubspace σ l₂ ↔
      (∀ j₁ j₂ : ℤ, j₂ ≠ l₂ ∧ j₂ ≠ -l₂ → f.coeff (j₁, j₂) = 0) ∧
        ∀ j, f.coeff (-j) = -f.coeff j := Iff.rfl

/-- Even quasi-periodic subspace `\mathcal{X}_\sigma^{\mathrm{qua}}`. -/
def evenQuasiSubspace (σ : ℝ) : Submodule ℂ (AnalyticTorusFn σ) where
  carrier := {f | f ∈ quasiPeriodicSubspace σ ∧ ∀ j, f.coeff (-j) = f.coeff j}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ ↦ by simp⟩
  add_mem' hf hg := ⟨Submodule.add_mem _ hf.1 hg.1, fun j ↦ by simp [hf.2 j, hg.2 j]⟩
  smul_mem' c _ hf := ⟨Submodule.smul_mem _ c hf.1, fun j ↦ by simp [hf.2 j]⟩

@[simp] theorem mem_evenQuasiSubspace_iff {σ : ℝ} {f : AnalyticTorusFn σ} :
    f ∈ evenQuasiSubspace σ ↔
      f ∈ quasiPeriodicSubspace σ ∧ ∀ j, f.coeff (-j) = f.coeff j := Iff.rfl

/-- Odd quasi-periodic subspace `\mathcal{Y}_\sigma^{\mathrm{qua}}`. -/
def oddQuasiSubspace (σ : ℝ) : Submodule ℂ (AnalyticTorusFn σ) where
  carrier := {f | f ∈ quasiPeriodicSubspace σ ∧ ∀ j, f.coeff (-j) = -f.coeff j}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ ↦ by simp⟩
  add_mem' hf hg := ⟨Submodule.add_mem _ hf.1 hg.1, fun j ↦ by simp [hf.2 j, hg.2 j]; ring⟩
  smul_mem' c _ hf := ⟨Submodule.smul_mem _ c hf.1, fun j ↦ by simp [hf.2 j]⟩

@[simp] theorem mem_oddQuasiSubspace_iff {σ : ℝ} {f : AnalyticTorusFn σ} :
    f ∈ oddQuasiSubspace σ ↔
      f ∈ quasiPeriodicSubspace σ ∧ ∀ j, f.coeff (-j) = -f.coeff j := Iff.rfl

/-- Even zero-mean subspace `\mathcal{X}_\sigma`. -/
def evenZeroMeanSubspace (σ : ℝ) : Submodule ℂ (AnalyticTorusFn σ) where
  carrier := {f | f.coeff (0, 0) = 0 ∧ ∀ j, f.coeff (-j) = f.coeff j}
  zero_mem' := ⟨by simp, fun _ ↦ by simp⟩
  add_mem' hf hg := ⟨by simp [hf.1, hg.1], fun j ↦ by simp [hf.2 j, hg.2 j]⟩
  smul_mem' _ _ hf := ⟨by simp [hf.1], fun j ↦ by simp [hf.2 j]⟩

@[simp] theorem mem_evenZeroMeanSubspace_iff {σ : ℝ} {f : AnalyticTorusFn σ} :
    f ∈ evenZeroMeanSubspace σ ↔ f.coeff (0, 0) = 0 ∧ ∀ j, f.coeff (-j) = f.coeff j := Iff.rfl

/-- Constant mode `\varphi_{0, 0}` belongs to `\mathcal{X}_\sigma^{\mathrm{const}}`. -/
theorem varphiMode_zero_mem_constSubspace (σ : ℝ) : varphiMode σ (0, 0) ∈ constSubspace σ :=
  fun _ hj ↦ by simp [hj]

/-- Periodic cosine mode `\varphi_{l_1, 0}` (`l_1 > 0`) belongs to
`\mathcal{X}_\sigma^{\mathrm{per}}`. -/
theorem varphiMode_mem_evenPeriodicSubspace (σ : ℝ) {l₁ : ℤ} (hl₁ : 0 < l₁) :
    varphiMode σ (l₁, 0) ∈ evenPeriodicSubspace σ := by
  have hne : (l₁, (0 : ℤ)) ≠ (0, 0) := fun h ↦ hl₁.ne' (Prod.ext_iff.mp h).1
  refine ⟨fun _ _ hj₂ ↦ by simp [hne, Prod.ext_iff, hj₂],
    by simp [hne, Prod.ext_iff, hl₁.ne', hl₁.ne], fun j ↦ ?_⟩
  simp only [coeff_varphiMode, hne, ↓reduceIte, neg_eq_iff_eq_neg, neg_neg]; ring

/-- Periodic sine mode `\psi_{l_1, 0}` belongs to `\mathcal{Y}_\sigma^{\mathrm{per}}`. -/
theorem psiMode_mem_oddPeriodicSubspace (σ : ℝ) (l₁ : ℤ) :
    psiMode σ (l₁, 0) ∈ oddPeriodicSubspace σ :=
  ⟨fun _ _ hj₂ ↦ by simp [Prod.ext_iff, hj₂], fun j ↦ by
    simp only [coeff_psiMode, neg_eq_iff_eq_neg, neg_neg]; split_ifs <;> ring⟩

/-- Quasi-periodic cosine mode `\varphi_{l_1, l_2}` (`l_2 > 0`) belongs to
`\mathcal{X}_\sigma^{(l_2)}`. -/
theorem varphiMode_mem_evenQuasiSliceSubspace (σ : ℝ) (l₁ : ℤ) {l₂ : ℤ} (hl₂ : 0 < l₂) :
    varphiMode σ (l₁, l₂) ∈ evenQuasiSliceSubspace σ l₂ := by
  have hne : (l₁, l₂) ≠ (0, 0) := fun h ↦ hl₂.ne' (Prod.ext_iff.mp h).2
  refine ⟨fun _ _ ⟨h1, h2⟩ ↦ by simp [hne, Prod.ext_iff, h1, h2], fun j ↦ ?_⟩
  simp only [coeff_varphiMode, hne, ↓reduceIte, neg_eq_iff_eq_neg, neg_neg]; ring

/-- Quasi-periodic sine mode `\psi_{l_1, l_2}` belongs to `\mathcal{Y}_\sigma^{(l_2)}`. -/
theorem psiMode_mem_oddQuasiSliceSubspace (σ : ℝ) (l₁ l₂ : ℤ) :
    psiMode σ (l₁, l₂) ∈ oddQuasiSliceSubspace σ l₂ :=
  ⟨fun _ _ ⟨h1, h2⟩ ↦ by simp [Prod.ext_iff, h1, h2], fun j ↦ by
    simp only [coeff_psiMode, neg_eq_iff_eq_neg, neg_neg]; split_ifs <;> ring⟩

private theorem inner_eq_zero_of_even_odd {σ : ℝ} {f g : AnalyticTorusFn σ}
    (hf : ∀ j, f.coeff (-j) = f.coeff j) (hg : ∀ j, g.coeff (-j) = -g.coeff j) : ⟪f, g⟫_ℂ = 0 := by
  have hneg : ⟪f, g⟫_ℂ = -⟪f, g⟫_ℂ := by
    rw [(AnalyticTorusFn.hasSum_inner_coeff f g).tsum_eq.symm, ← tsum_neg,
      ← (Equiv.neg (ℤ × ℤ)).tsum_eq]
    refine tsum_congr fun j ↦ ?_
    simp only [Equiv.neg_apply, hf j, hg j, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, abs_neg]; ring
  exact (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * ⟪f, g⟫_ℂ = 0)).resolve_left
    two_ne_zero

private theorem inner_eq_zero_of_disjoint_support {σ : ℝ} {f g : AnalyticTorusFn σ}
    (h : ∀ j : ℤ × ℤ, f.coeff j = 0 ∨ g.coeff j = 0) : ⟪f, g⟫_ℂ = 0 :=
  (AnalyticTorusFn.hasSum_inner_coeff f g).unique
    (hasSum_zero.congr_fun fun j ↦ by rcases h j with hf | hg <;> [simp [hf]; simp [hg]])

private theorem coeff_zero_of_odd {σ : ℝ} {f : AnalyticTorusFn σ}
    (hf : ∀ j, f.coeff (-j) = -f.coeff j) : f.coeff (0, 0) = 0 := by
  have h := hf (0, 0); rw [show -((0, 0) : ℤ × ℤ) = (0, 0) by decide] at h
  exact (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * f.coeff (0, 0) = 0)).resolve_left
    two_ne_zero

private theorem eq_zero_of_even_add_odd {σ : ℝ} {fe fo : AnalyticTorusFn σ}
    (hfe : ∀ j, fe.coeff (-j) = fe.coeff j) (hfo : ∀ j, fo.coeff (-j) = -fo.coeff j)
    (hsum : fe + fo = 0) : fe = 0 ∧ fo = 0 := by
  have he0 : fe = 0 := AnalyticTorusFn.ext_coeff fun j ↦ by
    have h1 := congrArg (fun g : AnalyticTorusFn σ ↦ g.coeff j) hsum
    have h2 := congrArg (fun g : AnalyticTorusFn σ ↦ g.coeff (-j)) hsum
    simp only [AnalyticTorusFn.coeff_add, AnalyticTorusFn.coeff_zero, hfe j, hfo j] at h1 h2 ⊢
    exact (mul_eq_zero.mp (by linear_combination h1 + h2 : (2 : ℂ) * fe.coeff j = 0)).resolve_left
      two_ne_zero
  exact ⟨he0, by rwa [he0, zero_add] at hsum⟩

/-- Orthogonality of `\mathcal{X}_\sigma^{\mathrm{const}}` and
`\mathcal{X}_\sigma^{\mathrm{per}}`. -/
theorem constSubspace_ortho_evenPeriodicSubspace (σ : ℝ) :
    constSubspace σ ⟂ evenPeriodicSubspace σ := fun _ hf _ hg ↦
  inner_eq_zero_of_disjoint_support fun j ↦
    if hj : j = (0, 0) then Or.inl (hj ▸ hg.2.1) else Or.inr (hf j hj)

/-- Orthogonality of `\mathcal{X}_\sigma^{\mathrm{const}}` and
`\mathcal{Y}_\sigma^{\mathrm{per}}`. -/
theorem constSubspace_ortho_oddPeriodicSubspace (σ : ℝ) :
    constSubspace σ ⟂ oddPeriodicSubspace σ := fun _ hf _ hg ↦
  inner_eq_zero_of_disjoint_support fun j ↦
    if hj : j = (0, 0) then Or.inl (hj ▸ coeff_zero_of_odd hg.2) else Or.inr (hf j hj)

/-- Orthogonality of `\mathcal{X}_\sigma^{\mathrm{const}}` and
`\mathcal{X}_\sigma^{\mathrm{qua}}`. -/
theorem constSubspace_ortho_evenQuasiSubspace (σ : ℝ) :
    constSubspace σ ⟂ evenQuasiSubspace σ := fun _ hf _ hg ↦
  inner_eq_zero_of_disjoint_support fun j ↦
    if hj : j = (0, 0) then Or.inl (hj ▸ hg.1 0) else Or.inr (hf j hj)

/-- Orthogonality of `\mathcal{X}_\sigma^{\mathrm{const}}` and
`\mathcal{Y}_\sigma^{\mathrm{qua}}`. -/
theorem constSubspace_ortho_oddQuasiSubspace (σ : ℝ) :
    constSubspace σ ⟂ oddQuasiSubspace σ := fun _ hf _ hg ↦
  inner_eq_zero_of_disjoint_support fun j ↦
    if hj : j = (0, 0) then Or.inl (hj ▸ hg.1 0) else Or.inr (hf j hj)

/-- Orthogonality of `\mathcal{X}_\sigma^{\mathrm{per}}` and `\mathcal{Y}_\sigma^{\mathrm{per}}`. -/
theorem evenPeriodicSubspace_ortho_oddPeriodicSubspace (σ : ℝ) :
    evenPeriodicSubspace σ ⟂ oddPeriodicSubspace σ := fun _ hf _ hg ↦ by
  rw [← inner_conj_symm, inner_eq_zero_of_even_odd hf.2.2 hg.2, map_zero]

/-- Orthogonality of `\mathcal{X}_\sigma^{\mathrm{per}}` and `\mathcal{X}_\sigma^{\mathrm{qua}}`. -/
theorem evenPeriodicSubspace_ortho_evenQuasiSubspace (σ : ℝ) :
    evenPeriodicSubspace σ ⟂ evenQuasiSubspace σ := fun _ hf _ hg ↦
  inner_eq_zero_of_disjoint_support fun ⟨j₁, j₂⟩ ↦
    if hj₂ : j₂ = 0 then Or.inl (hj₂ ▸ hg.1 j₁) else Or.inr (hf.1 j₁ j₂ hj₂)

/-- Orthogonality of `\mathcal{X}_\sigma^{\mathrm{per}}` and `\mathcal{Y}_\sigma^{\mathrm{qua}}`. -/
theorem evenPeriodicSubspace_ortho_oddQuasiSubspace (σ : ℝ) :
    evenPeriodicSubspace σ ⟂ oddQuasiSubspace σ := fun _ hf _ hg ↦
  inner_eq_zero_of_disjoint_support fun ⟨j₁, j₂⟩ ↦
    if hj₂ : j₂ = 0 then Or.inl (hj₂ ▸ hg.1 j₁) else Or.inr (hf.1 j₁ j₂ hj₂)

/-- Orthogonality of `\mathcal{Y}_\sigma^{\mathrm{per}}` and `\mathcal{X}_\sigma^{\mathrm{qua}}`. -/
theorem oddPeriodicSubspace_ortho_evenQuasiSubspace (σ : ℝ) :
    oddPeriodicSubspace σ ⟂ evenQuasiSubspace σ := fun _ hf _ hg ↦
  inner_eq_zero_of_disjoint_support fun ⟨j₁, j₂⟩ ↦
    if hj₂ : j₂ = 0 then Or.inl (hj₂ ▸ hg.1 j₁) else Or.inr (hf.1 j₁ j₂ hj₂)

/-- Orthogonality of `\mathcal{Y}_\sigma^{\mathrm{per}}` and `\mathcal{Y}_\sigma^{\mathrm{qua}}`. -/
theorem oddPeriodicSubspace_ortho_oddQuasiSubspace (σ : ℝ) :
    oddPeriodicSubspace σ ⟂ oddQuasiSubspace σ := fun _ hf _ hg ↦
  inner_eq_zero_of_disjoint_support fun ⟨j₁, j₂⟩ ↦
    if hj₂ : j₂ = 0 then Or.inl (hj₂ ▸ hg.1 j₁) else Or.inr (hf.1 j₁ j₂ hj₂)

/-- Orthogonality of `\mathcal{X}_\sigma^{\mathrm{qua}}` and `\mathcal{Y}_\sigma^{\mathrm{qua}}`. -/
theorem evenQuasiSubspace_ortho_oddQuasiSubspace (σ : ℝ) :
    evenQuasiSubspace σ ⟂ oddQuasiSubspace σ := fun _ hf _ hg ↦ by
  rw [← inner_conj_symm, inner_eq_zero_of_even_odd hf.2 hg.2, map_zero]

/-- Pairwise orthogonality of distinct even quasi-periodic slices `\mathcal{X}_\sigma^{(l_2)}`. -/
theorem evenQuasiSliceSubspace_ortho (σ : ℝ) {l₂ l₂' : ℤ}
    (hl₂ : 0 < l₂) (hl₂' : 0 < l₂') (hne : l₂ ≠ l₂') :
    evenQuasiSliceSubspace σ l₂ ⟂ evenQuasiSliceSubspace σ l₂' := fun _ hf _ hg ↦
  inner_eq_zero_of_disjoint_support fun ⟨j₁, j₂⟩ ↦ by
    by_cases h : j₂ = l₂ ∨ j₂ = -l₂
    · exact Or.inl (hg.1 j₁ j₂ ⟨by omega, by omega⟩)
    · push Not at h; exact Or.inr (hf.1 j₁ j₂ h)

/-- Pairwise orthogonality of distinct odd quasi-periodic slices `\mathcal{Y}_\sigma^{(l_2)}`. -/
theorem oddQuasiSliceSubspace_ortho (σ : ℝ) {l₂ l₂' : ℤ}
    (hl₂ : 0 < l₂) (hl₂' : 0 < l₂') (hne : l₂ ≠ l₂') :
    oddQuasiSliceSubspace σ l₂ ⟂ oddQuasiSliceSubspace σ l₂' := fun _ hf _ hg ↦
  inner_eq_zero_of_disjoint_support fun ⟨j₁, j₂⟩ ↦ by
    by_cases h : j₂ = l₂ ∨ j₂ = -l₂
    · exact Or.inl (hg.1 j₁ j₂ ⟨by omega, by omega⟩)
    · push Not at h; exact Or.inr (hf.1 j₁ j₂ h)

/-- Orthogonality of `\mathcal{X}_\sigma^{(l_2)}` and `\mathcal{Y}_\sigma^{(l_2)}`. -/
theorem evenQuasiSliceSubspace_ortho_oddQuasiSliceSubspace (σ : ℝ) (l₂ : ℤ) :
    evenQuasiSliceSubspace σ l₂ ⟂ oddQuasiSliceSubspace σ l₂ := fun _ hf _ hg ↦ by
  rw [← inner_conj_symm, inner_eq_zero_of_even_odd hf.2 hg.2, map_zero]

/-- Orthogonal decomposition of the periodic subspace into constant, even zero-mean, and odd
components. -/
theorem periodicSubspace_eq_sup (σ : ℝ) :
    periodicSubspace σ = constSubspace σ ⊔ evenPeriodicSubspace σ ⊔ oddPeriodicSubspace σ := by
  apply le_antisymm
  · intro f hf
    let fc := projZeroCLM σ f
    let fz := projCLM σ f
    let fe := (1 / 2 : ℂ) • (fz + reflectFn fz)
    let fo := (1 / 2 : ℂ) • (fz - reflectFn fz)
    have hfc : fc ∈ constSubspace σ := fun _ hj ↦ by simp [fc, hj]
    have hfz : fz ∈ periodicSubspace σ := fun j₁ j₂ hj₂ ↦ by
      simp only [fz, coeff_projCLM]; split_ifs <;> [rfl; exact hf j₁ j₂ hj₂]
    have href : reflectFn fz ∈ periodicSubspace σ := fun j₁ j₂ hj₂ ↦ by
      rw [coeff_reflectFn]; exact hfz (-j₁) (-j₂) (neg_ne_zero.mpr hj₂)
    have hfe : fe ∈ evenPeriodicSubspace σ :=
      ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ hfz href), by simp [fe, fz],
       fun _ ↦ by simp [fe, add_comm]⟩
    have hfo : fo ∈ oddPeriodicSubspace σ :=
      ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ hfz href), fun _ ↦ by simp [fo]; ring⟩
    have hsum : f = fc + fe + fo := AnalyticTorusFn.ext_coeff fun j ↦ by
      simp only [fc, fe, fo, fz, AnalyticTorusFn.coeff_add, AnalyticTorusFn.coeff_smul,
        AnalyticTorusFn.coeff_sub, coeff_reflectFn, coeff_projZeroCLM, coeff_projCLM]
      by_cases hj : j = (0, 0) <;> [simp [hj]; (simp [hj]; ring)]
    rw [hsum]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.add_mem _ (Submodule.mem_sup_left hfc)
        (Submodule.mem_sup_right hfe)))
      (Submodule.mem_sup_right hfo)
  · exact sup_le (sup_le (fun _ hf j₁ j₂ hj₂ ↦ hf (j₁, j₂) fun h ↦ hj₂ (Prod.ext_iff.mp h).2)
      (fun _ hf ↦ hf.1)) (fun _ hf ↦ hf.1)

/-- Unique decomposition of any `f ∈ periodicSubspace σ`. -/
theorem existsUnique_decomp_periodicSubspace {σ : ℝ} {f : AnalyticTorusFn σ}
    (hf : f ∈ periodicSubspace σ) :
    ∃! t : constSubspace σ × evenPeriodicSubspace σ × oddPeriodicSubspace σ,
      f = t.1.1 + t.2.1.1 + t.2.2.1 := by
  have hmem : f ∈ constSubspace σ ⊔ evenPeriodicSubspace σ ⊔ oddPeriodicSubspace σ := by
    rwa [← periodicSubspace_eq_sup]
  rw [Submodule.mem_sup] at hmem; rcases hmem with ⟨u, hu, fo, hfo, rfl⟩
  rw [Submodule.mem_sup] at hu; rcases hu with ⟨fc, hfc, fe, hfe, rfl⟩
  refine ⟨⟨⟨fc, hfc⟩, ⟨fe, hfe⟩, ⟨fo, hfo⟩⟩, rfl, ?_⟩
  rintro ⟨⟨fc', hfc'⟩, ⟨fe', hfe'⟩, ⟨fo', hfo'⟩⟩ heq
  have hdiff : (fc' - fc) + (fe' - fe) + (fo' - fo) = 0 := by
    have : fc' + fe' + fo' - (fc + fe + fo) = 0 := sub_eq_zero.mpr heq.symm
    rw [← this]; abel
  have hdc := Submodule.sub_mem _ hfc' hfc
  have hde := Submodule.sub_mem _ hfe' hfe
  have hdo := Submodule.sub_mem _ hfo' hfo
  have hc0 : fc' - fc = 0 := AnalyticTorusFn.ext_coeff fun j ↦ by
    rw [AnalyticTorusFn.coeff_zero]
    by_cases hj : j = (0, 0)
    · subst hj
      simpa [AnalyticTorusFn.coeff_add, hde.2.1, coeff_zero_of_odd hdo.2] using
        congrArg (fun g : AnalyticTorusFn σ ↦ g.coeff (0, 0)) hdiff
    · exact hdc j hj
  obtain ⟨he0, ho0⟩ := eq_zero_of_even_add_odd hde.2.2 hdo.2 (by rwa [hc0, zero_add] at hdiff)
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp hc0))
    (Prod.ext (Subtype.ext (sub_eq_zero.mp he0)) (Subtype.ext (sub_eq_zero.mp ho0)))

private theorem mem_slicePair_of_supp {σ : ℝ} {l₂ : ℤ} (hl₂ : 0 < l₂) {f : AnalyticTorusFn σ}
    (hf : ∀ j₁ j₂ : ℤ, j₂ ≠ l₂ ∧ j₂ ≠ -l₂ → f.coeff (j₁, j₂) = 0) :
    f ∈ sliceSubspace σ l₂ ⊔ sliceSubspace σ (-l₂) := by
  let f₁ := modeFilter (fun j ↦ j.2 = l₂) f
  let f₂ := modeFilter (fun j ↦ j.2 = -l₂) f
  have hf₁ : f₁ ∈ sliceSubspace σ l₂ := fun _ _ hj₂ ↦ by simp [f₁, coeff_modeFilter, hj₂]
  have hf₂ : f₂ ∈ sliceSubspace σ (-l₂) := fun _ _ hj₂ ↦ by simp [f₂, coeff_modeFilter, hj₂]
  have hsum : f = f₁ + f₂ := AnalyticTorusFn.ext_coeff fun ⟨j₁, j₂⟩ ↦ by
    simp only [f₁, f₂, AnalyticTorusFn.coeff_add, coeff_modeFilter]
    by_cases h1 : j₂ = l₂
    · subst h1
      have hne : j₂ ≠ -j₂ := by omega
      simp [hne]
    · by_cases h2 : j₂ = -l₂
      · subst h2
        have hne : -l₂ ≠ l₂ := by omega
        simp [hne]
      · simp [h1, h2, hf j₁ j₂ ⟨h1, h2⟩]
  rw [hsum]; exact Submodule.add_mem _ (Submodule.mem_sup_left hf₁) (Submodule.mem_sup_right hf₂)

/-- Orthogonal even/odd decomposition of a conjugate pair of horizontal slices (`l₂ ≥ 1`). -/
theorem sliceSubspace_sup_neg_eq (σ : ℝ) {l₂ : ℤ} (hl₂ : 0 < l₂) :
    sliceSubspace σ l₂ ⊔ sliceSubspace σ (-l₂) =
      evenQuasiSliceSubspace σ l₂ ⊔ oddQuasiSliceSubspace σ l₂ := by
  apply le_antisymm
  · intro f hf
    rw [Submodule.mem_sup] at hf; rcases hf with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    have hsupp : ∀ j₁ j₂ : ℤ, j₂ ≠ l₂ ∧ j₂ ≠ -l₂ → (f₁ + f₂).coeff (j₁, j₂) = 0 :=
      fun j₁ j₂ ⟨h1, h2⟩ ↦ by simp [hf₁ j₁ j₂ h1, hf₂ j₁ j₂ h2]
    have href : ∀ j₁ j₂ : ℤ, j₂ ≠ l₂ ∧ j₂ ≠ -l₂ → (reflectFn (f₁ + f₂)).coeff (j₁, j₂) = 0 :=
      fun j₁ j₂ ⟨h1, h2⟩ ↦ by rw [coeff_reflectFn]; exact hsupp (-j₁) (-j₂) ⟨by omega, by omega⟩
    let fe := (1 / 2 : ℂ) • ((f₁ + f₂) + reflectFn (f₁ + f₂))
    let fo := (1 / 2 : ℂ) • ((f₁ + f₂) - reflectFn (f₁ + f₂))
    have hfe : fe ∈ evenQuasiSliceSubspace σ l₂ :=
      ⟨fun j₁ j₂ h ↦ by
         rw [AnalyticTorusFn.coeff_smul, AnalyticTorusFn.coeff_add, hsupp j₁ j₂ h, href j₁ j₂ h]
         ring,
       fun j ↦ by
         simp only [fe, AnalyticTorusFn.coeff_smul, AnalyticTorusFn.coeff_add, coeff_reflectFn,
           neg_neg]; ring⟩
    have hfo : fo ∈ oddQuasiSliceSubspace σ l₂ :=
      ⟨fun j₁ j₂ h ↦ by
         rw [AnalyticTorusFn.coeff_smul, AnalyticTorusFn.coeff_sub, hsupp j₁ j₂ h, href j₁ j₂ h]
         ring,
       fun j ↦ by
         simp only [fo, AnalyticTorusFn.coeff_smul, AnalyticTorusFn.coeff_sub, coeff_reflectFn,
           neg_neg]; ring⟩
    have hsum : f₁ + f₂ = fe + fo := AnalyticTorusFn.ext_coeff fun j ↦ by
      simp only [fe, fo, AnalyticTorusFn.coeff_add, AnalyticTorusFn.coeff_smul,
        AnalyticTorusFn.coeff_sub, coeff_reflectFn]; ring
    rw [hsum]; exact Submodule.add_mem _ (Submodule.mem_sup_left hfe) (Submodule.mem_sup_right hfo)
  · exact sup_le (fun _ hf ↦ mem_slicePair_of_supp hl₂ hf.1)
      (fun _ hf ↦ mem_slicePair_of_supp hl₂ hf.1)

/-- Unique decomposition of any `f ∈ sliceSubspace σ l₂ ⊔ sliceSubspace σ (-l₂)` (`l₂ ≥ 1`). -/
theorem existsUnique_decomp_slicePair {σ : ℝ} {l₂ : ℤ} (hl₂ : 0 < l₂)
    {f : AnalyticTorusFn σ} (hf : f ∈ sliceSubspace σ l₂ ⊔ sliceSubspace σ (-l₂)) :
    ∃! t : evenQuasiSliceSubspace σ l₂ × oddQuasiSliceSubspace σ l₂, f = t.1.1 + t.2.1 := by
  rw [sliceSubspace_sup_neg_eq σ hl₂, Submodule.mem_sup] at hf
  rcases hf with ⟨fe, hfe, fo, hfo, rfl⟩
  refine ⟨⟨⟨fe, hfe⟩, ⟨fo, hfo⟩⟩, rfl, ?_⟩
  rintro ⟨⟨fe', hfe'⟩, ⟨fo', hfo'⟩⟩ heq
  have hdiff : (fe' - fe) + (fo' - fo) = 0 := by
    have : fe' + fo' - (fe + fo) = 0 := sub_eq_zero.mpr heq.symm
    rw [← this]; abel
  obtain ⟨he0, ho0⟩ := eq_zero_of_even_add_odd (Submodule.sub_mem _ hfe' hfe).2
    (Submodule.sub_mem _ hfo' hfo).2 hdiff
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp he0)) (Subtype.ext (sub_eq_zero.mp ho0))

/-- Decomposition of `\mathcal{V}_\sigma^{\mathrm{qua}}` into even and odd quasi-periodic
subspaces. -/
theorem quasiPeriodicSubspace_eq_sup (σ : ℝ) :
    quasiPeriodicSubspace σ = evenQuasiSubspace σ ⊔ oddQuasiSubspace σ := by
  apply le_antisymm
  · intro f hf
    let fe := (1 / 2 : ℂ) • (f + reflectFn f)
    let fo := (1 / 2 : ℂ) • (f - reflectFn f)
    have href : reflectFn f ∈ quasiPeriodicSubspace σ := fun j₁ ↦ by
      rw [coeff_reflectFn]; simpa using hf (-j₁)
    have hfe : fe ∈ evenQuasiSubspace σ :=
      ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ hf href), fun _ ↦ by simp [fe, add_comm]⟩
    have hfo : fo ∈ oddQuasiSubspace σ :=
      ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ hf href), fun _ ↦ by simp [fo]; ring⟩
    have hsum : f = fe + fo := AnalyticTorusFn.ext_coeff fun j ↦ by
      simp only [fe, fo, AnalyticTorusFn.coeff_add, AnalyticTorusFn.coeff_smul,
        AnalyticTorusFn.coeff_sub, coeff_reflectFn]; ring
    rw [hsum]; exact Submodule.add_mem _ (Submodule.mem_sup_left hfe) (Submodule.mem_sup_right hfo)
  · exact sup_le (fun _ hf ↦ hf.1) (fun _ hf ↦ hf.1)

/-- Five-way orthogonal direct-sum decomposition of `AnalyticTorusFn σ`. -/
theorem top_eq_sup_VXY (σ : ℝ) :
    (⊤ : Submodule ℂ (AnalyticTorusFn σ)) =
      constSubspace σ ⊔ evenPeriodicSubspace σ ⊔ oddPeriodicSubspace σ ⊔
        evenQuasiSubspace σ ⊔ oddQuasiSubspace σ := by
  apply le_antisymm
  · intro f _
    let fp := modeFilter (fun j ↦ j.2 = 0) f
    let fq := modeFilter (fun j ↦ j.2 ≠ 0) f
    have hfp : fp ∈ constSubspace σ ⊔ evenPeriodicSubspace σ ⊔ oddPeriodicSubspace σ := by
      rw [← periodicSubspace_eq_sup]; intro _ _ hj₂; simp [fp, coeff_modeFilter, hj₂]
    have hfq : fq ∈ evenQuasiSubspace σ ⊔ oddQuasiSubspace σ := by
      rw [← quasiPeriodicSubspace_eq_sup]; intro _; simp [fq, coeff_modeFilter]
    have hsum : f = fp + fq := AnalyticTorusFn.ext_coeff fun ⟨_, j₂⟩ ↦ by
      simp only [fp, fq, AnalyticTorusFn.coeff_add, coeff_modeFilter]
      by_cases hj₂ : j₂ = 0 <;> simp [hj₂]
    rw [Submodule.mem_sup] at hfq; rcases hfq with ⟨feq, hfeq, foq, hfoq, hfq_eq⟩
    rw [hsum, ← hfq_eq, ← add_assoc]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.add_mem _ (Submodule.mem_sup_left hfp)
        (Submodule.mem_sup_right hfeq)))
      (Submodule.mem_sup_right hfoq)
  · exact le_top

/-- Unique five-way orthogonal decomposition of every `f : AnalyticTorusFn σ`. -/
theorem existsUnique_decomp_VXY {σ : ℝ} (f : AnalyticTorusFn σ) :
    ∃! t : constSubspace σ × evenPeriodicSubspace σ × oddPeriodicSubspace σ ×
        evenQuasiSubspace σ × oddQuasiSubspace σ,
      f = t.1.1 + t.2.1.1 + t.2.2.1.1 + t.2.2.2.1.1 + t.2.2.2.2.1 := by
  have hmem : f ∈ constSubspace σ ⊔ evenPeriodicSubspace σ ⊔ oddPeriodicSubspace σ ⊔
      evenQuasiSubspace σ ⊔ oddQuasiSubspace σ := by rw [← top_eq_sup_VXY]; trivial
  rw [Submodule.mem_sup] at hmem; rcases hmem with ⟨u1, hu1, foq, hfoq, rfl⟩
  rw [Submodule.mem_sup] at hu1; rcases hu1 with ⟨u2, hu2, feq, hfeq, rfl⟩
  rw [Submodule.mem_sup] at hu2; rcases hu2 with ⟨u3, hu3, fop, hfop, rfl⟩
  rw [Submodule.mem_sup] at hu3; rcases hu3 with ⟨fc, hfc, fep, hfep, rfl⟩
  refine ⟨⟨⟨fc, hfc⟩, ⟨fep, hfep⟩, ⟨fop, hfop⟩, ⟨feq, hfeq⟩, ⟨foq, hfoq⟩⟩, rfl, ?_⟩
  rintro ⟨⟨fc', hfc'⟩, ⟨fep', hfep'⟩, ⟨fop', hfop'⟩, ⟨feq', hfeq'⟩, ⟨foq', hfoq'⟩⟩ heq
  have hp_eq : fc' + fep' + fop' = fc + fep + fop := AnalyticTorusFn.ext_coeff fun ⟨j₁, j₂⟩ ↦ by
    by_cases hj₂ : j₂ = 0
    · subst hj₂
      simpa [AnalyticTorusFn.coeff_add, hfeq.1 j₁, hfoq.1 j₁, hfeq'.1 j₁, hfoq'.1 j₁] using
        (congrArg (fun g : AnalyticTorusFn σ ↦ g.coeff (j₁, 0)) heq).symm
    · have h0 (g : AnalyticTorusFn σ) (hg : g ∈ constSubspace σ) : g.coeff (j₁, j₂) = 0 :=
        hg (j₁, j₂) fun h ↦ hj₂ (Prod.ext_iff.mp h).2
      simp [AnalyticTorusFn.coeff_add, h0 _ hfc', h0 _ hfc, hfep'.1 j₁ j₂ hj₂,
        hfep.1 j₁ j₂ hj₂, hfop'.1 j₁ j₂ hj₂, hfop.1 j₁ j₂ hj₂]
  have hq_eq : feq' + foq' = feq + foq := by
    have h1 : (fc' + fep' + fop') + (feq' + foq') = (fc + fep + fop) + (feq + foq) := by
      simpa [add_assoc] using heq.symm
    rw [hp_eq] at h1; exact add_left_cancel h1
  have hper_mem : fc + fep + fop ∈ periodicSubspace σ := by
    rw [periodicSubspace_eq_sup]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.add_mem _ (Submodule.mem_sup_left hfc)
        (Submodule.mem_sup_right hfep)))
      (Submodule.mem_sup_right hfop)
  obtain ⟨_, _, huniq_p⟩ := existsUnique_decomp_periodicSubspace hper_mem
  have hpeq := (huniq_p ⟨⟨fc', hfc'⟩, ⟨fep', hfep'⟩, ⟨fop', hfop'⟩⟩ hp_eq.symm).trans
    (huniq_p ⟨⟨fc, hfc⟩, ⟨fep, hfep⟩, ⟨fop, hfop⟩⟩ rfl).symm
  have hqdiff : (feq' - feq) + (foq' - foq) = 0 := by
    have : feq' + foq' - (feq + foq) = 0 := sub_eq_zero.mpr hq_eq
    rw [← this]; abel
  obtain ⟨heq0, hoq0⟩ := eq_zero_of_even_add_odd (Submodule.sub_mem _ hfeq' hfeq).2
    (Submodule.sub_mem _ hfoq' hfoq).2 hqdiff
  have hc_eq : (⟨fc', hfc'⟩ : constSubspace σ) = ⟨fc, hfc⟩ := congrArg Prod.fst hpeq
  have hep_eq : (⟨fep', hfep'⟩ : evenPeriodicSubspace σ) = ⟨fep, hfep⟩ :=
    congrArg (fun x ↦ x.2.1) hpeq
  have hop_eq : (⟨fop', hfop'⟩ : oddPeriodicSubspace σ) = ⟨fop, hfop⟩ :=
    congrArg (fun x ↦ x.2.2) hpeq
  exact Prod.ext hc_eq (Prod.ext hep_eq (Prod.ext hop_eq
    (Prod.ext (Subtype.ext (sub_eq_zero.mp heq0)) (Subtype.ext (sub_eq_zero.mp hoq0)))))

/-- Orthogonal decomposition `\mathcal{X}_\sigma = \mathcal{X}_\sigma^{\mathrm{per}} \oplus
\mathcal{X}_\sigma^{\mathrm{qua}}`. -/
theorem evenZeroMeanSubspace_eq_sup (σ : ℝ) :
    evenZeroMeanSubspace σ = evenPeriodicSubspace σ ⊔ evenQuasiSubspace σ := by
  apply le_antisymm
  · intro f hf
    let fp := modeFilter (fun j ↦ j.2 = 0) f
    let fq := modeFilter (fun j ↦ j.2 ≠ 0) f
    have hfp : fp ∈ evenPeriodicSubspace σ :=
      ⟨fun _ _ hj₂ ↦ by simp [fp, coeff_modeFilter, hj₂], by simp [fp, coeff_modeFilter, hf.1],
       fun ⟨j₁, j₂⟩ ↦ by
         simp only [fp, coeff_modeFilter, Prod.snd_neg, neg_eq_zero]
         split_ifs <;> [exact hf.2 (j₁, j₂); rfl]⟩
    have hfq : fq ∈ evenQuasiSubspace σ :=
      ⟨fun _ ↦ by simp [fq, coeff_modeFilter],
       fun ⟨j₁, j₂⟩ ↦ by
         simp only [fq, coeff_modeFilter, Prod.snd_neg, ne_eq, neg_eq_zero]
         split_ifs <;> [rfl; exact hf.2 (j₁, j₂)]⟩
    have hsum : f = fp + fq := AnalyticTorusFn.ext_coeff fun ⟨_, j₂⟩ ↦ by
      simp only [fp, fq, AnalyticTorusFn.coeff_add, coeff_modeFilter]
      by_cases hj₂ : j₂ = 0 <;> simp [hj₂]
    rw [hsum]; exact Submodule.add_mem _ (Submodule.mem_sup_left hfp) (Submodule.mem_sup_right hfq)
  · exact sup_le (fun _ hf ↦ ⟨hf.2.1, hf.2.2⟩) (fun _ hf ↦ ⟨hf.1 0, hf.2⟩)

/-! ### Section 2: Action on Trigonometric Basis Modes and Block Structure on `\mathcal{X}_\sigma`
-/

private theorem evalR_neg_eq_smul {ρ : ℝ} {f : AnalyticTorusFn ρ} {s : ℂ}
    (hf : ∀ j : ℤ × ℤ, f.coeff (-j) = s * f.coeff j) (α : ℝ × ℝ) :
    f.evalR (-α) = s * f.evalR α := by
  rw [← evalR_reflectFn, AnalyticTorusFn.evalR_eq_tsum, AnalyticTorusFn.evalR_eq_tsum,
    ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [coeff_reflectFn, hf j]; ring

private theorem linResidualUnprojPointwise_neg_parity {σ σ₁ ρ : ℝ} (hρ_σ₁ : ρ < σ₁)
    (k g τ b : ℝ) (η : AnalyticTorusFn σ) (hη : ∀ j : ℤ × ℤ, η.coeff (-j) = η.coeff j)
    (qdot : AnalyticTorusFn σ₁ × ℂ × ℂ) (s : ℂ)
    (hparam : qdot.2.1 = s * qdot.2.1 ∧ qdot.2.2 = s * qdot.2.2)
    (hηdot : ∀ j : ℤ × ℤ, qdot.1.coeff (-j) = s * qdot.1.coeff j) (α : ℝ × ℝ) :
    linResidualUnprojPointwise hρ_σ₁ k g τ b η qdot (-α) =
      s * linResidualUnprojPointwise hρ_σ₁ k g τ b η qdot α := by
  have habs (j : ℤ × ℤ) :
      |((-j.1 : ℤ) : ℝ) + k * ((-j.2 : ℤ) : ℝ)| = |(j.1 : ℝ) + k * (j.2 : ℝ)| := by
    rw [show ((-j.1 : ℤ) : ℝ) + k * ((-j.2 : ℤ) : ℝ) = -((j.1 : ℝ) + k * (j.2 : ℝ)) by
      push_cast; ring, abs_neg]
  have hres := evalR_neg_eq_smul hηdot α
  have hhd1 : (hilbertDirDerivCLM hρ_σ₁ k qdot.1).evalR (-α) =
      s * (hilbertDirDerivCLM hρ_σ₁ k qdot.1).evalR α :=
    evalR_neg_eq_smul (fun j ↦ by
      simp only [coeff_hilbertDirDerivCLM, hηdot j, Prod.fst_neg, Prod.snd_neg, habs j]; ring) α
  have hd1 : (dirDerivCLM hρ_σ₁ k qdot.1).evalR (-α) =
      (-s) * (dirDerivCLM hρ_σ₁ k qdot.1).evalR α :=
    evalR_neg_eq_smul (fun j ↦ by
      simp only [coeff_dirDerivCLM, hηdot j, Prod.fst_neg, Prod.snd_neg]; push_cast; ring) α
  have hd2 : (dirDerivSqCLM hρ_σ₁ k qdot.1).evalR (-α) =
      s * (dirDerivSqCLM hρ_σ₁ k qdot.1).evalR α :=
    evalR_neg_eq_smul (fun j ↦ by
      simp only [coeff_dirDerivSqCLM, hηdot j, Prod.fst_neg, Prod.snd_neg]; push_cast; ring) α
  have hhd2 : (hilbertDirDerivSqCLM hρ_σ₁ k qdot.1).evalR (-α) =
      (-s) * (hilbertDirDerivSqCLM hρ_σ₁ k qdot.1).evalR α :=
    evalR_neg_eq_smul (fun j ↦ by
      simp only [coeff_hilbertDirDerivSqCLM, hηdot j, Prod.fst_neg, Prod.snd_neg, habs j]
      push_cast; ring) α
  rw [linResidualUnprojPointwise_def, linResidualUnprojPointwise_def]
  dsimp only
  rw [Prod.fst_neg, arclengthSq1DC_neg η hη, curvature1DC_neg η hη,
    invArclengthPow321DC_neg η hη, hd1Eta1DC_neg η hη, d1Eta1DC_neg η hη,
    d2Eta1DC_neg η hη, hd2Eta1DC_neg η hη, hres, hhd1, hd1, hd2, hhd2]
  conv_lhs => rw [hparam.1, hparam.2]
  ring

section BlockStructure

variable {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
  (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁) (k g τ : ℝ)

/-- Constant perturbations lie in the kernel of `D_q \mathcal{R}[q^{\mathrm{per}}]`. -/
theorem linResidualCLM_varphiMode_zero :
    linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (varphiMode σ₁ (0, 0), 0, 0) = 0 := by
  have hunproj_eq :
      linResidualUnprojCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (varphiMode σ₁ (0, 0), 0, 0) =
        AnalyticTorusFn.singleMode ρ (0, 0) (g : ℂ) := by
    refine AnalyticTorusFn.evalR_injective hρ_pos (funext fun ⟨α₁, α₂⟩ ↦ ?_)
    rw [varphiMode_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), evalR_linResidualUnprojCLM,
      linResidualUnprojPointwise_singleMode, blochA4_def, blochA3_def, blochA2_def, blochA1_def]
    simp
  rw [linResidualCLM_apply, hunproj_eq]
  exact AnalyticTorusFn.ext_coeff fun j ↦ by
    rw [coeff_projCLM, AnalyticTorusFn.coeff_singleMode, AnalyticTorusFn.coeff_zero]
    split_ifs <;> rfl

/-- `linResidualCLM` preserves even perturbations when the base periodic profile `η` is even. -/
theorem linResidualCLM_even_of_even (hσ : 0 < σ)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) {qdot : AnalyticTorusFn σ₁ × ℂ × ℂ}
    (hηdot : ∀ j : ℤ × ℤ, qdot.1.coeff (-j) = qdot.1.coeff j) (j : ℤ × ℤ) :
    (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot).coeff (-j) =
      (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot).coeff j := by
  have hη := (evalR_neg_eq_self_iff_coeff_neg_eq hσ η).mp heven
  have hunproj : ∀ j' : ℤ × ℤ,
      (linResidualUnprojCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot).coeff (-j') =
        (linResidualUnprojCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot).coeff j' :=
    (evalR_neg_eq_self_iff_coeff_neg_eq hρ_pos _).mp fun α ↦ by
      rw [evalR_linResidualUnprojCLM, evalR_linResidualUnprojCLM]
      simpa using linResidualUnprojPointwise_neg_parity hρ_σ₁ k g τ b η hη qdot 1
        ⟨by ring, by ring⟩ (fun j' ↦ by simp [hηdot j']) α
  rw [linResidualCLM_apply, coeff_projCLM, coeff_projCLM]
  by_cases hj : j = (0, 0)
  · subst hj; simp
  · have hnj : -j ≠ (0, 0) := fun h ↦ hj (neg_eq_zero.mp h)
    simp [hj, hnj, hunproj j]

/-- `linResidualCLM` preserves odd `η̇`-perturbations when the base periodic profile `η` is even. -/
theorem linResidualCLM_odd_of_odd (hσ : 0 < σ)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) {ηdot : AnalyticTorusFn σ₁}
    (hηdot : ∀ j : ℤ × ℤ, ηdot.coeff (-j) = -ηdot.coeff j) (j : ℤ × ℤ) :
    (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (ηdot, 0, 0)).coeff (-j) =
      -(linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (ηdot, 0, 0)).coeff j := by
  have hη := (evalR_neg_eq_self_iff_coeff_neg_eq hσ η).mp heven
  have hunproj : ∀ j' : ℤ × ℤ,
      (linResidualUnprojCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (ηdot, 0, 0)).coeff (-j') =
        -(linResidualUnprojCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (ηdot, 0, 0)).coeff j' :=
    (evalR_neg_eq_neg_iff_coeff_neg_eq_neg hρ_pos _).mp fun α ↦ by
      rw [evalR_linResidualUnprojCLM, evalR_linResidualUnprojCLM]
      simpa using linResidualUnprojPointwise_neg_parity hρ_σ₁ k g τ b η hη (ηdot, 0, 0) (-1)
        ⟨by simp, by simp⟩ (fun j' ↦ by simp [hηdot j']) α
  rw [linResidualCLM_apply, coeff_projCLM, coeff_projCLM]
  by_cases hj : j = (0, 0)
  · subst hj; simp
  · have hnj : -j ≠ (0, 0) := fun h ↦ hj (neg_eq_zero.mp h)
    simp [hj, hnj, hunproj j]

/-- Pure parameter variations `(0, \dot{\tau}, \dot{b})` map into `\mathcal{X}_\rho^{\mathrm{per}}`.
-/
theorem linResidualCLM_param_mem_evenPeriodicSubspace (hσ : 0 < σ)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) (τdot bdot : ℂ) :
    linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (0, τdot, bdot) ∈ evenPeriodicSubspace ρ :=
  ⟨linResidualCLM_mem_periodicSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ (Submodule.zero_mem _),
   by rw [linResidualCLM_apply, coeff_projCLM]; simp,
   linResidualCLM_even_of_even d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven (fun _ ↦ by simp)⟩

/-- Exact Hilbert-space action of `D_q \mathcal{R}[q^{\mathrm{per}}]` on cosine basis modes
`\varphi_{(l_1, l_2)}` for `(l_1, l_2) \in \Lambda`. -/
theorem hasSum_linResidualCLM_varphiMode (hσ : 0 < σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) {l₁ l₂ : ℤ} (hl : (l₁, l₂) ∈ modeLattice) :
    HasSum (fun j₁ : ℤ ↦
        blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂ j₁ • varphiMode ρ (j₁, l₂))
      (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (varphiMode σ₁ (l₁, l₂), 0, 0)) := by
  have hl0 : (l₁, l₂) ≠ (0, 0) := ne_zero_of_mem_modeLattice hl
  let u := blochModeFn d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂
  let u' := blochModeFn d hρ_pos hρ_lt hρ_σ₁ k g τ (-l₁) (-l₂)
  have hlin :
      linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (varphiMode σ₁ (l₁, l₂), 0, 0) = u + u' := by
    have hsplit : (varphiMode σ₁ (l₁, l₂), (0 : ℂ), (0 : ℂ)) =
        (AnalyticTorusFn.singleMode σ₁ (l₁, l₂) 1, 0, 0) +
          (AnalyticTorusFn.singleMode σ₁ (-l₁, -l₂) 1, 0, 0) := by
      ext <;> simp [varphiMode_def, hl0]
    rw [hsplit, map_add]
    dsimp only [u, u']
    rw [blochModeFn_def, blochModeFn_def]
  rw [hlin]
  have hu : HasSum (fun j₁ : ℤ ↦ AnalyticTorusFn.singleMode ρ (j₁, l₂)
      (blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂ j₁)) u :=
    (hasSum_singleMode_slice
      (blochModeFn_mem_sliceSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂)).congr_fun
      fun _ ↦ by rw [blochModeUCoeff_def]
  have hu'0 := hasSum_singleMode_slice
    (blochModeFn_mem_sliceSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ (-l₁) (-l₂))
  have hu' : HasSum (fun j₁ : ℤ ↦ AnalyticTorusFn.singleMode ρ (-j₁, -l₂)
      (blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂ j₁)) u' := by
    refine ((Equiv.neg ℤ).hasSum_iff.mpr hu'0).congr_fun fun j₁ ↦ ?_
    simp only [Function.comp_apply, Equiv.neg_apply, ← blochModeUCoeff_def]
    rw [blochModeUCoeff_neg_eq d hρ_pos hρ_lt hρ_σ₁ k g τ hσ hreal heven]
  refine (hu.add hu').congr_fun fun j₁ ↦ ?_
  by_cases hj0 : (j₁, l₂) = (0, 0)
  · rw [blochModeUCoeff_zero_zero d hρ_pos hρ_lt hρ_σ₁ k g τ hj0, zero_smul]
    exact AnalyticTorusFn.ext_coeff fun _ ↦ by simp
  · refine AnalyticTorusFn.ext_coeff fun j ↦ ?_
    simp only [AnalyticTorusFn.coeff_add, AnalyticTorusFn.coeff_smul, coeff_varphiMode, hj0,
      ↓reduceIte, AnalyticTorusFn.coeff_singleMode, Prod.neg_mk, mul_add]
    split_ifs <;> simp

/-- Exact Hilbert-space action of `D_q \mathcal{R}[q^{\mathrm{per}}]` on sine basis modes
`\psi_{(l_1, l_2)}` for `l_1, l_2 \in \mathbb{Z}`. -/
theorem hasSum_linResidualCLM_psiMode (hσ : 0 < σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) (l₁ l₂ : ℤ) :
    HasSum (fun j₁ : ℤ ↦
        blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂ j₁ • psiMode ρ (j₁, l₂))
      (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (psiMode σ₁ (l₁, l₂), 0, 0)) := by
  let u := blochModeFn d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂
  let u' := blochModeFn d hρ_pos hρ_lt hρ_σ₁ k g τ (-l₁) (-l₂)
  have hlin : linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (psiMode σ₁ (l₁, l₂), 0, 0) =
      Complex.I • u + (-Complex.I) • u' := by
    have h1 : AnalyticTorusFn.singleMode σ₁ (l₁, l₂) Complex.I =
        Complex.I • AnalyticTorusFn.singleMode σ₁ (l₁, l₂) 1 :=
      AnalyticTorusFn.ext_coeff fun _ ↦ by simp
    have h2 : AnalyticTorusFn.singleMode σ₁ (-l₁, -l₂) (-Complex.I) =
        (-Complex.I) • AnalyticTorusFn.singleMode σ₁ (-l₁, -l₂) 1 :=
      AnalyticTorusFn.ext_coeff fun j ↦ by simp; split_ifs <;> simp
    have hsplit : (psiMode σ₁ (l₁, l₂), (0 : ℂ), (0 : ℂ)) =
        Complex.I • (AnalyticTorusFn.singleMode σ₁ (l₁, l₂) 1, 0, 0) +
          (-Complex.I) • (AnalyticTorusFn.singleMode σ₁ (-l₁, -l₂) 1, 0, 0) := by
      ext <;> simp [psiMode_def, h1, h2]
    rw [hsplit, map_add, map_smul, map_smul]
    dsimp only [u, u']
    rw [blochModeFn_def, blochModeFn_def]
  rw [hlin]
  have hu : HasSum (fun j₁ : ℤ ↦ Complex.I • AnalyticTorusFn.singleMode ρ (j₁, l₂)
      (blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂ j₁)) (Complex.I • u) :=
    ((hasSum_singleMode_slice
      (blochModeFn_mem_sliceSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂)).const_smul
      Complex.I).congr_fun fun _ ↦ by rw [blochModeUCoeff_def]
  have hu'0 := hasSum_singleMode_slice
    (blochModeFn_mem_sliceSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ (-l₁) (-l₂))
  have hu' : HasSum (fun j₁ : ℤ ↦ (-Complex.I) • AnalyticTorusFn.singleMode ρ (-j₁, -l₂)
      (blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂ j₁)) ((-Complex.I) • u') := by
    refine (((Equiv.neg ℤ).hasSum_iff.mpr hu'0).const_smul (-Complex.I)).congr_fun fun j₁ ↦ ?_
    simp only [Function.comp_apply, Equiv.neg_apply, ← blochModeUCoeff_def]
    rw [blochModeUCoeff_neg_eq d hρ_pos hρ_lt hρ_σ₁ k g τ hσ hreal heven]
  refine (hu.add hu').congr_fun fun j₁ ↦ AnalyticTorusFn.ext_coeff fun j ↦ ?_
  simp only [AnalyticTorusFn.coeff_add, AnalyticTorusFn.coeff_smul, coeff_psiMode,
    AnalyticTorusFn.coeff_singleMode, Prod.neg_mk]
  split_ifs <;> ring

/-- Block invariance on `\mathcal{X}_\sigma^{\mathrm{per}}`. -/
theorem linResidualCLM_mem_evenPeriodicSubspace (hσ : 0 < σ)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) {qdot : AnalyticTorusFn σ₁ × ℂ × ℂ}
    (hq : qdot.1 ∈ evenPeriodicSubspace σ₁) :
    linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot ∈ evenPeriodicSubspace ρ :=
  ⟨linResidualCLM_mem_periodicSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ hq.1,
   by rw [linResidualCLM_apply, coeff_projCLM]; simp,
   linResidualCLM_even_of_even d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven hq.2.2⟩

/-- Block invariance on `\mathcal{Y}_\sigma^{\mathrm{per}}`. -/
theorem linResidualCLM_mem_oddPeriodicSubspace (hσ : 0 < σ)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) {ηdot : AnalyticTorusFn σ₁}
    (hηdot : ηdot ∈ oddPeriodicSubspace σ₁) :
    linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (ηdot, 0, 0) ∈ oddPeriodicSubspace ρ :=
  ⟨linResidualCLM_mem_periodicSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ hηdot.1,
   linResidualCLM_odd_of_odd d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven hηdot.2⟩

private theorem linResidualCLM_mem_slicePair_supp {l₂ : ℤ} (hl₂ : 0 < l₂)
    {ηdot : AnalyticTorusFn σ₁}
    (hsupp : ∀ j₁ j₂ : ℤ, j₂ ≠ l₂ ∧ j₂ ≠ -l₂ → ηdot.coeff (j₁, j₂) = 0) :
    ∀ j₁ j₂ : ℤ, j₂ ≠ l₂ ∧ j₂ ≠ -l₂ →
      (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (ηdot, 0, 0)).coeff (j₁, j₂) = 0 := by
  have hmem := mem_slicePair_of_supp hl₂ hsupp
  rw [Submodule.mem_sup] at hmem; rcases hmem with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  have hsplit : linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (u₁ + u₂, 0, 0) =
      linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (u₁, 0, 0) +
        linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (u₂, 0, 0) := by
    rw [show (u₁ + u₂, (0 : ℂ), (0 : ℂ)) = (u₁, 0, 0) + (u₂, 0, 0) by simp, map_add]
  intro j₁ j₂ ⟨hj1, hj2⟩
  rw [hsplit, AnalyticTorusFn.coeff_add,
    linResidualCLM_mem_sliceSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ hu₁ j₁ j₂ hj1,
    linResidualCLM_mem_sliceSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ hu₂ j₁ j₂ hj2, add_zero]

/-- Block invariance on every even quasi-periodic slice `\mathcal{X}_\sigma^{(l_2)}` (`l_2 \ge 1`).
-/
theorem linResidualCLM_mem_evenQuasiSliceSubspace (hσ : 0 < σ)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) {l₂ : ℤ} (hl₂ : 0 < l₂)
    {ηdot : AnalyticTorusFn σ₁} (hηdot : ηdot ∈ evenQuasiSliceSubspace σ₁ l₂) :
    linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (ηdot, 0, 0) ∈ evenQuasiSliceSubspace ρ l₂ :=
  ⟨linResidualCLM_mem_slicePair_supp d hρ_pos hρ_lt hρ_σ₁ k g τ hl₂ hηdot.1,
   linResidualCLM_even_of_even d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven hηdot.2⟩

/-- Block invariance on every odd quasi-periodic slice `\mathcal{Y}_\sigma^{(l_2)}` (`l_2 \ge 1`).
-/
theorem linResidualCLM_mem_oddQuasiSliceSubspace (hσ : 0 < σ)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) {l₂ : ℤ} (hl₂ : 0 < l₂)
    {ηdot : AnalyticTorusFn σ₁} (hηdot : ηdot ∈ oddQuasiSliceSubspace σ₁ l₂) :
    linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (ηdot, 0, 0) ∈ oddQuasiSliceSubspace ρ l₂ :=
  ⟨linResidualCLM_mem_slicePair_supp d hρ_pos hρ_lt hρ_σ₁ k g τ hl₂ hηdot.1,
   linResidualCLM_odd_of_odd d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven hηdot.2⟩

/-- Block invariance on `\mathcal{X}_\sigma^{\mathrm{qua}}`. -/
theorem linResidualCLM_mem_evenQuasiSubspace (hσ : 0 < σ)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) {ηdot : AnalyticTorusFn σ₁}
    (hηdot : ηdot ∈ evenQuasiSubspace σ₁) :
    linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (ηdot, 0, 0) ∈ evenQuasiSubspace ρ :=
  ⟨linResidualCLM_mem_quasiPeriodicSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ hηdot.1,
   linResidualCLM_even_of_even d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven hηdot.2⟩

/-- Block invariance on `\mathcal{Y}_\sigma^{\mathrm{qua}}`. -/
theorem linResidualCLM_mem_oddQuasiSubspace (hσ : 0 < σ)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) {ηdot : AnalyticTorusFn σ₁}
    (hηdot : ηdot ∈ oddQuasiSubspace σ₁) :
    linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (ηdot, 0, 0) ∈ oddQuasiSubspace ρ :=
  ⟨linResidualCLM_mem_quasiPeriodicSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ hηdot.1,
   linResidualCLM_odd_of_odd d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven hηdot.2⟩

/-- Invariance of the even zero-mean subspace `\mathcal{X}_\sigma`. -/
theorem linResidualCLM_mem_evenZeroMeanSubspace (hσ : 0 < σ)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) {qdot : AnalyticTorusFn σ₁ × ℂ × ℂ}
    (hq : qdot.1 ∈ evenZeroMeanSubspace σ₁) :
    linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot ∈ evenZeroMeanSubspace ρ :=
  ⟨by rw [linResidualCLM_apply, coeff_projCLM]; simp,
   linResidualCLM_even_of_even d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven hq.2⟩

/-- Kernel block-splitting on `\mathcal{X}_\sigma \times \mathbb{C} \times \mathbb{C}`:
any kernel vector splits into periodic and quasi-periodic kernel vectors. -/
theorem linResidualCLM_ker_split_evenZeroMean (hσ : 0 < σ)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) {qdot : AnalyticTorusFn σ₁ × ℂ × ℂ}
    (hq : qdot.1 ∈ evenZeroMeanSubspace σ₁)
    (hker : linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot = 0) :
    ∃ (η_per η_qua : AnalyticTorusFn σ₁),
      η_per ∈ evenPeriodicSubspace σ₁ ∧ η_qua ∈ evenQuasiSubspace σ₁ ∧
      qdot.1 = η_per + η_qua ∧
      linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (η_per, qdot.2) = 0 ∧
      linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (η_qua, 0, 0) = 0 := by
  have hmem : qdot.1 ∈ evenPeriodicSubspace σ₁ ⊔ evenQuasiSubspace σ₁ := by
    rwa [← evenZeroMeanSubspace_eq_sup]
  rw [Submodule.mem_sup] at hmem; rcases hmem with ⟨η_per, hper, η_qua, hqua, hsum⟩
  have hT_split : linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (η_per, qdot.2) +
      linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (η_qua, 0, 0) = 0 := by
    rw [← map_add, show (η_per, qdot.2) + (η_qua, 0, 0) = qdot by
      rcases qdot with ⟨u, τd, bd⟩; simp [hsum], hker]
  have hTp := linResidualCLM_mem_evenPeriodicSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven
    (qdot := (η_per, qdot.2)) hper
  have hTq := linResidualCLM_mem_evenQuasiSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven hqua
  have hTp0 : linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (η_per, qdot.2) = 0 :=
    AnalyticTorusFn.ext_coeff fun ⟨j₁, j₂⟩ ↦ by
      rw [AnalyticTorusFn.coeff_zero]
      by_cases hj₂ : j₂ = 0
      · subst hj₂
        simpa [AnalyticTorusFn.coeff_add, hTq.1 j₁] using
          congrArg (fun f : AnalyticTorusFn ρ ↦ f.coeff (j₁, 0)) hT_split
      · exact hTp.1 j₁ j₂ hj₂
  exact ⟨η_per, η_qua, hper, hqua, hsum.symm, hTp0, by rwa [hTp0, zero_add] at hT_split⟩

end BlockStructure

end Papers.arxiv_2208_05954
