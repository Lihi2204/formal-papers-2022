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

public import Papers.arxiv_2208_05954.TrigonometricSubspaces

import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Simple Quasi-Periodic Bifurcation Kernel Reduction and Branch Symmetry

This module formalizes the orthogonal slice projections on `\mathcal{X}_\sigma`, their Hilbert-space
infinite direct-sum convergence, block commutation and slice-by-slice kernel equivalence for
`D_q \mathcal{R}[q^{\mathrm{per}}]`, the simple bifurcation kernel reduction to a unique active
quasi-periodic slice `l_0 \ge 1`, frequency rescaling `k \mapsto k l_0` to slice `1`, and vanishing
of the periodic mixing coefficient `C = 0` under half-period shift symmetry in `\alpha_2` from
Wilkening and Zhao (`arXiv:2208.05954v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2208_05954.evenPeriodicProj`, `evenQuasiSliceProj`,
  `hasSum_evenQuasiSliceProj_evenQuasiSubspace`, `hasSum_evenQuasiSliceProj_evenZeroMeanSubspace`:
  contractive idempotent projections onto `\mathcal{X}_\sigma^{\mathrm{per}}` and
  `\mathcal{X}_\sigma^{(l_2)}` and Hilbert-space infinite direct-sum convergence.
* `Papers.arxiv_2208_05954.evenPeriodicProj_linResidualCLM`,
  `evenQuasiSliceProj_linResidualCLM`, `linResidualCLM_eq_zero_iff_slices`: block commutation of
  `D_q \mathcal{R}[q^{\mathrm{per}}]` with slice projections and slice-by-slice kernel equivalence
  on `\mathcal{D}_\sigma = (\mathcal{X}_\sigma, 0, \mathbb{C})`.
* `Papers.arxiv_2208_05954.simple_bifurcation_kernel_reduction`: at a simple bifurcation spanned
  by a periodic null vector and a non-periodic null vector, a unique slice `l_0 > 0` is active and
  the kernel takes the block-separated form `\mathrm{span}\{\dot{q}^{\mathrm{per}},
  \dot{q}^{\mathrm{qua}}\}` with `\dot{q}^{\mathrm{branch}} = C \dot{q}^{\mathrm{per}} +
  \dot{q}^{\mathrm{qua}}`.
* `Papers.arxiv_2208_05954.compressQuasiSlice`, `compressQuasiSlice_linResidualCLM`,
  `linResidualCLM_eq_zero_iff_compressQuasiSlice`, `alpha2_shift_symmetry_deriv`,
  `mixing_coeff_eq_zero_of_alpha2_shift`: slice compression `l_0 \mapsto 1` intertwining
  `D_q \mathcal{R}` at wavenumber `k` with wavenumber `k l_0`, and symmetry forcing `C = 0`.

## Source correspondence

* `bifurcation.tex` `eq:VXY`, `eq:Xsig:def`, `rmk:X:block`, `eq:mcD` (lines 1550, 1596–1610,
  1657–1686): `evenPeriodicProj`, `evenQuasiSliceProj`,
  `hasSum_evenQuasiSliceProj_evenQuasiSubspace`, `hasSum_evenQuasiSliceProj_evenZeroMeanSubspace`,
  `evenPeriodicProj_linResidualCLM`, `evenQuasiSliceProj_linResidualCLM`,
  `linResidualCLM_eq_zero_iff_slices`.
* `bifurcation.tex` `eq:kDq:span`, `eq:span:dot:q` (lines 1645–1705):
  `simple_bifurcation_kernel_reduction`.
* `bifurcation.tex` lines 1682–1703 and `eq:symmetry:alpha2` (lines 2610–2636):
  `compressQuasiSlice`, `compressQuasiSlice_linResidualCLM`,
  `linResidualCLM_eq_zero_iff_compressQuasiSlice`, `evalR_add_pi_snd_of_mem_evenQuasiSlice_one`,
  `alpha2_shift_symmetry_deriv`, `mixing_coeff_eq_zero_of_alpha2_shift`.

## Formalization Notes

None.
-/

public section

open Complex MeasureTheory
open scoped ComplexInnerProductSpace InnerProductSpace Real

namespace Papers.arxiv_2208_05954

/-! ### Section 1: Orthogonal Slice Projections, Infinite Direct Sum, and Kernel Splitting -/

private noncomputable def modeFilterCLM (σ : ℝ) (P : ℤ × ℤ → Prop) [DecidablePred P] :
    AnalyticTorusFn σ →L[ℂ] AnalyticTorusFn σ :=
  let L : AnalyticTorusFn σ →ₗ[ℂ] AnalyticTorusFn σ :=
    { toFun := fun f ↦
        ⟨⟨fun j ↦ if P j then f.toLp j else 0,
          (lp.memℓp f.toLp).mono' fun j ↦ by split_ifs <;> simp⟩⟩
      map_add' := fun f g ↦ by
        ext j
        simp only [AnalyticTorusFn.toLp_add, lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c f ↦ by
        ext j
        simp only [AnalyticTorusFn.toLp_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        split_ifs <;> simp }
  L.mkContinuous 1 fun f ↦ by
    refine AnalyticTorusFn.norm_le_of_coeff_le zero_le_one fun j ↦ ?_
    rw [one_mul]
    change ‖if P j then f.toLp j else 0‖ ≤ ‖f.toLp j‖
    split_ifs <;> simp

private theorem coeff_modeFilterCLM (σ : ℝ) (P : ℤ × ℤ → Prop) [DecidablePred P]
    (f : AnalyticTorusFn σ) (j : ℤ × ℤ) :
    (modeFilterCLM σ P f).coeff j = if P j then f.coeff j else 0 := by
  have h : (modeFilterCLM σ P f).toLp j = if P j then f.toLp j else 0 := rfl
  rw [AnalyticTorusFn.coeff_def, h, AnalyticTorusFn.coeff_def]
  split_ifs <;> simp

private theorem norm_modeFilterCLM_le (σ : ℝ) (P : ℤ × ℤ → Prop) [DecidablePred P] :
    ‖modeFilterCLM σ P‖ ≤ 1 := by
  rw [modeFilterCLM]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Bounded projection filtering zero-mean periodic Fourier modes (`j.2 = 0 ∧ j ≠ (0, 0)`),
mapping `\mathcal{X}_\sigma` onto `\mathcal{X}_\sigma^{\mathrm{per}}`. -/
noncomputable def evenPeriodicProj (σ : ℝ) : AnalyticTorusFn σ →L[ℂ] AnalyticTorusFn σ :=
  modeFilterCLM σ (fun j ↦ j.2 = 0 ∧ j ≠ (0, 0))

/-- Fourier coefficients of `evenPeriodicProj`. -/
@[simp] theorem coeff_evenPeriodicProj (σ : ℝ) (f : AnalyticTorusFn σ) (j : ℤ × ℤ) :
    (evenPeriodicProj σ f).coeff j = if j.2 = 0 ∧ j ≠ (0, 0) then f.coeff j else 0 :=
  coeff_modeFilterCLM σ _ f j

/-- `evenPeriodicProj` has operator norm at most `1`. -/
theorem norm_evenPeriodicProj_le (σ : ℝ) : ‖evenPeriodicProj σ‖ ≤ 1 :=
  norm_modeFilterCLM_le σ _

/-- `evenPeriodicProj` is idempotent. -/
@[simp] theorem evenPeriodicProj_idem (σ : ℝ) (f : AnalyticTorusFn σ) :
    evenPeriodicProj σ (evenPeriodicProj σ f) = evenPeriodicProj σ f :=
  AnalyticTorusFn.ext_coeff fun j ↦ by
    rw [coeff_evenPeriodicProj, coeff_evenPeriodicProj]
    split_ifs <;> rfl

/-- On `\mathcal{X}_\sigma`, `evenPeriodicProj` lands in `\mathcal{X}_\sigma^{\mathrm{per}}`. -/
theorem evenPeriodicProj_mem_evenPeriodicSubspace {σ : ℝ} {f : AnalyticTorusFn σ}
    (hf : f ∈ evenZeroMeanSubspace σ) :
    evenPeriodicProj σ f ∈ evenPeriodicSubspace σ := by
  rw [mem_evenZeroMeanSubspace_iff] at hf
  rw [mem_evenPeriodicSubspace_iff]
  refine ⟨fun j₁ j₂ hj₂ ↦ by simp [hj₂], by simp, fun ⟨j₁, j₂⟩ ↦ ?_⟩
  simp only [coeff_evenPeriodicProj, Prod.snd_neg, ne_eq]
  by_cases hj1 : j₁ = 0 <;> by_cases hj2 : j₂ = 0
  · subst hj1 hj2; simp
  · subst hj1; simp [hj2]
  · subst hj2; simp only [neg_zero, Prod.neg_mk, Prod.mk.injEq, neg_eq_zero, and_true, true_and,
      ite_not, hj1, ↓reduceIte]; exact hf.2 (j₁, 0)
  · simp [hj1, hj2]

/-- `evenPeriodicProj` fixes every element of `\mathcal{X}_\sigma^{\mathrm{per}}`. -/
theorem evenPeriodicProj_eq_self {σ : ℝ} {f : AnalyticTorusFn σ}
    (hf : f ∈ evenPeriodicSubspace σ) : evenPeriodicProj σ f = f := by
  rw [mem_evenPeriodicSubspace_iff] at hf
  refine AnalyticTorusFn.ext_coeff fun ⟨j₁, j₂⟩ ↦ ?_
  simp only [coeff_evenPeriodicProj]
  split_ifs with h
  · rfl
  · push Not at h
    by_cases hj₂ : j₂ = 0
    · have h0 := h hj₂
      rw [h0]
      exact hf.2.1.symm
    · exact (hf.1 j₁ j₂ hj₂).symm

/-- `evenPeriodicProj` vanishes on `\mathcal{V}_\sigma^{\mathrm{qua}}`. -/
theorem evenPeriodicProj_eq_zero_of_mem_quasiPeriodicSubspace {σ : ℝ} {f : AnalyticTorusFn σ}
    (hf : f ∈ quasiPeriodicSubspace σ) : evenPeriodicProj σ f = 0 :=
  AnalyticTorusFn.ext_coeff fun ⟨j₁, j₂⟩ ↦ by
    simp only [coeff_evenPeriodicProj, AnalyticTorusFn.coeff_zero]
    split_ifs with h
    · rcases h with ⟨rfl, _⟩
      exact hf j₁
    · rfl

/-- Bounded projection filtering horizontal slice modes `j.2 = l₂ ∨ j.2 = -l₂`, mapping
`\mathcal{X}_\sigma` onto `\mathcal{X}_\sigma^{(l_2)}`. -/
noncomputable def evenQuasiSliceProj (σ : ℝ) (l₂ : ℤ) :
    AnalyticTorusFn σ →L[ℂ] AnalyticTorusFn σ :=
  modeFilterCLM σ (fun j ↦ j.2 = l₂ ∨ j.2 = -l₂)

/-- Fourier coefficients of `evenQuasiSliceProj`. -/
@[simp] theorem coeff_evenQuasiSliceProj (σ : ℝ) (l₂ : ℤ) (f : AnalyticTorusFn σ) (j : ℤ × ℤ) :
    (evenQuasiSliceProj σ l₂ f).coeff j = if j.2 = l₂ ∨ j.2 = -l₂ then f.coeff j else 0 :=
  coeff_modeFilterCLM σ _ f j

/-- `evenQuasiSliceProj` has operator norm at most `1`. -/
theorem norm_evenQuasiSliceProj_le (σ : ℝ) (l₂ : ℤ) : ‖evenQuasiSliceProj σ l₂‖ ≤ 1 :=
  norm_modeFilterCLM_le σ _

/-- `evenQuasiSliceProj` is idempotent. -/
@[simp] theorem evenQuasiSliceProj_idem (σ : ℝ) (l₂ : ℤ) (f : AnalyticTorusFn σ) :
    evenQuasiSliceProj σ l₂ (evenQuasiSliceProj σ l₂ f) = evenQuasiSliceProj σ l₂ f :=
  AnalyticTorusFn.ext_coeff fun j ↦ by
    rw [coeff_evenQuasiSliceProj, coeff_evenQuasiSliceProj]
    split_ifs <;> rfl

/-- On `\mathcal{X}_\sigma`, `evenQuasiSliceProj` lands in `\mathcal{X}_\sigma^{(l_2)}`. -/
theorem evenQuasiSliceProj_mem_evenQuasiSliceSubspace {σ : ℝ} (l₂ : ℤ) {f : AnalyticTorusFn σ}
    (hf : f ∈ evenZeroMeanSubspace σ) :
    evenQuasiSliceProj σ l₂ f ∈ evenQuasiSliceSubspace σ l₂ := by
  rw [mem_evenZeroMeanSubspace_iff] at hf
  rw [mem_evenQuasiSliceSubspace_iff]
  refine ⟨fun j₁ j₂ ⟨h1, h2⟩ ↦ by simp [h1, h2], fun ⟨j₁, j₂⟩ ↦ ?_⟩
  simp only [coeff_evenQuasiSliceProj, Prod.snd_neg]
  have heq : (-j₂ = l₂ ∨ -j₂ = -l₂) ↔ (j₂ = l₂ ∨ j₂ = -l₂) := by omega
  by_cases h : j₂ = l₂ ∨ j₂ = -l₂
  · have h' : -j₂ = l₂ ∨ -j₂ = -l₂ := heq.mpr h
    simp only [h, h', ↓reduceIte]
    exact hf.2 (j₁, j₂)
  · have h' : ¬(-j₂ = l₂ ∨ -j₂ = -l₂) := mt heq.mp h
    simp only [h, h', ↓reduceIte]

/-- For `l₂ > 0`, `\mathcal{X}_\sigma^{(l_2)}` is contained in `\mathcal{X}_\sigma^{\mathrm{qua}}`.
-/
theorem evenQuasiSliceSubspace_le_evenQuasiSubspace {σ : ℝ} {l₂ : ℤ} (hl₂ : 0 < l₂) :
    evenQuasiSliceSubspace σ l₂ ≤ evenQuasiSubspace σ := by
  intro f hf
  rw [mem_evenQuasiSliceSubspace_iff] at hf
  rw [mem_evenQuasiSubspace_iff]
  exact ⟨fun j₁ ↦ hf.1 j₁ 0 ⟨by omega, by omega⟩, hf.2⟩

/-- For `l₂ > 0`, `\mathcal{X}_\sigma^{(l_2)}` is contained in `\mathcal{X}_\sigma`. -/
theorem evenQuasiSliceSubspace_le_evenZeroMeanSubspace {σ : ℝ} {l₂ : ℤ} (hl₂ : 0 < l₂) :
    evenQuasiSliceSubspace σ l₂ ≤ evenZeroMeanSubspace σ := by
  intro f hf
  rw [mem_evenQuasiSliceSubspace_iff] at hf
  rw [mem_evenZeroMeanSubspace_iff]
  exact ⟨hf.1 0 0 ⟨by omega, by omega⟩, hf.2⟩

/-- `evenQuasiSliceProj` fixes every element of `\mathcal{X}_\sigma^{(l_2)}`. -/
theorem evenQuasiSliceProj_eq_self {σ : ℝ} {l₂ : ℤ} {f : AnalyticTorusFn σ}
    (hf : f ∈ evenQuasiSliceSubspace σ l₂) : evenQuasiSliceProj σ l₂ f = f := by
  rw [mem_evenQuasiSliceSubspace_iff] at hf
  refine AnalyticTorusFn.ext_coeff fun ⟨j₁, j₂⟩ ↦ ?_
  simp only [coeff_evenQuasiSliceProj]
  split_ifs with h
  · rfl
  · push Not at h
    exact (hf.1 j₁ j₂ h).symm

/-- For `l₂ > 0`, `evenQuasiSliceProj σ l₂` vanishes on `\mathcal{V}_\sigma^{\mathrm{per}}`. -/
theorem evenQuasiSliceProj_eq_zero_of_mem_periodicSubspace {σ : ℝ} {l₂ : ℤ} (hl₂ : 0 < l₂)
    {f : AnalyticTorusFn σ} (hf : f ∈ periodicSubspace σ) :
    evenQuasiSliceProj σ l₂ f = 0 :=
  AnalyticTorusFn.ext_coeff fun ⟨j₁, j₂⟩ ↦ by
    simp only [coeff_evenQuasiSliceProj, AnalyticTorusFn.coeff_zero]
    split_ifs with h
    · exact hf j₁ j₂ (by omega)
    · rfl

/-- Distinct positive slices `l₁ ≠ l₂` annihilate each other under `evenQuasiSliceProj`. -/
theorem evenQuasiSliceProj_eq_zero_of_ne {σ : ℝ} {l₁ l₂ : ℤ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hne : l₁ ≠ l₂) {f : AnalyticTorusFn σ} (hf : f ∈ evenQuasiSliceSubspace σ l₁) :
    evenQuasiSliceProj σ l₂ f = 0 := by
  rw [mem_evenQuasiSliceSubspace_iff] at hf
  refine AnalyticTorusFn.ext_coeff fun ⟨j₁, j₂⟩ ↦ ?_
  simp only [coeff_evenQuasiSliceProj, AnalyticTorusFn.coeff_zero]
  split_ifs with h
  · exact hf.1 j₁ j₂ ⟨by omega, by omega⟩
  · rfl

private theorem coeff_finset_sum_evenQuasiSliceProj {σ : ℝ} (f : AnalyticTorusFn σ)
    (s : Finset ℕ) (j : ℤ × ℤ) :
    (∑ n ∈ s, evenQuasiSliceProj σ ((n : ℤ) + 1) f).coeff j =
      if j.2 ≠ 0 ∧ j.2.natAbs - 1 ∈ s then f.coeff j else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert m s hm ih =>
    rw [Finset.sum_insert hm, AnalyticTorusFn.coeff_add, coeff_evenQuasiSliceProj, ih]
    by_cases hj0 : j.2 = 0
    · have h1 : ¬ (j.2 = (m : ℤ) + 1 ∨ j.2 = -((m : ℤ) + 1)) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
      simp [hj0]
    · by_cases hjm : j.2.natAbs - 1 = m
      · have h1 : j.2 = (m : ℤ) + 1 ∨ j.2 = -((m : ℤ) + 1) := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
        simp [hj0, hjm, hm]
      · have h1 : ¬ (j.2 = (m : ℤ) + 1 ∨ j.2 = -((m : ℤ) + 1)) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
        simp [hj0, hjm]

private theorem hasSum_ite_mem_real (s : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    HasSum (fun j : ℤ × ℤ ↦ if j ∈ s then w j else 0) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasSum_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine ((hasSum_ite_eq a (w a)).add ih).congr_fun fun j ↦ ?_
    by_cases hja : j = a
    · subst hja; simp [ha]
    · simp [hja]

private theorem hasSum_evenQuasiSliceProj_of_mem_quasiPeriodicSubspace {σ : ℝ}
    {f : AnalyticTorusFn σ} (hf : f ∈ quasiPeriodicSubspace σ) :
    HasSum (fun n : ℕ ↦ evenQuasiSliceProj σ ((n : ℤ) + 1) f) f := by
  classical
  let w : ℤ × ℤ → ℝ := fun j ↦
    ‖f.coeff j‖ ^ 2 * Real.exp (2 * σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))
  have hw : HasSum w (‖f‖ ^ 2) := AnalyticTorusFn.hasSum_norm_sq_coeff f
  have hw_nn (j : ℤ × ℤ) : 0 ≤ w j := by positivity
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hw) (ε ^ 2) (sq_pos_of_pos hε))
  refine Filter.eventually_atTop.mpr ⟨s₀.image (fun j : ℤ × ℤ ↦ j.2.natAbs - 1), fun s hs ↦ ?_⟩
  have hrem_s₀ : ‖f‖ ^ 2 - ∑ i ∈ s₀, w i < ε ^ 2 := by
    linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hs₀ s₀ Finset.Subset.rfl)).1]
  have hsub_s₀ : Summable fun j : ℤ × ℤ ↦ if j ∈ s₀ then (0 : ℝ) else w j :=
    hw.summable.of_nonneg_of_le (fun j ↦ by split_ifs <;> [exact le_rfl; exact hw_nn j])
      (fun j ↦ by split_ifs <;> [exact hw_nn j; exact le_rfl])
  have htsum_s₀ : (∑' j : ℤ × ℤ, if j ∈ s₀ then (0 : ℝ) else w j) = ‖f‖ ^ 2 - ∑ i ∈ s₀, w i := by
    have htot := ((hsub_s₀.hasSum.add (hasSum_ite_mem_real s₀ w)).congr_fun fun j ↦ by
      split_ifs <;> simp).unique hw
    linarith
  have hle_term (j : ℤ × ℤ) :
      ‖((∑ n ∈ s, evenQuasiSliceProj σ ((n : ℤ) + 1) f) - f).coeff j‖ ^ 2 *
        Real.exp (2 * σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) ≤
      if j ∈ s₀ then 0 else w j := by
    rw [AnalyticTorusFn.coeff_sub, coeff_finset_sum_evenQuasiSliceProj]
    by_cases hjs₀ : j ∈ s₀
    · simp only [hjs₀, ↓reduceIte]
      rcases eq_or_ne j.2 0 with hj2 | hj2
      · have hfc : f.coeff j = 0 := by
          rcases j with ⟨j₁, j₂⟩
          dsimp only at hj2
          subst hj2
          exact hf j₁
        simp [hj2, hfc]
      · have hmem : j.2.natAbs - 1 ∈ s := hs (Finset.mem_image_of_mem _ hjs₀)
        simp [hj2, hmem]
    · simp only [hjs₀, ↓reduceIte]
      split_ifs
      · simp [hw_nn j]
      · simp [w]
  have hnorm_le : ‖(∑ n ∈ s, evenQuasiSliceProj σ ((n : ℤ) + 1) f) - f‖ ^ 2 ≤
      ∑' j : ℤ × ℤ, if j ∈ s₀ then (0 : ℝ) else w j := by
    rw [AnalyticTorusFn.norm_sq_eq_tsum]
    exact (AnalyticTorusFn.hasSum_norm_sq_coeff _).summable.tsum_le_tsum hle_term hsub_s₀
  rw [dist_eq_norm]
  have hlt : ‖(∑ n ∈ s, evenQuasiSliceProj σ ((n : ℤ) + 1) f) - f‖ ^ 2 < ε ^ 2 :=
    (hnorm_le.trans_eq htsum_s₀).trans_lt hrem_s₀
  nlinarith [norm_nonneg ((∑ n ∈ s, evenQuasiSliceProj σ ((n : ℤ) + 1) f) - f)]

/-- Hilbert-space infinite direct-sum expansion `\mathcal{X}_\sigma^{\mathrm{qua}} =
\bigoplus_{l_2 = 1}^\infty \mathcal{X}_\sigma^{(l_2)}`. -/
theorem hasSum_evenQuasiSliceProj_evenQuasiSubspace {σ : ℝ} {f : AnalyticTorusFn σ}
    (hf : f ∈ evenQuasiSubspace σ) :
    HasSum (fun n : ℕ ↦ evenQuasiSliceProj σ ((n : ℤ) + 1) f) f :=
  hasSum_evenQuasiSliceProj_of_mem_quasiPeriodicSubspace (mem_evenQuasiSubspace_iff.mp hf).1

/-- Hilbert-space slice expansion on `\mathcal{X}_\sigma`: subtracting the periodic projection
leaves the unconditionally convergent sum of all positive quasi-periodic slices. -/
theorem hasSum_evenQuasiSliceProj_evenZeroMeanSubspace {σ : ℝ} {f : AnalyticTorusFn σ}
    (hf : f ∈ evenZeroMeanSubspace σ) :
    HasSum (fun n : ℕ ↦ evenQuasiSliceProj σ ((n : ℤ) + 1) f) (f - evenPeriodicProj σ f) := by
  have hzm := mem_evenZeroMeanSubspace_iff.mp hf
  have hper := mem_evenPeriodicSubspace_iff.mp (evenPeriodicProj_mem_evenPeriodicSubspace hf)
  have hqua : f - evenPeriodicProj σ f ∈ quasiPeriodicSubspace σ := fun j₁ ↦ by
    rw [AnalyticTorusFn.coeff_sub, coeff_evenPeriodicProj]
    by_cases hj₁ : j₁ = 0
    · subst hj₁; simp [hzm.1]
    · have hne : (j₁, (0 : ℤ)) ≠ (0, 0) := fun h ↦ hj₁ (Prod.ext_iff.mp h).1
      simp [hne]
  refine (hasSum_evenQuasiSliceProj_of_mem_quasiPeriodicSubspace hqua).congr_fun fun n ↦ ?_
  rw [map_sub, evenQuasiSliceProj_eq_zero_of_mem_periodicSubspace (by omega) hper.1, sub_zero]

section SliceCommutation

variable {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
  (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁) (k g τ : ℝ)

/-- Commutation of `evenPeriodicProj` with `linResidualCLM` on `\mathcal{X}_{\sigma_1} \times
\mathbb{C} \times \mathbb{C}` for an even periodic base wave. -/
theorem evenPeriodicProj_linResidualCLM (hσ : 0 < σ)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) {qdot : AnalyticTorusFn σ₁ × ℂ × ℂ}
    (hq : qdot.1 ∈ evenZeroMeanSubspace σ₁) :
    evenPeriodicProj ρ (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot) =
      linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (evenPeriodicProj σ₁ qdot.1, qdot.2) := by
  have hq' := mem_evenZeroMeanSubspace_iff.mp hq
  let u_per := evenPeriodicProj σ₁ qdot.1
  let u_qua := qdot.1 - u_per
  have hu_per : u_per ∈ evenPeriodicSubspace σ₁ := evenPeriodicProj_mem_evenPeriodicSubspace hq
  have hu_per' := mem_evenPeriodicSubspace_iff.mp hu_per
  have hu_qua : u_qua ∈ evenQuasiSubspace σ₁ := by
    rw [mem_evenQuasiSubspace_iff]
    refine ⟨fun j₁ ↦ ?_, (mem_evenZeroMeanSubspace_iff.mp
      (Submodule.sub_mem _ hq (mem_evenZeroMeanSubspace_iff.mpr ⟨hu_per'.2.1, hu_per'.2.2⟩))).2⟩
    simp only [u_qua, u_per, AnalyticTorusFn.coeff_sub, coeff_evenPeriodicProj]
    by_cases hj₁ : j₁ = 0
    · subst hj₁; simp [hq'.1]
    · have hne : (j₁, (0 : ℤ)) ≠ (0, 0) := fun h ↦ hj₁ (Prod.ext_iff.mp h).1
      simp [hne]
  have hsplit : qdot = (u_per, qdot.2) + (u_qua, 0, 0) := by
    rcases qdot with ⟨u, τd, bd⟩
    exact Prod.ext (by simp [u_qua]) (Prod.ext (by simp) (by simp))
  have hTq_qua := mem_evenQuasiSubspace_iff.mp
    (linResidualCLM_mem_evenQuasiSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven hu_qua)
  conv_lhs => rw [hsplit]
  rw [map_add, map_add,
    evenPeriodicProj_eq_self (linResidualCLM_mem_evenPeriodicSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ
      hσ heven (qdot := (u_per, qdot.2)) hu_per),
    evenPeriodicProj_eq_zero_of_mem_quasiPeriodicSubspace hTq_qua.1, add_zero]

/-- Commutation of `evenQuasiSliceProj` (`l₂ > 0`) with `linResidualCLM` on
`\mathcal{X}_{\sigma_1} \times \mathbb{C} \times \mathbb{C}` for an even periodic base wave. -/
theorem evenQuasiSliceProj_linResidualCLM (hσ : 0 < σ)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) {l₂ : ℤ} (hl₂ : 0 < l₂)
    {qdot : AnalyticTorusFn σ₁ × ℂ × ℂ} (hq : qdot.1 ∈ evenZeroMeanSubspace σ₁) :
    evenQuasiSliceProj ρ l₂ (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot) =
      linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (evenQuasiSliceProj σ₁ l₂ qdot.1, 0, 0) := by
  let T := linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ
  let L_eta : AnalyticTorusFn σ₁ →L[ℂ] AnalyticTorusFn ρ :=
    (evenQuasiSliceProj ρ l₂).comp (T.comp (ContinuousLinearMap.inl ℂ (AnalyticTorusFn σ₁) (ℂ × ℂ)))
  have hsplit : qdot = (evenPeriodicProj σ₁ qdot.1, qdot.2) +
      (qdot.1 - evenPeriodicProj σ₁ qdot.1, 0, 0) := by
    rcases qdot with ⟨u, τd, bd⟩
    exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  have hT_per := mem_evenPeriodicSubspace_iff.mp
    (linResidualCLM_mem_evenPeriodicSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven
      (qdot := (evenPeriodicProj σ₁ qdot.1, qdot.2))
      (evenPeriodicProj_mem_evenPeriodicSubspace hq))
  have hper0 : evenQuasiSliceProj ρ l₂ (T (evenPeriodicProj σ₁ qdot.1, qdot.2)) = 0 :=
    evenQuasiSliceProj_eq_zero_of_mem_periodicSubspace hl₂ hT_per.1
  have hsum_img := (hasSum_evenQuasiSliceProj_evenZeroMeanSubspace hq).map L_eta L_eta.continuous
  let n₀ : ℕ := (l₂ - 1).toNat
  have hn₀ : (n₀ : ℤ) + 1 = l₂ := by omega
  have h0_pair : ((0 : ℂ × ℂ)) = ((0 : ℂ), (0 : ℂ)) := rfl
  have hsingle : HasSum (fun n : ℕ ↦ L_eta (evenQuasiSliceProj σ₁ ((n : ℤ) + 1) qdot.1))
      (T (evenQuasiSliceProj σ₁ l₂ qdot.1, 0, 0)) := by
    refine (hasSum_ite_eq n₀ (T (evenQuasiSliceProj σ₁ l₂ qdot.1, 0, 0))).congr_fun fun n ↦ ?_
    change evenQuasiSliceProj ρ l₂ (T (evenQuasiSliceProj σ₁ ((n : ℤ) + 1) qdot.1, 0, 0)) =
      if n = n₀ then T (evenQuasiSliceProj σ₁ l₂ qdot.1, 0, 0) else 0
    by_cases hn : n = n₀
    · subst hn
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      dsimp only [T]
      rw [hn₀]
      exact evenQuasiSliceProj_eq_self
        (linResidualCLM_mem_evenQuasiSliceSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven hl₂
          (evenQuasiSliceProj_mem_evenQuasiSliceSubspace l₂ hq))
    · rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
      dsimp only [T]
      exact evenQuasiSliceProj_eq_zero_of_ne (by omega) hl₂ (by omega)
        (linResidualCLM_mem_evenQuasiSliceSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven (by omega)
          (evenQuasiSliceProj_mem_evenQuasiSliceSubspace ((n : ℤ) + 1) hq))
  have hqua_eq : evenQuasiSliceProj ρ l₂ (T (qdot.1 - evenPeriodicProj σ₁ qdot.1, 0, 0)) =
      T (evenQuasiSliceProj σ₁ l₂ qdot.1, 0, 0) :=
    hsum_img.unique hsingle
  change evenQuasiSliceProj ρ l₂ (T qdot) = T (evenQuasiSliceProj σ₁ l₂ qdot.1, 0, 0)
  conv_lhs => rw [hsplit]
  rw [map_add, map_add, hper0, zero_add, hqua_eq]

/-- Slice-by-slice kernel equivalence on the frozen-`\tau` domain
`\mathcal{D}_{\sigma_1} = (\mathcal{X}_{\sigma_1}, 0, \mathbb{C})`. -/
theorem linResidualCLM_eq_zero_iff_slices (hσ : 0 < σ)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) {qdot : AnalyticTorusFn σ₁ × ℂ × ℂ}
    (hq : qdot.1 ∈ evenZeroMeanSubspace σ₁) (hτ : qdot.2.1 = 0) :
    linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot = 0 ↔
      linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (evenPeriodicProj σ₁ qdot.1, 0, qdot.2.2) = 0 ∧
        ∀ l₂ : ℤ, 0 < l₂ →
          linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ
            (evenQuasiSliceProj σ₁ l₂ qdot.1, 0, 0) = 0 := by
  have hq2 : qdot.2 = (0, qdot.2.2) := Prod.ext hτ rfl
  constructor
  · intro h0
    refine ⟨?_, fun l₂ hl₂ ↦ ?_⟩
    · rw [← hq2, ← evenPeriodicProj_linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven hq,
        h0, map_zero]
    · rw [← evenQuasiSliceProj_linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven hl₂ hq,
        h0, map_zero]
  · rintro ⟨hper0, hslice0⟩
    have hmem := mem_evenZeroMeanSubspace_iff.mp
      (linResidualCLM_mem_evenZeroMeanSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven hq)
    have hp : evenPeriodicProj ρ (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot) = 0 := by
      rw [evenPeriodicProj_linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven hq, hq2, hper0]
    have hs (l₂ : ℤ) (hl₂ : 0 < l₂) :
        evenQuasiSliceProj ρ l₂ (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot) = 0 := by
      rw [evenQuasiSliceProj_linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven hl₂ hq,
        hslice0 l₂ hl₂]
    refine AnalyticTorusFn.ext_coeff fun ⟨j₁, j₂⟩ ↦ ?_
    rw [AnalyticTorusFn.coeff_zero]
    by_cases hj₂ : j₂ = 0
    · subst hj₂
      by_cases hj₁ : j₁ = 0
      · subst hj₁; exact hmem.1
      · have hne : (j₁, (0 : ℤ)) ≠ (0, 0) := fun h ↦ hj₁ (Prod.ext_iff.mp h).1
        simpa [hne] using congrArg (fun f : AnalyticTorusFn ρ ↦ f.coeff (j₁, 0)) hp
    · let l₂ : ℤ := if 0 < j₂ then j₂ else -j₂
      have hl₂ : 0 < l₂ := by dsimp only [l₂]; split_ifs <;> omega
      have hj_or : j₂ = l₂ ∨ j₂ = -l₂ := by dsimp only [l₂]; split_ifs <;> omega
      simpa [hj_or] using congrArg (fun f : AnalyticTorusFn ρ ↦ f.coeff (j₁, j₂)) (hs l₂ hl₂)

/-! ### Section 2: Simple Bifurcation Kernel Reduction -/

/-- Simple bifurcation kernel reduction: if the kernel of `D_q \mathcal{R}` on
`\mathcal{D}_{\sigma_1} = (\mathcal{X}_{\sigma_1}, 0, \mathbb{C})` is spanned by a non-zero periodic
null vector `qdot_per` and a non-periodic null vector `qdot_branch`, then `qdot_branch` has a
unique non-zero quasi-periodic slice `l₀ > 0`, its periodic part is a unique scalar multiple
`C • qdot_per`, and the kernel is spanned by `{qdot_per, qdot_qua}` where
`qdot_qua = (evenQuasiSliceProj σ₁ l₀ qdot_branch.1, 0, 0)`. -/
theorem simple_bifurcation_kernel_reduction (hσ : 0 < σ)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α)
    {qdot_per qdot_branch : AnalyticTorusFn σ₁ × ℂ × ℂ}
    (hper_mem : qdot_per.1 ∈ evenPeriodicSubspace σ₁)
    (hper_tau : qdot_per.2.1 = 0)
    (hper_ne : qdot_per ≠ 0)
    (hper_ker : linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot_per = 0)
    (hbr_mem : qdot_branch.1 ∈ evenZeroMeanSubspace σ₁)
    (hbr_not_per : qdot_branch.1 ∉ evenPeriodicSubspace σ₁)
    (hbr_tau : qdot_branch.2.1 = 0)
    (hbr_ker : linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot_branch = 0)
    (hspan : ∀ w : AnalyticTorusFn σ₁ × ℂ × ℂ,
      w.1 ∈ evenZeroMeanSubspace σ₁ → w.2.1 = 0 →
      linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ w = 0 →
      w ∈ Submodule.span ℂ {qdot_per, qdot_branch}) :
    (∃! l₀ : ℤ, 0 < l₀ ∧ evenQuasiSliceProj σ₁ l₀ qdot_branch.1 ≠ 0) ∧
    (∃! C : ℂ, (evenPeriodicProj σ₁ qdot_branch.1, (0 : ℂ), qdot_branch.2.2) = C • qdot_per) ∧
    ∀ (l₀ : ℤ) (C : ℂ),
      0 < l₀ → evenQuasiSliceProj σ₁ l₀ qdot_branch.1 ≠ 0 →
      (evenPeriodicProj σ₁ qdot_branch.1, (0 : ℂ), qdot_branch.2.2) = C • qdot_per →
      let qdot_qua : AnalyticTorusFn σ₁ × ℂ × ℂ :=
        (evenQuasiSliceProj σ₁ l₀ qdot_branch.1, 0, 0)
      qdot_qua.1 ∈ evenQuasiSliceSubspace σ₁ l₀ ∧
        qdot_qua ≠ 0 ∧
        linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot_qua = 0 ∧
        qdot_branch = C • qdot_per + qdot_qua ∧
        Submodule.span ℂ {qdot_per, qdot_branch} = Submodule.span ℂ {qdot_per, qdot_qua} ∧
        ∀ w : AnalyticTorusFn σ₁ × ℂ × ℂ,
          (w.1 ∈ evenZeroMeanSubspace σ₁ ∧ w.2.1 = 0 ∧
            linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ w = 0) ↔
          w ∈ Submodule.span ℂ {qdot_per, qdot_qua} := by
  have hper_mem' := mem_evenPeriodicSubspace_iff.mp hper_mem
  have hbr_mem' := mem_evenZeroMeanSubspace_iff.mp hbr_mem
  obtain ⟨hper_part_ker, hslice_ker⟩ :=
    (linResidualCLM_eq_zero_iff_slices d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven hbr_mem hbr_tau).mp
      hbr_ker
  have hexists_l₀ : ∃ l₀ : ℤ, 0 < l₀ ∧ evenQuasiSliceProj σ₁ l₀ qdot_branch.1 ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hbr_not_per (mem_evenPeriodicSubspace_iff.mpr ⟨fun j₁ j₂ hj₂ ↦ ?_, hbr_mem'.1,
      hbr_mem'.2⟩)
    let l₂ : ℤ := if 0 < j₂ then j₂ else -j₂
    have hl₂ : 0 < l₂ := by dsimp only [l₂]; split_ifs <;> omega
    have hj_or : j₂ = l₂ ∨ j₂ = -l₂ := by dsimp only [l₂]; split_ifs <;> omega
    simpa [hj_or] using congrArg (fun f : AnalyticTorusFn σ₁ ↦ f.coeff (j₁, j₂)) (hall l₂ hl₂)
  have huniq_l₀ : ∀ {l₁ l₂ : ℤ}, 0 < l₁ → evenQuasiSliceProj σ₁ l₁ qdot_branch.1 ≠ 0 →
      0 < l₂ → evenQuasiSliceProj σ₁ l₂ qdot_branch.1 ≠ 0 → l₁ = l₂ := by
    intro l₁ l₂ hl₁ hs₁ hl₂ hs₂
    by_contra hne
    let s₁ := evenQuasiSliceProj σ₁ l₁ qdot_branch.1
    have hs₁_sub : s₁ ∈ evenQuasiSliceSubspace σ₁ l₁ :=
      evenQuasiSliceProj_mem_evenQuasiSliceSubspace l₁ hbr_mem
    have hw₁_span : (s₁, (0 : ℂ), (0 : ℂ)) ∈ Submodule.span ℂ {qdot_per, qdot_branch} :=
      hspan (s₁, 0, 0) (evenQuasiSliceSubspace_le_evenZeroMeanSubspace hl₁ hs₁_sub) rfl
        (hslice_ker l₁ hl₁)
    rw [Submodule.mem_span_pair] at hw₁_span
    rcases hw₁_span with ⟨a, b_c, hab⟩
    have hab1 : a • qdot_per.1 + b_c • qdot_branch.1 = s₁ := congrArg Prod.fst hab
    have hproj2 := congrArg (evenQuasiSliceProj σ₁ l₂) hab1
    rw [map_add, map_smul, map_smul,
      evenQuasiSliceProj_eq_zero_of_mem_periodicSubspace hl₂ hper_mem'.1, smul_zero, zero_add,
      evenQuasiSliceProj_eq_zero_of_ne hl₁ hl₂ hne hs₁_sub] at hproj2
    have hb0 : b_c = 0 := (smul_eq_zero.mp hproj2).resolve_right hs₂
    rw [hb0, zero_smul, add_zero] at hab1
    have hproj1 := congrArg (evenQuasiSliceProj σ₁ l₁) hab1
    rw [map_smul, evenQuasiSliceProj_eq_zero_of_mem_periodicSubspace hl₁ hper_mem'.1, smul_zero,
      evenQuasiSliceProj_eq_self hs₁_sub] at hproj1
    exact hs₁ hproj1.symm
  obtain ⟨l₀_wit, hl₀_wit_pos, hl₀_wit_ne⟩ := hexists_l₀
  have hexists_C : ∃! C : ℂ,
      (evenPeriodicProj σ₁ qdot_branch.1, (0 : ℂ), qdot_branch.2.2) = C • qdot_per := by
    let w_per : AnalyticTorusFn σ₁ × ℂ × ℂ :=
      (evenPeriodicProj σ₁ qdot_branch.1, 0, qdot_branch.2.2)
    have hw_per_mem := mem_evenPeriodicSubspace_iff.mp
      (evenPeriodicProj_mem_evenPeriodicSubspace hbr_mem)
    have hw_span : w_per ∈ Submodule.span ℂ {qdot_per, qdot_branch} :=
      hspan w_per (mem_evenZeroMeanSubspace_iff.mpr ⟨hw_per_mem.2.1, hw_per_mem.2.2⟩) rfl
        hper_part_ker
    rw [Submodule.mem_span_pair] at hw_span
    rcases hw_span with ⟨C, b_c, hCb⟩
    have hCb_fst : C • qdot_per.1 + b_c • qdot_branch.1 = w_per.1 := congrArg Prod.fst hCb
    have hCb1 := congrArg (evenQuasiSliceProj σ₁ l₀_wit) hCb_fst
    rw [map_add, map_smul, map_smul,
      evenQuasiSliceProj_eq_zero_of_mem_periodicSubspace hl₀_wit_pos hper_mem'.1,
      evenQuasiSliceProj_eq_zero_of_mem_periodicSubspace hl₀_wit_pos hw_per_mem.1,
      smul_zero, zero_add] at hCb1
    have hb0 : b_c = 0 := (smul_eq_zero.mp hCb1).resolve_right hl₀_wit_ne
    rw [hb0, zero_smul, add_zero] at hCb
    refine ⟨C, hCb.symm, fun C' hC' ↦ ?_⟩
    have hdiff : (C' - C) • qdot_per = 0 := by
      rw [sub_smul, ← hC', hCb, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hper_ne)
  refine ⟨⟨l₀_wit, ⟨hl₀_wit_pos, hl₀_wit_ne⟩, fun l' ⟨hl'_pos, hl'_ne⟩ ↦
      huniq_l₀ hl'_pos hl'_ne hl₀_wit_pos hl₀_wit_ne⟩, hexists_C, ?_⟩
  intro l₀ C hl₀_pos hl₀_ne hC_eq qdot_qua
  have hqua_sub : qdot_qua.1 ∈ evenQuasiSliceSubspace σ₁ l₀ :=
    evenQuasiSliceProj_mem_evenQuasiSliceSubspace l₀ hbr_mem
  have hqua_ne : qdot_qua ≠ 0 := fun h0 ↦ hl₀_ne (congrArg Prod.fst h0)
  have hqua_ker : linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot_qua = 0 :=
    hslice_ker l₀ hl₀_pos
  have hbr_eta_eq : qdot_branch.1 = evenPeriodicProj σ₁ qdot_branch.1 +
      evenQuasiSliceProj σ₁ l₀ qdot_branch.1 := by
    refine AnalyticTorusFn.ext_coeff fun ⟨j₁, j₂⟩ ↦ ?_
    rw [AnalyticTorusFn.coeff_add, coeff_evenPeriodicProj, coeff_evenQuasiSliceProj]
    by_cases hj₂ : j₂ = 0
    · subst hj₂
      have hnot : ¬ ((0 : ℤ) = l₀ ∨ (0 : ℤ) = -l₀) := by omega
      simp only [hnot, ↓reduceIte, add_zero]
      by_cases hj₁ : j₁ = 0
      · subst hj₁; simp [hbr_mem'.1]
      · have hne0 : (j₁, (0 : ℤ)) ≠ (0, 0) := fun h ↦ hj₁ (Prod.ext_iff.mp h).1
        simp [hne0]
    · simp only [hj₂, false_and, ↓reduceIte, zero_add]
      by_cases hj_or : j₂ = l₀ ∨ j₂ = -l₀
      · simp [hj_or]
      · simp only [hj_or, ↓reduceIte]
        let l' : ℤ := if 0 < j₂ then j₂ else -j₂
        have hl'_pos : 0 < l' := by dsimp only [l']; split_ifs <;> omega
        have hl'_ne_l₀ : l' ≠ l₀ := by dsimp only [l']; split_ifs <;> omega
        have hzero_l' : evenQuasiSliceProj σ₁ l' qdot_branch.1 = 0 := by
          by_contra hne'
          exact hl'_ne_l₀ (huniq_l₀ hl'_pos hne' hl₀_pos hl₀_ne)
        have hj_or' : j₂ = l' ∨ j₂ = -l' := by dsimp only [l']; split_ifs <;> omega
        simpa [hj_or'] using congrArg (fun f : AnalyticTorusFn σ₁ ↦ f.coeff (j₁, j₂)) hzero_l'
  have hbr_decomp : qdot_branch = C • qdot_per + qdot_qua := by
    have hsplit : qdot_branch =
        (evenPeriodicProj σ₁ qdot_branch.1, 0, qdot_branch.2.2) + qdot_qua :=
      Prod.ext hbr_eta_eq (Prod.ext (by simp [hbr_tau, qdot_qua]) (by simp [qdot_qua]))
    rw [hsplit, hC_eq]
  have hspan_eq : Submodule.span ℂ {qdot_per, qdot_branch} =
      Submodule.span ℂ {qdot_per, qdot_qua} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro v hv
      rcases hv with rfl | rfl
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · rw [hbr_decomp]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ C (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · rw [Submodule.span_le]
      intro v hv
      rcases hv with rfl | rfl
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · have hq_eq : qdot_qua = qdot_branch - C • qdot_per := eq_sub_of_add_eq' hbr_decomp.symm
        rw [hq_eq]
        exact Submodule.sub_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Submodule.smul_mem _ C (Submodule.subset_span (Set.mem_insert _ _)))
  refine ⟨hqua_sub, hqua_ne, hqua_ker, hbr_decomp, hspan_eq, fun w ↦ ?_⟩
  rw [← hspan_eq]
  constructor
  · rintro ⟨hw1, hw2, hw3⟩
    exact hspan w hw1 hw2 hw3
  · intro hw
    rw [hspan_eq, Submodule.mem_span_pair] at hw
    rcases hw with ⟨a, b_c, rfl⟩
    refine ⟨Submodule.add_mem _
        (Submodule.smul_mem _ a (mem_evenZeroMeanSubspace_iff.mpr ⟨hper_mem'.2.1, hper_mem'.2.2⟩))
        (Submodule.smul_mem _ b_c (evenQuasiSliceSubspace_le_evenZeroMeanSubspace hl₀_pos
          hqua_sub)),
      by simp [hper_tau, qdot_qua],
      by rw [map_add, map_smul, map_smul, hper_ker, hqua_ker, smul_zero, smul_zero, add_zero]⟩

end SliceCommutation

/-! ### Section 3: Frequency Rescaling `l₀ ↦ 1` and Vanishing `C = 0` under `\alpha_2 + \pi` Shift
-/

private def swapSliceCoord (l₀ m : ℤ) : ℤ :=
  if m = 1 then l₀
  else if m = l₀ then 1
  else if m = -1 then -l₀
  else if m = -l₀ then -1
  else m

private theorem swapSliceCoord_involutive {l₀ : ℤ} (hl₀ : 1 ≤ l₀) (m : ℤ) :
    swapSliceCoord l₀ (swapSliceCoord l₀ m) = m := by
  by_cases h1 : m = 1
  · rw [h1]
    rcases eq_or_lt_of_le hl₀ with rfl | hl₀'
    · simp [swapSliceCoord]
    · have hs1 : swapSliceCoord l₀ 1 = l₀ := by simp [swapSliceCoord]
      have hne : l₀ ≠ 1 := by omega
      have hs2 : swapSliceCoord l₀ l₀ = 1 := by simp [swapSliceCoord, hne]
      rw [hs1, hs2]
  · by_cases hl : m = l₀
    · rw [hl]
      have hs1 : swapSliceCoord l₀ l₀ = 1 := by simp [swapSliceCoord, hl ▸ h1]
      have hs2 : swapSliceCoord l₀ 1 = l₀ := by simp [swapSliceCoord]
      rw [hs1, hs2]
    · by_cases hm1 : m = -1
      · rcases eq_or_lt_of_le hl₀ with rfl | hl₀'
        · rw [hm1]; simp [swapSliceCoord]
        · rw [hm1]
          have hne1 : (-1 : ℤ) ≠ 1 := by decide
          have hnel : (-1 : ℤ) ≠ l₀ := by omega
          have hs1 : swapSliceCoord l₀ (-1) = -l₀ := by simp [swapSliceCoord, hne1, hnel]
          have hmne1 : -l₀ ≠ 1 := by omega
          have hmnel : -l₀ ≠ l₀ := by omega
          have hmnem1 : -l₀ ≠ -1 := by omega
          have hs2 : swapSliceCoord l₀ (-l₀) = -1 := by
            simp [swapSliceCoord, hmne1, hmnel, hmnem1]
          rw [hs1, hs2]
      · by_cases hml : m = -l₀
        · rcases eq_or_lt_of_le hl₀ with rfl | hl₀'
          · exact False.elim (hm1 hml)
          · rw [hml]
            have hml1 : -l₀ ≠ 1 := by omega
            have hmll : -l₀ ≠ l₀ := by omega
            have hmlm1 : -l₀ ≠ -1 := by omega
            have hs1 : swapSliceCoord l₀ (-l₀) = -1 := by
              simp [swapSliceCoord, hml1, hmll, hmlm1]
            have hne1 : (-1 : ℤ) ≠ 1 := by decide
            have hnel : (-1 : ℤ) ≠ l₀ := by omega
            have hs2 : swapSliceCoord l₀ (-1) = -l₀ := by
              simp [swapSliceCoord, hne1, hnel]
            rw [hs1, hs2]
        · have hs : swapSliceCoord l₀ m = m := by
            simp [swapSliceCoord, h1, hl, hm1, hml]
          rw [hs, hs]

private def swapSliceEquiv {l₀ : ℤ} (hl₀ : 1 ≤ l₀) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun j := (j.1, swapSliceCoord l₀ j.2)
  invFun j := (j.1, swapSliceCoord l₀ j.2)
  left_inv j := Prod.ext rfl (swapSliceCoord_involutive hl₀ j.2)
  right_inv j := Prod.ext rfl (swapSliceCoord_involutive hl₀ j.2)

private theorem memℓp_comp_swapSliceEquiv {σ : ℝ} {l₀ : ℤ} (hl₀ : 1 ≤ l₀)
    (f : AnalyticTorusFn σ) :
    Memℓp (fun j : ℤ × ℤ ↦ f.toLp (swapSliceEquiv hl₀ j)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hf := (memℓp_gen_iff (by norm_num)).mp (lp.memℓp f.toLp)
  exact (swapSliceEquiv hl₀).summable_iff.mpr hf

/-- Contractive slice-compression operator sending Fourier modes `(j₁, l₀)` to `(j₁, 1)`,
`(j₁, -l₀)` to `(j₁, -1)`, and all other modes to `0` (`σ ≥ 0`, `l₀ ≥ 1`). -/
noncomputable def compressQuasiSlice {σ : ℝ} (hσ : 0 ≤ σ) {l₀ : ℤ} (hl₀ : 1 ≤ l₀) :
    AnalyticTorusFn σ →L[ℂ] AnalyticTorusFn σ :=
  let c : ℝ := Real.exp (σ * (1 - (l₀ : ℝ)))
  have hc_le : c ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hσ (sub_nonpos.mpr (by exact_mod_cast hl₀)))
  let L : AnalyticTorusFn σ →ₗ[ℂ] AnalyticTorusFn σ :=
    { toFun := fun f ↦
        ⟨⟨fun j ↦ if j.2 = 1 ∨ j.2 = -1 then f.toLp (swapSliceEquiv hl₀ j) * (c : ℂ) else 0,
          (memℓp_comp_swapSliceEquiv hl₀ f).mono' fun j ↦ by
            split_ifs
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
              exact mul_le_of_le_one_right (norm_nonneg _) hc_le
            · simp⟩⟩
      map_add' := fun f g ↦ by
        ext j
        simp only [AnalyticTorusFn.toLp_add, lp.coeFn_add, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun a f ↦ by
        ext j
        simp only [AnalyticTorusFn.toLp_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        split_ifs <;> ring }
  L.mkContinuous 1 fun f ↦ by
    rw [one_mul]
    have hsq : ‖L f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [AnalyticTorusFn.norm_def, AnalyticTorusFn.norm_def]
      have hg := lp.hasSum_norm (p := 2) (by norm_num) (L f).toLp
      have hf := (swapSliceEquiv hl₀).hasSum_iff.mpr
        (lp.hasSum_norm (p := 2) (by norm_num) f.toLp)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Function.comp_def] at hg hf
      refine hasSum_le (fun j ↦ ?_) hg hf
      change ‖if j.2 = 1 ∨ j.2 = -1 then f.toLp (swapSliceEquiv hl₀ j) * (c : ℂ) else 0‖ ^ 2 ≤
        ‖f.toLp (swapSliceEquiv hl₀ j)‖ ^ 2
      split_ifs
      · refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_right (norm_nonneg _) hc_le
      · simp
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Fourier coefficients of `compressQuasiSlice`. -/
@[simp] theorem coeff_compressQuasiSlice {σ : ℝ} (hσ : 0 ≤ σ) {l₀ : ℤ} (hl₀ : 1 ≤ l₀)
    (f : AnalyticTorusFn σ) (j : ℤ × ℤ) :
    (compressQuasiSlice hσ hl₀ f).coeff j =
      if j.2 = 1 then f.coeff (j.1, l₀)
      else if j.2 = -1 then f.coeff (j.1, -l₀)
      else 0 := by
  have hlp : (compressQuasiSlice hσ hl₀ f).toLp j =
      if j.2 = 1 ∨ j.2 = -1 then
        f.toLp (swapSliceEquiv hl₀ j) * (Real.exp (σ * (1 - (l₀ : ℝ))) : ℂ)
      else 0 := rfl
  rw [AnalyticTorusFn.coeff_def, hlp]
  rcases j with ⟨j₁, j₂⟩
  by_cases hj1 : j₂ = 1
  · subst hj1
    have hsw : swapSliceEquiv hl₀ (j₁, 1) = (j₁, l₀) := by
      simp [swapSliceEquiv, swapSliceCoord]
    simp only [true_or, ↓reduceIte, hsw, AnalyticTorusFn.toLp_eq_coeff_mul_exp]
    have hexp : ((Real.exp (σ * (|(j₁ : ℝ)| + |(l₀ : ℝ)|)) : ℝ) : ℂ) *
        ((Real.exp (σ * (1 - (l₀ : ℝ))) : ℝ) : ℂ) *
        ((Real.exp (-σ * (|(j₁ : ℝ)| + |((1 : ℤ) : ℝ)|)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      have hl₀_nn : (0 : ℝ) ≤ (l₀ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ l₀)
      simp only [abs_of_nonneg hl₀_nn, Int.cast_one, abs_one]
      have h0 : σ * (|(j₁ : ℝ)| + (l₀ : ℝ)) + σ * (1 - (l₀ : ℝ)) +
          -σ * (|(j₁ : ℝ)| + 1) = 0 := by ring
      rw [h0, Real.exp_zero, Complex.ofReal_one]
    linear_combination f.coeff (j₁, l₀) * hexp
  · by_cases hjm1 : j₂ = -1
    · subst hjm1
      have hsw : swapSliceEquiv hl₀ (j₁, -1) = (j₁, -l₀) := by
        have h1 : (-1 : ℤ) ≠ 1 := by decide
        have h2 : (-1 : ℤ) ≠ l₀ := by omega
        simp [swapSliceEquiv, swapSliceCoord, h1, h2]
      simp only [hj1, or_true, ↓reduceIte, hsw, AnalyticTorusFn.toLp_eq_coeff_mul_exp]
      have hexp : ((Real.exp (σ * (|(j₁ : ℝ)| + |((-l₀ : ℤ) : ℝ)|)) : ℝ) : ℂ) *
          ((Real.exp (σ * (1 - (l₀ : ℝ))) : ℝ) : ℂ) *
          ((Real.exp (-σ * (|(j₁ : ℝ)| + |((-1 : ℤ) : ℝ)|)) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
        have hl₀_nn : (0 : ℝ) ≤ (l₀ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ l₀)
        simp only [Int.cast_neg, abs_neg, abs_of_nonneg hl₀_nn, Int.cast_one, abs_one]
        have h0 : σ * (|(j₁ : ℝ)| + (l₀ : ℝ)) + σ * (1 - (l₀ : ℝ)) +
            -σ * (|(j₁ : ℝ)| + 1) = 0 := by ring
        rw [h0, Real.exp_zero, Complex.ofReal_one]
      linear_combination f.coeff (j₁, -l₀) * hexp
    · simp [hj1, hjm1]

/-- `compressQuasiSlice` has operator norm at most `1`. -/
theorem norm_compressQuasiSlice_le {σ : ℝ} (hσ : 0 ≤ σ) {l₀ : ℤ} (hl₀ : 1 ≤ l₀) :
    ‖compressQuasiSlice hσ hl₀‖ ≤ 1 := by
  rw [compressQuasiSlice]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `compressQuasiSlice` maps `\mathcal{X}_\sigma^{(l_0)}` into `\mathcal{X}_\sigma^{(1)}`. -/
theorem compressQuasiSlice_mem_evenQuasiSliceSubspace {σ : ℝ} (hσ : 0 ≤ σ) {l₀ : ℤ}
    (hl₀ : 1 ≤ l₀) {u : AnalyticTorusFn σ} (hu : u ∈ evenQuasiSliceSubspace σ l₀) :
    compressQuasiSlice hσ hl₀ u ∈ evenQuasiSliceSubspace σ 1 := by
  rw [mem_evenQuasiSliceSubspace_iff] at hu ⊢
  refine ⟨fun j₁ j₂ ⟨h1, h2⟩ ↦ by simp [h1, h2], fun ⟨j₁, j₂⟩ ↦ ?_⟩
  simp only [coeff_compressQuasiSlice, Prod.neg_mk]
  by_cases hj1 : j₂ = 1
  · subst hj1
    have h1 : (-1 : ℤ) ≠ 1 := by decide
    simp only [h1, ↓reduceIte]
    exact hu.2 (j₁, l₀)
  · by_cases hjm1 : j₂ = -1
    · subst hjm1
      have h1 : -(-1 : ℤ) = 1 := by decide
      simp only [hj1, h1, ↓reduceIte]
      simpa using hu.2 (j₁, -l₀)
    · have hn1 : -j₂ ≠ 1 := by omega
      have hnm1 : -j₂ ≠ -1 := by omega
      simp [hj1, hjm1, hn1, hnm1]

/-- `compressQuasiSlice` is injective on `\mathcal{X}_\sigma^{(l_0)}`. -/
theorem compressQuasiSlice_injOn {σ : ℝ} (hσ : 0 ≤ σ) {l₀ : ℤ} (hl₀ : 1 ≤ l₀) :
    Set.InjOn (compressQuasiSlice hσ hl₀) (evenQuasiSliceSubspace σ l₀) := by
  intro u hu v hv huv
  change u ∈ evenQuasiSliceSubspace σ l₀ at hu
  change v ∈ evenQuasiSliceSubspace σ l₀ at hv
  rw [mem_evenQuasiSliceSubspace_iff] at hu hv
  refine AnalyticTorusFn.ext_coeff fun ⟨j₁, j₂⟩ ↦ ?_
  by_cases hj1 : j₂ = l₀
  · subst hj1
    simpa using congrArg (fun g : AnalyticTorusFn σ ↦ g.coeff (j₁, 1)) huv
  · by_cases hjm1 : j₂ = -l₀
    · subst hjm1
      have hne : (-1 : ℤ) ≠ 1 := by decide
      simpa [hne] using congrArg (fun g : AnalyticTorusFn σ ↦ g.coeff (j₁, -1)) huv
    · rw [hu.1 j₁ j₂ ⟨hj1, hjm1⟩, hv.1 j₁ j₂ ⟨hj1, hjm1⟩]

/-- `compressQuasiSlice` maps `\varphi_{(j_1, l_0)}` to `\varphi_{(j_1, 1)}`. -/
theorem compressQuasiSlice_varphiMode {σ : ℝ} (hσ : 0 ≤ σ) {l₀ : ℤ} (hl₀ : 1 ≤ l₀) (j₁ : ℤ) :
    compressQuasiSlice hσ hl₀ (varphiMode σ (j₁, l₀)) = varphiMode σ (j₁, 1) := by
  have hne_l₀ : (j₁, l₀) ≠ (0, 0) := fun h ↦ by have := (Prod.ext_iff.mp h).2; omega
  have hne_1 : (j₁, (1 : ℤ)) ≠ (0, 0) := fun h ↦ by have := (Prod.ext_iff.mp h).2; omega
  refine AnalyticTorusFn.ext_coeff fun ⟨m₁, m₂⟩ ↦ ?_
  simp only [coeff_compressQuasiSlice, coeff_varphiMode, hne_l₀, hne_1, ↓reduceIte, Prod.neg_mk,
    Prod.mk.injEq]
  by_cases hm1 : m₂ = 1
  · subst hm1
    have h1 : l₀ ≠ -l₀ := by omega
    have h2 : (1 : ℤ) ≠ -1 := by decide
    simp [h1, h2]
  · by_cases hmm1 : m₂ = -1
    · subst hmm1
      have h1 : -l₀ ≠ l₀ := by omega
      have h2 : (-1 : ℤ) ≠ 1 := by decide
      simp [h1, h2]
    · simp [hm1, hmm1]

private theorem hasSum_varphiMode_of_mem_evenQuasiSliceSubspace {σ : ℝ} {l₀ : ℤ} (hl₀ : 1 ≤ l₀)
    {u : AnalyticTorusFn σ} (hu : u ∈ evenQuasiSliceSubspace σ l₀) :
    HasSum (fun l₁ : ℤ ↦ u.coeff (l₁, l₀) • varphiMode σ (l₁, l₀)) u := by
  rw [mem_evenQuasiSliceSubspace_iff] at hu
  let u_pos := modeFilterCLM σ (fun j ↦ j.2 = l₀) u
  let u_neg := modeFilterCLM σ (fun j ↦ j.2 = -l₀) u
  have hpos_mem : u_pos ∈ sliceSubspace σ l₀ := fun j₁ j₂ hj₂ ↦ by
    simp [u_pos, coeff_modeFilterCLM, hj₂]
  have hneg_mem : u_neg ∈ sliceSubspace σ (-l₀) := fun j₁ j₂ hj₂ ↦ by
    simp [u_neg, coeff_modeFilterCLM, hj₂]
  have hu_split : u = u_pos + u_neg := AnalyticTorusFn.ext_coeff fun ⟨j₁, j₂⟩ ↦ by
    simp only [u_pos, u_neg, AnalyticTorusFn.coeff_add, coeff_modeFilterCLM]
    by_cases h1 : j₂ = l₀
    · subst h1
      have hne : j₂ ≠ -j₂ := by omega
      simp [hne]
    · by_cases h2 : j₂ = -l₀
      · subst h2
        have hne : -l₀ ≠ l₀ := by omega
        simp [hne]
      · simp [h1, h2, hu.1 j₁ j₂ ⟨h1, h2⟩]
  have hs_pos : HasSum (fun l₁ : ℤ ↦ AnalyticTorusFn.singleMode σ (l₁, l₀) (u.coeff (l₁, l₀)))
      u_pos :=
    (hasSum_singleMode_slice hpos_mem).congr_fun fun l₁ ↦ by
      simp [u_pos, coeff_modeFilterCLM]
  have hs_neg0 := hasSum_singleMode_slice hneg_mem
  have hs_neg : HasSum
      (fun l₁ : ℤ ↦ AnalyticTorusFn.singleMode σ (-l₁, -l₀) (u.coeff (l₁, l₀))) u_neg := by
    refine ((Equiv.neg ℤ).hasSum_iff.mpr hs_neg0).congr_fun fun l₁ ↦ ?_
    simp only [Function.comp_apply, Equiv.neg_apply, u_neg, coeff_modeFilterCLM, ↓reduceIte]
    have hev : u.coeff (-l₁, -l₀) = u.coeff (l₁, l₀) := hu.2 (l₁, l₀)
    rw [hev]
  have hcomb : HasSum (fun l₁ : ℤ ↦ u.coeff (l₁, l₀) • varphiMode σ (l₁, l₀)) (u_pos + u_neg) := by
    refine (hs_pos.add hs_neg).congr_fun fun l₁ ↦ ?_
    have hne : (l₁, l₀) ≠ (0, 0) := fun h ↦ by have := (Prod.ext_iff.mp h).2; omega
    refine AnalyticTorusFn.ext_coeff fun j ↦ ?_
    simp only [AnalyticTorusFn.coeff_add, AnalyticTorusFn.coeff_smul, coeff_varphiMode, hne,
      ↓reduceIte, AnalyticTorusFn.coeff_singleMode, Prod.neg_mk, mul_add]
    split_ifs <;> simp
  rwa [← hu_split] at hcomb

/-- `compressQuasiSlice` intertwines `linResidualCLM` at wavenumber `k` on
`\mathcal{X}_{\sigma_1}^{(l_0)}` with `linResidualCLM` at rescaled wavenumber `k * l₀` on
`\mathcal{X}_{\sigma_1}^{(1)}`. -/
theorem compressQuasiSlice_linResidualCLM {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (hσ : 0 < σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α)
    {l₀ : ℤ} (hl₀ : 1 ≤ l₀) {u : AnalyticTorusFn σ₁}
    (hu : u ∈ evenQuasiSliceSubspace σ₁ l₀) :
    compressQuasiSlice hρ_pos.le hl₀
        (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (u, 0, 0)) =
      linResidualCLM d hρ_pos hρ_lt hρ_σ₁ (k * (l₀ : ℝ)) g τ
        (compressQuasiSlice (hρ_pos.trans hρ_σ₁).le hl₀ u, 0, 0) := by
  have hσ₁_nn : 0 ≤ σ₁ := (hρ_pos.trans hρ_σ₁).le
  let T_k : AnalyticTorusFn σ₁ →L[ℂ] AnalyticTorusFn ρ :=
    (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ).comp
      (ContinuousLinearMap.inl ℂ (AnalyticTorusFn σ₁) (ℂ × ℂ))
  let T_res : AnalyticTorusFn σ₁ →L[ℂ] AnalyticTorusFn ρ :=
    (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ (k * (l₀ : ℝ)) g τ).comp
      (ContinuousLinearMap.inl ℂ (AnalyticTorusFn σ₁) (ℂ × ℂ))
  let L₁ : AnalyticTorusFn σ₁ →L[ℂ] AnalyticTorusFn ρ :=
    (compressQuasiSlice hρ_pos.le hl₀).comp T_k
  let L₂ : AnalyticTorusFn σ₁ →L[ℂ] AnalyticTorusFn ρ :=
    T_res.comp (compressQuasiSlice hσ₁_nn hl₀)
  have hmode (l₁ : ℤ) : L₁ (varphiMode σ₁ (l₁, l₀)) = L₂ (varphiMode σ₁ (l₁, l₀)) := by
    have hl_lat : (l₁, l₀) ∈ modeLattice := mem_modeLattice_iff.mpr (Or.inl (by omega))
    have h1_lat : (l₁, (1 : ℤ)) ∈ modeLattice := mem_modeLattice_iff.mpr (Or.inl zero_lt_one)
    have hs1 := (hasSum_linResidualCLM_varphiMode d hρ_pos hρ_lt hρ_σ₁ k g τ hσ hreal heven
      hl_lat).map (compressQuasiSlice hρ_pos.le hl₀) (compressQuasiSlice hρ_pos.le hl₀).continuous
    have hs2 := hasSum_linResidualCLM_varphiMode d hρ_pos hρ_lt hρ_σ₁ (k * (l₀ : ℝ)) g τ hσ
      hreal heven h1_lat
    dsimp only [L₁, L₂, T_k, T_res, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    rw [compressQuasiSlice_varphiMode hσ₁_nn hl₀ l₁]
    refine hs1.unique (hs2.congr_fun fun j₁ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [map_smul, compressQuasiSlice_varphiMode hρ_pos.le hl₀ j₁,
      blochModeUCoeff_rescale d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ (by omega : l₀ ≠ 0) j₁]
  have hu_sum := hasSum_varphiMode_of_mem_evenQuasiSliceSubspace hl₀ hu
  have hL₁ := hu_sum.map L₁ L₁.continuous
  have hL₂ := hu_sum.map L₂ L₂.continuous
  exact hL₁.unique (hL₂.congr_fun fun l₁ ↦ by
    simp only [Function.comp_apply, map_smul, hmode l₁])

/-- Frequency-rescaling kernel equivalence: for `u ∈ evenQuasiSliceSubspace σ₁ l₀` (`l₀ ≥ 1`),
`(u, 0, 0)` lies in the kernel of `D_q \mathcal{R}` at wavenumber `k` if and only if
`(compressQuasiSlice ... u, 0, 0)` lies in the kernel of `D_q \mathcal{R}` at wavenumber
`k * l₀`. -/
theorem linResidualCLM_eq_zero_iff_compressQuasiSlice {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ}
    {b : ℝ} (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (hσ : 0 < σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α)
    {l₀ : ℤ} (hl₀ : 1 ≤ l₀) {u : AnalyticTorusFn σ₁}
    (hu : u ∈ evenQuasiSliceSubspace σ₁ l₀) :
    linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (u, 0, 0) = 0 ↔
      linResidualCLM d hρ_pos hρ_lt hρ_σ₁ (k * (l₀ : ℝ)) g τ
        (compressQuasiSlice (hρ_pos.trans hρ_σ₁).le hl₀ u, 0, 0) = 0 := by
  rw [← compressQuasiSlice_linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ hσ hreal heven hl₀ hu]
  constructor
  · intro h0
    rw [h0, map_zero]
  · intro h0
    have hmem : linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (u, 0, 0) ∈
        evenQuasiSliceSubspace ρ l₀ :=
      linResidualCLM_mem_evenQuasiSliceSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ hσ heven (by omega) hu
    exact compressQuasiSlice_injOn hρ_pos.le hl₀ hmem (Submodule.zero_mem _)
      (h0.trans (map_zero _).symm)

/-- Every element of the fundamental quasi-periodic slice `\mathcal{X}_\sigma^{(1)}` changes sign
under a half-period shift `\alpha_2 \mapsto \alpha_2 + \pi`. -/
theorem evalR_add_pi_snd_of_mem_evenQuasiSlice_one {σ : ℝ} {u : AnalyticTorusFn σ}
    (hu : u ∈ evenQuasiSliceSubspace σ 1) (α₁ α₂ : ℝ) :
    u.evalR (α₁, α₂ + π) = -u.evalR (α₁, α₂) := by
  rw [mem_evenQuasiSliceSubspace_iff] at hu
  rw [AnalyticTorusFn.evalR_eq_tsum, AnalyticTorusFn.evalR_eq_tsum, ← tsum_neg]
  refine tsum_congr fun ⟨j₁, j₂⟩ ↦ ?_
  dsimp only
  by_cases hj1 : j₂ = 1
  · subst hj1
    have hexp : Complex.exp (Complex.I * ((j₁ : ℂ) * (α₁ : ℂ) +
          ((1 : ℤ) : ℂ) * ((α₂ + π : ℝ) : ℂ))) =
        -Complex.exp (Complex.I * ((j₁ : ℂ) * (α₁ : ℂ) + ((1 : ℤ) : ℂ) * (α₂ : ℂ))) := by
      rw [show Complex.I * ((j₁ : ℂ) * (α₁ : ℂ) + ((1 : ℤ) : ℂ) * ((α₂ + π : ℝ) : ℂ)) =
          Complex.I * ((j₁ : ℂ) * (α₁ : ℂ) + ((1 : ℤ) : ℂ) * (α₂ : ℂ)) +
            (π : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    rw [hexp, mul_neg]
  · by_cases hjm1 : j₂ = -1
    · subst hjm1
      have hexp : Complex.exp (Complex.I * ((j₁ : ℂ) * (α₁ : ℂ) +
            ((-1 : ℤ) : ℂ) * ((α₂ + π : ℝ) : ℂ))) =
          -Complex.exp (Complex.I * ((j₁ : ℂ) * (α₁ : ℂ) + ((-1 : ℤ) : ℂ) * (α₂ : ℂ))) := by
        rw [show Complex.I * ((j₁ : ℂ) * (α₁ : ℂ) + ((-1 : ℤ) : ℂ) * ((α₂ + π : ℝ) : ℂ)) =
            Complex.I * ((j₁ : ℂ) * (α₁ : ℂ) + ((-1 : ℤ) : ℂ) * (α₂ : ℂ)) -
              (π : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
      rw [hexp, mul_neg]
    · rw [hu.1 j₁ j₂ ⟨hj1, hjm1⟩, zero_mul, zero_mul, neg_zero]

/-- Differentiating a branch satisfying `\eta(-\theta)(\alpha_1, \alpha_2) =
\eta(\theta)(\alpha_1, \alpha_2 + \pi)` and `b(-\theta) = b(\theta)` at `\theta = 0` yields
`\dot{b} = 0` and `\dot{\eta}(\alpha_1, \alpha_2 + \pi) = -\dot{\eta}(\alpha_1, \alpha_2)`. -/
theorem alpha2_shift_symmetry_deriv {η_path : ℝ → ℝ × ℝ → ℂ} {b_path : ℝ → ℂ}
    {ηdot : ℝ × ℝ → ℂ} {bdot : ℂ}
    (hη_sym : ∀ θ α₁ α₂ : ℝ, η_path (-θ) (α₁, α₂) = η_path θ (α₁, α₂ + π))
    (hb_sym : ∀ θ : ℝ, b_path (-θ) = b_path θ)
    (hη_deriv : ∀ α : ℝ × ℝ, HasDerivAt (fun θ : ℝ ↦ η_path θ α) (ηdot α) 0)
    (hb_deriv : HasDerivAt b_path bdot 0) :
    bdot = 0 ∧ ∀ α₁ α₂ : ℝ, ηdot (α₁, α₂ + π) = -ηdot (α₁, α₂) := by
  have hneg0 : HasDerivAt (fun θ : ℝ ↦ -θ) (-1 : ℝ) 0 := hasDerivAt_neg 0
  have hb_deriv0 : HasDerivAt b_path bdot (-(0 : ℝ)) := by simpa using hb_deriv
  have hb_neg : HasDerivAt (fun θ : ℝ ↦ b_path (-θ)) (-bdot) 0 := by
    simpa [Function.comp_def] using
      (hb_deriv0.scomp (0 : ℝ) hneg0 :
        HasDerivAt (b_path ∘ (fun θ : ℝ ↦ -θ)) ((-1 : ℝ) • bdot) (0 : ℝ))
  have hb_eq : -bdot = bdot := by
    rw [funext hb_sym] at hb_neg
    exact hb_neg.unique hb_deriv
  have hb0 : bdot = 0 :=
    (mul_eq_zero.mp (by linear_combination -hb_eq : (2 : ℂ) * bdot = 0)).resolve_left two_ne_zero
  refine ⟨hb0, fun α₁ α₂ ↦ ?_⟩
  have hη_deriv0 : HasDerivAt (fun θ : ℝ ↦ η_path θ (α₁, α₂)) (ηdot (α₁, α₂)) (-(0 : ℝ)) := by
    simpa using hη_deriv (α₁, α₂)
  have hη_neg : HasDerivAt (fun θ : ℝ ↦ η_path (-θ) (α₁, α₂)) (-ηdot (α₁, α₂)) 0 := by
    simpa [Function.comp_def] using
      (hη_deriv0.scomp (0 : ℝ) hneg0 :
        HasDerivAt ((fun θ : ℝ ↦ η_path θ (α₁, α₂)) ∘ (fun θ : ℝ ↦ -θ))
          ((-1 : ℝ) • ηdot (α₁, α₂)) (0 : ℝ))
  rw [funext fun θ ↦ hη_sym θ α₁ α₂] at hη_neg
  exact (hη_deriv (α₁, α₂ + π)).unique hη_neg

/-- Under the `\alpha_2 \mapsto \alpha_2 + \pi` anti-periodicity of `\dot{q}^{\mathrm{branch}}` and
`\dot{b}^{\mathrm{branch}} = 0`, the periodic mixing coefficient `C` in
`\dot{q}^{\mathrm{branch}} = C \dot{q}^{\mathrm{per}} + (\dot{\eta}^{\mathrm{qua}}, 0, 0)` vanishes
identically. -/
theorem mixing_coeff_eq_zero_of_alpha2_shift {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    {qdot_branch qdot_per : AnalyticTorusFn σ₁ × ℂ × ℂ} {η_qua : AnalyticTorusFn σ₁} {C : ℂ}
    (hbranch : qdot_branch = C • qdot_per + (η_qua, 0, 0))
    (hper_mem : qdot_per.1 ∈ evenPeriodicSubspace σ₁)
    (hper_tau : qdot_per.2.1 = 0)
    (hper_ne : qdot_per ≠ 0)
    (hqua_mem : η_qua ∈ evenQuasiSliceSubspace σ₁ 1)
    (hbdot : qdot_branch.2.2 = 0)
    (hshift : ∀ α₁ α₂ : ℝ, qdot_branch.1.evalR (α₁, α₂ + π) = -qdot_branch.1.evalR (α₁, α₂)) :
    C = 0 ∧ qdot_branch = (η_qua, 0, 0) := by
  have hper_mem' := mem_evenPeriodicSubspace_iff.mp hper_mem
  have hbr1 : qdot_branch.1 = C • qdot_per.1 + η_qua := congrArg Prod.fst hbranch
  have hC_eta : C • qdot_per.1 = 0 := by
    refine AnalyticTorusFn.evalR_injective hσ₁ (funext fun ⟨α₁, α₂⟩ ↦ ?_)
    have h1 := hshift α₁ α₂
    rw [hbr1, AnalyticTorusFn.evalR_add hσ₁, AnalyticTorusFn.evalR_add hσ₁,
      AnalyticTorusFn.evalR_smul, AnalyticTorusFn.evalR_smul,
      evalR_eq_of_mem_periodicSubspace hper_mem'.1 α₁ (α₂ + π),
      ← evalR_eq_of_mem_periodicSubspace hper_mem'.1 α₁ α₂,
      evalR_add_pi_snd_of_mem_evenQuasiSlice_one hqua_mem α₁ α₂] at h1
    have h2 : (2 : ℂ) * (C * qdot_per.1.evalR (α₁, α₂)) = 0 := by linear_combination h1
    rw [AnalyticTorusFn.evalR_smul, AnalyticTorusFn.evalR_zero]
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hC_b : C * qdot_per.2.2 = 0 := by
    have h := congrArg (fun p : AnalyticTorusFn σ₁ × ℂ × ℂ ↦ p.2.2) hbranch
    simpa [hbdot] using h.symm
  have hC_q : C • qdot_per = 0 :=
    Prod.ext hC_eta (Prod.ext (by simp [hper_tau]) hC_b)
  have hC0 : C = 0 := (smul_eq_zero.mp hC_q).resolve_right hper_ne
  exact ⟨hC0, by rw [hbranch, hC0, zero_smul, zero_add]⟩

end Papers.arxiv_2208_05954
