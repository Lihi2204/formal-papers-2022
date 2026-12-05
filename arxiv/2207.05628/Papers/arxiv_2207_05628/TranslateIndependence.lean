module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Non-Uniqueness
   Theory in Sampled STFT Phase Retrieval", arXiv:2207.05628, https://arxiv.org/abs/2207.05628,
   DOI: https://doi.org/10.1137/22m1510224. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.RealZeroSet
public import Papers.arxiv_2207_05628.PeriodizationBessel

/-!
# Entire Zero Sets and Euclidean Translate Independence

This module formalizes positive-measure uniqueness of entire functions on `ℂ^d` restricted to
`ℝ^d`, finite linear independence of arbitrary Euclidean translates `{T_x φ : x ∈ ℝ^d}` for any
nonzero `φ ∈ L²(ℝ^d)`, and `ℓ²(Λ)`-independence of lattice translates `{T_λ φ : λ ∈ Λ}` under
two-sided essential bounds on the dual-lattice periodization `𝔭_{Λ^*}[φ]` under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2207.05628».eq_zero_of_differentiable_of_pos_volume_vanish`: an entire function on
  `ℂ^d` vanishing on a subset of `ℝ^d` of positive Lebesgue measure vanishes identically.
* `Papers.«arxiv-2207.05628».linearIndependent_euclidTranslateLp`: finite `ℂ`-linear independence of
  `{T_x φ : x ∈ ℝ^d}` for every nonzero `φ ∈ L²(ℝ^d)`.
* `Papers.«arxiv-2207.05628».eq_zero_of_hasSum_euclidTranslateLp_eq_zero`,
  `Papers.«arxiv-2207.05628».eq_zero_of_tsum_euclidTranslateLp_eq_zero`: `ℓ²(Λ)`-independence of
  `{T_λ φ : λ ∈ Λ}` (`HasSum` and `tsum` forms) under two-sided essential periodization bounds.

## Source correspondence

Corresponds to `arXiv:2207.05628` (`main.tex`):
* Section 3.2 (`\label{lma:elementary_uniqueness}`, `\label{thm:independence}`) and Appendix B
  (`\label{appendix:B}`): positive-measure uniqueness of entire functions and finite/`ℓ²(Λ)`
  independence of Euclidean translates.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_05628

open MeasureTheory Filter Topology Set Module Matrix
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ComplexConjugate

section TranslateIndependence

variable {d : ℕ}

/-- An entire function `F : (Fin d → ℂ) → ℂ` vanishing on a subset `𝒴 ⊆ ℝ^d` of positive Lebesgue
measure vanishes identically. -/
theorem eq_zero_of_differentiable_of_pos_volume_vanish
    {𝒴 : Set (EuclideanSpace ℝ (Fin d))} (h𝒴 : 0 < volume 𝒴)
    {F : (Fin d → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (hzero : ∀ x ∈ 𝒴, F (Complex.ofRealEuclid x) = 0) : F = 0 :=
  Complex.eq_zero_of_differentiable_of_volume_ne_zero_euclid hF h𝒴.ne' hzero

/-- For any nonzero `φ ∈ L²(ℝ^d)`, the family of all Euclidean translates `{T_x φ : x ∈ ℝ^d}` is
finitely linearly independent over `ℂ`. -/
theorem linearIndependent_euclidTranslateLp
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hφ : φ ≠ 0) :
    LinearIndependent ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ Gabor.euclidTranslateLp x φ) := by
  rw [linearIndependent_iff]
  intro l hl
  ext x₀
  let s := l.support
  let c : EuclideanSpace ℝ (Fin d) → ℂ := l
  have hsum : (∑ x ∈ s, c x • Gabor.euclidTranslateLp x φ) = 0 := by
    simpa [s, c, Finsupp.linearCombination_apply, Finsupp.sum] using hl
  let ψ := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    apply hφ
    have hnorm : ‖ψ‖ = 0 := by simp [h0]
    rw [LinearIsometryEquiv.norm_map] at hnorm
    exact norm_eq_zero.mp hnorm
  let 𝒴 : Set (EuclideanSpace ℝ (Fin d)) :=
    {t | (ψ : EuclideanSpace ℝ (Fin d) → ℂ) t ≠ 0}
  have h𝒴_ne : volume 𝒴 ≠ 0 := by
    intro h0
    apply hψ_ne
    refine Lp.ext ?_
    have hae0 : ∀ᵐ t ∂volume, (ψ : EuclideanSpace ℝ (Fin d) → ℂ) t = 0 := by
      rw [ae_iff]
      exact h0
    filter_upwards [hae0, Lp.coeFn_zero ℂ 2 volume] with t htψ ht0
    rw [htψ, ht0, Pi.zero_apply]
  have hft_sum : (⇑(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
      (∑ x ∈ s, c x • Gabor.euclidTranslateLp x φ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ (∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * (⟪x, t⟫_ℝ : ℂ))) *
        (ψ : EuclideanSpace ℝ (Fin d) → ℂ) t := by
    let emb : ↥s ↪ ↥(Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
      ⟨fun x ↦ ⟨x.val, Set.mem_univ _⟩, by
        intro a b h
        exact Subtype.ext (Subtype.mk.inj h)⟩
    let s' : Finset ↥(Set.univ : Set (EuclideanSpace ℝ (Fin d))) := s.attach.map emb
    have h1 := coeFn_fourierTransform_sum_euclidTranslateLp φ s' (fun x ↦ c x.val)
    have hsum_eq : (∑ x ∈ s', c x.val • Gabor.euclidTranslateLp x.val φ) =
        ∑ x ∈ s, c x • Gabor.euclidTranslateLp x φ := by
      change (∑ x ∈ s.attach.map emb, c x.val • Gabor.euclidTranslateLp x.val φ) = _
      rw [Finset.sum_map]
      exact Finset.sum_attach s (fun y ↦ c y • Gabor.euclidTranslateLp y φ)
    rw [hsum_eq] at h1
    refine h1.mono fun t ht ↦ ?_
    refine ht.trans ?_
    change (∑ x ∈ s.attach.map emb,
        c x.val * Complex.exp (-2 * Real.pi * Complex.I * (⟪x.val, t⟫_ℝ : ℂ))) *
      (ψ : EuclideanSpace ℝ (Fin d) → ℂ) t = _
    rw [Finset.sum_map]
    congr 1
    exact Finset.sum_attach s (fun y ↦
      c y * Complex.exp (-2 * Real.pi * Complex.I * (⟪y, t⟫_ℝ : ℂ)))
  have hae_zero : ∀ᵐ t ∂volume,
      (∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * (⟪x, t⟫_ℝ : ℂ))) *
        (ψ : EuclideanSpace ℝ (Fin d) → ℂ) t = 0 := by
    have h0 : (⇑(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
        (∑ x ∈ s, c x • Gabor.euclidTranslateLp x φ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 0 := by
      rw [hsum, map_zero]
      exact Lp.coeFn_zero ℂ 2 volume
    filter_upwards [hft_sum, h0] with t ht1 ht2
    rw [← ht1, ht2, Pi.zero_apply]
  have hae_on_𝒴 : ∀ᵐ t ∂volume, t ∈ 𝒴 →
      ∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * (⟪x, t⟫_ℝ : ℂ)) = 0 := by
    filter_upwards [hae_zero] with t ht ht𝒴
    exact (mul_eq_zero.mp ht).resolve_right ht𝒴
  have hc_zero := Complex.eq_zero_of_ae_sum_exp_inner_eq_zero h𝒴_ne hae_on_𝒴
  by_cases hx₀ : x₀ ∈ s
  · exact hc_zero x₀ hx₀
  · exact Finsupp.notMem_support_iff.mp hx₀

/-- If `0 < A_low ≤ periodization (reciprocalLattice Λ) φ t ≤ B_high` for almost every `t ∈ ℝ^d`,
then `{T_λ φ : λ ∈ Λ}` is `ℓ²(Λ)`-independent: any `c ∈ ℓ²(Λ)` satisfying
`HasSum (fun x : ↥Λ ↦ c x • T_x φ) 0` satisfies `c = 0`. -/
theorem eq_zero_of_hasSum_euclidTranslateLp_eq_zero
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ)
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {A_low B_high : ℝ} (hA_pos : 0 < A_low)
    (hbounds : ∀ᵐ t ∂volume,
      A_low ≤ periodization (reciprocalLattice Λ) φ t ∧
        periodization (reciprocalLattice Λ) φ t ≤ B_high)
    {c : lp (fun _ : ↥Λ ↦ ℂ) 2}
    (hsum : HasSum (fun x : ↥Λ ↦ c x • Gabor.euclidTranslateLp x.1 φ) 0) :
    c = 0 := by
  classical
  obtain ⟨M, rfl⟩ := hΛ
  let P := fundamentalDomain (dualMatrix M)
  have hA_ae : ∀ᵐ t ∂(volume.restrict P),
      A_low ≤ periodization (reciprocalLattice (matrixLattice M)) φ t :=
    ae_restrict_of_ae (hbounds.mono fun _ ht ↦ ht.1)
  have hB_ae : ∀ᵐ t ∂(volume.restrict P),
      periodization (reciprocalLattice (matrixLattice M)) φ t ≤ B_high :=
    ae_restrict_of_ae (hbounds.mono fun _ ht ↦ ht.2)
  let b := MeasureTheory.unitCubeIcoExpHilbertBasis d
  let eM := matrixLatticeEquiv M
  let cZ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
    ⟨fun z ↦ c (eM (-z)), memℓp_gen (by
      have hs := (lp.memℓp c).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      let σ : (Fin d → ℤ) ≃ ↥(matrixLattice M) := (Equiv.neg (Fin d → ℤ)).trans eM
      have heq : (fun z : Fin d → ℤ ↦ ‖c (eM (-z))‖ ^ (2 : ℝ≥0∞).toReal) =
          (fun x : ↥(matrixLattice M) ↦ ‖c x‖ ^ (2 : ℝ≥0∞).toReal) ∘ σ := by
        ext z; simp [σ]
      rw [heq]
      exact σ.summable_iff.mpr hs)⟩
  let GQ : Lp ℂ 2 (volume.restrict (MeasureTheory.unitCubeIco d)) := b.repr.symm cZ
  let eD := euclidGeneralLinearEquiv (dualMatrix M)
  let G : EuclideanSpace ℝ (Fin d) → ℂ := fun t ↦
    (GQ : EuclideanSpace ℝ (Fin d) → ℂ) (eD.symm t)
  have hG_mem : MemLp G 2 (volume.restrict P) := by
    let eMeas := eD.toHomeomorph.toMeasurableEquiv
    have hmap : Measure.map eMeas.symm (volume.restrict P) =
        ENNReal.ofReal |(dualMatrix M).1.det| • volume.restrict (MeasureTheory.unitCubeIco d) :=
      map_dualMatrix_symm_restrict_fundamentalDomain M
    have hGQ_smul : MemLp (GQ : EuclideanSpace ℝ (Fin d) → ℂ) 2
        (ENNReal.ofReal |(dualMatrix M).1.det| • volume.restrict (MeasureTheory.unitCubeIco d)) :=
      (Lp.memLp GQ).smul_measure ENNReal.ofReal_ne_top
    rw [← hmap] at hGQ_smul
    exact (eMeas.symm.measurableEmbedding.memLp_map_measure_iff).mp hGQ_smul
  have hG_coeff : ∀ x : ↥(matrixLattice M), dualDomainFourierCoeff M G x = c x := by
    intro x
    obtain ⟨z, rfl⟩ := eM.surjective x
    rw [dualDomainFourierCoeff_matrixLatticeEquiv M hG_mem z]
    have hGQ_eq : (memLp_comp_dualMatrix_unitCubeIco M hG_mem).toLp _ = GQ := by
      refine Lp.ext ?_
      filter_upwards [(memLp_comp_dualMatrix_unitCubeIco M hG_mem).coeFn_toLp] with u hu
      rw [hu]
      dsimp only [G, eD]
      change (GQ : EuclideanSpace ℝ (Fin d) → ℂ)
        ((euclidGeneralLinearEquiv (dualMatrix M)).symm
          (euclidGeneralLinearEquiv (dualMatrix M) u)) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [hGQ_eq]
    dsimp only [GQ, b]
    rw [LinearIsometryEquiv.apply_symm_apply]
    change c (eM (- -z)) = c (eM z)
    rw [neg_neg]
  let G_sum : Finset ↥(matrixLattice M) → EuclideanSpace ℝ (Fin d) → ℂ := fun s t ↦
    ∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ))
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hc_has : HasSum (fun x : ↥(matrixLattice M) ↦ ‖c x‖ ^ 2) (‖c‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using lp.hasSum_norm (p := 2) (by rw [h2]; positivity) c
  have hdiff_tendsto : Tendsto
      (fun s : Finset ↥(matrixLattice M) ↦ ∫ t in P, ‖G t - G_sum s t‖ ^ 2)
      atTop (𝓝 0) := by
    have hdiff_eq : ∀ s : Finset ↥(matrixLattice M),
        (∫ t in P, ‖G t - G_sum s t‖ ^ 2) =
          |(dualMatrix M).1.det| * (‖c‖ ^ 2 - ∑ x ∈ s, ‖c x‖ ^ 2) := by
      intro s
      have hp := tsum_norm_dualDomainFourierCoeff_sq M
        (hG_mem.sub (memLp_expSum_fundamentalDomain M s c))
      have hsub_coeff : ∀ x : ↥(matrixLattice M),
          dualDomainFourierCoeff M (G - G_sum s) x = if x ∈ s then 0 else c x := by
        intro x
        have : IsFiniteMeasure (volume.restrict P) :=
          ⟨by
            rw [Measure.restrict_apply_univ]
            exact volume_fundamentalDomain_lt_top (dualMatrix M)⟩
        have hcont_exp : Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦
            Complex.exp (2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ))) := by fun_prop
        have hexp_mem : MemLp (fun t ↦
            Complex.exp (2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ))) 2
            (volume.restrict P) := by
          refine memLp_top_of_bound hcont_exp.aestronglyMeasurable 1
            (ae_of_all _ fun t ↦ ?_) |>.mono_exponent le_top
          rw [show 2 * (Real.pi : ℂ) * Complex.I * (⟪x.1, t⟫_ℝ : ℂ) =
            ((2 * Real.pi * ⟪x.1, t⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have hlin : (∫ t in P, (G - G_sum s) t *
            Complex.exp (2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ))) =
            (∫ t in P, G t * Complex.exp (2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ))) -
            (∫ t in P, G_sum s t * Complex.exp (2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ))) := by
          simp_rw [Pi.sub_apply, sub_mul]
          exact integral_sub (hG_mem.integrable_mul hexp_mem)
            ((memLp_expSum_fundamentalDomain M s c).integrable_mul hexp_mem)
        have hsub_c : dualDomainFourierCoeff M (G - G_sum s) x =
            dualDomainFourierCoeff M G x - dualDomainFourierCoeff M (G_sum s) x := by
          rw [dualDomainFourierCoeff_apply, dualDomainFourierCoeff_apply,
            dualDomainFourierCoeff_apply, hlin, smul_sub]
        rw [hsub_c, hG_coeff x, dualDomainFourierCoeff_expSum M s c x]
        split_ifs <;> simp
      have htsum_sub : (∑' x : ↥(matrixLattice M), ‖dualDomainFourierCoeff M (G - G_sum s) x‖ ^ 2) =
          ‖c‖ ^ 2 - ∑ x ∈ s, ‖c x‖ ^ 2 := by
        have h1 : ∑ x ∈ s, ‖c x‖ ^ 2 +
            (∑' x : ↥(matrixLattice M), ‖dualDomainFourierCoeff M (G - G_sum s) x‖ ^ 2) =
            ∑' x : ↥(matrixLattice M), ‖c x‖ ^ 2 := by
          rw [← hc_has.summable.sum_add_tsum_compl (s := s)]
          congr 1
          have hcompl : (∑' x : ↥((s : Set ↥(matrixLattice M))ᶜ),
              ‖dualDomainFourierCoeff M (G - G_sum s) x.1‖ ^ 2) =
              ∑' x : ↥(matrixLattice M), ‖dualDomainFourierCoeff M (G - G_sum s) x‖ ^ 2 := by
            rw [tsum_subtype (s : Set ↥(matrixLattice M))ᶜ
              (fun x ↦ ‖dualDomainFourierCoeff M (G - G_sum s) x‖ ^ 2)]
            refine tsum_congr fun x ↦ ?_
            dsimp only [Set.indicator]
            split_ifs with hx
            · rfl
            · rw [Set.mem_compl_iff, Finset.mem_coe, not_not] at hx
              rw [hsub_coeff x, ite_eq_left_iff.mpr (fun h ↦ absurd hx h), norm_zero, sq, mul_zero]
          rw [← hcompl]
          refine tsum_congr fun x ↦ ?_
          have hx_not : x.1 ∉ s := x.2
          rw [hsub_coeff x.1, ite_eq_right_iff.mpr (fun h ↦ absurd h hx_not)]
        linarith [hc_has.tsum_eq]
      rw [htsum_sub] at hp
      have hdet : |(dualMatrix M).1.det| ≠ 0 := abs_ne_zero.mpr (dualMatrix M).det_ne_zero
      calc (∫ t in P, ‖G t - G_sum s t‖ ^ 2)
          = |(dualMatrix M).1.det| * (|(dualMatrix M).1.det|⁻¹ *
              ∫ t in P, ‖(G - G_sum s) t‖ ^ 2) := by
            rw [← mul_assoc, mul_inv_cancel₀ hdet, one_mul]
            rfl
        _ = |(dualMatrix M).1.det| * (‖c‖ ^ 2 - ∑ x ∈ s, ‖c x‖ ^ 2) := by
            rw [← hp]
    simp_rw [hdiff_eq]
    have hsub_tendsto : Tendsto (fun s : Finset ↥(matrixLattice M) ↦ ‖c‖ ^ 2 - ∑ x ∈ s, ‖c x‖ ^ 2)
        atTop (𝓝 0) := by
      rw [← sub_self (‖c‖ ^ 2)]
      exact tendsto_const_nhds.sub hc_has
    simpa using tendsto_const_nhds.mul hsub_tendsto
  let ψ := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ
  have hG_mul_ae : ∀ y : ↥(matrixLattice (dualMatrix M)),
      ∀ᵐ t ∂(volume.restrict P), G t * (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1) = 0 := by
    intro y
    have hψ_bound : ∀ᵐ t ∂(volume.restrict P),
        ‖(ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)‖ ^ 2 ≤ B_high := by
      filter_upwards [hB_ae, ae_restrict_periodization_eq_tsum
        (isEuclidLattice_reciprocalLattice (isEuclidLattice_matrixLattice M)) φ P]
        with t htB ⟨_, hsum_t, htsum_t⟩
      let y' : ↥(reciprocalLattice (matrixLattice M)) :=
        ⟨y.1, (reciprocalLattice_matrixLattice M).symm ▸ y.2⟩
      have hle := hsum_t.le_tsum y' (fun _ _ ↦ sq_nonneg _)
      rw [← htsum_t] at hle
      exact hle.trans htB
    have hft_tendsto : Tendsto
        (fun s : Finset ↥(matrixLattice M) ↦
          ‖Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
            (∑ x ∈ s, c x • Gabor.euclidTranslateLp x.1 φ)‖ ^ 2)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun s : Finset ↥(matrixLattice M) ↦
          ‖∑ x ∈ s, c x • Gabor.euclidTranslateLp x.1 φ‖ ^ 2) atTop (𝓝 0) := by
        have hcomp := (((continuous_pow 2).comp continuous_norm).tendsto 0).comp hsum
        simpa [Function.comp_def] using hcomp
      refine h0.congr fun s ↦ ?_
      rw [LinearIsometryEquiv.norm_map]
    have hGs_mul_tendsto : Tendsto
        (fun s : Finset ↥(matrixLattice M) ↦
          ∫ t in P, ‖G_sum s t * (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)‖ ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun s ↦ ?_) hft_tendsto
      let S_s := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
        (∑ x ∈ s, c x • Gabor.euclidTranslateLp x.1 φ)
      have hint_P : (∫ t in P, ‖G_sum s t * (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)‖ ^ 2) =
          ∫ t in P, ‖(S_s : EuclideanSpace ℝ (Fin d) → ℂ) (y.1 + t)‖ ^ 2 := by
        have hae_shift : (fun t ↦ (S_s : EuclideanSpace ℝ (Fin d) → ℂ) (y.1 + t)) =ᵐ[
            volume.restrict P]
            fun t ↦ G_sum s t * (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1) := by
          have h1 := (measurePreserving_add_left volume y.1).quasiMeasurePreserving.ae_eq_comp
            (coeFn_fourierTransform_sum_euclidTranslateLp φ s (fun x ↦ c x))
          refine (ae_restrict_of_ae h1).mono fun t ht ↦ ht.trans ?_
          rw [Function.comp_apply]
          have hcomm : y.1 + t = t + y.1 := add_comm y.1 t
          rw [hcomm]
          have hexp_per := expSum_add_mem_dualMatrix M s (fun x ↦ c x) t y
          exact congrArg (· * (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)) hexp_per
        refine integral_congr_ae (hae_shift.mono fun t ht ↦ ?_)
        exact congrArg (fun z ↦ ‖z‖ ^ 2) ht.symm
      have hshift_le : (∫ t in P, ‖(S_s : EuclideanSpace ℝ (Fin d) → ℂ) (y.1 + t)‖ ^ 2) ≤
          ∫ u, ‖(S_s : EuclideanSpace ℝ (Fin d) → ℂ) u‖ ^ 2 := by
        have hint_S : Integrable (fun u ↦ ‖(S_s : EuclideanSpace ℝ (Fin d) → ℂ) u‖ ^ 2) volume :=
          (Lp.memLp S_s).norm.integrable_sq
        calc (∫ t in P, ‖(S_s : EuclideanSpace ℝ (Fin d) → ℂ) (y.1 + t)‖ ^ 2)
            ≤ ∫ t, ‖(S_s : EuclideanSpace ℝ (Fin d) → ℂ) (y.1 + t)‖ ^ 2 :=
              setIntegral_le_integral (hint_S.comp_add_left y.1)
                (ae_of_all _ fun _ ↦ sq_nonneg _)
          _ = ∫ u, ‖(S_s : EuclideanSpace ℝ (Fin d) → ℂ) u‖ ^ 2 :=
              integral_add_left_eq_self (fun u ↦ ‖(S_s : EuclideanSpace ℝ (Fin d) → ℂ) u‖ ^ 2) y.1
      have hfull_eq : (∫ u, ‖(S_s : EuclideanSpace ℝ (Fin d) → ℂ) u‖ ^ 2) = ‖S_s‖ ^ 2 := by
        have hre_comm : RCLike.re (∫ u, ⟪S_s u, S_s u⟫_ℂ) =
            ∫ u, RCLike.re ⟪S_s u, S_s u⟫_ℂ :=
          ((RCLike.reCLM (K := ℂ)).integral_comp_comm (L2.integrable_inner S_s S_s)).symm
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ) S_s, L2.inner_def, hre_comm]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      linarith
    have hψ_aem : AEStronglyMeasurable (fun t ↦ (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1))
        (volume.restrict P) :=
      ((Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving
        (measurePreserving_add_right volume y.1).quasiMeasurePreserving).restrict
    have hconst_le : ∀ s : Finset ↥(matrixLattice M),
        (∫ t in P, ‖G t * (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)‖ ^ 2) ≤
          2 * B_high * (∫ t in P, ‖G t - G_sum s t‖ ^ 2) +
          2 * (∫ t in P, ‖G_sum s t * (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)‖ ^ 2) := by
      intro s
      have hGs_s := memLp_expSum_fundamentalDomain M s c
      have hi1 : Integrable (fun t ↦ ‖(G t - G_sum s t) *
          (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)‖ ^ 2) (volume.restrict P) := by
        refine ((hG_mem.sub hGs_s).norm.integrable_sq.const_mul B_high).mono'
          (((hG_mem.sub hGs_s).aestronglyMeasurable.mul hψ_aem).norm.pow 2) ?_
        filter_upwards [hψ_bound] with t ht
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, mul_comm B_high]
        exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
      have hi2 : Integrable (fun t ↦ ‖G_sum s t *
          (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)‖ ^ 2) (volume.restrict P) := by
        refine (hGs_s.norm.integrable_sq.const_mul B_high).mono'
          ((hGs_s.aestronglyMeasurable.mul hψ_aem).norm.pow 2) ?_
        filter_upwards [hψ_bound] with t ht
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, mul_comm B_high]
        exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
      have hpt : (∫ t in P, ‖G t * (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)‖ ^ 2) ≤
          ∫ t in P, (2 * ‖(G t - G_sum s t) * (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)‖ ^ 2 +
            2 * ‖G_sum s t * (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)‖ ^ 2) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
          ((hi1.const_mul 2).add (hi2.const_mul 2)) (ae_of_all _ fun t ↦ ?_)
        dsimp only
        let a := (G t - G_sum s t) * (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)
        let b' := G_sum s t * (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)
        have hsplit : G t * (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1) = a + b' := by
          dsimp only [a, b']; ring
        rw [hsplit]
        have htri : ‖a + b'‖ ≤ ‖a‖ + ‖b'‖ := norm_add_le a b'
        have hsq : (‖a‖ + ‖b'‖) ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b'‖ ^ 2 := by
          nlinarith [sq_nonneg (‖a‖ - ‖b'‖)]
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
      have hfirst : (∫ t in P, ‖(G t - G_sum s t) *
          (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)‖ ^ 2) ≤
          B_high * ∫ t in P, ‖G t - G_sum s t‖ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_mono_ae hi1 ((hG_mem.sub hGs_s).norm.integrable_sq.const_mul B_high) ?_
        filter_upwards [hψ_bound] with t ht
        rw [norm_mul, mul_pow, mul_comm B_high]
        exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
      rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul,
        integral_const_mul] at hpt
      linarith
    have hlim_rhs : Tendsto
        (fun s : Finset ↥(matrixLattice M) ↦
          2 * B_high * (∫ t in P, ‖G t - G_sum s t‖ ^ 2) +
          2 * (∫ t in P, ‖G_sum s t * (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)‖ ^ 2))
        atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds.mul hdiff_tendsto).add (tendsto_const_nhds.mul hGs_mul_tendsto)
    have hint_zero : (∫ t in P, ‖G t * (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)‖ ^ 2) = 0 :=
      le_antisymm (ge_of_tendsto' hlim_rhs hconst_le) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hint_g : Integrable (fun t ↦ ‖G t * (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)‖ ^ 2)
        (volume.restrict P) := by
      refine (hG_mem.norm.integrable_sq.const_mul B_high).mono'
        ((hG_mem.aestronglyMeasurable.mul hψ_aem).norm.pow 2) ?_
      filter_upwards [hψ_bound] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, mul_comm B_high]
      exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sq_nonneg _) hint_g).mp hint_zero
    exact hae.mono fun t ht ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp ht)
  have : Countable ↥(matrixLattice (dualMatrix M)) :=
    (matrixLatticeEquiv (dualMatrix M)).symm.injective.countable
  have hG_ae_zero : G =ᵐ[volume.restrict P] 0 := by
    filter_upwards [ae_all_iff.mpr hG_mul_ae, hA_ae,
      ae_restrict_periodization_eq_tsum
        (isEuclidLattice_reciprocalLattice (isEuclidLattice_matrixLattice M)) φ P]
      with t ht_all htA ⟨_, _, htsum_t⟩
    have hprod : ‖G t‖ ^ 2 * periodization (reciprocalLattice (matrixLattice M)) φ t = 0 := by
      rw [htsum_t, ← tsum_mul_left]
      have hfn : (fun y' : ↥(reciprocalLattice (matrixLattice M)) ↦
          ‖G t‖ ^ 2 *
            ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ :
              EuclideanSpace ℝ (Fin d) → ℂ) (t + y'.1)‖ ^ 2) = fun _ ↦ 0 := by
        ext y'
        have hy_mem : y'.1 ∈ matrixLattice (dualMatrix M) := by
          have hy_set : y'.1 ∈ (matrixLattice (dualMatrix M) : Set (EuclideanSpace ℝ (Fin d))) := by
            rw [← reciprocalLattice_matrixLattice M]
            exact y'.2
          exact hy_set
        have h0 := ht_all ⟨y'.1, hy_mem⟩
        dsimp only [ψ] at h0
        rw [← mul_pow, ← norm_mul, h0, norm_zero, sq, mul_zero]
      rw [hfn, tsum_zero]
    have hper_ne : periodization (reciprocalLattice (matrixLattice M)) φ t ≠ 0 :=
      (lt_of_lt_of_le hA_pos htA).ne'
    have hG_sq : ‖G t‖ ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_right hper_ne
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hG_sq)
  have hcoeff_zero := (ae_eq_zero_iff_forall_dualDomainFourierCoeff_eq_zero M hG_mem).mp hG_ae_zero
  ext x
  rw [← hG_coeff x, hcoeff_zero x, lp.coeFn_zero, Pi.zero_apply]

/-- If `0 < A_low ≤ periodization (reciprocalLattice Λ) φ t ≤ B_high` for almost every `t ∈ ℝ^d`,
then any `c ∈ ℓ²(Λ)` satisfying `∑' x : ↥Λ, c x • T_x φ = 0` satisfies `c = 0`. -/
theorem eq_zero_of_tsum_euclidTranslateLp_eq_zero
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ)
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {A_low B_high : ℝ} (hA_pos : 0 < A_low)
    (hbounds : ∀ᵐ t ∂volume,
      A_low ≤ periodization (reciprocalLattice Λ) φ t ∧
        periodization (reciprocalLattice Λ) φ t ≤ B_high)
    {c : lp (fun _ : ↥Λ ↦ ℂ) 2}
    (htsum : (∑' x : ↥Λ, c x • Gabor.euclidTranslateLp x.1 φ) = 0) :
    c = 0 := by
  have hmem : MemLp (periodization (reciprocalLattice Λ) φ) ∞ volume :=
    (memLp_top_periodization_iff (isEuclidLattice_reciprocalLattice hΛ) φ volume).mpr
      ⟨B_high, le_trans hA_pos.le (by
        obtain ⟨t, ht⟩ := hbounds.exists
        exact ht.1.trans ht.2), hbounds.mono fun _ ht ↦ ht.2⟩
  obtain ⟨_, _, _, hsumm⟩ := exists_pos_isBesselFamily_euclidTranslateLp hΛ hmem
  exact eq_zero_of_hasSum_euclidTranslateLp_eq_zero hΛ hA_pos hbounds
    (htsum ▸ (hsumm c).hasSum)

end TranslateIndependence

end Papers.arxiv_2207_05628
