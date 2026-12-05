module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammadali Mohammadi, Hien Quoc Ngo, and
Michail Matthaiou, "When Cell-Free Massive MIMO Meets OTFS Modulation: The Downlink Case",
arXiv:2203.07588 (v1), https://arxiv.org/abs/2203.07588. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07588.InterferenceMoments

/-!
# Effective Noise Uncorrelatedness and Variance Additivity

This module defines the combined downlink effective noise $\tilde{w}_{d,qr}$ and proves its
uncorrelatedness with the desired signal as well as the pairwise $L^2$-orthogonality and variance
additivity of its four components for the downlink cell-free massive MIMO OTFS spectral efficiency
analysis in Section III (Performance Analysis, after eq. (22)) of arXiv:2203.07588v1, under
standard Lean axioms.

## Main declarations

* `effectiveNoiseTerm`, `effectiveNoiseTerm_def`,
  `downlinkReceivedVec_apply_eq_desired_add_effectiveNoise`: combined effective noise
  $\tilde{w}_{d,qr} = \sqrt{\rho_d}\,\mathbb{BU}_q s_{qr} + \mathbb{I}_{q,1} + \mathbb{I}_{q,2} +
  w_{d,qr}$.
* `integral_desiredSignalTerm_mul_conj_effectiveNoiseTerm_eq_zero`: exact uncorrelatedness of the
  desired signal and effective noise (Section III, after eq. (22)).
* `integral_norm_sq_effectiveNoiseTerm_eq_sum`: exact variance additivity of the four pairwise
  uncorrelated effective-noise components.

## Source correspondence

* `ICC-2022_CameraReady.tex` (arXiv:2203.07588v1):
  - Section III (Performance Analysis, after eq. (22)):
    `effectiveNoiseTerm`, `effectiveNoiseTerm_def`,
    `downlinkReceivedVec_apply_eq_desired_add_effectiveNoise`,
    `integral_desiredSignalTerm_mul_conj_effectiveNoiseTerm_eq_zero`,
    `integral_norm_sq_effectiveNoiseTerm_eq_sum`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2203_07588

/-! ### 1. Effective Noise Decomposition -/

/-- Combined effective noise term
$\tilde{w}_{d,qr} = \sqrt{\rho_d}\,\mathbb{BU}_q s_{qr} + \mathbb{I}_{q,1} + \mathbb{I}_{q,2} +
w_{d,qr}$ at user $q$ and delay-Doppler index $r$. -/
noncomputable def effectiveNoiseTerm {N M M_a K_u : ℕ} (ρ_d : ℝ) (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (ds_q : ℂ) (s : Fin K_u → (Fin (N * M) → ℂ)) (w : Fin (N * M) → ℂ)
    (q : Fin K_u) (r : Fin (N * M)) : ℂ :=
  beamformingUncertaintyTerm ρ_d η H H_hat ds_q s q r +
    isiTerm ρ_d η H H_hat s q r +
    iuiTerm ρ_d η H H_hat s q r +
    w r

/-- Definitional formula for `effectiveNoiseTerm`. -/
theorem effectiveNoiseTerm_def {N M M_a K_u : ℕ} (ρ_d : ℝ) (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (ds_q : ℂ) (s : Fin K_u → (Fin (N * M) → ℂ)) (w : Fin (N * M) → ℂ)
    (q : Fin K_u) (r : Fin (N * M)) :
    effectiveNoiseTerm ρ_d η H H_hat ds_q s w q r =
      beamformingUncertaintyTerm ρ_d η H H_hat ds_q s q r +
        isiTerm ρ_d η H H_hat s q r +
        iuiTerm ρ_d η H H_hat s q r +
        w r := by rfl

/-- The downlink received sample $z_{d,qr}$ decomposes as the desired signal term plus the combined
effective noise term. -/
theorem downlinkReceivedVec_apply_eq_desired_add_effectiveNoise {N M M_a K_u : ℕ} (ρ_d : ℝ)
    (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (ds_q : ℂ) (s : Fin K_u → (Fin (N * M) → ℂ)) (w : Fin (N * M) → ℂ)
    (q : Fin K_u) (r : Fin (N * M)) :
    downlinkReceivedVec ρ_d η H H_hat s w q r =
      desiredSignalTerm ρ_d ds_q s q r + effectiveNoiseTerm ρ_d η H H_hat ds_q s w q r := by
  rw [downlinkReceivedVec_apply_eq_five_terms ρ_d η H H_hat ds_q s w q r, effectiveNoiseTerm_def]
  ring

/-! ### 2. Private Measurability and $L^p$ Helpers for Effective Noise Components -/

private lemma norm_sq_ofReal_sqrt {x : ℝ} (hx : 0 ≤ x) : ‖(Real.sqrt x : ℂ)‖ ^ 2 = x := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x), Real.sq_sqrt hx]

private lemma aemeasurable_ofReal_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Ω → ℝ} (hs : HasLaw s (gaussianReal 0 1) P) :
    AEMeasurable (fun ω ↦ (s ω : ℂ)) P :=
  Complex.continuous_ofReal.measurable.comp_aemeasurable hs.aemeasurable

private noncomputable def symIdxIsi {N M M_a K_u : ℕ} (L : Fin M_a → Fin K_u → ℕ)
    (q : Fin K_u) (r : Fin (N * M)) : Finset (DlRvIndex N M M_a K_u L) :=
  (Finset.univ.erase r).image fun r' ↦ (Sum.inr (Sum.inl (q, r')) : DlRvIndex N M M_a K_u L)

private noncomputable def symIdxIui {N M M_a K_u : ℕ} (L : Fin M_a → Fin K_u → ℕ)
    (q : Fin K_u) : Finset (DlRvIndex N M M_a K_u L) :=
  ((Finset.univ.erase q) ×ˢ (Finset.univ : Finset (Fin (N * M)))).image
    fun qr ↦ (Sum.inr (Sum.inl qr) : DlRvIndex N M M_a K_u L)

private lemma memLp_buGain {N M M_a K_u : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : Fin M_a → Fin K_u → ℕ} {η : Fin M_a → Fin K_u → ℝ}
    {β γ : ∀ p q, Fin (L p q) → ℝ} {ℓ : ∀ p q, Fin (L p q) → ℕ} {ν : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ} {ds_q : ℂ} {q : Fin K_u} {r : Fin (N * M)}
    (hh_hat : ∀ p i, HasLaw (h_hat p q i) (complexNormalMeasure (γ p q i)) P)
    (hε : ∀ p i, HasLaw (ε p q i) (complexNormalMeasure (β p q i - γ p q i)) P) :
    MemLp (fun ω ↦ buGain η
      (fun p q' ↦ otfsChannelMatrix N M (L p q')
        (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
      (fun p q' ↦ otfsChannelMatrix N M (L p q')
        (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q')) ds_q q r) 4 P := by
  have := holderTriple_eight_eight_four
  simp_rw [buGain_def, effectiveBeamformingGain_def]
  exact (memLp_finset_sum_p _ _ fun p _ ↦
    (memLp_chanProdEntry 4 8 ENNReal.ofNat_ne_top (hh_hat p) (hε p) (hh_hat p) r r).const_mul
      _).sub (memLp_const ds_q)

private lemma memLp_isiNormalized {N M M_a K_u : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : Fin M_a → Fin K_u → ℕ} {η : Fin M_a → Fin K_u → ℝ}
    {β γ : ∀ p q, Fin (L p q) → ℝ} {ℓ : ∀ p q, Fin (L p q) → ℕ} {ν : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ} {s_real : Fin K_u → Fin (N * M) → Ω → ℝ}
    {q : Fin K_u} {r : Fin (N * M)}
    (hh_hat : ∀ p i, HasLaw (h_hat p q i) (complexNormalMeasure (γ p q i)) P)
    (hε : ∀ p i, HasLaw (ε p q i) (complexNormalMeasure (β p q i - γ p q i)) P)
    (hs : ∀ r', HasLaw (s_real q r') (gaussianReal 0 1) P) :
    MemLp (fun ω ↦ isiNormalized η
      (fun p q' ↦ otfsChannelMatrix N M (L p q')
        (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
      (fun p q' ↦ otfsChannelMatrix N M (L p q')
        (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
      (fun q' r' ↦ (s_real q' r' ω : ℂ)) q r) 2 P := by
  have := holderTriple_eight_eight_four
  simp_rw [isiNormalized_def]
  exact memLp_finset_sum_p _ _ fun p _ ↦ memLp_finset_sum_p _ _ fun r' _ ↦
    memLp_mul_four
      ((memLp_chanProdEntry 4 8 ENNReal.ofNat_ne_top (hh_hat p) (hε p) (hh_hat p) r r').const_mul _)
      (memLp_ofReal_of_hasLaw_stdGaussianReal (hs r') 4 ENNReal.ofNat_ne_top)

private lemma memLp_iuiNormalized {N M M_a K_u : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : Fin M_a → Fin K_u → ℕ} {η : Fin M_a → Fin K_u → ℝ}
    {β γ : ∀ p q, Fin (L p q) → ℝ} {ℓ : ∀ p q, Fin (L p q) → ℕ} {ν : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ} {s_real : Fin K_u → Fin (N * M) → Ω → ℝ}
    {q : Fin K_u} {r : Fin (N * M)}
    (hh_hat : ∀ p q' i, HasLaw (h_hat p q' i) (complexNormalMeasure (γ p q' i)) P)
    (hε : ∀ p q' i, HasLaw (ε p q' i) (complexNormalMeasure (β p q' i - γ p q' i)) P)
    (hs : ∀ q' r', HasLaw (s_real q' r') (gaussianReal 0 1) P) :
    MemLp (fun ω ↦ iuiNormalized η
      (fun p q' ↦ otfsChannelMatrix N M (L p q')
        (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
      (fun p q' ↦ otfsChannelMatrix N M (L p q')
        (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
      (fun q' r' ↦ (s_real q' r' ω : ℂ)) q r) 2 P := by
  have := holderTriple_eight_eight_four
  simp_rw [iuiNormalized_def]
  exact memLp_finset_sum_p _ _ fun p _ ↦ memLp_finset_sum_p _ _ fun q' _ ↦
    memLp_finset_sum_p _ _ fun r' _ ↦
      memLp_mul_four
        ((memLp_chanProdEntry 4 8 ENNReal.ofNat_ne_top
          (hh_hat p q) (hε p q) (hh_hat p q') r r').const_mul _)
        (memLp_ofReal_of_hasLaw_stdGaussianReal (hs q' r') 4 ENNReal.ofNat_ne_top)

private lemma exists_measurable_buGain {N M M_a K_u : ℕ} {Ω : Type*}
    {L : Fin M_a → Fin K_u → ℕ} (η : Fin M_a → Fin K_u → ℝ)
    (ℓ : ∀ p q, Fin (L p q) → ℕ) (ν : ∀ p q, Fin (L p q) → ℝ) (ds_q : ℂ)
    (h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ) (s_real : Fin K_u → Fin (N * M) → Ω → ℝ)
    (w : Fin (N * M) → Ω → ℂ) (q : Fin K_u) (r : Fin (N * M)) :
    ∃ g : (↥(chanIdxAll L) → ℂ) → ℂ,
      Measurable g ∧ ∀ ω, buGain η
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q')) ds_q q r =
        g (fun idx : ↥(chanIdxAll L) ↦ dlRvFamily h_hat ε s_real w idx.1 ω) := by
  refine ⟨fun f ↦ (∑ p : Fin M_a, (Real.sqrt (η p q) : ℂ) *
      chanProdEntryFn L ℓ ν p q q r r (chanIdxAll L)
        (chanIdxAP_subset_chanIdxAll p q) (chanIdxAP_subset_chanIdxAll p q) f) - ds_q,
    (Finset.measurable_sum _ fun p _ ↦
      measurable_const.mul (measurable_chanProdEntryFn L ℓ ν p q q r r _ _ _)).sub measurable_const,
    fun ω ↦ ?_⟩
  rw [buGain_def, effectiveBeamformingGain_def]; congr 1
  exact Finset.sum_congr rfl fun p _ ↦ by rw [chanProdEntryFn_eval]

private lemma exists_measurable_isiNormalized {N M M_a K_u : ℕ} {Ω : Type*}
    {L : Fin M_a → Fin K_u → ℕ} (η : Fin M_a → Fin K_u → ℝ)
    (ℓ : ∀ p q, Fin (L p q) → ℕ) (ν : ∀ p q, Fin (L p q) → ℝ)
    (h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ) (s_real : Fin K_u → Fin (N * M) → Ω → ℝ)
    (w : Fin (N * M) → Ω → ℂ) (q : Fin K_u) (r : Fin (N * M)) :
    ∃ g : (↥(chanIdxAll L ∪ symIdxIsi L q r) → ℂ) → ℂ,
      Measurable g ∧ ∀ ω, isiNormalized η
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
        (fun q' r' ↦ (s_real q' r' ω : ℂ)) q r =
        g (fun idx : ↥(chanIdxAll L ∪ symIdxIsi L q r) ↦ dlRvFamily h_hat ε s_real w idx.1 ω) := by
  let S : Finset (DlRvIndex N M M_a K_u L) := chanIdxAll L ∪ symIdxIsi L q r
  refine ⟨fun f ↦ ∑ p : Fin M_a, ∑ r' ∈ (Finset.univ.erase r).attach,
      (Real.sqrt (η p q) : ℂ) *
        chanProdEntryFn L ℓ ν p q q r r'.1 S
          ((chanIdxAP_subset_chanIdxAll p q).trans Finset.subset_union_left)
          ((chanIdxAP_subset_chanIdxAll p q).trans Finset.subset_union_left) f *
        f ⟨Sum.inr (Sum.inl (q, r'.1)),
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r'.1, r'.2, rfl⟩)⟩,
    Finset.measurable_sum _ fun p _ ↦ Finset.measurable_sum _ fun r' _ ↦
      (measurable_const.mul
        (measurable_chanProdEntryFn L ℓ ν p q q r r'.1 S _ _)).mul (measurable_pi_apply _),
    fun ω ↦ ?_⟩
  rw [isiNormalized_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_attach (Finset.univ.erase r)]
  refine Finset.sum_congr rfl fun r' _ ↦ ?_
  dsimp only []; rw [chanProdEntryFn_eval, dlRvFamily_symbol]

private lemma exists_measurable_iuiNormalized {N M M_a K_u : ℕ} {Ω : Type*}
    {L : Fin M_a → Fin K_u → ℕ} (η : Fin M_a → Fin K_u → ℝ)
    (ℓ : ∀ p q, Fin (L p q) → ℕ) (ν : ∀ p q, Fin (L p q) → ℝ)
    (h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ) (s_real : Fin K_u → Fin (N * M) → Ω → ℝ)
    (w : Fin (N * M) → Ω → ℂ) (q : Fin K_u) (r : Fin (N * M)) :
    ∃ g : (↥(chanIdxAll L ∪ symIdxIui L q) → ℂ) → ℂ,
      Measurable g ∧ ∀ ω, iuiNormalized η
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
        (fun q' r' ↦ (s_real q' r' ω : ℂ)) q r =
        g (fun idx : ↥(chanIdxAll L ∪ symIdxIui L q) ↦ dlRvFamily h_hat ε s_real w idx.1 ω) := by
  let S : Finset (DlRvIndex N M M_a K_u L) := chanIdxAll L ∪ symIdxIui L q
  refine ⟨fun f ↦ ∑ p : Fin M_a, ∑ q' ∈ (Finset.univ.erase q).attach, ∑ r' : Fin (N * M),
      (Real.sqrt (η p q'.1) : ℂ) *
        chanProdEntryFn L ℓ ν p q q'.1 r r' S
          ((chanIdxAP_subset_chanIdxAll p q).trans Finset.subset_union_left)
          ((chanIdxAP_subset_chanIdxAll p q'.1).trans Finset.subset_union_left) f *
        f ⟨Sum.inr (Sum.inl (q'.1, r')),
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(q'.1, r'),
            Finset.mem_product.mpr ⟨q'.2, Finset.mem_univ r'⟩, rfl⟩)⟩,
    Finset.measurable_sum _ fun p _ ↦ Finset.measurable_sum _ fun q' _ ↦
      Finset.measurable_sum _ fun r' _ ↦
        (measurable_const.mul
          (measurable_chanProdEntryFn L ℓ ν p q q'.1 r r' S _ _)).mul (measurable_pi_apply _),
    fun ω ↦ ?_⟩
  rw [iuiNormalized_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_attach (Finset.univ.erase q)]
  exact Finset.sum_congr rfl fun q' _ ↦ Finset.sum_congr rfl fun r' _ ↦ by
    dsimp only []; rw [chanProdEntryFn_eval, dlRvFamily_symbol]

private lemma aemeasurable_on_chanUnionIsi {N M M_a K_u : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : Fin M_a → Fin K_u → ℕ} {β γ : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ} {s_real : Fin K_u → Fin (N * M) → Ω → ℝ}
    {w : Fin (N * M) → Ω → ℂ} {q : Fin K_u} {r : Fin (N * M)}
    (hh_hat : ∀ p q' i, HasLaw (h_hat p q' i) (complexNormalMeasure (γ p q' i)) P)
    (hε : ∀ p q' i, HasLaw (ε p q' i) (complexNormalMeasure (β p q' i - γ p q' i)) P)
    (hs : ∀ q' r', HasLaw (s_real q' r') (gaussianReal 0 1) P) :
    ∀ idx ∈ (chanIdxAll L ∪ symIdxIsi L q r : Finset (DlRvIndex N M M_a K_u L)),
      AEMeasurable (dlRvFamily h_hat ε s_real w idx) P := fun idx hidx ↦
  (Finset.mem_union.mp hidx).elim (aemeasurable_on_chanIdxAll hh_hat hε idx) fun h ↦ by
    rcases Finset.mem_image.mp h with ⟨r', _, rfl⟩
    rw [dlRvFamily_symbol]; exact aemeasurable_ofReal_of_hasLaw (hs q r')

private lemma aemeasurable_on_chanUnionIui {N M M_a K_u : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : Fin M_a → Fin K_u → ℕ} {β γ : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ} {s_real : Fin K_u → Fin (N * M) → Ω → ℝ}
    {w : Fin (N * M) → Ω → ℂ} {q : Fin K_u}
    (hh_hat : ∀ p q' i, HasLaw (h_hat p q' i) (complexNormalMeasure (γ p q' i)) P)
    (hε : ∀ p q' i, HasLaw (ε p q' i) (complexNormalMeasure (β p q' i - γ p q' i)) P)
    (hs : ∀ q' r', HasLaw (s_real q' r') (gaussianReal 0 1) P) :
    ∀ idx ∈ (chanIdxAll L ∪ symIdxIui L q : Finset (DlRvIndex N M M_a K_u L)),
      AEMeasurable (dlRvFamily h_hat ε s_real w idx) P := fun idx hidx ↦
  (Finset.mem_union.mp hidx).elim (aemeasurable_on_chanIdxAll hh_hat hε idx) fun h ↦ by
    rcases Finset.mem_image.mp h with ⟨⟨q', r'⟩, _, rfl⟩
    rw [dlRvFamily_symbol]; exact aemeasurable_ofReal_of_hasLaw (hs q' r')

/-! ### 3. Desired Signal Uncorrelatedness and Variance Additivity -/

/-- Uncorrelatedness of the desired signal and the combined effective noise (Section III, after
eq. (22)): when $\mathbb{E}[\mathbb{BU}_q] = 0$,
$\mathbb{E}\bigl[(\sqrt{\rho_d}\,\mathbb{DS}_q s_{qr})\,\tilde{w}_{d,qr}^*\bigr] = 0$. -/
theorem integral_desiredSignalTerm_mul_conj_effectiveNoiseTerm_eq_zero {N M M_a K_u : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ_d : ℝ} {L : Fin M_a → Fin K_u → ℕ} {η : Fin M_a → Fin K_u → ℝ}
    {β γ : ∀ p q, Fin (L p q) → ℝ} {ℓ : ∀ p q, Fin (L p q) → ℕ}
    {ν : ∀ p q, Fin (L p q) → ℝ} {ds_q : ℂ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ}
    {s_real : Fin K_u → Fin (N * M) → Ω → ℝ} {w : Fin (N * M) → Ω → ℂ}
    {q : Fin K_u} {r : Fin (N * M)}
    (hh_hat : ∀ p q' i, HasLaw (h_hat p q' i) (complexNormalMeasure (γ p q' i)) P)
    (hε : ∀ p q' i, HasLaw (ε p q' i) (complexNormalMeasure (β p q' i - γ p q' i)) P)
    (hs : ∀ q' r', HasLaw (s_real q' r') (gaussianReal 0 1) P)
    (hw : HasLaw (w r) (complexNormalMeasure 1) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P)
    (hbu_mean : ∫ ω, buGain η
      (fun p q' ↦ otfsChannelMatrix N M (L p q')
        (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
      (fun p q' ↦ otfsChannelMatrix N M (L p q')
        (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q')) ds_q q r ∂P = 0) :
    ∫ ω, desiredSignalTerm ρ_d ds_q (fun q' r' ↦ (s_real q' r' ω : ℂ)) q r *
        star (effectiveNoiseTerm ρ_d η
          (fun p q' ↦ otfsChannelMatrix N M (L p q')
            (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
          (fun p q' ↦ otfsChannelMatrix N M (L p q')
            (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
          ds_q (fun q' r' ↦ (s_real q' r' ω : ℂ)) (fun r' ↦ w r' ω) q r) ∂P = 0 := by
  let H : Ω → Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ := fun ω p q' ↦
    otfsChannelMatrix N M (L p q') (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q')
  let H_hat : Ω → Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ := fun ω p q' ↦
    otfsChannelMatrix N M (L p q') (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q')
  let s : Ω → Fin K_u → Fin (N * M) → ℂ := fun ω q' r' ↦ (s_real q' r' ω : ℂ)
  let D : Ω → ℂ := fun ω ↦ desiredSignalTerm ρ_d ds_q (s ω) q r
  let T₁ : Ω → ℂ := fun ω ↦ beamformingUncertaintyTerm ρ_d η (H ω) (H_hat ω) ds_q (s ω) q r
  let T₂ : Ω → ℂ := fun ω ↦ isiTerm ρ_d η (H ω) (H_hat ω) (s ω) q r
  let T₃ : Ω → ℂ := fun ω ↦ iuiTerm ρ_d η (H ω) (H_hat ω) (s ω) q r
  let T₄ : Ω → ℂ := fun ω ↦ w r ω
  have hD_eq : D = (fun z : ℂ ↦ (Real.sqrt ρ_d : ℂ) * ds_q * z) ∘
      (fun ω ↦ (s_real q r ω : ℂ)) :=
    funext fun ω ↦ by simp only [D, desiredSignalTerm_def, s, Function.comp_apply]
  have hD_scale_meas : Measurable (fun z : ℂ ↦ (Real.sqrt ρ_d : ℂ) * ds_q * z) :=
    measurable_const.mul measurable_id
  have hD_mem : MemLp D 2 P := by
    simp only [D, desiredSignalTerm_def, s]
    exact (memLp_ofReal_of_hasLaw_stdGaussianReal (hs q r) 2 ENNReal.ofNat_ne_top).const_mul _
  have hbu_mem : MemLp (fun ω ↦ buGain η (H ω) (H_hat ω) ds_q q r) 4 P :=
    memLp_buGain (hh_hat · q) (hε · q)
  have hT₁_mem : MemLp T₁ 2 P := by
    simp only [T₁, beamformingUncertaintyTerm_def, s]
    exact memLp_mul_four (hbu_mem.const_mul _)
      (memLp_ofReal_of_hasLaw_stdGaussianReal (hs q r) 4 ENNReal.ofNat_ne_top)
  have hT₂_mem : MemLp T₂ 2 P := by
    simp only [T₂, isiTerm_def, s]
    exact (memLp_isiNormalized (hh_hat · q) (hε · q) (hs q)).const_mul _
  have hT₃_mem : MemLp T₃ 2 P := by
    simp only [T₃, iuiTerm_def, s]
    exact (memLp_iuiNormalized hh_hat hε hs).const_mul _
  have hT₄_mem : MemLp T₄ 2 P := memLp_of_hasLaw_complexNormal hw 2 ENNReal.ofNat_ne_top
  have hD_mean : ∫ ω, D ω ∂P = 0 := by
    simp only [D, desiredSignalTerm_def, s, integral_const_mul,
      integral_ofReal_eq_zero_of_hasLaw_stdGaussianReal (hs q r), mul_zero]
  have hpt : ∀ ω, D ω * star (effectiveNoiseTerm ρ_d η (H ω) (H_hat ω) ds_q (s ω) (w · ω) q r) =
      ((D ω * star (T₁ ω) + D ω * star (T₂ ω)) + D ω * star (T₃ ω)) + D ω * star (T₄ ω) := by
    intro ω; simp only [effectiveNoiseTerm_def, T₁, T₂, T₃, T₄, star_add]; ring
  change ∫ ω, D ω * star (effectiveNoiseTerm ρ_d η (H ω) (H_hat ω) ds_q (s ω) (w · ω) q r) ∂P = 0
  simp_rw [hpt]
  have hi₁ := integrable_mul_conj_two hD_mem hT₁_mem
  have hi₂ := integrable_mul_conj_two hD_mem hT₂_mem
  have hi₃ := integrable_mul_conj_two hD_mem hT₃_mem
  have hi₄ := integrable_mul_conj_two hD_mem hT₄_mem
  have hi₁₂ : Integrable (fun ω ↦ D ω * star (T₁ ω) + D ω * star (T₂ ω)) P := hi₁.add hi₂
  have hi₁₂₃ : Integrable
      (fun ω ↦ (D ω * star (T₁ ω) + D ω * star (T₂ ω)) + D ω * star (T₃ ω)) P := hi₁₂.add hi₃
  rw [integral_add hi₁₂₃ hi₄, integral_add hi₁₂ hi₃, integral_add hi₁ hi₂]
  have hAll_meas := aemeasurable_on_chanIdxAll (s_real := s_real) (w := w) hh_hat hε
  have hs_meas : AEMeasurable (dlRvFamily h_hat ε s_real w (Sum.inr (Sum.inl (q, r)))) P := by
    rw [dlRvFamily_symbol]; exact aemeasurable_ofReal_of_hasLaw (hs q r)
  have hzero₁ : ∫ ω, D ω * star (T₁ ω) ∂P = 0 := by
    obtain ⟨g, hg, hbu_eq⟩ := exists_measurable_buGain η ℓ ν ds_q h_hat ε s_real w q r
    have h1 : IndepFun (fun ω ↦ buGain η (H ω) (H_hat ω) ds_q q r)
        (fun ω ↦ (s_real q r ω : ℂ)) P := by
      simpa only [H, H_hat, ← hbu_eq, dlRvFamily_symbol] using
        indepFun_comp_finset_singleton hindep (notMem_chanIdxAll_inr (Sum.inl (q, r)))
          hAll_meas hs_meas hg
    have hind' : (fun ω ↦ star (buGain η (H ω) (H_hat ω) ds_q q r)) ⟂ᵢ[P]
        (fun ω ↦ (s_real q r ω : ℂ) * star (s_real q r ω : ℂ)) :=
      h1.comp continuous_star.measurable (continuous_id.mul continuous_star).measurable
    have hpt₁ : ∀ ω, D ω * star (T₁ ω) =
        ((Real.sqrt ρ_d : ℂ) * ds_q * star (Real.sqrt ρ_d : ℂ)) *
          (star (buGain η (H ω) (H_hat ω) ds_q q r) *
            ((s_real q r ω : ℂ) * star (s_real q r ω : ℂ))) := fun ω ↦ by
      simp only [D, T₁, desiredSignalTerm_def, beamformingUncertaintyTerm_def, s, star_mul']; ring
    simp_rw [hpt₁]
    have hstar : ∫ ω, star (buGain η (H ω) (H_hat ω) ds_q q r) ∂P = 0 := by
      simp_rw [Complex.star_def]; rw [integral_conj, hbu_mean, map_zero]
    rw [integral_const_mul,
      hind'.integral_fun_mul_eq_mul_integral
        (continuous_star.comp_aestronglyMeasurable hbu_mem.aestronglyMeasurable)
        ((aemeasurable_ofReal_of_hasLaw (hs q r)).aestronglyMeasurable.mul
          (continuous_star.comp_aestronglyMeasurable
            (aemeasurable_ofReal_of_hasLaw (hs q r)).aestronglyMeasurable)),
      hstar, zero_mul, mul_zero]
  have hzero₂ : ∫ ω, D ω * star (T₂ ω) ∂P = 0 := by
    obtain ⟨g, hg, hisi_eq⟩ := exists_measurable_isiNormalized η ℓ ν h_hat ε s_real w q r
    have hnot : (Sum.inr (Sum.inl (q, r)) : DlRvIndex N M M_a K_u L) ∉
        chanIdxAll L ∪ symIdxIsi L q r := by
      rw [Finset.mem_union, not_or]; exact ⟨notMem_chanIdxAll_inr _, by simp [symIdxIsi]⟩
    let g₂ : (↥(chanIdxAll L ∪ symIdxIsi L q r) → ℂ) → ℂ := fun f ↦ (Real.sqrt ρ_d : ℂ) * g f
    have hg₂ : Measurable g₂ := measurable_const.mul hg
    have h1 : IndepFun (fun ω ↦ (s_real q r ω : ℂ)) T₂ P := by
      simpa only [T₂, isiTerm_def, H, H_hat, s, g₂, ← hisi_eq, dlRvFamily_symbol] using
        (indepFun_comp_finset_singleton hindep hnot
          (aemeasurable_on_chanUnionIsi hh_hat hε hs) hs_meas hg₂).symm
    have hDT₂ : D ⟂ᵢ[P] T₂ := by
      rw [hD_eq]; exact h1.comp hD_scale_meas measurable_id
    exact integral_mul_conj_eq_zero_of_indepFun hDT₂
      hD_mem.aestronglyMeasurable hT₂_mem.aestronglyMeasurable (Or.inl hD_mean)
  have hzero₃ : ∫ ω, D ω * star (T₃ ω) ∂P = 0 := by
    obtain ⟨g, hg, hiui_eq⟩ := exists_measurable_iuiNormalized η ℓ ν h_hat ε s_real w q r
    have hnot : (Sum.inr (Sum.inl (q, r)) : DlRvIndex N M M_a K_u L) ∉
        chanIdxAll L ∪ symIdxIui L q := by
      rw [Finset.mem_union, not_or]; exact ⟨notMem_chanIdxAll_inr _, by simp [symIdxIui]⟩
    let g₃ : (↥(chanIdxAll L ∪ symIdxIui L q) → ℂ) → ℂ := fun f ↦ (Real.sqrt ρ_d : ℂ) * g f
    have hg₃ : Measurable g₃ := measurable_const.mul hg
    have h1 : IndepFun (fun ω ↦ (s_real q r ω : ℂ)) T₃ P := by
      simpa only [T₃, iuiTerm_def, H, H_hat, s, g₃, ← hiui_eq, dlRvFamily_symbol] using
        (indepFun_comp_finset_singleton hindep hnot
          (aemeasurable_on_chanUnionIui hh_hat hε hs) hs_meas hg₃).symm
    have hDT₃ : D ⟂ᵢ[P] T₃ := by
      rw [hD_eq]; exact h1.comp hD_scale_meas measurable_id
    exact integral_mul_conj_eq_zero_of_indepFun hDT₃
      hD_mem.aestronglyMeasurable hT₃_mem.aestronglyMeasurable (Or.inl hD_mean)
  have hzero₄ : ∫ ω, D ω * star (T₄ ω) ∂P = 0 := by
    have h1 : (fun ω ↦ (s_real q r ω : ℂ)) ⟂ᵢ[P] T₄ := by
      simpa only [T₄, dlRvFamily_symbol, dlRvFamily_noise] using
        hindep.indepFun (i := Sum.inr (Sum.inl (q, r))) (j := Sum.inr (Sum.inr r)) (by simp)
    have hDT₄ : D ⟂ᵢ[P] T₄ := by
      rw [hD_eq]; exact h1.comp hD_scale_meas measurable_id
    exact integral_mul_conj_eq_zero_of_indepFun hDT₄
      hD_mem.aestronglyMeasurable hT₄_mem.aestronglyMeasurable
      (Or.inr (integral_eq_zero_of_hasLaw_complexNormal hw))
  rw [hzero₁, hzero₂, hzero₃, hzero₄]; ring

/-- Exact variance additivity of the combined effective noise term $\tilde{w}_{d,qr}$: the four
components (beamforming uncertainty, ISI, IUI, and receiver AWGN) are pairwise $L^2$-orthogonal,
so for $\rho_d \ge 0$,
$\mathbb{E}[\|\tilde{w}_{d,qr}\|^2] = \rho_d \mathbb{E}[\|\mathbb{BU}_q\|^2] +
\rho_d \mathbb{E}[\|\mathbb{I}_{q,1}/\sqrt{\rho_d}\|^2] +
\rho_d \mathbb{E}[\|\mathbb{I}_{q,2}/\sqrt{\rho_d}\|^2] + 1$. -/
theorem integral_norm_sq_effectiveNoiseTerm_eq_sum {N M M_a K_u : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ_d : ℝ} {L : Fin M_a → Fin K_u → ℕ} {η : Fin M_a → Fin K_u → ℝ}
    {β γ : ∀ p q, Fin (L p q) → ℝ} {ℓ : ∀ p q, Fin (L p q) → ℕ}
    {ν : ∀ p q, Fin (L p q) → ℝ} {ds_q : ℂ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ}
    {s_real : Fin K_u → Fin (N * M) → Ω → ℝ} {w : Fin (N * M) → Ω → ℂ}
    {q : Fin K_u} {r : Fin (N * M)}
    (hρ_d : 0 ≤ ρ_d)
    (hh_hat : ∀ p q' i, HasLaw (h_hat p q' i) (complexNormalMeasure (γ p q' i)) P)
    (hε : ∀ p q' i, HasLaw (ε p q' i) (complexNormalMeasure (β p q' i - γ p q' i)) P)
    (hs : ∀ q' r', HasLaw (s_real q' r') (gaussianReal 0 1) P)
    (hw : HasLaw (w r) (complexNormalMeasure 1) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) :
    ∫ ω, ‖effectiveNoiseTerm ρ_d η
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
        ds_q (fun q' r' ↦ (s_real q' r' ω : ℂ)) (fun r' ↦ w r' ω) q r‖ ^ 2 ∂P =
      ρ_d * (∫ ω, ‖buGain η
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
        ds_q q r‖ ^ 2 ∂P) +
      ρ_d * (∫ ω, ‖isiNormalized η
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
        (fun q' r' ↦ (s_real q' r' ω : ℂ)) q r‖ ^ 2 ∂P) +
      ρ_d * (∫ ω, ‖iuiNormalized η
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
        (fun q' r' ↦ (s_real q' r' ω : ℂ)) q r‖ ^ 2 ∂P) + 1 := by
  have := holderTriple_eight_eight_four
  let H : Ω → Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ := fun ω p q' ↦
    otfsChannelMatrix N M (L p q') (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q')
  let H_hat : Ω → Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ := fun ω p q' ↦
    otfsChannelMatrix N M (L p q') (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q')
  let s : Ω → Fin K_u → Fin (N * M) → ℂ := fun ω q' r' ↦ (s_real q' r' ω : ℂ)
  let T₁ : Ω → ℂ := fun ω ↦ beamformingUncertaintyTerm ρ_d η (H ω) (H_hat ω) ds_q (s ω) q r
  let T₂ : Ω → ℂ := fun ω ↦ isiTerm ρ_d η (H ω) (H_hat ω) (s ω) q r
  let T₃ : Ω → ℂ := fun ω ↦ iuiTerm ρ_d η (H ω) (H_hat ω) (s ω) q r
  let T₄ : Ω → ℂ := fun ω ↦ w r ω
  have hbu_mem : MemLp (fun ω ↦ buGain η (H ω) (H_hat ω) ds_q q r) 4 P :=
    memLp_buGain (hh_hat · q) (hε · q)
  have hT₁_mem : MemLp T₁ 2 P := by
    simp only [T₁, beamformingUncertaintyTerm_def, s]
    exact memLp_mul_four (hbu_mem.const_mul _)
      (memLp_ofReal_of_hasLaw_stdGaussianReal (hs q r) 4 ENNReal.ofNat_ne_top)
  have hT₂_mem : MemLp T₂ 2 P := by
    simp only [T₂, isiTerm_def, s]
    exact (memLp_isiNormalized (hh_hat · q) (hε · q) (hs q)).const_mul _
  have hT₃_mem : MemLp T₃ 2 P := by
    simp only [T₃, iuiTerm_def, s]
    exact (memLp_iuiNormalized hh_hat hε hs).const_mul _
  have hT₄_mem : MemLp T₄ 2 P := memLp_of_hasLaw_complexNormal hw 2 ENNReal.ofNat_ne_top
  have hT₁₂_mem : MemLp (fun ω ↦ T₁ ω + T₂ ω) 2 P := hT₁_mem.add hT₂_mem
  have hT₁₂₃_mem : MemLp (fun ω ↦ T₁ ω + T₂ ω + T₃ ω) 2 P := hT₁₂_mem.add hT₃_mem
  have hAll_meas := aemeasurable_on_chanIdxAll (s_real := s_real) (w := w) hh_hat hε
  obtain ⟨g_bu, hg_bu, hbu_eq⟩ := exists_measurable_buGain η ℓ ν ds_q h_hat ε s_real w q r
  obtain ⟨g_isi, hg_isi, hisi_eq⟩ := exists_measurable_isiNormalized η ℓ ν h_hat ε s_real w q r
  obtain ⟨g_iui, hg_iui, hiui_eq⟩ := exists_measurable_iuiNormalized η ℓ ν h_hat ε s_real w q r
  have h12 : ∫ ω, T₁ ω * star (T₂ ω) ∂P = 0 := by
    let S : Finset (DlRvIndex N M M_a K_u L) := chanIdxAll L ∪ symIdxIsi L q r
    have hnot : (Sum.inr (Sum.inl (q, r)) : DlRvIndex N M M_a K_u L) ∉ S := by
      rw [Finset.mem_union, not_or]; exact ⟨notMem_chanIdxAll_inr _, by simp [symIdxIsi]⟩
    let G : (↥S → ℂ) → ℂ := fun f ↦ (Real.sqrt ρ_d : ℂ) *
      g_bu (fun idx : ↥(chanIdxAll L) ↦ f ⟨idx.1, Finset.mem_union_left _ idx.2⟩) *
      star ((Real.sqrt ρ_d : ℂ) * g_isi f)
    have hG : Measurable G :=
      (measurable_const.mul (hg_bu.comp (measurable_restrict_finset Finset.subset_union_left))).mul
        (continuous_star.measurable.comp (measurable_const.mul hg_isi))
    have hpt : ∀ ω, T₁ ω * star (T₂ ω) =
        ((Real.sqrt ρ_d : ℂ) * buGain η (H ω) (H_hat ω) ds_q q r * star (T₂ ω)) *
          (s_real q r ω : ℂ) := fun ω ↦ by
      simp only [T₁, beamformingUncertaintyTerm_def, s]; ring
    simp_rw [hpt]
    exact integral_mul_indep_symbol_eq_zero hindep hnot
      (aemeasurable_on_chanUnionIsi hh_hat hε hs) (hs q r) hG
      ((hbu_mem.const_mul _).aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable hT₂_mem.aestronglyMeasurable))
      (fun ω ↦ by simp only [G, S, T₂, isiTerm_def, H, H_hat, s, hbu_eq, hisi_eq])
  have h13 : ∫ ω, T₁ ω * star (T₃ ω) ∂P = 0 := by
    let S : Finset (DlRvIndex N M M_a K_u L) := chanIdxAll L ∪ symIdxIui L q
    have hnot : (Sum.inr (Sum.inl (q, r)) : DlRvIndex N M M_a K_u L) ∉ S := by
      rw [Finset.mem_union, not_or]; exact ⟨notMem_chanIdxAll_inr _, by simp [symIdxIui]⟩
    let G : (↥S → ℂ) → ℂ := fun f ↦ (Real.sqrt ρ_d : ℂ) *
      g_bu (fun idx : ↥(chanIdxAll L) ↦ f ⟨idx.1, Finset.mem_union_left _ idx.2⟩) *
      star ((Real.sqrt ρ_d : ℂ) * g_iui f)
    have hG : Measurable G :=
      (measurable_const.mul (hg_bu.comp (measurable_restrict_finset Finset.subset_union_left))).mul
        (continuous_star.measurable.comp (measurable_const.mul hg_iui))
    have hpt : ∀ ω, T₁ ω * star (T₃ ω) =
        ((Real.sqrt ρ_d : ℂ) * buGain η (H ω) (H_hat ω) ds_q q r * star (T₃ ω)) *
          (s_real q r ω : ℂ) := fun ω ↦ by
      simp only [T₁, beamformingUncertaintyTerm_def, s]; ring
    simp_rw [hpt]
    exact integral_mul_indep_symbol_eq_zero hindep hnot
      (aemeasurable_on_chanUnionIui hh_hat hε hs) (hs q r) hG
      ((hbu_mem.const_mul _).aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable hT₃_mem.aestronglyMeasurable))
      (fun ω ↦ by simp only [G, S, T₃, iuiTerm_def, H, H_hat, s, hbu_eq, hiui_eq])
  have h23 : ∫ ω, T₂ ω * star (T₃ ω) ∂P = 0 := by
    let S : Finset (DlRvIndex N M M_a K_u L) := chanIdxAll L ∪ symIdxIui L q
    let C_isi (r' : Fin (N * M)) (ω : Ω) : ℂ :=
      ∑ p : Fin M_a, (Real.sqrt (η p q) : ℂ) * ((H ω p q * (H_hat ω p q)ᴴ) r r')
    have hC_mem : ∀ r', MemLp (C_isi r') 4 P := fun r' ↦
      memLp_finset_sum_p _ _ fun p _ ↦
        (memLp_chanProdEntry 4 8 ENNReal.ofNat_ne_top (hh_hat p q) (hε p q) (hh_hat p q) r
          r').const_mul _
    have hpt : ∀ ω, T₂ ω * star (T₃ ω) =
        ∑ r' ∈ Finset.univ.erase r,
          ((Real.sqrt ρ_d : ℂ) * C_isi r' ω * star (T₃ ω)) * (s_real q r' ω : ℂ) := fun ω ↦ by
      simp only [T₂, isiTerm_def, isiNormalized_def, s, C_isi]
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul]; ring
    simp_rw [hpt]
    rw [integral_finset_sum_complex _ _ fun r' _ ↦ by
      have hCs : MemLp (fun ω ↦ (Real.sqrt ρ_d : ℂ) * C_isi r' ω * (s_real q r' ω : ℂ)) 2 P :=
        memLp_mul_four ((hC_mem r').const_mul _)
          (memLp_ofReal_of_hasLaw_stdGaussianReal (hs q r') 4 ENNReal.ofNat_ne_top)
      have heq : (fun ω ↦ ((Real.sqrt ρ_d : ℂ) * C_isi r' ω * star (T₃ ω)) * (s_real q r' ω : ℂ)) =
          fun ω ↦ ((Real.sqrt ρ_d : ℂ) * C_isi r' ω * (s_real q r' ω : ℂ)) * star (T₃ ω) :=
        funext fun _ ↦ by ring
      rw [heq]; exact integrable_mul_conj_two hCs hT₃_mem]
    refine Finset.sum_eq_zero fun r' _ ↦ ?_
    have hnot : (Sum.inr (Sum.inl (q, r')) : DlRvIndex N M M_a K_u L) ∉ S := by
      rw [Finset.mem_union, not_or]; exact ⟨notMem_chanIdxAll_inr _, by simp [symIdxIui]⟩
    let G : (↥S → ℂ) → ℂ := fun f ↦ (Real.sqrt ρ_d : ℂ) *
      (∑ p : Fin M_a, (Real.sqrt (η p q) : ℂ) *
        chanProdEntryFn L ℓ ν p q q r r' S
          ((chanIdxAP_subset_chanIdxAll p q).trans Finset.subset_union_left)
          ((chanIdxAP_subset_chanIdxAll p q).trans Finset.subset_union_left) f) *
      star ((Real.sqrt ρ_d : ℂ) * g_iui f)
    have hG : Measurable G :=
      (measurable_const.mul (Finset.measurable_sum _ fun p _ ↦
        measurable_const.mul (measurable_chanProdEntryFn L ℓ ν p q q r r' S _ _))).mul
        (continuous_star.measurable.comp (measurable_const.mul hg_iui))
    exact integral_mul_indep_symbol_eq_zero hindep hnot
      (aemeasurable_on_chanUnionIui hh_hat hε hs) (hs q r') hG
      (((hC_mem r').const_mul _).aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable hT₃_mem.aestronglyMeasurable))
      (fun ω ↦ by
        simp only [G, S, C_isi, T₃, iuiTerm_def, H, H_hat, s, hiui_eq]
        congr 2; exact Finset.sum_congr rfl fun p _ ↦ by rw [chanProdEntryFn_eval])
  have h123_4 : ∫ ω, (T₁ ω + T₂ ω + T₃ ω) * star (T₄ ω) ∂P = 0 := by
    let symAll : Finset (DlRvIndex N M M_a K_u L) :=
      (Finset.univ : Finset (Fin K_u × Fin (N * M))).image
        fun qr ↦ (Sum.inr (Sum.inl qr) : DlRvIndex N M M_a K_u L)
    let S : Finset (DlRvIndex N M M_a K_u L) := chanIdxAll L ∪ symAll
    have hnot : (Sum.inr (Sum.inr r) : DlRvIndex N M M_a K_u L) ∉ S := by
      rw [Finset.mem_union, not_or]; exact ⟨notMem_chanIdxAll_inr _, by simp [symAll]⟩
    have hS : ∀ x ∈ S, AEMeasurable (dlRvFamily h_hat ε s_real w x) P := fun x hx ↦
      (Finset.mem_union.mp hx).elim (hAll_meas x) fun hx' ↦ by
        rcases Finset.mem_image.mp hx' with ⟨⟨q', r'⟩, _, rfl⟩
        rw [dlRvFamily_symbol]; exact aemeasurable_ofReal_of_hasLaw (hs q' r')
    have hsub_isi : chanIdxAll L ∪ symIdxIsi L q r ⊆ S :=
      Finset.union_subset_union_right fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨r', _, rfl⟩
        exact Finset.mem_image.mpr ⟨(q, r'), Finset.mem_univ _, rfl⟩
    have hsub_iui : chanIdxAll L ∪ symIdxIui L q ⊆ S :=
      Finset.union_subset_union_right fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨qr, _, rfl⟩
        exact Finset.mem_image.mpr ⟨qr, Finset.mem_univ _, rfl⟩
    let G : (↥S → ℂ) → ℂ := fun f ↦
      (Real.sqrt ρ_d : ℂ) *
          g_bu (fun idx : ↥(chanIdxAll L) ↦ f ⟨idx.1, Finset.mem_union_left _ idx.2⟩) *
          f ⟨Sum.inr (Sum.inl (q, r)),
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(q, r), Finset.mem_univ _, rfl⟩)⟩ +
        (Real.sqrt ρ_d : ℂ) * g_isi (fun idx ↦ f ⟨idx.1, hsub_isi idx.2⟩) +
        (Real.sqrt ρ_d : ℂ) * g_iui (fun idx ↦ f ⟨idx.1, hsub_iui idx.2⟩)
    have hG : Measurable G :=
      (((measurable_const.mul
            (hg_bu.comp (measurable_restrict_finset Finset.subset_union_left))).mul
          (measurable_pi_apply _)).add
        (measurable_const.mul (hg_isi.comp (measurable_restrict_finset hsub_isi)))).add
        (measurable_const.mul (hg_iui.comp (measurable_restrict_finset hsub_iui)))
    have hind' : (fun ω ↦ T₁ ω + T₂ ω + T₃ ω) ⟂ᵢ[P] T₄ := by
      have hG_eq : (fun ω ↦ G (fun idx : ↥S ↦ dlRvFamily h_hat ε s_real w idx.1 ω)) =
          fun ω ↦ T₁ ω + T₂ ω + T₃ ω := funext fun ω ↦ by
        simp only [T₁, T₂, T₃, beamformingUncertaintyTerm_def, isiTerm_def, iuiTerm_def, H, H_hat,
          s, G, S, hbu_eq, hisi_eq, hiui_eq, dlRvFamily_symbol]
      simpa only [hG_eq, dlRvFamily_noise] using
        indepFun_comp_finset_singleton hindep hnot hS
          (by rw [dlRvFamily_noise]; exact hw.aemeasurable) hG
    exact integral_mul_conj_eq_zero_of_indepFun hind'
      hT₁₂₃_mem.aestronglyMeasurable
      hT₄_mem.aestronglyMeasurable (Or.inr (integral_eq_zero_of_hasLaw_complexNormal hw))
  have h12_3 : ∫ ω, (T₁ ω + T₂ ω) * star (T₃ ω) ∂P = 0 := by
    have hpt : ∀ ω, (T₁ ω + T₂ ω) * star (T₃ ω) = T₁ ω * star (T₃ ω) + T₂ ω * star (T₃ ω) :=
      fun _ ↦ by ring
    simp_rw [hpt]
    rw [integral_add (integrable_mul_conj_two hT₁_mem hT₃_mem)
      (integrable_mul_conj_two hT₂_mem hT₃_mem), h13, h23, add_zero]
  have heff : ∀ ω, effectiveNoiseTerm ρ_d η (H ω) (H_hat ω) ds_q (s ω) (w · ω) q r =
      (T₁ ω + T₂ ω + T₃ ω) + T₄ ω := fun _ ↦ effectiveNoiseTerm_def ..
  change ∫ ω, ‖effectiveNoiseTerm ρ_d η (H ω) (H_hat ω) ds_q (s ω) (w · ω) q r‖ ^ 2 ∂P = _
  simp_rw [heff]
  rw [integral_norm_sq_add_of_orthog hT₁₂₃_mem hT₄_mem h123_4,
    integral_norm_sq_add_of_orthog hT₁₂_mem hT₃_mem h12_3,
    integral_norm_sq_add_of_orthog hT₁_mem hT₂_mem h12]
  have hnorm₁ : ∫ ω, ‖T₁ ω‖ ^ 2 ∂P =
      ρ_d * ∫ ω, ‖buGain η (H ω) (H_hat ω) ds_q q r‖ ^ 2 ∂P := by
    have h1 : IndepFun (fun ω ↦ buGain η (H ω) (H_hat ω) ds_q q r)
        (fun ω ↦ (s_real q r ω : ℂ)) P := by
      simpa only [H, H_hat, ← hbu_eq, dlRvFamily_symbol] using
        indepFun_comp_finset_singleton hindep (notMem_chanIdxAll_inr (Sum.inl (q, r))) hAll_meas
          (by rw [dlRvFamily_symbol]; exact aemeasurable_ofReal_of_hasLaw (hs q r)) hg_bu
    have hind' : (fun ω ↦ ‖buGain η (H ω) (H_hat ω) ds_q q r‖ ^ 2) ⟂ᵢ[P]
        (fun ω ↦ ‖(s_real q r ω : ℂ)‖ ^ 2) :=
      h1.comp (continuous_norm.pow 2).measurable (continuous_norm.pow 2).measurable
    have hpt : ∀ ω, ‖T₁ ω‖ ^ 2 =
        ρ_d * (‖buGain η (H ω) (H_hat ω) ds_q q r‖ ^ 2 * ‖(s_real q r ω : ℂ)‖ ^ 2) := fun ω ↦ by
      simp only [T₁, beamformingUncertaintyTerm_def, s]
      rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_sq_ofReal_sqrt hρ_d]; ring
    simp_rw [hpt]
    rw [integral_const_mul,
      hind'.integral_fun_mul_eq_mul_integral
        ((continuous_norm.pow 2).comp_aestronglyMeasurable hbu_mem.aestronglyMeasurable)
        ((continuous_norm.pow 2).comp_aestronglyMeasurable
          (aemeasurable_ofReal_of_hasLaw (hs q r)).aestronglyMeasurable),
      integral_norm_sq_ofReal_of_hasLaw_stdGaussianReal (hs q r), mul_one]
  have hnorm₂ : ∫ ω, ‖T₂ ω‖ ^ 2 ∂P =
      ρ_d * ∫ ω, ‖isiNormalized η (H ω) (H_hat ω) (s ω) q r‖ ^ 2 ∂P := by
    simp only [T₂, isiTerm_def]; rw [integral_norm_sq_const_mul, norm_sq_ofReal_sqrt hρ_d]
  have hnorm₃ : ∫ ω, ‖T₃ ω‖ ^ 2 ∂P =
      ρ_d * ∫ ω, ‖iuiNormalized η (H ω) (H_hat ω) (s ω) q r‖ ^ 2 ∂P := by
    simp only [T₃, iuiTerm_def]; rw [integral_norm_sq_const_mul, norm_sq_ofReal_sqrt hρ_d]
  rw [hnorm₁, hnorm₂, hnorm₃, integral_norm_sq_of_hasLaw_complexNormal hw zero_le_one]

end Papers.arxiv_2203_07588
