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

public import PaperLib.Analysis.Gabor.Multidim.WalnutFrame
public import Papers.arxiv_2207_05628.SpectrogramEquality

/-!
# Discretization Barriers, Walnut Frame Contrast, and Non-Uniqueness Cones

This module formalizes the phase-retrieval non-uniqueness class `𝒩(g, ℒ)`, the multivariate
discretization barriers on semi-discrete symplectic sets `S(ℝ^d × Λ)` and symplectic-block-diagonal
factorizable lattices `(S * diag(A, B)) ℤ^{2d}`, the contrast with Walnut's multidimensional Gabor
frame theorem for ordinary (phased) STFT sampling, the universal non-uniqueness corollaries for
symplectic, rectangular, separable, and scaled integer lattices, shift invariance of uniqueness
pairs, and the infinite-dimensional complex cones inside `𝒩(g, ℒ)` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2207.05628».nonUniquenessClass`,
  `nonUniquenessClass_eq_empty_iff_isUniquenessPair`,
  `nonUniquenessClass_nonempty_iff_not_isUniquenessPair`, `nonUniquenessClass_anti`,
  `nonUniquenessClass_zero`: non-uniqueness class `𝒩(g, ℒ)` and characterization of uniqueness.
* `Papers.«arxiv-2207.05628».not_isUniquenessPair_symplectic_univ_prod`,
  `exists_spectrogram_eq_not_lpPhaseEquiv_symplectic_univ_prod`,
  `not_isUniquenessPair_symplecticFactorizable`,
  `exists_spectrogram_eq_not_lpPhaseEquiv_symplecticFactorizable`,
  `not_isUniquenessPair_of_semidiscrete_or_factorizable`,
  `exists_spectrogram_eq_not_lpPhaseEquiv_of_semidiscrete_or_factorizable`: discretization barriers.
* `Papers.«arxiv-2207.05628».stft_injective_of_isHilbertFrame`,
  `exists_gaborFrame_scaledIntPhaseLattice_of_memEuclidWienerSpace`,
  `gaborFrame_but_not_isUniquenessPair_scaledIntPhaseLattice`: Walnut's Gabor frame theorem and
  phased-vs.-phaseless uniqueness contrast on `α ℤ^d × β ℤ^d`.
* `Papers.«arxiv-2207.05628».not_isUniquenessPair_symplecticPhaseLattice`,
  `not_isUniquenessPair_rectangularPhaseLattice`, `not_isUniquenessPair_separablePhaseLattice`,
  `not_isUniquenessPair_scaledIntPhaseLattice`, `not_isUniquenessPair_of_classical_lattice`,
  `exists_spectrogram_eq_not_lpPhaseEquiv_of_classical_lattice`: classical lattice barriers.
* `Papers.«arxiv-2207.05628».stft_add_phase`, `isUniquenessPair_vadd_iff`,
  `not_isUniquenessPair_vadd_symplecticFactorizable`: Remark on shifted lattices `p +ᵥ ℒ`.
* `Papers.«arxiv-2207.05628».complexCounterexampleCone`,
  `not_isInfiniteDimCone_complexCounterexampleCone_zero`,
  `isInfiniteDimCone_complexCounterexampleCone_and_subset`,
  `exists_isInfiniteDimCone_subset_nonUniquenessClass`: explicit complex cone `C` and unconditional
  existence of an infinite-dimensional cone in `𝒩(g, ℒ)`.

## Source correspondence

Corresponds to `arXiv:2207.05628` (`main.tex`): Section 1.2
(`\label{thm:start1}`, `\label{thm:start2}`, `𝒩(g, ℒ)` on lines 259–269,
`\label{thm:complex_cone}`) and Section 3.3 (`\label{sec:implications}`,
`\label{thm:phaseRetrieval_discB}`, Walnut's Theorem on lines 829–839, Corollary on lines 864–879,
Remark on shifted lattices on lines 881–903, and Theorem on lines 918–927).
-/

public section
noncomputable section

namespace Papers.arxiv_2207_05628

open MeasureTheory Filter Topology Set Module Matrix
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ComplexConjugate Pointwise

/-! ### 1. Phase-retrieval non-uniqueness class `𝒩(g, ℒ)` -/

section NonUniquenessClass

variable {d : ℕ}

private def unitCubeIndicatorLp (d : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  indicatorConstLp 2 (Gabor.measurableSet_euclidUnitCubeIcc d)
    (by rw [Gabor.volume_euclidUnitCubeIcc]; exact ENNReal.one_ne_top) (1 : ℂ)

private lemma unitCubeIndicatorLp_ne_zero (d : ℕ) : unitCubeIndicatorLp d ≠ 0 := fun h0 ↦ by
  have hae : (Gabor.euclidUnitCubeIcc d).indicator (fun _ ↦ (1 : ℂ)) =ᵐ[volume]
      (0 : EuclideanSpace ℝ (Fin d) → ℂ) :=
    indicatorConstLp_coeFn.symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 volume)
  have hnull := ae_iff.mp hae
  have hset : {x : EuclideanSpace ℝ (Fin d) |
      ¬ (Gabor.euclidUnitCubeIcc d).indicator (fun _ ↦ (1 : ℂ)) x =
        (0 : EuclideanSpace ℝ (Fin d) → ℂ) x} = Gabor.euclidUnitCubeIcc d := by
    ext x; by_cases hx : x ∈ Gabor.euclidUnitCubeIcc d
    · simp only [Set.mem_ofPred_eq, Set.indicator_of_mem hx, Pi.zero_apply, one_ne_zero,
        not_false_eq_true, hx]
    · simp only [Set.mem_ofPred_eq, Set.indicator_of_notMem hx, Pi.zero_apply,
        not_true_eq_false, hx]
  rw [hset, Gabor.volume_euclidUnitCubeIcc] at hnull
  exact one_ne_zero hnull

private lemma not_lpPhaseEquiv_zero_left {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : f ≠ 0) : ¬ Gabor.LpPhaseEquiv 0 f := by
  rw [Gabor.lpPhaseEquiv_iff]
  rintro ⟨θ, hθ⟩
  have hmul := smul_eq_zero.mp hθ.symm
  exact hf (hmul.resolve_left (Complex.exp_ne_zero _))

/-- Class `𝒩(g, ℒ)` of signals in `L²(ℝ^d, ℂ)` admitting a phase-inequivalent partner with
identical spectrogram modulus on `ℒ`. -/
def nonUniquenessClass (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  {f | ∃ h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
    ¬ Gabor.LpPhaseEquiv h f ∧
      ∀ z ∈ ℒ, ‖Gabor.euclidStft g f z.1 z.2‖ = ‖Gabor.euclidStft g h z.1 z.2‖}

theorem nonUniquenessClass_def (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    nonUniquenessClass g ℒ =
      {f | ∃ h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        ¬ Gabor.LpPhaseEquiv h f ∧
          ∀ z ∈ ℒ, ‖Gabor.euclidStft g f z.1 z.2‖ = ‖Gabor.euclidStft g h z.1 z.2‖} := by rfl

@[simp, grind =] theorem mem_nonUniquenessClass_iff
    {g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    f ∈ nonUniquenessClass g ℒ ↔
      ∃ h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        ¬ Gabor.LpPhaseEquiv h f ∧
          ∀ z ∈ ℒ, ‖Gabor.euclidStft g f z.1 z.2‖ = ‖Gabor.euclidStft g h z.1 z.2‖ := by rfl

/-- `𝒩(g, ℒ) = ∅` if and only if `(g, ℒ)` is a sampled STFT phase-retrieval uniqueness pair. -/
theorem nonUniquenessClass_eq_empty_iff_isUniquenessPair
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    nonUniquenessClass g ℒ = ∅ ↔ IsUniquenessPair g ℒ := by
  rw [Set.eq_empty_iff_forall_notMem, isUniquenessPair_iff]
  refine ⟨fun hempty f h heq ↦ by_contra fun hnot ↦
    hempty f ⟨h, fun hhf ↦ hnot hhf.symm, heq⟩, fun huniq f ⟨h, hnot, heq⟩ ↦
    hnot (huniq h f fun z hz ↦ (heq z hz).symm)⟩

/-- `𝒩(g, ℒ)` is nonempty if and only if `(g, ℒ)` fails to be a uniqueness pair. -/
theorem nonUniquenessClass_nonempty_iff_not_isUniquenessPair
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (nonUniquenessClass g ℒ).Nonempty ↔ ¬ IsUniquenessPair g ℒ := by
  rw [Set.nonempty_iff_ne_empty, Ne, nonUniquenessClass_eq_empty_iff_isUniquenessPair]

/-- Antitonicity of `nonUniquenessClass` in the sampling set `ℒ`. -/
theorem nonUniquenessClass_anti (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ℒ₁ ℒ₂ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} (hsub : ℒ₁ ⊆ ℒ₂) :
    nonUniquenessClass g ℒ₂ ⊆ nonUniquenessClass g ℒ₁ :=
  fun _ ⟨h, hnot, heq⟩ ↦ ⟨h, hnot, fun z hz ↦ heq z (hsub hz)⟩

/-- For the zero window `g = 0`, every signal in `L²(ℝ^d, ℂ)` belongs to `𝒩(0, ℒ)`. -/
@[simp] theorem nonUniquenessClass_zero
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    nonUniquenessClass (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ℒ = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun f ↦ ?_
  by_cases hf : f = 0
  · subst hf
    refine ⟨unitCubeIndicatorLp d, fun hpe ↦
      not_lpPhaseEquiv_zero_left (unitCubeIndicatorLp_ne_zero d) hpe.symm, fun z _ ↦ ?_⟩
    simp
  · refine ⟨0, not_lpPhaseEquiv_zero_left hf, fun z _ ↦ ?_⟩
    simp

/-- `(0, ℒ)` is never a sampled STFT phase-retrieval uniqueness pair. -/
theorem not_isUniquenessPair_zero
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    ¬ IsUniquenessPair (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ℒ := by
  rw [← nonUniquenessClass_nonempty_iff_not_isUniquenessPair, nonUniquenessClass_zero]
  exact Set.univ_nonempty

private lemma exists_partner_iff_not_isUniquenessPair
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (∃ f₁ f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ z ∈ ℒ, ‖Gabor.euclidStft g f₁ z.1 z.2‖ = ‖Gabor.euclidStft g f₂ z.1 z.2‖) ∧
        ¬ Gabor.LpPhaseEquiv f₁ f₂) ↔ ¬ IsUniquenessPair g ℒ := by
  rw [isUniquenessPair_iff]; push Not; rfl

end NonUniquenessClass

/-! ### 2. Discretization barriers on `S(ℝ^d × Λ)` and factorizable lattices -/

section DiscretizationBarrier

variable {d : ℕ}

/-- Subset form of the multivariate discretization barrier: for `0 < d`, any Euclidean lattice
`Λ ⊆ ℝ^d`, any `S ∈ Sp_{2d}(ℝ)`, and any `ℒ ⊆ S(ℝ^d × Λ)`, `(g, ℒ)` is never a uniqueness pair. -/
theorem not_isUniquenessPair_subset_symplectic_univ_prod (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (S : Matrix.symplecticGroup (Fin d) ℝ) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ)
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : ℒ ⊆ phaseMatrixAct S.1 '' (Set.univ ×ˢ Λ)) :
    ¬ IsUniquenessPair g ℒ := by
  by_cases hg : g = 0
  · subst hg; exact not_isUniquenessPair_zero ℒ
  · have hRg : Gabor.euclidReflectLp g ≠ 0 := fun h0 ↦
      hg (Gabor.euclidReflectLp.injective (h0.trans (map_zero _).symm))
    obtain ⟨⟨c, hc_fin, hc_nc⟩, -⟩ :=
      nonempty_and_isInfiniteDimCone_finitelySupported_nonCollinear hd
        (isEuclidLattice_reciprocalLattice hΛ)
    rw [← exists_partner_iff_not_isUniquenessPair]
    refine ⟨metaplecticSeries S (reciprocalLattice Λ) (Gabor.euclidReflectLp g) c,
      metaplecticConjSeries S (reciprocalLattice Λ) (Gabor.euclidReflectLp g) c, fun z hz ↦ ?_,
      (not_lpPhaseEquiv_metaplecticSeries_iff_of_finitelySupported S (reciprocalLattice Λ) hRg
        hc_fin).mpr hc_nc⟩
    refine norm_stft_metaplecticSeries_eq_of_finitelySupported g S (reciprocalLattice Λ) hc_fin ?_
    rw [reciprocalLattice_reciprocalLattice hΛ]
    exact hℒ hz

/-- Discretization barrier on semi-discrete symplectic sets `ℒ = S(ℝ^d × Λ)`: `(g, S(ℝ^d × Λ))`
is never a uniqueness pair for `0 < d`. -/
theorem not_isUniquenessPair_symplectic_univ_prod (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (S : Matrix.symplecticGroup (Fin d) ℝ) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) :
    ¬ IsUniquenessPair g (phaseMatrixAct S.1 '' (Set.univ ×ˢ Λ)) :=
  not_isUniquenessPair_subset_symplectic_univ_prod hd g S hΛ Subset.rfl

/-- Existence of phase-inequivalent signals with identical spectrogram on `S(ℝ^d × Λ)` (`0 < d`). -/
theorem exists_spectrogram_eq_not_lpPhaseEquiv_symplectic_univ_prod (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (S : Matrix.symplecticGroup (Fin d) ℝ) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) :
    ∃ f₁ f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ z ∈ phaseMatrixAct S.1 '' (Set.univ ×ˢ Λ),
        ‖Gabor.euclidStft g f₁ z.1 z.2‖ = ‖Gabor.euclidStft g f₂ z.1 z.2‖) ∧
      ¬ Gabor.LpPhaseEquiv f₁ f₂ :=
  (exists_partner_iff_not_isUniquenessPair g _).mpr
    (not_isUniquenessPair_symplectic_univ_prod hd g S hΛ)

/-- Discretization barrier on symplectic-block-diagonal factorizable lattices
`ℒ = (S * diag(A, B)) ℤ^{2d}` (`0 < d`): `(g, ℒ)` is never a uniqueness pair. -/
theorem not_isUniquenessPair_symplecticFactorizable (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : IsSymplecticFactorizableLattice ℒ) :
    ¬ IsUniquenessPair g ℒ := by
  obtain ⟨S, A, B, rfl⟩ := hℒ
  exact not_isUniquenessPair_subset_symplectic_univ_prod hd g S (isEuclidLattice_matrixLattice B)
    (phaseLattice_symplectic_mul_blockDiagGL_subset S A B)

/-- Existence of phase-inequivalent signals with identical spectrogram on any
symplectic-block-diagonal factorizable lattice `ℒ` (`0 < d`). -/
theorem exists_spectrogram_eq_not_lpPhaseEquiv_symplecticFactorizable (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : IsSymplecticFactorizableLattice ℒ) :
    ∃ f₁ f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ z ∈ ℒ, ‖Gabor.euclidStft g f₁ z.1 z.2‖ = ‖Gabor.euclidStft g f₂ z.1 z.2‖) ∧
      ¬ Gabor.LpPhaseEquiv f₁ f₂ :=
  (exists_partner_iff_not_isUniquenessPair g ℒ).mpr
    (not_isUniquenessPair_symplecticFactorizable hd g hℒ)

/-- Combined disjunction form of the multivariate discretization barrier: `(g, ℒ)` is never a
uniqueness pair when either `ℒ = S(ℝ^d × Λ)` or `ℒ` is symplectic-block-diagonal factorizable. -/
theorem not_isUniquenessPair_of_semidiscrete_or_factorizable (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : (∃ (S : Matrix.symplecticGroup (Fin d) ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d))),
        IsEuclidLattice Λ ∧ ℒ = phaseMatrixAct S.1 '' (Set.univ ×ˢ Λ)) ∨
      IsSymplecticFactorizableLattice ℒ) :
    ¬ IsUniquenessPair g ℒ := by
  rcases hℒ with ⟨S, Λ, hΛ, rfl⟩ | hfac
  · exact not_isUniquenessPair_symplectic_univ_prod hd g S hΛ
  · exact not_isUniquenessPair_symplecticFactorizable hd g hfac

/-- Combined disjunction form of the introductory non-uniqueness theorem (`\label{thm:start1}`). -/
theorem exists_spectrogram_eq_not_lpPhaseEquiv_of_semidiscrete_or_factorizable (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : (∃ (S : Matrix.symplecticGroup (Fin d) ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d))),
        IsEuclidLattice Λ ∧ ℒ = phaseMatrixAct S.1 '' (Set.univ ×ˢ Λ)) ∨
      IsSymplecticFactorizableLattice ℒ) :
    ∃ f₁ f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ z ∈ ℒ, ‖Gabor.euclidStft g f₁ z.1 z.2‖ = ‖Gabor.euclidStft g f₂ z.1 z.2‖) ∧
      ¬ Gabor.LpPhaseEquiv f₁ f₂ :=
  (exists_partner_iff_not_isUniquenessPair g ℒ).mpr
    (not_isUniquenessPair_of_semidiscrete_or_factorizable hd g hℒ)

end DiscretizationBarrier

/-! ### 3. Contrast with ordinary STFT sampling: Walnut's Gabor frame theorem -/

section WalnutContrast

variable {d : ℕ}

/-- If the Gabor system `{M_ω T_x g : (x, ω) ∈ ℒ}` is a Hilbert frame for `L²(ℝ^d, ℂ)`, then
ordinary (phased) STFT samples on `ℒ` uniquely determine every `f ∈ L²(ℝ^d, ℂ)`. -/
theorem stft_injective_of_isHilbertFrame
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hframe : InnerProductSpace.IsHilbertFrame ℂ
      (fun z : ↥ℒ ↦ Gabor.euclidTimeFreqShiftLp z.1.1 z.1.2 g) A B)
    {f₁ f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (heq : ∀ z ∈ ℒ, Gabor.euclidStft g f₁ z.1 z.2 = Gabor.euclidStft g f₂ z.1 z.2) :
    f₁ = f₂ := by
  refine sub_eq_zero.mp (hframe.eq_zero_of_forall_inner_eq_zero fun z ↦ ?_)
  rw [inner_sub_right, ← Gabor.euclidStft_apply, ← Gabor.euclidStft_apply, heq z.1 z.2, sub_self]

/-- Walnut's multidimensional Gabor frame theorem on `scaledIntPhaseLattice d α β = α ℤ^d × β ℤ^d`:
for `g ∈ W(ℝ^d)`, `α > 0`, `a > 0`, and `a ≤ ∑_{k ∈ ℤ^d} |g(x - α k)|² ≤ b` a.e., there exists
`β₀ > 0` such that for every `0 < β ≤ β₀`, `{M_ω T_x g : (x, ω) ∈ α ℤ^d × β ℤ^d}` is a Hilbert
frame (and hence phased STFT samples on `α ℤ^d × β ℤ^d` uniquely determine every `f ∈ L²(ℝ^d)`). -/
theorem exists_gaborFrame_scaledIntPhaseLattice_of_memEuclidWienerSpace
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : Gabor.MemEuclidWienerSpace g)
    {α a b : ℝ} (hα : 0 < α) (ha : 0 < a)
    (hbounds : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      a ≤ (∑' k : Fin d → ℤ, ‖g (x - α • intEuclidVec k)‖ ^ 2) ∧
        (∑' k : Fin d → ℤ, ‖g (x - α • intEuclidVec k)‖ ^ 2) ≤ b) :
    ∃ β₀ > 0, ∀ β : ℝ, 0 < β → β ≤ β₀ →
      (∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
        (fun z : ↥(scaledIntPhaseLattice d α β) ↦
          Gabor.euclidTimeFreqShiftLp z.1.1 z.1.2 (hg.memLp_two.toLp g)) A B) ∧
      ∀ f₁ f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        (∀ z ∈ scaledIntPhaseLattice d α β,
          Gabor.euclidStft (hg.memLp_two.toLp g) f₁ z.1 z.2 =
            Gabor.euclidStft (hg.memLp_two.toLp g) f₂ z.1 z.2) → f₁ = f₂ := by
  have hint : (@intEuclidVec d) = @Gabor.euclidIntVec d := funext fun z ↦ by ext i; simp
  have hbounds' : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      a ≤ (∑' k : Fin d → ℤ, ‖g (x - α • Gabor.euclidIntVec k)‖ ^ 2) ∧
        (∑' k : Fin d → ℤ, ‖g (x - α • Gabor.euclidIntVec k)‖ ^ 2) ≤ b := by
    simpa only [← hint] using hbounds
  obtain ⟨β₀, hβ₀, hframe⟩ := Gabor.exists_gaborSetFrame_of_memEuclidWienerSpace hg hα ha hbounds'
  refine ⟨β₀, hβ₀, fun β hβ hβle ↦ ?_⟩
  have hset : {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      (∃ k : Fin d → ℤ, z.1 = α • Gabor.euclidIntVec k) ∧
        (∃ m : Fin d → ℤ, z.2 = β • Gabor.euclidIntVec m)} = scaledIntPhaseLattice d α β := by
    ext ⟨x, ω⟩
    simp [scaledIntPhaseLattice_def, mem_scaledIntLattice_iff, hint]
  obtain ⟨A, B, hf⟩ := hframe β hβ hβle
  rw [hset] at hf
  exact ⟨⟨A, B, hf⟩, fun f₁ f₂ heq ↦ stft_injective_of_isHilbertFrame hf heq⟩

end WalnutContrast

/-! ### 4. Classical time-frequency lattice barriers (symplectic, rectangular, separable) -/

section ClassicalLattices

variable {d : ℕ}

/-- Symplectic phase-space lattices `ℒ = α S ℤ^{2d}` (`α > 0`, `S ∈ Sp_{2d}(ℝ)`) never form a
uniqueness pair (`0 < d`). -/
theorem not_isUniquenessPair_symplecticPhaseLattice (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : IsSymplecticPhaseLattice ℒ) :
    ¬ IsUniquenessPair g ℒ :=
  not_isUniquenessPair_symplecticFactorizable hd g hℒ.isSymplecticFactorizableLattice

/-- Existence of phase-inequivalent partners on any symplectic phase-space lattice (`0 < d`). -/
theorem exists_spectrogram_eq_not_lpPhaseEquiv_symplecticPhaseLattice (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : IsSymplecticPhaseLattice ℒ) :
    ∃ f₁ f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ z ∈ ℒ, ‖Gabor.euclidStft g f₁ z.1 z.2‖ = ‖Gabor.euclidStft g f₂ z.1 z.2‖) ∧
      ¬ Gabor.LpPhaseEquiv f₁ f₂ :=
  exists_spectrogram_eq_not_lpPhaseEquiv_symplecticFactorizable hd g
    hℒ.isSymplecticFactorizableLattice

/-- Rectangular phase-space lattices `ℒ = diag(δ) ℤ^{2d}` never form a uniqueness pair (`0 < d`). -/
theorem not_isUniquenessPair_rectangularPhaseLattice (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : IsRectangularPhaseLattice ℒ) :
    ¬ IsUniquenessPair g ℒ :=
  not_isUniquenessPair_symplecticFactorizable hd g hℒ.isSymplecticFactorizableLattice

/-- Existence of phase-inequivalent partners on any rectangular phase-space lattice (`0 < d`). -/
theorem exists_spectrogram_eq_not_lpPhaseEquiv_rectangularPhaseLattice (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : IsRectangularPhaseLattice ℒ) :
    ∃ f₁ f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ z ∈ ℒ, ‖Gabor.euclidStft g f₁ z.1 z.2‖ = ‖Gabor.euclidStft g f₂ z.1 z.2‖) ∧
      ¬ Gabor.LpPhaseEquiv f₁ f₂ :=
  exists_spectrogram_eq_not_lpPhaseEquiv_symplecticFactorizable hd g
    hℒ.isSymplecticFactorizableLattice

/-- Separable phase-space lattices `ℒ = 𝒜 × ℬ` never form a uniqueness pair (`0 < d`). -/
theorem not_isUniquenessPair_separablePhaseLattice (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : IsSeparablePhaseLattice ℒ) :
    ¬ IsUniquenessPair g ℒ :=
  not_isUniquenessPair_symplecticFactorizable hd g hℒ.isSymplecticFactorizableLattice

/-- Existence of phase-inequivalent partners on any separable phase-space lattice (`0 < d`). -/
theorem exists_spectrogram_eq_not_lpPhaseEquiv_separablePhaseLattice (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : IsSeparablePhaseLattice ℒ) :
    ∃ f₁ f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ z ∈ ℒ, ‖Gabor.euclidStft g f₁ z.1 z.2‖ = ‖Gabor.euclidStft g f₂ z.1 z.2‖) ∧
      ¬ Gabor.LpPhaseEquiv f₁ f₂ :=
  exists_spectrogram_eq_not_lpPhaseEquiv_symplecticFactorizable hd g
    hℒ.isSymplecticFactorizableLattice

/-- Scaled integer product lattices `α ℤ^d × β ℤ^d` (`α ≠ 0`, `β ≠ 0`) never form a uniqueness
pair (`0 < d`). -/
theorem not_isUniquenessPair_scaledIntPhaseLattice (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ¬ IsUniquenessPair g (scaledIntPhaseLattice d α β) :=
  not_isUniquenessPair_separablePhaseLattice hd g
    (isSeparablePhaseLattice_scaledIntPhaseLattice d hα hβ)

/-- Existence of phase-inequivalent partners on `α ℤ^d × β ℤ^d` (`α ≠ 0`, `β ≠ 0`, `0 < d`). -/
theorem exists_spectrogram_eq_not_lpPhaseEquiv_scaledIntPhaseLattice (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ f₁ f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ z ∈ scaledIntPhaseLattice d α β,
        ‖Gabor.euclidStft g f₁ z.1 z.2‖ = ‖Gabor.euclidStft g f₂ z.1 z.2‖) ∧
      ¬ Gabor.LpPhaseEquiv f₁ f₂ :=
  exists_spectrogram_eq_not_lpPhaseEquiv_separablePhaseLattice hd g
    (isSeparablePhaseLattice_scaledIntPhaseLattice d hα hβ)

/-- In dimension `d = 1`, no full planar lattice `L ℤ^2` (`L ∈ GL_2(ℝ)`) ever forms a uniqueness
pair with any window `g ∈ L²(ℝ)`. -/
theorem not_isUniquenessPair_phaseLattice_fin_one
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    (L : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℝ) :
    ¬ IsUniquenessPair g (phaseLattice L) :=
  not_isUniquenessPair_symplecticPhaseLattice Nat.one_pos g
    (isSymplecticPhaseLattice_phaseLattice_fin_one L)

/-- Four-way corollary: `(g, ℒ)` is never a uniqueness pair if `ℒ` is symplectic, rectangular,
separable, or of the form `α ℤ^d × β ℤ^d` (`α, β ≠ 0`). -/
theorem not_isUniquenessPair_of_classical_lattice (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : IsSymplecticPhaseLattice ℒ ∨ IsRectangularPhaseLattice ℒ ∨
      IsSeparablePhaseLattice ℒ ∨
      ∃ α β : ℝ, α ≠ 0 ∧ β ≠ 0 ∧ ℒ = scaledIntPhaseLattice d α β) :
    ¬ IsUniquenessPair g ℒ := by
  rcases hℒ with hsymp | hrect | hsep | ⟨α, β, hα, hβ, rfl⟩
  · exact not_isUniquenessPair_symplecticPhaseLattice hd g hsymp
  · exact not_isUniquenessPair_rectangularPhaseLattice hd g hrect
  · exact not_isUniquenessPair_separablePhaseLattice hd g hsep
  · exact not_isUniquenessPair_scaledIntPhaseLattice hd g hα hβ

/-- Four-way introductory theorem (`\label{thm:start2}`): existence of phase-inequivalent signals
with identical spectrogram on any symplectic, rectangular, separable, or `α ℤ^d × β ℤ^d` lattice. -/
theorem exists_spectrogram_eq_not_lpPhaseEquiv_of_classical_lattice (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : IsSymplecticPhaseLattice ℒ ∨ IsRectangularPhaseLattice ℒ ∨
      IsSeparablePhaseLattice ℒ ∨
      ∃ α β : ℝ, α ≠ 0 ∧ β ≠ 0 ∧ ℒ = scaledIntPhaseLattice d α β) :
    ∃ f₁ f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ z ∈ ℒ, ‖Gabor.euclidStft g f₁ z.1 z.2‖ = ‖Gabor.euclidStft g f₂ z.1 z.2‖) ∧
      ¬ Gabor.LpPhaseEquiv f₁ f₂ :=
  (exists_partner_iff_not_isUniquenessPair g ℒ).mpr
    (not_isUniquenessPair_of_classical_lattice hd g hℒ)

/-- Phased-vs.-phaseless contrast on `α ℤ^d × β ℤ^d` (`0 < d`): under Walnut's Wiener-space
condition, for `0 < β ≤ β₀` the Gabor system is a Hilbert frame (uniqueness with phase), yet
`(toLp g, α ℤ^d × β ℤ^d)` is never a phaseless uniqueness pair. -/
theorem gaborFrame_but_not_isUniquenessPair_scaledIntPhaseLattice (hd : 0 < d)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : Gabor.MemEuclidWienerSpace g)
    {α a b : ℝ} (hα : 0 < α) (ha : 0 < a)
    (hbounds : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      a ≤ (∑' k : Fin d → ℤ, ‖g (x - α • intEuclidVec k)‖ ^ 2) ∧
        (∑' k : Fin d → ℤ, ‖g (x - α • intEuclidVec k)‖ ^ 2) ≤ b) :
    ∃ β₀ > 0, ∀ β : ℝ, 0 < β → β ≤ β₀ →
      (∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
        (fun z : ↥(scaledIntPhaseLattice d α β) ↦
          Gabor.euclidTimeFreqShiftLp z.1.1 z.1.2 (hg.memLp_two.toLp g)) A B) ∧
      ¬ IsUniquenessPair (hg.memLp_two.toLp g) (scaledIntPhaseLattice d α β) := by
  obtain ⟨β₀, hβ₀, hwalnut⟩ :=
    exists_gaborFrame_scaledIntPhaseLattice_of_memEuclidWienerSpace hg hα ha hbounds
  exact ⟨β₀, hβ₀, fun β hβ hβle ↦ ⟨(hwalnut β hβ hβle).1,
    not_isUniquenessPair_scaledIntPhaseLattice hd (hg.memLp_two.toLp g) hα.ne' hβ.ne'⟩⟩

end ClassicalLattices

/-! ### 5. Shifted lattices `p +ᵥ ℒ` -/

section ShiftedLattices

variable {d : ℕ}

/-- Phase-shifted STFT covariance (`\eqref{covvv}`):
`V_g u (a + x, b + ω) = exp(-2πi ⟪a, ω⟫_ℝ) * V_g (T_{-a} M_{-b} u) (x, ω)`. -/
theorem stft_add_phase (g u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (a b x ω : EuclideanSpace ℝ (Fin d)) :
    Gabor.euclidStft g u (a + x) (b + ω) =
      Complex.exp (-2 * Real.pi * Complex.I * (⟪a, ω⟫_ℝ : ℂ)) *
        Gabor.euclidStft g (Gabor.euclidTranslateLp (-a) (Gabor.euclidModulateLp (-b) u)) x ω := by
  rw [stft_translate_modulate, sub_neg_eq_add, sub_neg_eq_add, add_comm x a, add_comm ω b,
    ← mul_assoc, ← Complex.exp_add]
  have hexp : -2 * (Real.pi : ℂ) * Complex.I * (⟪a, ω⟫_ℝ : ℂ) +
      -2 * Real.pi * Complex.I * (⟪-a, ω⟫_ℝ : ℂ) = 0 := by
    rw [inner_neg_left]; push_cast; ring
  rw [hexp, Complex.exp_zero, one_mul]

private lemma norm_stft_modulate_translate_add
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (a b x ω : EuclideanSpace ℝ (Fin d)) :
    ‖Gabor.euclidStft g (Gabor.euclidModulateLp b (Gabor.euclidTranslateLp a f))
        (a + x) (b + ω)‖ =
      ‖Gabor.euclidStft g f x ω‖ := by
  rw [stft_add_phase, ← Gabor.euclidModulateLp_add, neg_add_cancel, Gabor.euclidModulateLp_zero,
    ← Gabor.euclidTranslateLp_add, neg_add_cancel, Gabor.euclidTranslateLp_zero, norm_mul,
    show -2 * (Real.pi : ℂ) * Complex.I * (⟪a, ω⟫_ℝ : ℂ) =
      ((-2 * Real.pi * ⟪a, ω⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma lpPhaseEquiv_linearIsometryEquiv_iff
    (U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f₁ f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Gabor.LpPhaseEquiv (U f₁) (U f₂) ↔ Gabor.LpPhaseEquiv f₁ f₂ := by
  rw [Gabor.lpPhaseEquiv_iff, Gabor.lpPhaseEquiv_iff]
  exact exists_congr fun θ ↦
    ⟨fun h ↦ U.injective (h.trans (map_smul U _ f₂).symm), fun h ↦ by rw [h, map_smul]⟩

/-- Shift invariance of uniqueness pairs: `(g, p +ᵥ ℒ)` is a uniqueness pair if and only if
`(g, ℒ)` is a uniqueness pair. -/
theorem isUniquenessPair_vadd_iff
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsUniquenessPair g (p +ᵥ ℒ) ↔ IsUniquenessPair g ℒ := by
  have hfwd : ∀ (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (S_set : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
      IsUniquenessPair g (q +ᵥ S_set) → IsUniquenessPair g S_set := by
    intro ⟨a, b⟩ S_set hq
    rw [isUniquenessPair_iff] at hq ⊢
    intro f₁ f₂ heq
    let U := (Gabor.euclidTranslateLp a).trans (Gabor.euclidModulateLp b)
    refine (lpPhaseEquiv_linearIsometryEquiv_iff U f₁ f₂).mp (hq (U f₁) (U f₂) ?_)
    rintro _ ⟨⟨x, ω⟩, hz, rfl⟩
    simp only [U, LinearIsometryEquiv.trans_apply, vadd_eq_add, Prod.fst_add, Prod.snd_add,
      norm_stft_modulate_translate_add]
    exact heq (x, ω) hz
  exact ⟨hfwd p ℒ, fun h ↦ hfwd (-p) (p +ᵥ ℒ) (by rwa [neg_vadd_vadd])⟩

/-- Shifted semi-discrete symplectic sets `p +ᵥ S(ℝ^d × Λ)` never form a uniqueness pair
(`0 < d`). -/
theorem not_isUniquenessPair_vadd_symplectic_univ_prod (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (S : Matrix.symplecticGroup (Fin d) ℝ) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) :
    ¬ IsUniquenessPair g (p +ᵥ (phaseMatrixAct S.1 '' (Set.univ ×ˢ Λ))) := by
  rw [isUniquenessPair_vadd_iff]
  exact not_isUniquenessPair_symplectic_univ_prod hd g S hΛ

/-- Shifted symplectic-block-diagonal factorizable lattices `p +ᵥ ℒ` never form a uniqueness pair
(`0 < d`). -/
theorem not_isUniquenessPair_vadd_symplecticFactorizable (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : IsSymplecticFactorizableLattice ℒ) :
    ¬ IsUniquenessPair g (p +ᵥ ℒ) := by
  rw [isUniquenessPair_vadd_iff]
  exact not_isUniquenessPair_symplecticFactorizable hd g hℒ

/-- Existence of phase-inequivalent partners on any shifted factorizable lattice `p +ᵥ ℒ`
(`0 < d`). -/
theorem exists_spectrogram_eq_not_lpPhaseEquiv_vadd_symplecticFactorizable (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : IsSymplecticFactorizableLattice ℒ) :
    ∃ h₁ h₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ y ∈ p +ᵥ ℒ, ‖Gabor.euclidStft g h₁ y.1 y.2‖ = ‖Gabor.euclidStft g h₂ y.1 y.2‖) ∧
      ¬ Gabor.LpPhaseEquiv h₁ h₂ :=
  (exists_partner_iff_not_isUniquenessPair g (p +ᵥ ℒ)).mpr
    (not_isUniquenessPair_vadd_symplecticFactorizable hd g p hℒ)

end ShiftedLattices

/-! ### 6. Infinite-dimensional cones inside `𝒩(g, ℒ)` -/

section ComplexCounterexampleCone

variable {d : ℕ}

/-- Explicit counterexample cone
`C = {∑_{λ ∈ Λ^*} c_λ T_λ^S R g : c ∈ c₀₀(Λ^*) ∩ ℓ²_𝒪(Λ^*)}` inside `𝒱_{Λ^*}^S(R g)`. -/
def complexCounterexampleCone
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (S : Matrix.symplecticGroup (Fin d) ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  (fun c : lp (fun _ : ↥(reciprocalLattice Λ) ↦ ℂ) 2 ↦
    metaplecticSeries S (reciprocalLattice Λ) (Gabor.euclidReflectLp g) c) ''
      (finitelySupportedSeqSet (reciprocalLattice Λ) ∩ nonCollinearSeqSet (reciprocalLattice Λ))

theorem complexCounterexampleCone_def
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (S : Matrix.symplecticGroup (Fin d) ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    complexCounterexampleCone g S Λ =
      (fun c : lp (fun _ : ↥(reciprocalLattice Λ) ↦ ℂ) 2 ↦
        metaplecticSeries S (reciprocalLattice Λ) (Gabor.euclidReflectLp g) c) ''
          (finitelySupportedSeqSet (reciprocalLattice Λ) ∩
            nonCollinearSeqSet (reciprocalLattice Λ)) := by rfl

@[simp, grind =] theorem mem_complexCounterexampleCone_iff
    {g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {S : Matrix.symplecticGroup (Fin d) ℝ} {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    f ∈ complexCounterexampleCone g S Λ ↔
      ∃ c ∈ finitelySupportedSeqSet (reciprocalLattice Λ) ∩
          nonCollinearSeqSet (reciprocalLattice Λ),
        metaplecticSeries S (reciprocalLattice Λ) (Gabor.euclidReflectLp g) c = f := by rfl

/-- Every element of `complexCounterexampleCone g S Λ` lies in
`metaplecticShiftInvariantSpace S (reciprocalLattice Λ) (Gabor.euclidReflectLp g)`. -/
theorem complexCounterexampleCone_subset_metaplecticShiftInvariantSpace
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (S : Matrix.symplecticGroup (Fin d) ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    complexCounterexampleCone g S Λ ⊆
      (metaplecticShiftInvariantSpace S (reciprocalLattice Λ) (Gabor.euclidReflectLp g) :
        Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
  rintro _ ⟨c, ⟨hc_fin, -⟩, rfl⟩
  exact metaplecticSeries_mem_metaplecticShiftInvariantSpace_of_finitelySupported S
    (Gabor.euclidReflectLp g) hc_fin

/-- Conjugation invariance: for every `c ∈ c₀₀(Λ^*) ∩ ℓ²_𝒪(Λ^*)`, its companion `f_×` also lies
in `complexCounterexampleCone g S Λ`. -/
theorem metaplecticConjSeries_mem_complexCounterexampleCone
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (S : Matrix.symplecticGroup (Fin d) ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d)))
    {c : lp (fun _ : ↥(reciprocalLattice Λ) ↦ ℂ) 2}
    (hc : c ∈ finitelySupportedSeqSet (reciprocalLattice Λ) ∩
      nonCollinearSeqSet (reciprocalLattice Λ)) :
    metaplecticConjSeries S (reciprocalLattice Λ) (Gabor.euclidReflectLp g) c ∈
      complexCounterexampleCone g S Λ := by
  rw [metaplecticConjSeries_eq_metaplecticSeries_lpConj]
  exact ⟨lpConj c, ⟨lpConj_mem_finitelySupportedSeqSet_iff.mpr hc.1,
    lpConj_mem_nonCollinearSeqSet_iff.mpr hc.2⟩, rfl⟩

/-- Errata counterexample at `g = 0`: `complexCounterexampleCone 0 S Λ ⊆ {0}`, so it is contained
in the `0`-dimensional subspace `⊥` and is never an infinite-dimensional cone. -/
theorem not_isInfiniteDimCone_complexCounterexampleCone_zero
    (S : Matrix.symplecticGroup (Fin d) ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    ¬ IsInfiniteDimCone ℂ (complexCounterexampleCone 0 S Λ) := by
  rw [isInfiniteDimCone_iff]
  rintro ⟨-, hinf⟩
  refine hinf ⊥ (inferInstance : Module.Finite ℂ (⊥ : Submodule ℂ _)) ?_
  rintro _ ⟨c, -, rfl⟩
  simp

/-- Concrete `d = 1` counterexample on the Euclidean lattice `ℤ ⊆ ℝ¹` showing that the unguarded
explicit cone `complexCounterexampleCone g S Λ` fails to be infinite-dimensional at `g = 0`. -/
theorem exists_counterexample_complexCounterexampleCone_zero :
    ∃ (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))))
      (S : Matrix.symplecticGroup (Fin 1) ℝ)
      (Λ : Set (EuclideanSpace ℝ (Fin 1)))
      (ℒ : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
      IsEuclidLattice Λ ∧ ℒ ⊆ phaseMatrixAct S.1 '' (Set.univ ×ˢ Λ) ∧
        ¬ IsInfiniteDimCone ℂ (complexCounterexampleCone g S Λ) :=
  ⟨0, 1, scaledIntLattice 1 1,
    phaseMatrixAct (1 : Matrix.symplecticGroup (Fin 1) ℝ).1 '' (Set.univ ×ˢ scaledIntLattice 1 1),
    isEuclidLattice_scaledIntLattice 1 one_ne_zero, Subset.rfl,
    not_isInfiniteDimCone_complexCounterexampleCone_zero 1 (scaledIntLattice 1 1)⟩

/-- Repaired explicit complex cone theorem: for `0 < d`, `g ≠ 0`, `hΛ : IsEuclidLattice Λ`, and
`ℒ ⊆ S(ℝ^d × Λ)`, `complexCounterexampleCone g S Λ` is an infinite-dimensional complex cone
contained in `nonUniquenessClass g ℒ`. -/
theorem isInfiniteDimCone_complexCounterexampleCone_and_subset (hd : 0 < d)
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hg : g ≠ 0)
    (S : Matrix.symplecticGroup (Fin d) ℝ) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ)
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : ℒ ⊆ phaseMatrixAct S.1 '' (Set.univ ×ˢ Λ)) :
    IsInfiniteDimCone ℂ (complexCounterexampleCone g S Λ) ∧
      complexCounterexampleCone g S Λ ⊆ nonUniquenessClass g ℒ := by
  have hRg : Gabor.euclidReflectLp g ≠ 0 := fun h0 ↦
    hg (Gabor.euclidReflectLp.injective (h0.trans (map_zero _).symm))
  refine ⟨isInfiniteDimCone_complex_image_metaplecticSeries S (reciprocalLattice Λ) hRg
    Set.inter_subset_left
    (nonempty_and_isInfiniteDimCone_finitelySupported_nonCollinear hd
      (isEuclidLattice_reciprocalLattice hΛ)).2, ?_⟩
  rintro _ ⟨c, ⟨hc_fin, hc_nc⟩, rfl⟩
  refine ⟨metaplecticConjSeries S (reciprocalLattice Λ) (Gabor.euclidReflectLp g) c,
    fun hpe ↦ ((not_lpPhaseEquiv_metaplecticSeries_iff_of_finitelySupported S
      (reciprocalLattice Λ) hRg hc_fin).mpr hc_nc) hpe.symm, fun z hz ↦ ?_⟩
  refine norm_stft_metaplecticSeries_eq_of_finitelySupported g S (reciprocalLattice Λ) hc_fin ?_
  rw [reciprocalLattice_reciprocalLattice hΛ]
  exact hℒ hz

/-- Unconditional complex cone theorem (`\label{thm:complex_cone}`): for `0 < d`, **arbitrary**
`g ∈ L²(ℝ^d)` (including `g = 0`), any `S ∈ Sp_{2d}(ℝ)`, any Euclidean lattice `Λ ⊆ ℝ^d`, and any
`ℒ ⊆ S(ℝ^d × Λ)`, `nonUniquenessClass g ℒ` contains an infinite-dimensional complex cone. -/
theorem exists_isInfiniteDimCone_subset_nonUniquenessClass (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (S : Matrix.symplecticGroup (Fin d) ℝ) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ)
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : ℒ ⊆ phaseMatrixAct S.1 '' (Set.univ ×ˢ Λ)) :
    ∃ C : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      IsInfiniteDimCone ℂ C ∧ C ⊆ nonUniquenessClass g ℒ := by
  by_cases hg : g = 0
  · subst hg
    refine ⟨complexCounterexampleCone (unitCubeIndicatorLp d) S Λ,
      (isInfiniteDimCone_complexCounterexampleCone_and_subset hd (unitCubeIndicatorLp_ne_zero d)
        S hΛ Subset.rfl).1, ?_⟩
    rw [nonUniquenessClass_zero]
    exact Set.subset_univ _
  · exact ⟨complexCounterexampleCone g S Λ,
      (isInfiniteDimCone_complexCounterexampleCone_and_subset hd hg S hΛ hℒ).1,
      (isInfiniteDimCone_complexCounterexampleCone_and_subset hd hg S hΛ hℒ).2⟩

/-- Infinite-dimensional complex cone inside `nonUniquenessClass g ℒ` for every
symplectic-block-diagonal factorizable lattice `ℒ` (`0 < d`, arbitrary `g ∈ L²(ℝ^d)`). -/
theorem exists_isInfiniteDimCone_subset_nonUniquenessClass_symplecticFactorizable (hd : 0 < d)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : IsSymplecticFactorizableLattice ℒ) :
    ∃ C : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      IsInfiniteDimCone ℂ C ∧ C ⊆ nonUniquenessClass g ℒ := by
  obtain ⟨S, A, B, rfl⟩ := hℒ
  exact exists_isInfiniteDimCone_subset_nonUniquenessClass hd g S
    (isEuclidLattice_matrixLattice B) (phaseLattice_symplectic_mul_blockDiagGL_subset S A B)

end ComplexCounterexampleCone

end Papers.arxiv_2207_05628
