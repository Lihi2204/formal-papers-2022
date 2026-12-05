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

public import PaperLib.Analysis.Gabor.Multidim.Metaplectic
public import Papers.arxiv_2207_05628.SequenceCones
public import Papers.arxiv_2207_05628.TranslateIndependence

/-!
# Metaplectic Shift-Invariant Spaces, Spectrogram Equalities, and Phase Non-Equivalence

This module formalizes short-time Fourier transform (STFT) and metaplectic covariance properties,
metaplectic `S`-shifts and `(S, Λ)`-shift-invariant subspaces of `L²(ℝ^d)`, the Bessel synthesis
criterion via dual-lattice periodization, spectrogram equalities between `f` and its
conjugate-coefficient companion `f_×` on `S(ℝ^d × Λ^*)`, `S T ℤ^{2d}`, and arbitrary planar
lattices in `ℝ^2` (`d = 1`), the non-equivalence characterization `f ≁ f_× ↔ c ∈ ℓ²_𝒪(Λ)`,
finite-support synthesis injectivity and cone transfer, and sampled STFT uniqueness pairs under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2207.05628».gabor_euclidMatrixAct_eq`, `gabor_euclidPhaseAct_eq`,
  `gabor_symplecticBlockDiag_eq`, `stft_uniformContinuous`, `stft_translate_modulate`,
  `norm_stftLp`, `stftCLM`, `conj_fourierTransform_eq`, `fourierTransform_reflect_eq`,
  `fourierTransform_translate_eq`, `reflect_translate_eq`: carrier bridges and STFT/Fourier laws.
* `Papers.«arxiv-2207.05628».coeFn_metaplecticOp_symplecticBlockDiagMatrix`,
  `stft_phaseMatrixAct_symplectic`, `norm_stft_phaseMatrixAct_symplectic`,
  `metaplecticOp_symm_reflect_eq`, `exists_sign_metaplecticOp_symm_reflect`: block-diagonal
  metaplectic formula, symplectic STFT interaction, and reflection commutation.
* `Papers.«arxiv-2207.05628».metaplecticTranslate`, `metaplecticShiftInvariantSpace`,
  `exists_pos_isBesselFamily_metaplecticTranslate_matrixLattice`,
  `exists_pos_isBesselFamily_metaplecticTranslate`: `(S, Λ)`-shifts, `𝒱_Λ^S(φ)`, and Bessel bounds.
* `Papers.«arxiv-2207.05628».metaplecticSeries`, `metaplecticConjSeries`,
  `norm_stft_metaplecticSeries_eq_of_finitelySupported`,
  `norm_stft_metaplecticSeries_eq_of_periodization_memLp_top`,
  `norm_stft_metaplecticSeries_eq_on_symplectic_blockDiag_finitelySupported`,
  `norm_stft_metaplecticSeries_eq_on_symplectic_blockDiag_periodization`,
  `norm_stft_metaplecticSeries_eq_fin_one_finitelySupported`,
  `norm_stft_metaplecticSeries_eq_fin_one_periodization`: `f_×` and spectrogram equalities.
* `Papers.«arxiv-2207.05628».not_lpPhaseEquiv_metaplecticSeries_iff_of_finitelySupported`,
  `not_lpPhaseEquiv_metaplecticSeries_iff_of_periodization_bounds`,
  `metaplecticSeries_injOn_finitelySupported`, `IsUniquenessPair`: `f ≁ f_×` and uniqueness pairs.

## Source correspondence

Corresponds to `arXiv:2207.05628` (`main.tex`): Section 2.1
(`\label{lma:stft_properties}`), Section 2.2 (`\label{sec:symplectic_geometry}`,
`\label{lma:block_diag_representation}`, `\label{lma:interaction_property}`), Section 2.4
(`\label{cor:besselCorollary}`), Section 3.1 (`\label{sec:spec}`, `\label{thm:equalSpectrograms}`,
`\label{cor:ST}`, `\label{cor:1d_lattice}`, `\eqref{R_commuting}`), Section 3.2
(`\label{thm:nonEquivalence}`), and Section 3.3 (`\label{sec:implications}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2207_05628

open MeasureTheory Filter Topology Set Module Matrix
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ComplexConjugate

/-! ### 1. Matrix and phase-space bridges with `Gabor` -/

section Bridges

variable {d : ℕ}

/-- Identification of `Gabor.euclidMatrixAct` with `euclidMatrixAct`. -/
theorem gabor_euclidMatrixAct_eq (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Gabor.euclidMatrixAct A x = euclidMatrixAct A x := rfl

/-- Identification of `Gabor.euclidPhaseAct` with `phaseMatrixAct`. -/
theorem gabor_euclidPhaseAct_eq (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Gabor.euclidPhaseAct M p = phaseMatrixAct M p := rfl

/-- Identification of `Gabor.symplecticBlockDiag` with `symplecticBlockDiagMatrix`. -/
theorem gabor_symplecticBlockDiag_eq (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Gabor.symplecticBlockDiag A = symplecticBlockDiagMatrix A := rfl

end Bridges

/-! ### 2. STFT continuity, covariance, `L²` norm, and Fourier/reflection relations -/

section StftProperties

variable {d : ℕ}

/-- Uniform continuity of `(x, ω) ↦ V_g f (x, ω)` on `ℝ^d × ℝ^d`. -/
theorem stft_uniformContinuous (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    UniformContinuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Gabor.euclidStft g f p.1 p.2) := Gabor.uniformContinuous_euclidStft g f

/-- Phase-space covariance `V_g (T_τ M_ν f) (x, ω) = exp(-2πi ⟪τ, ω⟫_ℝ) V_g f (x - τ, ω - ν)`. -/
theorem stft_translate_modulate (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (τ ν x ω : EuclideanSpace ℝ (Fin d)) :
    Gabor.euclidStft g (Gabor.euclidTranslateLp τ (Gabor.euclidModulateLp ν f)) x ω =
      Complex.exp (-2 * Real.pi * Complex.I * (⟪τ, ω⟫_ℝ : ℂ)) *
        Gabor.euclidStft g f (x - τ) (ω - ν) := by
  rw [Gabor.euclidStft_translate_modulate]; congr 2; ring

/-- Moyal `L²(ℝ^d × ℝ^d)` norm identity `‖V_g f‖_{L²(ℝ^{2d})} = ‖f‖_{L²(ℝ^d)} * ‖g‖_{L²(ℝ^d)}`. -/
theorem norm_stftLp (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖Gabor.euclidStftLp g f‖ = ‖f‖ * ‖g‖ := Gabor.norm_euclidStftLp_apply g f

/-- Continuous linear evaluation functional `f ↦ V_g f (x, ω)` on `L²(ℝ^d, ℂ)`. -/
def stftCLM (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ] ℂ := Gabor.euclidStftCLM g x ω
theorem stftCLM_def (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) : stftCLM g x ω = Gabor.euclidStftCLM g x ω := by rfl
@[simp, grind =] theorem stftCLM_apply
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) : stftCLM g x ω f = Gabor.euclidStft g f x ω := by
  rw [stftCLM_def, Gabor.euclidStftCLM_apply]

/-- Conjugation–Fourier relation `conj (𝓕 f) = R (𝓕 (conj f))` on `L²(ℝ^d, ℂ)`. -/
theorem conj_fourierTransform_eq (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Gabor.euclidConjLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f) =
      Gabor.euclidReflectLp
        (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (Gabor.euclidConjLp f)) :=
  Gabor.euclidConjLp_fourierTransform f

/-- Commutation `𝓕 (R f) = R (𝓕 f)` between the `L²` Fourier transform and reflection. -/
theorem fourierTransform_reflect_eq (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (Gabor.euclidReflectLp f) =
      Gabor.euclidReflectLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f) :=
  Gabor.fourierTransform_euclidReflectLp f

/-- Fourier transform of a translation: `𝓕 (T_τ f) = M_{-τ} (𝓕 f)`. -/
theorem fourierTransform_translate_eq (τ : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (Gabor.euclidTranslateLp τ f) =
      Gabor.euclidModulateLp (-τ) (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f) :=
  Gabor.fourierTransform_euclidTranslateLp τ f

/-- Intertwining of coordinate reflection with translation: `R (T_τ f) = T_{-τ} (R f)`. -/
theorem reflect_translate_eq (τ : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Gabor.euclidReflectLp (Gabor.euclidTranslateLp τ f) =
      Gabor.euclidTranslateLp (-τ) (Gabor.euclidReflectLp f) :=
  Gabor.euclidReflectLp_euclidTranslateLp τ f

end StftProperties

/-! ### 3. Metaplectic projective laws, block-diagonal formula, and STFT interaction -/

section MetaplecticInteraction

variable {d : ℕ}

/-- Projective multiplicativity of `Gabor.metaplecticOp` up to a unimodular scalar. -/
theorem exists_unit_smul_metaplecticOp_mul (S M : Matrix.symplecticGroup (Fin d) ℝ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      Gabor.metaplecticOp (S * M) f = c • Gabor.metaplecticOp S (Gabor.metaplecticOp M f) :=
  Gabor.exists_unit_smul_metaplecticOp_mul S M

/-- Projective inversion relation for `Gabor.metaplecticOp` up to a unimodular scalar. -/
theorem exists_unit_smul_metaplecticOp_inv (S : Matrix.symplecticGroup (Fin d) ℝ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      Gabor.metaplecticOp S⁻¹ f = c • (Gabor.metaplecticOp S).symm f :=
  Gabor.exists_unit_smul_metaplecticOp_inv S

/-- Almost-everywhere formula `(μ(S_A) f)(x) = |det A|^{-1/2} f(A⁻¹ x)` on `L²(ℝ^d, ℂ)`. -/
theorem coeFn_metaplecticOp_symplecticBlockDiagMatrix (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (Gabor.metaplecticOp (symplecticBlockDiagMatrix A) f :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x ↦ ((|A.1.det| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        f (euclidMatrixAct (A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ).1 x) := by
  rw [← gabor_symplecticBlockDiag_eq, Gabor.metaplecticOp_symplecticBlockDiag]
  exact Gabor.coeFn_metaplecticBlockDiag A f

/-- Symplectic phase-space interaction formula for the STFT. -/
theorem stft_phaseMatrixAct_symplectic (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (S : Matrix.symplecticGroup (Fin d) ℝ) (x ω : EuclideanSpace ℝ (Fin d)) :
    Gabor.euclidStft g f (phaseMatrixAct S.1 (x, ω)).1 (phaseMatrixAct S.1 (x, ω)).2 =
      Complex.exp (Real.pi * Complex.I * ((⟪x, ω⟫_ℝ : ℂ) -
          (⟪(phaseMatrixAct S.1 (x, ω)).1, (phaseMatrixAct S.1 (x, ω)).2⟫_ℝ : ℂ))) *
        Gabor.euclidStft ((Gabor.metaplecticOp S).symm g) ((Gabor.metaplecticOp S).symm f) x ω := by
  simpa only [gabor_euclidPhaseAct_eq] using Gabor.euclidStft_euclidPhaseAct_symplectic g f S x ω

/-- Modulus form `‖V_g f (S z)‖ = ‖V_{μ(S)⁻¹ g} (μ(S)⁻¹ f) z‖` of symplectic STFT covariance. -/
theorem norm_stft_phaseMatrixAct_symplectic
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (S : Matrix.symplecticGroup (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ‖Gabor.euclidStft g f (phaseMatrixAct S.1 z).1 (phaseMatrixAct S.1 z).2‖ =
      ‖Gabor.euclidStft ((Gabor.metaplecticOp S).symm g)
        ((Gabor.metaplecticOp S).symm f) z.1 z.2‖ := by
  simpa only [gabor_euclidPhaseAct_eq] using
    Gabor.norm_euclidStft_euclidPhaseAct_symplectic g f S z

/-- Exact commutation `(Gabor.metaplecticOp S).symm (R f) = R ((Gabor.metaplecticOp S).symm f)`. -/
theorem metaplecticOp_symm_reflect_eq (S : Matrix.symplecticGroup (Fin d) ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (Gabor.metaplecticOp S).symm (Gabor.euclidReflectLp f) =
      Gabor.euclidReflectLp ((Gabor.metaplecticOp S).symm f) :=
  Gabor.metaplecticOp_symm_euclidReflectLp S f

/-- Commutation up to sign `ν ∈ {1, -1}` between `(Gabor.metaplecticOp S).symm` and reflection. -/
theorem exists_sign_metaplecticOp_symm_reflect (S : Matrix.symplecticGroup (Fin d) ℝ) :
    ∃ ν ∈ ({1, -1} : Set ℂ), ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (Gabor.metaplecticOp S).symm (Gabor.euclidReflectLp f) =
        ν • Gabor.euclidReflectLp ((Gabor.metaplecticOp S).symm f) :=
  Gabor.exists_sign_metaplecticOp_symm_reflect S

end MetaplecticInteraction

/-! ### 4. `(S, Λ)`-shift-invariant spaces and Bessel synthesis condition -/

section MetaplecticShiftInvariant

variable {d : ℕ}

/-- Metaplectic `S`-shift operator `T_x^S φ = μ(S) T_x μ(S)⁻¹ φ` on `L²(ℝ^d, ℂ)`. -/
def metaplecticTranslate (S : Matrix.symplecticGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (Gabor.metaplecticOp S).symm.trans ((Gabor.euclidTranslateLp x).trans (Gabor.metaplecticOp S))
theorem metaplecticTranslate_def (S : Matrix.symplecticGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : metaplecticTranslate S x = (Gabor.metaplecticOp S).symm.trans
      ((Gabor.euclidTranslateLp x).trans (Gabor.metaplecticOp S)) := by rfl
@[simp, grind =] theorem metaplecticTranslate_apply (S : Matrix.symplecticGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    metaplecticTranslate S x φ =
      Gabor.metaplecticOp S (Gabor.euclidTranslateLp x ((Gabor.metaplecticOp S).symm φ)) := by rfl
@[simp] theorem metaplecticTranslate_one (x : EuclideanSpace ℝ (Fin d)) :
    metaplecticTranslate (1 : Matrix.symplecticGroup (Fin d) ℝ) x = Gabor.euclidTranslateLp x :=
  LinearIsometryEquiv.ext fun _ ↦ by simp; rfl
@[simp] theorem metaplecticTranslate_zero (S : Matrix.symplecticGroup (Fin d) ℝ) :
    metaplecticTranslate S 0 =
      LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  LinearIsometryEquiv.ext fun _ ↦ by simp

/-- Group law `T_{x + y}^S φ = T_x^S (T_y^S φ)` for metaplectic `S`-shifts. -/
theorem metaplecticTranslate_add (S : Matrix.symplecticGroup (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    metaplecticTranslate S (x + y) φ = metaplecticTranslate S x (metaplecticTranslate S y φ) := by
  simp [Gabor.euclidTranslateLp_add]

/-- For `S = -J` (`Gabor.symplecticNegJ d`), `T_x^{-J} φ = M_{-x} φ`. -/
theorem metaplecticTranslate_symplecticNegJ (x : EuclideanSpace ℝ (Fin d))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    metaplecticTranslate (Gabor.symplecticNegJ d) x φ = Gabor.euclidModulateLp (-x) φ := by
  rw [metaplecticTranslate_apply, Gabor.metaplecticOp_symplecticNegJ,
    Gabor.fourierTransform_euclidTranslateLp, LinearIsometryEquiv.apply_symm_apply]

/-- Principal `(S, Λ)`-shift-invariant subspace `𝒱_Λ^S(φ) ⊆ L²(ℝ^d, ℂ)`. -/
def metaplecticShiftInvariantSpace (S : Matrix.symplecticGroup (Fin d) ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  (Submodule.span ℂ (Set.range fun x : ↥Λ ↦ metaplecticTranslate S x.1 φ)).topologicalClosure
theorem metaplecticShiftInvariantSpace_def (S : Matrix.symplecticGroup (Fin d) ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    metaplecticShiftInvariantSpace S Λ φ =
      (Submodule.span ℂ
        (Set.range fun x : ↥Λ ↦ metaplecticTranslate S x.1 φ)).topologicalClosure := by rfl

/-- `metaplecticShiftInvariantSpace S Λ φ` is topologically closed in `L²(ℝ^d, ℂ)`. -/
theorem isClosed_metaplecticShiftInvariantSpace (S : Matrix.symplecticGroup (Fin d) ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    IsClosed (metaplecticShiftInvariantSpace S Λ φ :
      Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) :=
  Submodule.isClosed_topologicalClosure _

/-- Every generator `T_x^S φ` (`x ∈ Λ`) belongs to `metaplecticShiftInvariantSpace S Λ φ`. -/
theorem metaplecticTranslate_mem_metaplecticShiftInvariantSpace_self
    (S : Matrix.symplecticGroup (Fin d) ℝ) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Λ) :
    metaplecticTranslate S x φ ∈ metaplecticShiftInvariantSpace S Λ φ := by
  rw [metaplecticShiftInvariantSpace_def]
  exact Submodule.le_topologicalClosure _ <| Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩

/-- Every convergent series `∑' x : ↥Λ, c x • T_x^S φ` belongs to `𝒱_Λ^S(φ)`. -/
theorem mem_metaplecticShiftInvariantSpace_of_hasSum
    {S : Matrix.symplecticGroup (Fin d) ℝ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    {φ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} {c : ↥Λ → ℂ}
    (hf : HasSum (fun x : ↥Λ ↦ c x • metaplecticTranslate S x.1 φ) f) :
    f ∈ metaplecticShiftInvariantSpace S Λ φ :=
  (isClosed_metaplecticShiftInvariantSpace S Λ φ).mem_of_tendsto hf
    (Eventually.of_forall fun _ ↦ (metaplecticShiftInvariantSpace S Λ φ).sum_mem fun x _ ↦
      (metaplecticShiftInvariantSpace S Λ φ).smul_mem (c x)
        (metaplecticTranslate_mem_metaplecticShiftInvariantSpace_self S φ x.2))

/-- Invariance of `𝒱_Λ^S(φ)` under `T_y^S` (`y ∈ Λ`) for any Euclidean lattice `Λ`. -/
theorem metaplecticTranslate_mem_metaplecticShiftInvariantSpace
    {S : Matrix.symplecticGroup (Fin d) ℝ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) {φ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : f ∈ metaplecticShiftInvariantSpace S Λ φ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Λ) :
    metaplecticTranslate S y f ∈ metaplecticShiftInvariantSpace S Λ φ := by
  let T := (metaplecticTranslate S y).toLinearIsometry.toContinuousLinearMap
  have hcl : IsClosed ((metaplecticShiftInvariantSpace S Λ φ).comap T.toLinearMap :
      Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) :=
    (isClosed_metaplecticShiftInvariantSpace S Λ φ).preimage T.continuous
  have hle : metaplecticShiftInvariantSpace S Λ φ ≤
      (metaplecticShiftInvariantSpace S Λ φ).comap T.toLinearMap := by
    rw [metaplecticShiftInvariantSpace_def]
    refine Submodule.topologicalClosure_minimal _ ?_ hcl
    rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩
    change metaplecticTranslate S y (metaplecticTranslate S x.1 φ) ∈
      metaplecticShiftInvariantSpace S Λ φ
    rw [← metaplecticTranslate_add]
    exact metaplecticTranslate_mem_metaplecticShiftInvariantSpace_self S φ
      (add_mem_of_isEuclidLattice hΛ hy x.2)
  exact hle hf

@[simp] theorem metaplecticShiftInvariantSpace_one (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    metaplecticShiftInvariantSpace (1 : Matrix.symplecticGroup (Fin d) ℝ) Λ φ =
      shiftInvariantSpace Λ φ := by
  simp [metaplecticShiftInvariantSpace_def, shiftInvariantSpace_def]

private lemma isBesselFamily_linearIsometryEquiv {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) {v : ι → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℂ v B) :
    InnerProductSpace.IsBesselFamily ℂ (fun i ↦ U (v i)) B := by
  rw [InnerProductSpace.isBesselFamily_iff]; refine ⟨hv.nonneg, fun x ↦ ?_⟩
  have hterm : (fun i ↦ ‖⟪U (v i), x⟫_ℂ‖ ^ 2) = fun i ↦ ‖⟪v i, U.symm x⟫_ℂ‖ ^ 2 := by
    ext i; conv_lhs => rw [← U.apply_symm_apply x]; rw [U.inner_map_map]
  rw [hterm]
  exact ⟨hv.summable (U.symm x), by simpa only [U.symm.norm_map] using hv.tsum_le (U.symm x)⟩

/-- Bessel synthesis condition for metaplectic shifts over `matrixLattice A` when
`𝔭_{(A ℤ^d)^*}[μ(S)⁻¹ φ] ∈ L^∞(𝒫((A ℤ^d)^*))`. -/
theorem exists_pos_isBesselFamily_metaplecticTranslate_matrixLattice
    (S : Matrix.symplecticGroup (Fin d) ℝ) (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hmem : MemLp (periodization (reciprocalLattice (matrixLattice A))
      ((Gabor.metaplecticOp S).symm φ)) ∞ (volume.restrict (fundamentalDomain (dualMatrix A)))) :
    ∃ B_bessel : ℝ, 0 < B_bessel ∧
      InnerProductSpace.IsBesselFamily ℂ
        (fun x : ↥(matrixLattice A) ↦ metaplecticTranslate S x.1 φ) B_bessel ∧
      ∀ c : lp (fun _ : ↥(matrixLattice A) ↦ ℂ) 2,
        Summable (fun x : ↥(matrixLattice A) ↦ c x • metaplecticTranslate S x.1 φ) := by
  obtain ⟨B, hB_pos, hbessel, hsumm⟩ :=
    exists_pos_isBesselFamily_euclidTranslateLp_matrixLattice A hmem
  refine ⟨B, hB_pos, isBesselFamily_linearIsometryEquiv (Gabor.metaplecticOp S) hbessel, fun c ↦ ?_⟩
  let U := (Gabor.metaplecticOp S).toLinearIsometry.toContinuousLinearMap
  simpa only [Function.comp_def, map_smul, U, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, metaplecticTranslate_apply] using
    ((hsumm c).hasSum.mapL U).summable

/-- Generator-independent Bessel synthesis condition for metaplectic shifts over `Λ`. -/
theorem exists_pos_isBesselFamily_metaplecticTranslate (S : Matrix.symplecticGroup (Fin d) ℝ)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ)
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hmem : MemLp (periodization (reciprocalLattice Λ)
      ((Gabor.metaplecticOp S).symm φ)) ∞ volume) :
    ∃ B_bessel : ℝ, 0 < B_bessel ∧
      InnerProductSpace.IsBesselFamily ℂ (fun x : ↥Λ ↦ metaplecticTranslate S x.1 φ) B_bessel ∧
      ∀ c : lp (fun _ : ↥Λ ↦ ℂ) 2, Summable (fun x : ↥Λ ↦ c x • metaplecticTranslate S x.1 φ) := by
  obtain ⟨A, rfl⟩ := hΛ
  exact exists_pos_isBesselFamily_metaplecticTranslate_matrixLattice S A
    ((memLp_top_periodization_restrict_fundamentalDomain_iff
      (reciprocalLattice_matrixLattice A).symm _).mpr hmem)

end MetaplecticShiftInvariant

/-! ### 5. Companion series `f_×` and spectrogram equalities -/

section SpectrogramEqualities

variable {d : ℕ}

/-- Synthesis series `f = ∑' x : ↥Λ, c x • T_x^S φ` associated with `(S, Λ, φ)` and `c`. -/
def metaplecticSeries (S : Matrix.symplecticGroup (Fin d) ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (c : ↥Λ → ℂ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  ∑' x : ↥Λ, c x • metaplecticTranslate S x.1 φ
theorem metaplecticSeries_def (S : Matrix.symplecticGroup (Fin d) ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (c : ↥Λ → ℂ) :
    metaplecticSeries S Λ φ c = ∑' x : ↥Λ, c x • metaplecticTranslate S x.1 φ := by rfl

/-- Conjugate-coefficient companion series `f_× = ∑' x : ↥Λ, star (c x) • T_x^S φ`. -/
def metaplecticConjSeries (S : Matrix.symplecticGroup (Fin d) ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (c : ↥Λ → ℂ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  ∑' x : ↥Λ, star (c x) • metaplecticTranslate S x.1 φ
theorem metaplecticConjSeries_def (S : Matrix.symplecticGroup (Fin d) ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (c : ↥Λ → ℂ) :
    metaplecticConjSeries S Λ φ c = ∑' x : ↥Λ, star (c x) • metaplecticTranslate S x.1 φ := by rfl

/-- On `ℓ²(Λ)`, `metaplecticConjSeries` agrees with `metaplecticSeries` evaluated at `lpConj c`. -/
theorem metaplecticConjSeries_eq_metaplecticSeries_lpConj (S : Matrix.symplecticGroup (Fin d) ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (c : lp (fun _ : ↥Λ ↦ ℂ) 2) :
    metaplecticConjSeries S Λ φ c = metaplecticSeries S Λ φ (lpConj c) := by
  rw [metaplecticConjSeries_def, metaplecticSeries_def, lpConj_def]

@[simp] theorem metaplecticSeries_zero_gen (S : Matrix.symplecticGroup (Fin d) ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (c : ↥Λ → ℂ) : metaplecticSeries S Λ 0 c = 0 := by
  simp [metaplecticSeries_def]
@[simp] theorem metaplecticConjSeries_zero_gen (S : Matrix.symplecticGroup (Fin d) ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (c : ↥Λ → ℂ) : metaplecticConjSeries S Λ 0 c = 0 := by
  simp [metaplecticConjSeries_def]
@[simp] theorem metaplecticSeries_zero_seq (S : Matrix.symplecticGroup (Fin d) ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    metaplecticSeries S Λ φ 0 = 0 := by simp [metaplecticSeries_def]
@[simp] theorem metaplecticConjSeries_zero_seq (S : Matrix.symplecticGroup (Fin d) ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    metaplecticConjSeries S Λ φ 0 = 0 := by simp [metaplecticConjSeries_def]

/-- Scalar homogeneity `metaplecticSeries S Λ φ (fun x ↦ z * c x) = z • metaplecticSeries`. -/
theorem metaplecticSeries_smul (S : Matrix.symplecticGroup (Fin d) ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (z : ℂ) (c : ↥Λ → ℂ) :
    metaplecticSeries S Λ φ (fun x ↦ z * c x) = z • metaplecticSeries S Λ φ c := by
  simp_rw [metaplecticSeries_def, ← smul_smul]; exact tsum_const_smul'' z

/-- Complex scalar homogeneity of `metaplecticSeries` on `ℓ²(Λ)`. -/
theorem metaplecticSeries_lp_smul (S : Matrix.symplecticGroup (Fin d) ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (z : ℂ) (c : lp (fun _ : ↥Λ ↦ ℂ) 2) :
    metaplecticSeries S Λ φ ((z • c : lp (fun _ : ↥Λ ↦ ℂ) 2)) = z • metaplecticSeries S Λ φ c := by
  rw [lp.coeFn_smul]; exact metaplecticSeries_smul S Λ φ z c

/-- Real scalar homogeneity of `metaplecticSeries` on `ℓ²(Λ)`. -/
theorem metaplecticSeries_real_smul (S : Matrix.symplecticGroup (Fin d) ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (r : ℝ) (c : lp (fun _ : ↥Λ ↦ ℂ) 2) :
    metaplecticSeries S Λ φ ((r • c : lp (fun _ : ↥Λ ↦ ℂ) 2)) = r • metaplecticSeries S Λ φ c := by
  rw [← algebraMap_smul ℂ r c, ← algebraMap_smul ℂ r (metaplecticSeries S Λ φ c)]
  exact metaplecticSeries_lp_smul S Λ φ (algebraMap ℝ ℂ r) c

/-- Every coordinate basis vector `lp.single 2 p z` belongs to `finitelySupportedSeqSet Λ`. -/
theorem single_mem_finitelySupportedSeqSet {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (p : ↥Λ) (z : ℂ) : lp.single (E := fun _ : ↥Λ ↦ ℂ) 2 p z ∈ finitelySupportedSeqSet Λ := by
  rw [mem_finitelySupportedSeqSet_iff]; refine (Set.finite_singleton p).subset fun x hx ↦ ?_
  simp only [Function.mem_support, lp.single_apply, Pi.single_apply] at hx
  by_contra hne; exact hx (ite_eq_right_iff.mpr fun h ↦ absurd h hne)

/-- Evaluation of `metaplecticSeries` on `lp.single 2 p z`. -/
@[simp] theorem metaplecticSeries_single (S : Matrix.symplecticGroup (Fin d) ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (p : ↥Λ) (z : ℂ) :
    metaplecticSeries S Λ φ (lp.single (E := fun _ : ↥Λ ↦ ℂ) 2 p z) =
      z • metaplecticTranslate S p.1 φ := by
  rw [metaplecticSeries_def, tsum_eq_single p]; · simp
  · intro x hxp; simp [lp.single_apply, Pi.single_eq_of_ne hxp]

/-- Evaluation of `metaplecticConjSeries` on `lp.single 2 p z`. -/
@[simp] theorem metaplecticConjSeries_single (S : Matrix.symplecticGroup (Fin d) ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (p : ↥Λ) (z : ℂ) :
    metaplecticConjSeries S Λ φ (lp.single (E := fun _ : ↥Λ ↦ ℂ) 2 p z) =
      star z • metaplecticTranslate S p.1 φ := by
  rw [metaplecticConjSeries_def, tsum_eq_single p]; · simp
  · intro x hxp; simp [lp.single_apply, Pi.single_eq_of_ne hxp]

/-- Finite-sum `HasSum` evaluation of `metaplecticSeries` for `c ∈ c₀₀(Λ)`. -/
theorem hasSum_metaplecticSeries_of_finitelySupported (S : Matrix.symplecticGroup (Fin d) ℝ)
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {c : lp (fun _ : ↥Λ ↦ ℂ) 2} (hc : c ∈ finitelySupportedSeqSet Λ) :
    HasSum (fun x : ↥Λ ↦ c x • metaplecticTranslate S x.1 φ) (metaplecticSeries S Λ φ c) := by
  have h := hasSum_of_mem_finitelySupportedSeqSet hc (fun x : ↥Λ ↦ metaplecticTranslate S x.1 φ)
  rwa [metaplecticSeries_def, h.tsum_eq]

/-- Finite-sum `HasSum` evaluation of `metaplecticConjSeries` for `c ∈ c₀₀(Λ)`. -/
theorem hasSum_metaplecticConjSeries_of_finitelySupported (S : Matrix.symplecticGroup (Fin d) ℝ)
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {c : lp (fun _ : ↥Λ ↦ ℂ) 2} (hc : c ∈ finitelySupportedSeqSet Λ) :
    HasSum (fun x : ↥Λ ↦ star (c x) • metaplecticTranslate S x.1 φ)
      (metaplecticConjSeries S Λ φ c) := by
  rw [metaplecticConjSeries_eq_metaplecticSeries_lpConj]
  simpa only [lpConj_apply] using hasSum_metaplecticSeries_of_finitelySupported S φ
    (lpConj_mem_finitelySupportedSeqSet_iff.mpr hc)

/-- Additivity of `metaplecticSeries` on `finitelySupportedSeqSet Λ`. -/
theorem metaplecticSeries_add_of_finitelySupported (S : Matrix.symplecticGroup (Fin d) ℝ)
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) {c₁ c₂ : lp (fun _ : ↥Λ ↦ ℂ) 2}
    (hc₁ : c₁ ∈ finitelySupportedSeqSet Λ) (hc₂ : c₂ ∈ finitelySupportedSeqSet Λ) :
    metaplecticSeries S Λ φ ((c₁ + c₂ : lp (fun _ : ↥Λ ↦ ℂ) 2)) =
      metaplecticSeries S Λ φ c₁ + metaplecticSeries S Λ φ c₂ := by
  refine (hasSum_metaplecticSeries_of_finitelySupported S φ
    (add_mem_finitelySupportedSeqSet hc₁ hc₂)).unique ?_
  simpa only [lp.coeFn_add, Pi.add_apply, add_smul] using
    (hasSum_metaplecticSeries_of_finitelySupported S φ hc₁).add
      (hasSum_metaplecticSeries_of_finitelySupported S φ hc₂)

/-- Additivity of `metaplecticConjSeries` on `finitelySupportedSeqSet Λ`. -/
theorem metaplecticConjSeries_add_of_finitelySupported (S : Matrix.symplecticGroup (Fin d) ℝ)
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) {c₁ c₂ : lp (fun _ : ↥Λ ↦ ℂ) 2}
    (hc₁ : c₁ ∈ finitelySupportedSeqSet Λ) (hc₂ : c₂ ∈ finitelySupportedSeqSet Λ) :
    metaplecticConjSeries S Λ φ ((c₁ + c₂ : lp (fun _ : ↥Λ ↦ ℂ) 2)) =
      metaplecticConjSeries S Λ φ c₁ + metaplecticConjSeries S Λ φ c₂ := by
  rw [metaplecticConjSeries_eq_metaplecticSeries_lpConj,
    metaplecticConjSeries_eq_metaplecticSeries_lpConj S Λ φ c₁,
    metaplecticConjSeries_eq_metaplecticSeries_lpConj S Λ φ c₂, lpConj_add]
  exact metaplecticSeries_add_of_finitelySupported S φ
    (lpConj_mem_finitelySupportedSeqSet_iff.mpr hc₁)
    (lpConj_mem_finitelySupportedSeqSet_iff.mpr hc₂)

/-- Membership `metaplecticSeries S Λ φ c ∈ 𝒱_Λ^S(φ)` for `c ∈ c₀₀(Λ)`. -/
theorem metaplecticSeries_mem_metaplecticShiftInvariantSpace_of_finitelySupported
    (S : Matrix.symplecticGroup (Fin d) ℝ) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {c : lp (fun _ : ↥Λ ↦ ℂ) 2} (hc : c ∈ finitelySupportedSeqSet Λ) :
    metaplecticSeries S Λ φ c ∈ metaplecticShiftInvariantSpace S Λ φ :=
  mem_metaplecticShiftInvariantSpace_of_hasSum
    (hasSum_metaplecticSeries_of_finitelySupported S φ hc)

/-- Membership `metaplecticSeries S Λ φ c ∈ 𝒱_Λ^S(φ)` whenever its defining series is summable. -/
theorem metaplecticSeries_mem_metaplecticShiftInvariantSpace_of_summable
    {S : Matrix.symplecticGroup (Fin d) ℝ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} {c : ↥Λ → ℂ}
    (hs : Summable (fun x : ↥Λ ↦ c x • metaplecticTranslate S x.1 φ)) :
    metaplecticSeries S Λ φ c ∈ metaplecticShiftInvariantSpace S Λ φ :=
  mem_metaplecticShiftInvariantSpace_of_hasSum hs.hasSum

/-- Self-reflection STFT conjugation: `star(V_u(R u)(y, ω)) = exp(2πi ⟪ω, y⟫_ℝ) V_u(R u)(y, ω)`. -/
theorem star_stft_reflect (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (y ω : EuclideanSpace ℝ (Fin d)) :
    star (Gabor.euclidStft u (Gabor.euclidReflectLp u) y ω) =
      Complex.exp (2 * Real.pi * Complex.I * (⟪ω, y⟫_ℝ : ℂ)) *
        Gabor.euclidStft u (Gabor.euclidReflectLp u) y ω := by
  rw [Gabor.star_euclidStft]; congr 1
  rw [Gabor.euclidStft_apply, Gabor.euclidStft_apply,
    ← Gabor.euclidReflectLp.inner_map_map
      (Gabor.euclidTimeFreqShiftLp (-y) (-ω) (Gabor.euclidReflectLp u)) u]
  simp only [Gabor.euclidTimeFreqShiftLp_apply, Gabor.euclidReflectLp_euclidModulateLp,
    Gabor.euclidReflectLp_euclidTranslateLp, Gabor.euclidReflectLp_apply_apply, neg_neg]

private lemma exp_neg_two_pi_I_int (m : ℤ) :
    Complex.exp (-2 * Real.pi * Complex.I * ((m : ℝ) : ℂ)) = 1 := by
  rw [show -2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) =
    ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

/-- Spectrogram equality on `S(ℝ^d × Λ^*)` for any convergent `HasSum` pair `(f, f_×)`. -/
theorem norm_stft_hasSum_eq_on_symplectic_prod_reciprocalLattice
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (S : Matrix.symplecticGroup (Fin d) ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d))) (c : ↥Λ → ℂ)
    {f f_cross : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : HasSum (fun x : ↥Λ ↦ c x • metaplecticTranslate S x.1 (Gabor.euclidReflectLp g)) f)
    (hf_cross : HasSum
      (fun x : ↥Λ ↦ star (c x) • metaplecticTranslate S x.1 (Gabor.euclidReflectLp g)) f_cross)
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ phaseMatrixAct S.1 '' (Set.univ ×ˢ reciprocalLattice Λ)) :
    ‖Gabor.euclidStft g f z.1 z.2‖ = ‖Gabor.euclidStft g f_cross z.1 z.2‖ := by
  rcases hz with ⟨⟨t, ω⟩, ⟨-, hω⟩, rfl⟩; dsimp only at hω
  rw [norm_stft_phaseMatrixAct_symplectic, norm_stft_phaseMatrixAct_symplectic]
  let u := (Gabor.metaplecticOp S).symm g
  let Φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ] ℂ :=
    (Gabor.euclidStftCLM u t ω).comp
      (Gabor.metaplecticOp S).symm.toLinearIsometry.toContinuousLinearMap
  have hΦ_term : ∀ (a : ℂ) (x : ↥Λ),
      Φ (a • metaplecticTranslate S x.1 (Gabor.euclidReflectLp g)) =
        a * Gabor.euclidStft u (Gabor.euclidReflectLp u) (t - x.1) ω := fun a x ↦ by
    obtain ⟨m, hm⟩ := hω x.1 x.2
    have htr := stft_translate_modulate u (Gabor.euclidReflectLp u) x.1 0 t ω
    rw [Gabor.euclidModulateLp_zero, sub_zero, hm, exp_neg_two_pi_I_int m, one_mul] at htr
    simp only [Φ, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      metaplecticTranslate_apply, LinearIsometryEquiv.symm_apply_apply,
      Gabor.metaplecticOp_symm_euclidReflectLp, Gabor.euclidStftCLM_apply, u, htr]
  have hsum_f : HasSum (fun x : ↥Λ ↦ c x * Gabor.euclidStft u (Gabor.euclidReflectLp u) (t - x.1) ω)
      (Gabor.euclidStft u ((Gabor.metaplecticOp S).symm f) t ω) := by
    simpa only [Function.comp_def, hΦ_term, Φ, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      Gabor.euclidStftCLM_apply] using hf.mapL Φ
  have hstar_fc : HasSum (fun x : ↥Λ ↦
        star (star (c x) * Gabor.euclidStft u (Gabor.euclidReflectLp u) (t - x.1) ω))
      (star (Gabor.euclidStft u ((Gabor.metaplecticOp S).symm f_cross) t ω)) := by
    refine HasSum.star ?_
    simpa only [Function.comp_def, hΦ_term, Φ, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      Gabor.euclidStftCLM_apply] using hf_cross.mapL Φ
  have hpt : (fun x : ↥Λ ↦
      star (star (c x) * Gabor.euclidStft u (Gabor.euclidReflectLp u) (t - x.1) ω)) =
      fun x : ↥Λ ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ)) *
        (c x * Gabor.euclidStft u (Gabor.euclidReflectLp u) (t - x.1) ω) := by
    ext x; obtain ⟨m, hm⟩ := hω x.1 x.2
    rw [star_mul', star_star, star_stft_reflect, inner_sub_right, real_inner_comm x.1 ω, hm,
      show Complex.exp (2 * Real.pi * Complex.I * (((⟪ω, t⟫_ℝ - (m : ℝ) : ℝ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((m : ℝ) : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring,
      exp_neg_two_pi_I_int m, mul_one]; ring
  rw [hpt] at hstar_fc
  have hnorm := congrArg norm (hstar_fc.unique
    (hsum_f.mul_left (Complex.exp (2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ)))))
  rw [norm_star, norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * (⟪ω, t⟫_ℝ : ℂ) =
    ((2 * Real.pi * ⟪ω, t⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul] at hnorm
  exact hnorm.symm

/-- Finitely supported spectrogram equality on `S(ℝ^d × Λ^*)` for `c ∈ c₀₀(Λ)`. -/
theorem norm_stft_metaplecticSeries_eq_of_finitelySupported
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (S : Matrix.symplecticGroup (Fin d) ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d)))
    {c : lp (fun _ : ↥Λ ↦ ℂ) 2} (hc : c ∈ finitelySupportedSeqSet Λ)
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ phaseMatrixAct S.1 '' (Set.univ ×ˢ reciprocalLattice Λ)) :
    ‖Gabor.euclidStft g (metaplecticSeries S Λ (Gabor.euclidReflectLp g) c) z.1 z.2‖ =
      ‖Gabor.euclidStft g (metaplecticConjSeries S Λ (Gabor.euclidReflectLp g) c) z.1 z.2‖ :=
  norm_stft_hasSum_eq_on_symplectic_prod_reciprocalLattice g S Λ c
    (hasSum_metaplecticSeries_of_finitelySupported S (Gabor.euclidReflectLp g) hc)
    (hasSum_metaplecticConjSeries_of_finitelySupported S (Gabor.euclidReflectLp g) hc) hz

/-- Square-summable spectrogram equality on `S(ℝ^d × Λ^*)` when `𝔭_{Λ^*}[μ(S)⁻¹ R g] ∈ L^∞(ℝ^d)`. -/
theorem norm_stft_metaplecticSeries_eq_of_periodization_memLp_top
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (S : Matrix.symplecticGroup (Fin d) ℝ) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) (hmem : MemLp (periodization (reciprocalLattice Λ)
      ((Gabor.metaplecticOp S).symm (Gabor.euclidReflectLp g))) ∞ volume)
    (c : lp (fun _ : ↥Λ ↦ ℂ) 2) {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ phaseMatrixAct S.1 '' (Set.univ ×ˢ reciprocalLattice Λ)) :
    ‖Gabor.euclidStft g (metaplecticSeries S Λ (Gabor.euclidReflectLp g) c) z.1 z.2‖ =
      ‖Gabor.euclidStft g (metaplecticConjSeries S Λ (Gabor.euclidReflectLp g) c) z.1 z.2‖ := by
  obtain ⟨_, _, _, hsumm⟩ := exists_pos_isBesselFamily_metaplecticTranslate S hΛ hmem
  refine norm_stft_hasSum_eq_on_symplectic_prod_reciprocalLattice g S Λ c (hsumm c).hasSum ?_ hz
  rw [metaplecticConjSeries_eq_metaplecticSeries_lpConj, metaplecticSeries_def]
  simpa only [lpConj_apply] using (hsumm (lpConj c)).hasSum

/-- Fundamental-domain form of square-summable spectrogram equality on `S(ℝ^d × (M ℤ^d)^*)`. -/
theorem norm_stft_metaplecticSeries_eq_of_periodization_memLp_top_matrixLattice
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (S : Matrix.symplecticGroup (Fin d) ℝ) (M : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hmem : MemLp (periodization (reciprocalLattice (matrixLattice M))
      ((Gabor.metaplecticOp S).symm (Gabor.euclidReflectLp g))) ∞
      (volume.restrict (fundamentalDomain (dualMatrix M))))
    (c : lp (fun _ : ↥(matrixLattice M) ↦ ℂ) 2)
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ phaseMatrixAct S.1 '' (Set.univ ×ˢ reciprocalLattice (matrixLattice M))) :
    ‖Gabor.euclidStft g
        (metaplecticSeries S (matrixLattice M) (Gabor.euclidReflectLp g) c) z.1 z.2‖ =
      ‖Gabor.euclidStft g
        (metaplecticConjSeries S (matrixLattice M) (Gabor.euclidReflectLp g) c) z.1 z.2‖ :=
  norm_stft_metaplecticSeries_eq_of_periodization_memLp_top g S (isEuclidLattice_matrixLattice M)
    ((memLp_top_periodization_restrict_fundamentalDomain_iff
      (reciprocalLattice_matrixLattice M).symm _).mp hmem) c hz

/-- Spectrogram equality on `ℒ = (S * diag(A, B)) ℤ^{2d}` for `c ∈ c₀₀((B ℤ^d)^*)`. -/
theorem norm_stft_metaplecticSeries_eq_on_symplectic_blockDiag_finitelySupported
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (S : Matrix.symplecticGroup (Fin d) ℝ) (A B : Matrix.GeneralLinearGroup (Fin d) ℝ)
    {c : lp (fun _ : ↥(reciprocalLattice (matrixLattice B : Set (EuclideanSpace ℝ (Fin d)))) ↦ ℂ) 2}
    (hc : c ∈ finitelySupportedSeqSet
      (reciprocalLattice (matrixLattice B : Set (EuclideanSpace ℝ (Fin d)))))
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ phaseLattice (symplecticGroupToGL S * blockDiagGL A B)) :
    ‖Gabor.euclidStft g
        (metaplecticSeries S (reciprocalLattice (matrixLattice B : Set (EuclideanSpace ℝ (Fin d))))
          (Gabor.euclidReflectLp g) c) z.1 z.2‖ =
      ‖Gabor.euclidStft g
        (metaplecticConjSeries S
          (reciprocalLattice (matrixLattice B : Set (EuclideanSpace ℝ (Fin d))))
          (Gabor.euclidReflectLp g) c) z.1 z.2‖ :=
  norm_stft_metaplecticSeries_eq_of_finitelySupported g S (reciprocalLattice (matrixLattice B)) hc
    (by rw [reciprocalLattice_reciprocalLattice (isEuclidLattice_matrixLattice B)]
        exact phaseLattice_symplectic_mul_blockDiagGL_subset S A B hz)

/-- Spectrogram equality on `ℒ = (S * diag(A, B)) ℤ^{2d}` for `c ∈ ℓ²((B ℤ^d)^*)` when
`𝔭_{B ℤ^d}[μ(S)⁻¹ R g] ∈ L^∞(𝒫(B ℤ^d))`. -/
theorem norm_stft_metaplecticSeries_eq_on_symplectic_blockDiag_periodization
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (S : Matrix.symplecticGroup (Fin d) ℝ) (A B : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hmem : MemLp (periodization (matrixLattice B)
      ((Gabor.metaplecticOp S).symm (Gabor.euclidReflectLp g))) ∞
      (volume.restrict (fundamentalDomain B)))
    (c : lp (fun _ : ↥(reciprocalLattice (matrixLattice B : Set (EuclideanSpace ℝ (Fin d)))) ↦ ℂ) 2)
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ phaseLattice (symplecticGroupToGL S * blockDiagGL A B)) :
    ‖Gabor.euclidStft g
        (metaplecticSeries S (reciprocalLattice (matrixLattice B : Set (EuclideanSpace ℝ (Fin d))))
          (Gabor.euclidReflectLp g) c) z.1 z.2‖ =
      ‖Gabor.euclidStft g
        (metaplecticConjSeries S
          (reciprocalLattice (matrixLattice B : Set (EuclideanSpace ℝ (Fin d))))
          (Gabor.euclidReflectLp g) c) z.1 z.2‖ :=
  norm_stft_metaplecticSeries_eq_of_periodization_memLp_top g S
    (isEuclidLattice_reciprocalLattice (isEuclidLattice_matrixLattice B))
    (by rw [reciprocalLattice_reciprocalLattice (isEuclidLattice_matrixLattice B)]
        exact (memLp_top_periodization_restrict_fundamentalDomain_iff rfl _).mp hmem) c
    (by rw [reciprocalLattice_reciprocalLattice (isEuclidLattice_matrixLattice B)]
        exact phaseLattice_symplectic_mul_blockDiagGL_subset S A B hz)

private lemma fundamentalDomain_scalarGL_fin_one {β : ℝ} (hβ : 0 < β) :
    fundamentalDomain (scalarGL (Fin 1) β hβ.ne') =
      {t : EuclideanSpace ℝ (Fin 1) | t 0 ∈ Set.Icc 0 β} := by
  ext t; rw [fundamentalDomain_def]; refine ⟨?_, fun ht ↦ ⟨β⁻¹ • t, fun i ↦ ?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩; have hx0 := hx 0
    simp only [coe_scalarGL, euclidMatrixAct_smul_left, euclidMatrixAct_one, PiLp.smul_apply,
      smul_eq_mul, Set.mem_ofPred_eq, Set.mem_Icc] at hx0 ⊢
    exact ⟨mul_nonneg hβ.le hx0.1, by nlinarith [hx0.2]⟩
  · fin_cases i; simp only [Set.mem_ofPred_eq, Set.mem_Icc, PiLp.smul_apply, smul_eq_mul] at ht ⊢
    exact ⟨mul_nonneg (inv_nonneg.mpr hβ.le) ht.1,
      (mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.mpr hβ.le)).trans_eq (inv_mul_cancel₀ hβ.ne')⟩
  · simp [coe_scalarGL, euclidMatrixAct_smul_left, smul_smul, mul_inv_cancel₀ hβ.ne']

private lemma mem_symplectic_prod_of_fin_one_factorization
    {L : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℝ} {β : ℝ} (hβ : 0 < β)
    {S : Matrix.symplecticGroup (Fin 1) ℝ}
    (hL : phaseLattice L = phaseLattice (scalarGL (Fin 1 ⊕ Fin 1) β hβ.ne' * symplecticGroupToGL S))
    {z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)} (hz : z ∈ phaseLattice L) :
    z ∈ phaseMatrixAct S.1 '' (Set.univ ×ˢ reciprocalLattice (scaledIntLattice 1 β⁻¹)) := by
  have hcomm : scalarGL (Fin 1 ⊕ Fin 1) β hβ.ne' * symplecticGroupToGL S =
      symplecticGroupToGL S *
        blockDiagGL (scalarGL (Fin 1) β hβ.ne') (scalarGL (Fin 1) β hβ.ne') := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, coe_scalarGL, coe_symplecticGroupToGL, coe_blockDiagGL,
      coe_scalarGL, blockDiagMatrix_def, ← smul_zero β, ← Matrix.fromBlocks_smul,
      Matrix.fromBlocks_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  rw [hL, hcomm] at hz
  have hz_sub := phaseLattice_symplectic_mul_blockDiagGL_subset S
    (scalarGL (Fin 1) β hβ.ne') (scalarGL (Fin 1) β hβ.ne') hz
  rw [← scaledIntLattice_eq_matrixLattice 1 hβ.ne'] at hz_sub
  rwa [reciprocalLattice_scaledIntLattice 1 (inv_ne_zero hβ.ne'), inv_inv]

/-- Repaired planar (`d = 1`) lattice spectrogram equality for `c ∈ c₀₀(β⁻¹ ℤ)`. -/
theorem norm_stft_metaplecticSeries_eq_fin_one_finitelySupported
    (L : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℝ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) {β : ℝ} (hβ : 0 < β)
    (S : Matrix.symplecticGroup (Fin 1) ℝ)
    (hL : phaseLattice L = phaseLattice (scalarGL (Fin 1 ⊕ Fin 1) β hβ.ne' * symplecticGroupToGL S))
    {c : lp (fun _ : ↥(scaledIntLattice 1 β⁻¹) ↦ ℂ) 2}
    (hc : c ∈ finitelySupportedSeqSet (scaledIntLattice 1 β⁻¹))
    {z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)} (hz : z ∈ phaseLattice L) :
    ‖Gabor.euclidStft g
        (metaplecticSeries S (scaledIntLattice 1 β⁻¹) (Gabor.euclidReflectLp g) c) z.1 z.2‖ =
      ‖Gabor.euclidStft g
        (metaplecticConjSeries S (scaledIntLattice 1 β⁻¹) (Gabor.euclidReflectLp g) c) z.1 z.2‖ :=
  norm_stft_metaplecticSeries_eq_of_finitelySupported g S (scaledIntLattice 1 β⁻¹) hc
    (mem_symplectic_prod_of_fin_one_factorization hβ hL hz)

/-- Repaired planar (`d = 1`) lattice spectrogram equality for `c ∈ ℓ²(β⁻¹ ℤ)` when
`𝔭_{β ℤ}[μ(S)⁻¹ R g] ∈ L^∞([0, β])`. -/
theorem norm_stft_metaplecticSeries_eq_fin_one_periodization
    (L : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℝ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) {β : ℝ} (hβ : 0 < β)
    (S : Matrix.symplecticGroup (Fin 1) ℝ)
    (hL : phaseLattice L = phaseLattice (scalarGL (Fin 1 ⊕ Fin 1) β hβ.ne' * symplecticGroupToGL S))
    (hmem : MemLp (periodization (scaledIntLattice 1 β)
      ((Gabor.metaplecticOp S).symm (Gabor.euclidReflectLp g))) ∞
      (volume.restrict {t : EuclideanSpace ℝ (Fin 1) | t 0 ∈ Set.Icc 0 β}))
    (c : lp (fun _ : ↥(scaledIntLattice 1 β⁻¹) ↦ ℂ) 2)
    {z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)} (hz : z ∈ phaseLattice L) :
    ‖Gabor.euclidStft g
        (metaplecticSeries S (scaledIntLattice 1 β⁻¹) (Gabor.euclidReflectLp g) c) z.1 z.2‖ =
      ‖Gabor.euclidStft g
        (metaplecticConjSeries S (scaledIntLattice 1 β⁻¹) (Gabor.euclidReflectLp g) c)
        z.1 z.2‖ := by
  rw [← fundamentalDomain_scalarGL_fin_one hβ] at hmem
  refine norm_stft_metaplecticSeries_eq_of_periodization_memLp_top g S
    (isEuclidLattice_scaledIntLattice 1 (inv_ne_zero hβ.ne')) ?_ c
    (mem_symplectic_prod_of_fin_one_factorization hβ hL hz)
  rw [reciprocalLattice_scaledIntLattice 1 (inv_ne_zero hβ.ne'), inv_inv]
  exact (memLp_top_periodization_restrict_fundamentalDomain_iff
    (scaledIntLattice_eq_matrixLattice 1 hβ.ne').symm _).mp hmem

/-- Combined repaired planar (`d = 1`) spectrogram equality on `phaseLattice L` for arbitrary
`L ∈ GL_2(ℝ)` with `β = √|det L| > 0`. -/
theorem exists_symplectic_fin_one_spectrogram_eq
    (L : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℝ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    let β := Real.sqrt |L.1.det|
    0 < β ∧ ∃ (S : Matrix.symplecticGroup (Fin 1) ℝ) (hβ : β ≠ 0),
      phaseLattice L = phaseLattice (scalarGL (Fin 1 ⊕ Fin 1) β hβ * symplecticGroupToGL S) ∧
      (∀ c ∈ finitelySupportedSeqSet (scaledIntLattice 1 β⁻¹), ∀ z ∈ phaseLattice L,
        ‖Gabor.euclidStft g
            (metaplecticSeries S (scaledIntLattice 1 β⁻¹) (Gabor.euclidReflectLp g) c) z.1 z.2‖ =
          ‖Gabor.euclidStft g
            (metaplecticConjSeries S (scaledIntLattice 1 β⁻¹) (Gabor.euclidReflectLp g) c)
            z.1 z.2‖) ∧
      (MemLp (periodization (scaledIntLattice 1 β)
          ((Gabor.metaplecticOp S).symm (Gabor.euclidReflectLp g))) ∞
          (volume.restrict {t : EuclideanSpace ℝ (Fin 1) | t 0 ∈ Set.Icc 0 β}) →
        ∀ (c : lp (fun _ : ↥(scaledIntLattice 1 β⁻¹) ↦ ℂ) 2), ∀ z ∈ phaseLattice L,
          ‖Gabor.euclidStft g
              (metaplecticSeries S (scaledIntLattice 1 β⁻¹) (Gabor.euclidReflectLp g) c) z.1 z.2‖ =
            ‖Gabor.euclidStft g
              (metaplecticConjSeries S (scaledIntLattice 1 β⁻¹) (Gabor.euclidReflectLp g) c)
              z.1 z.2‖) := by
  obtain ⟨hβ, S, hL⟩ := exists_symplectic_factorization_fin_one L
  exact ⟨hβ, S, hβ.ne', hL,
    fun c hc z hz ↦ norm_stft_metaplecticSeries_eq_fin_one_finitelySupported L g hβ S hL hc hz,
    fun hmem c z hz ↦ norm_stft_metaplecticSeries_eq_fin_one_periodization L g hβ S hL hmem c hz⟩

end SpectrogramEqualities

/-! ### 6. Phase non-equivalence `f ≁ f_×`, synthesis injectivity, and cone transfer -/

section NonEquivalence

variable {d : ℕ}

/-- Finite `ℂ`-linear independence of metaplectic shifts `{T_x^S φ : x ∈ ℝ^d}` for `φ ≠ 0`. -/
theorem linearIndependent_metaplecticTranslate (S : Matrix.symplecticGroup (Fin d) ℝ)
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hφ : φ ≠ 0) :
    LinearIndependent ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ metaplecticTranslate S x φ) := by
  have hsymm_ne : (Gabor.metaplecticOp S).symm φ ≠ 0 := fun h0 ↦
    hφ ((Gabor.metaplecticOp S).symm.injective (h0.trans (map_zero _).symm))
  exact (linearIndependent_euclidTranslateLp hsymm_ne).map'
    (Gabor.metaplecticOp S).toLinearEquiv.toLinearMap
    (LinearEquiv.ker (Gabor.metaplecticOp S).toLinearEquiv)

/-- Injectivity of `metaplecticSeries S Λ φ` on `finitelySupportedSeqSet Λ` whenever `φ ≠ 0`. -/
theorem metaplecticSeries_injOn_finitelySupported
    {S : Matrix.symplecticGroup (Fin d) ℝ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hφ : φ ≠ 0)
    {c₁ c₂ : lp (fun _ : ↥Λ ↦ ℂ) 2}
    (hc₁ : c₁ ∈ finitelySupportedSeqSet Λ) (hc₂ : c₂ ∈ finitelySupportedSeqSet Λ)
    (heq : metaplecticSeries S Λ φ c₁ = metaplecticSeries S Λ φ c₂) : c₁ = c₂ := by
  let diff : lp (fun _ : ↥Λ ↦ ℂ) 2 := c₁ - c₂
  have hdiff_eq : diff = c₁ + (-1 : ℂ) • c₂ := by simp [diff, sub_eq_add_neg]
  have hdiff_fin : diff ∈ finitelySupportedSeqSet Λ :=
    hdiff_eq ▸ add_mem_finitelySupportedSeqSet hc₁ (smul_mem_finitelySupportedSeqSet (-1) hc₂)
  have hdiff_series : metaplecticSeries S Λ φ diff = 0 := by
    rw [hdiff_eq, metaplecticSeries_add_of_finitelySupported S φ hc₁
      (smul_mem_finitelySupportedSeqSet (-1) hc₂),
      metaplecticSeries_lp_smul, neg_one_smul, heq, add_neg_cancel]
  have hs := hasSum_of_mem_finitelySupportedSeqSet hdiff_fin
    (fun x : ↥Λ ↦ metaplecticTranslate S x.1 φ)
  have hsum_zero : ∑ x ∈ (mem_finitelySupportedSeqSet_iff.mp hdiff_fin).toFinset,
      diff x • metaplecticTranslate S x.1 φ = 0 := by
    rw [← hs.tsum_eq, ← metaplecticSeries_def, hdiff_series]
  have hzero_on := linearIndependent_iff'.mp
    ((linearIndependent_metaplecticTranslate S hφ).comp Subtype.val Subtype.val_injective)
    (mem_finitelySupportedSeqSet_iff.mp hdiff_fin).toFinset diff hsum_zero
  ext x; have hdx : diff x = 0 := by
    by_cases hx : x ∈ (mem_finitelySupportedSeqSet_iff.mp hdiff_fin).toFinset
    · exact hzero_on x hx
    · by_contra hne; exact hx ((mem_finitelySupportedSeqSet_iff.mp hdiff_fin).mem_toFinset.mpr hne)
  dsimp only [diff] at hdx; rw [lp.coeFn_sub, Pi.sub_apply] at hdx; exact sub_eq_zero.mp hdx

private lemma lpPhaseEquiv_metaplecticSeries_of_not_nonCollinear
    (S : Matrix.symplecticGroup (Fin d) ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {c : lp (fun _ : ↥Λ ↦ ℂ) 2} (hc : c ∉ nonCollinearSeqSet Λ) :
    Gabor.LpPhaseEquiv (metaplecticSeries S Λ φ c) (metaplecticConjSeries S Λ φ c) := by
  rw [mem_nonCollinearSeqSet_iff, not_not] at hc; obtain ⟨α, hα⟩ := hc
  rw [Gabor.lpPhaseEquiv_iff]; refine ⟨2 * α, ?_⟩
  have hfn : (c : ↥Λ → ℂ) = fun x ↦ Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) * star (c x) := by
    ext x; obtain ⟨r, hr⟩ := hα x
    have hstar : star (Complex.exp (Complex.I * (α : ℂ))) = Complex.exp (-Complex.I * (α : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [mul_comm]
    rw [hr, star_mul', hstar, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [metaplecticConjSeries_def, ← metaplecticSeries_def,
    ← metaplecticSeries_smul S Λ φ (Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ))), ← hfn]

/-- Finitely supported non-equivalence criterion: for `φ ≠ 0` and `c ∈ c₀₀(Λ)`,
`¬ Gabor.LpPhaseEquiv f f_× ↔ c ∈ ℓ²_𝒪(Λ)`. -/
theorem not_lpPhaseEquiv_metaplecticSeries_iff_of_finitelySupported
    (S : Matrix.symplecticGroup (Fin d) ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d)))
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hφ : φ ≠ 0)
    {c : lp (fun _ : ↥Λ ↦ ℂ) 2} (hc : c ∈ finitelySupportedSeqSet Λ) :
    ¬ Gabor.LpPhaseEquiv (metaplecticSeries S Λ φ c) (metaplecticConjSeries S Λ φ c) ↔
      c ∈ nonCollinearSeqSet Λ := by
  refine ⟨fun hnot ↦ by_contra fun hnc ↦
    hnot (lpPhaseEquiv_metaplecticSeries_of_not_nonCollinear S Λ φ hnc), fun hnc hpe ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := Gabor.lpPhaseEquiv_iff.mp hpe; let z := Complex.exp (Complex.I * (θ : ℂ))
  rw [metaplecticConjSeries_eq_metaplecticSeries_lpConj, ← metaplecticSeries_lp_smul] at hθ
  have hceq := metaplecticSeries_injOn_finitelySupported hφ hc
    (smul_mem_finitelySupportedSeqSet z (lpConj_mem_finitelySupportedSeqSet_iff.mpr hc)) hθ
  refine (mem_nonCollinearSeqSet_iff_not_phaseEquiv_conj.mp hnc)
    (Gabor.phaseEquiv_iff.mpr ⟨θ, fun x ↦ ?_⟩)
  simpa [z, lp.coeFn_smul] using congrArg (fun u : lp (fun _ : ↥Λ ↦ ℂ) 2 ↦ u x) hceq

/-- Two-sided essential bounds on `periodization Λ ψ` over `fundamentalDomain B` extend to `ℝ^d`. -/
theorem ae_periodization_bounds_of_restrict_fundamentalDomain
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {B : Matrix.GeneralLinearGroup (Fin d) ℝ}
    (hB : (matrixLattice B : Set (EuclideanSpace ℝ (Fin d))) = Λ)
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (A_low B_high : ℝ) :
    (∀ᵐ t ∂(volume.restrict (fundamentalDomain B)),
      A_low ≤ periodization Λ ψ t ∧ periodization Λ ψ t ≤ B_high) ↔
    (∀ᵐ t ∂volume, A_low ≤ periodization Λ ψ t ∧ periodization Λ ψ t ≤ B_high) := by
  refine ⟨fun hfd ↦ ?_, ae_restrict_of_ae⟩
  have hΛ : IsEuclidLattice Λ := ⟨B, hB.symm⟩
  have : MeasurableVAdd (matrixLattice B) (EuclideanSpace ℝ (Fin d)) :=
    (inferInstance : MeasurableVAdd (matrixLattice B).toAddSubgroup _)
  have : VAddInvariantMeasure (matrixLattice B) (EuclideanSpace ℝ (Fin d)) volume :=
    (inferInstance : VAddInvariantMeasure (matrixLattice B).toAddSubgroup _ volume)
  have : Countable ↥(matrixLattice B) := (matrixLatticeEquiv B).symm.injective.countable
  let E := {t | ¬ (A_low ≤ periodization Λ ψ t ∧ periodization Λ ψ t ≤ B_high)}
  have hE_meas : MeasurableSet E := by
    rw [show E = (periodization Λ ψ ⁻¹' Set.Icc A_low B_high)ᶜ by ext t; simp [E, Set.mem_Icc]]
    exact ((measurable_periodization hΛ ψ) measurableSet_Icc).compl
  have hEF : volume (E ∩ fundamentalDomain B) = 0 := by
    rw [← Measure.restrict_apply hE_meas, ← ae_iff]; exact hfd
  rw [ae_iff]
  refine (isAddFundamentalDomain_fundamentalDomain B).measure_zero_of_invariant E (fun g ↦ ?_) hEF
  ext t; rw [Set.mem_vadd_set_iff_neg_vadd_mem]
  change ¬ (A_low ≤ periodization Λ ψ (-g.1 + t) ∧ periodization Λ ψ (-g.1 + t) ≤ B_high) ↔
    ¬ (A_low ≤ periodization Λ ψ t ∧ periodization Λ ψ t ≤ B_high)
  rw [add_comm (-g.1) t, periodization_add_mem hΛ ψ t (hB ▸ (matrixLattice B).neg_mem g.2)]

/-- A positive essential lower bound on `𝔭_{Λ^*}[μ(S)⁻¹ φ]` forces `φ ≠ 0`. -/
theorem ne_zero_of_pos_periodization_bound (S : Matrix.symplecticGroup (Fin d) ℝ)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {A_low : ℝ} (hA_pos : 0 < A_low)
    (hlow : ∀ᵐ t ∂volume,
      A_low ≤ periodization (reciprocalLattice Λ) ((Gabor.metaplecticOp S).symm φ) t) : φ ≠ 0 := by
  rintro rfl; obtain ⟨t, ht⟩ := hlow.exists
  have h0 : periodization (reciprocalLattice Λ) ((Gabor.metaplecticOp S).symm 0) t = 0 := by
    simp [periodization_apply, periodizationENNReal_apply]
  linarith [ht, h0]

/-- Square-summable non-equivalence criterion under two-sided essential periodization bounds on
`ℝ^d`: if `0 < A_low ≤ 𝔭_{Λ^*}[μ(S)⁻¹ φ](t) ≤ B_high` a.e., then `f ≁ f_× ↔ c ∈ ℓ²_𝒪(Λ)`. -/
theorem not_lpPhaseEquiv_metaplecticSeries_iff_of_periodization_bounds
    (S : Matrix.symplecticGroup (Fin d) ℝ) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {A_low B_high : ℝ} (hA_pos : 0 < A_low)
    (hbounds : ∀ᵐ t ∂volume,
      A_low ≤ periodization (reciprocalLattice Λ) ((Gabor.metaplecticOp S).symm φ) t ∧
        periodization (reciprocalLattice Λ) ((Gabor.metaplecticOp S).symm φ) t ≤ B_high)
    (c : lp (fun _ : ↥Λ ↦ ℂ) 2) :
    ¬ Gabor.LpPhaseEquiv (metaplecticSeries S Λ φ c) (metaplecticConjSeries S Λ φ c) ↔
      c ∈ nonCollinearSeqSet Λ := by
  refine ⟨fun hnot ↦ by_contra fun hnc ↦
    hnot (lpPhaseEquiv_metaplecticSeries_of_not_nonCollinear S Λ φ hnc), fun hnc hpe ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := Gabor.lpPhaseEquiv_iff.mp hpe; let ψ := (Gabor.metaplecticOp S).symm φ
  have hmem : MemLp (periodization (reciprocalLattice Λ) ψ) ∞ volume :=
    (memLp_top_periodization_iff (isEuclidLattice_reciprocalLattice hΛ) ψ volume).mpr
      ⟨B_high, hA_pos.le.trans (by obtain ⟨t, ht⟩ := hbounds.exists; exact ht.1.trans ht.2),
        hbounds.mono fun _ ht ↦ ht.2⟩
  obtain ⟨_, _, _, hsumm⟩ := exists_pos_isBesselFamily_euclidTranslateLp hΛ hmem
  let z := Complex.exp (Complex.I * (θ : ℂ))
  let U := (Gabor.metaplecticOp S).toLinearIsometry.toContinuousLinearMap
  have hmap_series : ∀ d_seq : lp (fun _ : ↥Λ ↦ ℂ) 2,
      (Gabor.metaplecticOp S).symm (metaplecticSeries S Λ φ d_seq) =
        ∑' x : ↥Λ, d_seq x • Gabor.euclidTranslateLp x.1 ψ := fun d_seq ↦ by
    have hs : HasSum (fun x : ↥Λ ↦ d_seq x • metaplecticTranslate S x.1 φ)
        (U (∑' x : ↥Λ, d_seq x • Gabor.euclidTranslateLp x.1 ψ)) := by
      simpa only [Function.comp_def, map_smul, U, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, metaplecticTranslate_apply, ψ] using
        (hsumm d_seq).hasSum.mapL U
    rw [metaplecticSeries_def, hs.tsum_eq]; exact (Gabor.metaplecticOp S).symm_apply_apply _
  rw [metaplecticConjSeries_eq_metaplecticSeries_lpConj, ← metaplecticSeries_lp_smul] at hθ
  have hsymm_eq := congrArg (Gabor.metaplecticOp S).symm hθ
  rw [hmap_series c, hmap_series (z • lpConj c)] at hsymm_eq
  have hsub_has := (hsumm c).hasSum.sub (hsumm (z • lpConj c)).hasSum
  rw [hsymm_eq, sub_self] at hsub_has
  have hdiff_has : HasSum (fun x : ↥Λ ↦ ((c - z • lpConj c : lp (fun _ : ↥Λ ↦ ℂ) 2) x) •
      Gabor.euclidTranslateLp x.1 ψ) 0 := by
    simpa only [lp.coeFn_sub, Pi.sub_apply, sub_smul] using hsub_has
  have hceq : c = z • lpConj c := sub_eq_zero.mp
    (eq_zero_of_hasSum_euclidTranslateLp_eq_zero hΛ hA_pos hbounds hdiff_has)
  refine (mem_nonCollinearSeqSet_iff_not_phaseEquiv_conj.mp hnc)
    (Gabor.phaseEquiv_iff.mpr ⟨θ, fun x ↦ ?_⟩)
  simpa [z, lp.coeFn_smul] using congrArg (fun u : lp (fun _ : ↥Λ ↦ ℂ) 2 ↦ u x) hceq

/-- Fundamental-domain form of square-summable non-equivalence on `matrixLattice M`. -/
theorem not_lpPhaseEquiv_metaplecticSeries_iff_of_periodization_bounds_matrixLattice
    (S : Matrix.symplecticGroup (Fin d) ℝ) (M : Matrix.GeneralLinearGroup (Fin d) ℝ)
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {A_low B_high : ℝ} (hA_pos : 0 < A_low)
    (hbounds : ∀ᵐ t ∂(volume.restrict (fundamentalDomain (dualMatrix M))),
      A_low ≤ periodization (reciprocalLattice (matrixLattice M))
          ((Gabor.metaplecticOp S).symm φ) t ∧
        periodization (reciprocalLattice (matrixLattice M))
          ((Gabor.metaplecticOp S).symm φ) t ≤ B_high)
    (c : lp (fun _ : ↥(matrixLattice M) ↦ ℂ) 2) :
    ¬ Gabor.LpPhaseEquiv (metaplecticSeries S (matrixLattice M) φ c)
        (metaplecticConjSeries S (matrixLattice M) φ c) ↔
      c ∈ nonCollinearSeqSet (matrixLattice M) :=
  not_lpPhaseEquiv_metaplecticSeries_iff_of_periodization_bounds S
    (isEuclidLattice_matrixLattice M) hA_pos
    ((ae_periodization_bounds_of_restrict_fundamentalDomain
      (reciprocalLattice_matrixLattice M).symm _ A_low B_high).mp hbounds) c

private def finitelySupportedSubmodule (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    Submodule ℂ (lp (fun _ : ↥Λ ↦ ℂ) 2) where
  carrier := finitelySupportedSeqSet Λ
  zero_mem' := zero_mem_finitelySupportedSeqSet Λ
  add_mem' := add_mem_finitelySupportedSeqSet
  smul_mem' z _ hc := smul_mem_finitelySupportedSeqSet z hc

private def metaplecticSeriesFinitelySupportedLM (S : Matrix.symplecticGroup (Fin d) ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    finitelySupportedSubmodule Λ →ₗ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) where
  toFun x := metaplecticSeries S Λ φ x.1
  map_add' x y := metaplecticSeries_add_of_finitelySupported S φ x.2 y.2
  map_smul' z x := metaplecticSeries_lp_smul S Λ φ z x.1

/-- Image of a finitely supported infinite-dimensional complex cone under `metaplecticSeries`. -/
theorem isInfiniteDimCone_complex_image_metaplecticSeries
    (S : Matrix.symplecticGroup (Fin d) ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d)))
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hφ : φ ≠ 0)
    {C : Set (lp (fun _ : ↥Λ ↦ ℂ) 2)} (hC_fin : C ⊆ finitelySupportedSeqSet Λ)
    (hC : IsInfiniteDimCone ℂ C) :
    IsInfiniteDimCone ℂ ((fun c : lp (fun _ : ↥Λ ↦ ℂ) 2 ↦ metaplecticSeries S Λ φ c) '' C) := by
  let F := finitelySupportedSubmodule Λ
  obtain ⟨hC_pos, hC_inf⟩ := (isInfiniteDimCone_iff ℂ).mp hC
  have hC'_cone : IsInfiniteDimCone ℂ {x : F | x.1 ∈ C} := (isInfiniteDimCone_iff ℂ).mpr
    ⟨isPositiveCone_iff.mpr fun x hx κ hκ ↦ isPositiveCone_iff.mp hC_pos x.1 hx κ hκ,
      fun W hW hsub ↦ by
        have : Module.Finite ℂ W := hW
        have : Module.Finite ℂ (W.map F.subtype) := Module.Finite.map W F.subtype
        exact hC_inf (W.map F.subtype) this fun c hc ↦ ⟨⟨c, hC_fin hc⟩, hsub hc, rfl⟩⟩
  let L := metaplecticSeriesFinitelySupportedLM S Λ φ
  have himg : L '' {x : F | x.1 ∈ C} =
      (fun c : lp (fun _ : ↥Λ ↦ ℂ) 2 ↦ metaplecticSeries S Λ φ c) '' C :=
    Set.ext fun _ ↦
      ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨x.1, hx, hfx⟩, fun ⟨c, hc, hfc⟩ ↦ ⟨⟨c, hC_fin hc⟩, hc, hfc⟩⟩
  rw [← himg]
  exact hC'_cone.image_of_injective L (fun r x ↦ metaplecticSeries_real_smul S Λ φ r x.1)
    fun x y hxy ↦ Subtype.ext (metaplecticSeries_injOn_finitelySupported hφ x.2 y.2 hxy)

/-- Image of a finitely supported infinite-dimensional real cone under `metaplecticSeries`. -/
theorem isInfiniteDimCone_real_image_metaplecticSeries
    (S : Matrix.symplecticGroup (Fin d) ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d)))
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hφ : φ ≠ 0)
    {C : Set (lp (fun _ : ↥Λ ↦ ℂ) 2)} (hC_fin : C ⊆ finitelySupportedSeqSet Λ)
    (hC : IsInfiniteDimCone ℝ C) :
    IsInfiniteDimCone ℝ ((fun c : lp (fun _ : ↥Λ ↦ ℂ) 2 ↦ metaplecticSeries S Λ φ c) '' C) := by
  let F : Submodule ℝ (lp (fun _ : ↥Λ ↦ ℂ) 2) := (finitelySupportedSubmodule Λ).restrictScalars ℝ
  obtain ⟨hC_pos, hC_inf⟩ := (isInfiniteDimCone_iff ℝ).mp hC
  have hC'_cone : IsInfiniteDimCone ℝ {x : F | x.1 ∈ C} := (isInfiniteDimCone_iff ℝ).mpr
    ⟨isPositiveCone_iff.mpr fun x hx κ hκ ↦ isPositiveCone_iff.mp hC_pos x.1 hx κ hκ,
      fun W hW hsub ↦ by
        have : Module.Finite ℝ W := hW
        have : Module.Finite ℝ (W.map F.subtype) := Module.Finite.map W F.subtype
        exact hC_inf (W.map F.subtype) this fun c hc ↦ ⟨⟨c, hC_fin hc⟩, hsub hc, rfl⟩⟩
  let L := (metaplecticSeriesFinitelySupportedLM S Λ φ).restrictScalars ℝ
  have himg : L '' {x : F | x.1 ∈ C} =
      (fun c : lp (fun _ : ↥Λ ↦ ℂ) 2 ↦ metaplecticSeries S Λ φ c) '' C :=
    Set.ext fun _ ↦
      ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨x.1, hx, hfx⟩, fun ⟨c, hc, hfc⟩ ↦ ⟨⟨c, hC_fin hc⟩, hc, hfc⟩⟩
  rw [← himg]
  exact hC'_cone.image_of_injective L (fun r x ↦ L.map_smul r x)
    fun x y hxy ↦ Subtype.ext (metaplecticSeries_injOn_finitelySupported hφ x.2 y.2 hxy)

end NonEquivalence

/-! ### 7. Sampled STFT phase-retrieval uniqueness pairs -/

section UniquenessPair

variable {d : ℕ}

/-- Sampled STFT phase-retrieval uniqueness pair `(g, ℒ)` on `L²(ℝ^d, ℂ)`. -/
def IsUniquenessPair (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
    (∀ z ∈ ℒ, ‖Gabor.euclidStft g f z.1 z.2‖ = ‖Gabor.euclidStft g h z.1 z.2‖) →
      Gabor.LpPhaseEquiv f h
theorem isUniquenessPair_def (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsUniquenessPair g ℒ = ∀ f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ z ∈ ℒ, ‖Gabor.euclidStft g f z.1 z.2‖ = ‖Gabor.euclidStft g h z.1 z.2‖) →
        Gabor.LpPhaseEquiv f h := by rfl
@[simp, grind =] theorem isUniquenessPair_iff
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    IsUniquenessPair g ℒ ↔ ∀ f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ z ∈ ℒ, ‖Gabor.euclidStft g f z.1 z.2‖ = ‖Gabor.euclidStft g h z.1 z.2‖) →
        Gabor.LpPhaseEquiv f h := by rfl

/-- Monotonicity of `IsUniquenessPair` in the sampling set: enlarging `ℒ₁ ⊆ ℒ₂` preserves
uniqueness. -/
theorem IsUniquenessPair.mono {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {ℒ₁ ℒ₂ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hsub : ℒ₁ ⊆ ℒ₂) (h₁ : IsUniquenessPair g ℒ₁) : IsUniquenessPair g ℒ₂ :=
  fun f h heq ↦ h₁ f h fun z hz ↦ heq z (hsub hz)

end UniquenessPair

end Papers.arxiv_2207_05628
