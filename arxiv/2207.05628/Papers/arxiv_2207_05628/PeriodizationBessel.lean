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

public import PaperLib.Analysis.Gabor.Multidim.ShortTimeFourier
public import PaperLib.Analysis.InnerProductSpace.MinimalFrame
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Papers.arxiv_2207_05628.Lattices

import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Shift-Invariant Spaces and Periodization Bessel Bounds

This module formalizes classical lattice shift-invariant spaces `𝒱_Λ(φ) ⊆ L²(ℝ^d)`, extended and
real-valued Fourier-domain lattice periodizations `𝔭_Λ[φ]`, fundamental-domain Parseval identities
and Fourier uniqueness on `𝒫(Λ^*)`, and the Bessel synthesis condition for Euclidean lattice
translates `{T_λ φ : λ ∈ Λ}` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2207.05628».shiftInvariantSpace`,
  `Papers.«arxiv-2207.05628».euclidTranslateLp_mem_shiftInvariantSpace`:
  principal shift-invariant subspace `𝒱_Λ(φ) ⊆ L²(ℝ^d)` and its `Λ`-shift invariance.
* `Papers.«arxiv-2207.05628».periodizationENNReal`, `Papers.«arxiv-2207.05628».periodization`,
  `Papers.«arxiv-2207.05628».lintegral_periodizationENNReal_fundamentalDomain`,
  `Papers.«arxiv-2207.05628».ae_summable_periodization`:
  extended and real-valued periodization `𝔭_Λ[φ]`, Plancherel fundamental-domain identity,
  almost-everywhere finiteness/summability, `Λ`-periodicity, and generator-independent `L^∞` bounds.
* `Papers.«arxiv-2207.05628».dualDomainFourierCoeff`,
  `Papers.«arxiv-2207.05628».tsum_norm_dualDomainFourierCoeff_sq`,
  `Papers.«arxiv-2207.05628».ae_eq_zero_iff_forall_dualDomainFourierCoeff_eq_zero`:
  Parseval's identity and Fourier uniqueness on `𝒫(Λ^*)`.
* `Papers.«arxiv-2207.05628».norm_sum_euclidTranslateLp_sq_le`,
  `Papers.«arxiv-2207.05628».exists_pos_isBesselFamily_euclidTranslateLp_matrixLattice`,
  `Papers.«arxiv-2207.05628».exists_pos_isBesselFamily_euclidTranslateLp`:
  finite synthesis `L²` bound and Bessel/unconditional convergence of `{T_λ φ : λ ∈ Λ}` when
  `𝔭_{Λ^*}[φ] ∈ L^∞(𝒫(Λ^*))`.

## Source correspondence

Corresponds to `arXiv:2207.05628` (`main.tex`):
* Section 2.4 (`\eqref{classical_si_space}`, `\label{prop:bessel_condition}`) and Appendix A
  (`\label{appendix:A}`): shift-invariant spaces, periodization `𝔭_Λ[φ]`, Parseval on `𝒫(Λ^*)`,
  and Bessel synthesis condition.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_05628

open MeasureTheory Filter Topology Set Module Matrix
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ComplexConjugate

/-! ### 1. Classical shift-invariant space `𝒱_Λ(φ)` -/

section ShiftInvariantSpace

variable {d : ℕ}

/-- Principal shift-invariant subspace `𝒱_Λ(φ) = closure (span_ℂ {T_λ φ : λ ∈ Λ})` of `L²(ℝ^d)`. -/
def shiftInvariantSpace (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  (Submodule.span ℂ (Set.range fun x : ↥Λ ↦ Gabor.euclidTranslateLp x.1 φ)).topologicalClosure

theorem shiftInvariantSpace_def (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    shiftInvariantSpace Λ φ =
      (Submodule.span ℂ (Set.range fun x : ↥Λ ↦
        Gabor.euclidTranslateLp x.1 φ)).topologicalClosure := by rfl

/-- `shiftInvariantSpace Λ φ` is topologically closed in `L²(ℝ^d)`. -/
theorem isClosed_shiftInvariantSpace (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    IsClosed
      (shiftInvariantSpace Λ φ : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) :=
  Submodule.isClosed_topologicalClosure _

/-- Every generator `T_x φ` with `x ∈ Λ` belongs to `shiftInvariantSpace Λ φ`. -/
theorem euclidTranslateLp_mem_shiftInvariantSpace_self {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Λ) :
    Gabor.euclidTranslateLp x φ ∈ shiftInvariantSpace Λ φ := by
  rw [shiftInvariantSpace_def]
  exact Submodule.le_topologicalClosure _ <| Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩

/-- Finite linear combinations of translates `T_x φ` (`x ∈ Λ`) belong to
`shiftInvariantSpace Λ φ`. -/
theorem sum_smul_euclidTranslateLp_mem_shiftInvariantSpace (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (s : Finset ↥Λ) (c : ↥Λ → ℂ) :
    (∑ x ∈ s, c x • Gabor.euclidTranslateLp x.1 φ) ∈ shiftInvariantSpace Λ φ :=
  (shiftInvariantSpace Λ φ).sum_mem fun x _ ↦
    (shiftInvariantSpace Λ φ).smul_mem (c x) (euclidTranslateLp_mem_shiftInvariantSpace_self φ x.2)

/-- Every convergent series `∑' x : ↥Λ, c x • T_x φ` belongs to `shiftInvariantSpace Λ φ`. -/
theorem mem_shiftInvariantSpace_of_hasSum {Λ : Set (EuclideanSpace ℝ (Fin d))}
    {φ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} {c : ↥Λ → ℂ}
    (hf : HasSum (fun x : ↥Λ ↦ c x • Gabor.euclidTranslateLp x.1 φ) f) :
    f ∈ shiftInvariantSpace Λ φ :=
  (isClosed_shiftInvariantSpace Λ φ).mem_of_tendsto hf
    (Eventually.of_forall fun s ↦ sum_smul_euclidTranslateLp_mem_shiftInvariantSpace Λ φ s c)

/-- Shift-invariance of `shiftInvariantSpace Λ φ` under `T_y` (`y ∈ Λ`) whenever `Λ` is closed
under addition. -/
theorem euclidTranslateLp_mem_shiftInvariantSpace_of_add_mem {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hadd : ∀ x ∈ Λ, ∀ y ∈ Λ, x + y ∈ Λ)
    {φ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : f ∈ shiftInvariantSpace Λ φ) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Λ) :
    Gabor.euclidTranslateLp y f ∈ shiftInvariantSpace Λ φ := by
  let T := (Gabor.euclidTranslateLp y).toLinearIsometry.toContinuousLinearMap
  have hcl : IsClosed ((shiftInvariantSpace Λ φ).comap T.toLinearMap :
      Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) :=
    (isClosed_shiftInvariantSpace Λ φ).preimage T.continuous
  have hle : shiftInvariantSpace Λ φ ≤ (shiftInvariantSpace Λ φ).comap T.toLinearMap := by
    rw [shiftInvariantSpace_def]
    refine Submodule.topologicalClosure_minimal _ ?_ hcl
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    change Gabor.euclidTranslateLp y (Gabor.euclidTranslateLp x.1 φ) ∈ shiftInvariantSpace Λ φ
    rw [← Gabor.euclidTranslateLp_add]
    exact euclidTranslateLp_mem_shiftInvariantSpace_self φ (hadd y hy x.1 x.2)
  exact hle hf

/-- Shift-invariance of `shiftInvariantSpace Λ φ` for a Euclidean lattice `Λ`. -/
theorem euclidTranslateLp_mem_shiftInvariantSpace {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) {φ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : f ∈ shiftInvariantSpace Λ φ) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Λ) :
    Gabor.euclidTranslateLp y f ∈ shiftInvariantSpace Λ φ :=
  euclidTranslateLp_mem_shiftInvariantSpace_of_add_mem
    (fun _ hx _ hy' ↦ add_mem_of_isEuclidLattice hΛ hx hy') hf hy

end ShiftInvariantSpace

/-! ### 2. Lattice periodization `𝔭_Λ[φ]` and guarded `ℝ≥0∞` / `ℝ` bridges -/

section Periodization

variable {d : ℕ}

/-- Extended-nonnegative-real `Λ`-periodization `∑' x : ↥Λ, ‖𝓕 φ (t + x)‖ₑ ^ 2` of `|𝓕 φ|^2`. -/
def periodizationENNReal (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (t : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∑' x : ↥Λ,
    ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ :
      EuclideanSpace ℝ (Fin d) → ℂ) (t + x.1)‖ₑ ^ 2

theorem periodizationENNReal_def (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    periodizationENNReal Λ φ = fun t ↦
      ∑' x : ↥Λ,
        ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ :
          EuclideanSpace ℝ (Fin d) → ℂ) (t + x.1)‖ₑ ^ 2 := by rfl

@[simp, grind =] theorem periodizationENNReal_apply (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (t : EuclideanSpace ℝ (Fin d)) :
    periodizationENNReal Λ φ t =
      ∑' x : ↥Λ,
        ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ :
          EuclideanSpace ℝ (Fin d) → ℂ) (t + x.1)‖ₑ ^ 2 := by rfl

/-- Real-valued `Λ`-periodization `𝔭_Λ[φ](t) = (periodizationENNReal Λ φ t).toReal`. -/
def periodization (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (periodizationENNReal Λ φ t).toReal

theorem periodization_def (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    periodization Λ φ = fun t ↦ (periodizationENNReal Λ φ t).toReal := by rfl

theorem periodization_apply (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (t : EuclideanSpace ℝ (Fin d)) :
    periodization Λ φ t = (periodizationENNReal Λ φ t).toReal := by rfl

@[simp] theorem periodization_nonneg (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (t : EuclideanSpace ℝ (Fin d)) :
    0 ≤ periodization Λ φ t :=
  ENNReal.toReal_nonneg

private lemma measurable_fourier_enorm_sq
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (v : EuclideanSpace ℝ (Fin d)) :
    Measurable fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ :
        EuclideanSpace ℝ (Fin d) → ℂ) (t + v)‖ₑ ^ 2 := by
  have hm : Measurable (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ :
      EuclideanSpace ℝ (Fin d) → ℂ) :=
    (Lp.stronglyMeasurable _).measurable
  exact ((hm.comp (measurable_id.add_const v)).eNorm).pow_const 2

/-- Measurability of `periodizationENNReal Λ φ` for any countable set `Λ ⊆ ℝ^d`. -/
theorem measurable_periodizationENNReal_of_countable {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : Λ.Countable) (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Measurable (periodizationENNReal Λ φ) := by
  have : Countable ↥Λ := hΛ.to_subtype
  rw [periodizationENNReal_def]
  exact Measurable.tsum fun x : ↥Λ ↦ measurable_fourier_enorm_sq φ x.1

/-- Measurability of `periodizationENNReal Λ φ` for a Euclidean lattice `Λ`. -/
theorem measurable_periodizationENNReal {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Measurable (periodizationENNReal Λ φ) := by
  obtain ⟨A, rfl⟩ := hΛ
  exact measurable_periodizationENNReal_of_countable
    (Set.countable_coe_iff.mp (matrixLatticeEquiv A).symm.injective.countable) φ

/-- Measurability of `periodization Λ φ` for a Euclidean lattice `Λ`. -/
theorem measurable_periodization {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Measurable (periodization Λ φ) :=
  ENNReal.measurable_toReal.comp (measurable_periodizationENNReal hΛ φ)

/-- Almost-everywhere strong measurability of `periodization Λ φ` with respect to any measure `μ`
when `Λ` is a Euclidean lattice. -/
theorem aestronglyMeasurable_periodization {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    AEStronglyMeasurable (periodization Λ φ) μ :=
  (measurable_periodization hΛ φ).aestronglyMeasurable

/-- `Λ`-periodicity of `periodizationENNReal Λ φ` when `Λ` is a Euclidean lattice. -/
theorem periodizationENNReal_add_mem {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (t : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Λ) :
    periodizationENNReal Λ φ (t + y) = periodizationENNReal Λ φ t := by
  let e : ↥Λ ≃ ↥Λ :=
    { toFun := fun x ↦ ⟨y + x.1, add_mem_of_isEuclidLattice hΛ hy x.2⟩
      invFun := fun x ↦ ⟨-y + x.1, add_mem_of_isEuclidLattice hΛ
        (neg_mem_of_isEuclidLattice hΛ hy) x.2⟩
      left_inv := fun x ↦ Subtype.ext (neg_add_cancel_left y x.1)
      right_inv := fun x ↦ Subtype.ext (add_neg_cancel_left y x.1) }
  rw [periodizationENNReal_apply, periodizationENNReal_apply]
  refine (tsum_congr fun x ↦ ?_).trans (e.tsum_eq fun x ↦
    ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ :
      EuclideanSpace ℝ (Fin d) → ℂ) (t + x.1)‖ₑ ^ 2)
  rw [add_assoc]
  rfl

/-- `Λ`-periodicity of `periodization Λ φ` when `Λ` is a Euclidean lattice. -/
theorem periodization_add_mem {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (t : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Λ) :
    periodization Λ φ (t + y) = periodization Λ φ t := by
  rw [periodization_apply, periodization_apply, periodizationENNReal_add_mem hΛ φ t hy]

private lemma lintegral_enorm_sq_eq_enorm_sq
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∫⁻ t, ‖(ψ : EuclideanSpace ℝ (Fin d) → ℂ) t‖ₑ ^ 2 ∂volume) = ‖ψ‖ₑ ^ 2 := by
  have he : ‖ψ‖ₑ = eLpNorm ψ 2 volume := by
    rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top ψ).ne]
  rw [he, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable ψ)]
  simp_rw [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]

/-- Plancherel-tiling identity: the Lebesgue integral of `periodizationENNReal (matrixLattice A) φ`
over `fundamentalDomain A` equals `‖φ‖ₑ ^ 2`. -/
theorem lintegral_periodizationENNReal_fundamentalDomain
    (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∫⁻ t in fundamentalDomain A, periodizationENNReal (matrixLattice A) φ t ∂volume = ‖φ‖ₑ ^ 2 := by
  let ψ := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ
  have : MeasurableVAdd (matrixLattice A) (EuclideanSpace ℝ (Fin d)) :=
    (inferInstance : MeasurableVAdd (matrixLattice A).toAddSubgroup _)
  have : VAddInvariantMeasure (matrixLattice A) (EuclideanSpace ℝ (Fin d)) volume :=
    (inferInstance : VAddInvariantMeasure (matrixLattice A).toAddSubgroup _ volume)
  have : Countable ↥(matrixLattice A) := (matrixLatticeEquiv A).symm.injective.countable
  calc ∫⁻ t in fundamentalDomain A, periodizationENNReal (matrixLattice A) φ t ∂volume
      = ∑' x : ↥(matrixLattice A),
          ∫⁻ t in fundamentalDomain A,
            ‖(ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + x.1)‖ₑ ^ 2 ∂volume := by
        simp only [periodizationENNReal_apply]
        exact lintegral_tsum fun x ↦ (measurable_fourier_enorm_sq φ x.1).aemeasurable
    _ = ∑' x : ↥(matrixLattice A),
          ∫⁻ t in fundamentalDomain A,
            ‖(ψ : EuclideanSpace ℝ (Fin d) → ℂ) (x +ᵥ t)‖ₑ ^ 2 ∂volume :=
        tsum_congr fun x ↦ by simp_rw [add_comm _ x.1]; rfl
    _ = ∫⁻ t, ‖(ψ : EuclideanSpace ℝ (Fin d) → ℂ) t‖ₑ ^ 2 ∂volume :=
        ((isAddFundamentalDomain_fundamentalDomain A).lintegral_eq_tsum''
          (fun t ↦ ‖(ψ : EuclideanSpace ℝ (Fin d) → ℂ) t‖ₑ ^ 2)).symm
    _ = ‖ψ‖ₑ ^ 2 := lintegral_enorm_sq_eq_enorm_sq ψ
    _ = ‖φ‖ₑ ^ 2 := by simp [ψ, eNorm_eq_nnNorm]

/-- Pointwise summability and `tsum` formula for `periodization Λ φ t` whenever
`periodizationENNReal Λ φ t < ⊤`. -/
theorem summable_and_periodization_eq_tsum_of_lt_top {Λ : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {t : EuclideanSpace ℝ (Fin d)} (ht : periodizationENNReal Λ φ t < ⊤) :
    Summable (fun x : ↥Λ ↦
      ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ :
        EuclideanSpace ℝ (Fin d) → ℂ) (t + x.1)‖ ^ 2) ∧
    periodization Λ φ t = ∑' x : ↥Λ,
      ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ :
        EuclideanSpace ℝ (Fin d) → ℂ) (t + x.1)‖ ^ 2 := by
  let f : ↥Λ → ℝ≥0 := fun x ↦
    ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ :
      EuclideanSpace ℝ (Fin d) → ℂ) (t + x.1)‖₊ ^ 2
  have heq : periodizationENNReal Λ φ t = ∑' x : ↥Λ, (f x : ℝ≥0∞) := by
    rw [periodizationENNReal_apply]
    exact tsum_congr fun x ↦ by simp [f, eNorm_eq_nnNorm]
  have hf_sum : Summable f := ENNReal.tsum_coe_ne_top_iff_summable.mp (heq ▸ ht.ne)
  have hf_real : Summable (fun x : ↥Λ ↦ (f x : ℝ)) := NNReal.summable_coe.mpr hf_sum
  refine ⟨by simpa [f] using hf_real, ?_⟩
  rw [periodization_apply, heq, ← ENNReal.coe_tsum hf_sum, ENNReal.coe_toReal, NNReal.coe_tsum]
  rfl

/-- For every Euclidean lattice `Λ` and `φ ∈ L²(ℝ^d)`, `periodizationENNReal Λ φ t < ⊤` for
almost every `t ∈ ℝ^d`. -/
theorem ae_periodizationENNReal_lt_top {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ t ∂volume, periodizationENNReal Λ φ t < ⊤ := by
  obtain ⟨A, rfl⟩ := hΛ
  have : MeasurableVAdd (matrixLattice A) (EuclideanSpace ℝ (Fin d)) :=
    (inferInstance : MeasurableVAdd (matrixLattice A).toAddSubgroup _)
  have : VAddInvariantMeasure (matrixLattice A) (EuclideanSpace ℝ (Fin d)) volume :=
    (inferInstance : VAddInvariantMeasure (matrixLattice A).toAddSubgroup _ volume)
  have : Countable ↥(matrixLattice A) := (matrixLatticeEquiv A).symm.injective.countable
  have hmeas := measurable_periodizationENNReal (isEuclidLattice_matrixLattice A) φ
  have hlt_fd : ∀ᵐ t ∂(volume.restrict (fundamentalDomain A)),
      periodizationENNReal (matrixLattice A) φ t < ⊤ := by
    refine ae_lt_top hmeas ?_
    rw [lintegral_periodizationENNReal_fundamentalDomain]
    exact (ENNReal.pow_lt_top eNorm_lt_top).ne
  let E : Set (EuclideanSpace ℝ (Fin d)) := {t | ¬ periodizationENNReal (matrixLattice A) φ t < ⊤}
  have hE_meas : MeasurableSet E := by
    have : E = periodizationENNReal (matrixLattice A) φ ⁻¹' Set.Ici ⊤ := by
      ext t; simp [E]
    rw [this]
    exact hmeas measurableSet_Ici
  have hEF : volume (E ∩ fundamentalDomain A) = 0 := by
    rw [← Measure.restrict_apply hE_meas, ← ae_iff]
    exact hlt_fd
  rw [ae_iff]
  refine (isAddFundamentalDomain_fundamentalDomain A).measure_zero_of_invariant E (fun g ↦ ?_) hEF
  ext t
  rw [Set.mem_vadd_set_iff_neg_vadd_mem]
  change ¬ periodizationENNReal (matrixLattice A) φ (-g.1 + t) < ⊤ ↔
    ¬ periodizationENNReal (matrixLattice A) φ t < ⊤
  rw [add_comm (-g.1) t, periodizationENNReal_add_mem (isEuclidLattice_matrixLattice A) φ t
    ((matrixLattice A).neg_mem g.2)]

/-- Almost-everywhere summability of the defining series of `periodization Λ φ` on `ℝ^d`. -/
theorem ae_summable_periodization {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ t ∂volume, Summable (fun x : ↥Λ ↦
      ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ :
        EuclideanSpace ℝ (Fin d) → ℂ) (t + x.1)‖ ^ 2) :=
  (ae_periodizationENNReal_lt_top hΛ φ).mono fun _ ht ↦
    (summable_and_periodization_eq_tsum_of_lt_top ht).1

/-- Almost-everywhere `ℝ`-`tsum` representation of `periodization Λ φ` on `ℝ^d`. -/
theorem ae_periodization_eq_tsum {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ t ∂volume, periodization Λ φ t = ∑' x : ↥Λ,
      ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ :
        EuclideanSpace ℝ (Fin d) → ℂ) (t + x.1)‖ ^ 2 :=
  (ae_periodizationENNReal_lt_top hΛ φ).mono fun _ ht ↦
    (summable_and_periodization_eq_tsum_of_lt_top ht).2

/-- Almost-everywhere finiteness, summability, and `tsum` equality for `periodization Λ φ`
restricted to any subset `s ⊆ ℝ^d` (in particular `fundamentalDomain A`). -/
theorem ae_restrict_periodization_eq_tsum {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    ∀ᵐ t ∂(volume.restrict s),
      periodizationENNReal Λ φ t < ⊤ ∧
      Summable (fun x : ↥Λ ↦
        ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ :
          EuclideanSpace ℝ (Fin d) → ℂ) (t + x.1)‖ ^ 2) ∧
      periodization Λ φ t = ∑' x : ↥Λ,
        ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ :
          EuclideanSpace ℝ (Fin d) → ℂ) (t + x.1)‖ ^ 2 :=
  ae_restrict_of_ae <| (ae_periodizationENNReal_lt_top hΛ φ).mono fun _ ht ↦
    ⟨ht, summable_and_periodization_eq_tsum_of_lt_top ht⟩

/-- Characterization of `MemLp (periodization Λ φ) ∞ μ` via a nonnegative essential upper bound. -/
theorem memLp_top_periodization_iff {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    MemLp (periodization Λ φ) ∞ μ ↔ ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ t ∂μ, periodization Λ φ t ≤ B := by
  have haesm := aestronglyMeasurable_periodization hΛ φ μ
  constructor
  · intro h
    refine ⟨(eLpNorm (periodization Λ φ) ∞ μ).toReal, ENNReal.toReal_nonneg, ?_⟩
    have hlt : eLpNormEssSup (periodization Λ φ) μ < ⊤ := by
      have h1 := h.eLpNorm_lt_top
      rwa [eLpNorm_exponent_top haesm] at h1
    filter_upwards [ae_le_eLpNormEssSup (f := periodization Λ φ) (μ := μ)] with t ht
    have hnn : 0 ≤ periodization Λ φ t := periodization_nonneg Λ φ t
    rw [eLpNorm_exponent_top haesm]
    have h1 := ENNReal.toReal_mono hlt.ne ht
    rwa [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, Real.norm_of_nonneg hnn] at h1
  · rintro ⟨B, _, hB⟩
    refine memLp_top_of_bound haesm B ?_
    filter_upwards [hB] with t ht
    rwa [Real.norm_of_nonneg (periodization_nonneg Λ φ t)]

/-- Specialization of `memLp_top_periodization_iff` to `reciprocalLattice (matrixLattice A)` on
`fundamentalDomain (dualMatrix A)`. -/
theorem memLp_top_periodization_reciprocalLattice_fundamentalDomain_iff
    (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (periodization (reciprocalLattice (matrixLattice A)) φ) ∞
        (volume.restrict (fundamentalDomain (dualMatrix A))) ↔
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ t ∂(volume.restrict (fundamentalDomain (dualMatrix A))),
        periodization (reciprocalLattice (matrixLattice A)) φ t ≤ B :=
  memLp_top_periodization_iff (isEuclidLattice_reciprocalLattice (isEuclidLattice_matrixLattice A))
    φ _

/-- Generator-independence of `L^∞` periodization bounds: for any matrix `B` generating `Λ`,
`MemLp (periodization Λ φ) ∞ (volume.restrict (fundamentalDomain B))` is equivalent to
`MemLp (periodization Λ φ) ∞ volume`. -/
theorem memLp_top_periodization_restrict_fundamentalDomain_iff
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {B : Matrix.GeneralLinearGroup (Fin d) ℝ}
    (hB : (matrixLattice B : Set (EuclideanSpace ℝ (Fin d))) = Λ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (periodization Λ φ) ∞ (volume.restrict (fundamentalDomain B)) ↔
      MemLp (periodization Λ φ) ∞ volume := by
  have hΛ : IsEuclidLattice Λ := ⟨B, hB.symm⟩
  have : MeasurableVAdd (matrixLattice B) (EuclideanSpace ℝ (Fin d)) :=
    (inferInstance : MeasurableVAdd (matrixLattice B).toAddSubgroup _)
  have : VAddInvariantMeasure (matrixLattice B) (EuclideanSpace ℝ (Fin d)) volume :=
    (inferInstance : VAddInvariantMeasure (matrixLattice B).toAddSubgroup _ volume)
  have : Countable ↥(matrixLattice B) := (matrixLatticeEquiv B).symm.injective.countable
  have hess : eLpNorm (periodization Λ φ) ∞ (volume.restrict (fundamentalDomain B)) =
      eLpNorm (periodization Λ φ) ∞ volume := by
    rw [eLpNorm_exponent_top (aestronglyMeasurable_periodization hΛ φ _),
      eLpNorm_exponent_top (aestronglyMeasurable_periodization hΛ φ volume)]
    refine (isAddFundamentalDomain_fundamentalDomain B).essSup_measure_restrict fun g x ↦ ?_
    change ‖periodization Λ φ (g.1 + x)‖ₑ = ‖periodization Λ φ x‖ₑ
    rw [add_comm g.1 x, periodization_add_mem hΛ φ x (hB ▸ g.2)]
  simp only [MemLp, hess]

/-- Independence of the choice of generating matrix for `Λ^*` in `L^∞(𝒫(Λ^*))` boundedness of
`periodization (reciprocalLattice Λ) φ`. -/
theorem memLp_top_periodization_reciprocalLattice_congr
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {B₁ B₂ : Matrix.GeneralLinearGroup (Fin d) ℝ}
    (hB₁ : (matrixLattice B₁ : Set (EuclideanSpace ℝ (Fin d))) = reciprocalLattice Λ)
    (hB₂ : (matrixLattice B₂ : Set (EuclideanSpace ℝ (Fin d))) = reciprocalLattice Λ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (periodization (reciprocalLattice Λ) φ) ∞ (volume.restrict (fundamentalDomain B₁)) ↔
      MemLp (periodization (reciprocalLattice Λ) φ) ∞ (volume.restrict (fundamentalDomain B₂)) :=
  (memLp_top_periodization_restrict_fundamentalDomain_iff hB₁ φ).trans
    (memLp_top_periodization_restrict_fundamentalDomain_iff hB₂ φ).symm

/-- Equivalence between two-sided almost-everywhere periodization bounds on `fundamentalDomain B`
and on all of `ℝ^d` whenever `B` generates `Λ`. -/
theorem ae_between_periodization_restrict_fundamentalDomain_iff
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {B : Matrix.GeneralLinearGroup (Fin d) ℝ}
    (hB : (matrixLattice B : Set (EuclideanSpace ℝ (Fin d))) = Λ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (A_low B_high : ℝ) :
    (∀ᵐ t ∂(volume.restrict (fundamentalDomain B)),
        A_low ≤ periodization Λ φ t ∧ periodization Λ φ t ≤ B_high) ↔
      (∀ᵐ t ∂volume, A_low ≤ periodization Λ φ t ∧ periodization Λ φ t ≤ B_high) := by
  have hΛ : IsEuclidLattice Λ := ⟨B, hB.symm⟩
  have : MeasurableVAdd (matrixLattice B) (EuclideanSpace ℝ (Fin d)) :=
    (inferInstance : MeasurableVAdd (matrixLattice B).toAddSubgroup _)
  have : VAddInvariantMeasure (matrixLattice B) (EuclideanSpace ℝ (Fin d)) volume :=
    (inferInstance : VAddInvariantMeasure (matrixLattice B).toAddSubgroup _ volume)
  have : Countable ↥(matrixLattice B) := (matrixLatticeEquiv B).symm.injective.countable
  constructor
  · intro hfd
    let E : Set (EuclideanSpace ℝ (Fin d)) :=
      {t | ¬ (A_low ≤ periodization Λ φ t ∧ periodization Λ φ t ≤ B_high)}
    have hmeas := measurable_periodization hΛ φ
    have hE_meas : MeasurableSet E :=
      ((measurableSet_Ici.preimage hmeas).inter (measurableSet_Iic.preimage hmeas)).compl
    have hEF : volume (E ∩ fundamentalDomain B) = 0 := by
      rw [← Measure.restrict_apply hE_meas, ← ae_iff]
      exact hfd
    rw [ae_iff]
    refine (isAddFundamentalDomain_fundamentalDomain B).measure_zero_of_invariant E
      (fun g ↦ ?_) hEF
    ext t
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    change ¬ (A_low ≤ periodization Λ φ (-g.1 + t) ∧ periodization Λ φ (-g.1 + t) ≤ B_high) ↔
      ¬ (A_low ≤ periodization Λ φ t ∧ periodization Λ φ t ≤ B_high)
    rw [add_comm (-g.1) t, periodization_add_mem hΛ φ t (hB ▸ (matrixLattice B).neg_mem g.2)]
  · exact ae_restrict_of_ae

end Periodization

/-! ### 3. Parseval on `𝒫(Λ^*)` and Bessel synthesis condition -/

section ParsevalAndBessel

variable {d : ℕ}

/-- `matrixLattice A`-indexed Fourier coefficient on `fundamentalDomain (dualMatrix A)`:
`c_λ = |det(A^{-T})|⁻¹ • ∫_{𝒫(Λ^*)} g(t) exp(2πi ⟪λ, t⟫) dt`. -/
def dualDomainFourierCoeff (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : ↥(matrixLattice A)) : ℂ :=
  |(dualMatrix A).1.det|⁻¹ •
    ∫ t in fundamentalDomain (dualMatrix A),
      g t * Complex.exp (2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ))

theorem dualDomainFourierCoeff_def (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    dualDomainFourierCoeff A g = fun x ↦
      |(dualMatrix A).1.det|⁻¹ •
        ∫ t in fundamentalDomain (dualMatrix A),
          g t * Complex.exp (2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ)) := by rfl

@[simp, grind =] theorem dualDomainFourierCoeff_apply (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : ↥(matrixLattice A)) :
    dualDomainFourierCoeff A g x =
      |(dualMatrix A).1.det|⁻¹ •
        ∫ t in fundamentalDomain (dualMatrix A),
          g t * Complex.exp (2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ)) := by rfl

/-- Pushforward of `volume` restricted to `fundamentalDomain (dualMatrix A)` under
`(euclidGeneralLinearEquiv (dualMatrix A)).symm` equals `|det(A^{-T})|` times `volume` restricted
to the unit cube `[0, 1)^d`. -/
theorem map_dualMatrix_symm_restrict_fundamentalDomain
    (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Measure.map (euclidGeneralLinearEquiv (dualMatrix A)).symm
        (volume.restrict (fundamentalDomain (dualMatrix A))) =
      ENNReal.ofReal |(dualMatrix A).1.det| • volume.restrict (MeasureTheory.unitCubeIco d) := by
  let D := dualMatrix A
  let e := euclidGeneralLinearEquiv D
  rw [Measure.restrict_congr_set (fundamentalDomain_ae_eq_halfOpen D)]
  ext s hs
  rw [Measure.map_apply e.symm.continuous.measurable hs, smul_apply, smul_eq_mul,
    Measure.restrict_apply (e.symm.continuous.measurable hs),
    Measure.restrict_apply' (MeasureTheory.measurableSet_unitCubeIco d)]
  have hset : e.symm ⁻¹' s ∩ halfOpenFundamentalDomain D =
      e '' (s ∩ MeasureTheory.unitCubeIco d) := by
    rw [halfOpenFundamentalDomain_def, ← MeasureTheory.unitCubeIco_def]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    refine ⟨fun ⟨hys, u, hu, hyu⟩ ↦ ⟨u, ⟨?_, hu⟩, hyu⟩, ?_⟩
    · have : e.symm y = u := by
        rw [← hyu]; exact e.symm_apply_apply u
      rwa [← this]
    · rintro ⟨u, ⟨hus, hu⟩, rfl⟩
      exact ⟨by simpa using hus, u, hu, rfl⟩
  rw [hset, Measure.addHaar_image_continuousLinearEquiv, det_euclidGeneralLinearEquiv]

private lemma integral_fundamentalDomain_dualMatrix_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Matrix.GeneralLinearGroup (Fin d) ℝ) (h : EuclideanSpace ℝ (Fin d) → E) :
    (∫ t in fundamentalDomain (dualMatrix A), h t) =
      |(dualMatrix A).1.det| •
        ∫ u in MeasureTheory.unitCubeIco d, h (euclidMatrixAct (dualMatrix A).1 u) := by
  let D := dualMatrix A
  let e := (euclidGeneralLinearEquiv D).toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map e.symm (volume.restrict (fundamentalDomain D)) =
      ENNReal.ofReal |D.1.det| • volume.restrict (MeasureTheory.unitCubeIco d) :=
    map_dualMatrix_symm_restrict_fundamentalDomain A
  have heq : (∫ u, h (e u) ∂Measure.map e.symm (volume.restrict (fundamentalDomain D))) =
      ∫ t in fundamentalDomain D, h t := by
    rw [e.symm.measurableEmbedding.integral_map]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    change h (euclidGeneralLinearEquiv D ((euclidGeneralLinearEquiv D).symm t)) = h t
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [← heq, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

/-- Pullback of `g ∈ L²(fundamentalDomain (dualMatrix A))` along `euclidMatrixAct (dualMatrix A)`
belongs to `L²([0, 1)^d)`. -/
theorem memLp_comp_dualMatrix_unitCubeIco (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemLp g 2 (volume.restrict (fundamentalDomain (dualMatrix A)))) :
    MemLp (fun u ↦ g (euclidMatrixAct (dualMatrix A).1 u)) 2
      (volume.restrict (MeasureTheory.unitCubeIco d)) := by
  let D := dualMatrix A
  let e := (euclidGeneralLinearEquiv D).toHomeomorph.toMeasurableEquiv
  have hpos : ENNReal.ofReal |D.1.det| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr D.det_ne_zero)).ne'
  have htop : ENNReal.ofReal |D.1.det| ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmap : Measure.map e.symm (volume.restrict (fundamentalDomain D)) =
      ENNReal.ofReal |D.1.det| • volume.restrict (MeasureTheory.unitCubeIco d) :=
    map_dualMatrix_symm_restrict_fundamentalDomain A
  have heq : (fun u ↦ g (e u)) ∘ e.symm = g := funext fun t ↦ by
    change g (euclidGeneralLinearEquiv D ((euclidGeneralLinearEquiv D).symm t)) = g t
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hg' : MemLp (fun u ↦ g (e u)) 2
      (Measure.map e.symm (volume.restrict (fundamentalDomain D))) := by
    rw [← heq] at hg
    exact e.symm.measurableEmbedding.memLp_map_measure_iff.mpr hg
  rw [hmap] at hg'
  have hg'' := hg'.smul_measure (c := (ENNReal.ofReal |D.1.det|)⁻¹) (ENNReal.inv_ne_top.mpr hpos)
  rwa [smul_smul, ENNReal.inv_mul_cancel hpos htop, one_smul] at hg''

private lemma inner_matrixLatticeEquiv_dualMatrix (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (z : Fin d → ℤ) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪(matrixLatticeEquiv A z : EuclideanSpace ℝ (Fin d)), euclidMatrixAct (dualMatrix A).1 u⟫_ℝ =
      ⟪MeasureTheory.zLatticeVec z, u⟫_ℝ := by
  rw [coe_matrixLatticeEquiv, inner_euclidMatrixAct, ← euclidMatrixAct_mul, coe_dualMatrix,
    Matrix.mul_nonsing_inv _ (by rw [Matrix.det_transpose]; exact A.det.isUnit),
    euclidMatrixAct_one, intEuclidVec_def, MeasureTheory.zLatticeVec_def]

/-- Identification of `dualDomainFourierCoeff A g (matrixLatticeEquiv A z)` with the `(-z)`-th
coefficient in the standard exponential Hilbert basis on `[0, 1)^d`. -/
theorem dualDomainFourierCoeff_matrixLatticeEquiv (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemLp g 2 (volume.restrict (fundamentalDomain (dualMatrix A)))) (z : Fin d → ℤ) :
    dualDomainFourierCoeff A g (matrixLatticeEquiv A z) =
      (MeasureTheory.unitCubeIcoExpHilbertBasis d).repr
        ((memLp_comp_dualMatrix_unitCubeIco A hg).toLp _) (-z) := by
  let hgQ := memLp_comp_dualMatrix_unitCubeIco A hg
  have hdet : |(dualMatrix A).1.det| ≠ 0 := abs_ne_zero.mpr (dualMatrix A).det_ne_zero
  rw [HilbertBasis.repr_apply_apply, MeasureTheory.unitCubeIcoExpHilbertBasis_apply,
    L2.inner_def, dualDomainFourierCoeff_apply, integral_fundamentalDomain_dualMatrix_eq,
    Complex.real_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hdet, Complex.ofReal_one, one_mul]
  refine integral_congr_ae ?_
  filter_upwards [MeasureTheory.coeFn_expBasisLp (MeasureTheory.unitCubeIco d) (by simp)
    (MeasureTheory.zLatticeVec (-z)), hgQ.coeFn_toLp] with u hexp hgu
  rw [RCLike.inner_apply, hexp, hgu, MeasureTheory.zLatticeVec_neg,
    MeasureTheory.expBasisFun_neg_left, ← Complex.star_def, star_star,
    MeasureTheory.expBasisFun_eq_exp, inner_matrixLatticeEquiv_dualMatrix, mul_comm]

/-- Parseval's identity on `fundamentalDomain (dualMatrix A)` with respect to `matrixLattice A`
Fourier coefficients. -/
theorem summable_and_tsum_norm_dualDomainFourierCoeff_sq
    (A : Matrix.GeneralLinearGroup (Fin d) ℝ) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemLp g 2 (volume.restrict (fundamentalDomain (dualMatrix A)))) :
    Summable (fun x : ↥(matrixLattice A) ↦ ‖dualDomainFourierCoeff A g x‖ ^ 2) ∧
    (∑' x : ↥(matrixLattice A), ‖dualDomainFourierCoeff A g x‖ ^ 2) =
      |(dualMatrix A).1.det|⁻¹ * ∫ t in fundamentalDomain (dualMatrix A), ‖g t‖ ^ 2 := by
  let hgQ := memLp_comp_dualMatrix_unitCubeIco A hg
  let GQ := hgQ.toLp (fun u ↦ g (euclidMatrixAct (dualMatrix A).1 u))
  let b := MeasureTheory.unitCubeIcoExpHilbertBasis d
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hhas : HasSum (fun z : Fin d → ℤ ↦ ‖(b.repr GQ : (Fin d → ℤ) → ℂ) z‖ ^ 2) (‖GQ‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using lp.hasSum_norm (p := 2) (by rw [h2]; positivity) (b.repr GQ)
  have hhas_neg : HasSum (fun z : Fin d → ℤ ↦ ‖(b.repr GQ : (Fin d → ℤ) → ℂ) (-z)‖ ^ 2)
      (‖GQ‖ ^ 2) := (Equiv.neg (Fin d → ℤ)).hasSum_iff.mpr hhas
  have hhas_lat : HasSum (fun x : ↥(matrixLattice A) ↦ ‖dualDomainFourierCoeff A g x‖ ^ 2)
      (‖GQ‖ ^ 2) := by
    refine (matrixLatticeEquiv A).hasSum_iff.mp ?_
    convert hhas_neg using 1
    ext z
    simp only [Function.comp_apply]
    rw [dualDomainFourierCoeff_matrixLatticeEquiv A hg z]
  refine ⟨hhas_lat.summable, hhas_lat.tsum_eq.trans ?_⟩
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) GQ, L2.inner_def]
  have hint_eq : (∫ u in MeasureTheory.unitCubeIco d, RCLike.re ⟪GQ u, GQ u⟫_ℂ) =
      ∫ u in MeasureTheory.unitCubeIco d, ‖g (euclidMatrixAct (dualMatrix A).1 u)‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hgQ.coeFn_toLp] with u hu
    rw [hu, inner_self_eq_norm_sq]
  have hre_comm : RCLike.re (∫ a in MeasureTheory.unitCubeIco d, ⟪GQ a, GQ a⟫_ℂ) =
      ∫ u in MeasureTheory.unitCubeIco d, RCLike.re ⟪GQ u, GQ u⟫_ℂ :=
    ((RCLike.reCLM (K := ℂ)).integral_comp_comm (L2.integrable_inner GQ GQ)).symm
  rw [hre_comm, hint_eq,
    integral_fundamentalDomain_dualMatrix_eq A (fun t ↦ ‖g t‖ ^ 2),
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr (dualMatrix A).det_ne_zero),
    one_mul]

/-- Norm-squared Parseval formula for `dualDomainFourierCoeff A g`. -/
theorem tsum_norm_dualDomainFourierCoeff_sq (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemLp g 2 (volume.restrict (fundamentalDomain (dualMatrix A)))) :
    (∑' x : ↥(matrixLattice A), ‖dualDomainFourierCoeff A g x‖ ^ 2) =
      |(dualMatrix A).1.det|⁻¹ * ∫ t in fundamentalDomain (dualMatrix A), ‖g t‖ ^ 2 :=
  (summable_and_tsum_norm_dualDomainFourierCoeff_sq A hg).2

/-- Uniqueness of Fourier coefficients on `fundamentalDomain (dualMatrix A)`: an `L²` function on
`𝒫(Λ^*)` vanishes almost everywhere if and only if all its `matrixLattice A`-Fourier coefficients
vanish. -/
theorem ae_eq_zero_iff_forall_dualDomainFourierCoeff_eq_zero
    (A : Matrix.GeneralLinearGroup (Fin d) ℝ) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemLp g 2 (volume.restrict (fundamentalDomain (dualMatrix A)))) :
    g =ᵐ[volume.restrict (fundamentalDomain (dualMatrix A))] 0 ↔
      ∀ x : ↥(matrixLattice A), dualDomainFourierCoeff A g x = 0 := by
  constructor
  · intro h0 x
    rw [dualDomainFourierCoeff_apply]
    have hmul : (fun t ↦ g t * Complex.exp (2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ))) =ᵐ[
        volume.restrict (fundamentalDomain (dualMatrix A))] 0 :=
      h0.mono fun t ht ↦ by simp [ht]
    rw [integral_congr_ae hmul]
    simp only [Pi.zero_apply, integral_zero, smul_zero]
  · intro hzero
    have hparseval := tsum_norm_dualDomainFourierCoeff_sq A hg
    simp only [hzero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      tsum_zero] at hparseval
    have hint0 : (∫ t in fundamentalDomain (dualMatrix A), ‖g t‖ ^ 2) = 0 := by
      rcases mul_eq_zero.mp hparseval.symm with hdet | hint
      · exact absurd hdet (inv_ne_zero (abs_ne_zero.mpr (dualMatrix A).det_ne_zero))
      · exact hint
    have hint : Integrable (fun t ↦ ‖g t‖ ^ 2)
        (volume.restrict (fundamentalDomain (dualMatrix A))) := hg.norm.integrable_sq
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun t ↦ sq_nonneg ‖g t‖) hint).mp hint0
    exact hae.mono fun t ht ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp ht)

/-- Periodicity of finite `matrixLattice A`-trigonometric polynomials with respect to the dual
lattice `matrixLattice (dualMatrix A)`. -/
theorem expSum_add_mem_dualMatrix (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (s : Finset ↥(matrixLattice A)) (c : ↥(matrixLattice A) → ℂ)
    (t : EuclideanSpace ℝ (Fin d)) (y : ↥(matrixLattice (dualMatrix A))) :
    (∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * (⟪x.1, t + y.1⟫_ℝ : ℂ))) =
      ∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ)) := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hy_rec : y.1 ∈ reciprocalLattice (matrixLattice A : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [reciprocalLattice_matrixLattice A]; exact y.2
  obtain ⟨m, hm⟩ := (mem_reciprocalLattice_iff.mp hy_rec) x.1 x.2
  rw [inner_add_right, hm, Complex.ofReal_add, Complex.ofReal_intCast, mul_add, Complex.exp_add]
  have hexp1 : Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) = ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
      by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp1, mul_one]

/-- Every finite trigonometric sum indexed by `matrixLattice A` belongs to
`L²(fundamentalDomain (dualMatrix A))`. -/
theorem memLp_expSum_fundamentalDomain (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (s : Finset ↥(matrixLattice A)) (c : ↥(matrixLattice A) → ℂ) :
    MemLp (fun t ↦ ∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ))) 2
      (volume.restrict (fundamentalDomain (dualMatrix A))) := by
  have : IsFiniteMeasure (volume.restrict (fundamentalDomain (dualMatrix A))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_fundamentalDomain_lt_top (dualMatrix A)⟩
  have hcont : Continuous (fun t ↦
      ∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ))) := by fun_prop
  refine memLp_top_of_bound hcont.aestronglyMeasurable (∑ x ∈ s, ‖c x‖)
    (ae_of_all _ fun t ↦ ?_) |>.mono_exponent le_top
  calc ‖∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ))‖
      ≤ ∑ x ∈ s, ‖c x * Complex.exp (-2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ))‖ :=
        norm_sum_le _ _
    _ = ∑ x ∈ s, ‖c x‖ := Finset.sum_congr rfl fun x _ ↦ by
        rw [norm_mul, show -2 * (Real.pi : ℂ) * Complex.I * (⟪x.1, t⟫_ℝ : ℂ) =
          ((-2 * Real.pi * ⟪x.1, t⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Evaluation of `dualDomainFourierCoeff A` on a finite trigonometric sum over `s`. -/
theorem dualDomainFourierCoeff_expSum (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (s : Finset ↥(matrixLattice A)) (c : ↥(matrixLattice A) → ℂ)
    (x : ↥(matrixLattice A)) :
    dualDomainFourierCoeff A
        (fun t ↦ ∑ w ∈ s, c w * Complex.exp (-2 * Real.pi * Complex.I * (⟪w.1, t⟫_ℝ : ℂ))) x =
      if x ∈ s then c x else 0 := by
  classical
  let eA := matrixLatticeEquiv A
  let b := MeasureTheory.unitCubeIcoExpHilbertBasis d
  let idx : ↥(matrixLattice A) → Fin d → ℤ := fun y ↦ -(eA.symm y)
  obtain ⟨z, rfl⟩ := eA.surjective x
  let hmem := memLp_expSum_fundamentalDomain A s c
  rw [dualDomainFourierCoeff_matrixLatticeEquiv A hmem z]
  have hsum_ind : ∀ (t : Finset ↥(matrixLattice A)),
      (⇑(∑ y ∈ t, c y • b (idx y)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[
        volume.restrict (MeasureTheory.unitCubeIco d)]
        fun u ↦ ∑ y ∈ t, c y * MeasureTheory.expBasisFun
          (MeasureTheory.zLatticeVec (idx y)) u := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (MeasureTheory.unitCubeIco d))] with u hu
        simpa using hu
    | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (c a • b (idx a)) (∑ y ∈ t, c y • b (idx y)),
          Lp.coeFn_smul (c a) (b (idx a)),
          MeasureTheory.coeFn_expBasisLp (MeasureTheory.unitCubeIco d) (by simp)
            (MeasureTheory.zLatticeVec (idx a)), ih] with u hadd hsmul hexp hrest
        rw [Finset.sum_insert ha, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul,
          MeasureTheory.unitCubeIcoExpHilbertBasis_apply, hexp, hrest]
  have htoLp : (memLp_comp_dualMatrix_unitCubeIco A hmem).toLp _ = ∑ y ∈ s, c y • b (idx y) := by
    refine Lp.ext ?_
    filter_upwards [(memLp_comp_dualMatrix_unitCubeIco A hmem).coeFn_toLp, hsum_ind s]
      with u hu1 hu2
    rw [hu1, hu2]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    congr 1
    have hy : y = eA (eA.symm y) := (eA.apply_symm_apply y).symm
    conv_lhs => rw [hy]
    rw [inner_matrixLatticeEquiv_dualMatrix]
    dsimp only [idx, eA]
    rw [MeasureTheory.zLatticeVec_neg, MeasureTheory.expBasisFun_eq_exp,
      inner_neg_left, Complex.ofReal_neg]
    congr 1
    ring
  rw [htoLp, HilbertBasis.repr_apply_apply, inner_sum]
  have hterm : ∀ y : ↥(matrixLattice A),
      ⟪b (-z), c y • b (idx y)⟫_ℂ = if y = eA z then c y else 0 := by
    intro y
    rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    by_cases hy : y = eA z
    · subst hy
      have hidx_eq : -z = idx (eA z) := by simp [idx, eA]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hidx_eq h)]
      simp
    · have hidx_ne : -z ≠ idx y := by
        intro h
        apply hy
        have h1 : z = eA.symm y := neg_injective h
        rw [h1, eA.apply_symm_apply]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hidx_ne),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hy), mul_zero]
  rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
  by_cases hz : eA z ∈ s
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz h), Finset.sum_eq_single (eA z)]
    · exact ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
    · intro y _ hy
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hy)
    · intro hnot; exact absurd hz hnot
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz), Finset.sum_eq_zero]
    intro y hy
    have hne : y ≠ eA z := fun h ↦ hz (h ▸ hy)
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hne)

private lemma integral_finset_sum_exp_norm_sq (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (s : Finset ↥(matrixLattice A)) (c : ↥(matrixLattice A) → ℂ) :
    (∫ t in fundamentalDomain (dualMatrix A),
        ‖∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ))‖ ^ 2) =
      |(dualMatrix A).1.det| * ∑ x ∈ s, ‖c x‖ ^ 2 := by
  classical
  have hp := tsum_norm_dualDomainFourierCoeff_sq A (memLp_expSum_fundamentalDomain A s c)
  simp_rw [dualDomainFourierCoeff_expSum A s c] at hp
  have htsum_eq : (∑' x : ↥(matrixLattice A), ‖if x ∈ s then c x else 0‖ ^ 2) =
      ∑ x ∈ s, ‖c x‖ ^ 2 := by
    rw [tsum_eq_sum (s := s) (fun x hx ↦ by simp [hx])]
    exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]
  rw [htsum_eq] at hp
  have hdet : |(dualMatrix A).1.det| ≠ 0 := abs_ne_zero.mpr (dualMatrix A).det_ne_zero
  calc (∫ t in fundamentalDomain (dualMatrix A),
          ‖∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ))‖ ^ 2)
      = |(dualMatrix A).1.det| * (|(dualMatrix A).1.det|⁻¹ *
          ∫ t in fundamentalDomain (dualMatrix A),
            ‖∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ))‖ ^ 2) := by
          rw [← mul_assoc, mul_inv_cancel₀ hdet, one_mul]
    _ = |(dualMatrix A).1.det| * ∑ x ∈ s, ‖c x‖ ^ 2 := by rw [← hp]

/-- Almost-everywhere Fourier transform formula for a finite linear combination of Euclidean
translates `∑ x ∈ s, c x • T_x φ`. -/
theorem coeFn_fourierTransform_sum_euclidTranslateLp
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (s : Finset ↥Λ) (c : ↥Λ → ℂ) :
    (⇑(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
        (∑ x ∈ s, c x • Gabor.euclidTranslateLp x.1 φ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ (∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ))) *
        (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ :
          EuclideanSpace ℝ (Fin d) → ℂ) t := by
  let ψ := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ
  have hft : Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
      (∑ x ∈ s, c x • Gabor.euclidTranslateLp x.1 φ) =
      ∑ x ∈ s, c x • Gabor.euclidModulateLp (-x.1) ψ := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, Gabor.fourierTransform_euclidTranslateLp]
  rw [hft]
  clear hft
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, zero_mul]
      exact Lp.coeFn_zero ℂ 2 volume
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • Gabor.euclidModulateLp (-a.1) ψ)
        (∑ x ∈ s, c x • Gabor.euclidModulateLp (-x.1) ψ),
        Lp.coeFn_smul (c a) (Gabor.euclidModulateLp (-a.1) ψ),
        Gabor.coeFn_euclidModulateLp (-a.1) ψ, ih] with t hadd hsmul hmod hrest
      dsimp only [ψ] at hadd hsmul hmod ⊢
      rw [Finset.sum_insert ha, add_mul, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul,
        hmod, Gabor.euclidModulateFun_apply, hrest, inner_neg_left, Complex.ofReal_neg]
      have hexp : Complex.exp (2 * Real.pi * Complex.I * -(⟪a.1, t⟫_ℝ : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (⟪a.1, t⟫_ℝ : ℂ)) := by
        congr 1; ring
      rw [hexp]
      ring

private lemma lintegral_mul_periodization_fundamentalDomain
    (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hf_meas : Measurable f)
    (hf_per : ∀ (t : EuclideanSpace ℝ (Fin d)) (y : ↥(matrixLattice (dualMatrix A))),
      f (t + y.1) = f t) :
    (∫⁻ t, f t *
        ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ :
          EuclideanSpace ℝ (Fin d) → ℂ) t‖ₑ ^ 2 ∂volume) =
      ∫⁻ t in fundamentalDomain (dualMatrix A),
        f t * periodizationENNReal (reciprocalLattice (matrixLattice A)) φ t ∂volume := by
  let ψ := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ
  have : MeasurableVAdd (matrixLattice (dualMatrix A)) (EuclideanSpace ℝ (Fin d)) :=
    (inferInstance : MeasurableVAdd (matrixLattice (dualMatrix A)).toAddSubgroup _)
  have : VAddInvariantMeasure (matrixLattice (dualMatrix A)) (EuclideanSpace ℝ (Fin d)) volume :=
    (inferInstance : VAddInvariantMeasure (matrixLattice (dualMatrix A)).toAddSubgroup _ volume)
  have : Countable ↥(matrixLattice (dualMatrix A)) :=
    (matrixLatticeEquiv (dualMatrix A)).symm.injective.countable
  have haemeas : ∀ y : ↥(matrixLattice (dualMatrix A)),
      AEMeasurable (fun t ↦ f t * ‖(ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)‖ₑ ^ 2)
        (volume.restrict (fundamentalDomain (dualMatrix A))) := fun y ↦
    (hf_meas.mul (measurable_fourier_enorm_sq φ y.1)).aemeasurable
  calc ∫⁻ t, f t * ‖(ψ : EuclideanSpace ℝ (Fin d) → ℂ) t‖ₑ ^ 2 ∂volume
      = ∑' y : ↥(matrixLattice (dualMatrix A)),
          ∫⁻ t in fundamentalDomain (dualMatrix A),
            f (y +ᵥ t) * ‖(ψ : EuclideanSpace ℝ (Fin d) → ℂ) (y +ᵥ t)‖ₑ ^ 2 ∂volume :=
        (isAddFundamentalDomain_fundamentalDomain (dualMatrix A)).lintegral_eq_tsum''
          (fun t ↦ f t * ‖(ψ : EuclideanSpace ℝ (Fin d) → ℂ) t‖ₑ ^ 2)
    _ = ∑' y : ↥(matrixLattice (dualMatrix A)),
          ∫⁻ t in fundamentalDomain (dualMatrix A),
            f t * ‖(ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)‖ₑ ^ 2 ∂volume :=
        tsum_congr fun y ↦ lintegral_congr_ae (ae_of_all _ fun t ↦ by
          change f (y.1 + t) * ‖(ψ : EuclideanSpace ℝ (Fin d) → ℂ) (y.1 + t)‖ₑ ^ 2 = _
          rw [add_comm y.1 t, hf_per t y])
    _ = ∫⁻ t in fundamentalDomain (dualMatrix A),
          ∑' y : ↥(matrixLattice (dualMatrix A)),
            f t * ‖(ψ : EuclideanSpace ℝ (Fin d) → ℂ) (t + y.1)‖ₑ ^ 2 ∂volume :=
        (lintegral_tsum haemeas).symm
    _ = ∫⁻ t in fundamentalDomain (dualMatrix A),
          f t * periodizationENNReal (matrixLattice (dualMatrix A)) φ t ∂volume := by
        refine lintegral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only
        rw [ENNReal.tsum_mul_left, periodizationENNReal_apply]
        rfl
    _ = ∫⁻ t in fundamentalDomain (dualMatrix A),
          f t * periodizationENNReal (reciprocalLattice (matrixLattice A)) φ t ∂volume := by
        rw [reciprocalLattice_matrixLattice A]

/-- Finite synthesis `L²`-bound for lattice translates when
`periodization (reciprocalLattice (matrixLattice A)) φ` is essentially bounded by `B` on
`fundamentalDomain (dualMatrix A)`. -/
theorem norm_sum_euclidTranslateLp_sq_le
    (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ t ∂(volume.restrict (fundamentalDomain (dualMatrix A))),
      periodization (reciprocalLattice (matrixLattice A)) φ t ≤ B)
    (s : Finset ↥(matrixLattice A)) (c : ↥(matrixLattice A) → ℂ) :
    ‖∑ x ∈ s, c x • Gabor.euclidTranslateLp x.1 φ‖ ^ 2 ≤
      (|(dualMatrix A).1.det| * B) * ∑ x ∈ s, ‖c x‖ ^ 2 := by
  let S := ∑ x ∈ s, c x • Gabor.euclidTranslateLp x.1 φ
  let ψ := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ φ
  let F : EuclideanSpace ℝ (Fin d) → ℂ := fun t ↦
    ∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * (⟪x.1, t⟫_ℝ : ℂ))
  have hF_meas : Measurable F := by
    have hcont : Continuous F := by fun_prop
    exact hcont.measurable
  have hnorm_S : (‖S‖ₑ : ℝ≥0∞) ^ 2 =
      ∫⁻ t, ‖F t‖ₑ ^ 2 * ‖(ψ : EuclideanSpace ℝ (Fin d) → ℂ) t‖ₑ ^ 2 ∂volume := by
    have h1 : (‖S‖ₑ : ℝ≥0∞) ^ 2 = ‖Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ S‖ₑ ^ 2 := by
      simp [eNorm_eq_nnNorm]
    rw [h1, ← lintegral_enorm_sq_eq_enorm_sq]
    dsimp only [S, ψ, F]
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_fourierTransform_sum_euclidTranslateLp φ s c] with t ht
    exact (congrArg (fun z : ℂ ↦ ‖z‖ₑ ^ 2) ht).trans (by rw [eNorm_mul, mul_pow]; rfl)
  have htiling : (‖S‖ₑ : ℝ≥0∞) ^ 2 =
      ∫⁻ t in fundamentalDomain (dualMatrix A),
        ‖F t‖ₑ ^ 2 * periodizationENNReal (reciprocalLattice (matrixLattice A)) φ t ∂volume := by
    rw [hnorm_S]
    exact lintegral_mul_periodization_fundamentalDomain A φ (fun t ↦ ‖F t‖ₑ ^ 2)
      (hF_meas.eNorm.pow_const 2)
      (fun t y ↦ by dsimp only [F]; rw [expSum_add_mem_dualMatrix A s c t y])
  have hle_enn : (‖S‖ₑ : ℝ≥0∞) ^ 2 ≤
      ENNReal.ofReal B * ∫⁻ t in fundamentalDomain (dualMatrix A), ‖F t‖ₑ ^ 2 ∂volume := by
    rw [htiling, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hB, ae_restrict_periodization_eq_tsum
      (isEuclidLattice_reciprocalLattice (isEuclidLattice_matrixLattice A)) φ
      (fundamentalDomain (dualMatrix A))] with t htB ⟨ht_lt, _, _⟩
    have hper_eq : periodizationENNReal (reciprocalLattice (matrixLattice A)) φ t =
        ENNReal.ofReal (periodization (reciprocalLattice (matrixLattice A)) φ t) :=
      (ENNReal.ofReal_toReal ht_lt.ne).symm
    rw [hper_eq, mul_comm]
    gcongr
  have hF_lint : (∫⁻ t in fundamentalDomain (dualMatrix A), ‖F t‖ₑ ^ 2 ∂volume) =
      ENNReal.ofReal (∫ t in fundamentalDomain (dualMatrix A), ‖F t‖ ^ 2) := by
    have hint : Integrable (fun t ↦ ‖F t‖ ^ 2)
        (volume.restrict (fundamentalDomain (dualMatrix A))) :=
      (memLp_expSum_fundamentalDomain A s c).norm.integrable_sq
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hF_lint, integral_finset_sum_exp_norm_sq, ← ENNReal.ofReal_mul hB0] at hle_enn
  have hS_enn : (‖S‖ₑ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖S‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hS_enn] at hle_enn
  have hfin : (B * (|(dualMatrix A).1.det| * ∑ x ∈ s, ‖c x‖ ^ 2)) ≥ 0 := by positivity
  have hreal := (ENNReal.ofReal_le_ofReal_iff hfin).mp hle_enn
  linarith

/-- If `periodization (reciprocalLattice (matrixLattice A)) φ` belongs to
`L^∞(fundamentalDomain (dualMatrix A))`, then `{T_λ φ : λ ∈ matrixLattice A}` is a Bessel
sequence in `L²(ℝ^d)` and `∑' x, c x • T_x φ` converges unconditionally for every `c ∈ ℓ²`. -/
theorem exists_pos_isBesselFamily_euclidTranslateLp_matrixLattice
    (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hmem : MemLp (periodization (reciprocalLattice (matrixLattice A)) φ) ∞
      (volume.restrict (fundamentalDomain (dualMatrix A)))) :
    ∃ B_bessel : ℝ, 0 < B_bessel ∧
      InnerProductSpace.IsBesselFamily ℂ
        (fun x : ↥(matrixLattice A) ↦ Gabor.euclidTranslateLp x.1 φ) B_bessel ∧
      ∀ c : lp (fun _ : ↥(matrixLattice A) ↦ ℂ) 2,
        Summable (fun x : ↥(matrixLattice A) ↦ c x • Gabor.euclidTranslateLp x.1 φ) := by
  obtain ⟨B, hB0, hB⟩ :=
    (memLp_top_periodization_reciprocalLattice_fundamentalDomain_iff A φ).mp hmem
  let M : ℝ := |(dualMatrix A).1.det| * (B + 1)
  have hM_pos : 0 < M := mul_pos (abs_pos.mpr (dualMatrix A).det_ne_zero) (by linarith)
  have hB1 : ∀ᵐ t ∂(volume.restrict (fundamentalDomain (dualMatrix A))),
      periodization (reciprocalLattice (matrixLattice A)) φ t ≤ B + 1 :=
    hB.mono fun _ ht ↦ le_trans ht (by linarith)
  have hsyn : ∀ (s : Finset ↥(matrixLattice A)) (c : ↥(matrixLattice A) → ℂ),
      ‖∑ x ∈ s, c x • Gabor.euclidTranslateLp x.1 φ‖ ≤ √M * √(∑ x ∈ s, ‖c x‖ ^ 2) := by
    intro s c
    have hsq := norm_sum_euclidTranslateLp_sq_le A (by linarith : 0 ≤ B + 1) hB1 s c
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hM_pos.le] at hsqrt
  have hbessel : InnerProductSpace.IsBesselFamily ℂ
      (fun x : ↥(matrixLattice A) ↦ Gabor.euclidTranslateLp x.1 φ) (√M ^ 2) :=
    InnerProductSpace.isBesselFamily_of_finset_synthesis_bound hsyn
  rw [Real.sq_sqrt hM_pos.le] at hbessel
  exact ⟨M, hM_pos, hbessel, fun c ↦ (hbessel.hasSum_synthesisCLM c).summable⟩

/-- If `hΛ : IsEuclidLattice Λ` and `periodization (reciprocalLattice Λ) φ ∈ L^∞(ℝ^d)`, then
`{T_λ φ : λ ∈ Λ}` is a Bessel sequence in `L²(ℝ^d)` and `∑' x : ↥Λ, c x • T_x φ` converges
unconditionally for every `c ∈ ℓ²(Λ)`. -/
theorem exists_pos_isBesselFamily_euclidTranslateLp
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ)
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hmem : MemLp (periodization (reciprocalLattice Λ) φ) ∞ volume) :
    ∃ B_bessel : ℝ, 0 < B_bessel ∧
      InnerProductSpace.IsBesselFamily ℂ
        (fun x : ↥Λ ↦ Gabor.euclidTranslateLp x.1 φ) B_bessel ∧
      ∀ c : lp (fun _ : ↥Λ ↦ ℂ) 2,
        Summable (fun x : ↥Λ ↦ c x • Gabor.euclidTranslateLp x.1 φ) := by
  obtain ⟨A, rfl⟩ := hΛ
  have hmem_fd : MemLp (periodization (reciprocalLattice (matrixLattice A)) φ) ∞
      (volume.restrict (fundamentalDomain (dualMatrix A))) :=
    (memLp_top_periodization_restrict_fundamentalDomain_iff
      (reciprocalLattice_matrixLattice A).symm φ).mpr hmem
  exact exists_pos_isBesselFamily_euclidTranslateLp_matrixLattice A hmem_fd

end ParsevalAndBessel

end Papers.arxiv_2207_05628
