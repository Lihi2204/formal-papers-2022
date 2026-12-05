module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bat-Od Battseren, "Quasi-Hermitian pair and
   co-amenability", arXiv:2211.06572, https://arxiv.org/abs/2211.06572. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.StarAlgebra.SymmetricBanach

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Spectral Theory of Nested Banach ⋆-Algebras

This module develops the Banach ⋆-algebra spectral theory used in the paper: quasi-Hermitian and
quasi-symmetric ⋆-subalgebras, nested pairs and triples of Banach ⋆-algebras, invariant spectral
radius, spectral subalgebras, spectral interpolation, the Samei–Wiersma invariance theorems for
universal enveloping C⋆-algebras, and the Barnes–Hulanicki theorem.

All results are proved under standard Lean axioms.

## Source correspondence

* Section 2.1 (`Quasi-Hermitian_pair.tex`, lines 115–140): quasi-Hermitian and quasi-symmetric
  ⋆-subalgebras, nested pairs/triples, invariant spectral radius, spectral subalgebras, spectral
  interpolation, Proposition 2.6 of Samei–Wiersma (`[SW20]`), and Theorem 3.4 of Samei–Wiersma
  (`[SW20]`).
* Section 3.1 (`Quasi-Hermitian_pair.tex`, lines 248–249): the easy direction of Shirali–Ford
  (`[BD73, Remark p. 225]`) and the Barnes–Hulanicki theorem (`[Bar90, p. 329]`).
-/

public section

open scoped ENNReal NNReal Polynomial Topology

namespace Papers.arxiv_2211_06572

/-! ## Quasi-Hermitian and Quasi-Symmetric ⋆-Subalgebras -/

section QuasiHermitian

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- A ⋆-subalgebra `S ⊆ A` is *quasi-Hermitian* if every self-adjoint element has real
spectrum. -/
@[expose] def IsQuasiHermitianIn (S : StarSubalgebra ℂ A) : Prop :=
  ∀ h ∈ S, IsSelfAdjoint h → ∀ z ∈ spectrum ℂ h, z.im = 0

/-- Definitional equality for `IsQuasiHermitianIn`. -/
theorem isQuasiHermitianIn_def :
    IsQuasiHermitianIn (A := A) =
      fun S ↦ ∀ h ∈ S, IsSelfAdjoint h → ∀ z ∈ spectrum ℂ h, z.im = 0 := rfl

/-- Characterization of `IsQuasiHermitianIn`. -/
@[simp, grind =]
theorem isQuasiHermitianIn_iff (S : StarSubalgebra ℂ A) :
    IsQuasiHermitianIn S ↔ ∀ h ∈ S, IsSelfAdjoint h → ∀ z ∈ spectrum ℂ h, z.im = 0 := Iff.rfl

/-- `⊤` is quasi-Hermitian in `A` iff `A` is a Hermitian ⋆-algebra. -/
theorem isQuasiHermitianIn_top_iff :
    IsQuasiHermitianIn (⊤ : StarSubalgebra ℂ A) ↔ StarAlgebra.IsHermitianStarAlgebra A := by
  rw [isQuasiHermitianIn_iff, StarAlgebra.isHermitianStarAlgebra_iff]
  exact ⟨fun H h hh z hz ↦ H h trivial hh z hz, fun H h _ hh z hz ↦ H hh z hz⟩

/-- A ⋆-subalgebra `S ⊆ A` is *quasi-symmetric* if every `star a * a` (`a ∈ S`) has spectrum
contained in the nonnegative reals. -/
@[expose] def IsQuasiSymmetricIn (S : StarSubalgebra ℂ A) : Prop :=
  ∀ a ∈ S, ∀ z ∈ spectrum ℂ (star a * a), z.im = 0 ∧ 0 ≤ z.re

/-- Definitional equality for `IsQuasiSymmetricIn`. -/
theorem isQuasiSymmetricIn_def :
    IsQuasiSymmetricIn (A := A) =
      fun S ↦ ∀ a ∈ S, ∀ z ∈ spectrum ℂ (star a * a), z.im = 0 ∧ 0 ≤ z.re := rfl

/-- Characterization of `IsQuasiSymmetricIn`. -/
@[simp, grind =]
theorem isQuasiSymmetricIn_iff (S : StarSubalgebra ℂ A) :
    IsQuasiSymmetricIn S ↔ ∀ a ∈ S, ∀ z ∈ spectrum ℂ (star a * a), z.im = 0 ∧ 0 ≤ z.re := Iff.rfl

/-- `⊤` is quasi-symmetric in `A` iff `A` is a symmetric ⋆-algebra. -/
theorem isQuasiSymmetricIn_top_iff :
    IsQuasiSymmetricIn (⊤ : StarSubalgebra ℂ A) ↔ StarAlgebra.IsSymmetricStarAlgebra A := by
  refine ⟨fun h ↦ StarAlgebra.isSymmetricStarAlgebra_iff.mpr fun a hneg ↦ ?_,
    fun h a _ z hz ↦ StarAlgebra.im_eq_zero_and_re_nonneg_of_mem_spectrum_star_mul_self a hz⟩
  have hre := (h a trivial (-1 : ℂ) hneg).2; norm_num at hre

/-- Every quasi-symmetric ⋆-subalgebra is quasi-Hermitian (easy direction of Shirali–Ford). -/
theorem IsQuasiSymmetricIn.toIsQuasiHermitianIn {S : StarSubalgebra ℂ A}
    (hS : IsQuasiSymmetricIn S) : IsQuasiHermitianIn S := by
  intro h hh hsa z hz
  have hsq : z ^ 2 ∈ spectrum ℂ (star h * h) := by
    rw [hsa.star_eq, spectrum.mem_iff]; intro hu
    have hcomm : algebraMap ℂ A z * h = h * algebraMap ℂ A z := Algebra.commutes z h
    have hfac : algebraMap ℂ A (z ^ 2) - h * h =
        (algebraMap ℂ A z - h) * (algebraMap ℂ A z + h) := by
      rw [sq, map_mul]; noncomm_ring [hcomm]
    have hcomm2 : Commute (algebraMap ℂ A z - h) (algebraMap ℂ A z + h) := by
      change (algebraMap ℂ A z - h) * (algebraMap ℂ A z + h) =
        (algebraMap ℂ A z + h) * (algebraMap ℂ A z - h)
      noncomm_ring [hcomm]
    exact hz (hcomm2.isUnit_mul_iff.mp (hfac ▸ hu)).1
  obtain ⟨him, hre⟩ := hS h hh (z ^ 2) hsq
  have him' : 2 * z.re * z.im = 0 := by
    simpa [sq, Complex.mul_im, two_mul, mul_assoc, mul_comm, mul_left_comm] using him
  have hre' : 0 ≤ z.re * z.re - z.im * z.im := by simpa [sq, Complex.mul_re] using hre
  rcases mul_eq_zero.mp him' with h0 | h0
  · rcases mul_eq_zero.mp h0 with h2 | hzr
    · norm_num at h2
    · rw [hzr] at hre'; nlinarith
  · exact h0

end QuasiHermitian

/-! ## Nested Pairs, Spectral Invariance, and Spectral Interpolation -/

section Nested

variable {A B C : Type*}
  [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
  [NormedRing B] [StarRing B] [NormedAlgebra ℂ B]
  [NormedRing C] [StarRing C] [NormedAlgebra ℂ C]

/-- A continuous injective unital ⋆-homomorphism with dense range forms a *nested pair*. -/
@[expose] def IsNestedPair (ι : A →⋆ₐ[ℂ] B) : Prop :=
  Continuous ι ∧ Function.Injective ι ∧ DenseRange ι

/-- Definitional equality for `IsNestedPair`. -/
theorem isNestedPair_def :
    IsNestedPair (A := A) (B := B) =
      fun ι : A →⋆ₐ[ℂ] B ↦ Continuous ι ∧ Function.Injective ι ∧ DenseRange ι := rfl

/-- Characterization of `IsNestedPair`. -/
@[simp, grind =]
theorem isNestedPair_iff (ι : A →⋆ₐ[ℂ] B) :
    IsNestedPair ι ↔ Continuous ι ∧ Function.Injective ι ∧ DenseRange ι := Iff.rfl

/-- Continuity projection of `IsNestedPair`. -/
theorem IsNestedPair.continuous {ι : A →⋆ₐ[ℂ] B} (h : IsNestedPair ι) : Continuous ι := h.1
/-- Injectivity projection of `IsNestedPair`. -/
theorem IsNestedPair.injective {ι : A →⋆ₐ[ℂ] B} (h : IsNestedPair ι) :
    Function.Injective ι := h.2.1
/-- Dense-range projection of `IsNestedPair`. -/
theorem IsNestedPair.denseRange {ι : A →⋆ₐ[ℂ] B} (h : IsNestedPair ι) : DenseRange ι := h.2.2

/-- Composition of two nested pairs is a nested pair. -/
theorem IsNestedPair.comp {ιAB : A →⋆ₐ[ℂ] B} {ιBC : B →⋆ₐ[ℂ] C}
    (hBC : IsNestedPair ιBC) (hAB : IsNestedPair ιAB) : IsNestedPair (ιBC.comp ιAB) :=
  ⟨hBC.continuous.comp hAB.continuous, hBC.injective.comp hAB.injective,
    hBC.denseRange.comp hAB.denseRange hBC.continuous⟩

/-- Two composable nested pairs form a *nested triple* of normed ⋆-algebras. -/
@[expose] def IsNestedTriple (ιAB : A →⋆ₐ[ℂ] B) (ιBC : B →⋆ₐ[ℂ] C) : Prop :=
  IsNestedPair ιAB ∧ IsNestedPair ιBC

/-- Definitional equality for `IsNestedTriple`. -/
theorem isNestedTriple_def :
    IsNestedTriple (A := A) (B := B) (C := C) =
      fun ιAB ιBC ↦ IsNestedPair ιAB ∧ IsNestedPair ιBC := rfl

/-- Characterization of `IsNestedTriple`. -/
@[simp, grind =]
theorem isNestedTriple_iff (ιAB : A →⋆ₐ[ℂ] B) (ιBC : B →⋆ₐ[ℂ] C) :
    IsNestedTriple ιAB ιBC ↔ IsNestedPair ιAB ∧ IsNestedPair ιBC := Iff.rfl

/-- Composing the maps of a nested triple yields a nested pair. -/
theorem IsNestedTriple.comp {ιAB : A →⋆ₐ[ℂ] B} {ιBC : B →⋆ₐ[ℂ] C}
    (h : IsNestedTriple ιAB ιBC) : IsNestedPair (ιBC.comp ιAB) := h.2.comp h.1

end Nested

section SpectralPredicates

variable {A B C : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B]
  [Ring C] [StarRing C] [Algebra ℂ C]

/-- `S ⊆ A` has *invariant spectral radius* along `ι` if `r_A(a) = r_B(ι a)` for self-adjoint
`a ∈ S`. -/
@[expose] def HasInvariantSpectralRadius (ι : A →⋆ₐ[ℂ] B) (S : StarSubalgebra ℂ A) : Prop :=
  ∀ a ∈ S, IsSelfAdjoint a → spectralRadius ℂ a = spectralRadius ℂ (ι a)

/-- Definitional equality for `HasInvariantSpectralRadius`. -/
theorem hasInvariantSpectralRadius_def :
    HasInvariantSpectralRadius (A := A) (B := B) =
      fun ι S ↦ ∀ a ∈ S, IsSelfAdjoint a → spectralRadius ℂ a = spectralRadius ℂ (ι a) := rfl

/-- Characterization of `HasInvariantSpectralRadius`. -/
@[simp, grind =]
theorem hasInvariantSpectralRadius_iff (ι : A →⋆ₐ[ℂ] B) (S : StarSubalgebra ℂ A) :
    HasInvariantSpectralRadius ι S ↔
      ∀ a ∈ S, IsSelfAdjoint a → spectralRadius ℂ a = spectralRadius ℂ (ι a) := Iff.rfl

/-- Invariance of spectral radius is anti-monotone in `S`. -/
theorem HasInvariantSpectralRadius.mono {ι : A →⋆ₐ[ℂ] B} {S₁ S₂ : StarSubalgebra ℂ A}
    (h : S₁ ≤ S₂) (hinv : HasInvariantSpectralRadius ι S₂) :
    HasInvariantSpectralRadius ι S₁ := fun a ha hsa ↦ hinv a (h ha) hsa

/-- `S ⊆ A` is a *spectral subalgebra* along `ι` if `spectrum ℂ a = spectrum ℂ (ι a)` on `S`. -/
@[expose] def IsSpectralSubalgebra (ι : A →⋆ₐ[ℂ] B) (S : StarSubalgebra ℂ A) : Prop :=
  ∀ a ∈ S, spectrum ℂ a = spectrum ℂ (ι a)

/-- Definitional equality for `IsSpectralSubalgebra`. -/
theorem isSpectralSubalgebra_def :
    IsSpectralSubalgebra (A := A) (B := B) =
      fun ι S ↦ ∀ a ∈ S, spectrum ℂ a = spectrum ℂ (ι a) := rfl

/-- Characterization of `IsSpectralSubalgebra`. -/
@[simp, grind =]
theorem isSpectralSubalgebra_iff (ι : A →⋆ₐ[ℂ] B) (S : StarSubalgebra ℂ A) :
    IsSpectralSubalgebra ι S ↔ ∀ a ∈ S, spectrum ℂ a = spectrum ℂ (ι a) := Iff.rfl

/-- Every spectral subalgebra has invariant spectral radius on self-adjoint elements. -/
theorem IsSpectralSubalgebra.hasInvariantSpectralRadius {ι : A →⋆ₐ[ℂ] B} {S : StarSubalgebra ℂ A}
    (hspec : IsSpectralSubalgebra ι S) : HasInvariantSpectralRadius ι S := fun a ha _ ↦ by
  simp only [spectralRadius, quasispectrum_eq_spectrum_union_zero, hspec a ha]

/-- A spectral subalgebra embedded into a Hermitian ⋆-algebra is quasi-Hermitian. -/
theorem IsSpectralSubalgebra.isQuasiHermitianIn_of_isHermitian
    [StarAlgebra.IsHermitianStarAlgebra B] {ι : A →⋆ₐ[ℂ] B} {S : StarSubalgebra ℂ A}
    (hspec : IsSpectralSubalgebra ι S) : IsQuasiHermitianIn S := fun h hh hsa _ hz ↦
  StarAlgebra.IsSelfAdjoint.im_eq_zero_of_mem_spectrum (hsa.map ι) (hspec h hh ▸ hz)

/-- `(ιAB, ιBC)` satisfies *spectral interpolation* relative to `S ⊆ A` if there exists
`θ ∈ (0, 1)` with `r_B(ιAB a) ≤ r_A(a)^(1 - θ) * r_C(ιBC (ιAB a))^θ` for self-adjoint `a ∈ S`. -/
@[expose] def IsSpectralInterpolation
    (ιAB : A →⋆ₐ[ℂ] B) (ιBC : B →⋆ₐ[ℂ] C) (S : StarSubalgebra ℂ A) : Prop :=
  ∃ θ : ℝ, θ ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ a ∈ S, IsSelfAdjoint a →
      spectralRadius ℂ (ιAB a) ≤
        spectralRadius ℂ a ^ (1 - θ) * spectralRadius ℂ (ιBC (ιAB a)) ^ θ

/-- Definitional equality for `IsSpectralInterpolation`. -/
theorem isSpectralInterpolation_def :
    IsSpectralInterpolation (A := A) (B := B) (C := C) =
      fun ιAB ιBC S ↦ ∃ θ : ℝ, θ ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ a ∈ S, IsSelfAdjoint a →
          spectralRadius ℂ (ιAB a) ≤
            spectralRadius ℂ a ^ (1 - θ) * spectralRadius ℂ (ιBC (ιAB a)) ^ θ := rfl

/-- Characterization of `IsSpectralInterpolation`. -/
@[simp, grind =]
theorem isSpectralInterpolation_iff
    (ιAB : A →⋆ₐ[ℂ] B) (ιBC : B →⋆ₐ[ℂ] C) (S : StarSubalgebra ℂ A) :
    IsSpectralInterpolation ιAB ιBC S ↔
      ∃ θ : ℝ, (0 < θ ∧ θ < 1) ∧
        ∀ a ∈ S, IsSelfAdjoint a →
          spectralRadius ℂ (ιAB a) ≤
            spectralRadius ℂ a ^ (1 - θ) * spectralRadius ℂ (ιBC (ιAB a)) ^ θ := by
  simp only [IsSpectralInterpolation, Set.mem_Ioo]

/-- Spectral interpolation is anti-monotone in `S`. -/
theorem IsSpectralInterpolation.mono {ιAB : A →⋆ₐ[ℂ] B} {ιBC : B →⋆ₐ[ℂ] C}
    {S₁ S₂ : StarSubalgebra ℂ A} (h : S₁ ≤ S₂) (hinterp : IsSpectralInterpolation ιAB ιBC S₂) :
    IsSpectralInterpolation ιAB ιBC S₁ := by
  obtain ⟨θ, hθ, hbound⟩ := hinterp
  exact ⟨θ, hθ, fun a ha hsa ↦ hbound a (h ha) hsa⟩

end SpectralPredicates

/-! ## Enveloping C⋆-Algebra Invariance for Nested Pairs -/

section EnvelopingInvariance

private theorem exists_bound_norm_star {E : Type*} [NormedRing E] [StarRing E]
    [NormedAlgebra ℂ E] [ContinuousStar E] [StarModule ℂ E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : E, ‖star a‖ ≤ C * ‖a‖ := by
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.continuousAt_iff.mp (continuous_star (R := E)).continuousAt 1 zero_lt_one
  refine ⟨2 / δ, by positivity, fun a ↦ ?_⟩
  by_cases ha : a = 0
  · simp [ha]
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    set t : ℝ := δ / (2 * ‖a‖)
    have ht_pos : 0 < t := by positivity
    have hdist : dist ((t : ℂ) • a) 0 < δ := by
      rw [dist_zero_right, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have : t * ‖a‖ = δ / 2 := by dsimp only [t]; field_simp
      linarith
    have hst : ‖star ((t : ℂ) • a)‖ < 1 := by
      have h0 := hδ hdist; rwa [star_zero, dist_zero_right] at h0
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le] at hst
    have h2 : t * ((2 / δ) * ‖a‖) = 1 := by dsimp only [t]; field_simp
    nlinarith

private theorem continuous_toEnveloping {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [ContinuousStar A] [StarModule ℂ A] :
    Continuous (StarAlgebra.toEnveloping A) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_norm_star (E := A)
  refine AddMonoidHomClass.continuous_of_bound (StarAlgebra.toEnveloping A) (√C) fun a ↦ ?_
  rw [StarAlgebra.norm_toEnveloping]
  calc StarAlgebra.envelopingSeminorm A a
      ≤ √‖star a * a‖ := StarAlgebra.envelopingSeminorm_le_sqrt_norm_star_mul_self a
    _ ≤ √(‖star a‖ * ‖a‖) := Real.sqrt_le_sqrt (norm_mul_le (star a) a)
    _ ≤ √((C * ‖a‖) * ‖a‖) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hC a) (norm_nonneg a))
    _ = √C * ‖a‖ := by rw [mul_assoc, Real.sqrt_mul hC0, Real.sqrt_mul_self (norm_nonneg a)]

private noncomputable def rangeInvToEnveloping {A B : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [NormedRing B] [StarRing B] [NormedAlgebra ℂ B]
    (ι : A →⋆ₐ[ℂ] B) : Set.range ι → StarAlgebra.EnvelopingCStarAlgebra A := by
  classical exact fun x ↦ StarAlgebra.toEnveloping A x.2.choose

private theorem rangeInvToEnveloping_apply {A B : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [NormedRing B] [StarRing B] [NormedAlgebra ℂ B]
    {ι : A →⋆ₐ[ℂ] B} (hinj : Function.Injective ι) (a : A) :
    rangeInvToEnveloping ι ⟨ι a, ⟨a, rfl⟩⟩ = StarAlgebra.toEnveloping A a := by
  classical
  exact congrArg _ (hinj (⟨a, rfl⟩ : ∃ x, ι x = ι a).choose_spec)

section NestedBanachPair

variable {A B : Type*}
  [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [ContinuousStar A] [StarModule ℂ A]
  [NormedRing B] [StarRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [ContinuousStar B] [StarModule ℂ B]

private theorem norm_toEnveloping_le_of_invariantSpectralRadius
    {ι : A →⋆ₐ[ℂ] B} (hpair : IsNestedPair ι) {S : StarSubalgebra ℂ A}
    (hS : Dense (S : Set A)) (hinv : HasInvariantSpectralRadius ι S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : A, ‖StarAlgebra.toEnveloping A a‖ ≤ K * ‖ι a‖ := by
  obtain ⟨CB, hCB0, hCB⟩ := exists_bound_norm_star (E := B)
  refine ⟨√CB, Real.sqrt_nonneg CB, ?_⟩
  have hSbound : ∀ a ∈ (S : Set A), ‖StarAlgebra.toEnveloping A a‖ ≤ √CB * ‖ι a‖ := fun a ha ↦ by
    have haS : a ∈ S := ha
    have hsq_enn : ENNReal.ofReal (‖StarAlgebra.toEnveloping A a‖ ^ 2) ≤
        ENNReal.ofReal ‖ι (star a * a)‖ := by
      calc ENNReal.ofReal (‖StarAlgebra.toEnveloping A a‖ ^ 2)
          ≤ spectralRadius ℂ (star a * a) :=
            StarAlgebra.ofReal_norm_starHom_sq_le_spectralRadius_star_mul_self
              (StarAlgebra.toEnveloping A) a
        _ = spectralRadius ℂ (ι (star a * a)) :=
            hinv (star a * a) (mul_mem (star_mem haS) haS) (IsSelfAdjoint.star_mul_self a)
        _ ≤ (‖ι (star a * a)‖₊ : ℝ≥0∞) := spectralRadius_le_nnNorm (𝕜 := ℂ) (ι (star a * a))
        _ = ENNReal.ofReal ‖ι (star a * a)‖ := by rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    have hsq : ‖StarAlgebra.toEnveloping A a‖ ^ 2 ≤ (√CB * ‖ι a‖) ^ 2 := by
      calc ‖StarAlgebra.toEnveloping A a‖ ^ 2
          ≤ ‖ι (star a * a)‖ := (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hsq_enn
        _ = ‖star (ι a) * ι a‖ := by rw [map_mul, map_star]
        _ ≤ ‖star (ι a)‖ * ‖ι a‖ := norm_mul_le _ _
        _ ≤ (CB * ‖ι a‖) * ‖ι a‖ := mul_le_mul_of_nonneg_right (hCB (ι a)) (norm_nonneg _)
        _ = (√CB * ‖ι a‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hCB0]; ring
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)
  have hclosed : IsClosed {a : A | ‖StarAlgebra.toEnveloping A a‖ ≤ √CB * ‖ι a‖} :=
    isClosed_le (continuous_norm.comp continuous_toEnveloping)
      (continuous_const.mul (continuous_norm.comp hpair.continuous))
  exact fun a ↦ hclosed.closure_subset_iff.mpr hSbound (by rw [hS.closure_eq]; trivial)

private theorem uniformContinuous_rangeInvToEnveloping
    {ι : A →⋆ₐ[ℂ] B} (hpair : IsNestedPair ι) {S : StarSubalgebra ℂ A}
    (hS : Dense (S : Set A)) (hinv : HasInvariantSpectralRadius ι S) :
    UniformContinuous (rangeInvToEnveloping ι) := by
  classical
  obtain ⟨K, hK0, hK⟩ := norm_toEnveloping_le_of_invariantSpectralRadius hpair hS hinv
  refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun x y ↦ ?_).uniformContinuous
  change dist (StarAlgebra.toEnveloping A x.2.choose)
    (StarAlgebra.toEnveloping A y.2.choose) ≤ (K.toNNReal : ℝ) * dist x.1 y.1
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal K hK0]
  calc ‖StarAlgebra.toEnveloping A (x.2.choose - y.2.choose)‖
      ≤ K * ‖ι (x.2.choose - y.2.choose)‖ := hK _
    _ = K * ‖x.1 - y.1‖ := by rw [map_sub, x.2.choose_spec, y.2.choose_spec]

private noncomputable def extendToEnvelopingOfInvariant
    (ι : A →⋆ₐ[ℂ] B) (hpair : IsNestedPair ι) (S : StarSubalgebra ℂ A)
    (hS : Dense (S : Set A)) (hinv : HasInvariantSpectralRadius ι S) :
    B →⋆ₐ[ℂ] StarAlgebra.EnvelopingCStarAlgebra A := by
  have huc := uniformContinuous_rangeInvToEnveloping hpair hS hinv
  let F := hpair.denseRange.extend (rangeInvToEnveloping ι)
  have hF_cont : Continuous F := (hpair.denseRange.uniformContinuous_extend huc).continuous
  have hF_apply : ∀ a : A, F (ι a) = StarAlgebra.toEnveloping A a := fun a ↦
    (hpair.denseRange.extend_of_ind huc ⟨ι a, ⟨a, rfl⟩⟩).trans
      (rangeInvToEnveloping_apply hpair.injective a)
  exact
    { toFun := F
      map_one' := by rw [← map_one ι, hF_apply, map_one]
      map_zero' := by rw [← map_zero ι, hF_apply, map_zero]
      commutes' := fun r ↦ by rw [← AlgHomClass.commutes ι r, hF_apply, AlgHomClass.commutes]
      map_add' := fun x y ↦ congrFun ((hpair.denseRange.prodMap hpair.denseRange).equalizer
        (hF_cont.comp continuous_add)
        ((hF_cont.comp continuous_fst).add (hF_cont.comp continuous_snd))
        (by ext ⟨a, b⟩; simp [hF_apply, ← map_add])) (x, y)
      map_mul' := fun x y ↦ congrFun ((hpair.denseRange.prodMap hpair.denseRange).equalizer
        (hF_cont.comp continuous_mul)
        ((hF_cont.comp continuous_fst).mul (hF_cont.comp continuous_snd))
        (by ext ⟨a, b⟩; simp [hF_apply, ← map_mul])) (x, y)
      map_star' := fun x ↦ congrFun (hpair.denseRange.equalizer
        (hF_cont.comp continuous_star) (continuous_star.comp hF_cont)
        (by ext a; simp [hF_apply, ← map_star])) x }

/-- For a nested pair `ι : A →⋆ₐ[ℂ] B` of Banach ⋆-algebras with continuous involution and a dense
⋆-subalgebra `S ⊆ A` whose self-adjoint part has invariant spectral radius, `A` and `B` have
canonically isomorphic universal enveloping C⋆-algebras. -/
noncomputable def envelopingCStarEquivOfInvariantSpectralRadius
    (ι : A →⋆ₐ[ℂ] B) (hpair : IsNestedPair ι) (S : StarSubalgebra ℂ A)
    (hS : Dense (S : Set A)) (hinv : HasInvariantSpectralRadius ι S) :
    StarAlgebra.EnvelopingCStarAlgebra A ≃⋆ₐ[ℂ] StarAlgebra.EnvelopingCStarAlgebra B := by
  let ψ₁ : StarAlgebra.EnvelopingCStarAlgebra A →⋆ₐ[ℂ] StarAlgebra.EnvelopingCStarAlgebra B :=
    StarAlgebra.envelopingLiftEquiv.symm ((StarAlgebra.toEnveloping B).comp ι)
  let F := extendToEnvelopingOfInvariant ι hpair S hS hinv
  let ψ₂ : StarAlgebra.EnvelopingCStarAlgebra B →⋆ₐ[ℂ] StarAlgebra.EnvelopingCStarAlgebra A :=
    StarAlgebra.envelopingLiftEquiv.symm F
  have huc := uniformContinuous_rangeInvToEnveloping hpair hS hinv
  have hF_apply : ∀ a : A, F (ι a) = StarAlgebra.toEnveloping A a := fun a ↦
    (hpair.denseRange.extend_of_ind huc ⟨ι a, ⟨a, rfl⟩⟩).trans
      (rangeInvToEnveloping_apply hpair.injective a)
  have hleft : ψ₂.comp ψ₁ = StarAlgHom.id ℂ _ := by
    apply StarAlgebra.enveloping_hom_ext; ext a
    change ψ₂ (ψ₁ (StarAlgebra.toEnveloping A a)) = StarAlgebra.toEnveloping A a
    simp only [ψ₁, ψ₂, StarAlgebra.envelopingLiftEquiv_symm_apply, StarAlgHom.comp_apply,
      hF_apply]
  have hright : ψ₁.comp ψ₂ = StarAlgHom.id ℂ _ := by
    apply StarAlgebra.enveloping_hom_ext
    have hF_cont : Continuous F := (hpair.denseRange.uniformContinuous_extend huc).continuous
    have heq : (ψ₁.comp F : B → StarAlgebra.EnvelopingCStarAlgebra B) =
        StarAlgebra.toEnveloping B := by
      apply hpair.denseRange.equalizer
        ((StarAlgebra.continuous_starHom ψ₁).comp hF_cont) continuous_toEnveloping
      ext a; change ψ₁ (F (ι a)) = StarAlgebra.toEnveloping B (ι a)
      rw [hF_apply]
      simp only [ψ₁, StarAlgebra.envelopingLiftEquiv_symm_apply, StarAlgHom.comp_apply]
    ext b; change ψ₁ (ψ₂ (StarAlgebra.toEnveloping B b)) = StarAlgebra.toEnveloping B b
    rw [show ψ₂ (StarAlgebra.toEnveloping B b) = F b from
      StarAlgebra.envelopingLiftEquiv_symm_apply F b]
    exact congrFun heq b
  exact StarAlgEquiv.ofStarAlgHom ψ₁ ψ₂ hleft hright

/-- Action of `envelopingCStarEquivOfInvariantSpectralRadius` on `toEnveloping A`. -/
@[simp]
theorem envelopingCStarEquivOfInvariantSpectralRadius_toEnveloping
    (ι : A →⋆ₐ[ℂ] B) (hpair : IsNestedPair ι) (S : StarSubalgebra ℂ A)
    (hS : Dense (S : Set A)) (hinv : HasInvariantSpectralRadius ι S) (a : A) :
    envelopingCStarEquivOfInvariantSpectralRadius ι hpair S hS hinv
      (StarAlgebra.toEnveloping A a) = StarAlgebra.toEnveloping B (ι a) := by
  change StarAlgebra.envelopingLiftEquiv.symm ((StarAlgebra.toEnveloping B).comp ι)
    (StarAlgebra.toEnveloping A a) = StarAlgebra.toEnveloping B (ι a)
  simp

end NestedBanachPair

private noncomputable def envelopingCStarEquivSelf {B : Type*} [CStarAlgebra B] :
    StarAlgebra.EnvelopingCStarAlgebra B ≃⋆ₐ[ℂ] B :=
  StarAlgEquiv.ofStarAlgHom
    (StarAlgebra.envelopingLiftEquiv.symm (StarAlgHom.id ℂ B)) (StarAlgebra.toEnveloping B)
    (StarAlgebra.enveloping_hom_ext (by ext b; simp)) (by ext b; simp)

/-- When `B` is already a C⋆-algebra, a nested pair `ι : A →⋆ₐ[ℂ] B` with invariant spectral
radius on a dense ⋆-subalgebra `S ⊆ A` identifies `B` with `EnvelopingCStarAlgebra A`. -/
noncomputable def cstarAlgebraEquivEnvelopingOfInvariantSpectralRadius {A B : Type*}
    [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [ContinuousStar A] [StarModule ℂ A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) (hpair : IsNestedPair ι) (S : StarSubalgebra ℂ A)
    (hS : Dense (S : Set A)) (hinv : HasInvariantSpectralRadius ι S) :
    StarAlgebra.EnvelopingCStarAlgebra A ≃⋆ₐ[ℂ] B :=
  (envelopingCStarEquivOfInvariantSpectralRadius ι hpair S hS hinv).trans envelopingCStarEquivSelf

/-- Action of `cstarAlgebraEquivEnvelopingOfInvariantSpectralRadius` on `toEnveloping A`. -/
@[simp]
theorem cstarAlgebraEquivEnvelopingOfInvariantSpectralRadius_toEnveloping {A B : Type*}
    [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [ContinuousStar A] [StarModule ℂ A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) (hpair : IsNestedPair ι) (S : StarSubalgebra ℂ A)
    (hS : Dense (S : Set A)) (hinv : HasInvariantSpectralRadius ι S) (a : A) :
    cstarAlgebraEquivEnvelopingOfInvariantSpectralRadius ι hpair S hS hinv
      (StarAlgebra.toEnveloping A a) = ι a := by
  simp only [cstarAlgebraEquivEnvelopingOfInvariantSpectralRadius, StarAlgEquiv.trans_apply,
    envelopingCStarEquivOfInvariantSpectralRadius_toEnveloping]
  change StarAlgebra.envelopingLiftEquiv.symm (StarAlgHom.id ℂ B)
    (StarAlgebra.toEnveloping B (ι a)) = ι a
  simp

end EnvelopingInvariance

/-! ## Spectral Mapping for Quadratic Expressions and Spectral Interpolation -/

section SpectralInterpolation

private theorem le_spectralRadius_of_mem_spectrum {R : Type*} [Ring R] [Algebra ℂ R]
    {x : R} {z : ℂ} (hz : z ∈ spectrum ℂ x) : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ x :=
  le_iSup₂ (f := fun k (_ : k ∈ quasispectrum ℂ x) ↦ (‖k‖₊ : ℝ≥0∞)) z
    (spectrum_subset_quasispectrum ℂ x hz)

private theorem spectralRadius_le_of_forall_mem_spectrum {R : Type*} [Ring R] [Algebra ℂ R]
    {x : R} {r : ℝ} (h : ∀ z ∈ spectrum ℂ x, ‖z‖ ≤ r) :
    spectralRadius ℂ x ≤ ENNReal.ofReal r := by
  rw [spectralRadius]; refine iSup₂_le fun z hz ↦ ?_
  rcases (quasispectrum_eq_spectrum_union_zero ℂ x ▸ hz) with hz | rfl
  · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]; exact ENNReal.ofReal_le_ofReal (h z hz)
  · simp

private theorem spectralRadius_map_le {R S : Type*} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (x : R) : spectralRadius ℂ (f x) ≤ spectralRadius ℂ x := by
  rw [spectralRadius, spectralRadius]; refine iSup₂_le fun z hz ↦ ?_
  rcases (quasispectrum_eq_spectrum_union_zero ℂ (f x) ▸ hz) with hz | rfl
  · exact le_iSup₂_of_le z
      (spectrum_subset_quasispectrum ℂ x (AlgHom.spectrum_apply_subset f x hz)) le_rfl
  · simp

private theorem norm_le_toReal_spectralRadius {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {x : R} {z : ℂ} (hz : z ∈ spectrum ℂ x) :
    ‖z‖ ≤ (spectralRadius ℂ x).toReal := by
  have hlt : spectralRadius ℂ x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm (𝕜 := ℂ) x)
  simpa using ENNReal.toReal_mono hlt (le_spectralRadius_of_mem_spectrum hz)

private theorem norm_le_norm_of_mem_spectrum {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {x : R} {z : ℂ} (hz : z ∈ spectrum ℂ x) : ‖z‖ ≤ ‖x‖ := by
  have h1 : (‖z‖₊ : ℝ≥0∞) ≤ (‖x‖₊ : ℝ≥0∞) :=
    (le_spectralRadius_of_mem_spectrum hz).trans (spectralRadius_le_nnNorm (𝕜 := ℂ) x)
  exact_mod_cast h1

private theorem exists_mem_spectrum_of_mem_spectrum_sub_sq {R : Type*} [Ring R] [Algebra ℂ R]
    (x : R) (m c a : ℂ) (hc : c ≠ 0) {w : ℂ}
    (hw : w ∈ spectrum ℂ (m • (1 : R) - c • (x - a • (1 : R)) ^ 2)) :
    ∃ z ∈ spectrum ℂ x, w = m - c * (z - a) ^ 2 := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq ((m - w) / c) two_pos
  have hmw : m - w = c * u ^ 2 := by rw [hu, mul_div_cancel₀ _ hc]
  have hpoly : Polynomial.C w -
      (Polynomial.C m - Polynomial.C c * (Polynomial.X - Polynomial.C a) ^ 2) =
      Polynomial.C c * ((Polynomial.X - Polynomial.C (a + u)) *
        (Polynomial.X - Polynomial.C (a - u))) := by
    have hCmw : Polynomial.C w - Polynomial.C m = -(Polynomial.C c * Polynomial.C u ^ 2) := by
      rw [← map_sub, ← map_pow, ← map_mul, ← map_neg]; congr 1; linear_combination -hmw
    rw [map_add, map_sub]; linear_combination hCmw
  have hfac : algebraMap ℂ R w - (m • (1 : R) - c • (x - a • (1 : R)) ^ 2) =
      algebraMap ℂ R c * ((x - algebraMap ℂ R (a + u)) * (x - algebraMap ℂ R (a - u))) := by
    simpa only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.smul_def, mul_one] using congrArg (Polynomial.aeval x) hpoly
  have hnu : ¬ IsUnit ((x - algebraMap ℂ R (a + u)) * (x - algebraMap ℂ R (a - u))) := fun hp ↦
    (spectrum.mem_iff.mp hw) (hfac ▸ ((IsUnit.mk0 c hc).map (algebraMap ℂ R)).mul hp)
  have hor : ¬ IsUnit (x - algebraMap ℂ R (a + u)) ∨ ¬ IsUnit (x - algebraMap ℂ R (a - u)) := by
    by_contra h; push Not at h; exact hnu (h.1.mul h.2)
  rcases hor with h1 | h2
  · refine ⟨a + u, spectrum.mem_iff.mpr fun hu1 ↦ h1 ?_, by linear_combination -hmw⟩
    exact (show x - algebraMap ℂ R (a + u) = -(algebraMap ℂ R (a + u) - x) by abel) ▸ hu1.neg
  · refine ⟨a - u, spectrum.mem_iff.mpr fun hu2 ↦ h2 ?_, by linear_combination -hmw⟩
    exact (show x - algebraMap ℂ R (a - u) = -(algebraMap ℂ R (a - u) - x) by abel) ▸ hu2.neg

private theorem mem_spectrum_sub_sq_of_mem_spectrum {R : Type*} [Ring R] [Algebra ℂ R]
    (x : R) (m c a z : ℂ) (hz : z ∈ spectrum ℂ x) :
    m - c * (z - a) ^ 2 ∈ spectrum ℂ (m • (1 : R) - c • (x - a • (1 : R)) ^ 2) := by
  rw [spectrum.mem_iff]; intro hu
  have hpoly : Polynomial.C (m - c * (z - a) ^ 2) -
      (Polynomial.C m - Polynomial.C c * (Polynomial.X - Polynomial.C a) ^ 2) =
      Polynomial.C c * ((Polynomial.X - Polynomial.C z) *
        (Polynomial.X + Polynomial.C (z - 2 * a))) := by
    simp only [map_sub, map_mul, map_pow, map_ofNat]; ring
  have hfac : algebraMap ℂ R (m - c * (z - a) ^ 2) - (m • (1 : R) - c • (x - a • (1 : R)) ^ 2) =
      algebraMap ℂ R c * ((x - algebraMap ℂ R z) * (x + algebraMap ℂ R (z - 2 * a))) := by
    simpa only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.smul_def, mul_one] using congrArg (Polynomial.aeval x) hpoly
  have hcomm_c : Commute (algebraMap ℂ R c)
      ((x - algebraMap ℂ R z) * (x + algebraMap ℂ R (z - 2 * a))) := Algebra.commutes c _
  have hprod : IsUnit ((x - algebraMap ℂ R z) * (x + algebraMap ℂ R (z - 2 * a))) :=
    (hcomm_c.isUnit_mul_iff.mp (hfac ▸ hu)).2
  have hcomm : Commute (x - algebraMap ℂ R z) (x + algebraMap ℂ R (z - 2 * a)) := by
    have h := Commute.map (Commute.all (Polynomial.X - Polynomial.C z)
      (Polynomial.X + Polynomial.C (z - 2 * a))) (Polynomial.aeval (R := ℂ) x)
    rwa [map_sub, map_add, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C] at h
  have hxz : IsUnit (x - algebraMap ℂ R z) := (hcomm.isUnit_mul_iff.mp hprod).1
  exact (spectrum.mem_iff.mp hz)
    ((show algebraMap ℂ R z - x = -(x - algebraMap ℂ R z) by abel) ▸ hxz.neg)

private theorem spectralRadius_sub_sq_le {R : Type*} [Ring R] [Algebra ℂ R]
    {x : R} {m c a r : ℝ} (hc : c ≠ 0)
    (hspec : ∀ z ∈ spectrum ℂ x,
      z.im = 0 ∧ 0 ≤ m - c * (z.re - a) ^ 2 ∧ m - c * (z.re - a) ^ 2 ≤ r) :
    spectralRadius ℂ ((m : ℂ) • (1 : R) - (c : ℂ) • (x - (a : ℂ) • (1 : R)) ^ 2) ≤
      ENNReal.ofReal r := by
  refine spectralRadius_le_of_forall_mem_spectrum fun w hw ↦ ?_
  obtain ⟨z, hz, rfl⟩ := exists_mem_spectrum_of_mem_spectrum_sub_sq x (m : ℂ) (c : ℂ) (a : ℂ)
    (Complex.ofReal_ne_zero.mpr hc) hw
  obtain ⟨hzim, hlo, hhi⟩ := hspec z hz
  set zr : ℝ := z.re
  have hzeq : z = (zr : ℂ) := by apply Complex.ext <;> simp [zr, hzim]
  have hw_eq : (m : ℂ) - (c : ℂ) * (z - (a : ℂ)) ^ 2 = ((m - c * (zr - a) ^ 2 : ℝ) : ℂ) := by
    rw [hzeq]; push_cast; ring
  rw [hw_eq, Complex.norm_real, Real.norm_of_nonneg hlo]
  exact hhi

private theorem dense_map_of_isNestedPair {A B : Type*}
    [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A]
    [NormedRing B] [StarRing B] [NormedAlgebra ℂ B] [StarModule ℂ B]
    {ιAB : A →⋆ₐ[ℂ] B} (hpair : IsNestedPair ιAB) {S : StarSubalgebra ℂ A}
    (hS : Dense (S : Set A)) :
    Dense ((S.map ιAB : StarSubalgebra ℂ B) : Set B) := by
  change Dense (ιAB '' (S : Set A)); rw [dense_iff_closure_eq]
  have h1 : Set.range ιAB ⊆ closure (ιAB '' (S : Set A)) := by
    rw [← Set.image_univ, ← hS.closure_eq]
    exact image_closure_subset_closure_image hpair.continuous
  exact Set.univ_subset_iff.mp (hpair.denseRange.closure_eq ▸ closure_minimal h1 isClosed_closure)

variable {A B C : Type*}
  [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A]
  [NormedRing B] [StarRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormedRing C] [StarRing C] [NormedAlgebra ℂ C] [CompleteSpace C]

/-- Under spectral interpolation relative to a quasi-Hermitian ⋆-subalgebra `S ⊆ A`, every
self-adjoint element of `S` has equal spectral radii in `B` and `C`. -/
theorem spectralRadius_eq_of_isSpectralInterpolation
    {ιAB : A →⋆ₐ[ℂ] B} {ιBC : B →⋆ₐ[ℂ] C} {S : StarSubalgebra ℂ A}
    (hQH : IsQuasiHermitianIn S) (hinterp : IsSpectralInterpolation ιAB ιBC S) :
    ∀ a ∈ S, IsSelfAdjoint a →
      spectralRadius ℂ (ιAB a) = spectralRadius ℂ (ιBC (ιAB a)) := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hbound⟩ := (isSpectralInterpolation_iff ιAB ιBC S).mp hinterp
  intro a ha hsa
  refine le_antisymm ?_ (spectralRadius_map_le ιBC.toAlgHom (ιAB a))
  by_contra hlt; push Not at hlt
  have hrA_top : spectralRadius ℂ a ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm (𝕜 := ℂ) a)
  have hrB_top : spectralRadius ℂ (ιAB a) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm (𝕜 := ℂ) (ιAB a))
  set rA : ℝ := (spectralRadius ℂ a).toReal
  set rB : ℝ := (spectralRadius ℂ (ιAB a)).toReal
  set rC : ℝ := (spectralRadius ℂ (ιBC (ιAB a))).toReal
  have hrC_nonneg : 0 ≤ rC := ENNReal.toReal_nonneg
  have hrC_lt_rB : rC < rB := ENNReal.toReal_strict_mono hrB_top hlt
  have hrB_pos : 0 < rB := lt_of_le_of_lt hrC_nonneg hrC_lt_rB
  have hrB_le_rA : rB ≤ rA := ENNReal.toReal_mono hrA_top (spectralRadius_map_le ιAB.toAlgHom a)
  have hrA_pos : 0 < rA := lt_of_lt_of_le hrB_pos hrB_le_rA
  have hB_nontriv : Nontrivial B := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have : spectralRadius ℂ (ιAB a) = 0 := by simp [spectralRadius]
    exact not_lt_zero (this ▸ hlt)
  obtain ⟨z₀, hz₀_mem, hz₀_norm⟩ := spectrum.exists_nnNorm_eq_spectralRadius (ιAB a)
  have hz₀_im : z₀.im = 0 := hQH a ha hsa z₀ (AlgHom.spectrum_apply_subset ιAB.toAlgHom a hz₀_mem)
  set x₀ : ℝ := z₀.re
  have hz₀_eq : z₀ = (x₀ : ℂ) := by apply Complex.ext <;> simp [x₀, hz₀_im]
  have hx₀_abs : |x₀| = rB := by
    have h1 : ‖z₀‖ = rB := by simpa [rB] using congrArg ENNReal.toReal hz₀_norm
    simpa [hz₀_eq, Complex.norm_real] using h1
  set c : ℝ := (4 * rA ^ 2)⁻¹
  have hc_pos : 0 < c := by positivity
  set b : A := (1 : ℂ) • (1 : A) - (c : ℂ) • (a - (x₀ : ℂ) • (1 : A)) ^ 2
  have hb_mem : b ∈ S :=
    S.sub_mem (S.smul_mem S.one_mem _)
      (S.smul_mem (S.pow_mem (S.sub_mem ha (S.smul_mem S.one_mem _)) 2) _)
  have hb_sa : IsSelfAdjoint b := by
    rw [IsSelfAdjoint]
    simp only [b, star_sub, star_one, star_smul, Complex.star_def, Complex.conj_ofReal,
      star_pow, hsa.star_eq, one_smul]
  have hb_B_ge : (1 : ℝ≥0∞) ≤ spectralRadius ℂ (ιAB b) := by
    have hιb : ιAB b = (1 : ℂ) • (1 : B) - (c : ℂ) • (ιAB a - (x₀ : ℂ) • (1 : B)) ^ 2 := by
      simp only [b, map_sub, map_one, map_smul, map_pow]
    have h1_mem : (1 : ℂ) ∈ spectrum ℂ (ιAB b) := by
      rw [hιb]
      simpa using mem_spectrum_sub_sq_of_mem_spectrum (ιAB a) 1 (c : ℂ) (x₀ : ℂ) (x₀ : ℂ)
        (hz₀_eq ▸ hz₀_mem)
    simpa using le_spectralRadius_of_mem_spectrum h1_mem
  have hquad_le : ∀ zr : ℝ, |zr| ≤ rA → c * (zr - x₀) ^ 2 ≤ 1 := fun zr hzr ↦ by
    have hdiff : |zr - x₀| ≤ 2 * rA := by linarith [abs_sub zr x₀, hx₀_abs]
    have h1 : (zr - x₀) ^ 2 ≤ 4 * rA ^ 2 := by nlinarith [sq_abs (zr - x₀), abs_nonneg (zr - x₀)]
    have h2 : (4 * rA ^ 2)⁻¹ * (zr - x₀) ^ 2 ≤ (4 * rA ^ 2)⁻¹ * (4 * rA ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rwa [inv_mul_cancel₀ (by positivity)] at h2
  have hb_A_le : spectralRadius ℂ b ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    refine spectralRadius_sub_sq_le hc_pos.ne' fun z hz ↦ ?_
    have hzim : z.im = 0 := hQH a ha hsa z hz
    have hzr : |z.re| ≤ rA := (Complex.abs_re_le_norm z).trans (norm_le_toReal_spectralRadius hz)
    exact ⟨hzim, by linarith [hquad_le z.re hzr], by nlinarith [sq_nonneg (z.re - x₀)]⟩
  set ρ : ℝ := 1 - c * (rB - rC) ^ 2
  have hρ_lt : ρ < 1 := by
    linarith [mul_pos hc_pos (sq_pos_of_pos (sub_pos.mpr hrC_lt_rB))]
  have hρ_pos : 0 < ρ := by
    have h2 : (rB - rC) ^ 2 < 4 * rA ^ 2 := by nlinarith
    have h3 : (4 * rA ^ 2)⁻¹ * (rB - rC) ^ 2 < (4 * rA ^ 2)⁻¹ * (4 * rA ^ 2) :=
      mul_lt_mul_of_pos_left h2 (by positivity)
    rw [inv_mul_cancel₀ (by positivity)] at h3; linarith
  have hb_C_le : spectralRadius ℂ (ιBC (ιAB b)) ≤ ENNReal.ofReal ρ := by
    have hιbc : ιBC (ιAB b) =
        (1 : ℂ) • (1 : C) - (c : ℂ) • (ιBC (ιAB a) - (x₀ : ℂ) • (1 : C)) ^ 2 := by
      simp only [b, map_sub, map_one, map_smul, map_pow]
    rw [hιbc]
    refine spectralRadius_sub_sq_le hc_pos.ne' fun z hz ↦ ?_
    have hzim : z.im = 0 :=
      hQH a ha hsa z (AlgHom.spectrum_apply_subset (ιBC.comp ιAB).toAlgHom a hz)
    have hzr_C : |z.re| ≤ rC :=
      (Complex.abs_re_le_norm z).trans (norm_le_toReal_spectralRadius hz)
    have hdiff_lo : rB - rC ≤ |z.re - x₀| := by
      have h1 := abs_sub_abs_le_abs_sub x₀ z.re; rw [abs_sub_comm, hx₀_abs] at h1; linarith
    have hsq_lo : c * (rB - rC) ^ 2 ≤ c * (z.re - x₀) ^ 2 := by
      have h1 : (rB - rC) ^ 2 ≤ (z.re - x₀) ^ 2 := by
        nlinarith [sq_abs (z.re - x₀), sub_pos.mpr hrC_lt_rB]
      exact mul_le_mul_of_nonneg_left h1 hc_pos.le
    exact ⟨hzim, by linarith [hquad_le z.re (hzr_C.trans (hrC_lt_rB.le.trans hrB_le_rA))],
      by linarith⟩
  have hcontra : (1 : ℝ≥0∞) < 1 := calc
    (1 : ℝ≥0∞) ≤ spectralRadius ℂ (ιAB b) := hb_B_ge
    _ ≤ spectralRadius ℂ b ^ (1 - θ) * spectralRadius ℂ (ιBC (ιAB b)) ^ θ := hbound b hb_mem hb_sa
    _ ≤ (1 : ℝ≥0∞) ^ (1 - θ) * (ENNReal.ofReal ρ) ^ θ :=
        mul_le_mul' (ENNReal.rpow_le_rpow hb_A_le (by linarith))
          (ENNReal.rpow_le_rpow hb_C_le hθ0.le)
    _ = ENNReal.ofReal (ρ ^ θ) := by
        rw [ENNReal.one_rpow, one_mul, ENNReal.ofReal_rpow_of_pos hρ_pos]
    _ < ENNReal.ofReal 1 :=
        (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (Real.rpow_lt_one hρ_pos.le hρ_lt hθ0)
    _ = 1 := ENNReal.ofReal_one
  exact lt_irrefl 1 hcontra

/-- Under spectral interpolation relative to a quasi-Hermitian ⋆-subalgebra `S ⊆ A`, the image
`S.map ιAB` has invariant spectral radius along `ιBC`. -/
theorem hasInvariantSpectralRadius_of_isSpectralInterpolation [StarModule ℂ B]
    {ιAB : A →⋆ₐ[ℂ] B} {ιBC : B →⋆ₐ[ℂ] C} {S : StarSubalgebra ℂ A}
    (hQH : IsQuasiHermitianIn S) (hinterp : IsSpectralInterpolation ιAB ιBC S) :
    HasInvariantSpectralRadius ιBC (S.map ιAB) := by
  intro b hb hsb; rw [StarSubalgebra.mem_map] at hb; obtain ⟨a, ha, rfl⟩ := hb
  set a' : A := (2 : ℂ)⁻¹ • (a + star a)
  have ha'_sa : IsSelfAdjoint a' := by
    rw [IsSelfAdjoint]
    simp only [a', star_smul, star_add, star_star, add_comm (star a)]; congr 1; simp
  have hι_eq : ιAB a' = ιAB a := by
    simp only [a', map_smul, map_add, map_star, hsb.star_eq]
    rw [← two_smul ℂ (ιAB a), smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  rw [← hι_eq]
  exact spectralRadius_eq_of_isSpectralInterpolation hQH hinterp a'
    (S.smul_mem (add_mem ha (star_mem ha)) _) ha'_sa

/-- A nested triple `(A, B, C)` with spectral interpolation relative to a dense quasi-Hermitian
⋆-subalgebra `S ⊆ A` induces a canonical ⋆-isomorphism between the universal enveloping
C⋆-algebras of `B` and `C`. -/
noncomputable def envelopingCStarEquivOfSpectralInterpolation
    [ContinuousStar B] [StarModule ℂ B] [ContinuousStar C] [StarModule ℂ C]
    (ιAB : A →⋆ₐ[ℂ] B) (ιBC : B →⋆ₐ[ℂ] C) (htriple : IsNestedTriple ιAB ιBC)
    (S : StarSubalgebra ℂ A) (hS : Dense (S : Set A))
    (hQH : IsQuasiHermitianIn S) (hinterp : IsSpectralInterpolation ιAB ιBC S) :
    StarAlgebra.EnvelopingCStarAlgebra B ≃⋆ₐ[ℂ] StarAlgebra.EnvelopingCStarAlgebra C :=
  envelopingCStarEquivOfInvariantSpectralRadius ιBC htriple.2 (S.map ιAB)
    (dense_map_of_isNestedPair htriple.1 hS)
    (hasInvariantSpectralRadius_of_isSpectralInterpolation hQH hinterp)

/-- Action of `envelopingCStarEquivOfSpectralInterpolation` on `toEnveloping B`. -/
@[simp]
theorem envelopingCStarEquivOfSpectralInterpolation_toEnveloping
    [ContinuousStar B] [StarModule ℂ B] [ContinuousStar C] [StarModule ℂ C]
    (ιAB : A →⋆ₐ[ℂ] B) (ιBC : B →⋆ₐ[ℂ] C) (htriple : IsNestedTriple ιAB ιBC)
    (S : StarSubalgebra ℂ A) (hS : Dense (S : Set A))
    (hQH : IsQuasiHermitianIn S) (hinterp : IsSpectralInterpolation ιAB ιBC S) (b : B) :
    envelopingCStarEquivOfSpectralInterpolation ιAB ιBC htriple S hS hQH hinterp
      (StarAlgebra.toEnveloping B b) = StarAlgebra.toEnveloping C (ιBC b) :=
  envelopingCStarEquivOfInvariantSpectralRadius_toEnveloping ιBC htriple.2 (S.map ιAB)
    (dense_map_of_isNestedPair htriple.1 hS)
    (hasInvariantSpectralRadius_of_isSpectralInterpolation hQH hinterp) b

end SpectralInterpolation

/-! ## Barnes–Hulanicki Theorem -/

section BarnesHulanicki

variable {A B : Type*}
  [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A]
  [NormedRing B] [StarRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [StarAlgebra.IsHermitianStarAlgebra B]

/-- First step of the Barnes–Hulanicki theorem: if `B` is a Hermitian Banach ⋆-algebra and
`S ⊆ A` has invariant spectral radius along `ι : A →⋆ₐ[ℂ] B`, then `S` is quasi-Hermitian. -/
theorem isQuasiHermitianIn_of_hasInvariantSpectralRadius
    {ι : A →⋆ₐ[ℂ] B} {S : StarSubalgebra ℂ A} (hinv : HasInvariantSpectralRadius ι S) :
    IsQuasiHermitianIn S := by
  intro h hh hsa z hz
  set α : ℝ := z.re; set β : ℝ := z.im; set M : ℝ := (‖ι h‖ + |α|) ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  set q : A := (M : ℂ) • (1 : A) - (1 : ℂ) • (h - (α : ℂ) • (1 : A)) ^ 2
  have hq_mem : q ∈ S :=
    S.sub_mem (S.smul_mem S.one_mem _)
      (S.smul_mem (S.pow_mem (S.sub_mem hh (S.smul_mem S.one_mem _)) 2) _)
  have hq_sa : IsSelfAdjoint q := by
    rw [IsSelfAdjoint]
    simp only [q, star_sub, star_smul, star_one, Complex.star_def, Complex.conj_ofReal,
      star_pow, hsa.star_eq]
  have hlo : ENNReal.ofReal (M + β ^ 2) ≤ spectralRadius ℂ q := by
    have hmem := mem_spectrum_sub_sq_of_mem_spectrum h (M : ℂ) 1 (α : ℂ) z hz
    have hval : (M : ℂ) - 1 * (z - (α : ℂ)) ^ 2 = ((M + β ^ 2 : ℝ) : ℂ) := by
      have hz_eq : z = (α : ℂ) + (β : ℂ) * Complex.I := by apply Complex.ext <;> simp [α, β]
      rw [hz_eq]; push_cast; ring_nf; simp [Complex.I_sq]
    have hle := le_spectralRadius_of_mem_spectrum (hval ▸ hmem)
    rwa [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hle
  have hhi : spectralRadius ℂ (ι q) ≤ ENNReal.ofReal M := by
    have hιq : ι q = (M : ℂ) • (1 : B) - (1 : ℂ) • (ι h - (α : ℂ) • (1 : B)) ^ 2 := by
      simp only [q, map_sub, map_smul, map_one, map_pow]
    rw [hιq]
    refine spectralRadius_sub_sq_le one_ne_zero fun ζ hζ ↦ ?_
    have hζim : ζ.im = 0 := StarAlgebra.IsSelfAdjoint.im_eq_zero_of_mem_spectrum (hsa.map ι) hζ
    have hζr : |ζ.re| ≤ ‖ι h‖ :=
      (Complex.abs_re_le_norm ζ).trans (norm_le_norm_of_mem_spectrum hζ)
    have hdiff : |ζ.re - α| ≤ ‖ι h‖ + |α| := by linarith [abs_sub ζ.re α, hζr]
    have hsq_le : (ζ.re - α) ^ 2 ≤ (‖ι h‖ + |α|) ^ 2 := by
      nlinarith [sq_abs (ζ.re - α), abs_nonneg (ζ.re - α), norm_nonneg (ι h), abs_nonneg α]
    exact ⟨hζim, by dsimp only [M]; linarith, by linarith [sq_nonneg (ζ.re - α)]⟩
  have hle : M + β ^ 2 ≤ M :=
    (ENNReal.ofReal_le_ofReal_iff hM_pos.le).mp ((hlo.trans_eq (hinv q hq_mem hq_sa)).trans hhi)
  nlinarith

private theorem aeval_map_ofReal_mem (S : StarSubalgebra ℂ A) {h : A} (hh : h ∈ S) (p : ℝ[X]) :
    Polynomial.aeval h (p.map (algebraMap ℝ ℂ)) ∈ S := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add]; exact S.add_mem hp hq
  | monomial n c =>
      rw [Polynomial.eval₂_monomial]
      change algebraMap ℂ A (algebraMap ℝ ℂ c) * h ^ n ∈ S
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact S.smul_mem (S.pow_mem hh n) _

private theorem isSelfAdjoint_aeval_map_ofReal {h : A} (hsa : IsSelfAdjoint h) (p : ℝ[X]) :
    IsSelfAdjoint (Polynomial.aeval h (p.map (algebraMap ℝ ℂ))) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add]; exact hp.add hq
  | monomial n c =>
      rw [Polynomial.eval₂_monomial, IsSelfAdjoint]
      change star (algebraMap ℂ A (c : ℂ) * h ^ n) = algebraMap ℂ A (c : ℂ) * h ^ n
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, star_smul, Complex.star_def,
        Complex.conj_ofReal, star_pow, hsa.star_eq]

/-- Second step of the Barnes–Hulanicki theorem: every self-adjoint element of `S` has the same
spectrum in `A` and `B`. -/
theorem spectrum_eq_of_isSelfAdjoint_of_hasInvariantSpectralRadius [CompleteSpace A]
    {ι : A →⋆ₐ[ℂ] B} {S : StarSubalgebra ℂ A} (hinv : HasInvariantSpectralRadius ι S) :
    ∀ h ∈ S, IsSelfAdjoint h → spectrum ℂ h = spectrum ℂ (ι h) := by
  have hQH := isQuasiHermitianIn_of_hasInvariantSpectralRadius hinv
  intro h hh hsa
  refine Set.Subset.antisymm ?_ (AlgHom.spectrum_apply_subset ι.toAlgHom h)
  intro z₀ hz₀; by_contra hz₀_notB
  have hA_nontriv : Nontrivial A := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hz₀ (isUnit_of_subsingleton _)
  set x₀ : ℝ := z₀.re
  have hz₀_eq : z₀ = (x₀ : ℂ) := by apply Complex.ext <;> simp [x₀, hQH h hh hsa z₀ hz₀]
  set R : ℝ := ‖h‖ + 1
  have hx₀_Icc : x₀ ∈ Set.Icc (-R) R := by
    have h2 : |x₀| ≤ ‖h‖ := by
      simpa [hz₀_eq, Complex.norm_real] using norm_le_norm_of_mem_spectrum hz₀
    rw [abs_le] at h2; exact ⟨by linarith, by linarith⟩
  set K : Set ℝ := Complex.ofReal ⁻¹' spectrum ℂ (ι h)
  have hK_closed : IsClosed K :=
    (spectrum.isCompact (ι h)).isClosed.preimage Complex.continuous_ofReal
  obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl x₀
    (by simpa [K, ← hz₀_eq] using hz₀_notB)
  set g : ℝ → ℝ := fun t ↦ max 0 (1 - |t - x₀| / δ)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R g (by fun_prop) (1 / 4)
    (by norm_num)
  set pℂ : ℂ[X] := p.map (algebraMap ℝ ℂ)
  set a : A := Polynomial.aeval h pℂ
  have hp_x₀ : (3 / 4 : ℝ) ≤ |p.eval x₀| := by
    have h1 := hp x₀ hx₀_Icc; simp only [g, sub_self, abs_zero, zero_div, sub_zero,
      max_eq_right zero_le_one, abs_lt] at h1
    exact le_trans (by linarith) (le_abs_self _)
  have hlo : ENNReal.ofReal (3 / 4) ≤ spectralRadius ℂ a := by
    have hmem : pℂ.eval z₀ ∈ spectrum ℂ a := by
      rw [spectrum.map_polynomial_aeval h pℂ]; exact ⟨z₀, hz₀, rfl⟩
    have heval : pℂ.eval z₀ = Complex.ofReal (p.eval x₀) := by
      rw [hz₀_eq]; exact Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := p) (x := x₀)
    have h1 := le_spectralRadius_of_mem_spectrum (heval ▸ hmem)
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs] at h1
    exact (ENNReal.ofReal_le_ofReal hp_x₀).trans h1
  have hhi : spectralRadius ℂ (ι a) ≤ ENNReal.ofReal (1 / 4) := by
    refine spectralRadius_le_of_forall_mem_spectrum fun w hw ↦ ?_
    have hB_nontriv : Nontrivial B := by
      by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
      exact hw (isUnit_of_subsingleton _)
    have hιa : ι a = Polynomial.aeval (ι h) pℂ := by
      simpa [a] using (Polynomial.aeval_algHom_apply ι.toAlgHom h pℂ).symm
    rw [hιa, spectrum.map_polynomial_aeval (ι h) pℂ] at hw
    obtain ⟨ζ, hζ, rfl⟩ := hw
    have hζ_A : ζ ∈ spectrum ℂ h := AlgHom.spectrum_apply_subset ι.toAlgHom h hζ
    set t : ℝ := ζ.re
    have hζ_eq : ζ = (t : ℂ) := by apply Complex.ext <;> simp [t, hQH h hh hsa ζ hζ_A]
    have ht_Icc : t ∈ Set.Icc (-R) R := by
      have h2 : |t| ≤ ‖h‖ := by
        simpa [hζ_eq, Complex.norm_real] using norm_le_norm_of_mem_spectrum hζ_A
      rw [abs_le] at h2; exact ⟨by linarith, by linarith⟩
    have hgt : g t = 0 := by
      have hdist : δ ≤ |t - x₀| := by
        by_contra hlt; push Not at hlt
        exact hδball (by simpa [Metric.mem_ball, Real.dist_eq] using hlt)
          (by simpa [K, ← hζ_eq] using hζ)
      simp only [g, max_eq_left_iff]; linarith [(one_le_div hδpos).mpr hdist]
    have hpt : |p.eval t| ≤ 1 / 4 := by
      have h1 := hp t ht_Icc; rw [hgt, sub_zero] at h1; exact h1.le
    have heval : pℂ.eval ζ = Complex.ofReal (p.eval t) := by
      rw [hζ_eq]; exact Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := p) (x := t)
    dsimp only; rw [heval, Complex.norm_real, Real.norm_eq_abs]; exact hpt
  have hcontra : (3 / 4 : ℝ) ≤ 1 / 4 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
      ((hlo.trans_eq (hinv a (aeval_map_ofReal_mem S hh p)
        (isSelfAdjoint_aeval_map_ofReal hsa p))).trans hhi)
  norm_num at hcontra

/-- **Barnes–Hulanicki theorem**: if `B` is a Hermitian Banach ⋆-algebra and a ⋆-subalgebra
`S ⊆ A` has invariant spectral radius along `ι : A →⋆ₐ[ℂ] B`, then `S` is a spectral subalgebra
along `ι`. -/
theorem isSpectralSubalgebra_of_hasInvariantSpectralRadius_of_isHermitian [CompleteSpace A]
    {ι : A →⋆ₐ[ℂ] B} {S : StarSubalgebra ℂ A} (hinv : HasInvariantSpectralRadius ι S) :
    IsSpectralSubalgebra ι S := by
  have hself := spectrum_eq_of_isSelfAdjoint_of_hasInvariantSpectralRadius hinv
  intro f hf
  refine Set.Subset.antisymm ?_ (AlgHom.spectrum_apply_subset ι.toAlgHom f)
  intro z hz; by_contra hz_notB
  set b : A := algebraMap ℂ A z - f
  have hb_mem : b ∈ S := S.sub_mem (S.algebraMap_mem z) hf
  have hιb_unit : IsUnit (ι b) := by
    have : ι b = algebraMap ℂ B z - ι f := by simp only [b, map_sub, AlgHomClass.commutes]
    rw [this]; simpa [spectrum.mem_iff] using hz_notB
  have hleft_unit : IsUnit (star b * b) := by
    have h0 : (0 : ℂ) ∉ spectrum ℂ (ι (star b * b)) := by
      rw [spectrum.zero_mem_iff, not_not, map_mul, map_star]; exact hιb_unit.star.mul hιb_unit
    rw [← hself (star b * b) (mul_mem (star_mem hb_mem) hb_mem)
      (IsSelfAdjoint.star_mul_self b)] at h0
    rwa [spectrum.zero_mem_iff, not_not] at h0
  have hright_unit : IsUnit (b * star b) := by
    have h0 : (0 : ℂ) ∉ spectrum ℂ (ι (b * star b)) := by
      rw [spectrum.zero_mem_iff, not_not, map_mul, map_star]; exact hιb_unit.mul hιb_unit.star
    rw [← hself (b * star b) (mul_mem hb_mem (star_mem hb_mem))
      (IsSelfAdjoint.mul_star_self b)] at h0
    rwa [spectrum.zero_mem_iff, not_not] at h0
  obtain ⟨u, hu⟩ := hleft_unit; obtain ⟨v, hv⟩ := hright_unit
  have hmul_left : (↑u⁻¹ * star b) * b = 1 := by rw [mul_assoc, ← hu, Units.inv_mul]
  have hmul_right : b * (star b * ↑v⁻¹) = 1 := by rw [← mul_assoc, ← hv, Units.mul_inv]
  have hinv_eq : (↑u⁻¹ : A) * star b = star b * (↑v⁻¹ : A) := calc
    (↑u⁻¹ : A) * star b = ((↑u⁻¹ : A) * star b) * (b * (star b * ↑v⁻¹)) := by
      rw [hmul_right, mul_one]
    _ = (((↑u⁻¹ : A) * star b) * b) * (star b * ↑v⁻¹) := by simp only [mul_assoc]
    _ = star b * ↑v⁻¹ := by rw [hmul_left, one_mul]
  exact hz ⟨⟨b, star b * ↑v⁻¹, hmul_right, hinv_eq ▸ hmul_left⟩, rfl⟩

end BarnesHulanicki

end Papers.arxiv_2211_06572
