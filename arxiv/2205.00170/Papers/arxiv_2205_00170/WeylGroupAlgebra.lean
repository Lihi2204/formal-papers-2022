module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florio M. Ciaglia, Fabio Di Cosmo, Alberto
   Ibort, Giuseppe Marmo, "Quantum Tomography and Schwinger's Picture of Quantum Mechanics",
   arXiv:2205.00170 (v1), https://arxiv.org/abs/2205.00170, DOI:
   https://doi.org/10.1088/1751-8121/ac7591. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Weyl Commutation Relations, Schrödinger Representations, and Convolution Algebras

Formalization of Sections 3.1 and 3.2 of Ciaglia, Di Cosmo, Ibort, and Marmo,
*Quantum Tomography and Schwinger's Picture of Quantum Mechanics* (`arXiv:2205.00170v1`),
under standard Lean axioms on top of Mathlib and `TauCeti`:

1. **Weyl commutation relations** (Section 3.1): `IsWeylSystem` for an alternating biadditive
   pairing $\omega : M \to^+ M \to^+ \mathbb{R}$, skew-symmetry, and equivalence with the
   group-commutator form $W(v_1)W(v_2)W(v_1)^{-1}W(v_2)^{-1} = e^{i\omega(v_1, v_2)} I$.
2. **Schrödinger representation** (Section 3.1): shift unitaries `shiftUnitary`, unimodular
   multiplication unitaries `unimodularMultUnitary`, phase unitaries `phaseUnitary`, canonical
   symplectic pairing on $L \times \mathrm{MeasurableAddFunctional}(L)$, verification of
   `IsWeylSystem` on $L^2(L, \mu)$ for right-invariant measures, and non-commuting instantiations
   on $(\mathbb{R}, \mathrm{volume})$ and $(\mathrm{ZMod}\,3, \mathrm{count})$.
3. **Finite-set convolution algebras** (Section 3.2): convolution multiplication `convMul`,
   associativity, unital algebra structure `GroupConvAlgebra S`, explicit algebra isomorphism
   `GroupConvAlgebra S ≃ₐ[ℂ] MonoidAlgebra ℂ S`, and operator algebra representations
   `repAlgebraHom` / `repAlgHom`.
4. **Symplectic Fourier synthesis, Weyl quantization, and Wigner transform** (Section 3.1b):
   `symplecticFourierSynthesis`, symmetric Weyl displacement operator `weylDispOp`
   ($e^{i(x\hat{P} - f\hat{Q})} = e^{\frac{i}{2} x f} U(x) V(-f)$), Weyl quantization pairing
   `weylQuantizationPairing`, `wignerTransform`, and `exists_pureState_wignerTransform_neg`.

## Main declarations

- `Papers.arxiv_2205_00170.IsWeylSystem`,
  `Papers.arxiv_2205_00170.isWeylSystem_iff_commutator`
- `Papers.arxiv_2205_00170.shiftUnitary`,
  `Papers.arxiv_2205_00170.unimodularMultUnitary`,
  `Papers.arxiv_2205_00170.phaseUnitary`,
  `Papers.arxiv_2205_00170.symplecticPairing`,
  `Papers.arxiv_2205_00170.schrodingerWeyl`,
  `Papers.arxiv_2205_00170.isWeylSystem_schrodingerWeyl`,
  `Papers.arxiv_2205_00170.exists_schrodingerWeyl_real_noncommute`,
  `Papers.arxiv_2205_00170.circleSchrodingerWeyl`,
  `Papers.arxiv_2205_00170.exists_discrete_schrodingerWeyl_zmod3`
- `Papers.arxiv_2205_00170.convMul`, `Papers.arxiv_2205_00170.convMul_assoc`,
  `Papers.arxiv_2205_00170.GroupConvAlgebra`, `Papers.arxiv_2205_00170.groupConvAlgEquiv`,
  `Papers.arxiv_2205_00170.repAlgebraHom`, `Papers.arxiv_2205_00170.repAlgebraHom_convMul`,
  `Papers.arxiv_2205_00170.repAlgHom`
- `Papers.arxiv_2205_00170.symplecticFourierSynthesis`,
  `Papers.arxiv_2205_00170.weylDispOp`,
  `Papers.arxiv_2205_00170.weylQuantizationPairing`,
  `Papers.arxiv_2205_00170.wignerTransform`,
  `Papers.arxiv_2205_00170.exists_pureState_wignerTransform_neg`

## Source correspondence

- `Tomography_koopman_revision_submitted.tex`:
  Section 3 (*Weyl-Wigner correspondence*, Eq. (4), lines 149–196).

-/

public section

namespace Papers.arxiv_2205_00170

open scoped InnerProductSpace ComplexConjugate ComplexOrder ENNReal

/-! ### Section 3.1: Weyl Commutation Relations & Schrödinger Representation -/

section WeylSystems

/-- A Weyl system on an additive commutative group `M` equipped with an alternating biadditive
real pairing `ω : M →+ M →+ ℝ` and a complex Hilbert space `H` is a unitary family
`W : M → (H ≃ₗᵢ[ℂ] H)` satisfying `W v₁ * W v₂ = exp (i ω(v₁, v₂)) • (W v₂ * W v₁)`. -/
def IsWeylSystem {M H : Type*} [AddCommGroup M] (ω : M →+ M →+ ℝ)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (W : M → (H ≃ₗᵢ[ℂ] H)) : Prop :=
  (∀ v : M, ω v v = 0) ∧
    ∀ v₁ v₂ : M,
      ((W v₁ * W v₂ : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H) =
        Complex.exp (Complex.I * (ω v₁ v₂ : ℂ)) •
          ((W v₂ * W v₁ : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H)

/-- Definitional unfolding of `IsWeylSystem`. -/
lemma isWeylSystem_def {M H : Type*} [AddCommGroup M] (ω : M →+ M →+ ℝ)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (W : M → (H ≃ₗᵢ[ℂ] H)) :
    IsWeylSystem ω W ↔
      (∀ v : M, ω v v = 0) ∧
        ∀ v₁ v₂ : M,
          ((W v₁ * W v₂ : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H) =
            Complex.exp (Complex.I * (ω v₁ v₂ : ℂ)) •
              ((W v₂ * W v₁ : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H) := Iff.rfl

/-- Unfolding characterization of `IsWeylSystem`. -/
@[grind =]
lemma isWeylSystem_iff {M H : Type*} [AddCommGroup M] (ω : M →+ M →+ ℝ)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (W : M → (H ≃ₗᵢ[ℂ] H)) :
    IsWeylSystem ω W ↔
      (∀ v : M, ω v v = 0) ∧
        ∀ v₁ v₂ : M,
          ((W v₁ * W v₂ : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H) =
            Complex.exp (Complex.I * (ω v₁ v₂ : ℂ)) •
              ((W v₂ * W v₁ : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H) := Iff.rfl

/-- Skew-symmetry `ω v₁ v₂ = -ω v₂ v₁` of the pairing in a Weyl system. -/
lemma IsWeylSystem.skew {M H : Type*} [AddCommGroup M] {ω : M →+ M →+ ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {W : M → (H ≃ₗᵢ[ℂ] H)}
    (hW : IsWeylSystem ω W) (v₁ v₂ : M) : ω v₁ v₂ = -ω v₂ v₁ := by
  have h0 : ω (v₁ + v₂) (v₁ + v₂) = 0 := hW.1 (v₁ + v₂)
  simp only [map_add, AddMonoidHom.add_apply, hW.1 v₁, hW.1 v₂, zero_add, add_zero] at h0; linarith

/-- Pointwise Weyl commutation relation `W v₁ (W v₂ ψ) = exp (i ω(v₁, v₂)) • W v₂ (W v₁ ψ)`. -/
theorem IsWeylSystem.weyl_apply {M H : Type*} [AddCommGroup M] {ω : M →+ M →+ ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {W : M → (H ≃ₗᵢ[ℂ] H)}
    (hW : IsWeylSystem ω W) (v₁ v₂ : M) (ψ : H) :
    W v₁ (W v₂ ψ) = Complex.exp (Complex.I * (ω v₁ v₂ : ℂ)) • W v₂ (W v₁ ψ) := by
  have h := DFunLike.congr_fun (hW.2 v₁ v₂) ψ
  simpa only [LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.coe_mul, Function.comp_apply,
    smul_apply] using h

/-- Group-commutator form `W v₁ * W v₂ * (W v₁)⁻¹ * (W v₂)⁻¹ = exp (i ω(v₁, v₂)) • 1`. -/
theorem IsWeylSystem.commutator_eq_exp_smul_one {M H : Type*} [AddCommGroup M]
    {ω : M →+ M →+ ℝ} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {W : M → (H ≃ₗᵢ[ℂ] H)} (hW : IsWeylSystem ω W) (v₁ v₂ : M) :
    ((W v₁ * W v₂ * (W v₁)⁻¹ * (W v₂)⁻¹ : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H) =
      Complex.exp (Complex.I * (ω v₁ v₂ : ℂ)) • (1 : H →L[ℂ] H) := by
  ext ψ
  simp only [LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.coe_mul,
    LinearIsometryEquiv.coe_inv, Function.comp_apply, smul_apply, one_apply_eq_self]
  rw [hW.weyl_apply v₁ v₂ ((W v₁).symm ((W v₂).symm ψ)),
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Equivalence between the multiplicative Weyl relation and the group-commutator Weyl
relation. -/
theorem isWeylSystem_iff_commutator {M H : Type*} [AddCommGroup M] (ω : M →+ M →+ ℝ)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (W : M → (H ≃ₗᵢ[ℂ] H)) :
    IsWeylSystem ω W ↔
      (∀ v : M, ω v v = 0) ∧
        ∀ v₁ v₂ : M,
          ((W v₁ * W v₂ * (W v₁)⁻¹ * (W v₂)⁻¹ : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H) =
            Complex.exp (Complex.I * (ω v₁ v₂ : ℂ)) • (1 : H →L[ℂ] H) := by
  refine ⟨fun hW ↦ ⟨hW.1, hW.commutator_eq_exp_smul_one⟩, fun ⟨halt, hcomm⟩ ↦ ⟨halt, ?_⟩⟩
  intro v₁ v₂; ext ψ
  have h := DFunLike.congr_fun (hcomm v₁ v₂) (W v₂ (W v₁ ψ))
  simpa only [LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.coe_mul,
    LinearIsometryEquiv.coe_inv, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply,
    smul_apply, one_apply_eq_self] using h

end WeylSystems

section SchrodingerRepresentation

open MeasureTheory

/-- Shift unitary `(shiftUnitary μ x ψ)(y) = ψ(y + x)` on `Lp ℂ 2 μ`. -/
noncomputable def shiftUnitary {L : Type*} [MeasurableSpace L] [AddCommGroup L]
    [MeasurableAdd₂ L] (μ : Measure L) [μ.IsAddRightInvariant] (x : L) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_add_right μ x) (measurePreserving_add_right μ (-x))
    (Filter.Eventually.of_forall fun y ↦ neg_add_cancel_right y x)

/-- Almost-everywhere evaluation `(shiftUnitary μ x ψ)(y) = ψ(y + x)`. -/
theorem coeFn_shiftUnitary {L : Type*} [MeasurableSpace L] [AddCommGroup L]
    [MeasurableAdd₂ L] (μ : Measure L) [μ.IsAddRightInvariant] (x : L) (ψ : Lp ℂ 2 μ) :
    ⇑(shiftUnitary μ x ψ) =ᵐ[μ] fun y ↦ ψ (y + x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_add_right μ x) (measurePreserving_add_right μ (-x))
    (Filter.Eventually.of_forall fun y ↦ neg_add_cancel_right y x) ψ

/-- Shift unitaries form a unitary representation of `L`. -/
theorem shiftUnitary_add {L : Type*} [MeasurableSpace L] [AddCommGroup L]
    [MeasurableAdd₂ L] (μ : Measure L) [μ.IsAddRightInvariant] (x₁ x₂ : L) :
    shiftUnitary μ (x₁ + x₂) = shiftUnitary μ x₁ * shiftUnitary μ x₂ := by
  ext1 ψ; apply Lp.ext
  have h2 : ⇑((shiftUnitary μ x₁ * shiftUnitary μ x₂) ψ) =ᵐ[μ] fun y ↦ ψ (y + x₁ + x₂) := by
    rw [LinearIsometryEquiv.coe_mul, Function.comp_apply]
    exact (coeFn_shiftUnitary μ x₁ _).trans
      ((measurePreserving_add_right μ x₁).quasiMeasurePreserving.ae_eq_comp
        (coeFn_shiftUnitary μ x₂ ψ))
  filter_upwards [coeFn_shiftUnitary μ (x₁ + x₂) ψ, h2] with y hy1 hy2
  rw [hy1, hy2, add_assoc]

/-- Bounded multiplication operator on `Lp ℂ 2 μ` induced by a measurable unimodular function. -/
@[reducible] noncomputable def unimodularMultCLM {L : Type*} [MeasurableSpace L] (μ : Measure L)
    (u : L → ℂ) (hu_meas : Measurable u) (hu_norm : ∀ y, ‖u y‖ = 1) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  Lp.multiplicationOperator
    ((memLp_top_of_bound hu_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y ↦ (hu_norm y).le)).toLp u)

lemma coeFn_unimodularMultCLM {L : Type*} [MeasurableSpace L] (μ : Measure L)
    (u : L → ℂ) (hu_meas : Measurable u) (hu_norm : ∀ y, ‖u y‖ = 1) (ψ : Lp ℂ 2 μ) :
    ⇑(unimodularMultCLM μ u hu_meas hu_norm ψ) =ᵐ[μ] fun y ↦ u y * ψ y := by
  have hmem : MemLp u ∞ μ := memLp_top_of_bound hu_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y ↦ (hu_norm y).le)
  dsimp only [unimodularMultCLM]
  filter_upwards [Lp.multiplicationOperator_ae (hmem.toLp u) ψ, hmem.coeFn_toLp] with y hy1 hy2
  rw [hy1, smul_eq_mul, hy2]

/-- Pointwise multiplication unitary on `Lp ℂ 2 μ` induced by a measurable unimodular function. -/
noncomputable def unimodularMultUnitary {L : Type*} [MeasurableSpace L] (μ : Measure L)
    (u : L → ℂ) (hu_meas : Measurable u) (hu_norm : ∀ y, ‖u y‖ = 1) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  have hu_conj_meas : Measurable (fun y ↦ star (u y)) := continuous_star.measurable.comp hu_meas
  have hu_conj_norm : ∀ y, ‖star (u y)‖ = 1 := fun y ↦ by simpa using hu_norm y
  { toLinearEquiv :=
      { toFun := unimodularMultCLM μ u hu_meas hu_norm
        map_add' := map_add _
        map_smul' := map_smul _
        invFun := unimodularMultCLM μ (fun y ↦ star (u y)) hu_conj_meas hu_conj_norm
        left_inv := fun ψ ↦ by
          apply Lp.ext
          filter_upwards [coeFn_unimodularMultCLM μ _ hu_conj_meas hu_conj_norm _,
            coeFn_unimodularMultCLM μ u hu_meas hu_norm ψ] with y hy1 hy2
          rw [hy1, hy2, ← mul_assoc, Complex.star_def, RCLike.conj_mul, hu_norm y]; simp
        right_inv := fun ψ ↦ by
          apply Lp.ext
          filter_upwards [coeFn_unimodularMultCLM μ u hu_meas hu_norm _,
            coeFn_unimodularMultCLM μ _ hu_conj_meas hu_conj_norm ψ] with y hy1 hy2
          rw [hy1, hy2, ← mul_assoc, Complex.star_def, RCLike.mul_conj, hu_norm y]; simp }
    norm_map' := fun ψ ↦ by
      have hmem : MemLp u ∞ μ := memLp_top_of_bound hu_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y ↦ (hu_norm y).le)
      change ‖Lp.multiplicationOperator (hmem.toLp u) ψ‖ = ‖ψ‖
      refine Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one ?_ ψ
      filter_upwards [hmem.coeFn_toLp] with y hy; rw [hy, hu_norm y] }

/-- Almost-everywhere evaluation `(unimodularMultUnitary μ u hu_meas hu_norm ψ)(y) = u y * ψ y`. -/
theorem coeFn_unimodularMultUnitary {L : Type*} [MeasurableSpace L] (μ : Measure L)
    (u : L → ℂ) (hu_meas : Measurable u) (hu_norm : ∀ y, ‖u y‖ = 1) (ψ : Lp ℂ 2 μ) :
    ⇑(unimodularMultUnitary μ u hu_meas hu_norm ψ) =ᵐ[μ] fun y ↦ u y * ψ y :=
  coeFn_unimodularMultCLM μ u hu_meas hu_norm ψ

private lemma shiftUnitary_comp_unimodularMultUnitary {L : Type*} [MeasurableSpace L]
    [AddCommGroup L] [MeasurableAdd₂ L] (μ : Measure L) [μ.IsAddRightInvariant]
    (x : L) (u : L → ℂ) (hu_meas : Measurable u) (hu_norm : ∀ y, ‖u y‖ = 1)
    (c : ℂ) (hshift : ∀ y : L, u (y + x) = c * u y) (ψ : Lp ℂ 2 μ) :
    shiftUnitary μ x (unimodularMultUnitary μ u hu_meas hu_norm ψ) =
      c • unimodularMultUnitary μ u hu_meas hu_norm (shiftUnitary μ x ψ) := by
  apply Lp.ext
  have h1 : ⇑(shiftUnitary μ x (unimodularMultUnitary μ u hu_meas hu_norm ψ)) =ᵐ[μ]
      fun y ↦ u (y + x) * ψ (y + x) :=
    (coeFn_shiftUnitary μ x _).trans
      ((measurePreserving_add_right μ x).quasiMeasurePreserving.ae_eq_comp
        (coeFn_unimodularMultUnitary μ u hu_meas hu_norm ψ))
  have h2 : ⇑(c • unimodularMultUnitary μ u hu_meas hu_norm (shiftUnitary μ x ψ)) =ᵐ[μ]
      fun y ↦ c * (u y * ψ (y + x)) := by
    filter_upwards
      [Lp.coeFn_smul c (unimodularMultUnitary μ u hu_meas hu_norm (shiftUnitary μ x ψ)),
      coeFn_unimodularMultUnitary μ u hu_meas hu_norm (shiftUnitary μ x ψ),
      coeFn_shiftUnitary μ x ψ] with y hy1 hy2 hy3
    rw [hy1, Pi.smul_apply, smul_eq_mul, hy2, hy3]
  filter_upwards [h1, h2] with y hy1 hy2; rw [hy1, hy2, hshift y, mul_assoc]

private lemma unimodularMultUnitary_comm {L : Type*} [MeasurableSpace L] (μ : Measure L)
    (u₁ u₂ : L → ℂ) (h1m : Measurable u₁) (h1n : ∀ y, ‖u₁ y‖ = 1)
    (h2m : Measurable u₂) (h2n : ∀ y, ‖u₂ y‖ = 1) (ψ : Lp ℂ 2 μ) :
    unimodularMultUnitary μ u₁ h1m h1n (unimodularMultUnitary μ u₂ h2m h2n ψ) =
      unimodularMultUnitary μ u₂ h2m h2n (unimodularMultUnitary μ u₁ h1m h1n ψ) := by
  apply Lp.ext
  filter_upwards [coeFn_unimodularMultUnitary μ u₁ h1m h1n _,
    coeFn_unimodularMultUnitary μ u₂ h2m h2n ψ,
    coeFn_unimodularMultUnitary μ u₂ h2m h2n _,
    coeFn_unimodularMultUnitary μ u₁ h1m h1n ψ] with y ha hb hc hd
  rw [ha, hb, hc, hd]; ring

private lemma weyl_comm_from_shift_equivariant {L : Type*} [MeasurableSpace L]
    [AddCommGroup L] [MeasurableAdd₂ L] (μ : Measure L) [μ.IsAddRightInvariant]
    (x₁ x₂ : L) (u₁ u₂ : L → ℂ) (h1m : Measurable u₁) (h1n : ∀ y, ‖u₁ y‖ = 1)
    (h2m : Measurable u₂) (h2n : ∀ y, ‖u₂ y‖ = 1) (c₁ c₂ : ℂ) (hc₁ : c₁ ≠ 0)
    (hs₁ : ∀ y, u₁ (y + x₂) = c₁ * u₁ y) (hs₂ : ∀ y, u₂ (y + x₁) = c₂ * u₂ y) :
    let W₁ := shiftUnitary μ x₁ * unimodularMultUnitary μ u₁ h1m h1n
    let W₂ := shiftUnitary μ x₂ * unimodularMultUnitary μ u₂ h2m h2n
    ((W₁ * W₂ : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) =
      (c₂ * c₁⁻¹) • ((W₂ * W₁ : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  intro W₁ W₂; ext1 ψ
  simp only [W₁, W₂, LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.coe_mul,
    Function.comp_apply, smul_apply]
  set V₁ := unimodularMultUnitary μ u₁ h1m h1n
  set V₂ := unimodularMultUnitary μ u₂ h2m h2n
  have hV₁_shift : ∀ φ : Lp ℂ 2 μ, V₁ (shiftUnitary μ x₂ φ) = c₁⁻¹ • shiftUnitary μ x₂ (V₁ φ) :=
    fun φ ↦ by
      rw [shiftUnitary_comp_unimodularMultUnitary μ x₂ u₁ h1m h1n c₁ hs₁ φ,
        smul_smul, inv_mul_cancel₀ hc₁, one_smul]
  have hshift_comm : shiftUnitary μ x₁ (shiftUnitary μ x₂ (V₂ (V₁ ψ))) =
      shiftUnitary μ x₂ (shiftUnitary μ x₁ (V₂ (V₁ ψ))) := by
    have ha := LinearIsometryEquiv.congr_fun (shiftUnitary_add μ x₁ x₂) (V₂ (V₁ ψ))
    have hb := LinearIsometryEquiv.congr_fun (shiftUnitary_add μ x₂ x₁) (V₂ (V₁ ψ))
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply] at ha hb
    rw [← ha, ← hb, add_comm x₁ x₂]
  calc shiftUnitary μ x₁ (V₁ (shiftUnitary μ x₂ (V₂ ψ)))
      = shiftUnitary μ x₁ (c₁⁻¹ • shiftUnitary μ x₂ (V₁ (V₂ ψ))) := by rw [hV₁_shift]
    _ = c₁⁻¹ • shiftUnitary μ x₁ (shiftUnitary μ x₂ (V₂ (V₁ ψ))) := by
      rw [map_smul, unimodularMultUnitary_comm]
    _ = c₁⁻¹ • shiftUnitary μ x₂ (shiftUnitary μ x₁ (V₂ (V₁ ψ))) := by rw [hshift_comm]
    _ = c₁⁻¹ • shiftUnitary μ x₂ (c₂ • V₂ (shiftUnitary μ x₁ (V₁ ψ))) := by
      rw [shiftUnitary_comp_unimodularMultUnitary μ x₁ u₂ h2m h2n c₂ hs₂ (V₁ ψ)]
    _ = (c₂ * c₁⁻¹) • shiftUnitary μ x₂ (V₂ (shiftUnitary μ x₁ (V₁ ψ))) := by
      rw [map_smul, smul_smul, mul_comm c₁⁻¹ c₂]

/-- Additive subgroup of measurable real-valued additive homomorphisms `L →+ ℝ`. -/
def measurableAddFunctionalSubgroup (L : Type*) [MeasurableSpace L] [AddCommGroup L] :
    AddSubgroup (L →+ ℝ) where
  carrier := {f : L →+ ℝ | Measurable f}
  zero_mem' := measurable_zero
  add_mem' hf hg := hf.add hg
  neg_mem' hf := hf.neg

/-- Type of measurable additive real functionals `f : L →+ ℝ`. -/
abbrev MeasurableAddFunctional (L : Type*) [MeasurableSpace L] [AddCommGroup L] : Type _ :=
  measurableAddFunctionalSubgroup L

/-- Phase multiplication unitary `(phaseUnitary μ f ψ)(y) = exp (i f(y)) * ψ(y)` on `Lp ℂ 2 μ`. -/
noncomputable def phaseUnitary {L : Type*} [MeasurableSpace L] [AddCommGroup L]
    (μ : Measure L) (f : MeasurableAddFunctional L) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  unimodularMultUnitary μ
    (fun y ↦ Complex.exp (Complex.I * (f.1 y : ℂ)))
    (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp f.2)))
    (fun y ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])

/-- Almost-everywhere evaluation `(phaseUnitary μ f ψ)(y) = exp (i f(y)) * ψ(y)`. -/
theorem coeFn_phaseUnitary {L : Type*} [MeasurableSpace L] [AddCommGroup L]
    (μ : Measure L) (f : MeasurableAddFunctional L) (ψ : Lp ℂ 2 μ) :
    ⇑(phaseUnitary μ f ψ) =ᵐ[μ] fun y ↦ Complex.exp (Complex.I * (f.1 y : ℂ)) * ψ y :=
  coeFn_unimodularMultUnitary μ _ _ _ ψ

/-- Canonical symplectic biadditive pairing `ω ((x₁, f₁), (x₂, f₂)) = f₂(x₁) - f₁(x₂)` on
`L × MeasurableAddFunctional L`. -/
def symplecticPairing (L : Type*) [MeasurableSpace L] [AddCommGroup L] :
    (L × MeasurableAddFunctional L) →+ (L × MeasurableAddFunctional L) →+ ℝ where
  toFun v₁ :=
    { toFun := fun v₂ ↦ v₂.2.1 v₁.1 - v₁.2.1 v₂.1
      map_zero' := by simp
      map_add' := fun v₂ v₃ ↦ by simp; ring }
  map_zero' := by ext v₂; simp
  map_add' := fun v₁ v₃ ↦ by ext v₂; simp; ring

/-- Pointwise evaluation of `symplecticPairing`. -/
@[simp, grind =]
lemma symplecticPairing_apply (L : Type*) [MeasurableSpace L] [AddCommGroup L]
    (v₁ v₂ : L × MeasurableAddFunctional L) :
    symplecticPairing L v₁ v₂ = v₂.2.1 v₁.1 - v₁.2.1 v₂.1 := by rfl

/-- Schrödinger Weyl map `W (x, f) := shiftUnitary μ x * phaseUnitary μ f` on `Lp ℂ 2 μ`. -/
noncomputable def schrodingerWeyl {L : Type*} [MeasurableSpace L] [AddCommGroup L]
    [MeasurableAdd₂ L] (μ : Measure L) [μ.IsAddRightInvariant]
    (v : L × MeasurableAddFunctional L) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  shiftUnitary μ v.1 * phaseUnitary μ v.2

/-- Definitional unfolding of `schrodingerWeyl`. -/
lemma schrodingerWeyl_def {L : Type*} [MeasurableSpace L] [AddCommGroup L]
    [MeasurableAdd₂ L] (μ : Measure L) [μ.IsAddRightInvariant] :
    schrodingerWeyl μ = fun v ↦ shiftUnitary μ v.1 * phaseUnitary μ v.2 := by rfl

/-- The Schrödinger representation `schrodingerWeyl μ` satisfies `IsWeylSystem`. -/
theorem isWeylSystem_schrodingerWeyl {L : Type*} [MeasurableSpace L] [AddCommGroup L]
    [MeasurableAdd₂ L] (μ : Measure L) [μ.IsAddRightInvariant] :
    IsWeylSystem (symplecticPairing L) (schrodingerWeyl μ) := by
  refine ⟨fun v ↦ sub_self _, fun v₁ v₂ ↦ ?_⟩
  have h := weyl_comm_from_shift_equivariant μ v₁.1 v₂.1
    (fun y ↦ Complex.exp (Complex.I * (v₁.2.1 y : ℂ)))
    (fun y ↦ Complex.exp (Complex.I * (v₂.2.1 y : ℂ)))
    (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp v₁.2.2)))
    (fun y ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
    (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp v₂.2.2)))
    (fun y ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
    (Complex.exp (Complex.I * (v₁.2.1 v₂.1 : ℂ)))
    (Complex.exp (Complex.I * (v₂.2.1 v₁.1 : ℂ)))
    (Complex.exp_ne_zero _)
    (fun y ↦ by simp only [map_add, Complex.ofReal_add, mul_add, Complex.exp_add]; ring)
    (fun y ↦ by simp only [map_add, Complex.ofReal_add, mul_add, Complex.exp_add]; ring)
  have hexp : Complex.exp (Complex.I * (v₂.2.1 v₁.1 : ℂ)) *
      (Complex.exp (Complex.I * (v₁.2.1 v₂.1 : ℂ)))⁻¹ =
      Complex.exp (Complex.I * ((symplecticPairing L v₁ v₂ : ℝ) : ℂ)) := by
    rw [← Complex.exp_neg, ← Complex.exp_add, symplecticPairing_apply, Complex.ofReal_sub]; ring_nf
  simpa only [schrodingerWeyl_def, phaseUnitary, hexp] using h

/-- Non-vacuous continuous instantiation: the Schrödinger Weyl system on `L = ℝ` with Lebesgue
measure `volume`. -/
theorem isWeylSystem_schrodingerWeyl_real :
    IsWeylSystem (symplecticPairing ℝ) (schrodingerWeyl (volume : Measure ℝ)) :=
  isWeylSystem_schrodingerWeyl volume

/-- Non-commutativity witness for the Schrödinger Weyl system on `L²(ℝ, volume)`. -/
theorem exists_schrodingerWeyl_real_noncommute :
    ∃ v₁ v₂ : ℝ × MeasurableAddFunctional ℝ,
      symplecticPairing ℝ v₁ v₂ ≠ 0 ∧
        ((schrodingerWeyl (volume : Measure ℝ) v₁ *
          schrodingerWeyl (volume : Measure ℝ) v₂ :
          Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
          Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ≠
        ((schrodingerWeyl (volume : Measure ℝ) v₂ *
          schrodingerWeyl (volume : Measure ℝ) v₁ :
          Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
          Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) := by
  let idFunc : MeasurableAddFunctional ℝ := ⟨AddMonoidHom.id ℝ, measurable_id⟩
  let v₁ : ℝ × MeasurableAddFunctional ℝ := (1, 0)
  let v₂ : ℝ × MeasurableAddFunctional ℝ := (0, idFunc)
  refine ⟨v₁, v₂, by simp [v₁, v₂, idFunc], fun heq ↦ ?_⟩
  let ψ : Lp ℂ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (measurableSet_Ico : MeasurableSet (Set.Ico (0 : ℝ) 1)) (by simp) (1 : ℂ)
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]; simp
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hψ_norm; exact zero_ne_one hψ_norm
  have hcomm := DFunLike.congr_fun heq ψ
  have hweyl := isWeylSystem_schrodingerWeyl_real.weyl_apply v₁ v₂ ψ
  simp only [LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.coe_mul, Function.comp_apply]
    at hcomm
  rw [hcomm] at hweyl
  set Y := schrodingerWeyl (volume : Measure ℝ) v₂ (schrodingerWeyl (volume : Measure ℝ) v₁ ψ)
  have hsmul : (Complex.exp (Complex.I * ((symplecticPairing ℝ v₁ v₂ : ℝ) : ℂ)) - 1) • Y = 0 := by
    rw [sub_smul, one_smul, ← hweyl, sub_self]
  rcases smul_eq_zero.mp hsmul with hexp | hvec
  · have h1 : Complex.exp ((1 : ℝ) * Complex.I) = 1 := by
      simpa [v₁, v₂, idFunc, mul_comm] using sub_eq_zero.mp hexp
    have hre := congrArg Complex.re h1
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    have hlt : Real.cos 1 < 1 := by
      simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨zero_le_one, by linarith [Real.two_le_pi]⟩ zero_lt_one
    linarith
  · have h01 : (schrodingerWeyl (volume : Measure ℝ) v₁) 0 = 0 := map_zero _
    have h02 : (schrodingerWeyl (volume : Measure ℝ) v₂) 0 = 0 := map_zero _
    exact hψ_ne <| (schrodingerWeyl (volume : Measure ℝ) v₁).injective <|
      (schrodingerWeyl (volume : Measure ℝ) v₂).injective (by rw [h01, h02]; exact hvec)

/-- Character multiplication unitary `(circlePhaseUnitary μ χ hχ ψ)(y) = (χ y : ℂ) * ψ(y)`. -/
noncomputable def circlePhaseUnitary {L : Type*} [MeasurableSpace L] [AddCommGroup L]
    (μ : Measure L) (χ : AddChar L Circle) (hχ : Measurable fun y ↦ (χ y : ℂ)) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  unimodularMultUnitary μ (fun y ↦ (χ y : ℂ)) hχ (fun y ↦ Circle.norm_coe (χ y))

/-- Discrete Schrödinger Weyl operator `shiftUnitary μ x * circlePhaseUnitary μ χ hχ`. -/
noncomputable def circleSchrodingerWeyl {L : Type*} [MeasurableSpace L] [AddCommGroup L]
    [MeasurableAdd₂ L] (μ : Measure L) [μ.IsAddRightInvariant]
    (x : L) (χ : AddChar L Circle) (hχ : Measurable fun y ↦ (χ y : ℂ)) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  shiftUnitary μ x * circlePhaseUnitary μ χ hχ

/-- Circle-valued Weyl commutation relation for `circleSchrodingerWeyl`. -/
theorem circleSchrodingerWeyl_comm {L : Type*} [MeasurableSpace L] [AddCommGroup L]
    [MeasurableAdd₂ L] (μ : Measure L) [μ.IsAddRightInvariant]
    (x₁ x₂ : L) (χ₁ χ₂ : AddChar L Circle)
    (h₁ : Measurable fun y ↦ (χ₁ y : ℂ)) (h₂ : Measurable fun y ↦ (χ₂ y : ℂ)) :
    ((circleSchrodingerWeyl μ x₁ χ₁ h₁ * circleSchrodingerWeyl μ x₂ χ₂ h₂ :
      Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) =
      (((χ₂ x₁ * (χ₁ x₂)⁻¹ : Circle) : ℂ)) •
        ((circleSchrodingerWeyl μ x₂ χ₂ h₂ * circleSchrodingerWeyl μ x₁ χ₁ h₁ :
          Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  have h := weyl_comm_from_shift_equivariant μ x₁ x₂
    (fun y ↦ (χ₁ y : ℂ)) (fun y ↦ (χ₂ y : ℂ))
    h₁ (fun y ↦ Circle.norm_coe (χ₁ y)) h₂ (fun y ↦ Circle.norm_coe (χ₂ y))
    (χ₁ x₂ : ℂ) (χ₂ x₁ : ℂ) (Circle.coe_ne_zero _)
    (fun y ↦ by rw [AddChar.map_add_eq_mul, Circle.coe_mul, mul_comm])
    (fun y ↦ by rw [AddChar.map_add_eq_mul, Circle.coe_mul, mul_comm])
  simpa only [circleSchrodingerWeyl, circlePhaseUnitary, Circle.coe_mul, Circle.coe_inv] using h

/-- Non-vacuous discrete instantiation on `L = ZMod 3` with counting measure `Measure.count`. -/
theorem exists_discrete_schrodingerWeyl_zmod3 :
    let μ : Measure (ZMod 3) := Measure.count
    let _ : μ.IsAddRightInvariant := ⟨fun x ↦ Measure.ext fun s hs ↦ by
      have hpre : (fun y : ZMod 3 ↦ y + x) ⁻¹' s = (fun y : ZMod 3 ↦ y - x) '' s := by
        ext y
        exact ⟨fun hy ↦ ⟨y + x, hy, add_sub_cancel_right y x⟩,
          fun ⟨z, hz, hzy⟩ ↦ by
            dsimp only at hzy ⊢; rw [Set.mem_preimage, ← hzy, sub_add_cancel]; exact hz⟩
      rw [Measure.map_apply (measurable_add_const x) hs, hpre,
        Measure.count_injective_image (sub_left_injective (b := x)) s]⟩
    let ω : Circle := Circle.exp (2 * Real.pi / 3)
    let hω : ω ^ 3 = 1 := by
      ext
      have harg : (3 : ℕ) * (↑(2 * Real.pi / 3 : ℝ) * Complex.I) = 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [Circle.coe_pow, Circle.coe_exp, ← Complex.exp_nat_mul, harg, Complex.exp_two_pi_mul_I,
        Circle.coe_one]
    let χ : AddChar (ZMod 3) Circle := AddChar.zmodChar 3 hω
    ((circleSchrodingerWeyl μ 1 0 (measurable_of_countable _) *
      circleSchrodingerWeyl μ 0 χ (measurable_of_countable _) :
      Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) =
      (χ 1 : ℂ) •
        ((circleSchrodingerWeyl μ 0 χ (measurable_of_countable _) *
          circleSchrodingerWeyl μ 1 0 (measurable_of_countable _) :
          Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ∧
      ((circleSchrodingerWeyl μ 1 0 (measurable_of_countable _) *
        circleSchrodingerWeyl μ 0 χ (measurable_of_countable _) :
        Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ≠
        ((circleSchrodingerWeyl μ 0 χ (measurable_of_countable _) *
          circleSchrodingerWeyl μ 1 0 (measurable_of_countable _) :
          Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  intro μ _ ω hω χ
  have hcomm := circleSchrodingerWeyl_comm μ 1 0 0 χ
    (measurable_of_countable _) (measurable_of_countable _)
  simp only [AddChar.zero_apply, inv_one, mul_one] at hcomm
  refine ⟨hcomm, fun heq ↦ ?_⟩
  have hprim : IsPrimitiveRoot (χ 1 : ℂ) 3 := by
    have hval : (χ 1 : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 3) := by
      change ((ω ^ (1 : ZMod 3).val : Circle) : ℂ) = _
      simp only [ZMod.val_one, pow_one, ω, Circle.coe_exp]; congr 1; push_cast; ring
    rw [hval]; exact Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hne1 : (χ 1 : ℂ) ≠ 1 := hprim.ne_one (by norm_num)
  let ψ : Lp ℂ 2 μ :=
    indicatorConstLp 2 (measurableSet_singleton (0 : ZMod 3)) (by simp [μ]) (1 : ℂ)
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    have hn : ‖ψ‖ = 1 := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, count_real_singleton]; simp
    rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have h1 := DFunLike.congr_fun hcomm ψ
  have h2 := DFunLike.congr_fun heq ψ
  rw [h2] at h1
  set Y := (circleSchrodingerWeyl μ 0 χ (measurable_of_countable _))
    ((circleSchrodingerWeyl μ 1 0 (measurable_of_countable _)) ψ)
  have hsmul : ((χ 1 : ℂ) - 1) • Y = 0 := by
    change ((χ 1 : ℂ) - 1) • ((circleSchrodingerWeyl μ 0 χ (measurable_of_countable _) *
      circleSchrodingerWeyl μ 1 0 (measurable_of_countable _) :
      Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ψ = 0
    rw [sub_smul, one_smul, ← smul_apply, ← h1, sub_self]
  rcases smul_eq_zero.mp hsmul with hc | hv
  · exact hne1 (sub_eq_zero.mp hc)
  · have h01 : (circleSchrodingerWeyl μ 1 0 (measurable_of_countable _)) 0 = 0 := map_zero _
    have h02 : (circleSchrodingerWeyl μ 0 χ (measurable_of_countable _)) 0 = 0 := map_zero _
    exact hψ_ne <| (circleSchrodingerWeyl μ 1 0 (measurable_of_countable _)).injective <|
      (circleSchrodingerWeyl μ 0 χ (measurable_of_countable _)).injective
        (by rw [h01, h02]; exact hv)

end SchrodingerRepresentation

/-! ### Section 3.2: Finite-Set Convolution Algebra $\mathcal{V}(\mathcal{S})$ & Representation -/

section FiniteConvolutionAlgebra

/-- Convolution multiplication on `S → ℂ` over a finite set `S` with composition
`β : S → S → S`. -/
def convMul {S : Type*} [Fintype S] [DecidableEq S]
    (β : S → S → S) (f g : S → ℂ) : S → ℂ :=
  fun s ↦ ∑ p : S × S, if β p.1 p.2 = s then f p.1 * g p.2 else 0

/-- Definitional unfolding of `convMul`. -/
lemma convMul_def {S : Type*} [Fintype S] [DecidableEq S] (β : S → S → S) (f g : S → ℂ) :
    convMul β f g = fun s ↦ ∑ p : S × S, if β p.1 p.2 = s then f p.1 * g p.2 else 0 := by rfl

/-- Pointwise evaluation of `convMul`. -/
@[simp, grind =]
lemma convMul_apply {S : Type*} [Fintype S] [DecidableEq S] (β : S → S → S) (f g : S → ℂ) (s : S) :
    convMul β f g s = ∑ p : S × S, if β p.1 p.2 = s then f p.1 * g p.2 else 0 := by rfl

lemma convMul_add {S : Type*} [Fintype S] [DecidableEq S] (β : S → S → S) (f g h : S → ℂ) :
    convMul β f (g + h) = convMul β f g + convMul β f h := by
  ext s; simp only [convMul_apply, Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> simp

lemma add_convMul {S : Type*} [Fintype S] [DecidableEq S] (β : S → S → S) (f g h : S → ℂ) :
    convMul β (f + g) h = convMul β f h + convMul β g h := by
  ext s; simp only [convMul_apply, Pi.add_apply, add_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> simp

lemma smul_convMul {S : Type*} [Fintype S] [DecidableEq S] (β : S → S → S) (c : ℂ) (f g : S → ℂ) :
    convMul β (c • f) g = c • convMul β f g := by
  ext s; simp only [convMul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> ring

lemma convMul_smul {S : Type*} [Fintype S] [DecidableEq S] (β : S → S → S) (c : ℂ) (f g : S → ℂ) :
    convMul β f (c • g) = c • convMul β f g := by
  ext s; simp only [convMul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> ring

private lemma ite_sum_zero {α β : Type*} [AddCommMonoid β] (P : Prop) [Decidable P]
    (s : Finset α) (f : α → β) :
    (if P then ∑ a ∈ s, f a else 0) = ∑ a ∈ s, if P then f a else 0 := by split_ifs <;> simp

/-- Associativity of `convMul β` whenever `β : S → S → S` is associative. -/
theorem convMul_assoc {S : Type*} [Fintype S] [DecidableEq S]
    {β : S → S → S} (hβ : ∀ a b c : S, β (β a b) c = β a (β b c)) (f g h : S → ℂ) :
    convMul β (convMul β f g) h = convMul β f (convMul β g h) := by
  ext s
  simp only [convMul_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_mul, Finset.mul_sum,
    ite_sum_zero, Fintype.sum_prod_type]
  have h1 : ∀ a b c : S,
      (∑ x : S, if β x c = s then if β a b = x then f a * g b * h c else 0 else 0) =
      if β (β a b) c = s then f a * g b * h c else 0 := fun a b c ↦ by
    rw [Finset.sum_eq_single (β a b)]
    · by_cases hs : β (β a b) c = s <;> simp [hs]
    · intro x _ hx; simp [hx.symm]
    · intro hm; exact absurd (Finset.mem_univ (β a b)) hm
  have h2 : ∀ a b c : S,
      (∑ y : S, if β a y = s then if β b c = y then f a * (g b * h c) else 0 else 0) =
      if β a (β b c) = s then f a * (g b * h c) else 0 := fun a b c ↦ by
    rw [Finset.sum_eq_single (β b c)]
    · by_cases hs : β a (β b c) = s <;> simp [hs]
    · intro y _ hy; simp [hy.symm]
    · intro hm; exact absurd (Finset.mem_univ (β b c)) hm
  have hL :
      (∑ x : S, ∑ c : S, ∑ a : S, ∑ b : S,
        if β x c = s then if β a b = x then f a * g b * h c else 0 else 0) =
      ∑ a : S, ∑ b : S, ∑ c : S, if β (β a b) c = s then f a * g b * h c else 0 := by
    rw [Finset.sum_comm]
    have hL1 :
        (∑ c : S, ∑ x : S, ∑ a : S, ∑ b : S,
          if β x c = s then if β a b = x then f a * g b * h c else 0 else 0) =
        ∑ c : S, ∑ a : S, ∑ b : S, if β (β a b) c = s then f a * g b * h c else 0 := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ h1 a b c
    rw [hL1, Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  have hR :
      (∑ a : S, ∑ y : S, ∑ b : S, ∑ c : S,
        if β a y = s then if β b c = y then f a * (g b * h c) else 0 else 0) =
      ∑ a : S, ∑ b : S, ∑ c : S, if β a (β b c) = s then f a * (g b * h c) else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ h2 a b c
  rw [hL, hR]; simp_rw [hβ, mul_assoc]

/-- Identity element `convOne e` for convolution with a two-sided identity `e : S`. -/
def convOne {S : Type*} [DecidableEq S] (e : S) : S → ℂ := fun s ↦ if s = e then 1 else 0

lemma convMul_convOne {S : Type*} [Fintype S] [DecidableEq S]
    {β : S → S → S} {e : S} (he : ∀ s : S, β s e = s) (f : S → ℂ) :
    convMul β f (convOne e) = f := by
  ext s; simp only [convMul_apply, convOne, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single e]
    · simp [he s]
    · intro b _ hb; simp [hb]
    · intro hm; exact absurd (Finset.mem_univ e) hm
  · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb : b = e
    · subst hb; simp [he a, ha]
    · simp [hb]
  · intro hm; exact absurd (Finset.mem_univ s) hm

lemma convOne_convMul {S : Type*} [Fintype S] [DecidableEq S]
    {β : S → S → S} {e : S} (he : ∀ s : S, β e s = s) (f : S → ℂ) :
    convMul β (convOne e) f = f := by
  ext s; simp only [convMul_apply, convOne, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single e]
    · simp [he s]
    · intro a _ ha; simp [ha]
    · intro hm; exact absurd (Finset.mem_univ e) hm
  · intro b _ hb; refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : a = e
    · subst ha; simp [he b, hb]
    · simp [ha]
  · intro hm; exact absurd (Finset.mem_univ s) hm

/-- Group-convolution `ℂ`-algebra structure on functions `S → ℂ` over a finite group `S`. -/
structure GroupConvAlgebra (S : Type*) where
  /-- Underlying complex-valued function on `S`. -/
  toFun : S → ℂ

namespace GroupConvAlgebra

lemma ext {S : Type*} {f g : GroupConvAlgebra S} (h : ∀ s, f.toFun s = g.toFun s) : f = g :=
  congrArg GroupConvAlgebra.mk (funext h)

instance instAdd {S : Type*} : Add (GroupConvAlgebra S) := ⟨fun f g ↦ ⟨f.toFun + g.toFun⟩⟩
instance instZero {S : Type*} : Zero (GroupConvAlgebra S) := ⟨⟨0⟩⟩
instance instNeg {S : Type*} : Neg (GroupConvAlgebra S) := ⟨fun f ↦ ⟨-f.toFun⟩⟩
instance instSub {S : Type*} : Sub (GroupConvAlgebra S) := ⟨fun f g ↦ ⟨f.toFun - g.toFun⟩⟩
instance instSMul {R S : Type*} [SMul R ℂ] : SMul R (GroupConvAlgebra S) :=
  ⟨fun r f ↦ ⟨r • f.toFun⟩⟩

@[simp] lemma toFun_add {S : Type*} (f g : GroupConvAlgebra S) :
    (f + g).toFun = f.toFun + g.toFun := rfl
@[simp] lemma toFun_zero {S : Type*} : (0 : GroupConvAlgebra S).toFun = 0 := rfl
@[simp] lemma toFun_neg {S : Type*} (f : GroupConvAlgebra S) : (-f).toFun = -f.toFun := rfl
@[simp] lemma toFun_sub {S : Type*} (f g : GroupConvAlgebra S) :
    (f - g).toFun = f.toFun - g.toFun := rfl
@[simp] lemma toFun_smul {R S : Type*} [SMul R ℂ] (r : R) (f : GroupConvAlgebra S) :
    (r • f).toFun = r • f.toFun := rfl

instance instAddCommGroup {S : Type*} : AddCommGroup (GroupConvAlgebra S) where
  add_assoc f g h := ext fun s ↦ add_assoc (f.toFun s) (g.toFun s) (h.toFun s)
  zero_add f := ext fun s ↦ zero_add (f.toFun s)
  add_zero f := ext fun s ↦ add_zero (f.toFun s)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := ext fun s ↦ neg_add_cancel (f.toFun s)
  add_comm f g := ext fun s ↦ add_comm (f.toFun s) (g.toFun s)

instance instModule {S : Type*} : Module ℂ (GroupConvAlgebra S) where
  one_smul f := ext fun s ↦ one_smul ℂ (f.toFun s)
  mul_smul c d f := ext fun s ↦ mul_assoc c d (f.toFun s)
  smul_zero c := ext fun _ ↦ mul_zero c
  smul_add c f g := ext fun s ↦ mul_add c (f.toFun s) (g.toFun s)
  add_smul c d f := ext fun s ↦ add_mul c d (f.toFun s)
  zero_smul f := ext fun s ↦ zero_mul (f.toFun s)

instance instRing {S : Type*} [Fintype S] [DecidableEq S] [Group S] :
    Ring (GroupConvAlgebra S) where
  mul f g := ⟨convMul (· * ·) f.toFun g.toFun⟩
  one := ⟨convOne 1⟩
  mul_assoc f g h := ext fun s ↦ congrFun (convMul_assoc mul_assoc f.toFun g.toFun h.toFun) s
  one_mul f := ext fun s ↦ congrFun (convOne_convMul one_mul f.toFun) s
  mul_one f := ext fun s ↦ congrFun (convMul_convOne mul_one f.toFun) s
  left_distrib f g h := ext fun s ↦ congrFun (convMul_add (· * ·) f.toFun g.toFun h.toFun) s
  right_distrib f g h := ext fun s ↦ congrFun (add_convMul (· * ·) f.toFun g.toFun h.toFun) s
  zero_mul f := ext fun s ↦ by change convMul (· * ·) 0 f.toFun s = 0; simp
  mul_zero f := ext fun s ↦ by change convMul (· * ·) f.toFun 0 s = 0; simp

@[simp] lemma toFun_mul {S : Type*} [Fintype S] [DecidableEq S] [Group S]
    (f g : GroupConvAlgebra S) : (f * g).toFun = convMul (· * ·) f.toFun g.toFun := rfl
@[simp] lemma toFun_one {S : Type*} [Fintype S] [DecidableEq S] [Group S] :
    (1 : GroupConvAlgebra S).toFun = convOne 1 := rfl

instance instAlgebra {S : Type*} [Fintype S] [DecidableEq S] [Group S] :
    Algebra ℂ (GroupConvAlgebra S) :=
  Algebra.ofModule
    (fun c f g ↦ ext fun s ↦ congrFun (smul_convMul (· * ·) c f.toFun g.toFun) s)
    (fun c f g ↦ ext fun s ↦ congrFun (convMul_smul (· * ·) c f.toFun g.toFun) s)

@[simp]
lemma algebraMap_apply {S : Type*} [Fintype S] [DecidableEq S] [Group S] (c : ℂ) (s : S) :
    (algebraMap ℂ (GroupConvAlgebra S) c).toFun s = if s = 1 then c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [toFun_smul, toFun_one, Pi.smul_apply, convOne, smul_eq_mul]; split_ifs <;> simp

end GroupConvAlgebra

private lemma monoidAlgebra_single_sum {S ι : Type*} (s : S) (u : Finset ι) (g : ι → ℂ) :
    MonoidAlgebra.single s (∑ i ∈ u, g i) = ∑ i ∈ u, MonoidAlgebra.single s (g i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih => simp [ha, ih, MonoidAlgebra.single_add]

/-- Explicit `ℂ`-algebra isomorphism `GroupConvAlgebra S ≃ₐ[ℂ] MonoidAlgebra ℂ S` for any finite
group `S`. -/
noncomputable def groupConvAlgEquiv (S : Type*) [Fintype S] [DecidableEq S] [Group S] :
    GroupConvAlgebra S ≃ₐ[ℂ] MonoidAlgebra ℂ S where
  toFun f := ∑ s : S, MonoidAlgebra.single s (f.toFun s)
  invFun a := ⟨fun s ↦ a.coeff s⟩
  left_inv f := GroupConvAlgebra.ext fun s ↦ by
    dsimp only
    rw [MonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_single s]
    · simp
    · intro x _ hx
      change (MonoidAlgebra.single x (f.toFun x)).coeff s = 0
      rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hx.symm]
    · intro hm; exact absurd (Finset.mem_univ s) hm
  right_inv a := by
    conv_rhs => rw [← MonoidAlgebra.sum_coeff_single a]
    rw [Finsupp.sum]
    exact (Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ by
      simp [Finsupp.notMem_support_iff.mp hs]).symm
  map_mul' f g := by
    simp only [GroupConvAlgebra.toFun_mul, convMul_apply]
    have hL :
        (∑ s : S, MonoidAlgebra.single s
          (∑ p : S × S, if p.1 * p.2 = s then f.toFun p.1 * g.toFun p.2 else 0)) =
        ∑ p : S × S, MonoidAlgebra.single (p.1 * p.2) (f.toFun p.1 * g.toFun p.2) := by
      simp_rw [monoidAlgebra_single_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single (p.1 * p.2)]
      · simp
      · intro s _ hs; simp [hs.symm]
      · intro hm; exact absurd (Finset.mem_univ (p.1 * p.2)) hm
    have hR :
        (∑ a : S, MonoidAlgebra.single a (f.toFun a)) *
          (∑ b : S, MonoidAlgebra.single b (g.toFun b)) =
        ∑ p : S × S, MonoidAlgebra.single (p.1 * p.2) (f.toFun p.1 * g.toFun p.2) := by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
      exact (Fintype.sum_prod_type
        fun p : S × S ↦ MonoidAlgebra.single (p.1 * p.2) (f.toFun p.1 * g.toFun p.2)).symm
    rw [hL, hR]
  map_add' f g := by
    simp only [GroupConvAlgebra.toFun_add, Pi.add_apply, MonoidAlgebra.single_add,
      Finset.sum_add_distrib]
  commutes' c := by
    simp only [GroupConvAlgebra.algebraMap_apply]
    rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one, Finset.sum_eq_single (1 : S)]
    · simp
    · intro s _ hs; simp [hs]
    · intro hm; exact absurd (Finset.mem_univ (1 : S)) hm

/-- Evaluation of `groupConvAlgEquiv` as a finite sum of `MonoidAlgebra.single` elements. -/
@[simp, grind =]
lemma groupConvAlgEquiv_apply {S : Type*} [Fintype S] [DecidableEq S] [Group S]
    (f : GroupConvAlgebra S) :
    groupConvAlgEquiv S f = ∑ s : S, MonoidAlgebra.single s (f.toFun s) := by rfl

/-- Inverse evaluation of `groupConvAlgEquiv` as `MonoidAlgebra.coeff`. -/
@[simp, grind =]
lemma groupConvAlgEquiv_symm_apply {S : Type*} [Fintype S] [DecidableEq S] [Group S]
    (a : MonoidAlgebra ℂ S) (s : S) :
    ((groupConvAlgEquiv S).symm a).toFun s = a.coeff s := by rfl

/-- Operator representation `f ↦ ∑ s : S, f s • U s` associated with `U : S →* (H →ₗ[ℂ] H)`. -/
def repAlgebraHom {S H : Type*} [Fintype S] [Monoid S] [AddCommGroup H] [Module ℂ H]
    (U : S →* (H →ₗ[ℂ] H)) (f : S → ℂ) : H →ₗ[ℂ] H :=
  ∑ s : S, f s • U s

/-- Definitional unfolding of `repAlgebraHom`. -/
lemma repAlgebraHom_def {S H : Type*} [Fintype S] [Monoid S] [AddCommGroup H] [Module ℂ H]
    (U : S →* (H →ₗ[ℂ] H)) (f : S → ℂ) :
    repAlgebraHom U f = ∑ s : S, f s • U s := by rfl

/-- Evaluation of `repAlgebraHom U f` on a vector `v : H`. -/
@[simp, grind =]
lemma repAlgebraHom_apply {S H : Type*} [Fintype S] [Monoid S] [AddCommGroup H] [Module ℂ H]
    (U : S →* (H →ₗ[ℂ] H)) (f : S → ℂ) (v : H) :
    repAlgebraHom U f v = ∑ s : S, f s • U s v := by simp [repAlgebraHom_def]

/-- `repAlgebraHom U` maps `convMul (· * ·) f g` to `repAlgebraHom U f ∘ₗ repAlgebraHom U g`. -/
theorem repAlgebraHom_convMul {S H : Type*} [Fintype S] [DecidableEq S] [Group S]
    [AddCommGroup H] [Module ℂ H] (U : S →* (H →ₗ[ℂ] H)) (f g : S → ℂ) :
    repAlgebraHom U (convMul (· * ·) f g) = repAlgebraHom U f ∘ₗ repAlgebraHom U g := by
  ext v
  have hL :
      repAlgebraHom U (convMul (· * ·) f g) v =
        ∑ p : S × S, (f p.1 * g p.2) • U (p.1 * p.2) v := by
    simp only [repAlgebraHom_apply, convMul_apply, Finset.sum_smul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single (p.1 * p.2)]
    · simp
    · intro s _ hs; simp [hs.symm]
    · intro hm; exact absurd (Finset.mem_univ (p.1 * p.2)) hm
  have hUsum : ∀ a : S, U a (∑ b : S, g b • U b v) = ∑ b : S, g b • U (a * b) v := fun a ↦ by
    rw [map_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [map_smul, map_mul]; rfl
  have hR :
      (repAlgebraHom U f ∘ₗ repAlgebraHom U g) v =
        ∑ p : S × S, (f p.1 * g p.2) • U (p.1 * p.2) v := by
    rw [LinearMap.comp_apply, repAlgebraHom_apply, repAlgebraHom_apply]
    simp_rw [hUsum, Finset.smul_sum, smul_smul]
    exact (Fintype.sum_prod_type
      fun p : S × S ↦ (f p.1 * g p.2) • U (p.1 * p.2) v).symm
  rw [hL, hR]

/-- Bundled `ℂ`-algebra homomorphism `GroupConvAlgebra S →ₐ[ℂ] (H →ₗ[ℂ] H)` induced by
`U : S →* (H →ₗ[ℂ] H)`. -/
def repAlgHom {S H : Type*} [Fintype S] [DecidableEq S] [Group S]
    [AddCommGroup H] [Module ℂ H] (U : S →* (H →ₗ[ℂ] H)) :
    GroupConvAlgebra S →ₐ[ℂ] (H →ₗ[ℂ] H) where
  toFun f := repAlgebraHom U f.toFun
  map_one' := by
    rw [GroupConvAlgebra.toFun_one, repAlgebraHom_def, Finset.sum_eq_single (1 : S)]
    · simp [convOne]
    · intro s _ hs; simp [convOne, hs]
    · intro hm; exact absurd (Finset.mem_univ (1 : S)) hm
  map_mul' f g := repAlgebraHom_convMul U f.toFun g.toFun
  map_zero' := by rw [GroupConvAlgebra.toFun_zero, repAlgebraHom_def]; simp
  map_add' f g := by
    ext v; simp only [GroupConvAlgebra.toFun_add, repAlgebraHom_apply, Pi.add_apply, add_smul,
      Finset.sum_add_distrib, LinearMap.add_apply]
  commutes' c := by
    ext v; simp only [GroupConvAlgebra.algebraMap_apply, repAlgebraHom_apply]
    rw [Finset.sum_eq_single (1 : S)]
    · simp [Algebra.algebraMap_eq_smul_one]
    · intro s _ hs; simp [hs]
    · intro hm; exact absurd (Finset.mem_univ (1 : S)) hm

/-- Non-vacuous non-abelian witness for `GroupConvAlgebra` and `groupConvAlgEquiv` on
`Equiv.Perm (Fin 3)`. -/
theorem exists_noncomm_groupConvAlgebra_perm3 :
    ∃ f g : GroupConvAlgebra (Equiv.Perm (Fin 3)), f * g ≠ g * f := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let f : GroupConvAlgebra (Equiv.Perm (Fin 3)) :=
    (groupConvAlgEquiv (Equiv.Perm (Fin 3))).symm (MonoidAlgebra.single σ 1)
  let g : GroupConvAlgebra (Equiv.Perm (Fin 3)) :=
    (groupConvAlgEquiv (Equiv.Perm (Fin 3))).symm (MonoidAlgebra.single τ 1)
  refine ⟨f, g, fun heq ↦ ?_⟩
  have h1 := congrArg (groupConvAlgEquiv (Equiv.Perm (Fin 3))) heq
  simp only [map_mul, AlgEquiv.apply_symm_apply, MonoidAlgebra.single_mul_single, mul_one, f, g]
    at h1
  have hperm : σ * τ = τ * σ := MonoidAlgebra.single_left_injective one_ne_zero h1
  have hne : σ * τ ≠ τ * σ := by decide
  exact hne hperm

end FiniteConvolutionAlgebra

/-! ### Section 3.1b: Symplectic Fourier Transform, Wigner Transform, and State Negativity -/

section WignerTransform

open MeasureTheory

/-- Symplectic Fourier synthesis on $\mathbb{R} \times \mathbb{R}$
(`Tomography_koopman_revision_submitted.tex`, Section 3, Eq. (6), line 166):
$$A(q, p) = \int_{\mathbb{R} \times \mathbb{R}} \tilde{A}(x, f)\, e^{i(p x - f q)}\,
  \mathrm{d}(x, f).$$ -/
noncomputable def symplecticFourierSynthesis (A_tilde : ℝ × ℝ → ℂ) (q p : ℝ) : ℂ :=
  ∫ xf : ℝ × ℝ, A_tilde xf * Complex.exp (Complex.I * ((p * xf.1 - xf.2 * q : ℝ) : ℂ))

/-- Linear functional `y ↦ f * y` on `ℝ` bundled as a `MeasurableAddFunctional ℝ`. -/
def realAddFunctional (f : ℝ) : MeasurableAddFunctional ℝ :=
  ⟨(f • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAddMonoidHom,
    measurable_const.mul measurable_id⟩

@[simp, grind =]
lemma realAddFunctional_apply (f y : ℝ) : (realAddFunctional f).1 y = f * y := by rfl

/-- Symmetric Weyl displacement operator
$$W_{\mathrm{sym}}(x, f) = e^{i(x\hat{P} - f\hat{Q})}
  = e^{\frac{i}{2} x f} U(x) V(-f) = e^{-\frac{i}{2} x f} V(-f) U(x)$$
on $L^2(\mathbb{R}, \mathrm{volume})$ (`Tomography_koopman_revision_submitted.tex`,
Section 3, Eq. (7), line 170). -/
noncomputable def weylDispOp (x f : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  let c : ℂ := Complex.exp (Complex.I * ((x * f / 2 : ℝ) : ℂ))
  let W := schrodingerWeyl (volume : Measure ℝ) (x, realAddFunctional (-f))
  have hc_norm : ‖c‖ = 1 := by
    dsimp only [c]
    rw [show Complex.I * ((x * f / 2 : ℝ) : ℂ) = ((x * f / 2 : ℝ) : ℂ) * Complex.I by ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hc_star_mul : star c * c = 1 := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
    norm_num
  have hc_mul_star : c * star c = 1 := by rw [mul_comm, hc_star_mul]
  { toLinearEquiv :=
      { toFun := fun ψ ↦ c • W ψ
        map_add' := fun ψ₁ ψ₂ ↦ by rw [map_add, smul_add]
        map_smul' := fun a ψ ↦ by rw [map_smul, smul_comm]; rfl
        invFun := fun ψ ↦ star c • W.symm ψ
        left_inv := fun ψ ↦ by
          dsimp only
          rw [map_smul, W.symm_apply_apply, smul_smul, hc_star_mul, one_smul]
        right_inv := fun ψ ↦ by
          dsimp only
          rw [map_smul, W.apply_symm_apply, smul_smul, hc_mul_star, one_smul] }
    norm_map' := fun ψ ↦ by
      change ‖c • W ψ‖ = ‖ψ‖
      rw [norm_smul, hc_norm, one_mul, W.norm_map] }

/-- Evaluation of `weylDispOp x f ψ` via `schrodingerWeyl`. -/
lemma weylDispOp_apply (x f : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    weylDispOp x f ψ =
      Complex.exp (Complex.I * ((x * f / 2 : ℝ) : ℂ)) •
        schrodingerWeyl (volume : Measure ℝ) (x, realAddFunctional (-f)) ψ := by rfl

/-- Baker–Campbell–Hausdorff ordering identity:
$$e^{\frac{i}{2} x f} U(x) V(-f) = e^{-\frac{i}{2} x f} V(-f) U(x).$$ -/
theorem weylDispOp_eq_phase_mul_shift (x f : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    weylDispOp x f ψ =
      Complex.exp (-Complex.I * ((x * f / 2 : ℝ) : ℂ)) •
        (phaseUnitary (volume : Measure ℝ) (realAddFunctional (-f)) *
          shiftUnitary (volume : Measure ℝ) x) ψ := by
  rw [weylDispOp_apply, schrodingerWeyl_def]
  have hcomm := shiftUnitary_comp_unimodularMultUnitary (volume : Measure ℝ) x
    (fun y ↦ Complex.exp (Complex.I * ((realAddFunctional (-f)).1 y : ℂ)))
    (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (realAddFunctional (-f)).2)))
    (fun y ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
    (Complex.exp (Complex.I * ((-f * x : ℝ) : ℂ)))
    (fun y ↦ by
      simp only [realAddFunctional_apply, neg_mul, Complex.ofReal_neg, Complex.ofReal_mul]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring)
    ψ
  change shiftUnitary (volume : Measure ℝ) x
      (phaseUnitary (volume : Measure ℝ) (realAddFunctional (-f)) ψ) =
    Complex.exp (Complex.I * ((-f * x : ℝ) : ℂ)) •
      phaseUnitary (volume : Measure ℝ) (realAddFunctional (-f))
        (shiftUnitary (volume : Measure ℝ) x ψ) at hcomm
  change Complex.exp (Complex.I * ((x * f / 2 : ℝ) : ℂ)) •
      shiftUnitary (volume : Measure ℝ) x
        (phaseUnitary (volume : Measure ℝ) (realAddFunctional (-f)) ψ) =
    Complex.exp (-Complex.I * ((x * f / 2 : ℝ) : ℂ)) •
      phaseUnitary (volume : Measure ℝ) (realAddFunctional (-f))
        (shiftUnitary (volume : Measure ℝ) x ψ)
  rw [hcomm, smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Almost-everywhere evaluation `(e^{i(xP̂ - fQ̂)} ψ)(y) = e^{-i f (y + x/2)} ψ(y + x)`. -/
theorem coeFn_weylDispOp (x f : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(weylDispOp x f ψ) =ᵐ[volume]
      fun y ↦ Complex.exp (-Complex.I * ((f * (y + x / 2) : ℝ) : ℂ)) * ψ (y + x) := by
  rw [weylDispOp_apply, schrodingerWeyl_def]
  change ⇑(Complex.exp (Complex.I * ((x * f / 2 : ℝ) : ℂ)) •
      shiftUnitary (volume : Measure ℝ) x
        (phaseUnitary (volume : Measure ℝ) (realAddFunctional (-f)) ψ)) =ᵐ[volume] _
  have h1 : ⇑(shiftUnitary (volume : Measure ℝ) x
        (phaseUnitary (volume : Measure ℝ) (realAddFunctional (-f)) ψ)) =ᵐ[volume]
      fun y ↦ Complex.exp (Complex.I * ((-f * (y + x) : ℝ) : ℂ)) * ψ (y + x) :=
    (coeFn_shiftUnitary (volume : Measure ℝ) x _).trans
      ((measurePreserving_add_right (volume : Measure ℝ) x).quasiMeasurePreserving.ae_eq_comp
        (coeFn_phaseUnitary (volume : Measure ℝ) (realAddFunctional (-f)) ψ))
  have hsmul := Lp.coeFn_smul (Complex.exp (Complex.I * ((x * f / 2 : ℝ) : ℂ)))
    (shiftUnitary (volume : Measure ℝ) x
      (phaseUnitary (volume : Measure ℝ) (realAddFunctional (-f)) ψ))
  filter_upwards [hsmul, h1] with y hy1 hy2
  rw [hy1, Pi.smul_apply, smul_eq_mul, hy2, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Matrix element $\langle \varphi, e^{i(x\hat{P} - f\hat{Q})} \psi \rangle$ expressed via the
symmetric shifted position-kernel Fourier integral
$\int_{\mathbb{R}} \overline{\varphi(q - x/2)}\,\psi(q + x/2)\,e^{-i f q}\,\mathrm{d}q$. -/
theorem inner_weylDispOp (x f : ℝ) (φ ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    inner ℂ φ (weylDispOp x f ψ) =
      ∫ q : ℝ, star (φ (q - x / 2)) * ψ (q + x / 2) *
        Complex.exp (-Complex.I * ((f * q : ℝ) : ℂ)) := by
  rw [L2.inner_def]
  have hae :
      (fun y : ℝ ↦ inner ℂ (φ y) ((weylDispOp x f ψ) y)) =ᵐ[volume]
        fun y : ℝ ↦ star (φ y) *
          (Complex.exp (-Complex.I * ((f * (y + x / 2) : ℝ) : ℂ)) * ψ (y + x)) := by
    filter_upwards [coeFn_weylDispOp x f ψ] with y hy
    rw [hy, RCLike.inner_apply, starRingEnd_apply, mul_comm]
  rw [integral_congr_ae hae]
  calc ∫ y : ℝ, star (φ y) *
        (Complex.exp (-Complex.I * ((f * (y + x / 2) : ℝ) : ℂ)) * ψ (y + x))
      = ∫ q : ℝ, star (φ (q + -(x / 2))) *
          (Complex.exp (-Complex.I * ((f * ((q + -(x / 2)) + x / 2) : ℝ) : ℂ)) *
            ψ ((q + -(x / 2)) + x)) :=
        (integral_add_right_eq_self
          (fun y : ℝ ↦ star (φ y) *
            (Complex.exp (-Complex.I * ((f * (y + x / 2) : ℝ) : ℂ)) * ψ (y + x)))
          (-(x / 2))).symm
    _ = ∫ q : ℝ, star (φ (q - x / 2)) * ψ (q + x / 2) *
          Complex.exp (-Complex.I * ((f * q : ℝ) : ℂ)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
        dsimp only
        have hq2 : q + -(x / 2) + x / 2 = q := by ring
        have hq3 : q + -(x / 2) + x = q + x / 2 := by ring
        have hq1 : q + -(x / 2) = q - x / 2 := (sub_eq_add_neg q (x / 2)).symm
        rw [hq2, hq3, hq1]
        ring

/-- Matrix element $\langle \varphi, A(\hat{Q}, \hat{P}) \psi \rangle$ of the Weyl-quantized
operator (`Tomography_koopman_revision_submitted.tex`, Section 3, Eq. (7), line 170), formed by
integrating $\tilde{A}(x, f) \langle \varphi, e^{i(x\hat{P} - f\hat{Q})} \psi \rangle$ over
phase space $\mathbb{R} \times \mathbb{R}$, where
$e^{i(x\hat{P} - f\hat{Q})} = e^{\frac{i}{2} x f} U(x) V(-f) = e^{-\frac{i}{2} x f} V(-f) U(x)$. -/
noncomputable def weylQuantizationPairing (A_tilde : ℝ × ℝ → ℂ)
    (φ ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℂ :=
  ∫ xf : ℝ × ℝ, A_tilde xf * inner ℂ φ (weylDispOp xf.1 xf.2 ψ)

/-- Expansion of `weylQuantizationPairing` via `inner_weylDispOp`. -/
theorem weylQuantizationPairing_eq (A_tilde : ℝ × ℝ → ℂ)
    (φ ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    weylQuantizationPairing A_tilde φ ψ =
      ∫ xf : ℝ × ℝ, A_tilde xf *
        ∫ q : ℝ, star (φ (q - xf.1 / 2)) * ψ (q + xf.1 / 2) *
          Complex.exp (-Complex.I * ((xf.2 * q : ℝ) : ℂ)) := by
  simp_rw [weylQuantizationPairing, inner_weylDispOp]

/-- Wigner transform (`Tomography_koopman_revision_submitted.tex`, Section 3, Eq. (8), line 174) of
a position-representation kernel $F : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$:
$$\mathcal{W}_F(q, p) = \int_{\mathbb{R}} F\!\left(q + \frac{x}{2},\, q - \frac{x}{2}\right)
  e^{-i x p}\,\mathrm{d}x.$$ -/
noncomputable def wignerTransform (F : ℝ × ℝ → ℂ) (q p : ℝ) : ℂ :=
  ∫ x : ℝ, F (q + x / 2, q - x / 2) * Complex.exp (-Complex.I * ((x * p : ℝ) : ℂ))

/-- Pure-state position kernel $F_\psi(x, x') = \psi(x)\,\overline{\psi(x')}$ associated to a
wavefunction $\psi : \mathbb{R} \to \mathbb{C}$. -/
def pureStateKernel (ψ : ℝ → ℂ) (xx' : ℝ × ℝ) : ℂ :=
  ψ xx'.1 * star (ψ xx'.2)

/-- For any Hermitian kernel $F(x, x') = \overline{F(x', x)}$ whose shifted slice is integrable, the
Wigner transform $\mathcal{W}_F(q, p)$ is real-valued (`(wignerTransform F q p).im = 0`). -/
theorem wignerTransform_im_eq_zero {F : ℝ × ℝ → ℂ}
    (hHerm : ∀ x y : ℝ, F (x, y) = star (F (y, x))) (q p : ℝ) :
    (wignerTransform F q p).im = 0 := by
  let g : ℝ → ℂ := fun x ↦
    F (q + x / 2, q - x / 2) * Complex.exp (-Complex.I * ((x * p : ℝ) : ℂ))
  have hneg : ∀ x : ℝ, g (-x) = star (g x) := fun x ↦ by
    dsimp only [g]
    have hq1 : q + (-x) / 2 = q - x / 2 := by ring
    have hq2 : q - (-x) / 2 = q + x / 2 := by ring
    rw [hq1, hq2, hHerm (q - x / 2) (q + x / 2), star_mul, mul_comm (star _),
      RCLike.star_def, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have hint_neg : (∫ x : ℝ, g (-x)) = ∫ x : ℝ, g x := by
    have hsmul := Measure.integral_comp_smul (volume : Measure ℝ) g (-1 : ℝ)
    simpa [neg_one_smul] using hsmul
  have hconj : star (wignerTransform F q p) = wignerTransform F q p := by
    change star (∫ x : ℝ, g x) = ∫ x : ℝ, g x
    rw [RCLike.star_def, ← integral_conj]
    calc (∫ x : ℝ, (starRingEnd ℂ) (g x))
        = ∫ x : ℝ, g (-x) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [← RCLike.star_def]
          exact (hneg x).symm
      _ = ∫ x : ℝ, g x := hint_neg
  have him := congrArg Complex.im hconj
  rw [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Position marginal of a pure-state Wigner function: integrating $\mathcal{W}_{F_\psi}(q, p)$ at
$p = 0$ is real; moreover, for any odd wavefunction $\psi(-y) = -\psi(y)$, the Wigner transform at
the phase-space origin satisfies
$$\mathcal{W}_{F_\psi}(0, 0) = -2 \int_{\mathbb{R}} |\psi(u)|^2\,\mathrm{d}u.$$ -/
theorem wignerTransform_pureStateKernel_origin_of_odd {ψ : ℝ → ℂ}
    (hodd : ∀ y : ℝ, ψ (-y) = -ψ y) :
    wignerTransform (pureStateKernel ψ) 0 0 =
      -((2 : ℂ) * ∫ u : ℝ, ((‖ψ u‖ ^ 2 : ℝ) : ℂ)) := by
  have hstep1 :
      wignerTransform (pureStateKernel ψ) 0 0 =
        ∫ x : ℝ, -(((‖ψ (x / 2)‖ ^ 2 : ℝ) : ℂ)) := by
    unfold wignerTransform pureStateKernel
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hq1 : (0 : ℝ) + x / 2 = x / 2 := zero_add _
    have hq2 : (0 : ℝ) - x / 2 = -(x / 2) := zero_sub _
    rw [hq1, hq2, hodd (x / 2)]
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, star_neg, mul_neg]
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hstep1, integral_neg]
  congr 1
  have hscale :
      (∫ x : ℝ, ((‖ψ (x / 2)‖ ^ 2 : ℝ) : ℂ)) =
        (2 : ℂ) * ∫ u : ℝ, ((‖ψ u‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [div_eq_inv_mul]
    have hinv := Measure.integral_comp_inv_smul (volume : Measure ℝ)
      (fun u : ℝ ↦ ((‖ψ u‖ ^ 2 : ℝ) : ℂ)) (2 : ℝ)
    simpa [smul_eq_mul, Complex.real_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using hinv
  exact hscale

/-- **Pure-State Wigner Negativity Witness** (`Tomography_koopman_revision_submitted.tex`,
Section 3, line 194): there exists a smooth nonzero $L^2(\mathbb{R})$ pure-state wavefunction
$\psi(y) = y e^{-y^2 / 2}$ whose position density $|\psi(y)|^2 \ge 0$ has strictly positive norm
$0 < \int_{\mathbb{R}} |\psi(y)|^2\,\mathrm{d}y$, whose Wigner function $\mathcal{W}_{F_\psi}$ is
everywhere real-valued, yet whose Wigner value at $(0, 0)$ is strictly negative:
$(\mathcal{W}_{F_\psi}(0, 0)).\mathrm{re} < 0$. -/
theorem exists_pureState_wignerTransform_neg :
    ∃ ψ : ℝ → ℂ,
      Continuous ψ ∧
      MemLp ψ 2 (volume : Measure ℝ) ∧
      0 < (∫ y : ℝ, ‖ψ y‖ ^ 2) ∧
      (∀ q p : ℝ, (wignerTransform (pureStateKernel ψ) q p).im = 0) ∧
      (wignerTransform (pureStateKernel ψ) 0 0).re < 0 := by
  let ψR : ℝ → ℝ := fun y ↦ y * Real.exp (-(1 / 2 : ℝ) * y ^ 2)
  let ψ : ℝ → ℂ := fun y ↦ (ψR y : ℂ)
  have hcontR : Continuous ψR := by
    unfold ψR
    fun_prop
  have hcont : Continuous ψ := Complex.continuous_ofReal.comp hcontR
  have hsq_eq : (fun y : ℝ ↦ ‖ψ y‖ ^ 2) = fun y : ℝ ↦ y ^ 2 * Real.exp (-y ^ 2) := by
    ext y
    simp only [ψ, ψR, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      ← Real.exp_nat_mul]
    congr 1
    congr 1
    ring
  have hint_sq : Integrable (fun y : ℝ ↦ ‖ψ y‖ ^ 2) volume := by
    rw [hsq_eq]
    have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (-1 : ℝ) < 2)
    simpa [Real.rpow_two, neg_one_mul] using h
  have hmemLp : MemLp ψ 2 (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hint_sq
  have hpos_int : 0 < ∫ y : ℝ, ‖ψ y‖ ^ 2 := by
    refine integral_pos_of_integrable_nonneg_ne_zero (f := fun y : ℝ ↦ ‖ψ y‖ ^ 2) (x := 1)
      (by fun_prop) hint_sq (fun y ↦ sq_nonneg _) ?_
    rw [congrFun hsq_eq 1]
    exact mul_ne_zero (by norm_num) (Real.exp_ne_zero _)
  have hHerm : ∀ x y : ℝ, pureStateKernel ψ (x, y) = star (pureStateKernel ψ (y, x)) := by
    intro x y
    simp [pureStateKernel, mul_comm]
  have hodd : ∀ y : ℝ, ψ (-y) = -ψ y := by
    intro y
    simp only [ψ, ψR, neg_sq, neg_mul, Complex.ofReal_neg]
  refine ⟨ψ, hcont, hmemLp, hpos_int, wignerTransform_im_eq_zero hHerm, ?_⟩
  rw [wignerTransform_pureStateKernel_origin_of_odd hodd]
  have hcast_int :
      (∫ u : ℝ, ((‖ψ u‖ ^ 2 : ℝ) : ℂ)) = ↑(∫ u : ℝ, ‖ψ u‖ ^ 2) :=
    Complex.ofRealCLM.integral_comp_comm hint_sq
  have htwo_cast :
      (2 : ℂ) * ↑(∫ u : ℝ, ‖ψ u‖ ^ 2) = ↑(2 * ∫ u : ℝ, ‖ψ u‖ ^ 2) := by
    push_cast; rfl
  rw [hcast_int, htwo_cast, ← Complex.ofReal_neg, Complex.ofReal_re]
  linarith

end WignerTransform

attribute [nolint defsWithUnderscore] GroupConvAlgebra.instAdd GroupConvAlgebra.instAddCommGroup
  GroupConvAlgebra.instAlgebra GroupConvAlgebra.instModule GroupConvAlgebra.instNeg
  GroupConvAlgebra.instRing GroupConvAlgebra.instSMul GroupConvAlgebra.instSub
  GroupConvAlgebra.instZero GroupConvAlgebra.toFun IsWeylSystem MeasurableAddFunctional
  circlePhaseUnitary circleSchrodingerWeyl convMul convOne groupConvAlgEquiv
  measurableAddFunctionalSubgroup phaseUnitary pureStateKernel realAddFunctional repAlgHom
  repAlgebraHom schrodingerWeyl shiftUnitary symplecticFourierSynthesis symplecticPairing
  unimodularMultCLM unimodularMultUnitary weylDispOp weylQuantizationPairing wignerTransform

end Papers.arxiv_2205_00170
