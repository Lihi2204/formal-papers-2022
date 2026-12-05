module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. N. N. Namboodiri, "Regularity Of The
   Semi-group Of Regular Probability Measures On Compact Hausdorff Topological Groups",
   arXiv:2204.09478 (v1), https://arxiv.org/abs/2204.09478v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09478.FourierSemigroup

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.RepresentationTheory.Compact.SchurOrthogonality
import TauCeti.RepresentationTheory.Continuous.Representative

/-!
# Lo–Ng Positivity and the Repaired Lo–Ng Criterion

This module formalizes Section 5 of M. N. N. Namboodiri,
*Regularity Of The Semi-group Of Regular Probability Measures On Compact Hausdorff Topological
Groups* (`arXiv:2204.09478v1`, 2022-04-20), proving the repaired Lo–Ng criterion under standard Lean
axioms without any external axioms, together with the sequential approximate-identity sufficiency
step (completed by the existence theorem in `Papers.arxiv_2204_09478.ApproxIdentity`), the
Moore–Penrose regularity criterion, and explicit counterexamples refuting literal Theorem 5.2 when
either omitted hypothesis (`γ(π₀) = 1` or the approximate-identity condition on `(Sₙ, zₙ)`) is
dropped.

## Main declarations

* `Papers.arxiv_2204_09478.IsLoNgPositive`: Lo–Ng positivity for compatible matrix families
  `γ : DeltaSemigroup G`.
* `Papers.arxiv_2204_09478.isLoNgPositive_fourierTransform`: necessity of Lo–Ng positivity for
  `fourierTransform μ`.
* `Papers.arxiv_2204_09478.exists_fourierTransform_eq_iff_isLoNgPositive` and
  `Papers.arxiv_2204_09478.existsUnique_fourierTransform_eq_of_isLoNgPositive`: the repaired
  Lo–Ng criterion on every compact Hausdorff topological group `G`:
  `IsLoNgPositive γ ∧ γ (trivialIrrepClass G) = 1 ↔ ∃ μ : RegularProbabilityMeasure G,
  fourierTransform μ = γ` (with uniqueness).
* `Papers.arxiv_2204_09478.centralTrigKernel`,
  `Papers.arxiv_2204_09478.IsCentralTrigApproxId`,
  `Papers.arxiv_2204_09478.integral_fourierSynthesisMatrix_inv_mul_trigSum`, and
  `Papers.arxiv_2204_09478.existsUnique_fourierTransform_eq_of_forall_nonneg_trigApproxId`:
  sequential central trigonometric approximate-identity formulation (paired with existence of
  `IsCentralTrigApproxId` and the self-contained sequential equivalence on second-countable compact
  Hausdorff groups in `Papers.arxiv_2204_09478.ApproxIdentity`).
* `Papers.arxiv_2204_09478.isVonNeumannRegularElem_of_isLoNgPositive_pinv`: characterizes
  regularity of `μ` via Lo–Ng positivity of `π ↦ (fourierTransform μ π).pinv`.
* `Papers.arxiv_2204_09478.isLoNgPositive_zero`,
  `Papers.arxiv_2204_09478.not_exists_fourierTransform_eq_zero`, and
  `Papers.arxiv_2204_09478.exists_non_measure_pos_seq_of_nontrivial`: counterexamples showing why
  `γ (trivialIrrepClass G) = 1` and the approximate-identity condition are indispensable.

## Source correspondence

* `Regularity.tex`:
  - Definition 5.1 (`Regularity.tex:725–735`): `IsLoNgPositive`, `isLoNgPositive_fourierTransform`.
  - Theorem 5.2 (`Regularity.tex:736–743`): `exists_fourierTransform_eq_iff_isLoNgPositive`,
    `existsUnique_fourierTransform_eq_of_isLoNgPositive`, `IsCentralTrigApproxId`,
    `integral_fourierSynthesisMatrix_inv_mul_trigSum`,
    `existsUnique_fourierTransform_eq_of_forall_nonneg_trigApproxId` (with existence on
    `[SecondCountableTopology G]` in `ApproxIdentity.lean`).
  - Remark 5.3[2] (`Regularity.tex:760`): `isVonNeumannRegularElem_of_isLoNgPositive_pinv`.

## Formalization Notes

* Erratum 4 (`README.md#formalization-notes`): Literal Theorem 5.2 (`Regularity.tex:736–743`) omits
  the normalization
  `γ(π₀) = 1` (refuted by `γ = 0` in `isLoNgPositive_zero` and
  `not_exists_fourierTransform_eq_zero`) and omits the approximate-identity hypothesis on `(Sₙ, zₙ)`
  in eq. (5.4) (refuted on every nontrivial compact Hausdorff group in
  `exists_non_measure_pos_seq_of_nontrivial`). Both hypotheses are restored and proved here and in
  `ApproxIdentity.lean`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported ComplexOrder ENNReal InnerProductSpace
  Matrix NNReal Pointwise Topology

namespace Papers.arxiv_2204_09478

section DefinitionAndNecessity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- A compatible matrix family `γ : DeltaSemigroup G` is *Lo–Ng positive* if for every finite set
`Ω : Finset (TauCeti.IrrepClass ℂ G)` and every `B : DeltaSemigroup G` whose trigonometric
synthesis polynomial `fourierSynthesisMatrix Ω B g = ∑ π ∈ Ω, d_π * tr(π(g) * B(π))` takes real
nonnegative values everywhere on `G`, the twisted sum `∑ π ∈ Ω, d_π * tr(π(g) * γ(π) * B(π))` also
takes real nonnegative values everywhere on `G`. -/
def IsLoNgPositive (γ : DeltaSemigroup G) : Prop :=
  ∀ (Ω : Finset (TauCeti.IrrepClass ℂ G)) (B : DeltaSemigroup G),
    (∀ g : G, (fourierSynthesisMatrix Ω B g).im = 0 ∧
      0 ≤ (fourierSynthesisMatrix Ω B g).re) →
    ∀ g : G,
      (∑ π ∈ Ω, ((TauCeti.IrrepClass.model π).dim : ℂ) *
        (repMatrix π g * γ π * B π).trace).im = 0 ∧
      0 ≤ (∑ π ∈ Ω, ((TauCeti.IrrepClass.model π).dim : ℂ) *
        (repMatrix π g * γ π * B π).trace).re

omit [T2Space G] in
/-- **Necessity of Lo–Ng positivity**: for every regular probability measure `μ`, its Fourier
transform `fourierTransform μ` is Lo–Ng positive. -/
theorem isLoNgPositive_fourierTransform (μ : RegularProbabilityMeasure G) :
    IsLoNgPositive (fourierTransform μ) := by
  intro Ω B hB g
  rw [sum_trace_repMatrix_mul_fourierTransform]
  let f : C(G, ℂ) := ⟨fun h ↦ fourierSynthesisMatrix Ω B (g * h⁻¹),
    (fourierSynthesisMatrix Ω B).continuous.comp (continuous_const.mul continuous_inv)⟩
  let fRe : C(G, ℝ) := ⟨fun h ↦ (f h).re, Complex.continuous_re.comp f.continuous⟩
  let fIm : C(G, ℝ) := ⟨fun h ↦ (f h).im, Complex.continuous_im.comp f.continuous⟩
  have hf_int : Integrable f μ.toMeasure :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have him_eq : (∫ h : G, f h ∂μ.toMeasure).im = ∫ h : G, fIm h ∂μ.toMeasure := by
    simpa [fIm] using (Complex.imCLM.integral_comp_comm hf_int (μ := μ.toMeasure)).symm
  have hre_eq : (∫ h : G, f h ∂μ.toMeasure).re = ∫ h : G, fRe h ∂μ.toMeasure := by
    simpa [fRe] using (Complex.reCLM.integral_comp_comm hf_int (μ := μ.toMeasure)).symm
  refine ⟨?_, ?_⟩
  · change (∫ h : G, f h ∂μ.toMeasure).im = 0
    rw [him_eq]
    have hzero : fIm = 0 := by
      ext h
      exact (hB (g * h⁻¹)).1
    rw [hzero]
    simp
  · change 0 ≤ (∫ h : G, f h ∂μ.toMeasure).re
    rw [hre_eq]
    exact integral_nonneg fun h ↦ (hB (g * h⁻¹)).2

end DefinitionAndNecessity

section RieszReconstruction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Raw complex pairing `∑ π ∈ Ω, d_π * tr(γ(π) * B(π))` associated with finite synthesis data
`(Ω, B)`. -/
noncomputable def loNgRawPairing (γ : DeltaSemigroup G)
    (Ω : Finset (TauCeti.IrrepClass ℂ G)) (B : DeltaSemigroup G) : ℂ :=
  ∑ π ∈ Ω, ((TauCeti.IrrepClass.model π).dim : ℂ) * (γ π * B π).trace

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma loNgRawPairing_eq_sum_at_one (γ : DeltaSemigroup G)
    (Ω : Finset (TauCeti.IrrepClass ℂ G)) (B : DeltaSemigroup G) :
    loNgRawPairing γ Ω B =
      ∑ π ∈ Ω, ((TauCeti.IrrepClass.model π).dim : ℂ) *
        (repMatrix π 1 * γ π * B π).trace := by
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma loNgRawPairing_eq_zero_of_fourierSynthesisMatrix_eq_zero
    {γ : DeltaSemigroup G} (hγ : IsLoNgPositive γ)
    {Ω : Finset (TauCeti.IrrepClass ℂ G)} {B : DeltaSemigroup G}
    (h0 : fourierSynthesisMatrix Ω B = 0) :
    loNgRawPairing γ Ω B = 0 := by
  have hpos1 : (loNgRawPairing γ Ω B).im = 0 ∧ 0 ≤ (loNgRawPairing γ Ω B).re := by
    rw [loNgRawPairing_eq_sum_at_one]
    exact hγ Ω B (fun g ↦ by rw [h0]; simp) 1
  have h0_neg : fourierSynthesisMatrix Ω (fun π ↦ -B π) = 0 := by
    ext g
    have hg0 := congrFun (congrArg DFunLike.coe h0) g
    simp only [fourierSynthesisMatrix_apply, ContinuousMap.zero_apply] at hg0 ⊢
    simp [hg0]
  have hpos2 : (loNgRawPairing γ Ω (fun π ↦ -B π)).im = 0 ∧
      0 ≤ (loNgRawPairing γ Ω (fun π ↦ -B π)).re := by
    rw [loNgRawPairing_eq_sum_at_one]
    exact hγ Ω (fun π ↦ -B π) (fun g ↦ by rw [h0_neg]; simp) 1
  have hneg_eq : loNgRawPairing γ Ω (fun π ↦ -B π) = -loNgRawPairing γ Ω B := by
    simp [loNgRawPairing, Finset.sum_neg_distrib]
  rw [hneg_eq, Complex.neg_re] at hpos2
  exact Complex.ext (le_antisymm (neg_nonneg.mp hpos2.2) hpos1.2) hpos1.1

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma loNgRawPairing_congr {γ : DeltaSemigroup G} (hγ : IsLoNgPositive γ)
    {Ω₁ Ω₂ : Finset (TauCeti.IrrepClass ℂ G)} {B₁ B₂ : DeltaSemigroup G}
    (heq : fourierSynthesisMatrix Ω₁ B₁ = fourierSynthesisMatrix Ω₂ B₂) :
    loNgRawPairing γ Ω₁ B₁ = loNgRawPairing γ Ω₂ B₂ := by
  classical
  let Ω := Ω₁ ∪ Ω₂
  let B₁' : DeltaSemigroup G := fun π ↦ if π ∈ Ω₁ then B₁ π else 0
  let B₂' : DeltaSemigroup G := fun π ↦ if π ∈ Ω₂ then B₂ π else 0
  let Bdiff : DeltaSemigroup G := fun π ↦ B₁' π - B₂' π
  have hpair1 : loNgRawPairing γ Ω B₁' = loNgRawPairing γ Ω₁ B₁ := by
    rw [loNgRawPairing, loNgRawPairing, ← Finset.sum_subset Finset.subset_union_left]
    · refine Finset.sum_congr rfl fun π hπ ↦ ?_
      simp [B₁', hπ]
    · intro π _ hπ
      simp [B₁', hπ]
  have hpair2 : loNgRawPairing γ Ω B₂' = loNgRawPairing γ Ω₂ B₂ := by
    rw [loNgRawPairing, loNgRawPairing, ← Finset.sum_subset Finset.subset_union_right]
    · refine Finset.sum_congr rfl fun π hπ ↦ ?_
      simp [B₂', hπ]
    · intro π _ hπ
      simp [B₂', hπ]
  have hsyn1 : fourierSynthesisMatrix Ω B₁' = fourierSynthesisMatrix Ω₁ B₁ := by
    ext g
    rw [fourierSynthesisMatrix_apply, fourierSynthesisMatrix_apply,
      ← Finset.sum_subset Finset.subset_union_left]
    · refine Finset.sum_congr rfl fun π hπ ↦ ?_
      simp [B₁', hπ]
    · intro π _ hπ
      simp [B₁', hπ]
  have hsyn2 : fourierSynthesisMatrix Ω B₂' = fourierSynthesisMatrix Ω₂ B₂ := by
    ext g
    rw [fourierSynthesisMatrix_apply, fourierSynthesisMatrix_apply,
      ← Finset.sum_subset Finset.subset_union_right]
    · refine Finset.sum_congr rfl fun π hπ ↦ ?_
      simp [B₂', hπ]
    · intro π _ hπ
      simp [B₂', hπ]
  have hsyn_diff : fourierSynthesisMatrix Ω Bdiff = 0 := by
    ext g
    have h1 := congrFun (congrArg DFunLike.coe hsyn1) g
    have h2 := congrFun (congrArg DFunLike.coe hsyn2) g
    have h12 := congrFun (congrArg DFunLike.coe heq) g
    simp only [fourierSynthesisMatrix_apply, Bdiff, Matrix.trace_sub, mul_sub,
      Finset.sum_sub_distrib, ContinuousMap.zero_apply] at h1 h2 h12 ⊢
    rw [h1, h2, h12, sub_self]
  have hdiff0 := loNgRawPairing_eq_zero_of_fourierSynthesisMatrix_eq_zero hγ hsyn_diff
  have hpair_diff : loNgRawPairing γ Ω Bdiff =
      loNgRawPairing γ Ω B₁' - loNgRawPairing γ Ω B₂' := by
    simp [loNgRawPairing, Bdiff, Matrix.trace_sub, mul_sub, Finset.sum_sub_distrib]
  rw [hpair_diff, sub_eq_zero, hpair1, hpair2] at hdiff0
  exact hdiff0

/-- Well-defined `ℂ`-linear functional on `TauCeti.representativeSubmodule ℂ G` induced by a
Lo–Ng positive compatible family `γ`. -/
noncomputable def loNgComplexFunctional (γ : DeltaSemigroup G)
    (f : TauCeti.representativeSubmodule ℂ G) : ℂ :=
  let h := exists_fourierSynthesisMatrix_eq_of_mem_representativeSubmodule f.2
  loNgRawPairing γ h.choose h.choose_spec.choose

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma loNgComplexFunctional_fourierSynthesisMatrix {γ : DeltaSemigroup G}
    (hγ : IsLoNgPositive γ) (Ω : Finset (TauCeti.IrrepClass ℂ G)) (B : DeltaSemigroup G)
    (hf : fourierSynthesisMatrix Ω B ∈ TauCeti.representativeSubmodule ℂ G) :
    loNgComplexFunctional γ ⟨fourierSynthesisMatrix Ω B, hf⟩ = loNgRawPairing γ Ω B := by
  let h := exists_fourierSynthesisMatrix_eq_of_mem_representativeSubmodule hf
  exact loNgRawPairing_congr hγ h.choose_spec.choose_spec.symm

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma loNgComplexFunctional_add {γ : DeltaSemigroup G} (hγ : IsLoNgPositive γ)
    (f₁ f₂ : TauCeti.representativeSubmodule ℂ G) :
    loNgComplexFunctional γ (f₁ + f₂) =
      loNgComplexFunctional γ f₁ + loNgComplexFunctional γ f₂ := by
  classical
  obtain ⟨Ω₁, B₁, hB₁⟩ := exists_fourierSynthesisMatrix_eq_of_mem_representativeSubmodule f₁.2
  obtain ⟨Ω₂, B₂, hB₂⟩ := exists_fourierSynthesisMatrix_eq_of_mem_representativeSubmodule f₂.2
  have hf₁ : f₁ = ⟨fourierSynthesisMatrix Ω₁ B₁, hB₁ ▸ f₁.2⟩ := Subtype.ext hB₁
  have hf₂ : f₂ = ⟨fourierSynthesisMatrix Ω₂ B₂, hB₂ ▸ f₂.2⟩ := Subtype.ext hB₂
  have hsum : (f₁ + f₂ : TauCeti.representativeSubmodule ℂ G) =
      ⟨fourierSynthesisMatrix (Ω₁ ∪ Ω₂)
        (fun π ↦ (if π ∈ Ω₁ then B₁ π else 0) + (if π ∈ Ω₂ then B₂ π else 0)),
        by
          have h := fourierSynthesisMatrix_add Ω₁ Ω₂ B₁ B₂
          rw [← hB₁, ← hB₂] at h
          exact h ▸ (f₁ + f₂).2⟩ := by
    ext g
    have h := congrFun (congrArg DFunLike.coe (fourierSynthesisMatrix_add Ω₁ Ω₂ B₁ B₂)) g
    change f₁.1 g + f₂.1 g =
      (fourierSynthesisMatrix (Ω₁ ∪ Ω₂)
        (fun π ↦ (if π ∈ Ω₁ then B₁ π else 0) + (if π ∈ Ω₂ then B₂ π else 0))) g
    rw [hB₁, hB₂]
    exact h
  rw [hsum, loNgComplexFunctional_fourierSynthesisMatrix hγ,
    hf₁, loNgComplexFunctional_fourierSynthesisMatrix hγ,
    hf₂, loNgComplexFunctional_fourierSynthesisMatrix hγ]
  simp only [loNgRawPairing, mul_add, Matrix.trace_add, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_subset Finset.subset_union_left]
    · exact Finset.sum_congr rfl fun π hπ ↦ by simp [hπ]
    · intro π _ hπ
      simp [hπ]
  · rw [← Finset.sum_subset Finset.subset_union_right]
    · exact Finset.sum_congr rfl fun π hπ ↦ by simp [hπ]
    · intro π _ hπ
      simp [hπ]

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma loNgComplexFunctional_smul {γ : DeltaSemigroup G} (hγ : IsLoNgPositive γ)
    (c : ℂ) (f : TauCeti.representativeSubmodule ℂ G) :
    loNgComplexFunctional γ (c • f) = c * loNgComplexFunctional γ f := by
  obtain ⟨Ω, B, hB⟩ := exists_fourierSynthesisMatrix_eq_of_mem_representativeSubmodule f.2
  have hf : f = ⟨fourierSynthesisMatrix Ω B, hB ▸ f.2⟩ := Subtype.ext hB
  have hcf : c • f = ⟨fourierSynthesisMatrix Ω (fun π ↦ c • B π), by
      have h := fourierSynthesisMatrix_smul c Ω B
      rw [← hB] at h
      exact h ▸ (c • f).2⟩ := by
    ext g
    have h := congrFun (congrArg DFunLike.coe (fourierSynthesisMatrix_smul c Ω B)) g
    change c * f.1 g = (fourierSynthesisMatrix Ω fun π ↦ c • B π) g
    rw [hB]
    exact h
  rw [hcf, loNgComplexFunctional_fourierSynthesisMatrix hγ,
    hf, loNgComplexFunctional_fourierSynthesisMatrix hγ]
  simp only [loNgRawPairing, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ by ring

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma loNgComplexFunctional_nonneg {γ : DeltaSemigroup G} (hγ : IsLoNgPositive γ)
    (f : TauCeti.representativeSubmodule ℂ G)
    (hf : ∀ g : G, (f.1 g).im = 0 ∧ 0 ≤ (f.1 g).re) :
    (loNgComplexFunctional γ f).im = 0 ∧ 0 ≤ (loNgComplexFunctional γ f).re := by
  obtain ⟨Ω, B, hB⟩ := exists_fourierSynthesisMatrix_eq_of_mem_representativeSubmodule f.2
  have hfeq : f = ⟨fourierSynthesisMatrix Ω B, hB ▸ f.2⟩ := Subtype.ext hB
  rw [hfeq, loNgComplexFunctional_fourierSynthesisMatrix hγ, loNgRawPairing_eq_sum_at_one]
  exact hγ Ω B (fun g ↦ by simpa [hB] using hf g) 1

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma one_fourierSynthesisMatrix :
    (1 : C(G, ℂ)) = fourierSynthesisMatrix {trivialIrrepClass G} 1 := by
  ext g
  rw [fourierSynthesisMatrix_apply, Finset.sum_singleton, Pi.one_apply, mul_one,
    repMatrix_trivialIrrepClass, Matrix.trace_one, Fintype.card_fin, dim_trivialIrrepClass]
  simp

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma one_mem_representativeSubmodule :
    (1 : C(G, ℂ)) ∈ TauCeti.representativeSubmodule ℂ G :=
  TauCeti.mem_representativeStarSubalgebra_iff.mp (one_mem _)

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma loNgComplexFunctional_one {γ : DeltaSemigroup G} (hγ : IsLoNgPositive γ)
    (hγ₁ : γ (trivialIrrepClass G) = 1) :
    loNgComplexFunctional γ ⟨1, one_mem_representativeSubmodule⟩ = 1 := by
  have h1_mem : fourierSynthesisMatrix {trivialIrrepClass G} 1 ∈
      TauCeti.representativeSubmodule ℂ G := by
    rw [← one_fourierSynthesisMatrix]
    exact one_mem_representativeSubmodule
  have h1 : (⟨1, one_mem_representativeSubmodule⟩ : TauCeti.representativeSubmodule ℂ G) =
      ⟨fourierSynthesisMatrix {trivialIrrepClass G} 1, h1_mem⟩ :=
    Subtype.ext one_fourierSynthesisMatrix
  rw [h1, loNgComplexFunctional_fourierSynthesisMatrix hγ, loNgRawPairing, Finset.sum_singleton,
    Pi.one_apply, mul_one, hγ₁, dim_trivialIrrepClass]
  simp

/-- Complexification embedding `C(G, ℝ) →ₗ[ℝ] C(G, ℂ)`. -/
private noncomputable def ofRealCMap : C(G, ℝ) →ₗ[ℝ] C(G, ℂ) where
  toFun f := ⟨fun g ↦ (f g : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  map_add' f₁ f₂ := by ext g; simp
  map_smul' c f := by ext g; simp

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
variable (G) in
/-- The `ℝ`-subspace of real continuous functions on `G` whose complexification belongs to
`TauCeti.representativeSubmodule ℂ G`. -/
private noncomputable def realRepSubspace : Submodule ℝ C(G, ℝ) :=
  (TauCeti.representativeSubmodule ℂ G).restrictScalars ℝ |>.comap ofRealCMap

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma one_mem_realRepSubspace : (1 : C(G, ℝ)) ∈ realRepSubspace G := by
  change ofRealCMap 1 ∈ TauCeti.representativeSubmodule ℂ G
  have h1 : ofRealCMap (1 : C(G, ℝ)) = 1 := by ext g; simp [ofRealCMap]
  rw [h1]
  exact one_mem_representativeSubmodule

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma dense_realRepSubspace : Dense (realRepSubspace G : Set C(G, ℝ)) := by
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨ψ, hψ, hψdist⟩ := Metric.mem_closure_iff.mp
    (TauCeti.dense_representativeSubmodule ℂ G (ofRealCMap f)) ε hε
  rw [dist_eq_norm] at hψdist
  let φ : C(G, ℝ) := ⟨fun g ↦ (ψ g).re, Complex.continuous_re.comp ψ.continuous⟩
  have hstar : star ψ ∈ TauCeti.representativeSubmodule ℂ G :=
    TauCeti.mem_representativeStarSubalgebra_iff.mp
      (star_mem (TauCeti.mem_representativeStarSubalgebra_iff.mpr hψ))
  have hφ_mem : φ ∈ realRepSubspace G := by
    change ofRealCMap φ ∈ TauCeti.representativeSubmodule ℂ G
    have heq : ofRealCMap φ = ((2 : ℂ)⁻¹) • (ψ + star ψ) := by
      ext g
      simp only [ofRealCMap, ContinuousMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.star_apply, smul_eq_mul,
        RCLike.star_def, φ]
      apply Complex.ext
      · simp
        ring
      · simp
    rw [heq]
    exact (TauCeti.representativeSubmodule ℂ G).smul_mem _
      ((TauCeti.representativeSubmodule ℂ G).add_mem hψ hstar)
  refine ⟨φ, ?_, hφ_mem⟩
  rw [Metric.mem_ball, dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
  intro g
  simp only [ContinuousMap.sub_apply, Real.norm_eq_abs]
  have hg := lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (ofRealCMap f - ψ) g) hψdist
  have habs : |φ g - f g| ≤ ‖ofRealCMap f g - ψ g‖ := by
    have hre : (ofRealCMap f g - ψ g).re = -(φ g - f g) := by simp [φ, ofRealCMap]
    rw [← abs_neg, ← hre]
    exact Complex.abs_re_le_norm _
  exact lt_of_le_of_lt habs hg

private noncomputable def loNgRealSubspaceMap {γ : DeltaSemigroup G} (hγ : IsLoNgPositive γ) :
    realRepSubspace G →ₗ[ℝ] ℝ where
  toFun φ := (loNgComplexFunctional γ ⟨ofRealCMap φ.1, φ.2⟩).re
  map_add' φ₁ φ₂ := by
    have h1 : (⟨ofRealCMap (φ₁ + φ₂).1, (φ₁ + φ₂).2⟩ : TauCeti.representativeSubmodule ℂ G) =
        ⟨ofRealCMap φ₁.1, φ₁.2⟩ + ⟨ofRealCMap φ₂.1, φ₂.2⟩ := by
      ext g; simp [ofRealCMap]
    rw [h1, loNgComplexFunctional_add hγ, Complex.add_re]
  map_smul' c φ := by
    have h1 : (⟨ofRealCMap (c • φ).1, (c • φ).2⟩ : TauCeti.representativeSubmodule ℂ G) =
        (c : ℂ) • ⟨ofRealCMap φ.1, φ.2⟩ := by
      ext g; simp [ofRealCMap]
    rw [h1, loNgComplexFunctional_smul hγ, Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul]

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma loNgRealSubspaceMap_nonneg {γ : DeltaSemigroup G} (hγ : IsLoNgPositive γ)
    (φ : realRepSubspace G) (hφ : ∀ g : G, 0 ≤ φ.1 g) :
    0 ≤ loNgRealSubspaceMap hγ φ :=
  (loNgComplexFunctional_nonneg hγ ⟨ofRealCMap φ.1, φ.2⟩
    (fun g ↦ ⟨by simp [ofRealCMap], by simpa [ofRealCMap] using hφ g⟩)).2

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma loNgComplexFunctional_ofReal_im_zero {γ : DeltaSemigroup G} (hγ : IsLoNgPositive γ)
    (φ : realRepSubspace G) :
    (loNgComplexFunctional γ ⟨ofRealCMap φ.1, φ.2⟩).im = 0 := by
  let u : realRepSubspace G := ⟨1, one_mem_realRepSubspace⟩
  let ψ : realRepSubspace G := φ + ‖φ.1‖ • u
  have hψ_nonneg : ∀ g : G, 0 ≤ ψ.1 g := fun g ↦ by
    simp only [Submodule.coe_add, Submodule.coe_smul, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one, ψ, u]
    have hle := neg_le_of_abs_le (ContinuousMap.norm_coe_le_norm φ.1 g)
    linarith
  have hu_nonneg : ∀ g : G, 0 ≤ (‖φ.1‖ • u).1 g := fun g ↦ by
    simp only [Submodule.coe_smul, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one, u]
    exact norm_nonneg _
  have him1 := (loNgComplexFunctional_nonneg hγ ⟨ofRealCMap ψ.1, ψ.2⟩
    (fun g ↦ ⟨by simp [ofRealCMap], by simpa [ofRealCMap] using hψ_nonneg g⟩)).1
  have him2 := (loNgComplexFunctional_nonneg hγ ⟨ofRealCMap (‖φ.1‖ • u).1, (‖φ.1‖ • u).2⟩
    (fun g ↦ ⟨by simp [ofRealCMap], by simpa [ofRealCMap] using hu_nonneg g⟩)).1
  have hdecomp : (⟨ofRealCMap ψ.1, ψ.2⟩ : TauCeti.representativeSubmodule ℂ G) =
      ⟨ofRealCMap φ.1, φ.2⟩ + ⟨ofRealCMap (‖φ.1‖ • u).1, (‖φ.1‖ • u).2⟩ := by
    ext g; simp [ofRealCMap, ψ]
  rw [hdecomp, loNgComplexFunctional_add hγ, Complex.add_im, him2, add_zero] at him1
  exact him1

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma loNgRealSubspaceMap_one {γ : DeltaSemigroup G} (hγ : IsLoNgPositive γ)
    (hγ₁ : γ (trivialIrrepClass G) = 1) :
    loNgRealSubspaceMap hγ ⟨1, one_mem_realRepSubspace⟩ = 1 := by
  have h1 : (⟨ofRealCMap (1 : C(G, ℝ)), one_mem_realRepSubspace⟩ :
      TauCeti.representativeSubmodule ℂ G) = ⟨1, one_mem_representativeSubmodule⟩ := by
    ext g; simp [ofRealCMap]
  change (loNgComplexFunctional γ ⟨ofRealCMap (1 : C(G, ℝ)), one_mem_realRepSubspace⟩).re = 1
  rw [h1, loNgComplexFunctional_one hγ hγ₁, Complex.one_re]

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma abs_loNgRealSubspaceMap_le_norm {γ : DeltaSemigroup G} (hγ : IsLoNgPositive γ)
    (hγ₁ : γ (trivialIrrepClass G) = 1) (φ : realRepSubspace G) :
    |loNgRealSubspaceMap hγ φ| ≤ ‖φ.1‖ := by
  let u : realRepSubspace G := ⟨1, one_mem_realRepSubspace⟩
  have hupper : loNgRealSubspaceMap hγ φ ≤ ‖φ.1‖ := by
    have hpos : 0 ≤ loNgRealSubspaceMap hγ (‖φ.1‖ • u - φ) :=
      loNgRealSubspaceMap_nonneg hγ _ fun g ↦ by
        simp only [Submodule.coe_sub, Submodule.coe_smul, ContinuousMap.sub_apply,
          ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one, sub_nonneg, u]
        exact le_trans (le_abs_self _) (ContinuousMap.norm_coe_le_norm φ.1 g)
    rw [map_sub, map_smul, smul_eq_mul, loNgRealSubspaceMap_one hγ hγ₁, mul_one] at hpos
    linarith
  have hlower : -‖φ.1‖ ≤ loNgRealSubspaceMap hγ φ := by
    have hpos : 0 ≤ loNgRealSubspaceMap hγ (‖φ.1‖ • u + φ) :=
      loNgRealSubspaceMap_nonneg hγ _ fun g ↦ by
        simp only [Submodule.coe_add, Submodule.coe_smul, ContinuousMap.add_apply,
          ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one, u]
        have hle := neg_le_of_abs_le (ContinuousMap.norm_coe_le_norm φ.1 g)
        linarith
    rw [map_add, map_smul, smul_eq_mul, loNgRealSubspaceMap_one hγ hγ₁, mul_one] at hpos
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma exists_loNgRealCLM {γ : DeltaSemigroup G} (hγ : IsLoNgPositive γ)
    (hγ₁ : γ (trivialIrrepClass G) = 1) :
    ∃ L : C(G, ℝ) →L[ℝ] ℝ,
      (∀ φ : realRepSubspace G, L φ.1 = loNgRealSubspaceMap hγ φ) ∧ ‖L‖ ≤ 1 := by
  let L0 : realRepSubspace G →L[ℝ] ℝ :=
    LinearMap.mkContinuous (loNgRealSubspaceMap hγ) 1 fun φ ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact abs_loNgRealSubspaceMap_le_norm hγ hγ₁ φ
  obtain ⟨L, hL_ext, hL_norm⟩ := exists_extension_norm_eq (realRepSubspace G) L0
  refine ⟨L, hL_ext, ?_⟩
  rw [hL_norm]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private noncomputable def loNgRealCLM {γ : DeltaSemigroup G} (hγ : IsLoNgPositive γ)
    (hγ₁ : γ (trivialIrrepClass G) = 1) : C(G, ℝ) →L[ℝ] ℝ :=
  (exists_loNgRealCLM hγ hγ₁).choose

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma loNgRealCLM_coe {γ : DeltaSemigroup G} (hγ : IsLoNgPositive γ)
    (hγ₁ : γ (trivialIrrepClass G) = 1) (φ : realRepSubspace G) :
    loNgRealCLM hγ hγ₁ φ.1 = loNgRealSubspaceMap hγ φ :=
  (exists_loNgRealCLM hγ hγ₁).choose_spec.1 φ

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma norm_loNgRealCLM_le_one {γ : DeltaSemigroup G} (hγ : IsLoNgPositive γ)
    (hγ₁ : γ (trivialIrrepClass G) = 1) :
    ‖loNgRealCLM hγ hγ₁‖ ≤ 1 :=
  (exists_loNgRealCLM hγ hγ₁).choose_spec.2

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma loNgRealCLM_nonneg {γ : DeltaSemigroup G} (hγ : IsLoNgPositive γ)
    (hγ₁ : γ (trivialIrrepClass G) = 1) (f : C(G, ℝ)) (hf : ∀ g : G, 0 ≤ f g) :
    0 ≤ loNgRealCLM hγ hγ₁ f := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨φ, hφdist, hφmem⟩ := Metric.dense_iff.mp dense_realRepSubspace f (ε / 2) (half_pos hε)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hφdist
  let ψ : realRepSubspace G := ⟨φ, hφmem⟩ + (ε / 2) • ⟨1, one_mem_realRepSubspace⟩
  have hψ_nonneg : ∀ g : G, 0 ≤ ψ.1 g := fun g ↦ by
    change 0 ≤ φ g + (ε / 2) * (1 : C(G, ℝ)) g
    simp only [ContinuousMap.one_apply, mul_one]
    have hle := le_of_abs_le (le_trans (ContinuousMap.norm_coe_le_norm (f - φ) g) hφdist.le)
    have hfg : 0 ≤ f g := hf g
    change f g - φ g ≤ ε / 2 at hle
    linarith
  have hLψ : 0 ≤ loNgRealCLM hγ hγ₁ ψ.1 := by
    rw [loNgRealCLM_coe]
    exact loNgRealSubspaceMap_nonneg hγ ψ hψ_nonneg
  have hψ_eval : loNgRealCLM hγ hγ₁ ψ.1 = loNgRealCLM hγ hγ₁ φ + ε / 2 := by
    rw [loNgRealCLM_coe, map_add, map_smul, smul_eq_mul, loNgRealSubspaceMap_one hγ hγ₁, mul_one,
      ← loNgRealCLM_coe]
  have hdiff : loNgRealCLM hγ hγ₁ φ - loNgRealCLM hγ hγ₁ f ≤ ε / 2 := by
    calc loNgRealCLM hγ hγ₁ φ - loNgRealCLM hγ hγ₁ f
        = loNgRealCLM hγ hγ₁ (φ - f) := (map_sub _ _ _).symm
      _ ≤ ‖loNgRealCLM hγ hγ₁ (φ - f)‖ := Real.le_norm_self _
      _ ≤ ‖loNgRealCLM hγ hγ₁‖ * ‖φ - f‖ := (loNgRealCLM hγ hγ₁).le_opNorm _
      _ ≤ 1 * (ε / 2) := by
          rw [norm_sub_rev]
          exact mul_le_mul (norm_loNgRealCLM_le_one hγ hγ₁) hφdist.le (norm_nonneg _) zero_le_one
      _ = ε / 2 := one_mul _
  linarith

private noncomputable def loNgPositiveLinearMap {γ : DeltaSemigroup G} (hγ : IsLoNgPositive γ)
    (hγ₁ : γ (trivialIrrepClass G) = 1) : C_c(G, ℝ) →ₚ[ℝ] ℝ where
  toFun f := loNgRealCLM hγ hγ₁ f.toContinuousMap
  map_add' f₁ f₂ := map_add (loNgRealCLM hγ hγ₁) f₁.toContinuousMap f₂.toContinuousMap
  map_smul' c f := map_smul (loNgRealCLM hγ hγ₁) c f.toContinuousMap
  monotone' f₁ f₂ hf := by
    rw [← sub_nonneg, ← map_sub]
    exact loNgRealCLM_nonneg hγ hγ₁ _ fun g ↦ sub_nonneg.mpr (hf g)

private noncomputable def loNgRieszMeasure {γ : DeltaSemigroup G} (hγ : IsLoNgPositive γ)
    (hγ₁ : γ (trivialIrrepClass G) = 1) : RegularProbabilityMeasure G where
  toMeasure := RealRMK.rieszMeasure (loNgPositiveLinearMap hγ hγ₁)
  isProbabilityMeasure := by
    refine ⟨?_⟩
    let oneC : C_c(G, ℝ) := ⟨1, HasCompactSupport.of_compactSpace _⟩
    have hint := RealRMK.integral_rieszMeasure (loNgPositiveLinearMap hγ hγ₁) oneC
    have heval : loNgPositiveLinearMap hγ hγ₁ oneC = 1 := by
      change loNgRealCLM hγ hγ₁ (⟨1, one_mem_realRepSubspace⟩ : realRepSubspace G).1 = 1
      rw [loNgRealCLM_coe, loNgRealSubspaceMap_one hγ hγ₁]
    rw [heval] at hint
    have huniv : (RealRMK.rieszMeasure (loNgPositiveLinearMap hγ hγ₁)).real Set.univ = 1 := by
      simpa [oneC, measureReal_def] using hint
    rw [measureReal_def] at huniv
    exact (ENNReal.toReal_eq_one_iff _).mp huniv
  regular := RealRMK.regular_rieszMeasure (loNgPositiveLinearMap hγ hγ₁)

private lemma integral_loNgRieszMeasure_of_mem_representativeSubmodule
    {γ : DeltaSemigroup G} (hγ : IsLoNgPositive γ) (hγ₁ : γ (trivialIrrepClass G) = 1)
    (ψ : TauCeti.representativeSubmodule ℂ G) :
    ∫ g : G, ψ.1 g ∂(loNgRieszMeasure hγ hγ₁).toMeasure = loNgComplexFunctional γ ψ := by
  let ν := loNgRieszMeasure hγ hγ₁
  have hreal : ∀ φ : realRepSubspace G,
      ∫ g : G, φ.1 g ∂ν.toMeasure = loNgRealSubspaceMap hγ φ := fun φ ↦
    (RealRMK.integral_rieszMeasure (loNgPositiveLinearMap hγ hγ₁)
      ⟨φ.1, HasCompactSupport.of_compactSpace _⟩).trans (loNgRealCLM_coe hγ hγ₁ φ)
  have hstar : star ψ.1 ∈ TauCeti.representativeSubmodule ℂ G :=
    TauCeti.mem_representativeStarSubalgebra_iff.mp
      (star_mem (TauCeti.mem_representativeStarSubalgebra_iff.mpr ψ.2))
  let reF : C(G, ℝ) := ⟨fun g ↦ (ψ.1 g).re, Complex.continuous_re.comp ψ.1.continuous⟩
  let imF : C(G, ℝ) := ⟨fun g ↦ (ψ.1 g).im, Complex.continuous_im.comp ψ.1.continuous⟩
  have hre_mem : reF ∈ realRepSubspace G := by
    change ofRealCMap reF ∈ TauCeti.representativeSubmodule ℂ G
    have heq : ofRealCMap reF = ((2 : ℂ)⁻¹) • (ψ.1 + star ψ.1) := by
      ext g
      simp only [ofRealCMap, ContinuousMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.star_apply, smul_eq_mul,
        RCLike.star_def, reF]
      apply Complex.ext
      · simp
        ring
      · simp
    rw [heq]
    exact (TauCeti.representativeSubmodule ℂ G).smul_mem _
      ((TauCeti.representativeSubmodule ℂ G).add_mem ψ.2 hstar)
  have him_mem : imF ∈ realRepSubspace G := by
    change ofRealCMap imF ∈ TauCeti.representativeSubmodule ℂ G
    have heq : ofRealCMap imF = (-Complex.I * (2 : ℂ)⁻¹) • (ψ.1 - star ψ.1) := by
      ext g
      simp only [ofRealCMap, ContinuousMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.star_apply, smul_eq_mul,
        RCLike.star_def, imF]
      apply Complex.ext
      · simp
        ring
      · simp
    rw [heq]
    exact (TauCeti.representativeSubmodule ℂ G).smul_mem _
      ((TauCeti.representativeSubmodule ℂ G).sub_mem ψ.2 hstar)
  have hdecomp : ψ = ⟨ofRealCMap reF, hre_mem⟩ + Complex.I • ⟨ofRealCMap imF, him_mem⟩ := by
    ext g
    simp only [Submodule.coe_add, Submodule.coe_smul, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, ofRealCMap, ContinuousMap.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, smul_eq_mul, reF, imF]
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im (ψ.1 g)).symm
  have hint_ψ : Integrable ψ.1 ν.toMeasure :=
    ψ.1.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_re : (∫ g : G, ψ.1 g ∂ν.toMeasure).re = ∫ g : G, reF g ∂ν.toMeasure := by
    simpa [reF] using (Complex.reCLM.integral_comp_comm hint_ψ (μ := ν.toMeasure)).symm
  have hint_im : (∫ g : G, ψ.1 g ∂ν.toMeasure).im = ∫ g : G, imF g ∂ν.toMeasure := by
    simpa [imF] using (Complex.imCLM.integral_comp_comm hint_ψ (μ := ν.toMeasure)).symm
  have hre_ofReal : loNgComplexFunctional γ ⟨ofRealCMap reF, hre_mem⟩ =
      (loNgRealSubspaceMap hγ ⟨reF, hre_mem⟩ : ℂ) :=
    Complex.ext rfl (loNgComplexFunctional_ofReal_im_zero hγ ⟨reF, hre_mem⟩)
  have him_ofReal : loNgComplexFunctional γ ⟨ofRealCMap imF, him_mem⟩ =
      (loNgRealSubspaceMap hγ ⟨imF, him_mem⟩ : ℂ) :=
    Complex.ext rfl (loNgComplexFunctional_ofReal_im_zero hγ ⟨imF, him_mem⟩)
  have hL : loNgComplexFunctional γ ψ =
      (loNgRealSubspaceMap hγ ⟨reF, hre_mem⟩ : ℂ) +
        Complex.I * (loNgRealSubspaceMap hγ ⟨imF, him_mem⟩ : ℂ) := by
    conv_lhs => rw [hdecomp]
    rw [loNgComplexFunctional_add hγ, loNgComplexFunctional_smul hγ, hre_ofReal, him_ofReal]
  apply Complex.ext
  · rw [hint_re, hreal ⟨reF, hre_mem⟩, hL]
    simp
  · rw [hint_im, hreal ⟨imF, him_mem⟩, hL]
    simp

/-- Pushforward of a regular probability measure `ν` along group inversion `g ↦ g⁻¹`, constructed
via Riesz–Markov–Kakutani representation. -/
noncomputable def invRegularProbabilityMeasure (ν : RegularProbabilityMeasure G) :
    RegularProbabilityMeasure G :=
  let Λ : C_c(G, ℝ) →ₚ[ℝ] ℝ :=
    { toFun f := ∫ g : G, f.toContinuousMap g⁻¹ ∂ν.toMeasure
      map_add' f₁ f₂ := integral_add
        ((f₁.toContinuousMap.continuous.comp continuous_inv).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((f₂.toContinuousMap.continuous.comp continuous_inv).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      map_smul' c f := integral_const_mul c _
      monotone' f₁ f₂ hf := integral_mono
        ((f₁.toContinuousMap.continuous.comp continuous_inv).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((f₂.toContinuousMap.continuous.comp continuous_inv).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun g ↦ hf g⁻¹ }
  { toMeasure := RealRMK.rieszMeasure Λ
    isProbabilityMeasure := by
      refine ⟨?_⟩
      let oneC : C_c(G, ℝ) := ⟨1, HasCompactSupport.of_compactSpace _⟩
      have hint := RealRMK.integral_rieszMeasure Λ oneC
      have heval : Λ oneC = 1 := by
        change ∫ _ : G, (1 : ℝ) ∂ν.toMeasure = 1
        simp
      rw [heval] at hint
      have huniv : (RealRMK.rieszMeasure Λ).real Set.univ = 1 := by
        simpa [oneC, measureReal_def] using hint
      rw [measureReal_def] at huniv
      exact (ENNReal.toReal_eq_one_iff _).mp huniv
    regular := RealRMK.regular_rieszMeasure Λ }

theorem integral_invRegularProbabilityMeasure (ν : RegularProbabilityMeasure G) (f : C(G, ℝ)) :
    ∫ g : G, f g ∂(invRegularProbabilityMeasure ν).toMeasure =
      ∫ g : G, f g⁻¹ ∂ν.toMeasure :=
  RealRMK.integral_rieszMeasure _ ⟨f, HasCompactSupport.of_compactSpace _⟩

theorem integral_invRegularProbabilityMeasure_complex (ν : RegularProbabilityMeasure G)
    (f : C(G, ℂ)) :
    ∫ g : G, f g ∂(invRegularProbabilityMeasure ν).toMeasure =
      ∫ g : G, f g⁻¹ ∂ν.toMeasure := by
  let fRe : C(G, ℝ) := ⟨fun g ↦ (f g).re, Complex.continuous_re.comp f.continuous⟩
  let fIm : C(G, ℝ) := ⟨fun g ↦ (f g).im, Complex.continuous_im.comp f.continuous⟩
  have hf_int : ∀ ρ : RegularProbabilityMeasure G, Integrable f ρ.toMeasure := fun ρ ↦
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfinv_int : Integrable (fun g : G ↦ f g⁻¹) ν.toMeasure :=
    (f.continuous.comp continuous_inv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply Complex.ext
  · have h1 := (Complex.reCLM.integral_comp_comm (hf_int (invRegularProbabilityMeasure ν))).symm
    have h2 := (Complex.reCLM.integral_comp_comm hfinv_int).symm
    change (∫ g : G, f g ∂(invRegularProbabilityMeasure ν).toMeasure).re =
      ∫ g : G, fRe g ∂(invRegularProbabilityMeasure ν).toMeasure at h1
    change (∫ g : G, f g⁻¹ ∂ν.toMeasure).re = ∫ g : G, fRe g⁻¹ ∂ν.toMeasure at h2
    rw [h1, h2]
    exact integral_invRegularProbabilityMeasure ν fRe
  · have h1 := (Complex.imCLM.integral_comp_comm (hf_int (invRegularProbabilityMeasure ν))).symm
    have h2 := (Complex.imCLM.integral_comp_comm hfinv_int).symm
    change (∫ g : G, f g ∂(invRegularProbabilityMeasure ν).toMeasure).im =
      ∫ g : G, fIm g ∂(invRegularProbabilityMeasure ν).toMeasure at h1
    change (∫ g : G, f g⁻¹ ∂ν.toMeasure).im = ∫ g : G, fIm g⁻¹ ∂ν.toMeasure at h2
    rw [h1, h2]
    exact integral_invRegularProbabilityMeasure ν fIm

private lemma fourierTransform_invRegularProbabilityMeasure (ν : RegularProbabilityMeasure G) :
    fourierTransform (invRegularProbabilityMeasure ν) =
      fun π ↦ (fourierTransform ν π)ᴴ := by
  funext π
  ext j k
  rw [fourierTransform_entry, Matrix.conjTranspose_apply, fourierTransform_entry]
  let e := (TauCeti.IrrepClass.model π).basis
  let f : C(G, ℂ) := ⟨fun g ↦ ⟪(TauCeti.IrrepClass.model π).rep g (e j), e k⟫_ℂ,
    ((TauCeti.IrrepClass.model π).continuous_rep.clm_apply continuous_const).inner continuous_const⟩
  change ∫ g : G, f g ∂(invRegularProbabilityMeasure ν).toMeasure =
    star (∫ g : G, ⟪(TauCeti.IrrepClass.model π).rep g (e k), e j⟫_ℂ ∂ν.toMeasure)
  rw [integral_invRegularProbabilityMeasure_complex, RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  change ⟪(TauCeti.IrrepClass.model π).rep g⁻¹ (e j), e k⟫_ℂ =
    (starRingEnd ℂ) ⟪(TauCeti.IrrepClass.model π).rep g (e k), e j⟫_ℂ
  rw [← (TauCeti.IrrepClass.model π).isUnitary.adjoint_eq_inv g,
    ContinuousLinearMap.adjoint_inner_left, ← RCLike.star_def]
  exact (inner_conj_symm _ _).symm

private noncomputable def singleDelta (π : TauCeti.IrrepClass ℂ G)
    (A : Matrix (Fin (TauCeti.IrrepClass.model π).dim)
      (Fin (TauCeti.IrrepClass.model π).dim) ℂ) : DeltaSemigroup G :=
  fun π' ↦ by
    classical
    exact if hπ : π' = π then hπ ▸ A else 0

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
@[simp]
private lemma singleDelta_apply_self (π : TauCeti.IrrepClass ℂ G)
    (A : Matrix (Fin (TauCeti.IrrepClass.model π).dim)
      (Fin (TauCeti.IrrepClass.model π).dim) ℂ) :
    singleDelta π A π = A := by
  simp [singleDelta]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma fourierSynthesisMatrix_singleton_mem_representativeSubmodule
    (π : TauCeti.IrrepClass ℂ G) (A : Matrix (Fin (TauCeti.IrrepClass.model π).dim)
      (Fin (TauCeti.IrrepClass.model π).dim) ℂ) :
    fourierSynthesisMatrix {π} (singleDelta π A) ∈ TauCeti.representativeSubmodule ℂ G := by
  classical
  let m := TauCeti.IrrepClass.model π
  let e := EuclideanSpace.basisFun (Fin m.dim) ℂ
  have hcoeff : ∀ j k : Fin m.dim,
      (⟨fun g ↦ repMatrix π g j k, by
        have hfun : (fun g ↦ repMatrix π g j k) = fun g ↦ ⟪e j, m.rep g (e k)⟫_ℂ := by
          ext g; exact repMatrix_apply π g j k
        rw [hfun]
        exact continuous_const.inner (m.continuous_rep.clm_apply continuous_const)⟩ : C(G, ℂ)) ∈
        TauCeti.representativeSubmodule ℂ G := fun j k ↦ by
    have heq : (⟨fun g ↦ repMatrix π g j k, by
        have hfun : (fun g ↦ repMatrix π g j k) = fun g ↦ ⟪e j, m.rep g (e k)⟫_ℂ := by
          ext g; exact repMatrix_apply π g j k
        rw [hfun]
        exact continuous_const.inner (m.continuous_rep.clm_apply continuous_const)⟩ : C(G, ℂ)) =
        star (ContRepresentation.matrixCoeff m.rep m.continuous_rep (e k) (e j)) := by
      ext g
      simp only [ContinuousMap.coe_mk, ContinuousMap.star_apply,
        ContRepresentation.matrixCoeff_apply, repMatrix_apply, RCLike.star_def, m, e]
      exact (inner_conj_symm _ _).symm
    rw [heq]
    exact TauCeti.mem_representativeStarSubalgebra_iff.mp
      (star_mem (TauCeti.mem_representativeStarSubalgebra_iff.mpr
        (TauCeti.matrixCoeff_mem_representativeSubmodule m.rep m.continuous_rep (e k) (e j))))
  have hsum : fourierSynthesisMatrix {π} (singleDelta π A) =
      (m.dim : ℂ) • ∑ j : Fin m.dim, ∑ k : Fin m.dim,
        A k j • (⟨fun g ↦ repMatrix π g j k, by
          have hfun : (fun g ↦ repMatrix π g j k) = fun g ↦ ⟪e j, m.rep g (e k)⟫_ℂ := by
            ext g; exact repMatrix_apply π g j k
          rw [hfun]
          exact continuous_const.inner
            (m.continuous_rep.clm_apply continuous_const)⟩ : C(G, ℂ)) := by
    ext g
    simp [fourierSynthesisMatrix_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Finset.mul_sum, mul_comm, m]
  rw [hsum]
  exact (TauCeti.representativeSubmodule ℂ G).smul_mem _
    (Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun k _ ↦
      (TauCeti.representativeSubmodule ℂ G).smul_mem _ (hcoeff j k))

end RieszReconstruction

section MainCriterion

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **The Lo–Ng Criterion (Existence)**: for any compact Hausdorff topological group `G` and
compatible mapping `γ : DeltaSemigroup G`, `γ = fourierTransform μ` for some regular probability
measure `μ : RegularProbabilityMeasure G` if and only if `γ` is Lo–Ng positive and
`γ (trivialIrrepClass G) = 1`. -/
theorem exists_fourierTransform_eq_iff_isLoNgPositive (γ : DeltaSemigroup G) :
    (IsLoNgPositive γ ∧ γ (trivialIrrepClass G) = 1) ↔
      ∃ μ : RegularProbabilityMeasure G, fourierTransform μ = γ := by
  constructor
  · rintro ⟨hγ, hγ₁⟩
    let ν := loNgRieszMeasure hγ hγ₁
    refine ⟨invRegularProbabilityMeasure ν, ?_⟩
    rw [fourierTransform_invRegularProbabilityMeasure]
    funext π
    have hconj : (fourierTransform ν π)ᴴ = γ π := by
      ext j k
      let m := TauCeti.IrrepClass.model π
      let E : Matrix (Fin m.dim) (Fin m.dim) ℂ := Matrix.single k j 1
      have hmem := fourierSynthesisMatrix_singleton_mem_representativeSubmodule π E
      have hint := integral_loNgRieszMeasure_of_mem_representativeSubmodule hγ hγ₁
        ⟨fourierSynthesisMatrix {π} (singleDelta π E), hmem⟩
      rw [integral_fourierSynthesisMatrix,
        loNgComplexFunctional_fourierSynthesisMatrix hγ, loNgRawPairing,
        Finset.sum_singleton, Finset.sum_singleton, singleDelta_apply_self] at hint
      have hd0 : (m.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.dim_pos.ne'
      have htr : ((fourierTransform ν π)ᴴ * E).trace = (γ π * E).trace :=
        mul_left_cancel₀ hd0 hint
      have htr_lhs : ((fourierTransform ν π)ᴴ * E).trace = (fourierTransform ν π)ᴴ j k := by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, E, Matrix.single_apply, ite_and,
          Finset.sum_ite_eq]
      have htr_rhs : (γ π * E).trace = γ π j k := by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, E, Matrix.single_apply, ite_and,
          Finset.sum_ite_eq]
      rw [htr_lhs, htr_rhs] at htr
      exact htr
    exact hconj
  · rintro ⟨μ, rfl⟩
    exact ⟨isLoNgPositive_fourierTransform μ, fourierTransform_trivialIrrepClass μ⟩

/-- **The Lo–Ng Criterion (Existence and Uniqueness)**: if `γ` is Lo–Ng positive and
`γ (trivialIrrepClass G) = 1`, there is a unique regular probability measure `μ` with
`fourierTransform μ = γ`. -/
theorem existsUnique_fourierTransform_eq_of_isLoNgPositive {γ : DeltaSemigroup G}
    (hγ : IsLoNgPositive γ) (hγ₁ : γ (trivialIrrepClass G) = 1) :
    ∃! μ : RegularProbabilityMeasure G, fourierTransform μ = γ := by
  obtain ⟨μ, hμ⟩ := (exists_fourierTransform_eq_iff_isLoNgPositive γ).mp ⟨hγ, hγ₁⟩
  exact ⟨μ, hμ, fun ν hν ↦ fourierTransform_injective (hν.trans hμ.symm)⟩

end MainCriterion

section SequentialCriterion

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Central trigonometric synthesis kernel `k_n(g) = ∑ π ∈ S_n, z^{(n)}_π * d_π * tr(π(g))`
associated with a sequence of finite sets `S : ℕ → Finset (TauCeti.IrrepClass ℂ G)` and scalar
weights `z : ℕ → TauCeti.IrrepClass ℂ G → ℂ`. -/
noncomputable def centralTrigKernel (S : ℕ → Finset (TauCeti.IrrepClass ℂ G))
    (z : ℕ → TauCeti.IrrepClass ℂ G → ℂ) (n : ℕ) : C(G, ℂ) :=
  fourierSynthesisMatrix (S n) (fun π ↦ z n π • (1 : Matrix _ _ ℂ))

omit [T2Space G] in
variable (G) in
/-- A sequence `(S, z)` forms a **central trigonometric approximate identity** if the kernels
`k_n(g) = ∑ π ∈ S_n, z^{(n)}_π * d_π * tr(π(g))` are real and nonnegative everywhere on `G`,
have Haar integral `1`, and concentrate outside every neighborhood `U ∈ 𝓝 (1 : G)`. -/
def IsCentralTrigApproxId
    (S : ℕ → Finset (TauCeti.IrrepClass ℂ G))
    (z : ℕ → TauCeti.IrrepClass ℂ G → ℂ) : Prop :=
  (∀ n : ℕ, ∀ g : G,
    (centralTrigKernel S z n g).im = 0 ∧ 0 ≤ (centralTrigKernel S z n g).re) ∧
  (∀ n : ℕ, ∫ g : G, centralTrigKernel S z n g ∂Measure.haarProbMeasure G = 1) ∧
  (∀ U : Set G, U ∈ 𝓝 (1 : G) →
    Tendsto (fun n ↦ ∫ g in Uᶜ, (centralTrigKernel S z n g).re ∂Measure.haarProbMeasure G)
      atTop (𝓝 0))

omit [T2Space G] in
private lemma integral_repMatrix_mul_repMatrix_inv_haar
    [DecidableEq (TauCeti.IrrepClass ℂ G)]
    (π σ : TauCeti.IrrepClass ℂ G)
    (j k : Fin (TauCeti.IrrepClass.model π).dim)
    (a b : Fin (TauCeti.IrrepClass.model σ).dim) :
    ∫ g : G, repMatrix π g j k * repMatrix σ g⁻¹ a b ∂Measure.haarProbMeasure G =
      if h : π = σ then
        ((TauCeti.IrrepClass.model π).dim : ℂ)⁻¹ *
          (if j = h ▸ b then 1 else 0) * (if k = h ▸ a then 1 else 0)
      else 0 := by
  have hhaar : TauCeti.haarProb G = Measure.haarProbMeasure G :=
    Measure.eq_haarProbMeasure_of_isMulLeftInvariant (TauCeti.haarProb G)
  rw [← hhaar]
  let mπ := TauCeti.IrrepClass.model π
  let mσ := TauCeti.IrrepClass.model σ
  let eπ := EuclideanSpace.basisFun (Fin mπ.dim) ℂ
  let eσ := EuclideanSpace.basisFun (Fin mσ.dim) ℂ
  have hinv_entry : ∀ g : G, repMatrix σ g⁻¹ a b =
      ContRepresentation.matrixCoeff mσ.rep mσ.continuous_rep (eσ a) (eσ b) g := fun g ↦ by
    rw [repMatrix_apply, ContRepresentation.matrixCoeff_apply,
      ← mσ.isUnitary.adjoint_eq_inv g]
    exact ContinuousLinearMap.adjoint_inner_right (mσ.rep g) (eσ a) (eσ b)
  have h_inner :
      ⟪ContRepresentation.matrixCoeffLp mπ.rep mπ.continuous_rep (eπ k) (eπ j),
        ContRepresentation.matrixCoeffLp mσ.rep mσ.continuous_rep (eσ a) (eσ b)⟫_ℂ =
      ∫ g : G, repMatrix π g j k * repMatrix σ g⁻¹ a b ∂TauCeti.haarProb G := by
    rw [ContRepresentation.inner_matrixCoeffLp]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    dsimp only
    rw [hinv_entry]
    simp only [ContRepresentation.matrixCoeff_apply, repMatrix_apply]
    dsimp only [mπ, mσ, eπ, eσ]
    rw [mul_comm]
    refine congrArg₂ (· * ·) ?_ rfl
    exact inner_conj_symm (𝕜 := ℂ)
      (EuclideanSpace.basisFun (Fin (TauCeti.IrrepClass.model π).dim) ℂ j)
      ((TauCeti.IrrepClass.model π).rep g
        (EuclideanSpace.basisFun (Fin (TauCeti.IrrepClass.model π).dim) ℂ k))
  rw [← h_inner]
  by_cases hπσ : π = σ
  · subst hπσ
    dsimp only [mπ, mσ, eπ, eσ]
    simp only [↓reduceDIte]
    rw [ContRepresentation.schur_orthogonality_basis (TauCeti.IrrepClass.model π).rep
      (TauCeti.IrrepClass.model π).continuous_rep
      (TauCeti.IrrepClass.model π).isUnitary (TauCeti.IrrepClass.model π).isIrreducible
      (EuclideanSpace.basisFun (Fin (TauCeti.IrrepClass.model π).dim) ℂ) j k b a]
    by_cases hjb : j = b <;> by_cases hka : k = a <;> simp [hjb, hka]
  · simp only [hπσ, ↓reduceDIte]
    exact ContRepresentation.schur_orthogonality mπ.rep mπ.continuous_rep mσ.rep mσ.continuous_rep
      mσ.isUnitary mπ.isIrreducible mσ.isIrreducible
      ((TauCeti.isIrrepSkeleton_model ℂ G).pairwise_isEmpty_equiv hπσ)
      (eπ k) (eπ j) (eσ a) (eσ b)

omit [T2Space G] in
/-- **Schur orthogonality pairing identity**: for any compatible map `γ : DeltaSemigroup G`
and finite trigonometric polynomial `f = fourierSynthesisMatrix Ω B`, integrating `f(g⁻¹)` against
`h_n(g) = ∑ π ∈ S, z_π * d_π * tr(π(g) * γ(π))` over normalized Haar measure isolates the exact
partial sum `∑ π ∈ Ω ∩ S, z_π * d_π * tr(γ(π) * B(π))`. -/
theorem integral_fourierSynthesisMatrix_inv_mul_trigSum
    (γ : DeltaSemigroup G)
    (Ω : Finset (TauCeti.IrrepClass ℂ G)) (B : DeltaSemigroup G)
    (S : Finset (TauCeti.IrrepClass ℂ G)) (z : TauCeti.IrrepClass ℂ G → ℂ) :
    let _ := Classical.decEq (TauCeti.IrrepClass ℂ G)
    ∫ g : G, fourierSynthesisMatrix Ω B g⁻¹ *
        (∑ π ∈ S, z π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
          (repMatrix π g * γ π).trace) ∂Measure.haarProbMeasure G =
      ∑ π ∈ Ω with π ∈ S,
        z π * ((TauCeti.IrrepClass.model π).dim : ℂ) * (γ π * B π).trace := by
  let _ := Classical.decEq (TauCeti.IrrepClass ℂ G)
  have hintegrand : ∀ g : G,
      fourierSynthesisMatrix Ω B g⁻¹ *
        (∑ π ∈ S, z π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
          (repMatrix π g * γ π).trace) =
      ∑ σ ∈ Ω, ∑ π ∈ S,
        ((TauCeti.IrrepClass.model σ).dim : ℂ) * z π *
          ((TauCeti.IrrepClass.model π).dim : ℂ) *
          ∑ j : Fin (TauCeti.IrrepClass.model σ).dim,
          ∑ k : Fin (TauCeti.IrrepClass.model σ).dim,
          ∑ a : Fin (TauCeti.IrrepClass.model π).dim,
          ∑ b : Fin (TauCeti.IrrepClass.model π).dim,
            (B σ k j * γ π b a) * (repMatrix π g a b * repMatrix σ g⁻¹ j k) := fun g ↦ by
    rw [fourierSynthesisMatrix_apply, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun π _ ↦ ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      rw [Finset.sum_comm]
      arg 2; ext b
      rw [Finset.sum_comm]
      arg 2; ext j
      rw [Finset.sum_comm]
    conv_lhs =>
      rw [Finset.sum_comm]
      arg 2; ext j
      rw [Finset.sum_comm]
      arg 2; ext k
      rw [Finset.sum_comm]
    repeat' refine Finset.sum_congr rfl fun _ _ ↦ ?_
    ring
  have hint_term : ∀ (σ π : TauCeti.IrrepClass ℂ G)
      (j k : Fin (TauCeti.IrrepClass.model σ).dim)
      (a b : Fin (TauCeti.IrrepClass.model π).dim),
      Integrable (fun g : G ↦ repMatrix π g a b * repMatrix σ g⁻¹ j k)
        (Measure.haarProbMeasure G) := fun σ π j k a b ↦ by
    have hcont : Continuous fun g : G ↦ repMatrix π g a b * repMatrix σ g⁻¹ j k := by
      have h1 : Continuous fun g : G ↦ repMatrix π g a b := by
        have hfun : (fun g : G ↦ repMatrix π g a b) = fun g ↦
            ⟪EuclideanSpace.basisFun (Fin (TauCeti.IrrepClass.model π).dim) ℂ a,
              (TauCeti.IrrepClass.model π).rep g
                (EuclideanSpace.basisFun (Fin (TauCeti.IrrepClass.model π).dim) ℂ b)⟫_ℂ := by
          ext g; exact repMatrix_apply π g a b
        rw [hfun]
        exact continuous_const.inner
          ((TauCeti.IrrepClass.model π).continuous_rep.clm_apply continuous_const)
      have h2 : Continuous fun g : G ↦ repMatrix σ g⁻¹ j k := by
        have hfun : (fun g : G ↦ repMatrix σ g⁻¹ j k) = fun g ↦
            ⟪EuclideanSpace.basisFun (Fin (TauCeti.IrrepClass.model σ).dim) ℂ j,
              (TauCeti.IrrepClass.model σ).rep g⁻¹
                (EuclideanSpace.basisFun (Fin (TauCeti.IrrepClass.model σ).dim) ℂ k)⟫_ℂ := by
          ext g; exact repMatrix_apply σ g⁻¹ j k
        rw [hfun]
        exact continuous_const.inner
          (((TauCeti.IrrepClass.model σ).continuous_rep.comp continuous_inv).clm_apply
            continuous_const)
      exact h1.mul h2
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hintegrand]
  rw [integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun π _ ↦
    (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
        (hint_term σ π j k a b).const_mul _).const_mul _,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_finsetSum _ fun π _ ↦
    (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
        (hint_term σ π j k a b).const_mul _).const_mul _]
  have hinner_sum : ∀ π ∈ S,
      ∫ g : G, ((TauCeti.IrrepClass.model σ).dim : ℂ) * z π *
        ((TauCeti.IrrepClass.model π).dim : ℂ) *
        ∑ j, ∑ k, ∑ a, ∑ b, (B σ k j * γ π b a) * (repMatrix π g a b * repMatrix σ g⁻¹ j k)
        ∂Measure.haarProbMeasure G =
      if π = σ then z σ * ((TauCeti.IrrepClass.model σ).dim : ℂ) * (γ σ * B σ).trace
      else 0 := fun π _ ↦ by
    rw [integral_const_mul,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          (hint_term σ π j k a b).const_mul _]
    simp_rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun a _ ↦
        integrable_finsetSum _ fun b _ ↦ (hint_term σ π _ k a b).const_mul _,
      integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
        (hint_term σ π _ _ a b).const_mul _,
      integral_finsetSum _ fun b _ ↦ (hint_term σ π _ _ _ b).const_mul _,
      integral_const_mul, integral_repMatrix_mul_repMatrix_inv_haar]
    by_cases hπσ : π = σ
    · subst hπσ
      simp only [↓reduceDIte, ↓reduceIte]
      have hd0 : ((TauCeti.IrrepClass.model π).dim : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (TauCeti.IrrepClass.model π).dim_pos.ne'
      have hcollapse :
          ∑ j : Fin (TauCeti.IrrepClass.model π).dim,
          ∑ k : Fin (TauCeti.IrrepClass.model π).dim,
          ∑ a : Fin (TauCeti.IrrepClass.model π).dim,
          ∑ b : Fin (TauCeti.IrrepClass.model π).dim,
            (B π k j * γ π b a) *
              (((TauCeti.IrrepClass.model π).dim : ℂ)⁻¹ *
                (if a = k then 1 else 0) * (if b = j then 1 else 0)) =
          ((TauCeti.IrrepClass.model π).dim : ℂ)⁻¹ * (γ π * B π).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single k (fun a _ hak ↦ by simp [hak])
            (fun hk ↦ absurd (Finset.mem_univ k) hk),
          Finset.sum_eq_single j (fun b _ hbj ↦ by simp [hbj])
            (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        simp only [↓reduceIte, mul_one]
        ring
      rw [show (∑ x : Fin (TauCeti.IrrepClass.model π).dim,
          ∑ x_1 : Fin (TauCeti.IrrepClass.model π).dim,
          ∑ x_2 : Fin (TauCeti.IrrepClass.model π).dim,
          ∑ x_3 : Fin (TauCeti.IrrepClass.model π).dim,
            B π x_1 x * γ π x_3 x_2 *
              (((TauCeti.IrrepClass.model π).dim : ℂ)⁻¹ *
                (if x_2 = x_1 then 1 else 0) * (if x_3 = x then 1 else 0))) =
          ((TauCeti.IrrepClass.model π).dim : ℂ)⁻¹ * (γ π * B π).trace from hcollapse]
      calc ((TauCeti.IrrepClass.model π).dim : ℂ) * z π *
            ((TauCeti.IrrepClass.model π).dim : ℂ) *
            (((TauCeti.IrrepClass.model π).dim : ℂ)⁻¹ * (γ π * B π).trace)
          = z π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
              (((TauCeti.IrrepClass.model π).dim : ℂ) *
                ((TauCeti.IrrepClass.model π).dim : ℂ)⁻¹) * (γ π * B π).trace := by ring
        _ = z π * ((TauCeti.IrrepClass.model π).dim : ℂ) * (γ π * B π).trace := by
            rw [mul_inv_cancel₀ hd0, mul_one]
    · simp [hπσ]
  rw [Finset.sum_congr rfl hinner_sum]
  by_cases hσS : σ ∈ S
  · rw [Finset.sum_eq_single σ (fun π _ hπσ ↦ by simp [hπσ]) (fun h ↦ absurd hσS h)]
    simp [hσS]
  · rw [Finset.sum_eq_zero (fun π hπ ↦ by simp [show π ≠ σ from fun h ↦ hσS (h ▸ hπ)])]
    simp [hσS]

omit [T2Space G] in
private lemma tendsto_integral_mul_centralTrigKernel
    {S : ℕ → Finset (TauCeti.IrrepClass ℂ G)}
    {z : ℕ → TauCeti.IrrepClass ℂ G → ℂ}
    (happrox : IsCentralTrigApproxId G S z) (φ : C(G, ℂ)) :
    Tendsto (fun n ↦ ∫ g : G, φ g * centralTrigKernel S z n g ∂Measure.haarProbMeasure G)
      atTop (𝓝 (φ 1)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let μ := Measure.haarProbMeasure G
  let U : Set G := {g : G | ‖φ g - φ 1‖ < ε / 2}
  have hUo : IsOpen U := isOpen_lt (φ.continuous.sub continuous_const).norm continuous_const
  have hU1 : (1 : G) ∈ U := by simp [U, hε]
  have hU_nhds : U ∈ 𝓝 (1 : G) := hUo.mem_nhds hU1
  let M : ℝ := 2 * ‖φ‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (happrox.2.2 U hU_nhds) (ε / (2 * M)) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hk_real : ∀ g : G, centralTrigKernel S z n g = ((centralTrigKernel S z n g).re : ℂ) :=
    fun g ↦ Complex.ext rfl (happrox.1 n g).1
  have hk_nonneg : ∀ g : G, 0 ≤ (centralTrigKernel S z n g).re := fun g ↦ (happrox.1 n g).2
  have hk_int : ∫ g : G, (centralTrigKernel S z n g).re ∂μ = 1 := by
    have h1 := congrArg Complex.re (happrox.2.1 n)
    have hcomm := (Complex.reCLM.integral_comp_comm
      ((centralTrigKernel S z n).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (μ := μ)).symm
    change (∫ g : G, centralTrigKernel S z n g ∂μ).re =
      ∫ g : G, (centralTrigKernel S z n g).re ∂μ at hcomm
    rw [← hcomm, h1, Complex.one_re]
  have hsub_int : ∫ g : G, φ g * centralTrigKernel S z n g ∂μ - φ 1 =
      ∫ g : G, (φ g - φ 1) * centralTrigKernel S z n g ∂μ := by
    have hint1 : Integrable (fun g : G ↦ φ g * centralTrigKernel S z n g) μ :=
      (φ.continuous.mul (centralTrigKernel S z n).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun g : G ↦ φ 1 * centralTrigKernel S z n g) μ :=
      (continuous_const.mul (centralTrigKernel S z n).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : ∫ g : G, φ 1 * centralTrigKernel S z n g ∂μ = φ 1 := by
      rw [integral_const_mul, happrox.2.1 n, mul_one]
    conv_lhs => rw [← h2]
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    ring
  rw [dist_eq_norm, hsub_int]
  have hint_diff : Integrable (fun g : G ↦ (φ g - φ 1) * centralTrigKernel S z n g) μ :=
    ((φ.continuous.sub continuous_const).mul
      (centralTrigKernel S z n).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_add_compl hUo.measurableSet hint_diff]
  have hnorm_U : ‖∫ g in U, (φ g - φ 1) * centralTrigKernel S z n g ∂μ‖ ≤ ε / 2 := by
    calc ‖∫ g in U, (φ g - φ 1) * centralTrigKernel S z n g ∂μ‖
        ≤ ∫ g in U, ‖(φ g - φ 1) * centralTrigKernel S z n g‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ g in U, (ε / 2) * (centralTrigKernel S z n g).re ∂μ := by
          refine setIntegral_mono_on hint_diff.norm.integrableOn
            (((Complex.continuous_re.comp (centralTrigKernel S z n).continuous).const_mul
              (ε / 2)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).integrableOn
            hUo.measurableSet fun g hg ↦ ?_
          rw [norm_mul, hk_real g, Complex.norm_real, Real.norm_of_nonneg (hk_nonneg g)]
          exact mul_le_mul_of_nonneg_right (le_of_lt hg) (hk_nonneg g)
      _ = (ε / 2) * ∫ g in U, (centralTrigKernel S z n g).re ∂μ := integral_const_mul _ _
      _ ≤ (ε / 2) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← hk_int]
          have hre_int : Integrable (fun g : G ↦ (centralTrigKernel S z n g).re) μ :=
            (Complex.continuous_re.comp
              (centralTrigKernel S z n).continuous).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          exact setIntegral_le_integral hre_int (Eventually.of_forall hk_nonneg)
      _ = ε / 2 := mul_one _
  have hUc_lt : ∫ g in Uᶜ, (centralTrigKernel S z n g).re ∂μ < ε / (2 * M) := by
    have h0 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (setIntegral_nonneg hUo.measurableSet.compl fun g _ ↦ hk_nonneg g)] at h0
    exact h0
  have hnorm_Uc : ‖∫ g in Uᶜ, (φ g - φ 1) * centralTrigKernel S z n g ∂μ‖ < ε / 2 := by
    calc ‖∫ g in Uᶜ, (φ g - φ 1) * centralTrigKernel S z n g ∂μ‖
        ≤ ∫ g in Uᶜ, ‖(φ g - φ 1) * centralTrigKernel S z n g‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ g in Uᶜ, M * (centralTrigKernel S z n g).re ∂μ := by
          refine setIntegral_mono_on hint_diff.norm.integrableOn
            (((Complex.continuous_re.comp (centralTrigKernel S z n).continuous).const_mul
              M).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).integrableOn
            hUo.measurableSet.compl fun g _ ↦ ?_
          rw [norm_mul, hk_real g, Complex.norm_real, Real.norm_of_nonneg (hk_nonneg g)]
          refine mul_le_mul_of_nonneg_right ?_ (hk_nonneg g)
          calc ‖φ g - φ 1‖ ≤ ‖φ g‖ + ‖φ 1‖ := norm_sub_le _ _
            _ ≤ ‖φ‖ + ‖φ‖ := add_le_add (φ.norm_coe_le_norm g) (φ.norm_coe_le_norm 1)
            _ ≤ M := by simp [M]; linarith
      _ = M * ∫ g in Uᶜ, (centralTrigKernel S z n g).re ∂μ := integral_const_mul _ _
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hUc_lt hM
      _ = ε / 2 := by
          calc M * (ε / (2 * M)) = (M * ε) / (M * 2) := by ring
            _ = ε / 2 := mul_div_mul_left ε 2 hM.ne'
  calc ‖(∫ g in U, (φ g - φ 1) * centralTrigKernel S z n g ∂μ) +
        ∫ g in Uᶜ, (φ g - φ 1) * centralTrigKernel S z n g ∂μ‖
      ≤ ‖∫ g in U, (φ g - φ 1) * centralTrigKernel S z n g ∂μ‖ +
          ‖∫ g in Uᶜ, (φ g - φ 1) * centralTrigKernel S z n g ∂μ‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hnorm_U hnorm_Uc
    _ = ε := add_halves ε

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → G → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun g : G ↦ ∑ i ∈ s, f i g := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (l : ι → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Sequential / approximate-identity Lo–Ng Criterion**: if `(S, z)` is a central trigonometric
approximate identity on `G`, `γ (trivialIrrepClass G) = 1`, and for every `n : ℕ` and `g : G` the
partial synthesis `∑ π ∈ S_n, z^{(n)}_π * d_π * tr(π(g) * γ(π))` takes real nonnegative values,
then `γ = fourierTransform μ` for a unique `μ`. -/
theorem existsUnique_fourierTransform_eq_of_forall_nonneg_trigApproxId
    {S : ℕ → Finset (TauCeti.IrrepClass ℂ G)}
    {z : ℕ → TauCeti.IrrepClass ℂ G → ℂ}
    (happrox : IsCentralTrigApproxId G S z)
    {γ : DeltaSemigroup G} (hγ₁ : γ (trivialIrrepClass G) = 1)
    (hseq : ∀ (n : ℕ) (g : G),
      (∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
        (repMatrix π g * γ π).trace).im = 0 ∧
      0 ≤ (∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
        (repMatrix π g * γ π).trace).re) :
    ∃! μ : RegularProbabilityMeasure G, fourierTransform μ = γ := by
  classical
  refine existsUnique_fourierTransform_eq_of_isLoNgPositive (fun Ω B hB g₀ ↦ ?_) hγ₁
  let B₀ : DeltaSemigroup G := fun π ↦ B π * repMatrix π g₀
  have hB₀ : ∀ g : G, (fourierSynthesisMatrix Ω B₀ g).im = 0 ∧
      0 ≤ (fourierSynthesisMatrix Ω B₀ g).re := fun g ↦ by
    have heq : fourierSynthesisMatrix Ω B₀ g = fourierSynthesisMatrix Ω B (g₀ * g) := by
      simp only [fourierSynthesisMatrix_apply, B₀, repMatrix_mul]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      congr 1
      calc (repMatrix π g * (B π * repMatrix π g₀)).trace
          = ((repMatrix π g * B π) * repMatrix π g₀).trace := by rw [mul_assoc]
        _ = (repMatrix π g₀ * (repMatrix π g * B π)).trace := Matrix.trace_mul_comm _ _
        _ = (repMatrix π g₀ * repMatrix π g * B π).trace := by rw [mul_assoc]
    rw [heq]
    exact hB (g₀ * g)
  have htarget_eq :
      (∑ π ∈ Ω, ((TauCeti.IrrepClass.model π).dim : ℂ) *
        (repMatrix π g₀ * γ π * B π).trace) =
      ∑ π ∈ Ω, ((TauCeti.IrrepClass.model π).dim : ℂ) * (γ π * B₀ π).trace := by
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    congr 1
    calc (repMatrix π g₀ * γ π * B π).trace
        = (γ π * B π * repMatrix π g₀).trace := by
          rw [mul_assoc (repMatrix π g₀), Matrix.trace_mul_comm]
      _ = (γ π * B₀ π).trace := by simp [B₀, mul_assoc]
  rw [htarget_eq]
  have hz_lim : ∀ π : TauCeti.IrrepClass ℂ G,
      Tendsto (fun n ↦ if π ∈ S n then z n π else 0) atTop (𝓝 1) := by
    intro π
    let dπ : ℂ := ((TauCeti.IrrepClass.model π).dim : ℂ)
    have hd0 : dπ ≠ 0 := Nat.cast_ne_zero.mpr (TauCeti.IrrepClass.model π).dim_pos.ne'
    let Bπ : DeltaSemigroup G := singleDelta π (dπ⁻¹ • (1 : Matrix _ _ ℂ))
    let φπ : C(G, ℂ) := ⟨fun g ↦ fourierSynthesisMatrix {π} Bπ g⁻¹,
      (fourierSynthesisMatrix {π} Bπ).continuous.comp continuous_inv⟩
    have hφπ1 : φπ 1 = dπ := by
      simp only [φπ, ContinuousMap.coe_mk, inv_one, fourierSynthesisMatrix_apply,
        Finset.sum_singleton, repMatrix_one, one_mul, Bπ, singleDelta_apply_self,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, dπ]
      rw [inv_mul_cancel₀ hd0, mul_one]
    have hpair : ∀ n : ℕ,
        ∫ g : G, φπ g * centralTrigKernel S z n g ∂Measure.haarProbMeasure G =
        (if π ∈ S n then z n π else 0) * dπ := fun n ↦ by
      have hk_eq : ∀ g : G, centralTrigKernel S z n g =
          ∑ σ ∈ S n, z n σ * ((TauCeti.IrrepClass.model σ).dim : ℂ) *
            (repMatrix σ g * (1 : DeltaSemigroup G) σ).trace := fun g ↦ by
        simp only [centralTrigKernel, fourierSynthesisMatrix_apply, Pi.one_apply, mul_one]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul]
        ring
      simp_rw [hk_eq]
      change ∫ g : G, fourierSynthesisMatrix {π} Bπ g⁻¹ * _ ∂Measure.haarProbMeasure G = _
      rw [integral_fourierSynthesisMatrix_inv_mul_trigSum (1 : DeltaSemigroup G) {π} Bπ (S n) (z n)]
      by_cases hπS : π ∈ S n
      · have hfilt : Finset.filter (· ∈ S n) {π} = {π} :=
          Finset.filter_true_of_mem (by simpa using hπS)
        rw [hfilt, Finset.sum_singleton]
        simp only [hπS, ↓reduceIte, Pi.one_apply, one_mul, Bπ, singleDelta_apply_self,
          Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, dπ]
        calc z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
              (((TauCeti.IrrepClass.model π).dim : ℂ)⁻¹ *
                ((TauCeti.IrrepClass.model π).dim : ℂ))
            = z n π * (((TauCeti.IrrepClass.model π).dim : ℂ) *
                ((TauCeti.IrrepClass.model π).dim : ℂ)⁻¹) *
                ((TauCeti.IrrepClass.model π).dim : ℂ) := by ring
          _ = z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) := by
              rw [mul_inv_cancel₀ hd0, mul_one]
      · have hfilt : Finset.filter (· ∈ S n) {π} = ∅ :=
          Finset.filter_false_of_mem (by simpa using hπS)
        rw [hfilt, Finset.sum_empty]
        simp [hπS]
    have ht := tendsto_integral_mul_centralTrigKernel happrox φπ
    simp_rw [hpair, hφπ1] at ht
    have ht_div := ht.div_const dπ
    simpa [ite_div, mul_div_cancel_right₀ _ hd0, div_self hd0] using ht_div
  let I : ℕ → ℂ := fun n ↦
    ∑ π ∈ Ω, (if π ∈ S n then z n π else 0) * ((TauCeti.IrrepClass.model π).dim : ℂ) *
      (γ π * B₀ π).trace
  have hI_nonneg : ∀ n : ℕ, (I n).im = 0 ∧ 0 ≤ (I n).re := fun n ↦ by
    have hI_eq : I n = ∫ g : G, fourierSynthesisMatrix Ω B₀ g⁻¹ *
        (∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
          (repMatrix π g * γ π).trace) ∂Measure.haarProbMeasure G := by
      rw [integral_fourierSynthesisMatrix_inv_mul_trigSum, Finset.sum_filter]
      simp only [I]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      split_ifs <;> simp
    rw [hI_eq]
    have hcont_seq : Continuous fun g : G ↦
        ∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
          (repMatrix π g * γ π).trace := by
      refine continuous_sum_finset (S n) _ fun π _ ↦ continuous_const.mul ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine continuous_sum_finset (Finset.univ : Finset (Fin (TauCeti.IrrepClass.model π).dim))
        _ fun j _ ↦
        continuous_sum_finset (Finset.univ : Finset (Fin (TauCeti.IrrepClass.model π).dim))
          _ fun k _ ↦ ?_
      have hfun : (fun g : G ↦ repMatrix π g j k * γ π k j) = fun g ↦
          ⟪EuclideanSpace.basisFun (Fin (TauCeti.IrrepClass.model π).dim) ℂ j,
            (TauCeti.IrrepClass.model π).rep g
              (EuclideanSpace.basisFun (Fin (TauCeti.IrrepClass.model π).dim) ℂ k)⟫_ℂ *
            γ π k j := by
        ext g; rw [repMatrix_apply]
      rw [hfun]
      exact (continuous_const.inner
        ((TauCeti.IrrepClass.model π).continuous_rep.clm_apply
          continuous_const)).mul continuous_const
    let f : C(G, ℂ) := ⟨fun g ↦ fourierSynthesisMatrix Ω B₀ g⁻¹ *
      (∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
        (repMatrix π g * γ π).trace),
      ((fourierSynthesisMatrix Ω B₀).continuous.comp continuous_inv).mul hcont_seq⟩
    have hf_real : ∀ g : G, (f g).im = 0 ∧ 0 ≤ (f g).re := fun g ↦ by
      have ha := hB₀ g⁻¹
      have hb := hseq n g
      simp only [f, ContinuousMap.coe_mk, Complex.mul_im, Complex.mul_re, ha.1, hb.1,
        mul_zero, zero_mul, add_zero, sub_zero]
      exact ⟨trivial, mul_nonneg ha.2 hb.2⟩
    have hf_int : Integrable f (Measure.haarProbMeasure G) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have him : (∫ g : G, f g ∂Measure.haarProbMeasure G).im =
        ∫ g : G, (f g).im ∂Measure.haarProbMeasure G :=
      (Complex.imCLM.integral_comp_comm hf_int (μ := Measure.haarProbMeasure G)).symm
    have hre : (∫ g : G, f g ∂Measure.haarProbMeasure G).re =
        ∫ g : G, (f g).re ∂Measure.haarProbMeasure G :=
      (Complex.reCLM.integral_comp_comm hf_int (μ := Measure.haarProbMeasure G)).symm
    change (∫ g : G, f g ∂Measure.haarProbMeasure G).im = 0 ∧
      0 ≤ (∫ g : G, f g ∂Measure.haarProbMeasure G).re
    rw [him, hre]
    exact ⟨by simp [fun g ↦ (hf_real g).1], integral_nonneg fun g ↦ (hf_real g).2⟩
  have hI_lim : Tendsto I atTop
      (𝓝 (∑ π ∈ Ω, ((TauCeti.IrrepClass.model π).dim : ℂ) * (γ π * B₀ π).trace)) := by
    refine tendsto_sum_finset Ω _ _ fun π _ ↦ ?_
    have h1 := ((hz_lim π).mul_const ((TauCeti.IrrepClass.model π).dim : ℂ)).mul_const
      (γ π * B₀ π).trace
    simpa using h1
  refine ⟨?_, ?_⟩
  · have him_lim : Tendsto (fun n ↦ (I n).im) atTop
        (𝓝 (∑ π ∈ Ω, ((TauCeti.IrrepClass.model π).dim : ℂ) * (γ π * B₀ π).trace).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp hI_lim
    have him0 : (fun n ↦ (I n).im) = fun _ ↦ 0 := funext fun n ↦ (hI_nonneg n).1
    rw [him0] at him_lim
    exact tendsto_nhds_unique him_lim tendsto_const_nhds
  · have hre_lim : Tendsto (fun n ↦ (I n).re) atTop
        (𝓝 (∑ π ∈ Ω, ((TauCeti.IrrepClass.model π).dim : ℂ) * (γ π * B₀ π).trace).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp hI_lim
    exact ge_of_tendsto' hre_lim fun n ↦ (hI_nonneg n).2

end SequentialCriterion

section Remark53AndCounterexamples

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- If the pointwise Moore–Penrose pseudoinverse `π ↦ (fourierTransform μ π).pinv` of the Fourier
transform of a regular probability measure `μ` is Lo–Ng positive, then `μ` is von Neumann regular in
`RegularProbabilityMeasure G`. -/
theorem isVonNeumannRegularElem_of_isLoNgPositive_pinv (μ : RegularProbabilityMeasure G)
    (hpinv : IsLoNgPositive fun π ↦ (fourierTransform μ π).pinv) :
    IsVonNeumannRegularElem μ := by
  have h1 : (fourierTransform μ (trivialIrrepClass G)).pinv = 1 := by
    rw [fourierTransform_trivialIrrepClass]
    exact Matrix.pinv_one
  obtain ⟨ν, hν⟩ := (exists_fourierTransform_eq_iff_isLoNgPositive
    (fun π ↦ (fourierTransform μ π).pinv)).mp ⟨hpinv, h1⟩
  refine ⟨ν, fourierTransform_injective ?_⟩
  funext π
  rw [fourierTransform_mul, fourierTransform_mul, Pi.mul_apply, Pi.mul_apply,
    congrFun hν π, ← mul_assoc]
  exact Matrix.mul_pinv_mul_self (fourierTransform μ π)

/-- More generally, if `γ : DeltaSemigroup G` is any inner inverse of `fourierTransform μ` that is
Lo–Ng positive and satisfies `γ (trivialIrrepClass G) = 1`, then `μ` is von Neumann regular in
`RegularProbabilityMeasure G`. -/
theorem isVonNeumannRegularElem_of_isLoNgPositive_of_isInnerInverse
    (μ : RegularProbabilityMeasure G) {γ : DeltaSemigroup G}
    (hinv : IsInnerInverse (fourierTransform μ) γ)
    (hγ : IsLoNgPositive γ) (hγ₁ : γ (trivialIrrepClass G) = 1) :
    IsVonNeumannRegularElem μ := by
  obtain ⟨ν, hν⟩ := (exists_fourierTransform_eq_iff_isLoNgPositive γ).mp ⟨hγ, hγ₁⟩
  refine ⟨ν, fourierTransform_injective ?_⟩
  rw [fourierTransform_mul, fourierTransform_mul, hν, ← mul_assoc]
  exact hinv.eq

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- The identically zero compatible mapping `0 : DeltaSemigroup G` is Lo–Ng positive on every
compact Hausdorff group `G`, yet is never the Fourier transform of a probability measure because
`0 (trivialIrrepClass G) = 0 ≠ 1`. -/
theorem isLoNgPositive_zero : IsLoNgPositive (0 : DeltaSemigroup G) := fun Ω _ _ _ ↦ by
  simp

omit [T2Space G] in
/-- The identically zero compatible mapping `0 : DeltaSemigroup G` is not in the range of
`fourierTransform`. -/
theorem not_exists_fourierTransform_eq_zero :
    ¬ ∃ μ : RegularProbabilityMeasure G, fourierTransform μ = 0 := by
  rintro ⟨μ, hμ⟩
  have h1 := congrFun hμ (trivialIrrepClass G)
  rw [fourierTransform_trivialIrrepClass, Pi.zero_apply] at h1
  let idx0 : Fin (TauCeti.IrrepClass.model (trivialIrrepClass G)).dim :=
    ⟨0, (TauCeti.IrrepClass.model (trivialIrrepClass G)).dim_pos⟩
  have h01 : (1 : Matrix (Fin (TauCeti.IrrepClass.model (trivialIrrepClass G)).dim)
      (Fin (TauCeti.IrrepClass.model (trivialIrrepClass G)).dim) ℂ) idx0 idx0 =
      (0 : Matrix (Fin (TauCeti.IrrepClass.model (trivialIrrepClass G)).dim)
      (Fin (TauCeti.IrrepClass.model (trivialIrrepClass G)).dim) ℂ) idx0 idx0 :=
    congrFun (congrFun h1 idx0) idx0
  simp at h01

/-- On any nontrivial compact Hausdorff group `G`, choosing `S_n = {π₀}` and `z^{(n)}_{π₀} = 1`
gives a compatible map `γ` satisfying `γ(π₀) = 1` and `h_n(g) = 1 ≥ 0` for all `n, g`, yet `γ` is
not the Fourier transform of any regular probability measure on `G`. -/
theorem exists_non_measure_pos_seq_of_nontrivial [Nontrivial G] :
    ∃ (S : ℕ → Finset (TauCeti.IrrepClass ℂ G))
      (z : ℕ → TauCeti.IrrepClass ℂ G → ℂ)
      (γ : DeltaSemigroup G),
      γ (trivialIrrepClass G) = 1 ∧
      (∀ (n : ℕ) (g : G),
        (∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
          (repMatrix π g * γ π).trace).im = 0 ∧
        0 ≤ (∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
          (repMatrix π g * γ π).trace).re) ∧
      ¬ ∃ μ : RegularProbabilityMeasure G, fourierTransform μ = γ := by
  classical
  obtain ⟨x, hx1⟩ := exists_ne (1 : G)
  have hneq_ft : fourierTransform (RegularProbabilityMeasure.dirac x) ≠
      fourierTransform (1 : RegularProbabilityMeasure G) := fun h ↦
    hx1 (RegularProbabilityMeasure.dirac_injective (fourierTransform_injective h))
  have hex_pi : ∃ π : TauCeti.IrrepClass ℂ G, π ≠ trivialIrrepClass G := by
    by_contra hall
    push Not at hall
    apply hneq_ft
    funext π
    rw [hall π, fourierTransform_trivialIrrepClass, fourierTransform_trivialIrrepClass]
  obtain ⟨π₁, hπ₁⟩ := hex_pi
  refine ⟨fun _ ↦ {trivialIrrepClass G}, fun _ _ ↦ 1,
    fun π ↦ if π = trivialIrrepClass G then 1 else (2 : ℂ) • 1, ?_, ?_, ?_⟩
  · simp
  · intro n g
    simp [dim_trivialIrrepClass, repMatrix_trivialIrrepClass]
  · rintro ⟨μ, hμ⟩
    have hπ₁_eq := congrFun hμ π₁
    simp only [hπ₁, ↓reduceIte] at hπ₁_eq
    let m := TauCeti.IrrepClass.model π₁
    let idx0 : Fin m.dim := ⟨0, m.dim_pos⟩
    let e0 := m.basis idx0
    have h00_val : ∫ g : G, ⟪m.rep g e0, e0⟫_ℂ ∂μ.toMeasure = 2 := by
      have h00' := congrFun (congrFun hπ₁_eq idx0) idx0
      rw [fourierTransform_entry] at h00'
      simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00'
      exact h00'
    have hcont_inner : Continuous fun g : G ↦ ⟪m.rep g e0, e0⟫_ℂ :=
      Continuous.inner (m.continuous_rep.clm_apply continuous_const) continuous_const
    have hnorm_le : ‖∫ g : G, ⟪m.rep g e0, e0⟫_ℂ ∂μ.toMeasure‖ ≤ 1 := by
      calc ‖∫ g : G, ⟪m.rep g e0, e0⟫_ℂ ∂μ.toMeasure‖
          ≤ ∫ g : G, ‖⟪m.rep g e0, e0⟫_ℂ‖ ∂μ.toMeasure := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : G, (1 : ℝ) ∂μ.toMeasure := by
            refine integral_mono
              (hcont_inner.norm.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (integrable_const _) fun g ↦ ?_
            calc ‖⟪m.rep g e0, e0⟫_ℂ‖
                ≤ ‖m.rep g e0‖ * ‖e0‖ := norm_inner_le_norm _ _
              _ = ‖e0‖ * ‖e0‖ := by rw [m.isUnitary.norm_map g e0]
              _ = 1 := by simp [e0]
        _ = 1 := by simp [μ.measureReal_univ]
    rw [h00_val] at hnorm_le
    norm_num at hnorm_le

end Remark53AndCounterexamples

end Papers.arxiv_2204_09478
