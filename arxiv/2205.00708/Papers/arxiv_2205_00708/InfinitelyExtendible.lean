module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.TensorConditionalLaw
public import Papers.arxiv_2205_00708.Defs
public import Papers.arxiv_2205_00708.MainBerryEsseen

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2205_00708.HighDimMixture
import Papers.arxiv_2205_00708.TensorSigmaApprox
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Section 12.2.1: Infinitely Extendible Random Tensors (Corollary `c12.9`)

Formalizes Paragraph `subsubsec12.2.1` and Corollary `c12.9`
(`\label{c12.9}`, `\label{e12.37}`–`\label{e12.44}`) of `arXiv:2205.00708v3` under standard Lean
axioms only:

- `IsInfinitelyExtendibleTensor` (with `_def`, `_iff`, and constructor `.of_tensor`),
- nonnegativity of `tensorDelta` at `s = 0` (`tensorDelta_zero_nonneg_of_infinitelyExtendible`) and
  of `tensorSigma` for all `s ≤ d` (`tensorSigma_nonneg_of_infinitelyExtendible`),
- Corollary `c12.9` (`infinitely_extendible_berry_esseen`), its rescaled form
  (`infinitely_extendible_berry_esseen_of_seminorm_pos`), and its zero-correlation /
  zero-parallelepipedal-correlation specialization `(e12.42)`
  (`infinitely_extendible_zero_pc_berry_esseen`),
- and a concrete nontrivial non-vacuity witness (`exists_infinitely_extendible_witness`).

## Source correspondence

- `Tensors-v3.tex`:
  `\label{subsubsec12.2.1}`, Corollary `\label{c12.9}` (`\label{e12.37}`–`\label{e12.44}`).

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory Finset Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2205_00708

open ProbabilityTheory

/-! ## Infinite Extendibility Definition and Constructor -/

section ExtendibilityDef

/-- An exchangeable finite `d`-ary random tensor `X : (Fin d → Fin n) → Ω → ℝ` is
**infinitely extendible** under `P` if there exists a jointly exchangeable probability measure `ρ`
on `(Fin d → ℕ) → ℝ` whose finite-window restriction `tensorFinRestrict n` has the same law as
`X`. -/
def IsInfinitelyExtendibleTensor {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (P : Measure Ω) (X : (Fin d → Fin n) → Ω → ℝ) : Prop :=
  ∃ ρ : Measure ((Fin d → ℕ) → ℝ),
    IsProbabilityMeasure ρ ∧
    JointlyExchangeableTensor ρ (fun i y ↦ y i) ∧
    ρ.map (tensorFinRestrict n) = P.map (fun ω i ↦ X i ω)

/-- Function-level unfolding of `IsInfinitelyExtendibleTensor`. -/
theorem isInfinitelyExtendibleTensor_def {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (P : Measure Ω) (X : (Fin d → Fin n) → Ω → ℝ) :
    IsInfinitelyExtendibleTensor P X =
      (∃ ρ : Measure ((Fin d → ℕ) → ℝ),
        IsProbabilityMeasure ρ ∧
        JointlyExchangeableTensor ρ (fun i y ↦ y i) ∧
        ρ.map (tensorFinRestrict n) = P.map (fun ω i ↦ X i ω)) :=
  rfl

/-- Logical equivalence unfolding `IsInfinitelyExtendibleTensor`. -/
@[simp, grind =] lemma isInfinitelyExtendibleTensor_iff {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (P : Measure Ω) (X : (Fin d → Fin n) → Ω → ℝ) :
    IsInfinitelyExtendibleTensor P X ↔
      (∃ ρ : Measure ((Fin d → ℕ) → ℝ),
        IsProbabilityMeasure ρ ∧
        JointlyExchangeableTensor ρ (fun i y ↦ y i) ∧
        ρ.map (tensorFinRestrict n) = P.map (fun ω i ↦ X i ω)) :=
  Iff.rfl

/-- Constructor for `IsInfinitelyExtendibleTensor` from an arbitrary probability space carrying a
jointly exchangeable infinite tensor `Y : (Fin d → ℕ) → Ω' → ℝ` whose `[n]^d`-restriction agrees
in law with `X`. -/
theorem IsInfinitelyExtendibleTensor.of_tensor {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {n d : ℕ} {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (P' : Measure Ω') [IsProbabilityMeasure P'] (Y : (Fin d → ℕ) → Ω' → ℝ)
    (hY_meas : ∀ i, AEMeasurable (Y i) P') (hY_exch : JointlyExchangeableTensor P' Y)
    (hlaw : P'.map (fun ω i ↦ Y (fun r ↦ (i r : ℕ)) ω) = P.map (fun ω i ↦ X i ω)) :
    IsInfinitelyExtendibleTensor P X := by
  have hYaem : AEMeasurable (fun ω (i : Fin d → ℕ) ↦ Y i ω) P' := AEMeasurable.of_eval hY_meas
  refine ⟨P'.map (fun ω i ↦ Y i ω), (Measure.isProbabilityMeasure_map_iff hYaem).mpr inferInstance,
    (jointlyExchangeableTensor_map_iff hY_meas).mpr hY_exch, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_tensorFinRestrict n).aemeasurable hYaem]
  exact hlaw

end ExtendibilityDef

/-! ## Extension of `X`, Symmetry, Vanishing Diagonal, and Parameter Preservation -/

section ExtensionHelpers

private lemma finite_pair_of_extendible {d n N : ℕ} (h2d : 2 * d ≤ n)
    (i : Fin d → Fin N) :
    ∃ (σ : Equiv.Perm ℕ) (i₀ : Fin d → Fin n),
      (Function.Injective i ↔ Function.Injective i₀) ∧
      (fun r : Fin d ↦ (i r : ℕ)) = σ ∘ (fun r : Fin d ↦ (i₀ r : ℕ)) := by
  classical
  have hcard_le : (Finset.univ.image i).card ≤ n := by
    have h1 : (Finset.univ.image i).card ≤ (Finset.univ : Finset (Fin d)).card :=
      Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  let S : Finset ℕ := (Finset.univ.image i).map Fin.valEmbedding
  have hS_card : S.card ≤ n := by simpa [S] using hcard_le
  let e : ↥S ↪ Fin n :=
    ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).toEmbedding).trans (Fin.castLEEmb hS_card)
  let f : ↥S → ℕ := fun x ↦ x.1
  let g : ↥S → ℕ := fun x ↦ (e x : ℕ)
  have hf : Function.Injective f := Subtype.val_injective
  have hg : Function.Injective g := fun x y hxy ↦ e.injective (Fin.ext (by simpa [g] using hxy))
  obtain ⟨σ₀, hσ₀⟩ := Equiv.Perm.exists_extending_pair g f hg hf
  let embS (r : Fin d) : ↥S :=
    ⟨(i r : ℕ), Finset.mem_map_of_mem Fin.valEmbedding
      (Finset.mem_image_of_mem i (Finset.mem_univ r))⟩
  let i₀ : Fin d → Fin n := fun r ↦ e (embS r)
  refine ⟨σ₀, i₀, ⟨fun hi a b hab ↦ hi (Fin.ext (congrArg Subtype.val (e.injective hab))),
    fun hi₀ a b hab ↦ hi₀ (congrArg e (Subtype.ext (congrArg Fin.val hab)))⟩,
    funext fun r ↦ (hσ₀ (embS r)).symm⟩

private lemma ae_isSymmetric_and_isVanishingDiag_of_extendible {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (h2d : 2 * d ≤ n) (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {ρ : Measure ((Fin d → ℕ) → ℝ)}
    (hρ_exch : JointlyExchangeableTensor ρ (fun i y ↦ y i))
    (hlaw : ρ.map (tensorFinRestrict n) = P.map (fun ω i ↦ X i ω)) :
    ρ {y : (Fin d → ℕ) → ℝ | ¬IsSymmetricTensor y} = 0 ∧
      ρ {y : (Fin d → ℕ) → ℝ | ¬IsVanishingDiagTensor y} = 0 := by
  have hX_aem : AEMeasurable (fun ω (i : Fin d → Fin n) ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hA1 i).1
  have hfin_symm : (ρ.map (tensorFinRestrict n)) {z : (Fin d → Fin n) → ℝ | IsSymmetricTensor z}ᶜ =
      0 := by
    rw [hlaw, Measure.map_apply_of_aemeasurable hX_aem measurableSet_setOf_isSymmetricTensor.compl]
    have hemp : (fun ω (i : Fin d → Fin n) ↦ X i ω) ⁻¹'
        {z : (Fin d → Fin n) → ℝ | IsSymmetricTensor z}ᶜ = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_not]
      exact hA2.1 ω
    rw [hemp, measure_empty]
  have hfin_diag : (ρ.map (tensorFinRestrict n))
      {z : (Fin d → Fin n) → ℝ | IsVanishingDiagTensor z}ᶜ = 0 := by
    rw [hlaw, Measure.map_apply_of_aemeasurable hX_aem
      measurableSet_setOf_isVanishingDiagTensor.compl]
    have hemp : (fun ω (i : Fin d → Fin n) ↦ X i ω) ⁻¹'
        {z : (Fin d → Fin n) → ℝ | IsVanishingDiagTensor z}ᶜ = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_not]
      exact hA2.2.2 ω
    rw [hemp, measure_empty]
  have hN_symm (N : ℕ) :
      ∀ (i : Fin d → Fin N) (τ : Equiv.Perm (Fin d)),
        ρ {y : (Fin d → ℕ) → ℝ | y (fun r ↦ (i (τ r) : ℕ)) ≠ y (fun r ↦ (i r : ℕ))} = 0 := by
    intro i τ
    obtain ⟨σ, i₀, _, hσ⟩ := finite_pair_of_extendible h2d i
    let S₀ : Set ((Fin d → ℕ) → ℝ) :=
      {y | y (fun r ↦ (i₀ (τ r) : ℕ)) = y (fun r ↦ (i₀ r : ℕ))}
    have hpre : {y : (Fin d → ℕ) → ℝ | y (fun r ↦ (i (τ r) : ℕ)) ≠ y (fun r ↦ (i r : ℕ))} =
        tensorReindex σ ⁻¹' S₀ᶜ := by
      ext y
      have h1 : (fun r : Fin d ↦ (i r : ℕ)) = σ ∘ (fun r : Fin d ↦ (i₀ r : ℕ)) := hσ
      have h2 : (fun r : Fin d ↦ (i (τ r) : ℕ)) =
          σ ∘ (fun r : Fin d ↦ (i₀ (τ r) : ℕ)) := funext fun r ↦ congrFun h1 (τ r)
      simp only [S₀, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, tensorReindex_apply,
        ne_eq, h1, h2]
    have hm_set : MeasurableSet S₀ᶜ :=
      (measurableSet_eq_fun (measurable_pi_apply (fun r ↦ (i₀ (τ r) : ℕ)))
        (measurable_pi_apply (fun r ↦ (i₀ r : ℕ)))).compl
    rw [hpre, ← Measure.map_apply (measurable_tensorReindex σ) hm_set, hρ_exch.map_tensorReindex σ]
    have hsub : S₀ᶜ ⊆ tensorFinRestrict n ⁻¹'
        {z : (Fin d → Fin n) → ℝ | IsSymmetricTensor z}ᶜ := by
      intro y hy hsymm; exact hy (hsymm i₀ τ)
    exact measure_mono_null hsub
      ((Measure.map_apply (measurable_tensorFinRestrict (d := d) (α := ℝ) n)
        measurableSet_setOf_isSymmetricTensor.compl).symm ▸ hfin_symm)
  have hN_diag (N : ℕ) :
      ∀ i : Fin d → Fin N, ¬Function.Injective i →
        ρ {y : (Fin d → ℕ) → ℝ | y (fun r ↦ (i r : ℕ)) ≠ 0} = 0 := by
    intro i hi
    obtain ⟨σ, i₀, hinj_iff, hσ⟩ := finite_pair_of_extendible h2d i
    have hi₀ : ¬Function.Injective i₀ := fun h ↦ hi (hinj_iff.mpr h)
    let S₀ : Set ((Fin d → ℕ) → ℝ) :=
      (fun y : (Fin d → ℕ) → ℝ ↦ y (fun r ↦ (i₀ r : ℕ))) ⁻¹' {(0 : ℝ)}
    have hpre : {y : (Fin d → ℕ) → ℝ | y (fun r ↦ (i r : ℕ)) ≠ 0} =
        tensorReindex σ ⁻¹' S₀ᶜ := by
      ext y; simp only [S₀, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, tensorReindex_apply, ne_eq, hσ]
    have hm_set : MeasurableSet S₀ᶜ :=
      ((measurableSet_singleton (0 : ℝ)).preimage
        (measurable_pi_apply (fun r ↦ (i₀ r : ℕ)))).compl
    rw [hpre, ← Measure.map_apply (measurable_tensorReindex σ) hm_set, hρ_exch.map_tensorReindex σ]
    have hsub : S₀ᶜ ⊆ tensorFinRestrict n ⁻¹'
        {z : (Fin d → Fin n) → ℝ | IsVanishingDiagTensor z}ᶜ := by
      intro y hy hdiag; exact hy (hdiag i₀ hi₀)
    exact measure_mono_null hsub
      ((Measure.map_apply (measurable_tensorFinRestrict (d := d) (α := ℝ) n)
        measurableSet_setOf_isVanishingDiagTensor.compl).symm ▸ hfin_diag)
  refine ⟨?_, ?_⟩
  · have hcov : {y : (Fin d → ℕ) → ℝ | ¬IsSymmetricTensor y} =
        ⋃ (i : Fin d → ℕ) (τ : Equiv.Perm (Fin d)), {y | y (i ∘ τ) ≠ y i} := by
      ext y; simp
    rw [hcov, measure_iUnion_null_iff]; intro i
    rw [measure_iUnion_null_iff]; intro τ
    let M : ℕ := (Finset.univ.sup i) + 1
    let iM : Fin d → Fin M := fun r ↦ ⟨i r, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ r))⟩
    exact hN_symm M iM τ
  · have hcov : {y : (Fin d → ℕ) → ℝ | ¬IsVanishingDiagTensor y} =
        ⋃ (i : Fin d → ℕ), ⋃ (_ : ¬Function.Injective i), {y | y i ≠ 0} := by
      ext y; simp
    rw [hcov, measure_iUnion_null_iff]; intro i
    rw [measure_iUnion_null_iff]; intro hi
    let M : ℕ := (Finset.univ.sup i) + 1
    let iM : Fin d → Fin M := fun r ↦ ⟨i r, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ r))⟩
    have hiM : ¬Function.Injective iM := fun h ↦ hi fun a b hab ↦
      h (Fin.ext (by simpa [iM] using hab))
    exact hN_diag M iM hiM

private noncomputable def rectRestrict {d : ℕ} (y : (Fin d → ℕ) → ℝ) : (Fin d → ℕ) → ℝ := by
  classical
  exact fun i ↦ if IsSymmetricTensor y ∧ IsVanishingDiagTensor y then y i else 0

private lemma measurable_rectRestrict {d : ℕ} :
    Measurable (rectRestrict (d := d)) := by
  classical
  let S : Set ((Fin d → ℕ) → ℝ) := {y | IsSymmetricTensor y ∧ IsVanishingDiagTensor y}
  have hS : MeasurableSet S :=
    measurableSet_setOf_isSymmetricTensor.inter measurableSet_setOf_isVanishingDiagTensor
  refine Measurable.of_eval fun i ↦ ?_
  have heq : (fun y : (Fin d → ℕ) → ℝ ↦ rectRestrict y i) =
      fun y ↦ if y ∈ S then y i else 0 := by
    ext y; rfl
  rw [heq]; exact Measurable.ite hS (measurable_pi_apply i) measurable_const

private lemma isSymmetric_rectRestrict {d : ℕ} (y : (Fin d → ℕ) → ℝ) :
    IsSymmetricTensor (rectRestrict (d := d) y) := by
  classical
  intro i τ; simp only [rectRestrict]; split_ifs with h
  · exact h.1 i τ
  · rfl

private lemma isVanishingDiag_rectRestrict {d : ℕ} (y : (Fin d → ℕ) → ℝ) :
    IsVanishingDiagTensor (rectRestrict (d := d) y) := by
  classical
  intro i hi; simp only [rectRestrict]; split_ifs with h
  · exact h.2 i hi
  · rfl

private lemma rectRestrict_ae_eq_self {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (h2d : 2 * d ≤ n) (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {ρ : Measure ((Fin d → ℕ) → ℝ)}
    (hρ_exch : JointlyExchangeableTensor ρ (fun i y ↦ y i))
    (hlaw : ρ.map (tensorFinRestrict n) = P.map (fun ω i ↦ X i ω)) :
    (rectRestrict (d := d)) =ᵐ[ρ] id := by
  classical
  obtain ⟨hsym, hdiag⟩ := ae_isSymmetric_and_isVanishingDiag_of_extendible h2d hA1 hA2 hρ_exch hlaw
  have hae1 : ∀ᵐ y ∂ρ, IsSymmetricTensor y := by rw [ae_iff]; exact hsym
  have hae2 : ∀ᵐ y ∂ρ, IsVanishingDiagTensor y := by rw [ae_iff]; exact hdiag
  filter_upwards [hae1, hae2] with y hy1 hy2
  funext i; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hy1, hy2⟩).elim

private noncomputable def extTensorX {d : ℕ} (N : ℕ) (i : Fin d → Fin N)
    (y : (Fin d → ℕ) → ℝ) : ℝ :=
  tensorFinRestrict N (rectRestrict y) i

private lemma measurable_extTensorX {d : ℕ} (N : ℕ) (i : Fin d → Fin N) :
    Measurable (extTensorX (d := d) N i) :=
  (measurable_pi_apply i).comp ((measurable_tensorFinRestrict N).comp measurable_rectRestrict)

private lemma isTensorA2_extTensorX {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (h2d : 2 * d ≤ n) (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {ρ : Measure ((Fin d → ℕ) → ℝ)}
    (hρ_exch : JointlyExchangeableTensor ρ (fun i y ↦ y i))
    (hlaw : ρ.map (tensorFinRestrict n) = P.map (fun ω i ↦ X i ω)) (N : ℕ) :
    IsTensorA2 ρ (extTensorX (d := d) N) := by
  refine ⟨fun y i τ ↦ isSymmetric_rectRestrict y (fun r ↦ (i r : ℕ)) τ, ?_,
    fun y i hi ↦ isVanishingDiag_rectRestrict y (fun r ↦ (i r : ℕ))
      (fun hcomp ↦ hi (Function.Injective.of_comp (f := Fin.val) hcomp))⟩
  have hY_exch : IsExchangeableFinTensor ρ
      (fun (i : Fin d → Fin N) (y : (Fin d → ℕ) → ℝ) ↦ tensorFinRestrict N y i) :=
    isExchangeableFinTensor_tensorFinRestrict hρ_exch
      (fun _ ↦ (measurable_pi_apply _).aemeasurable)
  have hae := rectRestrict_ae_eq_self h2d hA1 hA2 hρ_exch hlaw
  rw [isExchangeableFinTensor_iff]; intro π
  have hmap1 : ρ.map (fun y (i : Fin d → Fin N) ↦ extTensorX N (π ∘ i) y) =
      ρ.map (fun y (i : Fin d → Fin N) ↦ tensorFinRestrict N y (π ∘ i)) :=
    Measure.map_congr (hae.mono fun y hy ↦ funext fun i ↦ by
      simp only [extTensorX, tensorFinRestrict_apply, hy, id_eq])
  have hmap2 : ρ.map (fun y (i : Fin d → Fin N) ↦ extTensorX N i y) =
      ρ.map (fun y (i : Fin d → Fin N) ↦ tensorFinRestrict N y i) :=
    Measure.map_congr (hae.mono fun y hy ↦ funext fun i ↦ by
      simp only [extTensorX, tensorFinRestrict_apply, hy, id_eq])
  rw [hmap1, hmap2, isExchangeableFinTensor_iff.mp hY_exch π]

private lemma isTensorA1_extTensorX {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (h2d : 2 * d ≤ n) (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {ρ : Measure ((Fin d → ℕ) → ℝ)} [IsProbabilityMeasure ρ]
    (hρ_exch : JointlyExchangeableTensor ρ (fun i y ↦ y i))
    (hlaw : ρ.map (tensorFinRestrict n) = P.map (fun ω i ↦ X i ω)) (N : ℕ) :
    IsTensorA1 ρ (extTensorX (d := d) N) := by
  have hY_A2 := isTensorA2_extTensorX h2d hA1 hA2 hρ_exch hlaw N
  have hae := rectRestrict_ae_eq_self h2d hA1 hA2 hρ_exch hlaw
  have hX_aem : AEMeasurable (fun ω (i : Fin d → Fin n) ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hA1 i).1
  intro i
  by_cases hi : Function.Injective i
  · obtain ⟨σ, i₀, _, hσ⟩ := finite_pair_of_extendible h2d i
    have hlaw_i : ρ.map (extTensorX N i) = P.map (X i₀) := by
      have hmap_ae : ρ.map (extTensorX N i) =
          ρ.map (fun y : (Fin d → ℕ) → ℝ ↦ y (fun r ↦ (i r : ℕ))) :=
        Measure.map_congr (hae.mono fun y hy ↦ by
          simp only [extTensorX, tensorFinRestrict_apply, hy, id_eq])
      have hperm : ρ.map (fun y : (Fin d → ℕ) → ℝ ↦ y (fun r ↦ (i r : ℕ))) =
          ρ.map (fun y : (Fin d → ℕ) → ℝ ↦ y (fun r ↦ (i₀ r : ℕ))) := by
        have h1 : (fun y : (Fin d → ℕ) → ℝ ↦ y (fun r ↦ (i r : ℕ))) =
            (fun y : (Fin d → ℕ) → ℝ ↦ y (fun r ↦ (i₀ r : ℕ))) ∘ tensorReindex σ := by
          ext y; simp only [Function.comp_apply, tensorReindex_apply, hσ]
        rw [h1, ← Measure.map_map (measurable_pi_apply _) (measurable_tensorReindex σ),
          hρ_exch.map_tensorReindex σ]
      have hres : ρ.map (fun y : (Fin d → ℕ) → ℝ ↦ y (fun r ↦ (i₀ r : ℕ))) = P.map (X i₀) := by
        have h1 : (fun y : (Fin d → ℕ) → ℝ ↦ y (fun r ↦ (i₀ r : ℕ))) =
            (fun z : (Fin d → Fin n) → ℝ ↦ z i₀) ∘ tensorFinRestrict n := rfl
        have h2 : X i₀ = (fun z : (Fin d → Fin n) → ℝ ↦ z i₀) ∘ (fun ω k ↦ X k ω) := rfl
        rw [h1, ← Measure.map_map (measurable_pi_apply i₀) (measurable_tensorFinRestrict n), hlaw,
          h2, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i₀).aemeasurable hX_aem]
      exact hmap_ae.trans (hperm.trans hres)
    obtain ⟨hXi₀_aem, hXi₀_mean, hXi₀_sq, hXi₀_3⟩ := hA1 i₀
    refine ⟨(measurable_extTensorX N i).aemeasurable, ?_, ?_, ?_⟩
    · have ha := integral_map (μ := ρ) (measurable_extTensorX N i).aemeasurable
        (aestronglyMeasurable_id : AEStronglyMeasurable (fun x : ℝ ↦ x) (ρ.map (extTensorX N i)))
      have hb := integral_map (μ := P) hXi₀_aem
        (aestronglyMeasurable_id : AEStronglyMeasurable (fun x : ℝ ↦ x) (P.map (X i₀)))
      rw [hlaw_i] at ha
      change ∫ x, x ∂(P.map (X i₀)) = ∫ y, extTensorX N i y ∂ρ at ha
      change ∫ x, x ∂(P.map (X i₀)) = ∫ ω, X i₀ ω ∂P at hb
      exact ha.symm.trans (hb.trans hXi₀_mean)
    · have ha := integral_map (μ := ρ) (measurable_extTensorX N i).aemeasurable
        ((measurable_id.pow_const 2).aestronglyMeasurable :
          AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (ρ.map (extTensorX N i)))
      have hb := integral_map (μ := P) hXi₀_aem
        ((measurable_id.pow_const 2).aestronglyMeasurable :
          AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (P.map (X i₀)))
      rw [hlaw_i] at ha
      change ∫ x, x ^ 2 ∂(P.map (X i₀)) = ∫ y, extTensorX N i y ^ 2 ∂ρ at ha
      change ∫ x, x ^ 2 ∂(P.map (X i₀)) = ∫ ω, X i₀ ω ^ 2 ∂P at hb
      exact (ha.symm.trans hb).le.trans hXi₀_sq
    · have ha := lintegral_map' (measurable_eNorm.pow_const (3 : ℝ)).aemeasurable
        (measurable_extTensorX N i).aemeasurable (μ := ρ)
      have hb := lintegral_map' (measurable_eNorm.pow_const (3 : ℝ)).aemeasurable hXi₀_aem (μ := P)
      rw [hlaw_i] at ha
      exact (ha.symm.trans hb).trans_lt hXi₀_3
  · have hzero : extTensorX (d := d) N i = 0 := funext fun y ↦ hY_A2.2.2 y i hi
    rw [hzero]
    refine ⟨aemeasurable_const, by simp, by simp, by simp⟩

private lemma tensorDelta_extTensorX_eq {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (h2d : 2 * d ≤ n) (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {ρ : Measure ((Fin d → ℕ) → ℝ)} [IsProbabilityMeasure ρ]
    (hρ_exch : JointlyExchangeableTensor ρ (fun i y ↦ y i))
    (hlaw : ρ.map (tensorFinRestrict n) = P.map (fun ω i ↦ X i ω))
    {N : ℕ} (hnN : n ≤ N) :
    ∀ (s : ℕ) (hs : s ≤ d),
      tensorDelta (by omega : 2 * d ≤ N) s hs ρ (extTensorX (d := d) N) =
        tensorDelta h2d s hs P X := by
  intro s hs
  have h2N : 2 * d ≤ N := by omega
  have hae := rectRestrict_ae_eq_self h2d hA1 hA2 hρ_exch hlaw
  have hX_aem : AEMeasurable (fun ω (i : Fin d → Fin n) ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hA1 i).1
  let emb : Fin n ↪ Fin N :=
    ⟨fun k ↦ ⟨k.1, by omega⟩, fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩
  let i₁N : Fin d → Fin N := fun r ↦ emb (canonIdx₀ h2d r)
  let i₂N : Fin d → Fin N := fun r ↦ emb (canonOverlapIdx h2d s hs r)
  have hinj1 : Function.Injective i₁N := emb.injective.comp (injective_canonIdx₀ h2d)
  have hinj2 : Function.Injective i₂N := emb.injective.comp (injective_canonOverlapIdx h2d s hs)
  have hcard : (Finset.univ.image i₁N ∩ Finset.univ.image i₂N).card = s := by
    have h1 : Finset.univ.image i₁N = (Finset.univ.image (canonIdx₀ h2d)).map emb := by
      ext x; simp [i₁N]
    have h2 : Finset.univ.image i₂N = (Finset.univ.image (canonOverlapIdx h2d s hs)).map emb := by
      ext x; simp [i₂N]
    rw [h1, h2, ← Finset.map_inter, Finset.card_map,
      card_image_canonIdx₀_inter_canonOverlapIdx h2d s hs]
  have hY_A1 := isTensorA1_extTensorX h2d hA1 hA2 hρ_exch hlaw N
  have hY_A2 := isTensorA2_extTensorX h2d hA1 hA2 hρ_exch hlaw N
  rw [← integral_mul_eq_tensorDelta h2N hs hY_A1 hY_A2 hinj1 hinj2 hcard, tensorDelta_def]
  have hlaw_pair :
      ρ.map (fun y ↦ (extTensorX N i₁N y, extTensorX N i₂N y)) =
        P.map (fun ω ↦ (X (canonIdx₀ h2d) ω, X (canonOverlapIdx h2d s hs) ω)) := by
    have h1 : ρ.map (fun y ↦ (extTensorX N i₁N y, extTensorX N i₂N y)) =
        ρ.map (fun y : (Fin d → ℕ) → ℝ ↦
          (y (fun r ↦ (canonIdx₀ h2d r : ℕ)), y (fun r ↦ (canonOverlapIdx h2d s hs r : ℕ)))) :=
      Measure.map_congr (hae.mono fun y hy ↦ by
        simp only [extTensorX, tensorFinRestrict_apply, i₁N, i₂N, emb, hy, id_eq]; rfl)
    have h2 : (fun y : (Fin d → ℕ) → ℝ ↦
          (y (fun r ↦ (canonIdx₀ h2d r : ℕ)), y (fun r ↦ (canonOverlapIdx h2d s hs r : ℕ)))) =
        (fun z : (Fin d → Fin n) → ℝ ↦ (z (canonIdx₀ h2d), z (canonOverlapIdx h2d s hs))) ∘
          tensorFinRestrict n := rfl
    have h3 : (fun ω : Ω ↦ (X (canonIdx₀ h2d) ω, X (canonOverlapIdx h2d s hs) ω)) =
        (fun z : (Fin d → Fin n) → ℝ ↦ (z (canonIdx₀ h2d), z (canonOverlapIdx h2d s hs))) ∘
          (fun ω k ↦ X k ω) := rfl
    have hm_pair : Measurable (fun z : (Fin d → Fin n) → ℝ ↦
        (z (canonIdx₀ h2d), z (canonOverlapIdx h2d s hs))) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    rw [h1, h2, ← Measure.map_map hm_pair (measurable_tensorFinRestrict n), hlaw,
      h3, ← AEMeasurable.map_map_of_aemeasurable hm_pair.aemeasurable hX_aem]
  have ha := integral_map (μ := ρ)
    ((measurable_extTensorX N i₁N).prodMk (measurable_extTensorX N i₂N)).aemeasurable
    ((measurable_fst.mul measurable_snd).aestronglyMeasurable :
      AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 * p.2)
        (ρ.map (fun y ↦ (extTensorX N i₁N y, extTensorX N i₂N y))))
  have hb := integral_map (μ := P)
    ((hA1 (canonIdx₀ h2d)).1.prodMk (hA1 (canonOverlapIdx h2d s hs)).1)
    ((measurable_fst.mul measurable_snd).aestronglyMeasurable :
      AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 * p.2)
        (P.map (fun ω ↦ (X (canonIdx₀ h2d) ω, X (canonOverlapIdx h2d s hs) ω))))
  rw [hlaw_pair] at ha
  exact ha.symm.trans hb

private lemma tensorSigma_extTensorX_eq {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (h2d : 2 * d ≤ n) (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {ρ : Measure ((Fin d → ℕ) → ℝ)} [IsProbabilityMeasure ρ]
    (hρ_exch : JointlyExchangeableTensor ρ (fun i y ↦ y i))
    (hlaw : ρ.map (tensorFinRestrict n) = P.map (fun ω i ↦ X i ω))
    {N : ℕ} (hnN : n ≤ N) (s : ℕ) (hs : s ≤ d) :
    tensorSigma (by omega : 2 * d ≤ N) s hs ρ (extTensorX (d := d) N) =
      tensorSigma h2d s hs P X := by
  simp only [tensorSigma_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [tensorDelta_extTensorX_eq h2d hA1 hA2 hρ_exch hlaw hnN t.1 (by omega)]

private lemma integral_abs_cube_canonIdx_extTensorX_eq {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (h2d : 2 * d ≤ n) (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {ρ : Measure ((Fin d → ℕ) → ℝ)}
    (hρ_exch : JointlyExchangeableTensor ρ (fun i y ↦ y i))
    (hlaw : ρ.map (tensorFinRestrict n) = P.map (fun ω i ↦ X i ω))
    {N : ℕ} (hnN : n ≤ N) :
    (∫ y, |extTensorX (d := d) N (canonIdx₀ (by omega : 2 * d ≤ N)) y| ^ 3 ∂ρ) =
      ∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P := by
  have hae := rectRestrict_ae_eq_self h2d hA1 hA2 hρ_exch hlaw
  have hX_aem : AEMeasurable (fun ω (i : Fin d → Fin n) ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hA1 i).1
  let iN := canonIdx₀ (by omega : 2 * d ≤ N)
  let in_ := canonIdx₀ h2d
  have hlaw_i : ρ.map (extTensorX N iN) = P.map (X in_) := by
    have hmap_ae : ρ.map (extTensorX N iN) =
        ρ.map (fun y : (Fin d → ℕ) → ℝ ↦ y (fun r ↦ (iN r : ℕ))) :=
      Measure.map_congr (hae.mono fun y hy ↦ by
        simp only [extTensorX, tensorFinRestrict_apply, hy, id_eq])
    have heq_idx : (fun r : Fin d ↦ (iN r : ℕ)) = (fun r : Fin d ↦ (in_ r : ℕ)) :=
      funext fun r ↦ by simp only [iN, in_, canonIdx₀_apply]
    have hres : ρ.map (fun y : (Fin d → ℕ) → ℝ ↦ y (fun r ↦ (in_ r : ℕ))) = P.map (X in_) := by
      have h1 : (fun y : (Fin d → ℕ) → ℝ ↦ y (fun r ↦ (in_ r : ℕ))) =
          (fun z : (Fin d → Fin n) → ℝ ↦ z in_) ∘ tensorFinRestrict n := rfl
      have h2 : X in_ = (fun z : (Fin d → Fin n) → ℝ ↦ z in_) ∘ (fun ω k ↦ X k ω) := rfl
      rw [h1, ← Measure.map_map (measurable_pi_apply in_) (measurable_tensorFinRestrict n), hlaw,
        h2, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply in_).aemeasurable hX_aem]
    rw [hmap_ae, heq_idx, hres]
  have hf_m : Measurable (fun x : ℝ ↦ |x| ^ 3) := continuous_abs.measurable.pow_const 3
  have ha := integral_map (μ := ρ) (measurable_extTensorX N iN).aemeasurable
    (hf_m.aestronglyMeasurable : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ 3)
      (ρ.map (extTensorX N iN)))
  have hb := integral_map (μ := P) (hA1 in_).1
    (hf_m.aestronglyMeasurable :
      AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ 3) (P.map (X in_)))
  rw [hlaw_i] at ha
  exact ha.symm.trans hb

private lemma integrable_quad_of_nondeg {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {X : (Fin d → Fin n) → Ω → ℝ}
    (hd : 1 ≤ d) (h4d : 4 * d ≤ n) (hA1 : IsTensorA1 P X) {α : ℝ} (hα : 0 < α ∧ α < 1)
    (hnondeg : max (tensorPC hd h4d P X ^ (α / 2))
      (tensorDelta (by omega : 2 * d ≤ n) 0 (Nat.zero_le d) P X ^ α) <
      tensorDelta (by omega : 2 * d ≤ n) 1 hd P X) :
    Integrable (fun ω ↦
      X (pcIdx₁ hd h4d) ω * X (pcIdx₂ hd h4d) ω * X (pcIdx₃ hd h4d) ω * X (pcIdx₄ hd h4d) ω) P := by
  by_contra hnot
  have h2d : 2 * d ≤ n := by omega
  set δ₁ : ℝ := tensorDelta h2d 1 hd P X
  have hpc_nn : 0 ≤ tensorPC hd h4d P X ^ (α / 2) :=
    Real.rpow_nonneg (tensorPC_nonneg hd h4d P X) _
  have hδ1_pos : 0 < δ₁ := hpc_nn.trans_lt ((le_max_left _ _).trans_lt hnondeg)
  have hδ1_le : δ₁ ≤ 1 := (le_abs_self δ₁).trans (abs_tensorDelta_le_one h2d 1 hd hA1)
  have hint_zero :
      (∫ ω, X (pcIdx₁ hd h4d) ω * X (pcIdx₂ hd h4d) ω *
        X (pcIdx₃ hd h4d) ω * X (pcIdx₄ hd h4d) ω ∂P) = 0 :=
    integral_undef hnot
  have hpc_eq : tensorPC hd h4d P X = δ₁ ^ 2 := by
    rw [tensorPC_def, hint_zero, zero_sub, abs_neg, abs_sq]
  have hrpow_eq : tensorPC hd h4d P X ^ (α / 2) = δ₁ ^ α := by
    rw [hpc_eq, ← Real.rpow_natCast, ← Real.rpow_mul hδ1_pos.le]
    congr 1; push_cast; ring
  have hge : δ₁ ≤ δ₁ ^ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hδ1_pos hδ1_le hα.2.le
  have hlt : δ₁ ^ α < δ₁ := hrpow_eq ▸ ((le_max_left _ _).trans_lt hnondeg)
  linarith

private lemma map_quad_extTensorX_eq {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (hd : 1 ≤ d) (h4d : 4 * d ≤ n) (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {ρ : Measure ((Fin d → ℕ) → ℝ)}
    (hρ_exch : JointlyExchangeableTensor ρ (fun i y ↦ y i))
    (hlaw : ρ.map (tensorFinRestrict n) = P.map (fun ω i ↦ X i ω))
    {N : ℕ} (hnN : n ≤ N) :
    let h4N : 4 * d ≤ N := by omega
    ρ.map (fun y ↦ (extTensorX N (pcIdx₁ hd h4N) y, extTensorX N (pcIdx₂ hd h4N) y,
        extTensorX N (pcIdx₃ hd h4N) y, extTensorX N (pcIdx₄ hd h4N) y)) =
      P.map (fun ω ↦ (X (pcIdx₁ hd h4d) ω, X (pcIdx₂ hd h4d) ω,
        X (pcIdx₃ hd h4d) ω, X (pcIdx₄ hd h4d) ω)) := by
  intro h4N; have h2d : 2 * d ≤ n := by omega
  have hae := rectRestrict_ae_eq_self h2d hA1 hA2 hρ_exch hlaw
  have hX_aem : AEMeasurable (fun ω (i : Fin d → Fin n) ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hA1 i).1
  have h1 :
      ρ.map (fun y ↦ (extTensorX N (pcIdx₁ hd h4N) y, extTensorX N (pcIdx₂ hd h4N) y,
        extTensorX N (pcIdx₃ hd h4N) y, extTensorX N (pcIdx₄ hd h4N) y)) =
      ρ.map (fun y : (Fin d → ℕ) → ℝ ↦
        (y (fun r ↦ (pcIdx₁ hd h4d r : ℕ)), y (fun r ↦ (pcIdx₂ hd h4d r : ℕ)),
          y (fun r ↦ (pcIdx₃ hd h4d r : ℕ)), y (fun r ↦ (pcIdx₄ hd h4d r : ℕ)))) := by
    refine Measure.map_congr (hae.mono fun y hy ↦ ?_)
    have hidx2 : (fun r : Fin d ↦ (pcIdx₂ hd h4N r : ℕ)) = fun r ↦ (pcIdx₂ hd h4d r : ℕ) :=
      funext fun r ↦ by by_cases hr : r.1 = 0 <;> simp [pcIdx₂_apply_zero, pcIdx₂_apply_pos, hr]
    have hidx4 : (fun r : Fin d ↦ (pcIdx₄ hd h4N r : ℕ)) = fun r ↦ (pcIdx₄ hd h4d r : ℕ) :=
      funext fun r ↦ by by_cases hr : r.1 = 0 <;> simp [pcIdx₄_apply_zero, pcIdx₄_apply_pos, hr]
    simp only [extTensorX, tensorFinRestrict_apply, hy, id_eq]; rw [hidx2, hidx4]; rfl
  have hm_quad : Measurable (fun z : (Fin d → Fin n) → ℝ ↦
      (z (pcIdx₁ hd h4d), z (pcIdx₂ hd h4d), z (pcIdx₃ hd h4d), z (pcIdx₄ hd h4d))) :=
    (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
  rw [h1, show (fun y : (Fin d → ℕ) → ℝ ↦
        (y (fun r ↦ (pcIdx₁ hd h4d r : ℕ)), y (fun r ↦ (pcIdx₂ hd h4d r : ℕ)),
          y (fun r ↦ (pcIdx₃ hd h4d r : ℕ)), y (fun r ↦ (pcIdx₄ hd h4d r : ℕ)))) =
        (fun z : (Fin d → Fin n) → ℝ ↦
          (z (pcIdx₁ hd h4d), z (pcIdx₂ hd h4d), z (pcIdx₃ hd h4d), z (pcIdx₄ hd h4d))) ∘
          tensorFinRestrict n from rfl,
    ← Measure.map_map hm_quad (measurable_tensorFinRestrict n), hlaw,
    show (fun ω : Ω ↦ (X (pcIdx₁ hd h4d) ω, X (pcIdx₂ hd h4d) ω,
        X (pcIdx₃ hd h4d) ω, X (pcIdx₄ hd h4d) ω)) =
      (fun z : (Fin d → Fin n) → ℝ ↦
        (z (pcIdx₁ hd h4d), z (pcIdx₂ hd h4d), z (pcIdx₃ hd h4d), z (pcIdx₄ hd h4d))) ∘
        (fun ω k ↦ X k ω) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hm_quad.aemeasurable hX_aem]

private lemma integrable_quad_extTensorX {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (hd : 1 ≤ d) (h4d : 4 * d ≤ n) (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {ρ : Measure ((Fin d → ℕ) → ℝ)}
    (hρ_exch : JointlyExchangeableTensor ρ (fun i y ↦ y i))
    (hlaw : ρ.map (tensorFinRestrict n) = P.map (fun ω i ↦ X i ω))
    {N : ℕ} (hnN : n ≤ N)
    (h4pc : Integrable (fun ω ↦
      X (pcIdx₁ hd h4d) ω * X (pcIdx₂ hd h4d) ω * X (pcIdx₃ hd h4d) ω * X (pcIdx₄ hd h4d) ω) P) :
    Integrable (fun y ↦
      extTensorX N (pcIdx₁ hd (by omega : 4 * d ≤ N)) y *
      extTensorX N (pcIdx₂ hd (by omega : 4 * d ≤ N)) y *
      extTensorX N (pcIdx₃ hd (by omega : 4 * d ≤ N)) y *
      extTensorX N (pcIdx₄ hd (by omega : 4 * d ≤ N)) y) ρ := by
  have h4N : 4 * d ≤ N := by omega
  have hlaw_quad := map_quad_extTensorX_eq hd h4d hA1 hA2 hρ_exch hlaw hnN
  dsimp only at hlaw_quad
  let fquad : ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2.1 * p.2.2.1 * p.2.2.2
  have hfquad_m : Measurable fquad :=
    ((measurable_fst.mul measurable_snd.fst).mul measurable_snd.snd.fst).mul
      measurable_snd.snd.snd
  have hm_mapP : AEMeasurable (fun ω : Ω ↦ (X (pcIdx₁ hd h4d) ω, X (pcIdx₂ hd h4d) ω,
      X (pcIdx₃ hd h4d) ω, X (pcIdx₄ hd h4d) ω)) P :=
    (hA1 _).1.prodMk ((hA1 _).1.prodMk ((hA1 _).1.prodMk (hA1 _).1))
  have hm_mapρ : AEMeasurable (fun y ↦
      (extTensorX N (pcIdx₁ hd h4N) y, extTensorX N (pcIdx₂ hd h4N) y,
        extTensorX N (pcIdx₃ hd h4N) y, extTensorX N (pcIdx₄ hd h4N) y)) ρ :=
    ((measurable_extTensorX N _).prodMk ((measurable_extTensorX N _).prodMk
      ((measurable_extTensorX N _).prodMk (measurable_extTensorX N _)))).aemeasurable
  have hint_P_map := (integrable_map_measure hfquad_m.aestronglyMeasurable hm_mapP).mpr h4pc
  rw [← hlaw_quad] at hint_P_map
  exact (integrable_map_measure hfquad_m.aestronglyMeasurable hm_mapρ).mp hint_P_map

private lemma tensorPC_extTensorX_eq {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (hd : 1 ≤ d) (h4d : 4 * d ≤ n) (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {ρ : Measure ((Fin d → ℕ) → ℝ)} [IsProbabilityMeasure ρ]
    (hρ_exch : JointlyExchangeableTensor ρ (fun i y ↦ y i))
    (hlaw : ρ.map (tensorFinRestrict n) = P.map (fun ω i ↦ X i ω))
    {N : ℕ} (hnN : n ≤ N) :
    tensorPC hd (by omega : 4 * d ≤ N) ρ (extTensorX (d := d) N) = tensorPC hd h4d P X := by
  have h2d : 2 * d ≤ n := by omega
  have h4N : 4 * d ≤ N := by omega
  rw [tensorPC_def, tensorPC_def, tensorDelta_extTensorX_eq h2d hA1 hA2 hρ_exch hlaw hnN 1 hd]
  congr 2
  have hlaw_quad := map_quad_extTensorX_eq hd h4d hA1 hA2 hρ_exch hlaw hnN
  dsimp only at hlaw_quad
  let fquad : ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2.1 * p.2.2.1 * p.2.2.2
  have hfquad_m : Measurable fquad :=
    ((measurable_fst.mul measurable_snd.fst).mul measurable_snd.snd.fst).mul
      measurable_snd.snd.snd
  have hm_mapP : AEMeasurable (fun ω : Ω ↦ (X (pcIdx₁ hd h4d) ω, X (pcIdx₂ hd h4d) ω,
      X (pcIdx₃ hd h4d) ω, X (pcIdx₄ hd h4d) ω)) P :=
    (hA1 _).1.prodMk ((hA1 _).1.prodMk ((hA1 _).1.prodMk (hA1 _).1))
  have hm_mapρ : AEMeasurable (fun y ↦
      (extTensorX N (pcIdx₁ hd h4N) y, extTensorX N (pcIdx₂ hd h4N) y,
        extTensorX N (pcIdx₃ hd h4N) y, extTensorX N (pcIdx₄ hd h4N) y)) ρ :=
    ((measurable_extTensorX N _).prodMk ((measurable_extTensorX N _).prodMk
      ((measurable_extTensorX N _).prodMk (measurable_extTensorX N _)))).aemeasurable
  have ha := integral_map (μ := ρ) hm_mapρ
    (hfquad_m.aestronglyMeasurable : AEStronglyMeasurable fquad _)
  have hb := integral_map (μ := P) hm_mapP
    (hfquad_m.aestronglyMeasurable : AEStronglyMeasurable fquad _)
  rw [hlaw_quad] at ha; exact ha.symm.trans hb

private lemma tensorOsc_extTensorX_le {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (hd : 1 ≤ d) (h4d : 4 * d ≤ n) (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {ρ : Measure ((Fin d → ℕ) → ℝ)} [IsProbabilityMeasure ρ]
    (hρ_exch : JointlyExchangeableTensor ρ (fun i y ↦ y i))
    (hlaw : ρ.map (tensorFinRestrict n) = P.map (fun ω i ↦ X i ω))
    {N : ℕ} (hnN : n ≤ N)
    (h4pc : Integrable (fun ω ↦
      X (pcIdx₁ hd h4d) ω * X (pcIdx₂ hd h4d) ω * X (pcIdx₃ hd h4d) ω * X (pcIdx₄ hd h4d) ω) P) :
    tensorOsc hd (by omega : 2 * d ≤ N) ρ (extTensorX (d := d) N) ≤
      Real.sqrt (tensorPC hd h4d P X) +
        16 * (d : ℝ) * ((∫ ω, |X (canonIdx₀ (by omega : 2 * d ≤ n)) ω| ^ 3 ∂P) + 1) /
          (N : ℝ) ^ (1 / 4 : ℝ) := by
  have h2d : 2 * d ≤ n := by omega
  have h2N : 2 * d ≤ N := by omega
  have h4N : 4 * d ≤ N := by omega
  have hae := rectRestrict_ae_eq_self h2d hA1 hA2 hρ_exch hlaw
  have hY_A1 := isTensorA1_extTensorX h2d hA1 hA2 hρ_exch hlaw N
  have h4pc_N := integrable_quad_extTensorX hd h4d hA1 hA2 hρ_exch hlaw hnN h4pc
  have hm₀_le : tensorTail (fun i (z : (Fin d → ℕ) → ℝ) ↦ z i) ≤ MeasurableSpace.pi :=
    tensorTail_le_ambient 0 fun i _ ↦ measurable_pi_apply i
  let K : @Kernel ((Fin d → ℕ) → ℝ) ((Fin d → Fin N) → ℝ)
      (tensorTail (fun i (z : (Fin d → ℕ) → ℝ) ↦ z i)) MeasurableSpace.pi :=
    (condExpKernel ρ (tensorTail (fun i (z : (Fin d → ℕ) → ℝ) ↦ z i))).map (tensorFinRestrict N)
  have hK_eq : K ∘ₘ ρ = ρ.map (fun y i ↦ extTensorX N i y) := by
    rw [comp_map_tensorFinRestrict_condExpKernel_tensorTail ρ N]
    exact Measure.map_congr (hae.symm.mono fun y hy ↦ funext fun i ↦ by
      simp only [extTensorX, tensorFinRestrict_apply]; exact congrFun hy _)
  obtain ⟨_, hdiag_null⟩ :=
    ae_isSymmetric_and_isVanishingDiag_of_extendible h2d hA1 hA2 hρ_exch hlaw
  have hdis := hρ_exch.ae_map_tensorFinRestrict_condExpKernel_tensorTail_zero N
  have hK_prob : ∀ᵐ y ∂ρ, IsProbabilityMeasure (K y) := hdis.mono fun _ h ↦ h.1
  have hK_exch : ∀ᵐ y ∂ρ, ∀ π : Equiv.Perm (Fin N), (K y).map (tensorReindex π) = K y :=
    hdis.mono fun _ h ↦ h.2.1
  have hK_diss : ∀ᵐ y ∂ρ, IsDissociatedFinTensor (K y) (fun i z ↦ z i) :=
    hdis.mono fun _ h L₁ L₂ hL ↦ h.2.2.1 L₁ L₂ hL
  have hK_diag : ∀ᵐ y ∂ρ, ∀ᵐ z ∂(K y), IsVanishingDiagTensor z := by
    refine hdis.mono fun y h ↦ ?_
    rw [ae_iff]
    exact h.2.2.2.2 hdiag_null
  have hbound := tensorOsc_le_of_kernel_mixture hd h4N hm₀_le (fun i ↦ (hY_A1 i).1) K hK_eq
    hK_prob hK_exch hK_diss hK_diag (hY_A1.memLp_three (canonIdx₀ h2N)) h4pc_N
  rwa [tensorPC_extTensorX_eq hd h4d hA1 hA2 hρ_exch hlaw hnN,
    integral_abs_cube_canonIdx_extTensorX_eq h2d hA1 hA2 hρ_exch hlaw hnN] at hbound

private noncomputable def extTheta {d n : ℕ} (N : ℕ) (θ : (Fin d → Fin n) → ℝ) :
    (Fin d → Fin N) → ℝ := by
  classical
  exact fun i ↦ if h : ∀ r : Fin d, (i r : ℕ) < n then θ (fun r ↦ ⟨(i r : ℕ), h r⟩) else 0

private lemma extTheta_apply_lt {d n N : ℕ} (θ : (Fin d → Fin n) → ℝ) {i : Fin d → Fin N}
    (hi : ∀ r : Fin d, (i r : ℕ) < n) :
    extTheta N θ i = θ (fun r ↦ ⟨(i r : ℕ), hi r⟩) := by
  classical
  simp only [extTheta]; split_ifs; rfl

private lemma extTheta_apply_not_lt {d n N : ℕ} (θ : (Fin d → Fin n) → ℝ) {i : Fin d → Fin N}
    (hi : ¬∀ r : Fin d, (i r : ℕ) < n) :
    extTheta N θ i = 0 := by
  classical
  simp only [extTheta]; split_ifs; rfl

private lemma isTensorA3_extTheta {d n N : ℕ} (θ : (Fin d → Fin n) → ℝ) (hA3 : IsTensorA3 θ) :
    IsTensorA3 (extTheta N θ) := by
  rw [isTensorA3_iff] at hA3 ⊢
  refine ⟨fun i τ ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases h : ∀ r : Fin d, (i r : ℕ) < n
    · have hτ : ∀ r : Fin d, ((i ∘ τ) r : ℕ) < n := fun r ↦ h (τ r)
      rw [extTheta_apply_lt θ hτ, extTheta_apply_lt θ h]
      exact hA3.1 (fun r ↦ ⟨(i r : ℕ), h r⟩) τ
    · have hτ : ¬∀ r : Fin d, ((i ∘ τ) r : ℕ) < n := fun h' ↦ h fun r ↦ by
        simpa using h' (τ.symm r)
      rw [extTheta_apply_not_lt θ hτ, extTheta_apply_not_lt θ h]
  · by_cases h : ∀ r : Fin d, (i r : ℕ) < n
    · rw [extTheta_apply_lt θ h]
      by_contra hnz
      apply hi
      intro a b hab
      have hinj : Function.Injective (fun r : Fin d ↦ (⟨(i r : ℕ), h r⟩ : Fin n)) := by
        by_contra hnot
        exact hnz (hA3.2 _ hnot)
      have hval := congrArg Fin.val (hinj (Fin.ext (by simpa using congrArg Fin.val hab)))
      exact Fin.ext hval
    · exact extTheta_apply_not_lt θ h

private lemma extTheta_apply_cast {d n N : ℕ} (hnN : n ≤ N) (θ : (Fin d → Fin n) → ℝ)
    (i₀ : Fin d → Fin n) :
    extTheta N θ (fun r ↦ ⟨(i₀ r : ℕ), by omega⟩) = θ i₀ :=
  extTheta_apply_lt θ (i := fun r ↦ ⟨(i₀ r : ℕ), by omega⟩) fun r ↦ (i₀ r).2

private lemma sum_fin_ext {d n N : ℕ} (hnN : n ≤ N) (f : (Fin d → Fin N) → ℝ)
    (hzero : ∀ i : Fin d → Fin N, (¬∀ r, (i r : ℕ) < n) → f i = 0) :
    ∑ i : Fin d → Fin N, f i = ∑ i : Fin d → Fin n, f (fun r ↦ ⟨(i r : ℕ), by omega⟩) := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun i : Fin d → Fin N ↦ ∀ r, (i r : ℕ) < n)
    fun i _ hi ↦ by contrapose hi; exact hzero i hi]
  symm
  refine Finset.sum_bij (fun i _ r ↦ ⟨(i r : ℕ), by omega⟩)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ (i r).2⟩)
    (fun _ _ _ _ h ↦ funext fun r ↦ Fin.ext (congrArg (fun g : Fin d → Fin N ↦ (g r : ℕ)) h))
    (fun b hb ↦ ⟨fun r ↦ ⟨(b r : ℕ), (Finset.mem_filter.mp hb).2 r⟩, Finset.mem_univ _,
      funext fun _ ↦ Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_fin_ext_one {n N : ℕ} (hnN : n ≤ N) (f : Fin N → ℝ)
    (hzero : ∀ j : Fin N, ¬(j : ℕ) < n → f j = 0) :
    ∑ j : Fin N, f j = ∑ j : Fin n, f ⟨(j : ℕ), by omega⟩ := by
  rw [← Finset.sum_filter_of_ne (p := fun j : Fin N ↦ (j : ℕ) < n)
    fun j _ hj ↦ by contrapose hj; exact hzero j hj]
  symm
  refine Finset.sum_bij (fun j _ ↦ ⟨(j : ℕ), by omega⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun b hb ↦ ⟨⟨(b : ℕ), (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma tensorSeminorm_extTheta_eq {d n N : ℕ} (hnN : n ≤ N) (s : ℕ) (hs : s ≤ d)
    (θ : (Fin d → Fin n) → ℝ) :
    tensorSeminorm s hs (extTheta N θ) = tensorSeminorm s hs θ := by
  classical
  rw [tensorSeminorm_def, tensorSeminorm_def]; congr 1
  rw [sum_fin_ext hnN _ fun j hj ↦ by
    have hzero : ∀ i ∈ Finset.univ.filter (ExtendsPrefix hs j), extTheta N θ i = 0 := fun i hi ↦
      extTheta_apply_not_lt _ fun hlt ↦
        hj fun r ↦ by simpa [(Finset.mem_filter.mp hi).2 r] using hlt (Fin.castLE hs r)
    rw [Finset.sum_eq_zero hzero, sq, mul_zero]]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_; congr 1
  rw [Finset.sum_filter, Finset.sum_filter,
    sum_fin_ext hnN _ fun i hi ↦ by rw [extTheta_apply_not_lt θ hi, ite_self]]
  refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  have heq : ExtendsPrefix hs (fun r ↦ (⟨(j₀ r : ℕ), by omega⟩ : Fin N))
      (fun r ↦ ⟨(i₀ r : ℕ), by omega⟩) ↔ ExtendsPrefix hs j₀ i₀ :=
    ⟨fun h r ↦ Fin.ext (by simpa using congrArg Fin.val (h r)),
      fun h r ↦ Fin.ext (by simpa using congrArg Fin.val (h r))⟩
  rw [extTheta_apply_cast hnN θ i₀, if_congr heq rfl rfl]

private lemma sum_slice_cube_extTheta_eq {d n N : ℕ} (hd : 1 ≤ d) (hnN : n ≤ N)
    (θ : (Fin d → Fin n) → ℝ) :
    (∑ j : Fin N,
      |∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin N ↦ i ⟨0, hd⟩ = j), extTheta N θ i| ^ 3) =
      ∑ j : Fin n,
        |∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i| ^ 3 := by
  classical
  rw [sum_fin_ext_one hnN _ fun j hj ↦ by
    have hzero :
        ∀ i ∈ Finset.univ.filter (fun i : Fin d → Fin N ↦ i ⟨0, hd⟩ = j),
          extTheta N θ i = 0 := fun i hi ↦
      extTheta_apply_not_lt _ fun hlt ↦
        hj (by simpa [(Finset.mem_filter.mp hi).2] using hlt ⟨0, hd⟩)
    rw [Finset.sum_eq_zero hzero, abs_zero]; norm_num]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_; congr 2
  rw [Finset.sum_filter, Finset.sum_filter,
    sum_fin_ext hnN _ fun i hi ↦ by rw [extTheta_apply_not_lt θ hi, ite_self]]
  refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  have heq : ((⟨(i₀ ⟨0, hd⟩ : ℕ), by omega⟩ : Fin N) = ⟨(j₀ : ℕ), by omega⟩) ↔
      i₀ ⟨0, hd⟩ = j₀ :=
    ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
      fun h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  rw [extTheta_apply_cast hnN θ i₀, if_congr heq rfl rfl]

private lemma map_tensorInner_extTheta_eq {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (h2d : 2 * d ≤ n) (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {ρ : Measure ((Fin d → ℕ) → ℝ)}
    (hρ_exch : JointlyExchangeableTensor ρ (fun i y ↦ y i))
    (hlaw : ρ.map (tensorFinRestrict n) = P.map (fun ω i ↦ X i ω))
    {N : ℕ} (hnN : n ≤ N) (θ : (Fin d → Fin n) → ℝ) :
    ρ.map (fun y ↦ tensorInner (extTheta N θ) (fun i ↦ extTensorX N i y)) =
      P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) := by
  have hae := rectRestrict_ae_eq_self h2d hA1 hA2 hρ_exch hlaw
  have hX_aem : AEMeasurable (fun ω (i : Fin d → Fin n) ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hA1 i).1
  have hinner_eq : ∀ z : (Fin d → ℕ) → ℝ,
      tensorInner (extTheta N θ) (tensorFinRestrict N z) =
        tensorInner θ (tensorFinRestrict n z) := fun z ↦ by
    simp only [tensorInner_apply, tensorFinRestrict_apply]
    rw [sum_fin_ext hnN _ fun i hi ↦ by rw [extTheta_apply_not_lt θ hi, zero_mul]]
    exact Finset.sum_congr rfl fun i₀ _ ↦ by rw [extTheta_apply_cast hnN θ i₀]
  have h1 :
      ρ.map (fun y ↦ tensorInner (extTheta N θ) (fun i ↦ extTensorX N i y)) =
        ρ.map (fun y ↦ tensorInner θ (tensorFinRestrict n y)) := by
    refine Measure.map_congr (hae.mono fun y hy ↦ ?_)
    have hfn : (fun i : Fin d → Fin N ↦ extTensorX N i y) = tensorFinRestrict N y := by
      ext i; simp only [extTensorX, tensorFinRestrict_apply, hy, id_eq]
    change tensorInner (extTheta N θ) (fun i ↦ extTensorX N i y) =
      tensorInner θ (tensorFinRestrict n y)
    rw [hfn, hinner_eq y]
  have hm_lin : Measurable (fun u : (Fin d → Fin n) → ℝ ↦ tensorInner θ u) := by
    simp only [tensorInner_def]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  have h2 : (fun y : (Fin d → ℕ) → ℝ ↦ tensorInner θ (tensorFinRestrict n y)) =
      (fun u : (Fin d → Fin n) → ℝ ↦ tensorInner θ u) ∘ tensorFinRestrict n := rfl
  have h3 : (fun ω : Ω ↦ tensorInner θ (fun i ↦ X i ω)) =
      (fun u : (Fin d → Fin n) → ℝ ↦ tensorInner θ u) ∘ (fun ω k ↦ X k ω) := rfl
  rw [h1, h2, ← Measure.map_map hm_lin (measurable_tensorFinRestrict n), hlaw,
    h3, ← AEMeasurable.map_map_of_aemeasurable hm_lin.aemeasurable hX_aem]

private lemma variance_tensorInner_extTheta_eq {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (h2d : 2 * d ≤ n) (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {ρ : Measure ((Fin d → ℕ) → ℝ)} [IsProbabilityMeasure ρ]
    (hρ_exch : JointlyExchangeableTensor ρ (fun i y ↦ y i))
    (hlaw : ρ.map (tensorFinRestrict n) = P.map (fun ω i ↦ X i ω))
    {N : ℕ} (hnN : n ≤ N) (θ : (Fin d → Fin n) → ℝ) :
    variance (fun y ↦ tensorInner (extTheta N θ) (fun i ↦ extTensorX N i y)) ρ =
      variance (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) P := by
  have hY_A1 := isTensorA1_extTensorX h2d hA1 hA2 hρ_exch hlaw N
  have hX_meas : AEMeasurable (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) P := by
    have h1 := Finset.aemeasurable_sum (s := (Finset.univ : Finset (Fin d → Fin n)))
      (f := fun i ω ↦ θ i * X i ω) (μ := P) fun i _ ↦ aemeasurable_const.mul (hA1 i).1
    exact h1.congr (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [Finset.sum_apply, tensorInner_apply])
  have hY_meas :
      AEMeasurable (fun y ↦ tensorInner (extTheta N θ) (fun i ↦ extTensorX N i y)) ρ := by
    have h1 := Finset.aemeasurable_sum (s := (Finset.univ : Finset (Fin d → Fin N)))
      (f := fun i y ↦ extTheta N θ i * extTensorX N i y) (μ := ρ)
      fun i _ ↦ aemeasurable_const.mul (hY_A1 i).1
    exact h1.congr (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [Finset.sum_apply, tensorInner_apply])
  rw [← variance_id_map hY_meas, ← variance_id_map hX_meas,
    map_tensorInner_extTheta_eq h2d hA1 hA2 hρ_exch hlaw hnN θ]

end ExtensionHelpers

/-! ## Nonnegativity of `δ₀` and `Σ_s` for Infinitely Extendible Tensors -/

section Nonnegativity

/-- For an infinitely extendible random tensor `X` satisfying `IsTensorA1` and `IsTensorA2`,
the parameter `tensorSigma h2d s hsd P X` is nonnegative for every `s ≤ d`. -/
theorem tensorSigma_nonneg_of_infinitelyExtendible {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (h2d : 2 * d ≤ n) (s : ℕ) (hsd : s ≤ d) (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    (hExt : IsInfinitelyExtendibleTensor P X) :
    0 ≤ tensorSigma h2d s hsd P X := by
  obtain ⟨ρ, hρ_prob, hρ_exch, hlaw⟩ := hExt
  by_cases hd : 1 ≤ d
  · have hlim : Tendsto (fun N : ℕ ↦ -(8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (N : ℝ)))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun N : ℕ ↦ (8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d) / (N : ℝ))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h := hdiv.neg
      rwa [neg_zero] at h
    refine le_of_tendsto_of_tendsto hlim tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop n] with N hnN
    have h2N : 2 * d ≤ N := by omega
    have hneg := neg_le_tensorSigma hd h2N hsd
      (isTensorA1_extTensorX h2d hA1 hA2 hρ_exch hlaw N)
      (isTensorA2_extTensorX h2d hA1 hA2 hρ_exch hlaw N)
    rwa [tensorSigma_extTensorX_eq h2d hA1 hA2 hρ_exch hlaw hnN s hsd] at hneg
  · have hd0 : d = 0 := by omega
    subst hd0
    have hs0 : s = 0 := by omega
    subst hs0
    rw [tensorSigma_def, Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      one_mul, tensorDelta_def]
    have hidx : canonOverlapIdx h2d 0 (Nat.zero_le 0) = canonIdx₀ h2d := funext fun r ↦ Fin.elim0 r
    rw [hidx]
    exact integral_nonneg fun ω ↦ mul_self_nonneg _

/-- For an infinitely extendible random tensor `X` satisfying `IsTensorA1` and `IsTensorA2`,
the zero-overlap correlation `tensorDelta h2d 0 (Nat.zero_le d) P X` is nonnegative. -/
theorem tensorDelta_zero_nonneg_of_infinitelyExtendible {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (h2d : 2 * d ≤ n) (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    (hExt : IsInfinitelyExtendibleTensor P X) :
    0 ≤ tensorDelta h2d 0 (Nat.zero_le d) P X := by
  have hsig : tensorSigma h2d 0 (Nat.zero_le d) P X = tensorDelta h2d 0 (Nat.zero_le d) P X := by
    rw [tensorSigma_def, Fin.sum_univ_one]; simp
  rw [← hsig]
  exact tensorSigma_nonneg_of_infinitelyExtendible h2d 0 (Nat.zero_le d) hA1 hA2 hExt

end Nonnegativity

/-! ## Corollary `c12.9` and Its Zero-Correlation Specialization `(e12.42)` -/

section MainCorollary

/-- Higher-order error term `E''₃` in Corollary `c12.9` (`(e12.41)`). -/
noncomputable def extBerryEsseenE3 {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (hd : 1 ≤ d) (h2d : 2 * d ≤ n) (P : Measure Ω) (X : (Fin d → Fin n) → Ω → ℝ)
    (θ : (Fin d → Fin n) → ℝ) : ℝ :=
  let δ₁ : ℝ := tensorDelta h2d 1 hd P X
  3 * tensorKappa d * (1 / ((d : ℝ) * Real.sqrt δ₁)) *
    ∑ s ∈ Finset.Icc 2 d,
      if hsd : s ≤ d then
        (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
          Real.sqrt (tensorSigma h2d s hsd P X) * tensorSeminorm s hsd θ
      else 0

/-- Explicit formula for `extBerryEsseenE3`. -/
theorem extBerryEsseenE3_def {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (hd : 1 ≤ d) (h2d : 2 * d ≤ n) (P : Measure Ω) (X : (Fin d → Fin n) → Ω → ℝ)
    (θ : (Fin d → Fin n) → ℝ) :
    extBerryEsseenE3 hd h2d P X θ =
      3 * tensorKappa d * (1 / ((d : ℝ) * Real.sqrt (tensorDelta h2d 1 hd P X))) *
        ∑ s ∈ Finset.Icc 2 d,
          if hsd : s ≤ d then
            (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
              Real.sqrt (tensorSigma h2d s hsd P X) * tensorSeminorm s hsd θ
          else 0 := rfl

/-- **Corollary `c12.9` (`\label{c12.9}`, `\label{e12.37}`–`\label{e12.41}`)**: Berry–Esseen
normal-approximation bound for linear functionals `⟨θ, X⟩` of an infinitely extendible exchangeable
symmetric vanishing-diagonal random tensor `X` (`n ≥ 4d`, `‖θ‖₁ = 1`, `α ∈ (0, 1)`) under the
non-degeneracy condition `max (pc(X)^{α/2}, δ₀^α) < δ₁`. -/
theorem infinitely_extendible_berry_esseen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) (h4d : 4 * d ≤ n)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    (hExt : IsInfinitelyExtendibleTensor P X) {θ : (Fin d → Fin n) → ℝ} (hA3 : IsTensorA3 θ)
    (hθ1 : tensorSeminorm 1 hd θ = 1) {α : ℝ} (hα : 0 < α ∧ α < 1)
    (hnondeg : max (tensorPC hd h4d P X ^ (α / 2))
      (tensorDelta (by omega : 2 * d ≤ n) 0 (Nat.zero_le d) P X ^ α) <
      tensorDelta (by omega : 2 * d ≤ n) 1 hd P X) :
    let h2d : 2 * d ≤ n := by omega
    let δ₀ : ℝ := tensorDelta h2d 0 (Nat.zero_le d) P X
    let δ₁ : ℝ := tensorDelta h2d 1 hd P X
    let σSq : ℝ := variance (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) P
    let E''₁ : ℝ :=
      5 * tensorPC hd h4d P X ^ ((1 - α) / 2) +
      5 * δ₀ ^ (1 - α) +
      (δ₀ / ((d : ℝ) ^ 2 * δ₁)) * |tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 - 1|
    let E''₂ : ℝ :=
      (2 : ℝ) ^ 36 * ((∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) / δ₁ ^ (3 / 2 : ℝ)) *
      ∑ j : Fin n, |∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i| ^ 3
    kolmogorovSmirnovDist
        (P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω)))
        (gaussianReal 0 ⟨σSq, variance_nonneg _ _⟩) ≤
      E''₁ + E''₂ + extBerryEsseenE3 hd h2d P X θ := by
  intro h2d δ₀ δ₁ σSq E''₁ E''₂
  have h4pc := integrable_quad_of_nondeg hd h4d hA1 hα hnondeg
  have hδ0_nn : 0 ≤ δ₀ := tensorDelta_zero_nonneg_of_infinitelyExtendible h2d hA1 hA2 hExt
  obtain ⟨ρ, hρ_prob, hρ_exch, hlaw⟩ := hExt
  have hpc_nn : 0 ≤ tensorPC hd h4d P X := tensorPC_nonneg hd h4d P X
  have hδ1_pos : 0 < δ₁ :=
    (Real.rpow_nonneg hpc_nn (α / 2)).trans_lt ((le_max_left _ _).trans_lt hnondeg)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let C₁ : ℝ := 16 * (d : ℝ) * ((∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) + 1)
  have hlim_osc_base :
      Tendsto (fun N : ℕ ↦ Real.sqrt (tensorPC hd h4d P X) + C₁ / (N : ℝ) ^ (1 / 4 : ℝ))
        atTop (𝓝 (Real.sqrt (tensorPC hd h4d P X))) := by
    have hN14 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    have h := (tendsto_const_nhds (x := Real.sqrt (tensorPC hd h4d P X))).add
      ((tendsto_const_nhds (x := C₁)).div_atTop hN14)
    rwa [add_zero] at h
  have hlim_osc_α :
      Tendsto (fun N : ℕ ↦ (Real.sqrt (tensorPC hd h4d P X) + C₁ / (N : ℝ) ^ (1 / 4 : ℝ)) ^ α)
        atTop (𝓝 (tensorPC hd h4d P X ^ (α / 2))) := by
    have hval : Real.sqrt (tensorPC hd h4d P X) ^ α = tensorPC hd h4d P X ^ (α / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hpc_nn]; congr 1; ring
    rw [← hval]
    exact (Real.continuous_rpow_const hα.1.le).continuousAt.tendsto.comp hlim_osc_base
  have hev_osc : ∀ᶠ N : ℕ in atTop,
      (Real.sqrt (tensorPC hd h4d P X) + C₁ / (N : ℝ) ^ (1 / 4 : ℝ)) ^ α ≤ δ₁ :=
    (hlim_osc_α.eventually (Iio_mem_nhds ((le_max_left _ _).trans_lt hnondeg))).mono
      fun _ h ↦ h.le
  have hlim_B_α :
      Tendsto (fun N : ℕ ↦ (δ₀ + 4 * (d : ℝ) ^ 2 / (N : ℝ)) ^ α) atTop (𝓝 (δ₀ ^ α)) := by
    have hbase : Tendsto (fun N : ℕ ↦ δ₀ + 4 * (d : ℝ) ^ 2 / (N : ℝ)) atTop (𝓝 δ₀) := by
      have h := (tendsto_const_nhds (x := δ₀)).add
        ((tendsto_const_nhds (x := 4 * (d : ℝ) ^ 2)).div_atTop tendsto_natCast_atTop_atTop)
      rwa [add_zero] at h
    exact (Real.continuous_rpow_const hα.1.le).continuousAt.tendsto.comp hbase
  have hev_B : ∀ᶠ N : ℕ in atTop, (δ₀ + 4 * (d : ℝ) ^ 2 / (N : ℝ)) ^ α ≤ δ₁ :=
    (hlim_B_α.eventually (Iio_mem_nhds ((le_max_right _ _).trans_lt hnondeg))).mono
      fun _ h ↦ h.le
  have hlim_κ_α : Tendsto (fun N : ℕ ↦ (tensorKappa d / (N : ℝ)) ^ α) atTop (𝓝 0) := by
    have h := (Real.continuous_rpow_const hα.1.le).continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := tensorKappa d)).div_atTop tendsto_natCast_atTop_atTop)
    rwa [Real.zero_rpow hα.1.ne'] at h
  have hev_κ : ∀ᶠ N : ℕ in atTop, (tensorKappa d / (N : ℝ)) ^ α ≤ δ₁ :=
    (hlim_κ_α.eventually (Iio_mem_nhds hδ1_pos)).mono fun _ h ↦ h.le
  let upper : ℕ → ℝ := fun N ↦
    (5 * (Real.sqrt (tensorPC hd h4d P X) + C₁ / (N : ℝ) ^ (1 / 4 : ℝ)) ^ (1 - α) +
      5 * |δ₀| ^ (1 - α) +
      |δ₀ / ((d : ℝ) ^ 2 * δ₁) * (tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 - 1)| +
      6 * tensorKappa d / (N : ℝ) ^ (1 - α) +
      4 * (tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 / (N : ℝ))) +
    E''₂ +
    (3 * tensorKappa d * (1 / ((d : ℝ) * Real.sqrt δ₁)) *
      ∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
        (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
          Real.sqrt (tensorSigma h2d s hsd P X + 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (N : ℝ)) *
          tensorSeminorm s hsd θ else 0)
  have hev_bound : ∀ᶠ N : ℕ in atTop,
      kolmogorovSmirnovDist
        (P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω)))
        (gaussianReal 0 ⟨σSq, variance_nonneg _ _⟩) ≤ upper N := by
    filter_upwards [hev_osc, hev_B, hev_κ, eventually_ge_atTop (max n 1)] with
      N hN_osc hN_B hN_κ hNn
    have hnN : n ≤ N := (le_max_left n 1).trans hNn
    have h2N : 2 * d ≤ N := by omega
    have hYA1 := isTensorA1_extTensorX h2d hA1 hA2 hρ_exch hlaw N
    have hYA2 := isTensorA2_extTensorX h2d hA1 hA2 hρ_exch hlaw N
    have hθA3 := isTensorA3_extTheta (N := N) θ hA3
    have hθ1N : tensorSeminorm 1 hd (extTheta N θ) = 1 := by
      rw [tensorSeminorm_extTheta_eq hnN 1 hd θ, hθ1]
    have hδ0_N : tensorDelta h2N 0 (Nat.zero_le d) ρ (extTensorX N) = δ₀ :=
      tensorDelta_extTensorX_eq h2d hA1 hA2 hρ_exch hlaw hnN 0 (Nat.zero_le d)
    have hδ1_N : tensorDelta h2N 1 hd ρ (extTensorX N) = δ₁ :=
      tensorDelta_extTensorX_eq h2d hA1 hA2 hρ_exch hlaw hnN 1 hd
    have hosc_N := tensorOsc_extTensorX_le hd h4d hA1 hA2 hρ_exch hlaw hnN h4pc
    have hB_N : tensorB ρ (extTensorX N) ≤ δ₀ + 4 * (d : ℝ) ^ 2 / (N : ℝ) := by
      have hB := tensorB_le_abs_tensorDelta_zero_add hd h2N hYA1 hYA2
      rwa [hδ0_N, abs_of_nonneg hδ0_nn] at hB
    have hnondeg_N :
        max (max (tensorOsc hd h2N ρ (extTensorX N) ^ α) (tensorB ρ (extTensorX N) ^ α))
          ((tensorKappa d / (N : ℝ)) ^ α) ≤ tensorDelta h2N 1 hd ρ (extTensorX N) := by
      rw [hδ1_N]
      exact max_le (max_le
        ((Real.rpow_le_rpow (tensorOsc_nonneg hd h2N ρ (extTensorX N)) hosc_N hα.1.le).trans hN_osc)
        ((Real.rpow_le_rpow (tensorB_nonneg ρ (extTensorX N)) hB_N hα.1.le).trans hN_B)) hN_κ
    have hmain := main_berry_esseen hd h2N hYA1 hYA2 hθA3 hθ1N hα hnondeg_N
    dsimp only at hmain
    have hvar_eq := variance_tensorInner_extTheta_eq h2d hA1 hA2 hρ_exch hlaw hnN θ
    have hmap_eq := map_tensorInner_extTheta_eq h2d hA1 hA2 hρ_exch hlaw hnN θ
    rw [hmap_eq] at hmain
    have hgauss_eq :
        (gaussianReal 0 ⟨variance (fun y ↦ tensorInner (extTheta N θ)
          (fun i ↦ extTensorX N i y)) ρ, variance_nonneg _ _⟩) =
        gaussianReal 0 ⟨σSq, variance_nonneg _ _⟩ := congrArg (gaussianReal 0) (NNReal.eq hvar_eq)
    rw [hgauss_eq] at hmain
    refine hmain.trans ?_
    have hE1_N :
        (5 * tensorOsc hd h2N ρ (extTensorX N) ^ (1 - α) +
          5 * |tensorDelta h2N 0 (Nat.zero_le d) ρ (extTensorX N)| ^ (1 - α) +
          |tensorDelta h2N 0 (Nat.zero_le d) ρ (extTensorX N) /
            ((d : ℝ) ^ 2 * tensorDelta h2N 1 hd ρ (extTensorX N)) *
            (tensorSeminorm 0 (Nat.zero_le d) (extTheta N θ) ^ 2 - 1)| +
          6 * tensorKappa d / (N : ℝ) ^ (1 - α) +
          4 * (tensorSeminorm 0 (Nat.zero_le d) (extTheta N θ) ^ 2 / (N : ℝ))) ≤
        (5 * (Real.sqrt (tensorPC hd h4d P X) + C₁ / (N : ℝ) ^ (1 / 4 : ℝ)) ^ (1 - α) +
          5 * |δ₀| ^ (1 - α) +
          |δ₀ / ((d : ℝ) ^ 2 * δ₁) * (tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 - 1)| +
          6 * tensorKappa d / (N : ℝ) ^ (1 - α) +
          4 * (tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 / (N : ℝ))) := by
      rw [hδ0_N, hδ1_N, tensorSeminorm_extTheta_eq hnN 0 (Nat.zero_le d) θ]
      have hosc_rpow := Real.rpow_le_rpow
        (tensorOsc_nonneg hd h2N ρ (extTensorX N)) hosc_N (by linarith : 0 ≤ 1 - α)
      linarith
    have hE2_N :
        (2 : ℝ) ^ 36 * ((∫ y, |extTensorX N (canonIdx₀ h2N) y| ^ 3 ∂ρ) /
          tensorDelta h2N 1 hd ρ (extTensorX N) ^ (3 / 2 : ℝ)) *
          ∑ j : Fin N, |∑ i ∈ Finset.univ.filter
            (fun i : Fin d → Fin N ↦ i ⟨0, hd⟩ = j), extTheta N θ i| ^ 3 = E''₂ := by
      dsimp only [E''₂]
      rw [integral_abs_cube_canonIdx_extTensorX_eq h2d hA1 hA2 hρ_exch hlaw hnN, hδ1_N,
        sum_slice_cube_extTheta_eq hd hnN θ]
    have hE3_N :
        (3 * tensorKappa d * (1 / ((d : ℝ) * Real.sqrt (tensorDelta h2N 1 hd ρ (extTensorX N)))) *
          ∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
            (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
              Real.sqrt (tensorSigma h2N s hsd ρ (extTensorX N) +
                16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (N : ℝ)) *
              tensorSeminorm s hsd (extTheta N θ) else 0) =
        (3 * tensorKappa d * (1 / ((d : ℝ) * Real.sqrt δ₁)) *
          ∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
            (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
              Real.sqrt (tensorSigma h2d s hsd P X + 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (N : ℝ)) *
              tensorSeminorm s hsd θ else 0) := by
      rw [hδ1_N]; congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hsd
      · rw [tensorSigma_extTensorX_eq h2d hA1 hA2 hρ_exch hlaw hnN s hsd,
          tensorSeminorm_extTheta_eq hnN s hsd θ]
      · rfl
    dsimp only [upper]; linarith
  have hlim_E1_t1 :
      Tendsto (fun N : ℕ ↦ 5 * (Real.sqrt (tensorPC hd h4d P X) +
        C₁ / (N : ℝ) ^ (1 / 4 : ℝ)) ^ (1 - α))
        atTop (𝓝 (5 * tensorPC hd h4d P X ^ ((1 - α) / 2))) := by
    have hval : Real.sqrt (tensorPC hd h4d P X) ^ (1 - α) =
        tensorPC hd h4d P X ^ ((1 - α) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hpc_nn]; congr 1; ring
    have h1 := (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤
      1 - α)).continuousAt.tendsto.comp
      hlim_osc_base
    rw [hval] at h1
    exact tendsto_const_nhds.mul h1
  have hlim_E1_t4 : Tendsto (fun N : ℕ ↦ 6 * tensorKappa d / (N : ℝ) ^ (1 - α)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - α)).comp tendsto_natCast_atTop_atTop)
  have hlim_E1_t5 :
      Tendsto (fun N : ℕ ↦ 4 * (tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 / (N : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (4 : ℝ))).mul
      ((tendsto_const_nhds (x := tensorSeminorm 0 (Nat.zero_le d) θ ^ 2)).div_atTop
        tendsto_natCast_atTop_atTop)
    rwa [mul_zero] at h
  have hlim_E1 :
      Tendsto (fun N : ℕ ↦
        5 * (Real.sqrt (tensorPC hd h4d P X) + C₁ / (N : ℝ) ^ (1 / 4 : ℝ)) ^ (1 - α) +
        5 * |δ₀| ^ (1 - α) +
        |δ₀ / ((d : ℝ) ^ 2 * δ₁) * (tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 - 1)| +
        6 * tensorKappa d / (N : ℝ) ^ (1 - α) +
        4 * (tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 / (N : ℝ)))
        atTop (𝓝 E''₁) := by
    have hbase := (((hlim_E1_t1.add (tendsto_const_nhds (x := 5 * |δ₀| ^ (1 - α)))).add
      (tendsto_const_nhds (x := |δ₀ / ((d : ℝ) ^ 2 * δ₁) *
        (tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 - 1)|))).add hlim_E1_t4).add hlim_E1_t5
    have hEq_E1 :
        5 * tensorPC hd h4d P X ^ ((1 - α) / 2) + 5 * |δ₀| ^ (1 - α) +
          |δ₀ / ((d : ℝ) ^ 2 * δ₁) * (tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 - 1)| + 0 + 0 =
            E''₁ := by
      have hdiv_nn : 0 ≤ δ₀ / ((d : ℝ) ^ 2 * δ₁) := by positivity
      rw [abs_of_nonneg hδ0_nn, abs_mul, abs_of_nonneg hdiv_nn]
      dsimp only [E''₁]; ring
    rwa [hEq_E1] at hbase
  have hlim_E3 :
      Tendsto (fun N : ℕ ↦
        3 * tensorKappa d * (1 / ((d : ℝ) * Real.sqrt δ₁)) *
          ∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
            (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
              Real.sqrt (tensorSigma h2d s hsd P X + 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (N : ℝ)) *
              tensorSeminorm s hsd θ else 0)
        atTop (𝓝 (extBerryEsseenE3 hd h2d P X θ)) := by
    rw [extBerryEsseenE3_def]
    have hterm : ∀ s : ℕ, Tendsto
        (fun N : ℕ ↦ if hsd : s ≤ d then
          (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
            Real.sqrt (tensorSigma h2d s hsd P X + 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (N : ℝ)) *
            tensorSeminorm s hsd θ else 0)
        atTop (𝓝 (if hsd : s ≤ d then
          (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
            Real.sqrt (tensorSigma h2d s hsd P X) * tensorSeminorm s hsd θ else 0)) := fun s ↦ by
      split_ifs with hsd
      · have hbase :
            Tendsto (fun N : ℕ ↦ tensorSigma h2d s hsd P X +
              16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (N : ℝ))
              atTop (𝓝 (tensorSigma h2d s hsd P X)) := by
          have h := (tendsto_const_nhds (x := tensorSigma h2d s hsd P X)).add
            ((tendsto_const_nhds (x := 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d)).div_atTop
              tendsto_natCast_atTop_atTop)
          rwa [add_zero] at h
        exact (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hbase)).mul
          tendsto_const_nhds
      · exact tendsto_const_nhds
    have hsum : ∀ S : Finset ℕ, Tendsto
        (fun N : ℕ ↦ ∑ s ∈ S, if hsd : s ≤ d then
          (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
            Real.sqrt (tensorSigma h2d s hsd P X + 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (N : ℝ)) *
            tensorSeminorm s hsd θ else 0)
        atTop (𝓝 (∑ s ∈ S, if hsd : s ≤ d then
          (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
            Real.sqrt (tensorSigma h2d s hsd P X) * tensorSeminorm s hsd θ else 0)) := by
      intro S; induction S using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
      | @insert a S ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hterm a).add ih
    exact tendsto_const_nhds.mul (hsum (Finset.Icc 2 d))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ((hlim_E1.add tendsto_const_nhds).add hlim_E3)
    hev_bound

/-- Scale-invariant Corollary `c12.9`: Berry–Esseen estimate for any tensor `θ` satisfying
`IsTensorA3 θ` and `0 < tensorSeminorm 1 hd θ`, obtained by rescaling `θ` by `1 / ‖θ‖₁`. -/
theorem infinitely_extendible_berry_esseen_of_seminorm_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) (h4d : 4 * d ≤ n)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    (hExt : IsInfinitelyExtendibleTensor P X) {θ : (Fin d → Fin n) → ℝ} (hA3 : IsTensorA3 θ)
    (hθ1_pos : 0 < tensorSeminorm 1 hd θ) {α : ℝ} (hα : 0 < α ∧ α < 1)
    (hnondeg : max (tensorPC hd h4d P X ^ (α / 2))
      (tensorDelta (by omega : 2 * d ≤ n) 0 (Nat.zero_le d) P X ^ α) <
      tensorDelta (by omega : 2 * d ≤ n) 1 hd P X) :
    let h2d : 2 * d ≤ n := by omega
    let c : ℝ := tensorSeminorm 1 hd θ
    let δ₀ : ℝ := tensorDelta h2d 0 (Nat.zero_le d) P X
    let δ₁ : ℝ := tensorDelta h2d 1 hd P X
    let σSq : ℝ := variance (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) P
    let E''₁ : ℝ :=
      5 * tensorPC hd h4d P X ^ ((1 - α) / 2) +
      5 * δ₀ ^ (1 - α) +
      (δ₀ / ((d : ℝ) ^ 2 * δ₁)) * |(tensorSeminorm 0 (Nat.zero_le d) θ / c) ^ 2 - 1|
    let E''₂ : ℝ :=
      (2 : ℝ) ^ 36 * ((∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) / δ₁ ^ (3 / 2 : ℝ)) *
      ((∑ j : Fin n,
        |∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i| ^ 3) / c ^ 3)
    kolmogorovSmirnovDist
        (P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω)))
        (gaussianReal 0 ⟨σSq, variance_nonneg _ _⟩) ≤
      E''₁ + E''₂ + extBerryEsseenE3 hd h2d P X θ / c := by
  intro h2d c δ₀ δ₁ σSq E''₁ E''₂
  have hc_pos : 0 < c := hθ1_pos
  let θ' : (Fin d → Fin n) → ℝ := fun i ↦ c⁻¹ * θ i
  have hA3' : IsTensorA3 θ' :=
    ⟨fun i τ ↦ by dsimp only [θ']; rw [hA3.1 i τ],
      fun i hi ↦ by dsimp only [θ']; rw [hA3.2 i hi, mul_zero]⟩
  have hsem' : ∀ (s : ℕ) (hs : s ≤ d), tensorSeminorm s hs θ' = tensorSeminorm s hs θ / c := by
    intro s hs; rw [tensorSeminorm_def, tensorSeminorm_def]
    have hsum : (∑ j : Fin s → Fin n, (∑ i ∈ Finset.univ.filter (ExtendsPrefix hs j), θ' i) ^ 2) =
        (c⁻¹) ^ 2 * ∑ j : Fin s → Fin n,
          (∑ i ∈ Finset.univ.filter (ExtendsPrefix hs j), θ i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [θ']; rw [← Finset.mul_sum, mul_pow]
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hc_pos.le), div_eq_inv_mul]
  have hθ1' : tensorSeminorm 1 hd θ' = 1 := by rw [hsem' 1 hd]; exact div_self hc_pos.ne'
  have hmain := infinitely_extendible_berry_esseen hd h4d hA1 hA2 hExt hA3' hθ1' hα hnondeg
  dsimp only at hmain
  have hinner' : (fun ω ↦ tensorInner θ' (fun i ↦ X i ω)) =
      fun ω ↦ c⁻¹ * tensorInner θ (fun i ↦ X i ω) := by
    funext ω; simp only [tensorInner_apply, θ', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hvar' : variance (fun ω ↦ tensorInner θ' (fun i ↦ X i ω)) P = (c⁻¹) ^ 2 * σSq := by
    rw [hinner', variance_const_mul]
  let v : ℝ≥0 := ⟨σSq, variance_nonneg _ _⟩
  let v' : ℝ≥0 := ⟨variance (fun ω ↦ tensorInner θ' (fun i ↦ X i ω)) P, variance_nonneg _ _⟩
  have hks_eq :
      kolmogorovSmirnovDist (P.map (fun ω ↦ tensorInner θ' (fun i ↦ X i ω))) (gaussianReal 0 v') =
      kolmogorovSmirnovDist (P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω))) (gaussianReal 0 v) := by
    have hmeas_inner : AEMeasurable (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) P := by
      rw [show (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) = fun ω ↦ ∑ i, θ i * X i ω from
        funext fun _ ↦ tensorInner_apply _ _]
      exact (memLp_finsetSum Finset.univ fun i _ ↦
        (hA1.memLp_two i).const_mul (θ i)).aestronglyMeasurable.aemeasurable
    have _ : IsProbabilityMeasure (P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω))) :=
      (Measure.isProbabilityMeasure_map_iff hmeas_inner).mpr inferInstance
    symm
    rw [← kolmogorovSmirnovDist_map_affine (P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω)))
      (gaussianReal 0 v) (inv_pos.mpr hc_pos) 0]
    congr 1
    · rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hmeas_inner]
      congr 1; funext ω; simp only [Function.comp_apply, add_zero]; exact (congrFun hinner' ω).symm
    · simp only [add_zero]; rw [gaussianReal_map_const_mul, mul_zero]
      congr 1; apply NNReal.eq; change (c⁻¹) ^ 2 * σSq = _; exact hvar'.symm
  change kolmogorovSmirnovDist _ (gaussianReal 0 v) ≤ _; rw [← hks_eq]; refine hmain.trans_eq ?_
  have hcube' :
      (∑ j : Fin n, |∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ' i| ^ 3) =
        (∑ j : Fin n, |∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i| ^ 3) /
          c ^ 3 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [θ']; rw [← Finset.mul_sum, abs_mul, abs_of_pos (inv_pos.mpr hc_pos), mul_pow,
      inv_pow, div_eq_inv_mul]
  have hE3' : extBerryEsseenE3 hd h2d P X θ' = extBerryEsseenE3 hd h2d P X θ / c := by
    simp only [extBerryEsseenE3_def, Finset.sum_div, mul_div_assoc]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with hsd
    · rw [hsem' s hsd]; ring
    · rw [zero_div]
  dsimp only [E''₁, E''₂]; rw [hsem' 0 (Nat.zero_le d), hcube', hE3']

/-- Zero-correlation and zero-parallelepipedal-correlation specialization `(e12.42)` of
Corollary `c12.9`: when `δ₀ = 0`, `pc(X) = 0`, and `0 < δ₁`, the first error term `E''₁` vanishes
and `d_K(⟨θ, X⟩, N(0, σ²)) ≤ E''₂ + E''₃`. -/
theorem infinitely_extendible_zero_pc_berry_esseen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) (h4d : 4 * d ≤ n)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    (hExt : IsInfinitelyExtendibleTensor P X) {θ : (Fin d → Fin n) → ℝ} (hA3 : IsTensorA3 θ)
    (hθ1 : tensorSeminorm 1 hd θ = 1)
    (hδ0 : tensorDelta (by omega : 2 * d ≤ n) 0 (Nat.zero_le d) P X = 0)
    (hpc : tensorPC hd h4d P X = 0)
    (hδ1 : 0 < tensorDelta (by omega : 2 * d ≤ n) 1 hd P X) :
    let h2d : 2 * d ≤ n := by omega
    let δ₁ : ℝ := tensorDelta h2d 1 hd P X
    let σSq : ℝ := variance (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) P
    let E''₂ : ℝ :=
      (2 : ℝ) ^ 36 * ((∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) / δ₁ ^ (3 / 2 : ℝ)) *
      ∑ j : Fin n, |∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i| ^ 3
    kolmogorovSmirnovDist
        (P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω)))
        (gaussianReal 0 ⟨σSq, variance_nonneg _ _⟩) ≤
      E''₂ + extBerryEsseenE3 hd h2d P X θ := by
  intro h2d δ₁ σSq E''₂
  have hnondeg :
      max (tensorPC hd h4d P X ^ ((1 / 2 : ℝ) / 2))
        (tensorDelta h2d 0 (Nat.zero_le d) P X ^ (1 / 2 : ℝ)) < δ₁ := by
    rw [hpc, hδ0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), max_self]; exact hδ1
  have hmain := infinitely_extendible_berry_esseen hd h4d hA1 hA2 hExt hA3 hθ1
    (α := 1 / 2) ⟨by norm_num, by norm_num⟩ hnondeg
  dsimp only at hmain
  have hE1_zero :
      5 * tensorPC hd h4d P X ^ ((1 - (1 / 2 : ℝ)) / 2) +
        5 * tensorDelta h2d 0 (Nat.zero_le d) P X ^ (1 - (1 / 2 : ℝ)) +
        (tensorDelta h2d 0 (Nat.zero_le d) P X / ((d : ℝ) ^ 2 * δ₁)) *
          |tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 - 1| = 0 := by
    rw [hpc, hδ0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]; ring
  rw [hE1_zero, zero_add] at hmain; exact hmain

end MainCorollary

/-! ## Concrete Nontrivial Non-Vacuity Witness -/

section Witness

/-- Concrete nontrivial witness (`d = 1`, `n = 4`, `α = 1 / 2`, i.i.d. Rademacher variables on
`ℕ → Bool`, coordinate vector `θ = e₀`) jointly satisfying every hypothesis of
`infinitely_extendible_berry_esseen` with strictly positive variance `σSq = 1` and `δ₀ = 0`,
`pc = 0`, `δ₁ = 1`. -/
theorem exists_infinitely_extendible_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : (Fin 1 → Fin 4) → Ω → ℝ) (θ : (Fin 1 → Fin 4) → ℝ) (α : ℝ),
      Nontrivial Ω ∧ IsTensorA1 P X ∧ IsTensorA2 P X ∧ IsInfinitelyExtendibleTensor P X ∧
      IsTensorA3 θ ∧ tensorSeminorm 1 (le_refl 1) θ = 1 ∧ (0 < α ∧ α < 1) ∧
      max (tensorPC (le_refl 1) (by decide : 4 * 1 ≤ 4) P X ^ (α / 2))
        (tensorDelta (by decide : 2 * 1 ≤ 4) 0 (Nat.zero_le 1) P X ^ α) <
        tensorDelta (by decide : 2 * 1 ≤ 4) 1 (le_refl 1) P X ∧
      0 < variance (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) P := by
  let μ₀ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem, Set.mem_univ, mul_one]
    rw [← two_mul]; simp [ENNReal.mul_inv_cancel]⟩
  let P : Measure (Fin 4 → Bool) := Measure.pi (fun _ : Fin 4 ↦ μ₀)
  let P' : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let sign : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : (Fin 1 → Fin 4) → (Fin 4 → Bool) → ℝ := fun i ω ↦ sign (ω (i 0))
  let Y : (Fin 1 → ℕ) → (ℕ → Bool) → ℝ := fun i ω' ↦ sign (ω' (i 0))
  let z0 : Fin 4 := 0
  let θ : (Fin 1 → Fin 4) → ℝ := fun i ↦ if i 0 = z0 then 1 else 0
  have hsign_sq : ∀ b : Bool, sign b ^ 2 = 1 := fun b ↦ by cases b <;> norm_num [sign]
  have hsign_enorm : ∀ b : Bool, ‖sign b‖ₑ = 1 := fun b ↦ by cases b <;> simp [sign]
  have hint_μ₀ (f : Bool → ℝ) : ∫ b, f b ∂μ₀ = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
    rw [integral_add_measure ((integrable_dirac (by norm_num)).smul_measure (by simp))
      ((integrable_dirac (by norm_num)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; simp
  have hmeas_X : ∀ i : Fin 1 → Fin 4, Measurable (X i) := fun i ↦
    (Measurable.of_discrete (f := sign)).comp (measurable_pi_apply (i 0))
  have hmeas_Y : ∀ i : Fin 1 → ℕ, Measurable (Y i) := fun i ↦
    (Measurable.of_discrete (f := sign)).comp (measurable_pi_apply (i 0))
  have hX_mean : ∀ i : Fin 1 → Fin 4, ∫ ω, X i ω ∂P = 0 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin 4 ↦ μ₀) (i 0); dsimp only [X]
    rw [← integral_map (measurable_pi_apply (i 0)).aemeasurable
      (Measurable.of_discrete (f :=
        sign)).aestronglyMeasurable, hmp.map_eq, hint_μ₀]; norm_num [sign]
  have hA1 : IsTensorA1 P X := fun i ↦ ⟨(hmeas_X i).aemeasurable, hX_mean i,
    by simp only [X, hsign_sq, integral_const, probReal_univ, one_smul, le_refl],
    by simp only [X, hsign_enorm, ENNReal.one_rpow, lintegral_const, measure_univ, mul_one]
       exact ENNReal.one_lt_top⟩
  have hA2 : IsTensorA2 P X := by
    refine ⟨fun _ i τ ↦ by simp [X, Function.comp_apply, Fin.eq_zero (τ 0)], ?_,
      fun _ _ hi ↦ absurd (fun a b _ ↦ Subsingleton.elim a b) hi⟩
    rw [isExchangeableFinTensor_iff]; intro π
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin 4 ↦ μ₀) π.symm
    have hcomp : (fun ω (i : Fin 1 → Fin 4) ↦ X (π ∘ i) ω) =
        (fun ω (i : Fin 1 → Fin 4) ↦ X i ω) ∘
          (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ Bool) π.symm) := by
      funext ω i; simp [X, Function.comp_apply, MeasurableEquiv.piCongrLeft,
        Equiv.piCongrLeft_apply]
    rw [hcomp, ← Measure.map_map (Measurable.of_eval fun i ↦ hmeas_X i)
      (MeasurableEquiv.measurable _), hmp.map_eq]
  have hY_exch : JointlyExchangeableTensor P' Y := by
    rw [jointlyExchangeableTensor_iff]; intro σ
    have hmap := Measure.infinitePi_map_piCongrLeft (fun _ : ℕ ↦ μ₀) σ.symm
    have hcomp : (fun ω' (i : Fin 1 → ℕ) ↦ Y (σ ∘ i) ω') =
        (fun ω' (i : Fin 1 → ℕ) ↦ Y i ω') ∘
          (MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ Bool) σ.symm) := by
      funext ω' i; simp [Y, Function.comp_apply, MeasurableEquiv.piCongrLeft,
        Equiv.piCongrLeft_apply]
    rw [hcomp, ← Measure.map_map (Measurable.of_eval fun i ↦ hmeas_Y i)
      (MeasurableEquiv.measurable _), hmap]
  have hExt : IsInfinitelyExtendibleTensor P X := by
    refine IsInfinitelyExtendibleTensor.of_tensor P' Y (fun i ↦ (hmeas_Y i).aemeasurable) hY_exch ?_
    let emb : Fin 4 ↪ ℕ := Fin.valEmbedding
    have hmap := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ μ₀) emb.injective
    have hcomp : (fun ω' (i : Fin 1 → Fin 4) ↦ Y (fun r ↦ (i r : ℕ)) ω') =
        (fun ω (i : Fin 1 → Fin 4) ↦ X i ω) ∘ (fun ω' (k : Fin 4) ↦ ω' (emb k)) := rfl
    rw [hcomp, ← Measure.map_map (Measurable.of_eval fun i ↦ hmeas_X i)
      (Measurable.of_eval fun k ↦ measurable_pi_apply (emb k)), hmap, Measure.infinitePi_eq_pi]
  have hA3 : IsTensorA3 θ :=
    ⟨fun i τ ↦ by simp [θ, Function.comp_apply, Fin.eq_zero (τ 0)],
      fun _ hi ↦ absurd (fun a b _ ↦ Subsingleton.elim a b) hi⟩
  have hθ1 : tensorSeminorm 1 (le_refl 1) θ = 1 := by
    rw [tensorSeminorm_self, Finset.sum_eq_single (fun _ : Fin 1 ↦ z0)]
    · simp [θ]
    · intro i _ hne
      simp [θ, show i 0 ≠ z0 from fun h ↦ hne (funext fun r ↦ by rw [Fin.eq_zero r]; exact h)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hind_coord : iIndepFun (fun (k : Fin 4) (ω : Fin 4 → Bool) ↦ ω k) P :=
    iIndepFun_pi (μ := fun _ ↦ μ₀) (X := fun _ b ↦ b) (fun _ ↦ aemeasurable_id)
  have hδ0 : tensorDelta (by decide : 2 * 1 ≤ 4) 0 (Nat.zero_le 1) P X = 0 := by
    rw [tensorDelta_def]
    have hne : canonIdx₀ (by decide : 2 * 1 ≤ 4) 0 ≠
        canonOverlapIdx (by decide : 2 * 1 ≤ 4) 0 (Nat.zero_le 1) 0 := by decide
    have hind : IndepFun (X (canonIdx₀ (by decide : 2 * 1 ≤ 4)))
        (X (canonOverlapIdx (by decide : 2 * 1 ≤ 4) 0 (Nat.zero_le 1))) P :=
      (hind_coord.indepFun hne).comp (Measurable.of_discrete (f := sign))
        (Measurable.of_discrete (f := sign))
    rw [hind.integral_fun_mul_eq_mul_integral (hmeas_X _).aestronglyMeasurable
      (hmeas_X _).aestronglyMeasurable, hX_mean, zero_mul]
  have hδ1 : tensorDelta (by decide : 2 * 1 ≤ 4) 1 (le_refl 1) P X = 1 := by
    rw [tensorDelta_def, show canonOverlapIdx (by decide : 2 * 1 ≤ 4) 1 (le_refl 1) =
        canonIdx₀ (by decide : 2 * 1 ≤ 4) from funext fun r ↦ by fin_cases r; rfl]
    simp only [X, ← sq, hsign_sq, integral_const, probReal_univ, one_smul]
  have hpc : tensorPC (le_refl 1) (by decide : 4 * 1 ≤ 4) P X = 0 := by
    rw [tensorPC_def, hδ1, one_pow]
    have h1 : pcIdx₁ (le_refl 1) (by decide : 4 * 1 ≤ 4) 0 = 0 := Fin.ext (pcIdx₁_apply _ _ 0)
    have h2 : pcIdx₂ (le_refl 1) (by decide : 4 * 1 ≤ 4) 0 = 0 :=
      Fin.ext (pcIdx₂_apply_zero _ _ rfl)
    have h3 : pcIdx₃ (le_refl 1) (by decide : 4 * 1 ≤ 4) 0 = 1 := Fin.ext (pcIdx₃_apply _ _ 0)
    have h4 : pcIdx₄ (le_refl 1) (by decide : 4 * 1 ≤ 4) 0 = 1 :=
      Fin.ext (pcIdx₄_apply_zero _ _ rfl)
    have hpw : ∀ ω : Fin 4 → Bool,
        X (pcIdx₁ (le_refl 1) (by decide : 4 * 1 ≤ 4)) ω *
        X (pcIdx₂ (le_refl 1) (by decide : 4 * 1 ≤ 4)) ω *
        X (pcIdx₃ (le_refl 1) (by decide : 4 * 1 ≤ 4)) ω *
        X (pcIdx₄ (le_refl 1) (by decide : 4 * 1 ≤ 4)) ω = 1 := fun ω ↦ by
      simp only [X, h1, h2, h3, h4]
      rw [show sign (ω 0) * sign (ω 0) * sign (ω 1) * sign (ω 1) =
          sign (ω 0) ^ 2 * sign (ω 1) ^ 2 by ring, hsign_sq, hsign_sq, one_mul]
    simp only [hpw, integral_const, probReal_univ, one_smul, sub_self, abs_zero]
  have hnondeg :
      max (tensorPC (le_refl 1) (by decide : 4 * 1 ≤ 4) P X ^ ((1 / 2 : ℝ) / 2))
        (tensorDelta (by decide : 2 * 1 ≤ 4) 0 (Nat.zero_le 1) P X ^ (1 / 2 : ℝ)) <
        tensorDelta (by decide : 2 * 1 ≤ 4) 1 (le_refl 1) P X := by
    rw [hpc, hδ0, hδ1, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), max_self]
    norm_num
  have hvar_pos : 0 < variance (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) P := by
    have hfn : (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) = X (fun _ ↦ z0) := by
      funext ω; rw [tensorInner_apply, Finset.sum_eq_single (fun _ : Fin 1 ↦ z0)]
      · simp [θ]
      · intro i _ hne
        simp [θ, show i 0 ≠ z0 from fun h ↦ hne (funext fun r ↦ by rw [Fin.eq_zero r]; exact h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hfn, variance_eq_sub (hA1.memLp_two (fun _ ↦ z0)), hX_mean (fun _ ↦ z0),
      zero_pow two_ne_zero, sub_zero]
    simp only [Pi.pow_apply, X, hsign_sq, integral_const, probReal_univ, one_smul]; norm_num
  exact ⟨Fin 4 → Bool, inferInstance, P, inferInstance, X, θ, 1 / 2,
    ⟨⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ by simpa using congrFun h z0⟩⟩,
    hA1, hA2, hExt, hA3, hθ1, by norm_num, hnondeg, hvar_pos⟩

end Witness

end Papers.arxiv_2205_00708

