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

public import PaperLib.MeasureTheory.Group.CompactConvolution.Basic
public import PaperLib.MeasureTheory.Group.CompactConvolution.Convolution
public import PaperLib.RepresentationTheory.Compact.BochnerGodement.Pontryagin
public import PaperLib.Topology.Algebra.Group.CompactDiscreteDuality
public import Papers.arxiv_2204_09478.FourierSemigroup
public import Papers.arxiv_2204_09478.LoNgCriterion
public import TauCeti.Analysis.Bochner.BochnerTheorem
public import TauCeti.Analysis.PositiveDefinite.Function.GNS
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Data.ZMod.Basic

/-!
# Connection to Bochner's Theorem on Locally Compact Abelian Groups

This module formalizes Remark 5.3[1] (`Regularity.tex:750–759`) of M. N. N. Namboodiri,
*Regularity Of The Semi-group Of Regular Probability Measures On Compact Hausdorff Topological
Groups* (`arXiv:2204.09478v1`, 2022-04-20), which identifies Theorem 5.2 (the Lo–Ng criterion) as a
noncommutative analogue of Bochner's theorem on locally compact abelian groups.

## Main declarations

* `Papers.arxiv_2204_09478.IsCompactAbelianBochnerPositive`: positive-definiteness and
  normalization `F 1 = 1` for a function `F : PontryaginDual G → ℂ` on the discrete Pontryagin
  dual of a compact Hausdorff abelian topological group `G`.
* `Papers.arxiv_2204_09478.abelianCharacterDeltaSemigroup` and
  `Papers.arxiv_2204_09478.isLoNgPositive_abelianCharacterDeltaSemigroup`: embeds `F` onto
  `TauCeti.IrrepClass ℂ G` via `TauCeti.pontryaginDualEquivIrrepClass G` and proves via the GNS
  unitary representation (`TauCeti.IsPositiveDefiniteSub.gnsRepresentation`), Gelfand–Naimark
  duality (`gelfandTransform_isometry`), and compact-discrete Pontryagin duality
  (`PontryaginDual.compactEvalEquiv`) that Bochner positive definiteness of `F` implies Lo–Ng
  positivity of its `DeltaSemigroup G` lift.
* `isCompactAbelianBochnerPositive_iff_existsUnique_regularProbability` and
  `isCompactAbelianBochnerPositive_iff_existsUnique_regularProbability_conj`:
  derives the compact abelian Bochner theorem (`F` is the Fourier–Stieltjes character transform of
  a unique `μ : RegularProbabilityMeasure G` if and only if `F 1 = 1` and `F` is positive
  definite) directly from `existsUnique_fourierTransform_eq_of_isLoNgPositive` in both unconjugated
  and conjugate-character conventions.
* `Papers.arxiv_2204_09478.bochner_euclidean_bridge`: bridges to the Euclidean / Hilbert-space
  Bochner probability measure theorem (`TauCeti.bochner_probabilityMeasure`).
* `Papers.arxiv_2204_09478.not_literal_eq_five_five`: refutes the literal displayed equation in
  `Regularity.tex:754`.

## Source correspondence

* `Regularity.tex`:
  - Section 5, Remark 5.3[1] (`Regularity.tex:750–759`): `IsCompactAbelianBochnerPositive`,
    `abelianCharacterDeltaSemigroup`, `isLoNgPositive_abelianCharacterDeltaSemigroup`,
    `existsUnique_regularProbabilityMeasure_of_isCompactAbelianBochnerPositive`,
    `isCompactAbelianBochnerPositive_iff_existsUnique_regularProbability_conj`,
    `isCompactAbelianBochnerPositive_iff_existsUnique_regularProbability`,
    `bochner_euclidean_bridge`.

## Formalization Notes

* Erratum 5 (`README.md#formalization-notes`, `Regularity.tex:754`): the unnumbered displayed line
  typographically
  merges the definition of the abelian Fourier–Stieltjes transform
  `\hat{\mu}(\chi) = \int_G \overline{\chi(g)}\,\mu(dg)` and the positive-definiteness sum
  `\sum_{i,j} \overline{c_i} c_j F(\chi_j \chi_i^{-1}) \ge 0` into a single product inequality,
  refuted on `Multiplicative (ZMod 2)` by `not_literal_eq_five_five`.
-/

namespace Papers.arxiv_2204_09478

open Filter MeasureTheory
open scoped ComplexOrder InnerProductSpace

@[expose] public section

/-- **Positive definiteness and normalization on `PontryaginDual G`**: `F 1 = 1` (`F(\hat{e}) = 1`)
and every finite Hermitian form `∑_{i,j} \overline{c_i} c_j F(\chi_j / \chi_i)` is real and
nonnegative. -/
def IsCompactAbelianBochnerPositive {G : Type*} [CommGroup G] [TopologicalSpace G]
    (F : PontryaginDual G → ℂ) : Prop :=
  F 1 = 1 ∧
  ∀ (n : ℕ) (χ : Fin n → PontryaginDual G) (c : Fin n → ℂ),
    (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * F (χ j / χ i)).im = 0 ∧
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * F (χ j / χ i)).re

section CompactAbelianBochner

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Continuous complex-valued character `g ↦ (χ g : ℂ)` on `G`. -/
private noncomputable def charCMap (χ : PontryaginDual G) : C(G, ℂ) where
  toFun g := (χ g : ℂ)
  continuous_toFun := continuous_subtype_val.comp χ.continuous

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma charCMap_apply (χ : PontryaginDual G) (g : G) :
    charCMap χ g = (χ g : ℂ) := rfl

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- Lift of `F : PontryaginDual G → ℂ` to `DeltaSemigroup G` via
`TauCeti.pontryaginDualEquivIrrepClass G`. -/
noncomputable def abelianCharacterDeltaSemigroup (F : PontryaginDual G → ℂ) :
    DeltaSemigroup G :=
  fun π ↦ F ((TauCeti.pontryaginDualEquivIrrepClass G).symm π) • (1 : Matrix _ _ ℂ)

private lemma matrix_eq_trace_smul_one_of_dim_eq_one {d : ℕ} (hd : d = 1)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    M = M.trace • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  subst hd
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.trace]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma trace_repMatrix_eq_character (π : TauCeti.IrrepClass ℂ G) (g : G) :
    (repMatrix π g).trace =
      ContRepresentation.character (TauCeti.IrrepClass.model π).rep
        (TauCeti.IrrepClass.model π).continuous_rep g := by
  have hdef : repMatrix π g = matrixOfCLM ((TauCeti.IrrepClass.model π).rep g) := by
    ext j k
    rw [repMatrix_apply, matrixOfCLM_apply]
  rw [hdef, trace_matrixOfCLM, ContRepresentation.coe_character]
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma repMatrix_eq_character_smul_one (π : TauCeti.IrrepClass ℂ G) (g : G) :
    repMatrix π g =
      (((TauCeti.pontryaginDualEquivIrrepClass G).symm π) g : ℂ) • (1 : Matrix _ _ ℂ) := by
  let χ := (TauCeti.pontryaginDualEquivIrrepClass G).symm π
  have hπ : TauCeti.pontryaginDualEquivIrrepClass G χ = π :=
    (TauCeti.pontryaginDualEquivIrrepClass G).apply_symm_apply π
  have hdim : (TauCeti.IrrepClass.model π).dim = 1 := by
    rw [← hπ]
    exact TauCeti.dim_model_pontryaginDualEquivIrrepClass χ
  have htr : (repMatrix π g).trace = (χ g : ℂ) := by
    rw [trace_repMatrix_eq_character, ← hπ]
    exact TauCeti.character_model_pontryaginDualEquivIrrepClass_apply χ g
  rw [matrix_eq_trace_smul_one_of_dim_eq_one hdim (repMatrix π g), htr]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma isPositiveDefiniteSub_of_isCompactAbelianBochnerPositive
    {F : PontryaginDual G → ℂ} (hF : IsCompactAbelianBochnerPositive F) :
    TauCeti.IsPositiveDefiniteSub
      (fun x : Additive (PontryaginDual G) ↦ F (Additive.toMul x)) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c x
  have hpd := hF.2 n (fun k ↦ (Additive.toMul (x k))⁻¹) (fun k ↦ star (c k))
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, c i * starRingEnd ℂ (c j) *
        F (Additive.toMul (x i - x j))) =
      ∑ i : Fin n, ∑ j : Fin n, star (star (c i)) * star (c j) *
        F ((Additive.toMul (x j))⁻¹ / (Additive.toMul (x i))⁻¹) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have harg : Additive.toMul (x i - x j) =
        (Additive.toMul (x j))⁻¹ / (Additive.toMul (x i))⁻¹ := by
      rw [sub_eq_add_neg, toMul_add, toMul_neg, div_eq_mul_inv, inv_inv, mul_comm]
    rw [harg, star_star, RCLike.star_def]
  rw [hsum, Complex.nonneg_iff]
  exact ⟨hpd.2, hpd.1.symm⟩

private lemma star_linearIsometryEquiv_toCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) :
    star U.toLinearIsometry.toContinuousLinearMap =
      U.symm.toLinearIsometry.toContinuousLinearMap := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪U w, v⟫_ℂ = ⟪w, U.symm v⟫_ℂ
  calc ⟪U w, v⟫_ℂ = ⟪U w, U (U.symm v)⟫_ℂ := by simp
    _ = ⟪w, U.symm v⟫_ℂ := U.inner_map_map w (U.symm v)

omit [MeasurableSpace G] [BorelSpace G] in
open scoped IsMulCommutative in
private lemma cstar_charSum_norm_le {H C : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra C] [IsMulCommutative C]
    (f : C →⋆ₐ[ℂ] (H →L[ℂ] H)) (hf : Isometry f)
    (π0 : PontryaginDual G → C)
    (hπ0_one : π0 1 = 1)
    (hπ0_mul : ∀ χ₁ χ₂ : PontryaginDual G, π0 (χ₁ * χ₂) = π0 χ₁ * π0 χ₂)
    (hπ0_unit : ∀ χ : PontryaginDual G, π0 χ * star (π0 χ) = 1)
    (S : Finset (PontryaginDual G)) (a : PontryaginDual G → ℂ) :
    ‖∑ χ ∈ S, a χ • f (π0 χ)‖ ≤ ‖∑ χ ∈ S, a χ • charCMap χ‖ := by
  have hsum : (∑ χ ∈ S, a χ • f (π0 χ)) = f (∑ χ ∈ S, a χ • π0 χ) := by
    simp [map_sum, map_smul]
  rw [hsum, hf.norm_map_of_map_zero (map_zero f),
    ← (gelfandTransform_isometry C).norm_map_of_map_zero (map_zero _)]
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro ω
  have hω_circle : ∀ χ : PontryaginDual G, ‖ω (π0 χ)‖ = 1 := fun χ ↦ by
    have hunit : ω (π0 χ) * star (ω (π0 χ)) = 1 := by
      rw [← map_star, ← map_mul, hπ0_unit χ, map_one]
    have hsq : ‖ω (π0 χ)‖ ^ 2 = 1 := by
      rw [RCLike.star_def, Complex.mul_conj'] at hunit
      exact_mod_cast hunit
    nlinarith [norm_nonneg (ω (π0 χ))]
  let Φ : PontryaginDual (PontryaginDual G) :=
    { toFun := fun χ ↦ ⟨ω (π0 χ), mem_sphere_zero_iff_norm.mpr (hω_circle χ)⟩
      map_one' := by
        apply Subtype.ext
        change ω (π0 1) = 1
        rw [hπ0_one, map_one]
      map_mul' := fun χ₁ χ₂ ↦ by
        apply Subtype.ext
        change ω (π0 (χ₁ * χ₂)) = ω (π0 χ₁) * ω (π0 χ₂)
        rw [hπ0_mul, map_mul]
      continuous_toFun := continuous_of_discreteTopology }
  let gω : G := (PontryaginDual.compactEvalEquiv G).symm Φ
  have hgω : ∀ χ : PontryaginDual G, (χ gω : ℂ) = ω (π0 χ) := fun χ ↦
    congrArg Subtype.val (PontryaginDual.apply_compactEvalEquiv_symm Φ χ)
  have heval : WeakDual.gelfandTransform ℂ C (∑ χ ∈ S, a χ • π0 χ) ω =
      (∑ χ ∈ S, a χ • charCMap χ) gω := by
    change ω (∑ χ ∈ S, a χ • π0 χ) = (∑ χ ∈ S, a χ • charCMap χ) gω
    simp only [map_sum, map_smul, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, charCMap_apply, hgω, smul_eq_mul]
  rw [heval]
  exact ContinuousMap.norm_coe_le_norm _ gω

omit [MeasurableSpace G] [BorelSpace G] in
open scoped IsMulCommutative in
private lemma cstar_closure_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (A0 : StarSubalgebra ℂ (H →L[ℂ] H)) [IsMulCommutative A0]
    (U : PontryaginDual G → (H →L[ℂ] H))
    (hmem : ∀ χ : PontryaginDual G, U χ ∈ A0)
    (hU_one : U 1 = 1)
    (hU_mul : ∀ χ₁ χ₂ : PontryaginDual G, U (χ₁ * χ₂) = U χ₁ * U χ₂)
    (hU_star : ∀ χ : PontryaginDual G, star (U χ) = U χ⁻¹)
    (S : Finset (PontryaginDual G)) (a : PontryaginDual G → ℂ) :
    ‖∑ χ ∈ S, a χ • U χ‖ ≤ ‖∑ χ ∈ S, a χ • charCMap χ‖ := by
  let C : StarSubalgebra ℂ (H →L[ℂ] H) := A0.topologicalClosure
  let _ : IsMulCommutative C := StarSubalgebra.isMulCommutative_topologicalClosure A0
  let _ : CStarAlgebra C :=
    StarSubalgebra.cstarAlgebra C (h_closed := A0.isClosed_topologicalClosure)
  let π0 : PontryaginDual G → C := fun χ ↦
    ⟨U χ, StarSubalgebra.le_topologicalClosure A0 (hmem χ)⟩
  have hπ0_one : π0 1 = 1 := Subtype.ext hU_one
  have hπ0_mul : ∀ χ₁ χ₂ : PontryaginDual G, π0 (χ₁ * χ₂) = π0 χ₁ * π0 χ₂ :=
    fun χ₁ χ₂ ↦ Subtype.ext (hU_mul χ₁ χ₂)
  have hπ0_unit : ∀ χ : PontryaginDual G, π0 χ * star (π0 χ) = 1 := fun χ ↦ by
    apply Subtype.ext
    change U χ * star (U χ) = 1
    rw [hU_star, ← hU_mul, mul_inv_cancel, hU_one]
  exact cstar_charSum_norm_le C.subtype (fun _ _ ↦ rfl) π0 hπ0_one hπ0_mul hπ0_unit S a

omit [MeasurableSpace G] [BorelSpace G] in
private lemma opNorm_charSum_le_of_unitary_hom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PontryaginDual G → (H →L[ℂ] H))
    (hU_one : U 1 = 1)
    (hU_mul : ∀ χ₁ χ₂ : PontryaginDual G, U (χ₁ * χ₂) = U χ₁ * U χ₂)
    (hU_star : ∀ χ : PontryaginDual G, star (U χ) = U χ⁻¹)
    (S : Finset (PontryaginDual G)) (a : PontryaginDual G → ℂ) :
    ‖∑ χ ∈ S, a χ • U χ‖ ≤ ‖∑ χ ∈ S, a χ • charCMap χ‖ := by
  have hnorm_set : ∀ x ∈ Set.range U, IsStarNormal x := by
    rintro _ ⟨χ, rfl⟩
    refine ⟨?_⟩
    change star (U χ) * U χ = U χ * star (U χ)
    rw [hU_star, ← hU_mul, ← hU_mul, mul_comm]
  have hcomm_set : (Set.range U).Pairwise Commute := by
    rintro _ ⟨χ₁, rfl⟩ _ ⟨χ₂, rfl⟩ _
    change U χ₁ * U χ₂ = U χ₂ * U χ₁
    rw [← hU_mul, mul_comm, hU_mul]
  let _ : IsMulCommutative (StarAlgebra.adjoin ℂ (Set.range U)) :=
    CStarAlgebra.isMulCommutative_adjoin hnorm_set hcomm_set
  exact cstar_closure_norm_le (StarAlgebra.adjoin ℂ (Set.range U)) U
    (fun χ ↦ StarAlgebra.subset_adjoin ℂ _ ⟨χ, rfl⟩) hU_one hU_mul hU_star S a

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private def toMultAdd : PontryaginDual G →* Multiplicative (Additive (PontryaginDual G)) where
  toFun χ := Multiplicative.ofAdd (Additive.ofMul χ)
  map_one' := rfl
  map_mul' χ₁ χ₂ := by rw [ofMul_mul, ofAdd_add]

private lemma linearIsometryEquiv_inv_eq_symm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : H ≃ₗᵢ[ℂ] H) :
    e⁻¹ = e.symm :=
  inv_eq_of_mul_eq_one_right (LinearIsometryEquiv.ext e.apply_symm_apply)

omit [MeasurableSpace G] [BorelSpace G] in
private lemma opNorm_charSum_gns_inv_le {F : PontryaginDual G → ℂ}
    (hF : IsCompactAbelianBochnerPositive F)
    (S : Finset (PontryaginDual G)) (a : PontryaginDual G → ℂ) :
    let hpd := isPositiveDefiniteSub_of_isCompactAbelianBochnerPositive hF
    let W : PontryaginDual G → (hpd.gnsSpace →L[ℂ] hpd.gnsSpace) := fun χ ↦
      (hpd.gnsRepresentation
        (Multiplicative.ofAdd (Additive.ofMul χ⁻¹))).toLinearIsometry.toContinuousLinearMap
    ‖∑ χ ∈ S, a χ • W χ‖ ≤ ‖∑ χ ∈ S, a χ • charCMap χ‖ := by
  intro hpd W
  have hW_eq : ∀ χ : PontryaginDual G,
      W χ = (hpd.gnsRepresentation (toMultAdd χ⁻¹)).toLinearIsometry.toContinuousLinearMap :=
    fun _ ↦ rfl
  have hW_one : W 1 = 1 := by
    rw [hW_eq, inv_one, map_one, map_one]
    rfl
  have hW_mul : ∀ χ₁ χ₂ : PontryaginDual G, W (χ₁ * χ₂) = W χ₁ * W χ₂ := fun χ₁ χ₂ ↦ by
    simp only [hW_eq]
    have hmul : (χ₁ * χ₂)⁻¹ = χ₁⁻¹ * χ₂⁻¹ := by rw [mul_inv_rev, mul_comm]
    rw [hmul, map_mul, map_mul]
    rfl
  have hW_star : ∀ χ : PontryaginDual G, star (W χ) = W χ⁻¹ := fun χ ↦ by
    simp only [hW_eq, star_linearIsometryEquiv_toCLM, inv_inv]
    rw [← linearIsometryEquiv_inv_eq_symm, ← map_inv, ← map_inv, inv_inv]
  exact opNorm_charSum_le_of_unitary_hom W hW_one hW_mul hW_star S a

omit [MeasurableSpace G] [BorelSpace G] in
/-- **Bridge from Bochner positive definiteness to Lo–Ng positivity**: if `F` is normalized and
positive definite on `PontryaginDual G`, then `abelianCharacterDeltaSemigroup F` is Lo–Ng
positive. -/
theorem isLoNgPositive_abelianCharacterDeltaSemigroup {F : PontryaginDual G → ℂ}
    (hF : IsCompactAbelianBochnerPositive F) :
    IsLoNgPositive (abelianCharacterDeltaSemigroup F) := by
  classical
  intro Ω B hB g0
  let e := TauCeti.pontryaginDualEquivIrrepClass G
  let a : PontryaginDual G → ℂ := fun χ ↦
    if e χ ∈ Ω then ((χ g0 : ℂ) * (B (e χ)).trace) else 0
  let S : Finset (PontryaginDual G) := Ω.image e.symm
  let P : C(G, ℂ) := ∑ χ ∈ S, a χ • charCMap χ
  have hP_shift : ∀ g : G, P (g0⁻¹ * g) =
      ∑ π ∈ Ω, ((TauCeti.IrrepClass.model π).dim : ℂ) * (repMatrix π g * B π).trace := by
    intro g
    have hsum_P : P (g0⁻¹ * g) = ∑ χ ∈ S, a χ * (χ (g0⁻¹ * g) : ℂ) := by
      simp [P, Finset.sum_apply, charCMap_apply]
    rw [hsum_P]
    have hbij : ∑ χ ∈ S, a χ * (χ (g0⁻¹ * g) : ℂ) =
        ∑ π ∈ Ω, a (e.symm π) * ((e.symm π) (g0⁻¹ * g) : ℂ) :=
      Finset.sum_image fun _ _ _ _ h ↦ e.symm.injective h
    rw [hbij]
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    obtain ⟨χ, rfl⟩ := e.surjective π
    have hdim : (TauCeti.IrrepClass.model (e χ)).dim = 1 :=
      TauCeti.dim_model_pontryaginDualEquivIrrepClass χ
    have hrep : repMatrix (e χ) g = (χ g : ℂ) • (1 : Matrix _ _ ℂ) := by
      simpa [e] using repMatrix_eq_character_smul_one (e χ) g
    have hχ_mul : ((χ g0 : ℂ) * (B (e χ)).trace) * (χ (g0⁻¹ * g) : ℂ) =
        (χ g : ℂ) * (B (e χ)).trace := by
      have h1 : (χ g0 : ℂ) * (χ (g0⁻¹ * g) : ℂ) = (χ g : ℂ) := by
        rw [← Circle.coe_mul, ← map_mul, mul_inv_cancel_left]
      calc ((χ g0 : ℂ) * (B (e χ)).trace) * (χ (g0⁻¹ * g) : ℂ)
          = ((χ g0 : ℂ) * (χ (g0⁻¹ * g) : ℂ)) * (B (e χ)).trace := by ring
        _ = (χ g : ℂ) * (B (e χ)).trace := by rw [h1]
    simp only [a, e.symm_apply_apply, hπ, ↓reduceIte, hdim, Nat.cast_one, one_mul, hrep,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hχ_mul]
  have htarget :
      (∑ π ∈ Ω, ((TauCeti.IrrepClass.model π).dim : ℂ) *
        (repMatrix π g0 * abelianCharacterDeltaSemigroup F π * B π).trace) =
      ∑ χ ∈ S, F χ * a χ := by
    have hbij : ∑ χ ∈ S, F χ * a χ = ∑ π ∈ Ω, F (e.symm π) * a (e.symm π) :=
      Finset.sum_image fun _ _ _ _ h ↦ e.symm.injective h
    rw [hbij]
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    obtain ⟨χ, rfl⟩ := e.surjective π
    have hdim : (TauCeti.IrrepClass.model (e χ)).dim = 1 :=
      TauCeti.dim_model_pontryaginDualEquivIrrepClass χ
    have hrep : repMatrix (e χ) g0 = (χ g0 : ℂ) • (1 : Matrix _ _ ℂ) := by
      simpa [e] using repMatrix_eq_character_smul_one (e χ) g0
    simp only [a, abelianCharacterDeltaSemigroup, e, Equiv.symm_apply_apply, hπ, ↓reduceIte,
      hdim, Nat.cast_one, one_mul, hrep, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
  rw [htarget]
  have hP_pos : ∀ g : G, (P g).im = 0 ∧ 0 ≤ (P g).re := fun g ↦ by
    have hBg := hB (g0 * g)
    rw [fourierSynthesisMatrix_apply] at hBg
    have hshift := hP_shift (g0 * g)
    rw [inv_mul_cancel_left] at hshift
    rw [hshift]
    exact hBg
  let hpd := isPositiveDefiniteSub_of_isCompactAbelianBochnerPositive hF
  let W : PontryaginDual G → (hpd.gnsSpace →L[ℂ] hpd.gnsSpace) := fun χ ↦
    (hpd.gnsRepresentation
      (Multiplicative.ofAdd (Additive.ofMul χ⁻¹))).toLinearIsometry.toContinuousLinearMap
  let v₀ : hpd.gnsSpace := hpd.gnsVector 0
  have hv₀_inner : ⟪v₀, v₀⟫_ℂ = 1 := by
    dsimp only [v₀]
    rw [hpd.inner_gnsVector 0 0, sub_self]
    exact hF.1
  have hv₀_norm : ‖v₀‖ = 1 := by
    have h1 := congrArg norm hv₀_inner
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), norm_one] at h1
    nlinarith [norm_nonneg v₀]
  let S_inv : Finset (PontryaginDual G) := S.image (·⁻¹)
  let S' : Finset (PontryaginDual G) := insert 1 S_inv
  let b : PontryaginDual G → ℂ := fun χ ↦ if χ⁻¹ ∈ S then star (a χ⁻¹) else 0
  let TP : hpd.gnsSpace →L[ℂ] hpd.gnsSpace := ∑ χ ∈ S', b χ • W χ
  let z : ℂ := ∑ χ ∈ S, F χ * a χ
  have hinner_TP : ⟪TP v₀, v₀⟫_ℂ = z := by
    have hTP_apply : TP v₀ = ∑ χ ∈ S', b χ • W χ v₀ := by
      simp [TP]
    rw [hTP_apply, sum_inner]
    rw [← Finset.sum_subset (Finset.subset_insert 1 S_inv)]
    · have hbij : (∑ χ ∈ S_inv, ⟪b χ • W χ v₀, v₀⟫_ℂ) =
          ∑ ψ ∈ S, ⟪b ψ⁻¹ • W ψ⁻¹ v₀, v₀⟫_ℂ :=
        Finset.sum_image fun _ _ _ _ h ↦ inv_injective h
      rw [hbij]
      dsimp only [z]
      refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
      rw [inner_smul_left]
      have hWψ : ⟪W ψ⁻¹ v₀, v₀⟫_ℂ = F ψ := by
        change ⟪(hpd.gnsRepresentation
          (Multiplicative.ofAdd (Additive.ofMul ψ⁻¹⁻¹))) v₀, v₀⟫_ℂ = F ψ
        rw [inv_inv]
        exact (hpd.eq_inner_gnsRepresentation (Additive.ofMul ψ)).symm
      have hbψ : starRingEnd ℂ (b ψ⁻¹) = a ψ := by
        simp only [b, inv_inv, hψ, ↓reduceIte, ← RCLike.star_def, star_star]
      rw [hbψ, hWψ, mul_comm]
    · intro χ _ hχ
      have hnot : χ⁻¹ ∉ S :=
        fun hmem ↦ hχ (by simpa [S_inv] using Finset.mem_image_of_mem (·⁻¹) hmem)
      simp [b, hnot]
  have hP_eq_S' : (∑ χ ∈ S', b χ • charCMap χ) = P := by
    ext g
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, charCMap_apply,
      smul_eq_mul]
    rw [← Finset.sum_subset (Finset.subset_insert 1 S_inv)]
    · have hbij : ∑ χ ∈ S_inv, b χ * (χ g : ℂ) = ∑ ψ ∈ S, b ψ⁻¹ * (ψ⁻¹ g : ℂ) :=
        Finset.sum_image fun _ _ _ _ h ↦ inv_injective h
      rw [hbij]
      have hstarP : star (P g) = P g := Complex.ext (by simp) (by simp [(hP_pos g).1])
      have hsum_star : ∑ ψ ∈ S, b ψ⁻¹ * (ψ⁻¹ g : ℂ) = star (P g) := by
        simp only [P, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
          charCMap_apply, smul_eq_mul, star_sum, star_mul']
        refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
        have hinv_g : ((ψ⁻¹ g : Circle) : ℂ) = star (ψ g : ℂ) := by
          have h1 : ψ⁻¹ g = (ψ g)⁻¹ := rfl
          rw [h1, Circle.coe_inv_eq_conj, RCLike.star_def]
        simp only [b, inv_inv, hψ, ↓reduceIte, hinv_g]
      rw [hsum_star, hstarP]
    · intro χ _ hχ
      have hnot : χ⁻¹ ∉ S :=
        fun hmem ↦ hχ (by simpa [S_inv] using Finset.mem_image_of_mem (·⁻¹) hmem)
      simp [b, hnot]
  have hbound : ∀ c : ℂ, ‖star c - z‖ ≤ ‖c • (1 : C(G, ℂ)) - P‖ := by
    intro c
    let b' : PontryaginDual G → ℂ := fun χ ↦ (if χ = 1 then c else 0) - b χ
    have hdiff_op : c • (1 : hpd.gnsSpace →L[ℂ] hpd.gnsSpace) - TP = ∑ χ ∈ S', b' χ • W χ := by
      have hW1 : W 1 = 1 := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        dsimp only [W]
        have h1 : Multiplicative.ofAdd (Additive.ofMul (1 : PontryaginDual G)⁻¹) = 1 := by simp
        rw [h1, map_one]
        rfl
      simp only [b', sub_smul, Finset.sum_sub_distrib, TP]
      congr 1
      rw [Finset.sum_eq_single 1]
      · simp [hW1]
      · intro χ _ hχ
        simp [hχ]
      · intro hnot
        exact absurd (Finset.mem_insert_self 1 S_inv) hnot
    have hdiff_fn : c • (1 : C(G, ℂ)) - P = ∑ χ ∈ S', b' χ • charCMap χ := by
      have hc1 : (1 : C(G, ℂ)) = charCMap 1 := by ext g; simp [charCMap]
      rw [← hP_eq_S']
      simp only [b', sub_smul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single 1]
      · simp [hc1]
      · intro χ _ hχ
        simp [hχ]
      · intro hnot
        exact absurd (Finset.mem_insert_self 1 S_inv) hnot
    have hinner_diff : ⟪(c • (1 : hpd.gnsSpace →L[ℂ] hpd.gnsSpace) - TP) v₀, v₀⟫_ℂ =
        star c - z := by
      change ⟪c • v₀ - TP v₀, v₀⟫_ℂ = star c - z
      rw [inner_sub_left, inner_smul_left, hv₀_inner, mul_one, hinner_TP, ← RCLike.star_def]
    have hnorm_inner : ‖star c - z‖ ≤ ‖c • (1 : hpd.gnsSpace →L[ℂ] hpd.gnsSpace) - TP‖ := by
      rw [← hinner_diff]
      calc ‖⟪(c • (1 : hpd.gnsSpace →L[ℂ] hpd.gnsSpace) - TP) v₀, v₀⟫_ℂ‖
          ≤ ‖(c • (1 : hpd.gnsSpace →L[ℂ] hpd.gnsSpace) - TP) v₀‖ * ‖v₀‖ :=
            norm_inner_le_norm _ _
        _ ≤ (‖c • (1 : hpd.gnsSpace →L[ℂ] hpd.gnsSpace) - TP‖ * ‖v₀‖) * ‖v₀‖ := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖c • (1 : hpd.gnsSpace →L[ℂ] hpd.gnsSpace) - TP‖ := by
            simp [hv₀_norm]
    refine hnorm_inner.trans ?_
    rw [hdiff_op, hdiff_fn]
    exact opNorm_charSum_gns_inv_le hF S' b'
  have hP_le : ∀ g : G, 0 ≤ (P g).re ∧ (P g).re ≤ ‖P‖ := fun g ↦ by
    refine ⟨(hP_pos g).2, ?_⟩
    have habs : |(P g).re| ≤ ‖P g‖ := Complex.abs_re_le_norm (P g)
    exact (le_abs_self _).trans (habs.trans (ContinuousMap.norm_coe_le_norm P g))
  have hz_re : 0 ≤ z.re := by
    have hb0 := hbound (‖P‖ : ℂ)
    have hstar0 : star (‖P‖ : ℂ) = (‖P‖ : ℂ) := by simp
    rw [hstar0] at hb0
    have hfn_le : ‖(‖P‖ : ℂ) • (1 : C(G, ℂ)) - P‖ ≤ ‖P‖ := by
      rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      intro g
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one]
      have hdiff_eq : (‖P‖ : ℂ) - P g = ((‖P‖ - (P g).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [(hP_pos g).1]
      rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (hP_le g).2)]
      linarith [(hP_le g).1]
    have hre_le : ‖P‖ - z.re ≤ ‖P‖ := by
      have h1 : ‖P‖ - z.re = ((‖P‖ : ℂ) - z).re := by simp
      rw [h1]
      exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hb0.trans hfn_le))
    linarith
  have hz_im : z.im = 0 := by
    by_contra him_ne
    let t : ℝ := ((‖P‖ - z.re) ^ 2 + z.im ^ 2 - ‖P‖ ^ 2 - 1) / (2 * z.im)
    let c : ℂ := ⟨‖P‖, -t⟩
    have hstar_c : star c = ⟨‖P‖, t⟩ := by
      apply Complex.ext <;> simp [c]
    have hb_t := hbound c
    have hfn_sq : ‖c • (1 : C(G, ℂ)) - P‖ ^ 2 ≤ ‖P‖ ^ 2 + t ^ 2 := by
      have hle_norm : ‖c • (1 : C(G, ℂ)) - P‖ ≤ Real.sqrt (‖P‖ ^ 2 + t ^ 2) := by
        rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]
        intro g
        simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
          smul_eq_mul, mul_one]
        rw [← Real.sqrt_sq (norm_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre_g : (c - P g).re = ‖P‖ - (P g).re := by simp [c]
        have him_g : (c - P g).im = -t := by simp [c, (hP_pos g).1]
        rw [hre_g, him_g]
        have hsq_re : (‖P‖ - (P g).re) ^ 2 ≤ ‖P‖ ^ 2 := by
          nlinarith [(hP_le g).1, (hP_le g).2]
        nlinarith
      calc ‖c • (1 : C(G, ℂ)) - P‖ ^ 2 ≤ (Real.sqrt (‖P‖ ^ 2 + t ^ 2)) ^ 2 := by
            gcongr
        _ = ‖P‖ ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hsq_lhs : (‖P‖ - z.re) ^ 2 + (t - z.im) ^ 2 ≤ ‖P‖ ^ 2 + t ^ 2 := by
      have h1 : ‖star c - z‖ ^ 2 = (‖P‖ - z.re) ^ 2 + (t - z.im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre1 : (star c - z).re = ‖P‖ - z.re := by simp [hstar_c]
        have him1 : (star c - z).im = t - z.im := by simp [hstar_c]
        rw [hre1, him1]
        ring
      rw [← h1]
      exact (sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
        exact hb_t)).trans hfn_sq
    have h2z : 2 * z.im ≠ 0 := mul_ne_zero two_ne_zero him_ne
    have ht_mul : 2 * z.im * t = (‖P‖ - z.re) ^ 2 + z.im ^ 2 - ‖P‖ ^ 2 - 1 :=
      mul_div_cancel₀ _ h2z
    have hlhs_eval : (‖P‖ - z.re) ^ 2 + (t - z.im) ^ 2 = ‖P‖ ^ 2 + t ^ 2 + 1 := by
      linear_combination -ht_mul
    linarith [hsq_lhs, hlhs_eval]
  exact ⟨hz_im, hz_re⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma pontryaginDualEquivIrrepClass_symm_trivialIrrepClass :
    (TauCeti.pontryaginDualEquivIrrepClass G).symm (trivialIrrepClass G) = 1 := by
  rw [TauCeti.pontryaginDualEquivIrrepClass_symm_apply]
  ext g
  rw [TauCeti.coe_pontryaginDualOfIrrepModel_apply, ← trace_repMatrix_eq_character,
    repMatrix_trivialIrrepClass, Matrix.trace_one, Fintype.card_fin, dim_trivialIrrepClass]
  simp

omit [T2Space G] in
private lemma trace_fourierTransform_eq_integral (μ : RegularProbabilityMeasure G)
    (π : TauCeti.IrrepClass ℂ G) :
    (fourierTransform μ π).trace = ∫ g : G, (repMatrix π g⁻¹).trace ∂μ.toMeasure := by
  have hentry : ∀ i : Fin (TauCeti.IrrepClass.model π).dim,
      fourierTransform μ π i i = ∫ g : G, repMatrix π g⁻¹ i i ∂μ.toMeasure := fun i ↦ by
    let b := EuclideanSpace.basisFun (Fin (TauCeti.IrrepClass.model π).dim) ℂ
    have h1 : fourierTransform μ π i i =
        ⟪b i, fourierOp μ (TauCeti.IrrepClass.model π) (b i)⟫_ℂ := by
      rw [fourierTransform_apply, matrixOfCLM_apply]
    have hcont : Continuous fun g : G ↦ (TauCeti.IrrepClass.model π).rep g⁻¹ (b i) :=
      ((TauCeti.IrrepClass.model π).continuous_rep.comp continuous_inv).clm_apply continuous_const
    have hcomm :=
      (innerSL ℂ (b i)).integral_comp_comm
        (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (μ := μ.toMeasure)
    dsimp only [innerSL_apply_apply] at hcomm
    rw [h1, fourierOp_apply, ← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    exact (repMatrix_apply π g⁻¹ i i).symm
  simp only [Matrix.trace, Matrix.diag_apply, hentry]
  refine (integral_finsetSum Finset.univ fun i _ ↦ ?_).symm
  have hcont : Continuous fun g : G ↦ repMatrix π g⁻¹ i i := by
    have hfun : (fun g : G ↦ repMatrix π g⁻¹ i i) = fun g ↦
        ⟪EuclideanSpace.basisFun (Fin (TauCeti.IrrepClass.model π).dim) ℂ i,
          (TauCeti.IrrepClass.model π).rep g⁻¹
            (EuclideanSpace.basisFun (Fin (TauCeti.IrrepClass.model π).dim) ℂ i)⟫_ℂ := by
      ext g
      exact repMatrix_apply π g⁻¹ i i
    rw [hfun]
    exact continuous_const.inner
      (((TauCeti.IrrepClass.model π).continuous_rep.comp continuous_inv).clm_apply
        continuous_const)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Compact Abelian Bochner Theorem (Existence and Uniqueness, Conjugate-Character Form)**: for
any compact Hausdorff abelian topological group `G` and any `F : PontryaginDual G → ℂ` satisfying
`IsCompactAbelianBochnerPositive F`, there exists a unique regular probability measure
`μ : RegularProbabilityMeasure G` whose Fourier–Stieltjes transform
`χ ↦ ∫ g : G, star (χ g : ℂ) ∂μ.toMeasure` equals `F`. -/
theorem existsUnique_regularProbabilityMeasure_of_isCompactAbelianBochnerPositive
    {F : PontryaginDual G → ℂ} (hF : IsCompactAbelianBochnerPositive F) :
    ∃! μ : RegularProbabilityMeasure G,
      ∀ χ : PontryaginDual G, ∫ g : G, star (χ g : ℂ) ∂μ.toMeasure = F χ := by
  have h1 : abelianCharacterDeltaSemigroup F (trivialIrrepClass G) = 1 := by
    rw [abelianCharacterDeltaSemigroup, pontryaginDualEquivIrrepClass_symm_trivialIrrepClass, hF.1,
      one_smul]
  obtain ⟨μ, hμ, huniq⟩ := existsUnique_fourierTransform_eq_of_isLoNgPositive
    (isLoNgPositive_abelianCharacterDeltaSemigroup hF) h1
  let e := TauCeti.pontryaginDualEquivIrrepClass G
  have hμ_char : ∀ χ : PontryaginDual G, ∫ g : G, star (χ g : ℂ) ∂μ.toMeasure = F χ := by
    intro χ
    have hπ := congrFun hμ (e χ)
    have htr := congrArg Matrix.trace hπ
    have hdim : (TauCeti.IrrepClass.model (e χ)).dim = 1 :=
      TauCeti.dim_model_pontryaginDualEquivIrrepClass χ
    have hrep : ∀ g : G, (repMatrix (e χ) g⁻¹).trace = star (χ g : ℂ) := fun g ↦ by
      rw [trace_repMatrix_eq_character, TauCeti.character_model_pontryaginDualEquivIrrepClass_apply,
        map_inv, Circle.coe_inv_eq_conj, RCLike.star_def]
    have hlhs : (fourierTransform μ (e χ)).trace = ∫ g : G, star (χ g : ℂ) ∂μ.toMeasure := by
      rw [trace_fourierTransform_eq_integral]
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      dsimp only
      exact hrep g
    have hrhs : (abelianCharacterDeltaSemigroup F (e χ)).trace = F χ := by
      rw [abelianCharacterDeltaSemigroup, e.symm_apply_apply, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, hdim]
      simp
    rw [hlhs, hrhs] at htr
    exact htr
  refine ⟨μ, hμ_char, fun ν hν ↦ huniq ν ?_⟩
  funext π
  let χ := e.symm π
  have hπ : e χ = π := e.apply_symm_apply π
  rw [← hπ]
  have hdim : (TauCeti.IrrepClass.model (e χ)).dim = 1 :=
    TauCeti.dim_model_pontryaginDualEquivIrrepClass χ
  have hft_eq :
      fourierTransform ν (e χ) =
        (∫ g : G, star (χ g : ℂ) ∂ν.toMeasure) • (1 : Matrix _ _ ℂ) := by
    rw [matrix_eq_trace_smul_one_of_dim_eq_one hdim (fourierTransform ν (e χ)),
      trace_fourierTransform_eq_integral]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    dsimp only
    rw [trace_repMatrix_eq_character, TauCeti.character_model_pontryaginDualEquivIrrepClass_apply,
      map_inv, Circle.coe_inv_eq_conj, RCLike.star_def]
  rw [hft_eq, hν χ, abelianCharacterDeltaSemigroup, e.symm_apply_apply]

omit [IsTopologicalGroup G] [T2Space G] in
/-- **Necessity of Bochner positive definiteness**: the Fourier–Stieltjes character transform of
any regular probability measure `μ : RegularProbabilityMeasure G` satisfies
`IsCompactAbelianBochnerPositive`. -/
theorem isCompactAbelianBochnerPositive_of_forall_integral_eq
    (μ : RegularProbabilityMeasure G) {F : PontryaginDual G → ℂ}
    (hF : ∀ χ : PontryaginDual G, ∫ g : G, star (χ g : ℂ) ∂μ.toMeasure = F χ) :
    IsCompactAbelianBochnerPositive F := by
  refine ⟨?_, ?_⟩
  · rw [← hF 1]
    simp [probReal_univ]
  · intro n χ c
    have hint : ∀ i j : Fin n,
        Integrable (fun g : G ↦ star (c i) * c j * star (charCMap (χ j / χ i) g)) μ.toMeasure :=
      fun i j ↦
        (continuous_const.mul
          (continuous_star.comp
            (charCMap (χ j / χ i)).continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hsum_int :
        (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * F (χ j / χ i)) =
        ∫ g : G,
          ((Complex.normSq (∑ i : Fin n, c i * star (χ i g : ℂ)) : ℝ) : ℂ) ∂μ.toMeasure := by
      have hterm : ∀ i j : Fin n,
          star (c i) * c j * F (χ j / χ i) =
            ∫ g : G, star (c i) * c j * star (charCMap (χ j / χ i) g) ∂μ.toMeasure :=
        fun i j ↦ by
          rw [← hF (χ j / χ i), ← integral_const_mul]
          rfl
      simp_rw [hterm]
      have hrow : ∀ i : Fin n,
          (∑ j : Fin n, ∫ g : G, star (c i) * c j * star (charCMap (χ j / χ i) g) ∂μ.toMeasure) =
          ∫ g : G, ∑ j : Fin n, star (c i) * c j * star (charCMap (χ j / χ i) g) ∂μ.toMeasure :=
        fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
      simp_rw [hrow]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      dsimp only
      have hnormSq : ∀ w : ℂ, ((Complex.normSq w : ℝ) : ℂ) = star w * w := fun w ↦ by
        rw [← Complex.mul_conj w, RCLike.star_def, mul_comm]
      rw [hnormSq, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdiv_g : star (charCMap (χ j / χ i) g) = star (χ j g : ℂ) * (χ i g : ℂ) := by
        have h1 : charCMap (χ j / χ i) g = (χ j g : ℂ) * star (χ i g : ℂ) := by
          change (((χ j / χ i) g : Circle) : ℂ) = _
          have h2 : (χ j / χ i) g = χ j g * (χ i g)⁻¹ := by rw [div_eq_mul_inv]; rfl
          rw [h2, Circle.coe_mul, Circle.coe_inv_eq_conj, RCLike.star_def]
        rw [h1, star_mul', star_star]
      rw [hdiv_g, star_mul', star_star]
      ring
    rw [hsum_int]
    let fC : C(G, ℂ) := ∑ i : Fin n, c i • star (charCMap (χ i))
    let fRe : C(G, ℝ) := ⟨fun g ↦ Complex.normSq (fC g),
      Complex.continuous_normSq.comp fC.continuous⟩
    have hfC_apply : ∀ g : G, fC g = ∑ i : Fin n, c i * star (χ i g : ℂ) := fun g ↦ by
      simp [fC, charCMap_apply]
    have hfRe_int : Integrable fRe μ.toMeasure :=
      fRe.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hofReal :
        (∫ g : G,
          ((Complex.normSq (∑ i : Fin n, c i * star (χ i g : ℂ)) : ℝ) : ℂ) ∂μ.toMeasure) =
        ((∫ g : G, fRe g ∂μ.toMeasure : ℝ) : ℂ) := by
      have heq :
          (fun g : G ↦ ((Complex.normSq (∑ i : Fin n, c i * star (χ i g : ℂ)) : ℝ) : ℂ)) =
          fun g : G ↦ (fRe g : ℂ) := by
        ext g
        simp [fRe, hfC_apply]
      rw [heq]
      exact Complex.ofRealCLM.integral_comp_comm hfRe_int (μ := μ.toMeasure)
    rw [hofReal]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    exact integral_nonneg fun g ↦ Complex.normSq_nonneg _

/-- **Compact Abelian Bochner Equivalence (Conjugate-Character Convention)**: on a compact Hausdorff
abelian topological group `G`, `F : PontryaginDual G → ℂ` equals the conjugate-character
Fourier–Stieltjes transform `χ ↦ ∫ g, star (χ g : ℂ) ∂μ` of a unique regular probability measure
`μ` if and only if `F 1 = 1` and `F` is positive definite. -/
theorem isCompactAbelianBochnerPositive_iff_existsUnique_regularProbability_conj
    (F : PontryaginDual G → ℂ) :
    IsCompactAbelianBochnerPositive F ↔
      ∃! μ : RegularProbabilityMeasure G,
        ∀ χ : PontryaginDual G, ∫ g : G, star (χ g : ℂ) ∂μ.toMeasure = F χ :=
  ⟨existsUnique_regularProbabilityMeasure_of_isCompactAbelianBochnerPositive,
    fun ⟨μ, hμ, _⟩ ↦ isCompactAbelianBochnerPositive_of_forall_integral_eq μ hμ⟩

/-- **Compact Abelian Bochner Equivalence (Unconjugated Convention)**: on a compact Hausdorff
abelian topological group `G`, `F : PontryaginDual G → ℂ` is the character Fourier transform
`χ ↦ ∫ g, (χ g : ℂ) ∂μ` of a unique regular probability measure `μ` if and only if `F 1 = 1` and
`F` is positive definite. -/
theorem isCompactAbelianBochnerPositive_iff_existsUnique_regularProbability
    (F : PontryaginDual G → ℂ) :
    IsCompactAbelianBochnerPositive F ↔
      ∃! μ : RegularProbabilityMeasure G,
        ∀ χ : PontryaginDual G, ∫ g : G, (χ g : ℂ) ∂μ.toMeasure = F χ := by
  have hinv_iff : IsCompactAbelianBochnerPositive F ↔
      IsCompactAbelianBochnerPositive (fun χ : PontryaginDual G ↦ F χ⁻¹) := by
    constructor
    · rintro ⟨h1, hpd⟩
      refine ⟨by simpa using h1, fun n χ c ↦ ?_⟩
      simpa [div_eq_mul_inv, mul_comm] using hpd n (fun i ↦ (χ i)⁻¹) c
    · rintro ⟨h1, hpd⟩
      refine ⟨by simpa using h1, fun n χ c ↦ ?_⟩
      simpa [div_eq_mul_inv, mul_comm] using hpd n (fun i ↦ (χ i)⁻¹) c
  rw [hinv_iff, isCompactAbelianBochnerPositive_iff_existsUnique_regularProbability_conj]
  refine existsUnique_congr fun μ ↦ ?_
  have hpt1 : ∀ (χ : PontryaginDual G) (g : G), star ((χ⁻¹ g : Circle) : ℂ) = (χ g : ℂ) :=
    fun χ g ↦ by
      have hinv : χ⁻¹ g = (χ g)⁻¹ := rfl
      rw [hinv, Circle.coe_inv_eq_conj, RCLike.star_def, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
  have hpt2 : ∀ (χ : PontryaginDual G) (g : G), ((χ⁻¹ g : Circle) : ℂ) = star (χ g : ℂ) :=
    fun χ g ↦ by
      rw [← hpt1 χ g, star_star]
  constructor
  · intro h χ
    have h1 := h χ⁻¹
    simp_rw [hpt1] at h1
    simpa only [inv_inv] using h1
  · intro h χ
    have h1 := h χ⁻¹
    simp_rw [hpt2] at h1
    exact h1

end CompactAbelianBochner

section EuclideanBochnerAndErratum

/-- **Euclidean / Hilbert-space Bochner Probability Theorem**: direct bridge to
`TauCeti.bochner_probabilityMeasure` on any finite-dimensional real inner product space `V`. -/
theorem bochner_euclidean_bridge {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (F : V → ℂ) :
    (Continuous F ∧ TauCeti.IsPositiveDefiniteSub F ∧ F 0 = 1) ↔
      ∃! μ : Measure V, IsProbabilityMeasure μ ∧
        ∀ v : V, F v = ∫ q : V, TauCeti.fourierAtom v q ∂μ :=
  TauCeti.bochner_probabilityMeasure F

private noncomputable def signCharMap (u : ZMod 2) : Circle :=
  if u = 0 then (1 : Circle) else (-1 : Circle)

private lemma signChar_mul (u v : ZMod 2) :
    signCharMap (u + v) = signCharMap u * signCharMap v := by
  apply Subtype.ext
  fin_cases u <;> fin_cases v
  · change (signCharMap 0 : ℂ) = signCharMap 0 * signCharMap 0
    simp [signCharMap]
  · change (signCharMap (0 + 1) : ℂ) = signCharMap 0 * signCharMap 1
    simp [signCharMap]
  · change (signCharMap (1 + 0) : ℂ) = signCharMap 1 * signCharMap 0
    simp [signCharMap]
  · change (signCharMap (1 + 1) : ℂ) = signCharMap 1 * signCharMap 1
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [signCharMap, h11]

/-- Taking `G = Multiplicative (ZMod 2)`, `F = 1`, `μ = δ_a` (with `a = ofAdd 1`), and `χ` the
nontrivial sign character gives `F 1 = 1`, `Continuous F`, and `IsCompactAbelianBochnerPositive F`,
yet the product `(∫ g, star (χ g : ℂ) ∂μ) * F (1 / 1)` equals `-1 < 0`, refuting the fused
inequality obtained by concatenating `\int_G \overline{\chi(g)}\,\mu(dg)` and `F(x_i - x_j) ≥ 0`. -/
theorem not_literal_eq_five_five :
    let _ : MeasurableSpace (Multiplicative (ZMod 2)) := borel _
    let _ : BorelSpace (Multiplicative (ZMod 2)) := ⟨rfl⟩
    ∃ (F : PontryaginDual (Multiplicative (ZMod 2)) → ℂ)
      (μ : RegularProbabilityMeasure (Multiplicative (ZMod 2)))
      (χ : PontryaginDual (Multiplicative (ZMod 2))),
      F 1 = 1 ∧ Continuous F ∧ IsCompactAbelianBochnerPositive F ∧
        ((∫ g : Multiplicative (ZMod 2), star (χ g : ℂ) ∂μ.toMeasure) * F (1 / 1)).re < 0 := by
  let _ : MeasurableSpace (Multiplicative (ZMod 2)) := borel _
  let _ : BorelSpace (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let F : PontryaginDual (Multiplicative (ZMod 2)) → ℂ := fun _ ↦ 1
  let a : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let μ : RegularProbabilityMeasure (Multiplicative (ZMod 2)) :=
    RegularProbabilityMeasure.dirac a
  let χ : PontryaginDual (Multiplicative (ZMod 2)) :=
    { toFun := fun g ↦ signCharMap (Multiplicative.toAdd g)
      map_one' := by simp [signCharMap]
      map_mul' := fun x y ↦ by
        rw [toAdd_mul]
        exact signChar_mul (Multiplicative.toAdd x) (Multiplicative.toAdd y)
      continuous_toFun := continuous_of_discreteTopology }
  have hF_pos : IsCompactAbelianBochnerPositive F :=
    isCompactAbelianBochnerPositive_of_forall_integral_eq
      (RegularProbabilityMeasure.dirac 1) fun ψ ↦ by
        rw [RegularProbabilityMeasure.toMeasure_dirac', integral_dirac, map_one]
        simp [F]
  refine ⟨F, μ, χ, rfl, continuous_const, hF_pos, ?_⟩
  have hχa : (χ a : ℂ) = -1 := by
    change (signCharMap (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))) : ℂ) = -1
    simp [signCharMap]
  have hint : ∫ g : Multiplicative (ZMod 2), star (χ g : ℂ) ∂μ.toMeasure = -1 := by
    rw [RegularProbabilityMeasure.toMeasure_dirac', integral_dirac, hχa]
    simp
  rw [hint]
  norm_num [F]

end EuclideanBochnerAndErratum

end

end Papers.arxiv_2204_09478
