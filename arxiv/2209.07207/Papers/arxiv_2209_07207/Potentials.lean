module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Dugandžija, A. Michelangeli, I.
   Vojnović, "Generalised solutions to linear and non-linear Schr\"{o}dinger-type equations with
   point defect: Colombeau and non-Colombeau regimes", arXiv:2209.07207,
   https://arxiv.org/abs/2209.07207, DOI: https://doi.org/10.1016/j.exmath.2023.125533. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.MagneticSchrodinger.ComplexSobolev
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure

import PaperLib.Analysis.FractionalSobolev.RieszChoquard
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Three-Dimensional Spatial Carriers, Shrinking Potentials, and the Rollnik Class

Foundational three-dimensional spatial function spaces, potential scaling laws, unitary dilations,
`Lᵖ + L^∞` decompositions, and Rollnik class estimates for `arXiv:2209.07207` (`v1`) under standard
Lean axioms.

## Main declarations

* Spatial carriers and rank-one ket-bra (`\label{sec:setup-mainresults}`, line 457 of
  `main.tex`): `R3`, `L2R3`, `H1R3`, `H2R3`, `h1ToL2`, `ketBra`.
* Scaling law `\label{eq:general_scaling}`, sign/square-root factorization, unitary dilation,
  admissible Hartree potential `\label{eq:conditions-w}`, and `Lᵖ + L^∞` class
  `\label{eq:conditions-V-L32p-Linf}`: `IsScalingDistortion`, `distortionSlope0`,
  `scaledPotential`, `potSqrt`, `potSign`, `potSignedSqrt`, `dilationL2`,
  `IsAdmissibleHartreePotential`, `MemLpPlusLInfty`,
  `MemLpPlusLInfty.exists_memLp_three_halves_add_memLp_top`.
* Rollnik class `\label{eq:conditions-V-Rollnik}` and Remark 2.2 embeddings/scaling:
  `MemRollnik`, `MemRealRollnik`, `rollnikNorm`, `memLp_three_halves_restrict_of_memLp`,
  `exists_rollnikNorm_le_of_memLp_three_halves`,
  `MemLpPlusLInfty.exists_memRealRollnik_add_memLp_top`, `rollnikNorm_scaledPotential`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_07207

open Filter MeasureTheory Metric Set Topology
open scoped BesselPotentialSpace ComplexConjugate ENNReal InnerProductSpace NNReal Real

scoped instance instFactOneLeThree : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

/-! ### Section 1: Three-dimensional carriers, `H¹` embedding, and rank-one ket-bra -/

/-- Three-dimensional Euclidean physical/frequency space `ℝ³`. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Complex Hilbert space `L²(ℝ³, ℂ)` with respect to Lebesgue measure. -/
abbrev L2R3 : Type := MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure R3)

/-- Complex first-order Sobolev form domain `H¹(ℝ³) = W^{1,2}(ℝ³; ℂ)`. -/
abbrev H1R3 : Type :=
  MagneticSchrodinger.ComplexW12 (MeasureTheory.volume : MeasureTheory.Measure R3) ⊤

/-- Complex second-order Bessel-potential Sobolev domain `H²(ℝ³, ℂ)`. -/
abbrev H2R3 : Type := H^{2}(R3, ℂ)

theorem finrank_r3 : Module.finrank ℝ R3 = 3 := by simp [R3]
theorem finrank_r3_real : (Module.finrank ℝ R3 : ℝ) = 3 := by exact_mod_cast finrank_r3

/-- Subcritical Sobolev embedding dimension bound `dim(ℝ³) = 3 < 2 · 2 = 4`. -/
theorem finrank_r3_lt_four : (Module.finrank ℝ R3 : ℝ) < 2 * (2 : ℝ) := by
  rw [finrank_r3_real]; norm_num

theorem ae_of_ae_restrict_top {p : R3 → Prop}
    (h : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure R3).restrict
      (⊤ : TopologicalSpace.Opens R3), p x) :
    ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure R3), p x := by
  rwa [TopologicalSpace.Opens.coe_top, MeasureTheory.Measure.restrict_univ] at h

/-- Restriction of three-dimensional Lebesgue measure to `⊤ : Opens R3` is `volume`. -/
theorem restrict_top_volume_r3 :
    (MeasureTheory.volume : MeasureTheory.Measure R3).restrict
      (⊤ : TopologicalSpace.Opens R3) = MeasureTheory.volume := by
  rw [TopologicalSpace.Opens.coe_top, MeasureTheory.Measure.restrict_univ]

/-- Canonical continuous injective dense-range embedding `H¹(ℝ³) →L[ℂ] L²(ℝ³)`. -/
def h1ToL2 : H1R3 →L[ℂ] L2R3 :=
  (TauCeti.castLpₗᵢ (𝕜 := ℂ) (E := ℂ) (p := 2)
    restrict_top_volume_r3).toLinearIsometry.toContinuousLinearMap.comp
      MagneticSchrodinger.ComplexW12.toLp

theorem h1ToL2_def :
    h1ToL2 = (TauCeti.castLpₗᵢ (𝕜 := ℂ) (E := ℂ) (p := 2)
      restrict_top_volume_r3).toLinearIsometry.toContinuousLinearMap.comp
        MagneticSchrodinger.ComplexW12.toLp := by rfl

@[simp] theorem norm_h1ToL2 (u : H1R3) : ‖h1ToL2 u‖ = ‖MagneticSchrodinger.ComplexW12.toLp u‖ :=
  (TauCeti.castLpₗᵢ (𝕜 := ℂ) (E := ℂ) (p := 2) restrict_top_volume_r3).norm_map _

theorem norm_h1ToL2_le (u : H1R3) : ‖h1ToL2 u‖ ≤ ‖u‖ :=
  (norm_h1ToL2 u).le.trans (MagneticSchrodinger.ComplexW12.norm_toLp_le u)

@[simp] theorem inner_h1ToL2 (u v : H1R3) :
    ⟪h1ToL2 u, h1ToL2 v⟫_ℂ =
      ⟪MagneticSchrodinger.ComplexW12.toLp u, MagneticSchrodinger.ComplexW12.toLp v⟫_ℂ :=
  (TauCeti.castLpₗᵢ (𝕜 := ℂ) (E := ℂ) (p := 2) restrict_top_volume_r3).inner_map_map _ _

theorem coeFn_h1ToL2 (u : H1R3) :
    (h1ToL2 u : R3 → ℂ) =ᵐ[MeasureTheory.volume] fun x ↦
      (TauCeti.W1p.value u.re x : ℂ) + Complex.I * (TauCeti.W1p.value u.im x : ℂ) := by
  filter_upwards [ae_of_ae_restrict_top (MagneticSchrodinger.ComplexW12.toLp_apply_ae u)] with x hx
  change (TauCeti.castLpₗᵢ (𝕜 := ℂ) restrict_top_volume_r3
    (MagneticSchrodinger.ComplexW12.toLp u) : R3 → ℂ) x = _
  rw [TauCeti.coeFn_castLpₗᵢ, hx,
    MagneticSchrodinger.ComplexW12.rePart_apply, MagneticSchrodinger.ComplexW12.imPart_apply]

theorem h1ToL2_injective : Function.Injective h1ToL2 :=
  (TauCeti.castLpₗᵢ (𝕜 := ℂ) (E := ℂ) (p := 2) restrict_top_volume_r3).injective.comp
    MagneticSchrodinger.ComplexW12.toLp_injective

theorem denseRange_h1ToL2 : DenseRange h1ToL2 :=
  (TauCeti.castLpₗᵢ (𝕜 := ℂ) (E := ℂ) (p := 2) restrict_top_volume_r3).surjective.denseRange.comp
    MagneticSchrodinger.ComplexW12.denseRange_toLp_top
    (TauCeti.castLpₗᵢ (𝕜 := ℂ) (E := ℂ) (p := 2) restrict_top_volume_r3).continuous

/-- Rank-one ket-bra operator `|f⟩⟨g|` on `L²(ℝ³)`, mapping `h ↦ ⟪g, h⟫_ℂ • f`. -/
def ketBra (f g : L2R3) : L2R3 →L[ℂ] L2R3 := (innerSL ℂ g).smulRight f

theorem ketBra_def (f g : L2R3) : ketBra f g = (innerSL ℂ g).smulRight f := by rfl
@[simp] theorem ketBra_apply (f g h : L2R3) : ketBra f g h = ⟪g, h⟫_ℂ • f := by rfl

theorem inner_ketBra_apply (u f g h : L2R3) : ⟪u, ketBra f g h⟫_ℂ = ⟪g, h⟫_ℂ * ⟪u, f⟫_ℂ := by
  rw [ketBra_apply, inner_smul_right]

@[simp] theorem adjoint_ketBra (f g : L2R3) :
    ContinuousLinearMap.adjoint (ketBra f g) = ketBra g f :=
  ContinuousLinearMap.ext fun h ↦ ext_inner_left ℂ fun u ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, ketBra_apply, ketBra_apply,
      inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

theorem isSelfAdjoint_ketBra_self (f : L2R3) : IsSelfAdjoint (ketBra f f) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_ketBra]

theorem norm_ketBra_le (f g : L2R3) : ‖ketBra f g‖ ≤ ‖f‖ * ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg f) (norm_nonneg g)) fun h ↦ by
    rw [ketBra_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_right (norm_inner_le_norm g h) (norm_nonneg f)).trans_eq (by ring)

/-! ### Section 2: Potentials, scaling law, unitary dilation, and Rollnik class -/

/-- Smooth non-negative distortion factor `η : [0, 1] → [0, +∞)` with `η(0) = η(1) = 1`. -/
def IsScalingDistortion (η : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) η (Set.Icc 0 1) ∧ (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ η s) ∧ η 0 = 1 ∧ η 1 = 1

theorem isScalingDistortion_def (η : ℝ → ℝ) :
    IsScalingDistortion η = (ContDiffOn ℝ (⊤ : ℕ∞) η (Set.Icc 0 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ η s) ∧ η 0 = 1 ∧ η 1 = 1) := by rfl

@[simp] theorem isScalingDistortion_iff (η : ℝ → ℝ) :
    IsScalingDistortion η ↔ ContDiffOn ℝ (⊤ : ℕ∞) η (Set.Icc 0 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ η s) ∧ η 0 = 1 ∧ η 1 = 1 := by rfl

theorem isScalingDistortion_const_one : IsScalingDistortion (fun _ ↦ 1) :=
  ⟨contDiffOn_const, fun _ _ ↦ zero_le_one, rfl, rfl⟩

/-- Right-hand derivative `η'(0)` of a scaling distortion function on `[0, 1]` at `0`. -/
def distortionSlope0 (η : ℝ → ℝ) : ℝ := derivWithin η (Set.Icc 0 1) 0
theorem distortionSlope0_def (η : ℝ → ℝ) :
    distortionSlope0 η = derivWithin η (Set.Icc 0 1) 0 := by rfl

theorem IsScalingDistortion.hasDerivWithinAt_zero {η : ℝ → ℝ} (hη : IsScalingDistortion η) :
    HasDerivWithinAt η (distortionSlope0 η) (Set.Icc 0 1) 0 :=
  ((hη.1.differentiableOn (by simp)) 0 (Set.left_mem_Icc.mpr zero_le_one)).hasDerivWithinAt

theorem IsScalingDistortion.tendsto_taylor_zero {η : ℝ → ℝ} (hη : IsScalingDistortion η) :
    Tendsto (fun ε : ℝ ↦ (η ε - 1 - ε * distortionSlope0 η) / ε) (𝓝[>] 0) (𝓝 0) := by
  have hd : HasDerivWithinAt η (distortionSlope0 η) (Set.Ioi 0) 0 :=
    hη.hasDerivWithinAt_zero.mono_of_mem_nhdsWithin
      (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun s hs ↦ ⟨hs.1.le, hs.2⟩)
  have hdiff : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := Set.ext fun s ↦ by
    simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
    exact fun hs ↦ hs.ne'
  have hsl : Tendsto (slope η 0) (𝓝[>] 0) (𝓝 (distortionSlope0 η)) := by
    simpa [hdiff] using hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hsub := hsl.sub_const (distortionSlope0 η); rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [slope_def_field, hη.2.2.1, sub_zero]; field_simp [hε.ne']

/-- Shrinking potential family `V_ε(x) = (η(ε) / ε^σ) V(x / ε)` centred at the origin. -/
def scaledPotential (η : ℝ → ℝ) (σ : ℝ) (V : R3 → ℝ) (ε : ℝ) (x : R3) : ℝ :=
  (η ε / ε ^ σ) * V (ε⁻¹ • x)

theorem scaledPotential_def (η : ℝ → ℝ) (σ : ℝ) (V : R3 → ℝ) (ε : ℝ) :
    scaledPotential η σ V ε = fun x ↦ (η ε / ε ^ σ) * V (ε⁻¹ • x) := by rfl

@[simp] theorem scaledPotential_apply (η : ℝ → ℝ) (σ : ℝ) (V : R3 → ℝ) (ε : ℝ) (x : R3) :
    scaledPotential η σ V ε x = (η ε / ε ^ σ) * V (ε⁻¹ • x) := by rfl

theorem scaledPotential_one {η : ℝ → ℝ} (hη1 : η 1 = 1) (σ : ℝ) (V : R3 → ℝ) :
    scaledPotential η σ V 1 = V := by ext x; simp [scaledPotential_apply, hη1]

/-- Non-negative square-root factor `v(x) = √|V(x)|` of a real-valued potential `V`. -/
def potSqrt (V : R3 → ℝ) (x : R3) : ℝ := Real.sqrt |V x|
/-- Three-valued sign factor `sign(V(x)) ∈ {-1, 0, 1}` of a real-valued potential `V`. -/
def potSign (V : R3 → ℝ) (x : R3) : ℝ := if 0 < V x then 1 else if V x < 0 then -1 else 0
/-- Signed square-root factor `u(x) = sign(V(x)) √|V(x)|` of a real-valued potential `V`. -/
def potSignedSqrt (V : R3 → ℝ) (x : R3) : ℝ := potSign V x * potSqrt V x

theorem potSqrt_def (V : R3 → ℝ) : potSqrt V = fun x ↦ Real.sqrt |V x| := by rfl
@[simp] theorem potSqrt_apply (V : R3 → ℝ) (x : R3) : potSqrt V x = Real.sqrt |V x| := by rfl
theorem potSign_def (V : R3 → ℝ) :
    potSign V = fun x ↦ if 0 < V x then 1 else if V x < 0 then -1 else 0 := by rfl
@[simp] theorem potSign_apply (V : R3 → ℝ) (x : R3) :
    potSign V x = if 0 < V x then 1 else if V x < 0 then -1 else 0 := by rfl
theorem potSignedSqrt_def (V : R3 → ℝ) :
    potSignedSqrt V = fun x ↦ potSign V x * potSqrt V x := by rfl
@[simp] theorem potSignedSqrt_apply (V : R3 → ℝ) (x : R3) :
    potSignedSqrt V x = potSign V x * potSqrt V x := by rfl
theorem potSqrt_nonneg (V : R3 → ℝ) (x : R3) : 0 ≤ potSqrt V x := Real.sqrt_nonneg _
theorem potSqrt_sq (V : R3 → ℝ) (x : R3) : potSqrt V x ^ 2 = |V x| :=
  Real.sq_sqrt (abs_nonneg _)
theorem abs_potSign_le_one (V : R3 → ℝ) (x : R3) : |potSign V x| ≤ 1 := by
  rw [potSign_apply]; split_ifs <;> norm_num

theorem potSignedSqrt_mul_potSqrt (V : R3 → ℝ) (x : R3) :
    potSignedSqrt V x * potSqrt V x = V x := by
  rw [potSignedSqrt_apply, mul_assoc, ← sq, potSqrt_sq, potSign_apply]
  split_ifs with h1 h2
  · rw [one_mul, abs_of_pos h1]
  · rw [neg_one_mul, abs_of_neg h2, neg_neg]
  · simp [le_antisymm (not_lt.mp h1) (not_lt.mp h2)]

theorem potSqrt_mul_potSignedSqrt (V : R3 → ℝ) (x : R3) :
    potSqrt V x * potSignedSqrt V x = V x := by rw [mul_comm, potSignedSqrt_mul_potSqrt]

theorem abs_potSignedSqrt (V : R3 → ℝ) (x : R3) : |potSignedSqrt V x| = potSqrt V x := by
  rw [potSignedSqrt_apply, abs_mul, abs_of_nonneg (potSqrt_nonneg V x), potSign_apply]
  split_ifs with h1 h2
  · simp
  · simp
  · simp [potSqrt_apply, le_antisymm (not_lt.mp h1) (not_lt.mp h2)]

theorem potSignedSqrt_eq_potSqrt_of_nonneg {V : R3 → ℝ} {x : R3} (h : 0 ≤ V x) :
    potSignedSqrt V x = potSqrt V x := by
  rw [potSignedSqrt_apply, potSign_apply, potSqrt_apply]
  split_ifs with h1 h2
  · simp
  · linarith
  · simp [le_antisymm (not_lt.mp h1) h]

theorem potSqrt_scaledPotential {η : ℝ → ℝ} (σ : ℝ) (V : R3 → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hη : 0 ≤ η ε) (x : R3) :
    potSqrt (scaledPotential η σ V ε) x =
      Real.sqrt (η ε / ε ^ σ) * potSqrt V (ε⁻¹ • x) := by
  have hc : 0 ≤ η ε / ε ^ σ := div_nonneg hη (Real.rpow_pos_of_pos hε σ).le
  rw [potSqrt_apply, potSqrt_apply, scaledPotential_apply, abs_mul, abs_of_nonneg hc,
    Real.sqrt_mul hc]

theorem potSignedSqrt_scaledPotential {η : ℝ → ℝ} (σ : ℝ) (V : R3 → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hη : 0 ≤ η ε) (x : R3) :
    potSignedSqrt (scaledPotential η σ V ε) x =
      Real.sqrt (η ε / ε ^ σ) * potSignedSqrt V (ε⁻¹ • x) := by
  rcases hη.eq_or_lt with hη0 | hηpos
  · simp [potSignedSqrt_apply, potSqrt_apply, scaledPotential_apply, ← hη0]
  · have hc : 0 < η ε / ε ^ σ := div_pos hηpos (Real.rpow_pos_of_pos hε σ)
    have hsign : potSign (scaledPotential η σ V ε) x = potSign V (ε⁻¹ • x) := by
      simp only [potSign_apply, scaledPotential_apply]; split_ifs <;> first | rfl | nlinarith
    rw [potSignedSqrt_apply, potSignedSqrt_apply, hsign, potSqrt_scaledPotential σ V hε hη x]; ring

theorem aestronglyMeasurable_potSqrt {V : R3 → ℝ}
    (hV : AEStronglyMeasurable V MeasureTheory.volume) :
    AEStronglyMeasurable (potSqrt V) MeasureTheory.volume :=
  Real.continuous_sqrt.comp_aestronglyMeasurable hV.norm

theorem aestronglyMeasurable_potSign {V : R3 → ℝ}
    (hV : AEStronglyMeasurable V MeasureTheory.volume) :
    AEStronglyMeasurable (potSign V) MeasureTheory.volume :=
  ((Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const)).comp_aemeasurable hV.aemeasurable).aestronglyMeasurable

theorem aestronglyMeasurable_potSignedSqrt {V : R3 → ℝ}
    (hV : AEStronglyMeasurable V MeasureTheory.volume) :
    AEStronglyMeasurable (potSignedSqrt V) MeasureTheory.volume :=
  (aestronglyMeasurable_potSign hV).mul (aestronglyMeasurable_potSqrt hV)

theorem measurePreserving_smul_r3 {r : ℝ} (hr : r ≠ 0) :
    MeasurePreserving (fun x : R3 ↦ r • x) MeasureTheory.volume
      (ENNReal.ofReal |(r ^ 3)⁻¹| • MeasureTheory.volume) :=
  ⟨(continuous_const_smul r).measurable, by
    simpa [finrank_r3] using MeasureTheory.Measure.map_addHaar_smul
      (μ := (MeasureTheory.volume : MeasureTheory.Measure R3)) hr⟩

theorem aestronglyMeasurable_comp_smul_r3 {F : Type*} [NormedAddCommGroup F]
    {g : R3 → F} (hg : AEStronglyMeasurable g MeasureTheory.volume) {r : ℝ} (hr : r ≠ 0) :
    AEStronglyMeasurable (fun x : R3 ↦ g (r • x)) MeasureTheory.volume :=
  (hg.smul_measure (ENNReal.ofReal |(r ^ 3)⁻¹|)).comp_measurePreserving
    (measurePreserving_smul_r3 hr)

theorem eLpNorm_comp_smul_r3 {F : Type*} [NormedAddCommGroup F] {g : R3 → F}
    (hg : AEStronglyMeasurable g MeasureTheory.volume) (p : ℝ≥0∞) {r : ℝ} (hr : r ≠ 0) :
    eLpNorm (fun x : R3 ↦ g (r • x)) p MeasureTheory.volume =
      (ENNReal.ofReal |(r ^ 3)⁻¹|) ^ (1 / p).toReal • eLpNorm g p MeasureTheory.volume :=
  (eLpNorm_comp_measurePreserving (hg.smul_measure _) (measurePreserving_smul_r3 hr)).trans
    (eLpNorm_smul_measure_of_ne_zero
      (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (inv_ne_zero (pow_ne_zero 3 hr))))
      g p MeasureTheory.volume)

theorem memLp_comp_smul_r3 {F : Type*} [NormedAddCommGroup F] {g : R3 → F}
    {p : ℝ≥0∞} (hg : MemLp g p MeasureTheory.volume) {r : ℝ} (hr : r ≠ 0) :
    MemLp (fun x : R3 ↦ g (r • x)) p MeasureTheory.volume := by
  rw [memLp_iff, eLpNorm_comp_smul_r3 hg.aestronglyMeasurable p hr, smul_eq_mul]
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top) hg

theorem ae_comp_smul_r3 {α : Type*} {f₁ f₂ : R3 → α}
    (h : f₁ =ᵐ[MeasureTheory.volume] f₂) {r : ℝ} (hr : r ≠ 0) :
    (fun x : R3 ↦ f₁ (r • x)) =ᵐ[MeasureTheory.volume] fun x : R3 ↦ f₂ (r • x) :=
  (measurePreserving_smul_r3 hr).quasiMeasurePreserving.ae_eq_comp <| by
    rw [Filter.EventuallyEq, ae_iff, smul_apply, ae_iff.mp h, smul_zero]

private theorem memLp_dilation_raw {ε : ℝ} (hε : 0 < ε) (f : L2R3) :
    MemLp (fun x : R3 ↦ Complex.ofReal (ε ^ (-3 / 2 : ℝ)) * f (ε⁻¹ • x)) 2 MeasureTheory.volume :=
  (memLp_comp_smul_r3 (Lp.memLp f) (inv_ne_zero hε.ne')).const_mul _

private theorem norm_dilation_raw {ε : ℝ} (hε : 0 < ε) (f : L2R3) :
    ‖(memLp_dilation_raw hε f).toLp _‖ = ‖f‖ := by
  have hpos : 0 ≤ ε ^ (-3 / 2 : ℝ) := (Real.rpow_pos_of_pos hε _).le
  have habs : |((ε⁻¹) ^ 3)⁻¹| = ε ^ 3 := by rw [inv_pow, inv_inv, abs_of_pos (pow_pos hε 3)]
  have hexp : (ENNReal.ofReal (ε ^ 3)) ^ (1 / (2 : ℝ≥0∞)).toReal =
      ENNReal.ofReal (ε ^ (3 / 2 : ℝ)) := by
    rw [show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by simp]
    exact (ENNReal.ofReal_rpow_of_pos (p := (1 / 2 : ℝ)) (pow_pos hε 3)).trans <| by
      congr 1; rw [← Real.rpow_natCast ε 3, ← Real.rpow_mul hε.le]; norm_num
  rw [Lp.norm_toLp, Lp.norm_def]
  congr 1
  calc eLpNorm (Complex.ofReal (ε ^ (-3 / 2 : ℝ)) • fun x : R3 ↦ f (ε⁻¹ • x)) 2
        MeasureTheory.volume
      = ‖Complex.ofReal (ε ^ (-3 / 2 : ℝ))‖ₑ *
          eLpNorm (fun x : R3 ↦ f (ε⁻¹ • x)) 2 MeasureTheory.volume :=
        eLpNorm_const_smul _ (fun x : R3 ↦ f (ε⁻¹ • x)) 2 MeasureTheory.volume
    _ = ENNReal.ofReal (ε ^ (-3 / 2 : ℝ) * ε ^ (3 / 2 : ℝ)) *
          eLpNorm f 2 MeasureTheory.volume := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hpos,
          eLpNorm_comp_smul_r3 (Lp.aestronglyMeasurable f) 2 (inv_ne_zero hε.ne'),
          habs, hexp, smul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul hpos]
    _ = eLpNorm f 2 MeasureTheory.volume := by rw [← Real.rpow_add hε]; norm_num

/-- Unitary dilation `(U_ε f)(x) = ε^{-3/2} f(x / ε)` on `L²(ℝ³)` for `ε > 0`. -/
def dilationL2 (ε : ℝ) (hε : 0 < ε) : L2R3 ≃ₗᵢ[ℂ] L2R3 where
  toFun f := (memLp_dilation_raw hε f).toLp _
  invFun g := (memLp_dilation_raw (inv_pos.mpr hε) g).toLp _
  map_add' f₁ f₂ := Lp.ext <| by
    filter_upwards [(memLp_dilation_raw hε (f₁ + f₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_dilation_raw hε f₁).toLp _) ((memLp_dilation_raw hε f₂).toLp _),
      (memLp_dilation_raw hε f₁).coeFn_toLp, (memLp_dilation_raw hε f₂).coeFn_toLp,
      ae_comp_smul_r3 (Lp.coeFn_add f₁ f₂) (inv_ne_zero hε.ne')] with x h12 hadd h1 h2 hf
    simp only [Pi.add_apply] at h12 hadd h1 h2 hf ⊢; rw [h12, hadd, h1, h2, hf, mul_add]
  map_smul' c f := Lp.ext <| by
    filter_upwards [(memLp_dilation_raw hε (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_dilation_raw hε f).toLp _), (memLp_dilation_raw hε f).coeFn_toLp,
      ae_comp_smul_r3 (Lp.coeFn_smul c f) (inv_ne_zero hε.ne')] with x hcf hsm h1 hf
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hcf hsm h1 hf ⊢
    rw [hcf, hsm, h1, hf]; ring
  left_inv f := Lp.ext <| by
    filter_upwards [(memLp_dilation_raw (inv_pos.mpr hε)
        ((memLp_dilation_raw hε f).toLp _)).coeFn_toLp,
      ae_comp_smul_r3 (memLp_dilation_raw hε f).coeFn_toLp hε.ne'] with x hx1 hx2
    rw [hx1]; simp only [inv_inv]
    rw [hx2, smul_smul, inv_mul_cancel₀ hε.ne', one_smul, Real.inv_rpow hε.le,
      ← Real.rpow_neg hε.le, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hε]; norm_num
  right_inv g := Lp.ext <| by
    filter_upwards [(memLp_dilation_raw hε
        ((memLp_dilation_raw (inv_pos.mpr hε) g).toLp _)).coeFn_toLp,
      ae_comp_smul_r3 (memLp_dilation_raw (inv_pos.mpr hε) g).coeFn_toLp
        (inv_ne_zero hε.ne')] with x hx1 hx2
    rw [hx1, hx2]; simp only [inv_inv]
    rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul, Real.inv_rpow hε.le,
      ← Real.rpow_neg hε.le, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hε]; norm_num
  norm_map' f := norm_dilation_raw hε f

theorem coeFn_dilationL2 (ε : ℝ) (hε : 0 < ε) (f : L2R3) :
    (dilationL2 ε hε f : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      fun x ↦ Complex.ofReal (ε ^ (-3 / 2 : ℝ)) * f (ε⁻¹ • x) :=
  (memLp_dilation_raw hε f).coeFn_toLp

theorem coeFn_dilationL2_symm (ε : ℝ) (hε : 0 < ε) (g : L2R3) :
    ((dilationL2 ε hε).symm g : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      fun y ↦ Complex.ofReal (ε ^ (3 / 2 : ℝ)) * g (ε • y) := by
  filter_upwards [(memLp_dilation_raw (inv_pos.mpr hε) g).coeFn_toLp] with y hy
  change ((memLp_dilation_raw (inv_pos.mpr hε) g).toLp _ : R3 → ℂ) y = _
  rw [hy, inv_inv, Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]; norm_num

/-- Admissibility conditions `\label{eq:conditions-w}` on the Hartree convolution potential
`w ∈ L^∞(ℝ³, ℝ) ∩ W^{1,3}(ℝ³, ℝ)` with `w(-x) = w(x)`. -/
def IsAdmissibleHartreePotential (w : R3 → ℝ) : Prop :=
  MeasureTheory.MemLp w ∞ MeasureTheory.volume ∧
    (∃ W : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure R3) ⊤ 3,
      (TauCeti.W1p.value W : R3 → ℝ) =ᵐ[MeasureTheory.volume] w) ∧ ∀ x : R3, w (-x) = w x

theorem isAdmissibleHartreePotential_def (w : R3 → ℝ) :
    IsAdmissibleHartreePotential w = (MeasureTheory.MemLp w ∞ MeasureTheory.volume ∧
      (∃ W : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure R3) ⊤ 3,
        (TauCeti.W1p.value W : R3 → ℝ) =ᵐ[MeasureTheory.volume] w) ∧
      ∀ x : R3, w (-x) = w x) := by rfl

@[simp] theorem isAdmissibleHartreePotential_iff (w : R3 → ℝ) :
    IsAdmissibleHartreePotential w ↔ MeasureTheory.MemLp w ∞ MeasureTheory.volume ∧
      (∃ W : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure R3) ⊤ 3,
        (TauCeti.W1p.value W : R3 → ℝ) =ᵐ[MeasureTheory.volume] w) ∧
      ∀ x : R3, w (-x) = w x := by rfl

theorem isAdmissibleHartreePotential_zero : IsAdmissibleHartreePotential 0 := by
  refine ⟨MemLp.zero, ⟨0, ?_⟩, fun _ ↦ rfl⟩
  rw [← TauCeti.W1p.valueL_apply, map_zero]
  exact ae_of_ae_restrict_top (Lp.coeFn_zero ℝ 3
    ((MeasureTheory.volume : MeasureTheory.Measure R3).restrict (⊤ : TopologicalSpace.Opens R3)))

/-- Working potential class `V ∈ Lᵖ(ℝ³, ℝ) + L^∞(ℝ³, ℝ)` with `p > 3 / 2`. -/
def MemLpPlusLInfty (V : R3 → ℝ) : Prop :=
  ∃ p : ℝ, 3 / 2 < p ∧ ∃ V₁ V₂ : R3 → ℝ, V = V₁ + V₂ ∧
    MeasureTheory.MemLp V₁ (ENNReal.ofReal p) MeasureTheory.volume ∧
    MeasureTheory.MemLp V₂ ∞ MeasureTheory.volume

theorem memLpPlusLInfty_def (V : R3 → ℝ) :
    MemLpPlusLInfty V = (∃ p : ℝ, 3 / 2 < p ∧ ∃ V₁ V₂ : R3 → ℝ, V = V₁ + V₂ ∧
      MeasureTheory.MemLp V₁ (ENNReal.ofReal p) MeasureTheory.volume ∧
      MeasureTheory.MemLp V₂ ∞ MeasureTheory.volume) := by rfl

@[simp] theorem memLpPlusLInfty_iff (V : R3 → ℝ) :
    MemLpPlusLInfty V ↔ ∃ p : ℝ, 3 / 2 < p ∧ ∃ V₁ V₂ : R3 → ℝ, V = V₁ + V₂ ∧
      MeasureTheory.MemLp V₁ (ENNReal.ofReal p) MeasureTheory.volume ∧
      MeasureTheory.MemLp V₂ ∞ MeasureTheory.volume := by rfl

theorem memLpPlusLInfty_scaledPotential {V : R3 → ℝ} (hV : MemLpPlusLInfty V)
    (η : ℝ → ℝ) (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    MemLpPlusLInfty (scaledPotential η σ V ε) := by
  rcases hV with ⟨p, hp, V₁, V₂, rfl, hV₁, hV₂⟩
  exact ⟨p, hp, scaledPotential η σ V₁ ε, scaledPotential η σ V₂ ε,
    funext fun x ↦ by simp [scaledPotential_apply, mul_add],
    (memLp_comp_smul_r3 hV₁ (inv_ne_zero hε.ne')).const_mul _,
    (memLp_comp_smul_r3 hV₂ (inv_ne_zero hε.ne')).const_mul _⟩

/-- Arbitrary-small-`L^{3/2}` splitting: every `V ∈ Lᵖ + L^∞` (`p > 3 / 2`) decomposes as
`V = W + B` with `W ∈ L^{3/2}(ℝ³)`, `‖W‖_{L^{3/2}} < δ`, and `B ∈ L^∞(ℝ³)`. -/
theorem MemLpPlusLInfty.exists_memLp_three_halves_add_memLp_top {V : R3 → ℝ}
    (hV : MemLpPlusLInfty V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W B : R3 → ℝ, V = W + B ∧
      MeasureTheory.MemLp W (ENNReal.ofReal (3 / 2)) MeasureTheory.volume ∧
      (MeasureTheory.eLpNorm W (ENNReal.ofReal (3 / 2)) MeasureTheory.volume).toReal < δ ∧
      MeasureTheory.MemLp B ∞ MeasureTheory.volume := by
  rcases hV with ⟨p, hp, V₁, V₂, rfl, hV₁, hV₂⟩
  have hp0 : 0 < p := by linarith
  have h32_enn0 : ENNReal.ofReal (3 / 2 : ℝ) ≠ 0 := by norm_num
  set f₁ : R3 → ℝ := hV₁.aestronglyMeasurable.mk V₁
  have hf₁_meas : Measurable f₁ := hV₁.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₁_ae : V₁ =ᵐ[MeasureTheory.volume] f₁ := hV₁.aestronglyMeasurable.ae_eq_mk
  have hint_p : Integrable (fun x : R3 ↦ ‖f₁ x‖ ^ p) MeasureTheory.volume := by
    simpa [ENNReal.toReal_ofReal hp0.le] using
      (hV₁.ae_eq hf₁_ae).integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp0)
        ENNReal.ofReal_ne_top
  set J : ℝ := ∫ x : R3, ‖f₁ x‖ ^ p
  have hJ_nonneg : 0 ≤ J := integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) p
  set target : ℝ := (δ / 2) ^ (3 / 2 : ℝ)
  have htarget : 0 < target := Real.rpow_pos_of_pos (half_pos hδ) _
  set M : ℝ := ((J + 1) / target) ^ ((p - 3 / 2)⁻¹) + 1
  have hM : 0 < M := by positivity
  set A : Set R3 := {x : R3 | M < |f₁ x|}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hf₁_meas)
  set W : R3 → ℝ := A.indicator f₁
  set B : R3 → ℝ := Aᶜ.indicator f₁ + (V₁ - f₁) + V₂
  have hsplit : V₁ + V₂ = W + B := funext fun x ↦ by
    have h := congrFun (Set.indicator_self_add_compl A f₁) x
    simp only [W, B, Pi.add_apply, Pi.sub_apply] at h ⊢; linarith
  have hW_meas : AEStronglyMeasurable W MeasureTheory.volume :=
    hf₁_meas.aestronglyMeasurable.indicator hA_meas
  have hpt : ∀ x : R3, ‖W x‖ ^ (3 / 2 : ℝ) ≤ M ^ (3 / 2 - p) * ‖f₁ x‖ ^ p := fun x ↦ by
    by_cases hx : x ∈ A
    · have hxM : M < |f₁ x| := hx
      simp only [W, Set.indicator_of_mem hx, Real.norm_eq_abs]
      exact (Real.rpow_add (hM.trans hxM) (3 / 2 - p) p ▸ by ring_nf :
        |f₁ x| ^ (3 / 2 : ℝ) = |f₁ x| ^ (3 / 2 - p) * |f₁ x| ^ p).le.trans
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hM hxM.le (by linarith))
            (Real.rpow_nonneg (abs_nonneg _) p))
    · simp only [W, Set.indicator_of_notMem hx, norm_zero,
        Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]; positivity
  have hint_W : Integrable (fun x : R3 ↦ ‖W x‖ ^ (3 / 2 : ℝ)) MeasureTheory.volume :=
    (hint_p.const_mul (M ^ (3 / 2 - p))).mono'
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp_aestronglyMeasurable
        hW_meas.norm)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hpt x)
  have hW_lp : MemLp W (ENNReal.ofReal (3 / 2)) MeasureTheory.volume := by
    rw [← integrable_norm_rpow_iff hW_meas h32_enn0 ENNReal.ofReal_ne_top]
    simpa [show (ENNReal.ofReal (3 / 2 : ℝ)).toReal = (3 / 2 : ℝ) by norm_num] using hint_W
  have hM_pow : (J + 1) / target < M ^ (p - 3 / 2) := by
    have h1 := Real.rpow_lt_rpow (by positivity)
      (show ((J + 1) / target) ^ ((p - 3 / 2)⁻¹) < M by simp [M]) (sub_pos.mpr hp)
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (sub_pos.mpr hp).ne', Real.rpow_one] at h1
  have hint_bound : ∫ x : R3, ‖W x‖ ^ (3 / 2 : ℝ) < target := by
    refine (integral_mono hint_W (hint_p.const_mul _) hpt).trans_lt ?_
    rw [integral_const_mul, show (3 / 2 - p : ℝ) = -(p - 3 / 2) by ring, Real.rpow_neg hM.le,
      inv_mul_lt_iff₀ (Real.rpow_pos_of_pos hM _)]
    have h2 : J + 1 < target * M ^ (p - 3 / 2) := by rwa [div_lt_iff₀ htarget, mul_comm] at hM_pow
    linarith
  have hW_norm : (eLpNorm W (ENNReal.ofReal (3 / 2)) MeasureTheory.volume).toReal < δ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h32_enn0 ENNReal.ofReal_ne_top hW_meas,
      show (ENNReal.ofReal (3 / 2 : ℝ)).toReal = 3 / 2 by norm_num, ← ENNReal.toReal_rpow,
      show (∫⁻ x : R3, ‖W x‖ₑ ^ (3 / 2 : ℝ)).toReal = ∫ x : R3, ‖W x‖ ^ (3 / 2 : ℝ) from by
        rw [integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) _) hint_W.aestronglyMeasurable]
        exact congrArg ENNReal.toReal (lintegral_congr fun x ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)])]
    have hlt := Real.rpow_lt_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hint_bound (by norm_num : (0 : ℝ) < 1 / (3 / 2 : ℝ))
    have hrt : target ^ (1 / (3 / 2 : ℝ)) = δ / 2 := by
      rw [← Real.rpow_mul (half_pos hδ).le]; norm_num
    linarith
  have hB1 : MemLp (Aᶜ.indicator f₁) ∞ MeasureTheory.volume :=
    memLp_top_of_bound (hf₁_meas.aestronglyMeasurable.indicator hA_meas.compl) M
      (ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ Aᶜ
        · simp only [Set.indicator_of_mem hx, Real.norm_eq_abs]; exact not_lt.mp hx
        · simp [Set.indicator_of_notMem hx, hM.le])
  have hB2 : MemLp (V₁ - f₁) ∞ MeasureTheory.volume :=
    memLp_top_of_bound (hV₁.aestronglyMeasurable.sub hf₁_meas.aestronglyMeasurable) 0
      (hf₁_ae.mono fun x hx ↦ by simp [hx])
  exact ⟨W, B, hsplit, hW_lp, hW_norm, (hB1.add hB2).add hV₂⟩

/-- Complex Rollnik class `ℛ` over `ℝ³`: measurable functions `f : ℝ³ → ℂ` with
`∬ ‖f(x)‖ ‖f(y)‖ / ‖x - y‖² dx dy < ∞`. -/
def MemRollnik (f : R3 → ℂ) : Prop :=
  MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume ∧
    MeasureTheory.Integrable (fun p : R3 × R3 ↦ ‖f p.1‖ * ‖f p.2‖ / ‖p.1 - p.2‖ ^ 2)
      (MeasureTheory.volume.prod MeasureTheory.volume)

/-- Real Rollnik class `ℛ` over `ℝ³`. -/
def MemRealRollnik (V : R3 → ℝ) : Prop :=
  MeasureTheory.AEStronglyMeasurable V MeasureTheory.volume ∧
    MeasureTheory.Integrable (fun p : R3 × R3 ↦ |V p.1| * |V p.2| / ‖p.1 - p.2‖ ^ 2)
      (MeasureTheory.volume.prod MeasureTheory.volume)

/-- Rollnik norm `‖V‖_ℛ = (∬ |V(x)| |V(y)| / ‖x - y‖² dx dy)^{1/2}` of a real potential `V`. -/
def rollnikNorm (V : R3 → ℝ) : ℝ :=
  Real.sqrt (∫ p : R3 × R3, |V p.1| * |V p.2| / ‖p.1 - p.2‖ ^ 2)

theorem memRollnik_def (f : R3 → ℂ) :
    MemRollnik f = (MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume ∧
      MeasureTheory.Integrable (fun p : R3 × R3 ↦ ‖f p.1‖ * ‖f p.2‖ / ‖p.1 - p.2‖ ^ 2)
        (MeasureTheory.volume.prod MeasureTheory.volume)) := by rfl

@[simp] theorem memRollnik_iff (f : R3 → ℂ) :
    MemRollnik f ↔ MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume ∧
      MeasureTheory.Integrable (fun p : R3 × R3 ↦ ‖f p.1‖ * ‖f p.2‖ / ‖p.1 - p.2‖ ^ 2)
        (MeasureTheory.volume.prod MeasureTheory.volume) := by rfl

theorem memRealRollnik_def (V : R3 → ℝ) :
    MemRealRollnik V = (MeasureTheory.AEStronglyMeasurable V MeasureTheory.volume ∧
      MeasureTheory.Integrable (fun p : R3 × R3 ↦ |V p.1| * |V p.2| / ‖p.1 - p.2‖ ^ 2)
        (MeasureTheory.volume.prod MeasureTheory.volume)) := by rfl

@[simp] theorem memRealRollnik_iff (V : R3 → ℝ) :
    MemRealRollnik V ↔ MeasureTheory.AEStronglyMeasurable V MeasureTheory.volume ∧
      MeasureTheory.Integrable (fun p : R3 × R3 ↦ |V p.1| * |V p.2| / ‖p.1 - p.2‖ ^ 2)
        (MeasureTheory.volume.prod MeasureTheory.volume) := by rfl

theorem rollnikNorm_def (V : R3 → ℝ) :
    rollnikNorm V = Real.sqrt (∫ p : R3 × R3, |V p.1| * |V p.2| / ‖p.1 - p.2‖ ^ 2) := by rfl

@[simp] theorem rollnikNorm_nonneg (V : R3 → ℝ) : 0 ≤ rollnikNorm V := Real.sqrt_nonneg _
theorem rollnikNorm_sq (V : R3 → ℝ) :
    rollnikNorm V ^ 2 = ∫ p : R3 × R3, |V p.1| * |V p.2| / ‖p.1 - p.2‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun p ↦ by positivity)

theorem memRollnik_ofReal_iff (V : R3 → ℝ) :
    MemRollnik (fun x ↦ (V x : ℂ)) ↔ MemRealRollnik V := by
  simp only [memRollnik_iff, memRealRollnik_iff, Complex.norm_real, Real.norm_eq_abs]
  exact and_congr ⟨fun h ↦ Complex.continuous_re.comp_aestronglyMeasurable h,
    fun h ↦ Complex.continuous_ofReal.comp_aestronglyMeasurable h⟩ Iff.rfl

/-- **Remark 2.2 (local `Lᵖ ⊂ L^{3/2}`)**: a local `Lᵖ`-singularity (`p > 3 / 2`) on any
finite-measure subset `Ω ⊆ ℝ³` is a local `L^{3/2}`-singularity. -/
theorem memLp_three_halves_restrict_of_memLp {V : R3 → ℝ} {Ω : Set R3}
    (hΩ : MeasureTheory.volume Ω ≠ ∞) {p : ℝ} (hp : 3 / 2 < p)
    (hV : MeasureTheory.MemLp V (ENNReal.ofReal p) (MeasureTheory.volume.restrict Ω)) :
    MeasureTheory.MemLp V (ENNReal.ofReal (3 / 2)) (MeasureTheory.volume.restrict Ω) := by
  have _ : IsFiniteMeasure (MeasureTheory.volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.lt_top⟩
  exact hV.mono_exponent (ENNReal.ofReal_le_ofReal hp.le)

theorem memLp_three_halves_restrict_of_isBounded {V : R3 → ℝ} {Ω : Set R3}
    (hΩ : Bornology.IsBounded Ω) {p : ℝ} (hp : 3 / 2 < p)
    (hV : MeasureTheory.MemLp V (ENNReal.ofReal p) (MeasureTheory.volume.restrict Ω)) :
    MeasureTheory.MemLp V (ENNReal.ofReal (3 / 2)) (MeasureTheory.volume.restrict Ω) :=
  memLp_three_halves_restrict_of_memLp hΩ.measure_lt_top.ne hp hV

private theorem hlsExp_r3_one : TauCeti.hlsExp R3 1 = ENNReal.ofReal (3 / 2) := by
  rw [TauCeti.hlsExp_def, finrank_r3_real]; norm_num

private theorem rieszKernel_r3_one_eq (V : R3 → ℝ) (p : R3 × R3) :
    ‖p.1 - p.2‖ ^ ((1 : ℝ) - (Module.finrank ℝ R3 : ℝ)) * (|V p.1| * |V p.2|) =
      |V p.1| * |V p.2| / ‖p.1 - p.2‖ ^ 2 := by
  rw [finrank_r3_real, show (1 : ℝ) - 3 = -2 by norm_num]
  by_cases h : p.1 = p.2
  · simp [h]
  · have hn : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn.le, Real.rpow_natCast,
      div_eq_mul_inv, mul_comm]

/-- **Remark 2.2 (`L^{3/2}(ℝ³) ⊂ ℛ`)**: Hardy–Littlewood–Sobolev embedding of `L^{3/2}(ℝ³)` into
the Rollnik class `ℛ` with continuous norm bound `‖V‖_ℛ ≤ C ‖V‖_{L^{3/2}}`. -/
theorem exists_rollnikNorm_le_of_memLp_three_halves :
    ∃ C : ℝ, 0 < C ∧ ∀ V : R3 → ℝ,
      MeasureTheory.MemLp V (ENNReal.ofReal (3 / 2)) MeasureTheory.volume →
        MemRealRollnik V ∧
          rollnikNorm V ≤
            C * (MeasureTheory.eLpNorm V (ENNReal.ofReal (3 / 2)) MeasureTheory.volume).toReal := by
  have h1lt3 : (1 : ℝ) < (Module.finrank ℝ R3 : ℝ) := by rw [finrank_r3_real]; norm_num
  obtain ⟨C₀, hC₀, hHLS⟩ := TauCeti.exists_hls_const
    (MeasureTheory.volume : MeasureTheory.Measure R3) (α := 1) zero_lt_one h1lt3
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀, fun V hV ↦ ?_⟩
  have hV_abs : MemLp (fun x : R3 ↦ |V x|) (TauCeti.hlsExp R3 1) MeasureTheory.volume := by
    rw [hlsExp_r3_one]; exact hV.norm
  have hint_riesz := TauCeti.integrable_prod_rieszKernel_mul zero_lt_one h1lt3 hV_abs hV_abs
  refine ⟨⟨hV.aestronglyMeasurable,
    hint_riesz.congr (ae_of_all _ fun p ↦ rieszKernel_r3_one_eq V p)⟩, ?_⟩
  have hchoq : ∫ p : R3 × R3, |V p.1| * |V p.2| / ‖p.1 - p.2‖ ^ 2 =
      TauCeti.choquardPairing MeasureTheory.volume 1 (fun x ↦ |V x|) (fun x ↦ |V x|) := by
    rw [← integral_congr_ae (ae_of_all _ fun p ↦ rieszKernel_r3_one_eq V p),
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_riesz,
      TauCeti.choquardPairing_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [TauCeti.rieszBochner_def, ← integral_const_mul]; congr 1; ext y; ring
  have hbd := hHLS (fun x ↦ |V x|) (fun x ↦ |V x|) hV_abs hV_abs
  have hnorm_eq : (eLpNorm (fun x : R3 ↦ |V x|) (TauCeti.hlsExp R3 1)
      MeasureTheory.volume).toReal =
      (eLpNorm V (ENNReal.ofReal (3 / 2)) MeasureTheory.volume).toReal := by
    rw [hlsExp_r3_one]; simp_rw [← Real.norm_eq_abs]; rw [eLpNorm_norm V hV.aestronglyMeasurable]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [rollnikNorm_sq, hchoq, mul_pow, Real.sq_sqrt hC₀.le, ← hnorm_eq, sq]
  exact (le_abs_self _).trans (by simpa [mul_assoc] using hbd)

theorem memRealRollnik_of_memLp_three_halves {V : R3 → ℝ}
    (hV : MeasureTheory.MemLp V (ENNReal.ofReal (3 / 2)) MeasureTheory.volume) :
    MemRealRollnik V :=
  let ⟨_, _, h⟩ := exists_rollnikNorm_le_of_memLp_three_halves; (h V hV).1

/-- **Remark 2.2 (`Lᵖ + L^∞ ⊂ ℛ + L^∞` with arbitrarily small Rollnik part)**: every
`V ∈ Lᵖ + L^∞` (`p > 3 / 2`) decomposes as `V = W + B` with `W ∈ ℛ`, `‖W‖_ℛ < δ`, and `B ∈ L^∞`. -/
theorem MemLpPlusLInfty.exists_memRealRollnik_add_memLp_top {V : R3 → ℝ}
    (hV : MemLpPlusLInfty V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W B : R3 → ℝ, V = W + B ∧ MemRealRollnik W ∧ rollnikNorm W < δ ∧
      MeasureTheory.MemLp B ∞ MeasureTheory.volume := by
  obtain ⟨C, hC, hHLS⟩ := exists_rollnikNorm_le_of_memLp_three_halves
  obtain ⟨W, B, rfl, hW_lp, hW_norm, hB⟩ :=
    hV.exists_memLp_three_halves_add_memLp_top (div_pos hδ hC)
  obtain ⟨hW_roll, hW_bd⟩ := hHLS W hW_lp
  exact ⟨W, B, rfl, hW_roll,
    hW_bd.trans_lt ((mul_lt_mul_of_pos_left hW_norm hC).trans_eq (mul_div_cancel₀ δ hC.ne')), hB⟩

private theorem scaled_rollnik_integrand_eq (η : ℝ → ℝ) (σ : ℝ) (V : R3 → ℝ) {ε : ℝ}
    (hε : 0 < ε) (x y : R3) :
    |scaledPotential η σ V ε x| * |scaledPotential η σ V ε y| / ‖x - y‖ ^ 2 =
      (|η ε| / ε ^ (σ + 1)) ^ 2 *
        (|V (ε⁻¹ • x)| * |V (ε⁻¹ • y)| / ‖ε⁻¹ • x - ε⁻¹ • y‖ ^ 2) := by
  have hε0 : ε ≠ 0 := hε.ne'
  have hε_pos : 0 < ε ^ σ := Real.rpow_pos_of_pos hε σ
  have hε1 : ε ^ (σ + 1) = ε ^ σ * ε := by rw [Real.rpow_add hε, Real.rpow_one]
  have hnorm : ‖ε⁻¹ • x - ε⁻¹ • y‖ = ε⁻¹ * ‖x - y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
  simp only [scaledPotential_apply, abs_mul, abs_div, abs_of_pos hε_pos, hnorm, mul_pow, hε1]
  by_cases hp : x = y
  · simp [hp]
  · have hn : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)
    field_simp [hε0, hε_pos.ne', hn]

private theorem integrable_comp_inv_smul_prod {F : R3 × R3 → ℝ}
    (hF : Integrable F (MeasureTheory.volume.prod MeasureTheory.volume)) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun p : R3 × R3 ↦ F (ε⁻¹ • p.1, ε⁻¹ • p.2))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
  set c : ℝ≥0∞ := ENNReal.ofReal |(ε⁻¹ ^ 3)⁻¹|
  have hmp1 := measurePreserving_smul_r3 (inv_ne_zero hε.ne')
  have hac : (c • (MeasureTheory.volume : MeasureTheory.Measure R3)).prod
      (c • (MeasureTheory.volume : MeasureTheory.Measure R3)) ≪
        (MeasureTheory.volume : MeasureTheory.Measure R3).prod MeasureTheory.volume :=
    (Measure.AbsolutelyContinuous.rfl.smul_left c).prod
      (Measure.AbsolutelyContinuous.rfl.smul_left c)
  have hm : AEStronglyMeasurable (fun p : R3 × R3 ↦ F (ε⁻¹ • p.1, ε⁻¹ • p.2))
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (hF.aestronglyMeasurable.mono_ac hac).comp_measurePreserving (hmp1.prod hmp1)
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral, MeasureTheory.lintegral_prod _ hm.eNorm]
  have hlin := hF.hasFiniteIntegral
  rw [HasFiniteIntegral, MeasureTheory.lintegral_prod _ hF.aestronglyMeasurable.eNorm] at hlin
  have habs : |ε ^ Module.finrank ℝ R3| = ε ^ 3 := by rw [finrank_r3, abs_of_pos (pow_pos hε 3)]
  have heq : (∫⁻ x : R3, ∫⁻ y : R3, ‖F (ε⁻¹ • x, ε⁻¹ • y)‖ₑ) =
      ENNReal.ofReal (ε ^ 3) * (ENNReal.ofReal (ε ^ 3) * ∫⁻ x : R3, ∫⁻ y : R3, ‖F (x, y)‖ₑ) := by
    calc (∫⁻ x : R3, ∫⁻ y : R3, ‖F (ε⁻¹ • x, ε⁻¹ • y)‖ₑ)
        = ∫⁻ x : R3, ENNReal.ofReal (ε ^ 3) * ∫⁻ y : R3, ‖F (ε⁻¹ • x, y)‖ₑ :=
          lintegral_congr fun x ↦ by
            rw [MeasureTheory.Measure.lintegral_comp_inv_smul (μ := MeasureTheory.volume)
              (fun y : R3 ↦ ‖F (ε⁻¹ • x, y)‖ₑ) hε.ne', habs]
      _ = ENNReal.ofReal (ε ^ 3) * ∫⁻ x : R3, ∫⁻ y : R3, ‖F (ε⁻¹ • x, y)‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (ε ^ 3) *
            (ENNReal.ofReal (ε ^ 3) * ∫⁻ x : R3, ∫⁻ y : R3, ‖F (x, y)‖ₑ) := by
          congr 1; rw [MeasureTheory.Measure.lintegral_comp_inv_smul (μ := MeasureTheory.volume)
            (fun x : R3 ↦ ∫⁻ y : R3, ‖F (x, y)‖ₑ) hε.ne', habs]
  rw [heq]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlin)

/-- Scaling invariance of the real Rollnik class `ℛ` for `ε > 0`. -/
theorem memRealRollnik_scaledPotential {V : R3 → ℝ} (hV : MemRealRollnik V)
    (η : ℝ → ℝ) (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    MemRealRollnik (scaledPotential η σ V ε) :=
  ⟨(aestronglyMeasurable_comp_smul_r3 hV.1 (inv_ne_zero hε.ne')).const_mul _,
    ((integrable_comp_inv_smul_prod hV.2 hε).const_mul ((|η ε| / ε ^ (σ + 1)) ^ 2)).congr
      (ae_of_all _ fun p ↦ (scaled_rollnik_integrand_eq η σ V hε p.1 p.2).symm)⟩

/-- Exact Rollnik norm scaling law `‖V_ε‖_ℛ = η(ε) ε^{2 - σ} ‖V‖_ℛ` for `ε > 0` and `η(ε) ≥ 0`. -/
theorem rollnikNorm_scaledPotential {η : ℝ → ℝ} (σ : ℝ) (V : R3 → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hη : 0 ≤ η ε) :
    rollnikNorm (scaledPotential η σ V ε) = η ε * ε ^ (2 - σ) * rollnikNorm V := by
  rcases hη.eq_or_lt with hη0 | hηpos
  · simp [rollnikNorm_def, scaledPotential_apply, ← hη0]
  · set F : R3 × R3 → ℝ := fun q ↦ |V q.1| * |V q.2| / ‖q.1 - q.2‖ ^ 2
    set G : R3 × R3 → ℝ := fun p ↦
      |scaledPotential η σ V ε p.1| * |scaledPotential η σ V ε p.2| / ‖p.1 - p.2‖ ^ 2
    by_cases hFi : Integrable F (MeasureTheory.volume.prod MeasureTheory.volume)
    · have hFc := integrable_comp_inv_smul_prod hFi hε
      have habs : |((ε⁻¹) ^ Module.finrank ℝ R3)⁻¹| = ε ^ 3 := by
        rw [finrank_r3, inv_pow, inv_inv, abs_of_pos (pow_pos hε 3)]
      have hprod_scale : (∫ p : R3 × R3, F (ε⁻¹ • p.1, ε⁻¹ • p.2)) =
          ε ^ (6 : ℝ) * ∫ q : R3 × R3, F q := by
        rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod _ hFc,
          MeasureTheory.integral_prod _ hFi]
        calc (∫ x : R3, ∫ y : R3, F (ε⁻¹ • x, ε⁻¹ • y))
            = ε ^ 3 * ∫ x : R3, ∫ y : R3, F (ε⁻¹ • x, y) := by
              rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
              dsimp only; rw [MeasureTheory.Measure.integral_comp_smul (μ := MeasureTheory.volume)
                (fun y : R3 ↦ F (ε⁻¹ • x, y)) ε⁻¹, habs, smul_eq_mul]
          _ = ε ^ 3 * (ε ^ 3 * ∫ x : R3, ∫ y : R3, F (x, y)) := by
              congr 1; rw [MeasureTheory.Measure.integral_comp_smul (μ := MeasureTheory.volume)
                (fun x : R3 ↦ ∫ y : R3, F (x, y)) ε⁻¹, habs, smul_eq_mul]
          _ = ε ^ (6 : ℝ) * ∫ x : R3, ∫ y : R3, F (x, y) := by
              rw [← mul_assoc, ← Real.rpow_natCast ε 3, ← Real.rpow_add hε]; norm_num
      have hint_eq : ∫ p : R3 × R3, G p = (η ε * ε ^ (2 - σ)) ^ 2 * ∫ q : R3 × R3, F q := by
        have hG_eq : ∫ p : R3 × R3, G p =
            (|η ε| / ε ^ (σ + 1)) ^ 2 * ∫ p : R3 × R3, F (ε⁻¹ • p.1, ε⁻¹ • p.2) := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun p ↦ scaled_rollnik_integrand_eq η σ V hε p.1 p.2)
        rw [hG_eq, hprod_scale, ← mul_assoc]; congr 1
        rw [abs_of_pos hηpos, div_pow, mul_pow, ← Real.rpow_natCast (ε ^ (σ + 1)) 2,
          ← Real.rpow_mul hε.le, ← Real.rpow_natCast (ε ^ (2 - σ)) 2,
          ← Real.rpow_mul hε.le, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hε.le,
          ← Real.rpow_add hε]; ring_nf
      rw [rollnikNorm_def, rollnikNorm_def, hint_eq, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg hη (Real.rpow_pos_of_pos hε _).le)]
    · have hGi : ¬ Integrable G (MeasureTheory.volume.prod MeasureTheory.volume) := fun hG ↦ hFi <|
        have hnz : (|η ε| / ε ^ (σ + 1)) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (div_pos (abs_pos.mpr hηpos.ne') (Real.rpow_pos_of_pos hε _)).ne'
        ((integrable_comp_inv_smul_prod hG (inv_pos.mpr hε)).const_mul
          (((|η ε| / ε ^ (σ + 1)) ^ 2)⁻¹)).congr (ae_of_all _ fun q ↦ by
            dsimp only [G, F]
            rw [inv_inv, scaled_rollnik_integrand_eq η σ V hε (ε • q.1) (ε • q.2),
              inv_smul_smul₀ hε.ne', inv_smul_smul₀ hε.ne', inv_mul_cancel_left₀ hnz])
      rw [rollnikNorm_def, rollnikNorm_def, MeasureTheory.Measure.volume_eq_prod,
        integral_undef hGi, integral_undef hFi]; simp


end Papers.arxiv_2209_07207
