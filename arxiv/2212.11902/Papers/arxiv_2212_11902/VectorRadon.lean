module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Classical gases with singular densities", arXiv:2212.11902 (v1),
   https://arxiv.org/abs/2212.11902. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Papers.arxiv_2212_11902.PhaseSpace

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma

/-!
# Vector-Valued Radon Measures `ℳ(ℝ^d, ℝ^d)` and the Vague Topology

Formalizes the space of vector-valued Radon measures `ℳ(ℝ^d, ℝ^d)` (`LocalVectorMeasure d`), its
finite-variation bounded restrictions, linear test pairings `⟨h ⊗ φ, μ⟩`, vague topology,
equality of the vague Borel σ-algebra with the cylinder σ-algebra, and countable separation,
supporting Section 2.1 and Theorem 2.2 of *Classical gases with singular densities*
(`arXiv:2212.11902v1`).

## Main declarations

- `LocalVectorMeasure`, `LocalVectorMeasure.toVectorMeasureOn`,
  `LocalVectorMeasure.toSignedMeasureOn`, `LocalVectorMeasure.exists_var_bound`,
  `LocalVectorMeasure.pairTest`, `LocalVectorMeasure.pairTest_eq_signedIntegral`,
  `LocalVectorMeasure.pairTest_eq_sub_integral`, `LocalVectorMeasure.ext_of_pairTest_eq`,
  `LocalVectorMeasure.instTopologicalSpace`, `LocalVectorMeasure.instT2Space`,
  `LocalVectorMeasure.borel_localVectorMeasure_eq_iSup_comap`,
  `LocalVectorMeasure.instCountablySeparated`.

## Source correspondence

- `main.tex` (`arXiv:2212.11902v1`, Section 2.1, lines 270–274).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped CompactlySupported ENNReal NNReal

namespace Papers.arxiv_2212_11902

/-! ### 1. Vector-valued Radon measures `ℳ(ℝ^d, ℝ^d)` -/

section LocalVectorMeasure

/-- A vector-valued Radon measure on `ℝ^d` (`ℳ(ℝ^d, ℝ^d)`): a σ-additive `ℝ^d`-valued set function
on bounded Borel subsets of `EuclideanSpace ℝ (Fin d)`, zero outside bounded Borel sets. Its
restriction to every bounded Borel set is a Mathlib `VectorMeasure` of finite total variation. -/
structure LocalVectorMeasure (d : ℕ) where
  /-- Underlying set function on subsets of `ℝ^d`. -/
  measureOf' : Set (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)
  /-- Value on the empty set is `0`. -/
  empty' : measureOf' ∅ = 0
  /-- Conventionally `0` on unbounded or non-measurable sets. -/
  not_bounded_or_measurable' : ∀ s, ¬(IsBounded s ∧ MeasurableSet s) → measureOf' s = 0
  /-- Countable additivity on pairwise disjoint measurable sets with bounded union. -/
  m_iUnion' : ∀ f : ℕ → Set (EuclideanSpace ℝ (Fin d)),
    (∀ i, MeasurableSet (f i)) → IsBounded (⋃ i, f i) → Pairwise (Disjoint on f) →
    HasSum (fun i ↦ measureOf' (f i)) (measureOf' (⋃ i, f i))

namespace LocalVectorMeasure

variable {d : ℕ}

instance instFunLike :
    FunLike (LocalVectorMeasure d) (Set (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)) where
  coe μ := μ.measureOf'
  coe_injective μ ν h := by cases μ; cases ν; congr

/-- Value of a `LocalVectorMeasure` on the empty set is `0`. -/
@[simp] theorem empty (μ : LocalVectorMeasure d) : μ ∅ = 0 := μ.empty'

/-- Value of a `LocalVectorMeasure` outside bounded measurable sets is `0`. -/
theorem of_not_bounded_or_measurable (μ : LocalVectorMeasure d)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : ¬(IsBounded s ∧ MeasurableSet s)) : μ s = 0 :=
  μ.not_bounded_or_measurable' s hs

/-- Countable additivity on pairwise disjoint measurable sets with bounded union. -/
theorem m_iUnion (μ : LocalVectorMeasure d) {f : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hfm : ∀ i, MeasurableSet (f i)) (hfb : IsBounded (⋃ i, f i))
    (hfd : Pairwise (Disjoint on f)) : HasSum (fun i ↦ μ (f i)) (μ (⋃ i, f i)) :=
  μ.m_iUnion' f hfm hfb hfd

/-- Two `LocalVectorMeasure`s are equal iff they agree on all bounded measurable sets. -/
@[ext] theorem ext {μ ν : LocalVectorMeasure d}
    (h : ∀ s, IsBounded s → MeasurableSet s → μ s = ν s) : μ = ν := by
  refine DFunLike.ext _ _ fun s ↦ ?_
  by_cases hs : IsBounded s ∧ MeasurableSet s
  · exact h s hs.1 hs.2
  · rw [μ.of_not_bounded_or_measurable hs, ν.of_not_bounded_or_measurable hs]

/-- The zero vector-valued Radon measure. -/
instance instZero : Zero (LocalVectorMeasure d) :=
  ⟨⟨0, rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ hasSum_zero⟩⟩
instance instInhabited : Inhabited (LocalVectorMeasure d) := ⟨0⟩
@[simp] theorem zero_apply (s : Set (EuclideanSpace ℝ (Fin d))) :
    (0 : LocalVectorMeasure d) s = 0 := (rfl)

/-- Pointwise addition of vector-valued Radon measures. -/
instance instAdd : Add (LocalVectorMeasure d) :=
  ⟨fun μ ν ↦ ⟨fun s ↦ μ s + ν s, by simp, fun s hs ↦ by
    simp [μ.of_not_bounded_or_measurable hs, ν.of_not_bounded_or_measurable hs],
    fun f hfm hfb hfd ↦ (μ.m_iUnion hfm hfb hfd).add (ν.m_iUnion hfm hfb hfd)⟩⟩
@[simp] theorem add_apply (μ ν : LocalVectorMeasure d) (s : Set (EuclideanSpace ℝ (Fin d))) :
    (μ + ν) s = μ s + ν s := (rfl)

/-- Pointwise negation of a vector-valued Radon measure. -/
instance instNeg : Neg (LocalVectorMeasure d) :=
  ⟨fun μ ↦ ⟨fun s ↦ -μ s, by simp, fun s hs ↦ by simp [μ.of_not_bounded_or_measurable hs],
    fun f hfm hfb hfd ↦ (μ.m_iUnion hfm hfb hfd).neg⟩⟩
@[simp] theorem neg_apply (μ : LocalVectorMeasure d) (s : Set (EuclideanSpace ℝ (Fin d))) :
    (-μ) s = -μ s := (rfl)

/-- Real scalar multiplication of a vector-valued Radon measure. -/
instance instSMul : SMul ℝ (LocalVectorMeasure d) :=
  ⟨fun c μ ↦ ⟨fun s ↦ c • μ s, by simp, fun s hs ↦ by simp [μ.of_not_bounded_or_measurable hs],
    fun f hfm hfb hfd ↦ (μ.m_iUnion hfm hfb hfd).const_smul c⟩⟩
@[simp] theorem smul_apply (c : ℝ) (μ : LocalVectorMeasure d)
    (s : Set (EuclideanSpace ℝ (Fin d))) : (c • μ) s = c • μ s := (rfl)

/-- Restriction of `μ` to a bounded Borel set `Λ`, yielding a Mathlib `VectorMeasure`. -/
def toVectorMeasureOn (μ : LocalVectorMeasure d) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) :
    VectorMeasure (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  measureOf' s := by classical exact if MeasurableSet s then μ (s ∩ Λ) else 0
  empty' := by simp
  not_measurable' s hs := by classical simp [hs]
  m_iUnion' f hfm hfd := by
    classical
    have hsum := μ.m_iUnion (fun i ↦ (hfm i).inter hΛm)
      (hΛb.subset (iUnion_subset fun _ ↦ inter_subset_right))
      (hfd.mono fun _ _ h ↦ h.mono inter_subset_left inter_subset_left)
    rw [← iUnion_inter] at hsum; simpa [hfm, MeasurableSet.iUnion hfm] using hsum

/-- Evaluation of `toVectorMeasureOn` on a measurable set. -/
theorem toVectorMeasureOn_apply (μ : LocalVectorMeasure d) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) : μ.toVectorMeasureOn hΛb hΛm s = μ (s ∩ Λ) := by
  classical exact ite_eq_left hs

/-- `toVectorMeasureOn` agrees with `μ` on measurable subsets of `Λ`. -/
theorem toVectorMeasureOn_apply_of_subset (μ : LocalVectorMeasure d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (hsΛ : s ⊆ Λ) :
    μ.toVectorMeasureOn hΛb hΛm s = μ s := by
  rw [μ.toVectorMeasureOn_apply hΛb hΛm hs, inter_eq_left.mpr hsΛ]

/-- Coordinate signed measure `A ↦ ⟨h, μ(A ∩ Λ)⟩` on a bounded Borel set `Λ`. -/
def toSignedMeasureOn (μ : LocalVectorMeasure d) (h : EuclideanSpace ℝ (Fin d))
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) :
    SignedMeasure (EuclideanSpace ℝ (Fin d)) :=
  (μ.toVectorMeasureOn hΛb hΛm).mapRange (innerSL ℝ h).toAddMonoidHom (innerSL ℝ h).continuous

/-- Evaluation of `toSignedMeasureOn` on a measurable set. -/
theorem toSignedMeasureOn_apply (μ : LocalVectorMeasure d) (h : EuclideanSpace ℝ (Fin d))
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    μ.toSignedMeasureOn h hΛb hΛm s = inner ℝ h (μ (s ∩ Λ)) := by
  simp [toSignedMeasureOn, μ.toVectorMeasureOn_apply hΛb hΛm hs]

/-- Evaluation of `toSignedMeasureOn` on a measurable subset of `Λ`. -/
theorem toSignedMeasureOn_apply_of_subset (μ : LocalVectorMeasure d)
    (h : EuclideanSpace ℝ (Fin d)) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) (hsΛ : s ⊆ Λ) :
    μ.toSignedMeasureOn h hΛb hΛm s = inner ℝ h (μ s) := by
  rw [μ.toSignedMeasureOn_apply h hΛb hΛm hs, inter_eq_left.mpr hsΛ]

/-- Compatibility of `toSignedMeasureOn` with `VectorMeasure.restrict`. -/
theorem toSignedMeasureOn_restrict (μ : LocalVectorMeasure d) (h : EuclideanSpace ℝ (Fin d))
    {Λ₁ Λ₂ : Set (EuclideanSpace ℝ (Fin d))} (h₁b : IsBounded Λ₁) (h₁m : MeasurableSet Λ₁)
    (h₂b : IsBounded Λ₂) (h₂m : MeasurableSet Λ₂) (hsub : Λ₁ ⊆ Λ₂) :
    (μ.toSignedMeasureOn h h₂b h₂m).restrict Λ₁ = μ.toSignedMeasureOn h h₁b h₁m := by
  ext s hs
  rw [VectorMeasure.restrict_apply _ h₁m hs, μ.toSignedMeasureOn_apply h h₂b h₂m (hs.inter h₁m),
    μ.toSignedMeasureOn_apply h h₁b h₁m hs, inter_assoc, inter_eq_left.mpr hsub]

private lemma basis_expansion (x : EuclideanSpace ℝ (Fin d)) :
    x = ∑ i : Fin d, x.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
    conj_trivial, one_mul] using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' x).symm

private lemma norm_single_one (i : Fin d) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [← EuclideanSpace.basisFun_apply]; exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i

private lemma integrable_cc (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ))
    (m : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure m] :
    Integrable (φ : EuclideanSpace ℝ (Fin d) → ℝ) m :=
  φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport

private lemma abs_cc_le_norm (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : |φ x| ≤ ‖φ.toBoundedContinuousFunction‖ := by
  simpa [Real.norm_eq_abs] using φ.toBoundedContinuousFunction.norm_coe_le_norm x

/-- Every bounded-set restriction `μ.toVectorMeasureOn hΛb hΛm` has finite total variation. -/
theorem isFiniteMeasure_variation_toVectorMeasureOn (μ : LocalVectorMeasure d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) :
    IsFiniteMeasure (μ.toVectorMeasureOn hΛb hΛm).variation := by
  let v := μ.toVectorMeasureOn hΛb hΛm
  let m : Measure (EuclideanSpace ℝ (Fin d)) :=
    ∑ i : Fin d, (μ.toSignedMeasureOn (EuclideanSpace.single i 1) hΛb hΛm).totalVariation
  refine isFiniteMeasure_of_le m (VectorMeasure.variation_le_of_forall_eNorm_le fun E _ ↦ ?_)
  have hnorm : ‖v E‖ ≤ ∑ i : Fin d,
      ‖μ.toSignedMeasureOn (EuclideanSpace.single i 1) hΛb hΛm E‖ :=
    calc ‖v E‖ = ‖∑ i : Fin d, (v E).ofLp i • EuclideanSpace.single i (1 : ℝ)‖ :=
          congrArg norm (basis_expansion (v E))
      _ ≤ ∑ i : Fin d, ‖(v E).ofLp i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, ‖μ.toSignedMeasureOn (EuclideanSpace.single i 1) hΛb hΛm E‖ :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, norm_single_one, mul_one]
          simp [toSignedMeasureOn, v, EuclideanSpace.inner_single_left]
  calc ‖v E‖ₑ = ENNReal.ofReal ‖v E‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (∑ i : Fin d,
        ‖μ.toSignedMeasureOn (EuclideanSpace.single i 1) hΛb hΛm E‖) :=
      ENNReal.ofReal_le_ofReal hnorm
    _ = ∑ i : Fin d, ‖μ.toSignedMeasureOn (EuclideanSpace.single i 1) hΛb hΛm E‖ₑ := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
      exact Finset.sum_congr rfl fun i _ ↦ ofReal_norm _
    _ ≤ ∑ i : Fin d, (μ.toSignedMeasureOn (EuclideanSpace.single i 1) hΛb hΛm).totalVariation E :=
      Finset.sum_le_sum fun i _ ↦ SignedMeasure.eNorm_le_totalVariation _ E
    _ = m E := by simp [m]

/-- Finite total-variation bound of a `LocalVectorMeasure` on every bounded set `Λ`. -/
theorem exists_var_bound (μ : LocalVectorMeasure d) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛb : IsBounded Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset ℕ) (A : ℕ → Set (EuclideanSpace ℝ (Fin d))),
      (∀ i ∈ s, MeasurableSet (A i) ∧ A i ⊆ Λ) →
      Pairwise (Disjoint on fun i : s ↦ A i) → ∑ i ∈ s, ‖μ (A i)‖ ≤ C := by
  let v := μ.toVectorMeasureOn hΛb.closure isClosed_closure.measurableSet
  have : IsFiniteMeasure v.variation :=
    μ.isFiniteMeasure_variation_toVectorMeasureOn hΛb.closure isClosed_closure.measurableSet
  refine ⟨v.variation.real univ, measureReal_nonneg, fun s A hA hdisj ↦ ?_⟩
  have hpd : (s : Set ℕ).PairwiseDisjoint A := fun i hi j hj hij ↦
    hdisj (show (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ from fun h ↦ hij (congrArg Subtype.val h))
  calc ∑ i ∈ s, ‖μ (A i)‖
      = ∑ i ∈ s, ‖v (A i)‖ := Finset.sum_congr rfl fun i hi ↦ by
        rw [μ.toVectorMeasureOn_apply_of_subset _ _ (hA i hi).1 ((hA i hi).2.trans subset_closure)]
    _ ≤ ∑ i ∈ s, v.variation.real (A i) :=
        Finset.sum_le_sum fun _ _ ↦ VectorMeasure.norm_measure_le_variation
    _ = v.variation.real (⋃ i ∈ s, A i) :=
        (measureReal_biUnion_finset hpd (fun i hi ↦ (hA i hi).1)).symm
    _ ≤ v.variation.real univ := measureReal_mono (subset_univ _)

/-- Variation bound for `toSignedMeasureOn` relative to `toVectorMeasureOn`. -/
theorem totalVariation_toSignedMeasureOn_le (μ : LocalVectorMeasure d)
    (h : EuclideanSpace ℝ (Fin d)) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) :
    (μ.toSignedMeasureOn h hΛb hΛm).totalVariation ≤
      ‖h‖₊ • (μ.toVectorMeasureOn hΛb hΛm).variation := by
  rw [SignedMeasure.totalVariation_eq_variation]
  refine VectorMeasure.variation_le_of_forall_eNorm_le fun E hE ↦ ?_
  rw [μ.toSignedMeasureOn_apply h hΛb hΛm hE, ← μ.toVectorMeasureOn_apply hΛb hΛm hE,
    _root_.smul_apply, ENNReal.smul_def, smul_eq_mul, ← eNorm_eq_nnNorm]
  calc ‖inner ℝ h (μ.toVectorMeasureOn hΛb hΛm E)‖ₑ
      ≤ ‖h‖ₑ * ‖μ.toVectorMeasureOn hΛb hΛm E‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _)
    _ ≤ ‖h‖ₑ * (μ.toVectorMeasureOn hΛb hΛm).variation E := by
        gcongr; exact VectorMeasure.eNorm_measure_le_variation _ E

/-! #### Signed-measure integration and the linear pairing `pairTest` -/

private def signedIntegral (s : SignedMeasure (EuclideanSpace ℝ (Fin d)))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) : ℝ :=
  ∫ x, φ x ∂s.toJordanDecomposition.posPart - ∫ x, φ x ∂s.toJordanDecomposition.negPart

private lemma signedIntegral_eq_sub {s : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hs : s = μ₁.toSignedMeasure - μ₂.toSignedMeasure) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    signedIntegral s φ = ∫ x, φ x ∂μ₁ - ∫ x, φ x ∂μ₂ := by
  have heq : s.toJordanDecomposition.posPart + μ₂ = μ₁ + s.toJordanDecomposition.negPart := by
    rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff, Measure.toSignedMeasure_add,
      Measure.toSignedMeasure_add]
    exact sub_eq_sub_iff_add_eq_add.mp (hs ▸ s.toSignedMeasure_toJordanDecomposition)
  have hint := congrArg (fun m ↦ ∫ x, φ x ∂m) heq
  rw [integral_add_measure (integrable_cc φ _) (integrable_cc φ _),
    integral_add_measure (integrable_cc φ _) (integrable_cc φ _)] at hint
  unfold signedIntegral; linarith

private lemma signedIntegral_restrict (s : SignedMeasure (EuclideanSpace ℝ (Fin d)))
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : MeasurableSet Λ)
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (hsupp : tsupport φ ⊆ Λ) :
    signedIntegral (s.restrict Λ) φ = signedIntegral s φ := by
  have hres : s.restrict Λ =
      (s.toJordanDecomposition.posPart.restrict Λ).toSignedMeasure -
      (s.toJordanDecomposition.negPart.restrict Λ).toSignedMeasure := by
    rw [← VectorMeasure.restrict_toSignedMeasure hΛ, ← VectorMeasure.restrict_toSignedMeasure hΛ,
      ← VectorMeasure.restrict_sub]
    exact congrArg (fun t ↦ t.restrict Λ) s.toSignedMeasure_toJordanDecomposition.symm
  rw [signedIntegral_eq_sub hres]
  have hind : Λ.indicator (φ : EuclideanSpace ℝ (Fin d) → ℝ) = φ := by
    ext x; by_cases hx : x ∈ Λ
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hsupp hm))]
  unfold signedIntegral; rw [← integral_indicator hΛ, ← integral_indicator hΛ, hind]

private lemma signedIntegral_add_measure (s₁ s₂ : SignedMeasure (EuclideanSpace ℝ (Fin d)))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    signedIntegral (s₁ + s₂) φ = signedIntegral s₁ φ + signedIntegral s₂ φ := by
  have hs : s₁ + s₂ =
      (s₁.toJordanDecomposition.posPart + s₂.toJordanDecomposition.posPart).toSignedMeasure -
      (s₁.toJordanDecomposition.negPart + s₂.toJordanDecomposition.negPart).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    calc s₁ + s₂
        = (s₁.toJordanDecomposition.posPart.toSignedMeasure -
            s₁.toJordanDecomposition.negPart.toSignedMeasure) +
          (s₂.toJordanDecomposition.posPart.toSignedMeasure -
            s₂.toJordanDecomposition.negPart.toSignedMeasure) := by
          rw [← JordanDecomposition.toSignedMeasure, ← JordanDecomposition.toSignedMeasure,
            s₁.toSignedMeasure_toJordanDecomposition, s₂.toSignedMeasure_toJordanDecomposition]
      _ = _ := by abel
  rw [signedIntegral_eq_sub hs, integral_add_measure (integrable_cc φ _) (integrable_cc φ _),
    integral_add_measure (integrable_cc φ _) (integrable_cc φ _)]
  unfold signedIntegral; ring

private lemma signedIntegral_smul_measure (c : ℝ) (s : SignedMeasure (EuclideanSpace ℝ (Fin d)))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    signedIntegral (c • s) φ = c * signedIntegral s φ := by
  unfold signedIntegral; rw [SignedMeasure.toJordanDecomposition_smul_real]
  by_cases hc : 0 ≤ c
  · rw [JordanDecomposition.real_smul_posPart_nonneg _ _ hc,
      JordanDecomposition.real_smul_negPart_nonneg _ _ hc,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    simp [NNReal.smul_def, Real.coe_toNNReal c hc, mul_sub]
  · have hlt : c < 0 := not_le.mp hc
    rw [JordanDecomposition.real_smul_posPart_neg _ _ hlt,
      JordanDecomposition.real_smul_negPart_neg _ _ hlt,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal (-c) (by linarith)]; ring

private lemma abs_signedIntegral_le (s : SignedMeasure (EuclideanSpace ℝ (Fin d)))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    |signedIntegral s φ| ≤ ‖φ.toBoundedContinuousFunction‖ * s.totalVariation.real univ := by
  have hp := (integrable_cc φ s.toJordanDecomposition.posPart).abs
  have hn := (integrable_cc φ s.toJordanDecomposition.negPart).abs
  calc |signedIntegral s φ|
      ≤ |∫ x, φ x ∂s.toJordanDecomposition.posPart| +
        |∫ x, φ x ∂s.toJordanDecomposition.negPart| := abs_sub _ _
    _ ≤ (∫ x, |φ x| ∂s.toJordanDecomposition.posPart) +
        (∫ x, |φ x| ∂s.toJordanDecomposition.negPart) :=
      add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs
    _ = ∫ x, |φ x| ∂s.totalVariation := (integral_add_measure hp hn).symm
    _ ≤ ∫ _, ‖φ.toBoundedContinuousFunction‖ ∂s.totalVariation :=
      integral_mono (integrable_add_measure.mpr ⟨hp, hn⟩) (integrable_const _) (abs_cc_le_norm φ)
    _ = ‖φ.toBoundedContinuousFunction‖ * s.totalVariation.real univ := by
      rw [integral_const, smul_eq_mul, mul_comm]

/-- Linear pairing `⟨h ⊗ φ, μ⟩ = ∫ φ(x) ⟨h, μ(dx)⟩` for `h ∈ ℝ^d` and `φ ∈ C_c(ℝ^d, ℝ)`. -/
def pairTest (μ : LocalVectorMeasure d) (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) : ℝ :=
  signedIntegral
    (μ.toSignedMeasureOn h φ.hasCompactSupport.isBounded (isClosed_tsupport φ).measurableSet) φ

/-- `pairTest μ h φ` can be evaluated on any bounded Borel set `Λ` containing `tsupport φ`. -/
theorem pairTest_eq_signedIntegral (μ : LocalVectorMeasure d) (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) (hsupp : tsupport φ ⊆ Λ) :
    pairTest μ h φ =
      ∫ x, φ x ∂(μ.toSignedMeasureOn h hΛb hΛm).toJordanDecomposition.posPart -
      ∫ x, φ x ∂(μ.toSignedMeasureOn h hΛb hΛm).toJordanDecomposition.negPart := by
  unfold pairTest
  rw [← μ.toSignedMeasureOn_restrict h φ.hasCompactSupport.isBounded
    (isClosed_tsupport φ).measurableSet hΛb hΛm hsupp]
  exact signedIntegral_restrict _ (isClosed_tsupport φ).measurableSet φ Subset.rfl

/-- If `μ.toSignedMeasureOn h hΛb hΛm = μ₁.toSignedMeasure - μ₂.toSignedMeasure` for finite
measures `μ₁, μ₂` on a bounded Borel set `Λ ⊇ tsupport φ`, then `pairTest μ h φ` equals the
difference of their integrals against `φ`. -/
theorem pairTest_eq_sub_integral (μ : LocalVectorMeasure d) (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) (hsupp : tsupport φ ⊆ Λ)
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hs : μ.toSignedMeasureOn h hΛb hΛm = μ₁.toSignedMeasure - μ₂.toSignedMeasure) :
    pairTest μ h φ = ∫ x, φ x ∂μ₁ - ∫ x, φ x ∂μ₂ := by
  rw [pairTest_eq_signedIntegral μ h φ hΛb hΛm hsupp]
  exact signedIntegral_eq_sub hs φ

/-- `pairTest` is additive in the measure argument. -/
theorem pairTest_add_measure (μ ν : LocalVectorMeasure d) (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    pairTest (μ + ν) h φ = pairTest μ h φ + pairTest ν h φ := by
  let hB := φ.hasCompactSupport.isBounded; let hM := (isClosed_tsupport φ).measurableSet
  have hadd : (μ + ν).toSignedMeasureOn h hB hM =
      μ.toSignedMeasureOn h hB hM + ν.toSignedMeasureOn h hB hM := by
    ext s hs; simp [toSignedMeasureOn_apply _ _ _ _ hs, inner_add_right]
  rw [pairTest, hadd, signedIntegral_add_measure]; rfl

/-- `pairTest` is homogeneous in the measure argument. -/
theorem pairTest_smul_measure (c : ℝ) (μ : LocalVectorMeasure d) (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) : pairTest (c • μ) h φ = c * pairTest μ h φ := by
  let hB := φ.hasCompactSupport.isBounded; let hM := (isClosed_tsupport φ).measurableSet
  have hsmul : (c • μ).toSignedMeasureOn h hB hM = c • μ.toSignedMeasureOn h hB hM := by
    ext s hs; simp [toSignedMeasureOn_apply _ _ _ _ hs, inner_smul_right]
  rw [pairTest, hsmul, signedIntegral_smul_measure]; rfl

/-- `pairTest` vanishes on the zero measure. -/
@[simp] theorem pairTest_zero_measure (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) : pairTest (0 : LocalVectorMeasure d) h φ = 0 := by
  have h0 : (0 : ℝ) • (0 : LocalVectorMeasure d) = 0 := ext fun _ _ _ ↦ by simp
  simpa [h0] using pairTest_smul_measure 0 0 h φ

/-- `pairTest` is additive in the direction vector `h`. -/
theorem pairTest_add_left (μ : LocalVectorMeasure d) (h₁ h₂ : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    pairTest μ (h₁ + h₂) φ = pairTest μ h₁ φ + pairTest μ h₂ φ := by
  let hB := φ.hasCompactSupport.isBounded; let hM := (isClosed_tsupport φ).measurableSet
  have hadd : μ.toSignedMeasureOn (h₁ + h₂) hB hM =
      μ.toSignedMeasureOn h₁ hB hM + μ.toSignedMeasureOn h₂ hB hM := by
    ext s hs; simp [toSignedMeasureOn_apply _ _ _ _ hs, inner_add_left]
  rw [pairTest, hadd, signedIntegral_add_measure]; rfl

/-- `pairTest` is homogeneous in the direction vector `h`. -/
theorem pairTest_smul_left (μ : LocalVectorMeasure d) (c : ℝ) (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) : pairTest μ (c • h) φ = c * pairTest μ h φ := by
  let hB := φ.hasCompactSupport.isBounded; let hM := (isClosed_tsupport φ).measurableSet
  have hsmul : μ.toSignedMeasureOn (c • h) hB hM = c • μ.toSignedMeasureOn h hB hM := by
    ext s hs; simp [toSignedMeasureOn_apply _ _ _ _ hs, inner_smul_left]
  rw [pairTest, hsmul, signedIntegral_smul_measure]; rfl

/-- `pairTest` vanishes at `h = 0`. -/
@[simp] theorem pairTest_zero_left (μ : LocalVectorMeasure d)
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) : pairTest μ 0 φ = 0 := by
  simpa using pairTest_smul_left μ 0 0 φ

/-- Expansion of `pairTest μ h φ` along the standard orthonormal basis of `ℝ^d`. -/
theorem pairTest_eq_sum_basis (μ : LocalVectorMeasure d) (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    pairTest μ h φ = ∑ i : Fin d, h.ofLp i * pairTest μ (EuclideanSpace.single i 1) φ := by
  conv_lhs => rw [basis_expansion h]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his, pairTest_add_left, pairTest_smul_left, ih]

/-- `pairTest` is additive in the test function `φ`. -/
theorem pairTest_add_right (μ : LocalVectorMeasure d) (h : EuclideanSpace ℝ (Fin d))
    (φ₁ φ₂ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    pairTest μ h (φ₁ + φ₂) = pairTest μ h φ₁ + pairTest μ h φ₂ := by
  have hΛb := φ₁.hasCompactSupport.isBounded.union φ₂.hasCompactSupport.isBounded
  have hΛm := (isClosed_tsupport φ₁).measurableSet.union (isClosed_tsupport φ₂).measurableSet
  rw [μ.pairTest_eq_signedIntegral h (φ₁ + φ₂) hΛb hΛm (tsupport_add (f := ⇑φ₁) (g := ⇑φ₂)),
    μ.pairTest_eq_signedIntegral h φ₁ hΛb hΛm subset_union_left,
    μ.pairTest_eq_signedIntegral h φ₂ hΛb hΛm subset_union_right]
  simp only [CompactlySupportedContinuousMap.coe_add, Pi.add_apply]
  rw [integral_add (integrable_cc φ₁ _) (integrable_cc φ₂ _),
    integral_add (integrable_cc φ₁ _) (integrable_cc φ₂ _)]; ring

/-- `pairTest` is homogeneous in the test function `φ`. -/
theorem pairTest_smul_right (μ : LocalVectorMeasure d) (h : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) : pairTest μ h (c • φ) = c * pairTest μ h φ := by
  rw [μ.pairTest_eq_signedIntegral h (c • φ) φ.hasCompactSupport.isBounded
      (isClosed_tsupport φ).measurableSet (tsupport_smul_subset_right (fun _ ↦ c) ⇑φ),
    μ.pairTest_eq_signedIntegral h φ φ.hasCompactSupport.isBounded
      (isClosed_tsupport φ).measurableSet Subset.rfl]
  simp only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
    integral_const_mul]; ring

/-- `pairTest` respects subtraction in the test function `φ`. -/
theorem pairTest_sub_right (μ : LocalVectorMeasure d) (h : EuclideanSpace ℝ (Fin d))
    (φ₁ φ₂ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    pairTest μ h (φ₁ - φ₂) = pairTest μ h φ₁ - pairTest μ h φ₂ := by
  rw [show φ₁ - φ₂ = φ₁ + (-1 : ℝ) • φ₂ by ext x; simp [sub_eq_add_neg],
    pairTest_add_right, pairTest_smul_right]; ring

/-- Quantitative local total-variation bound on `|pairTest μ h φ|` for `tsupport φ ⊆ Λ`. -/
theorem abs_pairTest_le (μ : LocalVectorMeasure d) (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) (hsupp : tsupport φ ⊆ Λ) :
    |pairTest μ h φ| ≤ (μ.toVectorMeasureOn hΛb hΛm).variation.real univ * ‖h‖ *
      ‖φ.toBoundedContinuousFunction‖ := by
  have : IsFiniteMeasure (μ.toVectorMeasureOn hΛb hΛm).variation :=
    μ.isFiniteMeasure_variation_toVectorMeasureOn hΛb hΛm
  have htv : (μ.toSignedMeasureOn h hΛb hΛm).totalVariation.real univ ≤
      ‖h‖ * (μ.toVectorMeasureOn hΛb hΛm).variation.real univ := by
    have h1 := ENNReal.toReal_mono (measure_ne_top _ _)
      (μ.totalVariation_toSignedMeasureOn_le h hΛb hΛm univ)
    rwa [_root_.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, coe_nnNorm] at h1
  calc |pairTest μ h φ|
      = |signedIntegral (μ.toSignedMeasureOn h hΛb hΛm) φ| := by
        rw [μ.pairTest_eq_signedIntegral h φ hΛb hΛm hsupp]; rfl
    _ ≤ ‖φ.toBoundedContinuousFunction‖ *
        (μ.toSignedMeasureOn h hΛb hΛm).totalVariation.real univ := abs_signedIntegral_le _ φ
    _ ≤ ‖φ.toBoundedContinuousFunction‖ *
        (‖h‖ * (μ.toVectorMeasureOn hΛb hΛm).variation.real univ) :=
      mul_le_mul_of_nonneg_left htv (norm_nonneg _)
    _ = _ := by ring

/-- Boundedness of `pairTest μ h φ` on every centered closed ball `closedBall 0 m`. -/
theorem exists_bound_pairTest_closedBall (μ : LocalVectorMeasure d) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : EuclideanSpace ℝ (Fin d)) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)),
      tsupport φ ⊆ Metric.closedBall 0 (m : ℝ) →
      |pairTest μ h φ| ≤ C * ‖h‖ * ‖φ.toBoundedContinuousFunction‖ :=
  ⟨(μ.toVectorMeasureOn Metric.isBounded_closedBall measurableSet_closedBall).variation.real univ,
    measureReal_nonneg, fun h φ hsupp ↦ μ.abs_pairTest_le h φ _ _ hsupp⟩

/-- Uniqueness of vector-valued Radon measures from their linear pairings `pairTest`. -/
theorem ext_of_pairTest_eq {μ ν : LocalVectorMeasure d}
    (heq : ∀ (h : EuclideanSpace ℝ (Fin d)) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)),
      pairTest μ h φ = pairTest ν h φ) : μ = ν := by
  refine LocalVectorMeasure.ext fun A hAb hAm ↦ ?_
  obtain ⟨r, hr⟩ := hAb.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨k, hk⟩ := exists_nat_ge r
  have hAk : A ⊆ Metric.closedBall 0 k := hr.trans (Metric.closedBall_subset_closedBall hk)
  obtain ⟨χ0, hχ1, hχcomp, hχsupp, hχIcc⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) k)
    Metric.isOpen_ball (Metric.closedBall_subset_ball (by linarith : (k : ℝ) < k + 1))
  let χ : C_c(EuclideanSpace ℝ (Fin d), ℝ) := ⟨χ0, hχcomp⟩
  let Λ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (k + 1)
  have hΛb : IsBounded Λ := Metric.isBounded_closedBall
  have hΛm : MeasurableSet Λ := measurableSet_closedBall
  refine ext_inner_left ℝ fun h ↦ ?_
  let s₁ := μ.toSignedMeasureOn h hΛb hΛm
  let s₂ := ν.toSignedMeasureOn h hΛb hΛm
  let μL := s₁.toJordanDecomposition.posPart + s₂.toJordanDecomposition.negPart
  let μR := s₂.toJordanDecomposition.posPart + s₁.toJordanDecomposition.negPart
  let w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (χ0 x)
  have hw_m : Measurable w := ENNReal.measurable_ofReal.comp χ0.continuous.measurable
  have hfin_wd : ∀ (m : Measure (EuclideanSpace ℝ (Fin d))), [IsFiniteMeasure m] →
      IsFiniteMeasure (m.withDensity w) := fun m _ ↦ ⟨lt_of_le_of_lt (by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ x, w x ∂m ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂m :=
          lintegral_mono fun x ↦ by simpa [w] using ENNReal.ofReal_le_ofReal (hχIcc x).2
      _ = m univ := by simp) (measure_lt_top m univ)⟩
  have : IsFiniteMeasure (μL.withDensity w) := hfin_wd μL
  have : IsFiniteMeasure (μR.withDensity w) := hfin_wd μR
  have hm_eq : μL.withDensity w = μR.withDensity w := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
    let χφ : C_c(EuclideanSpace ℝ (Fin d), ℝ) :=
      ⟨⟨fun x ↦ χ0 x * φ x, χ0.continuous.mul φ.continuous⟩, χ.hasCompactSupport.mul_right⟩
    have hsupp : tsupport (χφ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Λ :=
      (tsupport_mul_subset_left (f := ⇑χ0) (g := ⇑φ)).trans
        (hχsupp.trans Metric.ball_subset_closedBall)
    have hpair := heq h χφ
    rw [μ.pairTest_eq_signedIntegral h χφ hΛb hΛm hsupp,
      ν.pairTest_eq_signedIntegral h χφ hΛb hΛm hsupp] at hpair
    have hLR : ∫ x, χ0 x * φ x ∂μL = ∫ x, χ0 x * φ x ∂μR := by
      change ∫ x, χφ x ∂μL = ∫ x, χφ x ∂μR
      rw [integral_add_measure (integrable_cc χφ _) (integrable_cc χφ _),
        integral_add_measure (integrable_cc χφ _) (integrable_cc χφ _)]; linarith
    rw [integral_withDensity_eq_integral_toReal_smul hw_m (Eventually.of_forall fun _ ↦
        ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hw_m (Eventually.of_forall fun _ ↦
        ENNReal.ofReal_lt_top)]
    simpa only [w, ENNReal.toReal_ofReal (hχIcc _).1, smul_eq_mul] using hLR
  have hwd : ∀ (m : Measure (EuclideanSpace ℝ (Fin d))), m.withDensity w A = m A := fun m ↦ by
    rw [withDensity_apply _ hAm]
    calc ∫⁻ x in A, w x ∂m = ∫⁻ _ in A, (1 : ℝ≥0∞) ∂m :=
          setLIntegral_congr_fun hAm fun x hx ↦ by simp [w, show χ0 x = 1 from hχ1 (hAk hx)]
      _ = m A := by simp
  have hreal := congrArg ENNReal.toReal (by simpa only [hwd] using congrArg (· A) hm_eq)
  simp only [μL, μR, _root_.add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  have hs_eq : s₁ A = s₂ A := by
    rw [s₁.apply_eq_posPart_real_sub_negPart_real hAm,
      s₂.apply_eq_posPart_real_sub_negPart_real hAm]
    simp only [Measure.real]; linarith
  have hAΛ : A ⊆ Λ := hAk.trans (Metric.closedBall_subset_closedBall (by linarith))
  rwa [μ.toSignedMeasureOn_apply_of_subset h hΛb hΛm hAm hAΛ,
    ν.toSignedMeasureOn_apply_of_subset h hΛb hΛm hAm hAΛ] at hs_eq

/-! #### Vague topology, Borel = cylinder σ-algebra, and countable separation -/

/-- The vague topology on `LocalVectorMeasure d`, induced by `μ ↦ pairTest μ h φ`. -/
instance instTopologicalSpace : TopologicalSpace (LocalVectorMeasure d) :=
  TopologicalSpace.induced
    (fun μ (p : EuclideanSpace ℝ (Fin d) × C_c(EuclideanSpace ℝ (Fin d), ℝ)) ↦
      pairTest μ p.1 p.2) inferInstance

/-- Continuity of `μ ↦ pairTest μ h φ` in the vague topology. -/
@[fun_prop] theorem continuous_pairTest (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    Continuous (fun μ : LocalVectorMeasure d ↦ pairTest μ h φ) := by
  change Continuous ((fun f : (EuclideanSpace ℝ (Fin d) × C_c(EuclideanSpace ℝ (Fin d), ℝ)) → ℝ ↦
    f (h, φ)) ∘ fun μ : LocalVectorMeasure d ↦ fun p ↦ pairTest μ p.1 p.2)
  exact (continuous_apply (h, φ)).comp continuous_induced_dom

/-- Vague convergence is equivalent to convergence of all pairings `pairTest μ h φ`. -/
theorem tendsto_iff_forall_pairTest {ι : Type*} {l : Filter ι}
    {μs : ι → LocalVectorMeasure d} {μ : LocalVectorMeasure d} :
    Tendsto μs l (𝓝 μ) ↔
      ∀ (h : EuclideanSpace ℝ (Fin d)) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)),
        Tendsto (fun i ↦ pairTest (μs i) h φ) l (𝓝 (pairTest μ h φ)) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]; simp [Prod.forall]

/-- The vague topology on `LocalVectorMeasure d` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (LocalVectorMeasure d) :=
  (IsEmbedding.mk ⟨rfl⟩ fun _ _ h ↦ ext_of_pairTest_eq fun h' φ ↦ congrFun h (h', φ)).t2Space

/-- Borel measurable space on `LocalVectorMeasure d`. -/
instance instMeasurableSpace : MeasurableSpace (LocalVectorMeasure d) :=
  borel (LocalVectorMeasure d)
/-- `LocalVectorMeasure d` is a `BorelSpace` for its vague topology. -/
instance instBorelSpace : BorelSpace (LocalVectorMeasure d) := ⟨rfl⟩

private lemma exists_countable_dense_closedBall (d : ℕ) :
    ∃ G : ℕ → ℕ → C_c(EuclideanSpace ℝ (Fin d), ℝ),
      (∀ (m k : ℕ), tsupport (G m k : EuclideanSpace ℝ (Fin d) → ℝ) ⊆
        Metric.closedBall 0 ((m + 1 : ℕ) : ℝ)) ∧
      (∀ (m : ℕ) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)),
        tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Metric.closedBall 0 (m : ℝ) →
        ∀ ε > 0, ∃ k, ∀ x, |φ x - G m k x| ≤ ε) := by
  suffices ∀ m : ℕ, ∃ g : ℕ → C_c(EuclideanSpace ℝ (Fin d), ℝ),
      (∀ k, tsupport (g k : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Metric.closedBall 0 ((m + 1 : ℕ) : ℝ)) ∧
      ∀ (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)),
        tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Metric.closedBall 0 (m : ℝ) →
        ∀ ε > 0, ∃ k, ∀ x, |φ x - g k x| ≤ ε by
    choose G h1 h2 using this; exact ⟨G, h1, h2⟩
  intro m
  have hm_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ) ⊆
      Metric.ball 0 ((m + 1 : ℕ) : ℝ) := Metric.closedBall_subset_ball (by push_cast; linarith)
  obtain ⟨ψ, hψ1, hψcomp, hψsupp, hψIcc⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ)) Metric.isOpen_ball hm_sub
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m + 1 : ℕ) : ℝ)
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 _)
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq C(↥K, ℝ)
  have hext : ∀ k, ∃ f : C(EuclideanSpace ℝ (Fin d), ℝ), ∀ x : ↥K, f x = u k x := fun k ↦ by
    obtain ⟨f, hf⟩ := (u k).exists_restrict_eq Metric.isClosed_closedBall
    exact ⟨f, fun x ↦ by simpa using congrFun (congrArg DFunLike.coe hf) x⟩
  choose f hf using hext
  let g : ℕ → C_c(EuclideanSpace ℝ (Fin d), ℝ) := fun k ↦
    ⟨⟨fun x ↦ ψ x * f k x, ψ.continuous.mul (f k).continuous⟩, HasCompactSupport.mul_right hψcomp⟩
  refine ⟨g, fun k ↦ (tsupport_mul_subset_left (f := ⇑ψ) (g := ⇑(f k))).trans
    (hψsupp.trans Metric.ball_subset_closedBall), fun φ hφ ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hu (φ.toContinuousMap.restrict K) ε hε
  refine ⟨k, fun x ↦ ?_⟩
  by_cases hx : x ∈ K
  · have hφx : φ x = ψ x * φ x := by
      by_cases hxm : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ)
      · rw [show ψ x = 1 from hψ1 hxm, one_mul]
      · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxm (hφ hm)]
    have hdist : |f k x - φ x| < ε := by
      have h1 := (ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : ↥K)).trans_lt (by rwa [dist_comm])
      rwa [← hf k ⟨x, hx⟩, Real.dist_eq] at h1
    have hsub : φ x - g k x = ψ x * (φ x - f k x) := by
      change φ x - ψ x * f k x = ψ x * (φ x - f k x); rw [mul_sub, ← hφx]
    calc |φ x - g k x| = |ψ x| * |φ x - f k x| := by rw [hsub, abs_mul]
      _ ≤ 1 * ε := by
        rw [abs_of_nonneg (hψIcc x).1, abs_sub_comm]
        exact mul_le_mul (hψIcc x).2 hdist.le (abs_nonneg _) zero_le_one
      _ = ε := one_mul ε
  · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
      hx (Metric.ball_subset_closedBall (hm_sub (hφ hm)))
    have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
      hx (Metric.ball_subset_closedBall (hψsupp hm))
    simp [g, hφ0, hψ0, hε.le]

@[instance_reducible]
private def ballTopology (d m : ℕ) : TopologicalSpace (LocalVectorMeasure d) :=
  TopologicalSpace.induced
    (fun μ (p : EuclideanSpace ℝ (Fin d) ×
      {φ : C_c(EuclideanSpace ℝ (Fin d), ℝ) // tsupport φ ⊆ Metric.closedBall 0 (m : ℝ)}) ↦
      pairTest μ p.1 p.2.1) inferInstance

private lemma isOpen_ballTopology_inter {d m : ℕ}
    {I : Finset (EuclideanSpace ℝ (Fin d) × C_c(EuclideanSpace ℝ (Fin d), ℝ))}
    {u : EuclideanSpace ℝ (Fin d) × C_c(EuclideanSpace ℝ (Fin d), ℝ) → Set ℝ}
    (hu : ∀ p ∈ I, IsOpen (u p))
    (hm : ∀ p ∈ I, tsupport (p.2 : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Metric.closedBall 0 (m : ℝ)) :
    IsOpen[ballTopology d m] (⋂ p ∈ I, (fun ν ↦ pairTest ν p.1 p.2) ⁻¹' u p) := by
  let _ : TopologicalSpace (LocalVectorMeasure d) := ballTopology d m
  refine isOpen_biInter_finset fun p hp ↦ (hu p hp).preimage ?_
  let q : EuclideanSpace ℝ (Fin d) ×
      {φ : C_c(EuclideanSpace ℝ (Fin d), ℝ) // tsupport φ ⊆ Metric.closedBall 0 (m : ℝ)} :=
    (p.1, ⟨p.2, hm p hp⟩)
  change Continuous ((fun f : (EuclideanSpace ℝ (Fin d) ×
      {φ : C_c(EuclideanSpace ℝ (Fin d), ℝ) // tsupport φ ⊆ Metric.closedBall 0 (m : ℝ)}) → ℝ ↦
    f q) ∘ fun μ : LocalVectorMeasure d ↦ fun r ↦ pairTest μ r.1 r.2.1)
  exact (continuous_apply q).comp continuous_induced_dom

private lemma abs_pairTest_single_sub_le {μ : LocalVectorMeasure d} {m : ℕ} {C ε : ℝ}
    (hC0 : 0 ≤ C) (hε : 0 ≤ ε)
    (hC : ∀ (h : EuclideanSpace ℝ (Fin d)) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)),
      tsupport φ ⊆ Metric.closedBall 0 (m : ℝ) →
      |pairTest μ h φ| ≤ C * ‖h‖ * ‖φ.toBoundedContinuousFunction‖)
    (i : Fin d) {φ ψ : C_c(EuclideanSpace ℝ (Fin d), ℝ)}
    (hφ : tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Metric.closedBall 0 (m : ℝ))
    (hψ : tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Metric.closedBall 0 (m : ℝ))
    (happrox : ∀ x, |φ x - ψ x| ≤ ε) :
    |pairTest μ (EuclideanSpace.single i 1) φ - pairTest μ (EuclideanSpace.single i 1) ψ| ≤
      C * ε := by
  rw [← pairTest_sub_right]
  have h1 := hC (EuclideanSpace.single i 1) (φ - ψ)
    ((tsupport_sub (f := ⇑φ) (g := ⇑ψ)).trans (union_subset hφ hψ))
  rw [norm_single_one, mul_one] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    ((BoundedContinuousFunction.norm_le hε).mpr fun x ↦ by
      simpa [Real.norm_eq_abs] using happrox x) hC0)

/-- The vague Borel σ-algebra on `LocalVectorMeasure d` coincides with the cylinder σ-algebra
generated by all linear test pairings `μ ↦ pairTest μ h φ`. -/
theorem borel_localVectorMeasure_eq_iSup_comap (d : ℕ) :
    (instMeasurableSpace (d := d)) =
      ⨆ (h : EuclideanSpace ℝ (Fin d)) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)),
        MeasurableSpace.comap (fun μ : LocalVectorMeasure d ↦ pairTest μ h φ) inferInstance := by
  refine le_antisymm ?_ (iSup₂_le fun h φ ↦ (continuous_pairTest h φ).measurable.comap_le)
  let cyl : MeasurableSpace (LocalVectorMeasure d) :=
    ⨆ (h : EuclideanSpace ℝ (Fin d)) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)),
      MeasurableSpace.comap (fun μ : LocalVectorMeasure d ↦ pairTest μ h φ) inferInstance
  have hpair_cyl : ∀ (h : EuclideanSpace ℝ (Fin d)) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)),
      @Measurable _ _ cyl _ (fun μ : LocalVectorMeasure d ↦ pairTest μ h φ) := fun h φ ↦
    measurable_iff_comap_le.mpr (le_iSup₂_of_le h φ le_rfl)
  obtain ⟨G, hGsupp, hGapprox⟩ := exists_countable_dense_closedBall d
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  let F : ℕ → ℕ → Set (LocalVectorMeasure d) := fun m n ↦
    ⋂ (i : Fin d) (k : ℕ), {μ | |pairTest μ (e i) (G (m + 1) k)| ≤
      (n : ℝ) * ‖(G (m + 1) k).toBoundedContinuousFunction‖}
  have hF_meas : ∀ m n, MeasurableSet[cyl] (F m n) := fun m n ↦
    MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun k ↦
      measurableSet_le (continuous_abs.measurable.comp (hpair_cyl (e i) (G (m + 1) k)))
        measurable_const
  have hF_cov : ∀ m, (⋃ n : ℕ, F m n) = univ := fun m ↦ eq_univ_iff_forall.mpr fun μ ↦ by
    obtain ⟨C, _, hC⟩ := μ.exists_bound_pairTest_closedBall (m + 2)
    obtain ⟨n, hn⟩ := exists_nat_ge C
    refine mem_iUnion.mpr ⟨n, mem_iInter₂.mpr fun i k ↦ ?_⟩
    have h1 := hC (e i) (G (m + 1) k) (hGsupp (m + 1) k)
    rw [norm_single_one, mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hF_bound : ∀ m n (μ : LocalVectorMeasure d), μ ∈ F m n → ∀ (i : Fin d)
      (ψ : C_c(EuclideanSpace ℝ (Fin d), ℝ)),
      tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Metric.closedBall 0 ((m + 1 : ℕ) : ℝ) →
      |pairTest μ (e i) ψ| ≤ (n : ℝ) * ‖ψ.toBoundedContinuousFunction‖ := by
    intro m n μ hμ i ψ hψ
    obtain ⟨C, hC0, hC⟩ := μ.exists_bound_pairTest_closedBall (m + 2)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hden : (0 : ℝ) < (n : ℝ) + C + 1 := by positivity
    let ε := δ / ((n : ℝ) + C + 1)
    have hε : 0 < ε := div_pos hδ hden
    obtain ⟨k, hk⟩ := hGapprox (m + 1) ψ hψ ε hε
    have herr := abs_pairTest_single_sub_le hC0 hε.le hC i
      (hψ.trans (Metric.closedBall_subset_closedBall (by push_cast; linarith)))
      (hGsupp (m + 1) k) hk
    have hG_norm : ‖(G (m + 1) k).toBoundedContinuousFunction‖ ≤
        ‖ψ.toBoundedContinuousFunction‖ + ε :=
      (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ by
        have h1 := abs_cc_le_norm ψ x
        have h2 := abs_sub_le (G (m + 1) k x) (ψ x) 0
        rw [sub_zero, sub_zero, abs_sub_comm] at h2
        rw [Real.norm_eq_abs]; change |G (m + 1) k x| ≤ _; linarith [hk x]
    have htri := abs_sub_le (pairTest μ (e i) ψ) (pairTest μ (e i) (G (m + 1) k)) 0
    simp only [sub_zero] at htri
    have hμk : |pairTest μ (e i) (G (m + 1) k)| ≤
        (n : ℝ) * ‖(G (m + 1) k).toBoundedContinuousFunction‖ := mem_iInter₂.mp hμ i k
    have hmul : ((n : ℝ) + C + 1) * ε = δ := mul_div_cancel₀ δ hden.ne'
    have hnk := mul_le_mul_of_nonneg_left hG_norm (Nat.cast_nonneg n)
    nlinarith
  have hfin_ball : ∀ J : Finset (EuclideanSpace ℝ (Fin d) × C_c(EuclideanSpace ℝ (Fin d), ℝ)),
      ∃ m : ℕ, ∀ p ∈ J, tsupport (p.2 : EuclideanSpace ℝ (Fin d) → ℝ) ⊆
        Metric.closedBall 0 (m : ℝ) := fun J ↦ by
    classical
    induction J using Finset.induction_on with
    | empty => exact ⟨0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | insert a s _ ih =>
      obtain ⟨m₁, hm₁⟩ := ih
      obtain ⟨r, hr⟩ := a.2.hasCompactSupport.isBounded.subset_closedBall 0
      obtain ⟨m₂, hm₂⟩ := exists_nat_ge r
      refine ⟨max m₁ m₂, fun p hp ↦ ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hps
      · exact hr.trans (Metric.closedBall_subset_closedBall
          (hm₂.trans (by exact_mod_cast le_max_right m₁ m₂)))
      · exact (hm₁ p hps).trans (Metric.closedBall_subset_closedBall
          (by exact_mod_cast le_max_left m₁ m₂))
  refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
  let Um : ℕ → Set (LocalVectorMeasure d) := fun m ↦ @interior _ (ballTopology d m) U
  have hU_eq : U = ⋃ m : ℕ, Um m := by
    refine Subset.antisymm (fun μ hμ ↦ mem_iUnion.mpr ?_)
      (iUnion_subset fun m ↦ @interior_subset _ (ballTopology d m) U)
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨I, u, hu, hIuW⟩ := isOpen_pi_iff.mp hWo _ hμ
    obtain ⟨m, hm⟩ := hfin_ball I
    exact ⟨m, (@mem_interior _ (ballTopology d m) _ _).mpr
      ⟨⋂ p ∈ I, (fun ν ↦ pairTest ν p.1 p.2) ⁻¹' u p,
        fun ν hν ↦ hIuW fun p hp ↦ mem_iInter₂.mp hν p hp,
        isOpen_ballTopology_inter (fun p hp ↦ (hu p hp).1) hm,
        mem_iInter₂.mpr fun p hp ↦ (hu p hp).2⟩⟩
  rw [show U = ⋃ m : ℕ, ⋃ n : ℕ, (Um m ∩ F m n) by
    rw [hU_eq]; exact iUnion_congr fun m ↦ by rw [← inter_iUnion, hF_cov m, inter_univ]]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun n ↦ ?_
  let Ψ : ↥(F m n) → (Fin d × ℕ) → ℝ := fun μ p ↦ pairTest μ.1 (e p.1) (G m p.2)
  let σmn : TopologicalSpace ↥(F m n) := TopologicalSpace.induced Ψ inferInstance
  have hcont_eval : ∀ (i : Fin d) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)),
      tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Metric.closedBall 0 (m : ℝ) →
      @Continuous _ _ σmn _ (fun μ : ↥(F m n) ↦ pairTest μ.1 (e i) φ) := by
    intro i φ hφ
    rw [@continuous_iff_continuousAt _ _ σmn _]; intro μ₀
    change Tendsto _ (@nhds _ σmn μ₀) (𝓝 _); rw [Metric.tendsto_nhds]; intro δ hδ
    let ε := δ / (3 * ((n : ℝ) + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨k, hk⟩ := hGapprox m φ hφ ε hε
    have hcont_k : @Continuous _ _ σmn _ (fun μ : ↥(F m n) ↦ pairTest μ.1 (e i) (G m k)) := by
      let _ : TopologicalSpace ↥(F m n) := σmn
      exact (continuous_apply (i, k)).comp (continuous_induced_dom (f := Ψ))
    have hnhds := Metric.tendsto_nhds.mp (@Continuous.continuousAt _ _ σmn _ _ μ₀ hcont_k)
      (δ / 3) (by positivity)
    have hds : tsupport ((φ - G m k : C_c(EuclideanSpace ℝ (Fin d), ℝ)) : _ → ℝ) ⊆
        Metric.closedBall 0 ((m + 1 : ℕ) : ℝ) :=
      (tsupport_sub (f := ⇑φ) (g := ⇑(G m k))).trans (union_subset
        (hφ.trans (Metric.closedBall_subset_closedBall (by push_cast; linarith))) (hGsupp m k))
    have hdn : ‖(φ - G m k).toBoundedContinuousFunction‖ ≤ ε :=
      (BoundedContinuousFunction.norm_le hε.le).mpr fun x ↦ by simpa [Real.norm_eq_abs] using hk x
    have hnε : (n : ℝ) * ε < δ / 3 := by
      have : ((n : ℝ) + 1) * ε = δ / 3 := by dsimp only [ε]; field_simp
      nlinarith
    refine hnhds.mono fun μ hμ ↦ ?_
    have herr : ∀ ν : ↥(F m n), |pairTest ν.1 (e i) φ - pairTest ν.1 (e i) (G m k)| < δ / 3 :=
      fun ν ↦ by
        rw [← pairTest_sub_right]
        exact (hF_bound m n ν.1 ν.2 i (φ - G m k) hds).trans_lt
          ((mul_le_mul_of_nonneg_left hdn (Nat.cast_nonneg n)).trans_lt hnε)
    rw [Real.dist_eq] at hμ ⊢
    have h1 := herr μ; have h2 := herr μ₀
    have htri := abs_sub_le (pairTest μ.1 (e i) φ) (pairTest μ.1 (e i) (G m k))
      (pairTest μ₀.1 (e i) φ)
    have htri2 := abs_sub_le (pairTest μ.1 (e i) (G m k)) (pairTest μ₀.1 (e i) (G m k))
      (pairTest μ₀.1 (e i) φ)
    rw [abs_sub_comm (pairTest μ₀.1 (e i) (G m k))] at htri2; linarith
  have hcont_sub : @Continuous _ _ σmn (ballTopology d m) (Subtype.val : ↥(F m n) → _) := by
    let _ : TopologicalSpace ↥(F m n) := σmn
    let _ : TopologicalSpace (LocalVectorMeasure d) := ballTopology d m
    refine continuous_induced_rng.mpr (continuous_pi fun ⟨h, ⟨φ, hφ⟩⟩ ↦ ?_)
    change @Continuous _ _ σmn _ (fun μ : ↥(F m n) ↦ pairTest μ.1 h φ)
    rw [show (fun μ : ↥(F m n) ↦ pairTest μ.1 h φ) =
        fun μ ↦ ∑ i : Fin d, h.ofLp i * pairTest μ.1 (e i) φ from
      funext fun μ ↦ pairTest_eq_sum_basis μ.1 h φ]
    have hsum_cont : ∀ s : Finset (Fin d),
        @Continuous _ _ σmn _ (fun μ : ↥(F m n) ↦ ∑ i ∈ s, h.ofLp i * pairTest μ.1 (e i) φ) := by
      let _ : TopologicalSpace ↥(F m n) := σmn
      intro s; induction s using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous fun _ : ↥(F m n) ↦ (0 : ℝ))
      | insert i s his ih =>
        simp_rw [Finset.sum_insert his]
        exact (continuous_const.mul (hcont_eval i φ hφ)).add ih
    exact hsum_cont Finset.univ
  have hborel_pre : MeasurableSet[@borel _ σmn] ((Subtype.val : ↥(F m n) → _) ⁻¹' Um m) :=
    MeasurableSpace.measurableSet_generateFrom <| by
      let _ : TopologicalSpace ↥(F m n) := σmn
      let _ : TopologicalSpace (LocalVectorMeasure d) := ballTopology d m
      exact isOpen_interior.preimage hcont_sub
  have hborel_le : @borel _ σmn ≤ MeasurableSpace.comap (Subtype.val : ↥(F m n) → _) cyl := by
    change @borel _ (TopologicalSpace.induced Ψ inferInstance) ≤ _
    rw [borel_comap, ← BorelSpace.measurable_eq (α := (Fin d × ℕ) → ℝ)]
    exact (measurable_pi_iff.mpr fun ⟨i, k⟩ ↦
      (hpair_cyl (e i) (G m k)).comp (comap_measurable (Subtype.val : ↥(F m n) → _))).comap_le
  obtain ⟨W, hWm, hWpre⟩ := hborel_le _ hborel_pre
  have hinter : Um m ∩ F m n = W ∩ F m n := by
    ext μ; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨show (⟨μ, h2⟩ : ↥(F m n)) ∈ Subtype.val ⁻¹' W from
        hWpre.symm ▸ h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨show (⟨μ, h2⟩ : ↥(F m n)) ∈ Subtype.val ⁻¹' Um m from hWpre ▸ h1, h2⟩⟩
  rw [hinter]; exact hWm.inter (hF_meas m n)

/-- `LocalVectorMeasure d` is countably separated in its Borel σ-algebra. -/
instance instCountablySeparated : MeasurableSpace.CountablySeparated (LocalVectorMeasure d) := by
  obtain ⟨G, hGsupp, hGapprox⟩ := exists_countable_dense_closedBall d
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  let fam : Fin d × ℕ × ℕ × ℚ → Set (LocalVectorMeasure d) := fun p ↦
    {μ | pairTest μ (e p.1) (G p.2.1 p.2.2.1) < (p.2.2.2 : ℝ)}
  refine ⟨⟨range fam, countable_range fam, ?_, ?_⟩⟩
  · rintro _ ⟨p, rfl⟩
    exact measurableSet_lt (continuous_pairTest (e p.1) (G p.2.1 p.2.2.1)).measurable
      measurable_const
  · intro μ _ ν _ hsep
    have hGeq : ∀ (i : Fin d) (m k : ℕ), pairTest μ (e i) (G m k) = pairTest ν (e i) (G m k) := by
      intro i m k; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        exact not_lt.mpr hq2.le ((hsep _ ⟨(i, m, k, q), rfl⟩).mp hq1)
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
        exact not_lt.mpr hq2.le ((hsep _ ⟨(i, m, k, q), rfl⟩).mpr hq1)
    refine ext_of_pairTest_eq fun h φ ↦ ?_
    rw [pairTest_eq_sum_basis μ h φ, pairTest_eq_sum_basis ν h φ]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (h.ofLp i * ·) ?_
    obtain ⟨r, hr⟩ := φ.hasCompactSupport.isBounded.subset_closedBall 0
    obtain ⟨m, hm⟩ := exists_nat_ge r
    have hφm : tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Metric.closedBall 0 (m : ℝ) :=
      hr.trans (Metric.closedBall_subset_closedBall hm)
    obtain ⟨C₁, hC₁0, hC₁⟩ := μ.exists_bound_pairTest_closedBall (m + 1)
    obtain ⟨C₂, hC₂0, hC₂⟩ := ν.exists_bound_pairTest_closedBall (m + 1)
    refine eq_of_abs_sub_le_all fun δ hδ ↦ ?_
    let ε := δ / (C₁ + C₂ + 1)
    have hε : 0 < ε := div_pos hδ (by positivity)
    obtain ⟨k, hk⟩ := hGapprox m φ hφm ε hε
    have hφm1 : tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆
        Metric.closedBall 0 ((m + 1 : ℕ) : ℝ) :=
      hφm.trans (Metric.closedBall_subset_closedBall (by push_cast; linarith))
    have h1 := abs_pairTest_single_sub_le hC₁0 hε.le hC₁ i hφm1 (hGsupp m k) hk
    have h2 := abs_pairTest_single_sub_le hC₂0 hε.le hC₂ i hφm1 (hGsupp m k) hk
    rw [← hGeq i m k] at h2
    have htri := abs_sub_le (pairTest μ (e i) φ) (pairTest μ (e i) (G m k)) (pairTest ν (e i) φ)
    rw [abs_sub_comm (pairTest μ (e i) (G m k)) (pairTest ν (e i) φ)] at htri
    have hmul : (C₁ + C₂ + 1) * ε = δ := mul_div_cancel₀ δ (by positivity)
    change |pairTest μ (e i) φ - pairTest ν (e i) φ| ≤ δ; nlinarith

end LocalVectorMeasure

end LocalVectorMeasure

end Papers.arxiv_2212_11902
