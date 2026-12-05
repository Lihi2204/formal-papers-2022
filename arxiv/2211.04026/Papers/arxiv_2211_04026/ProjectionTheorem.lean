module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihang Xu, Qifeng Liao, Jinglai Li,
   "Domain-decomposed Bayesian inversion based on local Karhunen-Lo\`{e}ve expansions",
   arXiv:2211.04026v1, https://arxiv.org/abs/2211.04026. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04026.KarhunenLoeve
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stitched and Assembled Fields, Orthogonal Projection Theorem, and Sample-Mean Optimality

This module formalizes the stitched and assembled field constructions, the orthogonal projection
theorem, the Pythagorean approximation-error decomposition, posterior sample-mean/variance and
relative-error comparison, and a concrete two-dimensional three-subdomain strict-improvement
witness from Xu, Liao, and Li (`arXiv:2211.04026v1`, Sections 3.2, 4.2, 5.1, and 5.3), proved
under standard Lean axioms.

## Main definitions and results

* `localExtendedField`, `stitchedField`, `stitchedFieldLp`, `centralizedStitchedFieldLp`,
  `localKLSpan`, `centralizedStitchedFieldLp_eq_sum`,
  `centralizedStitchedFieldLp_mem_localKLSpan`:
  Pointwise and `L²(D)` stitched fields and membership in the local KL span.
* `assembledCoord`, `assembledField`, `assembledFieldLp`, `centralizedAssembledFieldLp`,
  `centralizedAssembledFieldLp_mem_globalKLSpan`:
  Assembled global KL coordinates, pointwise and `L²(D)` assembled fields, and membership in the
  global KL span.
* `hasOrthogonalProjection_globalKLSpan`, `orthogonalProjection_globalKLSpan_eq_sum`,
  `centralizedAssembledFieldLp_eq_sum_inner`,
  `centralizedAssembledFieldLp_eq_orthogonalProjection`:
  Orthogonal projection onto the global KL span and the main projection theorem showing that the
  centralized assembled field is the `L²(D)` orthogonal projection of the centralized stitched
  field onto the global KL span.
* `inner_assembled_sub_stitched_basis_eq_zero`,
  `inner_assembled_sub_stitched_truth_sub_assembled_eq_zero`,
  `norm_sq_truth_sub_stitched_eq_add`, `norm_truth_sub_assembled_le`,
  `norm_truncatedKLLp_sub_assembled_le`, `norm_truth_sub_assembled_lt_of_not_mem`:
  Orthogonality of the projection residual, Pythagorean error identity, and non-strict/strict
  `L²(D)` approximation optimality.
* `sampleMean`, `sampleVar`, `relativeError`, `sampleMean_assembledCoord_eq`,
  `sampleMean_centralizedAssembled_eq_orthogonalProjection`,
  `relativeError_sampleMean_assembled_le_stitched`:
  Posterior sample mean, sample variance, relative error, and relative-error dominance of the
  assembled posterior mean over the stitched posterior mean.
* `testDomain`, `testSubdomain`, `isDomainDecomp_testSubdomain`,
  `exists_threeSubdomain_strict_improvement_witness`:
  Concrete two-dimensional three-subdomain decomposition of `(0, 3) × (0, 1)` jointly satisfying
  all hypotheses of the projection theorem with strict `L²` error improvement.
-/

public section

namespace Papers.arxiv_2211_04026

open MeasureTheory
open scoped InnerProductSpace

section PrivateHelpers

private theorem memLp_finset_sum_fun {X ι : Type*} [MeasurableSpace X] {ν : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 ν) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 ν := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hzero : (fun x ↦ ∑ i ∈ (∅ : Finset ι), f i x) = (0 : X → ℝ) := by
      ext x; simp
    rw [hzero]; exact MemLp.zero
  | @insert a s ha ih =>
    have h1 : MemLp (f a) 2 ν := hf a (Finset.mem_insert_self a s)
    have h2 : MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 ν :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]; exact h1.add h2

private theorem coeFn_finset_sum_lp {X ι : Type*} [MeasurableSpace X] {ν : Measure X}
    (s : Finset ι) (f : ι → Lp ℝ 2 ν) :
    (⇑(∑ i ∈ s, f i) : X → ℝ) =ᵐ[ν] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 ν] with x hx
    simpa using hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

end PrivateHelpers

section StitchedField

variable {X : Type*}

/-- Zero-extended local Karhunen–Loève field on a subdomain `sub_i`. -/
noncomputable def localExtendedField (sub_i : Set X) (a₀ : X → ℝ) {k : ℕ}
    (lam : Fin k → ℝ) (ψ : Fin k → X → ℝ) (ξ : Fin k → ℝ) (x : X) : ℝ :=
  zeroExtend sub_i a₀ x + ∑ r : Fin k, Real.sqrt (lam r) * zeroExtend sub_i (ψ r) x * ξ r

theorem localExtendedField_def (sub_i : Set X) (a₀ : X → ℝ) {k : ℕ}
    (lam : Fin k → ℝ) (ψ : Fin k → X → ℝ) (ξ : Fin k → ℝ) :
    localExtendedField sub_i a₀ lam ψ ξ =
      fun x ↦ zeroExtend sub_i a₀ x +
        ∑ r : Fin k, Real.sqrt (lam r) * zeroExtend sub_i (ψ r) x * ξ r := by
  rfl

@[simp]
theorem localExtendedField_apply (sub_i : Set X) (a₀ : X → ℝ) {k : ℕ}
    (lam : Fin k → ℝ) (ψ : Fin k → X → ℝ) (ξ : Fin k → ℝ) (x : X) :
    localExtendedField sub_i a₀ lam ψ ξ x =
      zeroExtend sub_i a₀ x +
        ∑ r : Fin k, Real.sqrt (lam r) * zeroExtend sub_i (ψ r) x * ξ r := by
  rfl

/-- Pointwise stitched field formed by summing the zero-extended local KL fields across all
subdomains. -/
noncomputable def stitchedField {M : ℕ} {dLoc : Fin M → ℕ} (sub : Fin M → Set X)
    (a₀ : X → ℝ) (lamLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)
    (ψLoc : ∀ i : Fin M, Fin (dLoc i) → X → ℝ)
    (ξLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ) (x : X) : ℝ :=
  ∑ i : Fin M, localExtendedField (sub i) a₀ (lamLoc i) (ψLoc i) (ξLoc i) x

theorem stitchedField_def {M : ℕ} {dLoc : Fin M → ℕ} (sub : Fin M → Set X)
    (a₀ : X → ℝ) (lamLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)
    (ψLoc : ∀ i : Fin M, Fin (dLoc i) → X → ℝ)
    (ξLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ) :
    stitchedField sub a₀ lamLoc ψLoc ξLoc =
      fun x ↦ ∑ i : Fin M, localExtendedField (sub i) a₀ (lamLoc i) (ψLoc i) (ξLoc i) x := by
  rfl

@[simp]
theorem stitchedField_apply {M : ℕ} {dLoc : Fin M → ℕ} (sub : Fin M → Set X)
    (a₀ : X → ℝ) (lamLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)
    (ψLoc : ∀ i : Fin M, Fin (dLoc i) → X → ℝ)
    (ξLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ) (x : X) :
    stitchedField sub a₀ lamLoc ψLoc ξLoc x =
      ∑ i : Fin M, localExtendedField (sub i) a₀ (lamLoc i) (ψLoc i) (ξLoc i) x := by
  rfl

/-- A zero-extended local KL field belongs to `L²(D)` whenever `a₀ ∈ L²(D)` and every local
eigenfunction belongs to `L²(S)`. -/
theorem memLp_localExtendedField [MeasurableSpace X] {k : ℕ} {μ : Measure X} {D S : Set X}
    (hS : MeasurableSet S) (hSD : S ⊆ D) {a₀ : X → ℝ} (ha₀ : MemLp a₀ 2 (μ.restrict D))
    (lam : Fin k → ℝ) {ψ : Fin k → X → ℝ} (hψ : ∀ r, MemLp (ψ r) 2 (μ.restrict S))
    (ξ : Fin k → ℝ) :
    MemLp (localExtendedField S a₀ lam ψ ξ) 2 (μ.restrict D) := by
  have ha₀S : MemLp (zeroExtend S a₀) 2 (μ.restrict D) :=
    memLp_zeroExtend hS hSD (ha₀.mono_measure (Measure.restrict_mono hSD le_rfl))
  have hsum : MemLp (fun x ↦ ∑ r : Fin k, Real.sqrt (lam r) * zeroExtend S (ψ r) x * ξ r) 2
      (μ.restrict D) := by
    refine memLp_finset_sum_fun Finset.univ fun r _ ↦ ?_
    have hrew : (fun x ↦ Real.sqrt (lam r) * zeroExtend S (ψ r) x * ξ r) =
        (Real.sqrt (lam r) * ξ r) • zeroExtend S (ψ r) := by
      ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hrew]
    exact (memLp_zeroExtend hS hSD (hψ r)).const_smul (Real.sqrt (lam r) * ξ r)
  rw [localExtendedField_def]
  exact ha₀S.add hsum

/-- The stitched field belongs to `L²(D)` under a non-overlapping domain decomposition when
`a₀ ∈ L²(D)` and all local eigenfunctions belong to their respective `L²(D^{(i)})`. -/
theorem memLp_stitchedField [MeasurableSpace X] {M : ℕ} {dLoc : Fin M → ℕ}
    {μ : Measure X} {D : Set X} {sub : Fin M → Set X} (hdec : IsDomainDecomp μ D sub)
    {a₀ : X → ℝ} (ha₀ : MemLp a₀ 2 (μ.restrict D))
    (lamLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)
    {ψLoc : ∀ i : Fin M, Fin (dLoc i) → X → ℝ}
    (hψLoc : ∀ i r, MemLp (ψLoc i r) 2 (μ.restrict (sub i)))
    (ξLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ) :
    MemLp (stitchedField sub a₀ lamLoc ψLoc ξLoc) 2 (μ.restrict D) := by
  rw [stitchedField_def]
  exact memLp_finset_sum_fun Finset.univ fun i _ ↦
    memLp_localExtendedField (hdec.measurableSet i) (hdec.subset i) ha₀ (lamLoc i)
      (hψLoc i) (ξLoc i)

/-- The stitched field as an element of `L²(D)`. -/
noncomputable def stitchedFieldLp [MeasurableSpace X] {M : ℕ} {dLoc : Fin M → ℕ}
    {μ : Measure X} {D : Set X} {sub : Fin M → Set X} (hdec : IsDomainDecomp μ D sub)
    {a₀ : X → ℝ} (ha₀ : MemLp a₀ 2 (μ.restrict D))
    (lamLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)
    {ψLoc : ∀ i : Fin M, Fin (dLoc i) → X → ℝ}
    (hψLoc : ∀ i r, MemLp (ψLoc i r) 2 (μ.restrict (sub i)))
    (ξLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ) : Lp ℝ 2 (μ.restrict D) :=
  (memLp_stitchedField hdec ha₀ lamLoc hψLoc ξLoc).toLp
    (stitchedField sub a₀ lamLoc ψLoc ξLoc)

/-- The centralized stitched field `ă - a₀` as an element of `L²(D)`. -/
noncomputable def centralizedStitchedFieldLp [MeasurableSpace X] {M : ℕ} {dLoc : Fin M → ℕ}
    {μ : Measure X} {D : Set X} {sub : Fin M → Set X} (hdec : IsDomainDecomp μ D sub)
    {a₀ : X → ℝ} (ha₀ : MemLp a₀ 2 (μ.restrict D))
    (lamLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)
    {ψLoc : ∀ i : Fin M, Fin (dLoc i) → X → ℝ}
    (hψLoc : ∀ i r, MemLp (ψLoc i r) 2 (μ.restrict (sub i)))
    (ξLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ) : Lp ℝ 2 (μ.restrict D) :=
  stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc - ha₀.toLp a₀

/-- Linear span in `L²(D)` generated by all zero-extended local KL eigenfunctions (`V₂`). -/
noncomputable def localKLSpan [MeasurableSpace X] {M : ℕ} {dLoc : Fin M → ℕ}
    {μ : Measure X} {D : Set X} {sub : Fin M → Set X} (hdec : IsDomainDecomp μ D sub)
    {ψLoc : ∀ i : Fin M, Fin (dLoc i) → X → ℝ}
    (hψLoc : ∀ i r, MemLp (ψLoc i r) 2 (μ.restrict (sub i))) :
    Submodule ℝ (Lp ℝ 2 (μ.restrict D)) :=
  Submodule.span ℝ
    {f : Lp ℝ 2 (μ.restrict D) |
      ∃ (i : Fin M) (r : Fin (dLoc i)),
        f = zeroExtendLp (hdec.measurableSet i) (hdec.subset i) (ψLoc i r) (hψLoc i r)}

section StitchedLp

variable [MeasurableSpace X] {M : ℕ} {dLoc : Fin M → ℕ} {μ : Measure X} {D : Set X}
  {sub : Fin M → Set X} (hdec : IsDomainDecomp μ D sub)
  {a₀ : X → ℝ} (ha₀ : MemLp a₀ 2 (μ.restrict D))
  (lamLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)
  {ψLoc : ∀ i : Fin M, Fin (dLoc i) → X → ℝ}
  (hψLoc : ∀ i r, MemLp (ψLoc i r) 2 (μ.restrict (sub i)))
  (ξLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)

theorem stitchedFieldLp_def :
    stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc =
      (memLp_stitchedField hdec ha₀ lamLoc hψLoc ξLoc).toLp
        (stitchedField sub a₀ lamLoc ψLoc ξLoc) := by
  rfl

theorem centralizedStitchedFieldLp_def :
    centralizedStitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc =
      stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc - ha₀.toLp a₀ := by
  rfl

/-- In `L²(D)`, subtracting the global mean from the stitched field cancels the zero-extended
local means and leaves the double sum of scaled zero-extended local eigenfunctions. -/
theorem centralizedStitchedFieldLp_eq_sum :
    centralizedStitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc =
      ∑ i : Fin M, ∑ r : Fin (dLoc i),
        (Real.sqrt (lamLoc i r) * ξLoc i r) •
          zeroExtendLp (hdec.measurableSet i) (hdec.subset i) (ψLoc i r) (hψLoc i r) := by
  rw [centralizedStitchedFieldLp_def, stitchedFieldLp_def]
  apply Lp.ext
  have hinner : ∀ᵐ x ∂(μ.restrict D), ∀ i : Fin M,
      (∑ r : Fin (dLoc i),
        (Real.sqrt (lamLoc i r) * ξLoc i r) •
          zeroExtendLp (hdec.measurableSet i) (hdec.subset i) (ψLoc i r) (hψLoc i r)) x =
        ∑ r : Fin (dLoc i),
          Real.sqrt (lamLoc i r) * zeroExtend (sub i) (ψLoc i r) x * ξLoc i r := by
    rw [ae_all_iff]
    intro i
    have hterms : ∀ᵐ x ∂(μ.restrict D), ∀ r : Fin (dLoc i),
        ((Real.sqrt (lamLoc i r) * ξLoc i r) •
          zeroExtendLp (hdec.measurableSet i) (hdec.subset i) (ψLoc i r) (hψLoc i r)) x =
          Real.sqrt (lamLoc i r) * zeroExtend (sub i) (ψLoc i r) x * ξLoc i r := by
      rw [ae_all_iff]
      intro r
      rw [zeroExtendLp_def]
      filter_upwards [Lp.coeFn_smul (Real.sqrt (lamLoc i r) * ξLoc i r)
          ((memLp_zeroExtend (hdec.measurableSet i) (hdec.subset i) (hψLoc i r)).toLp
            (zeroExtend (sub i) (ψLoc i r))),
        (memLp_zeroExtend (hdec.measurableSet i) (hdec.subset i) (hψLoc i r)).coeFn_toLp] with
        x hsmul hze
      simp only [Pi.smul_apply, smul_eq_mul] at hsmul
      rw [hsmul, hze]; ring
    filter_upwards [coeFn_finset_sum_lp Finset.univ (fun r : Fin (dLoc i) ↦
        (Real.sqrt (lamLoc i r) * ξLoc i r) •
          zeroExtendLp (hdec.measurableSet i) (hdec.subset i) (ψLoc i r) (hψLoc i r)),
      hterms] with x hsum ht
    rw [hsum]
    exact Finset.sum_congr rfl fun r _ ↦ ht r
  filter_upwards [Lp.coeFn_sub
      ((memLp_stitchedField hdec ha₀ lamLoc hψLoc ξLoc).toLp
        (stitchedField sub a₀ lamLoc ψLoc ξLoc))
      (ha₀.toLp a₀),
    (memLp_stitchedField hdec ha₀ lamLoc hψLoc ξLoc).coeFn_toLp,
    ha₀.coeFn_toLp,
    sum_zeroExtend_ae_eq hdec a₀,
    coeFn_finset_sum_lp Finset.univ (fun i : Fin M ↦ ∑ r : Fin (dLoc i),
      (Real.sqrt (lamLoc i r) * ξLoc i r) •
        zeroExtendLp (hdec.measurableSet i) (hdec.subset i) (ψLoc i r) (hψLoc i r)),
    hinner] with x hsub hst ha₀x hmean hR hin
  rw [hsub, Pi.sub_apply, hst, ha₀x, hR]
  simp only [stitchedField_apply, localExtendedField_apply, Finset.sum_add_distrib]
  rw [hmean, add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ ↦ (hin i).symm

theorem localKLSpan_def :
    localKLSpan hdec hψLoc =
      Submodule.span ℝ
        {f : Lp ℝ 2 (μ.restrict D) |
          ∃ (i : Fin M) (r : Fin (dLoc i)),
            f = zeroExtendLp (hdec.measurableSet i) (hdec.subset i) (ψLoc i r) (hψLoc i r)} := by
  rfl

/-- The centralized stitched field belongs to `localKLSpan` (`V₂`). -/
theorem centralizedStitchedFieldLp_mem_localKLSpan :
    centralizedStitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc ∈ localKLSpan hdec hψLoc := by
  rw [centralizedStitchedFieldLp_eq_sum, localKLSpan_def]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun r _ ↦ ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, r, rfl⟩)

end StitchedLp

end StitchedField

section AssembledField

variable {X : Type*} [MeasurableSpace X] {M d : ℕ} {dLoc : Fin M → ℕ}

/-- Assembled global KL coordinate `ξ̂_t` obtained by integrating local KL modes against the
`t`-th global eigenfunction over each subdomain. -/
noncomputable def assembledCoord (μ : Measure X) (sub : Fin M → Set X)
    (lamGlob : Fin d → ℝ) (ψGlob : Fin d → X → ℝ)
    (lamLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)
    (ψLoc : ∀ i : Fin M, Fin (dLoc i) → X → ℝ)
    (ξLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ) (t : Fin d) : ℝ :=
  (Real.sqrt (lamGlob t))⁻¹ *
    ∑ i : Fin M, ∑ r : Fin (dLoc i),
      Real.sqrt (lamLoc i r) * ξLoc i r *
        ∫ x in sub i, zeroExtend (sub i) (ψLoc i r) x * ψGlob t x ∂μ

/-- Pointwise assembled field obtained by evaluating the truncated global KL expansion at the
assembled coordinates `assembledCoord`. -/
noncomputable def assembledField (μ : Measure X) (sub : Fin M → Set X) (a₀ : X → ℝ)
    (lamGlob : Fin d → ℝ) (ψGlob : Fin d → X → ℝ)
    (lamLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)
    (ψLoc : ∀ i : Fin M, Fin (dLoc i) → X → ℝ)
    (ξLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ) (x : X) : ℝ :=
  truncatedKL a₀ lamGlob ψGlob
    (assembledCoord μ sub lamGlob ψGlob lamLoc ψLoc ξLoc) x

section PointwiseAssembled

variable (μ : Measure X) (sub : Fin M → Set X) (a₀ : X → ℝ)
  (lamGlob : Fin d → ℝ) (ψGlob : Fin d → X → ℝ)
  (lamLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)
  (ψLoc : ∀ i : Fin M, Fin (dLoc i) → X → ℝ)
  (ξLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)

theorem assembledCoord_def :
    assembledCoord μ sub lamGlob ψGlob lamLoc ψLoc ξLoc =
      fun t ↦ (Real.sqrt (lamGlob t))⁻¹ *
        ∑ i : Fin M, ∑ r : Fin (dLoc i),
          Real.sqrt (lamLoc i r) * ξLoc i r *
            ∫ x in sub i, zeroExtend (sub i) (ψLoc i r) x * ψGlob t x ∂μ := by
  rfl

@[simp]
theorem assembledCoord_apply (t : Fin d) :
    assembledCoord μ sub lamGlob ψGlob lamLoc ψLoc ξLoc t =
      (Real.sqrt (lamGlob t))⁻¹ *
        ∑ i : Fin M, ∑ r : Fin (dLoc i),
          Real.sqrt (lamLoc i r) * ξLoc i r *
            ∫ x in sub i, zeroExtend (sub i) (ψLoc i r) x * ψGlob t x ∂μ := by
  rfl

theorem assembledField_def :
    assembledField μ sub a₀ lamGlob ψGlob lamLoc ψLoc ξLoc =
      truncatedKL a₀ lamGlob ψGlob
        (assembledCoord μ sub lamGlob ψGlob lamLoc ψLoc ξLoc) := by
  rfl

@[simp]
theorem assembledField_apply (x : X) :
    assembledField μ sub a₀ lamGlob ψGlob lamLoc ψLoc ξLoc x =
      truncatedKL a₀ lamGlob ψGlob
        (assembledCoord μ sub lamGlob ψGlob lamLoc ψLoc ξLoc) x := by
  rfl

end PointwiseAssembled

/-- The assembled field belongs to `L²(D)` when `a₀` and all global eigenfunctions belong to
`L²(D)`. -/
theorem memLp_assembledField {μ : Measure X} {D : Set X} (sub : Fin M → Set X)
    {a₀ : X → ℝ} (ha₀ : MemLp a₀ 2 (μ.restrict D))
    (lamGlob : Fin d → ℝ) {ψGlob : Fin d → X → ℝ}
    (hψGlob : ∀ t, MemLp (ψGlob t) 2 (μ.restrict D))
    (lamLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)
    (ψLoc : ∀ i : Fin M, Fin (dLoc i) → X → ℝ)
    (ξLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ) :
    MemLp (assembledField μ sub a₀ lamGlob ψGlob lamLoc ψLoc ξLoc) 2 (μ.restrict D) := by
  rw [assembledField_def]
  exact memLp_truncatedKL ha₀ lamGlob hψGlob _

/-- The assembled field as an element of `L²(D)`. -/
noncomputable def assembledFieldLp {μ : Measure X} {D : Set X} (sub : Fin M → Set X)
    {a₀ : X → ℝ} (ha₀ : MemLp a₀ 2 (μ.restrict D))
    (lamGlob : Fin d → ℝ) {ψGlob : Fin d → X → ℝ}
    (hψGlob : ∀ t, MemLp (ψGlob t) 2 (μ.restrict D))
    (lamLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)
    (ψLoc : ∀ i : Fin M, Fin (dLoc i) → X → ℝ)
    (ξLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ) : Lp ℝ 2 (μ.restrict D) :=
  (memLp_assembledField sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc).toLp
    (assembledField μ sub a₀ lamGlob ψGlob lamLoc ψLoc ξLoc)

/-- The centralized assembled field `â - a₀` as an element of `L²(D)`. -/
noncomputable def centralizedAssembledFieldLp {μ : Measure X} {D : Set X} (sub : Fin M → Set X)
    {a₀ : X → ℝ} (ha₀ : MemLp a₀ 2 (μ.restrict D))
    (lamGlob : Fin d → ℝ) {ψGlob : Fin d → X → ℝ}
    (hψGlob : ∀ t, MemLp (ψGlob t) 2 (μ.restrict D))
    (lamLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)
    (ψLoc : ∀ i : Fin M, Fin (dLoc i) → X → ℝ)
    (ξLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ) : Lp ℝ 2 (μ.restrict D) :=
  assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc - ha₀.toLp a₀

section AssembledLp

variable {μ : Measure X} {D : Set X} (sub : Fin M → Set X)
  {a₀ : X → ℝ} (ha₀ : MemLp a₀ 2 (μ.restrict D))
  (lamGlob : Fin d → ℝ) {ψGlob : Fin d → X → ℝ}
  (hψGlob : ∀ t, MemLp (ψGlob t) 2 (μ.restrict D))
  (lamLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)
  (ψLoc : ∀ i : Fin M, Fin (dLoc i) → X → ℝ)
  (ξLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)

theorem assembledFieldLp_def :
    assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc =
      (memLp_assembledField sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc).toLp
        (assembledField μ sub a₀ lamGlob ψGlob lamLoc ψLoc ξLoc) := by
  rfl

/-- `assembledFieldLp` equals `truncatedKLLp` evaluated at `assembledCoord`. -/
theorem assembledFieldLp_eq_truncatedKLLp :
    assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc =
      truncatedKLLp (ha₀.toLp a₀) lamGlob (fun t ↦ (hψGlob t).toLp (ψGlob t))
        (assembledCoord μ sub lamGlob ψGlob lamLoc ψLoc ξLoc) := by
  rw [assembledFieldLp_def]
  have h1 : (memLp_assembledField sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc).toLp
      (assembledField μ sub a₀ lamGlob ψGlob lamLoc ψLoc ξLoc) =
      (memLp_truncatedKL ha₀ lamGlob hψGlob
        (assembledCoord μ sub lamGlob ψGlob lamLoc ψLoc ξLoc)).toLp
        (truncatedKL a₀ lamGlob ψGlob
          (assembledCoord μ sub lamGlob ψGlob lamLoc ψLoc ξLoc)) := by
    apply Lp.ext
    filter_upwards [(memLp_assembledField sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc).coeFn_toLp,
      (memLp_truncatedKL ha₀ lamGlob hψGlob
        (assembledCoord μ sub lamGlob ψGlob lamLoc ψLoc ξLoc)).coeFn_toLp] with x hL hR
    rw [hL, hR, assembledField_apply]
  rw [h1]
  exact toLp_truncatedKL_eq ha₀ lamGlob hψGlob _

theorem centralizedAssembledFieldLp_def :
    centralizedAssembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc =
      assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc - ha₀.toLp a₀ := by
  rfl

/-- `centralizedAssembledFieldLp` equals `centralizedKLLp` evaluated at `assembledCoord`. -/
theorem centralizedAssembledFieldLp_eq_centralizedKLLp :
    centralizedAssembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc =
      centralizedKLLp lamGlob (fun t ↦ (hψGlob t).toLp (ψGlob t))
        (assembledCoord μ sub lamGlob ψGlob lamLoc ψLoc ξLoc) := by
  rw [centralizedAssembledFieldLp_def, assembledFieldLp_eq_truncatedKLLp,
    truncatedKLLp_sub_mean_eq]

/-- The centralized assembled field belongs to `globalKLSpan` (`V₁`). -/
theorem centralizedAssembledFieldLp_mem_globalKLSpan :
    centralizedAssembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc ∈
      globalKLSpan (fun t ↦ (hψGlob t).toLp (ψGlob t)) := by
  rw [centralizedAssembledFieldLp_eq_centralizedKLLp]
  exact centralizedKLLp_mem_globalKLSpan lamGlob _ _

end AssembledLp

end AssembledField

section OrthogonalProjectionTheorem

variable {X : Type*} [MeasurableSpace X]

/-- The finite-dimensional subspace `globalKLSpan ψLp` is complete and therefore admits an
orthogonal projection in `L²(D)`. -/
instance hasOrthogonalProjection_globalKLSpan {d : ℕ} {μ : Measure X} {D : Set X}
    (ψLp : Fin d → Lp ℝ 2 (μ.restrict D)) :
    (globalKLSpan ψLp).HasOrthogonalProjection := by
  have _hfin : FiniteDimensional ℝ (globalKLSpan ψLp) := by
    rw [globalKLSpan_def]
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_range ψLp)
  have _hcomp : CompleteSpace (globalKLSpan ψLp) :=
    completeSpace_coe_iff_isComplete.mpr (Submodule.isComplete_of_finiteDimensional _)
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace (K := globalKLSpan ψLp)

/-- For an orthonormal family `ψLp` in `L²(D)`, the orthogonal projection of any `f ∈ L²(D)` onto
`globalKLSpan ψLp` equals `∑ t, ⟪f, ψLp t⟫_ℝ • ψLp t`. -/
theorem orthogonalProjection_globalKLSpan_eq_sum {d : ℕ} {μ : Measure X} {D : Set X}
    {ψLp : Fin d → Lp ℝ 2 (μ.restrict D)} (hψ_orth : Orthonormal ℝ ψLp)
    (f : Lp ℝ 2 (μ.restrict D)) :
    ((globalKLSpan ψLp).orthogonalProjectionOnto f : Lp ℝ 2 (μ.restrict D)) =
      ∑ t : Fin d, ⟪f, ψLp t⟫_ℝ • ψLp t := by
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [globalKLSpan_def]
    exact Submodule.sum_mem _ fun t _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self t))
  · intro w hw
    rw [globalKLSpan_def] at hw
    induction hw using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨r, rfl⟩
      rw [inner_sub_left, sum_inner]
      have hterm : ∀ t : Fin d,
          ⟪⟪f, ψLp t⟫_ℝ • ψLp t, ψLp r⟫_ℝ = if t = r then ⟪f, ψLp r⟫_ℝ else 0 := by
        intro t
        rw [real_inner_smul_left, orthonormal_iff_ite.mp hψ_orth t r]
        split_ifs with htr
        · subst htr; ring
        · ring
      simp [hterm]
    | zero => simp
    | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
    | smul c u _ hu => rw [real_inner_smul_right, hu, mul_zero]

section ProjectionMain

variable {M d : ℕ} {dLoc : Fin M → ℕ} {μ : Measure X} {D : Set X} {sub : Fin M → Set X}
  (hdec : IsDomainDecomp μ D sub) {a₀ : X → ℝ} (ha₀ : MemLp a₀ 2 (μ.restrict D))
  {lamGlob : Fin d → ℝ} (hlamGlob : ∀ t, 0 < lamGlob t)
  {ψGlob : Fin d → X → ℝ} (hψGlob : ∀ t, MemLp (ψGlob t) 2 (μ.restrict D))
  (lamLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)
  {ψLoc : ∀ i : Fin M, Fin (dLoc i) → X → ℝ}
  (hψLoc : ∀ i r, MemLp (ψLoc i r) 2 (μ.restrict (sub i)))
  (ξLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)

include hlamGlob

/-- Expansion of the centralized assembled field as a sum of `L²(D)` inner products of the
centralized stitched field with the global eigenfunctions. -/
theorem centralizedAssembledFieldLp_eq_sum_inner :
    centralizedAssembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc =
      ∑ t : Fin d,
        ⟪centralizedStitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc,
          (hψGlob t).toLp (ψGlob t)⟫_ℝ • (hψGlob t).toLp (ψGlob t) := by
  rw [centralizedAssembledFieldLp_eq_centralizedKLLp, centralizedKLLp_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  rw [assembledCoord_apply, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (hlamGlob t)).ne']
  rw [centralizedStitchedFieldLp_eq_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [real_inner_smul_left,
    inner_zeroExtendLp_eq_integral (hdec.measurableSet i) (hdec.subset i) (hψLoc i r) (hψGlob t)]

/-- Orthogonal projection theorem: for `L²(D)`-orthonormal global eigenfunctions with positive
eigenvalues, the centralized assembled field equals the orthogonal projection of the centralized
stitched field onto `globalKLSpan`. -/
theorem centralizedAssembledFieldLp_eq_orthogonalProjection
    (hψ_orth : Orthonormal ℝ (fun t ↦ (hψGlob t).toLp (ψGlob t))) :
    centralizedAssembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc =
      ↑((globalKLSpan (fun t ↦ (hψGlob t).toLp (ψGlob t))).orthogonalProjectionOnto
        (centralizedStitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc)) := by
  rw [centralizedAssembledFieldLp_eq_sum_inner hdec ha₀ hlamGlob hψGlob lamLoc hψLoc ξLoc,
    orthogonalProjection_globalKLSpan_eq_sum hψ_orth]

/-- The difference between the assembled and stitched fields is orthogonal to every global KL
eigenfunction `ψGlob r`. -/
theorem inner_assembled_sub_stitched_basis_eq_zero
    (hψ_orth : Orthonormal ℝ (fun t ↦ (hψGlob t).toLp (ψGlob t))) (r : Fin d) :
    ⟪assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc -
      stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc,
      (hψGlob r).toLp (ψGlob r)⟫_ℝ = 0 := by
  have hsub : assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc -
      stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc =
      centralizedAssembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc -
        centralizedStitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc := by
    rw [centralizedAssembledFieldLp_def, centralizedStitchedFieldLp_def]; abel
  rw [hsub,
    centralizedAssembledFieldLp_eq_sum_inner hdec ha₀ hlamGlob hψGlob lamLoc hψLoc ξLoc,
    inner_sub_left, sum_inner]
  have hterm : ∀ t : Fin d,
      ⟪⟪centralizedStitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc,
        (hψGlob t).toLp (ψGlob t)⟫_ℝ • (hψGlob t).toLp (ψGlob t),
        (hψGlob r).toLp (ψGlob r)⟫_ℝ =
        if t = r then
          ⟪centralizedStitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc,
            (hψGlob r).toLp (ψGlob r)⟫_ℝ
        else 0 := by
    intro t
    rw [real_inner_smul_left, orthonormal_iff_ite.mp hψ_orth t r]
    split_ifs with htr
    · subst htr; ring
    · ring
  simp [hterm]

/-- For any truth field whose centralized part lies in `globalKLSpan`, the residual
`assembledFieldLp - stitchedFieldLp` is orthogonal to `truthLp - assembledFieldLp`. -/
theorem inner_assembled_sub_stitched_truth_sub_assembled_eq_zero
    (hψ_orth : Orthonormal ℝ (fun t ↦ (hψGlob t).toLp (ψGlob t)))
    {truthLp : Lp ℝ 2 (μ.restrict D)}
    (htruth : truthLp - ha₀.toLp a₀ ∈ globalKLSpan (fun t ↦ (hψGlob t).toLp (ψGlob t))) :
    ⟪assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc -
      stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc,
      truthLp - assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc⟫_ℝ = 0 := by
  have hmem : truthLp - assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc ∈
      globalKLSpan (fun t ↦ (hψGlob t).toLp (ψGlob t)) := by
    have hrew : truthLp - assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc =
        (truthLp - ha₀.toLp a₀) -
          centralizedAssembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc := by
      rw [centralizedAssembledFieldLp_def]; abel
    rw [hrew]
    exact Submodule.sub_mem _ htruth
      (centralizedAssembledFieldLp_mem_globalKLSpan sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc)
  rw [globalKLSpan_def] at hmem
  generalize truthLp - assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc = w at hmem ⊢
  induction hmem using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨r, rfl⟩
    exact inner_assembled_sub_stitched_basis_eq_zero hdec ha₀ hlamGlob hψGlob lamLoc hψLoc
      ξLoc hψ_orth r
  | zero => simp
  | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
  | smul c u _ hu => rw [real_inner_smul_right, hu, mul_zero]

/-- Pythagorean decomposition of the `L²(D)` approximation error when the centralized truth field
lies in `globalKLSpan`. -/
theorem norm_sq_truth_sub_stitched_eq_add
    (hψ_orth : Orthonormal ℝ (fun t ↦ (hψGlob t).toLp (ψGlob t)))
    {truthLp : Lp ℝ 2 (μ.restrict D)}
    (htruth : truthLp - ha₀.toLp a₀ ∈ globalKLSpan (fun t ↦ (hψGlob t).toLp (ψGlob t))) :
    ‖truthLp - stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc‖ ^ 2 =
      ‖truthLp - assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc‖ ^ 2 +
        ‖assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc -
          stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc‖ ^ 2 := by
  have hsplit : truthLp - stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc =
      (truthLp - assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc) +
        (assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc -
          stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc) := by abel
  rw [hsplit, norm_add_sq_real, real_inner_comm,
    inner_assembled_sub_stitched_truth_sub_assembled_eq_zero hdec ha₀ hlamGlob hψGlob lamLoc
      hψLoc ξLoc hψ_orth htruth]
  ring

/-- The assembled field is at least as accurate as the stitched field in `L²(D)` whenever the
centralized truth field lies in `globalKLSpan`. -/
theorem norm_truth_sub_assembled_le
    (hψ_orth : Orthonormal ℝ (fun t ↦ (hψGlob t).toLp (ψGlob t)))
    {truthLp : Lp ℝ 2 (μ.restrict D)}
    (htruth : truthLp - ha₀.toLp a₀ ∈ globalKLSpan (fun t ↦ (hψGlob t).toLp (ψGlob t))) :
    ‖truthLp - assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc‖ ≤
      ‖truthLp - stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc‖ := by
  have hpyth := norm_sq_truth_sub_stitched_eq_add hdec ha₀ hlamGlob hψGlob lamLoc hψLoc ξLoc
    hψ_orth htruth
  have hsq : ‖truthLp - assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc‖ ^ 2 ≤
      ‖truthLp - stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc‖ ^ 2 := by
    nlinarith [sq_nonneg ‖assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc -
      stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc‖]
  nlinarith [norm_nonneg (truthLp - assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc),
    norm_nonneg (truthLp - stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc)]

/-- Specialized `L²(D)` approximation optimality when the truth field is a truncated global KL
expansion `truncatedKLLp a₀Lp lamGlob ψLp ξTruth`. -/
theorem norm_truncatedKLLp_sub_assembled_le
    (hψ_orth : Orthonormal ℝ (fun t ↦ (hψGlob t).toLp (ψGlob t))) (ξTruth : Fin d → ℝ) :
    ‖truncatedKLLp (ha₀.toLp a₀) lamGlob (fun t ↦ (hψGlob t).toLp (ψGlob t)) ξTruth -
      assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc‖ ≤
      ‖truncatedKLLp (ha₀.toLp a₀) lamGlob (fun t ↦ (hψGlob t).toLp (ψGlob t)) ξTruth -
        stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc‖ := by
  refine norm_truth_sub_assembled_le hdec ha₀ hlamGlob hψGlob lamLoc hψLoc ξLoc hψ_orth ?_
  rw [truncatedKLLp_sub_mean_eq]
  exact centralizedKLLp_mem_globalKLSpan lamGlob _ ξTruth

/-- Strict `L²(D)` error reduction: if the centralized stitched field does not lie in
`globalKLSpan`, then the assembled field is strictly closer to the truth field than the stitched
field. -/
theorem norm_truth_sub_assembled_lt_of_not_mem
    (hψ_orth : Orthonormal ℝ (fun t ↦ (hψGlob t).toLp (ψGlob t)))
    {truthLp : Lp ℝ 2 (μ.restrict D)}
    (htruth : truthLp - ha₀.toLp a₀ ∈ globalKLSpan (fun t ↦ (hψGlob t).toLp (ψGlob t)))
    (hnot : centralizedStitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc ∉
      globalKLSpan (fun t ↦ (hψGlob t).toLp (ψGlob t))) :
    ‖truthLp - assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc‖ <
      ‖truthLp - stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc‖ := by
  have hne : assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc -
      stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc ≠ 0 := by
    intro heq
    have hEq : assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc =
        stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc := sub_eq_zero.mp heq
    have hcent : centralizedStitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc =
        centralizedAssembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc := by
      rw [centralizedStitchedFieldLp_def, centralizedAssembledFieldLp_def, hEq]
    rw [hcent] at hnot
    exact hnot (centralizedAssembledFieldLp_mem_globalKLSpan sub ha₀ lamGlob hψGlob lamLoc
      ψLoc ξLoc)
  have hpos : 0 < ‖assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc -
      stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc‖ := norm_pos_iff.mpr hne
  have hpyth := norm_sq_truth_sub_stitched_eq_add hdec ha₀ hlamGlob hψGlob lamLoc hψLoc ξLoc
    hψ_orth htruth
  have hsq : ‖truthLp - assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc‖ ^ 2 <
      ‖truthLp - stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc‖ ^ 2 := by
    nlinarith [sq_pos_of_pos hpos]
  nlinarith [norm_nonneg (truthLp - assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc),
    norm_nonneg (truthLp - stitchedFieldLp hdec ha₀ lamLoc hψLoc ξLoc)]

end ProjectionMain

end OrthogonalProjectionTheorem

section PosteriorSampleStatistics

/-- Empirical sample mean `(1 / N) • ∑ s, samples s` of `N` samples in a real vector space. -/
noncomputable def sampleMean {E : Type*} [AddCommMonoid E] [Module ℝ E] {N : ℕ}
    (samples : Fin N → E) : E :=
  (N : ℝ)⁻¹ • ∑ s : Fin N, samples s

theorem sampleMean_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {N : ℕ}
    (samples : Fin N → E) :
    sampleMean samples = (N : ℝ)⁻¹ • ∑ s : Fin N, samples s := by
  rfl

/-- Empirical sample variance `(1 / N) * ∑ s, (samples s - sampleMean samples) ^ 2`. -/
noncomputable def sampleVar {N : ℕ} (samples : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ s : Fin N, (samples s - sampleMean samples) ^ 2

theorem sampleVar_def {N : ℕ} (samples : Fin N → ℝ) :
    sampleVar samples = (N : ℝ)⁻¹ * ∑ s : Fin N, (samples s - sampleMean samples) ^ 2 := by
  rfl

/-- Empirical sample variance is nonnegative. -/
theorem sampleVar_nonneg {N : ℕ} (samples : Fin N → ℝ) : 0 ≤ sampleVar samples := by
  rw [sampleVar_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun s _ ↦ sq_nonneg _)

/-- Relative error `‖est - truth‖ / ‖truth‖` between an estimate and a truth element. -/
noncomputable def relativeError {E : Type*} [SeminormedAddCommGroup E] (est truth : E) : ℝ :=
  ‖est - truth‖ / ‖truth‖

theorem relativeError_def {E : Type*} [SeminormedAddCommGroup E] (est truth : E) :
    relativeError est truth = ‖est - truth‖ / ‖truth‖ := by
  rfl

/-- Relative error is nonnegative. -/
theorem relativeError_nonneg {E : Type*} [SeminormedAddCommGroup E] (est truth : E) :
    0 ≤ relativeError est truth := by
  rw [relativeError_def]
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The sample mean of a constant sequence equals that constant when `N > 0`. -/
theorem sampleMean_const {E : Type*} [AddCommMonoid E] [Module ℝ E] {N : ℕ}
    (hN : 0 < N) (c : E) :
    sampleMean (fun _ : Fin N ↦ c) = c := by
  rw [sampleMean_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_smul]

/-- The sample mean commutes with forming the assembled KL coordinate `assembledCoord`. -/
theorem sampleMean_assembledCoord_eq {X : Type*} [MeasurableSpace X] {M d N : ℕ}
    {dLoc : Fin M → ℕ} (μ : Measure X) (sub : Fin M → Set X)
    (lamGlob : Fin d → ℝ) (ψGlob : Fin d → X → ℝ)
    (lamLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)
    (ψLoc : ∀ i : Fin M, Fin (dLoc i) → X → ℝ)
    (ξSamples : Fin N → ∀ i : Fin M, Fin (dLoc i) → ℝ) (t : Fin d) :
    sampleMean (fun s : Fin N ↦ assembledCoord μ sub lamGlob ψGlob lamLoc ψLoc (ξSamples s) t) =
      assembledCoord μ sub lamGlob ψGlob lamLoc ψLoc
        (fun i r ↦ sampleMean (fun s : Fin N ↦ ξSamples s i r)) t := by
  simp only [sampleMean_def, assembledCoord_apply, smul_eq_mul]
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (N : ℝ)⁻¹, mul_assoc]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

section SampleMeanLp

variable {X : Type*} [MeasurableSpace X] {M d N : ℕ} {dLoc : Fin M → ℕ}
  {μ : Measure X} {D : Set X} {sub : Fin M → Set X}
  {a₀ : X → ℝ} (ha₀ : MemLp a₀ 2 (μ.restrict D))
  (lamLoc : ∀ i : Fin M, Fin (dLoc i) → ℝ)
  {ψLoc : ∀ i : Fin M, Fin (dLoc i) → X → ℝ}
  (ξSamples : Fin N → ∀ i : Fin M, Fin (dLoc i) → ℝ)

/-- Linearity of `stitchedFieldLp` under empirical sample averaging when `N > 0`. -/
theorem sampleMean_stitchedFieldLp_eq (hdec : IsDomainDecomp μ D sub)
    (hψLoc : ∀ i r, MemLp (ψLoc i r) 2 (μ.restrict (sub i))) (hN : 0 < N) :
    sampleMean (fun s : Fin N ↦ stitchedFieldLp hdec ha₀ lamLoc hψLoc (ξSamples s)) =
      stitchedFieldLp hdec ha₀ lamLoc hψLoc
        (fun i r ↦ sampleMean (fun s : Fin N ↦ ξSamples s i r)) := by
  have hcent : ∀ ξ, stitchedFieldLp hdec ha₀ lamLoc hψLoc ξ =
      ha₀.toLp a₀ + centralizedStitchedFieldLp hdec ha₀ lamLoc hψLoc ξ := by
    intro ξ; rw [centralizedStitchedFieldLp_def, add_sub_cancel]
  simp_rw [hcent]
  rw [sampleMean_def, Finset.sum_add_distrib, smul_add]
  have hconst : (N : ℝ)⁻¹ • ∑ _s : Fin N, ha₀.toLp a₀ = ha₀.toLp a₀ := by
    simpa only [sampleMean_def] using sampleMean_const hN (ha₀.toLp a₀)
  rw [hconst]
  congr 1
  simp_rw [centralizedStitchedFieldLp_eq_sum]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_smul, smul_smul, sampleMean_def, smul_eq_mul]
  congr 1
  rw [← Finset.mul_sum]; ring

/-- Linearity of `assembledFieldLp` under empirical sample averaging when `N > 0`. -/
theorem sampleMean_assembledFieldLp_eq (lamGlob : Fin d → ℝ) {ψGlob : Fin d → X → ℝ}
    (hψGlob : ∀ t, MemLp (ψGlob t) 2 (μ.restrict D)) (hN : 0 < N) :
    sampleMean (fun s : Fin N ↦ assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc (ξSamples s)) =
      assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc
        (fun i r ↦ sampleMean (fun s : Fin N ↦ ξSamples s i r)) := by
  simp_rw [assembledFieldLp_eq_truncatedKLLp, truncatedKLLp_def, centralizedKLLp_def]
  rw [sampleMean_def, Finset.sum_add_distrib, smul_add]
  have hconst : (N : ℝ)⁻¹ • ∑ _s : Fin N, ha₀.toLp a₀ = ha₀.toLp a₀ := by
    simpa only [sampleMean_def] using sampleMean_const hN (ha₀.toLp a₀)
  rw [hconst]
  congr 1
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_smul, smul_smul, ← sampleMean_assembledCoord_eq μ sub lamGlob ψGlob lamLoc
    ψLoc ξSamples t, sampleMean_def, smul_eq_mul]
  congr 1
  rw [← Finset.mul_sum]; ring

/-- The centralized posterior sample mean of the assembled fields is the orthogonal projection of
the centralized posterior sample mean of the stitched fields onto `globalKLSpan`. -/
theorem sampleMean_centralizedAssembled_eq_orthogonalProjection (hdec : IsDomainDecomp μ D sub)
    {lamGlob : Fin d → ℝ} (hlamGlob : ∀ t, 0 < lamGlob t)
    {ψGlob : Fin d → X → ℝ} (hψGlob : ∀ t, MemLp (ψGlob t) 2 (μ.restrict D))
    (hψ_orth : Orthonormal ℝ (fun t ↦ (hψGlob t).toLp (ψGlob t)))
    (hψLoc : ∀ i r, MemLp (ψLoc i r) 2 (μ.restrict (sub i))) (hN : 0 < N) :
    sampleMean (fun s : Fin N ↦
        assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc (ξSamples s)) - ha₀.toLp a₀ =
      ↑((globalKLSpan (fun t ↦ (hψGlob t).toLp (ψGlob t))).orthogonalProjectionOnto
        (sampleMean (fun s : Fin N ↦
          stitchedFieldLp hdec ha₀ lamLoc hψLoc (ξSamples s)) - ha₀.toLp a₀)) := by
  rw [sampleMean_assembledFieldLp_eq ha₀ lamLoc ξSamples lamGlob hψGlob hN,
    sampleMean_stitchedFieldLp_eq ha₀ lamLoc ξSamples hdec hψLoc hN]
  exact centralizedAssembledFieldLp_eq_orthogonalProjection hdec ha₀ hlamGlob hψGlob lamLoc
    hψLoc _ hψ_orth

/-- Relative error dominance for posterior sample means: for `N > 0` and any truth field whose
centralized part lies in `globalKLSpan`, the relative `L²(D)` error of the assembled posterior
mean is no larger than that of the stitched posterior mean. -/
theorem relativeError_sampleMean_assembled_le_stitched (hdec : IsDomainDecomp μ D sub)
    {lamGlob : Fin d → ℝ} (hlamGlob : ∀ t, 0 < lamGlob t)
    {ψGlob : Fin d → X → ℝ} (hψGlob : ∀ t, MemLp (ψGlob t) 2 (μ.restrict D))
    (hψ_orth : Orthonormal ℝ (fun t ↦ (hψGlob t).toLp (ψGlob t)))
    (hψLoc : ∀ i r, MemLp (ψLoc i r) 2 (μ.restrict (sub i))) (hN : 0 < N)
    {truthLp : Lp ℝ 2 (μ.restrict D)}
    (htruth : truthLp - ha₀.toLp a₀ ∈ globalKLSpan (fun t ↦ (hψGlob t).toLp (ψGlob t))) :
    relativeError
      (sampleMean (fun s : Fin N ↦
        assembledFieldLp sub ha₀ lamGlob hψGlob lamLoc ψLoc (ξSamples s)))
      truthLp ≤
    relativeError
      (sampleMean (fun s : Fin N ↦
        stitchedFieldLp hdec ha₀ lamLoc hψLoc (ξSamples s)))
      truthLp := by
  rw [relativeError_def, relativeError_def,
    sampleMean_assembledFieldLp_eq ha₀ lamLoc ξSamples lamGlob hψGlob hN,
    sampleMean_stitchedFieldLp_eq ha₀ lamLoc ξSamples hdec hψLoc hN]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg truthLp)
  rw [norm_sub_rev _ truthLp, norm_sub_rev _ truthLp]
  exact norm_truth_sub_assembled_le hdec ha₀ hlamGlob hψGlob lamLoc hψLoc _ hψ_orth htruth

end SampleMeanLp

end PosteriorSampleStatistics

section ThreeSubdomainWitness

/-- Rectangular physical domain `(0, 3) × (0, 1) ⊂ ℝ²` used in the three-subdomain study. -/
def testDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo (0 : ℝ) 3 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}

theorem testDomain_def :
    testDomain =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo (0 : ℝ) 3 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1} := by
  rfl

@[simp]
theorem mem_testDomain {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ testDomain ↔ x 0 ∈ Set.Ioo (0 : ℝ) 3 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1 := by
  rfl

/-- Three non-overlapping unit-square subdomains `(i, i + 1) × (0, 1)` for `i ∈ Fin 3`. -/
def testSubdomain : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) :=
  fun i ↦ {x | x 0 ∈ Set.Ioo (i : ℝ) ((i : ℝ) + 1) ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}

theorem testSubdomain_def :
    testSubdomain =
      fun i : Fin 3 ↦ {x : EuclideanSpace ℝ (Fin 2) |
        x 0 ∈ Set.Ioo (i : ℝ) ((i : ℝ) + 1) ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1} := by
  rfl

@[simp]
theorem mem_testSubdomain {i : Fin 3} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ testSubdomain i ↔
      x 0 ∈ Set.Ioo (i : ℝ) ((i : ℝ) + 1) ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1 := by
  rfl

private noncomputable def euclidFin2Equiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))

private theorem measurePreserving_euclidFin2Equiv :
    MeasurePreserving euclidFin2Equiv volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private theorem euclidFin2Equiv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclidFin2Equiv x = (x 0, x 1) := rfl

private theorem volume_verticalLine_eq_zero (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 2) | x 0 = c} = 0 := by
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | x 0 = c} =
      euclidFin2Equiv ⁻¹' ({c} ×ˢ (Set.univ : Set ℝ)) := by
    ext x; simp [euclidFin2Equiv_apply]
  rw [hpre, measurePreserving_euclidFin2Equiv.measure_preimage
    ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- The three unit-square subdomains form a valid non-overlapping domain decomposition of
`testDomain = (0, 3) × (0, 1)` under two-dimensional Lebesgue measure. -/
theorem isDomainDecomp_testSubdomain :
    IsDomainDecomp (volume : Measure (EuclideanSpace ℝ (Fin 2))) testDomain testSubdomain := by
  rw [isDomainDecomp_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    exact (measurableSet_Ioo.preimage h0.measurable).inter
      (measurableSet_Ioo.preimage h1.measurable)
  · intro i x hx
    simp only [mem_testSubdomain, Set.mem_Ioo] at hx
    simp only [mem_testDomain, Set.mem_Ioo]
    fin_cases i <;> norm_num at hx ⊢ <;> exact ⟨⟨by linarith, by linarith⟩, hx.2⟩
  · intro i j hij
    have hempty : testSubdomain i ∩ testSubdomain j = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, mem_testSubdomain, Set.mem_Ioo, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h1 h2
      fin_cases i <;> fin_cases j <;> simp_all <;> linarith
    rw [hempty, measure_empty]
  · have hsub : testDomain \ ⋃ i : Fin 3, testSubdomain i ⊆
        {x : EuclideanSpace ℝ (Fin 2) | x 0 = 1} ∪ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 2} := by
      intro x hx
      rcases hx with ⟨hxD, hxU⟩
      simp only [mem_testDomain, Set.mem_Ioo] at hxD
      simp only [Set.mem_iUnion, mem_testSubdomain, Set.mem_Ioo, not_exists] at hxU
      by_contra hne
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hne
      rcases lt_or_gt_of_ne hne.1 with hlt1 | hgt1
      · exact hxU 0 ⟨by norm_num; exact ⟨hxD.1.1, hlt1⟩, hxD.2⟩
      · rcases lt_or_gt_of_ne hne.2 with hlt2 | hgt2
        · exact hxU 1 ⟨by norm_num; exact ⟨hgt1, hlt2⟩, hxD.2⟩
        · exact hxU 2 ⟨by norm_num; exact ⟨hgt2, hxD.1.2⟩, hxD.2⟩
    exact measure_mono_null hsub
      (measure_union_null (volume_verticalLine_eq_zero 1) (volume_verticalLine_eq_zero 2))

private theorem setIntegral_rect_fst {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1},
      g (x 0) ∂volume = ∫ u in a..b, g u := by
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1} =
      euclidFin2Equiv ⁻¹' (Set.Ioo a b ×ˢ Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [euclidFin2Equiv_apply]
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 2) ↦ g (x 0)) =
      fun x ↦ (fun p : ℝ × ℝ ↦ g p.1 * (1 : ℝ)) (euclidFin2Equiv x) := by
    ext x; simp [euclidFin2Equiv_apply]
  rw [hpre, hcomp,
    measurePreserving_euclidFin2Equiv.setIntegral_preimage_emb euclidFin2Equiv.measurableEmbedding
      (fun p : ℝ × ℝ ↦ g p.1 * (1 : ℝ)) (Set.Ioo a b ×ˢ Set.Ioo (0 : ℝ) 1),
    Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul g (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo a b) (Set.Ioo (0 : ℝ) 1)]
  simp only [setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1), sub_zero]
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private theorem setIntegral_testSubdomain_fst (i : Fin 3) (g : ℝ → ℝ) :
    ∫ x in testSubdomain i, g (x 0) ∂volume = ∫ u in (i : ℝ)..((i : ℝ) + 1), g u := by
  rw [testSubdomain_def]
  exact setIntegral_rect_fst (by linarith) g

private theorem volume_rect_lt_top (a b : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1} < ⊤ := by
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1} =
      euclidFin2Equiv ⁻¹' (Set.Ioo a b ×ˢ Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [euclidFin2Equiv_apply]
  rw [hpre, measurePreserving_euclidFin2Equiv.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private theorem intervalIntegral_linear_shifted (a b : ℝ) :
    ∫ u in a..b, (2 / 3 : ℝ) * (u - 3 / 2) =
      (1 / 3 : ℝ) * (b - 3 / 2) ^ 2 - (1 / 3 : ℝ) * (a - 3 / 2) ^ 2 := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ ↦ (1 / 3 : ℝ) * (u - 3 / 2) ^ 2) (fun u _ ↦ ?_) ?_
  · have hd : HasDerivAt (fun u : ℝ ↦ (1 / 3 : ℝ) * (u - 3 / 2) ^ 2)
        ((1 / 3 : ℝ) * (2 * (u - 3 / 2) ^ 1 * 1)) u :=
      (((hasDerivAt_id u).sub_const (3 / 2 : ℝ)).pow 2).const_mul (1 / 3 : ℝ)
    convert hd using 1; ring
  · exact (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _

/-- Concrete non-vacuity and strict-improvement witness on `(0, 3) × (0, 1)` decomposed into three
unit-square subdomains: all hypotheses of the orthogonal projection theorem hold jointly, and the
assembled field is strictly closer in `L²(D)` to the truth field than the stitched field. -/
theorem exists_threeSubdomain_strict_improvement_witness :
    ∃ (a₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ha₀ : MemLp a₀ 2 (volume.restrict testDomain))
      (lamGlob : Fin 2 → ℝ)
      (_hlamGlob : ∀ t, 0 < lamGlob t)
      (ψGlob : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (hψGlob : ∀ t, MemLp (ψGlob t) 2 (volume.restrict testDomain))
      (_hψ_orth : Orthonormal ℝ (fun t ↦ (hψGlob t).toLp (ψGlob t)))
      (lamLoc : ∀ _i : Fin 3, Fin 1 → ℝ)
      (ψLoc : ∀ _i : Fin 3, Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (hψLoc : ∀ i r, MemLp (ψLoc i r) 2 (volume.restrict (testSubdomain i)))
      (ξLoc : ∀ _i : Fin 3, Fin 1 → ℝ)
      (ξTruth : Fin 2 → ℝ),
      ‖truncatedKLLp (ha₀.toLp a₀) lamGlob (fun t ↦ (hψGlob t).toLp (ψGlob t)) ξTruth -
        assembledFieldLp testSubdomain ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc‖ <
      ‖truncatedKLLp (ha₀.toLp a₀) lamGlob (fun t ↦ (hψGlob t).toLp (ψGlob t)) ξTruth -
        stitchedFieldLp isDomainDecomp_testSubdomain ha₀ lamLoc hψLoc ξLoc‖ := by
  let a₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let lamGlob : Fin 2 → ℝ := ![1, 1 / 2]
  let ψGlob : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    ![fun _ ↦ (Real.sqrt 3)⁻¹, fun x ↦ (2 / 3 : ℝ) * (x 0 - 3 / 2)]
  let lamLoc : ∀ _i : Fin 3, Fin 1 → ℝ := fun _ ↦ ![1]
  let ψLoc : ∀ _i : Fin 3, Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ ![fun _ ↦ 1]
  let ξLoc : ∀ _i : Fin 3, Fin 1 → ℝ := ![![1], ![-1], ![1]]
  let ξTruth : Fin 2 → ℝ := ![0, 0]
  have _hfinD : Fact (volume testDomain < ⊤) := ⟨volume_rect_lt_top 0 3⟩
  have hfinSub : ∀ i : Fin 3, Fact (volume (testSubdomain i) < ⊤) :=
    fun i ↦ ⟨volume_rect_lt_top (i : ℝ) ((i : ℝ) + 1)⟩
  have ha₀ : MemLp a₀ 2 (volume.restrict testDomain) := memLp_const (1 : ℝ)
  have hlamGlob : ∀ t : Fin 2, 0 < lamGlob t := by
    intro t; fin_cases t <;> norm_num [lamGlob]
  have hψGlob : ∀ t : Fin 2, MemLp (ψGlob t) 2 (volume.restrict testDomain) := by
    intro t
    fin_cases t
    · exact memLp_const (Real.sqrt 3)⁻¹
    · have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 / 3 : ℝ) * (x 0 - 3 / 2)) :=
        continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub continuous_const)
      refine MemLp.of_bound hcont.aestronglyMeasurable (1 : ℝ) ?_
      have hmeasD : MeasurableSet testDomain := by
        have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
          PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
        have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
          PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
        exact (measurableSet_Ioo.preimage h0.measurable).inter
          (measurableSet_Ioo.preimage h1.measurable)
      filter_upwards [ae_restrict_mem hmeasD] with x hx
      simp only [mem_testDomain, Set.mem_Ioo] at hx
      simp only [ψGlob, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
  have hψLoc : ∀ (i : Fin 3) (r : Fin 1),
      MemLp (ψLoc i r) 2 (volume.restrict (testSubdomain i)) := by
    intro i r
    have _ := hfinSub i
    fin_cases r
    exact memLp_const (1 : ℝ)
  have hψ_orth : Orthonormal ℝ (fun t ↦ (hψGlob t).toLp (ψGlob t)) := by
    rw [orthonormal_iff_ite]
    intro t₁ t₂
    rw [inner_toLp_eq_integral (hψGlob t₁) (hψGlob t₂)]
    fin_cases t₁ <;> fin_cases t₂
    · simp only [Fin.mk_zero, Fin.isValue, Matrix.cons_val_zero, ↓reduceIte, ψGlob]
      have h1 := setIntegral_rect_fst (by norm_num : (0 : ℝ) ≤ 3)
        (fun _ ↦ (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹)
      change ∫ x in testDomain, (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ ∂volume = 1
      rw [testDomain_def, h1, intervalIntegral.integral_const, smul_eq_mul,
        ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    · simp only [Fin.mk_zero, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_ne_one, ↓reduceIte, ψGlob]
      have h1 := setIntegral_rect_fst (by norm_num : (0 : ℝ) ≤ 3)
        (fun u ↦ (Real.sqrt 3)⁻¹ * ((2 / 3 : ℝ) * (u - 3 / 2)))
      change ∫ x in testDomain, (Real.sqrt 3)⁻¹ * ((2 / 3 : ℝ) * (x 0 - 3 / 2)) ∂volume = 0
      rw [testDomain_def, h1, intervalIntegral.integral_const_mul,
        intervalIntegral_linear_shifted 0 3]
      ring
    · simp only [Fin.mk_zero, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_ne_zero, ↓reduceIte, ψGlob]
      have h1 := setIntegral_rect_fst (by norm_num : (0 : ℝ) ≤ 3)
        (fun u ↦ (2 / 3 : ℝ) * (u - 3 / 2) * (Real.sqrt 3)⁻¹)
      change ∫ x in testDomain, (2 / 3 : ℝ) * (x 0 - 3 / 2) * (Real.sqrt 3)⁻¹ ∂volume = 0
      rw [testDomain_def, h1, intervalIntegral.integral_mul_const,
        intervalIntegral_linear_shifted 0 3]
      ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ↓reduceIte, ψGlob]
      have h1 := setIntegral_rect_fst (by norm_num : (0 : ℝ) ≤ 3)
        (fun u ↦ ((2 / 3 : ℝ) * (u - 3 / 2)) * ((2 / 3 : ℝ) * (u - 3 / 2)))
      change ∫ x in testDomain,
        ((2 / 3 : ℝ) * (x 0 - 3 / 2)) * ((2 / 3 : ℝ) * (x 0 - 3 / 2)) ∂volume = 1
      rw [testDomain_def, h1]
      have hftc : ∫ u in (0 : ℝ)..3, ((2 / 3 : ℝ) * (u - 3 / 2)) * ((2 / 3 : ℝ) * (u - 3 / 2)) =
          (4 / 27 : ℝ) * ((3 : ℝ) - 3 / 2) ^ 3 - (4 / 27 : ℝ) * ((0 : ℝ) - 3 / 2) ^ 3 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u : ℝ ↦ (4 / 27 : ℝ) * (u - 3 / 2) ^ 3) (fun u _ ↦ ?_) ?_
        · have hd : HasDerivAt (fun u : ℝ ↦ (4 / 27 : ℝ) * (u - 3 / 2) ^ 3)
              ((4 / 27 : ℝ) * (3 * (u - 3 / 2) ^ 2 * 1)) u :=
            (((hasDerivAt_id u).sub_const (3 / 2 : ℝ)).pow 3).const_mul (4 / 27 : ℝ)
          convert hd using 1; ring
        · exact ((continuous_const.mul (continuous_id.sub continuous_const)).mul
            (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _
      rw [hftc]; norm_num
  refine ⟨a₀, ha₀, lamGlob, hlamGlob, ψGlob, hψGlob, hψ_orth, lamLoc, ψLoc, hψLoc, ξLoc, ξTruth, ?_⟩
  refine norm_truth_sub_assembled_lt_of_not_mem isDomainDecomp_testSubdomain ha₀ hlamGlob hψGlob
    lamLoc hψLoc ξLoc hψ_orth ?_ ?_
  · rw [truncatedKLLp_sub_mean_eq]
    exact centralizedKLLp_mem_globalKLSpan lamGlob _ ξTruth
  · intro hmem
    have hproj : centralizedAssembledFieldLp testSubdomain ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc =
        centralizedStitchedFieldLp isDomainDecomp_testSubdomain ha₀ lamLoc hψLoc ξLoc := by
      rw [centralizedAssembledFieldLp_eq_orthogonalProjection isDomainDecomp_testSubdomain ha₀
        hlamGlob hψGlob lamLoc hψLoc ξLoc hψ_orth, Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.starProjection_eq_self_iff.mpr hmem]
    have hnorm_eq :
        ‖centralizedAssembledFieldLp testSubdomain ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc‖ ^ 2 =
          ‖centralizedStitchedFieldLp isDomainDecomp_testSubdomain ha₀ lamLoc hψLoc ξLoc‖ ^ 2 := by
      rw [hproj]
    have hinner0 : ⟪centralizedStitchedFieldLp isDomainDecomp_testSubdomain ha₀ lamLoc hψLoc ξLoc,
        (hψGlob 0).toLp (ψGlob 0)⟫_ℝ = (Real.sqrt 3)⁻¹ := by
      rw [centralizedStitchedFieldLp_eq_sum, sum_inner]
      have hterm : ∀ i : Fin 3,
          ⟪∑ r : Fin 1, (Real.sqrt (lamLoc i r) * ξLoc i r) •
              zeroExtendLp (isDomainDecomp_testSubdomain.measurableSet i)
                (isDomainDecomp_testSubdomain.subset i) (ψLoc i r) (hψLoc i r),
            (hψGlob 0).toLp (ψGlob 0)⟫_ℝ =
            ξLoc i 0 * (Real.sqrt 3)⁻¹ := by
        intro i
        rw [Fin.sum_univ_one, real_inner_smul_left,
          inner_zeroExtendLp_eq_setIntegral (isDomainDecomp_testSubdomain.measurableSet i)
            (isDomainDecomp_testSubdomain.subset i) (hψLoc i 0) (hψGlob 0)]
        simp only [lamLoc, ψLoc, ψGlob, Fin.isValue, Matrix.cons_val_zero, Real.sqrt_one, one_mul]
        rw [setIntegral_testSubdomain_fst i (fun _ ↦ (Real.sqrt 3)⁻¹),
          intervalIntegral.integral_const, smul_eq_mul]
        ring
      simp_rw [hterm]
      rw [Fin.sum_univ_three]
      simp only [ξLoc, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      ring
    have hinner1 : ⟪centralizedStitchedFieldLp isDomainDecomp_testSubdomain ha₀ lamLoc hψLoc ξLoc,
        (hψGlob 1).toLp (ψGlob 1)⟫_ℝ = 0 := by
      rw [centralizedStitchedFieldLp_eq_sum, sum_inner]
      have hterm : ∀ i : Fin 3,
          ⟪∑ r : Fin 1, (Real.sqrt (lamLoc i r) * ξLoc i r) •
              zeroExtendLp (isDomainDecomp_testSubdomain.measurableSet i)
                (isDomainDecomp_testSubdomain.subset i) (ψLoc i r) (hψLoc i r),
            (hψGlob 1).toLp (ψGlob 1)⟫_ℝ =
            ξLoc i 0 * ((2 / 3 : ℝ) * ((i : ℝ) - 1)) := by
        intro i
        rw [Fin.sum_univ_one, real_inner_smul_left,
          inner_zeroExtendLp_eq_setIntegral (isDomainDecomp_testSubdomain.measurableSet i)
            (isDomainDecomp_testSubdomain.subset i) (hψLoc i 0) (hψGlob 1)]
        simp only [lamLoc, ψGlob, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Real.sqrt_one, one_mul]
        have hint : ∫ x in testSubdomain i, ψLoc i 0 x * ((2 / 3 : ℝ) * (x 0 - 3 / 2)) ∂volume =
            ∫ u in (i : ℝ)..((i : ℝ) + 1), (2 / 3 : ℝ) * (u - 3 / 2) := by
          have hcongr : (fun x : EuclideanSpace ℝ (Fin 2) ↦
              ψLoc i 0 x * ((2 / 3 : ℝ) * (x 0 - 3 / 2))) =
              fun x ↦ (2 / 3 : ℝ) * (x 0 - 3 / 2) := by
            ext x; simp [ψLoc]
          rw [hcongr]
          exact setIntegral_testSubdomain_fst i (fun u ↦ (2 / 3 : ℝ) * (u - 3 / 2))
        rw [hint, intervalIntegral_linear_shifted (i : ℝ) ((i : ℝ) + 1)]
        ring
      simp_rw [hterm]
      rw [Fin.sum_univ_three]
      simp only [ξLoc, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      ring
    have hassem_sq :
        ‖centralizedAssembledFieldLp testSubdomain ha₀ lamGlob hψGlob lamLoc ψLoc ξLoc‖ ^ 2 =
          1 / 3 := by
      rw [centralizedAssembledFieldLp_eq_sum_inner isDomainDecomp_testSubdomain ha₀ hlamGlob
        hψGlob lamLoc hψLoc ξLoc, Fin.sum_univ_two, hinner0, hinner1, zero_smul, add_zero,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 3)),
        hψ_orth.1 0, mul_one, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_div]
    have hstitch_sq :
        ‖centralizedStitchedFieldLp isDomainDecomp_testSubdomain ha₀ lamLoc hψLoc ξLoc‖ ^ 2 =
          3 := by
      rw [← real_inner_self_eq_norm_sq, centralizedStitchedFieldLp_eq_sum, sum_inner]
      have hrow : ∀ i : Fin 3,
          ⟪∑ r : Fin 1, (Real.sqrt (lamLoc i r) * ξLoc i r) •
              zeroExtendLp (isDomainDecomp_testSubdomain.measurableSet i)
                (isDomainDecomp_testSubdomain.subset i) (ψLoc i r) (hψLoc i r),
            ∑ j : Fin 3, ∑ r : Fin 1, (Real.sqrt (lamLoc j r) * ξLoc j r) •
              zeroExtendLp (isDomainDecomp_testSubdomain.measurableSet j)
                (isDomainDecomp_testSubdomain.subset j) (ψLoc j r) (hψLoc j r)⟫_ℝ = 1 := by
        intro i
        rw [Fin.sum_univ_one, inner_sum, Finset.sum_eq_single i]
        · rw [Fin.sum_univ_one, real_inner_smul_left, real_inner_smul_right,
            zeroExtendLp_def, inner_toLp_eq_integral,
            integral_zeroExtend_mul (isDomainDecomp_testSubdomain.measurableSet i)
              (isDomainDecomp_testSubdomain.subset i)]
          have hsub_i : ∫ x in testSubdomain i,
              ψLoc i 0 x * zeroExtend (testSubdomain i) (ψLoc i 0) x ∂volume = 1 := by
            have hcongr : ∫ x in testSubdomain i,
                ψLoc i 0 x * zeroExtend (testSubdomain i) (ψLoc i 0) x ∂volume =
                ∫ x in testSubdomain i, (1 : ℝ) ∂volume := by
              refine setIntegral_congr_fun (isDomainDecomp_testSubdomain.measurableSet i)
                fun x hx ↦ ?_
              rw [zeroExtend_of_mem hx]; simp [ψLoc]
            rw [hcongr, setIntegral_testSubdomain_fst i (fun _ ↦ (1 : ℝ)),
              intervalIntegral.integral_const, smul_eq_mul]
            ring
          rw [hsub_i]
          fin_cases i <;> norm_num [lamLoc, ξLoc]
        · intro j _ hji
          rw [Fin.sum_univ_one, real_inner_smul_left, real_inner_smul_right,
            inner_zeroExtendLp_disjoint (isDomainDecomp_testSubdomain.measurableSet i)
              (isDomainDecomp_testSubdomain.subset i)
              (isDomainDecomp_testSubdomain.measurableSet j)
              (isDomainDecomp_testSubdomain.subset j)
              (isDomainDecomp_testSubdomain.pairwise_ae_disjoint hji.symm)]
          ring
        · intro hni
          exact absurd (Finset.mem_univ i) hni
      simp_rw [hrow]; norm_num
    linarith

end ThreeSubdomainWitness

end Papers.arxiv_2211_04026
