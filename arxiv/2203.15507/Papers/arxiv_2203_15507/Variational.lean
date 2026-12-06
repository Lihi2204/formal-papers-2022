module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhagyashri Telsang, Seddik Djouadi,
   "Computation of Centroidal Voronoi Tessellations in High Dimensional spaces",
   arXiv:2203.15507v1, https://arxiv.org/abs/2203.15507. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15507.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Support

/-!
# Variational Characterization, Lloyd Descent, and 1D SNLE for CVTs

Formalization of the variational optimality properties of $\mathcal{F}$ and $\mathcal{K}$
(Section 2.1, Eqs. (2)–(3)), quantitative descent of Lloyd's algorithm (Section 2.2), the
one-dimensional System of Nonlinear Equations (SNLE) characterization (Section 2.2, Eq. (4) /
`eq:Centroids_Parameterizing_1D`), and exact closed-form 1D uniform CVTs, from Telsang and
Djouadi (`arXiv:2203.15507`), under standard Lean axioms.

## Main definitions

- `snleLeft`, `snleRight`: midpoint interval endpoints for strictly ordered 1D generators in
  `[a, b]` (`eq:Centroids_Parameterizing_1D`).
- `uniformGenerators`: exact $N$-generator uniform 1D CVT on `[a, b]`.

## Main results

- `setIntegral_density_norm_sub_sq_eq_massCentroid`, `energyF_eq_energyF_massCentroid_add`:
  Huygens–Steiner decomposition for density-weighted quantization energy $\mathcal{F}$.
- `energyF_lexVoronoiRegion_le`, `energyK_le_energyF`: Voronoi partition optimality of
  $\mathcal{K}$ relative to $\mathcal{F}$ (Section 2.1).
- `isMassCentroid_of_energyF_le_massCentroid`, `minimizer_energyF_properties`,
  `minimizer_energyK_implies_minimizer_energyF`, `minimizer_energyF_iff_minimizer_energyK`:
  Du–Faber–Gunzburger Proposition 3.1 characterizing minimizers of $\mathcal{F}$ as CVTs (a.e.
  Voronoi cells and mass centroids) and establishing equivalence with minimizers of $\mathcal{K}$
  (Section 2.1).
- `energyF_lloydStep_add_sq_le`, `antitone_energyF_iterate_lloydStep`,
  `lloydStep_eq_self_iff_energyF_eq`: quantitative descent and stationarity of Lloyd's algorithm
  (Section 2.2).
- `closedVoronoiRegion_Icc_eq_snle`, `isCVT_Icc_iff_snle`: exact 1D interval parameterization and
  SNLE characterization (`eq:Centroids_Parameterizing_1D`).
- `isCVT_uniform_Icc`, `energyK_uniform_Icc`: exact 1D uniform CVT and quantization energy
  $c (b - a)^3 / (12 N^2)$.
-/

public section

open Function MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2203_15507

/-! ### Huygens–Steiner Decomposition and Centroid Optimality (Section 2.1) -/

section HuygensSteiner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]

/-- Integrability of `x ↦ ρ x * ‖x - z‖ ^ 2` on `V` from integrability of `ρ`, `x ↦ ρ x • x`,
and `x ↦ ρ x * ‖x‖ ^ 2`. -/
theorem integrableOn_density_norm_sub_sq {V : Set E} {ρ : E → ℝ}
    (hρ : IntegrableOn ρ V volume)
    (hρx : IntegrableOn (fun x ↦ ρ x • x) V volume)
    (hρ2 : IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) V volume) (z : E) :
    IntegrableOn (fun x ↦ ρ x * ‖x - z‖ ^ 2) V volume := by
  have hEq : (fun x ↦ ρ x * ‖x - z‖ ^ 2) =
      fun x ↦ (ρ x * ‖x‖ ^ 2 - 2 * ⟪z, ρ x • x⟫) + ρ x * ‖z‖ ^ 2 := by
    funext x
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x z]
    ring
  rw [hEq]
  have hlin : IntegrableOn (fun x ↦ 2 * ⟪z, ρ x • x⟫) V volume :=
    ((innerSL ℝ z).integrable_comp hρx).const_mul 2
  exact (hρ2.sub hlin).add (hρ.mul_const (‖z‖ ^ 2))

variable [CompleteSpace E]

/-- **Density-weighted Huygens–Steiner identity**: on any region `V` of nonzero mass
`∫ x in V, ρ x ≠ 0`, setting `c = massCentroid V ρ` yields
`∫ x in V, ρ x * ‖x - z‖ ^ 2 = (∫ x in V, ρ x * ‖x - c‖ ^ 2) + (∫ x in V, ρ x) * ‖z - c‖ ^ 2`. -/
theorem setIntegral_density_norm_sub_sq_eq_massCentroid {V : Set E} {ρ : E → ℝ}
    (hρ : IntegrableOn ρ V volume)
    (hρx : IntegrableOn (fun x ↦ ρ x • x) V volume)
    (hρ2 : IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) V volume)
    (hmass : (∫ x in V, ρ x) ≠ 0) (z : E) :
    ∫ x in V, ρ x * ‖x - z‖ ^ 2 =
      (∫ x in V, ρ x * ‖x - massCentroid V ρ‖ ^ 2) +
        (∫ x in V, ρ x) * ‖z - massCentroid V ρ‖ ^ 2 := by
  set c := massCentroid V ρ
  have hc : (∫ x in V, ρ x) • c = ∫ x in V, ρ x • x := mass_smul_massCentroid hmass
  have hsub : IntegrableOn (fun x ↦ ρ x • x - ρ x • c) V volume := hρx.sub (hρ.smul_const c)
  have hint_sub : ∫ x in V, (ρ x • x - ρ x • c) = 0 := by
    rw [integral_sub hρx (hρ.smul_const c), integral_smul_const, hc, sub_self]
  have hcross_int : IntegrableOn (fun x ↦ 2 * ⟪c - z, ρ x • x - ρ x • c⟫) V volume :=
    ((innerSL ℝ (c - z)).integrable_comp hsub).const_mul 2
  have hcross_zero : ∫ x in V, 2 * ⟪c - z, ρ x • x - ρ x • c⟫ = 0 := by
    rw [integral_const_mul]
    have hcomm : ∫ x in V, ⟪c - z, ρ x • x - ρ x • c⟫ =
        ⟪c - z, ∫ x in V, (ρ x • x - ρ x • c)⟫ :=
      (innerSL ℝ (c - z)).integral_comp_comm hsub
    rw [hcomm, hint_sub, inner_zero_right, mul_zero]
  have h1 : IntegrableOn (fun x ↦ ρ x * ‖x - c‖ ^ 2) V volume :=
    integrableOn_density_norm_sub_sq hρ hρx hρ2 c
  have h12 : IntegrableOn (fun x ↦ ρ x * ‖x - c‖ ^ 2 + 2 * ⟪c - z, ρ x • x - ρ x • c⟫) V volume :=
    h1.add hcross_int
  have h3 : IntegrableOn (fun x ↦ ρ x * ‖z - c‖ ^ 2) V volume := hρ.mul_const _
  have hEq : (fun x ↦ ρ x * ‖x - z‖ ^ 2) =
      fun x ↦ (ρ x * ‖x - c‖ ^ 2 + 2 * ⟪c - z, ρ x • x - ρ x • c⟫) + ρ x * ‖z - c‖ ^ 2 := by
    funext x
    have hxz : x - z = (x - c) + (c - z) := by abel
    rw [hxz, norm_add_sq_real, norm_sub_rev c z, real_inner_comm (c - z) (x - c),
      inner_sub_right (c - z) x c, inner_sub_right (c - z) (ρ x • x) (ρ x • c),
      inner_smul_right, inner_smul_right]
    ring
  rw [hEq, integral_add h12 h3, integral_add h1 hcross_int, hcross_zero, add_zero,
    integral_mul_const]

/-- **Energy decomposition for $\mathcal{F}$**: replacing generators `z` by the cell mass centroids
reduces `energyF` by exactly `∑ i, (∫ x in V i, ρ x) * ‖z i - massCentroid (V i) ρ‖ ^ 2`. -/
theorem energyF_eq_energyF_massCentroid_add {ι : Type*} [Fintype ι] {ρ : E → ℝ} {V : ι → Set E}
    (hρ : ∀ i, IntegrableOn ρ (V i) volume)
    (hρx : ∀ i, IntegrableOn (fun x ↦ ρ x • x) (V i) volume)
    (hρ2 : ∀ i, IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) (V i) volume)
    (hmass : ∀ i, (∫ x in V i, ρ x) ≠ 0) (z : ι → E) :
    energyF ρ z V =
      energyF ρ (fun i ↦ massCentroid (V i) ρ) V +
        ∑ i : ι, (∫ x in V i, ρ x) * ‖z i - massCentroid (V i) ρ‖ ^ 2 := by
  rw [energyF_eq_sum, energyF_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    setIntegral_density_norm_sub_sq_eq_massCentroid (hρ i) (hρx i) (hρ2 i) (hmass i) (z i)

/-- **Necessary centroid condition for minimizing $\mathcal{F}$ (Section 2.1)**: if `(z, V)` has
energy at most that of replacing `z` by cell centroids and each cell has strictly positive mass,
then every generator `z i` is the well-defined mass centroid of `V i`. -/
theorem isMassCentroid_of_energyF_le_massCentroid {ι : Type*} [Fintype ι] {ρ : E → ℝ}
    {V : ι → Set E} {z : ι → E}
    (hρ : ∀ i, IntegrableOn ρ (V i) volume)
    (hρx : ∀ i, IntegrableOn (fun x ↦ ρ x • x) (V i) volume)
    (hρ2 : ∀ i, IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) (V i) volume)
    (hmass : ∀ i, 0 < ∫ x in V i, ρ x)
    (hmin : energyF ρ z V ≤ energyF ρ (fun i ↦ massCentroid (V i) ρ) V) :
    ∀ i, IsMassCentroid (V i) ρ (z i) := by
  have hdecomp := energyF_eq_energyF_massCentroid_add hρ hρx hρ2 (fun i ↦ (hmass i).ne') z
  have hsum_le : ∑ i : ι, (∫ x in V i, ρ x) * ‖z i - massCentroid (V i) ρ‖ ^ 2 ≤ 0 := by linarith
  have hnonneg : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ (∫ x in V i, ρ x) * ‖z i - massCentroid (V i) ρ‖ ^ 2 :=
    fun i _ ↦ mul_nonneg (hmass i).le (sq_nonneg _)
  have hsum_eq : ∑ i : ι, (∫ x in V i, ρ x) * ‖z i - massCentroid (V i) ρ‖ ^ 2 = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg hnonneg)
  intro i
  have hterm : (∫ x in V i, ρ x) * ‖z i - massCentroid (V i) ρ‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq i (Finset.mem_univ i)
  have hsq : ‖z i - massCentroid (V i) ρ‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hterm).resolve_left (hmass i).ne'
  rw [isMassCentroid_iff]
  exact ⟨hρ i, hρx i, (hmass i).ne', sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))⟩

end HuygensSteiner

/-! ### Voronoi Partition Optimality and Lloyd Quantitative Descent (Sections 2.1–2.2) -/

private lemma integrableOn_finset_inf'_of_integrableOn {α ι : Type*} [MeasureSpace α]
    {t : Finset ι} (ht : t.Nonempty) {Ω : Set α} {f : ι → α → ℝ}
    (hf : ∀ i ∈ t, IntegrableOn (f i) Ω volume) :
    IntegrableOn (fun x ↦ t.inf' ht fun i ↦ f i x) Ω volume := by
  simpa only [← Finset.inf'_apply] using
    Finset.inf'_induction (p := fun h ↦ IntegrableOn h Ω volume) ht f
      (fun _ h₁ _ h₂ ↦ h₁.inf h₂) hf

private noncomputable def energyPointwiseInf {E ι : Type*} [NormedAddCommGroup E]
    [Fintype ι] [Nonempty ι] (ρ : E → ℝ) (z : ι → E) (x : E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : ι ↦ ρ x * ‖x - z j‖ ^ 2)

section PartitionAndLloyd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasureSpace E] [OpensMeasurableSpace E]

omit [OpensMeasurableSpace E] in
private lemma integrableOn_energyPointwiseInf {ι : Type*} [Fintype ι] [Nonempty ι]
    {Ω : Set E} {ρ : E → ℝ} (hρ : IntegrableOn ρ Ω volume)
    (hρx : IntegrableOn (fun x ↦ ρ x • x) Ω volume)
    (hρ2 : IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) Ω volume) (z : ι → E) :
    IntegrableOn (energyPointwiseInf ρ z) Ω volume :=
  integrableOn_finset_inf'_of_integrableOn Finset.univ_nonempty fun j _ ↦
    integrableOn_density_norm_sub_sq hρ hρx hρ2 (z j)

private lemma energyF_lexVoronoiRegion_eq_integral_inf_ae {ι : Type*} [Fintype ι] [Nonempty ι]
    [LinearOrder ι] {Ω : Set E} (hΩ : MeasurableSet Ω) {ρ : E → ℝ}
    (hρ_nn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ ρ x)
    (hρ : IntegrableOn ρ Ω volume)
    (hρx : IntegrableOn (fun x ↦ ρ x • x) Ω volume)
    (hρ2 : IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) Ω volume)
    (z : ι → E) :
    energyF ρ z (lexVoronoiRegion Ω z) =
      ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun j : ι ↦ ρ x * ‖x - z j‖ ^ 2) := by
  let g : E → ℝ := energyPointwiseInf ρ z
  have hg : IntegrableOn g Ω volume := integrableOn_energyPointwiseInf hρ hρx hρ2 z
  have hmeas : ∀ i : ι, MeasurableSet (lexVoronoiRegion Ω z i) :=
    measurableSet_lexVoronoiRegion hΩ z
  calc
    energyF ρ z (lexVoronoiRegion Ω z)
      = ∑ i : ι, ∫ x in lexVoronoiRegion Ω z i, ρ x * ‖x - z i‖ ^ 2 := energyF_eq_sum _ _ _
    _ = ∑ i : ι, ∫ x in lexVoronoiRegion Ω z i, g x := by
      refine Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_ae (hmeas i) ?_
      have hρ_i : ∀ᵐ x ∂(volume.restrict (lexVoronoiRegion Ω z i)), 0 ≤ ρ x :=
        ae_mono (Measure.restrict_mono (lexVoronoiRegion_subset Ω z i) le_rfl) hρ_nn
      rw [ae_restrict_iff' (hmeas i)] at hρ_i
      filter_upwards [hρ_i] with x hx_nn hx
      have hx' := mem_lexVoronoiRegion_iff.mp hx
      refine le_antisymm ?_ (Finset.inf'_le (fun j ↦ ρ x * ‖x - z j‖ ^ 2) (Finset.mem_univ i))
      refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ ?_
      have hdist : ‖x - z i‖ ≤ ‖x - z j‖ := by
        simpa only [dist_eq_norm] using hx'.2.1 j
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2) (hx_nn hx)
    _ = ∫ x in ⋃ i : ι, lexVoronoiRegion Ω z i, g x :=
      (integral_iUnion_fintype hmeas (pairwise_disjoint_lexVoronoiRegion Ω z) fun i ↦
        hg.mono_set (lexVoronoiRegion_subset Ω z i)).symm
    _ = ∫ x in Ω, g x := by rw [iUnion_lexVoronoiRegion Ω z]

private lemma energyF_lexVoronoiRegion_le_ae {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    {Ω : Set E} (hΩ : MeasurableSet Ω) {ρ : E → ℝ}
    (hρ_nn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ ρ x)
    (hρ : IntegrableOn ρ Ω volume)
    (hρx : IntegrableOn (fun x ↦ ρ x • x) Ω volume)
    (hρ2 : IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) Ω volume)
    (z : ι → E) {V : ι → Set E} (hV : IsTessellation Ω V)
    (hV_meas : ∀ i, MeasurableSet (V i)) :
    energyF ρ z (lexVoronoiRegion Ω z) ≤ energyF ρ z V := by
  let g : E → ℝ := energyPointwiseInf ρ z
  have hg : IntegrableOn g Ω volume := integrableOn_energyPointwiseInf hρ hρx hρ2 z
  calc
    energyF ρ z (lexVoronoiRegion Ω z) = ∫ x in Ω, g x :=
      energyF_lexVoronoiRegion_eq_integral_inf_ae hΩ hρ_nn hρ hρx hρ2 z
    _ = ∫ x in ⋃ i : ι, V i, g x := by rw [hV.iUnion_eq]
    _ = ∑ i : ι, ∫ x in V i, g x :=
      integral_iUnion_fintype hV_meas hV.pairwise_disjoint fun i ↦ hg.mono_set (hV.subset i)
    _ ≤ ∑ i : ι, ∫ x in V i, ρ x * ‖x - z i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ integral_mono
        (hg.mono_set (hV.subset i))
        ((integrableOn_density_norm_sub_sq hρ hρx hρ2 (z i)).mono_set (hV.subset i))
        fun x ↦ Finset.inf'_le (fun j ↦ ρ x * ‖x - z j‖ ^ 2) (Finset.mem_univ i)
    _ = energyF ρ z V := (energyF_eq_sum _ _ _).symm

/-- On `lexVoronoiRegion Ω z i` with nonnegative density `ρ` on `Ω`, `ρ x * ‖x - z i‖ ^ 2` attains
the pointwise minimum over all generators `z j`. -/
theorem energyF_lexVoronoiRegion_eq_integral_inf {ι : Type*} [Fintype ι] [Nonempty ι]
    [LinearOrder ι] {Ω : Set E} (hΩ : MeasurableSet Ω) {ρ : E → ℝ}
    (hρ_nn : ∀ x ∈ Ω, 0 ≤ ρ x)
    (hρ : IntegrableOn ρ Ω volume)
    (hρx : IntegrableOn (fun x ↦ ρ x • x) Ω volume)
    (hρ2 : IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) Ω volume)
    (z : ι → E) :
    energyF ρ z (lexVoronoiRegion Ω z) =
      ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun j : ι ↦ ρ x * ‖x - z j‖ ^ 2) :=
  energyF_lexVoronoiRegion_eq_integral_inf_ae hΩ (ae_restrict_of_forall_mem hΩ hρ_nn)
    hρ hρx hρ2 z

/-- **Voronoi partition optimality (Section 2.1)**: for any measurable tessellation `V` of `Ω` and
nonnegative density `ρ` on `Ω`, the lexicographic Voronoi tessellation minimizes `energyF ρ z`. -/
theorem energyF_lexVoronoiRegion_le {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    {Ω : Set E} (hΩ : MeasurableSet Ω) {ρ : E → ℝ}
    (hρ_nn : ∀ x ∈ Ω, 0 ≤ ρ x)
    (hρ : IntegrableOn ρ Ω volume)
    (hρx : IntegrableOn (fun x ↦ ρ x • x) Ω volume)
    (hρ2 : IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) Ω volume)
    (z : ι → E) {V : ι → Set E} (hV : IsTessellation Ω V)
    (hV_meas : ∀ i, MeasurableSet (V i)) :
    energyF ρ z (lexVoronoiRegion Ω z) ≤ energyF ρ z V :=
  energyF_lexVoronoiRegion_le_ae hΩ (ae_restrict_of_forall_mem hΩ hρ_nn)
    hρ hρx hρ2 z hV hV_meas

/-- **Voronoi optimality for $\mathcal{K}$ (Section 2.1, Eq. (3))**: for an injective generator
family in a finite-dimensional real inner product space, `energyK Ω ρ z ≤ energyF ρ z V` for every
measurable tessellation `V` of `Ω`. -/
theorem energyK_le_energyF [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {ι : Type*} [Fintype ι] [Nonempty ι]
    [LinearOrder ι] {Ω : Set E} (hΩ : MeasurableSet Ω) {ρ : E → ℝ}
    (hρ_nn : ∀ x ∈ Ω, 0 ≤ ρ x)
    (hρ : IntegrableOn ρ Ω volume)
    (hρx : IntegrableOn (fun x ↦ ρ x • x) Ω volume)
    (hρ2 : IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) Ω volume)
    {z : ι → E} (hz : Function.Injective z) {V : ι → Set E}
    (hV : IsTessellation Ω V) (hV_meas : ∀ i, MeasurableSet (V i)) :
    energyK Ω ρ z ≤ energyF ρ z V := by
  rw [energyK_eq_energyF_lexVoronoiRegion hz]
  exact energyF_lexVoronoiRegion_le hΩ hρ_nn hρ hρx hρ2 z hV hV_meas

omit [OpensMeasurableSpace E] in
private lemma volume_singleton_eq_zero [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [Nontrivial E] (p : E) :
    volume ({p} : Set E) = 0 := by
  let H : AffineSubspace ℝ E := AffineSubspace.mk' p ⊥
  have hsub : ({p} : Set E) ⊆ (H : Set E) := by
    intro x hx
    rw [mem_singleton_iff.mp hx]
    exact AffineSubspace.self_mem_mk' p ⊥
  have hH_ne : H ≠ ⊤ := by
    intro htop
    obtain ⟨q, hqp⟩ := exists_ne p
    have hq : q ∈ (H : Set E) := by rw [htop]; trivial
    change q -ᵥ p ∈ (⊥ : Submodule ℝ E) at hq
    rw [Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at hq
    exact hqp hq
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume H hH_ne)

omit [OpensMeasurableSpace E] in
private lemma nonempty_inter_support_sdiff_range [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [Nontrivial E]
    {ι : Type*} [Finite ι] {Ω : Set E} (hΩ : MeasurableSet Ω) (hΩ_pos : 0 < volume Ω)
    (z : ι → E) :
    ∃ p ∈ Ω \ Set.range z, ∀ ε > 0, 0 < volume (Ω ∩ Metric.ball p ε) := by
  have hrange_zero : volume (Set.range z) = 0 := by
    rw [Set.range_eq_iUnion]
    exact measure_iUnion_null fun i ↦ volume_singleton_eq_zero (z i)
  have hsdiff_pos : 0 < (volume.restrict Ω) (Ω \ Set.range z) := by
    rw [Measure.restrict_apply' hΩ, Set.inter_eq_left.mpr Set.sdiff_subset,
      measure_sdiff_null hrange_zero]
    exact hΩ_pos
  obtain ⟨p, hp_mem, hp_supp⟩ := Measure.nonempty_inter_support_of_pos hsdiff_pos
  refine ⟨p, hp_mem, fun ε hε ↦ ?_⟩
  have hball : 0 < (volume.restrict Ω) (Metric.ball p ε) :=
    (Measure.mem_support_iff_forall p).mp hp_supp (Metric.ball p ε) (Metric.ball_mem_nhds p hε)
  rwa [Measure.restrict_apply' hΩ, Set.inter_comm] at hball

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [OpensMeasurableSpace E] in
private lemma setIntegral_pos_of_ae_pos {S : Set E} (_hS : MeasurableSet S)
    (hS_pos : 0 < volume S) {f : E → ℝ} (hf_int : IntegrableOn f S volume)
    (hf_pos : ∀ᵐ x ∂(volume.restrict S), 0 < f x) :
    0 < ∫ x in S, f x := by
  have hf_nn : 0 ≤ᵐ[volume.restrict S] f := hf_pos.mono fun _ hx ↦ hx.le
  have hnn : 0 ≤ ∫ x in S, f x := integral_nonneg_of_ae hf_nn
  refine lt_of_le_of_ne hnn (Ne.symm fun hzero ↦ ?_)
  have hf0 : f =ᵐ[volume.restrict S] 0 := (integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp hzero
  have hfalse : ∀ᵐ x ∂(volume.restrict S), False := by
    filter_upwards [hf_pos, hf0] with x hx_pos hx0
    exact (hx0 ▸ hx_pos).false
  have hzeroS : volume S = 0 := by
    have := ae_iff.mp hfalse
    simpa [Measure.restrict_apply_univ] using this
  exact hS_pos.ne' hzeroS

private lemma massCentroid_mem_of_convex [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {Ω V : Set E} (hΩ_conv : Convex ℝ Ω)
    (hV_meas : MeasurableSet V) (hV_sub : V ⊆ Ω) {ρ : E → ℝ}
    (hρ : IntegrableOn ρ V volume) (hρx : IntegrableOn (fun x ↦ ρ x • x) V volume)
    (hρ_pos : ∀ᵐ x ∂(volume.restrict V), 0 < ρ x)
    (hmass : 0 < ∫ x in V, ρ x) :
    massCentroid V ρ ∈ Ω := by
  have hV_pos : 0 < volume V := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have hres : volume.restrict V = 0 := Measure.restrict_eq_zero.mpr h0
    have hint0 : (∫ x in V, ρ x) = 0 := by simp [hres]
    exact hmass.ne' hint0
  by_cases hE : Subsingleton E
  · have hV_ne : V.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hV_pos
    obtain ⟨x, hx⟩ := hV_ne
    rw [Subsingleton.elim (massCentroid V ρ) x]
    exact hV_sub hx
  · rw [not_subsingleton_iff_nontrivial] at hE
    have hΩ_pos : 0 < volume Ω := lt_of_lt_of_le hV_pos (measure_mono hV_sub)
    have hΩ_ne : Ω.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hΩ_pos
    have hspan : affineSpan ℝ Ω = ⊤ := by
      by_contra hne
      have h0 : volume (affineSpan ℝ Ω : Set E) = 0 :=
        Measure.addHaar_affineSubspace volume (affineSpan ℝ Ω) hne
      exact hΩ_pos.ne' (measure_mono_null (subset_affineSpan ℝ Ω) h0)
    have hΩ_int : (interior Ω).Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hΩ_ne.intrinsicInterior hΩ_conv
      rw [mem_intrinsicInterior] at hx₀
      obtain ⟨⟨x₀, hx₀s⟩, hx₀_int, rfl⟩ := hx₀
      rw [mem_interior] at hx₀_int
      obtain ⟨U, hU_sub, hU_open, hx₀U⟩ := hx₀_int
      rw [isOpen_induced_iff] at hU_open
      obtain ⟨W, hW_open, rfl⟩ := hU_open
      have hW_sub : W ⊆ Ω := by
        intro y hy
        have hy_span : y ∈ affineSpan ℝ Ω := by rw [hspan]; trivial
        exact hU_sub (show (⟨y, hy_span⟩ : affineSpan ℝ Ω) ∈ (↑) ⁻¹' W from hy)
      exact ⟨x₀, mem_interior.mpr ⟨W, hW_sub, hW_open, hx₀U⟩⟩
    set c := massCentroid V ρ
    by_contra hc_not_mem
    have hc_not_int : c ∉ interior Ω := fun h ↦ hc_not_mem (interior_subset h)
    obtain ⟨φ, hφ_ne, hφ_le⟩ :=
      geometric_hahn_banach_of_nonempty_interior_point hΩ_conv hc_not_int hΩ_int
    let H : AffineSubspace ℝ E := AffineSubspace.mk' c (LinearMap.ker φ.toLinearMap)
    have hH_ne : H ≠ ⊤ := by
      intro htop
      apply hφ_ne
      ext v
      have hv : c + v ∈ (H : Set E) := by rw [htop]; trivial
      change (c + v) -ᵥ c ∈ LinearMap.ker φ.toLinearMap at hv
      simpa [LinearMap.mem_ker, vsub_eq_sub] using hv
    have hH_zero : volume (H : Set E) = 0 := Measure.addHaar_affineSubspace volume H hH_ne
    let S : Set E := {x : E | φ x = φ c}
    have hS_sub : S ⊆ (H : Set E) := by
      intro x hx
      change x -ᵥ c ∈ LinearMap.ker φ.toLinearMap
      rw [LinearMap.mem_ker, vsub_eq_sub]
      change φ (x - c) = 0
      rw [map_sub, sub_eq_zero]
      exact hx
    have hS_meas : MeasurableSet S := (isClosed_eq φ.continuous continuous_const).measurableSet
    have hS_zero : volume S = 0 := measure_mono_null hS_sub hH_zero
    have hlt_ae : ∀ᵐ x ∂(volume.restrict V), φ x < φ c := by
      have hnotS : ∀ᵐ x ∂(volume.restrict V), x ∉ S := by
        rw [ae_iff]
        have h0 : volume (S ∩ V) = 0 := measure_mono_null Set.inter_subset_left hS_zero
        simpa [Measure.restrict_apply hS_meas] using h0
      have hmemV : ∀ᵐ x ∂(volume.restrict V), x ∈ V := ae_restrict_mem hV_meas
      filter_upwards [hnotS, hmemV] with x hxS hxV
      exact lt_of_le_of_ne (hφ_le x (hV_sub hxV)) hxS
    have hdiff_pos : ∀ᵐ x ∂(volume.restrict V), 0 < ρ x * (φ c - φ x) := by
      filter_upwards [hρ_pos, hlt_ae] with x hρx_pos hlt
      exact mul_pos hρx_pos (sub_pos.mpr hlt)
    have hφ_int : IntegrableOn (fun x ↦ ρ x * φ x) V volume := by
      have heq : (fun x ↦ ρ x * φ x) = fun x ↦ φ (ρ x • x) := by
        funext x; rw [map_smul, smul_eq_mul]
      rw [heq]
      exact φ.integrable_comp hρx
    have hdiff_int : IntegrableOn (fun x ↦ ρ x * (φ c - φ x)) V volume := by
      have heq : (fun x ↦ ρ x * (φ c - φ x)) = fun x ↦ φ c * ρ x - ρ x * φ x := by
        funext x; ring
      rw [heq]
      exact (hρ.const_mul (φ c)).sub hφ_int
    have hpos_int : 0 < ∫ x in V, ρ x * (φ c - φ x) :=
      setIntegral_pos_of_ae_pos hV_meas hV_pos hdiff_int hdiff_pos
    have hzero_int : (∫ x in V, ρ x * (φ c - φ x)) = 0 := by
      have heq : (fun x ↦ ρ x * (φ c - φ x)) = fun x ↦ φ c * ρ x - φ (ρ x • x) := by
        funext x; rw [map_smul, smul_eq_mul]; ring
      have hcomm : (∫ x in V, φ (ρ x • x)) = φ (∫ x in V, ρ x • x) :=
        φ.integral_comp_comm hρx
      rw [heq, integral_sub (hρ.const_mul (φ c)) (φ.integrable_comp hρx),
        integral_const_mul, hcomm, ← mass_smul_massCentroid hmass.ne',
        map_smul, smul_eq_mul, mul_comm, sub_self]
    exact hpos_int.ne' hzero_int

omit [OpensMeasurableSpace E] in
private lemma exists_smaller_energyF_of_replace [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [Nontrivial E]
    {ι : Type*} [Fintype ι] [Nonempty ι] {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hΩ_pos : 0 < volume Ω) {ρ : E → ℝ}
    (hρ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < ρ x)
    (hρ : IntegrableOn ρ Ω volume)
    (hρx : IntegrableOn (fun x ↦ ρ x • x) Ω volume)
    (hρ2 : IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) Ω volume)
    {z : ι → E} (hz_mem : ∀ i, z i ∈ Ω) {V : ι → Set E} (hV : IsTessellation Ω V)
    (hV_meas : ∀ i, MeasurableSet (V i)) (i j : ι) (hij : i ≠ j)
    (hrep : volume (V j) = 0 ∨ z i = z j) :
    ∃ (z' : ι → E) (V' : ι → Set E),
      (∀ k, z' k ∈ Ω) ∧ IsTessellation Ω V' ∧ (∀ k, MeasurableSet (V' k)) ∧
        energyF ρ z' V' < energyF ρ z V := by
  classical
  obtain ⟨p, hp_mem, hp_ball⟩ := nonempty_inter_support_sdiff_range hΩ hΩ_pos z
  have hpΩ : p ∈ Ω := hp_mem.1
  have hp_not_range : p ∉ Set.range z := hp_mem.2
  let r : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k : ι ↦ dist p (z k))
  have hr_pos : 0 < r := by
    rw [Finset.lt_inf'_iff]
    intro k _
    exact dist_pos.mpr fun h ↦ hp_not_range ⟨k, h.symm⟩
  let ε : ℝ := r / 3
  have hε_pos : 0 < ε := by positivity
  let B : Set E := Metric.ball p ε
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hΩB_pos : 0 < volume (Ω ∩ B) := hp_ball ε hε_pos
  have hdist_lt : ∀ x ∈ B, ∀ k : ι, ‖x - p‖ ^ 2 < ‖x - z k‖ ^ 2 := by
    intro x hx k
    have hxp : dist x p < ε := Metric.mem_ball.mp hx
    have hrk : r ≤ dist p (z k) := Finset.inf'_le (fun m ↦ dist p (z m)) (Finset.mem_univ k)
    have htr : dist p (z k) ≤ dist p x + dist x (z k) := dist_triangle p x (z k)
    have hxzk : 2 * ε < dist x (z k) := by
      have : dist p x = dist x p := dist_comm p x
      dsimp [ε] at *; linarith
    have h1 : ‖x - p‖ < ‖x - z k‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      linarith
    exact pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num)
  let z' : ι → E := Function.update z j p
  have hz'_mem : ∀ k, z' k ∈ Ω := by
    intro k
    by_cases hk : k = j
    · subst hk; simpa [z'] using hpΩ
    · simp [z', hk, hz_mem k]
  let V' : ι → Set E := fun k ↦
    if k = j then Ω ∩ B else if k = i then (V i ∪ V j) \ B else V k \ B
  have hV'_meas : ∀ k, MeasurableSet (V' k) := fun k ↦ by
    dsimp only [V']
    split_ifs
    · exact hΩ.inter hB_meas
    · exact ((hV_meas i).union (hV_meas j)).diff hB_meas
    · exact (hV_meas k).diff hB_meas
  have hV'_tess : IsTessellation Ω V' := by
    rw [isTessellation_iff]
    refine ⟨fun a b hab ↦ ?_, ?_⟩
    · dsimp only [Function.onFun, V']
      by_cases haj : a = j
      · by_cases hbj : b = j
        · exact absurd (haj.trans hbj.symm) hab
        · by_cases hbi : b = i
          · simp only [haj, hij, hbi, ↓reduceIte]
            exact (disjoint_sdiff_self_right : Disjoint B ((V i ∪ V j) \ B)).mono_left
              Set.inter_subset_right
          · simp only [haj, hbj, hbi, ↓reduceIte]
            exact (disjoint_sdiff_self_right : Disjoint B (V b \ B)).mono_left
              Set.inter_subset_right
      · by_cases hbj : b = j
        · by_cases hai : a = i
          · simp only [hij, hai, hbj, ↓reduceIte]
            exact (disjoint_sdiff_self_left : Disjoint ((V i ∪ V j) \ B) B).mono_right
              Set.inter_subset_right
          · simp only [haj, hai, hbj, ↓reduceIte]
            exact (disjoint_sdiff_self_left : Disjoint (V a \ B) B).mono_right
              Set.inter_subset_right
        · by_cases hai : a = i
          · by_cases hbi : b = i
            · exact absurd (hai.trans hbi.symm) hab
            · simp only [hij, hai, hbj, hbi, ↓reduceIte]
              refine (Set.disjoint_union_left.mpr ?_).mono_left Set.sdiff_subset
              exact ⟨(hV.disjoint (hai ▸ hab)).mono_right Set.sdiff_subset,
                (hV.disjoint (Ne.symm hbj)).mono_right Set.sdiff_subset⟩
          · by_cases hbi : b = i
            · simp only [haj, hai, hij, hbi, ↓reduceIte]
              refine (Set.disjoint_union_right.mpr ?_).mono_right Set.sdiff_subset
              exact ⟨(hV.disjoint (hbi ▸ hab)).mono_left Set.sdiff_subset,
                (hV.disjoint haj).mono_left Set.sdiff_subset⟩
            · simp only [haj, hai, hbj, hbi, ↓reduceIte]
              exact (hV.disjoint hab).mono Set.sdiff_subset Set.sdiff_subset
    · ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨k, hk⟩
        dsimp only [V'] at hk
        by_cases hkj : k = j
        · simp only [hkj, ↓reduceIte] at hk; exact hk.1
        · by_cases hki : k = i
          · simp only [hij, hki, ↓reduceIte] at hk
            exact hk.1.elim (fun h ↦ hV.subset i h) (fun h ↦ hV.subset j h)
          · simp only [hkj, hki, ↓reduceIte] at hk
            exact hV.subset k hk.1
      · intro hxΩ
        by_cases hxB : x ∈ B
        · exact ⟨j, by dsimp only [V']; simp [hxΩ, hxB]⟩
        · have hxU : x ∈ ⋃ k : ι, V k := by rwa [hV.iUnion_eq]
          obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
          by_cases hkj : k = j
          · exact ⟨i, by dsimp only [V']; simp [hij, hkj ▸ hxk, hxB]⟩
          · by_cases hki : k = i
            · exact ⟨i, by dsimp only [V']; simp [hij, hki ▸ hxk, hxB]⟩
            · exact ⟨k, by dsimp only [V']; simp [hkj, hki, hxk, hxB]⟩
  have hVk_split : ∀ k : ι,
      (∫ x in V k, ρ x * ‖x - z k‖ ^ 2) =
        (∫ x in V k \ B, ρ x * ‖x - z k‖ ^ 2) + ∫ x in V k ∩ B, ρ x * ‖x - z k‖ ^ 2 := by
    intro k
    have hint : IntegrableOn (fun x ↦ ρ x * ‖x - z k‖ ^ 2) (V k) volume :=
      (integrableOn_density_norm_sub_sq hρ hρx hρ2 (z k)).mono_set (hV.subset k)
    have hdisj : Disjoint (V k \ B) (V k ∩ B) :=
      (disjoint_sdiff_self_left : Disjoint (V k \ B) B).mono_right Set.inter_subset_right
    have hunion : (V k \ B) ∪ (V k ∩ B) = V k := Set.sdiff_union_inter (V k) B
    nth_rw 1 [← hunion] at hint ⊢
    exact setIntegral_union hdisj ((hV_meas k).inter hB_meas)
      (hint.mono_set Set.subset_union_left) (hint.mono_set Set.subset_union_right)
  have hΩB_eq : Ω ∩ B = ⋃ k : ι, (V k ∩ B) := by
    rw [← Set.iUnion_inter, hV.iUnion_eq]
  have hΩB_int : ∀ y : E, IntegrableOn (fun x ↦ ρ x * ‖x - y‖ ^ 2) (Ω ∩ B) volume := fun y ↦
    (integrableOn_density_norm_sub_sq hρ hρx hρ2 y).mono_set Set.inter_subset_left
  have hΩB_sum : ∀ y : E,
      (∫ x in Ω ∩ B, ρ x * ‖x - y‖ ^ 2) = ∑ k : ι, ∫ x in V k ∩ B, ρ x * ‖x - y‖ ^ 2 := by
    intro y
    have hdisj : Pairwise (Disjoint on fun k : ι ↦ V k ∩ B) := fun a b hab ↦
      (hV.disjoint hab).mono Set.inter_subset_left Set.inter_subset_left
    rw [hΩB_eq]
    exact integral_iUnion_fintype (fun k ↦ (hV_meas k).inter hB_meas) hdisj fun k ↦
      (hΩB_int y).mono_set (Set.inter_subset_inter_left B (hV.subset k))
  have hgain_pos : 0 < ∑ k : ι, ∫ x in V k ∩ B, ρ x * (‖x - z k‖ ^ 2 - ‖x - p‖ ^ 2) := by
    have hdiff_int : ∀ k : ι,
        IntegrableOn (fun x ↦ ρ x * (‖x - z k‖ ^ 2 - ‖x - p‖ ^ 2)) (V k ∩ B) volume := by
      intro k
      have heq : (fun x ↦ ρ x * (‖x - z k‖ ^ 2 - ‖x - p‖ ^ 2)) =
          fun x ↦ ρ x * ‖x - z k‖ ^ 2 - ρ x * ‖x - p‖ ^ 2 := by
        funext x; ring
      rw [heq]
      exact ((integrableOn_density_norm_sub_sq hρ hρx hρ2 (z k)).mono_set
        (Set.inter_subset_left.trans (hV.subset k))).sub
        ((integrableOn_density_norm_sub_sq hρ hρx hρ2 p).mono_set
          (Set.inter_subset_left.trans (hV.subset k)))
    have hdiff_ae_pos : ∀ k : ι,
        ∀ᵐ x ∂(volume.restrict (V k ∩ B)), 0 < ρ x * (‖x - z k‖ ^ 2 - ‖x - p‖ ^ 2) := by
      intro k
      have hρ_k : ∀ᵐ x ∂(volume.restrict (V k ∩ B)), 0 < ρ x :=
        ae_mono (Measure.restrict_mono (Set.inter_subset_left.trans (hV.subset k)) le_rfl) hρ_pos
      have hB_k : ∀ᵐ x ∂(volume.restrict (V k ∩ B)), x ∈ B := by
        filter_upwards [ae_restrict_mem ((hV_meas k).inter hB_meas)] with x hx
        exact hx.2
      filter_upwards [hρ_k, hB_k] with x hρx_pos hxB
      exact mul_pos hρx_pos (sub_pos.mpr (hdist_lt x hxB k))
    have hterm_nn : ∀ k : ι,
        0 ≤ ∫ x in V k ∩ B, ρ x * (‖x - z k‖ ^ 2 - ‖x - p‖ ^ 2) := fun k ↦
      integral_nonneg_of_ae ((hdiff_ae_pos k).mono fun _ h ↦ h.le)
    have hex : ∃ k₀ : ι, 0 < volume (V k₀ ∩ B) := by
      by_contra hnone
      push Not at hnone
      have h0 : volume (Ω ∩ B) = 0 := by
        rw [hΩB_eq]
        exact measure_iUnion_null fun k ↦ le_antisymm (hnone k) bot_le
      exact hΩB_pos.ne' h0
    obtain ⟨k₀, hk₀⟩ := hex
    have hk₀_pos : 0 < ∫ x in V k₀ ∩ B, ρ x * (‖x - z k₀‖ ^ 2 - ‖x - p‖ ^ 2) :=
      setIntegral_pos_of_ae_pos ((hV_meas k₀).inter hB_meas) hk₀ (hdiff_int k₀) (hdiff_ae_pos k₀)
    exact lt_of_lt_of_le hk₀_pos
      (Finset.single_le_sum (fun k _ ↦ hterm_nn k) (Finset.mem_univ k₀))
  have hgain_eq :
      (∑ k : ι, ∫ x in V k ∩ B, ρ x * ‖x - z k‖ ^ 2) -
          (∑ k : ι, ∫ x in V k ∩ B, ρ x * ‖x - p‖ ^ 2) =
        ∑ k : ι, ∫ x in V k ∩ B, ρ x * (‖x - z k‖ ^ 2 - ‖x - p‖ ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 := (integrableOn_density_norm_sub_sq hρ hρx hρ2 (z k)).mono_set
      ((Set.inter_subset_left (t := B)).trans (hV.subset k))
    have h2 := (integrableOn_density_norm_sub_sq hρ hρx hρ2 p).mono_set
      ((Set.inter_subset_left (t := B)).trans (hV.subset k))
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun ((hV_meas k).inter hB_meas) fun x _ ↦ by ring
  have hV'i_eq :
      (∫ x in V' i, ρ x * ‖x - z' i‖ ^ 2) =
        (∫ x in V i \ B, ρ x * ‖x - z i‖ ^ 2) + ∫ x in V j \ B, ρ x * ‖x - z j‖ ^ 2 := by
    have hz'i : z' i = z i := by simp [z', hij]
    have hVi_eq : V' i = (V i \ B) ∪ (V j \ B) := by
      simp only [V', hij, ↓reduceIte]
      exact Set.union_sdiff_distrib
    have hdisj : Disjoint (V i \ B) (V j \ B) :=
      (hV.disjoint hij).mono Set.sdiff_subset Set.sdiff_subset
    have hint_i : IntegrableOn (fun x ↦ ρ x * ‖x - z i‖ ^ 2) (V i \ B) volume :=
      (integrableOn_density_norm_sub_sq hρ hρx hρ2 (z i)).mono_set
        (Set.sdiff_subset.trans (hV.subset i))
    have hint_j : IntegrableOn (fun x ↦ ρ x * ‖x - z i‖ ^ 2) (V j \ B) volume :=
      (integrableOn_density_norm_sub_sq hρ hρx hρ2 (z i)).mono_set
        (Set.sdiff_subset.trans (hV.subset j))
    rw [hz'i, hVi_eq, setIntegral_union hdisj ((hV_meas j).diff hB_meas) hint_i hint_j]
    rcases hrep with hVj0 | hzij
    · have hsub0 : volume (V j \ B) = 0 := measure_mono_null Set.sdiff_subset hVj0
      simp [Measure.restrict_eq_zero.mpr hsub0]
    · rw [hzij]
  have hdiff_energy : energyF ρ z V - energyF ρ z' V' =
      ∑ k : ι, ∫ x in V k ∩ B, ρ x * (‖x - z k‖ ^ 2 - ‖x - p‖ ^ 2) := by
    have hFz : energyF ρ z V =
        (∑ k : ι, ∫ x in V k \ B, ρ x * ‖x - z k‖ ^ 2) +
          ∑ k : ι, ∫ x in V k ∩ B, ρ x * ‖x - z k‖ ^ 2 := by
      rw [energyF_eq_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hVk_split k
    have hsum_sdiff :
        (∑ k : ι, ∫ x in V k \ B, ρ x * ‖x - z k‖ ^ 2) =
          (∫ x in V' i, ρ x * ‖x - z' i‖ ^ 2) +
            ∑ k ∈ (Finset.univ.erase j).erase i, ∫ x in V k \ B, ρ x * ‖x - z k‖ ^ 2 := by
      have hmem_i : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ hmem_i, hV'i_eq]
      ring
    have hFz' : energyF ρ z' V' =
        (∑ k : ι, ∫ x in V k \ B, ρ x * ‖x - z k‖ ^ 2) +
          ∑ k : ι, ∫ x in V k ∩ B, ρ x * ‖x - p‖ ^ 2 := by
      have hmem_i : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      rw [energyF_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ hmem_i]
      have hV'j : (∫ x in V' j, ρ x * ‖x - z' j‖ ^ 2) =
          ∑ k : ι, ∫ x in V k ∩ B, ρ x * ‖x - p‖ ^ 2 := by
        have hz'j : z' j = p := by simp [z']
        have hVj_set : V' j = Ω ∩ B := by simp [V']
        rw [hz'j, hVj_set, hΩB_sum p]
      have hrest :
          (∑ k ∈ (Finset.univ.erase j).erase i, ∫ x in V' k, ρ x * ‖x - z' k‖ ^ 2) =
            ∑ k ∈ (Finset.univ.erase j).erase i, ∫ x in V k \ B, ρ x * ‖x - z k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [V', z', hkj, hki]
      rw [hV'j, hrest, hsum_sdiff]
      ring
    rw [hFz, hFz', ← hgain_eq]
    ring
  exact ⟨z', V', hz'_mem, hV'_tess, hV'_meas, by linarith⟩

omit [OpensMeasurableSpace E] in
private lemma exists_injective_of_energyF [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [Nontrivial E]
    {ι : Type*} [Fintype ι] [LinearOrder ι] {Ω : Set E}
    (hΩ_pos : 0 < volume Ω) {ρ : E → ℝ}
    (hρ : IntegrableOn ρ Ω volume)
    (hρx : IntegrableOn (fun x ↦ ρ x • x) Ω volume)
    (hρ2 : IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) Ω volume)
    (z' : ι → E) (hz'_mem : ∀ i, z' i ∈ Ω) (V' : ι → Set E) (hV' : IsTessellation Ω V')
    (hV'_meas : ∀ i, MeasurableSet (V' i)) :
    ∃ (z'' : ι → E) (V'' : ι → Set E),
      (∀ i, z'' i ∈ Ω) ∧ Function.Injective z'' ∧ IsTessellation Ω V'' ∧
        (∀ i, MeasurableSet (V'' i)) ∧ energyF ρ z'' V'' = energyF ρ z' V' := by
  classical
  have hrange_zero : volume (Set.range z') = 0 := by
    rw [Set.range_eq_iUnion]
    exact measure_iUnion_null fun i ↦ volume_singleton_eq_zero (z' i)
  have hinf : (Ω \ Set.range z').Infinite := by
    intro hfin
    have h0 : volume (Ω \ Set.range z') = 0 := by
      rw [← Set.biUnion_of_singleton (Ω \ Set.range z')]
      exact (measure_biUnion_null_iff hfin.countable).mpr fun x _ ↦ volume_singleton_eq_zero x
    have heq : volume (Ω \ Set.range z') = volume Ω := measure_sdiff_null hrange_zero
    exact hΩ_pos.ne' (heq ▸ h0)
  let emb : ℕ ↪ ↥(Ω \ Set.range z') := hinf.natEmbedding
  let f : ι → E := fun i ↦ (emb (Fintype.equivFin ι i).1 : E)
  have hf_mem : ∀ i, f i ∈ Ω \ Set.range z' := fun i ↦ (emb (Fintype.equivFin ι i).1).2
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h1 : (Fintype.equivFin ι a).1 = (Fintype.equivFin ι b).1 :=
      emb.injective (Subtype.ext hab)
    exact (Fintype.equivFin ι).injective (Fin.ext h1)
  let rep : ι → Prop := fun i ↦ ∀ j < i, z' j ≠ z' i
  let fiber : ι → Finset ι := fun i ↦ Finset.univ.filter fun j ↦ z' j = z' i
  have hfiber_ne : ∀ i, (fiber i).Nonempty := fun i ↦
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  let first : ι → ι := fun i ↦ (fiber i).min' (hfiber_ne i)
  have hfirst_eq : ∀ i, z' (first i) = z' i := fun i ↦
    (Finset.mem_filter.mp (Finset.min'_mem (fiber i) (hfiber_ne i))).2
  have hfirst_rep : ∀ i, rep (first i) := by
    intro i j hj heq
    have hj_mem : j ∈ fiber i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.trans (hfirst_eq i)⟩
    exact not_le_of_gt hj (Finset.min'_le (fiber i) j hj_mem)
  let z'' : ι → E := fun i ↦ if rep i then z' i else f i
  let V'' : ι → Set E := fun i ↦ if rep i then ⋃ j ∈ fiber i, V' j else ∅
  have hz''_mem : ∀ i, z'' i ∈ Ω := fun i ↦ by
    by_cases hi : rep i <;> simp [z'', hi, hz'_mem, (hf_mem i).1]
  have hz''_inj : Function.Injective z'' := by
    intro a b hab
    by_cases ha : rep a <;> by_cases hb : rep b <;> simp only [z'', ha, hb, ↓reduceIte] at hab
    · rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (hb a hlt)
      · rfl
      · exact absurd hab.symm (ha b hgt)
    · exact absurd ⟨a, hab⟩ (hf_mem b).2
    · exact absurd ⟨b, hab.symm⟩ (hf_mem a).2
    · exact hf_inj hab
  have hV''_meas : ∀ i, MeasurableSet (V'' i) := fun i ↦ by
    by_cases hi : rep i
    · simp only [V'', hi, ↓reduceIte]
      exact Finset.measurableSet_biUnion _ fun j _ ↦ hV'_meas j
    · simp [V'', hi]
  have hV''_tess : IsTessellation Ω V'' := by
    rw [isTessellation_iff]
    refine ⟨fun a b hab ↦ ?_, ?_⟩
    · dsimp only [Function.onFun]
      by_cases ha : rep a <;> by_cases hb : rep b
      · simp only [V'', ha, hb, ↓reduceIte]
        refine Set.disjoint_iUnion₂_left.mpr fun ja hja ↦ Set.disjoint_iUnion₂_right.mpr
          fun jb hjb ↦ ?_
        have hja' : z' ja = z' a := (Finset.mem_filter.mp hja).2
        have hjb' : z' jb = z' b := (Finset.mem_filter.mp hjb).2
        have hne : ja ≠ jb := by
          intro heq; subst heq
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact hb a hlt (hja'.symm.trans hjb')
          · exact hab rfl
          · exact ha b hgt (hjb'.symm.trans hja')
        exact hV'.disjoint hne
      · simp [V'', ha, hb]
      · simp [V'', ha, hb]
      · simp [V'', ha, hb]
    · ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        by_cases hri : rep i
        · simp only [V'', hri, ↓reduceIte, Set.mem_iUnion, exists_prop] at hi
          obtain ⟨j, _, hxj⟩ := hi
          exact hV'.subset j hxj
        · simp [V'', hri] at hi
      · intro hxΩ
        have hxU : x ∈ ⋃ j : ι, V' j := by rwa [hV'.iUnion_eq]
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxU
        refine ⟨first j, ?_⟩
        simp only [V'', hfirst_rep j, ↓reduceIte, Set.mem_iUnion, exists_prop]
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hfirst_eq j).symm⟩, hxj⟩
  have henergy : energyF ρ z'' V'' = energyF ρ z' V' := by
    rw [energyF_eq_sum, energyF_eq_sum]
    have hV''_term : ∀ i : ι,
        (∫ x in V'' i, ρ x * ‖x - z'' i‖ ^ 2) =
          if rep i then ∑ j ∈ fiber i, ∫ x in V' j, ρ x * ‖x - z' j‖ ^ 2 else 0 := by
      intro i
      by_cases hi : rep i
      · simp only [V'', z'', hi, ↓reduceIte]
        have hdisj : (fiber i : Set ι).PairwiseDisjoint V' := fun a _ b _ hab ↦ hV'.disjoint hab
        rw [integral_biUnion_finset (fiber i) (fun j _ ↦ hV'_meas j) hdisj]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [(Finset.mem_filter.mp hj).2]
        · intro j _
          exact (integrableOn_density_norm_sub_sq hρ hρx hρ2 (z' i)).mono_set (hV'.subset j)
      · simp [V'', hi]
    simp_rw [hV''_term]
    rw [← Finset.sum_filter (p := rep)]
    have hfiber_sum :
        (∑ j : ι, ∫ x in V' j, ρ x * ‖x - z' j‖ ^ 2) =
          ∑ i ∈ Finset.univ.filter rep,
            ∑ j ∈ fiber i, ∫ x in V' j, ρ x * ‖x - z' j‖ ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := first)
        (t := Finset.univ.filter rep) (s := Finset.univ)]
      · refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr (by
          ext j
          simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hfj
            rw [← hfirst_eq j, hfj]
          · intro hzj
            have hri : rep i := (Finset.mem_filter.mp hi).2
            have h1 : z' (first j) = z' i := (hfirst_eq j).trans hzj
            rcases lt_trichotomy (first j) i with hlt | heq | hgt
            · exact absurd h1 (hri (first j) hlt)
            · exact heq
            · exact absurd h1.symm ((hfirst_rep j) i hgt)) fun _ _ ↦ rfl
      · intro j _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfirst_rep j⟩
    exact hfiber_sum.symm
  exact ⟨z'', V'', hz''_mem, hz''_inj, hV''_tess, hV''_meas, henergy⟩

omit [OpensMeasurableSpace E] in
/-- **Minimizers of $\mathcal{F}$ satisfy the CVT conditions and minimize $\mathcal{K}$
(Section 2.1, Du–Faber–Gunzburger Prop. 3.1)**: on a convex measurable region `Ω` of positive
measure in a nontrivial finite-dimensional space with a.e. strictly positive density `ρ`, if
`(z, V)` with `z i ∈ Ω` minimizes `energyF` over all generator tuples in `Ω` and measurable
tessellations of `Ω`, then `z` is injective, each `z i` is the mass centroid of `V i`, each `V i`
agrees a.e. with `openVoronoiRegion Ω z i`, `IsCVT Ω ρ z` holds, `energyF ρ z V = energyK Ω ρ z`,
and `z` minimizes `energyK` over all injective generator tuples in `Ω`. -/
theorem minimizer_energyF_properties [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [Nontrivial E]
    {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι] {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hΩ_pos : 0 < volume Ω) (hΩ_conv : Convex ℝ Ω) {ρ : E → ℝ}
    (hρ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < ρ x)
    (hρ : IntegrableOn ρ Ω volume)
    (hρx : IntegrableOn (fun x ↦ ρ x • x) Ω volume)
    (hρ2 : IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) Ω volume)
    {z : ι → E} (hz_mem : ∀ i, z i ∈ Ω) {V : ι → Set E} (hV : IsTessellation Ω V)
    (hV_meas : ∀ i, MeasurableSet (V i))
    (hmin : ∀ (z' : ι → E) (V' : ι → Set E), (∀ i, z' i ∈ Ω) →
      IsTessellation Ω V' → (∀ i, MeasurableSet (V' i)) → energyF ρ z V ≤ energyF ρ z' V') :
    Function.Injective z ∧
      (∀ i, IsMassCentroid (V i) ρ (z i)) ∧
      (∀ i, V i =ᵐ[volume] openVoronoiRegion Ω z i) ∧
      IsCVT Ω ρ z ∧
      energyF ρ z V = energyK Ω ρ z ∧
      (∀ z' : ι → E, (∀ i, z' i ∈ Ω) → Function.Injective z' →
        energyK Ω ρ z ≤ energyK Ω ρ z') := by
  have hρ_nn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ ρ x := hρ_pos.mono fun _ hx ↦ hx.le
  have hvol_pos : ∀ j : ι, 0 < volume (V j) := by
    intro j
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    by_cases hcard : ∃ i : ι, i ≠ j
    · obtain ⟨i, hij⟩ := hcard
      obtain ⟨z', V', hz', hV't, hV'm, hlt⟩ := exists_smaller_energyF_of_replace hΩ hΩ_pos hρ_pos
        hρ hρx hρ2 hz_mem hV hV_meas i j hij (Or.inl h0)
      exact (not_lt_of_ge (hmin z' V' hz' hV't hV'm)) hlt
    · push Not at hcard
      have hVj_eq : V j = Ω := by
        rw [← hV.iUnion_eq]
        ext x
        rw [Set.mem_iUnion]
        exact ⟨fun hx ↦ ⟨j, hx⟩, fun ⟨k, hk⟩ ↦ hcard k ▸ hk⟩
      exact hΩ_pos.ne' (hVj_eq ▸ h0)
  have hmass : ∀ i : ι, 0 < ∫ x in V i, ρ x := fun i ↦
    setIntegral_pos_of_ae_pos (hV_meas i) (hvol_pos i) (hρ.mono_set (hV.subset i))
      (ae_mono (Measure.restrict_mono (hV.subset i) le_rfl) hρ_pos)
  have hz_inj : Function.Injective z := by
    intro i j hij
    by_contra hne
    obtain ⟨z', V', hz', hV't, hV'm, hlt⟩ := exists_smaller_energyF_of_replace hΩ hΩ_pos hρ_pos
      hρ hρx hρ2 hz_mem hV hV_meas i j hne (Or.inr hij)
    exact (not_lt_of_ge (hmin z' V' hz' hV't hV'm)) hlt
  have hcent_mem : ∀ i : ι, massCentroid (V i) ρ ∈ Ω := fun i ↦
    massCentroid_mem_of_convex hΩ_conv (hV_meas i) (hV.subset i) (hρ.mono_set (hV.subset i))
      (hρx.mono_set (hV.subset i)) (ae_mono (Measure.restrict_mono (hV.subset i) le_rfl) hρ_pos)
      (hmass i)
  have hcent : ∀ i, IsMassCentroid (V i) ρ (z i) :=
    isMassCentroid_of_energyF_le_massCentroid
      (fun i ↦ hρ.mono_set (hV.subset i))
      (fun i ↦ hρx.mono_set (hV.subset i))
      (fun i ↦ hρ2.mono_set (hV.subset i))
      hmass
      (hmin (fun i ↦ massCentroid (V i) ρ) V hcent_mem hV hV_meas)
  have hEq_lex : energyF ρ z V = energyF ρ z (lexVoronoiRegion Ω z) :=
    le_antisymm
      (hmin z (lexVoronoiRegion Ω z) hz_mem (isTessellation_lexVoronoiRegion Ω z)
        (measurableSet_lexVoronoiRegion hΩ z))
      (energyF_lexVoronoiRegion_le_ae hΩ hρ_nn hρ hρx hρ2 z hV hV_meas)
  have hV_sub_closed : ∀ i : ι, V i ≤ᵐ[volume] closedVoronoiRegion Ω z i := by
    intro i
    let g : E → ℝ := energyPointwiseInf ρ z
    have hg : IntegrableOn g Ω volume := integrableOn_energyPointwiseInf hρ hρx hρ2 z
    have hsum_eq :
        ∑ k : ι, ∫ x in V k, (ρ x * ‖x - z k‖ ^ 2 - g x) = 0 := by
      have hg_sum : ∑ k : ι, ∫ x in V k, g x = energyF ρ z (lexVoronoiRegion Ω z) := by
        rw [← integral_iUnion_fintype hV_meas hV.pairwise_disjoint
            (fun k ↦ hg.mono_set (hV.subset k)),
          hV.iUnion_eq]
        dsimp only [g, energyPointwiseInf]
        rw [← energyF_lexVoronoiRegion_eq_integral_inf_ae hΩ hρ_nn hρ hρx hρ2 z]
      rw [← hEq_lex, energyF_eq_sum] at hg_sum
      rw [Finset.sum_congr rfl fun k _ ↦ integral_sub
        ((integrableOn_density_norm_sub_sq hρ hρx hρ2 (z k)).mono_set (hV.subset k))
        (hg.mono_set (hV.subset k))]
      rw [Finset.sum_sub_distrib, hg_sum, sub_self]
    have hterm_nn : ∀ k ∈ (Finset.univ : Finset ι),
        0 ≤ ∫ x in V k, (ρ x * ‖x - z k‖ ^ 2 - g x) := fun k _ ↦
      setIntegral_nonneg (hV_meas k) fun x _ ↦
        sub_nonneg.mpr (Finset.inf'_le (fun j ↦ ρ x * ‖x - z j‖ ^ 2) (Finset.mem_univ k))
    have hzero_i : (∫ x in V i, (ρ x * ‖x - z i‖ ^ 2 - g x)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_eq i (Finset.mem_univ i)
    have hint_diff : IntegrableOn (fun x ↦ ρ x * ‖x - z i‖ ^ 2 - g x) (V i) volume :=
      ((integrableOn_density_norm_sub_sq hρ hρx hρ2 (z i)).mono_set (hV.subset i)).sub
        (hg.mono_set (hV.subset i))
    have hae0 : (fun x ↦ ρ x * ‖x - z i‖ ^ 2 - g x) =ᵐ[volume.restrict (V i)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦
        sub_nonneg.mpr (Finset.inf'_le (fun j ↦ ρ x * ‖x - z j‖ ^ 2) (Finset.mem_univ i)))
        hint_diff).mp hzero_i
    have hρ_i : ∀ᵐ x ∂(volume.restrict (V i)), 0 < ρ x :=
      ae_mono (Measure.restrict_mono (hV.subset i) le_rfl) hρ_pos
    have hmem_i : ∀ᵐ x ∂(volume.restrict (V i)), x ∈ V i := ae_restrict_mem (hV_meas i)
    have hmem_closed : ∀ᵐ x ∂(volume.restrict (V i)), x ∈ closedVoronoiRegion Ω z i := by
      filter_upwards [hae0, hρ_i, hmem_i] with x hx0 hρx_pos hxV
      have hgx : ρ x * ‖x - z i‖ ^ 2 = g x := sub_eq_zero.mp hx0
      refine mem_closedVoronoiRegion_iff.mpr ⟨hV.subset i hxV, fun j ↦ ?_⟩
      have hle : ρ x * ‖x - z i‖ ^ 2 ≤ ρ x * ‖x - z j‖ ^ 2 := by
        rw [hgx]
        exact Finset.inf'_le (fun m ↦ ρ x * ‖x - z m‖ ^ 2) (Finset.mem_univ j)
      have hsq : ‖x - z i‖ ^ 2 ≤ ‖x - z j‖ ^ 2 := (mul_le_mul_iff_right₀ hρx_pos).mp hle
      have hnorm : ‖x - z i‖ ≤ ‖x - z j‖ := by
        nlinarith [norm_nonneg (x - z i), norm_nonneg (x - z j)]
      simpa only [dist_eq_norm] using hnorm
    have hsdiff : volume (V i \ closedVoronoiRegion Ω z i) = 0 := by
      have h0 : (volume.restrict (V i)) (closedVoronoiRegion Ω z i)ᶜ = 0 := ae_iff.mp hmem_closed
      rw [Measure.restrict_apply (measurableSet_closedVoronoiRegion hΩ z i).compl,
        Set.inter_comm, ← Set.sdiff_eq] at h0
      exact h0
    exact ae_subset.mpr hsdiff
  have hV_ae_open : ∀ i : ι, V i =ᵐ[volume] openVoronoiRegion Ω z i := by
    intro i
    have h1 : V i ≤ᵐ[volume] openVoronoiRegion Ω z i :=
      (hV_sub_closed i).trans (openVoronoiRegion_ae_eq_closedVoronoiRegion Ω hz_inj i).symm.subset
    have h2 : openVoronoiRegion Ω z i ≤ᵐ[volume] V i := by
      have hdiff_sub : openVoronoiRegion Ω z i \ V i ⊆
          ⋃ (j : ι) (_ : j ≠ i), (V j \ closedVoronoiRegion Ω z j) := by
        intro x ⟨hx_open, hx_notV⟩
        have hxU : x ∈ ⋃ j : ι, V j := by
          rw [hV.iUnion_eq]; exact openVoronoiRegion_subset Ω z i hx_open
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxU
        have hji : j ≠ i := fun heq ↦ hx_notV (heq ▸ hxj)
        refine Set.mem_iUnion₂.mpr ⟨j, hji, hxj, fun hx_cl ↦ ?_⟩
        exact not_le_of_gt ((mem_openVoronoiRegion_iff.mp hx_open).2 j hji)
          ((mem_closedVoronoiRegion_iff.mp hx_cl).2 i)
      have hnull : volume (openVoronoiRegion Ω z i \ V i) = 0 := by
        refine measure_mono_null hdiff_sub ?_
        refine measure_iUnion_null fun j ↦ measure_iUnion_null fun _ ↦ ?_
        exact ae_subset.mp (hV_sub_closed j)
      exact ae_subset.mpr hnull
    exact h1.antisymm h2
  have hcvt : IsCVT Ω ρ z := isCVT_iff.mpr fun i ↦
    (isMassCentroid_congr_set (hV_ae_open i)).mp (hcent i)
  have hEq_K : energyF ρ z V = energyK Ω ρ z := by
    rw [hEq_lex, energyK_eq_energyF_lexVoronoiRegion hz_inj]
  refine ⟨hz_inj, hcent, hV_ae_open, hcvt, hEq_K, fun z' hz'_mem hz'_inj ↦ ?_⟩
  rw [← hEq_K, energyK_eq_energyF_lexVoronoiRegion hz'_inj]
  exact hmin z' (lexVoronoiRegion Ω z') hz'_mem (isTessellation_lexVoronoiRegion Ω z')
    (measurableSet_lexVoronoiRegion hΩ z')

omit [OpensMeasurableSpace E] in
/-- **Converse of Du–Faber–Gunzburger Prop. 3.1 (Section 2.1)**: on a convex measurable region
`Ω` of positive measure in a nontrivial finite-dimensional space with a.e. strictly positive
density `ρ`, if `z` is an injective minimizer of `energyK` over injective generator tuples in `Ω`,
then `(z, lexVoronoiRegion Ω z)` (and `(z, openVoronoiRegion Ω z)`) minimizes `energyF` over all
generator tuples in `Ω` and measurable tessellations of `Ω`, and `IsCVT Ω ρ z` holds. -/
theorem minimizer_energyK_implies_minimizer_energyF [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [Nontrivial E]
    {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι] {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hΩ_pos : 0 < volume Ω) (hΩ_conv : Convex ℝ Ω) {ρ : E → ℝ}
    (hρ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < ρ x)
    (hρ : IntegrableOn ρ Ω volume)
    (hρx : IntegrableOn (fun x ↦ ρ x • x) Ω volume)
    (hρ2 : IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) Ω volume)
    {z : ι → E} (hz_mem : ∀ i, z i ∈ Ω) (hz_inj : Function.Injective z)
    (hminK : ∀ z' : ι → E, (∀ i, z' i ∈ Ω) → Function.Injective z' →
      energyK Ω ρ z ≤ energyK Ω ρ z') :
    (∀ (z' : ι → E) (V' : ι → Set E), (∀ i, z' i ∈ Ω) →
      IsTessellation Ω V' → (∀ i, MeasurableSet (V' i)) →
        energyF ρ z (lexVoronoiRegion Ω z) ≤ energyF ρ z' V') ∧
      (∀ (z' : ι → E) (V' : ι → Set E), (∀ i, z' i ∈ Ω) →
        IsTessellation Ω V' → (∀ i, MeasurableSet (V' i)) →
          energyF ρ z (openVoronoiRegion Ω z) ≤ energyF ρ z' V') ∧
      IsCVT Ω ρ z := by
  have hρ_nn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ ρ x := hρ_pos.mono fun _ hx ↦ hx.le
  have hminF_lex : ∀ (z' : ι → E) (V' : ι → Set E), (∀ i, z' i ∈ Ω) →
      IsTessellation Ω V' → (∀ i, MeasurableSet (V' i)) →
        energyF ρ z (lexVoronoiRegion Ω z) ≤ energyF ρ z' V' := by
    intro z' V' hz'_mem hV' hV'_meas
    obtain ⟨z'', V'', hz'', hz''_inj, hV''_tess, hV''_meas, hF_eq⟩ :=
      exists_injective_of_energyF hΩ_pos hρ hρx hρ2 z' hz'_mem V' hV' hV'_meas
    calc
      energyF ρ z (lexVoronoiRegion Ω z)
        = energyK Ω ρ z := (energyK_eq_energyF_lexVoronoiRegion hz_inj).symm
      _ ≤ energyK Ω ρ z'' := hminK z'' hz'' hz''_inj
      _ = energyF ρ z'' (lexVoronoiRegion Ω z'') := energyK_eq_energyF_lexVoronoiRegion hz''_inj
      _ ≤ energyF ρ z'' V'' :=
        energyF_lexVoronoiRegion_le_ae hΩ hρ_nn hρ hρx hρ2 z'' hV''_tess hV''_meas
      _ = energyF ρ z' V' := hF_eq
  have hminF_open : ∀ (z' : ι → E) (V' : ι → Set E), (∀ i, z' i ∈ Ω) →
      IsTessellation Ω V' → (∀ i, MeasurableSet (V' i)) →
        energyF ρ z (openVoronoiRegion Ω z) ≤ energyF ρ z' V' := by
    intro z' V' hz'_mem hV' hV'_meas
    rw [← energyK_eq_energyF, energyK_eq_energyF_lexVoronoiRegion hz_inj]
    exact hminF_lex z' V' hz'_mem hV' hV'_meas
  have hprop := minimizer_energyF_properties hΩ hΩ_pos hΩ_conv hρ_pos hρ hρx hρ2 hz_mem
    (isTessellation_lexVoronoiRegion Ω z) (measurableSet_lexVoronoiRegion hΩ z) hminF_lex
  exact ⟨hminF_lex, hminF_open, hprop.2.2.2.1⟩

omit [OpensMeasurableSpace E] in
/-- **Equivalence of minimizers of $\mathcal{F}$ and $\mathcal{K}$ (Section 2.1,
Du–Faber–Gunzburger Prop. 3.1)**: on a convex measurable region `Ω` of positive measure in a
nontrivial finite-dimensional space with a.e. strictly positive density `ρ`, a generator tuple `z`
in `Ω` extends to a minimizer `(z, V)` of `energyF` over all generator tuples in `Ω` and measurable
tessellations of `Ω` if and only if `z` is injective and minimizes `energyK` over all injective
generator tuples in `Ω`. -/
theorem minimizer_energyF_iff_minimizer_energyK [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [Nontrivial E]
    {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι] {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hΩ_pos : 0 < volume Ω) (hΩ_conv : Convex ℝ Ω) {ρ : E → ℝ}
    (hρ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < ρ x)
    (hρ : IntegrableOn ρ Ω volume)
    (hρx : IntegrableOn (fun x ↦ ρ x • x) Ω volume)
    (hρ2 : IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) Ω volume)
    {z : ι → E} (hz_mem : ∀ i, z i ∈ Ω) :
    (∃ V : ι → Set E, IsTessellation Ω V ∧ (∀ i, MeasurableSet (V i)) ∧
      ∀ (z' : ι → E) (V' : ι → Set E), (∀ i, z' i ∈ Ω) →
        IsTessellation Ω V' → (∀ i, MeasurableSet (V' i)) → energyF ρ z V ≤ energyF ρ z' V') ↔
      (Function.Injective z ∧
        ∀ z' : ι → E, (∀ i, z' i ∈ Ω) → Function.Injective z' →
          energyK Ω ρ z ≤ energyK Ω ρ z') := by
  constructor
  · rintro ⟨V, hV, hV_meas, hmin⟩
    have hprop := minimizer_energyF_properties hΩ hΩ_pos hΩ_conv hρ_pos hρ hρx hρ2 hz_mem
      hV hV_meas hmin
    exact ⟨hprop.1, hprop.2.2.2.2.2⟩
  · rintro ⟨hz_inj, hminK⟩
    have hconv := minimizer_energyK_implies_minimizer_energyF hΩ hΩ_pos hΩ_conv hρ_pos hρ hρx hρ2
      hz_mem hz_inj hminK
    exact ⟨lexVoronoiRegion Ω z, isTessellation_lexVoronoiRegion Ω z,
      measurableSet_lexVoronoiRegion hΩ z, hconv.1⟩



/-- **Quantitative quadratic descent of Lloyd's algorithm (Section 2.2)**: one iteration of
`lloydStep` decreases the Voronoi quantization energy by at least
`∑ i, (∫ x in lexVoronoiRegion Ω z i, ρ x) * ‖lloydStep Ω ρ z i - z i‖ ^ 2`. -/
theorem energyF_lloydStep_add_sq_le [CompleteSpace E] {ι : Type*} [Fintype ι] [Nonempty ι]
    [LinearOrder ι] {Ω : Set E} (hΩ : MeasurableSet Ω) {ρ : E → ℝ}
    (hρ_nn : ∀ x ∈ Ω, 0 ≤ ρ x)
    (hρ : IntegrableOn ρ Ω volume)
    (hρx : IntegrableOn (fun x ↦ ρ x • x) Ω volume)
    (hρ2 : IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) Ω volume)
    (z : ι → E) :
    energyF ρ (lloydStep Ω ρ z) (lexVoronoiRegion Ω (lloydStep Ω ρ z)) +
        ∑ i : ι, (∫ x in lexVoronoiRegion Ω z i, ρ x) * ‖lloydStep Ω ρ z i - z i‖ ^ 2 ≤
      energyF ρ z (lexVoronoiRegion Ω z) := by
  have hpart :
      energyF ρ (lloydStep Ω ρ z) (lexVoronoiRegion Ω (lloydStep Ω ρ z)) ≤
        energyF ρ (lloydStep Ω ρ z) (lexVoronoiRegion Ω z) :=
    energyF_lexVoronoiRegion_le hΩ hρ_nn hρ hρx hρ2 (lloydStep Ω ρ z)
      (isTessellation_lexVoronoiRegion Ω z) (measurableSet_lexVoronoiRegion hΩ z)
  have hcent :
      energyF ρ (lloydStep Ω ρ z) (lexVoronoiRegion Ω z) +
          ∑ i : ι, (∫ x in lexVoronoiRegion Ω z i, ρ x) * ‖lloydStep Ω ρ z i - z i‖ ^ 2 =
        energyF ρ z (lexVoronoiRegion Ω z) := by
    rw [energyF_eq_sum, energyF_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hm : (∫ x in lexVoronoiRegion Ω z i, ρ x) = 0
    · rw [lloydStep_of_mass_eq_zero hm, hm, zero_mul, add_zero]
    · rw [lloydStep_of_mass_ne_zero hm, norm_sub_rev]
      exact (setIntegral_density_norm_sub_sq_eq_massCentroid
        (hρ.mono_set (lexVoronoiRegion_subset Ω z i))
        (hρx.mono_set (lexVoronoiRegion_subset Ω z i))
        (hρ2.mono_set (lexVoronoiRegion_subset Ω z i)) hm (z i)).symm
  linarith

/-- One step of Lloyd's algorithm does not increase the quantization energy. -/
theorem energyF_lloydStep_le [CompleteSpace E] {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    {Ω : Set E} (hΩ : MeasurableSet Ω) {ρ : E → ℝ}
    (hρ_nn : ∀ x ∈ Ω, 0 ≤ ρ x)
    (hρ : IntegrableOn ρ Ω volume)
    (hρx : IntegrableOn (fun x ↦ ρ x • x) Ω volume)
    (hρ2 : IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) Ω volume)
    (z : ι → E) :
    energyF ρ (lloydStep Ω ρ z) (lexVoronoiRegion Ω (lloydStep Ω ρ z)) ≤
      energyF ρ z (lexVoronoiRegion Ω z) := by
  have hdesc := energyF_lloydStep_add_sq_le hΩ hρ_nn hρ hρx hρ2 z
  have hnn : 0 ≤ ∑ i : ι, (∫ x in lexVoronoiRegion Ω z i, ρ x) * ‖lloydStep Ω ρ z i - z i‖ ^ 2 := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (sq_nonneg _)
    exact setIntegral_nonneg (measurableSet_lexVoronoiRegion hΩ z i)
      fun x hx ↦ hρ_nn x (lexVoronoiRegion_subset Ω z i hx)
  linarith

/-- Along Lloyd iterates `k ↦ (lloydStep Ω ρ)^[k] z`, the quantization energy is non-increasing. -/
theorem antitone_energyF_iterate_lloydStep [CompleteSpace E] {ι : Type*} [Fintype ι] [Nonempty ι]
    [LinearOrder ι] {Ω : Set E} (hΩ : MeasurableSet Ω) {ρ : E → ℝ}
    (hρ_nn : ∀ x ∈ Ω, 0 ≤ ρ x)
    (hρ : IntegrableOn ρ Ω volume)
    (hρx : IntegrableOn (fun x ↦ ρ x • x) Ω volume)
    (hρ2 : IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) Ω volume)
    (z : ι → E) :
    Antitone (fun k : ℕ ↦
      energyF ρ ((lloydStep Ω ρ)^[k] z) (lexVoronoiRegion Ω ((lloydStep Ω ρ)^[k] z))) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact energyF_lloydStep_le hΩ hρ_nn hρ hρx hρ2 ((lloydStep Ω ρ)^[k] z)

/-- **Lloyd stationarity characterization (Section 2.2)**: `lloydStep Ω ρ z = z` if and only if
the quantization energy does not change under one Lloyd step. -/
theorem lloydStep_eq_self_iff_energyF_eq [CompleteSpace E] {ι : Type*} [Fintype ι] [Nonempty ι]
    [LinearOrder ι] {Ω : Set E} (hΩ : MeasurableSet Ω) {ρ : E → ℝ}
    (hρ_nn : ∀ x ∈ Ω, 0 ≤ ρ x)
    (hρ : IntegrableOn ρ Ω volume)
    (hρx : IntegrableOn (fun x ↦ ρ x • x) Ω volume)
    (hρ2 : IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) Ω volume)
    (z : ι → E) :
    lloydStep Ω ρ z = z ↔
      energyF ρ (lloydStep Ω ρ z) (lexVoronoiRegion Ω (lloydStep Ω ρ z)) =
        energyF ρ z (lexVoronoiRegion Ω z) := by
  refine ⟨fun h ↦ by rw [h], fun heq ↦ ?_⟩
  have hdesc := energyF_lloydStep_add_sq_le hΩ hρ_nn hρ hρx hρ2 z
  have hsum_le :
      ∑ i : ι, (∫ x in lexVoronoiRegion Ω z i, ρ x) * ‖lloydStep Ω ρ z i - z i‖ ^ 2 ≤ 0 := by
    linarith
  have hmass_nn : ∀ i : ι, 0 ≤ ∫ x in lexVoronoiRegion Ω z i, ρ x := fun i ↦
    setIntegral_nonneg (measurableSet_lexVoronoiRegion hΩ z i)
      fun x hx ↦ hρ_nn x (lexVoronoiRegion_subset Ω z i hx)
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ (∫ x in lexVoronoiRegion Ω z i, ρ x) * ‖lloydStep Ω ρ z i - z i‖ ^ 2 :=
    fun i _ ↦ mul_nonneg (hmass_nn i) (sq_nonneg _)
  have hsum_eq :
      ∑ i : ι, (∫ x in lexVoronoiRegion Ω z i, ρ x) * ‖lloydStep Ω ρ z i - z i‖ ^ 2 = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg hterm_nn)
  funext i
  by_cases hm : (∫ x in lexVoronoiRegion Ω z i, ρ x) = 0
  · exact lloydStep_of_mass_eq_zero hm
  · have hterm := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_eq i (Finset.mem_univ i)
    have hsq : ‖lloydStep Ω ρ z i - z i‖ ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left hm
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

end PartitionAndLloyd

/-! ### 1D Voronoi Intervals, SNLE Characterization, and Exact Uniform CVT (Section 2.2) -/

section OneDimSNLE

/-- Left endpoint of the $i$-th 1D Voronoi interval in `[a, b]` for strictly ordered generators
`z : Fin N → ℝ` (Section 2.2, `eq:Centroids_Parameterizing_1D`): `a` for `i = 0`, and
`(z (i - 1) + z i) / 2` for `i > 0`. -/
noncomputable def snleLeft {N : ℕ} (a : ℝ) (z : Fin N → ℝ) (i : Fin N) : ℝ :=
  if h : i.1 = 0 then a else (z ⟨i.1 - 1, by omega⟩ + z i) / 2

/-- Right endpoint of the $i$-th 1D Voronoi interval in `[a, b]` for strictly ordered generators
`z : Fin N → ℝ` (Section 2.2, `eq:Centroids_Parameterizing_1D`): `(z i + z (i + 1)) / 2` for
`i + 1 < N`, and `b` for `i = N - 1`. -/
noncomputable def snleRight {N : ℕ} (b : ℝ) (z : Fin N → ℝ) (i : Fin N) : ℝ :=
  if h : i.1 + 1 < N then (z i + z ⟨i.1 + 1, h⟩) / 2 else b

/-- For strictly increasing generators `z` in `[a, b]`, every 1D Voronoi interval satisfies
`a ≤ snleLeft a z i ≤ z i ≤ snleRight b z i ≤ b`. -/
theorem snleLeft_le_self_le_snleRight {a b : ℝ} {N : ℕ} {z : Fin N → ℝ}
    (hz_mono : StrictMono z) (hz_mem : ∀ i, z i ∈ Set.Icc a b) (i : Fin N) :
    a ≤ snleLeft a z i ∧ snleLeft a z i ≤ z i ∧ z i ≤ snleRight b z i ∧ snleRight b z i ≤ b := by
  have h1 : a ≤ snleLeft a z i ∧ snleLeft a z i ≤ z i := by
    unfold snleLeft
    split_ifs with h0
    · exact ⟨le_rfl, (hz_mem i).1⟩
    · have hlt : (⟨i.1 - 1, by omega⟩ : Fin N) < i := by
        change i.1 - 1 < i.1; omega
      have hzl := hz_mono hlt
      have hza := (hz_mem ⟨i.1 - 1, by omega⟩).1
      exact ⟨by linarith [(hz_mem i).1], by linarith⟩
  have h2 : z i ≤ snleRight b z i ∧ snleRight b z i ≤ b := by
    unfold snleRight
    split_ifs with hN
    · have hlt : i < (⟨i.1 + 1, hN⟩ : Fin N) := by
        change i.1 < i.1 + 1; omega
      have hzr := hz_mono hlt
      have hzb := (hz_mem ⟨i.1 + 1, hN⟩).2
      exact ⟨by linarith, by linarith [(hz_mem i).2]⟩
    · exact ⟨(hz_mem i).2, le_rfl⟩
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Exact 1D closed Voronoi cell formula on `[a, b]` (Section 2.2):
`closedVoronoiRegion (Set.Icc a b) z i = Set.Icc (snleLeft a z i) (snleRight b z i)`. -/
theorem closedVoronoiRegion_Icc_eq_snle {a b : ℝ} {N : ℕ} {z : Fin N → ℝ}
    (hz_mono : StrictMono z) (hz_mem : ∀ i, z i ∈ Set.Icc a b) (i : Fin N) :
    closedVoronoiRegion (Set.Icc a b) z i = Set.Icc (snleLeft a z i) (snleRight b z i) := by
  ext x
  simp only [mem_closedVoronoiRegion_iff, Set.mem_Icc, Real.dist_eq]
  have hbounds := snleLeft_le_self_le_snleRight hz_mono hz_mem i
  constructor
  · rintro ⟨⟨hax, hxb⟩, hdist⟩
    constructor
    · unfold snleLeft
      split_ifs with h0
      · exact hax
      · let i' : Fin N := ⟨i.1 - 1, by omega⟩
        have hlt : z i' < z i := hz_mono (show i' < i by change i.1 - 1 < i.1; omega)
        have hd := hdist i'
        have hsq : (x - z i) ^ 2 ≤ (x - z i') ^ 2 := by
          nlinarith [sq_abs (x - z i), sq_abs (x - z i'), abs_nonneg (x - z i),
            abs_nonneg (x - z i')]
        nlinarith
    · unfold snleRight
      split_ifs with hN
      · let i' : Fin N := ⟨i.1 + 1, hN⟩
        have hlt : z i < z i' := hz_mono (show i < i' by change i.1 < i.1 + 1; omega)
        have hd := hdist i'
        have hsq : (x - z i) ^ 2 ≤ (x - z i') ^ 2 := by
          nlinarith [sq_abs (x - z i), sq_abs (x - z i'), abs_nonneg (x - z i),
            abs_nonneg (x - z i')]
        nlinarith
      · exact hxb
  · rintro ⟨hl, hr⟩
    refine ⟨⟨hbounds.1.trans hl, hr.trans hbounds.2.2.2⟩, fun j ↦ ?_⟩
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · have hji : j.1 < i.1 := hlt
      have h0 : i.1 ≠ 0 := by omega
      have hjle : j ≤ (⟨i.1 - 1, by omega⟩ : Fin N) := by
        change j.1 ≤ i.1 - 1; omega
      have hzj : z j ≤ z ⟨i.1 - 1, by omega⟩ := hz_mono.monotone hjle
      have hzi : z j < z i := hz_mono hlt
      have hxmid : (z ⟨i.1 - 1, by omega⟩ + z i) / 2 ≤ x := by
        simpa [snleLeft, h0] using hl
      have hsq : (x - z i) ^ 2 ≤ (x - z j) ^ 2 := by nlinarith
      nlinarith [sq_abs (x - z i), sq_abs (x - z j), abs_nonneg (x - z i), abs_nonneg (x - z j)]
    · exact le_rfl
    · have hij : i.1 < j.1 := hgt
      have hN : i.1 + 1 < N := by omega
      have hjge : (⟨i.1 + 1, hN⟩ : Fin N) ≤ j := by
        change i.1 + 1 ≤ j.1; omega
      have hzj : z ⟨i.1 + 1, hN⟩ ≤ z j := hz_mono.monotone hjge
      have hzi : z i < z j := hz_mono hgt
      have hxmid : x ≤ (z i + z ⟨i.1 + 1, hN⟩) / 2 := by
        simpa [snleRight, hN] using hr
      have hsq : (x - z i) ^ 2 ≤ (x - z j) ^ 2 := by nlinarith
      nlinarith [sq_abs (x - z i), sq_abs (x - z j), abs_nonneg (x - z i), abs_nonneg (x - z j)]

/-- **1D System of Nonlinear Equations (SNLE) characterization (`eq:Centroids_Parameterizing_1D`,
Section 2.2)**: for strictly ordered generators `z : Fin N → ℝ` inside `[a, b]` and integrable
`ρ`, `x ↦ x * ρ x` on `[a, b]`, `z` is a 1D CVT of `[a, b]` under `ρ` if and only if each `z i`
solves the parameterized interval-integral centroid equation. -/
theorem isCVT_Icc_iff_snle {a b : ℝ} {N : ℕ} {ρ : ℝ → ℝ} {z : Fin N → ℝ}
    (hz_mono : StrictMono z) (hz_mem : ∀ i, z i ∈ Set.Icc a b)
    (hρ : IntegrableOn ρ (Set.Icc a b) volume)
    (hρx : IntegrableOn (fun x ↦ x * ρ x) (Set.Icc a b) volume) :
    IsCVT (Set.Icc a b) ρ z ↔
      ∀ i : Fin N,
        (∫ x in snleLeft a z i..snleRight b z i, ρ x) ≠ 0 ∧
        z i = (∫ x in snleLeft a z i..snleRight b z i, x * ρ x) /
          (∫ x in snleLeft a z i..snleRight b z i, ρ x) := by
  rw [isCVT_iff_isClosedCVT_of_injective hz_mono.injective, isClosedCVT_iff]
  refine forall_congr' fun i ↦ ?_
  have hbounds := snleLeft_le_self_le_snleRight hz_mono hz_mem i
  have hle : snleLeft a z i ≤ snleRight b z i := hbounds.2.1.trans hbounds.2.2.1
  have hcell : closedVoronoiRegion (Set.Icc a b) z i =
      Set.Icc (snleLeft a z i) (snleRight b z i) :=
    closedVoronoiRegion_Icc_eq_snle hz_mono hz_mem i
  have hsub : Set.Icc (snleLeft a z i) (snleRight b z i) ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc hbounds.1 hbounds.2.2.2
  have hIρ : (∫ x in closedVoronoiRegion (Set.Icc a b) z i, ρ x) =
      ∫ x in snleLeft a z i..snleRight b z i, ρ x := by
    rw [hcell, intervalIntegral.integral_of_le hle, setIntegral_congr_set Ioc_ae_eq_Icc]
  have hIx : (∫ x in closedVoronoiRegion (Set.Icc a b) z i, x * ρ x) =
      ∫ x in snleLeft a z i..snleRight b z i, x * ρ x := by
    rw [hcell, intervalIntegral.integral_of_le hle, setIntegral_congr_set Ioc_ae_eq_Icc]
  have hρ_i : IntegrableOn ρ (closedVoronoiRegion (Set.Icc a b) z i) volume :=
    hρ.mono_set (hcell ▸ hsub)
  have hρx_i : IntegrableOn (fun x ↦ ρ x • x) (closedVoronoiRegion (Set.Icc a b) z i) volume := by
    have heq : (fun x : ℝ ↦ ρ x • x) = fun x ↦ x * ρ x := by
      funext x; simp [mul_comm]
    rw [heq]
    exact hρx.mono_set (hcell ▸ hsub)
  simp only [isMassCentroid_iff, massCentroid_real_eq_div, hIρ, hIx]
  exact ⟨fun ⟨_, _, hne, heq⟩ ↦ ⟨hne, heq⟩, fun ⟨hne, heq⟩ ↦ ⟨hρ_i, hρx_i, hne, heq⟩⟩

/-- Exact $N$-generator uniform 1D CVT on `[a, b]`:
`z_j = a + ((2 j + 1) / (2 N)) * (b - a)`. -/
noncomputable def uniformGenerators (a b : ℝ) (N : ℕ) (j : Fin N) : ℝ :=
  a + ((2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ))) * (b - a)

/-- Explicit formula for the $j$-th uniform generator on `[a, b]`. -/
lemma uniformGenerators_eq (a b : ℝ) (N : ℕ) (j : Fin N) :
    uniformGenerators a b N j = a + ((2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ))) * (b - a) := by rfl

/-- `uniformGenerators a b N` is strictly increasing whenever `a < b`. -/
theorem strictMono_uniformGenerators {a b : ℝ} (hab : a < b) (N : ℕ) :
    StrictMono (uniformGenerators a b N) := by
  intro i j hij
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i.1) i.2)
  have hij' : (i.1 : ℝ) < j.1 := Nat.cast_lt.mpr hij
  unfold uniformGenerators
  have hfrac : (2 * (i.1 : ℝ) + 1) / (2 * (N : ℝ)) < (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ)) := by
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  nlinarith

/-- Every generator of `uniformGenerators a b N` lies in `[a, b]` whenever `a < b`. -/
theorem uniformGenerators_mem_Icc {a b : ℝ} (hab : a < b) (N : ℕ) (j : Fin N) :
    uniformGenerators a b N j ∈ Set.Icc a b := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le j.1) j.2)
  have hjle : (j.1 : ℝ) + 1 ≤ N := by exact_mod_cast j.2
  have h0 : 0 ≤ (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ)) := by positivity
  have h1 : (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  unfold uniformGenerators
  exact ⟨by nlinarith, by nlinarith⟩

/-- Left Voronoi endpoint for `uniformGenerators a b N` is `a + (j / N) * (b - a)`. -/
theorem snleLeft_uniformGenerators (a b : ℝ) (N : ℕ) (j : Fin N) :
    snleLeft a (uniformGenerators a b N) j = a + ((j.1 : ℝ) / (N : ℝ)) * (b - a) := by
  have hN0 : 0 < N := lt_of_le_of_lt (Nat.zero_le j.1) j.2
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  unfold snleLeft uniformGenerators
  split_ifs with h0
  · simp [h0]
  · have hj : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hj]
    field_simp [hN]
    ring

/-- Right Voronoi endpoint for `uniformGenerators a b N` is `a + ((j + 1) / N) * (b - a)`. -/
theorem snleRight_uniformGenerators (a b : ℝ) (N : ℕ) (j : Fin N) :
    snleRight b (uniformGenerators a b N) j = a + (((j.1 : ℝ) + 1) / (N : ℝ)) * (b - a) := by
  have hN0 : 0 < N := lt_of_le_of_lt (Nat.zero_le j.1) j.2
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  unfold snleRight uniformGenerators
  split_ifs with hlt
  · push_cast
    field_simp [hN]
    ring
  · have hj : (j.1 : ℝ) + 1 = N := by
      have : j.1 + 1 = N := by omega
      exact_mod_cast this
    rw [hj, div_self hN]
    ring

/-- **Exact 1D Uniform CVT**: for any interval `[a, b]` with `a < b`, any `N ≥ 1`, and any nonzero
constant density `c ≠ 0`, `uniformGenerators a b N` is a 1D CVT of `[a, b]` under `fun _ ↦ c`. -/
theorem isCVT_uniform_Icc {a b c : ℝ} (hab : a < b) (hc : c ≠ 0) (N : ℕ) :
    IsCVT (Set.Icc a b) (fun _ ↦ c) (uniformGenerators a b N) := by
  have hρ : IntegrableOn (fun _ : ℝ ↦ c) (Set.Icc a b) volume :=
    continuousOn_const.integrableOn_Icc
  have hρx : IntegrableOn (fun x : ℝ ↦ x * c) (Set.Icc a b) volume :=
    (continuousOn_id.mul continuousOn_const).integrableOn_Icc
  rw [isCVT_Icc_iff_snle (strictMono_uniformGenerators hab N) (uniformGenerators_mem_Icc hab N)
    hρ hρx]
  intro j
  have hN0 : 0 < N := lt_of_le_of_lt (Nat.zero_le j.1) j.2
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  rw [snleLeft_uniformGenerators, snleRight_uniformGenerators]
  set l := a + ((j.1 : ℝ) / (N : ℝ)) * (b - a)
  set r := a + (((j.1 : ℝ) + 1) / (N : ℝ)) * (b - a)
  have hrl : r - l = (b - a) / (N : ℝ) := by
    simp only [l, r]; field_simp [hN]; ring
  have hrl_ne : r - l ≠ 0 := by
    rw [hrl]
    exact div_ne_zero (sub_ne_zero.mpr hab.ne') hN
  have hmass_eq : (∫ _ in l..r, c) = (r - l) * c := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hnum_eq : (∫ x in l..r, x * c) = ((r ^ 2 - l ^ 2) / 2) * c := by
    rw [intervalIntegral.integral_mul_const]
    have hid : (∫ x in l..r, x) = (r ^ 2 - l ^ 2) / 2 := by simp
    rw [hid]
  rw [hmass_eq, hnum_eq]
  refine ⟨mul_ne_zero hrl_ne hc, ?_⟩
  have hmid : (l + r) / 2 = uniformGenerators a b N j := by
    simp only [l, r, uniformGenerators]
    field_simp [hN]
    ring
  rw [← hmid]
  field_simp [hrl_ne, hc]
  ring

/-- **Exact 1D Uniform CVT Quantization Energy**: for `a < b`, `N ≥ 1`, and constant density `c`,
the quantization energy of `uniformGenerators a b N` on `[a, b]` is
`c * (b - a) ^ 3 / (12 * N ^ 2)`. -/
theorem energyK_uniform_Icc {a b c : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    energyK (Set.Icc a b) (fun _ ↦ c) (uniformGenerators a b N) =
      c * (b - a) ^ 3 / (12 * (N : ℝ) ^ 2) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hz_mono := strictMono_uniformGenerators hab N
  have hz_mem := uniformGenerators_mem_Icc hab N
  rw [energyK_eq_energyF_closedVoronoiRegion hz_mono.injective, energyF_eq_sum]
  have hterm : ∀ j : Fin N,
      (∫ x in closedVoronoiRegion (Set.Icc a b) (uniformGenerators a b N) j,
        c * ‖x - uniformGenerators a b N j‖ ^ 2) =
        c * (b - a) ^ 3 / (12 * (N : ℝ) ^ 3) := by
    intro j
    rw [closedVoronoiRegion_Icc_eq_snle hz_mono hz_mem j]
    have hbounds := snleLeft_le_self_le_snleRight hz_mono hz_mem j
    have hle : snleLeft a (uniformGenerators a b N) j ≤ snleRight b (uniformGenerators a b N) j :=
      hbounds.2.1.trans hbounds.2.2.1
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hle,
      snleLeft_uniformGenerators, snleRight_uniformGenerators]
    set l := a + ((j.1 : ℝ) / (N : ℝ)) * (b - a)
    set r := a + (((j.1 : ℝ) + 1) / (N : ℝ)) * (b - a)
    set m := uniformGenerators a b N j
    have heq : (fun x : ℝ ↦ c * ‖x - m‖ ^ 2) = fun x ↦ c * (x - m) ^ 2 := by
      funext x; rw [Real.norm_eq_abs, sq_abs]
    rw [heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) m, integral_pow]
    have hrm : r - m = (b - a) / (2 * (N : ℝ)) := by
      simp only [r, m, uniformGenerators]; field_simp [hN_ne]; ring
    have hlm : l - m = -((b - a) / (2 * (N : ℝ))) := by
      simp only [l, m, uniformGenerators]; field_simp [hN_ne]; ring
    have hpow : (-((b - a) / (2 * (N : ℝ)))) ^ (2 + 1) =
        -((b - a) / (2 * (N : ℝ))) ^ 3 := by ring
    have hpow' : ((b - a) / (2 * (N : ℝ))) ^ (2 + 1) =
        ((b - a) / (2 * (N : ℝ))) ^ 3 := rfl
    rw [hrm, hlm, hpow, hpow']
    simp only [div_pow, mul_pow]
    field_simp [hN_ne]
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]

end OneDimSNLE

end Papers.arxiv_2203_15507

end
