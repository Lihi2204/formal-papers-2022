module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhagyashri Telsang, Seddik Djouadi,
   "Computation of Centroidal Voronoi Tessellations in High Dimensional spaces",
   arXiv:2203.15507, https://arxiv.org/abs/2203.15507. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15507.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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
- `isMassCentroid_of_energyF_le_massCentroid`, `minimizer_energyF_properties`: necessary
  conditions for a minimizer of $\mathcal{F}$ and equivalence with minimizers of $\mathcal{K}$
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

section PartitionAndLloyd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasureSpace E] [OpensMeasurableSpace E]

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
      ∫ x in Ω, Finset.univ.inf' Finset.univ_nonempty (fun j : ι ↦ ρ x * ‖x - z j‖ ^ 2) := by
  let g : E → ℝ := fun x ↦
    Finset.univ.inf' Finset.univ_nonempty (fun j : ι ↦ ρ x * ‖x - z j‖ ^ 2)
  have hg : IntegrableOn g Ω volume :=
    integrableOn_finset_inf'_of_integrableOn Finset.univ_nonempty fun j _ ↦
      integrableOn_density_norm_sub_sq hρ hρx hρ2 (z j)
  have hmeas : ∀ i : ι, MeasurableSet (lexVoronoiRegion Ω z i) :=
    measurableSet_lexVoronoiRegion hΩ z
  calc
    energyF ρ z (lexVoronoiRegion Ω z)
      = ∑ i : ι, ∫ x in lexVoronoiRegion Ω z i, ρ x * ‖x - z i‖ ^ 2 := energyF_eq_sum _ _ _
    _ = ∑ i : ι, ∫ x in lexVoronoiRegion Ω z i, g x := by
      refine Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun (hmeas i) fun x hx ↦ ?_
      have hx' := mem_lexVoronoiRegion_iff.mp hx
      refine le_antisymm ?_ (Finset.inf'_le (fun j ↦ ρ x * ‖x - z j‖ ^ 2) (Finset.mem_univ i))
      refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ ?_
      have hdist : ‖x - z i‖ ≤ ‖x - z j‖ := by
        simpa only [dist_eq_norm] using hx'.2.1 j
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2) (hρ_nn x hx'.1)
    _ = ∫ x in ⋃ i : ι, lexVoronoiRegion Ω z i, g x :=
      (integral_iUnion_fintype hmeas (pairwise_disjoint_lexVoronoiRegion Ω z) fun i ↦
        hg.mono_set (lexVoronoiRegion_subset Ω z i)).symm
    _ = ∫ x in Ω, g x := by rw [iUnion_lexVoronoiRegion Ω z]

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
    energyF ρ z (lexVoronoiRegion Ω z) ≤ energyF ρ z V := by
  let g : E → ℝ := fun x ↦
    Finset.univ.inf' Finset.univ_nonempty (fun j : ι ↦ ρ x * ‖x - z j‖ ^ 2)
  have hg : IntegrableOn g Ω volume :=
    integrableOn_finset_inf'_of_integrableOn Finset.univ_nonempty fun j _ ↦
      integrableOn_density_norm_sub_sq hρ hρx hρ2 (z j)
  calc
    energyF ρ z (lexVoronoiRegion Ω z) = ∫ x in Ω, g x :=
      energyF_lexVoronoiRegion_eq_integral_inf hΩ hρ_nn hρ hρx hρ2 z
    _ = ∫ x in ⋃ i : ι, V i, g x := by rw [hV.iUnion_eq]
    _ = ∑ i : ι, ∫ x in V i, g x :=
      integral_iUnion_fintype hV_meas hV.pairwise_disjoint fun i ↦ hg.mono_set (hV.subset i)
    _ ≤ ∑ i : ι, ∫ x in V i, ρ x * ‖x - z i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ integral_mono
        (hg.mono_set (hV.subset i))
        ((integrableOn_density_norm_sub_sq hρ hρx hρ2 (z i)).mono_set (hV.subset i))
        fun x ↦ Finset.inf'_le (fun j ↦ ρ x * ‖x - z j‖ ^ 2) (Finset.mem_univ i)
    _ = energyF ρ z V := (energyF_eq_sum _ _ _).symm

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

/-- **Minimizers of $\mathcal{F}$ satisfy the centroid and Voronoi conditions and minimize
$\mathcal{K}$ (Section 2.1, Du–Faber–Gunzburger Prop. 3.1)**: if `(z, V)` minimizes `energyF`
over all generator tuples and measurable tessellations of `Ω` and every cell has positive mass,
then each `z i` is the mass centroid of `V i`, `V` achieves the Voronoi energy, and `z` minimizes
the Voronoi quantization energy over all generator tuples. -/
theorem minimizer_energyF_properties [CompleteSpace E] {ι : Type*} [Fintype ι] [Nonempty ι]
    [LinearOrder ι] {Ω : Set E} (hΩ : MeasurableSet Ω) {ρ : E → ℝ}
    (hρ_nn : ∀ x ∈ Ω, 0 ≤ ρ x)
    (hρ : IntegrableOn ρ Ω volume)
    (hρx : IntegrableOn (fun x ↦ ρ x • x) Ω volume)
    (hρ2 : IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) Ω volume)
    {z : ι → E} {V : ι → Set E} (hV : IsTessellation Ω V)
    (hV_meas : ∀ i, MeasurableSet (V i))
    (hmass : ∀ i, 0 < ∫ x in V i, ρ x)
    (hmin : ∀ (z' : ι → E) (V' : ι → Set E),
      IsTessellation Ω V' → (∀ i, MeasurableSet (V' i)) → energyF ρ z V ≤ energyF ρ z' V') :
    (∀ i, IsMassCentroid (V i) ρ (z i)) ∧
      energyF ρ z V = energyF ρ z (lexVoronoiRegion Ω z) ∧
      ∀ z' : ι → E,
        energyF ρ z (lexVoronoiRegion Ω z) ≤ energyF ρ z' (lexVoronoiRegion Ω z') := by
  have hcent : ∀ i, IsMassCentroid (V i) ρ (z i) :=
    isMassCentroid_of_energyF_le_massCentroid
      (fun i ↦ hρ.mono_set (hV.subset i))
      (fun i ↦ hρx.mono_set (hV.subset i))
      (fun i ↦ hρ2.mono_set (hV.subset i))
      hmass
      (hmin (fun i ↦ massCentroid (V i) ρ) V hV hV_meas)
  have hEq : energyF ρ z V = energyF ρ z (lexVoronoiRegion Ω z) :=
    le_antisymm
      (hmin z (lexVoronoiRegion Ω z) (isTessellation_lexVoronoiRegion Ω z)
        (measurableSet_lexVoronoiRegion hΩ z))
      (energyF_lexVoronoiRegion_le hΩ hρ_nn hρ hρx hρ2 z hV hV_meas)
  refine ⟨hcent, hEq, fun z' ↦ ?_⟩
  rw [← hEq]
  exact hmin z' (lexVoronoiRegion Ω z') (isTessellation_lexVoronoiRegion Ω z')
    (measurableSet_lexVoronoiRegion hΩ z')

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
