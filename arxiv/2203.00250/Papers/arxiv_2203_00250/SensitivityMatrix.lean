module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhuang Song, Yanying Wang, Dong Liu, "A
   nonlinear weighted anisotropic total variation regularization for electrical impedance
   tomography", arXiv:2203.00250 (v1), https://arxiv.org/abs/2203.00250. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00250.AnchoredDifferences
public import Papers.arxiv_2203_00250.ForwardModel

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# CEM Sensitivity Matrix, Partition Linearization, and End-to-End 2D Thorax Pipeline

Formalizes the piecewise-constant mesh discretization of conductivity perturbations, the
`E(E - 3) × N` Complete Electrode Model (CEM) sensitivity matrix and stacked non-adjacent voltage
perturbation vector, the exact partition linearization identity and quadratic discretization bound,
and the end-to-end 16-electrode `256 × 256` 2D thorax-lung CEM + MNWATV/NWATV reconstruction
pipeline from Yizhuang Song, Yanying Wang, and Dong Liu, *"A nonlinear weighted anisotropic total
variation regularization for electrical impedance tomography"*, `arXiv:2203.00250v1`, proved under
standard Lean axioms.

## Main declarations

- **Piecewise-constant mesh and CEM sensitivity matrix**: `piecewisePerturbation`,
  `unsignedSensitivityMatrix`, `unsignedSensitivityMatrix_apply_of_subset`, `cemSensitivityMatrix`,
  `cemVoltageDiffVec`, `unsignedSensitivityMatrix_mulVec_apply`,
  `cemSensitivityMatrix_mulVec_apply`, `abs_cemSensitivityMatrix_mulVec_sub_voltageDiffVec_le`.
- **16-electrode `256 × 256` 2D thorax grid and pipeline**: `thoraxPixelCell`,
  `finTwoEquivProdLp_thoraxGridPoint256_mem_thoraxPixelCell`, `measurableSet_thoraxPixelCell`,
  `pairwise_disjoint_thoraxPixelCell`, `thoraxDiskOpens_subset_iUnion_thoraxPixelCell`,
  `thoraxSensitivityMatrix`, `thoraxSensitivityMatrix_mulVec_apply`,
  `abs_thoraxSensitivityMatrix_mulVec_sub_le`, `thoraxPhantomVoltageDiff`,
  `thorax_cem_forward_and_sensitivity`, `thorax_cem_mnwatv_end_to_end`,
  `thorax_fem1024_cem_sensitivity_and_mnwatv`.

## Source correspondence

Corresponds to `arXiv:2203.00250v1` (`tbme_weighted_anisotropicTV_20220301.tex`):
- Section II (Eq. (4), lines 209–215): piecewise-constant mesh discretization,
  `E(E - 3) × N` sensitivity matrix, and stacked voltage perturbation vector.
- Section III (Eq. (7)), Section IV-B (Algorithm 1), and Sections V-A–V-B
  (16-electrode 2D thorax-lung setup, lines 334–377): unified in `thorax_cem_mnwatv_end_to_end`
  (`256 × 256` pixel benchmark) and `thorax_fem1024_cem_sensitivity_and_mnwatv` (`N = 1024`
  partition specialization).

## Formalization notes

See `Papers.arxiv_2203_00250.ElectrodeIndexing` for the Section II row-indexing
discrepancies (`m = [(p - 1)/(N - 3)] + 1`, `n = p - 12[(p - 1)/(N - 3)] + 2`, repaired by
`nonAdjacentPair`) and `Papers.arxiv_2203_00250.ForwardModel` for the omitted minus sign in
Eq. (3) (so printed positive `unsignedSensitivityMatrix` corresponds to
`V_n^m[σ₀] - V_n^m[σ]`, while `cemSensitivityMatrix := -unsignedSensitivityMatrix` matches
`δV_n^m[σ] = V_n^m[σ] - V_n^m[σ₀]`).
-/

public section

noncomputable section

open Bornology CompleteElectrode Filter MeasureTheory Metric PaperLib Set TauCeti TopologicalSpace
open scoped InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2203_00250

/-! ### 1. Piecewise-Constant Mesh Conductivity Perturbation -/

section PiecewisePerturbation

variable {X ι : Type*} [Fintype ι]

/-- Piecewise-constant conductivity perturbation `∑ q, (T q).indicator (fun _ ↦ δσ q)` associated
with a finite mesh family `T : ι → Set X` and element values `δσ : ι → ℝ`. -/
def piecewisePerturbation (T : ι → Set X) (δσ : ι → ℝ) (r : X) : ℝ :=
  ∑ q : ι, (T q).indicator (fun _ ↦ δσ q) r

/-- Unapplied definitional formula for `piecewisePerturbation`. -/
theorem piecewisePerturbation_def (T : ι → Set X) (δσ : ι → ℝ) :
    piecewisePerturbation T δσ = fun r ↦ ∑ q : ι, (T q).indicator (fun _ ↦ δσ q) r := by rfl

/-- Pointwise evaluation formula for `piecewisePerturbation`. -/
@[simp, grind =]
theorem piecewisePerturbation_apply (T : ι → Set X) (δσ : ι → ℝ) (r : X) :
    piecewisePerturbation T δσ r = ∑ q : ι, (T q).indicator (fun _ ↦ δσ q) r := by rfl

/-- Zero element values yield the zero perturbation function. -/
@[simp, grind =]
theorem piecewisePerturbation_zero (T : ι → Set X) :
    piecewisePerturbation T (0 : ι → ℝ) = 0 := by ext r; simp

/-- Additivity of `piecewisePerturbation` in the element-value vector `δσ`. -/
theorem piecewisePerturbation_add (T : ι → Set X) (δσ₁ δσ₂ : ι → ℝ) :
    piecewisePerturbation T (δσ₁ + δσ₂) =
      piecewisePerturbation T δσ₁ + piecewisePerturbation T δσ₂ := by
  ext r; simp only [piecewisePerturbation_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by by_cases hr : r ∈ T q <;> simp [hr]

/-- Homogeneity of `piecewisePerturbation` under scalar multiplication of `δσ`. -/
theorem piecewisePerturbation_smul (T : ι → Set X) (c : ℝ) (δσ : ι → ℝ) :
    piecewisePerturbation T (c • δσ) = c • piecewisePerturbation T δσ := by
  ext r; simp only [piecewisePerturbation_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by by_cases hr : r ∈ T q <;> simp [hr]

/-- On pairwise disjoint mesh elements, `piecewisePerturbation T δσ r = δσ q` when `r ∈ T q`. -/
theorem piecewisePerturbation_of_mem_disjoint {T : ι → Set X}
    (hdisj : Pairwise fun q₁ q₂ ↦ Disjoint (T q₁) (T q₂)) (δσ : ι → ℝ) {q : ι} {r : X}
    (hr : r ∈ T q) : piecewisePerturbation T δσ r = δσ q := by
  classical
  rw [piecewisePerturbation_apply, Finset.sum_eq_single q]
  · exact Set.indicator_of_mem hr _
  · intro q' _ hne; exact Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hne.symm) hr) _
  · intro hmem; exact absurd (Finset.mem_univ q) hmem

/-- Borel measurability of `piecewisePerturbation` for measurable mesh elements `T q`. -/
theorem measurable_piecewisePerturbation [MeasurableSpace X] {T : ι → Set X}
    (hT : ∀ q : ι, MeasurableSet (T q)) (δσ : ι → ℝ) : Measurable (piecewisePerturbation T δσ) :=
  Finset.measurable_sum Finset.univ fun q _ ↦ measurable_const.indicator (hT q)

/-- `AEStronglyMeasurable` regularity of `piecewisePerturbation` for measurable mesh elements. -/
theorem aestronglyMeasurable_piecewisePerturbation [MeasurableSpace X] {μ : Measure X}
    {T : ι → Set X} (hT : ∀ q : ι, MeasurableSet (T q)) (δσ : ι → ℝ) :
    AEStronglyMeasurable (piecewisePerturbation T δσ) μ :=
  (measurable_piecewisePerturbation hT δσ).aestronglyMeasurable

/-- Unconditional pointwise bound `|piecewisePerturbation T δσ r| ≤ ∑ q, |δσ q|`. -/
theorem abs_piecewisePerturbation_le (T : ι → Set X) (δσ : ι → ℝ) (r : X) :
    |piecewisePerturbation T δσ r| ≤ ∑ q : ι, |δσ q| := by
  rw [piecewisePerturbation_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  by_cases hr : r ∈ T q <;> simp [hr]

/-- Essential boundedness witness for `piecewisePerturbation` with respect to any measure `μ`. -/
theorem bdd_piecewisePerturbation [MeasurableSpace X] (μ : Measure X) (T : ι → Set X)
    (δσ : ι → ℝ) : ∃ M : ℝ, ∀ᵐ x ∂μ, |piecewisePerturbation T δσ x| ≤ M :=
  ⟨∑ q : ι, |δσ q|, Filter.Eventually.of_forall (abs_piecewisePerturbation_le T δσ)⟩

/-- `AEStronglyMeasurable` witness for `σ₀ + piecewisePerturbation T δσ`. -/
theorem aestronglyMeasurable_add_piecewisePerturbation [MeasurableSpace X] {μ : Measure X}
    {σ₀ : X → ℝ} (hσ₀ : AEStronglyMeasurable σ₀ μ) {T : ι → Set X}
    (hT : ∀ q : ι, MeasurableSet (T q)) (δσ : ι → ℝ) :
    AEStronglyMeasurable (fun x ↦ σ₀ x + piecewisePerturbation T δσ x) μ :=
  hσ₀.add (aestronglyMeasurable_piecewisePerturbation hT δσ)

/-- Essential boundedness witness for `σ₀ + piecewisePerturbation T δσ`. -/
theorem bdd_add_piecewisePerturbation [MeasurableSpace X] {μ : Measure X} {σ₀ : X → ℝ}
    (hσ₀ : ∃ M : ℝ, ∀ᵐ x ∂μ, |σ₀ x| ≤ M) (T : ι → Set X) (δσ : ι → ℝ) :
    ∃ M : ℝ, ∀ᵐ x ∂μ, |σ₀ x + piecewisePerturbation T δσ x| ≤ M := by
  rcases hσ₀ with ⟨M₀, hM₀⟩
  exact ⟨M₀ + ∑ q : ι, |δσ q|,
    hM₀.mono fun x hx ↦
      (abs_add_le _ _).trans (add_le_add hx (abs_piecewisePerturbation_le T δσ x))⟩

/-- On pairwise disjoint mesh elements with `∀ q, |δσ q| ≤ ε` (`0 ≤ ε`),
`|piecewisePerturbation T δσ r| ≤ ε` everywhere. -/
theorem abs_piecewisePerturbation_le_of_disjoint {T : ι → Set X}
    (hdisj : Pairwise fun q₁ q₂ ↦ Disjoint (T q₁) (T q₂)) {δσ : ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hδσ : ∀ q : ι, |δσ q| ≤ ε) (r : X) : |piecewisePerturbation T δσ r| ≤ ε := by
  by_cases hex : ∃ q : ι, r ∈ T q
  · rcases hex with ⟨q, hq⟩; rw [piecewisePerturbation_of_mem_disjoint hdisj δσ hq]; exact hδσ q
  · push Not at hex
    have hzero : piecewisePerturbation T δσ r = 0 :=
      Finset.sum_eq_zero fun q _ ↦ Set.indicator_of_notMem (hex q) _
    rw [hzero, abs_zero]; exact hε

/-- On a pairwise a.e.-disjoint family, `piecewisePerturbation T δσ x = δσ q` a.e. on `T q`. -/
theorem piecewisePerturbation_ae_eq_of_mem [MeasurableSpace X] {μ : Measure X} {T : ι → Set X}
    (hdisj : Pairwise fun q₁ q₂ ↦ AEDisjoint μ (T q₁) (T q₂)) (δσ : ι → ℝ) (q : ι) :
    ∀ᵐ x ∂μ, x ∈ T q → piecewisePerturbation T δσ x = δσ q := by
  classical
  have hall : ∀ᵐ x ∂μ, ∀ r ∈ Finset.univ.erase q, x ∉ T q ∩ T r :=
    (Finset.eventually_all (Finset.univ.erase q)).mpr fun r hr ↦
      MeasureTheory.ae_iff.mpr (by simpa [AEDisjoint] using hdisj (Finset.ne_of_mem_erase hr).symm)
  refine hall.mono fun x hx hxq ↦ ?_
  rw [piecewisePerturbation_apply, Finset.sum_eq_single q]
  · exact Set.indicator_of_mem hxq _
  · intro r _ hrq
    exact Set.indicator_of_notMem
      (fun hxr ↦ hx r (Finset.mem_erase.mpr ⟨hrq, Finset.mem_univ r⟩) ⟨hxq, hxr⟩) _
  · intro hmem; exact absurd (Finset.mem_univ q) hmem

end PiecewisePerturbation

/-! ### 2. `E(E - 3) × N` CEM Sensitivity Matrix and Partition Linearization -/

section SensitivityMatrices

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {E : ℕ} [NeZero E] (hE : 4 ≤ E)
  {Ω : Opens (WithLp 2 (ℝ × F))} {L : ℝ≥0}
  (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
  (elec : Fin E → Set (WithLp 2 (ℝ × F))) (z : Fin E → ℝ) (σ₀ : WithLp 2 (ℝ × F) → ℝ)
  (hσ₀_meas : AEStronglyMeasurable σ₀ (volume.restrict (SetLike.coe Ω)))
  (hσ₀_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), |σ₀ x| ≤ M)

/-- Printed positive `E(E - 3) × N` CEM sensitivity matrix (Eq. (4)) with `(p, q)`
entry `I⁻¹ ∫_{Ω ∩ T_q} ⟪∇u₀^m, ∇u₀^n⟫` where `(m, n) = nonAdjacentPair hE p`, corresponding to the
voltage drop `V_n^m[σ₀] - V_n^m[σ]`. -/
def unsignedSensitivityMatrix (I : ℝ) {ι : Type*} (T : ι → Set (WithLp 2 (ℝ × F))) :
    Matrix (Fin (E * (E - 3))) ι ℝ :=
  Matrix.of fun p q ↦
    let pair := nonAdjacentPair hE p
    I⁻¹ * ∫ x in (SetLike.coe Ω) ∩ T q,
      ⟪W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I pair.1) x,
        W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I pair.2) x⟫_ℝ

/-- Unapplied definitional formula for `unsignedSensitivityMatrix`. -/
theorem unsignedSensitivityMatrix_def (I : ℝ) {ι : Type*} (T : ι → Set (WithLp 2 (ℝ × F))) :
    unsignedSensitivityMatrix hE hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I T = Matrix.of fun p q ↦
      I⁻¹ * ∫ x in (SetLike.coe Ω) ∩ T q,
        ⟪W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
            (nonAdjacentPair hE p).1) x,
          W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
            (nonAdjacentPair hE p).2) x⟫_ℝ := by rfl

/-- Entrywise evaluation of `unsignedSensitivityMatrix`. -/
theorem unsignedSensitivityMatrix_apply (I : ℝ) {ι : Type*} (T : ι → Set (WithLp 2 (ℝ × F)))
    (p : Fin (E * (E - 3))) (q : ι) :
    unsignedSensitivityMatrix hE hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I T p q =
      I⁻¹ * ∫ x in (SetLike.coe Ω) ∩ T q,
        ⟪W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
            (nonAdjacentPair hE p).1) x,
          W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
            (nonAdjacentPair hE p).2) x⟫_ℝ := by rfl

/-- When `T q ⊆ Ω`, the `(p, q)` entry of `unsignedSensitivityMatrix` reduces to
`I⁻¹ * ∫ x in T q, ⟪∇u₀^m, ∇u₀^n⟫`. -/
@[simp]
theorem unsignedSensitivityMatrix_apply_of_subset (I : ℝ) {ι : Type*}
    {T : ι → Set (WithLp 2 (ℝ × F))} {q : ι} (hTq : T q ⊆ (SetLike.coe Ω))
    (p : Fin (E * (E - 3))) :
    unsignedSensitivityMatrix hE hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I T p q =
      I⁻¹ * ∫ x in T q,
        ⟪W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
            (nonAdjacentPair hE p).1) x,
          W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
            (nonAdjacentPair hE p).2) x⟫_ℝ := by
  rw [unsignedSensitivityMatrix_apply, Set.inter_eq_right.mpr hTq]

/-- Signed Calderón–Geselowitz `E(E - 3) × N` CEM sensitivity matrix matching the voltage
perturbation `δV_n^m[σ] = V_n^m[σ] - V_n^m[σ₀]`. -/
def cemSensitivityMatrix (I : ℝ) {ι : Type*} (T : ι → Set (WithLp 2 (ℝ × F))) :
    Matrix (Fin (E * (E - 3))) ι ℝ :=
  -unsignedSensitivityMatrix hE hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I T

/-- Unapplied definitional formula for `cemSensitivityMatrix`. -/
theorem cemSensitivityMatrix_def (I : ℝ) {ι : Type*} (T : ι → Set (WithLp 2 (ℝ × F))) :
    cemSensitivityMatrix hE hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I T =
      Matrix.of fun p q ↦ -(I⁻¹ * ∫ x in (SetLike.coe Ω) ∩ T q,
        ⟪W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
            (nonAdjacentPair hE p).1) x,
          W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
            (nonAdjacentPair hE p).2) x⟫_ℝ) := by rfl

/-- Entrywise evaluation of `cemSensitivityMatrix`. -/
@[simp, grind =]
theorem cemSensitivityMatrix_apply (I : ℝ) {ι : Type*} (T : ι → Set (WithLp 2 (ℝ × F)))
    (p : Fin (E * (E - 3))) (q : ι) :
    cemSensitivityMatrix hE hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I T p q =
      -(I⁻¹ * ∫ x in (SetLike.coe Ω) ∩ T q,
        ⟪W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
            (nonAdjacentPair hE p).1) x,
          W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
            (nonAdjacentPair hE p).2) x⟫_ℝ) := by rfl

/-- Sign relation `cemSensitivityMatrix = -unsignedSensitivityMatrix`. -/
theorem cemSensitivityMatrix_eq_neg_unsigned (I : ℝ) {ι : Type*}
    (T : ι → Set (WithLp 2 (ℝ × F))) :
    cemSensitivityMatrix hE hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I T =
      -unsignedSensitivityMatrix hE hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I T := by rfl

/-- At zero current amplitude `I = 0`, `cemSensitivityMatrix` vanishes identically. -/
@[simp, grind =]
theorem cemSensitivityMatrix_zero_current {ι : Type*} (T : ι → Set (WithLp 2 (ℝ × F))) :
    cemSensitivityMatrix hE hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd 0 T = 0 := by ext p q; simp

end SensitivityMatrices

section VoltageDiffVec

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {E : ℕ} [NeZero E] (hE : 4 ≤ E)
  {Ω : Opens (WithLp 2 (ℝ × F))} {L : ℝ≥0}
  (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
  (elec : Fin E → Set (WithLp 2 (ℝ × F))) (z : Fin E → ℝ) (σ σ₀ : WithLp 2 (ℝ × F) → ℝ)
  (hσ_meas : AEStronglyMeasurable σ (volume.restrict (SetLike.coe Ω)))
  (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), |σ x| ≤ M)
  (hσ₀_meas : AEStronglyMeasurable σ₀ (volume.restrict (SetLike.coe Ω)))
  (hσ₀_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), |σ₀ x| ≤ M)

/-- Stacked `E(E - 3)`-component non-adjacent boundary voltage perturbation vector
`δV_n^m[σ] = V_n^m[σ] - V_n^m[σ₀]` indexed by `nonAdjacentPair hE p`. -/
def cemVoltageDiffVec (I : ℝ) : Fin (E * (E - 3)) → ℝ :=
  fun p ↦
    let pair := nonAdjacentPair hE p
    voltagePerturbation hΩ hb elec z σ σ₀ hσ_meas hσ_bdd hσ₀_meas hσ₀_bdd I pair.1 pair.2

/-- Unapplied definitional formula for `cemVoltageDiffVec`. -/
theorem cemVoltageDiffVec_def (I : ℝ) :
    cemVoltageDiffVec hE hΩ hb elec z σ σ₀ hσ_meas hσ_bdd hσ₀_meas hσ₀_bdd I = fun p ↦
      voltagePerturbation hΩ hb elec z σ σ₀ hσ_meas hσ_bdd hσ₀_meas hσ₀_bdd I
        (nonAdjacentPair hE p).1 (nonAdjacentPair hE p).2 := by rfl

/-- Coordinate evaluation of `cemVoltageDiffVec`. -/
@[simp, grind =]
theorem cemVoltageDiffVec_apply (I : ℝ) (p : Fin (E * (E - 3))) :
    cemVoltageDiffVec hE hΩ hb elec z σ σ₀ hσ_meas hσ_bdd hσ₀_meas hσ₀_bdd I p =
      voltagePerturbation hΩ hb elec z σ σ₀ hσ_meas hσ_bdd hσ₀_meas hσ₀_bdd I
        (nonAdjacentPair hE p).1 (nonAdjacentPair hE p).2 := by rfl

/-- At zero current amplitude `I = 0`, `cemVoltageDiffVec` vanishes identically. -/
@[simp, grind =]
theorem cemVoltageDiffVec_zero :
    cemVoltageDiffVec hE hΩ hb elec z σ σ₀ hσ_meas hσ_bdd hσ₀_meas hσ₀_bdd 0 = 0 := by ext p; simp

/-- At unperturbed background `σ = σ₀`, `cemVoltageDiffVec` vanishes identically. -/
@[simp, grind =]
theorem cemVoltageDiffVec_self (I : ℝ) :
    cemVoltageDiffVec hE hΩ hb elec z σ₀ σ₀ hσ₀_meas hσ₀_bdd hσ₀_meas hσ₀_bdd I = 0 := by
  ext p; simp

end VoltageDiffVec

section PartitionLinearization

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {E : ℕ} [NeZero E] (hE : 4 ≤ E)
  {Ω : Opens (WithLp 2 (ℝ × F))} {L : ℝ≥0}
  (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
  (elec : Fin E → Set (WithLp 2 (ℝ × F))) (z : Fin E → ℝ) (σ₀ : WithLp 2 (ℝ × F) → ℝ)
  (hσ₀_meas : AEStronglyMeasurable σ₀ (volume.restrict (SetLike.coe Ω)))
  (hσ₀_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), |σ₀ x| ≤ M)
  {ι : Type*} [Fintype ι] {T : ι → Set (WithLp 2 (ℝ × F))}
  (hT_meas : ∀ q : ι, MeasurableSet (T q))
  (hT_disj : Pairwise fun q₁ q₂ : ι ↦ AEDisjoint volume (T q₁) (T q₂))
  (hT_cov : (SetLike.coe Ω) ≤ᵐ[volume] ⋃ q : ι, T q)

omit [NeZero E] in
private lemma integrableOn_inner_w1p_gradient (u v : W1p volume Ω 2) :
    IntegrableOn (fun x ↦ ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) (SetLike.coe Ω) volume := by
  set μ := volume.restrict (SetLike.coe Ω)
  have hint := ((Lp.memLp (W1p.gradient u)).norm).integrable_mul (Lp.memLp (W1p.gradient v)).norm
  have hae : AEStronglyMeasurable (fun x ↦ ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) μ :=
    (Lp.aestronglyMeasurable (W1p.gradient u)).inner (Lp.aestronglyMeasurable (W1p.gradient v))
  refine hint.mono' hae (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa only [Real.norm_eq_abs, Pi.mul_apply] using
    abs_real_inner_le_norm (W1p.gradient u x) (W1p.gradient v x)

include hT_meas hT_disj hT_cov

/-- **Exact partition linearization identity for `unsignedSensitivityMatrix`**: for every
a.e.-partition `T` of `Ω` and `δσ : ι → ℝ`, `(unsignedSensitivityMatrix *ᵥ δσ) p =
I⁻¹ * ∫ x in Ω, piecewisePerturbation T δσ x * ⟪∇u₀^m, ∇u₀^n⟫`. -/
theorem unsignedSensitivityMatrix_mulVec_apply (I : ℝ) (δσ : ι → ℝ) (p : Fin (E * (E - 3))) :
    (unsignedSensitivityMatrix hE hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I T *ᵥ δσ) p =
      I⁻¹ * ∫ x in (SetLike.coe Ω),
        piecewisePerturbation T δσ x *
          ⟪W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
              (nonAdjacentPair hE p).1) x,
            W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
              (nonAdjacentPair hE p).2) x⟫_ℝ := by
  let g : WithLp 2 (ℝ × F) → ℝ := fun x ↦
    ⟪W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
        (nonAdjacentPair hE p).1) x,
      W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
        (nonAdjacentPair hE p).2) x⟫_ℝ
  let f : WithLp 2 (ℝ × F) → ℝ := fun x ↦ piecewisePerturbation T δσ x * g x
  have hf_int : IntegrableOn f (SetLike.coe Ω) volume :=
    (integrableOn_inner_w1p_gradient _ _).bdd_mul
      (aestronglyMeasurable_piecewisePerturbation hT_meas δσ) (Filter.Eventually.of_forall fun x ↦
        by simpa only [Real.norm_eq_abs] using abs_piecewisePerturbation_le T δσ x)
  have hcov_ae : (SetLike.coe Ω) =ᵐ[volume] ⋃ q : ι, ((SetLike.coe Ω) ∩ T q) := by
    rw [← Set.inter_iUnion, MeasureTheory.ae_eq_set]
    refine ⟨?_, by rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty]⟩
    have hdiff : (SetLike.coe Ω) \ ((SetLike.coe Ω) ∩ ⋃ q : ι, T q) =
        (SetLike.coe Ω) \ ⋃ q : ι, T q := by ext x; simp
    rw [hdiff]; exact MeasureTheory.ae_subset.mp hT_cov
  have hsplit : ∫ x in (SetLike.coe Ω), f x = ∑ q : ι, ∫ x in (SetLike.coe Ω) ∩ T q, f x := by
    rw [MeasureTheory.setIntegral_congr_set hcov_ae, MeasureTheory.integral_iUnion_ae
        (fun q ↦ (Ω.isOpen.measurableSet.inter (hT_meas q)).nullMeasurableSet)
        (fun _ _ hne ↦ (hT_disj hne).mono Set.inter_subset_right Set.inter_subset_right)
        (hf_int.mono_set (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)),
      (hasSum_fintype _).tsum_eq]
  have hcell : ∀ q : ι, ∫ x in (SetLike.coe Ω) ∩ T q, f x =
      δσ q * ∫ x in (SetLike.coe Ω) ∩ T q, g x := fun q ↦ by
    have hae_q : ∀ᵐ x ∂volume.restrict ((SetLike.coe Ω) ∩ T q), f x = δσ q * g x := by
      filter_upwards [ae_restrict_mem (Ω.isOpen.measurableSet.inter (hT_meas q)),
        ae_restrict_of_ae (piecewisePerturbation_ae_eq_of_mem hT_disj δσ q)] with x hxm hxp
      simp only [f, hxp hxm.2]
    rw [MeasureTheory.integral_congr_ae hae_q, MeasureTheory.integral_const_mul]
  rw [Matrix.mulVec, dotProduct]
  calc ∑ q : ι, unsignedSensitivityMatrix hE hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I T p q * δσ q
      = ∑ q : ι, I⁻¹ * (δσ q * ∫ x in (SetLike.coe Ω) ∩ T q, g x) :=
          Finset.sum_congr rfl fun q _ ↦ by
            rw [unsignedSensitivityMatrix_apply]; ring
    _ = I⁻¹ * ∑ q : ι, δσ q * ∫ x in (SetLike.coe Ω) ∩ T q, g x := (Finset.mul_sum _ _ _).symm
    _ = I⁻¹ * ∑ q : ι, ∫ x in (SetLike.coe Ω) ∩ T q, f x :=
          congrArg (I⁻¹ * ·) (Finset.sum_congr rfl fun q _ ↦ (hcell q).symm)
    _ = I⁻¹ * ∫ x in (SetLike.coe Ω), f x := by rw [hsplit]

/-- **Exact partition linearization identity for `cemSensitivityMatrix`**:
`(cemSensitivityMatrix *ᵥ δσ) p = -I⁻¹ * ∫ x in Ω, piecewisePerturbation T δσ x * ⟪∇u₀^m, ∇u₀^n⟫`.
-/
theorem cemSensitivityMatrix_mulVec_apply (I : ℝ) (δσ : ι → ℝ) (p : Fin (E * (E - 3))) :
    (cemSensitivityMatrix hE hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I T *ᵥ δσ) p =
      -I⁻¹ * ∫ x in (SetLike.coe Ω),
        piecewisePerturbation T δσ x *
          ⟪W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
              (nonAdjacentPair hE p).1) x,
            W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
              (nonAdjacentPair hE p).2) x⟫_ℝ := by
  rw [cemSensitivityMatrix_eq_neg_unsigned, Matrix.neg_mulVec, Pi.neg_apply,
    unsignedSensitivityMatrix_mulVec_apply hE hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd hT_meas hT_disj
      hT_cov, neg_mul]

/-- **Quadratic discretization remainder bound for `cemSensitivityMatrix`**: under SCI admissibility
and `I ≠ 0`, when `σ := σ₀ + piecewisePerturbation T δσ ≥ σmin > 0` and
`|piecewisePerturbation T δσ| ≤ ε` a.e. on `Ω`, every row `p` satisfies
`|(cemSensitivityMatrix *ᵥ δσ) p - cemVoltageDiffVec σ p| ≤ C * ε ^ 2`. -/
theorem abs_cemSensitivityMatrix_mulVec_sub_voltageDiffVec_le
    (hconn : IsConnected (SetLike.coe Ω))
    (helec : ∀ i : Fin E, 0 < frontierMeasure Ω (elec i)) (hz : ∀ i : Fin E, 0 < z i)
    (δσ : ι → ℝ) {σmin : ℝ} (hσmin : 0 < σmin)
    {hσ_meas : AEStronglyMeasurable (fun x ↦ σ₀ x + piecewisePerturbation T δσ x)
      (volume.restrict (SetLike.coe Ω))}
    {hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe Ω),
      |σ₀ x + piecewisePerturbation T δσ x| ≤ M}
    (hσ_lb : ∀ᵐ x ∂volume.restrict (SetLike.coe Ω),
      σmin ≤ σ₀ x + piecewisePerturbation T δσ x)
    (hσ₀_lb : ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), σmin ≤ σ₀ x)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), |piecewisePerturbation T δσ x| ≤ ε)
    {I : ℝ} (hI : I ≠ 0) (p : Fin (E * (E - 3))) :
    let pair := nonAdjacentPair hE p
    |(cemSensitivityMatrix hE hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I T *ᵥ δσ) p -
        cemVoltageDiffVec hE hΩ hb elec z (fun x ↦ σ₀ x + piecewisePerturbation T δσ x) σ₀
          hσ_meas hσ_bdd hσ₀_meas hσ₀_bdd I p| ≤
      (|I|⁻¹ * (‖neighboringCemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I pair.1‖ *
        ‖neighboringCemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I pair.2‖ /
        (min σmin 1 * cemCoercivityConst hconn hΩ hb helec hz))) * ε ^ 2 := by
  dsimp only
  rw [cemSensitivityMatrix_mulVec_apply hE hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd hT_meas hT_disj
      hT_cov, cemVoltageDiffVec_apply]
  have hsub : ∀ x, (σ₀ x + piecewisePerturbation T δσ x) - σ₀ x =
      piecewisePerturbation T δσ x := fun _ ↦ add_sub_cancel_left _ _
  have hdiff' : ∀ᵐ x ∂volume.restrict (SetLike.coe Ω),
      |(σ₀ x + piecewisePerturbation T δσ x) - σ₀ x| ≤ ε :=
    hdiff.mono fun x hx ↦ by simpa only [hsub x] using hx
  have hneg :
      (-I⁻¹ * ∫ x in (SetLike.coe Ω), piecewisePerturbation T δσ x *
          ⟪W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
              (nonAdjacentPair hE p).1) x,
            W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
              (nonAdjacentPair hE p).2) x⟫_ℝ) -
        voltagePerturbation hΩ hb elec z (fun x ↦ σ₀ x + piecewisePerturbation T δσ x) σ₀
          hσ_meas hσ_bdd hσ₀_meas hσ₀_bdd I (nonAdjacentPair hE p).1 (nonAdjacentPair hE p).2 =
      -(voltagePerturbation hΩ hb elec z (fun x ↦ σ₀ x + piecewisePerturbation T δσ x) σ₀
          hσ_meas hσ_bdd hσ₀_meas hσ₀_bdd I (nonAdjacentPair hE p).1 (nonAdjacentPair hE p).2 +
        I⁻¹ * ∫ x in (SetLike.coe Ω), ((σ₀ x + piecewisePerturbation T δσ x) - σ₀ x) *
          ⟪W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
              (nonAdjacentPair hE p).1) x,
            W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
              (nonAdjacentPair hE p).2) x⟫_ℝ) := by
    simp_rw [hsub]; ring
  rw [hneg, abs_neg, mul_comm
    ‖neighboringCemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I (nonAdjacentPair hE p).1‖]
  exact abs_voltagePerturbation_add_inv_mul_integral_le hconn hΩ hb helec hz hσmin hσ_meas
    hσ_bdd hσ_lb hσ₀_meas hσ₀_bdd hσ₀_lb hε hdiff' hI (nonAdjacentPair hE p).1
    (nonAdjacentPair hE p).2

end PartitionLinearization

/-! ### 3. `256 × 256` Thorax Pixel Partition and `208 × (256 × 256)` Matrix -/

section ThoraxPixelGrid

/-- Half-open `256 × 256` pixel cell `[-0.1 + 2*i/2560, -0.1 + 2*(i+1)/2560) ×
[-0.1 + 2*j/2560, -0.1 + 2*(j+1)/2560)` in `WithLp 2 (ℝ × ℝ)` centered at
`finTwoEquivProdLp (thoraxGridPoint256 p)`. -/
def thoraxPixelCell (p : Fin 256 × Fin 256) : Set (WithLp 2 (ℝ × ℝ)) :=
  { x : WithLp 2 (ℝ × ℝ) |
    -(1 / 10 : ℝ) + 2 * (p.1 : ℝ) / 2560 ≤ x.fst ∧
      x.fst < -(1 / 10 : ℝ) + 2 * ((p.1 : ℝ) + 1) / 2560 ∧
      -(1 / 10 : ℝ) + 2 * (p.2 : ℝ) / 2560 ≤ x.snd ∧
      x.snd < -(1 / 10 : ℝ) + 2 * ((p.2 : ℝ) + 1) / 2560 }

/-- Unapplied definitional formula for `thoraxPixelCell`. -/
theorem thoraxPixelCell_def (p : Fin 256 × Fin 256) :
    thoraxPixelCell p = { x : WithLp 2 (ℝ × ℝ) |
      -(1 / 10 : ℝ) + 2 * (p.1 : ℝ) / 2560 ≤ x.fst ∧
        x.fst < -(1 / 10 : ℝ) + 2 * ((p.1 : ℝ) + 1) / 2560 ∧
        -(1 / 10 : ℝ) + 2 * (p.2 : ℝ) / 2560 ≤ x.snd ∧
        x.snd < -(1 / 10 : ℝ) + 2 * ((p.2 : ℝ) + 1) / 2560 } := by rfl

/-- Membership characterization for `thoraxPixelCell`. -/
@[simp, grind =]
theorem mem_thoraxPixelCell_iff {p : Fin 256 × Fin 256} {x : WithLp 2 (ℝ × ℝ)} :
    x ∈ thoraxPixelCell p ↔
      -(1 / 10 : ℝ) + 2 * (p.1 : ℝ) / 2560 ≤ x.fst ∧
        x.fst < -(1 / 10 : ℝ) + 2 * ((p.1 : ℝ) + 1) / 2560 ∧
        -(1 / 10 : ℝ) + 2 * (p.2 : ℝ) / 2560 ≤ x.snd ∧
        x.snd < -(1 / 10 : ℝ) + 2 * ((p.2 : ℝ) + 1) / 2560 := by rfl

/-- Every grid center `finTwoEquivProdLp (thoraxGridPoint256 p)` lies in `thoraxPixelCell p`. -/
theorem finTwoEquivProdLp_thoraxGridPoint256_mem_thoraxPixelCell (p : Fin 256 × Fin 256) :
    finTwoEquivProdLp (thoraxGridPoint256 p) ∈ thoraxPixelCell p := by
  simp only [mem_thoraxPixelCell_iff, finTwoEquivProdLp_fst, finTwoEquivProdLp_snd,
    thoraxGridPoint256_apply_zero, thoraxGridPoint256_apply_one]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Every `thoraxPixelCell p` is Borel measurable in `WithLp 2 (ℝ × ℝ)`. -/
theorem measurableSet_thoraxPixelCell (p : Fin 256 × Fin 256) :
    MeasurableSet (thoraxPixelCell p) := by
  let fx : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ x.fst
  let fy : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ x.snd
  have hfx : Continuous fx :=
    continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
  have hfy : Continuous fy :=
    continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
  have heq : thoraxPixelCell p =
      (fx ⁻¹' Ico (-(1 / 10 : ℝ) + 2 * (p.1 : ℝ) / 2560)
          (-(1 / 10 : ℝ) + 2 * ((p.1 : ℝ) + 1) / 2560)) ∩
        (fy ⁻¹' Ico (-(1 / 10 : ℝ) + 2 * (p.2 : ℝ) / 2560)
          (-(1 / 10 : ℝ) + 2 * ((p.2 : ℝ) + 1) / 2560)) := by
    ext x; simp [fx, fy, mem_Ico, and_assoc]
  rw [heq]
  exact (measurableSet_Ico.preimage hfx.measurable).inter
    (measurableSet_Ico.preimage hfy.measurable)

/-- Distinct `256 × 256` pixel cells are pairwise disjoint. -/
theorem pairwise_disjoint_thoraxPixelCell :
    Pairwise fun p q : Fin 256 × Fin 256 ↦ Disjoint (thoraxPixelCell p) (thoraxPixelCell q) := by
  intro p q hpq; rw [Set.disjoint_left]; intro x hxp hxq
  rw [mem_thoraxPixelCell_iff] at hxp hxq
  have hcoord : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra h; push Not at h; exact hpq (Prod.ext h.1 h.2)
  rcases hcoord with h1 | h2
  · rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne h1) with hlt | hlt
    · have hle : ((p.1 : ℝ) + 1) ≤ (q.1 : ℝ) := by exact_mod_cast hlt
      linarith [hxp.2.1, hxq.1]
    · have hle : ((q.1 : ℝ) + 1) ≤ (p.1 : ℝ) := by exact_mod_cast hlt
      linarith [hxq.2.1, hxp.1]
  · rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne h2) with hlt | hlt
    · have hle : ((p.2 : ℝ) + 1) ≤ (q.2 : ℝ) := by exact_mod_cast hlt
      linarith [hxp.2.2.2, hxq.2.2.1]
    · have hle : ((q.2 : ℝ) + 1) ≤ (p.2 : ℝ) := by exact_mod_cast hlt
      linarith [hxq.2.2.2, hxp.2.2.1]

/-- Distinct `256 × 256` pixel cells are pairwise a.e.-disjoint for 2D Lebesgue measure. -/
theorem pairwise_aedisjoint_thoraxPixelCell :
    Pairwise fun p q : Fin 256 × Fin 256 ↦
      AEDisjoint volume (thoraxPixelCell p) (thoraxPixelCell q) :=
  pairwise_disjoint_thoraxPixelCell.aedisjoint

private lemma exists_fin256_of_mem_halfOpen {t : ℝ} (ht0 : -(1 / 10 : ℝ) ≤ t) (ht1 : t < 1 / 10) :
    ∃ i : Fin 256,
      -(1 / 10 : ℝ) + 2 * (i : ℝ) / 2560 ≤ t ∧
        t < -(1 / 10 : ℝ) + 2 * ((i : ℝ) + 1) / 2560 := by
  let u : ℝ := 1280 * (t + 1 / 10)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu256 : u < 256 := by dsimp [u]; linarith
  let n : ℕ := Nat.floor u
  have hn_le : (n : ℝ) ≤ u := Nat.floor_le hu0
  have hn_lt : u < (n : ℝ) + 1 := Nat.lt_floor_add_one u
  refine ⟨⟨n, Nat.cast_lt.mp (hn_le.trans_lt hu256)⟩, ?_, ?_⟩ <;>
    dsimp [u] at hn_le hn_lt <;> linarith

/-- The union of all `256 × 256` pixel cells equals `[-0.1, 0.1)²`. -/
theorem iUnion_thoraxPixelCell :
    (⋃ p : Fin 256 × Fin 256, thoraxPixelCell p) =
      { x : WithLp 2 (ℝ × ℝ) |
        -(1 / 10 : ℝ) ≤ x.fst ∧ x.fst < 1 / 10 ∧
          -(1 / 10 : ℝ) ≤ x.snd ∧ x.snd < 1 / 10 } := by
  ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_thoraxPixelCell_iff]; constructor
  · rintro ⟨⟨i, j⟩, hx⟩
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hi1 : (i : ℝ) + 1 ≤ 256 := by exact_mod_cast i.2
    have hj1 : (j : ℝ) + 1 ≤ 256 := by exact_mod_cast j.2
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx0, hx1, hy0, hy1⟩
    obtain ⟨i, hi_le, hi_lt⟩ := exists_fin256_of_mem_halfOpen hx0 hx1
    obtain ⟨j, hj_le, hj_lt⟩ := exists_fin256_of_mem_halfOpen hy0 hy1
    exact ⟨(i, j), hi_le, hi_lt, hj_le, hj_lt⟩

/-- Every point in `thoraxDiskOpens = B(0, 0.1)` lies in the union of the `256 × 256` pixel
cells. -/
theorem thoraxDiskOpens_subset_iUnion_thoraxPixelCell :
    (SetLike.coe thoraxDiskOpens) ⊆ ⋃ p : Fin 256 × Fin 256, thoraxPixelCell p := by
  intro x hx; rw [SetLike.mem_coe, mem_thoraxDiskOpens_iff] at hx
  have hsq : x.fst ^ 2 + x.snd ^ 2 < (1 / 10 : ℝ) ^ 2 := by
    have hnorm : ‖x‖ ^ 2 = x.fst ^ 2 + x.snd ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    rw [← hnorm]; exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr hx
  have hx_bd : -(1 / 10 : ℝ) < x.fst ∧ x.fst < 1 / 10 :=
    abs_lt_of_sq_lt_sq' (by nlinarith [sq_nonneg x.snd]) (by norm_num)
  have hy_bd : -(1 / 10 : ℝ) < x.snd ∧ x.snd < 1 / 10 :=
    abs_lt_of_sq_lt_sq' (by nlinarith [sq_nonneg x.fst]) (by norm_num)
  rw [iUnion_thoraxPixelCell]; exact ⟨hx_bd.1.le, hx_bd.2, hy_bd.1.le, hy_bd.2⟩

/-- Almost-everywhere covering of `thoraxDiskOpens` by the `256 × 256` pixel cells. -/
theorem thoraxDiskOpens_ae_le_iUnion_thoraxPixelCell :
    (SetLike.coe thoraxDiskOpens) ≤ᵐ[volume] ⋃ p : Fin 256 × Fin 256, thoraxPixelCell p :=
  MeasureTheory.ae_subset.mpr
    (by rw [Set.sdiff_eq_empty.mpr thoraxDiskOpens_subset_iUnion_thoraxPixelCell, measure_empty])

/-- Concrete `208 × (256 × 256)` 2D thorax CEM sensitivity matrix at unit background `σ₀ = 1` and
unit current amplitude `I = 1`. -/
def thoraxSensitivityMatrix (z : Fin 16 → ℝ) : Matrix (Fin 208) (Fin 256 × Fin 256) ℝ :=
  cemSensitivityMatrix (by omega : 4 ≤ 16) isLipschitzDomainWith_thoraxDiskOpens
    isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ))
    aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1 thoraxPixelCell

/-- Unapplied definitional formula for `thoraxSensitivityMatrix`. -/
theorem thoraxSensitivityMatrix_def (z : Fin 16 → ℝ) :
    thoraxSensitivityMatrix z =
      cemSensitivityMatrix (by omega : 4 ≤ 16) isLipschitzDomainWith_thoraxDiskOpens
        isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ))
        aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1 thoraxPixelCell := by
  rfl

/-- Entrywise evaluation of `thoraxSensitivityMatrix`. -/
@[simp, grind =]
theorem thoraxSensitivityMatrix_apply (z : Fin 16 → ℝ) (p : Fin 208) (q : Fin 256 × Fin 256) :
    thoraxSensitivityMatrix z p q =
      -∫ x in (SetLike.coe thoraxDiskOpens) ∩ thoraxPixelCell q,
        ⟪W1p.gradient (neighboringPotential isLipschitzDomainWith_thoraxDiskOpens
            isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ))
            aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1
            (nonAdjacentPair (by omega : 4 ≤ 16) p).1) x,
          W1p.gradient (neighboringPotential isLipschitzDomainWith_thoraxDiskOpens
            isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ))
            aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1
            (nonAdjacentPair (by omega : 4 ≤ 16) p).2) x⟫_ℝ := by
  rw [thoraxSensitivityMatrix_def, cemSensitivityMatrix_apply, inv_one, one_mul]

/-- Exact `208`-row integral representation of `thoraxSensitivityMatrix z *ᵥ δσ` on
`thoraxDiskOpens`. -/
theorem thoraxSensitivityMatrix_mulVec_apply (z : Fin 16 → ℝ) (δσ : Fin 256 × Fin 256 → ℝ)
    (p : Fin 208) :
    (thoraxSensitivityMatrix z *ᵥ δσ) p =
      -∫ x in (SetLike.coe thoraxDiskOpens),
        piecewisePerturbation thoraxPixelCell δσ x *
          ⟪W1p.gradient (neighboringPotential isLipschitzDomainWith_thoraxDiskOpens
              isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ))
              aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1
              (nonAdjacentPair (by omega : 4 ≤ 16) p).1) x,
            W1p.gradient (neighboringPotential isLipschitzDomainWith_thoraxDiskOpens
              isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ))
              aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1
              (nonAdjacentPair (by omega : 4 ≤ 16) p).2) x⟫_ℝ := by
  rw [thoraxSensitivityMatrix_def,
    cemSensitivityMatrix_mulVec_apply (by omega : 4 ≤ 16) isLipschitzDomainWith_thoraxDiskOpens
      isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ))
      aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens)
      measurableSet_thoraxPixelCell pairwise_aedisjoint_thoraxPixelCell
      thoraxDiskOpens_ae_le_iUnion_thoraxPixelCell 1 δσ p,
    inv_one, neg_mul, one_mul]

/-- Concrete `208`-component CEM non-adjacent voltage perturbation vector comparing
`lungPhantomConductivityProd k` against unit background `1` at `I = 1`. -/
def thoraxPhantomVoltageDiff (z : Fin 16 → ℝ) (k : ℕ) : Fin 208 → ℝ :=
  cemVoltageDiffVec (by omega : 4 ≤ 16) isLipschitzDomainWith_thoraxDiskOpens
    isBounded_thoraxDiskOpens thoraxElectrodeCap z (lungPhantomConductivityProd k)
    (fun _ ↦ (1 : ℝ)) (aestronglyMeasurable_lungPhantomConductivityProd k)
    (bdd_lungPhantomConductivityProd k) aestronglyMeasurable_const
    (bdd_unitConductivity thoraxDiskOpens) 1

/-- Unapplied definitional formula for `thoraxPhantomVoltageDiff`. -/
theorem thoraxPhantomVoltageDiff_def (z : Fin 16 → ℝ) (k : ℕ) :
    thoraxPhantomVoltageDiff z k =
      cemVoltageDiffVec (by omega : 4 ≤ 16) isLipschitzDomainWith_thoraxDiskOpens
        isBounded_thoraxDiskOpens thoraxElectrodeCap z (lungPhantomConductivityProd k)
        (fun _ ↦ (1 : ℝ)) (aestronglyMeasurable_lungPhantomConductivityProd k)
        (bdd_lungPhantomConductivityProd k) aestronglyMeasurable_const
        (bdd_unitConductivity thoraxDiskOpens) 1 := by rfl

/-- Row evaluation of `thoraxPhantomVoltageDiff`. -/
@[simp, grind =]
theorem thoraxPhantomVoltageDiff_apply (z : Fin 16 → ℝ) (k : ℕ) (p : Fin 208) :
    thoraxPhantomVoltageDiff z k p =
      voltagePerturbation isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
        thoraxElectrodeCap z (lungPhantomConductivityProd k) (fun _ ↦ (1 : ℝ))
        (aestronglyMeasurable_lungPhantomConductivityProd k) (bdd_lungPhantomConductivityProd k)
        aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1
        (nonAdjacentPair (by omega : 4 ≤ 16) p).1 (nonAdjacentPair (by omega : 4 ≤ 16) p).2 := by
  rfl

/-- Quadratic linearization bound on `thoraxDiskOpens` for `thoraxSensitivityMatrix` on any
`256 × 256` pixel perturbation `δσ` satisfying `σmin ≤ 1 + δσ q` and `|δσ q| ≤ ε`. -/
theorem abs_thoraxSensitivityMatrix_mulVec_sub_le {z : Fin 16 → ℝ} (hz : ∀ m : Fin 16, 0 < z m)
    (δσ : Fin 256 × Fin 256 → ℝ) {σmin ε : ℝ} (hσmin : 0 < σmin) (hσmin1 : σmin ≤ 1)
    (hε : 0 ≤ ε) (hδσ_lb : ∀ q : Fin 256 × Fin 256, σmin ≤ 1 + δσ q)
    (hδσ_abs : ∀ q : Fin 256 × Fin 256, |δσ q| ≤ ε)
    {hσ_meas : AEStronglyMeasurable (fun x ↦ (1 : ℝ) + piecewisePerturbation thoraxPixelCell δσ x)
      (volume.restrict (SetLike.coe thoraxDiskOpens))}
    {hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe thoraxDiskOpens),
      |(1 : ℝ) + piecewisePerturbation thoraxPixelCell δσ x| ≤ M}
    (p : Fin 208) :
    let pair := nonAdjacentPair (by omega : 4 ≤ 16) p
    let u₀Cem := neighboringCemSolution isLipschitzDomainWith_thoraxDiskOpens
      isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ))
      aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1
    |(thoraxSensitivityMatrix z *ᵥ δσ) p -
        cemVoltageDiffVec (by omega : 4 ≤ 16) isLipschitzDomainWith_thoraxDiskOpens
          isBounded_thoraxDiskOpens thoraxElectrodeCap z
          (fun x ↦ (1 : ℝ) + piecewisePerturbation thoraxPixelCell δσ x)
          (fun _ ↦ (1 : ℝ)) hσ_meas hσ_bdd aestronglyMeasurable_const
          (bdd_unitConductivity thoraxDiskOpens) 1 p| ≤
      (‖u₀Cem pair.1‖ * ‖u₀Cem pair.2‖ /
        (σmin * cemCoercivityConst isConnected_thoraxDiskOpens
          isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
          thoraxElectrodeCap_pos_measure hz)) * ε ^ 2 := by
  have hσ_lb : ∀ᵐ x ∂volume.restrict (SetLike.coe thoraxDiskOpens),
      σmin ≤ (1 : ℝ) + piecewisePerturbation thoraxPixelCell δσ x := by
    refine (ae_restrict_mem thoraxDiskOpens.isOpen.measurableSet).mono fun x hx ↦ ?_
    obtain ⟨q, hxq⟩ := Set.mem_iUnion.mp (thoraxDiskOpens_subset_iUnion_thoraxPixelCell hx)
    rw [piecewisePerturbation_of_mem_disjoint pairwise_disjoint_thoraxPixelCell δσ hxq]
    exact hδσ_lb q
  have hdiff : ∀ᵐ x ∂volume.restrict (SetLike.coe thoraxDiskOpens),
      |piecewisePerturbation thoraxPixelCell δσ x| ≤ ε :=
    Filter.Eventually.of_forall
      (abs_piecewisePerturbation_le_of_disjoint pairwise_disjoint_thoraxPixelCell hε hδσ_abs)
  have hbd := abs_cemSensitivityMatrix_mulVec_sub_voltageDiffVec_le (by omega : 4 ≤ 16)
    isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens thoraxElectrodeCap z
    (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens)
    measurableSet_thoraxPixelCell pairwise_aedisjoint_thoraxPixelCell
    thoraxDiskOpens_ae_le_iUnion_thoraxPixelCell isConnected_thoraxDiskOpens
    thoraxElectrodeCap_pos_measure hz δσ hσmin (hσ_meas := hσ_meas) (hσ_bdd := hσ_bdd) hσ_lb
    (Filter.Eventually.of_forall fun _ ↦ hσmin1) hε hdiff one_ne_zero p
  simpa only [thoraxSensitivityMatrix_def, abs_one, inv_one, one_mul,
    min_eq_left hσmin1] using hbd

end ThoraxPixelGrid

/-! ### 4. End-to-End 16-Electrode `256 × 256` 2D Thorax-Lung Pipeline -/

section ThoraxEndToEndPipeline

/-- **Forward CEM well-posedness, reciprocity, and `208 × (256 × 256)` sensitivity linearization
on `thoraxDiskOpens`**: combines unique weak solvability and voltage reciprocity for both unit
background and `lungPhantomConductivityProd k`, the exact `208`-row integral representation of
`thoraxSensitivityMatrix z`, and vanishing voltage difference at zero perturbation. -/
theorem thorax_cem_forward_and_sensitivity {z : Fin 16 → ℝ} (hz : ∀ m : Fin 16, 0 < z m)
    (k : ℕ) :
    (∀ j : Fin 16,
      (∃! sol : CemSpace thoraxDiskOpens (Fin 16), IsWeakCemSolution
        isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens thoraxElectrodeCap z
        (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens)
        (neighboringCurrent 1 j) sol) ∧
      (∃! sol : CemSpace thoraxDiskOpens (Fin 16), IsWeakCemSolution
        isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens thoraxElectrodeCap z
        (lungPhantomConductivityProd k) (aestronglyMeasurable_lungPhantomConductivityProd k)
        (bdd_lungPhantomConductivityProd k) (neighboringCurrent 1 j) sol)) ∧
    (∀ j i : Fin 16,
      adjacentVoltage isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
          thoraxElectrodeCap z (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
          (bdd_unitConductivity thoraxDiskOpens) 1 j i =
        adjacentVoltage isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
          thoraxElectrodeCap z (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
          (bdd_unitConductivity thoraxDiskOpens) 1 i j ∧
      adjacentVoltage isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
          thoraxElectrodeCap z (lungPhantomConductivityProd k)
          (aestronglyMeasurable_lungPhantomConductivityProd k) (bdd_lungPhantomConductivityProd k)
          1 j i =
        adjacentVoltage isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
          thoraxElectrodeCap z (lungPhantomConductivityProd k)
          (aestronglyMeasurable_lungPhantomConductivityProd k) (bdd_lungPhantomConductivityProd k)
          1 i j) ∧
    (∀ (δσ : Fin 256 × Fin 256 → ℝ) (p : Fin 208),
      (thoraxSensitivityMatrix z *ᵥ δσ) p =
        -∫ x in (SetLike.coe thoraxDiskOpens),
          piecewisePerturbation thoraxPixelCell δσ x *
            ⟪W1p.gradient (neighboringPotential isLipschitzDomainWith_thoraxDiskOpens
                isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ))
                aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1
                (nonAdjacentPair (by omega : 4 ≤ 16) p).1) x,
              W1p.gradient (neighboringPotential isLipschitzDomainWith_thoraxDiskOpens
                isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ))
                aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1
                (nonAdjacentPair (by omega : 4 ≤ 16) p).2) x⟫_ℝ) ∧
    cemVoltageDiffVec (by omega : 4 ≤ 16) isLipschitzDomainWith_thoraxDiskOpens
      isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
      aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens)
      aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1 = 0 :=
  ⟨fun j ↦ ⟨existsUnique_thoraxDisk_unit_cemSolution hz 1 j,
      existsUnique_thoraxDisk_lungPhantom_cemSolution hz k 1 j⟩,
    fun j i ↦ ⟨thoraxDisk_unit_adjacentVoltage_symm hz 1 j i,
      thoraxDisk_lungPhantom_adjacentVoltage_symm hz k 1 j i⟩,
    fun δσ p ↦ thoraxSensitivityMatrix_mulVec_apply z δσ p,
    cemVoltageDiffVec_self (by omega : 4 ≤ 16) isLipschitzDomainWith_thoraxDiskOpens
      isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ))
      aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1⟩

/-- **End-to-end 16-electrode `256 × 256` 2D thorax-lung CEM + MNWATV/NWATV reconstruction
pipeline (Sections II, III, IV-B, V-A, V-B)**: for every model `1 ≤ k ≤ 10` and positive contact
impedance vector `hz : ∀ m : Fin 16, 0 < z m`, connects:
1. CEM forward well-posedness and exact reciprocity on `thoraxDiskOpens` for unit background and
   `lungPhantomConductivityProd k`, plus the `208 × (256 × 256)` sensitivity integral formula;
2. positive definiteness and invertibility of `sigmaUpdateMatrix`;
3. unique global optimality of the ADMM `δσ`- and `z`-subproblems;
4. fixed-weight ADMM primal-residual and dual-step convergence to `0`;
5. strict edge-weight positivity, stopping-criterion validity, and exterior preservation `= 1`;
6. non-degenerate `relativeError` against `sampledLungPhantom k`;
7. exact background recovery `= 1` at zero perturbation (`σ = 1`, `δV = 0`). -/
theorem thorax_cem_mnwatv_end_to_end {z : Fin 16 → ℝ} (hz : ∀ m : Fin 16, 0 < z m)
    (B Ωtilde : Set (Fin 256 × Fin 256)) (lamB : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10) :
    let S := thoraxSensitivityMatrix z
    let Dx := anchoredDiffX 256 256
    let Dy := anchoredDiffY 256 256
    let D := stackedDiff Dx Dy
    let δV := thoraxPhantomVoltageDiff z k
    let δV0 := cemVoltageDiffVec (by omega : 4 ≤ 16) isLipschitzDomainWith_thoraxDiskOpens
      isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
      aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens)
      aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1
    let lam : ℝ := 5 * (10 : ℝ)⁻¹ ^ 13
    let rho : ℝ := (10 : ℝ)⁻¹ ^ 10
    let delta : ℝ := 1 / 100
    let tol : ℝ := (10 : ℝ)⁻¹ ^ 5
    let maxIter : ℕ := 20
    let σ₀ : ℝ := 1
    let σhat := mnwatvReconstruct S Dx Dy B Ωtilde σ₀ δV lamB lam rho delta tol maxIter
    let σhatUnblocked := nwatvReconstruct S Dx Dy σ₀ δV lam rho delta tol maxIter
    ((∀ j : Fin 16,
      (∃! sol : CemSpace thoraxDiskOpens (Fin 16), IsWeakCemSolution
        isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens thoraxElectrodeCap z
        (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens)
        (neighboringCurrent 1 j) sol) ∧
      (∃! sol : CemSpace thoraxDiskOpens (Fin 16), IsWeakCemSolution
        isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens thoraxElectrodeCap z
        (lungPhantomConductivityProd k) (aestronglyMeasurable_lungPhantomConductivityProd k)
        (bdd_lungPhantomConductivityProd k) (neighboringCurrent 1 j) sol)) ∧
    (∀ j i : Fin 16,
      adjacentVoltage isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
          thoraxElectrodeCap z (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
          (bdd_unitConductivity thoraxDiskOpens) 1 j i =
        adjacentVoltage isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
          thoraxElectrodeCap z (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
          (bdd_unitConductivity thoraxDiskOpens) 1 i j ∧
      adjacentVoltage isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
          thoraxElectrodeCap z (lungPhantomConductivityProd k)
          (aestronglyMeasurable_lungPhantomConductivityProd k) (bdd_lungPhantomConductivityProd k)
          1 j i =
        adjacentVoltage isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
          thoraxElectrodeCap z (lungPhantomConductivityProd k)
          (aestronglyMeasurable_lungPhantomConductivityProd k) (bdd_lungPhantomConductivityProd k)
          1 i j) ∧
    (∀ (δσ : Fin 256 × Fin 256 → ℝ) (p : Fin 208), (S *ᵥ δσ) p =
      -∫ x in (SetLike.coe thoraxDiskOpens), piecewisePerturbation thoraxPixelCell δσ x *
        ⟪W1p.gradient (neighboringPotential isLipschitzDomainWith_thoraxDiskOpens
            isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ))
            aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1
            (nonAdjacentPair (by omega : 4 ≤ 16) p).1) x,
          W1p.gradient (neighboringPotential isLipschitzDomainWith_thoraxDiskOpens
            isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ))
            aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1
            (nonAdjacentPair (by omega : 4 ≤ 16) p).2) x⟫_ℝ)) ∧
    ((sigmaUpdateMatrix S D rho).PosDef ∧ IsUnit (sigmaUpdateMatrix S D rho)) ∧
    ((∀ zVec p y δσStar,
        (∀ δσ, nwatvAugLag S D δV lam rho δσStar zVec p y ≤
            nwatvAugLag S D δV lam rho δσ zVec p y) ↔
          δσStar = sigmaUpdate S D δV rho zVec y) ∧
      (∀ δσNext (p : Fin 2 × (Fin 256 × Fin 256) → ℝ), (∀ idx, 0 ≤ p idx) → ∀ y zStar,
        (∀ zVec, nwatvAugLag S D δV lam rho δσNext zStar p y ≤
            nwatvAugLag S D δV lam rho δσNext zVec p y) ↔
          zStar = zUpdate D lam rho δσNext p y)) ∧
    (∀ (p : Fin 2 × (Fin 256 × Fin 256) → ℝ), (∀ idx, 0 < p idx) →
      ∀ s₀ : (Fin 256 × Fin 256 → ℝ) × (Fin 2 × (Fin 256 × Fin 256) → ℝ) ×
          (Fin 2 × (Fin 256 × Fin 256) → ℝ),
        Tendsto (fun n : ℕ ↦
            Matrix.vecL2NormSq (((fixedWeightAdmmStep S D δV lam rho p)^[n + 1] s₀).2.1 -
              D *ᵥ ((fixedWeightAdmmStep S D δV lam rho p)^[n + 1] s₀).1))
          atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦
            Matrix.vecL2NormSq (((fixedWeightAdmmStep S D δV lam rho p)^[n + 1] s₀).2.1 -
              ((fixedWeightAdmmStep S D δV lam rho p)^[n] s₀).2.1))
          atTop (𝓝 0)) ∧
    ((∀ (v : Fin 208 → ℝ) idx,
        0 < (mnwatvLoopState S Dx Dy Ωtilde v lam rho delta tol maxIter).2.2.1 idx) ∧
      (∀ q, q ∉ Ωtilde → σhat q = 1) ∧
      (∀ v : Fin 208 → ℝ,
        1 ≤ mnwatvLoopSteps S Dx Dy Ωtilde v lam rho delta tol maxIter ∧
          mnwatvLoopSteps S Dx Dy Ωtilde v lam rho delta tol maxIter ≤ 19 ∧
          (mnwatvLoopSteps S Dx Dy Ωtilde v lam rho delta tol maxIter < 19 →
            mnwatvStoppedEarly S Dx Dy Ωtilde v lam rho delta tol maxIter = true ∧
            stepChangeNorm (mnwatvLoopState S Dx Dy Ωtilde v lam rho delta tol maxIter).1
              ((mnwatvStep S Dx Dy Ωtilde v lam rho delta)^[
                mnwatvLoopSteps S Dx Dy Ωtilde v lam rho delta tol maxIter - 1]
                  (admmInitState (Fin 256 × Fin 256))).1 < tol))) ∧
    (0 < Real.sqrt (Matrix.vecL2NormSq (sampledLungPhantom k)) ∧
      (sampledLungPhantom k (0, 0) = 1 ∧ sampledLungPhantom k (179, 115) = 11 / 10 ∧
        sampledLungPhantom k (76, 115) = 11 / 10) ∧
      (0 ≤ relativeError σhat (sampledLungPhantom k) ∧
        (relativeError σhat (sampledLungPhantom k) = 0 ↔ σhat = sampledLungPhantom k)) ∧
      (0 ≤ relativeError σhatUnblocked (sampledLungPhantom k) ∧
        (relativeError σhatUnblocked (sampledLungPhantom k) = 0 ↔
          σhatUnblocked = sampledLungPhantom k))) ∧
    (δV0 = 0 ∧
      mnwatvReconstruct S Dx Dy B Ωtilde σ₀ δV0 lamB lam rho delta tol maxIter = (fun _ ↦ 1) ∧
      nwatvReconstruct S Dx Dy σ₀ δV0 lam rho delta tol maxIter = (fun _ ↦ 1)) := by
  intro S Dx Dy D δV δV0 lam rho delta tol maxIter σ₀ σhat σhatUnblocked
  have hlam : 0 < lam := by norm_num [lam]
  have hrho : 0 < rho := by norm_num [rho]
  have hdelta : 0 < delta := by norm_num [delta]
  have hM : 2 ≤ maxIter := by norm_num [maxIter]
  have hker := hasJointTrivialKernel_stackedDiff_anchored 256 256 S
  have hne : sampledLungPhantom k ≠ 0 := sampledLungPhantom_ne_zero k
  rcases thorax_cem_forward_and_sensitivity hz k with ⟨hwp, hsymm, hsens, hδV0⟩
  refine ⟨⟨hwp, hsymm, hsens⟩,
    ⟨sigmaUpdateMatrix_anchored_posDef 256 256 S hrho,
     isUnit_sigmaUpdateMatrix_anchored 256 256 S hrho⟩,
    ⟨fun zVec p y δσStar ↦ isMin_nwatvAugLag_sigma_anchored_iff 256 256 S δV lam hrho zVec p y
       δσStar,
     fun δσNext p hp y zStar ↦ isMin_nwatvAugLag_z_iff_eq_zUpdate S D δV hlam.le hrho δσNext hp y
       zStar⟩,
    fun p hp s₀ ↦ ⟨tendsto_fixedWeightAdmmStep_anchored_primal_residual_zero 256 256 S δV hlam hrho
        hp s₀,
      tendsto_fixedWeightAdmmStep_anchored_dual_step_zero 256 256 S δV hlam hrho hp s₀⟩,
    ⟨fun v idx ↦ mnwatvLoopState_weight_pos S Dx Dy Ωtilde v lam rho hdelta tol maxIter idx,
     fun q hq ↦ mnwatvReconstruct_of_notMem S Dx Dy B σ₀ δV lamB lam rho delta tol maxIter hq,
     fun v ↦ ⟨one_le_mnwatvLoopSteps S Dx Dy Ωtilde v lam rho delta tol hM,
       mnwatvLoopSteps_le S Dx Dy Ωtilde v lam rho delta tol maxIter,
       fun hlt ↦ ⟨(mnwatvLoop_stopping_criterion S Dx Dy Ωtilde v lam rho delta tol hlt).2.1,
         (mnwatvLoop_stopping_criterion S Dx Dy Ωtilde v lam rho delta tol hlt).2.2⟩⟩⟩,
    ⟨Real.sqrt_pos.mpr (Matrix.vecL2NormSq_pos_iff.mpr hne),
     sampledLungPhantom_values_of_mem_models hk1 hk10,
     ⟨relativeError_nonneg σhat hne, relativeError_eq_zero_iff hne⟩,
     ⟨relativeError_nonneg σhatUnblocked hne, relativeError_eq_zero_iff hne⟩⟩,
    ⟨hδV0, ?_, ?_⟩⟩
  · have hδV0' : δV0 = 0 := hδV0
    rw [hδV0']
    exact mnwatvReconstruct_zero_voltage hker B Ωtilde σ₀ lamB lam hrho delta tol maxIter
  · have hδV0' : δV0 = 0 := hδV0
    rw [hδV0']
    exact nwatvReconstruct_zero_voltage hker σ₀ lam hrho delta tol maxIter

/-- **1024-element mesh specialization (`208 × 1024`) on the 16-electrode 2D thorax disk
(Section V-B, line 362)**: for any measurable, a.e.-disjoint `1024`-element partition
`T : Fin 1024 → Set (WithLp 2 (ℝ × ℝ))` covering `thoraxDiskOpens` and any difference
matrices `Dx, Dy` satisfying `Matrix.HasJointTrivialKernel S (stackedDiff Dx Dy)`, connects
the `208 × 1024` sensitivity linearization identity, quadratic perturbation bound, ADMM
optimality, fixed-weight convergence, and MNWATV/NWATV reconstruction guarantees. -/
theorem thorax_fem1024_cem_sensitivity_and_mnwatv {z : Fin 16 → ℝ}
    (hz : ∀ m : Fin 16, 0 < z m)
    {T : Fin 1024 → Set (WithLp 2 (ℝ × ℝ))} (hT_meas : ∀ q : Fin 1024, MeasurableSet (T q))
    (hT_disj : Pairwise fun q₁ q₂ : Fin 1024 ↦ AEDisjoint volume (T q₁) (T q₂))
    (hT_cov : (SetLike.coe thoraxDiskOpens) ≤ᵐ[volume] ⋃ q : Fin 1024, T q)
    (Dx Dy : Matrix (Fin 1024) (Fin 1024) ℝ)
    (hker : Matrix.HasJointTrivialKernel
      (cemSensitivityMatrix (by omega : 4 ≤ 16) isLipschitzDomainWith_thoraxDiskOpens
        isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ))
        aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1 T)
      (stackedDiff Dx Dy))
    (B Ωtilde : Set (Fin 1024)) (lamB : ℝ) (k : ℕ) :
    let S := cemSensitivityMatrix (by omega : 4 ≤ 16) isLipschitzDomainWith_thoraxDiskOpens
      isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ))
      aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1 T
    let D := stackedDiff Dx Dy
    let δV := thoraxPhantomVoltageDiff z k
    let δV0 := cemVoltageDiffVec (by omega : 4 ≤ 16) isLipschitzDomainWith_thoraxDiskOpens
      isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
      aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens)
      aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1
    let lam : ℝ := 5 * (10 : ℝ)⁻¹ ^ 13
    let rho : ℝ := (10 : ℝ)⁻¹ ^ 10
    let delta : ℝ := 1 / 100
    let tol : ℝ := (10 : ℝ)⁻¹ ^ 5
    let maxIter : ℕ := 20
    let σ₀ : ℝ := 1
    (∀ (δσ : Fin 1024 → ℝ) (p : Fin 208),
      (S *ᵥ δσ) p =
        -∫ x in (SetLike.coe thoraxDiskOpens),
          piecewisePerturbation T δσ x *
            ⟪W1p.gradient (neighboringPotential isLipschitzDomainWith_thoraxDiskOpens
                isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ))
                aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1
                (nonAdjacentPair (by omega : 4 ≤ 16) p).1) x,
              W1p.gradient (neighboringPotential isLipschitzDomainWith_thoraxDiskOpens
                isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ))
                aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1
                (nonAdjacentPair (by omega : 4 ≤ 16) p).2) x⟫_ℝ) ∧
    (∀ (δσ : Fin 1024 → ℝ) {σmin ε : ℝ} (hσmin : 0 < σmin) (hσmin1 : σmin ≤ 1)
      (hε : 0 ≤ ε)
      (hσ_lb : ∀ᵐ x ∂volume.restrict (SetLike.coe thoraxDiskOpens),
        σmin ≤ 1 + piecewisePerturbation T δσ x)
      (hdiff : ∀ᵐ x ∂volume.restrict (SetLike.coe thoraxDiskOpens),
        |piecewisePerturbation T δσ x| ≤ ε)
      (hσ_meas : AEStronglyMeasurable (fun x ↦ (1 : ℝ) + piecewisePerturbation T δσ x)
        (volume.restrict (SetLike.coe thoraxDiskOpens)))
      (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe thoraxDiskOpens),
        |(1 : ℝ) + piecewisePerturbation T δσ x| ≤ M)
      (p : Fin 208),
      let pair := nonAdjacentPair (by omega : 4 ≤ 16) p
      let u₀Cem := neighboringCemSolution isLipschitzDomainWith_thoraxDiskOpens
        isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ))
        aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1
      |(S *ᵥ δσ) p -
          cemVoltageDiffVec (by omega : 4 ≤ 16) isLipschitzDomainWith_thoraxDiskOpens
            isBounded_thoraxDiskOpens thoraxElectrodeCap z
            (fun x ↦ (1 : ℝ) + piecewisePerturbation T δσ x) (fun _ ↦ (1 : ℝ))
            hσ_meas hσ_bdd aestronglyMeasurable_const
            (bdd_unitConductivity thoraxDiskOpens) 1 p| ≤
        (‖u₀Cem pair.1‖ * ‖u₀Cem pair.2‖ /
          (σmin * cemCoercivityConst isConnected_thoraxDiskOpens
            isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
            thoraxElectrodeCap_pos_measure hz)) * ε ^ 2) ∧
    ((sigmaUpdateMatrix S D rho).PosDef ∧ IsUnit (sigmaUpdateMatrix S D rho)) ∧
    ((∀ zVec p y δσStar,
        (∀ δσ, nwatvAugLag S D δV lam rho δσStar zVec p y ≤
            nwatvAugLag S D δV lam rho δσ zVec p y) ↔
          δσStar = sigmaUpdate S D δV rho zVec y) ∧
      (∀ δσNext (p : Fin 2 × Fin 1024 → ℝ), (∀ idx, 0 ≤ p idx) → ∀ y zStar,
        (∀ zVec, nwatvAugLag S D δV lam rho δσNext zStar p y ≤
            nwatvAugLag S D δV lam rho δσNext zVec p y) ↔
          zStar = zUpdate D lam rho δσNext p y)) ∧
    (∀ (p : Fin 2 × Fin 1024 → ℝ), (∀ idx, 0 < p idx) →
      ∀ s₀ : (Fin 1024 → ℝ) × (Fin 2 × Fin 1024 → ℝ) × (Fin 2 × Fin 1024 → ℝ),
        Tendsto (fun n : ℕ ↦
            Matrix.vecL2NormSq (((fixedWeightAdmmStep S D δV lam rho p)^[n + 1] s₀).2.1 -
              D *ᵥ ((fixedWeightAdmmStep S D δV lam rho p)^[n + 1] s₀).1))
          atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦
            Matrix.vecL2NormSq (((fixedWeightAdmmStep S D δV lam rho p)^[n + 1] s₀).2.1 -
              ((fixedWeightAdmmStep S D δV lam rho p)^[n] s₀).2.1))
          atTop (𝓝 0)) ∧
    (δV0 = 0 ∧
      mnwatvReconstruct S Dx Dy B Ωtilde σ₀ δV0 lamB lam rho delta tol maxIter =
        (fun _ ↦ 1) ∧
      nwatvReconstruct S Dx Dy σ₀ δV0 lam rho delta tol maxIter = (fun _ ↦ 1)) := by
  intro S D δV δV0 lam rho delta tol maxIter σ₀
  have hlam : 0 < lam := by norm_num [lam]
  have hrho : 0 < rho := by norm_num [rho]
  have hδV0 : δV0 = 0 := cemVoltageDiffVec_self ..
  refine ⟨fun δσ p ↦ ?_,
    fun δσ σmin ε hσmin hσmin1 hε hσ_lb hdiff hσ_meas hσ_bdd p ↦ ?_,
    ⟨sigmaUpdateMatrix_posDef hker hrho, isUnit_sigmaUpdateMatrix hker hrho⟩,
    ⟨fun zVec p y δσStar ↦
        isMin_nwatvAugLag_sigma_iff_eq_sigmaUpdate hker δV lam hrho zVec p y δσStar,
      fun δσNext p hp y zStar ↦
        isMin_nwatvAugLag_z_iff_eq_zUpdate S D δV hlam.le hrho δσNext hp y zStar⟩,
    fun p hp s₀ ↦
      ⟨tendsto_fixedWeightAdmmStep_primal_residual_zero hker δV hlam hrho hp s₀,
        tendsto_fixedWeightAdmmStep_dual_step_zero hker δV hlam hrho hp s₀⟩,
    ⟨hδV0, ?_, ?_⟩⟩
  · simpa only [neg_mul, inv_one, one_mul] using cemSensitivityMatrix_mulVec_apply
      (by omega : 4 ≤ 16) isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
      thoraxElectrodeCap z (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
      (bdd_unitConductivity thoraxDiskOpens) hT_meas hT_disj hT_cov 1 δσ p
  · have hbound := abs_cemSensitivityMatrix_mulVec_sub_voltageDiffVec_le (by omega : 4 ≤ 16)
      isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens thoraxElectrodeCap z
      (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens)
      hT_meas hT_disj hT_cov isConnected_thoraxDiskOpens thoraxElectrodeCap_pos_measure hz
      δσ hσmin (hσ_meas := hσ_meas) (hσ_bdd := hσ_bdd) hσ_lb
      (Filter.Eventually.of_forall fun _ ↦ hσmin1) hε hdiff one_ne_zero p
    simpa only [abs_one, inv_one, one_mul, min_eq_left hσmin1] using hbound
  · rw [hδV0]
    exact mnwatvReconstruct_zero_voltage hker B Ωtilde σ₀ lamB lam hrho delta tol maxIter
  · rw [hδV0]
    exact nwatvReconstruct_zero_voltage hker σ₀ lam hrho delta tol maxIter

private example :
    let T : Fin 1024 → Set (WithLp 2 (ℝ × ℝ)) := fun q ↦
      { x | -(1 / 10 : ℝ) + 2 * (q : ℝ) / 10240 ≤ x.fst ∧
        x.fst < -(1 / 10 : ℝ) + 2 * ((q : ℝ) + 1) / 10240 }
    let z : Fin 16 → ℝ := fun _ ↦ 1
    let S := cemSensitivityMatrix (by omega : 4 ≤ 16) isLipschitzDomainWith_thoraxDiskOpens
      isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ))
      aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1 T
    let D := stackedDiff (1 : Matrix (Fin 1024) (Fin 1024) ℝ) 0
    (sigmaUpdateMatrix S D ((10 : ℝ)⁻¹ ^ 10)).PosDef ∧
      IsUnit (sigmaUpdateMatrix S D ((10 : ℝ)⁻¹ ^ 10)) := by
  intro T z S D
  have hT_meas : ∀ q : Fin 1024, MeasurableSet (T q) := fun q ↦ by
    let fx : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ x.fst
    have hfx : Continuous fx :=
      continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
    have heq : T q = fx ⁻¹' Ico (-(1 / 10 : ℝ) + 2 * (q : ℝ) / 10240)
        (-(1 / 10 : ℝ) + 2 * ((q : ℝ) + 1) / 10240) := by
      ext x; simp [T, fx, mem_Ico]
    rw [heq]
    exact measurableSet_Ico.preimage hfx.measurable
  have hT_disj : Pairwise fun q₁ q₂ : Fin 1024 ↦ AEDisjoint volume (T q₁) (T q₂) :=
    fun q₁ q₂ hq ↦ Disjoint.aedisjoint <| Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      simp only [T, Set.mem_ofPred_eq] at hx₁ hx₂
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hq) with hlt | hlt
      · have hle : ((q₁ : ℝ) + 1) ≤ (q₂ : ℝ) := by exact_mod_cast hlt
        linarith [hx₁.2, hx₂.1]
      · have hle : ((q₂ : ℝ) + 1) ≤ (q₁ : ℝ) := by exact_mod_cast hlt
        linarith [hx₂.2, hx₁.1]
  have hT_cov : (SetLike.coe thoraxDiskOpens) ≤ᵐ[volume] ⋃ q : Fin 1024, T q := by
    refine MeasureTheory.ae_subset.mpr ?_
    rw [Set.sdiff_eq_empty.mpr ?_, measure_empty]
    intro x hx; rw [SetLike.mem_coe, mem_thoraxDiskOpens_iff] at hx
    have hnorm : ‖x‖ ^ 2 = x.fst ^ 2 + x.snd ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hsq : x.fst ^ 2 + x.snd ^ 2 < (1 / 10 : ℝ) ^ 2 :=
      hnorm ▸ (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr hx
    have hx_bd : -(1 / 10 : ℝ) < x.fst ∧ x.fst < 1 / 10 :=
      abs_lt_of_sq_lt_sq' (by nlinarith [sq_nonneg x.snd]) (by norm_num)
    let u : ℝ := 5120 * (x.fst + 1 / 10)
    have hu0 : 0 ≤ u := by dsimp [u]; linarith [hx_bd.1]
    have hu1024 : u < 1024 := by dsimp [u]; linarith [hx_bd.2]
    let n : ℕ := Nat.floor u
    have hn_le : (n : ℝ) ≤ u := Nat.floor_le hu0
    have hn_lt : u < (n : ℝ) + 1 := Nat.lt_floor_add_one u
    exact Set.mem_iUnion.mpr ⟨⟨n, Nat.cast_lt.mp (hn_le.trans_lt hu1024)⟩,
      ⟨by dsimp [u] at hn_le; linarith, by dsimp [u] at hn_lt; linarith⟩⟩
  have hker : Matrix.HasJointTrivialKernel S D :=
    Matrix.HasJointTrivialKernel.of_right_injective S fun u v huv ↦ funext fun q ↦ by
      have hq := congr_fun huv (0, q)
      simpa [D] using hq
  exact (thorax_fem1024_cem_sensitivity_and_mnwatv (fun _ ↦ zero_lt_one)
    hT_meas hT_disj hT_cov 1 0 hker ∅ Set.univ 1 1).2.2.1

end ThoraxEndToEndPipeline

end Papers.arxiv_2203_00250
