module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polona Durcik and Mario Stipčić,
   "Quantitative bounds for products of simplices in subsets of the unit cube",
   arXiv:2206.10004 (2022-06-20), https://arxiv.org/abs/2206.10004. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10004.CountingForms
public import Papers.arxiv_2206_10004.Defs
public import Papers.arxiv_2206_10004.ErrorSuperposition
public import Papers.arxiv_2206_10004.MultilinearConfig
public import Papers.arxiv_2206_10004.MultilinearConvolution
public import Papers.arxiv_2206_10004.SimplexMeasure

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Error Form Superposition Infrastructure and Symmetrized Simplex Bounds

This module defines the Gaussian superposition parameter measures `betaSliceMeasure` and
`betaMeasure`, the permuted scaling tuple `betaTilde`, and the spatial integrand slices
`errorSpatialForm` and `thetaTildeSpatial`, establishes joint measurability and uniform bounds for
`thetaTildeSpatial`, and proves the permutation-invariant single-simplex superposition estimate
`simplexMeasure_perm_lastPartial_le_superposition`.

## Main declarations

- `betaSliceMeasure`, `betaMeasure`, `ae_gt_one_betaMeasure`, `lintegral_betaMeasure_inv_sq`
- `betaTilde` and evaluation/positivity API
- `errorSpatialForm`, `errorIntegralForm_eq_integral_errorSpatialForm`
- `thetaTildeSpatial`, `thetaTildeForm_eq_integral_thetaTildeSpatial`, `thetaTildeSpatial_nonneg`
- `integrable_thetaTildeSpatial_integrand`, `thetaTildeSpatial_le`
- `ofReal_thetaTildeSpatial_eq_lintegral`, `measurable_thetaTildeSpatial_joint`
- `simplexMeasure_perm_lastPartial_le_superposition`

## Source correspondence

Formalizes the superposition parameter setup and spatial form slices of Section 4
(`\eqref{guassianineq}`–`\eqref{mainbound}`, lines 378–424) in
`main.tex` (Polona Durcik and Mario Stipčić,
*Quantitative bounds for products of simplices in subsets of the unit cube*, arXiv:2206.10004v1).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_10004

open MeasureTheory Metric Set
open scoped BigOperators ENNReal

/-! ### Superposition Parameter Measures and `betaTilde` -/

section BetaParameters

/-- Product Lebesgue measure restricted to `(1, ∞)^d` for Gaussian superposition parameters. -/
def betaSliceMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Ioi (1 : ℝ))

/-- Definitional unfolding of `betaSliceMeasure`. -/
lemma betaSliceMeasure_def (d : ℕ) :
    betaSliceMeasure d = Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Ioi (1 : ℝ)) := by rfl

/-- `betaSliceMeasure d` is sigma-finite. -/
lemma sigmaFinite_betaSliceMeasure (d : ℕ) : SigmaFinite (betaSliceMeasure d) := by
  rw [betaSliceMeasure_def]
  infer_instance

/-- Nested product measure on `(i : Fin n) → Fin (k i) → ℝ` restricted to `(1, ∞)`. -/
def betaMeasure {n : ℕ} (k : Fin n → ℕ) : Measure ((i : Fin n) → Fin (k i) → ℝ) :=
  Measure.pi fun i ↦ betaSliceMeasure (k i)

/-- Definitional unfolding of `betaMeasure`. -/
lemma betaMeasure_def {n : ℕ} (k : Fin n → ℕ) :
    betaMeasure k = Measure.pi fun i ↦ betaSliceMeasure (k i) := by rfl

/-- `betaMeasure k` is sigma-finite. -/
lemma sigmaFinite_betaMeasure {n : ℕ} (k : Fin n → ℕ) : SigmaFinite (betaMeasure k) := by
  have : ∀ i, SigmaFinite (betaSliceMeasure (k i)) := fun i ↦ sigmaFinite_betaSliceMeasure (k i)
  rw [betaMeasure_def]
  infer_instance

private lemma ae_gt_one_Ioi : ∀ᵐ x : ℝ ∂volume.restrict (Set.Ioi (1 : ℝ)), 1 < x :=
  ae_restrict_mem measurableSet_Ioi

private lemma qmp_eval_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (i₀ : ι) :
    QuasiMeasurePreserving (fun x : ∀ i, α i ↦ x i₀) (Measure.pi μ) (μ i₀) := by
  classical
  exact Measure.quasiMeasurePreserving_fst.comp
    (TauCeti.measurePreserving_piSplitAt μ i₀).quasiMeasurePreserving

private lemma ae_gt_one_betaSliceMeasure (d : ℕ) :
    ∀ᵐ βi ∂betaSliceMeasure d, ∀ r : Fin d, 1 < βi r := by
  rw [betaSliceMeasure_def, ae_all_iff]
  intro r
  exact (qmp_eval_pi (fun _ : Fin d ↦ volume.restrict (Set.Ioi (1 : ℝ))) r).ae ae_gt_one_Ioi

/-- Almost every parameter tuple `β` under `betaMeasure k` satisfies `1 < β i r` everywhere. -/
lemma ae_gt_one_betaMeasure {n : ℕ} (k : Fin n → ℕ) :
    ∀ᵐ β ∂betaMeasure k, ∀ i r, 1 < β i r := by
  have : ∀ i, SigmaFinite (betaSliceMeasure (k i)) := fun i ↦ sigmaFinite_betaSliceMeasure (k i)
  rw [betaMeasure_def, ae_all_iff]
  intro i
  exact (qmp_eval_pi (fun j ↦ betaSliceMeasure (k j)) i).ae (ae_gt_one_betaSliceMeasure (k i))

private lemma lintegral_Ioi_one_rpow_neg_two :
    ∫⁻ x : ℝ, ENNReal.ofReal (x ^ (-2 : ℝ)) ∂(volume.restrict (Set.Ioi (1 : ℝ))) = 1 := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] fun t : ℝ ↦ t ^ (-2 : ℝ) :=
    (ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun t ht ↦ Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

/-- Total `betaMeasure` mass of `∏ i r, (β i r) ^ (-2)` equals `1`. -/
lemma lintegral_betaMeasure_inv_sq {n : ℕ} (k : Fin n → ℕ) :
    ∫⁻ β, ENNReal.ofReal (∏ i : Fin n, ∏ r : Fin (k i), (β i r) ^ (-2 : ℝ))
      ∂betaMeasure k = 1 := by
  have : ∀ i, SigmaFinite (betaSliceMeasure (k i)) := fun i ↦ sigmaFinite_betaSliceMeasure (k i)
  have hmeas_slice : ∀ d, Measurable (fun βi : Fin d → ℝ ↦
      ENNReal.ofReal (∏ r : Fin d, (βi r) ^ (-2 : ℝ))) := fun d ↦
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun r _ ↦
      (measurable_pi_apply r).pow_const (-2 : ℝ))
  have houter : (fun β : (i : Fin n) → Fin (k i) → ℝ ↦
      ENNReal.ofReal (∏ i : Fin n, ∏ r : Fin (k i), (β i r) ^ (-2 : ℝ))) =ᵐ[betaMeasure k]
      fun β ↦ ∏ i : Fin n, ENNReal.ofReal (∏ r : Fin (k i), (β i r) ^ (-2 : ℝ)) := by
    filter_upwards [ae_gt_one_betaMeasure k] with β hβ
    exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      Finset.prod_nonneg fun r _ ↦ Real.rpow_nonneg (zero_lt_one.trans (hβ i r)).le _
  rw [lintegral_congr_ae houter, betaMeasure_def,
    TauCeti.lintegral_fintype_prod_eq_prod _ fun i ↦ hmeas_slice (k i)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hinner : (fun βi : Fin (k i) → ℝ ↦
      ENNReal.ofReal (∏ r : Fin (k i), (βi r) ^ (-2 : ℝ))) =ᵐ[betaSliceMeasure (k i)]
      fun βi ↦ ∏ r : Fin (k i), ENNReal.ofReal ((βi r) ^ (-2 : ℝ)) := by
    filter_upwards [ae_gt_one_betaSliceMeasure (k i)] with βi hβi
    exact ENNReal.ofReal_prod_of_nonneg fun r _ ↦
      Real.rpow_nonneg (zero_lt_one.trans (hβi r)).le _
  rw [lintegral_congr_ae hinner, betaSliceMeasure_def]
  rw [TauCeti.lintegral_fintype_prod_eq_prod _
    (f := fun (_ : Fin (k i)) (x : ℝ) ↦ ENNReal.ofReal (x ^ (-2 : ℝ)))
    (fun _ ↦ ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-2 : ℝ)))]
  simp only [lintegral_Ioi_one_rpow_neg_two, Finset.prod_const_one]

/-- Adjusted superposition scaling parameters `β̃` inserting `1` at `(v, w.succ)` and `(i, 0)`
for `i ≠ v`, while placing `β v w` at `(v, 0)`. -/
def betaTilde {n : ℕ} {k : Fin n → ℕ} (v : Fin n) (w : Fin (k v))
    (β : (i : Fin n) → Fin (k i) → ℝ) (i : Fin n) (r : Fin (k i + 1)) : ℝ :=
  Fin.cases
    (if i = v then β v w else 1)
    (fun u ↦ if hi : i = v then (if (hi ▸ u) = w then 1 else β v (hi ▸ u)) else β i u)
    r

/-- Evaluation of `betaTilde` at `(v, 0)`. -/
@[simp]
lemma betaTilde_self_zero {n : ℕ} {k : Fin n → ℕ} (v : Fin n) (w : Fin (k v))
    (β : (i : Fin n) → Fin (k i) → ℝ) :
    betaTilde v w β v 0 = β v w := by
  simp [betaTilde]

/-- Evaluation of `betaTilde` at `(v, w.succ)`. -/
@[simp]
lemma betaTilde_self_succ_self {n : ℕ} {k : Fin n → ℕ} (v : Fin n) (w : Fin (k v))
    (β : (i : Fin n) → Fin (k i) → ℝ) :
    betaTilde v w β v w.succ = 1 := by
  simp [betaTilde]

/-- Evaluation of `betaTilde` at `(v, u.succ)` when `u ≠ w`. -/
@[simp]
lemma betaTilde_self_succ_ne {n : ℕ} {k : Fin n → ℕ} (v : Fin n) (w : Fin (k v))
    (β : (i : Fin n) → Fin (k i) → ℝ) {u : Fin (k v)} (hu : u ≠ w) :
    betaTilde v w β v u.succ = β v u := by
  simp [betaTilde, hu]

/-- Evaluation of `betaTilde` at `(i, 0)` when `i ≠ v`. -/
@[simp]
lemma betaTilde_ne_zero {n : ℕ} {k : Fin n → ℕ} (v : Fin n) (w : Fin (k v))
    (β : (i : Fin n) → Fin (k i) → ℝ) {i : Fin n} (hi : i ≠ v) :
    betaTilde v w β i 0 = 1 := by
  simp [betaTilde, hi]

/-- Evaluation of `betaTilde` at `(i, u.succ)` when `i ≠ v`. -/
@[simp]
lemma betaTilde_ne_succ {n : ℕ} {k : Fin n → ℕ} (v : Fin n) (w : Fin (k v))
    (β : (i : Fin n) → Fin (k i) → ℝ) {i : Fin n} (hi : i ≠ v) (u : Fin (k i)) :
    betaTilde v w β i u.succ = β i u := by
  simp [betaTilde, hi]

/-- Positivity of `betaTilde` whenever every coordinate of `β` is positive. -/
lemma betaTilde_pos {n : ℕ} {k : Fin n → ℕ} (v : Fin n) (w : Fin (k v))
    {β : (i : Fin n) → Fin (k i) → ℝ} (hβ : ∀ i r, 0 < β i r) :
    ∀ i r, 0 < betaTilde v w β i r := by
  intro i r
  induction r using Fin.cases with
  | zero =>
    rcases eq_or_ne i v with rfl | hi
    · simpa using hβ i w
    · simp [hi]
  | succ u =>
    rcases eq_or_ne i v with rfl | hi
    · rcases eq_or_ne u w with rfl | hu
      · simp
      · simpa [hu] using hβ i u
    · simpa [hi] using hβ i u

/-- Coordinatewise measurability of `betaTilde` under a measurable family `f`. -/
lemma measurable_betaTilde_apply {α : Type*} [MeasurableSpace α]
    {n : ℕ} {k : Fin n → ℕ} (v : Fin n) (w : Fin (k v))
    {f : α → (i : Fin n) → Fin (k i) → ℝ} (hf : Measurable f)
    (i : Fin n) (r : Fin (k i + 1)) :
    Measurable (fun a ↦ betaTilde v w (f a) i r) := by
  have hcoord : ∀ j u, Measurable (fun a ↦ f a j u) := fun j u ↦
    (measurable_pi_apply u).comp ((measurable_pi_apply j).comp hf)
  induction r using Fin.cases with
  | zero =>
    by_cases hi : i = v
    · subst hi; simp only [betaTilde_self_zero]; exact hcoord i w
    · simp only [betaTilde_ne_zero v w _ hi]; exact measurable_const
  | succ u =>
    by_cases hi : i = v
    · subst hi
      by_cases hu : u = w
      · subst hu; simp only [betaTilde_self_succ_self]; exact measurable_const
      · have heq : (fun a ↦ betaTilde i w (f a) i u.succ) = fun a ↦ f a i u := by
          ext a; exact betaTilde_self_succ_ne i w (f a) hu
        rw [heq]; exact hcoord i u
    · have heq : (fun a ↦ betaTilde v w (f a) i u.succ) = fun a ↦ f a i u := by
        ext a; exact betaTilde_ne_succ v w (f a) hi u
      rw [heq]; exact hcoord i u

end BetaParameters

/-! ### Spatial Error and `thetaTildeSpatial` Slices -/

section SpatialForms

/-- Inner spatial integral appearing inside `errorIntegralForm` at scale `t`. -/
def errorSpatialForm {n : ℕ} {k : Fin n → ℕ}
    (V : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i)))
    (v : Fin n) (lam t : ℝ) (A : Set (TargetSpace k)) : ℝ :=
  ∫ x : ConfigSpace k k,
    hypergraphProdInd A x *
      (simplexMeasureConvLaplacian (V v) lam (t * lam) (diffConfig x v) *
        ∏ i ∈ Finset.univ.erase v,
          simplexMeasureConvGaussian (V i) lam (t * lam) (diffConfig x i))

/-- Definitional unfolding of `errorSpatialForm`. -/
lemma errorSpatialForm_def {n : ℕ} {k : Fin n → ℕ}
    (V : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i)))
    (v : Fin n) (lam t : ℝ) (A : Set (TargetSpace k)) :
    errorSpatialForm V v lam t A =
      ∫ x : ConfigSpace k k,
        hypergraphProdInd A x *
          (simplexMeasureConvLaplacian (V v) lam (t * lam) (diffConfig x v) *
            ∏ i ∈ Finset.univ.erase v,
              simplexMeasureConvGaussian (V i) lam (t * lam) (diffConfig x i)) := by rfl

/-- Rewriting `errorIntegralForm` as the `dt / t` integral of `errorSpatialForm`. -/
lemma errorIntegralForm_eq_integral_errorSpatialForm {n : ℕ} {k : Fin n → ℕ}
    (V : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i)))
    (v : Fin n) (lam a b : ℝ) (A : Set (TargetSpace k)) :
    errorIntegralForm V v lam a b A =
      ∫ t in a..b, t⁻¹ * errorSpatialForm V v lam t A := by
  simp only [errorIntegralForm_def, errorSpatialForm_def]

/-- Spatial slice of `thetaTildeForm k v w m (unitGaussian (k v + 1))` at scale `s`. -/
def thetaTildeSpatial {n : ℕ} {k : Fin n → ℕ} (v : Fin n) (w : Fin (k v))
    (m : Fin (k v + 1)) (s : ℝ) (α : (i : Fin n) → Fin (k i + 1) → ℝ)
    (A : Set (TargetSpace k)) : ℝ :=
  ∫ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w,
    (unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp.2) *
      |innerOscInt m (s * α v w.succ) A qp.1 qp.2.2| *
      muWeightDensity k v w (unitGaussian (k v + 1)) s α qp.1 qp.2

/-- Definitional unfolding of `thetaTildeSpatial`. -/
lemma thetaTildeSpatial_def {n : ℕ} {k : Fin n → ℕ} (v : Fin n) (w : Fin (k v))
    (m : Fin (k v + 1)) (s : ℝ) (α : (i : Fin n) → Fin (k i + 1) → ℝ)
    (A : Set (TargetSpace k)) :
    thetaTildeSpatial v w m s α A =
      ∫ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w,
        (unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp.2) *
          |innerOscInt m (s * α v w.succ) A qp.1 qp.2.2| *
          muWeightDensity k v w (unitGaussian (k v + 1)) s α qp.1 qp.2 := by rfl

/-- Rewriting `thetaTildeForm` with `unitGaussian` as the `ds / s` integral of
`thetaTildeSpatial`. -/
lemma thetaTildeForm_eq_integral_thetaTildeSpatial {n : ℕ} {k : Fin n → ℕ}
    (v : Fin n) (w : Fin (k v)) (m : Fin (k v + 1)) (a b : ℝ)
    (α : (i : Fin n) → Fin (k i + 1) → ℝ) (A : Set (TargetSpace k)) :
    thetaTildeForm k v w m (unitGaussian (k v + 1)) a b α A =
      ∫ s in a..b, s⁻¹ * thetaTildeSpatial v w m s α A := by
  rw [thetaTildeForm_def]
  congr 1 with s
  congr 1
  rw [thetaTildeSpatial_def]
  congr 1 with qp
  rw [innerOscInt_eq_filter]

/-- Nonnegativity of `thetaTildeSpatial` for positive scale parameters. -/
lemma thetaTildeSpatial_nonneg {n : ℕ} {k : Fin n → ℕ} (v : Fin n) (w : Fin (k v))
    (m : Fin (k v + 1)) {s : ℝ} (hs : 0 < s)
    {α : (i : Fin n) → Fin (k i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    (A : Set (TargetSpace k)) :
    0 ≤ thetaTildeSpatial v w m s α A := by
  rw [thetaTildeSpatial_def]
  refine integral_nonneg fun qp ↦ mul_nonneg
    (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (abs_nonneg _))
    (muWeightDensity_nonneg (fun _ ↦ unitGaussian_nonneg _) hs hα qp.1 qp.2)

/-- Integrability of the integrand defining `thetaTildeSpatial`. -/
lemma integrable_thetaTildeSpatial_integrand {n : ℕ} {k : Fin n → ℕ}
    (v : Fin n) (w : Fin (k v)) (m : Fin (k v + 1)) {s : ℝ} (hs : 0 < s)
    {α : (i : Fin n) → Fin (k i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    {A : Set (TargetSpace k)} (hA : MeasurableSet A) :
    Integrable (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w ↦
      (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
        |innerOscInt m (s * α v w.succ) A qp.1 qp.2.2| *
        muWeightDensity k v w (unitGaussian (k v + 1)) s α qp.1 qp.2) volume := by
  let M : ℝ := ∫ y : EuclideanSpace ℝ (Fin (k v + 1)), |unitGaussianPartial (k v + 1) m y|
  have hbase : Integrable (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w ↦
      M * ((unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
        muWeightDensity k v w (unitGaussian (k v + 1)) s α qp.1 qp.2)) volume :=
    (integrable_cs2_qp v w (integrable_unitGaussian _) (fun _ ↦ unitGaussian_nonneg _)
      hs hα).const_mul M
  have hmeas : AEStronglyMeasurable
      (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w ↦
        (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
          |innerOscInt m (s * α v w.succ) A qp.1 qp.2.2| *
          muWeightDensity k v w (unitGaussian (k v + 1)) s α qp.1 qp.2) volume := by
    have hm1 : Measurable (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w ↦
        (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2)) :=
      (measurable_one.indicator (measurableSet_unitCubeProd k)).comp
        (measurable_restOrigin.comp measurable_snd)
    have hm2 : Measurable (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w ↦
        |innerOscInt m (s * α v w.succ) A qp.1 qp.2.2|) :=
      continuous_abs.measurable.comp
        ((measurable_innerOscInt m (s * α v w.succ) hA).comp
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    have hm3 := aestronglyMeasurable_muWeightDensity (k := k) (l := k) v w
      (integrable_unitGaussian (k v + 1)) s α
    exact (hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).mul hm3
  refine hbase.mono' hmeas (ae_of_all _ fun qp ↦ ?_)
  have hmu := muWeightDensity_nonneg (k := k) (l := k) (ψ := unitGaussian (k v + 1))
    (fun y ↦ unitGaussian_nonneg y) hs hα qp.1 qp.2
  have hind : 0 ≤ (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hosc := abs_innerOscInt_le (k := k) (l := k) (v := v) m
    (mul_pos hs (hα v w.succ)) A qp.1 qp.2.2
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hind (abs_nonneg _)) hmu)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hosc hind) hmu).trans_eq
    (by ring)

/-- Uniform upper bound on `thetaTildeSpatial` independent of `s`, `α`, and `A`. -/
lemma thetaTildeSpatial_le {n : ℕ} {k : Fin n → ℕ}
    (v : Fin n) (w : Fin (k v)) (m : Fin (k v + 1)) {s : ℝ} (hs : 0 < s)
    {α : (i : Fin n) → Fin (k i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    {A : Set (TargetSpace k)} (hA : MeasurableSet A) :
    thetaTildeSpatial v w m s α A ≤
      ∫ y : EuclideanSpace ℝ (Fin (k v + 1)), |unitGaussianPartial (k v + 1) m y| := by
  let M : ℝ := ∫ y : EuclideanSpace ℝ (Fin (k v + 1)), |unitGaussianPartial (k v + 1) m y|
  rw [thetaTildeSpatial_def]
  calc
    ∫ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w,
        (unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp.2) *
          |innerOscInt m (s * α v w.succ) A qp.1 qp.2.2| *
          muWeightDensity k v w (unitGaussian (k v + 1)) s α qp.1 qp.2
      ≤ ∫ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w,
          M * ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp.2) *
            muWeightDensity k v w (unitGaussian (k v + 1)) s α qp.1 qp.2) := by
        refine integral_mono
          (integrable_thetaTildeSpatial_integrand v w m hs hα hA)
          ((integrable_cs2_qp v w (integrable_unitGaussian _) (fun _ ↦ unitGaussian_nonneg _)
            hs hα).const_mul M) fun qp ↦ ?_
        have hmu := muWeightDensity_nonneg (k := k) (l := k) (ψ := unitGaussian (k v + 1))
          (fun y ↦ unitGaussian_nonneg y) hs hα qp.1 qp.2
        have hind : 0 ≤ (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have hosc := abs_innerOscInt_le (k := k) (l := k) (v := v) m
          (mul_pos hs (hα v w.succ)) A qp.1 qp.2.2
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hosc hind) hmu).trans_eq
          (by ring)
    _ = M * (∫ y : EuclideanSpace ℝ (Fin (k v + 1)), unitGaussian (k v + 1) y) := by
        rw [integral_const_mul,
          integral_cs2_qp v w (integrable_unitGaussian _) (fun _ ↦ unitGaussian_nonneg _) hs hα]
    _ = M := by rw [integral_unitGaussian, mul_one]

/-- Expressing `ENNReal.ofReal (thetaTildeSpatial ...)` as a `lintegral`. -/
lemma ofReal_thetaTildeSpatial_eq_lintegral {n : ℕ} {k : Fin n → ℕ}
    (v : Fin n) (w : Fin (k v)) (m : Fin (k v + 1)) {s : ℝ} (hs : 0 < s)
    {α : (i : Fin n) → Fin (k i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    {A : Set (TargetSpace k)} (hA : MeasurableSet A) :
    ENNReal.ofReal (thetaTildeSpatial v w m s α A) =
      ∫⁻ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w,
        ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp.2) *
          |innerOscInt m (s * α v w.succ) A qp.1 qp.2.2| *
          muWeightDensity k v w (unitGaussian (k v + 1)) s α qp.1 qp.2) := by
  rw [thetaTildeSpatial_def]
  refine ofReal_integral_eq_lintegral_ofReal
    (integrable_thetaTildeSpatial_integrand v w m hs hα hA) (ae_of_all _ fun qp ↦ ?_)
  exact mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (abs_nonneg _))
    (muWeightDensity_nonneg (k := k) (l := k)
      (fun _ ↦ unitGaussian_nonneg (d := k v + 1) _) hs hα qp.1 qp.2)

private lemma measurable_muWeightDensity_joint {n : ℕ} {k : Fin n → ℕ}
    (v : Fin n) (w : Fin (k v)) :
    Measurable (fun sbqp : (ℝ × ((i : Fin n) → Fin (k i) → ℝ)) ×
        (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w) ↦
      muWeightDensity k v w (unitGaussian (k v + 1)) sbqp.1.1
        (betaTilde v w sbqp.1.2) sbqp.2.1 sbqp.2.2) := by
  let Ω := (ℝ × ((i : Fin n) → Fin (k i) → ℝ)) ×
    (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w)
  let s_fn : Ω → ℝ := fun p ↦ p.1.1
  let β_fn : Ω → (i : Fin n) → Fin (k i) → ℝ := fun p ↦ p.1.2
  have hs_m : Measurable s_fn := measurable_fst.comp measurable_fst
  have hbt : ∀ i r, Measurable (fun p ↦ betaTilde v w (β_fn p) i r) :=
    measurable_betaTilde_apply v w (measurable_snd.comp measurable_fst)
  have hrk : ∀ {d : ℕ} (t_fn : Ω → ℝ) (x_fn : Ω → EuclideanSpace ℝ (Fin d)),
      Measurable t_fn → Measurable x_fn →
      Measurable (fun p ↦ rescaledKernel d (t_fn p) (unitGaussian d) (x_fn p)) := by
    intro d t_fn x_fn ht hx
    simp only [rescaledKernel_apply]
    exact (ht.pow_const _).mul ((continuous_unitGaussian d).measurable.comp (ht.inv.smul hx))
  have hq : Measurable (fun p : (ℝ × ((i : Fin n) → Fin (k i) → ℝ)) ×
      (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w) ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  have hp_orig : Measurable (fun p : (ℝ × ((i : Fin n) → Fin (k i) → ℝ)) ×
      (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w) ↦ p.2.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hp_v : ∀ r : {r // r ≠ w}, Measurable (fun p : (ℝ × ((i : Fin n) → Fin (k i) → ℝ)) ×
      (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w) ↦ p.2.2.1.2 r) := fun r ↦
    (measurable_pi_apply r).comp
      (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hp_o : ∀ (i : {i // i ≠ v}) (r : Fin (k i.1 + 1)),
      Measurable (fun p : (ℝ × ((i : Fin n) → Fin (k i) → ℝ)) ×
        (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w) ↦ p.2.2.2 i r) := fun i r ↦
    (measurable_pi_apply r).comp ((measurable_pi_apply i).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hmu_eq : (fun p : (ℝ × ((i : Fin n) → Fin (k i) → ℝ)) ×
        (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w) ↦
        muWeightDensity k v w (unitGaussian (k v + 1)) (s_fn p)
          (betaTilde v w (β_fn p)) p.2.1 p.2.2) = fun p ↦
      (rescaledKernel (k v + 1) (s_fn p * betaTilde v w (β_fn p) v 0) (unitGaussian (k v + 1))
          (p.2.2.1.1 - p.2.1) *
        ∏ r : {r // r ≠ w}, rescaledKernel (k v + 1)
          (s_fn p * betaTilde v w (β_fn p) v r.1.succ) (unitGaussian (k v + 1))
          (p.2.2.1.2 r - p.2.2.1.1)) *
      ∏ i : {i // i ≠ v}, ∏ r : Fin (k i.1), rescaledKernel (k i.1 + 1)
        (s_fn p * betaTilde v w (β_fn p) i.1 r.succ) (unitGaussian (k i.1 + 1))
        (p.2.2.2 i r.succ - p.2.2.2 i 0) := by
    ext p
    simp only [muWeightDensity_apply, prodRescaledGaussian_apply]
  rw [hmu_eq]
  refine ((hrk _ _ (hs_m.mul (hbt v 0)) (hp_orig.sub hq)).mul
    (Finset.measurable_prod _ fun r _ ↦
      hrk _ _ (hs_m.mul (hbt v r.1.succ)) ((hp_v r).sub hp_orig))).mul ?_
  refine Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun r _ ↦ ?_
  exact hrk _ _ (hs_m.mul (hbt i.1 r.succ)) ((hp_o i r.succ).sub (hp_o i 0))

private lemma measurable_thetaTilde_integrand_joint {n : ℕ} {k : Fin n → ℕ}
    (v : Fin n) (w : Fin (k v)) (m : Fin (k v + 1))
    {A : Set (TargetSpace k)} (hA : MeasurableSet A) :
    Measurable (fun sbqp : (ℝ × ((i : Fin n) → Fin (k i) → ℝ)) ×
        (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w) ↦
      ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin sbqp.2.2) *
        |innerOscInt m (sbqp.1.1 * betaTilde v w sbqp.1.2 v w.succ) A sbqp.2.1 sbqp.2.2.2| *
        muWeightDensity k v w (unitGaussian (k v + 1)) sbqp.1.1
          (betaTilde v w sbqp.1.2) sbqp.2.1 sbqp.2.2)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  have hm1 : Measurable (fun sbqp : (ℝ × ((i : Fin n) → Fin (k i) → ℝ)) ×
      (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w) ↦
      (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin sbqp.2.2)) :=
    (measurable_one.indicator (measurableSet_unitCubeProd k)).comp
      (measurable_restOrigin.comp (measurable_snd.comp measurable_snd))
  have hm2 : Measurable (fun sbqp : (ℝ × ((i : Fin n) → Fin (k i) → ℝ)) ×
      (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w) ↦
      |innerOscInt m (sbqp.1.1 * betaTilde v w sbqp.1.2 v w.succ) A
        sbqp.2.1 sbqp.2.2.2|) := by
    have heq : (fun sbqp : (ℝ × ((i : Fin n) → Fin (k i) → ℝ)) ×
          (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w) ↦
          |innerOscInt m (sbqp.1.1 * betaTilde v w sbqp.1.2 v w.succ) A
            sbqp.2.1 sbqp.2.2.2|) =
        fun sbqp ↦ |innerOscInt m (sbqp.1.1 * 1) A sbqp.2.1 sbqp.2.2.2| := by
      ext sbqp; rw [betaTilde_self_succ_self]
    rw [heq]
    exact continuous_abs.measurable.comp ((measurable_innerOscInt_joint m 1 hA).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  exact (hm1.mul hm2).mul (measurable_muWeightDensity_joint v w)

/-- Joint measurability in `(s, β)` of the `ENNReal` spatial `thetaTilde` integral. -/
lemma measurable_thetaTildeSpatial_joint {n : ℕ} {k : Fin n → ℕ}
    (v : Fin n) (w : Fin (k v)) (m : Fin (k v + 1))
    {A : Set (TargetSpace k)} (hA : MeasurableSet A) :
    Measurable (fun sb : ℝ × ((i : Fin n) → Fin (k i) → ℝ) ↦
      ∫⁻ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w,
        ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp.2) *
          |innerOscInt m (sb.1 * betaTilde v w sb.2 v w.succ) A qp.1 qp.2.2| *
          muWeightDensity k v w (unitGaussian (k v + 1)) sb.1
            (betaTilde v w sb.2) qp.1 qp.2)) := by
  have : SigmaFinite (volume : Measure (ConfigRest k k v w)) := sigmaFinite_configRest k k v w
  exact Measurable.lintegral_prod_right' (measurable_thetaTilde_integrand_joint v w m hA)

end SpatialForms

/-! ### Permutation Symmetry for Single-Simplex Superposition -/

section PermutedSimplex

private lemma simplexMeasure_perm_lastPartial_fixed {d : ℕ} (hd : 0 < d)
    (v : Fin d → EuclideanSpace ℝ (Fin d)) (hv : LinearIndependent ℝ v)
    (w : Fin d) (m_coord : Fin (d + 1)) :
    ∃ C > 0, ∀ {eps s r_pref r_last lam : ℝ},
      0 < eps → eps ≤ 1 → 0 < s →
      15 * s ≤ r_pref → r_pref ≤ 64 * s →
      15 * s ≤ r_last → r_last ≤ 64 * s →
      0 < lam → lam ≤ 64 * eps⁻¹ * s →
      ∀ y : Fin d → EuclideanSpace ℝ (Fin (d + 1)),
        ENNReal.ofReal (∫ p : Fin d → EuclideanSpace ℝ (Fin (d + 1)),
            |rescaledKernel (d + 1) r_last (unitGaussianPartial (d + 1) m_coord) (y w - p w)| *
              ∏ r ∈ Finset.univ.erase w,
                rescaledKernel (d + 1) r_pref (unitGaussian (d + 1)) (y r - p r)
            ∂simplexMeasure v lam) ≤
          ENNReal.ofReal (C * eps ^ (-((d * (d + 2) : ℕ) : ℝ))) *
            ∫⁻ β : Fin d → ℝ, ENNReal.ofReal (∏ r : Fin d,
              rescaledKernel (d + 1) (β r * s) (unitGaussian (d + 1)) (y r) *
                (β r) ^ (-2 : ℝ))
              ∂betaSliceMeasure d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap w (Fin.last m)
  let v' : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := v ∘ σ
  obtain ⟨C, hC, hsuper⟩ := simplexMeasure_lastPartial_le_superposition v' m_coord
  refine ⟨C, hC, fun {eps s r_pref r_last lam} heps0 heps1 hs hrp1 hrp2 hrl1 hrl2 hlam0 hlam1
      y ↦ ?_⟩
  have hv' : LinearIndependent ℝ v' := hv.comp σ σ.injective
  have hv_eq : v' ∘ σ = v := by ext r; simp [v', σ]
  have hmap : simplexMeasure v lam =
      (simplexMeasure v' lam).map (fun p r ↦ p (σ r)) := by
    conv_lhs => rw [← hv_eq]
    exact simplexMeasure_map_perm hv' hlam0 σ
  have hmeas_perm : Measurable (fun (p : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 2))) r ↦
      p (σ r)) :=
    Measurable.of_eval fun r ↦ measurable_pi_apply (σ r)
  let F : (Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 2))) → ℝ := fun p ↦
    |rescaledKernel (m + 2) r_last (unitGaussianPartial (m + 2) m_coord) (y w - p w)| *
      ∏ r ∈ Finset.univ.erase w,
        rescaledKernel (m + 2) r_pref (unitGaussian (m + 2)) (y r - p r)
  have hF_meas : AEStronglyMeasurable F (Measure.map (fun p r ↦ p (σ r))
      (simplexMeasure v' lam)) := by
    refine Continuous.aestronglyMeasurable ?_
    refine (continuous_abs.comp ((continuous_const.mul
      ((continuous_unitGaussianPartial (m + 2) m_coord).comp (continuous_const_smul r_last⁻¹))).comp
      (continuous_const.sub (continuous_apply w)))).mul ?_
    exact continuous_finsetProd _ fun r _ ↦ (continuous_const.mul
      ((continuous_unitGaussian (m + 2)).comp (continuous_const_smul r_pref⁻¹))).comp
      (continuous_const.sub (continuous_apply r))
  have himg : Finset.univ.image (fun i : Fin m ↦ σ i.castSucc) = Finset.univ.erase w := by
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    constructor
    · rintro ⟨i, rfl⟩ hr
      have h1 : σ i.castSucc = σ (Fin.last m) := by rw [hr]; simp [σ]
      exact Fin.castSucc_ne_last i (σ.injective h1)
    · intro hr
      have hne_last : σ r ≠ Fin.last m := by
        intro hlast
        have h1 : σ (σ r) = σ (Fin.last m) := congrArg σ hlast
        simp only [Equiv.swap_apply_self, σ, Equiv.swap_apply_right] at h1
        exact hr h1
      refine ⟨(σ r).castPred hne_last, ?_⟩
      simp [σ]
  have hF_int_eq : ∫ p, F p ∂simplexMeasure v lam =
      ∫ p : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 2)),
        |rescaledKernel (m + 2) r_last (unitGaussianPartial (m + 2) m_coord)
            (y w - p (Fin.last m))| *
          ∏ i : Fin m, rescaledKernel (m + 2) r_pref (unitGaussian (m + 2))
            (y (σ i.castSucc) - p i.castSucc)
        ∂simplexMeasure v' lam := by
    rw [hmap, integral_map hmeas_perm.aemeasurable hF_meas]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [F]
    rw [show σ w = Fin.last m from Equiv.swap_apply_left _ _]
    congr 1
    conv_lhs => rw [← himg, Finset.prod_image (fun a _ b _ hab ↦
      Fin.castSucc_injective m (σ.injective hab))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [σ]
  rw [hF_int_eq]
  have hbound := hsuper heps0 heps1 hs hrp1 hrp2 hrl1 hrl2 hlam0 hlam1
    (fun i ↦ y (σ i.castSucc)) (y w)
  refine hbound.trans_eq ?_
  congr 1
  have hsnoc : ∀ i : Fin (m + 1),
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (m + 2)))
        (fun j : Fin m ↦ y (σ j.castSucc)) (y w) i = y (σ i) := fun i ↦ by
    induction i using Fin.lastCases with
    | last => simp [σ]
    | cast j => simp
  have h_ae_lhs : (fun β : Fin (m + 1) → ℝ ↦ ENNReal.ofReal (∏ i : Fin (m + 1),
        rescaledKernel (m + 2) (β i * s) (unitGaussian (m + 2))
          (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (m + 2)))
            (fun j : Fin m ↦ y (σ j.castSucc)) (y w) i) * (β i) ^ (-2 : ℝ)))
      =ᵐ[betaSliceMeasure (m + 1)]
      fun β ↦ ∏ i : Fin (m + 1), ENNReal.ofReal
        (rescaledKernel (m + 2) (β i * s) (unitGaussian (m + 2)) (y (σ i)) *
          (β i) ^ (-2 : ℝ)) := by
    filter_upwards [ae_gt_one_betaSliceMeasure (m + 1)] with β hβ
    simp_rw [hsnoc]
    exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ mul_nonneg
      (rescaledKernel_nonneg (mul_pos (zero_lt_one.trans (hβ i)) hs).le unitGaussian_nonneg _)
      (Real.rpow_nonneg (zero_lt_one.trans (hβ i)).le _)
  have h_ae_rhs : (fun β : Fin (m + 1) → ℝ ↦ ENNReal.ofReal (∏ r : Fin (m + 1),
        rescaledKernel (m + 2) (β r * s) (unitGaussian (m + 2)) (y r) * (β r) ^ (-2 : ℝ)))
      =ᵐ[betaSliceMeasure (m + 1)]
      fun β ↦ ∏ r : Fin (m + 1), ENNReal.ofReal
        (rescaledKernel (m + 2) (β r * s) (unitGaussian (m + 2)) (y r) *
          (β r) ^ (-2 : ℝ)) := by
    filter_upwards [ae_gt_one_betaSliceMeasure (m + 1)] with β hβ
    exact ENNReal.ofReal_prod_of_nonneg fun r _ ↦ mul_nonneg
      (rescaledKernel_nonneg (mul_pos (zero_lt_one.trans (hβ r)) hs).le unitGaussian_nonneg _)
      (Real.rpow_nonneg (zero_lt_one.trans (hβ r)).le _)
  have hmeas_g : ∀ z : EuclideanSpace ℝ (Fin (m + 2)), Measurable (fun x : ℝ ↦
      ENNReal.ofReal (rescaledKernel (m + 2) (x * s) (unitGaussian (m + 2)) z * x ^ (-2 : ℝ))) :=
    fun z ↦ ENNReal.measurable_ofReal.comp
      ((((measurable_id.mul_const s).pow_const _).mul
        ((continuous_unitGaussian (m + 2)).measurable.comp
          ((measurable_id.mul_const s).inv.smul measurable_const))).mul
        (measurable_id.pow_const (-2 : ℝ)))
  rw [← betaSliceMeasure_def (m + 1), lintegral_congr_ae h_ae_lhs,
    lintegral_congr_ae h_ae_rhs, betaSliceMeasure_def,
    TauCeti.lintegral_fintype_prod_eq_prod _ (fun i ↦ hmeas_g (y (σ i))),
    TauCeti.lintegral_fintype_prod_eq_prod _ (fun r ↦ hmeas_g (y r))]
  exact Equiv.prod_comp σ fun r ↦
    ∫⁻ x : ℝ, ENNReal.ofReal
      (rescaledKernel (m + 2) (x * s) (unitGaussian (m + 2)) (y r) * x ^ (-2 : ℝ))
      ∂volume.restrict (Set.Ioi (1 : ℝ))

/-- **Uniform permutation-invariant single-simplex last-partial Gaussian superposition bound.** -/
theorem simplexMeasure_perm_lastPartial_le_superposition {d : ℕ} (hd : 0 < d)
    (v : Fin d → EuclideanSpace ℝ (Fin d)) (hv : LinearIndependent ℝ v) :
    ∃ C > 0, ∀ (w : Fin d) (m_coord : Fin (d + 1)) {eps s r_pref r_last lam : ℝ},
      0 < eps → eps ≤ 1 → 0 < s →
      15 * s ≤ r_pref → r_pref ≤ 64 * s →
      15 * s ≤ r_last → r_last ≤ 64 * s →
      0 < lam → lam ≤ 64 * eps⁻¹ * s →
      ∀ y : Fin d → EuclideanSpace ℝ (Fin (d + 1)),
        ENNReal.ofReal (∫ p : Fin d → EuclideanSpace ℝ (Fin (d + 1)),
            |rescaledKernel (d + 1) r_last (unitGaussianPartial (d + 1) m_coord) (y w - p w)| *
              ∏ r ∈ Finset.univ.erase w,
                rescaledKernel (d + 1) r_pref (unitGaussian (d + 1)) (y r - p r)
            ∂simplexMeasure v lam) ≤
          ENNReal.ofReal (C * eps ^ (-((d * (d + 2) : ℕ) : ℝ))) *
            ∫⁻ β : Fin d → ℝ, ENNReal.ofReal (∏ r : Fin d,
              rescaledKernel (d + 1) (β r * s) (unitGaussian (d + 1)) (y r) *
                (β r) ^ (-2 : ℝ))
              ∂betaSliceMeasure d := by
  choose C hC_pos hbd using fun p : Fin d × Fin (d + 1) ↦
    simplexMeasure_perm_lastPartial_fixed hd v hv p.1 p.2
  let Cmax : ℝ := ∑ p : Fin d × Fin (d + 1), C p
  have hCmax : 0 < Cmax := by
    let w₀ : Fin d := ⟨0, hd⟩
    exact Finset.sum_pos (fun p _ ↦ hC_pos p) ⟨(w₀, 0), Finset.mem_univ _⟩
  refine ⟨Cmax, hCmax, fun w m_coord {eps s r_pref r_last lam} heps0 heps1 hs hrp1 hrp2
      hrl1 hrl2 hlam0 hlam1 y ↦ ?_⟩
  have hle : C (w, m_coord) ≤ Cmax :=
    Finset.single_le_sum (fun p _ ↦ (hC_pos p).le) (Finset.mem_univ (w, m_coord))
  refine (hbd (w, m_coord) heps0 heps1 hs hrp1 hrp2 hrl1 hrl2 hlam0 hlam1 y).trans ?_
  gcongr

end PermutedSimplex

end Papers.arxiv_2206_10004

end
end
