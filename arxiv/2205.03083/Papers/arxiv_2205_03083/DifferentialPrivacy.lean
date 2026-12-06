module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Bakas, Antonis Michalas, "Heal
   the Privacy: Functional Encryption and Privacy-Preserving Analytics", arXiv:2205.03083,
   https://arxiv.org/abs/2205.03083. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import CslibFrontier.Privacy.DifferentialPrivacy.Sensitivity
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Probability.Distributions.Laplace.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2205_03083.MIFE
import TauCeti.Probability.Distributions.Laplace.Affine

/-!
# Differential Privacy of the Laplace Mechanism and `PSFE.Read`

This module formalizes Section 4.2 (Differential Privacy: Definitions 2–5) and Section 7.3
(Differential Privacy Theorem, `main.tex:612-630`) of *Heal the Privacy: Functional Encryption
and Privacy-Preserving Analytics* (`arXiv:2205.03083`, `main.tex`),
reusing `TauCeti.Probability.Distributions.Laplace.Basic` and
`CslibFrontier.Privacy.DifferentialPrivacy.{Basic,Hamming,Sensitivity}`.

## Main definitions

* `Papers.arxiv_2205_03083.NeighbouringDatasets`: Definition 2 (`main.tex:369-374`),
  `ℓ₁`-adjacency `‖DS - DS'‖₁ ≤ 1` for count/numerical datasets `ι → ℕ`.
* `Papers.arxiv_2205_03083.EpsDP`, `DatasetEpsDP`: Definition 3 (`main.tex:376-384`),
  measure-theoretic `ε`-differential privacy for arbitrary measurable output
  spaces (bridged to `Cslib.Privacy.DifferentiallyPrivate` on discrete `PMF` mechanisms).
* `Papers.arxiv_2205_03083.laplaceMechanism`: Definition 5 (`main.tex:404-410`), the Laplace
  mechanism `q(DS) + Y` with `Y ~ Lap(0, b)` using `TauCeti.Probability.laplaceMeasure`.
* `Papers.arxiv_2205_03083.psfeReadMechanism`, `psfeReadMifeL1Mechanism`,
  `psfeReadMifeLinearMechanism`: output distributions of `PSFE.Read` (`main.tex:503-510, 612-630`)
  when the Master Authority adds Laplace noise `e ~ Lap(0, b)` to the functional key `sk_f`.

## Main results

* `Papers.arxiv_2205_03083.neighbouringDatasets_iff_l1Norm_le_one`,
  `neighbouringDatasets_imp_hammingAdjacent`, `neighbouringDatasets_iff_eq_or_exists_single_diff`:
  characterizations of `ℓ₁`-neighbouring datasets and bridge to `Cslib.Privacy.HammingAdjacent`.
* `Papers.arxiv_2205_03083.epsDP_toMeasure_iff_differentiallyPrivate`: equivalence between
  measure-level `EpsDP` and `Cslib.Privacy.DifferentiallyPrivate` for discrete mechanisms.
* `Papers.arxiv_2205_03083.literal_defDP_vacuous_counterexample`: witness showing the literal
  RHS typo `DS` in `main.tex:381` holds vacuously for the non-private identity mechanism.
* `Papers.arxiv_2205_03083.laplacePDFReal_formula`, `laplace_mean_zero`,
  `laplace_variance_eq`: Definition 4 (`main.tex:392-400`) recalled from `TauCeti`.
* `Papers.arxiv_2205_03083.laplacePDFReal_ratio_le_exp`, `laplaceMechanism_epsDP`:
  pointwise density-ratio bound (`main.tex:628`) and full measure-theoretic `ε`-DP of the
  Laplace mechanism (`main.tex:412`).
* `Papers.arxiv_2205_03083.psfeRead_epsDP`, `psfeReadMifeL1_epsDP`,
  `psfeReadMifeLinear_epsDP`: Section 7.3 Theorem (`main.tex:612-630`), proving `PSFE.Read`
  is `ε`-differentially private both for general sensitivity-bounded queries and concretely
  for Algorithm 1 / `MIFE_{ℓ₁}` subset-sum and linear queries.
* `Papers.arxiv_2205_03083.psfeRead_dp_witness`: non-degenerate intended-domain witness on
  the four-patient age vector of Table 1 (`main.tex:249-273`).
-/

public section

namespace Papers.arxiv_2205_03083

open MeasureTheory ProbabilityTheory TauCeti.Probability Cslib.Privacy
open scoped ENNReal

/-! ### Definition 2: Neighbouring Datasets (`main.tex:369-374`) -/

/-- Two datasets `ds, ds' : ι → ℕ` are neighbouring (Definition 2, `main.tex:369-374`) if
their `ℓ₁`-distance satisfies `‖ds - ds'‖₁ ≤ 1`. -/
def NeighbouringDatasets {ι : Type*} [Fintype ι] (ds ds' : ι → ℕ) : Prop :=
  ∑ i : ι, |(ds i : ℝ) - (ds' i : ℝ)| ≤ 1

/-- `NeighbouringDatasets` is reflexive. -/
theorem neighbouringDatasets_refl {ι : Type*} [Fintype ι] (ds : ι → ℕ) :
    NeighbouringDatasets ds ds := by
  simp [NeighbouringDatasets]

/-- `NeighbouringDatasets` is symmetric. -/
theorem neighbouringDatasets_symm {ι : Type*} [Fintype ι] {ds ds' : ι → ℕ}
    (h : NeighbouringDatasets ds ds') : NeighbouringDatasets ds' ds := by
  simpa only [NeighbouringDatasets, abs_sub_comm] using h

/-- `NeighbouringDatasets` is equivalent to the `PiLp 1` (`ℓ₁`) norm of the difference being at
most `1`. -/
theorem neighbouringDatasets_iff_l1Norm_le_one {ι : Type*} [Fintype ι] (ds ds' : ι → ℕ) :
    NeighbouringDatasets ds ds' ↔
      ‖WithLp.toLp 1 (fun i : ι ↦ (ds i : ℝ)) - WithLp.toLp 1 (fun i : ι ↦ (ds' i : ℝ))‖ ≤ 1 := by
  rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, PiLp.sub_apply, Real.norm_eq_abs, one_div_one,
    NeighbouringDatasets]

/-- `NeighbouringDatasets` is equivalent to the integer `ℓ₁` sum being at most `1`. -/
theorem neighbouringDatasets_iff_int_sum_le_one {ι : Type*} [Fintype ι] (ds ds' : ι → ℕ) :
    NeighbouringDatasets ds ds' ↔ ∑ i : ι, |(ds i : ℤ) - (ds' i : ℤ)| ≤ 1 := by
  unfold NeighbouringDatasets
  have hcast : (∑ i : ι, |(ds i : ℝ) - (ds' i : ℝ)|) =
      ((∑ i : ι, |(ds i : ℤ) - (ds' i : ℤ)| : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact_mod_cast (rfl : |(ds i : ℤ) - (ds' i : ℤ)| = |(ds i : ℤ) - (ds' i : ℤ)|)
  rw [hcast]
  exact_mod_cast Iff.rfl

/-- `ℓ₁`-neighbouring datasets in `ℕ^ι` are `HammingAdjacent` in `Cslib.Privacy`. -/
theorem neighbouringDatasets_imp_hammingAdjacent {ι : Type*} [Fintype ι] {ds ds' : ι → ℕ}
    (h : NeighbouringDatasets ds ds') : HammingAdjacent ds ds' := by
  classical
  rw [neighbouringDatasets_iff_int_sum_le_one] at h
  by_contra hnot
  unfold HammingAdjacent at hnot
  rw [Set.not_subsingleton_iff] at hnot
  obtain ⟨i, hi, j, hj, hij⟩ := hnot
  have h1 : (1 : ℤ) ≤ |(ds i : ℤ) - (ds' i : ℤ)| := by
    have hsub : (ds i : ℤ) - (ds' i : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi)
    exact Int.one_le_abs hsub
  have h2 : (1 : ℤ) ≤ |(ds j : ℤ) - (ds' j : ℤ)| := by
    have hsub : (ds j : ℤ) - (ds' j : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hj)
    exact Int.one_le_abs hsub
  have hpair : |(ds i : ℤ) - (ds' i : ℤ)| + |(ds j : ℤ) - (ds' j : ℤ)| ≤
      ∑ k : ι, |(ds k : ℤ) - (ds' k : ℤ)| := by
    have hsub : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k : ι ↦ |(ds k : ℤ) - (ds' k : ℤ)|) hsub (fun k _ _ ↦ abs_nonneg _)
    rwa [Finset.sum_pair hij] at hle
  linarith

/-- Two datasets in `ℕ^ι` are neighbouring iff they are equal or differ by `1` in a single
coordinate. -/
theorem neighbouringDatasets_iff_eq_or_exists_single_diff {ι : Type*} [Fintype ι]
    (ds ds' : ι → ℕ) :
    NeighbouringDatasets ds ds' ↔
      ds = ds' ∨ ∃ i : ι, (∀ j, j ≠ i → ds j = ds' j) ∧ |(ds i : ℤ) - (ds' i : ℤ)| = 1 := by
  classical
  rw [neighbouringDatasets_iff_int_sum_le_one]
  constructor
  · intro h
    by_cases heq : ds = ds'
    · exact Or.inl heq
    · right
      have hadj : HammingAdjacent ds ds' :=
        neighbouringDatasets_imp_hammingAdjacent
          ((neighbouringDatasets_iff_int_sum_le_one ds ds').mpr h)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
      have hother : ∀ j, j ≠ i → ds j = ds' j := fun j hji ↦ by
        by_contra hj
        exact hji (hadj hj hi)
      refine ⟨i, hother, ?_⟩
      have hsum : ∑ j : ι, |(ds j : ℤ) - (ds' j : ℤ)| = |(ds i : ℤ) - (ds' i : ℤ)| := by
        refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hni ↦ absurd (Finset.mem_univ i) hni)
        simp [hother j hji]
      rw [hsum] at h
      have hge : (1 : ℤ) ≤ |(ds i : ℤ) - (ds' i : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hi))
      omega
  · rintro (rfl | ⟨i, hother, hdiff⟩)
    · simp
    · have hsum : ∑ j : ι, |(ds j : ℤ) - (ds' j : ℤ)| = |(ds i : ℤ) - (ds' i : ℤ)| := by
        refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hni ↦ absurd (Finset.mem_univ i) hni)
        simp [hother j hji]
      rw [hsum, hdiff]

/-- Every subset-sum query `ds ↦ ∑ i ∈ S, (ds i : ℝ)` has `ℓ₁`-sensitivity at most `1`. -/
theorem sensitivity_subsetSum {ι : Type*} [Fintype ι] (S : Finset ι) :
    Sensitivity NeighbouringDatasets (fun ds : ι → ℕ ↦ ∑ i ∈ S, (ds i : ℝ)) 1 := by
  intro ds ds' h
  calc
    |(∑ i ∈ S, (ds i : ℝ)) - ∑ i ∈ S, (ds' i : ℝ)|
        = |∑ i ∈ S, ((ds i : ℝ) - (ds' i : ℝ))| := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ S, |(ds i : ℝ) - (ds' i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, |(ds i : ℝ) - (ds' i : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ ↦ abs_nonneg _)
    _ ≤ 1 := h

/-- Every bounded-weight linear query `ds ↦ ∑ i, w i * (ds i : ℝ)` with `∀ i, |w i| ≤ M` has
`ℓ₁`-sensitivity at most `M`. -/
theorem sensitivity_weightedSum {ι : Type*} [Fintype ι] (w : ι → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ i, |w i| ≤ M) :
    Sensitivity NeighbouringDatasets (fun ds : ι → ℕ ↦ ∑ i : ι, w i * (ds i : ℝ)) M := by
  intro ds ds' h
  calc
    |(∑ i : ι, w i * (ds i : ℝ)) - ∑ i : ι, w i * (ds' i : ℝ)|
        = |∑ i : ι, w i * ((ds i : ℝ) - (ds' i : ℝ))| := by
          rw [← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : ι, |w i * ((ds i : ℝ) - (ds' i : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |w i| * |(ds i : ℝ) - (ds' i : ℝ)| := by
          refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : ι, M * |(ds i : ℝ) - (ds' i : ℝ)| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)
    _ = M * ∑ i : ι, |(ds i : ℝ) - (ds' i : ℝ)| := by rw [← Finset.mul_sum]
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left h hM
    _ = M := mul_one M

/-! ### Definition 3: `ε`-Differential Privacy (`main.tex:376-384`, ) -/

/-- Measure-theoretic `ε`-differential privacy (Definition 3, `main.tex:376-384`, ):
for all adjacent datasets `x, y` and every measurable event `S`,
`M x S ≤ exp ε · M y S`. -/
def EpsDP {D R : Type*} [MeasurableSpace R] (Adj : D → D → Prop)
    (M : D → Measure R) (ε : ℝ) : Prop :=
  ∀ ⦃x y : D⦄, Adj x y → ∀ ⦃S : Set R⦄, MeasurableSet S →
    M x S ≤ ENNReal.ofReal (Real.exp ε) * M y S

/-- Specialization of `EpsDP` to `ℓ₁`-neighbouring datasets in `ℕ^ι` (`main.tex:376-384`). -/
abbrev DatasetEpsDP {ι R : Type*} [Fintype ι] [MeasurableSpace R]
    (M : (ι → ℕ) → Measure R) (ε : ℝ) : Prop :=
  EpsDP NeighbouringDatasets M ε

/-- Monotonicity of `EpsDP` in the privacy parameter `ε`. -/
theorem EpsDP.mono {D R : Type*} [MeasurableSpace R] {Adj : D → D → Prop}
    {M : D → Measure R} {ε ε' : ℝ} (h : EpsDP Adj M ε) (hε : ε ≤ ε') :
    EpsDP Adj M ε' := by
  intro x y hxy S hS
  exact (h hxy hS).trans (by gcongr)

/-- Post-processing invariance of measure-theoretic `EpsDP` under any measurable map. -/
theorem EpsDP.map {D R R' : Type*} [MeasurableSpace R] [MeasurableSpace R']
    {Adj : D → D → Prop} {M : D → Measure R} {ε : ℝ} (h : EpsDP Adj M ε)
    {f : R → R'} (hf : Measurable f) :
    EpsDP Adj (fun x ↦ (M x).map f) ε := by
  intro x y hxy S hS
  rw [Measure.map_apply hf hS, Measure.map_apply hf hS]
  exact h hxy (hf hS)

/-- Bridge to `Cslib.Privacy.DifferentiallyPrivate`: on discrete spaces where every singleton is
measurable, a `PMF`-valued mechanism satisfies measure-theoretic `EpsDP` iff it satisfies
`Cslib.Privacy.DifferentiallyPrivate Adj M ε 0`. -/
theorem epsDP_toMeasure_iff_differentiallyPrivate {D R : Type*} [MeasurableSpace R]
    [MeasurableSingletonClass R] {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ} :
    EpsDP Adj (fun x ↦ (M x).toMeasure) ε ↔ DifferentiallyPrivate Adj M ε 0 := by
  constructor
  · intro h
    refine DifferentiallyPrivate.of_apply_le fun x y hxy r ↦ ?_
    have hsing := h hxy (MeasurableSet.singleton r)
    simpa only [PMF.toMeasure_apply_singleton _ r (MeasurableSet.singleton r)] using hsing
  · intro h x y hxy S hS
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hS,
      PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hS]
    simpa only [add_zero] using h hxy S

/-- Witness documenting the literal typo in Definition 3 (`main.tex:381`), where the RHS prints
`DS` instead of `DS'`: the literal inequality `M ds S ≤ e^ε · M ds S` holds vacuously for
the deterministic non-private identity mechanism `Measure.dirac` for every `ε ≥ 0`, whereas
standard `DatasetEpsDP` fails on `Measure.dirac`. -/
theorem literal_defDP_vacuous_counterexample :
    (∀ (ε : ℝ), 0 ≤ ε → ∀ (ds : Fin 2 → ℕ) (S : Set (Fin 2 → ℕ)),
      Measure.dirac ds S ≤ ENNReal.ofReal (Real.exp ε) * Measure.dirac ds S) ∧
    (∀ (ε : ℝ), ¬ DatasetEpsDP (fun ds : Fin 2 → ℕ ↦ Measure.dirac ds) ε) := by
  constructor
  · intro ε hε ds S
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
    calc
      Measure.dirac ds S = 1 * Measure.dirac ds S := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε) * Measure.dirac ds S := by gcongr
  · intro ε hdp
    let ds : Fin 2 → ℕ := ![1, 0]
    let ds' : Fin 2 → ℕ := ![0, 0]
    have hadj : NeighbouringDatasets ds ds' := by
      rw [neighbouringDatasets_iff_int_sum_le_one]
      decide
    have hS : MeasurableSet ({ds} : Set (Fin 2 → ℕ)) := MeasurableSet.singleton ds
    have hle := hdp hadj hS
    have hne : ds ≠ ds' := by decide
    simp only [Measure.dirac_apply' _ hS, Set.indicator_of_mem (Set.mem_singleton ds),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hne)), mul_zero] at hle
    exact one_ne_zero (le_zero_iff.mp hle)

/-! ### Definition 4: Laplace Distribution (`main.tex:392-400`) -/

/-- The Laplace density centered at `0` with scale `b > 0` equals `(2b)⁻¹ exp(-|z| / b)`
(Definition 4, `main.tex:392-400`), recalled from `TauCeti.Probability.laplacePDFReal_of_pos`. -/
theorem laplacePDFReal_formula {b : ℝ} (hb : 0 < b) (z : ℝ) :
    laplacePDFReal 0 b z = (2 * b)⁻¹ * Real.exp (-|z| / b) := by
  simpa only [sub_zero] using laplacePDFReal_of_pos hb 0 z

/-- The Laplace distribution centered at `0` with scale `b > 0` has mean `0`
(Definition 4, `main.tex:398`), recalled from `TauCeti.Probability.integral_id_laplaceMeasure`. -/
theorem laplace_mean_zero {b : ℝ} (hb : 0 < b) :
    ∫ z, z ∂laplaceMeasure 0 b = 0 :=
  integral_id_laplaceMeasure hb 0

/-- The Laplace distribution centered at `0` with scale `b > 0` has variance `2b²`
(Definition 4, `main.tex:398`), recalled from `TauCeti.Probability.variance_id_laplaceMeasure`. -/
theorem laplace_variance_eq {b : ℝ} (hb : 0 < b) :
    variance id (laplaceMeasure 0 b) = 2 * b ^ 2 :=
  variance_id_laplaceMeasure hb 0

/-- The centered Laplace distribution is symmetric under negation. -/
theorem laplaceMeasure_map_neg (b : ℝ) :
    (laplaceMeasure 0 b).map Neg.neg = laplaceMeasure 0 b := by
  have hfn : (Neg.neg : ℝ → ℝ) = fun x ↦ 0 + (-1 : ℝ) * x := by
    ext x
    ring
  rw [hfn, laplaceMeasure_map_affine 0 b 0 (by norm_num : (-1 : ℝ) ≠ 0)]
  norm_num

/-- Reflecting and shifting a centered Laplace random variable `e ↦ μ - e` yields `Lap(μ, b)`
(justifying why `∑ xᵢ - e` in `PSFE.Read` has the exact same law as `∑ xᵢ + e`). -/
theorem laplaceMeasure_map_sub (μ b : ℝ) :
    (laplaceMeasure 0 b).map (fun e ↦ μ - e) = laplaceMeasure μ b := by
  have hfn : (fun e : ℝ ↦ μ - e) = fun e ↦ μ + (-1 : ℝ) * e := by
    ext e
    ring
  rw [hfn, laplaceMeasure_map_affine 0 b μ (by norm_num : (-1 : ℝ) ≠ 0)]
  norm_num

/-! ### Definition 5: Laplace Mechanism (`main.tex:404-412`) -/

/-- The Laplace mechanism `M_L(DS, q, b) = q(DS) + Y` where `Y ~ Lap(0, b)`
(Definition 5, `main.tex:404-410`). -/
noncomputable def laplaceMechanism {D : Type*} (q : D → ℝ) (b : ℝ) (ds : D) : Measure ℝ :=
  (laplaceMeasure 0 b).map (fun y ↦ q ds + y)

/-- The output law of `laplaceMechanism q b ds` is `laplaceMeasure (q ds) b`. -/
theorem laplaceMechanism_eq_laplaceMeasure {D : Type*} (q : D → ℝ) (b : ℝ) (ds : D) :
    laplaceMechanism q b ds = laplaceMeasure (q ds) b := by
  have hfn : (fun y : ℝ ↦ q ds + y) = (· + q ds) := by
    ext y
    ring
  rw [laplaceMechanism, hfn, laplaceMeasure_map_add_const, zero_add]

/-- For positive scale `b > 0`, `laplaceMechanism q b ds` is a probability measure. -/
theorem isProbabilityMeasure_laplaceMechanism {D : Type*} (q : D → ℝ) {b : ℝ} (hb : 0 < b)
    (ds : D) : IsProbabilityMeasure (laplaceMechanism q b ds) := by
  rw [laplaceMechanism_eq_laplaceMeasure]
  exact isProbabilityMeasure_laplaceMeasure hb (q ds)

/-- Pointwise Laplace density inequality underlying the ratio calculation in `main.tex:628`:
if `|μ₁ - μ₂| ≤ Δ` with `Δ > 0` and `ε > 0`, then
`Lap(μ₁, Δ/ε)(r) ≤ e^ε · Lap(μ₂, Δ/ε)(r)` for every `r ∈ ℝ`. -/
theorem laplacePDFReal_le_exp_mul {μ₁ μ₂ Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hdiff : |μ₁ - μ₂| ≤ Δ) (r : ℝ) :
    laplacePDFReal μ₁ (Δ / ε) r ≤ Real.exp ε * laplacePDFReal μ₂ (Δ / ε) r := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  rw [laplacePDFReal_of_pos hb, laplacePDFReal_of_pos hb]
  have hcoef : 0 < (2 * (Δ / ε))⁻¹ := by positivity
  calc
    (2 * (Δ / ε))⁻¹ * Real.exp (-|r - μ₁| / (Δ / ε))
        ≤ (2 * (Δ / ε))⁻¹ * Real.exp (ε + -|r - μ₂| / (Δ / ε)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hcoef.le
          have htri : |r - μ₂| - |r - μ₁| ≤ |μ₁ - μ₂| := by
            have h := abs_sub_abs_le_abs_sub (r - μ₂) (r - μ₁)
            have hsub : (r - μ₂) - (r - μ₁) = μ₁ - μ₂ := by ring
            rwa [hsub] at h
          have hle : |r - μ₂| - |r - μ₁| ≤ Δ := htri.trans hdiff
          have hdiv : (|r - μ₂| - |r - μ₁|) / (Δ / ε) ≤ ε := by
            rw [div_le_iff₀ hb]
            have hmul : ε * (Δ / ε) = Δ := mul_div_cancel₀ Δ hε.ne'
            linarith
          have halg : -|r - μ₁| / (Δ / ε) - (-|r - μ₂| / (Δ / ε)) =
              (|r - μ₂| - |r - μ₁|) / (Δ / ε) := by
            ring
          linarith
    _ = Real.exp ε * ((2 * (Δ / ε))⁻¹ * Real.exp (-|r - μ₂| / (Δ / ε))) := by
          rw [Real.exp_add]
          ring

/-- Exact density-ratio form of the display equation in Section 7.3 (`main.tex:628`). -/
theorem laplacePDFReal_ratio_le_exp {μ₁ μ₂ Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hdiff : |μ₁ - μ₂| ≤ Δ) (r : ℝ) :
    laplacePDFReal μ₁ (Δ / ε) r / laplacePDFReal μ₂ (Δ / ε) r ≤ Real.exp ε := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  rw [div_le_iff₀ (laplacePDFReal_pos hb μ₂ r)]
  exact laplacePDFReal_le_exp_mul hΔ hε hdiff r

/-- Sharpness of the sensitivity bound: if `|μ₁ - μ₂| > Δ`, the density ratio at `r = μ₁`
strictly exceeds `e^ε`. -/
theorem laplacePDFReal_ratio_gt_exp_of_gt {μ₁ μ₂ Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hgt : Δ < |μ₁ - μ₂|) :
    Real.exp ε < laplacePDFReal μ₁ (Δ / ε) μ₁ / laplacePDFReal μ₂ (Δ / ε) μ₁ := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  rw [laplacePDFReal_of_pos hb, laplacePDFReal_of_pos hb]
  have hcoef : (2 * (Δ / ε))⁻¹ ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hcoef, sub_self, abs_zero, neg_zero, zero_div, Real.exp_zero,
    one_div, ← Real.exp_neg]
  refine Real.exp_lt_exp.mpr ?_
  have hneg : -(-|μ₁ - μ₂| / (Δ / ε)) = |μ₁ - μ₂| / (Δ / ε) := by ring
  rw [hneg, lt_div_iff₀ hb]
  have hmul : ε * (Δ / ε) = Δ := mul_div_cancel₀ Δ hε.ne'
  linarith

/-- The Laplace mechanism `M_L(DS, q, Δ/ε)` satisfies full measure-theoretic `ε`-differential
privacy for every query `q` with sensitivity at most `Δ > 0` (`main.tex:412, 612-630`). -/
theorem laplaceMechanism_epsDP {D : Type*} {Adj : D → D → Prop} {q : D → ℝ} {Δ ε : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hSens : Sensitivity Adj q Δ) :
    EpsDP Adj (laplaceMechanism q (Δ / ε)) ε := by
  intro x y hxy S hS
  rw [laplaceMechanism_eq_laplaceMeasure, laplaceMechanism_eq_laplaceMeasure,
    laplaceMeasure_eq_withDensity, laplaceMeasure_eq_withDensity,
    withDensity_apply _ hS, withDensity_apply _ hS]
  have hpt : ∀ r : ℝ,
      laplacePDF (q x) (Δ / ε) r ≤
        ENNReal.ofReal (Real.exp ε) * laplacePDF (q y) (Δ / ε) r := by
    intro r
    rw [laplacePDF_eq_ofReal, laplacePDF_eq_ofReal,
      ← ENNReal.ofReal_mul (Real.exp_pos ε).le]
    exact ENNReal.ofReal_le_ofReal (laplacePDFReal_le_exp_mul hΔ hε (hSens hxy) r)
  calc
    ∫⁻ r in S, laplacePDF (q x) (Δ / ε) r ∂volume
        ≤ ∫⁻ r in S, ENNReal.ofReal (Real.exp ε) * laplacePDF (q y) (Δ / ε) r ∂volume :=
          lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp ε) * ∫⁻ r in S, laplacePDF (q y) (Δ / ε) r ∂volume :=
          lintegral_const_mul _ (measurable_laplacePDF (q y) (Δ / ε))

/-! ### Section 7.3: Differential Privacy of `PSFE.Read` (`main.tex:608-630`) -/

/-- Output distribution of `PSFE.Read` (`main.tex:503-510, 612-630`) for a query `q` with
encryption key sum `sk : ℝ` and Laplace noise scale `b : ℝ`: the encrypted aggregate is
`q ds + sk`, the Master Authority sends noisy key `sk + e` with `e ~ Lap(0, b)`, and the
analyst outputs `(q ds + sk) - (sk + e)`. -/
noncomputable def psfeReadMechanism {D : Type*} (q : D → ℝ) (sk b : ℝ) (ds : D) : Measure ℝ :=
  (laplaceMeasure 0 b).map (fun e ↦ (q ds + sk) - (sk + e))

/-- Key cancellation and Laplace symmetry: `psfeReadMechanism q sk b ds` is identical to
`laplaceMechanism q b ds` for every key offset `sk : ℝ`. -/
theorem psfeReadMechanism_eq_laplaceMechanism {D : Type*} (q : D → ℝ) (sk b : ℝ) (ds : D) :
    psfeReadMechanism q sk b ds = laplaceMechanism q b ds := by
  have hfn : (fun e : ℝ ↦ (q ds + sk) - (sk + e)) = (fun e : ℝ ↦ q ds - e) := by
    ext e
    ring
  rw [psfeReadMechanism, hfn, laplaceMeasure_map_sub, laplaceMechanism_eq_laplaceMeasure]

/-- **Section 7.3 Theorem (`main.tex:612-630`)** for a general sensitivity-bounded query `q`:
for any neighbouring datasets in `ℕ^ι`, any query `q` with `ℓ₁`-sensitivity at most `Δ > 0`,
any privacy budget `ε > 0`, and any MIFE key sum `sk : ℝ`, `PSFE.Read` with noise
`e ~ Lap(0, Δ / ε)` satisfies `ε`-differential privacy (Definition 3). -/
theorem psfeRead_epsDP {ι : Type*} [Fintype ι] {q : (ι → ℕ) → ℝ} {Δ ε : ℝ} (sk : ℝ)
    (hΔ : 0 < Δ) (hε : 0 < ε) (hSens : Sensitivity NeighbouringDatasets q Δ) :
    DatasetEpsDP (psfeReadMechanism q sk (Δ / ε)) ε := by
  have heq : psfeReadMechanism q sk (Δ / ε) = laplaceMechanism q (Δ / ε) := by
    funext ds
    exact psfeReadMechanism_eq_laplaceMechanism q sk (Δ / ε) ds
  rw [heq]
  exact laplaceMechanism_epsDP hΔ hε hSens

/-- Sharpness witness for the missing sensitivity hypothesis in Section 7.3 (`main.tex:612-614`):
for the query `q(ds) = 2 * ds 0` (whose sensitivity is `2 > 1`), `PSFE.Read` with unit-scale noise
`Lap(0, 1 / 1)` fails `1`-differential privacy. -/
theorem psfeRead_not_epsDP_of_unbounded_sensitivity (sk : ℝ) :
    ¬ DatasetEpsDP (psfeReadMechanism (fun ds : Fin 2 → ℕ ↦ 2 * (ds 0 : ℝ)) sk (1 / 1)) 1 := by
  intro hdp
  let q : (Fin 2 → ℕ) → ℝ := fun ds ↦ 2 * (ds 0 : ℝ)
  let ds : Fin 2 → ℕ := ![1, 0]
  let ds' : Fin 2 → ℕ := ![0, 0]
  have hadj : NeighbouringDatasets ds ds' := by
    rw [neighbouringDatasets_iff_int_sum_le_one]
    decide
  have hle := hdp hadj (measurableSet_Ici (a := (2 : ℝ)))
  simp only [psfeReadMechanism_eq_laplaceMechanism, laplaceMechanism_eq_laplaceMeasure,
    div_one] at hle
  have hq : (2 * (ds 0 : ℝ)) = 2 := by simp [ds]
  have hq' : (2 * (ds' 0 : ℝ)) = 0 := by simp [ds']
  rw [hq, hq', laplaceMeasure_eq_withDensity, laplaceMeasure_eq_withDensity,
    withDensity_apply _ measurableSet_Ici, withDensity_apply _ measurableSet_Ici] at hle
  have hdens : ∀ r ∈ Set.Ici (2 : ℝ),
      laplacePDF 0 1 r = ENNReal.ofReal (Real.exp (-2)) * laplacePDF 2 1 r := by
    intro r hr
    rw [Set.mem_Ici] at hr
    rw [laplacePDF_eq_ofReal, laplacePDF_eq_ofReal,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, laplacePDFReal_of_pos zero_lt_one,
      laplacePDFReal_of_pos zero_lt_one]
    congr 1
    rw [sub_zero, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have hpow : Real.exp (-r / 1) = Real.exp (-2) * Real.exp (-(r - 2) / 1) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hpow]
    ring
  have hright :
      ∫⁻ r in Set.Ici (2 : ℝ), laplacePDF 0 1 r ∂volume =
        ENNReal.ofReal (Real.exp (-2)) *
          ∫⁻ r in Set.Ici (2 : ℝ), laplacePDF 2 1 r ∂volume := by
    rw [setLIntegral_congr_fun measurableSet_Ici hdens,
      lintegral_const_mul _ (measurable_laplacePDF 2 1)]
  rw [hright, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at hle
  have hpos : 0 < ∫⁻ r in Set.Ici (2 : ℝ), laplacePDF 2 1 r ∂volume := by
    have hsub : Set.Icc (2 : ℝ) 3 ⊆ Set.Ici 2 := fun r hr ↦ hr.1
    refine lt_of_lt_of_le ?_ (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)
    have hlow : ∀ r ∈ Set.Icc (2 : ℝ) 3, laplacePDF 2 1 3 ≤ laplacePDF 2 1 r := by
      intro r hr
      rw [laplacePDF_eq_ofReal, laplacePDF_eq_ofReal]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [laplacePDFReal_of_pos zero_lt_one, laplacePDFReal_of_pos zero_lt_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 - 2),
        abs_of_nonneg (sub_nonneg.mpr hr.1)]
      linarith [hr.2]
    have hlt := setLIntegral_mono_ae' (μ := volume) measurableSet_Icc (ae_of_all _ hlow)
    rw [setLIntegral_const, Real.volume_Icc] at hlt
    have hc : 0 < laplacePDF 2 1 3 := by
      rw [laplacePDF_eq_ofReal, ENNReal.ofReal_pos]
      exact laplacePDFReal_pos zero_lt_one 2 3
    have hv : (0 : ℝ≥0∞) < ENNReal.ofReal (3 - 2) := by norm_num
    exact lt_of_lt_of_le (ENNReal.mul_pos hc.ne' hv.ne') hlt
  have htop : (∫⁻ r in Set.Ici (2 : ℝ), laplacePDF 2 1 r ∂volume) ≠ ⊤ := by
    have : IsProbabilityMeasure (laplaceMeasure 2 1) :=
      isProbabilityMeasure_laplaceMeasure zero_lt_one (2 : ℝ)
    rw [← withDensity_apply _ measurableSet_Ici, ← laplaceMeasure_eq_withDensity]
    exact measure_ne_top _ _
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (1 + -2)) := by
    have hmul := hle
    conv_lhs at hmul => rw [← one_mul (∫⁻ r in Set.Ici (2 : ℝ), laplacePDF 2 1 r ∂volume)]
    exact (ENNReal.mul_le_mul_iff_left hpos.ne' htop).mp hmul
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at h1
  have hexp : Real.exp (1 + -2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Concrete `PSFE.Read` mechanism instantiated directly on `MIFE_{ℓ₁}` ciphertexts
`mifeL1Enc K i (ds i)` for a queried index subset `S : Finset (Fin n)` with noise
`e ~ Lap(0, 1 / ε)` (matching `main.tex:503, 532`). -/
noncomputable def psfeReadMifeL1Mechanism {n : ℕ} (K : Fin n → ℤ) (S : Finset (Fin n))
    (ε : ℝ) (ds : Fin n → ℕ) : Measure ℝ :=
  (laplaceMeasure 0 (1 / ε)).map fun e ↦
    (∑ i ∈ S, (mifeL1Enc K i (ds i) : ℝ)) - ((∑ i ∈ S, (K i : ℝ)) + e)

/-- Exact equivalence between `psfeReadMifeL1Mechanism` and the `Lap(1/ε)` Laplace mechanism for
the subset-sum query `ds ↦ ∑ i ∈ S, (ds i : ℝ)`. -/
theorem psfeReadMifeL1Mechanism_eq_laplaceMechanism {n : ℕ} (K : Fin n → ℤ)
    (S : Finset (Fin n)) (ε : ℝ) (ds : Fin n → ℕ) :
    psfeReadMifeL1Mechanism K S ε ds =
      laplaceMechanism (fun x : Fin n → ℕ ↦ ∑ i ∈ S, (x i : ℝ)) (1 / ε) ds := by
  have hfn :
      (fun e : ℝ ↦ (∑ i ∈ S, (mifeL1Enc K i (ds i) : ℝ)) - ((∑ i ∈ S, (K i : ℝ)) + e)) =
      (fun e : ℝ ↦ ((∑ i ∈ S, (ds i : ℝ)) + ∑ i ∈ S, (K i : ℝ)) - ((∑ i ∈ S, (K i : ℝ)) + e)) := by
    ext e
    rw [sum_mifeL1Enc_real K ds S]
  rw [psfeReadMifeL1Mechanism, hfn]
  exact psfeReadMechanism_eq_laplaceMechanism (fun x : Fin n → ℕ ↦ ∑ i ∈ S, (x i : ℝ))
    (∑ i ∈ S, (K i : ℝ)) (1 / ε) ds

/-- **Section 7.3 Theorem (`main.tex:612-630`) instantiated on `MIFE_{ℓ₁}`**: for every
encryption key vector `K : Fin n → ℤ`, every queried subset `S : Finset (Fin n)`, and every
`ε > 0`, `PSFE.Read` with noise `e ~ Lap(0, 1 / ε)` is `ε`-differentially private with respect
to `NeighbouringDatasets` (no extra sensitivity assumption needed since subset sums have
sensitivity `1`). -/
theorem psfeReadMifeL1_epsDP {n : ℕ} (K : Fin n → ℤ) (S : Finset (Fin n)) {ε : ℝ}
    (hε : 0 < ε) :
    DatasetEpsDP (psfeReadMifeL1Mechanism K S ε) ε := by
  have heq : psfeReadMifeL1Mechanism K S ε =
      laplaceMechanism (fun x : Fin n → ℕ ↦ ∑ i ∈ S, (x i : ℝ)) (1 / ε) := by
    funext ds
    exact psfeReadMifeL1Mechanism_eq_laplaceMechanism K S ε ds
  rw [heq]
  exact laplaceMechanism_epsDP zero_lt_one hε (sensitivity_subsetSum S)

/-- Concrete `PSFE.Read` mechanism for a weighted linear query `w : Fin n → ℤ` over `MIFE_{ℓ₁}`
ciphertexts with noise `e ~ Lap(0, Δ / ε)`. -/
noncomputable def psfeReadMifeLinearMechanism {n : ℕ} (K w : Fin n → ℤ) (Δ ε : ℝ)
    (ds : Fin n → ℕ) : Measure ℝ :=
  (laplaceMeasure 0 (Δ / ε)).map fun e ↦
    (∑ i : Fin n, (w i : ℝ) * (mifeL1Enc K i (ds i) : ℝ)) -
      ((mifeLinearKeyGen K w : ℝ) + e)

/-- **Section 7.3 Theorem (`main.tex:612-630`) for weighted linear queries**: for any key vector
`K`, integer weights `w` bounded by `|w i| ≤ Δ` (`0 < Δ`), and `ε > 0`, `PSFE.Read` with
noise `e ~ Lap(0, Δ / ε)` is `ε`-differentially private. -/
theorem psfeReadMifeLinear_epsDP {n : ℕ} (K w : Fin n → ℤ) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hw : ∀ i : Fin n, |(w i : ℝ)| ≤ Δ) :
    DatasetEpsDP (psfeReadMifeLinearMechanism K w Δ ε) ε := by
  have heq : psfeReadMifeLinearMechanism K w Δ ε =
      laplaceMechanism (fun x : Fin n → ℕ ↦ ∑ i : Fin n, (w i : ℝ) * (x i : ℝ)) (Δ / ε) := by
    funext ds
    have hfn :
        (fun e : ℝ ↦ (∑ i : Fin n, (w i : ℝ) * (mifeL1Enc K i (ds i) : ℝ)) -
          ((mifeLinearKeyGen K w : ℝ) + e)) =
        (fun e : ℝ ↦ ((∑ i : Fin n, (w i : ℝ) * (ds i : ℝ)) + (mifeLinearKeyGen K w : ℝ)) -
          ((mifeLinearKeyGen K w : ℝ) + e)) := by
      ext e
      rw [sum_mul_mifeL1Enc_real K w ds]
    rw [psfeReadMifeLinearMechanism, hfn]
    exact psfeReadMechanism_eq_laplaceMechanism
      (fun x : Fin n → ℕ ↦ ∑ i : Fin n, (w i : ℝ) * (x i : ℝ))
      (mifeLinearKeyGen K w : ℝ) (Δ / ε) ds
  rw [heq]
  exact laplaceMechanism_epsDP hΔ hε (sensitivity_weightedSum (fun i ↦ (w i : ℝ)) hΔ.le hw)

/-- Non-degenerate intended-domain witness for Section 7.3: on the four-patient age dataset of
Table 1 (`![27, 58, 41, 65]`) and its distinct neighbour `![27, 59, 41, 65]`, the `flu`
subset-sum query `{1, 2}` with mixed-sign MIFE keys `![13, -7, 42, -19]` and `ε = 1` satisfies
`NeighbouringDatasets`, `DatasetEpsDP`, and is a probability measure. -/
theorem psfeRead_dp_witness :
    let ds : Fin 4 → ℕ := ![27, 58, 41, 65]
    let ds' : Fin 4 → ℕ := ![27, 59, 41, 65]
    let K : Fin 4 → ℤ := ![13, -7, 42, -19]
    let S : Finset (Fin 4) := {1, 2}
    ds ≠ ds' ∧
      NeighbouringDatasets ds ds' ∧
      DatasetEpsDP (psfeReadMifeL1Mechanism K S 1) 1 ∧
      IsProbabilityMeasure (psfeReadMifeL1Mechanism K S 1 ds) := by
  refine ⟨by decide, ?_, psfeReadMifeL1_epsDP _ _ zero_lt_one, ?_⟩
  · rw [neighbouringDatasets_iff_int_sum_le_one]
    decide
  · rw [psfeReadMifeL1Mechanism_eq_laplaceMechanism]
    exact isProbabilityMeasure_laplaceMechanism _ (by norm_num) _

attribute [nolint defsWithUnderscore]
  NeighbouringDatasets EpsDP DatasetEpsDP laplaceMechanism
  psfeReadMechanism psfeReadMifeL1Mechanism psfeReadMifeLinearMechanism

end Papers.arxiv_2205_03083
