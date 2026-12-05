module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Lifshits, Arman Tadevosian, "On the
   maximum of random assignment process", arXiv:2201.11390, https://arxiv.org/abs/2201.11390.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.RandomAssignment.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Tail Quantiles, Maxima, Assignment Sums, and Layer-Cake Decomposition

This module provides the tail-quantile, finite-maximum, and layer-cake expectation foundations for
the asymptotic analysis of i.i.d. maxima and random assignment maxima:

1. **Tail quantile function**: `tailQuantile μ p = sInf {r : ℝ | μ.real (Set.Ici r) ≤ p}`,
   boundary values outside $(0, 1)$, antitonicity on $(0, 1)$, upper and lower tail inequalities at
   the quantile, Borel measurability, bridges to `MeasureTheory.Measure.quantile` and
   `MeasureTheory.Measure.upperQuantile`, and sequence ratio and divergence lemmas under slow
   variation at $0^+$.
2. **Maxima and canonical product expectations**: the finite i.i.d. maximum `iidMax`, the random
   assignment maximum `assignmentMax` built on `ProbabilityTheory.matchingCost`, their canonical
   product-space expectations `expectedIIDMax` and `expectedAssignmentMax`, $L^1$ integrability
   under a finite first moment, law invariance across probability spaces, and the exact upper-tail
   probability formula for i.i.d. maxima.
3. **Layer-cake expectation decomposition**: the signed Bochner layer-cake identity decomposing
   $\int Y\,dP$ into positive and negative tail integrals, `IntegrableOn` bounds for both tail
   functions on $(0, \infty)$, and the uniform $\mathbb{E}|X|$ bound on the negative-tail integral
   of an i.i.d. maximum.

## Main declarations

- `Papers.arxiv_2201_11390.tailQuantile`, `Papers.arxiv_2201_11390.tailQuantile_def`,
  `Papers.arxiv_2201_11390.antitoneOn_tailQuantile`,
  `Papers.arxiv_2201_11390.le_measureReal_Ici_tailQuantile`,
  `Papers.arxiv_2201_11390.measureReal_Ioi_tailQuantile_le`,
  `Papers.arxiv_2201_11390.measurable_tailQuantile`,
  `Papers.arxiv_2201_11390.tailQuantile_eq_quantile_one_sub`,
  `Papers.arxiv_2201_11390.tendsto_tailQuantile_mul_inv_div`,
  `Papers.arxiv_2201_11390.tendsto_tailQuantile_inv_atTop`.
- `Papers.arxiv_2201_11390.iidMax`, `Papers.arxiv_2201_11390.assignmentMax`,
  `Papers.arxiv_2201_11390.expectedIIDMax`, `Papers.arxiv_2201_11390.expectedAssignmentMax`,
  `Papers.arxiv_2201_11390.integrable_iidMax`,
  `Papers.arxiv_2201_11390.integrable_assignmentMax`,
  `Papers.arxiv_2201_11390.hasLaw_iidMax_pi`,
  `Papers.arxiv_2201_11390.integral_iidMax_eq_expectedIIDMax`,
  `Papers.arxiv_2201_11390.integral_assignmentMax_eq_expectedAssignmentMax`,
  `Papers.arxiv_2201_11390.measureReal_iidMax_ge`,
  `Papers.arxiv_2201_11390.measureReal_pi_iidMax_ge`.
- `Papers.arxiv_2201_11390.integral_eq_setIntegral_Ioi_ge_sub_le`,
  `Papers.arxiv_2201_11390.integrableOn_Ioi_measureReal_ge`,
  `Papers.arxiv_2201_11390.integrableOn_Ioi_measureReal_le_neg`,
  `Papers.arxiv_2201_11390.setIntegral_Ioi_measureReal_iidMax_le_neg_le`.

## Source correspondence

Corresponds to the introductory definitions of the tail quantile function, the i.i.d. maximum, and
the random assignment maximum, the layer-cake expectation decomposition and uniform first-moment
lower-tail bound, and the slow-variation sequence ratio limits in Mikhail Lifshits and Arman
Tadevosian, *"On the maximum of random assignment process"* (`arXiv:2201.11390`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_11390

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Tail quantile function -/

/-- The tail quantile function $g(p) = \inf \{r \in \mathbb{R} : \mu([r, \infty)) \le p\}$ of a
real measure $\mu$ at level $p \in \mathbb{R}$. For $p < 0$ or $1 \le p$ under a probability law,
the defining set is empty or all of $\mathbb{R}$, so `tailQuantile` takes the default value `0`. -/
noncomputable def tailQuantile (μ : Measure ℝ) (p : ℝ) : ℝ :=
  sInf {r : ℝ | μ.real (Set.Ici r) ≤ p}

/-- Definitional unfolding of `tailQuantile μ p`. -/
theorem tailQuantile_def (μ : Measure ℝ) (p : ℝ) :
    tailQuantile μ p = sInf {r : ℝ | μ.real (Set.Ici r) ≤ p} := rfl

/-- At every strictly positive level $p > 0$, some threshold $r \in \mathbb{R}$ has upper-tail
mass $\mu([r, \infty)) \le p$. -/
theorem nonempty_setOf_measureReal_Ici_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 0 < p) :
    {r : ℝ | μ.real (Set.Ici r) ≤ p}.Nonempty := by
  have hlim : Tendsto (fun x : ℝ ↦ 1 - ProbabilityTheory.cdf μ x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (ProbabilityTheory.tendsto_cdf_atTop μ)
  obtain ⟨x, hx⟩ := (hlim.eventually (eventually_lt_nhds hp)).exists
  refine ⟨x + 1, ?_⟩
  calc
    μ.real (Set.Ici (x + 1)) ≤ μ.real (Set.Ioi x) :=
      measureReal_mono fun _ hy ↦ lt_of_lt_of_le (by linarith) hy
    _ = 1 - ProbabilityTheory.cdf μ x := μ.measureReal_Ioi_eq_one_sub_cdf x
    _ ≤ p := hx.le

/-- At every level $p < 1$, the set $\{r \in \mathbb{R} : \mu([r, \infty)) \le p\}$ is bounded
below. -/
theorem bddBelow_setOf_measureReal_Ici_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p < 1) :
    BddBelow {r : ℝ | μ.real (Set.Ici r) ≤ p} := by
  have hlim : Tendsto (fun x : ℝ ↦ 1 - ProbabilityTheory.cdf μ x) atBot (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (ProbabilityTheory.tendsto_cdf_atBot μ)
  obtain ⟨a, ha⟩ := eventually_atBot.mp (hlim.eventually (eventually_gt_nhds hp))
  refine ⟨a, fun r hr ↦ ?_⟩
  by_contra! hra
  have h1 : p < 1 - ProbabilityTheory.cdf μ r := ha r hra.le
  have h2 : 1 - ProbabilityTheory.cdf μ r ≤ μ.real (Set.Ici r) := by
    rw [← μ.measureReal_Ioi_eq_one_sub_cdf r]
    exact measureReal_mono Set.Ioi_subset_Ici_self
  exact h1.not_ge (h2.trans hr)

/-- At a negative level $p < 0$, `tailQuantile μ p` takes the default value `0`. -/
@[simp]
theorem tailQuantile_of_neg (μ : Measure ℝ) {p : ℝ} (hp : p < 0) :
    tailQuantile μ p = 0 := by
  have hset : {r : ℝ | μ.real (Set.Ici r) ≤ p} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hr ↦ hp.not_ge (measureReal_nonneg.trans hr)
  rw [tailQuantile_def, hset, Real.sInf_empty]

/-- At a level $p \ge 1$, `tailQuantile μ p` takes the default value `0`. -/
@[simp]
theorem tailQuantile_of_one_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p) :
    tailQuantile μ p = 0 := by
  have hset : {r : ℝ | μ.real (Set.Ici r) ≤ p} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ measureReal_le_one.trans hp
  rw [tailQuantile_def, hset, Real.sInf_univ]

/-- On $(0, 1)$, the tail quantile function `tailQuantile μ` is antitone. -/
theorem antitoneOn_tailQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    AntitoneOn (tailQuantile μ) (Set.Ioo 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hle
  rw [tailQuantile_def, tailQuantile_def]
  exact csInf_le_csInf (bddBelow_setOf_measureReal_Ici_le μ hp₂.2)
    (nonempty_setOf_measureReal_Ici_le μ hp₁.1) fun _ hr ↦ hr.trans hle

/-- Every point whose closed upper-tail mass strictly exceeds $p > 0$ lies at or below
`tailQuantile μ p`. -/
theorem le_tailQuantile_of_lt_measureReal_Ici (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p r : ℝ} (hp0 : 0 < p) (h : p < μ.real (Set.Ici r)) :
    r ≤ tailQuantile μ p := by
  rw [tailQuantile_def]
  refine le_csInf (nonempty_setOf_measureReal_Ici_le μ hp0) fun x hx ↦ ?_
  by_contra! hxr
  have hle : μ.real (Set.Ici r) ≤ μ.real (Set.Ici x) :=
    measureReal_mono (Set.Ici_subset_Ici.mpr hxr.le)
  exact h.not_ge (hle.trans hx)

/-- Any threshold $r$ whose closed upper-tail mass satisfies $\mu([r, \infty)) \le p$ with
$p < 1$ satisfies `tailQuantile μ p ≤ r`. -/
theorem tailQuantile_le_of_measureReal_Ici_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p r : ℝ} (hp1 : p < 1) (h : μ.real (Set.Ici r) ≤ p) :
    tailQuantile μ p ≤ r := by
  rw [tailQuantile_def]
  exact csInf_le (bddBelow_setOf_measureReal_Ici_le μ hp1) h

/-- Lower bridge: `μ.quantile (1 - p) ≤ tailQuantile μ p` for every $p \in (0, 1)$. -/
theorem quantile_one_sub_le_tailQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    μ.quantile (1 - p) ≤ tailQuantile μ p := by
  rw [tailQuantile_def]
  refine le_csInf (nonempty_setOf_measureReal_Ici_le μ hp0) fun r hr ↦ ?_
  rw [Set.mem_ofPred_eq] at hr
  rw [μ.quantile_le_iff (sub_pos.mpr hp1) (sub_lt_self 1 hp0), ProbabilityTheory.cdf_eq_real]
  calc
    1 - p ≤ 1 - μ.real (Set.Ici r) := by linarith
    _ = μ.real (Set.Iio r) := by
      rw [← Set.compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
    _ ≤ μ.real (Set.Iic r) := measureReal_mono Set.Iio_subset_Iic_self

/-- Exact bridge: `tailQuantile μ p = μ.quantile (1 - p)` for every probability measure $\mu$ on
$\mathbb{R}$ and every level $p \in (0, 1)$. -/
theorem tailQuantile_eq_quantile_one_sub (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    tailQuantile μ p = μ.quantile (1 - p) := by
  refine le_antisymm ?_ (quantile_one_sub_le_tailQuantile μ hp0 hp1)
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  refine tailQuantile_le_of_measureReal_Ici_le μ hp1 ?_
  have hcdf : 1 - p ≤ ProbabilityTheory.cdf μ (μ.quantile (1 - p)) :=
    μ.le_cdf_quantile (sub_lt_self 1 hp0)
  rw [ProbabilityTheory.cdf_eq_real] at hcdf
  have hle : 1 - p ≤ μ.real (Set.Iio y) :=
    hcdf.trans (measureReal_mono (Set.Iic_subset_Iio.mpr hy))
  rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
  linarith

/-- For $0 < p < 1$, the closed upper-tail mass at `tailQuantile μ p` is at least $p$. -/
theorem le_measureReal_Ici_tailQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p ≤ μ.real (Set.Ici (tailQuantile μ p)) := by
  rw [tailQuantile_eq_quantile_one_sub μ hp0 hp1,
    ← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
  linarith [μ.measureReal_Iio_quantile_le (sub_pos.mpr hp1)]

/-- For $0 < p < 1$, the strict upper-tail mass above `tailQuantile μ p` is at most $p$. -/
theorem measureReal_Ioi_tailQuantile_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    μ.real (Set.Ioi (tailQuantile μ p)) ≤ p := by
  rw [tailQuantile_eq_quantile_one_sub μ hp0 hp1,
    ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    ← ProbabilityTheory.cdf_eq_real]
  linarith [μ.le_cdf_quantile (sub_lt_self 1 hp0)]

/-- Borel measurability of the tail quantile function `tailQuantile μ`. -/
@[fun_prop]
theorem measurable_tailQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (tailQuantile μ) := by
  have hmono : MonotoneOn (fun p ↦ -tailQuantile μ p) (Set.Ioo 0 1) :=
    fun _ hp₁ _ hp₂ hle ↦ neg_le_neg (antitoneOn_tailQuantile μ hp₁ hp₂ hle)
  have hconst : ∀ p : ℝ, p < 0 ∨ 1 < p → -tailQuantile μ p = 0 := by
    rintro p (hp | hp)
    · simp [tailQuantile_of_neg μ hp]
    · simp [tailQuantile_of_one_le μ hp.le]
  have hneg : Measurable fun p ↦ -tailQuantile μ p :=
    hmono.measurable_of_eq_const hconst
  have heq : (fun p ↦ - -tailQuantile μ p) = tailQuantile μ := funext fun _ ↦ neg_neg _
  exact heq ▸ hneg.neg

/-- Upper bridge: `tailQuantile μ p ≤ μ.upperQuantile (1 - p)` for every $p \in (0, 1)$. -/
theorem tailQuantile_le_upperQuantile_one_sub (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    tailQuantile μ p ≤ μ.upperQuantile (1 - p) :=
  (tailQuantile_eq_quantile_one_sub μ hp0 hp1).trans_le
    (μ.quantile_le_upperQuantile (sub_pos.mpr hp1) (sub_lt_self 1 hp0))

/-- Bridge under continuous cumulative distribution function:
`tailQuantile μ p = μ.quantile (1 - p)` for $p \in (0, 1)$. -/
theorem tailQuantile_eq_quantile_one_sub_of_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Continuous (ProbabilityTheory.cdf μ)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    tailQuantile μ p = μ.quantile (1 - p) := by
  refine le_antisymm ?_ (quantile_one_sub_le_tailQuantile μ hp0 hp1)
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  refine tailQuantile_le_of_measureReal_Ici_le μ hp1 ?_
  have hcdf : ProbabilityTheory.cdf μ (μ.quantile (1 - p)) = 1 - p :=
    μ.cdf_quantile hμ (sub_pos.mpr hp1) (sub_lt_self 1 hp0)
  rw [ProbabilityTheory.cdf_eq_real] at hcdf
  have hle : 1 - p ≤ μ.real (Set.Iio y) :=
    hcdf.symm.trans_le (measureReal_mono (Set.Iic_subset_Iio.mpr hy))
  rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
  linarith

/-- Bridge for atomless probability laws: `tailQuantile μ p = μ.quantile (1 - p)` for
$p \in (0, 1)$. -/
theorem tailQuantile_eq_quantile_one_sub_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    tailQuantile μ p = μ.quantile (1 - p) :=
  tailQuantile_eq_quantile_one_sub_of_continuous μ μ.continuous_cdf_of_noAtoms hp0 hp1

private lemma tendsto_inv_natCast_nhdsGT_zero :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      eventually_atTop.mpr ⟨1, fun _ hn ↦ inv_pos.mpr (Nat.cast_pos.mpr hn)⟩⟩

/-- Sequential slow-variation ratio limit: if `tailQuantile μ` is slowly varying at $0^+$, then
`tailQuantile μ (c * (n : ℝ)⁻¹) / tailQuantile μ (n : ℝ)⁻¹ → 1` as $n \to \infty$ for every
$c > 0$. -/
theorem tendsto_tailQuantile_mul_inv_div (μ : Measure ℝ)
    (hsv : Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ tailQuantile μ (c * (n : ℝ)⁻¹) / tailQuantile μ (n : ℝ)⁻¹)
      atTop (𝓝 1) :=
  (hsv.tendsto_div hc).comp tendsto_inv_natCast_nhdsGT_zero

/-- Sequential divergence helper: if `tailQuantile μ` tends to $+\infty$ along $0^+$, then
`tailQuantile μ (n : ℝ)⁻¹ → +∞` as $n \to \infty$. -/
theorem tendsto_tailQuantile_inv_atTop (μ : Measure ℝ)
    (htop : Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop) :
    Tendsto (fun n : ℕ ↦ tailQuantile μ (n : ℝ)⁻¹) atTop atTop :=
  htop.comp tendsto_inv_natCast_nhdsGT_zero

/-! ### 2. Maxima, assignment sums, and canonical product expectations -/

/-- The finite maximum $\max_{i \in \mathrm{Fin}\,n} X_i(\omega)$ of a family of $n \ge 1$ real
random variables. -/
def iidMax {n : ℕ} [NeZero n] {Ω : Type*} (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω)

/-- Function-level unfolding of `iidMax`. -/
lemma iidMax_def {n : ℕ} [NeZero n] {Ω : Type*} (X : Fin n → Ω → ℝ) :
    iidMax X = fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) := rfl

/-- Evaluation formula for `iidMax X ω`. -/
@[simp, grind =]
lemma iidMax_apply {n : ℕ} [NeZero n] {Ω : Type*} (X : Fin n → Ω → ℝ) (ω : Ω) :
    iidMax X ω = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) := rfl

/-- Measurability of `iidMax X` whenever every coordinate random variable `X i` is measurable. -/
@[fun_prop]
theorem measurable_iidMax {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    Measurable (iidMax X) := by
  refine measurable_of_Iic fun c ↦ ?_
  have hset : iidMax X ⁻¹' Set.Iic c = ⋂ i : Fin n, X i ⁻¹' Set.Iic c := by
    ext ω
    simp [Finset.sup'_le_iff]
  rw [hset]
  exact MeasurableSet.iInter fun i ↦ (hX i) measurableSet_Iic

/-- The maximum $\max_{\pi \in \mathfrak{S}_n} \sum_{i=1}^n X_{i,\pi(i)}(\omega)$ of the random
assignment process built on an $n \times n$ matrix of real random variables. -/
def assignmentMax {n : ℕ} {Ω : Type*} (X : Fin n → Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun π : Equiv.Perm (Fin n) ↦ ProbabilityTheory.matchingCost (fun i j ↦ X i j ω) π)

/-- Function-level unfolding of `assignmentMax`. -/
lemma assignmentMax_def {n : ℕ} {Ω : Type*} (X : Fin n → Fin n → Ω → ℝ) :
    assignmentMax X = fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun π : Equiv.Perm (Fin n) ↦ ProbabilityTheory.matchingCost (fun i j ↦ X i j ω) π) := rfl

/-- Evaluation formula for `assignmentMax X ω`. -/
@[simp, grind =]
lemma assignmentMax_apply {n : ℕ} {Ω : Type*} (X : Fin n → Fin n → Ω → ℝ) (ω : Ω) :
    assignmentMax X ω = Finset.univ.sup' Finset.univ_nonempty
      (fun π : Equiv.Perm (Fin n) ↦ ProbabilityTheory.matchingCost (fun i j ↦ X i j ω) π) := rfl

/-- Measurability of `assignmentMax X` whenever every entry random variable `X i j` is
measurable. -/
@[fun_prop]
theorem measurable_assignmentMax {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Fin n → Ω → ℝ} (hX : ∀ i j, Measurable (X i j)) :
    Measurable (assignmentMax X) := by
  refine measurable_of_Iic fun c ↦ ?_
  have hset : assignmentMax X ⁻¹' Set.Iic c =
      ⋂ π : Equiv.Perm (Fin n),
        (fun ω ↦ ProbabilityTheory.matchingCost (fun i j ↦ X i j ω) π) ⁻¹' Set.Iic c := by
    ext ω
    simp [Finset.sup'_le_iff]
  rw [hset]
  refine MeasurableSet.iInter fun π ↦ ?_
  exact (Finset.measurable_sum Finset.univ fun i _ ↦ hX i (π i)) measurableSet_Iic

/-- Canonical expectation $\mathbb{E}[M_n]$ of the maximum of $n \ge 1$ i.i.d. random variables
with common marginal law $\mu$, evaluated on the product measure $\mu^{\otimes n}$. -/
noncomputable def expectedIIDMax (μ : Measure ℝ) (n : ℕ) [NeZero n] : ℝ :=
  ∫ x : Fin n → ℝ, iidMax (fun i (x : Fin n → ℝ) ↦ x i) x ∂(Measure.pi fun _ : Fin n ↦ μ)

/-- Definitional unfolding of `expectedIIDMax μ n`. -/
theorem expectedIIDMax_def (μ : Measure ℝ) (n : ℕ) [NeZero n] :
    expectedIIDMax μ n =
      ∫ x : Fin n → ℝ, iidMax (fun i (x : Fin n → ℝ) ↦ x i) x ∂(Measure.pi fun _ : Fin n ↦ μ) :=
  rfl

/-- Canonical expectation $\mathbb{E}[\mathcal{M}_n]$ of the maximum of the $n \times n$ i.i.d.
random assignment process with entry law $\mu$, evaluated on $\mu^{\otimes (n \times n)}$. -/
noncomputable def expectedAssignmentMax (μ : Measure ℝ) (n : ℕ) : ℝ :=
  ∫ x : Fin n × Fin n → ℝ,
    assignmentMax (fun i j (x : Fin n × Fin n → ℝ) ↦ x (i, j)) x
      ∂(Measure.pi fun _ : Fin n × Fin n ↦ μ)

/-- Definitional unfolding of `expectedAssignmentMax μ n`. -/
theorem expectedAssignmentMax_def (μ : Measure ℝ) (n : ℕ) :
    expectedAssignmentMax μ n =
      ∫ x : Fin n × Fin n → ℝ,
        assignmentMax (fun i j (x : Fin n × Fin n → ℝ) ↦ x (i, j)) x
          ∂(Measure.pi fun _ : Fin n × Fin n ↦ μ) :=
  rfl

/-- Integrability of `iidMax X` whenever each `X i` has law $\mu$ with finite first moment. -/
theorem integrable_iidMax {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) (hint : Integrable id μ) :
    Integrable (iidMax X) P := by
  let Y : Fin n → Ω → ℝ := fun i ↦ (hlaw i).aemeasurable.mk (X i)
  have hae : ∀ᵐ ω ∂P, ∀ i : Fin n, X i ω = Y i ω :=
    ae_all_iff.mpr fun i ↦ (hlaw i).aemeasurable.ae_eq_mk
  have hmeas : AEStronglyMeasurable (iidMax X) P := by
    refine (measurable_iidMax fun i ↦
      (hlaw i).aemeasurable.measurable_mk).aestronglyMeasurable.congr ?_
    filter_upwards [hae] with ω hω
    simp only [iidMax_apply]
    congr 1
    funext i
    exact (hω i).symm
  have hdom : Integrable (fun ω ↦ ∑ i : Fin n, |X i ω|) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ ((hlaw i).integrable hint).abs
  refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ X i ω)
  rw [Real.norm_eq_abs, iidMax_apply, hi₀]
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (X i ω)) (Finset.mem_univ i₀)

/-- Integrability of `assignmentMax X` whenever each `X i j` has law $\mu$ with finite first
moment. -/
theorem integrable_assignmentMax {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {X : Fin n → Fin n → Ω → ℝ}
    (hlaw : ∀ i j, ProbabilityTheory.HasLaw (X i j) μ P) (hint : Integrable id μ) :
    Integrable (assignmentMax X) P := by
  let Y : Fin n → Fin n → Ω → ℝ := fun i j ↦ (hlaw i j).aemeasurable.mk (X i j)
  have hae : ∀ᵐ ω ∂P, ∀ i j : Fin n, X i j ω = Y i j ω :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (hlaw i j).aemeasurable.ae_eq_mk
  have hmeas : AEStronglyMeasurable (assignmentMax X) P := by
    refine (measurable_assignmentMax fun i j ↦
      (hlaw i j).aemeasurable.measurable_mk).aestronglyMeasurable.congr ?_
    filter_upwards [hae] with ω hω
    simp only [assignmentMax_apply, ProbabilityTheory.matchingCost_apply]
    congr 1
    funext π
    exact Finset.sum_congr rfl fun i _ ↦ (hω i (π i)).symm
  have hdom : Integrable (fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, |X i j ω|) P :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ ((hlaw i j).integrable hint).abs
  refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  obtain ⟨π₀, _, hπ₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun π : Equiv.Perm (Fin n) ↦ ProbabilityTheory.matchingCost (fun i j ↦ X i j ω) π)
  rw [Real.norm_eq_abs, assignmentMax_apply, hπ₀, ProbabilityTheory.matchingCost_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (X i j ω)) (Finset.mem_univ (π₀ i))

/-- Distributional invariance of the i.i.d. maximum: for any independent family `X` with common
probability law $\mu$, `iidMax X` has the same law as the canonical coordinate maximum under
`Measure.pi fun _ : Fin n ↦ μ`. -/
theorem hasLaw_iidMax_pi {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {X : Fin n → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    ProbabilityTheory.HasLaw (iidMax X)
      ((Measure.pi fun _ : Fin n ↦ μ).map (iidMax fun i (x : Fin n → ℝ) ↦ x i)) P := by
  have hΦm : AEMeasurable (fun ω (i : Fin n) ↦ X i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable
  have hΦeq : P.map (fun ω (i : Fin n) ↦ X i ω) = Measure.pi fun _ : Fin n ↦ μ := by
    rw [hindep.map_fun_eq_pi_map fun i ↦ (hlaw i).aemeasurable]
    congr 1
    funext i
    exact (hlaw i).map_eq
  have hΦ : ProbabilityTheory.HasLaw (fun ω (i : Fin n) ↦ X i ω)
      (Measure.pi fun _ : Fin n ↦ μ) P := ⟨hΦm, hΦeq⟩
  have hm : Measurable (iidMax fun i (x : Fin n → ℝ) ↦ x i) :=
    measurable_iidMax fun i ↦ measurable_pi_apply i
  exact (ProbabilityTheory.hasLaw_map hm.aemeasurable).comp hΦ

/-- Law-invariance of the expected i.i.d. maximum:
$\mathbb{E}[M_n] = \mathrm{expectedIIDMax}\,\mu\,n$ for any independent family with law $\mu$. -/
theorem integral_iidMax_eq_expectedIIDMax {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {X : Fin n → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    ∫ ω, iidMax X ω ∂P = expectedIIDMax μ n := by
  have hΦm : AEMeasurable (fun ω (i : Fin n) ↦ X i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable
  have hΦeq : P.map (fun ω (i : Fin n) ↦ X i ω) = Measure.pi fun _ : Fin n ↦ μ := by
    rw [hindep.map_fun_eq_pi_map fun i ↦ (hlaw i).aemeasurable]
    congr 1
    funext i
    exact (hlaw i).map_eq
  have hΦ : ProbabilityTheory.HasLaw (fun ω (i : Fin n) ↦ X i ω)
      (Measure.pi fun _ : Fin n ↦ μ) P := ⟨hΦm, hΦeq⟩
  have hm : Measurable (iidMax fun i (x : Fin n → ℝ) ↦ x i) :=
    measurable_iidMax fun i ↦ measurable_pi_apply i
  simpa [expectedIIDMax_def] using hΦ.integral_comp hm.aestronglyMeasurable

/-- Law-invariance of the expected random assignment maximum:
$\mathbb{E}[\mathcal{M}_n] = \mathrm{expectedAssignmentMax}\,\mu\,n$ for any independent array
with common law $\mu$. -/
theorem integral_assignmentMax_eq_expectedAssignmentMax {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {X : Fin n → Fin n → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (Function.uncurry X) P)
    (hlaw : ∀ i j, ProbabilityTheory.HasLaw (X i j) μ P) :
    ∫ ω, assignmentMax X ω ∂P = expectedAssignmentMax μ n := by
  have hΦm : AEMeasurable (fun ω (ij : Fin n × Fin n) ↦ X ij.1 ij.2 ω) P :=
    aemeasurable_pi_iff.mpr fun ij ↦ (hlaw ij.1 ij.2).aemeasurable
  have hΦeq :
      P.map (fun ω (ij : Fin n × Fin n) ↦ X ij.1 ij.2 ω) =
        Measure.pi fun _ : Fin n × Fin n ↦ μ := by
    have hmap := hindep.map_fun_eq_pi_map (fun ij : Fin n × Fin n ↦ (hlaw ij.1 ij.2).aemeasurable)
    simpa [Function.uncurry] using hmap.trans (by
      congr 1
      funext ij
      exact (hlaw ij.1 ij.2).map_eq)
  have hΦ : ProbabilityTheory.HasLaw (fun ω (ij : Fin n × Fin n) ↦ X ij.1 ij.2 ω)
      (Measure.pi fun _ : Fin n × Fin n ↦ μ) P := ⟨hΦm, hΦeq⟩
  have hm : Measurable (assignmentMax fun i j (x : Fin n × Fin n → ℝ) ↦ x (i, j)) :=
    measurable_assignmentMax fun i j ↦ measurable_pi_apply (i, j)
  simpa [expectedAssignmentMax_def] using hΦ.integral_comp hm.aestronglyMeasurable

/-- Exact upper-tail probability of an i.i.d. maximum:
$\mathbb{P}(M_n \ge r) = 1 - (1 - \mu([r, \infty)))^n$. -/
theorem measureReal_iidMax_ge {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : Fin n → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) (r : ℝ) :
    P.real {ω | r ≤ iidMax X ω} = 1 - (1 - μ.real (Set.Ici r)) ^ n := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hnm : NullMeasurableSet {ω | r ≤ iidMax X ω} P :=
    (hasLaw_iidMax_pi hindep hlaw).aemeasurable.nullMeasurable measurableSet_Ici
  have hcompl : {ω | r ≤ iidMax X ω}ᶜ =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)), X i ⁻¹' Set.Iio r := by
    ext ω
    simp [iidMax_apply]
  have hinter : P (⋂ i ∈ (Finset.univ : Finset (Fin n)), X i ⁻¹' Set.Iio r) =
      ∏ i : Fin n, μ (Set.Iio r) := by
    rw [hindep.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ ↦ Set.Iio r)
      fun _ _ ↦ measurableSet_Iio]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact (hlaw i).measure_eq measurableSet_Iio
  have hinter_real : P.real {ω | r ≤ iidMax X ω}ᶜ = (μ.real (Set.Iio r)) ^ n := by
    rw [hcompl, measureReal_def, hinter, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow]
    rfl
  rw [← compl_compl {ω | r ≤ iidMax X ω}, probReal_compl_eq_one_sub₀ hnm.compl, hinter_real,
    ← Set.compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]

/-- Canonical product-measure upper-tail formula for the i.i.d. coordinate maximum. -/
theorem measureReal_pi_iidMax_ge (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} [NeZero n] (r : ℝ) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x | r ≤ iidMax (fun i (x : Fin n → ℝ) ↦ x i) x} =
      1 - (1 - μ.real (Set.Ici r)) ^ n :=
  measureReal_iidMax_ge (ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw) r

/-! ### 3. Layer-cake expectation decomposition -/

private lemma integrableOn_Ioi_measureReal_le_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Integrable f P) (hf_nn : 0 ≤ᵐ[P] f) :
    IntegrableOn (fun r ↦ P.real {ω | r ≤ f ω}) (Set.Ioi 0) volume := by
  have hanti : Antitone (fun r : ℝ ↦ P.real {ω | r ≤ f ω}) :=
    fun _ _ hst ↦ measureReal_mono fun _ ha ↦ hst.trans ha
  have hmeas : Measurable (fun r : ℝ ↦ P.real {ω | r ≤ f ω}) := hanti.measurable
  have hfin : HasFiniteIntegral (fun r ↦ P.real {ω | r ≤ f ω}) (volume.restrict (Set.Ioi 0)) := by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ measureReal_nonneg)]
    have key := lintegral_eq_lintegral_meas_le P hf_nn hf.aemeasurable
    have hlhs : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P < ∞ := hf.lintegral_lt_top
    calc
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (P.real {ω | r ≤ f ω}) ∂volume
          ≤ ∫⁻ r in Set.Ioi (0 : ℝ), P {ω | r ≤ f ω} ∂volume :=
            setLIntegral_mono' measurableSet_Ioi fun _ _ ↦ ENNReal.ofReal_toReal_le
      _ = ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := key.symm
      _ < ∞ := hlhs
  exact ⟨hmeas.aestronglyMeasurable, hfin⟩

private lemma setOf_le_max_zero {Ω : Type*} (Y : Ω → ℝ) {r : ℝ} (hr : 0 < r) :
    {ω | r ≤ max (Y ω) 0} = {ω | r ≤ Y ω} := by
  ext ω
  simp only [Set.mem_ofPred_eq, le_max_iff]
  exact ⟨fun h ↦ h.resolve_right (not_le_of_gt hr), Or.inl⟩

private lemma setOf_le_max_neg_zero {Ω : Type*} (Y : Ω → ℝ) {r : ℝ} (hr : 0 < r) :
    {ω | r ≤ max (-Y ω) 0} = {ω | Y ω ≤ -r} := by
  ext ω
  simp only [Set.mem_ofPred_eq, le_max_iff]
  exact ⟨fun h ↦ by linarith [h.resolve_right (not_le_of_gt hr)], fun h ↦ Or.inl (by linarith)⟩

/-- Integrability of the upper-tail probability function $r \mapsto P(\{Y \ge r\})$ on
$(0, \infty)$ for every integrable real random variable $Y$. -/
theorem integrableOn_Ioi_measureReal_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : Integrable Y P) :
    IntegrableOn (fun r ↦ P.real {ω | r ≤ Y ω}) (Set.Ioi 0) volume := by
  have hnn : 0 ≤ᵐ[P] fun ω ↦ max (Y ω) 0 := Eventually.of_forall fun _ ↦ le_max_right _ _
  refine (integrableOn_Ioi_measureReal_le_of_nonneg hY.pos_part hnn).congr_fun
    (fun r hr ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [setOf_le_max_zero Y hr]

/-- Integrability of the lower-tail probability function $r \mapsto P(\{Y \le -r\})$ on
$(0, \infty)$ for every integrable real random variable $Y$. -/
theorem integrableOn_Ioi_measureReal_le_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : Integrable Y P) :
    IntegrableOn (fun r ↦ P.real {ω | Y ω ≤ -r}) (Set.Ioi 0) volume := by
  have hnn : 0 ≤ᵐ[P] fun ω ↦ max (-Y ω) 0 := Eventually.of_forall fun _ ↦ le_max_right _ _
  refine (integrableOn_Ioi_measureReal_le_of_nonneg hY.neg_part hnn).congr_fun
    (fun r hr ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [setOf_le_max_neg_zero Y hr]

/-- Signed Bochner layer-cake identity:
$\int Y\,dP = \int_0^\infty P(Y \ge r)\,dr - \int_0^\infty P(Y \le -r)\,dr$. -/
theorem integral_eq_setIntegral_Ioi_ge_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : Integrable Y P) :
    ∫ ω, Y ω ∂P =
      (∫ r in Set.Ioi (0 : ℝ), P.real {ω | r ≤ Y ω}) -
        (∫ r in Set.Ioi (0 : ℝ), P.real {ω | Y ω ≤ -r}) := by
  have hfun : Y = fun ω ↦ max (Y ω) 0 - max (-Y ω) 0 := funext fun ω ↦ by
    rcases le_total (Y ω) 0 with h | h <;> simp [h]
  have hpos_int : ∫ ω, max (Y ω) 0 ∂P = ∫ r in Set.Ioi (0 : ℝ), P.real {ω | r ≤ Y ω} := by
    rw [hY.pos_part.integral_eq_integral_meas_le (Eventually.of_forall fun _ ↦ le_max_right _ _)]
    exact setIntegral_congr_fun measurableSet_Ioi
      fun r hr ↦ congrArg P.real (setOf_le_max_zero Y hr)
  have hneg_int : ∫ ω, max (-Y ω) 0 ∂P = ∫ r in Set.Ioi (0 : ℝ), P.real {ω | Y ω ≤ -r} := by
    rw [hY.neg_part.integral_eq_integral_meas_le (Eventually.of_forall fun _ ↦ le_max_right _ _)]
    exact setIntegral_congr_fun measurableSet_Ioi
      fun r hr ↦ congrArg P.real (setOf_le_max_neg_zero Y hr)
  conv_lhs => rw [hfun]
  rw [integral_sub hY.pos_part hY.neg_part, hpos_int, hneg_int]

/-- Uniform first-moment bound on the lower-tail integral of the canonical i.i.d. maximum:
$\int_0^\infty \mu^{\otimes n}(\{M_n \le -r\})\,dr \le \int |x|\,d\mu$. -/
theorem setIntegral_Ioi_measureReal_iidMax_le_neg_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} [NeZero n] (hint : Integrable id μ) :
    ∫ r in Set.Ioi (0 : ℝ),
        (Measure.pi fun _ : Fin n ↦ μ).real
          {x | iidMax (fun i (x : Fin n → ℝ) ↦ x i) x ≤ -r} ≤
      ∫ x, |x| ∂μ := by
  let πμ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have hlhs_int : IntegrableOn
      (fun r ↦ πμ.real {x | iidMax (fun i (x : Fin n → ℝ) ↦ x i) x ≤ -r})
      (Set.Ioi 0) volume := by
    refine integrableOn_Ioi_measureReal_le_neg ?_
    exact integrable_iidMax (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw) hint
  have hrhs_int : IntegrableOn (fun r ↦ μ.real {y : ℝ | r ≤ |y|}) (Set.Ioi 0) volume :=
    integrableOn_Ioi_measureReal_ge hint.abs
  have hle : ∀ r : ℝ,
      πμ.real {x | iidMax (fun i (x : Fin n → ℝ) ↦ x i) x ≤ -r} ≤
        μ.real {y : ℝ | r ≤ |y|} := by
    intro r
    have hsub : {x : Fin n → ℝ | iidMax (fun i (x : Fin n → ℝ) ↦ x i) x ≤ -r} ⊆
        (fun x : Fin n → ℝ ↦ x 0) ⁻¹' {y : ℝ | r ≤ |y|} := by
      intro x hx
      have hx0 : x 0 ≤ -r :=
        (Finset.le_sup' (fun i ↦ x i) (Finset.mem_univ (0 : Fin n))).trans hx
      exact (show r ≤ -x 0 by linarith).trans (neg_le_abs (x 0))
    have heval : πμ.real ((fun x : Fin n → ℝ ↦ x 0) ⁻¹' {y : ℝ | r ≤ |y|}) =
        μ.real {y : ℝ | r ≤ |y|} := by
      rw [← (measurePreserving_eval (fun _ : Fin n ↦ μ) (0 : Fin n)).map_eq,
        map_measureReal_apply (measurable_pi_apply 0)
          (measurableSet_le measurable_const continuous_abs.measurable)]
    exact (measureReal_mono hsub).trans_eq heval
  have hmono : ∫ r in Set.Ioi (0 : ℝ),
        πμ.real {x | iidMax (fun i (x : Fin n → ℝ) ↦ x i) x ≤ -r} ≤
      ∫ r in Set.Ioi (0 : ℝ), μ.real {y : ℝ | r ≤ |y|} :=
    integral_mono hlhs_int hrhs_int hle
  have habs_int : ∫ y, |y| ∂μ = ∫ r in Set.Ioi (0 : ℝ), μ.real {y : ℝ | r ≤ |y|} :=
    hint.abs.integral_eq_integral_meas_le (Eventually.of_forall fun _ ↦ abs_nonneg _)
  exact hmono.trans_eq habs_int.symm

end Papers.arxiv_2201_11390
