module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James G Ronan, "Markov Kernels in Optimal
   Transport via Extending c-Cyclic Monotonicity", arXiv:2210.03776 (v1),
   https://arxiv.org/abs/2210.03776. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.MeasureTheory.OptimalTransport.Cost.Mixture
import TauCeti.MeasureTheory.OptimalTransport.Duality.SchachermayerTeichmann
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement

/-!
# One-Dimensional Optimal Transport and Monotone Couplings

This module formalizes Section 5.2 ("Review of One-Dimensional Optimal Transport", lines 683–739)
of James G. Ronan, *Markov Kernels in Optimal Transport via Extending $c$-Cyclic Monotonicity*
(`arXiv:2210.03776v1`), under standard Lean axioms, together with the equal-mass finite-measure
extensions used in Section 5.3 for signed optimal transport on $\mathbb{R}$.

## Main declarations

* `Papers.arxiv_2210_03776.map_quantile_volume_Icc` — inverse transform sampling on the closed
  unit interval $[0, 1]$: pushing $\mathscr{L}\restriction_{[0, 1]}$ forward along
  $\mu.\mathrm{quantile}$ recovers any real probability measure $\mu$.
* `Papers.arxiv_2210_03776.map_quantile_prod_volume_Icc` and
  `Papers.arxiv_2210_03776.quantileCoupling_Iic_prod_Iic` — representation of the monotone
  coupling $\gamma_{\mathrm{mon}}$ on $[0, 1]$ and its cumulative rectangle identity
  $\gamma_{\mathrm{mon}}((-\infty, c] \times (-\infty, d]) = \min(F_\mu(c), F_\nu(d))$.
* `Papers.arxiv_2210_03776.finiteMonotoneCoupling` — homogeneous extension of the monotone
  coupling to finite real measures of arbitrary equal mass $M = \mu(\mathbb{R}) = \nu(\mathbb{R})$,
  with cumulative rectangle formula `finiteMonotoneCoupling_Iic_prod_Iic` and off-diagonal zero
  quadrant identities `finiteMonotoneCoupling_Iic_prod_Ioi_eq_zero` and
  `finiteMonotoneCoupling_Ioi_prod_Iic_eq_zero`.
* `Papers.arxiv_2210_03776.IsComonotone` and
  `Papers.arxiv_2210_03776.IsComonotone.isCyclicallyMonotone_sub_of_convexOn` — comonotone
  subsets of $\mathbb{R} \times \mathbb{R}$ are $c$-cyclically monotone for every convex
  translation cost $c(x, y) = h(y - x)$.
* `Papers.arxiv_2210_03776.isOptimalCoupling_quantileCoupling_of_convexOn` and
  `Papers.arxiv_2210_03776.isOptimalCoupling_finiteMonotoneCoupling_of_convexOn` — optimality of
  the monotone coupling for nonnegative convex difference costs $c(x, y) = h(y - x)$.
* `Papers.arxiv_2210_03776.eq_quantileCoupling_of_isOptimalCoupling_of_strictConvexOn`,
  `Papers.arxiv_2210_03776.existsUnique_isOptimalCoupling_of_strictConvexOn`, and
  `Papers.arxiv_2210_03776.eq_finiteMonotoneCoupling_of_isOptimalCoupling_of_strictConvexOn` —
  strictly convex difference costs of finite optimal value admit the monotone coupling as their
  unique optimal plan.
* `Papers.arxiv_2210_03776.halfOpenIntervalAt`, `Papers.arxiv_2210_03776.closedIntervalAt`,
  `Papers.arxiv_2210_03776.halfOpenBlockUnion`, and `Papers.arxiv_2210_03776.closedBlockUnion`
  — interval partitions and diagonal block unions associated with interior cut points on
  $\mathbb{R}$.
* `Papers.arxiv_2210_03776.quantileCoupling_compl_halfOpenBlockUnion_eq_zero`,
  `Papers.arxiv_2210_03776.finiteMonotoneCoupling_compl_halfOpenBlockUnion_eq_zero`,
  `Papers.arxiv_2210_03776.support_quantileCoupling_subset_closedBlockUnion`, and
  `Papers.arxiv_2210_03776.support_finiteMonotoneCoupling_subset_closedBlockUnion` — measure
  concentration on half-open diagonal blocks and topological support containment in closed diagonal
  blocks when cumulative masses agree at cut points.
* `Papers.arxiv_2210_03776.monotonePlanStructure_support_counterexample` — explicit atomless,
  compactly supported probability measures witnessing that topological support need not lie inside
  the literal union of half-open rectangles when a marginal has a gap across a cut level.

## Source correspondence

* Theorem 5.2 (`prop:pseudoinvpush`, lines 688–692) ↔ `map_quantile_volume_Icc`,
  `measurePreserving_quantile_Icc`.
* Definition of $\gamma_{\mathrm{mon}}$ and cumulative rectangle formula (lines 695–703) ↔
  `map_quantile_prod_volume_Icc`, `quantileCoupling_Iic_prod_Iic`, `finiteMonotoneCoupling`,
  `finiteMonotoneCoupling_Iic_prod_Iic`.
* Theorem 5.3 (`thm:1dot`, lines 707–712) ↔ `isOptimalCoupling_quantileCoupling_of_convexOn`,
  `eq_quantileCoupling_of_isOptimalCoupling_of_strictConvexOn`,
  `existsUnique_isOptimalCoupling_of_strictConvexOn`, and finite-measure counterparts
  `isOptimalCoupling_finiteMonotoneCoupling_of_convexOn`,
  `eq_finiteMonotoneCoupling_of_isOptimalCoupling_of_strictConvexOn`,
  `existsUnique_isOptimalCoupling_finite_of_strictConvexOn`.
* Lemma 5.1 (`lem:monotoneplanstructure`, lines 717–738) ↔
  `quantileCoupling_Ioi_prod_Iic_eq_zero`, `quantileCoupling_Iic_prod_Ioi_eq_zero`,
  `quantileCoupling_compl_halfOpenBlockUnion_eq_zero`,
  `finiteMonotoneCoupling_compl_halfOpenBlockUnion_eq_zero`,
  `support_quantileCoupling_subset_closedBlockUnion`,
  `support_finiteMonotoneCoupling_subset_closedBlockUnion`, and
  `monotonePlanStructure_support_counterexample`.

## Formalization Notes

In Lemma 5.1 (`lem:monotoneplanstructure`, `arXiv:2210.03776v1`, lines 717–738), the proof shows
that the off-diagonal quadrants $(c_i, \infty) \times (-\infty, d_i]$ and
$(-\infty, c_i] \times (d_i, \infty)$ have $\gamma_{\mathrm{mon}}$-measure zero, so no mass of
$\gamma_{\mathrm{mon}}$ lies outside $\bigcup_{i=1}^N (c_{i-1}, c_i] \times (d_{i-1}, d_i]$.
Because topological support $\mathrm{supp}(\gamma_{\mathrm{mon}})$ is closed while half-open
rectangles are not closed, a boundary point $(c_i, d_i')$ with $d_i' > d_i$ can belong to
$\mathrm{supp}(\gamma_{\mathrm{mon}})$ when $\nu$ assigns zero mass to $(d_i, d_i')$, as shown in
`monotonePlanStructure_support_counterexample`. Both sharp formulations are proved here: full
measure concentration on the half-open block union
(`quantileCoupling_compl_halfOpenBlockUnion_eq_zero`, which suffices for the Radon–Nikodym argument
in Section 5.3) and topological support inclusion in the closed block union
(`support_quantileCoupling_subset_closedBlockUnion`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2210_03776

/-! ### Pseudo-inverse pushforward and monotone coupling on `[0, 1]` -/

/-- Pushing Lebesgue measure restricted to the closed unit interval `[0, 1]` forward along the
quantile function of a real probability law recovers that law. -/
theorem map_quantile_volume_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map μ.quantile = μ := by
  rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
  exact μ.map_quantile_volume_Ioo

/-- The quantile function of a real probability measure is measure-preserving from Lebesgue
measure restricted to `[0, 1]` onto the measure itself. -/
theorem measurePreserving_quantile_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving μ.quantile (volume.restrict (Set.Icc (0 : ℝ) 1)) μ :=
  ⟨μ.measurable_quantile, map_quantile_volume_Icc μ⟩

/-- Pushing Lebesgue measure restricted to `[0, 1]` forward along the pair of quantile functions
produces the monotone quantile coupling, since the endpoints `{0, 1}` are Lebesgue-null. -/
theorem map_quantile_prod_volume_Icc (μ ν : Measure ℝ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t ↦ (μ.quantile t, ν.quantile t)) =
      μ.quantileCoupling ν := by
  rw [Measure.quantileCoupling_def, MeasureTheory.restrict_Ioo_eq_restrict_Icc]

/-- The monotone coupling of two real laws assigns to the upper-left off-diagonal quadrant
`Ioi c ×ˢ Iic d` the positive part of `cdf ν d - cdf μ c`. -/
@[simp, grind =]
theorem quantileCoupling_Ioi_prod_Iic (μ ν : Measure ℝ) (c d : ℝ) :
    μ.quantileCoupling ν (Set.Ioi c ×ˢ Set.Iic d) =
      ENNReal.ofReal (ProbabilityTheory.cdf ν d - ProbabilityTheory.cdf μ c) := by
  have hmeas : MeasurableSet (Set.Ioi c ×ˢ Set.Iic d) :=
    measurableSet_Ioi.prod measurableSet_Iic
  have hpre : Prod.swap ⁻¹' (Set.Ioi c ×ˢ Set.Iic d) = Set.Iic d ×ˢ Set.Ioi c := by
    ext ⟨y, x⟩
    simp
  rw [← Measure.map_swap_quantileCoupling ν μ, Measure.map_apply measurable_swap hmeas, hpre,
    Measure.quantileCoupling_Iic_prod_Ioi]

/-- Cumulative rectangle identity for the monotone coupling of two real probability laws: the mass
of `(-∞, c] × (-∞, d]` equals `min (cdf μ c) (cdf ν d)`. -/
theorem quantileCoupling_Iic_prod_Iic (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c d : ℝ) :
    μ.quantileCoupling ν (Set.Iic c ×ˢ Set.Iic d) =
      ENNReal.ofReal (min (ProbabilityTheory.cdf μ c) (ProbabilityTheory.cdf ν d)) := by
  have hsplit : Set.Iic c ×ˢ (Set.univ : Set ℝ) =
      (Set.Iic c ×ˢ Set.Iic d) ∪ (Set.Iic c ×ˢ Set.Ioi d) := by
    rw [← Set.prod_union, Set.Iic_union_Ioi]
  have hdisj : Disjoint (Set.Iic c ×ˢ Set.Iic d) (Set.Iic c ×ˢ Set.Ioi d) :=
    Set.disjoint_iff.2 fun z ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ not_lt_of_ge h1 h2
  have hsum : μ.quantileCoupling ν (Set.Iic c ×ˢ Set.Iic d) +
      ENNReal.ofReal (ProbabilityTheory.cdf μ c - ProbabilityTheory.cdf ν d) =
      ENNReal.ofReal (ProbabilityTheory.cdf μ c) := by
    rw [← Measure.quantileCoupling_Iic_prod_Ioi μ ν c d,
      ← measure_union hdisj (measurableSet_Iic.prod measurableSet_Ioi), ← hsplit,
      (μ.isCoupling_quantileCoupling ν).measure_prod_univ measurableSet_Iic,
      ProbabilityTheory.ofReal_cdf]
  have hrhs : ENNReal.ofReal (min (ProbabilityTheory.cdf μ c) (ProbabilityTheory.cdf ν d)) +
      ENNReal.ofReal (ProbabilityTheory.cdf μ c - ProbabilityTheory.cdf ν d) =
      ENNReal.ofReal (ProbabilityTheory.cdf μ c) := by
    rcases le_total (ProbabilityTheory.cdf μ c) (ProbabilityTheory.cdf ν d) with hle | hge
    · rw [min_eq_left hle, ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 hle), add_zero]
    · rw [min_eq_right hge, ← ENNReal.ofReal_add (ProbabilityTheory.cdf_nonneg ν d)
        (sub_nonneg.2 hge), add_sub_cancel]
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (hsum.trans hrhs.symm)

/-- When `cdf μ c ≤ cdf ν d`, the monotone coupling assigns zero mass to `(-∞, c] × (d, ∞)`. -/
theorem quantileCoupling_Iic_prod_Ioi_eq_zero_of_le (μ ν : Measure ℝ) {c d : ℝ}
    (hcd : ProbabilityTheory.cdf μ c ≤ ProbabilityTheory.cdf ν d) :
    μ.quantileCoupling ν (Set.Iic c ×ˢ Set.Ioi d) = 0 := by
  rw [Measure.quantileCoupling_Iic_prod_Ioi, ENNReal.ofReal_eq_zero]
  linarith

/-- When `cdf ν d ≤ cdf μ c`, the monotone coupling assigns zero mass to `(c, ∞) × (-∞, d]`. -/
theorem quantileCoupling_Ioi_prod_Iic_eq_zero_of_le (μ ν : Measure ℝ) {c d : ℝ}
    (hcd : ProbabilityTheory.cdf ν d ≤ ProbabilityTheory.cdf μ c) :
    μ.quantileCoupling ν (Set.Ioi c ×ˢ Set.Iic d) = 0 := by
  rw [quantileCoupling_Ioi_prod_Iic, ENNReal.ofReal_eq_zero]
  linarith

/-- When `cdf μ c = cdf ν d`, the monotone coupling assigns zero mass to `(-∞, c] × (d, ∞)`. -/
theorem quantileCoupling_Iic_prod_Ioi_eq_zero (μ ν : Measure ℝ) {c d : ℝ}
    (hcd : ProbabilityTheory.cdf μ c = ProbabilityTheory.cdf ν d) :
    μ.quantileCoupling ν (Set.Iic c ×ˢ Set.Ioi d) = 0 :=
  quantileCoupling_Iic_prod_Ioi_eq_zero_of_le μ ν hcd.le

/-- When `cdf μ c = cdf ν d`, the monotone coupling assigns zero mass to `(c, ∞) × (-∞, d]`. -/
theorem quantileCoupling_Ioi_prod_Iic_eq_zero (μ ν : Measure ℝ) {c d : ℝ}
    (hcd : ProbabilityTheory.cdf μ c = ProbabilityTheory.cdf ν d) :
    μ.quantileCoupling ν (Set.Ioi c ×ˢ Set.Iic d) = 0 :=
  quantileCoupling_Ioi_prod_Iic_eq_zero_of_le μ ν hcd.ge

/-! ### Monotone coupling for equal-mass finite measures -/

/-- Homogeneous extension of the one-dimensional monotone coupling to arbitrary real measures of
finite total mass: zero when `μ` has zero or infinite total mass, and `μ(ℝ)` times the monotone
quantile coupling of the normalized probability measures `(μ(ℝ))⁻¹ • μ` and `(ν(ℝ))⁻¹ • ν`
otherwise. -/
def finiteMonotoneCoupling (μ ν : Measure ℝ) : Measure (ℝ × ℝ) :=
  if μ Set.univ = 0 ∨ μ Set.univ = ⊤ then 0
  else (μ Set.univ) • (((μ Set.univ)⁻¹ • μ).quantileCoupling ((ν Set.univ)⁻¹ • ν))

/-- Defining formula for `finiteMonotoneCoupling`. -/
theorem finiteMonotoneCoupling_def (μ ν : Measure ℝ) :
    finiteMonotoneCoupling μ ν =
      if μ Set.univ = 0 ∨ μ Set.univ = ⊤ then 0
      else (μ Set.univ) • (((μ Set.univ)⁻¹ • μ).quantileCoupling ((ν Set.univ)⁻¹ • ν)) := by
  rfl

/-- Evaluation formula for `finiteMonotoneCoupling` on any set. -/
theorem finiteMonotoneCoupling_apply (μ ν : Measure ℝ) (s : Set (ℝ × ℝ)) :
    finiteMonotoneCoupling μ ν s =
      if μ Set.univ = 0 ∨ μ Set.univ = ⊤ then 0
      else μ Set.univ * (((μ Set.univ)⁻¹ • μ).quantileCoupling ((ν Set.univ)⁻¹ • ν)) s := by
  rw [finiteMonotoneCoupling_def]
  split_ifs <;> simp

/-- The finite monotone coupling with zero source measure is zero. -/
@[simp, grind =]
theorem finiteMonotoneCoupling_zero_left (ν : Measure ℝ) :
    finiteMonotoneCoupling 0 ν = 0 := by
  simp [finiteMonotoneCoupling_def]

/-- When `μ` has zero total mass, `finiteMonotoneCoupling μ ν` vanishes. -/
theorem finiteMonotoneCoupling_of_measure_univ_eq_zero {μ : Measure ℝ}
    (h0 : μ Set.univ = 0) (ν : Measure ℝ) :
    finiteMonotoneCoupling μ ν = 0 := by
  rw [finiteMonotoneCoupling_def]
  split_ifs with h
  · rfl
  · exact False.elim (h (.inl h0))

/-- When `μ` has nonzero finite total mass, `finiteMonotoneCoupling μ ν` is the rescaled quantile
coupling of the normalized marginals. -/
theorem finiteMonotoneCoupling_eq_smul {μ : Measure ℝ} (h0 : μ Set.univ ≠ 0)
    (htop : μ Set.univ ≠ ⊤) (ν : Measure ℝ) :
    finiteMonotoneCoupling μ ν =
      (μ Set.univ) • (((μ Set.univ)⁻¹ • μ).quantileCoupling ((ν Set.univ)⁻¹ • ν)) := by
  rw [finiteMonotoneCoupling_def]
  split_ifs with h
  · exact False.elim (h.elim h0 htop)
  · rfl

/-- On probability measures, `finiteMonotoneCoupling` agrees with `Measure.quantileCoupling`. -/
@[simp, grind =]
theorem finiteMonotoneCoupling_eq_quantileCoupling (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    finiteMonotoneCoupling μ ν = μ.quantileCoupling ν := by
  rw [finiteMonotoneCoupling_eq_smul (by simp) (by simp)]
  simp

/-- `finiteMonotoneCoupling μ ν` is always a finite measure. -/
instance instIsFiniteMeasureFiniteMonotoneCoupling (μ ν : Measure ℝ) :
    IsFiniteMeasure (finiteMonotoneCoupling μ ν) := by
  rw [finiteMonotoneCoupling_def]
  split_ifs with h
  · infer_instance
  · obtain ⟨_, htop⟩ := not_or.mp h
    exact ⟨by simp [lt_top_iff_ne_top.2 htop]⟩

/-- Rescaling a nonzero finite measure on `ℝ` by the reciprocal of its total mass produces a
probability measure. -/
private theorem isProbabilityMeasure_inv_smul {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h0 : μ Set.univ ≠ 0) : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) :=
  ⟨by simp [ENNReal.inv_mul_cancel h0 (measure_ne_top μ Set.univ)]⟩

/-- When `μ` and `ν` are finite real measures of equal total mass, `finiteMonotoneCoupling μ ν` is
a coupling of `μ` and `ν`. -/
theorem isCoupling_finiteMonotoneCoupling (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ Set.univ = ν Set.univ) :
    TauCeti.IsCoupling (finiteMonotoneCoupling μ ν) μ ν := by
  rcases eq_or_ne (μ Set.univ) 0 with h0 | h0
  · rw [finiteMonotoneCoupling_of_measure_univ_eq_zero h0,
      Measure.measure_univ_eq_zero.mp h0,
      Measure.measure_univ_eq_zero.mp (hμν.symm.trans h0)]
    exact TauCeti.isCoupling_zero
  · have hμtop : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    have hνtop : ν Set.univ ≠ ⊤ := measure_ne_top ν Set.univ
    have hν0 : ν Set.univ ≠ 0 := hμν ▸ h0
    let _ : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) := isProbabilityMeasure_inv_smul h0
    let _ : IsProbabilityMeasure ((ν Set.univ)⁻¹ • ν) := isProbabilityMeasure_inv_smul hν0
    rw [finiteMonotoneCoupling_eq_smul h0 hμtop]
    have h := (((μ Set.univ)⁻¹ • μ).isCoupling_quantileCoupling ((ν Set.univ)⁻¹ • ν)).smul
      (μ Set.univ)
    have hfst : (μ Set.univ) • ((μ Set.univ)⁻¹ • μ) = μ := by
      rw [smul_smul, ENNReal.mul_inv_cancel h0 hμtop, one_smul]
    have hsnd : (μ Set.univ) • ((ν Set.univ)⁻¹ • ν) = ν := by
      rw [hμν, smul_smul, ENNReal.mul_inv_cancel hν0 hνtop, one_smul]
    rwa [hfst, hsnd] at h

/-- Cancellation identity `M * (M⁻¹ * x - M⁻¹ * y) = x - y` in `ℝ≥0∞` for nonzero finite `M` and
finite `y`. -/
private theorem ennreal_mul_inv_mul_sub {M x y : ℝ≥0∞} (hM0 : M ≠ 0) (hMtop : M ≠ ⊤)
    (hy : y ≠ ⊤) : M * (M⁻¹ * x - M⁻¹ * y) = x - y := by
  rcases le_total x y with hxy | hyx
  · rw [tsub_eq_zero_of_le (by gcongr), mul_zero, tsub_eq_zero_of_le hxy]
  · have hMinv_top : M⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hM0
    have hy' : M⁻¹ * y ≠ ⊤ := ENNReal.mul_ne_top hMinv_top hy
    have hsub : M⁻¹ * x - M⁻¹ * y = M⁻¹ * (x - y) := by
      refine ENNReal.sub_eq_of_eq_add hy' ?_
      rw [← mul_add, tsub_add_cancel_of_le hyx]
    rw [hsub, ← mul_assoc, ENNReal.mul_inv_cancel hM0 hMtop, one_mul]

/-- Off-diagonal lower-right quadrant mass of `finiteMonotoneCoupling`: for equal-mass finite
measures, `finiteMonotoneCoupling μ ν (Iic c ×ˢ Ioi d) = μ (Iic c) - ν (Iic d)`. -/
theorem finiteMonotoneCoupling_Iic_prod_Ioi (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ Set.univ = ν Set.univ) (c d : ℝ) :
    finiteMonotoneCoupling μ ν (Set.Iic c ×ˢ Set.Ioi d) =
      μ (Set.Iic c) - ν (Set.Iic d) := by
  rcases eq_or_ne (μ Set.univ) 0 with h0 | h0
  · have hμz : μ = 0 := Measure.measure_univ_eq_zero.mp h0
    have hνz : ν = 0 := Measure.measure_univ_eq_zero.mp (hμν.symm.trans h0)
    simp [hμz, hνz]
  · have hμtop : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    have hνtop : ν Set.univ ≠ ⊤ := measure_ne_top ν Set.univ
    have hν0 : ν Set.univ ≠ 0 := hμν ▸ h0
    let μ₀ := (μ Set.univ)⁻¹ • μ
    let ν₀ := (ν Set.univ)⁻¹ • ν
    let _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_inv_smul h0
    let _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_inv_smul hν0
    rw [finiteMonotoneCoupling_eq_smul h0 hμtop, smul_apply, smul_eq_mul,
      Measure.quantileCoupling_Iic_prod_Ioi,
      ENNReal.ofReal_sub _ (ProbabilityTheory.cdf_nonneg ν₀ d),
      ProbabilityTheory.ofReal_cdf, ProbabilityTheory.ofReal_cdf]
    dsimp only [μ₀, ν₀]
    simp only [smul_apply, smul_eq_mul, ← hμν]
    exact ennreal_mul_inv_mul_sub h0 hμtop (measure_ne_top ν _)

/-- Off-diagonal upper-left quadrant mass of `finiteMonotoneCoupling`: for equal-mass finite
measures, `finiteMonotoneCoupling μ ν (Ioi c ×ˢ Iic d) = ν (Iic d) - μ (Iic c)`. -/
theorem finiteMonotoneCoupling_Ioi_prod_Iic (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ Set.univ = ν Set.univ) (c d : ℝ) :
    finiteMonotoneCoupling μ ν (Set.Ioi c ×ˢ Set.Iic d) =
      ν (Set.Iic d) - μ (Set.Iic c) := by
  rcases eq_or_ne (μ Set.univ) 0 with h0 | h0
  · have hμz : μ = 0 := Measure.measure_univ_eq_zero.mp h0
    have hνz : ν = 0 := Measure.measure_univ_eq_zero.mp (hμν.symm.trans h0)
    simp [hμz, hνz]
  · have hμtop : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    have hνtop : ν Set.univ ≠ ⊤ := measure_ne_top ν Set.univ
    have hν0 : ν Set.univ ≠ 0 := hμν ▸ h0
    let μ₀ := (μ Set.univ)⁻¹ • μ
    let ν₀ := (ν Set.univ)⁻¹ • ν
    let _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_inv_smul h0
    let _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_inv_smul hν0
    rw [finiteMonotoneCoupling_eq_smul h0 hμtop, smul_apply, smul_eq_mul,
      quantileCoupling_Ioi_prod_Iic,
      ENNReal.ofReal_sub _ (ProbabilityTheory.cdf_nonneg μ₀ c),
      ProbabilityTheory.ofReal_cdf, ProbabilityTheory.ofReal_cdf]
    dsimp only [μ₀, ν₀]
    simp only [smul_apply, smul_eq_mul, ← hμν]
    exact ennreal_mul_inv_mul_sub h0 hμtop (measure_ne_top μ _)

/-- Cumulative rectangle identity for `finiteMonotoneCoupling` on equal-mass finite measures:
`finiteMonotoneCoupling μ ν (Iic c ×ˢ Iic d) = min (μ (Iic c)) (ν (Iic d))`. -/
theorem finiteMonotoneCoupling_Iic_prod_Iic (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ Set.univ = ν Set.univ) (c d : ℝ) :
    finiteMonotoneCoupling μ ν (Set.Iic c ×ˢ Set.Iic d) =
      min (μ (Set.Iic c)) (ν (Set.Iic d)) := by
  have hsplit : Set.Iic c ×ˢ (Set.univ : Set ℝ) =
      (Set.Iic c ×ˢ Set.Iic d) ∪ (Set.Iic c ×ˢ Set.Ioi d) := by
    rw [← Set.prod_union, Set.Iic_union_Ioi]
  have hdisj : Disjoint (Set.Iic c ×ˢ Set.Iic d) (Set.Iic c ×ˢ Set.Ioi d) :=
    Set.disjoint_iff.2 fun z ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ not_lt_of_ge h1 h2
  have hsum : finiteMonotoneCoupling μ ν (Set.Iic c ×ˢ Set.Iic d) +
      (μ (Set.Iic c) - ν (Set.Iic d)) = μ (Set.Iic c) := by
    rw [← finiteMonotoneCoupling_Iic_prod_Ioi μ ν hμν c d,
      ← measure_union hdisj (measurableSet_Iic.prod measurableSet_Ioi), ← hsplit,
      (isCoupling_finiteMonotoneCoupling μ ν hμν).measure_prod_univ measurableSet_Iic]
  have hrhs : min (μ (Set.Iic c)) (ν (Set.Iic d)) + (μ (Set.Iic c) - ν (Set.Iic d)) =
      μ (Set.Iic c) := by
    rcases le_total (μ (Set.Iic c)) (ν (Set.Iic d)) with hle | hge
    · rw [min_eq_left hle, tsub_eq_zero_of_le hle, add_zero]
    · rw [min_eq_right hge, add_comm, tsub_add_cancel_of_le hge]
  have hsub_ne_top : μ (Set.Iic c) - ν (Set.Iic d) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top μ _) tsub_le_self
  exact (ENNReal.add_left_inj hsub_ne_top).1 (hsum.trans hrhs.symm)

/-- When `μ (Iic c) ≤ ν (Iic d)`, `finiteMonotoneCoupling μ ν` gives zero mass to
`(-∞, c] × (d, ∞)`. -/
theorem finiteMonotoneCoupling_Iic_prod_Ioi_eq_zero_of_le (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ Set.univ = ν Set.univ) {c d : ℝ}
    (hcd : μ (Set.Iic c) ≤ ν (Set.Iic d)) :
    finiteMonotoneCoupling μ ν (Set.Iic c ×ˢ Set.Ioi d) = 0 := by
  rw [finiteMonotoneCoupling_Iic_prod_Ioi μ ν hμν c d, tsub_eq_zero_of_le hcd]

/-- When `ν (Iic d) ≤ μ (Iic c)`, `finiteMonotoneCoupling μ ν` gives zero mass to
`(c, ∞) × (-∞, d]`. -/
theorem finiteMonotoneCoupling_Ioi_prod_Iic_eq_zero_of_le (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ Set.univ = ν Set.univ) {c d : ℝ}
    (hcd : ν (Set.Iic d) ≤ μ (Set.Iic c)) :
    finiteMonotoneCoupling μ ν (Set.Ioi c ×ˢ Set.Iic d) = 0 := by
  rw [finiteMonotoneCoupling_Ioi_prod_Iic μ ν hμν c d, tsub_eq_zero_of_le hcd]

/-- When `μ (Iic c) = ν (Iic d)`, `finiteMonotoneCoupling μ ν` gives zero mass to
`(-∞, c] × (d, ∞)`. -/
theorem finiteMonotoneCoupling_Iic_prod_Ioi_eq_zero (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ Set.univ = ν Set.univ) {c d : ℝ}
    (hcd : μ (Set.Iic c) = ν (Set.Iic d)) :
    finiteMonotoneCoupling μ ν (Set.Iic c ×ˢ Set.Ioi d) = 0 :=
  finiteMonotoneCoupling_Iic_prod_Ioi_eq_zero_of_le μ ν hμν hcd.le

/-- When `μ (Iic c) = ν (Iic d)`, `finiteMonotoneCoupling μ ν` gives zero mass to
`(c, ∞) × (-∞, d]`. -/
theorem finiteMonotoneCoupling_Ioi_prod_Iic_eq_zero (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ Set.univ = ν Set.univ) {c d : ℝ}
    (hcd : μ (Set.Iic c) = ν (Set.Iic d)) :
    finiteMonotoneCoupling μ ν (Set.Ioi c ×ˢ Set.Iic d) = 0 :=
  finiteMonotoneCoupling_Ioi_prod_Iic_eq_zero_of_le μ ν hμν hcd.ge

/-! ### Comonotonicity, convex optimality, and strictly convex uniqueness -/

/-- A subset `S ⊆ ℝ × ℝ` is comonotone (monotone in the sense of Rockafellar and Santambrogio) if
it contains no strict inversion: whenever `p, q ∈ S` satisfy `p.1 < q.1`, one has `p.2 ≤ q.2`. -/
def IsComonotone (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p.1 < q.1 → p.2 ≤ q.2

/-- Defining condition for `IsComonotone`. -/
theorem isComonotone_def (S : Set (ℝ × ℝ)) :
    IsComonotone S ↔ ∀ p ∈ S, ∀ q ∈ S, p.1 < q.1 → p.2 ≤ q.2 :=
  Iff.rfl

/-- Symmetric no-inversion characterization of `IsComonotone`. -/
theorem isComonotone_iff_not_lt_and_gt (S : Set (ℝ × ℝ)) :
    IsComonotone S ↔ ∀ p ∈ S, ∀ q ∈ S, ¬ (p.1 < q.1 ∧ q.2 < p.2) := by
  simp only [isComonotone_def, not_and, not_lt]

/-- The empty set of pairs is comonotone. -/
@[simp]
theorem isComonotone_empty : IsComonotone ∅ := by
  simp [isComonotone_def]

/-- Any singleton in `ℝ × ℝ` is comonotone. -/
@[simp]
theorem isComonotone_singleton (z : ℝ × ℝ) : IsComonotone {z} := by
  intro p hp q hq hlt
  rw [Set.mem_singleton_iff] at hp hq
  rw [hp, hq] at hlt
  exact False.elim (lt_irrefl z.1 hlt)

/-- Comonotonicity is inherited by subsets. -/
theorem IsComonotone.mono {S T : Set (ℝ × ℝ)} (hT : IsComonotone T) (hST : S ⊆ T) :
    IsComonotone S :=
  fun p hp q hq ↦ hT p (hST hp) q (hST hq)

/-- The image of `(0, 1)` under the pair of quantile functions `(μ.quantile, ν.quantile)` is
comonotone. -/
theorem isComonotone_image_quantile (μ ν : Measure ℝ) :
    IsComonotone ((fun t ↦ (μ.quantile t, ν.quantile t)) '' Set.Ioo (0 : ℝ) 1) := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hlt
  have hst : s < t := by
    by_contra hts
    exact not_le_of_gt hlt (μ.monotoneOn_quantile ht hs (not_lt.mp hts))
  exact ν.monotoneOn_quantile hs ht hst.le

/-- Two-point convex rearrangement inequality: for `h` convex on `ℝ`, `x₁ ≤ x₂`, and `y₁ ≤ y₂`,
pairing in order costs no more than pairing in reverse order. -/
theorem convexOn_add_sub_le_add_sub_swap {h : ℝ → ℝ} (hh : ConvexOn ℝ Set.univ h)
    {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    h (y₁ - x₁) + h (y₂ - x₂) ≤ h (y₁ - x₂) + h (y₂ - x₁) := by
  let a := y₁ - x₂; let b := y₂ - x₁; let u := y₁ - x₁; let v := y₂ - x₂
  change h u + h v ≤ h a + h b
  have hau : a ≤ u := by dsimp [a, u]; linarith
  have hub : u ≤ b := by dsimp [u, b]; linarith
  rcases eq_or_ne a b with hab | hab
  · have hua : u = a := le_antisymm (hub.trans_eq hab.symm) hau
    have hva : v = a := by dsimp [a, b, u, v] at hab hua ⊢; linarith
    rw [hua, hva, hab]
  · have hba : 0 < b - a := sub_pos.2 (lt_of_le_of_ne (hau.trans hub) hab)
    let θ := (b - u) / (b - a); let η := (u - a) / (b - a)
    have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.2 hub) hba.le
    have hη : 0 ≤ η := div_nonneg (sub_nonneg.2 hau) hba.le
    have hθη : θ + η = 1 := by dsimp [θ, η]; rw [← add_div, sub_add_sub_cancel, div_self hba.ne']
    have hu_comb : θ • a + η • b = u := by simp only [θ, η, smul_eq_mul]; field_simp [hba.ne']; ring
    have hv_comb : η • a + θ • b = v := by
      have huv : u + v = a + b := by dsimp [a, b, u, v]; ring
      simp only [θ, η, smul_eq_mul]; field_simp [hba.ne']; linarith
    have h1 := hh.2 (x := a) (y := b) trivial trivial hθ hη hθη
    have h2 := hh.2 (x := a) (y := b) trivial trivial hη hθ (add_comm θ η ▸ hθη)
    rw [hu_comb] at h1; rw [hv_comb] at h2; simp only [smul_eq_mul] at h1 h2
    linarith [show (θ * h a + η * h b) + (η * h a + θ * h b) = (θ + η) * (h a + h b) by ring,
      show (θ + η) * (h a + h b) = h a + h b by rw [hθη, one_mul]]

/-- Strict two-point convex rearrangement inequality: for `h` strictly convex on `ℝ`, `x₁ < x₂`,
and `y₂ < y₁`, uncrossing the inverted pairs strictly lowers the total cost. -/
theorem strictConvexOn_add_sub_lt_add_sub_of_inversion {h : ℝ → ℝ}
    (hh : StrictConvexOn ℝ Set.univ h) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₂ < y₁) :
    h (y₁ - x₂) + h (y₂ - x₁) < h (y₁ - x₁) + h (y₂ - x₂) := by
  let a := y₂ - x₂; let b := y₁ - x₁; let u := y₁ - x₂; let v := y₂ - x₁
  change h u + h v < h b + h a
  have hau : a < u := by dsimp [a, u]; linarith
  have hub : u < b := by dsimp [u, b]; linarith
  have hab_lt : a < b := hau.trans hub
  have hba : 0 < b - a := sub_pos.2 hab_lt
  let θ := (b - u) / (b - a); let η := (u - a) / (b - a)
  have hθ : 0 < θ := div_pos (sub_pos.2 hub) hba
  have hη : 0 < η := div_pos (sub_pos.2 hau) hba
  have hθη : θ + η = 1 := by dsimp [θ, η]; rw [← add_div, sub_add_sub_cancel, div_self hba.ne']
  have hu_comb : θ • a + η • b = u := by simp only [θ, η, smul_eq_mul]; field_simp [hba.ne']; ring
  have hv_comb : η • a + θ • b = v := by
    have huv : u + v = a + b := by dsimp [a, b, u, v]; ring
    simp only [θ, η, smul_eq_mul]; field_simp [hba.ne']; linarith
  have h1 := hh.2 trivial trivial hab_lt.ne hθ hη hθη
  have h2 := hh.2 trivial trivial hab_lt.ne hη hθ (add_comm θ η ▸ hθη)
  rw [hu_comb] at h1; rw [hv_comb] at h2; simp only [smul_eq_mul] at h1 h2
  linarith [show (θ * h a + η * h b) + (η * h a + θ * h b) = (θ + η) * (h b + h a) by ring,
    show (θ + η) * (h b + h a) = h b + h a by rw [hθη, one_mul]]

/-- Finite monotone rearrangement inequality for a convex difference cost: if both `x` and `y`
are monotone on `Fin n`, then the identity permutation minimizes `∑ i, h (y (π i) - x i)`. -/
private theorem sum_sub_le_sum_perm_of_monotone_of_convexOn {h : ℝ → ℝ}
    (hh : ConvexOn ℝ Set.univ h) :
    ∀ {n : ℕ} {x y : Fin n → ℝ}, Monotone x → Monotone y → ∀ π : Equiv.Perm (Fin n),
      ∑ i, h (y i - x i) ≤ ∑ i, h (y (π i) - x i)
  | 0, _, _, _, _, _ => by simp
  | n + 1, x, y, hx, hy, π => by
    let k : Fin (n + 1) := π.symm 0
    let π' : Equiv.Perm (Fin (n + 1)) := π * Equiv.swap k 0
    have hπ'0 : π' 0 = 0 := by simp [π', k]
    have hstep : ∑ i, h (y (π' i) - x i) ≤ ∑ i, h (y (π i) - x i) := by
      rcases eq_or_ne k 0 with hk0 | hk0
      · have hπeq : π' = π := by ext i; simp [π', hk0]
        rw [hπeq]
      · let rest : Finset (Fin (n + 1)) := (Finset.univ.erase 0).erase k
        have hk_mem : k ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
          Finset.mem_erase.2 ⟨hk0, Finset.mem_univ k⟩
        have hdecomp : ∀ f : Fin (n + 1) → ℝ, ∑ i, f i = (∑ i ∈ rest, f i) + f k + f 0 := by
          intro f
          rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ 0),
            ← Finset.sum_erase_add (Finset.univ.erase 0) f hk_mem, add_assoc]
        have hrest : ∑ i ∈ rest, h (y (π' i) - x i) = ∑ i ∈ rest, h (y (π i) - x i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hik : i ≠ k := (Finset.mem_erase.1 hi).1
          have hi0 : i ≠ 0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
          simp [π', Equiv.swap_apply_of_ne_of_ne hik hi0]
        have hpair : h (y (π' k) - x k) + h (y (π' 0) - x 0) ≤
            h (y (π k) - x k) + h (y (π 0) - x 0) := by
          have hπk : π k = 0 := by simp [k]
          have hπ'k : π' k = π 0 := by simp [π']
          rw [hπ'k, hπ'0, hπk]
          have h2pt := convexOn_add_sub_le_add_sub_swap hh
            (hx (Fin.zero_le k)) (hy (Fin.zero_le (π 0)))
          linarith
        rw [hdecomp, hdecomp, add_assoc, add_assoc, hrest]
        exact add_le_add_right hpair _
    obtain ⟨⟨p, e⟩, hpe⟩ := Equiv.Perm.decomposeFin.symm.surjective π'
    have hp0 : p = 0 := by
      have h0 := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) ↦ σ 0) hpe
      simpa [hπ'0] using h0
    have hsucc : ∀ j : Fin n, π' j.succ = (e j).succ := fun j ↦ by
      rw [← hpe, hp0, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
    have hrec : ∑ i, h (y i - x i) ≤ ∑ i, h (y (π' i) - x i) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hπ'0]
      simp only [hsucc]
      exact add_le_add_right (sum_sub_le_sum_perm_of_monotone_of_convexOn hh
        (hx.comp Fin.strictMono_succ.monotone) (hy.comp Fin.strictMono_succ.monotone) e) _
    exact hrec.trans hstep

/-- Every comonotone set in `ℝ × ℝ` is `c`-cyclically monotone for any convex difference cost
`c(x, y) = h(y - x)`. -/
theorem IsComonotone.isCyclicallyMonotone_sub_of_convexOn {S : Set (ℝ × ℝ)}
    (hS : IsComonotone S) {h : ℝ → ℝ} (hh : ConvexOn ℝ Set.univ h) :
    TauCeti.IsCyclicallyMonotone (fun z : ℝ × ℝ ↦ h (z.2 - z.1)) S := by
  rw [TauCeti.isCyclicallyMonotone_iff]
  intro n x y hmem σ
  let f : Fin n → ℝ ×ₗ ℝ := fun i ↦ toLex (x i, y i)
  let τ : Equiv.Perm (Fin n) := Tuple.sort f
  have hlex : Monotone (f ∘ τ) := Tuple.monotone_sort f
  have hx_mono : Monotone (x ∘ τ) := by
    intro i j hij
    rcases Prod.Lex.toLex_le_toLex.1 (hlex hij) with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hy_mono : Monotone (y ∘ τ) := by
    intro i j hij
    rcases Prod.Lex.toLex_le_toLex.1 (hlex hij) with hlt | ⟨_, hyle⟩
    · exact hS _ (hmem (τ i)) _ (hmem (τ j)) hlt
    · exact hyle
  rw [← Equiv.sum_comp τ (fun i ↦ h (y i - x i)),
    ← Equiv.sum_comp τ (fun i ↦ h (y (σ i) - x i))]
  have hrw : (∑ i, h (y (σ (τ i)) - x (τ i))) =
      ∑ i, h ((y ∘ τ) ((τ.symm * σ * τ) i) - (x ∘ τ) i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Function.comp_apply, Equiv.Perm.mul_apply]
  rw [hrw]
  exact sum_sub_le_sum_perm_of_monotone_of_convexOn hh hx_mono hy_mono (τ.symm * σ * τ)

/-- For any convex nonnegative function `h : ℝ → ℝ`, the monotone quantile coupling is an optimal
transport plan between any two real probability laws for the cost `c(x, y) = h(y - x)`. -/
theorem isOptimalCoupling_quantileCoupling_of_convexOn (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {h : ℝ → ℝ}
    (hh : ConvexOn ℝ Set.univ h) (h0 : ∀ t, 0 ≤ h t) :
    TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.2 - z.1)))
      (μ.quantileCoupling ν) μ ν := by
  have hh_cont : Continuous h := hh.locallyLipschitz.continuous
  have hc_real_cont : Continuous (fun z : ℝ × ℝ ↦ h (z.2 - z.1)) :=
    hh_cont.comp (continuous_snd.sub continuous_fst)
  have hc_meas : Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.2 - z.1))) :=
    ENNReal.measurable_ofReal.comp hc_real_cont.measurable
  let S : Set (ℝ × ℝ) :=
    closure ((fun t ↦ (μ.quantile t, ν.quantile t)) '' Set.Ioo (0 : ℝ) 1)
  have hS_cm : TauCeti.IsCyclicallyMonotone
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.2 - z.1))) S := by
    rw [TauCeti.isCyclicallyMonotone_ofReal_iff (fun z ↦ h0 (z.2 - z.1))]
    exact ((isComonotone_image_quantile μ ν).isCyclicallyMonotone_sub_of_convexOn hh).closure
      hc_real_cont
  have hae : ∀ᵐ z ∂(μ.quantileCoupling ν), z ∈ S := by
    rw [Measure.quantileCoupling_def]
    refine (ae_map_iff (by fun_prop) isClosed_closure.measurableSet).2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact subset_closure ⟨t, ht, rfl⟩
  exact (μ.isCoupling_quantileCoupling ν).isOptimalCoupling_of_isCyclicallyMonotone hc_meas
    (fun _ ↦ ENNReal.ofReal_ne_top) hS_cm hae

/-- Finite-measure generalization of convex optimality: for any two finite real measures of equal
total mass and any convex nonnegative `h : ℝ → ℝ`, `finiteMonotoneCoupling μ ν` is an optimal
coupling for `c(x, y) = h(y - x)`. -/
theorem isOptimalCoupling_finiteMonotoneCoupling_of_convexOn (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ Set.univ = ν Set.univ) {h : ℝ → ℝ}
    (hh : ConvexOn ℝ Set.univ h) (h0 : ∀ t, 0 ≤ h t) :
    TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.2 - z.1)))
      (finiteMonotoneCoupling μ ν) μ ν := by
  rcases eq_or_ne (μ Set.univ) 0 with hμ0 | hμ0
  · rw [finiteMonotoneCoupling_of_measure_univ_eq_zero hμ0,
      Measure.measure_univ_eq_zero.mp hμ0,
      Measure.measure_univ_eq_zero.mp (hμν.symm.trans hμ0)]
    exact TauCeti.isOptimalCoupling_iff.2 ⟨TauCeti.isCoupling_zero, fun _ _ ↦ by simp⟩
  · have hμtop : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    have hνtop : ν Set.univ ≠ ⊤ := measure_ne_top ν Set.univ
    have hν0 : ν Set.univ ≠ 0 := hμν ▸ hμ0
    let μ₀ := (μ Set.univ)⁻¹ • μ
    let ν₀ := (ν Set.univ)⁻¹ • ν
    let _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_inv_smul hμ0
    let _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_inv_smul hν0
    rw [finiteMonotoneCoupling_eq_smul hμ0 hμtop]
    have hopt := (isOptimalCoupling_quantileCoupling_of_convexOn μ₀ ν₀ hh h0).smul
      (a := μ Set.univ) hμtop
    have hfst : (μ Set.univ) • μ₀ = μ := by
      dsimp [μ₀]
      rw [smul_smul, ENNReal.mul_inv_cancel hμ0 hμtop, one_smul]
    have hsnd : (μ Set.univ) • ν₀ = ν := by
      dsimp [ν₀]
      rw [hμν, smul_smul, ENNReal.mul_inv_cancel hν0 hνtop, one_smul]
    rwa [hfst, hsnd] at hopt

/-- Two finite Borel measures on `ℝ × ℝ` that assign the same mass to every cumulative rectangle
`Iic a ×ˢ Iic b` are equal. -/
private theorem ext_of_Iic_prod_Iic {π₁ π₂ : Measure (ℝ × ℝ)} [IsFiniteMeasure π₁]
    (h : ∀ a b : ℝ, π₁ (Set.Iic a ×ˢ Set.Iic b) = π₂ (Set.Iic a ×ˢ Set.Iic b)) :
    π₁ = π₂ := by
  have hfst_apply : ∀ (π : Measure (ℝ × ℝ)) (b : ℝ) {u : Set ℝ}, MeasurableSet u →
      (π.restrict (Set.univ ×ˢ Set.Iic b)).fst u = π (u ×ˢ Set.Iic b) := by
    intro π b u hu
    have hset : Prod.fst ⁻¹' u ∩ (Set.univ ×ˢ Set.Iic b) = u ×ˢ Set.Iic b := by
      ext ⟨x, y⟩
      simp
    rw [Measure.fst_apply hu, Measure.restrict_apply (measurable_fst hu), hset]
  have hfst : ∀ {s : Set ℝ}, MeasurableSet s → ∀ b : ℝ,
      π₁ (s ×ˢ Set.Iic b) = π₂ (s ×ˢ Set.Iic b) := by
    intro s hs b
    have heq : (π₁.restrict (Set.univ ×ˢ Set.Iic b)).fst =
        (π₂.restrict (Set.univ ×ˢ Set.Iic b)).fst := by
      refine Measure.ext_of_Iic _ _ fun a ↦ ?_
      rw [hfst_apply π₁ b measurableSet_Iic, hfst_apply π₂ b measurableSet_Iic, h a b]
    rw [← hfst_apply π₁ b hs, ← hfst_apply π₂ b hs, heq]
  have hsnd_apply : ∀ (π : Measure (ℝ × ℝ)) (s : Set ℝ) {v : Set ℝ}, MeasurableSet v →
      (π.restrict (s ×ˢ Set.univ)).snd v = π (s ×ˢ v) := by
    intro π s v hv
    have hset : Prod.snd ⁻¹' v ∩ (s ×ˢ Set.univ) = s ×ˢ v := by
      ext ⟨x, y⟩
      simp [and_comm]
    rw [Measure.snd_apply hv, Measure.restrict_apply (measurable_snd hv), hset]
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  have heq : (π₁.restrict (s ×ˢ Set.univ)).snd = (π₂.restrict (s ×ˢ Set.univ)).snd := by
    refine Measure.ext_of_Iic _ _ fun b ↦ ?_
    rw [hsnd_apply π₁ s measurableSet_Iic, hsnd_apply π₂ s measurableSet_Iic, hfst hs b]
  rw [← hsnd_apply π₁ s ht, ← hsnd_apply π₂ s ht, heq]

/-- Uniqueness of the optimal coupling for strictly convex difference costs on `ℝ`: if `h` is
strictly convex and nonnegative and the optimal transport cost between probability measures `μ`
and `ν` is finite, then every optimal coupling equals `μ.quantileCoupling ν`. -/
theorem eq_quantileCoupling_of_isOptimalCoupling_of_strictConvexOn (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {h : ℝ → ℝ}
    (hh : StrictConvexOn ℝ Set.univ h) (h0 : ∀ t, 0 ≤ h t)
    (hfin : TauCeti.transportCost
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.2 - z.1))) μ ν ≠ ⊤)
    {π : Measure (ℝ × ℝ)}
    (hπ : TauCeti.IsOptimalCoupling
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.2 - z.1))) π μ ν) :
    π = μ.quantileCoupling ν := by
  have _ : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
  have hc_cont : Continuous (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.2 - z.1))) :=
    ENNReal.continuous_ofReal.comp
      (hh.convexOn.locallyLipschitz.continuous.comp (continuous_snd.sub continuous_fst))
  have hsupp_cm : TauCeti.IsCyclicallyMonotone (fun z : ℝ × ℝ ↦ h (z.2 - z.1)) π.support :=
    (TauCeti.isCyclicallyMonotone_ofReal_iff (fun z ↦ h0 (z.2 - z.1))).1
      (hπ.isCyclicallyMonotone_support hc_cont hfin)
  have hsupp_comono : IsComonotone π.support := by
    rw [isComonotone_iff_not_lt_and_gt]
    rintro p hp q hq ⟨hpxq, hqyp⟩
    have hle := hsupp_cm.add_le_add_swap hp hq
    have hlt := strictConvexOn_add_sub_lt_add_sub_of_inversion hh hpxq hqyp
    linarith
  have hquad : ∀ a b : ℝ,
      π (Set.Iic a ×ˢ Set.Ioi b) =
        ENNReal.ofReal (ProbabilityTheory.cdf μ a - ProbabilityTheory.cdf ν b) := by
    intro a b
    refine le_antisymm ?_ (TauCeti.ofReal_cdf_sub_le_measure hπ.toIsCoupling a b)
    rcases eq_zero_or_pos (π (Set.Iic a ×ˢ Set.Ioi b)) with hz | hpos
    · rw [hz]
      exact zero_le
    · obtain ⟨p, ⟨hpa, hpb⟩, hp_supp⟩ := Measure.nonempty_inter_support_of_pos hpos
      have hoff : π (Set.Ioi a ×ˢ Set.Iic b) = 0 := by
        by_contra hne
        obtain ⟨q, ⟨hqa, hqb⟩, hq_supp⟩ :=
          Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.2 hne)
        exact not_lt_of_ge
          (hsupp_comono p hp_supp q hq_supp (lt_of_le_of_lt hpa hqa))
          (lt_of_le_of_lt hqb hpb)
      have hsplit_b : (Set.univ : Set ℝ) ×ˢ Set.Iic b =
          (Set.Iic a ×ˢ Set.Iic b) ∪ (Set.Ioi a ×ˢ Set.Iic b) := by
        rw [← Set.union_prod, Set.Iic_union_Ioi]
      have hdisj_b : Disjoint (Set.Iic a ×ˢ Set.Iic b) (Set.Ioi a ×ˢ Set.Iic b) :=
        Set.disjoint_iff.2 fun z ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ not_lt_of_ge h1 h2
      have hrect_b : π (Set.Iic a ×ˢ Set.Iic b) = ENNReal.ofReal (ProbabilityTheory.cdf ν b) := by
        have hv := hπ.toIsCoupling.measure_univ_prod (measurableSet_Iic (a := b))
        rw [hsplit_b, measure_union hdisj_b (measurableSet_Ioi.prod measurableSet_Iic),
          hoff, add_zero, ← ProbabilityTheory.ofReal_cdf ν b] at hv
        exact hv
      have hsplit_a : Set.Iic a ×ˢ (Set.univ : Set ℝ) =
          (Set.Iic a ×ˢ Set.Iic b) ∪ (Set.Iic a ×ˢ Set.Ioi b) := by
        rw [← Set.prod_union, Set.Iic_union_Ioi]
      have hdisj_a : Disjoint (Set.Iic a ×ˢ Set.Iic b) (Set.Iic a ×ˢ Set.Ioi b) :=
        Set.disjoint_iff.2 fun z ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ not_lt_of_ge h1 h2
      have hu := hπ.toIsCoupling.measure_prod_univ (measurableSet_Iic (a := a))
      rw [hsplit_a, measure_union hdisj_a (measurableSet_Iic.prod measurableSet_Ioi),
        hrect_b, ← ProbabilityTheory.ofReal_cdf μ a] at hu
      have heq : π (Set.Iic a ×ˢ Set.Ioi b) =
          ENNReal.ofReal (ProbabilityTheory.cdf μ a) -
            ENNReal.ofReal (ProbabilityTheory.cdf ν b) := by
        refine (ENNReal.sub_eq_of_eq_add ENNReal.ofReal_ne_top ?_).symm
        rw [add_comm]
        exact hu.symm
      rw [heq, ENNReal.ofReal_sub _ (ProbabilityTheory.cdf_nonneg ν b)]
  refine ext_of_Iic_prod_Iic fun a b ↦ ?_
  have hsplit : Set.Iic a ×ˢ (Set.univ : Set ℝ) =
      (Set.Iic a ×ˢ Set.Iic b) ∪ (Set.Iic a ×ˢ Set.Ioi b) := by
    rw [← Set.prod_union, Set.Iic_union_Ioi]
  have hdisj : Disjoint (Set.Iic a ×ˢ Set.Iic b) (Set.Iic a ×ˢ Set.Ioi b) :=
    Set.disjoint_iff.2 fun z ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ not_lt_of_ge h1 h2
  have h1 : π (Set.Iic a ×ˢ Set.Iic b) +
      ENNReal.ofReal (ProbabilityTheory.cdf μ a - ProbabilityTheory.cdf ν b) = μ (Set.Iic a) := by
    rw [← hquad a b, ← measure_union hdisj (measurableSet_Iic.prod measurableSet_Ioi),
      ← hsplit, hπ.toIsCoupling.measure_prod_univ measurableSet_Iic]
  have h2 : μ.quantileCoupling ν (Set.Iic a ×ˢ Set.Iic b) +
      ENNReal.ofReal (ProbabilityTheory.cdf μ a - ProbabilityTheory.cdf ν b) = μ (Set.Iic a) := by
    rw [← Measure.quantileCoupling_Iic_prod_Ioi μ ν a b,
      ← measure_union hdisj (measurableSet_Iic.prod measurableSet_Ioi),
      ← hsplit, (μ.isCoupling_quantileCoupling ν).measure_prod_univ measurableSet_Iic]
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (h1.trans h2.symm)

/-- Existence and uniqueness of the optimal transport plan on `ℝ` for a strictly convex
nonnegative difference cost `c(x, y) = h(y - x)` of finite optimal value, with unique solution
given by the monotone coupling `μ.quantileCoupling ν`. -/
theorem existsUnique_isOptimalCoupling_of_strictConvexOn (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {h : ℝ → ℝ}
    (hh : StrictConvexOn ℝ Set.univ h) (h0 : ∀ t, 0 ≤ h t)
    (hfin : TauCeti.transportCost
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.2 - z.1))) μ ν ≠ ⊤) :
    ∃! π : Measure (ℝ × ℝ),
      TauCeti.IsOptimalCoupling
        (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.2 - z.1))) π μ ν :=
  ⟨μ.quantileCoupling ν,
    isOptimalCoupling_quantileCoupling_of_convexOn μ ν hh.convexOn h0,
    fun _ hπ ↦ eq_quantileCoupling_of_isOptimalCoupling_of_strictConvexOn μ ν hh h0 hfin hπ⟩

/-- Finite-measure uniqueness of the optimal coupling for strictly convex nonnegative difference
costs: for equal-mass finite real measures of finite transport cost, every optimal coupling equals
`finiteMonotoneCoupling μ ν`. -/
theorem eq_finiteMonotoneCoupling_of_isOptimalCoupling_of_strictConvexOn (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ Set.univ = ν Set.univ) {h : ℝ → ℝ}
    (hh : StrictConvexOn ℝ Set.univ h) (h0 : ∀ t, 0 ≤ h t)
    (hfin : TauCeti.transportCost
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.2 - z.1))) μ ν ≠ ⊤)
    {π : Measure (ℝ × ℝ)}
    (hπ : TauCeti.IsOptimalCoupling
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.2 - z.1))) π μ ν) :
    π = finiteMonotoneCoupling μ ν := by
  rcases eq_or_ne (μ Set.univ) 0 with hμ0 | hμ0
  · rw [finiteMonotoneCoupling_of_measure_univ_eq_zero hμ0]
    exact Measure.measure_univ_eq_zero.mp (hπ.toIsCoupling.measure_univ_left.symm.trans hμ0)
  · have hμtop : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    have hνtop : ν Set.univ ≠ ⊤ := measure_ne_top ν Set.univ
    have hν0 : ν Set.univ ≠ 0 := hμν ▸ hμ0
    have hMinv_top : (μ Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hμ0
    let μ₀ := (μ Set.univ)⁻¹ • μ
    let ν₀ := (ν Set.univ)⁻¹ • ν
    let _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_inv_smul hμ0
    let _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_inv_smul hν0
    have hν₀_eq : (μ Set.univ)⁻¹ • ν = ν₀ := by simp [ν₀, hμν]
    have hπ₀ : TauCeti.IsOptimalCoupling
        (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.2 - z.1))) ((μ Set.univ)⁻¹ • π) μ₀ ν₀ := by
      simpa [μ₀, hν₀_eq] using hπ.smul hMinv_top
    have hfin₀ : TauCeti.transportCost
        (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.2 - z.1))) μ₀ ν₀ ≠ ⊤ := by
      rw [← hν₀_eq, TauCeti.transportCost_smul hMinv_top]
      exact ENNReal.mul_ne_top hMinv_top hfin
    have heq₀ : (μ Set.univ)⁻¹ • π = μ₀.quantileCoupling ν₀ :=
      eq_quantileCoupling_of_isOptimalCoupling_of_strictConvexOn μ₀ ν₀ hh h0 hfin₀ hπ₀
    rw [finiteMonotoneCoupling_eq_smul hμ0 hμtop, ← heq₀, smul_smul,
      ENNReal.mul_inv_cancel hμ0 hμtop, one_smul]

/-- Existence and uniqueness of the optimal coupling between equal-mass finite real measures for a
strictly convex nonnegative difference cost of finite optimal value. -/
theorem existsUnique_isOptimalCoupling_finite_of_strictConvexOn (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ Set.univ = ν Set.univ) {h : ℝ → ℝ}
    (hh : StrictConvexOn ℝ Set.univ h) (h0 : ∀ t, 0 ≤ h t)
    (hfin : TauCeti.transportCost
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.2 - z.1))) μ ν ≠ ⊤) :
    ∃! π : Measure (ℝ × ℝ),
      TauCeti.IsOptimalCoupling
        (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.2 - z.1))) π μ ν :=
  ⟨finiteMonotoneCoupling μ ν,
    isOptimalCoupling_finiteMonotoneCoupling_of_convexOn μ ν hμν hh.convexOn h0,
    fun _ hπ ↦
      eq_finiteMonotoneCoupling_of_isOptimalCoupling_of_strictConvexOn μ ν hμν hh h0 hfin hπ⟩

/-! ### Interval partitions and diagonal block unions for cut points -/

/-- The `i`-th half-open interval determined by `n` interior cut points `p : Fin n → ℝ`:
for `n = 0` it is `Set.univ`, while for `n > 0` it is `(-∞, p_0]` at `i = 0`, `(p_{i-1}, p_i]` for
`0 < i < n`, and `(p_{n-1}, ∞)` at `i = n`. -/
def halfOpenIntervalAt {n : ℕ} (p : Fin n → ℝ) (i : Fin (n + 1)) : Set ℝ :=
  if h0 : (i : ℕ) = 0 then
    if hn : 0 < n then Set.Iic (p ⟨0, hn⟩) else Set.univ
  else if hi : (i : ℕ) < n then
    Set.Ioc (p ⟨(i : ℕ) - 1, by omega⟩) (p ⟨(i : ℕ), hi⟩)
  else
    Set.Ioi (p ⟨n - 1, by have := i.isLt; omega⟩)

/-- Defining formula for `halfOpenIntervalAt`. -/
theorem halfOpenIntervalAt_def {n : ℕ} (p : Fin n → ℝ) (i : Fin (n + 1)) :
    halfOpenIntervalAt p i =
      if h0 : (i : ℕ) = 0 then
        if hn : 0 < n then Set.Iic (p ⟨0, hn⟩) else Set.univ
      else if hi : (i : ℕ) < n then
        Set.Ioc (p ⟨(i : ℕ) - 1, by omega⟩) (p ⟨(i : ℕ), hi⟩)
      else
        Set.Ioi (p ⟨n - 1, by have := i.isLt; omega⟩) := by
  rfl

/-- With zero interior cut points, the single interval is `Set.univ`. -/
@[simp, grind =]
theorem halfOpenIntervalAt_fin_zero (p : Fin 0 → ℝ) (i : Fin 1) :
    halfOpenIntervalAt p i = Set.univ := by
  simp [halfOpenIntervalAt_def]

/-- At `i = 0` with at least one cut point, `halfOpenIntervalAt p 0 = (-∞, p 0]`. -/
@[simp, grind =]
theorem halfOpenIntervalAt_zero {n : ℕ} (p : Fin (n + 1) → ℝ) :
    halfOpenIntervalAt p 0 = Set.Iic (p 0) := by
  simp [halfOpenIntervalAt_def]

/-- At the last index `Fin.last (n + 1)`, `halfOpenIntervalAt p` is `(p (Fin.last n), ∞)`. -/
@[simp, grind =]
theorem halfOpenIntervalAt_last {n : ℕ} (p : Fin (n + 1) → ℝ) :
    halfOpenIntervalAt p (Fin.last (n + 1)) = Set.Ioi (p (Fin.last n)) := by
  rw [halfOpenIntervalAt_def]
  split_ifs with h0 hn hi
  · simp [Fin.last] at h0
  · simp [Fin.last] at h0
  · simp [Fin.last] at hi
  · congr 2

/-- At an interior index `j.castSucc.succ`, `halfOpenIntervalAt p` is `(p j.castSucc, p j.succ]`. -/
@[simp, grind =]
theorem halfOpenIntervalAt_castSucc_succ {n : ℕ} (p : Fin (n + 1) → ℝ) (j : Fin n) :
    halfOpenIntervalAt p j.castSucc.succ = Set.Ioc (p j.castSucc) (p j.succ) := by
  have hi : (j.castSucc.succ : ℕ) < n + 1 := by
    rw [Fin.val_succ, Fin.val_castSucc]; exact Nat.succ_lt_succ j.isLt
  rw [halfOpenIntervalAt_def]
  split_ifs with h0
  · simp at h0
  · simp at h0
  · congr 2

/-- Explicit interior-index formula for `halfOpenIntervalAt` when `0 < i < n`. -/
theorem halfOpenIntervalAt_of_pos_of_lt {n : ℕ} (p : Fin n → ℝ) {i : Fin (n + 1)}
    (h0 : 0 < (i : ℕ)) (hi : (i : ℕ) < n) :
    halfOpenIntervalAt p i = Set.Ioc (p ⟨(i : ℕ) - 1, by omega⟩) (p ⟨(i : ℕ), hi⟩) := by
  rw [halfOpenIntervalAt_def]
  split_ifs with h0' <;> first | omega | rfl

/-- Uniform membership characterization of `halfOpenIntervalAt p i` across all indices. -/
theorem mem_halfOpenIntervalAt_iff {n : ℕ} (p : Fin n → ℝ) (i : Fin (n + 1)) (x : ℝ) :
    x ∈ halfOpenIntervalAt p i ↔
      (∀ h0 : 0 < (i : ℕ), p ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ < x) ∧
      (∀ hi : (i : ℕ) < n, x ≤ p ⟨(i : ℕ), hi⟩) := by
  rw [halfOpenIntervalAt_def]
  split_ifs with h0 hn hi
  · simp [h0, hn]
  · have hn0 : n = 0 := by omega
    subst hn0
    simp
  · have hpos : 0 < (i : ℕ) := by omega
    simp [hpos, hi]
  · have hpos : 0 < (i : ℕ) := by omega
    have hieq : (i : ℕ) = n := by have := i.isLt; omega
    simp [hieq] at hpos ⊢
    simp [hpos]

/-- Every `halfOpenIntervalAt p i` is a Borel measurable set. -/
theorem measurableSet_halfOpenIntervalAt {n : ℕ} (p : Fin n → ℝ) (i : Fin (n + 1)) :
    MeasurableSet (halfOpenIntervalAt p i) := by
  rw [halfOpenIntervalAt_def]
  split_ifs
  · exact measurableSet_Iic
  · exact MeasurableSet.univ
  · exact measurableSet_Ioc
  · exact measurableSet_Ioi

/-- When the interior cut points `p` are monotone, the intervals `halfOpenIntervalAt p i` are
pairwise disjoint. -/
theorem pairwise_disjoint_halfOpenIntervalAt {n : ℕ} {p : Fin n → ℝ} (hp : Monotone p) :
    Pairwise (Disjoint on halfOpenIntervalAt p) := by
  have hlt : ∀ {i j : Fin (n + 1)}, i < j →
      Disjoint (halfOpenIntervalAt p i) (halfOpenIntervalAt p j) := by
    intro i j hij
    refine Set.disjoint_left.2 fun x hxi hxj ↦ ?_
    rw [mem_halfOpenIntervalAt_iff] at hxi hxj
    have hi : (i : ℕ) < n := by have := j.isLt; omega
    have hj0 : 0 < (j : ℕ) := by omega
    have hij_le : (⟨(i : ℕ), hi⟩ : Fin n) ≤ ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ :=
      Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt hij)
    exact not_lt_of_ge ((hxi.2 hi).trans (hp hij_le)) (hxj.1 hj0)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- The half-open intervals `halfOpenIntervalAt p i` cover all of `ℝ`. -/
theorem iUnion_halfOpenIntervalAt {n : ℕ} (p : Fin n → ℝ) :
    (⋃ i : Fin (n + 1), halfOpenIntervalAt p i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  classical
  let A : Finset (Fin (n + 1)) := Finset.univ.filter fun i : Fin (n + 1) ↦
    ∀ h0 : 0 < (i : ℕ), p ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ < x
  have h0_mem : (0 : Fin (n + 1)) ∈ A := by simp [A]
  let i : Fin (n + 1) := A.max' ⟨0, h0_mem⟩
  refine ⟨i, (mem_halfOpenIntervalAt_iff p i x).2 ⟨(Finset.mem_filter.1 (A.max'_mem _)).2, ?_⟩⟩
  intro hi
  by_contra hgt
  have hpx : p ⟨(i : ℕ), hi⟩ < x := not_le.mp hgt
  let i' : Fin (n + 1) := ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩
  have hi'_mem : i' ∈ A := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ ↦ ?_⟩
    simpa [i'] using hpx
  exact Nat.not_succ_le_self (i : ℕ) (A.le_max' i' hi'_mem)

/-- For monotone cut points `p`, the union of `halfOpenIntervalAt p i` over `i ≤ k` is the closed
ray `(-∞, p k]`. -/
theorem biUnion_le_halfOpenIntervalAt_eq_Iic {n : ℕ} {p : Fin n → ℝ} (hp : Monotone p)
    (k : Fin n) :
    (⋃ (i : Fin (n + 1)) (_ : (i : ℕ) ≤ (k : ℕ)), halfOpenIntervalAt p i) = Set.Iic (p k) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Iic]
  constructor
  · rintro ⟨i, hik, hx⟩
    rw [mem_halfOpenIntervalAt_iff] at hx
    have hi : (i : ℕ) < n := lt_of_le_of_lt hik k.isLt
    exact (hx.2 hi).trans (hp (Fin.mk_le_mk.2 hik))
  · intro hxk
    have hx_univ : x ∈ ⋃ i : Fin (n + 1), halfOpenIntervalAt p i := by
      rw [iUnion_halfOpenIntervalAt]
      trivial
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.1 hx_univ
    refine ⟨i, ?_, hxi⟩
    by_contra hlt
    have hki : (k : ℕ) < (i : ℕ) := not_le.mp hlt
    have hi0 : 0 < (i : ℕ) := by omega
    rw [mem_halfOpenIntervalAt_iff] at hxi
    have hkle : k ≤ ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ :=
      Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt hki)
    exact not_lt_of_ge (hxk.trans (hp hkle)) (hxi.1 hi0)

/-- The `i`-th closed interval determined by `n` interior cut points `p : Fin n → ℝ`:
for `n = 0` it is `Set.univ`, while for `n > 0` it is `(-∞, p_0]` at `i = 0`, `[p_{i-1}, p_i]` for
`0 < i < n`, and `[p_{n-1}, ∞)` at `i = n`. -/
def closedIntervalAt {n : ℕ} (p : Fin n → ℝ) (i : Fin (n + 1)) : Set ℝ :=
  if h0 : (i : ℕ) = 0 then
    if hn : 0 < n then Set.Iic (p ⟨0, hn⟩) else Set.univ
  else if hi : (i : ℕ) < n then
    Set.Icc (p ⟨(i : ℕ) - 1, by omega⟩) (p ⟨(i : ℕ), hi⟩)
  else
    Set.Ici (p ⟨n - 1, by have := i.isLt; omega⟩)

/-- Defining formula for `closedIntervalAt`. -/
theorem closedIntervalAt_def {n : ℕ} (p : Fin n → ℝ) (i : Fin (n + 1)) :
    closedIntervalAt p i =
      if h0 : (i : ℕ) = 0 then
        if hn : 0 < n then Set.Iic (p ⟨0, hn⟩) else Set.univ
      else if hi : (i : ℕ) < n then
        Set.Icc (p ⟨(i : ℕ) - 1, by omega⟩) (p ⟨(i : ℕ), hi⟩)
      else
        Set.Ici (p ⟨n - 1, by have := i.isLt; omega⟩) := by
  rfl

/-- With zero interior cut points, `closedIntervalAt p i` is `Set.univ`. -/
@[simp, grind =]
theorem closedIntervalAt_fin_zero (p : Fin 0 → ℝ) (i : Fin 1) :
    closedIntervalAt p i = Set.univ := by
  simp [closedIntervalAt_def]

/-- At `i = 0` with at least one cut point, `closedIntervalAt p 0 = (-∞, p 0]`. -/
@[simp, grind =]
theorem closedIntervalAt_zero {n : ℕ} (p : Fin (n + 1) → ℝ) :
    closedIntervalAt p 0 = Set.Iic (p 0) := by
  simp [closedIntervalAt_def]

/-- At `Fin.last (n + 1)`, `closedIntervalAt p` is `[p (Fin.last n), ∞)`. -/
@[simp, grind =]
theorem closedIntervalAt_last {n : ℕ} (p : Fin (n + 1) → ℝ) :
    closedIntervalAt p (Fin.last (n + 1)) = Set.Ici (p (Fin.last n)) := by
  rw [closedIntervalAt_def]
  split_ifs with h0 hn hi
  · simp [Fin.last] at h0
  · simp [Fin.last] at h0
  · simp [Fin.last] at hi
  · congr 2

/-- At an interior index `j.castSucc.succ`, `closedIntervalAt p` is `[p j.castSucc, p j.succ]`. -/
@[simp, grind =]
theorem closedIntervalAt_castSucc_succ {n : ℕ} (p : Fin (n + 1) → ℝ) (j : Fin n) :
    closedIntervalAt p j.castSucc.succ = Set.Icc (p j.castSucc) (p j.succ) := by
  have hi : (j.castSucc.succ : ℕ) < n + 1 := by
    rw [Fin.val_succ, Fin.val_castSucc]; exact Nat.succ_lt_succ j.isLt
  rw [closedIntervalAt_def]
  split_ifs with h0
  · simp at h0
  · simp at h0
  · congr 2

/-- Explicit interior-index formula for `closedIntervalAt` when `0 < i < n`. -/
theorem closedIntervalAt_of_pos_of_lt {n : ℕ} (p : Fin n → ℝ) {i : Fin (n + 1)}
    (h0 : 0 < (i : ℕ)) (hi : (i : ℕ) < n) :
    closedIntervalAt p i = Set.Icc (p ⟨(i : ℕ) - 1, by omega⟩) (p ⟨(i : ℕ), hi⟩) := by
  rw [closedIntervalAt_def]
  split_ifs with h0' <;> first | omega | rfl

/-- Uniform membership characterization of `closedIntervalAt p i` across all indices. -/
theorem mem_closedIntervalAt_iff {n : ℕ} (p : Fin n → ℝ) (i : Fin (n + 1)) (x : ℝ) :
    x ∈ closedIntervalAt p i ↔
      (∀ h0 : 0 < (i : ℕ), p ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ ≤ x) ∧
      (∀ hi : (i : ℕ) < n, x ≤ p ⟨(i : ℕ), hi⟩) := by
  rw [closedIntervalAt_def]
  split_ifs with h0 hn hi
  · simp [h0, hn]
  · have hn0 : n = 0 := by omega
    subst hn0
    simp
  · have hpos : 0 < (i : ℕ) := by omega
    simp [hpos, hi]
  · have hpos : 0 < (i : ℕ) := by omega
    have hieq : (i : ℕ) = n := by have := i.isLt; omega
    simp [hieq] at hpos ⊢
    simp [hpos]

/-- Every `closedIntervalAt p i` is closed in `ℝ`. -/
theorem isClosed_closedIntervalAt {n : ℕ} (p : Fin n → ℝ) (i : Fin (n + 1)) :
    IsClosed (closedIntervalAt p i) := by
  rw [closedIntervalAt_def]
  split_ifs
  · exact isClosed_Iic
  · exact isClosed_univ
  · exact isClosed_Icc
  · exact isClosed_Ici

/-- Every `closedIntervalAt p i` is a Borel measurable set. -/
theorem measurableSet_closedIntervalAt {n : ℕ} (p : Fin n → ℝ) (i : Fin (n + 1)) :
    MeasurableSet (closedIntervalAt p i) :=
  (isClosed_closedIntervalAt p i).measurableSet

/-- Each half-open cut interval is contained in its closed counterpart. -/
theorem halfOpenIntervalAt_subset_closedIntervalAt {n : ℕ} (p : Fin n → ℝ) (i : Fin (n + 1)) :
    halfOpenIntervalAt p i ⊆ closedIntervalAt p i := by
  intro x hx
  rw [mem_halfOpenIntervalAt_iff] at hx
  rw [mem_closedIntervalAt_iff]
  exact ⟨fun h0 ↦ (hx.1 h0).le, hx.2⟩

/-- Union of the diagonal half-open rectangles `halfOpenIntervalAt c i ×ˢ halfOpenIntervalAt d i`
over all `n + 1` intervals. -/
def halfOpenBlockUnion {n : ℕ} (c d : Fin n → ℝ) : Set (ℝ × ℝ) :=
  ⋃ i : Fin (n + 1), halfOpenIntervalAt c i ×ˢ halfOpenIntervalAt d i

/-- Defining formula for `halfOpenBlockUnion`. -/
theorem halfOpenBlockUnion_def {n : ℕ} (c d : Fin n → ℝ) :
    halfOpenBlockUnion c d =
      ⋃ i : Fin (n + 1), halfOpenIntervalAt c i ×ˢ halfOpenIntervalAt d i := by
  rfl

/-- Membership in `halfOpenBlockUnion c d` means belonging to a common diagonal block. -/
@[simp, grind =]
theorem mem_halfOpenBlockUnion_iff {n : ℕ} (c d : Fin n → ℝ) (z : ℝ × ℝ) :
    z ∈ halfOpenBlockUnion c d ↔
      ∃ i : Fin (n + 1), z.1 ∈ halfOpenIntervalAt c i ∧ z.2 ∈ halfOpenIntervalAt d i := by
  simp [halfOpenBlockUnion_def]

/-- With zero interior cut points, `halfOpenBlockUnion c d` is `Set.univ`. -/
@[simp, grind =]
theorem halfOpenBlockUnion_fin_zero (c d : Fin 0 → ℝ) :
    halfOpenBlockUnion c d = Set.univ := by
  ext z
  simp

/-- `halfOpenBlockUnion c d` is Borel measurable. -/
theorem measurableSet_halfOpenBlockUnion {n : ℕ} (c d : Fin n → ℝ) :
    MeasurableSet (halfOpenBlockUnion c d) :=
  MeasurableSet.iUnion fun i ↦
    (measurableSet_halfOpenIntervalAt c i).prod (measurableSet_halfOpenIntervalAt d i)

/-- Union of the diagonal closed rectangles `closedIntervalAt c i ×ˢ closedIntervalAt d i` over
all `n + 1` intervals. -/
def closedBlockUnion {n : ℕ} (c d : Fin n → ℝ) : Set (ℝ × ℝ) :=
  ⋃ i : Fin (n + 1), closedIntervalAt c i ×ˢ closedIntervalAt d i

/-- Defining formula for `closedBlockUnion`. -/
theorem closedBlockUnion_def {n : ℕ} (c d : Fin n → ℝ) :
    closedBlockUnion c d =
      ⋃ i : Fin (n + 1), closedIntervalAt c i ×ˢ closedIntervalAt d i := by
  rfl

/-- Membership in `closedBlockUnion c d` means belonging to a common closed diagonal block. -/
@[simp, grind =]
theorem mem_closedBlockUnion_iff {n : ℕ} (c d : Fin n → ℝ) (z : ℝ × ℝ) :
    z ∈ closedBlockUnion c d ↔
      ∃ i : Fin (n + 1), z.1 ∈ closedIntervalAt c i ∧ z.2 ∈ closedIntervalAt d i := by
  simp [closedBlockUnion_def]

/-- With zero interior cut points, `closedBlockUnion c d` is `Set.univ`. -/
@[simp, grind =]
theorem closedBlockUnion_fin_zero (c d : Fin 0 → ℝ) :
    closedBlockUnion c d = Set.univ := by
  ext z
  simp

/-- `closedBlockUnion c d` is closed in `ℝ × ℝ`. -/
theorem isClosed_closedBlockUnion {n : ℕ} (c d : Fin n → ℝ) :
    IsClosed (closedBlockUnion c d) :=
  isClosed_iUnion_of_finite fun i ↦
    (isClosed_closedIntervalAt c i).prod (isClosed_closedIntervalAt d i)

/-- `closedBlockUnion c d` is Borel measurable. -/
theorem measurableSet_closedBlockUnion {n : ℕ} (c d : Fin n → ℝ) :
    MeasurableSet (closedBlockUnion c d) :=
  (isClosed_closedBlockUnion c d).measurableSet

/-- The half-open diagonal block union is contained in the closed diagonal block union. -/
theorem halfOpenBlockUnion_subset_closedBlockUnion {n : ℕ} (c d : Fin n → ℝ) :
    halfOpenBlockUnion c d ⊆ closedBlockUnion c d :=
  Set.iUnion_mono fun i ↦ Set.prod_mono
    (halfOpenIntervalAt_subset_closedIntervalAt c i)
    (halfOpenIntervalAt_subset_closedIntervalAt d i)

/-! ### Diagonal block concentration, closed-block support, and literal support counterexample -/

/-- For monotone interior cut points `c, d : Fin n → ℝ`, every point outside
`halfOpenBlockUnion c d` lies in one of the `2n` off-diagonal quadrants
`((-∞, c k] × (d k, ∞)) ∪ ((c k, ∞) × (-∞, d k])`. -/
theorem compl_halfOpenBlockUnion_subset_iUnion_quadrants {n : ℕ} {c d : Fin n → ℝ}
    (hc : Monotone c) (hd : Monotone d) :
    (halfOpenBlockUnion c d)ᶜ ⊆
      ⋃ k : Fin n, (Set.Iic (c k) ×ˢ Set.Ioi (d k)) ∪ (Set.Ioi (c k) ×ˢ Set.Iic (d k)) := by
  rintro ⟨x, y⟩ hnot
  have hx_univ : x ∈ ⋃ i : Fin (n + 1), halfOpenIntervalAt c i := by
    rw [iUnion_halfOpenIntervalAt]; trivial
  have hy_univ : y ∈ ⋃ j : Fin (n + 1), halfOpenIntervalAt d j := by
    rw [iUnion_halfOpenIntervalAt]; trivial
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.1 hx_univ
  obtain ⟨j, hyj⟩ := Set.mem_iUnion.1 hy_univ
  have hij : i ≠ j := fun heq ↦
    hnot ((mem_halfOpenBlockUnion_iff c d (x, y)).2 ⟨i, hxi, heq ▸ hyj⟩)
  rw [mem_halfOpenIntervalAt_iff] at hxi hyj
  rw [Set.mem_iUnion]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hi : (i : ℕ) < n := by have := j.isLt; omega
    have hj0 : 0 < (j : ℕ) := by omega
    let k : Fin n := ⟨(i : ℕ), hi⟩
    have hkj : k ≤ ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ :=
      Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt hlt)
    exact ⟨k, .inl ⟨hxi.2 hi, lt_of_le_of_lt (hd hkj) (hyj.1 hj0)⟩⟩
  · have hj : (j : ℕ) < n := by have := i.isLt; omega
    have hi0 : 0 < (i : ℕ) := by omega
    let k : Fin n := ⟨(j : ℕ), hj⟩
    have hki : k ≤ ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ :=
      Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt hgt)
    exact ⟨k, .inr ⟨lt_of_le_of_lt (hc hki) (hxi.1 hi0), hyj.2 hj⟩⟩

/-- Measure concentration for `finiteMonotoneCoupling`: when equal-mass finite real measures `μ`
and `ν` have matching cumulative masses `μ (-∞, c k] = ν (-∞, d k]` at monotone cut points, no
mass of `finiteMonotoneCoupling μ ν` lies outside `halfOpenBlockUnion c d`. -/
theorem finiteMonotoneCoupling_compl_halfOpenBlockUnion_eq_zero (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ Set.univ = ν Set.univ)
    {n : ℕ} {c d : Fin n → ℝ} (hc : Monotone c) (hd : Monotone d)
    (hcd : ∀ k : Fin n, μ (Set.Iic (c k)) = ν (Set.Iic (d k))) :
    finiteMonotoneCoupling μ ν (halfOpenBlockUnion c d)ᶜ = 0 := by
  refine measure_mono_null (compl_halfOpenBlockUnion_subset_iUnion_quadrants hc hd) ?_
  rw [measure_iUnion_null_iff]
  intro k
  exact measure_union_null
    (finiteMonotoneCoupling_Iic_prod_Ioi_eq_zero μ ν hμν (hcd k))
    (finiteMonotoneCoupling_Ioi_prod_Iic_eq_zero μ ν hμν (hcd k))

/-- Measure concentration for `Measure.quantileCoupling`: when real probability measures `μ` and
`ν` satisfy `cdf μ (c k) = cdf ν (d k)` at monotone cut points, no mass of `μ.quantileCoupling ν`
lies outside `halfOpenBlockUnion c d`. -/
theorem quantileCoupling_compl_halfOpenBlockUnion_eq_zero (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n : ℕ} {c d : Fin n → ℝ} (hc : Monotone c) (hd : Monotone d)
    (hcd : ∀ k : Fin n, ProbabilityTheory.cdf μ (c k) = ProbabilityTheory.cdf ν (d k)) :
    μ.quantileCoupling ν (halfOpenBlockUnion c d)ᶜ = 0 := by
  rw [← finiteMonotoneCoupling_eq_quantileCoupling μ ν]
  refine finiteMonotoneCoupling_compl_halfOpenBlockUnion_eq_zero μ ν (by simp) hc hd fun k ↦ ?_
  rw [← ProbabilityTheory.ofReal_cdf μ (c k), ← ProbabilityTheory.ofReal_cdf ν (d k), hcd k]

/-- Closed-rectangle topological support bound for `finiteMonotoneCoupling`: under matching
cumulative masses at monotone cut points, `(finiteMonotoneCoupling μ ν).support` is contained in
`closedBlockUnion c d`. -/
theorem support_finiteMonotoneCoupling_subset_closedBlockUnion (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ Set.univ = ν Set.univ)
    {n : ℕ} {c d : Fin n → ℝ} (hc : Monotone c) (hd : Monotone d)
    (hcd : ∀ k : Fin n, μ (Set.Iic (c k)) = ν (Set.Iic (d k))) :
    (finiteMonotoneCoupling μ ν).support ⊆ closedBlockUnion c d := by
  refine Measure.support_subset_of_isClosed (isClosed_closedBlockUnion c d) ?_
  rw [mem_ae_iff]
  exact measure_mono_null
    (Set.compl_subset_compl.2 (halfOpenBlockUnion_subset_closedBlockUnion c d))
    (finiteMonotoneCoupling_compl_halfOpenBlockUnion_eq_zero μ ν hμν hc hd hcd)

/-- Closed-rectangle topological support bound for `Measure.quantileCoupling`: under matching CDF
values at monotone cut points, `(μ.quantileCoupling ν).support` is contained in
`closedBlockUnion c d`. -/
theorem support_quantileCoupling_subset_closedBlockUnion (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n : ℕ} {c d : Fin n → ℝ} (hc : Monotone c) (hd : Monotone d)
    (hcd : ∀ k : Fin n, ProbabilityTheory.cdf μ (c k) = ProbabilityTheory.cdf ν (d k)) :
    (μ.quantileCoupling ν).support ⊆ closedBlockUnion c d := by
  rw [← finiteMonotoneCoupling_eq_quantileCoupling μ ν]
  refine support_finiteMonotoneCoupling_subset_closedBlockUnion μ ν (by simp) hc hd fun k ↦ ?_
  rw [← ProbabilityTheory.ofReal_cdf μ (c k), ← ProbabilityTheory.ofReal_cdf ν (d k), hcd k]

/-- Explicit counterexample showing that the topological support of `μ.quantileCoupling ν` need not
lie inside `halfOpenBlockUnion c d`: for `μ = 2⁻¹ • volume.restrict (0, 2)` and
`ν = 2⁻¹ • (volume.restrict (0, 1) + volume.restrict (2, 3))` with cut points `c = ![1]` and
`d = ![1]`, both `μ` and `ν` are compactly supported probability measures with finite quadratic
transport cost and `cdf μ (c 0) = cdf ν (d 0) = 1 / 2 ≠ 0`, yet `(1, 2)` lies in
`(μ.quantileCoupling ν).support` and outside `halfOpenBlockUnion c d`. -/
theorem monotonePlanStructure_support_counterexample :
    let c : Fin 1 → ℝ := ![1]
    let d : Fin 1 → ℝ := ![1]
    let μ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Ioo (0 : ℝ) 2)
    let ν : Measure ℝ :=
      (2 : ℝ≥0∞)⁻¹ • (volume.restrict (Set.Ioo (0 : ℝ) 1) + volume.restrict (Set.Ioo (2 : ℝ) 3))
    IsProbabilityMeasure μ ∧
      IsProbabilityMeasure ν ∧
      Monotone c ∧
      Monotone d ∧
      ProbabilityTheory.cdf μ (c 0) = 1 / 2 ∧
      ProbabilityTheory.cdf ν (d 0) = 1 / 2 ∧
      ProbabilityTheory.cdf μ (c 0) ≠ 0 ∧
      TauCeti.transportCost
        (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.2 - z.1) ^ 2)) μ ν ≠ ⊤ ∧
      ((1 : ℝ), (2 : ℝ)) ∈ (μ.quantileCoupling ν).support ∧
      ((1 : ℝ), (2 : ℝ)) ∉ halfOpenBlockUnion c d ∧
      ¬ (μ.quantileCoupling ν).support ⊆ halfOpenBlockUnion c d := by
  intro c d μ ν
  have hν_apply : ∀ s : Set ℝ, MeasurableSet s →
      ν s = (2 : ℝ≥0∞)⁻¹ * (volume (s ∩ Set.Ioo (0 : ℝ) 1) + volume (s ∩ Set.Ioo (2 : ℝ) 3)) := by
    intro s hs
    simp [ν, Measure.restrict_apply hs, mul_add]
  have hprob_μ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, Measure.restrict_apply_univ, smul_eq_mul, Real.volume_Ioo]
    norm_num
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hprob_ν : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [hν_apply Set.univ MeasurableSet.univ, Set.univ_inter, Set.univ_inter,
      Real.volume_Ioo, Real.volume_Ioo]
    norm_num
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hmono_c : Monotone c := Subsingleton.monotone c
  have hmono_d : Monotone d := Subsingleton.monotone d
  have hμ_cdf : ∀ {x : ℝ}, 0 ≤ x → x < 2 → ProbabilityTheory.cdf μ x = x / 2 := by
    intro x hx0 hx2
    have hset : Set.Iic x ∩ Set.Ioo (0 : ℝ) 2 = Set.Ioc 0 x := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
      exact ⟨fun ⟨hyx, hy0, _⟩ ↦ ⟨hy0, hyx⟩, fun ⟨hy0, hyx⟩ ↦ ⟨hyx, hy0, hyx.trans_lt hx2⟩⟩
    rw [ProbabilityTheory.cdf_eq_real, Measure.real,
      show μ (Set.Iic x) = (2 : ℝ≥0∞)⁻¹ * volume (Set.Iic x ∩ Set.Ioo (0 : ℝ) 2) by
        simp [μ, Measure.restrict_apply measurableSet_Iic],
      hset, Real.volume_Ioc, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx0]
    norm_num
    ring
  have hν_cdf_mid : ∀ {x : ℝ}, 1 ≤ x → x ≤ 2 → ProbabilityTheory.cdf ν x = 1 / 2 := by
    intro x hx1 hx2
    have hset1 : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 :=
      Set.inter_eq_right.2 fun y hy ↦ hy.2.le.trans hx1
    have hset2 : Set.Iic x ∩ Set.Ioo (2 : ℝ) 3 = ∅ :=
      Set.eq_empty_of_forall_notMem fun y ⟨hyx, hy2, _⟩ ↦ not_lt_of_ge (hyx.trans hx2) hy2
    rw [ProbabilityTheory.cdf_eq_real, Measure.real, hν_apply _ measurableSet_Iic,
      hset1, hset2, measure_empty, add_zero, Real.volume_Ioo]
    norm_num
  have hν_cdf_hi : ∀ {x : ℝ}, 2 ≤ x → x < 3 → ProbabilityTheory.cdf ν x = (x - 1) / 2 := by
    intro x hx2 hx3
    have hset1 : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 :=
      Set.inter_eq_right.2 fun y hy ↦ hy.2.le.trans (by linarith)
    have hset2 : Set.Iic x ∩ Set.Ioo (2 : ℝ) 3 = Set.Ioc 2 x := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
      exact ⟨fun ⟨hyx, hy2, _⟩ ↦ ⟨hy2, hyx⟩, fun ⟨hy2, hyx⟩ ↦ ⟨hyx, hy2, hyx.trans_lt hx3⟩⟩
    have hx1_nonneg : 0 ≤ x - 1 := by linarith
    have hx2_nonneg : 0 ≤ x - 2 := by linarith
    rw [ProbabilityTheory.cdf_eq_real, Measure.real, hν_apply _ measurableSet_Iic,
      hset1, hset2, Real.volume_Ioo, Real.volume_Ioc]
    norm_num
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hx2_nonneg,
      show (1 : ℝ) + (x - 2) = x - 1 by ring, ENNReal.toReal_ofReal hx1_nonneg]
    ring
  have hcdf_c0 : ProbabilityTheory.cdf μ (c 0) = 1 / 2 := by
    simpa [c] using hμ_cdf (x := 1) (by norm_num) (by norm_num)
  have hcdf_d0 : ProbabilityTheory.cdf ν (d 0) = 1 / 2 := by
    simpa [d] using hν_cdf_mid (x := 1) le_rfl (by norm_num)
  have hcdf_c0_ne : ProbabilityTheory.cdf μ (c 0) ≠ 0 := by rw [hcdf_c0]; norm_num
  have hfin : TauCeti.transportCost
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.2 - z.1) ^ 2)) μ ν ≠ ⊤ := by
    have hμ0 : ProbabilityTheory.cdf μ 0 = 0 := hμ_cdf le_rfl (by norm_num) |>.trans (by norm_num)
    have hμ2 : ProbabilityTheory.cdf μ 2 = 1 := by
      refine Measure.cdf_eq_one_of_ae_le μ ?_
      rw [ae_iff]
      simp only [μ, smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero,
        ENNReal.ofNat_ne_top, false_or, Measure.restrict_apply' measurableSet_Ioo]
      convert measure_empty (μ := (volume : Measure ℝ))
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo,
        Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hnot _ hy2 ↦ hnot hy2.le
    have hν0 : ProbabilityTheory.cdf ν 0 = 0 := by
      have hset1 : Set.Iic (0 : ℝ) ∩ Set.Ioo (0 : ℝ) 1 = ∅ :=
        Set.eq_empty_of_forall_notMem fun y ⟨hy0, hypos, _⟩ ↦ not_lt_of_ge hy0 hypos
      have hset2 : Set.Iic (0 : ℝ) ∩ Set.Ioo (2 : ℝ) 3 = ∅ :=
        Set.eq_empty_of_forall_notMem fun y ⟨hy0, hy2, _⟩ ↦
          not_lt_of_ge (hy0.trans (by norm_num)) hy2
      rw [ProbabilityTheory.cdf_eq_real, Measure.real, hν_apply _ measurableSet_Iic, hset1, hset2]
      simp
    have hν3 : ProbabilityTheory.cdf ν 3 = 1 := by
      have hset1 : Set.Iic (3 : ℝ) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 :=
        Set.inter_eq_right.2 fun y hy ↦ hy.2.le.trans (by norm_num)
      have hset2 : Set.Iic (3 : ℝ) ∩ Set.Ioo (2 : ℝ) 3 = Set.Ioo 2 3 :=
        Set.inter_eq_right.2 fun y hy ↦ hy.2.le
      rw [ProbabilityTheory.cdf_eq_real, Measure.real, hν_apply _ measurableSet_Iic,
        hset1, hset2, Real.volume_Ioo, Real.volume_Ioo]
      norm_num
    have hbound : ∫⁻ z, ENNReal.ofReal ((z.2 - z.1) ^ 2) ∂(μ.quantileCoupling ν) ≤
        ENNReal.ofReal 9 := by
      have hae : ∀ᵐ z ∂(μ.quantileCoupling ν),
          ENNReal.ofReal ((z.2 - z.1) ^ 2) ≤ ENNReal.ofReal 9 := by
        rw [Measure.quantileCoupling_def]
        refine (ae_map_iff (by fun_prop)
          (measurableSet_le (by fun_prop) measurable_const)).2 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ⟨ht0, ht1⟩
        have hqx0 : 0 < μ.quantile t := (μ.lt_quantile_iff ht0 ht1).2 (by rw [hμ0]; exact ht0)
        have hqx2 : μ.quantile t ≤ 2 := (μ.quantile_le_iff ht0 ht1).2 (by rw [hμ2]; exact ht1.le)
        have hqy0 : 0 < ν.quantile t := (ν.lt_quantile_iff ht0 ht1).2 (by rw [hν0]; exact ht0)
        have hqy3 : ν.quantile t ≤ 3 := (ν.quantile_le_iff ht0 ht1).2 (by rw [hν3]; exact ht1.le)
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
      calc ∫⁻ z, ENNReal.ofReal ((z.2 - z.1) ^ 2) ∂(μ.quantileCoupling ν)
          ≤ ∫⁻ _, ENNReal.ofReal 9 ∂(μ.quantileCoupling ν) := lintegral_mono_ae hae
        _ = ENNReal.ofReal 9 := by simp
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((TauCeti.transportCost_le_lintegral (μ.isCoupling_quantileCoupling ν) _).trans hbound)
  have hmem_supp : ((1 : ℝ), (2 : ℝ)) ∈ (μ.quantileCoupling ν).support := by
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨U₁, hU₁, U₂, hU₂, hUU⟩ := mem_nhds_prod_iff.1 hU
    obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.1 hU₁
    obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhds_iff.1 hU₂
    let δ : ℝ := min (min ε₁ ε₂) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min hε₁ hε₂) (by norm_num)
    have hδ_ε₁ : δ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_ε₂ : δ ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
    let B : Set (ℝ × ℝ) := Set.Ioo (1 - δ) (1 + δ) ×ˢ Set.Ioo (2 - δ) (2 + δ)
    have hB_meas : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
    have hBU : B ⊆ U := by
      rintro ⟨x, y⟩ ⟨hxB, hyB⟩
      refine hUU ⟨hball₁ ?_, hball₂ ?_⟩
      · rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hxB.1], by linarith [hxB.2]⟩
      · rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hyB.1], by linarith [hyB.2]⟩
    have hB_pre : Set.Ioo (1 / 2 : ℝ) (1 / 2 + δ / 4) ⊆
        (fun t ↦ (μ.quantile t, ν.quantile t)) ⁻¹' B ∩ Set.Ioo 0 1 := by
      intro t ⟨ht_lo, ht_hi⟩
      have ht0 : 0 < t := by linarith
      have ht1 : t < 1 := by linarith
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨ht0, ht1⟩⟩
      · rw [μ.lt_quantile_iff ht0 ht1]
        have hle := ProbabilityTheory.monotone_cdf μ (show 1 - δ ≤ 1 by linarith)
        have hc1 : ProbabilityTheory.cdf μ 1 = 1 / 2 := hμ_cdf (by norm_num) (by norm_num)
        linarith
      · have hle : μ.quantile t ≤ 1 + δ / 2 := by
          rw [μ.quantile_le_iff ht0 ht1, hμ_cdf (by linarith) (by linarith)]; linarith
        linarith
      · rw [ν.lt_quantile_iff ht0 ht1]
        have hle := ProbabilityTheory.monotone_cdf ν (show 2 - δ ≤ 2 by linarith)
        have hd2 : ProbabilityTheory.cdf ν 2 = 1 / 2 := hν_cdf_mid (by norm_num) le_rfl
        linarith
      · have hle : ν.quantile t ≤ 2 + δ / 2 := by
          rw [ν.quantile_le_iff ht0 ht1, hν_cdf_hi (by linarith) (by linarith)]; linarith
        linarith
    have hB_pos : 0 < (μ.quantileCoupling ν) B := by
      rw [Measure.quantileCoupling_def, Measure.map_apply (by fun_prop) hB_meas,
        Measure.restrict_apply (hB_meas.preimage (by fun_prop))]
      refine lt_of_lt_of_le ?_ (measure_mono hB_pre)
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]
      linarith
    exact hB_pos.trans_le (measure_mono hBU)
  have hnot_mem : ((1 : ℝ), (2 : ℝ)) ∉ halfOpenBlockUnion c d := by
    rw [mem_halfOpenBlockUnion_iff]
    rintro ⟨i, hi1, hi2⟩
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [halfOpenIntervalAt_zero] at hi2
      have hd0 : d 0 = 1 := rfl
      rw [hd0, Set.mem_Iic] at hi2
      linarith
    · change (1 : ℝ) ∈ halfOpenIntervalAt c (Fin.last 1) at hi1
      rw [halfOpenIntervalAt_last] at hi1
      have hc0 : c (Fin.last 0) = 1 := rfl
      rw [hc0, Set.mem_Ioi] at hi1
      linarith
  exact ⟨hprob_μ, hprob_ν, hmono_c, hmono_d, hcdf_c0, hcdf_d0, hcdf_c0_ne, hfin,
    hmem_supp, hnot_mem, fun hsub ↦ hnot_mem (hsub hmem_supp)⟩

end Papers.arxiv_2210_03776
