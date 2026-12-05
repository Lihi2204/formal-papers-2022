module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal and Constantin P. Niculescu,
   "Korovkin type theorems for weakly nonlinear and monotone operators", arXiv:2206.14102 (v1),
   https://arxiv.org/abs/2206.14102. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2206_14102.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Lebesgue Differentiation Theorem for Comparable Centered Boxes

Formalization of Section 5 (Theorem `\label{thmLebesgue}` and closing remark) of Sorin G. Gal and
Constantin P. Niculescu, *Korovkin type theorems for weakly nonlinear and monotone operators*
(`arXiv:2206.14102v1`).

## Main declarations

- **Centered closed boxes and Vitali enlargement geometry**:
  `CenteredClosedBox`, `CenteredClosedBox.toSet`, `CenteredClosedBox.dilate`,
  `CenteredClosedBox.translateSet`, `CenteredClosedBox.volume_toSet`,
  `CenteredClosedBox.volume_real_toSet`, `CenteredClosedBox.halfSide_le_two_mul_of_comparable`,
  `CenteredClosedBox.translateSet_subset_dilate_five`.
- **Lebesgue differentiation theorem (Section 5, Theorem `\label{thmLebesgue}`)**:
  `boxAverage`, `setIntegral_sub_eq_translateSet`, `tendsto_ae_boxAverage_of_comparable`,
  `tendsto_ae_boxAverage_open_of_comparable`.
- **1D test-function averages and positive-part truncated average remark (Section 5,
  lines 978–1004)**:
  `intervalIntegral_avg_one`, `intervalIntegral_avg_sub`, `intervalIntegral_avg_sub_sq`,
  `posTruncAvgOp`, `isSublinearOperator_posTruncAvgOp`, `monotone_posTruncAvgOp`,
  `not_isTranslatable_posTruncAvgOp`, `tendsto_posTruncAvgOp_nonneg_continuous`,
  `not_tendsto_posTruncAvgOp_neg_id`.

## Source correspondence

- `main.tex` (`arXiv:2206.14102v1`), Section 5 (lines 926–1004):
  Theorem `\label{thmLebesgue}`, 1D test-function averages (lines 978–990), and the closing remark
  on positive-part truncated averages (lines 992–1004).

## Formalization Notes

- In Section 5 (lines 960–973), the proof sketch passes from `L^1` approximation to full-sequence
  a.e. convergence using only `L^1` convergence; Theorem `\label{thmLebesgue}` itself holds and is
  proved here via the Vitali covering weak-`(1,1)` maximal inequality for comparable centered boxes.
- In the Section 5 remark (lines 992–1004), the positive-part truncated average operator on
  `L^1(0, 1)` fails the test-function hypothesis on `-pr_1` (`T_n(-x) = 0 ≠ -x` on `(0, 1)`), and
  whenever `μ({0}) = 0` variable-sign convergence holds automatically without translatability, while
  adding a positive-measure atom at `0` (`μ({0}) > 0`) yields valid counterexamples across all three
  modes; see `VariableSignWithoutTranslatability.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

open BanachLattice
open Filter MeasureTheory Set Topology Metric
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_14102

/-! ### 1. Centered Closed Boxes and Vitali Enlargement Geometry -/

section LebesgueDifferentiation

/-- A closed `N`-dimensional axis-aligned box `∏_{k=1}^N [-r_k, r_k]` in `EuclideanSpace ℝ (Fin N)`
centered at the origin with nonempty interior (`0 < r_k` for every `k`). -/
@[ext]
structure CenteredClosedBox (N : ℕ) where
  /-- Positive half-side lengths along each coordinate axis. -/
  halfSide : Fin N → ℝ
  /-- Strict positivity of every half-side length (nonempty interior). -/
  halfSide_pos : ∀ k : Fin N, 0 < halfSide k

namespace CenteredClosedBox

variable {N : ℕ}

/-- The closed set `{y : EuclideanSpace ℝ (Fin N) | ∀ k, |y_k| ≤ r_k}` determined by `R`. -/
def toSet (R : CenteredClosedBox N) : Set (EuclideanSpace ℝ (Fin N)) :=
  {y | ∀ k : Fin N, |y.ofLp k| ≤ R.halfSide k}

@[simp, grind =]
theorem mem_toSet_iff {R : CenteredClosedBox N} {y : EuclideanSpace ℝ (Fin N)} :
    y ∈ R.toSet ↔ ∀ k : Fin N, |y.ofLp k| ≤ R.halfSide k := Iff.rfl

/-- The dilated centered box `c • R` for `0 < c`. -/
def dilate (c : ℝ) (hc : 0 < c) (R : CenteredClosedBox N) : CenteredClosedBox N where
  halfSide := fun k ↦ c * R.halfSide k
  halfSide_pos := fun k ↦ mul_pos hc (R.halfSide_pos k)

@[simp, grind =]
theorem dilate_halfSide (c : ℝ) (hc : 0 < c) (R : CenteredClosedBox N) (k : Fin N) :
    (R.dilate c hc).halfSide k = c * R.halfSide k := rfl

/-- The translate `x + R.toSet = {z | ∀ k, |z_k - x_k| ≤ r_k}`. -/
def translateSet (x : EuclideanSpace ℝ (Fin N)) (R : CenteredClosedBox N) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {z | ∀ k : Fin N, |z.ofLp k - x.ofLp k| ≤ R.halfSide k}

@[simp, grind =]
theorem mem_translateSet_iff {x z : EuclideanSpace ℝ (Fin N)} {R : CenteredClosedBox N} :
    z ∈ R.translateSet x ↔ ∀ k : Fin N, |z.ofLp k - x.ofLp k| ≤ R.halfSide k := Iff.rfl

/-- `translateSet x R` is the preimage of `R.toSet` under `z ↦ x - z`. -/
theorem translateSet_eq_preimage_sub (x : EuclideanSpace ℝ (Fin N)) (R : CenteredClosedBox N) :
    R.translateSet x = (fun z ↦ x - z) ⁻¹' R.toSet := by
  ext z
  simp only [mem_translateSet_iff, mem_preimage, mem_toSet_iff, WithLp.ofLp_sub, Pi.sub_apply,
    abs_sub_comm]

/-- `R.toSet` is closed in `EuclideanSpace ℝ (Fin N)`. -/
theorem isClosed_toSet (R : CenteredClosedBox N) : IsClosed R.toSet := by
  have heq : R.toSet = ⋂ k : Fin N, {y : EuclideanSpace ℝ (Fin N) | |y.ofLp k| ≤ R.halfSide k} := by
    ext y; simp
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_le
    (((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).abs) continuous_const

/-- `R.translateSet x` is closed in `EuclideanSpace ℝ (Fin N)`. -/
theorem isClosed_translateSet (x : EuclideanSpace ℝ (Fin N)) (R : CenteredClosedBox N) :
    IsClosed (R.translateSet x) := by
  rw [translateSet_eq_preimage_sub]
  exact R.isClosed_toSet.preimage (continuous_const.sub continuous_id)

/-- `R.toSet` is compact in `EuclideanSpace ℝ (Fin N)`. -/
theorem isCompact_toSet (R : CenteredClosedBox N) : IsCompact R.toSet := by
  have hpi : R.toSet = (WithLp.toLp 2) '' Set.Icc (-R.halfSide) R.halfSide := by
    ext y; constructor
    · intro hy
      exact ⟨y.ofLp, ⟨fun k ↦ (abs_le.mp (hy k)).1, fun k ↦ (abs_le.mp (hy k)).2⟩, rfl⟩
    · rintro ⟨z, ⟨hlo, hhi⟩, rfl⟩ k; exact abs_le.mpr ⟨hlo k, hhi k⟩
  rw [hpi]; exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)

/-- `R.translateSet x` has nonempty interior (containing `x`). -/
theorem mem_interior_translateSet (x : EuclideanSpace ℝ (Fin N)) (R : CenteredClosedBox N) :
    x ∈ interior (R.translateSet x) := by
  let U : Set (EuclideanSpace ℝ (Fin N)) :=
    ⋂ k : Fin N, {z : EuclideanSpace ℝ (Fin N) | |z.ofLp k - x.ofLp k| < R.halfSide k}
  have hUopen : IsOpen U := isOpen_iInter_of_finite fun k ↦
    isOpen_lt ((((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).sub continuous_const).abs)
      continuous_const
  exact mem_interior.mpr ⟨U, fun z hz k ↦ (Set.mem_iInter.mp hz k).le, hUopen,
    Set.mem_iInter.mpr fun k ↦ by simpa using R.halfSide_pos k⟩

/-- Exact Lebesgue volume of `R.toSet`. -/
theorem volume_toSet (R : CenteredClosedBox N) :
    (volume : Measure (EuclideanSpace ℝ (Fin N))) R.toSet =
      ENNReal.ofReal (∏ k : Fin N, (2 * R.halfSide k)) := by
  have hpres := PiLp.volume_preserving_toLp (Fin N)
  have hpre : (WithLp.toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) ⁻¹' R.toSet =
      Set.Icc (-R.halfSide) R.halfSide := by
    ext z
    simp only [mem_preimage, mem_toSet_iff, Set.mem_Icc, Pi.le_def, Pi.neg_apply, abs_le]
    exact ⟨fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩, fun ⟨h1, h2⟩ k ↦ ⟨h1 k, h2 k⟩⟩
  rw [← hpres.measure_preimage R.isClosed_toSet.measurableSet.nullMeasurableSet, hpre,
    Real.volume_Icc_pi, ENNReal.ofReal_prod_of_nonneg fun k _ ↦ by linarith [R.halfSide_pos k]]
  refine Finset.prod_congr rfl fun k _ ↦ ?_; congr 1; simp; ring

/-- Exact real Lebesgue volume of `R.toSet`. -/
theorem volume_real_toSet (R : CenteredClosedBox N) :
    (volume : Measure (EuclideanSpace ℝ (Fin N))).real R.toSet =
      ∏ k : Fin N, (2 * R.halfSide k) := by
  rw [measureReal_def, volume_toSet,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun k _ ↦ by linarith [R.halfSide_pos k])]

/-- Strict positivity of `volume.real R.toSet`. -/
theorem volume_real_toSet_pos (R : CenteredClosedBox N) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin N))).real R.toSet := by
  rw [volume_real_toSet]
  exact Finset.prod_pos fun k _ ↦ by linarith [R.halfSide_pos k]

/-- Translation invariance of Lebesgue volume for `translateSet x R`. -/
theorem volume_translateSet (x : EuclideanSpace ℝ (Fin N)) (R : CenteredClosedBox N) :
    (volume : Measure (EuclideanSpace ℝ (Fin N))) (R.translateSet x) = volume R.toSet := by
  have hpre : R.translateSet x = (fun z ↦ -x + z) ⁻¹' R.toSet := by
    ext z
    simp only [mem_translateSet_iff, mem_preimage, mem_toSet_iff, neg_add_eq_sub,
      WithLp.ofLp_sub, Pi.sub_apply]
  rw [hpre]
  exact (MeasureTheory.measurePreserving_add_left volume (-x)).measure_preimage
    R.isClosed_toSet.measurableSet.nullMeasurableSet

/-- Scaling law for Lebesgue volume under dilation `c • R`. -/
theorem volume_dilate (c : ℝ) (hc : 0 < c) (R : CenteredClosedBox N) :
    (volume : Measure (EuclideanSpace ℝ (Fin N))) (R.dilate c hc).toSet =
      ENNReal.ofReal (c ^ N) * volume R.toSet := by
  rw [volume_toSet, volume_toSet, ← ENNReal.ofReal_mul (pow_nonneg hc.le N)]
  congr 1; simp only [dilate_halfSide]
  calc
    ∏ k : Fin N, (2 * (c * R.halfSide k))
      = ∏ k : Fin N, (c * (2 * R.halfSide k)) := Finset.prod_congr rfl fun _ _ ↦ by ring
    _ = (∏ _k : Fin N, c) * ∏ k : Fin N, (2 * R.halfSide k) := Finset.prod_mul_distrib
    _ = c ^ N * ∏ k : Fin N, (2 * R.halfSide k) := by simp

/-- Inclusion of centered closed boxes is equivalent to coordinatewise ordering of half-sides. -/
theorem toSet_subset_toSet_iff {R₁ R₂ : CenteredClosedBox N} :
    R₁.toSet ⊆ R₂.toSet ↔ ∀ k : Fin N, R₁.halfSide k ≤ R₂.halfSide k := by
  constructor
  · intro hsub k
    let e : EuclideanSpace ℝ (Fin N) :=
      WithLp.toLp 2 (fun j : Fin N ↦ if j = k then R₁.halfSide k else 0)
    have he : e ∈ R₁.toSet := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simp [e, abs_of_pos (R₁.halfSide_pos j)]
      · simp [e, hjk, (R₁.halfSide_pos j).le]
    simpa [e, abs_of_pos (R₁.halfSide_pos k)] using hsub he k
  · intro hle y hy k; exact (hy k).trans (hle k)

/-- Comparable boxes with `vol(R₁) ≤ 2 * vol(R₂)` satisfy `R₁ ⊆ 2 • R₂` coordinatewise. -/
theorem halfSide_le_two_mul_of_comparable {R₁ R₂ : CenteredClosedBox N}
    (hcomp : R₁.toSet ⊆ R₂.toSet ∨ R₂.toSet ⊆ R₁.toSet)
    (hvol : (volume : Measure (EuclideanSpace ℝ (Fin N))).real R₁.toSet ≤
      2 * (volume : Measure (EuclideanSpace ℝ (Fin N))).real R₂.toSet) :
    ∀ k : Fin N, R₁.halfSide k ≤ 2 * R₂.halfSide k := by
  rcases hcomp with h12 | h21
  · intro k; linarith [toSet_subset_toSet_iff.mp h12 k, R₂.halfSide_pos k]
  · intro k
    have hge := toSet_subset_toSet_iff.mp h21
    rw [volume_real_toSet, volume_real_toSet] at hvol
    have hdiv : ∏ j : Fin N, (R₁.halfSide j / R₂.halfSide j) ≤ 2 := by
      have hprod_pos : 0 < ∏ j : Fin N, (2 * R₂.halfSide j) :=
        Finset.prod_pos fun j _ ↦ by linarith [R₂.halfSide_pos j]
      have hratio : ∏ j : Fin N, (R₁.halfSide j / R₂.halfSide j) =
          (∏ j : Fin N, (2 * R₁.halfSide j)) / (∏ j : Fin N, (2 * R₂.halfSide j)) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj : R₂.halfSide j ≠ 0 := (R₂.halfSide_pos j).ne'
        field_simp [hj]
      rw [hratio, div_le_iff₀ hprod_pos]; linarith
    have hsingle : R₁.halfSide k / R₂.halfSide k ≤
        ∏ j : Fin N, (R₁.halfSide j / R₂.halfSide j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hprod_ge1 : (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase k, (R₁.halfSide j / R₂.halfSide j) := by
        simpa only [Finset.prod_const_one] using
          Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one)
            (fun j _ ↦ (one_le_div (R₂.halfSide_pos j)).mpr (hge j))
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod_ge1
        (div_nonneg (R₁.halfSide_pos k).le (R₂.halfSide_pos k).le)
    exact (div_le_iff₀ (R₂.halfSide_pos k)).mp (hsingle.trans hdiv)

/-- Geometric enlargement lemma: if `R₁` and `R₂` are comparable with `vol(R₁) ≤ 2 * vol(R₂)` and
`(x₁ + R₁) ∩ (x₂ + R₂)` is nonempty, then `x₁ + R₁ ⊆ x₂ + 5 • R₂`. -/
theorem translateSet_subset_dilate_five {x₁ x₂ : EuclideanSpace ℝ (Fin N)}
    {R₁ R₂ : CenteredClosedBox N}
    (hcomp : R₁.toSet ⊆ R₂.toSet ∨ R₂.toSet ⊆ R₁.toSet)
    (hvol : (volume : Measure (EuclideanSpace ℝ (Fin N))).real R₁.toSet ≤
      2 * (volume : Measure (EuclideanSpace ℝ (Fin N))).real R₂.toSet)
    (hinter : (R₁.translateSet x₁ ∩ R₂.translateSet x₂).Nonempty) :
    R₁.translateSet x₁ ⊆ (R₂.dilate 5 (by norm_num)).translateSet x₂ := by
  obtain ⟨w, hw1, hw2⟩ := hinter
  have hside := halfSide_le_two_mul_of_comparable hcomp hvol
  intro z hz k
  simp only [mem_translateSet_iff, dilate_halfSide] at hz hw1 hw2 ⊢
  have h1 : |z.ofLp k - w.ofLp k| ≤ 2 * R₁.halfSide k := by
    calc
      |z.ofLp k - w.ofLp k| = |(z.ofLp k - x₁.ofLp k) - (w.ofLp k - x₁.ofLp k)| := by ring_nf
      _ ≤ |z.ofLp k - x₁.ofLp k| + |w.ofLp k - x₁.ofLp k| := abs_sub _ _
      _ ≤ R₁.halfSide k + R₁.halfSide k := add_le_add (hz k) (hw1 k)
      _ = 2 * R₁.halfSide k := (two_mul _).symm
  calc
    |z.ofLp k - x₂.ofLp k| = |(z.ofLp k - w.ofLp k) + (w.ofLp k - x₂.ofLp k)| := by ring_nf
    _ ≤ |z.ofLp k - w.ofLp k| + |w.ofLp k - x₂.ofLp k| := abs_add_le _ _
    _ ≤ 2 * R₁.halfSide k + R₂.halfSide k := add_le_add h1 (hw2 k)
    _ ≤ 2 * (2 * R₂.halfSide k) + R₂.halfSide k := by linarith [hside k]
    _ = 5 * R₂.halfSide k := by ring

/-- Diameter bound: every `y ∈ R.toSet` has `‖y‖ ≤ diam R.toSet`. -/
theorem norm_le_diam_of_mem_toSet {R : CenteredClosedBox N} {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ R.toSet) : ‖y‖ ≤ Metric.diam R.toSet := by
  have h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ R.toSet := fun k ↦ by
    simp [(R.halfSide_pos k).le]
  simpa only [dist_zero_right] using Metric.dist_le_diam_of_mem R.isCompact_toSet.isBounded hy h0

end CenteredClosedBox

/-! ### 2. Section 5 — Lebesgue Differentiation Theorem (Theorem `\label{thmLebesgue}`) -/

/-- The box-averaging convolution operator
`boxAverage R f x = (vol R)⁻¹ * ∫ y in R.toSet, f (x - y)`. -/
noncomputable def boxAverage {N : ℕ} (R : CenteredClosedBox N)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ((volume : Measure (EuclideanSpace ℝ (Fin N))).real R.toSet)⁻¹ *
    ∫ y in R.toSet, f (x - y) ∂volume

/-- Definitional unfolding of `boxAverage`. -/
theorem boxAverage_def {N : ℕ} (R : CenteredClosedBox N)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    boxAverage R f x =
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).real R.toSet)⁻¹ *
        ∫ y in R.toSet, f (x - y) ∂volume := rfl

/-- Change of variables: `∫ y in R.toSet, f (x - y) = ∫ z in R.translateSet x, f z`. -/
theorem setIntegral_sub_eq_translateSet {N : ℕ} (R : CenteredClosedBox N)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    (∫ y in R.toSet, f (x - y) ∂volume) = ∫ z in R.translateSet x, f z ∂volume := by
  let e : EuclideanSpace ℝ (Fin N) ≃ᵐ EuclideanSpace ℝ (Fin N) :=
    (Homeomorph.subLeft x).toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.Measure.measurePreserving_sub_left volume x
  have hset : e ⁻¹' R.toSet = R.translateSet x := (R.translateSet_eq_preimage_sub x).symm
  have h1 := (hmp.setIntegral_preimage_emb e.measurableEmbedding (fun z ↦ f (x - z)) R.toSet).symm
  rw [hset] at h1
  have hinv : ∀ z : EuclideanSpace ℝ (Fin N), f (x - e z) = f z := fun z ↦ by
    change f (x - (x - z)) = f z; rw [sub_sub_cancel]
  simpa only [hinv] using h1

private lemma abs_boxAverage_sub_le {N : ℕ} (R : CenteredClosedBox N)
    {f g : EuclideanSpace ℝ (Fin N) → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (x : EuclideanSpace ℝ (Fin N)) :
    |boxAverage R f x - boxAverage R g x| ≤
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).real R.toSet)⁻¹ *
        ∫ z in R.translateSet x, |f z - g z| ∂volume := by
  rw [boxAverage_def, boxAverage_def, setIntegral_sub_eq_translateSet,
    setIntegral_sub_eq_translateSet, ← mul_sub, ← integral_sub hf.integrableOn hg.integrableOn,
    abs_mul, abs_of_pos (inv_pos.mpr R.volume_real_toSet_pos)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr R.volume_real_toSet_pos.le)
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_integral_norm (μ := volume.restrict (R.translateSet x)) (fun z ↦ f z - g z)

private lemma tendsto_boxAverage_of_continuous {N : ℕ}
    {R : ℕ → CenteredClosedBox N}
    (hdiam : Tendsto (fun n ↦ Metric.diam (R n).toSet) atTop (𝓝 0))
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g) (x : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun n ↦ boxAverage (R n) g x) atTop (𝓝 (g x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := x))
    (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hdiam (δ / 2) (half_pos hδpos)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hd_lt : Metric.diam (R n).toSet < δ / 2 := by
    have h := hN₀ n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at h
  have hvpos := (R n).volume_real_toSet_pos
  have hconst : g x = ((volume : Measure (EuclideanSpace ℝ (Fin N))).real (R n).toSet)⁻¹ *
      ∫ _y in (R n).toSet, g x ∂volume := by
    rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hvpos.ne', one_mul]
  have hint_g : IntegrableOn (fun y ↦ g (x - y)) (R n).toSet volume :=
    (hg.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      (R n).isCompact_toSet
  have hint_c : IntegrableOn (fun _ ↦ g x) (R n).toSet volume :=
    integrableOn_const (R n).isCompact_toSet.measure_lt_top.ne
  rw [Real.dist_eq, boxAverage_def]
  conv_lhs => rw [hconst]
  rw [← mul_sub, ← integral_sub hint_g hint_c, abs_mul, abs_of_pos (inv_pos.mpr hvpos)]
  have hnorm_le : ‖∫ y in (R n).toSet, (g (x - y) - g x) ∂volume‖ ≤
      (ε / 2) * (volume : Measure (EuclideanSpace ℝ (Fin N))).real (R n).toSet := by
    refine norm_setIntegral_le_of_norm_le_const (R n).isCompact_toSet.measure_lt_top fun y hy ↦ ?_
    have hny : dist (x - y) x < δ := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact ((R n).norm_le_diam_of_mem_toSet hy).trans_lt (by linarith)
    simpa only [Real.norm_eq_abs, Real.dist_eq] using (hδ hny).le
  calc
    ((volume : Measure (EuclideanSpace ℝ (Fin N))).real (R n).toSet)⁻¹ *
        |∫ y in (R n).toSet, (g (x - y) - g x) ∂volume|
      ≤ ((volume : Measure (EuclideanSpace ℝ (Fin N))).real (R n).toSet)⁻¹ *
          ((ε / 2) * (volume : Measure (EuclideanSpace ℝ (Fin N))).real (R n).toSet) :=
        mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hnorm_le)
          (inv_nonneg.mpr hvpos.le)
    _ = ε / 2 := by field_simp [hvpos.ne']
    _ < ε := half_lt_self hε

private lemma volume_maximal_gt_le {N : ℕ}
    {ℱ : Set (CenteredClosedBox N)}
    (hcomp : ∀ R₁ ∈ ℱ, ∀ R₂ ∈ ℱ, R₁.toSet ⊆ R₂.toSet ∨ R₂.toSet ⊆ R₁.toSet)
    {h : EuclideanSpace ℝ (Fin N) → ℝ} (hh : Integrable h volume)
    {lam M : ℝ} (hlam : 0 < lam) :
    (volume : Measure (EuclideanSpace ℝ (Fin N)))
      {x | ∃ R ∈ ℱ, (volume : Measure (EuclideanSpace ℝ (Fin N))).real R.toSet ≤ M ∧
        lam < ((volume : Measure (EuclideanSpace ℝ (Fin N))).real R.toSet)⁻¹ *
          ∫ z in R.translateSet x, |h z| ∂volume} ≤
      ENNReal.ofReal ((5 : ℝ) ^ N / lam * ∫ z, |h z| ∂volume) := by
  set E : Set (EuclideanSpace ℝ (Fin N)) :=
    {x | ∃ R ∈ ℱ, (volume : Measure (EuclideanSpace ℝ (Fin N))).real R.toSet ≤ M ∧
      lam < ((volume : Measure (EuclideanSpace ℝ (Fin N))).real R.toSet)⁻¹ *
        ∫ z in R.translateSet x, |h z| ∂volume}
  by_cases hE : E.Nonempty
  · choose R_of hR_mem hR_le hR_gt using fun x : E ↦ x.2
    let B : E → Set (EuclideanSpace ℝ (Fin N)) := fun x ↦ (R_of x).translateSet x.1
    let δ : E → ℝ := fun x ↦ (volume : Measure (EuclideanSpace ℝ (Fin N))).real (R_of x).toSet
    obtain ⟨u, _, hu_disj, hu_cov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
      B Set.univ δ 2 (by norm_num) (fun x _ ↦ (R_of x).volume_real_toSet_pos.le)
      M (fun x _ ↦ hR_le x) (fun x _ ↦ ⟨x.1, fun k ↦ by simp [(R_of x).halfSide_pos k |>.le]⟩)
    have hu_count : u.Countable := hu_disj.countable_of_nonempty_interior fun x _ ↦
      ⟨x.1, (R_of x).mem_interior_translateSet x.1⟩
    have hE_cov : E ⊆ ⋃ x ∈ u, ((R_of x).dilate 5 (by norm_num)).translateSet x.1 := by
      intro x hx
      obtain ⟨y, hyu, hinter, hδle⟩ := hu_cov ⟨x, hx⟩ (mem_univ _)
      have hsub := CenteredClosedBox.translateSet_subset_dilate_five
        (hcomp (R_of ⟨x, hx⟩) (hR_mem ⟨x, hx⟩) (R_of y) (hR_mem y)) hδle hinter
      exact Set.mem_biUnion hyu (hsub fun k ↦ by simp [(R_of ⟨x, hx⟩).halfSide_pos k |>.le])
    have h_meas_u : ∀ x : E,
        volume (B x) ≤ ENNReal.ofReal (lam⁻¹ * ∫ z in B x, |h z| ∂volume) := fun x ↦ by
      have hvpos := (R_of x).volume_real_toSet_pos
      have h1 : (volume : Measure (EuclideanSpace ℝ (Fin N))).real (R_of x).toSet * lam <
          ∫ z in B x, |h z| ∂volume := by linarith [(lt_inv_mul_iff₀ hvpos).mp (hR_gt x)]
      have h2 : (volume : Measure (EuclideanSpace ℝ (Fin N))).real (R_of x).toSet ≤
          lam⁻¹ * ∫ z in B x, |h z| ∂volume := by rw [le_inv_mul_iff₀ hlam]; linarith
      rw [CenteredClosedBox.volume_translateSet, ← ENNReal.ofReal_toReal
        (R_of x).isCompact_toSet.measure_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal h2
    have h_lint : ∀ x : E, ENNReal.ofReal (∫ z in B x, |h z| ∂volume) =
        ∫⁻ z in B x, ENNReal.ofReal |h z| ∂volume := fun x ↦
      ofReal_integral_eq_lintegral_ofReal hh.abs.integrableOn
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
    calc
      volume E
        ≤ volume (⋃ x ∈ u, ((R_of x).dilate 5 (by norm_num)).translateSet x.1) :=
          measure_mono hE_cov
      _ ≤ ∑' x : u, volume (((R_of x.1).dilate 5 (by norm_num)).translateSet x.1.1) :=
          measure_biUnion_le volume hu_count _
      _ = ∑' x : u, ENNReal.ofReal ((5 : ℝ) ^ N) * volume (B x.1) :=
          tsum_congr fun x ↦ by
            rw [CenteredClosedBox.volume_translateSet, CenteredClosedBox.volume_dilate,
              CenteredClosedBox.volume_translateSet]
      _ ≤ ∑' x : u, ENNReal.ofReal ((5 : ℝ) ^ N) *
            (ENNReal.ofReal lam⁻¹ * ∫⁻ z in B x.1, ENNReal.ofReal |h z| ∂volume) := by
          refine tsum_le_tsum fun x ↦ mul_le_mul_right ?_ _
          refine (h_meas_u x.1).trans ?_
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le), h_lint x.1]
      _ = ENNReal.ofReal ((5 : ℝ) ^ N / lam) *
            ∑' x : u, ∫⁻ z in B x.1, ENNReal.ofReal |h z| ∂volume := by
          simp_rw [← mul_assoc]
          rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
      _ = ENNReal.ofReal ((5 : ℝ) ^ N / lam) *
            ∫⁻ z in ⋃ x ∈ u, B x, ENNReal.ofReal |h z| ∂volume := by
          rw [lintegral_biUnion hu_count
            (fun x _ ↦ (R_of x).isClosed_translateSet x.1 |>.measurableSet) hu_disj]
      _ ≤ ENNReal.ofReal ((5 : ℝ) ^ N / lam) * ∫⁻ z, ENNReal.ofReal |h z| ∂volume :=
          mul_le_mul_right (setLIntegral_le_lintegral _ _) _
      _ = ENNReal.ofReal ((5 : ℝ) ^ N / lam * ∫ z, |h z| ∂volume) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hh.abs
            (Eventually.of_forall fun _ ↦ abs_nonneg _), ENNReal.ofReal_mul (by positivity)]
  · rw [Set.not_nonempty_iff_eq_empty.mp hE, measure_empty]; exact bot_le

/-- **Lebesgue differentiation theorem for comparable centered boxes** (on `ℝ^N`): if `f ∈ L^1(ℝ^N)`
and `ℱ` is a comparable collection of centered closed `N`-dimensional boxes, then for Lebesgue-a.e.
`x` and every sequence `(R_n)` in `ℱ` with `diam (R_n) → 0`,
`(vol R_n)⁻¹ ∫_{R_n} f(x - y) dy → f(x)`. -/
theorem tendsto_ae_boxAverage_of_comparable {N : ℕ}
    {ℱ : Set (CenteredClosedBox N)}
    (hcomp : ∀ R₁ ∈ ℱ, ∀ R₂ ∈ ℱ, R₁.toSet ⊆ R₂.toSet ∨ R₂.toSet ⊆ R₁.toSet)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : Integrable f volume) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      ∀ R : ℕ → CenteredClosedBox N, (∀ n, R n ∈ ℱ) →
        Tendsto (fun n ↦ Metric.diam (R n).toSet) atTop (𝓝 0) →
        Tendsto (fun n ↦ boxAverage (R n) f x) atTop (𝓝 (f x)) := by
  let Bad : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun m ↦
    {x | ∃ R : ℕ → CenteredClosedBox N, (∀ n, R n ∈ ℱ) ∧
      Tendsto (fun n ↦ Metric.diam (R n).toSet) atTop (𝓝 0) ∧
      ∀ N₀ : ℕ, ∃ n ≥ N₀, 1 / ((m : ℝ) + 1) ≤ |boxAverage (R n) f x - f x|}
  have hBad_null : ∀ m : ℕ, (volume : Measure (EuclideanSpace ℝ (Fin N))) (Bad m) = 0 := by
    intro m
    set ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    refine le_antisymm ?_ bot_le
    refine le_of_forall_pos_le_add fun c hc ↦ ?_
    rw [zero_add]
    by_cases hctop : c = ∞
    · simp [hctop]
    · have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hctop
      set δ : ℝ := (c.toReal / 2) * (ε / 3) / ((5 : ℝ) ^ N + 1)
      have hδpos : 0 < δ := by positivity
      obtain ⟨g, _, hfg_int, hg_cont, hg_int⟩ :=
        hf.exists_hasCompactSupport_integral_sub_le hδpos
      have hsub_bad : Bad m ⊆ {x | ε / 3 < |f x - g x|} ∪
          {x | ∃ R ∈ ℱ, (volume : Measure (EuclideanSpace ℝ (Fin N))).real R.toSet ≤ (2 : ℝ) ^ N ∧
            ε / 3 < ((volume : Measure (EuclideanSpace ℝ (Fin N))).real R.toSet)⁻¹ *
              ∫ z in R.translateSet x, |f z - g z| ∂volume} := by
        intro x ⟨R, hRmem, hRdiam, hosc⟩
        by_cases hx1 : ε / 3 < |f x - g x|
        · exact Or.inl hx1
        · right
          have hglim := tendsto_boxAverage_of_continuous hRdiam hg_cont x
          obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hglim (ε / 3) (by positivity)
          obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hRdiam 1 zero_lt_one
          obtain ⟨n, hn, hnge⟩ := hosc (max N₁ N₂)
          have hvol_le : (volume : Measure (EuclideanSpace ℝ (Fin N))).real (R n).toSet ≤
              (2 : ℝ) ^ N := by
            have hd1 : Metric.diam (R n).toSet < 1 := by
              have := hN₂ n ((le_max_right N₁ N₂).trans hn)
              rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at this
            rw [CenteredClosedBox.volume_real_toSet]
            calc
              ∏ k : Fin N, (2 * (R n).halfSide k) ≤ ∏ _k : Fin N, (2 : ℝ) :=
                Finset.prod_le_prod₀ (fun k _ ↦ by linarith [(R n).halfSide_pos k]) fun k _ ↦ by
                  have hside_le : (R n).halfSide k ≤ Metric.diam (R n).toSet := by
                    let e : EuclideanSpace ℝ (Fin N) :=
                      WithLp.toLp 2 (fun j : Fin N ↦ if j = k then (R n).halfSide k else 0)
                    have he : e ∈ (R n).toSet := fun j ↦ by
                      by_cases hjk : j = k
                      · subst hjk; simp [e, abs_of_pos ((R n).halfSide_pos j)]
                      · simp [e, hjk, ((R n).halfSide_pos j).le]
                    have hne := (R n).norm_le_diam_of_mem_toSet he
                    have hnorm_e : ‖e‖ = (R n).halfSide k := by
                      rw [EuclideanSpace.norm_eq]
                      have hsum : ∑ j : Fin N, ‖e.ofLp j‖ ^ 2 = ((R n).halfSide k) ^ 2 := by
                        rw [Finset.sum_eq_single k]
                        · simp [e, abs_of_pos ((R n).halfSide_pos k)]
                        · intro j _ hjk; simp [e, hjk]
                        · intro hk; exact (hk (Finset.mem_univ k)).elim
                      rw [hsum, Real.sqrt_sq ((R n).halfSide_pos k).le]
                    rwa [hnorm_e] at hne
                  linarith
              _ = (2 : ℝ) ^ N := by simp
          have hg_lt : |boxAverage (R n) g x - g x| < ε / 3 := by
            simpa only [Real.dist_eq] using hN₁ n ((le_max_left N₁ N₂).trans hn)
          have htri : |boxAverage (R n) f x - f x| ≤
              |boxAverage (R n) f x - boxAverage (R n) g x| +
              |boxAverage (R n) g x - g x| + |f x - g x| := by
            have h1' := abs_sub_le (boxAverage (R n) f x) (boxAverage (R n) g x) (f x)
            have h2' := abs_sub_le (boxAverage (R n) g x) (g x) (f x)
            rw [abs_sub_comm (g x) (f x)] at h2'; linarith
          have hdiff_gt : ε / 3 < |boxAverage (R n) f x - boxAverage (R n) g x| := by
            linarith [not_lt.mp hx1]
          exact ⟨R n, hRmem n, hvol_le, hdiff_gt.trans_le (abs_boxAverage_sub_le (R n) hf hg_int x)⟩
      have hmarkov : (volume : Measure (EuclideanSpace ℝ (Fin N))) {x | ε / 3 < |f x - g x|} ≤
          ENNReal.ofReal ((1 / (ε / 3)) * ∫ z, |f z - g z| ∂volume) := by
        have h1 : ENNReal.ofReal (ε / 3) *
            volume {x | ε / 3 < |f x - g x|} ≤ ∫⁻ z, ENNReal.ofReal |f z - g z| ∂volume := by
          calc
            ENNReal.ofReal (ε / 3) * volume {x | ε / 3 < |f x - g x|}
              ≤ ENNReal.ofReal (ε / 3) *
                  volume {x | ENNReal.ofReal (ε / 3) ≤ ENNReal.ofReal |f x - g x|} :=
                mul_le_mul_right
                  (measure_mono fun x hx ↦ ENNReal.ofReal_le_ofReal (le_of_lt hx)) _
            _ ≤ ∫⁻ z, ENNReal.ofReal |f z - g z| ∂volume :=
                mul_meas_ge_le_lintegral₀ (hf.sub hg_int).abs.aemeasurable.ennreal_ofReal _
        have hEqL : ENNReal.ofReal (∫ z, |f z - g z| ∂volume) =
            ∫⁻ z, ENNReal.ofReal |f z - g z| ∂volume :=
          ofReal_integral_eq_lintegral_ofReal (hf.sub hg_int).abs
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
        rw [← hEqL] at h1
        have hpos_e : ENNReal.ofReal (ε / 3) ≠ 0 := by simp [show 0 < ε / 3 by positivity]
        calc
          volume {x | ε / 3 < |f x - g x|}
            = (ENNReal.ofReal (ε / 3))⁻¹ *
                (ENNReal.ofReal (ε / 3) * volume {x | ε / 3 < |f x - g x|}) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hpos_e ENNReal.ofReal_ne_top, one_mul]
          _ ≤ (ENNReal.ofReal (ε / 3))⁻¹ * ENNReal.ofReal (∫ z, |f z - g z| ∂volume) :=
              mul_le_mul_right h1 _
          _ = ENNReal.ofReal ((1 / (ε / 3)) * ∫ z, |f z - g z| ∂volume) := by
              rw [one_div, ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)),
                ENNReal.ofReal_inv_of_pos (by positivity)]
      have hmax := volume_maximal_gt_le hcomp (hf.sub hg_int) (M := (2 : ℝ) ^ N)
        (show 0 < ε / 3 by positivity)
      have hint_abs : ∫ z, |f z - g z| ∂volume ≤ δ := by
        simpa only [Real.norm_eq_abs] using hfg_int
      have hsum_le : ((1 / (ε / 3)) * ∫ z, |f z - g z| ∂volume) +
          ((5 : ℝ) ^ N / (ε / 3) * ∫ z, |f z - g z| ∂volume) ≤ c.toReal := by
        have hfac : ((1 / (ε / 3)) * ∫ z, |f z - g z| ∂volume) +
            ((5 : ℝ) ^ N / (ε / 3) * ∫ z, |f z - g z| ∂volume) =
            ((5 : ℝ) ^ N + 1) / (ε / 3) * ∫ z, |f z - g z| ∂volume := by ring
        rw [hfac]
        calc
          ((5 : ℝ) ^ N + 1) / (ε / 3) * ∫ z, |f z - g z| ∂volume
            ≤ ((5 : ℝ) ^ N + 1) / (ε / 3) * δ :=
              mul_le_mul_of_nonneg_left hint_abs (by positivity)
          _ = c.toReal / 2 := by
              simp only [δ]
              have h5 : (5 : ℝ) ^ N + 1 ≠ 0 := by positivity
              have hε3 : ε / 3 ≠ 0 := by positivity
              field_simp [h5, hε3]
          _ ≤ c.toReal := by linarith
      calc
        volume (Bad m)
          ≤ volume ({x | ε / 3 < |f x - g x|} ∪
              {x | ∃ R ∈ ℱ,
                (volume : Measure (EuclideanSpace ℝ (Fin N))).real R.toSet ≤ (2 : ℝ) ^ N ∧
                ε / 3 < ((volume : Measure (EuclideanSpace ℝ (Fin N))).real R.toSet)⁻¹ *
                  ∫ z in R.translateSet x, |f z - g z| ∂volume}) := measure_mono hsub_bad
        _ ≤ volume {x | ε / 3 < |f x - g x|} +
              volume {x | ∃ R ∈ ℱ,
                (volume : Measure (EuclideanSpace ℝ (Fin N))).real R.toSet ≤ (2 : ℝ) ^ N ∧
                ε / 3 < ((volume : Measure (EuclideanSpace ℝ (Fin N))).real R.toSet)⁻¹ *
                  ∫ z in R.translateSet x, |f z - g z| ∂volume} := measure_union_le _ _
        _ ≤ ENNReal.ofReal ((1 / (ε / 3)) * ∫ z, |f z - g z| ∂volume) +
              ENNReal.ofReal ((5 : ℝ) ^ N / (ε / 3) * ∫ z, |f z - g z| ∂volume) :=
            add_le_add hmarkov hmax
        _ = ENNReal.ofReal (((1 / (ε / 3)) * ∫ z, |f z - g z| ∂volume) +
              ((5 : ℝ) ^ N / (ε / 3) * ∫ z, |f z - g z| ∂volume)) :=
            (ENNReal.ofReal_add (mul_nonneg (by positivity)
              (integral_nonneg fun _ ↦ abs_nonneg _))
              (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _))).symm
        _ ≤ ENNReal.ofReal c.toReal := ENNReal.ofReal_le_ofReal hsum_le
        _ = c := ENNReal.ofReal_toReal hctop
  have hunion_null : (volume : Measure (EuclideanSpace ℝ (Fin N))) (⋃ m : ℕ, Bad m) = 0 :=
    measure_iUnion_null hBad_null
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hunion_null
  push Not at hx
  obtain ⟨R, hRmem, hRdiam, hnotlim⟩ := hx
  rw [Metric.tendsto_atTop] at hnotlim
  push Not at hnotlim
  obtain ⟨ε, hε, hfreq⟩ := hnotlim
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine Set.mem_iUnion.mpr ⟨m, R, hRmem, hRdiam, fun N₀ ↦ ?_⟩
  obtain ⟨n, hn, hge⟩ := hfreq N₀
  exact ⟨n, hn, hm.le.trans (by simpa only [Real.dist_eq] using hge)⟩

/-- **Lebesgue differentiation theorem on an open set `Ω ⊆ ℝ^N`** for comparable centered boxes:
for `f ∈ L^1(Ω)`, for Lebesgue-a.e. `x ∈ Ω` and every contracting sequence `(R_n)` in a comparable
family `ℱ` of centered closed boxes, `(vol R_n)⁻¹ ∫_{R_n} f(x - y) dy → f(x)`. -/
theorem tendsto_ae_boxAverage_open_of_comparable {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {ℱ : Set (CenteredClosedBox N)}
    (hcomp : ∀ R₁ ∈ ℱ, ∀ R₂ ∈ ℱ, R₁.toSet ⊆ R₂.toSet ∨ R₂.toSet ⊆ R₁.toSet)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IntegrableOn f Ω volume) :
    ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict Ω),
      ∀ R : ℕ → CenteredClosedBox N, (∀ n, R n ∈ ℱ) →
        Tendsto (fun n ↦ Metric.diam (R n).toSet) atTop (𝓝 0) →
        Tendsto (fun n ↦ boxAverage (R n) f x) atTop (𝓝 (f x)) := by
  have hind : Integrable (Ω.indicator f) volume :=
    (integrable_indicator_iff hΩ.measurableSet).mpr hf
  have hae := tendsto_ae_boxAverage_of_comparable hcomp hind
  rw [ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [hae] with x hx hxΩ R hRmem hRdiam
  have hlim := hx R hRmem hRdiam
  rw [Set.indicator_of_mem hxΩ] at hlim
  obtain ⟨r, hrpos, hr⟩ := Metric.isOpen_iff.mp hΩ x hxΩ
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hRdiam (r / 2) (half_pos hrpos)
  refine hlim.congr' (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
  have hd_lt : Metric.diam (R n).toSet < r / 2 := by
    have := hN₀ n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at this
  dsimp only
  rw [boxAverage_def, boxAverage_def]
  congr 1
  refine setIntegral_congr_fun (R n).isClosed_toSet.measurableSet fun y hy ↦ ?_
  have hxy : x - y ∈ Ω := hr <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact ((R n).norm_le_diam_of_mem_toSet hy).trans_lt (by linarith)
  exact Set.indicator_of_mem hxy f

/-! ### 3. Section 5 — 1D Test-Function Integrals and Positive-Part Truncated Average Remark -/

/-- Exact 1D average of the constant `1` on `[r, R]` (`r < R`): `(R - r)⁻¹ ∫_r^R 1 dy = 1`. -/
theorem intervalIntegral_avg_one {r R : ℝ} (hrR : r < R) :
    (R - r)⁻¹ * (∫ _y in r..R, (1 : ℝ)) = 1 := by
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ (sub_pos.mpr hrR).ne']

/-- Exact 1D average of `y ↦ x - y` on `[r, R]` (`r < R`):
`(R - r)⁻¹ ∫_r^R (x - y) dy = x - (R + r) / 2`. -/
theorem intervalIntegral_avg_sub {r R : ℝ} (hrR : r < R) (x : ℝ) :
    (R - r)⁻¹ * (∫ y in r..R, (x - y)) = x - (R + r) / 2 := by
  have hint_id : IntervalIntegrable (fun y : ℝ ↦ y) volume r R :=
    continuous_id.intervalIntegrable r R
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_id,
    intervalIntegral.integral_const, smul_eq_mul, integral_id]
  have hne : R - r ≠ 0 := (sub_pos.mpr hrR).ne'
  field_simp [hne]; ring

/-- Exact 1D average of `y ↦ (x - y)^2` on `[r, R]` (`r < R`):
`(R - r)⁻¹ ∫_r^R (x - y)^2 dy = x^2 - x * (R + r) + (R^2 + R * r + r^2) / 3`. -/
theorem intervalIntegral_avg_sub_sq {r R : ℝ} (hrR : r < R) (x : ℝ) :
    (R - r)⁻¹ * (∫ y in r..R, (x - y) ^ 2) =
      x ^ 2 - x * (R + r) + (R ^ 2 + R * r + r ^ 2) / 3 := by
  have hexp : (fun y : ℝ ↦ (x - y) ^ 2) = fun y ↦ x ^ 2 - (2 * x) * y + y ^ 2 := by
    ext y; ring
  have hint1 : IntervalIntegrable (fun y : ℝ ↦ x ^ 2 - (2 * x) * y) volume r R :=
    (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable r R
  have hint2 : IntervalIntegrable (fun y : ℝ ↦ y ^ 2) volume r R :=
    (continuous_id.pow 2).intervalIntegrable r R
  have hint_lin : IntervalIntegrable (fun y : ℝ ↦ (2 * x) * y) volume r R :=
    (continuous_const.mul continuous_id).intervalIntegrable r R
  rw [hexp, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_sub intervalIntegrable_const hint_lin,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  have hne : R - r ≠ 0 := (sub_pos.mpr hrR).ne'
  norm_num; field_simp [hne]; ring

/-- The positive-part truncated averaging operator from the Section 5 remark:
`posTruncAvgOp r R f x = (R - r)⁻¹ * max (∫ y in r..R, f (x - y)) 0`. -/
noncomputable def posTruncAvgOp (r R : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (R - r)⁻¹ * max (∫ y in r..R, f (x - y)) 0

/-- Definitional unfolding of `posTruncAvgOp`. -/
theorem posTruncAvgOp_def (r R : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    posTruncAvgOp r R f x = (R - r)⁻¹ * max (∫ y in r..R, f (x - y)) 0 := rfl

/-- On any vector sublattice `E` of locally integrable functions on `ℝ`, `posTruncAvgOp r R` is
sublinear whenever `r < R`. -/
theorem isSublinearOperator_posTruncAvgOp {r R : ℝ} (hrR : r < R)
    {E : VectorSublattice (ℝ → ℝ)}
    (hint : ∀ f : E, ∀ x : ℝ, IntervalIntegrable (fun y ↦ f.1 (x - y)) volume r R) :
    IsSublinearOperator (fun f : E ↦ posTruncAvgOp r R f.1) := by
  have hinv : 0 ≤ (R - r)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hrR).le
  refine ⟨fun f g x ↦ ?_, fun α hα f ↦ funext fun x ↦ ?_⟩
  · change posTruncAvgOp r R (fun y ↦ f.1 y + g.1 y) x ≤
      posTruncAvgOp r R f.1 x + posTruncAvgOp r R g.1 x
    rw [posTruncAvgOp_def, posTruncAvgOp_def, posTruncAvgOp_def,
      intervalIntegral.integral_add (hint f x) (hint g x), ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_nonneg (le_max_right _ _) (le_max_right _ _))) hinv
  · change posTruncAvgOp r R (fun y ↦ α * f.1 y) x = α * posTruncAvgOp r R f.1 x
    rw [posTruncAvgOp_def, posTruncAvgOp_def, intervalIntegral.integral_const_mul]
    have hmax : max (α * ∫ y in r..R, f.1 (x - y)) 0 = α * max (∫ y in r..R, f.1 (x - y)) 0 := by
      rw [mul_max_of_nonneg _ _ hα, mul_zero]
    rw [hmax]; ring

/-- On any vector sublattice `E` of locally integrable functions on `ℝ`, `posTruncAvgOp r R` is
monotone whenever `r < R`. -/
theorem monotone_posTruncAvgOp {r R : ℝ} (hrR : r < R)
    {E : VectorSublattice (ℝ → ℝ)}
    (hint : ∀ f : E, ∀ x : ℝ, IntervalIntegrable (fun y ↦ f.1 (x - y)) volume r R) :
    Monotone (fun f : E ↦ posTruncAvgOp r R f.1) := by
  intro f g hfg x
  have hinv : 0 ≤ (R - r)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hrR).le
  simp only [posTruncAvgOp_def]
  refine mul_le_mul_of_nonneg_left (max_le_max_right 0 ?_) hinv
  exact intervalIntegral.integral_mono_on hrR.le (hint f x) (hint g x) fun y _ ↦ hfg (x - y)

/-- `posTruncAvgOp r R` is not translatable along `1` for any `r < R` (witnessed at `f = -1`,
`α = 1`). -/
theorem not_isTranslatable_posTruncAvgOp {r R : ℝ} (hrR : r < R) :
    ¬ IsTranslatable (1 : ℝ → ℝ) (posTruncAvgOp r R) := by
  intro htr
  have h0 := congr_fun (htr (-1 : ℝ → ℝ) 1 zero_le_one) 0
  simp only [posTruncAvgOp_def, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.one_apply,
    smul_eq_mul, one_mul, neg_add_cancel, intervalIntegral.integral_zero, max_self, mul_zero,
    intervalIntegral.integral_const, mul_neg, mul_one] at h0
  have hpos : 0 < R - r := sub_pos.mpr hrR
  have hneg : max (-(R - r)) 0 = 0 := max_eq_right (by linarith)
  have hpos' : max (R - r) 0 = R - r := max_eq_left hpos.le
  rw [hneg, hpos', mul_zero, zero_add, inv_mul_cancel₀ hpos.ne'] at h0
  norm_num at h0

/-- For every continuous nonnegative function `f : ℝ → ℝ`, `posTruncAvgOp (r n) (R n) f x → f x`
whenever `r n < R n` and both endpoints tend to `0`. -/
theorem tendsto_posTruncAvgOp_nonneg_continuous {r R : ℕ → ℝ}
    (hrR : ∀ n, r n < R n) (hr0 : Tendsto r atTop (𝓝 0)) (hR0 : Tendsto R atTop (𝓝 0))
    {f : ℝ → ℝ} (hf0 : ∀ y, 0 ≤ f y) (hcont : Continuous f) (x : ℝ) :
    Tendsto (fun n ↦ posTruncAvgOp (r n) (R n) f x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x))
    (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hr0 (δ / 2) (half_pos hδpos)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hR0 (δ / 2) (half_pos hδpos)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hr_abs : |r n| < δ / 2 := by
    simpa only [Real.dist_eq, sub_zero] using hN₁ n ((le_max_left N₁ N₂).trans hn)
  have hR_abs : |R n| < δ / 2 := by
    simpa only [Real.dist_eq, sub_zero] using hN₂ n ((le_max_right N₁ N₂).trans hn)
  have hpos : 0 < R n - r n := sub_pos.mpr (hrR n)
  have hint_f : IntervalIntegrable (fun y ↦ f (x - y)) volume (r n) (R n) :=
    (hcont.comp (continuous_const.sub continuous_id)).intervalIntegrable (r n) (R n)
  have hnonneg_int : 0 ≤ ∫ y in r n..R n, f (x - y) :=
    intervalIntegral.integral_nonneg (hrR n).le fun y _ ↦ hf0 (x - y)
  rw [Real.dist_eq, posTruncAvgOp_def, max_eq_left hnonneg_int]
  have hconst : f x = (R n - r n)⁻¹ * ∫ _y in r n..R n, f x := by
    rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne',
      one_mul]
  conv_lhs => rw [hconst]
  rw [← mul_sub, ← intervalIntegral.integral_sub hint_f intervalIntegrable_const, abs_mul,
    abs_of_pos (inv_pos.mpr hpos)]
  have hnorm_le : ‖∫ y in r n..R n, (f (x - y) - f x)‖ ≤ (ε / 2) * |R n - r n| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    rw [Set.uIoc_of_le (hrR n).le] at hy
    have hyabs : |y| < δ := by
      rw [abs_lt] at hr_abs hR_abs ⊢; constructor <;> linarith [hy.1, hy.2]
    have hny : dist (x - y) x < δ := by
      simpa only [Real.dist_eq, sub_sub_cancel_left, abs_neg] using hyabs
    simpa only [Real.norm_eq_abs, Real.dist_eq] using (hδ hny).le
  rw [abs_of_pos hpos, Real.norm_eq_abs] at hnorm_le
  calc
    (R n - r n)⁻¹ * |∫ y in r n..R n, (f (x - y) - f x)|
      ≤ (R n - r n)⁻¹ * ((ε / 2) * (R n - r n)) :=
        mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hpos.le)
    _ = ε / 2 := by field_simp [hpos.ne']
    _ < ε := half_lt_self hε

/-- On `(0, ∞)`, `posTruncAvgOp (r n) (R n) (-id) x = 0` for sufficiently large `n` whenever
`r n → 0` and `R n → 0` with `r n < R n`, so `posTruncAvgOp` fails the Korovkin test-function
hypothesis on `-pr_1` at every `x > 0`. -/
theorem not_tendsto_posTruncAvgOp_neg_id {r R : ℕ → ℝ}
    (hrR : ∀ n, r n < R n) (hr0 : Tendsto r atTop (𝓝 0)) (hR0 : Tendsto R atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    ¬ Tendsto (fun n ↦ posTruncAvgOp (r n) (R n) (fun t ↦ -t) x) atTop (𝓝 (-x)) := by
  intro hlim
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hr0 (x / 2) (half_pos hx)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hR0 (x / 2) (half_pos hx)
  have hev0 : ∀ᶠ n in atTop, posTruncAvgOp (r n) (R n) (fun t ↦ -t) x = 0 := by
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hR_abs : |R n| < x / 2 := by
      simpa only [Real.dist_eq, sub_zero] using hN₂ n ((le_max_right N₁ N₂).trans hn)
    rw [posTruncAvgOp_def]
    have hneg_int : ∫ y in r n..R n, -(x - y) ≤ 0 := by
      rw [intervalIntegral.integral_neg]
      have hpos_int : 0 ≤ ∫ y in r n..R n, (x - y) :=
        intervalIntegral.integral_nonneg (hrR n).le fun y hy ↦ by
          linarith [hy.2, (abs_lt.mp hR_abs).2]
      linarith
    rw [max_eq_right hneg_int, mul_zero]
  have hlim0 : Tendsto (fun n ↦ posTruncAvgOp (r n) (R n) (fun t ↦ -t) x) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hev0.mono fun _ hn ↦ hn.symm)
  linarith [tendsto_nhds_unique hlim hlim0]

end LebesgueDifferentiation

end arxiv_2206_14102

end Papers
