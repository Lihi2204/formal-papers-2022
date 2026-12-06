module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Computing the theta
   function", arXiv:2208.05405, https://arxiv.org/abs/2208.05405. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.QueryComplexity.DecisionTree
public import PaperLib.NumberTheory.GeometryOfNumbers.LatticeTheta
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2208_05405.Defs
public import Papers.arxiv_2208_05405.IntegralRepresentation
public import Papers.arxiv_2208_05405.MainAlgorithm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Discrete Gaussian Hyperplane Slices and Section 7.3 Erratum (Sections 7.1–7.3)

This module formalizes Section 2.4 and Section 7 of Alexander Barvinok,
*Computing the theta function* (`arXiv:2208.05405`):

1. **Section 7.1**: Real-valued PMF summability helpers (`summable_pmf_toReal`,
   `tsum_pmf_toReal`), total variation distance `pmfTVDist`, the discrete Gaussian probability mass
   function `latticeDiscreteGaussianPMF` (`(1.2.2)`, `(7.1.1)`), basis coordinate characterization
   `(7.1.2)`, and the Banaszczyk–Aharonov–Regev shifted theta inequality `(7.1.3)`.
2. **Lemma 7.2(1)–(4)** (`lemma_7_2_part1`, `lemma_7_2_part2`, `lemma_7_2_part3`,
   `lemma_7_2_part4`): affine hyperplane slices `H_α`, orthogonal projections `v_α`, marginal
   Gaussian slice identities, Gaussian tail bounds in coordinates, and preservation of spectral
   Gram bounds on leading sub-bases.
3. **Section 7.3 Input Erratum Counterexample** (`sec73_input_missing_square_counterexample`):
   in Section 7.3 Input (`main.tex:654`), the lower bound on `lamMin` prints `(1 - e^{-s})` instead
   of `(1 - e^{-s})^2` from `(2.1.3)`. Under standard Lean axioms alone, at `s = 1` the scalar
   matrix `B = lamMin I` at that literal threshold violates `(2.1.1)` after inversion and makes the
   Section 3.2 truncated integrand fail log-concavity at shift `y = (1/2, 0, ..., 0)` for all
   `K ≥ 1`.
All results in this module (including the Section 7.3 Input counterexample) are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.
-/

namespace Papers.arxiv_2208_05405

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Real InnerProductSpace Matrix.Norms.L2Operator Topology

public section

/-! ## Section 7.1: Total Variation Distance and Lattice Discrete Gaussian PMF -/

/-- Total variation distance `(1/2) ∑_a |(μ a).toReal - (ν a).toReal|` between two probability mass
functions (`main.tex:163, 659`). -/
@[nolint defsWithUnderscore]
noncomputable def pmfTVDist {α : Type*} (μ ν : PMF α) : ℝ :=
  (1 / 2 : ℝ) * ∑' a : α, |(μ a).toReal - (ν a).toReal|

theorem pmfTVDist_def {α : Type*} (μ ν : PMF α) :
    pmfTVDist μ ν = (1 / 2 : ℝ) * ∑' a : α, |(μ a).toReal - (ν a).toReal| := by
  rfl

theorem summable_pmf_toReal {α : Type*} (μ : PMF α) :
    Summable fun a : α ↦ (μ a).toReal :=
  ENNReal.summable_toReal μ.tsum_coe_ne_top

theorem tsum_pmf_toReal {α : Type*} (μ : PMF α) :
    (∑' a : α, (μ a).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq μ.apply_ne_top, μ.tsum_coe, ENNReal.toReal_one]

theorem summable_abs_sub_pmf_toReal {α : Type*} (μ ν : PMF α) :
    Summable fun a : α ↦ |(μ a).toReal - (ν a).toReal| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun a ↦ ?_)
    ((summable_pmf_toReal μ).add (summable_pmf_toReal ν))
  calc |(μ a).toReal - (ν a).toReal|
      ≤ |(μ a).toReal| + |(ν a).toReal| := abs_sub _ _
    _ = (μ a).toReal + (ν a).toReal := by
        rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]

theorem pmfTVDist_nonneg {α : Type*} (μ ν : PMF α) : 0 ≤ pmfTVDist μ ν := by
  rw [pmfTVDist_def]
  exact mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ abs_nonneg _)

@[simp]
theorem pmfTVDist_self {α : Type*} (μ : PMF α) : pmfTVDist μ μ = 0 := by
  simp [pmfTVDist_def]

theorem pmfTVDist_comm {α : Type*} (μ ν : PMF α) : pmfTVDist μ ν = pmfTVDist ν μ := by
  rw [pmfTVDist_def, pmfTVDist_def]
  congr 1
  exact tsum_congr fun a ↦ abs_sub_comm _ _

theorem pmfTVDist_le_one {α : Type*} (μ ν : PMF α) : pmfTVDist μ ν ≤ 1 := by
  rw [pmfTVDist_def]
  have hle : (∑' a : α, |(μ a).toReal - (ν a).toReal|) ≤
      ∑' a : α, ((μ a).toReal + (ν a).toReal) := by
    refine (summable_abs_sub_pmf_toReal μ ν).tsum_le_tsum (fun a ↦ ?_)
      ((summable_pmf_toReal μ).add (summable_pmf_toReal ν))
    calc |(μ a).toReal - (ν a).toReal|
        ≤ |(μ a).toReal| + |(ν a).toReal| := abs_sub _ _
      _ = (μ a).toReal + (ν a).toReal := by
          rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
  rw [(summable_pmf_toReal μ).tsum_add (summable_pmf_toReal ν),
    tsum_pmf_toReal μ, tsum_pmf_toReal ν] at hle
  linarith

theorem pmfTVDist_triangle {α : Type*} (μ ν ρ : PMF α) :
    pmfTVDist μ ρ ≤ pmfTVDist μ ν + pmfTVDist ν ρ := by
  rw [pmfTVDist_def, pmfTVDist_def, pmfTVDist_def, ← mul_add,
    ← (summable_abs_sub_pmf_toReal μ ν).tsum_add (summable_abs_sub_pmf_toReal ν ρ)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (summable_abs_sub_pmf_toReal μ ρ).tsum_le_tsum (fun a ↦ ?_)
    ((summable_abs_sub_pmf_toReal μ ν).add (summable_abs_sub_pmf_toReal ν ρ))
  simpa using abs_add_le ((μ a).toReal - (ν a).toReal) ((ν a).toReal - (ρ a).toReal)

theorem pmfTVDist_map_equiv {α β : Type*} (e : α ≃ β) (μ ν : PMF α) :
    pmfTVDist (μ.map e) (ν.map e) = pmfTVDist μ ν := by
  classical
  have hmap_apply : ∀ (p : PMF α) (a : α), p.map e (e a) = p a := fun p a ↦ by
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro a' ha'
      simp [e.injective.eq_iff, ha'.symm]
  rw [pmfTVDist_def, ← e.tsum_eq, pmfTVDist_def]
  congr 1
  refine tsum_congr fun a ↦ ?_
  rw [hmap_apply μ a, hmap_apply ν a]

lemma toReal_bind_apply {α β : Type*} (p : PMF α) (f : α → PMF β) (b : β) :
    (p.bind f b).toReal = ∑' a : α, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, ENNReal.tsum_toReal_eq]
  · exact tsum_congr fun a ↦ ENNReal.toReal_mul
  · intro a
    exact ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top b)

/-- Chain rule for total variation distance under `PMF.bind`:
`TV(p >>= f, q >>= g) ≤ TV(p, q) + ∑_a q(a) TV(f a, g a)`. -/
theorem pmfTVDist_bind_le {α β : Type*} (p q : PMF α) (f g : α → PMF β) :
    pmfTVDist (p.bind f) (q.bind g) ≤
      pmfTVDist p q + ∑' a : α, (q a).toReal * pmfTVDist (f a) (g a) := by
  have h1 : pmfTVDist (p.bind f) (q.bind f) ≤ pmfTVDist p q := by
    have hpt : ∀ b : β,
        ENNReal.ofReal |(p.bind f b).toReal - (q.bind f b).toReal| ≤
          ∑' a : α, ENNReal.ofReal |(p a).toReal - (q a).toReal| * f a b := fun b ↦ by
      have hpf : Summable fun a : α ↦ (p a).toReal * (f a b).toReal :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (fun a ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
            (ENNReal.toReal_mono ENNReal.one_ne_top ((f a).coe_le_one b)))
          (summable_pmf_toReal p)
      have hqf : Summable fun a : α ↦ (q a).toReal * (f a b).toReal :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (fun a ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
            (ENNReal.toReal_mono ENNReal.one_ne_top ((f a).coe_le_one b)))
          (summable_pmf_toReal q)
      have hdom : Summable fun a : α ↦ |(p a).toReal - (q a).toReal| * (f a b).toReal :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (fun a ↦ mul_le_of_le_one_right (abs_nonneg _)
            (ENNReal.toReal_mono ENNReal.one_ne_top ((f a).coe_le_one b)))
          (summable_abs_sub_pmf_toReal p q)
      have habs : |(∑' a : α, (p a).toReal * (f a b).toReal) -
            ∑' a : α, (q a).toReal * (f a b).toReal| ≤
          ∑' a : α, |(p a).toReal - (q a).toReal| * (f a b).toReal := by
        rw [← hpf.tsum_sub hqf]
        calc |∑' a : α, ((p a).toReal * (f a b).toReal - (q a).toReal * (f a b).toReal)|
            ≤ ∑' a : α, ‖(p a).toReal * (f a b).toReal - (q a).toReal * (f a b).toReal‖ := by
              rw [← Real.norm_eq_abs]
              exact norm_tsum_le_tsum_norm (hdom.congr fun a ↦ by
                rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
          _ = ∑' a : α, |(p a).toReal - (q a).toReal| * (f a b).toReal := by
              refine tsum_congr fun a ↦ ?_
              rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      calc ENNReal.ofReal |(p.bind f b).toReal - (q.bind f b).toReal|
          = ENNReal.ofReal |(∑' a : α, (p a).toReal * (f a b).toReal) -
              ∑' a : α, (q a).toReal * (f a b).toReal| := by
              rw [toReal_bind_apply, toReal_bind_apply]
        _ ≤ ENNReal.ofReal (∑' a : α, |(p a).toReal - (q a).toReal| * (f a b).toReal) :=
            ENNReal.ofReal_le_ofReal habs
        _ = ∑' a : α, ENNReal.ofReal (|(p a).toReal - (q a).toReal| * (f a b).toReal) :=
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hdom
        _ = ∑' a : α, ENNReal.ofReal |(p a).toReal - (q a).toReal| * f a b := by
            refine tsum_congr fun a ↦ ?_
            rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_toReal ((f a).apply_ne_top b)]
    have hsum_enn :
        (∑' b : β, ENNReal.ofReal |(p.bind f b).toReal - (q.bind f b).toReal|) ≤
          ∑' a : α, ENNReal.ofReal |(p a).toReal - (q a).toReal| := by
      calc (∑' b : β, ENNReal.ofReal |(p.bind f b).toReal - (q.bind f b).toReal|)
          ≤ ∑' b : β, ∑' a : α, ENNReal.ofReal |(p a).toReal - (q a).toReal| * f a b :=
            tsum_le_tsum hpt
        _ = ∑' a : α, ∑' b : β, ENNReal.ofReal |(p a).toReal - (q a).toReal| * f a b :=
            tsum_comm
        _ = ∑' a : α, ENNReal.ofReal |(p a).toReal - (q a).toReal| := by
            refine tsum_congr fun a ↦ ?_
            rw [ENNReal.tsum_mul_left, (f a).tsum_coe, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _)
          (summable_abs_sub_pmf_toReal (p.bind f) (q.bind f)),
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _)
          (summable_abs_sub_pmf_toReal p q)] at hsum_enn
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_enn
    rw [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ abs_nonneg _)] at hreal
    rw [pmfTVDist_def, pmfTVDist_def]
    exact mul_le_mul_of_nonneg_left hreal (by norm_num)
  have h2 : pmfTVDist (q.bind f) (q.bind g) ≤
      ∑' a : α, (q a).toReal * pmfTVDist (f a) (g a) := by
    have hpt : ∀ b : β,
        ENNReal.ofReal |(q.bind f b).toReal - (q.bind g b).toReal| ≤
          ∑' a : α, q a * ENNReal.ofReal |(f a b).toReal - (g a b).toReal| := fun b ↦ by
      have hqf : Summable fun a : α ↦ (q a).toReal * (f a b).toReal :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (fun a ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
            (ENNReal.toReal_mono ENNReal.one_ne_top ((f a).coe_le_one b)))
          (summable_pmf_toReal q)
      have hqg : Summable fun a : α ↦ (q a).toReal * (g a b).toReal :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (fun a ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
            (ENNReal.toReal_mono ENNReal.one_ne_top ((g a).coe_le_one b)))
          (summable_pmf_toReal q)
      have hdom : Summable fun a : α ↦ (q a).toReal * |(f a b).toReal - (g a b).toReal| :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (fun a ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
            (by
              have hfb : (f a b).toReal ≤ 1 :=
                ENNReal.toReal_mono ENNReal.one_ne_top ((f a).coe_le_one b)
              have hgb : (g a b).toReal ≤ 1 :=
                ENNReal.toReal_mono ENNReal.one_ne_top ((g a).coe_le_one b)
              exact abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := f a b)],
                by linarith [ENNReal.toReal_nonneg (a := g a b)]⟩))
          (summable_pmf_toReal q)
      have habs : |(∑' a : α, (q a).toReal * (f a b).toReal) -
            ∑' a : α, (q a).toReal * (g a b).toReal| ≤
          ∑' a : α, (q a).toReal * |(f a b).toReal - (g a b).toReal| := by
        rw [← hqf.tsum_sub hqg]
        calc |∑' a : α, ((q a).toReal * (f a b).toReal - (q a).toReal * (g a b).toReal)|
            ≤ ∑' a : α, ‖(q a).toReal * (f a b).toReal - (q a).toReal * (g a b).toReal‖ := by
              rw [← Real.norm_eq_abs]
              exact norm_tsum_le_tsum_norm (hdom.congr fun a ↦ by
                rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
          _ = ∑' a : α, (q a).toReal * |(f a b).toReal - (g a b).toReal| := by
              refine tsum_congr fun a ↦ ?_
              rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      calc ENNReal.ofReal |(q.bind f b).toReal - (q.bind g b).toReal|
          = ENNReal.ofReal |(∑' a : α, (q a).toReal * (f a b).toReal) -
              ∑' a : α, (q a).toReal * (g a b).toReal| := by
              rw [toReal_bind_apply, toReal_bind_apply]
        _ ≤ ENNReal.ofReal (∑' a : α, (q a).toReal * |(f a b).toReal - (g a b).toReal|) :=
            ENNReal.ofReal_le_ofReal habs
        _ = ∑' a : α, ENNReal.ofReal ((q a).toReal * |(f a b).toReal - (g a b).toReal|) :=
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hdom
        _ = ∑' a : α, q a * ENNReal.ofReal |(f a b).toReal - (g a b).toReal| := by
            refine tsum_congr fun a ↦ ?_
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal (q.apply_ne_top a)]
    have hsum_tv : Summable fun a : α ↦ (q a).toReal * pmfTVDist (f a) (g a) :=
      Summable.of_nonneg_of_le (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (pmfTVDist_nonneg _ _))
        (fun a ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (pmfTVDist_le_one _ _))
        (summable_pmf_toReal q)
    have hsum_enn :
        (∑' b : β, ENNReal.ofReal |(q.bind f b).toReal - (q.bind g b).toReal|) ≤
          ENNReal.ofReal (2 * ∑' a : α, (q a).toReal * pmfTVDist (f a) (g a)) := by
      calc (∑' b : β, ENNReal.ofReal |(q.bind f b).toReal - (q.bind g b).toReal|)
          ≤ ∑' b : β, ∑' a : α, q a * ENNReal.ofReal |(f a b).toReal - (g a b).toReal| :=
            tsum_le_tsum hpt
        _ = ∑' a : α, ∑' b : β, q a * ENNReal.ofReal |(f a b).toReal - (g a b).toReal| :=
            tsum_comm
        _ = ∑' a : α, ENNReal.ofReal (2 * ((q a).toReal * pmfTVDist (f a) (g a))) := by
            refine tsum_congr fun a ↦ ?_
            have hqa : q a = ENNReal.ofReal (q a).toReal :=
              (ENNReal.ofReal_toReal (q.apply_ne_top a)).symm
            rw [ENNReal.tsum_mul_left,
              ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _)
                (summable_abs_sub_pmf_toReal (f a) (g a))]
            conv_lhs => rw [hqa]
            rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
            congr 1
            rw [pmfTVDist_def]
            ring
        _ = ENNReal.ofReal (2 * ∑' a : α, (q a).toReal * pmfTVDist (f a) (g a)) := by
            rw [← tsum_mul_left]
            exact (ENNReal.ofReal_tsum_of_nonneg
              (fun a ↦ mul_nonneg two_pos.le
                (mul_nonneg ENNReal.toReal_nonneg (pmfTVDist_nonneg _ _)))
              (hsum_tv.mul_left 2)).symm
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _)
          (summable_abs_sub_pmf_toReal (q.bind f) (q.bind g))] at hsum_enn
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_enn
    rw [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal (mul_nonneg two_pos.le
        (tsum_nonneg fun a ↦ mul_nonneg ENNReal.toReal_nonneg (pmfTVDist_nonneg _ _)))] at hreal
    rw [pmfTVDist_def]
    linarith
  exact (pmfTVDist_triangle (p.bind f) (q.bind f) (q.bind g)).trans (add_le_add h1 h2)

theorem pmfTVDist_bind_const_right_le {α β : Type*} (M : PMF α) (F : α → PMF β) (ν : PMF β) :
    pmfTVDist (M.bind F) ν ≤ ∑' a : α, (M a).toReal * pmfTVDist (F a) ν := by
  have h := pmfTVDist_bind_le M M F (fun _ ↦ ν)
  simpa [PMF.bind_const, pmfTVDist_self] using h

/-- Constructs a `PMF α` from a nonnegative real-valued weight function `f : α → ℝ` summing to
`1`. -/
@[nolint defsWithUnderscore]
noncomputable def pmfOfNormalizedReal {α : Type*} (f : α → ℝ) (hf_nn : ∀ a, 0 ≤ f a)
    (hsum : HasSum f 1) : PMF α :=
  ⟨fun a ↦ ENNReal.ofReal (f a), by
    let g : α → ℝ≥0 := fun a ↦ ⟨f a, hf_nn a⟩
    have hg : HasSum g 1 := NNReal.hasSum_coe.mp hsum
    have henn : HasSum (fun a ↦ (g a : ℝ≥0∞)) 1 := ENNReal.hasSum_coe.mpr hg
    refine henn.congr_fun fun a ↦ ?_
    exact ENNReal.ofReal_eq_coe_nnreal (hf_nn a)⟩

@[simp]
lemma toReal_pmfOfNormalizedReal_apply {α : Type*} (f : α → ℝ) (hf_nn : ∀ a, 0 ≤ f a)
    (hsum : HasSum f 1) (a : α) :
    (pmfOfNormalizedReal f hf_nn hsum a).toReal = f a := by
  change (ENNReal.ofReal (f a)).toReal = f a
  exact ENNReal.toReal_ofReal (hf_nn a)

/-- The discrete Gaussian probability mass function `(1.2.2)` / `(7.1.1)` (`main.tex:163, 576`) on
a discrete `ℤ`-submodule `Λ ⊂ E` centered at `v : E`:
`Pr(u) = exp(-‖u - v‖²) / Θ_Λ(1, v)`. -/
@[nolint defsWithUnderscore]
noncomputable def latticeDiscreteGaussianPMF {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (v : E) : PMF Λ :=
  pmfOfNormalizedReal
    (fun u : Λ ↦ Real.exp (-‖(u : E) - v‖ ^ 2) / ZLattice.shiftedTheta Λ 1 v)
    (fun _ ↦ div_nonneg (Real.exp_pos _).le (ZLattice.shiftedTheta_pos Λ one_pos v).le)
    (by
      have hpos : 0 < ZLattice.shiftedTheta Λ 1 v := ZLattice.shiftedTheta_pos Λ one_pos v
      have hsum : HasSum (fun u : Λ ↦ Real.exp (-1 * ‖(u : E) - v‖ ^ 2))
          (ZLattice.shiftedTheta Λ 1 v) := by
        rw [ZLattice.shiftedTheta_def]
        exact (ZLattice.summable_shiftedTheta Λ one_pos v).hasSum
      have hdiv := hsum.div_const (ZLattice.shiftedTheta Λ 1 v)
      rw [div_self hpos.ne'] at hdiv
      exact hdiv.congr_fun fun u ↦ by simp)

theorem latticeDiscreteGaussianPMF_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (v : E) (u : Λ) :
    latticeDiscreteGaussianPMF Λ v u =
      ENNReal.ofReal (Real.exp (-‖(u : E) - v‖ ^ 2) / ZLattice.shiftedTheta Λ 1 v) := by
  rfl

@[simp]
theorem toReal_latticeDiscreteGaussianPMF_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (v : E) (u : Λ) :
    (latticeDiscreteGaussianPMF Λ v u).toReal =
      Real.exp (-‖(u : E) - v‖ ^ 2) / ZLattice.shiftedTheta Λ 1 v :=
  toReal_pmfOfNormalizedReal_apply _ _ _ u

/-- Equation `(7.1.2)` (`main.tex:580-581`): for a `ℤ`-basis `u` of `Λ`, every `x ∈ E` has unique
real coordinates `(u.ofZLatticeBasis ℝ Λ).repr x`, and `x ∈ Λ` iff all coordinates are integers. -/
theorem mem_lattice_iff_exists_int_coords {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {n : ℕ} (u : Module.Basis (Fin n) ℤ Λ) (x : E) :
    x ∈ Λ ↔ ∀ i : Fin n, ∃ ξ : ℤ, (u.ofZLatticeBasis ℝ Λ).repr x i = (ξ : ℝ) := by
  let uℝ := u.ofZLatticeBasis ℝ Λ
  constructor
  · intro hx i
    refine ⟨u.repr ⟨x, hx⟩ i, ?_⟩
    have hsum : x = ∑ j : Fin n, (u.repr ⟨x, hx⟩ j : ℝ) • uℝ j := by
      have hw : (⟨x, hx⟩ : Λ) = ∑ j : Fin n, u.repr ⟨x, hx⟩ j • u j := (u.sum_repr ⟨x, hx⟩).symm
      have hval := congrArg (Subtype.val : Λ → E) hw
      rw [Submodule.coe_sum] at hval
      refine hval.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [Submodule.coe_smul_of_tower, Int.cast_smul_eq_zsmul, u.ofZLatticeBasis_apply ℝ Λ j]
    conv_lhs => rw [hsum]
    rw [← uℝ.coord_apply, map_sum]
    simp [Module.Basis.coord_apply, uℝ.repr_self, Finsupp.single_apply]
  · intro h
    choose ξ hξ using h
    have hsum : x = ∑ i : Fin n, (ξ i : ℝ) • (u i : E) := by
      conv_lhs => rw [← uℝ.sum_repr x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hξ i, u.ofZLatticeBasis_apply ℝ Λ i]
    rw [hsum]
    refine Submodule.sum_mem Λ fun i _ ↦ ?_
    rw [Int.cast_smul_eq_zsmul]
    exact Λ.smul_mem (ξ i) (u i).2

/-- Inequality `(7.1.3)` (`main.tex:592-593`, Banaszczyk 1993 / Aharonov–Regev 2005):
`Θ_Λ(v) ≤ Θ_Λ(0) ≤ exp(dist²(v, Λ)) Θ_Λ(v)` for all `v ∈ E`. -/
theorem shiftedTheta_one_le_zero_and_zero_le_mul_exp_infDist_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (v : E) :
    ZLattice.shiftedTheta Λ 1 v ≤ ZLattice.shiftedTheta Λ 1 0 ∧
      ZLattice.shiftedTheta Λ 1 0 ≤
        Real.exp (Metric.infDist v (Λ : Set E) ^ 2) * ZLattice.shiftedTheta Λ 1 v := by
  refine ⟨ZLattice.shiftedTheta_le_zero Λ one_pos v, ?_⟩
  simpa [mul_comm] using ZLattice.shiftedTheta_zero_le_mul_exp_infDist_sq Λ one_pos v

/-! ## Section 7.2: Hyperplane Slices, Orthogonal Projections, and Lemma 7.2(1)–(4) -/

/-- The `(m)`-dimensional real subspace `span_ℝ(u_0, ..., u_{m-1})` spanned by the first `m`
vectors of an `(m + 1)`-element `ℤ`-basis `u` of `Λ`. -/
@[nolint defsWithUnderscore]
noncomputable def initSubspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Λ : Submodule ℤ E} {m : ℕ} (u : Module.Basis (Fin (m + 1)) ℤ Λ) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun i : Fin m ↦ (u (Fin.castSucc i) : E))

theorem initSubspace_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Λ : Submodule ℤ E} {m : ℕ} (u : Module.Basis (Fin (m + 1)) ℤ Λ) :
    initSubspace u = Submodule.span ℝ (Set.range fun i : Fin m ↦ (u (Fin.castSucc i) : E)) := by
  rfl

/-- Canonical `ℝ`-basis `u_0, ..., u_{m-1}` of the initial subspace `initSubspace u`. -/
@[nolint defsWithUnderscore]
noncomputable def initBasisReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {m : ℕ} (u : Module.Basis (Fin (m + 1)) ℤ Λ) :
    Module.Basis (Fin m) ℝ (initSubspace u) := by
  have hli : LinearIndependent ℝ (fun i : Fin m ↦ (u (Fin.castSucc i) : E)) := by
    have heq : (fun i : Fin m ↦ (u (Fin.castSucc i) : E)) =
        ⇑(u.ofZLatticeBasis ℝ Λ) ∘ Fin.castSucc :=
      funext fun i ↦ (u.ofZLatticeBasis_apply ℝ Λ _).symm
    rw [heq]
    exact (u.ofZLatticeBasis ℝ Λ).linearIndependent.comp Fin.castSucc (Fin.castSucc_injective m)
  exact Module.Basis.span hli

/-- The `ℤ`-sublattice `Λ_0 = span_ℤ(u_0, ..., u_{m-1})` inside `initSubspace u`. -/
@[nolint defsWithUnderscore]
noncomputable def initSublattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ] {m : ℕ}
    (u : Module.Basis (Fin (m + 1)) ℤ Λ) : Submodule ℤ (initSubspace u) :=
  Submodule.span ℤ (Set.range (initBasisReal u))

theorem initSublattice_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ] {m : ℕ}
    (u : Module.Basis (Fin (m + 1)) ℤ Λ) :
    initSublattice u = Submodule.span ℤ (Set.range (initBasisReal u)) := by
  rfl

instance instDiscreteTopologyInitSublattice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {m : ℕ} (u : Module.Basis (Fin (m + 1)) ℤ Λ) :
    DiscreteTopology (initSublattice u) := by
  exact inferInstanceAs
    (DiscreteTopology (Submodule.span ℤ (Set.range (initBasisReal u))))

instance instIsZLatticeInitSublattice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {m : ℕ} (u : Module.Basis (Fin (m + 1)) ℤ Λ) :
    IsZLattice ℝ (initSublattice u) where
  span_top := (instIsZLatticeRealSpan (initBasisReal u)).span_top

/-- Canonical `ℤ`-basis `u_0, ..., u_{m-1}` of `initSublattice u`. -/
@[nolint defsWithUnderscore]
noncomputable def initBasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ] {m : ℕ}
    (u : Module.Basis (Fin (m + 1)) ℤ Λ) : Module.Basis (Fin m) ℤ (initSublattice u) := by
  have hli_R : LinearIndependent ℝ (initBasisReal u) := (initBasisReal u).linearIndependent
  have hli_Z : LinearIndependent ℤ (initBasisReal u) := hli_R.restrict_scalars' ℤ
  exact Module.Basis.span hli_Z

@[simp]
theorem coe_initBasis_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ] {m : ℕ}
    (u : Module.Basis (Fin (m + 1)) ℤ Λ) (i : Fin m) :
    ((initBasis u i : initSubspace u) : E) = (u (Fin.castSucc i) : E) := by
  have h1 : (initBasis u i : initSubspace u) = initBasisReal u i := by
    unfold initBasis
    exact Module.Basis.coe_span_apply _ i
  rw [h1]
  unfold initBasisReal
  exact Module.Basis.coe_span_apply _ i

/-- The affine hyperplane `H_α = {x ∈ E | ξ_{m} = α}` from Section 7.1 (`main.tex:587-588`). -/
@[nolint defsWithUnderscore]
def coordHyperplane {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ] {m : ℕ}
    (u : Module.Basis (Fin (m + 1)) ℤ Λ) (α : ℤ) : Set E :=
  {x : E | (u.ofZLatticeBasis ℝ Λ).repr x (Fin.last m) = (α : ℝ)}

theorem coordHyperplane_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ] {m : ℕ}
    (u : Module.Basis (Fin (m + 1)) ℤ Λ) (α : ℤ) :
    coordHyperplane u α = {x : E | (u.ofZLatticeBasis ℝ Λ).repr x (Fin.last m) = (α : ℝ)} := by
  rfl

theorem mem_initSubspace_iff_repr_last_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {m : ℕ} (u : Module.Basis (Fin (m + 1)) ℤ Λ) (x : E) :
    x ∈ initSubspace u ↔ (u.ofZLatticeBasis ℝ Λ).repr x (Fin.last m) = 0 := by
  let uℝ := u.ofZLatticeBasis ℝ Λ
  constructor
  · intro hx
    rw [initSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hx
    rcases hx with ⟨c, rfl⟩
    rw [← uℝ.coord_apply, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Module.Basis.coord_apply]
    have hi : (u (Fin.castSucc i) : E) = uℝ (Fin.castSucc i) :=
      (u.ofZLatticeBasis_apply ℝ Λ _).symm
    rw [map_smul, hi, uℝ.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      ite_eq_right_iff.mpr fun h ↦ False.elim (Fin.castSucc_ne_last i h), smul_zero]
  · intro h0
    have hx : x = ∑ i : Fin m, (uℝ.repr x (Fin.castSucc i)) • (u (Fin.castSucc i) : E) := by
      conv_lhs => rw [← uℝ.sum_repr x]
      rw [Fin.sum_univ_castSucc, h0, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [u.ofZLatticeBasis_apply ℝ Λ]
    rw [hx, initSubspace_def]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem mem_coordHyperplane_iff_sub_mem_initSubspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {m : ℕ} (u : Module.Basis (Fin (m + 1)) ℤ Λ) (α : ℤ) (x : E) :
    x ∈ coordHyperplane u α ↔ x - (α : ℝ) • (u (Fin.last m) : E) ∈ initSubspace u := by
  let uℝ := u.ofZLatticeBasis ℝ Λ
  rw [coordHyperplane_def, Set.mem_ofPred_eq, mem_initSubspace_iff_repr_last_eq_zero]
  have hlast : (u (Fin.last m) : E) = uℝ (Fin.last m) := (u.ofZLatticeBasis_apply ℝ Λ _).symm
  rw [map_sub, map_smul, hlast, uℝ.repr_self, Finsupp.sub_apply, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_eq_zero]

/-- Orthogonal projection onto `initSubspace u` packaged as an element of `initSubspace u`. -/
@[nolint defsWithUnderscore]
noncomputable def projInitSubspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} {m : ℕ}
    (u : Module.Basis (Fin (m + 1)) ℤ Λ) (w : E) : initSubspace u :=
  ⟨(initSubspace u).starProjection w, (initSubspace u).starProjection_apply_mem w⟩

theorem projInitSubspace_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} {m : ℕ}
    (u : Module.Basis (Fin (m + 1)) ℤ Λ) (w : E) :
    (projInitSubspace u w : E) = (initSubspace u).starProjection w := by
  rfl

/-- Orthogonal projection `v_α` of `v ∈ E` onto the affine hyperplane `H_α` (`main.tex:597`). -/
@[nolint defsWithUnderscore]
noncomputable def projHyperplane {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} {m : ℕ}
    (u : Module.Basis (Fin (m + 1)) ℤ Λ) (α : ℤ) (v : E) : E :=
  (α : ℝ) • (u (Fin.last m) : E) +
    (initSubspace u).starProjection (v - (α : ℝ) • (u (Fin.last m) : E))

theorem projHyperplane_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} {m : ℕ}
    (u : Module.Basis (Fin (m + 1)) ℤ Λ) (α : ℤ) (v : E) :
    projHyperplane u α v =
      (α : ℝ) • (u (Fin.last m) : E) +
        (initSubspace u).starProjection (v - (α : ℝ) • (u (Fin.last m) : E)) := by
  rfl

theorem projHyperplane_mem_coordHyperplane {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {m : ℕ} (u : Module.Basis (Fin (m + 1)) ℤ Λ) (α : ℤ) (v : E) :
    projHyperplane u α v ∈ coordHyperplane u α := by
  rw [mem_coordHyperplane_iff_sub_mem_initSubspace, projHyperplane_def, add_sub_cancel_left]
  exact (initSubspace u).starProjection_apply_mem _

/-- Pythagoras theorem on `H_α` (`main.tex:615`): for any `x ∈ H_α`,
`‖x - v‖² = ‖v - v_α‖² + ‖v_α - x‖²`. -/
theorem norm_sub_sq_eq_of_mem_coordHyperplane {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {m : ℕ} (u : Module.Basis (Fin (m + 1)) ℤ Λ) (α : ℤ) (v : E)
    {x : E} (hx : x ∈ coordHyperplane u α) :
    ‖x - v‖ ^ 2 = ‖v - projHyperplane u α v‖ ^ 2 + ‖projHyperplane u α v - x‖ ^ 2 := by
  have hxW : x - (α : ℝ) • (u (Fin.last m) : E) ∈ initSubspace u :=
    (mem_coordHyperplane_iff_sub_mem_initSubspace u α x).mp hx
  have hpW : projHyperplane u α v - (α : ℝ) • (u (Fin.last m) : E) ∈ initSubspace u :=
    (mem_coordHyperplane_iff_sub_mem_initSubspace u α _).mp
      (projHyperplane_mem_coordHyperplane u α v)
  have hdiffW : projHyperplane u α v - x ∈ initSubspace u := by
    have heq : projHyperplane u α v - x =
        (projHyperplane u α v - (α : ℝ) • (u (Fin.last m) : E)) -
          (x - (α : ℝ) • (u (Fin.last m) : E)) := by abel
    rw [heq]
    exact (initSubspace u).sub_mem hpW hxW
  have horth : v - projHyperplane u α v ∈ (initSubspace u)ᗮ := by
    have heq : v - projHyperplane u α v =
        (v - (α : ℝ) • (u (Fin.last m) : E)) -
          (initSubspace u).starProjection (v - (α : ℝ) • (u (Fin.last m) : E)) := by
      rw [projHyperplane_def]; abel
    rw [heq]
    exact Submodule.sub_starProjection_mem_orthogonal _
  have hinner : ⟪v - projHyperplane u α v, projHyperplane u α v - x⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hdiffW horth
  have hsplit : x - v = -((v - projHyperplane u α v) + (projHyperplane u α v - x)) := by abel
  rw [hsplit, norm_neg, @norm_add_sq_real E, hinner]
  ring

/-- Distance characterization of `v_α` (`main.tex:598`): `‖v - v_α‖ = dist(v, H_α)`. -/
theorem norm_sub_projHyperplane_eq_infDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {m : ℕ} (u : Module.Basis (Fin (m + 1)) ℤ Λ) (α : ℤ) (v : E) :
    ‖v - projHyperplane u α v‖ = Metric.infDist v (coordHyperplane u α) := by
  apply le_antisymm
  · refine (Metric.le_infDist
      ⟨projHyperplane u α v, projHyperplane_mem_coordHyperplane u α v⟩).mpr ?_
    intro x hx
    rw [dist_comm, dist_eq_norm]
    have hpyth := norm_sub_sq_eq_of_mem_coordHyperplane u α v hx
    have hnn : 0 ≤ ‖projHyperplane u α v - x‖ ^ 2 := sq_nonneg _
    nlinarith [norm_nonneg (x - v), norm_nonneg (v - projHyperplane u α v)]
  · calc Metric.infDist v (coordHyperplane u α)
        ≤ dist v (projHyperplane u α v) :=
          Metric.infDist_le_dist_of_mem (projHyperplane_mem_coordHyperplane u α v)
      _ = ‖v - projHyperplane u α v‖ := dist_eq_norm _ _

/-- **Lemma 7.2(1) (`arXiv:2208.05405`)**: For every `α ∈ ℤ`,
`Pr(ξ_n = α) = exp(-‖v - v_α‖²) Θ_{Λ_0}(v_α - α u_n) / Θ_Λ(v)`. -/
theorem lemma_7_2_part1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] {m : ℕ}
    (u : Module.Basis (Fin (m + 1)) ℤ Λ) (v : E) (α : ℤ) :
    ((latticeDiscreteGaussianPMF Λ v).toOuterMeasure
        {w : Λ | u.repr w (Fin.last m) = α}).toReal =
      Real.exp (-‖v - projHyperplane u α v‖ ^ 2) *
        ZLattice.shiftedTheta (initSublattice u) 1
          (projInitSubspace u (v - (α : ℝ) • (u (Fin.last m) : E))) /
        ZLattice.shiftedTheta Λ 1 v := by
  let S : Set Λ := {w : Λ | u.repr w (Fin.last m) = α}
  let p := latticeDiscreteGaussianPMF Λ v
  have hind_ne_top : ∀ w : Λ, S.indicator p w ≠ ⊤ := fun w ↦ by
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw]; exact p.apply_ne_top w
    · rw [Set.indicator_of_notMem hw]; simp
  rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq hind_ne_top]
  let emb : initSublattice u → S := fun w' ↦
    ⟨∑ i : Fin m, (initBasis u).repr w' i • u (Fin.castSucc i) + α • u (Fin.last m), by
      simp [S, map_add, map_sum, u.repr_self, Fin.castSucc_ne_last]⟩
  have hemb_val : ∀ w' : initSublattice u,
      ((emb w' : S).1 : E) = (w'.1 : E) + (α : ℝ) • (u (Fin.last m) : E) := fun w' ↦ by
    have hw' : w' = ∑ i : Fin m, (initBasis u).repr w' i • initBasis u i :=
      ((initBasis u).sum_repr w').symm
    have hval1 : (w'.1 : E) =
        ∑ i : Fin m, ((initBasis u).repr w' i : ℝ) • (u (Fin.castSucc i) : E) := by
      have h1 := congrArg (fun z : initSublattice u ↦ (z.1 : E)) hw'
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_initBasis_apply] at h1
      refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [Int.cast_smul_eq_zsmul]
    rw [hval1]
    simp [emb, Submodule.coe_add, Int.cast_smul_eq_zsmul]
  have hemb_bij : Function.Bijective emb := by
    refine ⟨?_, ?_⟩
    · intro w₁ w₂ h
      have hval := congrArg (fun s : S ↦ (s.1 : E)) h
      rw [hemb_val, hemb_val] at hval
      exact Subtype.ext (Subtype.ext (add_right_cancel hval))
    · rintro ⟨w, hw⟩
      have hw_eq : w = ∑ i : Fin m, u.repr w (Fin.castSucc i) • u (Fin.castSucc i) +
          α • u (Fin.last m) := by
        conv_lhs => rw [← u.sum_repr w]
        rw [Fin.sum_univ_castSucc, show u.repr w (Fin.last m) = α from hw]
      let w' : initSublattice u := ∑ i : Fin m, u.repr w (Fin.castSucc i) • initBasis u i
      refine ⟨w', Subtype.ext (Subtype.ext ?_)⟩
      have hw'_repr : ∀ i : Fin m, (initBasis u).repr w' i = u.repr w (Fin.castSucc i) :=
        fun i ↦ by simp [w', map_sum, (initBasis u).repr_self, Finsupp.single_apply]
      simp only [emb]
      conv_rhs => rw [hw_eq]
      simp_rw [hw'_repr]
  let eS : initSublattice u ≃ S := Equiv.ofBijective emb hemb_bij
  have hsum_p : Summable fun w : Λ ↦ (S.indicator p w).toReal := by
    refine Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) (fun w ↦ ?_)
      (summable_pmf_toReal p)
    by_cases hw : w ∈ S <;> simp [hw]
  have hind_eq : (∑' w : Λ, (S.indicator p w).toReal) = ∑' s : S, (p s.1).toReal := by
    classical
    have hsplit := (summable_pmf_toReal p).tsum_subtype_add_tsum_subtype_compl S
    have h1 := ((summable_pmf_toReal p).indicator S).tsum_subtype_add_tsum_subtype_compl S
    have hon : (∑' s : S, (S.indicator (fun w ↦ (p w).toReal) s.1)) = ∑' s : S, (p s.1).toReal :=
      tsum_congr fun s ↦ Set.indicator_of_mem s.2 _
    have hoff : (∑' s : (Sᶜ : Set Λ), (S.indicator (fun w ↦ (p w).toReal) s.1)) = 0 := by
      have h0 : ∀ s : (Sᶜ : Set Λ), S.indicator (fun w ↦ (p w).toReal) s.1 = 0 := fun s ↦
        Set.indicator_of_notMem s.2 _
      simp [h0]
    have htoR : ∀ w : Λ, (S.indicator p w).toReal = S.indicator (fun w ↦ (p w).toReal) w :=
      fun w ↦ by by_cases hw : w ∈ S <;> simp [hw]
    simp_rw [htoR]
    linarith
  rw [hind_eq, ← eS.tsum_eq]
  dsimp [p]
  simp_rw [toReal_latticeDiscreteGaussianPMF_apply, div_eq_mul_inv]
  rw [tsum_mul_right]
  congr 1
  let v' : initSubspace u := projInitSubspace u (v - (α : ℝ) • (u (Fin.last m) : E))
  have hterm : ∀ w' : initSublattice u,
      Real.exp (-‖((eS w' : S).1 : E) - v‖ ^ 2) =
        Real.exp (-‖v - projHyperplane u α v‖ ^ 2) * Real.exp (-1 * ‖w'.1 - v'‖ ^ 2) := fun w' ↦ by
    have hmem : ((eS w' : S).1 : E) ∈ coordHyperplane u α := by
      rw [mem_coordHyperplane_iff_sub_mem_initSubspace]
      change ((emb w' : S).1 : E) - _ ∈ _
      rw [hemb_val, add_sub_cancel_right]
      exact w'.1.2
    have hpyth := norm_sub_sq_eq_of_mem_coordHyperplane u α v hmem
    have hsub_norm : ‖projHyperplane u α v - ((eS w' : S).1 : E)‖ = ‖w'.1 - v'‖ := by
      rw [norm_sub_rev]
      change ‖((emb w' : S).1 : E) - projHyperplane u α v‖ = ‖(w'.1 : E) - (v' : E)‖
      rw [hemb_val, projHyperplane_def, show (v' : E) = _ from rfl]
      exact congrArg norm (by abel)
    rw [hpyth, hsub_norm, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, ZLattice.shiftedTheta_def]

/-- **Lemma 7.2(2) (`arXiv:2208.05405`)**:
`Pr(ξ_n = α) ≤ exp(dist²(v, Λ) - ‖v - v_α‖²)`. -/
theorem lemma_7_2_part2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] {m : ℕ}
    (u : Module.Basis (Fin (m + 1)) ℤ Λ) (v : E) (α : ℤ) :
    ((latticeDiscreteGaussianPMF Λ v).toOuterMeasure
        {w : Λ | u.repr w (Fin.last m) = α}).toReal ≤
      Real.exp (Metric.infDist v (Λ : Set E) ^ 2 - ‖v - projHyperplane u α v‖ ^ 2) := by
  rw [lemma_7_2_part1]
  have hθ_pos : 0 < ZLattice.shiftedTheta Λ 1 v := ZLattice.shiftedTheta_pos Λ one_pos v
  have h1 : ZLattice.shiftedTheta (initSublattice u) 1
      (projInitSubspace u (v - (α : ℝ) • (u (Fin.last m) : E))) ≤
      ZLattice.shiftedTheta (initSublattice u) 1 0 :=
    ZLattice.shiftedTheta_le_zero (initSublattice u) one_pos _
  have h2 : ZLattice.shiftedTheta (initSublattice u) 1 0 ≤ ZLattice.shiftedTheta Λ 1 0 := by
    let incl : initSublattice u → Λ := fun w' ↦
      ∑ i : Fin m, (initBasis u).repr w' i • u (Fin.castSucc i)
    have hincl_val : ∀ w' : initSublattice u, ((incl w' : Λ) : E) = (w'.1 : E) := fun w' ↦ by
      have hw' : w' = ∑ i : Fin m, (initBasis u).repr w' i • initBasis u i :=
        ((initBasis u).sum_repr w').symm
      have hval := congrArg (fun z : initSublattice u ↦ (z.1 : E)) hw'
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_initBasis_apply] at hval
      rw [hval]
      simp [incl]
    have hinj : Function.Injective incl := fun a b h ↦ by
      have hv := congrArg (Subtype.val : Λ → E) h
      rw [hincl_val, hincl_val] at hv
      exact Subtype.ext (Subtype.ext hv)
    rw [ZLattice.shiftedTheta_def, ZLattice.shiftedTheta_def]
    have hsum_big := ZLattice.summable_shiftedTheta Λ one_pos 0
    have hsum_small := ZLattice.summable_shiftedTheta (initSublattice u) one_pos 0
    have hpt_eq : ∀ w' : initSublattice u,
        Real.exp (-1 * ‖(w' : initSubspace u) - 0‖ ^ 2) ≤
          Real.exp (-1 * ‖((incl w' : Λ) : E) - 0‖ ^ 2) := fun w' ↦ by
      have hnorm : ‖(w' : initSubspace u) - 0‖ = ‖((incl w' : Λ) : E) - 0‖ := by
        rw [sub_zero, sub_zero, hincl_val w']
        rfl
      rw [hnorm]
    exact hsum_small.tsum_le_tsum_of_inj incl hinj
      (fun _ _ ↦ (Real.exp_pos _).le) hpt_eq hsum_big
  have h3 := (shiftedTheta_one_le_zero_and_zero_le_mul_exp_infDist_sq Λ v).2
  have hchain : ZLattice.shiftedTheta (initSublattice u) 1
      (projInitSubspace u (v - (α : ℝ) • (u (Fin.last m) : E))) ≤
      Real.exp (Metric.infDist v (Λ : Set E) ^ 2) * ZLattice.shiftedTheta Λ 1 v :=
    (h1.trans h2).trans h3
  rw [div_le_iff₀ hθ_pos]
  calc Real.exp (-‖v - projHyperplane u α v‖ ^ 2) *
          ZLattice.shiftedTheta (initSublattice u) 1
            (projInitSubspace u (v - (α : ℝ) • (u (Fin.last m) : E)))
      ≤ Real.exp (-‖v - projHyperplane u α v‖ ^ 2) *
          (Real.exp (Metric.infDist v (Λ : Set E) ^ 2) * ZLattice.shiftedTheta Λ 1 v) :=
        mul_le_mul_of_nonneg_left hchain (Real.exp_pos _).le
    _ = Real.exp (Metric.infDist v (Λ : Set E) ^ 2 - ‖v - projHyperplane u α v‖ ^ 2) *
          ZLattice.shiftedTheta Λ 1 v := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring

lemma abs_sub_roundInt_le_half (r : ℝ) :
    |r - (Int.floor (r + 1 / 2) : ℝ)| ≤ 1 / 2 := by
  have hlo : (Int.floor (r + 1 / 2) : ℝ) ≤ r + 1 / 2 := Int.floor_le (r + 1 / 2)
  have hhi : r + 1 / 2 < (Int.floor (r + 1 / 2) : ℝ) + 1 := Int.lt_floor_add_one (r + 1 / 2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Lemma 7.2(3) (`arXiv:2208.05405`)**: Let `B` be the Gram matrix of `u_0, ..., u_m` and
suppose `lamMin I ≼ B ≼ lamMax I` (`0 < lamMin ≤ lamMax`). With
`η = (u.ofZLatticeBasis ℝ Λ).repr v`,
`Pr(ξ_n = α) ≤ exp((m + 1) lamMax / 4 - lamMin (η_n - α)²)`. -/
theorem lemma_7_2_part3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] {m : ℕ}
    (u : Module.Basis (Fin (m + 1)) ℤ Λ) {lamMin lamMax : ℝ} (hlam0 : 0 < lamMin)
    (_hlam : lamMin ≤ lamMax)
    (hlo : loewnerLE (lamMin • 1) (Matrix.gram ℝ fun i : Fin (m + 1) ↦ (u i : E)))
    (hhi : loewnerLE (Matrix.gram ℝ fun i : Fin (m + 1) ↦ (u i : E)) (lamMax • 1))
    (v : E) (α : ℤ) :
    let η := (u.ofZLatticeBasis ℝ Λ).repr v
    ((latticeDiscreteGaussianPMF Λ v).toOuterMeasure
        {w : Λ | u.repr w (Fin.last m) = α}).toReal ≤
      Real.exp (((m + 1 : ℕ) : ℝ) * lamMax / 4 - lamMin * (η (Fin.last m) - (α : ℝ)) ^ 2) := by
  intro η
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.gram ℝ fun i : Fin (m + 1) ↦ (u i : E)
  let uℝ := u.ofZLatticeBasis ℝ Λ
  have hnorm_gram : ∀ z : Fin (m + 1) → ℝ,
      ‖∑ i : Fin (m + 1), z i • (u i : E)‖ ^ 2 = quadForm B (WithLp.toLp 2 z) := fun z ↦ by
    rw [← real_inner_self_eq_norm_sq, ← Matrix.star_dotProduct_gram_mulVec, star_trivial,
      quadForm_eq_dotProduct]
  -- (7.2.1): `dist²(v, Λ) ≤ (m + 1) lamMax / 4`
  let ν : Fin (m + 1) → ℤ := fun i ↦ Int.floor (η i + 1 / 2)
  let w₀ : Λ := ∑ i : Fin (m + 1), ν i • u i
  have hdist_le : Metric.infDist v (Λ : Set E) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * lamMax / 4 := by
    have hinf_le : Metric.infDist v (Λ : Set E) ≤ ‖v - (w₀ : E)‖ := by
      calc Metric.infDist v (Λ : Set E)
          ≤ dist v (w₀ : E) := Metric.infDist_le_dist_of_mem w₀.2
        _ = ‖v - (w₀ : E)‖ := dist_eq_norm _ _
    have hinf_sq : Metric.infDist v (Λ : Set E) ^ 2 ≤ ‖v - (w₀ : E)‖ ^ 2 :=
      pow_le_pow_left₀ Metric.infDist_nonneg hinf_le 2
    have hvw₀ : v - (w₀ : E) = ∑ i : Fin (m + 1), (η i - (ν i : ℝ)) • (u i : E) := by
      have hv : v = ∑ i : Fin (m + 1), η i • (u i : E) := by
        conv_lhs => rw [← uℝ.sum_repr v]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [u.ofZLatticeBasis_apply ℝ Λ i]
      have hw : (w₀ : E) = ∑ i : Fin (m + 1), (ν i : ℝ) • (u i : E) := by
        simp [w₀, Int.cast_smul_eq_zsmul]
      rw [hv, hw, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
    let y : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 fun i ↦ η i - (ν i : ℝ)
    have hy_norm : ‖y‖ ^ 2 ≤ ((m + 1 : ℕ) : ℝ) / 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin (m + 1), ‖y i‖ ^ 2
          ≤ ∑ _i : Fin (m + 1), (1 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have habs : |η i - (ν i : ℝ)| ≤ 1 / 2 := abs_sub_roundInt_le_half (η i)
            rw [Real.norm_eq_abs]
            nlinarith [abs_nonneg (η i - (ν i : ℝ))]
        _ = ((m + 1 : ℕ) : ℝ) / 4 := by simp [div_eq_mul_inv]
    have hq := quadForm_le_of_loewnerLE hhi y
    rw [quadForm_smul, quadForm_one] at hq
    have hlamMax_nn : 0 ≤ lamMax := by linarith
    calc Metric.infDist v (Λ : Set E) ^ 2
        ≤ ‖v - (w₀ : E)‖ ^ 2 := hinf_sq
      _ = quadForm B y := by rw [hvw₀, hnorm_gram]
      _ ≤ lamMax * ‖y‖ ^ 2 := hq
      _ ≤ lamMax * (((m + 1 : ℕ) : ℝ) / 4) := mul_le_mul_of_nonneg_left hy_norm hlamMax_nn
      _ = ((m + 1 : ℕ) : ℝ) * lamMax / 4 := by ring
  -- (7.2.2)–(7.2.4): `lamMin (η_n - α)² ≤ ‖v - v_α‖²`
  have hproj_ge : lamMin * (η (Fin.last m) - (α : ℝ)) ^ 2 ≤ ‖v - projHyperplane u α v‖ ^ 2 := by
    let zf : Fin (m + 1) → ℝ := uℝ.repr (v - projHyperplane u α v)
    let z : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 zf
    have hsum_z : v - projHyperplane u α v = ∑ i : Fin (m + 1), zf i • (u i : E) := by
      conv_lhs => rw [← uℝ.sum_repr (v - projHyperplane u α v)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [u.ofZLatticeBasis_apply ℝ Λ i]
    have hz_last : zf (Fin.last m) = η (Fin.last m) - (α : ℝ) := by
      have hp_mem := projHyperplane_mem_coordHyperplane u α v
      rw [coordHyperplane_def, Set.mem_ofPred_eq] at hp_mem
      dsimp [zf]
      rw [map_sub, Finsupp.sub_apply, hp_mem]
    have hz_norm : (η (Fin.last m) - (α : ℝ)) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← hz_last]
      calc (zf (Fin.last m)) ^ 2
          = ‖z (Fin.last m)‖ ^ 2 := by simp [z, Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ i : Fin (m + 1), ‖z i‖ ^ 2 :=
            Finset.single_le_sum (f := fun i : Fin (m + 1) ↦ ‖z i‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (Fin.last m))
    have hq := quadForm_le_of_loewnerLE hlo z
    rw [quadForm_smul, quadForm_one] at hq
    calc lamMin * (η (Fin.last m) - (α : ℝ)) ^ 2
        ≤ lamMin * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hz_norm hlam0.le
      _ ≤ quadForm B z := hq
      _ = ‖v - projHyperplane u α v‖ ^ 2 := by rw [hsum_z, hnorm_gram]
  exact (lemma_7_2_part2 Λ u v α).trans (Real.exp_le_exp.mpr (by linarith))

/-- Principal-minor spectral inheritance (matrix form of Lemma 7.2(4)): if `lamMin I ≼ B ≼ lamMax I`
for a Hermitian matrix `B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ`, then the same bounds hold for
its leading `m × m` principal submatrix `B.submatrix Fin.castSucc Fin.castSucc`. -/
theorem loewnerLE_submatrix_castSucc {m : ℕ} {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hH : B.IsHermitian) {lamMin lamMax : ℝ} (hlo : loewnerLE (lamMin • 1) B)
    (hhi : loewnerLE B (lamMax • 1)) :
    let B' := B.submatrix Fin.castSucc Fin.castSucc
    loewnerLE (lamMin • 1) B' ∧ loewnerLE B' (lamMax • 1) := by
  intro B'
  have hH' : B'.IsHermitian := hH.submatrix Fin.castSucc
  let pad : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun x ↦ WithLp.toLp 2 (Fin.snoc x.ofLp 0)
  have hpad_norm : ∀ x : EuclideanSpace ℝ (Fin m), ‖pad x‖ ^ 2 = ‖x‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp [pad]
  have hpad_quad : ∀ x : EuclideanSpace ℝ (Fin m), quadForm B (pad x) = quadForm B' x := fun x ↦ by
    rw [quadForm_eq_dotProduct, quadForm_eq_dotProduct]
    simp only [pad, dotProduct, mulVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      zero_mul, mul_zero, add_zero]
    rfl
  refine ⟨?_, ?_⟩
  · rw [loewnerLE_iff_forall_quadForm_le (by simp [IsHermitian]) hH']
    intro x
    have h := quadForm_le_of_loewnerLE hlo (pad x)
    rwa [quadForm_smul, quadForm_one, hpad_norm, hpad_quad, ← quadForm_one, ← quadForm_smul] at h
  · rw [loewnerLE_iff_forall_quadForm_le hH' (by simp [IsHermitian])]
    intro x
    have h := quadForm_le_of_loewnerLE hhi (pad x)
    rwa [quadForm_smul, quadForm_one, hpad_norm, hpad_quad, ← quadForm_one, ← quadForm_smul] at h

/-- **Lemma 7.2(4) (`arXiv:2208.05405`)**: If the Gram matrix `B` of `u_0, ..., u_m` satisfies
`lamMin I ≼ B ≼ lamMax I`, then the Gram matrix `B'` of `u_0, ..., u_{m-1}` satisfies
`lamMin I ≼ B' ≼ lamMax I` with the same `lamMin` and `lamMax`. -/
theorem lemma_7_2_part4 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (u : Fin (m + 1) → E) {lamMin lamMax : ℝ}
    (hlo : loewnerLE (lamMin • 1) (Matrix.gram ℝ u))
    (hhi : loewnerLE (Matrix.gram ℝ u) (lamMax • 1)) :
    loewnerLE (lamMin • 1) (Matrix.gram ℝ fun i : Fin m ↦ u (Fin.castSucc i)) ∧
      loewnerLE (Matrix.gram ℝ fun i : Fin m ↦ u (Fin.castSucc i)) (lamMax • 1) := by
  have hH : (Matrix.gram ℝ u).IsHermitian := by
    ext i j
    simp [Matrix.gram_apply, real_inner_comm]
  have hsub : Matrix.gram ℝ (fun i : Fin m ↦ u (Fin.castSucc i)) =
      (Matrix.gram ℝ u).submatrix Fin.castSucc Fin.castSucc := by
    ext i j; rfl
  rw [hsub]
  exact loewnerLE_submatrix_castSucc hH hlo hhi

/-! ## Section 7.3 Input Erratum: Counterexample to Missing Exponent `2` (`main.tex:654`) -/

/-- The literal denominator `s + (e^s / 4) (1 - e^{-s}) (1 - e^{-2s})` printed in Section 7.3 Input
(`main.tex:654`), which omits the exponent `2` on `(1 - e^{-s})^2` from `(2.1.3)`. -/
@[nolint defsWithUnderscore]
noncomputable def literalSec73Upper (s : ℝ) : ℝ :=
  s + Real.exp s / 4 * (1 - Real.exp (-s)) * (1 - Real.exp (-2 * s))

theorem literalSec73Upper_def (s : ℝ) :
    literalSec73Upper s =
      s + Real.exp s / 4 * (1 - Real.exp (-s)) * (1 - Real.exp (-2 * s)) := by
  rfl

private lemma sec73_scalar_ratio_gt {q α : ℝ} (hq_gt : 1 / 3 < q) (hq_lt : q < 2 / 5)
    (hα_eq : α = (1 - q) ^ 2 * (1 + q) / (4 * q)) :
    Real.exp (α * (1 / 10 : ℝ) ^ 2) <
      jacobiCosFactor q (Real.pi + 2 * α * (1 / 10 : ℝ)) 0 / jacobiCosFactor q Real.pi 0 := by
  have hq_pos : 0 < q := by linarith
  have hα_pos : 0 < α := by
    rw [hα_eq]
    have : 0 < 1 - q := by linarith
    positivity
  have hα_lt_half : α < 1 / 2 := by
    rw [hα_eq, div_lt_iff₀ (by positivity)]
    nlinarith
  let τ : ℝ := 1 / 10
  let x : ℝ := α * τ
  have hx_pos : 0 < x := by dsimp [x, τ]; positivity
  have hx_lt : x < 1 / 20 := by dsimp [x, τ]; linarith
  have hsin_gt : (99 / 100 : ℝ) * x < Real.sin x := by
    have hcube := Real.sin_gt_sub_cube hx_pos
    have hx2 : x ^ 2 < 1 / 400 := by nlinarith
    have h1 : (99 / 100 : ℝ) * x ≤ x - x ^ 3 / 6 := by nlinarith
    linarith
  have hone_sub_cos : (19 / 10 : ℝ) * x ^ 2 < 1 - Real.cos (2 * x) := by
    have hcos2 : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
      rw [two_mul, Real.cos_add, ← sq, ← sq]
      linarith [Real.sin_sq_add_cos_sq x]
    rw [hcos2]
    have hsin_nn : 0 ≤ Real.sin x := by linarith
    have hsin_sq : ((99 / 100 : ℝ) * x) ^ 2 < Real.sin x ^ 2 := by nlinarith
    nlinarith
  let u_val : ℝ := α * τ ^ 2
  have hu_pos : 0 < u_val := by dsimp [u_val, τ]; positivity
  have hu_lt : u_val < 1 / 200 := by dsimp [u_val, τ]; linarith
  have hj0_pi : jacobiCosFactor q Real.pi 0 = (1 - q) ^ 2 := by
    rw [jacobiCosFactor_apply, Real.cos_pi]; ring
  have hj0_x : jacobiCosFactor q (Real.pi + 2 * α * (1 / 10 : ℝ)) 0 =
      (1 - q) ^ 2 + 2 * q * (1 - Real.cos (2 * x)) := by
    have harg : Real.pi + 2 * α * (1 / 10 : ℝ) = Real.pi + 2 * x := by dsimp [x, τ]; ring
    rw [harg, jacobiCosFactor_apply, Real.cos_add, Real.cos_pi, Real.sin_pi]; ring
  rw [hj0_pi, hj0_x]
  have h1q_pos : 0 < (1 - q) ^ 2 := sq_pos_of_pos (by linarith)
  have h1q_ne : 1 - q ≠ 0 := by linarith
  have hdiv_eq : ((1 - q) ^ 2 + 2 * q * (1 - Real.cos (2 * x))) / (1 - q) ^ 2 =
      1 + 2 * q * (1 - Real.cos (2 * x)) / (1 - q) ^ 2 := by
    rw [add_div, div_self h1q_pos.ne']
  rw [hdiv_eq]
  have hkey_id : 2 * q * ((19 / 10 : ℝ) * x ^ 2) / (1 - q) ^ 2 =
      (19 / 20 : ℝ) * (1 + q) * u_val := by
    dsimp [x, u_val]
    have h4qα : 4 * q * α = (1 - q) ^ 2 * (1 + q) := by
      rw [hα_eq]; field_simp [hq_pos.ne']
    calc 2 * q * ((19 / 10 : ℝ) * (α * τ) ^ 2) / (1 - q) ^ 2
        = (19 / 20 : ℝ) * (4 * q * α) * (α * τ ^ 2) / (1 - q) ^ 2 := by ring
      _ = (19 / 20 : ℝ) * ((1 - q) ^ 2 * (1 + q)) * (α * τ ^ 2) / (1 - q) ^ 2 := by rw [h4qα]
      _ = (19 / 20 : ℝ) * (1 + q) * (α * τ ^ 2) := by field_simp [h1q_ne]
  have hrhs_gt : 1 + (6 / 5 : ℝ) * u_val <
      1 + 2 * q * (1 - Real.cos (2 * x)) / (1 - q) ^ 2 := by
    have h1 : 2 * q * ((19 / 10 : ℝ) * x ^ 2) / (1 - q) ^ 2 <
        2 * q * (1 - Real.cos (2 * x)) / (1 - q) ^ 2 :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hone_sub_cos (by positivity)) h1q_pos
    rw [hkey_id] at h1
    have h2 : (6 / 5 : ℝ) < (19 / 20 : ℝ) * (1 + q) := by linarith
    nlinarith
  have hlhs_le : Real.exp u_val ≤ 1 + (11 / 10 : ℝ) * u_val := by
    have h1 : 1 - u_val ≤ Real.exp (-u_val) := by linarith [Real.add_one_le_exp (-u_val)]
    have hprod : (1 - u_val) * Real.exp u_val ≤ 1 := by
      calc (1 - u_val) * Real.exp u_val
          ≤ Real.exp (-u_val) * Real.exp u_val :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos u_val).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos u_val]
  change Real.exp u_val < _
  linarith

/-- **Counterexample to the literal Section 7.3 Input inequality (`main.tex:654`)** under standard
Lean axioms (`0` custom axioms): at `s = 1`, for every dimension `m + 1 ≥ 1`, the scalar matrix
`B = lam0 I` with `lam0 = π² (literalSec73Upper 1)⁻¹` satisfies all literal input inequalities of
`main.tex:652-655`, yet `B` violates `InReciprocalThetaRange 1 B`, `π² B⁻¹` violates
`InDirectThetaRange 1 (π² B⁻¹)`, and for every truncation cutoff `K ≥ 1` at shift
`y = (1/2) e_0` (`b = 2π y`), `ln (truncLogConcaveIntegrand ...)` is **not** concave on
`ℝ^{m+1}`. -/
theorem sec73_input_missing_square_counterexample (m : ℕ) :
    let lam0 := Real.pi ^ 2 * (literalSec73Upper 1)⁻¹
    let lam1 := Real.pi ^ 2 * (1 : ℝ)⁻¹
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal (fun _ ↦ lam0)
    let y : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (1 / 2)
    0 < lam0 ∧ lam0 ≤ lam1 ∧ B.PosDef ∧ loewnerLE (lam0 • 1) B ∧ loewnerLE B (lam1 • 1) ∧
      ¬ InReciprocalThetaRange 1 B ∧
      ¬ InDirectThetaRange 1 (Real.pi ^ 2 • B⁻¹) ∧
      ∀ K : ℕ, 1 ≤ K →
        ¬ ConcaveOn ℝ Set.univ (fun t : EuclideanSpace ℝ (Fin (m + 1)) ↦
          Real.log (truncLogConcaveIntegrand
            (thetaFactorMatrix 1 (Real.pi ^ 2 • B⁻¹)) ((2 * Real.pi) • y) 1 K t)) := by
  intro lam0 lam1 B y
  set q : ℝ := Real.exp (-1)
  have hq_gt_third : (1 / 3 : ℝ) < q := by
    dsimp [q]; rw [Real.exp_neg]
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 / 3 : ℝ) = (3 : ℝ)⁻¹ := by norm_num
      _ < (Real.exp 1)⁻¹ := inv_strictAnti₀ (Real.exp_pos 1) he3
  have hq_lt_25 : q < 2 / 5 := by
    dsimp [q]; rw [Real.exp_neg]
    have he25 : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    calc (Real.exp 1)⁻¹ < (5 / 2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he25
      _ = 2 / 5 := by norm_num
  have hq_pos : 0 < q := by linarith
  have hq_lt1 : q < 1 := by linarith
  let α : ℝ := Real.exp 1 / 4 * (1 - q) * (1 - Real.exp (-2 * 1))
  have hexp2 : Real.exp (-2 * (1 : ℝ)) = q ^ 2 := by
    dsimp [q]; rw [← Real.exp_nat_mul]; ring_nf
  have hα_eq : α = (1 - q) ^ 2 * (1 + q) / (4 * q) := by
    dsimp [α]
    rw [hexp2]
    have hq_inv : Real.exp 1 = q⁻¹ := by dsimp [q]; rw [Real.exp_neg, inv_inv]
    rw [hq_inv]
    field_simp [hq_pos.ne']
    ring
  have hα_pos : 0 < α := by
    rw [hα_eq]
    have : 0 < 1 - q := by linarith
    positivity
  have hα_lt_half : α < 1 / 2 := by
    rw [hα_eq]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hlit_eq : literalSec73Upper 1 = 1 + α := by rw [literalSec73Upper_def]
  have hlit_gt1 : 1 < literalSec73Upper 1 := by linarith
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hlam0_pos : 0 < lam0 := mul_pos hpi2_pos (inv_pos.mpr (by linarith))
  have hlam0_le_lam1 : lam0 ≤ lam1 := by
    dsimp [lam0, lam1]
    refine mul_le_mul_of_nonneg_left ?_ hpi2_pos.le
    exact inv_anti₀ zero_lt_one hlit_gt1.le
  have hB_eq : B = lam0 • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [B, hij]
  have hB_pd : B.PosDef := by
    rw [hB_eq]; exact Matrix.PosDef.one.smul hlam0_pos
  have hB_lo : loewnerLE (lam0 • 1) B := by rw [hB_eq]; exact loewnerLE_refl _
  have hB_hi : loewnerLE B (lam1 • 1) := by rw [hB_eq]; exact loewnerLE_smul_one hlam0_le_lam1
  have hdual_eq : Real.pi ^ 2 • B⁻¹ =
      (1 + α) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
    have hinv : B⁻¹ = lam0⁻¹ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
      apply Matrix.inv_eq_right_inv
      rw [hB_eq, smul_mul_smul_comm, mul_inv_cancel₀ hlam0_pos.ne', one_smul, Matrix.mul_one]
    rw [hinv, smul_smul]
    congr 1
    dsimp [lam0]
    rw [hlit_eq]
    field_simp [hpi2_pos.ne', (show 1 + α ≠ 0 by linarith)]
  have hdir_lt : directThetaUpper 1 < 1 + α := by
    rw [directThetaUpper_apply]
    change 1 + Real.exp 1 / 4 * (1 - q) ^ 2 * (1 - Real.exp (-2 * 1)) < 1 + α
    rw [hexp2]
    dsimp [α]
    rw [hexp2]
    have h1 : (1 - q) ^ 2 < 1 - q := by nlinarith
    have hpos : 0 < Real.exp 1 / 4 * (1 - q ^ 2) := by
      have : 0 < 1 - q ^ 2 := by nlinarith
      positivity
    nlinarith
  have hnot_dir : ¬ InDirectThetaRange 1 (Real.pi ^ 2 • B⁻¹) := by
    intro hdir
    obtain ⟨_, _, _, hhi_d⟩ := inDirectThetaRange_iff.mp hdir
    rw [hdual_eq] at hhi_d
    have hq0 := quadForm_le_of_loewnerLE hhi_d (EuclideanSpace.single 0 (1 : ℝ))
    rw [quadForm_smul, quadForm_smul, quadForm_one] at hq0
    have hn1 : ‖(EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))‖ ^ 2 = 1 := by simp
    rw [hn1, mul_one, mul_one] at hq0
    linarith
  have hnot_rec : ¬ InReciprocalThetaRange 1 B := fun hrec ↦
    hnot_dir (inDirectThetaRange_pi_sq_inv_of_inReciprocalThetaRange hrec)
  refine ⟨hlam0_pos, hlam0_le_lam1, hB_pd, hB_lo, hB_hi, hnot_rec, hnot_dir, ?_⟩
  intro K hK hconc
  let Mdual := Real.pi ^ 2 • B⁻¹
  let A := thetaFactorMatrix 1 Mdual
  let b := (2 * Real.pi) • y
  have hM_lo : loewnerLE ((1 : ℝ) • 1) Mdual := by
    dsimp [Mdual]
    rw [hdual_eq]
    exact loewnerLE_smul_one (by linarith)
  have hATA : Aᵀ * A = (2 * α) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
    have h := (thetaFactorMatrix_transpose_mul_self hM_lo).1
    change Aᵀ * A = 2 • (Real.pi ^ 2 • B⁻¹ - (1 : ℝ) • 1) at h
    rw [hdual_eq, one_smul] at h
    have hsub : (1 + α) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - 1 = α • 1 := by
      rw [add_smul, one_smul, add_sub_cancel_left]
    rw [hsub, smul_smul] at h
    exact h
  let v_dir : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (fun i ↦ A i 0)
  have hv_norm_sq : ‖v_dir‖ ^ 2 = 2 * α := by
    rw [EuclideanSpace.norm_sq_eq]
    have h00 : (Aᵀ * A) 0 0 = ∑ i : Fin (m + 1), (A i 0) ^ 2 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply, sq]
    rw [hATA] at h00
    simpa [v_dir, Real.norm_eq_abs, sq_abs] using h00.symm
  have hAv : ∀ j : Fin (m + 1), ∑ i : Fin (m + 1), A i j * v_dir i =
      if j = 0 then 2 * α else 0 := fun j ↦ by
    have h0j : (Aᵀ * A) j 0 = ∑ i : Fin (m + 1), A i j * A i 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply]
    rw [hATA] at h0j
    by_cases hj : j = 0 <;> simpa [v_dir, hj] using h0j.symm
  have hb_apply : ∀ j : Fin (m + 1), b j = if j = 0 then Real.pi else 0 := fun j ↦ by
    dsimp [b, y]
    by_cases hj : j = 0
    · subst hj; simp; ring
    · simp [hj]
  let g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun t ↦
    Real.log (truncLogConcaveIntegrand A b 1 K t)
  let τ : ℝ := 1 / 10
  have hmid : (0 : EuclideanSpace ℝ (Fin (m + 1))) =
      (1 / 2 : ℝ) • (τ • v_dir) + (1 / 2 : ℝ) • ((-τ) • v_dir) := by
    ext i; simp
  have hconc_ineq := hconc.2 (Set.mem_univ (τ • v_dir)) (Set.mem_univ ((-τ) • v_dir))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [← hmid] at hconc_ineq
  -- Show `g ((-τ) • v_dir) = g (τ • v_dir)` and `g 0 < g (τ • v_dir)`
  have hphase : ∀ (s_t : ℝ) (j : Fin (m + 1)),
      phaseAngle A b (s_t • v_dir) j = if j = 0 then Real.pi + 2 * α * s_t else 0 :=
    fun s_t j ↦ by
      rw [phaseAngle_apply, hb_apply j]
      have hsum : (∑ i : Fin (m + 1), A i j * (s_t • v_dir) i) =
          s_t * ∑ i : Fin (m + 1), A i j * v_dir i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change A i j * (s_t * v_dir i) = s_t * (A i j * v_dir i)
        ring
      rw [hsum, hAv j]
      split_ifs <;> ring
  have hg_even : g ((-τ) • v_dir) = g (τ • v_dir) := by
    dsimp [g]
    congr 1
    rw [truncLogConcaveIntegrand_apply, truncLogConcaveIntegrand_apply,
      norm_smul, norm_smul, Real.norm_eq_abs (-τ), Real.norm_eq_abs τ, abs_neg,
      truncThetaIntegrandFactor_apply, truncThetaIntegrandFactor_apply]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    rw [hphase (-τ) j, hphase τ j]
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte, jacobiCosFactor_apply]
      rw [Real.cos_add, Real.cos_add, Real.cos_pi, Real.sin_pi]
      simp [Real.cos_neg]
    · simp [hj]
  obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le hK
  have hg_diff_gt : g 0 < g (τ • v_dir) := by
    have hlog_expand : ∀ s_t : ℝ,
        g (s_t • v_dir) = -α * s_t ^ 2 +
          ∑ j : Fin (m + 1), ∑ k ∈ Finset.range (1 + K'),
            Real.log (jacobiCosFactor q (phaseAngle A b (s_t • v_dir) j) k) := fun s_t ↦ by
      dsimp [g]
      rw [truncLogConcaveIntegrand_apply,
        Real.log_mul (Real.exp_pos _).ne' (truncThetaIntegrandFactor_pos A b one_pos _ _).ne',
        Real.log_exp, truncThetaIntegrandFactor_apply,
        Real.log_prod fun j _ ↦ (Finset.prod_pos fun k _ ↦
          jacobiCosFactor_pos hq_pos.le hq_lt1 _ k).ne']
      have hnorm_s : -‖s_t • v_dir‖ ^ 2 / 2 = -α * s_t ^ 2 := by
        rw [norm_smul, mul_pow, hv_norm_sq, Real.norm_eq_abs, sq_abs]
        ring
      rw [hnorm_s]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦
        Real.log_prod fun k _ ↦ (jacobiCosFactor_pos hq_pos.le hq_lt1 _ k).ne'
    have hg0_eq : g 0 = g ((0 : ℝ) • v_dir) := by rw [zero_smul]
    rw [hg0_eq, hlog_expand 0, hlog_expand τ]
    have hj_ne : ∀ j : Fin (m + 1), j ≠ 0 →
        (∑ k ∈ Finset.range (1 + K'),
            Real.log (jacobiCosFactor q (phaseAngle A b ((0 : ℝ) • v_dir) j) k)) =
          ∑ k ∈ Finset.range (1 + K'),
            Real.log (jacobiCosFactor q (phaseAngle A b (τ • v_dir) j) k) := fun j hj ↦ by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hphase 0 j, hphase τ j, ite_eq_right_iff.mpr fun h ↦ False.elim (hj h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hj h)]
    have hk_ge_0 : ∀ k : ℕ,
        Real.log (jacobiCosFactor q (phaseAngle A b ((0 : ℝ) • v_dir) 0) k) ≤
          Real.log (jacobiCosFactor q (phaseAngle A b (τ • v_dir) 0) k) := fun k ↦ by
      refine Real.log_le_log (jacobiCosFactor_pos hq_pos.le hq_lt1 _ k) ?_
      rw [hphase 0 0, hphase τ 0]
      simp only [↓reduceIte, mul_zero, add_zero, jacobiCosFactor_apply, Real.cos_pi,
        Real.cos_add, Real.sin_pi]
      have hcos : Real.cos (2 * α * τ) ≤ 1 := Real.cos_le_one _
      have hqk : 0 ≤ q ^ (2 * k + 1) := pow_nonneg hq_pos.le _
      nlinarith
    have hratio_gt := sec73_scalar_ratio_gt hq_gt_third hq_lt_25 hα_eq
    have hk0_strict : α * τ ^ 2 <
        Real.log (jacobiCosFactor q (phaseAngle A b (τ • v_dir) 0) 0) -
          Real.log (jacobiCosFactor q (phaseAngle A b ((0 : ℝ) • v_dir) 0) 0) := by
      have hp_tau : phaseAngle A b (τ • v_dir) 0 = Real.pi + 2 * α * (1 / 10 : ℝ) := by
        simpa [τ] using hphase τ 0
      have hp_0 : phaseAngle A b ((0 : ℝ) • v_dir) 0 = Real.pi := by
        simpa using hphase 0 0
      rw [hp_tau, hp_0, ← Real.log_div (jacobiCosFactor_pos hq_pos.le hq_lt1 _ 0).ne'
        (jacobiCosFactor_pos hq_pos.le hq_lt1 _ 0).ne']
      have hlog := Real.log_lt_log (Real.exp_pos (α * (1 / 10 : ℝ) ^ 2)) hratio_gt
      rwa [Real.log_exp] at hlog
    have hj0_gain : α * τ ^ 2 <
        (∑ k ∈ Finset.range (1 + K'),
            Real.log (jacobiCosFactor q (phaseAngle A b (τ • v_dir) 0) k)) -
          ∑ k ∈ Finset.range (1 + K'),
            Real.log (jacobiCosFactor q (phaseAngle A b ((0 : ℝ) • v_dir) 0) k) := by
      rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one,
        Finset.sum_range_one]
      have htail_ge : (∑ k ∈ Finset.range K',
          Real.log (jacobiCosFactor q (phaseAngle A b ((0 : ℝ) • v_dir) 0) (1 + k))) ≤
          ∑ k ∈ Finset.range K',
            Real.log (jacobiCosFactor q (phaseAngle A b (τ • v_dir) 0) (1 + k)) :=
        Finset.sum_le_sum fun k _ ↦ hk_ge_0 (1 + k)
      linarith
    have hall_j : α * τ ^ 2 <
        (∑ j : Fin (m + 1), ∑ k ∈ Finset.range (1 + K'),
            Real.log (jacobiCosFactor q (phaseAngle A b (τ • v_dir) j) k)) -
          ∑ j : Fin (m + 1), ∑ k ∈ Finset.range (1 + K'),
            Real.log (jacobiCosFactor q (phaseAngle A b ((0 : ℝ) • v_dir) j) k) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
      have hrest : (∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), ∑ k ∈ Finset.range (1 + K'),
            Real.log (jacobiCosFactor q (phaseAngle A b ((0 : ℝ) • v_dir) j) k)) =
          ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), ∑ k ∈ Finset.range (1 + K'),
            Real.log (jacobiCosFactor q (phaseAngle A b (τ • v_dir) j) k) :=
        Finset.sum_congr rfl fun j hj ↦ hj_ne j (Finset.ne_of_mem_erase hj)
      linarith
    linarith
  change (1 / 2 : ℝ) * g (τ • v_dir) + (1 / 2 : ℝ) * g ((-τ) • v_dir) ≤ g 0 at hconc_ineq
  rw [hg_even] at hconc_ineq
  linarith

/-- Non-vacuity witness for `sec73_input_missing_square_counterexample` at `n = 1`, `K = 1`. -/
theorem sec73_counterexample_witness :
    ∃ (B : Matrix (Fin 1) (Fin 1) ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      B.PosDef ∧ ¬ InReciprocalThetaRange 1 B ∧
      ¬ ConcaveOn ℝ Set.univ (fun t : EuclideanSpace ℝ (Fin 1) ↦
        Real.log (truncLogConcaveIntegrand
          (thetaFactorMatrix 1 (Real.pi ^ 2 • B⁻¹)) ((2 * Real.pi) • y) 1 1 t)) := by
  have h := sec73_input_missing_square_counterexample 0
  exact ⟨_, _, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2 1 le_rfl⟩


end

end Papers.arxiv_2208_05405
