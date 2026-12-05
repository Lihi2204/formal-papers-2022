module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Jarman, Yotam Yaniv, Deanna
   Needell, "Online Signal Recovery via Heavy Ball Kaczmarz", arXiv:2211.06391 (v1),
   https://arxiv.org/abs/2211.06391. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2211_06391.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2211_06391.MatrixExpectation
import Papers.arxiv_2211_06391.Recurrence
import Papers.arxiv_2211_06391.StepBound

/-!
# Linear Convergence in Expectation of Online Heavy Ball Kaczmarz

Proves the main theoretical convergence result (Theorem 1) and the zero-momentum online
Kaczmarz boundary case (`β = 0`) for the Online Heavy Ball Kaczmarz (`OHBK(β)`) algorithm in
Jarman, Yaniv, and Needell, *Online Signal Recovery via Heavy Ball Kaczmarz*
(`arXiv:2211.06391v1`). Isotropic measurement specializations live in
`Papers/arxiv_2211_06391/Isotropic.lean`, and the unconditional non-degenerate witness lives in
`Papers/arxiv_2211_06391/IsotropicWitness.lean`.

## Main declarations

- `Papers.arxiv_2211_06391.integral_inner_sq_div_norm_sq_bounds`: evaluates
  `𝔼[⟪φ_s, u⟫² / ‖φ_s‖²] = 𝔼[⟪u, W u⟫]` for `u` independent of `φ_s` and bounds it between
  `σ_min(W) 𝔼[‖u‖²]` and `σ_max(W) 𝔼[‖u‖²]`.
- `Papers.arxiv_2211_06391.expected_norm_sq_ohbkNoiselessIter_recurrence`: establishes the
  two-step expectation inequality `F_{t+1} ≤ a₁ F_t + a₂ F_{t-1}` for `t ≥ 1` (lines 255–256).
- `Papers.arxiv_2211_06391.ohbk_convergence_beta_zero`: boundary case `β = 0` (online randomized
  Kaczmarz without momentum), proving `𝔼[‖x_t - x*‖²] ≤ (1 - σ_min(W))^(t - 1) ‖x_0 - x*‖²`.
- `Papers.arxiv_2211_06391.ohbk_linear_convergence_explicit`: proves linear convergence in
  expectation of `OHBK(β)` for `0 < β` with the explicit Lemma 2 root `q = recurrenceRateQ a₁ a₂`
  and overshoot `δ = recurrenceDelta a₁ a₂` (`𝔼[‖x_{t+1} - x*‖²] ≤ q^t (1 + δ) ‖x_0 - x*‖²`).
- `Papers.arxiv_2211_06391.ohbk_linear_convergence_in_expectation`: proves Theorem 1
  (lines 130–139) for all `0 ≤ β`:
  `∃ δ' > 0, ∃ q' ∈ (0, 1), ∀ t, 𝔼[‖x_t - x*‖²] ≤ q'^t (1 + δ') ‖x_0 - x*‖²`.

## Source correspondence

Corresponds to `asilomarPaper.tex` (`arXiv:2211.06391v1`):
- Theorem 1 (lines 130–139) and Section 4 proof (lines 235–265):
  `integral_inner_sq_div_norm_sq_bounds`, `expected_norm_sq_ohbkNoiselessIter_recurrence`,
  `ohbk_linear_convergence_explicit`, `ohbk_linear_convergence_in_expectation`.
- Isotropic specializations (lines 141–145) live in `Papers/arxiv_2211_06391/Isotropic.lean`, and
  the joint-hypothesis witness lives in `Papers/arxiv_2211_06391/IsotropicWitness.lean`.

## Source notes

See `Papers/arxiv_2211_06391/README.md` (`## Formalization Notes`): `0 ≤ β` is included explicitly
(matching Section 1.2, line 61), and both the explicit Lemma 2 `q^t (1 + δ)` (`F_{t+1}`) and
uniform all-`t` (`F_t`) formulations are proved.
-/

public section

namespace Papers.arxiv_2211_06391

open scoped InnerProductSpace Matrix RealInnerProductSpace

private noncomputable def ohbkPrefixIter {n : ℕ} (β : ℝ)
    (x₀ xStar : EuclideanSpace ℝ (Fin n)) :
    (t : ℕ) → (Finset.range t → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)
  | 0 => fun _ ↦ x₀
  | 1 => fun _ ↦ x₀
  | k + 2 => fun p ↦
      ohbkStep β (p ⟨k + 1, Finset.mem_range.mpr (by omega)⟩)
        ⟪p ⟨k + 1, Finset.mem_range.mpr (by omega)⟩, xStar⟫_ℝ
        (ohbkPrefixIter β x₀ xStar (k + 1)
          (fun s ↦ p ⟨s.1, Finset.mem_range.mpr (by have := Finset.mem_range.mp s.2; omega)⟩))
        (ohbkPrefixIter β x₀ xStar k
          (fun s ↦ p ⟨s.1, Finset.mem_range.mpr (by have := Finset.mem_range.mp s.2; omega)⟩))

private lemma ohbkNoiselessIter_eq_prefixIter {n : ℕ} (β : ℝ)
    (x₀ xStar : EuclideanSpace ℝ (Fin n)) (φ : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ohbkNoiselessIter β x₀ xStar φ t =
      ohbkPrefixIter β x₀ xStar t (fun s : Finset.range t ↦ φ s.1) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | k
    · rfl
    · rfl
    · rw [ohbkNoiselessIter_succ_succ]
      simp only [ohbkPrefixIter]
      rw [ih (k + 1) (by omega), ih k (by omega)]

private lemma measurable_ohbkStep {n : ℕ} (β : ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))] :
    Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) ↦
      ohbkStep β q.1 ⟪q.1, xStar⟫_ℝ q.2.1 q.2.2) := by
  have hscalar : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) ↦
      (⟪q.1, q.2.1⟫_ℝ - ⟪q.1, xStar⟫_ℝ) / ‖q.1‖ ^ 2) := by
    have hnum : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) ↦ ⟪q.1, q.2.1⟫_ℝ - ⟪q.1, xStar⟫_ℝ) :=
      (continuous_inner.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).measurable.sub
        (continuous_inner.comp (continuous_fst.prodMk continuous_const)).measurable
    have hden : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) ↦ ‖q.1‖ ^ 2) :=
      ((continuous_norm.comp continuous_fst).pow 2).measurable
    exact hnum.div hden
  have hproj : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) ↦
      ((⟪q.1, q.2.1⟫_ℝ - ⟪q.1, xStar⟫_ℝ) / ‖q.1‖ ^ 2) • q.1) :=
    hscalar.smul measurable_fst
  have hmom : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) ↦ β • (q.2.1 - q.2.2)) :=
    ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)).const_smul β
  have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) ↦ ohbkStep β q.1 ⟪q.1, xStar⟫_ℝ q.2.1 q.2.2) =
      fun q ↦ (q.2.1 - ((⟪q.1, q.2.1⟫_ℝ - ⟪q.1, xStar⟫_ℝ) / ‖q.1‖ ^ 2) • q.1) +
        β • (q.2.1 - q.2.2) := by
    funext q
    rfl
  rw [heq]
  exact ((measurable_fst.comp measurable_snd).sub hproj).add hmom

private lemma measurable_ohbkPrefixIter {n : ℕ} (β : ℝ)
    (x₀ xStar : EuclideanSpace ℝ (Fin n))
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))] (t : ℕ) :
    Measurable (ohbkPrefixIter β x₀ xStar t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | k
    · exact measurable_const
    · exact measurable_const
    · simp only [ohbkPrefixIter]
      have h1 : Measurable (fun p : Finset.range (k + 2) → EuclideanSpace ℝ (Fin n) ↦
          p ⟨k + 1, Finset.mem_range.mpr (by omega)⟩) :=
        measurable_pi_apply _
      have h2 : Measurable (fun p : Finset.range (k + 2) → EuclideanSpace ℝ (Fin n) ↦
          ohbkPrefixIter β x₀ xStar (k + 1)
            (fun s ↦ p ⟨s.1, Finset.mem_range.mpr (by have := Finset.mem_range.mp s.2; omega)⟩)) :=
        (ih (k + 1) (by omega)).comp
          (measurable_pi_iff.mpr fun s ↦ measurable_pi_apply _)
      have h3 : Measurable (fun p : Finset.range (k + 2) → EuclideanSpace ℝ (Fin n) ↦
          ohbkPrefixIter β x₀ xStar k
            (fun s ↦ p ⟨s.1, Finset.mem_range.mpr (by have := Finset.mem_range.mp s.2; omega)⟩)) :=
        (ih k (by omega)).comp
          (measurable_pi_iff.mpr fun s ↦ measurable_pi_apply _)
      exact (measurable_ohbkStep β xStar).comp (h1.prodMk (h2.prodMk h3))

private lemma measurable_ohbkNoiselessIter {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    (β : ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin n))
    {φ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hφ : ∀ s, Measurable (φ s)) (t : ℕ) :
    Measurable (fun ω ↦ ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t) := by
  have heq : (fun ω ↦ ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t) =
      fun ω ↦ ohbkPrefixIter β x₀ xStar t (fun s : Finset.range t ↦ φ s.1 ω) := by
    funext ω
    exact ohbkNoiselessIter_eq_prefixIter β x₀ xStar (fun s ↦ φ s ω) t
  rw [heq]
  exact (measurable_ohbkPrefixIter β x₀ xStar t).comp
    (measurable_pi_iff.mpr fun s ↦ hφ s.1)

private lemma integrable_norm_sq_ohbkNoiselessIter {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {β : ℝ} (hβ : 0 ≤ β) (x₀ xStar : EuclideanSpace ℝ (Fin n))
    {φ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hφ : ∀ s, Measurable (φ s)) (t : ℕ) :
    MeasureTheory.Integrable
      (fun ω ↦ ‖ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar‖ ^ 2) μ := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_norm_sq_bound hβ x₀ xStar t
  have hmeas : Measurable
      (fun ω ↦ ‖ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar‖ ^ 2) :=
    (continuous_norm.measurable.comp
      ((measurable_ohbkNoiselessIter β x₀ xStar hφ t).sub measurable_const)).pow_const 2
  refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable (C * ‖x₀ - xStar‖ ^ 2) ?_
  exact Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hbound (fun s ↦ φ s ω)

private lemma integrable_coord_mul_ohbkNoiselessIter {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {β : ℝ} (hβ : 0 ≤ β) (x₀ xStar : EuclideanSpace ℝ (Fin n))
    {φ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hφ : ∀ s, Measurable (φ s)) (t : ℕ)
    (i j : Fin n) :
    MeasureTheory.Integrable
      (fun ω ↦ (ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar).ofLp i *
        (ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar).ofLp j) μ := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_norm_sq_bound hβ x₀ xStar t
  have herr_meas : Measurable
      (fun ω ↦ ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar) :=
    (measurable_ohbkNoiselessIter β x₀ xStar hφ t).sub measurable_const
  have hofLp : Measurable
      (fun ω ↦ (ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar).ofLp) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp herr_meas
  have hmeas : Measurable
      (fun ω ↦ (ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar).ofLp i *
        (ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar).ofLp j) :=
    ((measurable_pi_apply i).comp hofLp).mul ((measurable_pi_apply j).comp hofLp)
  refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable (C * ‖x₀ - xStar‖ ^ 2) ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  set u := ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar
  rw [Real.norm_eq_abs, abs_mul]
  have hi : |u.ofLp i| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  have hj : |u.ofLp j| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u j
  calc
    |u.ofLp i| * |u.ofLp j| ≤ ‖u‖ * ‖u‖ := mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
    _ = ‖u‖ ^ 2 := (sq ‖u‖).symm
    _ ≤ C * ‖x₀ - xStar‖ ^ 2 := hbound (fun s ↦ φ s ω)

private lemma indepFun_ohbkNoiselessIter_of_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω}
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    (β : ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin n))
    {φ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hφ : ∀ s, Measurable (φ s))
    (hindep : ProbabilityTheory.iIndepFun φ μ) {t m : ℕ} (htm : t ≤ m) :
    ProbabilityTheory.IndepFun
      (fun ω ↦ ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar) (φ m) μ := by
  have hdisj : Disjoint (Finset.range m) ({m} : Finset ℕ) :=
    Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
  have hfin := hindep.indepFun_finset (Finset.range m) ({m} : Finset ℕ) hdisj hφ
  let g₁ : (Finset.range m → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ ohbkPrefixIter β x₀ xStar t
      (fun s : Finset.range t ↦
        p ⟨s.1, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp s.2) htm)⟩) - xStar
  let g₂ : (({m} : Finset ℕ) → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ p ⟨m, Finset.mem_singleton_self m⟩
  have hg₁ : Measurable g₁ :=
    ((measurable_ohbkPrefixIter β x₀ xStar t).comp
      (measurable_pi_iff.mpr fun s ↦ measurable_pi_apply _)).sub measurable_const
  have hg₂ : Measurable g₂ := measurable_pi_apply _
  have hcomp := hfin.comp hg₁ hg₂
  have heq₁ : g₁ ∘ (fun ω (i : Finset.range m) ↦ φ i.1 ω) =
      fun ω ↦ ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar := by
    ext ω
    simp only [Function.comp_apply, g₁]
    rw [ohbkNoiselessIter_eq_prefixIter]
  have heq₂ : g₂ ∘ (fun ω (i : ({m} : Finset ℕ)) ↦ φ i.1 ω) = φ m := by
    ext ω
    rfl
  rwa [heq₁, heq₂] at hcomp

private lemma integrable_finset_sum_conv {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private lemma integral_finset_sum_conv {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have hfk := hf k (Finset.mem_insert_self k s)
    have hfs := integrable_finset_sum_conv s fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
    rw [MeasureTheory.integral_add hfk hfs, ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)]

/-- **Expectation of normalized squared projections (lines 237–256)**: if `u` is independent of
`φ_s`, `φ_s` has the same distribution as `φ_1`, and `n ≥ 1`, then
`𝔼[⟪φ_s, u⟫² / ‖φ_s‖²] = 𝔼[⟪u, W u⟫]` is sandwiched between `σ_min(W) 𝔼[‖u‖²]` and
`σ_max(W) 𝔼[‖u‖²]`, where `W = expectedNormalizedOuterProd μ (φ 1)`. -/
theorem integral_inner_sq_div_norm_sq_bounds {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {φ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hφ : ∀ s, Measurable (φ s))
    {s : ℕ} (hident : ProbabilityTheory.IdentDistrib (φ s) (φ 1) μ μ)
    {u : Ω → EuclideanSpace ℝ (Fin n)} (hu_meas : Measurable u)
    (hu_indep : ProbabilityTheory.IndepFun u (φ s) μ)
    (hu_norm_int : MeasureTheory.Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ)
    (hu_coord_int : ∀ i j : Fin n,
      MeasureTheory.Integrable (fun ω ↦ (u ω).ofLp i * (u ω).ofLp j) μ) :
    let W := expectedNormalizedOuterProd μ (φ 1)
    sigmaMin W * ∫ ω, ‖u ω‖ ^ 2 ∂μ ≤ ∫ ω, ⟪φ s ω, u ω⟫_ℝ ^ 2 / ‖φ s ω‖ ^ 2 ∂μ ∧
      ∫ ω, ⟪φ s ω, u ω⟫_ℝ ^ 2 / ‖φ s ω‖ ^ 2 ∂μ ≤ sigmaMax W * ∫ ω, ‖u ω‖ ^ 2 ∂μ := by
  intro W
  have hW : W.PosSemidef := expectedNormalizedOuterProd_posSemidef (hφ 1)
  have hofLp : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable
  have hterm_eq : ∀ i j : Fin n,
      ∫ ω, ((u ω).ofLp i * (u ω).ofLp j) *
        ((φ s ω).ofLp i * (φ s ω).ofLp j / ‖φ s ω‖ ^ 2) ∂μ =
      (∫ ω, (u ω).ofLp i * (u ω).ofLp j ∂μ) * W i j := by
    intro i j
    let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ v.ofLp i * v.ofLp j
    let f₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ v.ofLp i * v.ofLp j / ‖v‖ ^ 2
    have hf₁ : Measurable f₁ :=
      ((measurable_pi_apply i).comp hofLp).mul ((measurable_pi_apply j).comp hofLp)
    have hf₂ : Measurable f₂ :=
      (((measurable_pi_apply i).comp hofLp).mul ((measurable_pi_apply j).comp hofLp)).div
        (continuous_norm.measurable.pow_const 2)
    have hind_ij : ProbabilityTheory.IndepFun (f₁ ∘ u) (f₂ ∘ φ s) μ :=
      hu_indep.comp hf₁ hf₂
    have hmul := hind_ij.integral_fun_mul_eq_mul_integral
      (hf₁.comp hu_meas).aestronglyMeasurable (hf₂.comp (hφ s)).aestronglyMeasurable
    have hid_ij : (∫ ω, f₂ (φ s ω) ∂μ) = W i j := by
      have hid := (hident.comp hf₂).integral_eq
      simpa [W, expectedNormalizedOuterProd_apply, f₂] using hid
    simpa only [Function.comp_apply, f₁, f₂, hid_ij] using hmul
  have hterm_int : ∀ i j : Fin n,
      MeasureTheory.Integrable (fun ω ↦ ((u ω).ofLp i * (u ω).ofLp j) *
        ((φ s ω).ofLp i * (φ s ω).ofLp j / ‖φ s ω‖ ^ 2)) μ := by
    intro i j
    have hmeas : Measurable (fun ω ↦ ((u ω).ofLp i * (u ω).ofLp j) *
        ((φ s ω).ofLp i * (φ s ω).ofLp j / ‖φ s ω‖ ^ 2)) :=
      (((measurable_pi_apply i).comp (hofLp.comp hu_meas)).mul
        ((measurable_pi_apply j).comp (hofLp.comp hu_meas))).mul
        ((((measurable_pi_apply i).comp (hofLp.comp (hφ s))).mul
          ((measurable_pi_apply j).comp (hofLp.comp (hφ s)))).div
          ((continuous_norm.measurable.comp (hφ s)).pow_const 2))
    refine (hu_coord_int i j).norm.mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have h1 := abs_normalizedOuterProd_entry_le_one (φ s ω) i j
    calc
      |(u ω).ofLp i * (u ω).ofLp j| * |(φ s ω).ofLp i * (φ s ω).ofLp j / ‖φ s ω‖ ^ 2| ≤
          |(u ω).ofLp i * (u ω).ofLp j| * 1 :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |(u ω).ofLp i * (u ω).ofLp j| := mul_one _
  have hquad_pt : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪v, Matrix.toEuclideanLin W v⟫_ℝ =
        ∑ i : Fin n, ∑ j : Fin n, (v.ofLp i * v.ofLp j) * W i j := by
    intro v
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad_int : MeasureTheory.Integrable (fun ω ↦ ⟪u ω, Matrix.toEuclideanLin W (u ω)⟫_ℝ) μ := by
    have heq : (fun ω ↦ ⟪u ω, Matrix.toEuclideanLin W (u ω)⟫_ℝ) =
        fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, ((u ω).ofLp i * (u ω).ofLp j) * W i j :=
      funext fun ω ↦ hquad_pt (u ω)
    rw [heq]
    refine integrable_finset_sum_conv Finset.univ fun i _ ↦ ?_
    refine integrable_finset_sum_conv Finset.univ fun j _ ↦ ?_
    exact (hu_coord_int i j).mul_const (W i j)
  have hexp_eq : ∫ ω, ⟪φ s ω, u ω⟫_ℝ ^ 2 / ‖φ s ω‖ ^ 2 ∂μ =
      ∫ ω, ⟪u ω, Matrix.toEuclideanLin W (u ω)⟫_ℝ ∂μ := by
    have hpt : (fun ω ↦ ⟪φ s ω, u ω⟫_ℝ ^ 2 / ‖φ s ω‖ ^ 2) =
        fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, ((u ω).ofLp i * (u ω).ofLp j) *
          ((φ s ω).ofLp i * (φ s ω).ofLp j / ‖φ s ω‖ ^ 2) := by
      ext ω
      have hinner : ⟪φ s ω, u ω⟫_ℝ = ∑ i : Fin n, (u ω).ofLp i * (φ s ω).ofLp i := by
        simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [hinner, sq, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt, integral_finset_sum_conv Finset.univ
      (fun i _ ↦ integrable_finset_sum_conv Finset.univ fun j _ ↦ hterm_int i j)]
    have hquad_expand : ∫ ω, ⟪u ω, Matrix.toEuclideanLin W (u ω)⟫_ℝ ∂μ =
        ∑ i : Fin n, ∑ j : Fin n, (∫ ω, (u ω).ofLp i * (u ω).ofLp j ∂μ) * W i j := by
      have heq : (fun ω ↦ ⟪u ω, Matrix.toEuclideanLin W (u ω)⟫_ℝ) =
          fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, ((u ω).ofLp i * (u ω).ofLp j) * W i j :=
        funext fun ω ↦ hquad_pt (u ω)
      rw [heq, integral_finset_sum_conv Finset.univ
        (fun i _ ↦ integrable_finset_sum_conv Finset.univ fun j _ ↦
          (hu_coord_int i j).mul_const (W i j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finset_sum_conv Finset.univ
        (fun j _ ↦ (hu_coord_int i j).mul_const (W i j))]
      refine Finset.sum_congr rfl fun j _ ↦ MeasureTheory.integral_mul_const _ _
    rw [hquad_expand]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_conv Finset.univ (fun j _ ↦ hterm_int i j)]
    exact Finset.sum_congr rfl fun j _ ↦ hterm_eq i j
  rw [hexp_eq]
  refine ⟨?_, ?_⟩
  · calc
      sigmaMin W * ∫ ω, ‖u ω‖ ^ 2 ∂μ = ∫ ω, sigmaMin W * ‖u ω‖ ^ 2 ∂μ :=
        (MeasureTheory.integral_const_mul _ _).symm
      _ ≤ ∫ ω, ⟪u ω, Matrix.toEuclideanLin W (u ω)⟫_ℝ ∂μ :=
        MeasureTheory.integral_mono (hu_norm_int.const_mul _) hquad_int
          fun ω ↦ sigmaMin_mul_norm_sq_le_inner hW (u ω)
  · calc
      ∫ ω, ⟪u ω, Matrix.toEuclideanLin W (u ω)⟫_ℝ ∂μ ≤
          ∫ ω, sigmaMax W * ‖u ω‖ ^ 2 ∂μ :=
        MeasureTheory.integral_mono hquad_int (hu_norm_int.const_mul _)
          fun ω ↦ inner_le_sigmaMax_mul_norm_sq hW (u ω)
      _ = sigmaMax W * ∫ ω, ‖u ω‖ ^ 2 ∂μ :=
        MeasureTheory.integral_const_mul _ _

/-- **Two-step expectation recurrence (lines 255–256)**: for `0 ≤ β`, `n ≥ 1`, and i.i.d.
measurable measurements `{φ_t}_{t ≥ 1}`, the expected squared error
`F_t = 𝔼[‖x_t - x*‖²]` satisfies `F_{t+1} ≤ a₁ F_t + a₂ F_{t-1}` for all `t ≥ 1`, where
`a₁ = 1 + 2β² + 3β - (1 + β) σ_min(W)` and `a₂ = 2β² + β + β σ_max(W)`. -/
theorem expected_norm_sq_ohbkNoiselessIter_recurrence {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {β : ℝ} (hβ : 0 ≤ β) (x₀ xStar : EuclideanSpace ℝ (Fin n))
    {φ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hφ : ∀ s, Measurable (φ s))
    (hindep : ProbabilityTheory.iIndepFun φ μ)
    (hident : ∀ s ≥ 1, ProbabilityTheory.IdentDistrib (φ s) (φ 1) μ μ)
    {t : ℕ} (ht : 1 ≤ t) :
    let W := expectedNormalizedOuterProd μ (φ 1)
    let a₁ := 1 + 2 * β ^ 2 + 3 * β - (1 + β) * sigmaMin W
    let a₂ := 2 * β ^ 2 + β + β * sigmaMax W
    (∫ ω, ‖ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) (t + 1) - xStar‖ ^ 2 ∂μ) ≤
      a₁ * (∫ ω, ‖ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar‖ ^ 2 ∂μ) +
        a₂ * (∫ ω, ‖ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) (t - 1) - xStar‖ ^ 2 ∂μ) := by
  intro W a₁ a₂
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp ht)
  simp only [Nat.succ_sub_one]
  set e₁ : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) (k + 1) - xStar
  set e₀ : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) k - xStar
  have he₁_meas : Measurable e₁ :=
    (measurable_ohbkNoiselessIter β x₀ xStar hφ (k + 1)).sub measurable_const
  have he₀_meas : Measurable e₀ :=
    (measurable_ohbkNoiselessIter β x₀ xStar hφ k).sub measurable_const
  have he₁_int : MeasureTheory.Integrable (fun ω ↦ ‖e₁ ω‖ ^ 2) μ :=
    integrable_norm_sq_ohbkNoiselessIter hβ x₀ xStar hφ (k + 1)
  have he₀_int : MeasureTheory.Integrable (fun ω ↦ ‖e₀ ω‖ ^ 2) μ :=
    integrable_norm_sq_ohbkNoiselessIter hβ x₀ xStar hφ k
  have he₂_int : MeasureTheory.Integrable
      (fun ω ↦ ‖ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) (k + 2) - xStar‖ ^ 2) μ :=
    integrable_norm_sq_ohbkNoiselessIter hβ x₀ xStar hφ (k + 2)
  have hp₁_int : MeasureTheory.Integrable
      (fun ω ↦ ⟪φ (k + 1) ω, e₁ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2) μ := by
    have hmeas : Measurable (fun ω ↦ ⟪φ (k + 1) ω, e₁ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2) :=
      ((continuous_inner.measurable.comp ((hφ (k + 1)).prodMk he₁_meas)).pow_const 2).div
        ((continuous_norm.measurable.comp (hφ (k + 1))).pow_const 2)
    refine he₁_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    by_cases hφ0 : φ (k + 1) ω = 0
    · simp [hφ0]
    · have hpos : 0 < ‖φ (k + 1) ω‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ0)
      rw [div_le_iff₀ hpos]
      have hcs : |⟪φ (k + 1) ω, e₁ ω⟫_ℝ| ≤ ‖φ (k + 1) ω‖ * ‖e₁ ω‖ :=
        abs_real_inner_le_norm _ _
      calc
        ⟪φ (k + 1) ω, e₁ ω⟫_ℝ ^ 2 = |⟪φ (k + 1) ω, e₁ ω⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖φ (k + 1) ω‖ * ‖e₁ ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = ‖e₁ ω‖ ^ 2 * ‖φ (k + 1) ω‖ ^ 2 := by ring
  have hp₀_int : MeasureTheory.Integrable
      (fun ω ↦ ⟪φ (k + 1) ω, e₀ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2) μ := by
    have hmeas : Measurable (fun ω ↦ ⟪φ (k + 1) ω, e₀ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2) :=
      ((continuous_inner.measurable.comp ((hφ (k + 1)).prodMk he₀_meas)).pow_const 2).div
        ((continuous_norm.measurable.comp (hφ (k + 1))).pow_const 2)
    refine he₀_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    by_cases hφ0 : φ (k + 1) ω = 0
    · simp [hφ0]
    · have hpos : 0 < ‖φ (k + 1) ω‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ0)
      rw [div_le_iff₀ hpos]
      have hcs : |⟪φ (k + 1) ω, e₀ ω⟫_ℝ| ≤ ‖φ (k + 1) ω‖ * ‖e₀ ω‖ :=
        abs_real_inner_le_norm _ _
      calc
        ⟪φ (k + 1) ω, e₀ ω⟫_ℝ ^ 2 = |⟪φ (k + 1) ω, e₀ ω⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖φ (k + 1) ω‖ * ‖e₀ ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = ‖e₀ ω‖ ^ 2 * ‖φ (k + 1) ω‖ ^ 2 := by ring
  have hid_k1 : ProbabilityTheory.IdentDistrib (φ (k + 1)) (φ 1) μ μ :=
    hident (k + 1) (Nat.le_add_left 1 k)
  have hb₁ := (integral_inner_sq_div_norm_sq_bounds hφ hid_k1 he₁_meas
    (indepFun_ohbkNoiselessIter_of_le β x₀ xStar hφ hindep le_rfl) he₁_int
    (integrable_coord_mul_ohbkNoiselessIter hβ x₀ xStar hφ (k + 1))).1
  have hb₀ := (integral_inner_sq_div_norm_sq_bounds hφ hid_k1 he₀_meas
    (indepFun_ohbkNoiselessIter_of_le β x₀ xStar hφ hindep (Nat.le_succ k)) he₀_int
    (integrable_coord_mul_ohbkNoiselessIter hβ x₀ xStar hφ k)).2
  have hrhs_int : MeasureTheory.Integrable
      (fun ω ↦ (1 + 2 * β ^ 2 + 3 * β) * ‖e₁ ω‖ ^ 2 + (2 * β ^ 2 + β) * ‖e₀ ω‖ ^ 2 -
        (β + 1) * (⟪φ (k + 1) ω, e₁ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2) +
        β * (⟪φ (k + 1) ω, e₀ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2)) μ :=
    (((he₁_int.const_mul _).add (he₀_int.const_mul _)).sub (hp₁_int.const_mul _)).add
      (hp₀_int.const_mul _)
  have hint_mono :
      (∫ ω, ‖ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) (k + 2) - xStar‖ ^ 2 ∂μ) ≤
      ∫ ω, ((1 + 2 * β ^ 2 + 3 * β) * ‖e₁ ω‖ ^ 2 + (2 * β ^ 2 + β) * ‖e₀ ω‖ ^ 2 -
        (β + 1) * (⟪φ (k + 1) ω, e₁ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2) +
        β * (⟪φ (k + 1) ω, e₀ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2)) ∂μ := by
    refine MeasureTheory.integral_mono he₂_int hrhs_int fun ω ↦ ?_
    rw [ohbkNoiselessIter_succ_succ]
    exact norm_sq_ohbkStep_sub_le hβ (φ (k + 1) ω)
      (ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) (k + 1))
      (ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) k) xStar
  have hint_lin :
      (∫ ω, ((1 + 2 * β ^ 2 + 3 * β) * ‖e₁ ω‖ ^ 2 + (2 * β ^ 2 + β) * ‖e₀ ω‖ ^ 2 -
        (β + 1) * (⟪φ (k + 1) ω, e₁ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2) +
        β * (⟪φ (k + 1) ω, e₀ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2)) ∂μ) =
      (1 + 2 * β ^ 2 + 3 * β) * (∫ ω, ‖e₁ ω‖ ^ 2 ∂μ) +
        (2 * β ^ 2 + β) * (∫ ω, ‖e₀ ω‖ ^ 2 ∂μ) -
        (β + 1) * (∫ ω, ⟪φ (k + 1) ω, e₁ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2 ∂μ) +
        β * (∫ ω, ⟪φ (k + 1) ω, e₀ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2 ∂μ) := by
    calc
      (∫ ω, ((1 + 2 * β ^ 2 + 3 * β) * ‖e₁ ω‖ ^ 2 + (2 * β ^ 2 + β) * ‖e₀ ω‖ ^ 2 -
          (β + 1) * (⟪φ (k + 1) ω, e₁ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2) +
          β * (⟪φ (k + 1) ω, e₀ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2)) ∂μ) =
        (∫ ω, ((1 + 2 * β ^ 2 + 3 * β) * ‖e₁ ω‖ ^ 2 + (2 * β ^ 2 + β) * ‖e₀ ω‖ ^ 2 -
          (β + 1) * (⟪φ (k + 1) ω, e₁ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2)) ∂μ) +
          (∫ ω, β * (⟪φ (k + 1) ω, e₀ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2) ∂μ) :=
        MeasureTheory.integral_add
          (((he₁_int.const_mul _).add (he₀_int.const_mul _)).sub (hp₁_int.const_mul _))
          (hp₀_int.const_mul _)
      _ = (∫ ω, ((1 + 2 * β ^ 2 + 3 * β) * ‖e₁ ω‖ ^ 2 + (2 * β ^ 2 + β) * ‖e₀ ω‖ ^ 2) ∂μ) -
          (∫ ω, (β + 1) * (⟪φ (k + 1) ω, e₁ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2) ∂μ) +
          (∫ ω, β * (⟪φ (k + 1) ω, e₀ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2) ∂μ) := by
        congr 1
        exact MeasureTheory.integral_sub
          ((he₁_int.const_mul _).add (he₀_int.const_mul _)) (hp₁_int.const_mul _)
      _ = (∫ ω, (1 + 2 * β ^ 2 + 3 * β) * ‖e₁ ω‖ ^ 2 ∂μ) +
          (∫ ω, (2 * β ^ 2 + β) * ‖e₀ ω‖ ^ 2 ∂μ) -
          (∫ ω, (β + 1) * (⟪φ (k + 1) ω, e₁ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2) ∂μ) +
          (∫ ω, β * (⟪φ (k + 1) ω, e₀ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2) ∂μ) := by
        congr 1
        congr 1
        exact MeasureTheory.integral_add (he₁_int.const_mul _) (he₀_int.const_mul _)
      _ = (1 + 2 * β ^ 2 + 3 * β) * (∫ ω, ‖e₁ ω‖ ^ 2 ∂μ) +
          (2 * β ^ 2 + β) * (∫ ω, ‖e₀ ω‖ ^ 2 ∂μ) -
          (β + 1) * (∫ ω, ⟪φ (k + 1) ω, e₁ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2 ∂μ) +
          β * (∫ ω, ⟪φ (k + 1) ω, e₀ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2 ∂μ) := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hβ1 : 0 ≤ β + 1 := by linarith
  have h1 : (β + 1) * (sigmaMin W * ∫ ω, ‖e₁ ω‖ ^ 2 ∂μ) ≤
      (β + 1) * ∫ ω, ⟪φ (k + 1) ω, e₁ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2 ∂μ :=
    mul_le_mul_of_nonneg_left hb₁ hβ1
  have h2 : β * ∫ ω, ⟪φ (k + 1) ω, e₀ ω⟫_ℝ ^ 2 / ‖φ (k + 1) ω‖ ^ 2 ∂μ ≤
      β * (sigmaMax W * ∫ ω, ‖e₀ ω‖ ^ 2 ∂μ) :=
    mul_le_mul_of_nonneg_left hb₀ hβ
  dsimp only [a₁, a₂, W]
  linarith

private lemma sigmaMin_expectedNormalizedOuterProd_le_one {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {φ : Ω → EuclideanSpace ℝ (Fin n)} (hφ : Measurable φ) :
    sigmaMin (expectedNormalizedOuterProd μ φ) ≤ 1 := by
  set W := expectedNormalizedOuterProd μ φ
  have hW : W.PosSemidef := expectedNormalizedOuterProd_posSemidef hφ
  let e₀ : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (1 : ℝ)
  have hbasis := sigmaMin_mul_norm_sq_le_inner hW e₀
  have hnorm : ‖e₀‖ = 1 := by simp [e₀]
  have hdiag : ⟪e₀, Matrix.toEuclideanLin W e₀⟫_ℝ =
      W ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ := by
    simp [e₀, EuclideanSpace.inner_single_left, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hle1 :
      W ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ ≤ 1 := by
    dsimp only [W]
    rw [expectedNormalizedOuterProd_apply]
    calc
      ∫ ω, (φ ω).ofLp ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ *
          (φ ω).ofLp ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ / ‖φ ω‖ ^ 2 ∂μ ≤
        ∫ _ω : Ω, (1 : ℝ) ∂μ := by
          refine MeasureTheory.integral_mono
            (integrable_normalizedOuterProd_entry hφ _ _)
            (MeasureTheory.integrable_const 1) fun ω ↦ ?_
          exact le_trans (le_abs_self _) (abs_normalizedOuterProd_entry_le_one (φ ω) _ _)
      _ = 1 := by simp
  simp only [hnorm, one_pow, mul_one, hdiag] at hbasis
  linarith

/-- **Boundary case `β = 0` (online randomized Kaczmarz without momentum)**:
when `β = 0`, the expected squared error decays geometrically at rate `1 - σ_min(W)` for all
`t : ℕ`. -/
theorem ohbk_convergence_beta_zero {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    (x₀ xStar : EuclideanSpace ℝ (Fin n))
    {φ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hφ : ∀ s, Measurable (φ s))
    (hindep : ProbabilityTheory.iIndepFun φ μ)
    (hident : ∀ s ≥ 1, ProbabilityTheory.IdentDistrib (φ s) (φ 1) μ μ) (t : ℕ) :
    let W := expectedNormalizedOuterProd μ (φ 1)
    (∫ ω, ‖ohbkNoiselessIter 0 x₀ xStar (fun s ↦ φ s ω) t - xStar‖ ^ 2 ∂μ) ≤
      (1 - sigmaMin W) ^ (t - 1) * ‖x₀ - xStar‖ ^ 2 := by
  intro W
  have h1s : 0 ≤ 1 - sigmaMin W :=
    sub_nonneg.mpr (sigmaMin_expectedNormalizedOuterProd_le_one (hφ 1))
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | k
    · simp
    · simp only [Nat.zero_add, Nat.sub_self, ohbkNoiselessIter_one, pow_zero, one_mul,
        MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul, le_refl]
    · have hrec :=
        expected_norm_sq_ohbkNoiselessIter_recurrence (le_refl 0) x₀ xStar hφ hindep hident
          (Nat.le_add_left 1 k)
      dsimp only [W] at hrec ⊢
      have hsimp :
          1 + 2 * (0 : ℝ) ^ 2 + 3 * 0 -
            (1 + 0) * sigmaMin (expectedNormalizedOuterProd μ (φ 1)) =
          1 - sigmaMin (expectedNormalizedOuterProd μ (φ 1)) := by ring
      have hsimp2 :
          2 * (0 : ℝ) ^ 2 + 0 + 0 * sigmaMax (expectedNormalizedOuterProd μ (φ 1)) = 0 := by
        ring
      rw [hsimp, hsimp2, zero_mul, add_zero] at hrec
      have ih1 := ih (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at ih1 ⊢
      calc
        (∫ ω, ‖ohbkNoiselessIter 0 x₀ xStar (fun s ↦ φ s ω) (k + 2) - xStar‖ ^ 2 ∂μ) ≤
            (1 - sigmaMin (expectedNormalizedOuterProd μ (φ 1))) *
              (∫ ω, ‖ohbkNoiselessIter 0 x₀ xStar (fun s ↦ φ s ω) (k + 1) - xStar‖ ^ 2 ∂μ) :=
          hrec
        _ ≤ (1 - sigmaMin (expectedNormalizedOuterProd μ (φ 1))) *
              ((1 - sigmaMin (expectedNormalizedOuterProd μ (φ 1))) ^ k *
                ‖x₀ - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih1 h1s
        _ = (1 - sigmaMin (expectedNormalizedOuterProd μ (φ 1))) ^ (k + 1) *
              ‖x₀ - xStar‖ ^ 2 := by ring

/-- **Explicit Lemma 2 rate for `0 < β` (Section 4, lines 259–264)**:
for `0 < β` satisfying `4β + 4β² - (1 + β) σ_min(W) + β σ_max(W) < 0`, the explicit rate
`q = recurrenceRateQ a₁ a₂ ∈ (0, 1)` and overshoot `δ = recurrenceDelta a₁ a₂ > 0` satisfy
`𝔼[‖x_{t+1} - x*‖²] ≤ q^t (1 + δ) ‖x_0 - x*‖²` for every `t : ℕ`. -/
theorem ohbk_linear_convergence_explicit {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {β : ℝ} (hβ : 0 < β) (x₀ xStar : EuclideanSpace ℝ (Fin n))
    {φ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hφ : ∀ s, Measurable (φ s))
    (hindep : ProbabilityTheory.iIndepFun φ μ)
    (hident : ∀ s ≥ 1, ProbabilityTheory.IdentDistrib (φ s) (φ 1) μ μ)
    (hcond : ohbkConvergenceCond β
      (sigmaMin (expectedNormalizedOuterProd μ (φ 1)))
      (sigmaMax (expectedNormalizedOuterProd μ (φ 1)))) :
    let W := expectedNormalizedOuterProd μ (φ 1)
    let a₁ := 1 + 2 * β ^ 2 + 3 * β - (1 + β) * sigmaMin W
    let a₂ := 2 * β ^ 2 + β + β * sigmaMax W
    let q := recurrenceRateQ a₁ a₂
    let δ := recurrenceDelta a₁ a₂
    0 < q ∧ q < 1 ∧ 0 < δ ∧
      ∀ t : ℕ,
        (∫ ω, ‖ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) (t + 1) - xStar‖ ^ 2 ∂μ) ≤
          q ^ t * (1 + δ) * ‖x₀ - xStar‖ ^ 2 := by
  intro W a₁ a₂ q δ
  have hsMax_nonneg : 0 ≤ sigmaMax W :=
    (sigmaMin_nonneg W).trans (sigmaMin_le_sigmaMax W)
  have ha₂_pos : 0 < a₂ := by
    dsimp only [a₂]
    nlinarith
  have hsum_lt_one : a₁ + a₂ < 1 := by
    rw [ohbkConvergenceCond_iff] at hcond
    dsimp only [a₁, a₂, W] at hcond ⊢
    linarith
  let F : ℕ → ℝ :=
    fun t ↦ ∫ ω, ‖ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar‖ ^ 2 ∂μ
  have hF_nonneg : ∀ t : ℕ, 0 ≤ F t :=
    fun t ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hF_init : F 0 = F 1 := by simp [F]
  have hF0 : F 0 = ‖x₀ - xStar‖ ^ 2 := by simp [F]
  have hF_rec : ∀ t : ℕ, 1 ≤ t → F (t + 1) ≤ a₁ * F t + a₂ * F (t - 1) :=
    fun t ht ↦ expected_norm_sq_ohbkNoiselessIter_recurrence hβ.le x₀ xStar hφ hindep hident ht
  refine ⟨recurrenceRateQ_pos ha₂_pos, recurrenceRateQ_lt_one ha₂_pos hsum_lt_one,
    recurrenceDelta_pos ha₂_pos, fun t ↦ ?_⟩
  have hb := second_order_recurrence_bound ha₂_pos hsum_lt_one hF_nonneg hF_init hF_rec t
  simpa only [F, hF0, q, δ] using hb

/-- **Linear Convergence in Expectation of `OHBK(β)` (Theorem 1)**:
for independent identically distributed measurement vectors `{φ_t}_{t ≥ 1}` in `ℝⁿ` (`n ≥ 1`) with
expected normalized outer-product matrix `W = 𝔼[φ_1 φ_1ᵀ / ‖φ_1‖²]`, if `0 ≤ β` satisfies
`4β + 4β² - (1 + β) σ_min(W) + β σ_max(W) < 0`, then there exist `δ' > 0` and `q' ∈ (0, 1)` such
that `𝔼[‖x_t - x*‖²] ≤ q'^t (1 + δ') ‖x_0 - x*‖²` holds for every `t : ℕ`. -/
theorem ohbk_linear_convergence_in_expectation {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {β : ℝ} (hβ : 0 ≤ β) (x₀ xStar : EuclideanSpace ℝ (Fin n))
    {φ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hφ : ∀ s, Measurable (φ s))
    (hindep : ProbabilityTheory.iIndepFun φ μ)
    (hident : ∀ s ≥ 1, ProbabilityTheory.IdentDistrib (φ s) (φ 1) μ μ)
    (hcond : ohbkConvergenceCond β
      (sigmaMin (expectedNormalizedOuterProd μ (φ 1)))
      (sigmaMax (expectedNormalizedOuterProd μ (φ 1)))) :
    ∃ δ' > 0, ∃ q' ∈ Set.Ioo (0 : ℝ) 1,
      ∀ t : ℕ,
        (∫ ω, ‖ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) t - xStar‖ ^ 2 ∂μ) ≤
          q' ^ t * (1 + δ') * ‖x₀ - xStar‖ ^ 2 := by
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · set W := expectedNormalizedOuterProd μ (φ 1)
    have hsMin_pos : 0 < sigmaMin W := by
      rw [ohbkConvergenceCond_iff] at hcond
      dsimp only [W] at hcond ⊢
      linarith
    have hsMin_le_one : sigmaMin W ≤ 1 :=
      sigmaMin_expectedNormalizedOuterProd_le_one (hφ 1)
    by_cases hs1 : sigmaMin W < 1
    · set q' := 1 - sigmaMin W
      have hq'0 : 0 < q' := sub_pos.mpr hs1
      have hq'1 : q' < 1 := sub_lt_self 1 hsMin_pos
      refine ⟨1 / q' - 1, sub_pos.mpr ((one_lt_div hq'0).mpr hq'1), q', ⟨hq'0, hq'1⟩, fun t ↦ ?_⟩
      have h1d : 1 + (1 / q' - 1) = 1 / q' := by ring
      rw [h1d]
      rcases t with _ | k
      · simp only [pow_zero, one_mul, ohbkNoiselessIter_zero, MeasureTheory.integral_const,
          MeasureTheory.probReal_univ, one_smul]
        have hge1 : 1 ≤ 1 / q' := (one_le_div hq'0).mpr hq'1.le
        nlinarith [sq_nonneg ‖x₀ - xStar‖]
      · have hb := ohbk_convergence_beta_zero x₀ xStar hφ hindep hident (k + 1)
        simp only [Nat.add_sub_cancel] at hb
        have hpow : q' ^ (k + 1) * (1 / q') = q' ^ k := by
          rw [pow_succ]
          field_simp [hq'0.ne']
        calc
          (∫ ω, ‖ohbkNoiselessIter 0 x₀ xStar (fun s ↦ φ s ω) (k + 1) - xStar‖ ^ 2 ∂μ) ≤
              q' ^ k * ‖x₀ - xStar‖ ^ 2 := hb
          _ = q' ^ (k + 1) * (1 / q') * ‖x₀ - xStar‖ ^ 2 := by rw [hpow]
    · have hsMin_eq : sigmaMin W = 1 := le_antisymm hsMin_le_one (not_lt.mp hs1)
      refine ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun t ↦ ?_⟩
      rcases t with _ | k
      · simp only [pow_zero, one_mul, ohbkNoiselessIter_zero, MeasureTheory.integral_const,
          MeasureTheory.probReal_univ, one_smul]
        nlinarith [sq_nonneg ‖x₀ - xStar‖]
      · have hb := ohbk_convergence_beta_zero x₀ xStar hφ hindep hident (k + 1)
        simp only [Nat.add_sub_cancel] at hb
        dsimp only [W] at hsMin_eq
        rw [hsMin_eq, sub_self] at hb
        have hnonneg : (0 : ℝ) ^ k * ‖x₀ - xStar‖ ^ 2 ≤
            (1 / 2 : ℝ) ^ (k + 1) * (1 + 1) * ‖x₀ - xStar‖ ^ 2 := by
          have h1 : (0 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (k + 1) * (1 + 1) := by
            rcases k with _ | m
            · norm_num
            · rw [zero_pow (Nat.succ_ne_zero m)]
              positivity
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        exact hb.trans hnonneg
  · obtain ⟨hq0, hq1, hδ0, hbound⟩ :=
      ohbk_linear_convergence_explicit hβ_pos x₀ xStar hφ hindep hident hcond
    set W := expectedNormalizedOuterProd μ (φ 1)
    set a₁ := 1 + 2 * β ^ 2 + 3 * β - (1 + β) * sigmaMin W
    set a₂ := 2 * β ^ 2 + β + β * sigmaMax W
    set q := recurrenceRateQ a₁ a₂
    set δ := recurrenceDelta a₁ a₂
    refine ⟨(1 + δ) / q - 1, sub_pos.mpr ((one_lt_div hq0).mpr (by linarith)),
      q, ⟨hq0, hq1⟩, fun t ↦ ?_⟩
    have h1d : 1 + ((1 + δ) / q - 1) = (1 + δ) / q := by ring
    rw [h1d]
    rcases t with _ | k
    · simp only [pow_zero, one_mul, ohbkNoiselessIter_zero, MeasureTheory.integral_const,
        MeasureTheory.probReal_univ, one_smul]
      have hge1 : 1 ≤ (1 + δ) / q := (one_le_div hq0).mpr (by linarith)
      nlinarith [sq_nonneg ‖x₀ - xStar‖]
    · have hpow : q ^ (k + 1) * ((1 + δ) / q) = q ^ k * (1 + δ) := by
        rw [pow_succ]
        field_simp [hq0.ne']
      calc
        (∫ ω, ‖ohbkNoiselessIter β x₀ xStar (fun s ↦ φ s ω) (k + 1) - xStar‖ ^ 2 ∂μ) ≤
            q ^ k * (1 + δ) * ‖x₀ - xStar‖ ^ 2 := hbound k
        _ = q ^ (k + 1) * ((1 + δ) / q) * ‖x₀ - xStar‖ ^ 2 := by rw [hpow]

end Papers.arxiv_2211_06391
