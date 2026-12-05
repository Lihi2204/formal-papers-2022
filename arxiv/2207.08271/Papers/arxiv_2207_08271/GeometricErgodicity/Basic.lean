module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charly Andral, Randal Douc, Hugo Marival,
   Christian P. Robert, "The importance Markov chain", arXiv:2207.08271,
   https://arxiv.org/abs/2207.08271, DOI: https://doi.org/10.1016/j.spa.2024.104316. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.KendallErgodicity
public import PaperLib.Probability.Moments.IntegerVariance
public import Papers.arxiv_2207_08271.ExtendedChain

/-!
# Small-Set Lifting, Replica Exponential Moments, and Accessibility for the Importance Markov Chain

Formalization of the small-set minorization lift, uniform exponential replica-moment condition
(`(H3)`), mean-preserving three-point replica perturbation, and accessibility lifting in Section 5.2
and Appendix A.4.1 of Charly Andral, Randal Douc, Hugo Marival, and Christian P. Robert,
*The Importance Markov Chain* (`arxiv2_main.tex`, lines 828–895 and
1628–1683):
1. Small-set minorization lift from the instrumental kernel `Q` on `imcAcceptSet R₀ η` to the
   extended kernel `imcKernel Q R₀` on `imcAcceptSet R₀ η ×ˢ {0}` via `imcSmallMeasure` and
   `imcNormSmallMeasure`.
2. Uniform exponential replica-moment predicate `HasUniformExpRepMoment` (`(H3)`), sufficient
   conditions for `shiftedBernoulliNatKernel` and `mhGeomRepKernel`, and the mean-preserving
   three-point mass-transfer operator `perturbRepMeasure`.
3. Kernel accessibility `IsAccessibleSet` and lifting from `Q` to `rejectionSubKernel`,
   `imcAcceptKernel`, and `imcKernel`, together with `[Nontrivial]` `Bool` witnesses.

## Main declarations

* `Papers.«arxiv-2207.08271».imcSmallMeasure`, `Papers.«arxiv-2207.08271».imcNormSmallMeasure`,
  `Papers.«arxiv-2207.08271».smul_imcSmallMeasure_le_imcKernel_zero`,
  `Papers.«arxiv-2207.08271».isProbabilityMeasure_imcNormSmallMeasure`,
  `Papers.«arxiv-2207.08271».isSmallSetDoeblinMinorized_imcKernel_imcNormSmallMeasure`,
  `Papers.«arxiv-2207.08271».imcNormSmallMeasure_prod_zero_pos`,
  `Papers.«arxiv-2207.08271».isSmallSetDoeblinMinorized_and_pos_imcNormSmallMeasure`.
* `Papers.«arxiv-2207.08271».HasUniformExpRepMoment`,
  `Papers.«arxiv-2207.08271».hasUniformExpRepMoment_shiftedBernoulliNatKernel`,
  `Papers.«arxiv-2207.08271».lintegral_pow_mhGeomRepKernel_le`,
  `Papers.«arxiv-2207.08271».hasUniformExpRepMoment_mhGeomRepKernel`,
  `Papers.«arxiv-2207.08271».perturbRepMeasure`,
  `Papers.«arxiv-2207.08271».isProbabilityMeasure_perturbRepMeasure`,
  `Papers.«arxiv-2207.08271».lintegral_natCast_perturbRepMeasure`,
  `Papers.«arxiv-2207.08271».lintegral_pow_perturbRepMeasure_le`,
  `Papers.«arxiv-2207.08271».exists_pos_perturbRepMeasure`.
* `Papers.«arxiv-2207.08271».IsAccessibleSet`,
  `Papers.«arxiv-2207.08271».rejectionAcceptKernel_comp_pow_le_sum`,
  `Papers.«arxiv-2207.08271».isAccessibleSet_rejectionSubKernel`,
  `Papers.«arxiv-2207.08271».isAccessibleSet_imcAcceptKernel`,
  `Papers.«arxiv-2207.08271».isAccessibleSet_imcKernel_of_imcAcceptKernel`,
  `Papers.«arxiv-2207.08271».isAccessibleSet_imcKernel_prod_zero`.
* `Papers.«arxiv-2207.08271».exists_nontrivial_accessible_expRepMoment_bool`,
  `Papers.«arxiv-2207.08271».exists_not_hasUniformExpRepMoment_bool`,
  `Papers.«arxiv-2207.08271».exists_not_isAccessibleSet_bool`.

## Source correspondence

* `arxiv2_main.tex`:
  * `\label{lem:smallset}`, `\label{item:smallset:exist}`, `\label{item:smallset:pos}`,
    `\label{appendix:proof:lem:2and3}`: `imcSmallMeasure`, `imcNormSmallMeasure`,
    `smul_imcSmallMeasure_le_imcKernel_zero`, `isProbabilityMeasure_imcNormSmallMeasure`,
    `isSmallSetDoeblinMinorized_imcKernel_imcNormSmallMeasure`, `imcNormSmallMeasure_prod_zero_pos`,
    `isSmallSetDoeblinMinorized_and_pos_imcNormSmallMeasure`.
  * `\label{hyp:majoration N}` and lines 865–885, 975–981: `HasUniformExpRepMoment`,
    `hasUniformExpRepMoment_shiftedBernoulliNatKernel`, `lintegral_pow_mhGeomRepKernel_le`,
    `hasUniformExpRepMoment_mhGeomRepKernel`, `perturbRepMeasure`,
    `isProbabilityMeasure_perturbRepMeasure`, `lintegral_natCast_perturbRepMeasure`,
    `lintegral_pow_perturbRepMeasure_le`, `exists_pos_perturbRepMeasure`.
  * `\label{lem:access}`, `\label{appendix:proof:lem:2and3}`: `IsAccessibleSet`,
    `rejectionAcceptKernel_comp_pow_le_sum`, `isAccessibleSet_rejectionSubKernel`,
    `isAccessibleSet_imcAcceptKernel`, `isAccessibleSet_imcKernel_of_imcAcceptKernel`,
    `isAccessibleSet_imcKernel_prod_zero`.

## Formalization notes

1. In `arxiv2_main.tex` (line 841, `\label{lem:smallset}`, and
   line 1644), `\tilde\nu(dx' du') := \nu(dx') \rho_{\tilde R}(x') R(x', du')`
   (`imcSmallMeasure ν R₀`) has total mass `∫ x, repAcceptProb R₀ x ∂ν ≤ 1` rather than `1` when
   `repAcceptProb R₀` is not `ν`-a.e. `1`. Normalizing to `imcNormSmallMeasure ν R₀` when
   `0 < ∫ x, repAcceptProb R₀ x ∂ν` scales the minorization constant from `ε` to
   `ε * ∫ x, repAcceptProb R₀ x ∂ν`; both unnormalized and normalized forms are proved below.
2. In line 875, `\tilde R'(x, 1) = \epsilon \tilde R(x, 0)` assumes `\tilde R(x, 1) = 0`;
   `perturbRepMeasure` uses `μ {1} + ENNReal.ofReal ε * μ {0}`, preserving total mass, first
   moment, and exponential moments unconditionally even when `0 < μ {1}`.
-/

public section

open Filter Function MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

open ProbabilityTheory

namespace Papers.arxiv_2207_08271

/-! ### 1. Small-Set Minorization Lift (`imcSmallMeasure` and `imcNormSmallMeasure`) -/

section SmallSetLift

variable {X : Type*} [MeasurableSpace X]

private lemma integrable_repAcceptProb (ν : Measure X) [IsFiniteMeasure ν] (R₀ : Kernel X ℕ)
    [IsSubMarkovKernel R₀] : Integrable (repAcceptProb R₀) ν :=
  (integrable_const (1 : ℝ)).mono' (measurable_repAcceptProb R₀).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (repAcceptProb_nonneg R₀ x)]
      exact repAcceptProb_le_one R₀ x)

private lemma lintegral_ofReal_repAcceptProb_eq (ν : Measure X) [IsFiniteMeasure ν]
    (R₀ : Kernel X ℕ) [IsSubMarkovKernel R₀] :
    ∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) ∂ν =
      ENNReal.ofReal (∫ x, repAcceptProb R₀ x ∂ν) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_repAcceptProb ν R₀)
    (ae_of_all _ (repAcceptProb_nonneg R₀))).symm

private lemma isFiniteMeasure_withDensity_repAcceptProb (ν : Measure X) [IsFiniteMeasure ν]
    (R₀ : Kernel X ℕ) [IsSubMarkovKernel R₀] :
    IsFiniteMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (repAcceptProb R₀ x))) := ⟨by
  rw [withDensity_apply _ .univ, Measure.restrict_univ]
  exact (lintegral_mono fun x ↦ ENNReal.ofReal_le_one.mpr (repAcceptProb_le_one R₀ x)).trans_lt
    (by simp [measure_lt_top])⟩

/-- Unnormalized lifted small-set measure on `X × ℕ` associated with `ν : Measure X` and
`R₀ : Kernel X ℕ`:
`(ν.withDensity (fun x ↦ ENNReal.ofReal (repAcceptProb R₀ x))).compProd (remRepKernel R₀)`. -/
noncomputable def imcSmallMeasure (ν : Measure X) (R₀ : Kernel X ℕ) : Measure (X × ℕ) :=
  (ν.withDensity (fun x ↦ ENNReal.ofReal (repAcceptProb R₀ x))).compProd (remRepKernel R₀)

/-- Definitional unfolding of `imcSmallMeasure`. -/
theorem imcSmallMeasure_def (ν : Measure X) (R₀ : Kernel X ℕ) :
    imcSmallMeasure ν R₀ =
      (ν.withDensity (fun x ↦ ENNReal.ofReal (repAcceptProb R₀ x))).compProd
        (remRepKernel R₀) := by rfl

@[simp, grind =]
theorem imcSmallMeasure_apply (ν : Measure X) [IsFiniteMeasure ν] (R₀ : Kernel X ℕ)
    [IsSubMarkovKernel R₀] {B : Set (X × ℕ)} (hB : MeasurableSet B) :
    imcSmallMeasure ν R₀ B =
      ∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) *
        remRepKernel R₀ x (Prod.mk x ⁻¹' B) ∂ν := by
  have : IsFiniteMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (repAcceptProb R₀ x))) :=
    isFiniteMeasure_withDensity_repAcceptProb ν R₀
  have hm_acc : Measurable fun x ↦ ENNReal.ofReal (repAcceptProb R₀ x) :=
    ENNReal.measurable_ofReal.comp (measurable_repAcceptProb R₀)
  have hm_rem : Measurable fun x ↦ remRepKernel R₀ x (Prod.mk x ⁻¹' B) := by
    have heq : (fun x ↦ remRepKernel R₀ x (Prod.mk x ⁻¹' B)) =
        fun x ↦ ∫⁻ n, B.indicator 1 (x, n) ∂remRepKernel R₀ x := funext fun x ↦ by
      rw [← lintegral_indicator_one (hB.preimage measurable_prodMk_left)]; rfl
    rw [heq]
    have hm_ind : Measurable (Function.uncurry fun x n ↦ B.indicator (1 : X × ℕ → ℝ≥0∞) (x, n)) :=
      measurable_one.indicator hB
    exact hm_ind.lintegral_kernel_prod_right
  rw [imcSmallMeasure_def, Measure.compProd_apply hB,
    lintegral_withDensity_eq_lintegral_mul ν hm_acc hm_rem]; rfl

/-- Total mass of `imcSmallMeasure ν R₀` equals `∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) ∂ν`. -/
theorem imcSmallMeasure_univ (ν : Measure X) [IsFiniteMeasure ν] (R₀ : Kernel X ℕ)
    [IsSubMarkovKernel R₀] :
    imcSmallMeasure ν R₀ Set.univ = ∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) ∂ν := by
  rw [imcSmallMeasure_apply ν R₀ .univ]; simp

/-- Normalized lifted small-set probability measure on `X × ℕ` associated with `ν : Measure X` and
`R₀ : Kernel X ℕ`, defined via `compProd` of `normalizedDensityMeasure` and `remRepKernel R₀`. -/
noncomputable def imcNormSmallMeasure (ν : Measure X) (R₀ : Kernel X ℕ) : Measure (X × ℕ) :=
  (normalizedDensityMeasure ν (fun x ↦ ENNReal.ofReal (repAcceptProb R₀ x))).compProd
    (remRepKernel R₀)

/-- Definitional unfolding of `imcNormSmallMeasure`. -/
theorem imcNormSmallMeasure_def (ν : Measure X) (R₀ : Kernel X ℕ) :
    imcNormSmallMeasure ν R₀ =
      (normalizedDensityMeasure ν (fun x ↦ ENNReal.ofReal (repAcceptProb R₀ x))).compProd
        (remRepKernel R₀) := by rfl

/-- `imcNormSmallMeasure ν R₀` rescales `imcSmallMeasure ν R₀` by
`(∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) ∂ν)⁻¹`. -/
theorem imcNormSmallMeasure_eq_smul (ν : Measure X) [IsFiniteMeasure ν] (R₀ : Kernel X ℕ)
    [IsSubMarkovKernel R₀] (hpos : 0 < ∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) ∂ν) :
    imcNormSmallMeasure ν R₀ =
      (∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) ∂ν)⁻¹ • imcSmallMeasure ν R₀ := by
  set c : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) ∂ν
  let μ₀ := ν.withDensity (fun x ↦ ENNReal.ofReal (repAcceptProb R₀ x))
  have : IsFiniteMeasure μ₀ := isFiniteMeasure_withDensity_repAcceptProb ν R₀
  have : IsFiniteMeasure (c⁻¹ • μ₀) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hpos.ne').lt_top (measure_lt_top _ _)⟩
  ext B hB
  rw [imcNormSmallMeasure_def, normalizedDensityMeasure_def, Measure.compProd_apply hB,
    lintegral_smul_measure, smul_apply, imcSmallMeasure_def, Measure.compProd_apply hB]

/-- Evaluation of `imcNormSmallMeasure ν R₀` on a measurable set `B : Set (X × ℕ)`. -/
theorem imcNormSmallMeasure_apply (ν : Measure X) [IsFiniteMeasure ν] (R₀ : Kernel X ℕ)
    [IsSubMarkovKernel R₀] (hpos : 0 < ∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) ∂ν)
    {B : Set (X × ℕ)} (hB : MeasurableSet B) :
    imcNormSmallMeasure ν R₀ B =
      (∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) ∂ν)⁻¹ *
        ∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) *
          remRepKernel R₀ x (Prod.mk x ⁻¹' B) ∂ν := by
  rw [imcNormSmallMeasure_eq_smul ν R₀ hpos, smul_apply, imcSmallMeasure_apply ν R₀ hB,
    smul_eq_mul]

/-- Unnormalized small-set minorization lift: if `Q` is `(1, ε • ν)`-minorized on a set `C`, then
for every `x ∈ C`, `ENNReal.ofReal ε • imcSmallMeasure ν R₀ ≤ imcKernel Q R₀ (x, 0)`. -/
theorem smul_imcSmallMeasure_le_imcKernel_zero {Q : Kernel X X} [IsSubMarkovKernel Q]
    {R₀ : Kernel X ℕ} [IsSubMarkovKernel R₀] {C : Set X} {ε : ℝ} {ν : Measure X}
    (hmin : IsSmallSetDoeblinMinorized Q C ε ν) {x : X} (hx : x ∈ C) :
    ENNReal.ofReal ε • imcSmallMeasure ν R₀ ≤ imcKernel Q R₀ (x, 0) := by
  have : IsProbabilityMeasure ν := hmin.isProbabilityMeasure
  have : IsFiniteMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (repAcceptProb R₀ x))) :=
    isFiniteMeasure_withDensity_repAcceptProb ν R₀
  have hS_le : ENNReal.ofReal ε • ν.withDensity (fun y ↦ ENNReal.ofReal (repAcceptProb R₀ y)) ≤
      imcAcceptKernel Q R₀ x := Measure.le_iff.mpr fun A hA ↦ by
    rw [smul_apply, withDensity_apply _ hA, smul_eq_mul, ← lintegral_indicator hA,
      ← smul_eq_mul, ← lintegral_smul_measure]
    refine (lintegral_mono' (hmin.smul_le hx) le_rfl).trans ?_
    rw [lintegral_indicator hA, imcAcceptKernel_def]
    exact setLIntegral_le_rejectionSubKernel_apply Q (measurable_repAcceptProb R₀)
      (repAcceptProb_le_one R₀) x A
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  rw [smul_apply, imcSmallMeasure_def, Measure.compProd_apply hB, ← lintegral_smul_measure,
    imcKernel_zero, Measure.compProd_apply hB]
  exact lintegral_mono' hS_le le_rfl

/-- Whenever `0 < η` and `0 < ν (imcAcceptSet R₀ η)`, the `ν`-expectation of `repAcceptProb R₀`
is strictly positive. -/
theorem integral_repAcceptProb_pos_of_measure_imcAcceptSet_pos {ν : Measure X}
    [IsFiniteMeasure ν] {R₀ : Kernel X ℕ} [IsSubMarkovKernel R₀] {η : ℝ} (hη : 0 < η)
    (hpos : 0 < ν (imcAcceptSet R₀ η)) :
    0 < ∫ x, repAcceptProb R₀ x ∂ν := by
  have hlint_pos : 0 < ∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) ∂ν :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hη).ne' hpos.ne').trans_le <|
      (setLIntegral_const _ _).symm.le.trans <|
        (setLIntegral_mono' (measurableSet_imcAcceptSet R₀ η) fun _ hx ↦
          ENNReal.ofReal_le_ofReal (mem_imcAcceptSet_iff.mp hx)).trans
          (setLIntegral_le_lintegral _ _)
  rwa [lintegral_ofReal_repAcceptProb_eq ν R₀, ENNReal.ofReal_pos] at hlint_pos

/-- Whenever `0 < ∫ x, repAcceptProb R₀ x ∂ν`, `imcNormSmallMeasure ν R₀` is a probability
measure on `X × ℕ`. -/
theorem isProbabilityMeasure_imcNormSmallMeasure {ν : Measure X} [IsFiniteMeasure ν]
    {R₀ : Kernel X ℕ} [IsSubMarkovKernel R₀] (hpos : 0 < ∫ x, repAcceptProb R₀ x ∂ν) :
    IsProbabilityMeasure (imcNormSmallMeasure ν R₀) := by
  have hlint_eq := lintegral_ofReal_repAcceptProb_eq ν R₀
  have : IsProbabilityMeasure
      (normalizedDensityMeasure ν (fun x ↦ ENNReal.ofReal (repAcceptProb R₀ x))) :=
    isProbabilityMeasure_normalizedDensityMeasure
      (hlint_eq ▸ ENNReal.ofReal_pos.mpr hpos) (hlint_eq ▸ ENNReal.ofReal_ne_top)
  rw [imcNormSmallMeasure_def]; infer_instance

/-- Normalized small-set Doeblin minorization lift from `Q` on `C` to `imcKernel Q R₀` on
`C ×ˢ {0}` with minorization constant `ε * ∫ x, repAcceptProb R₀ x ∂ν`. -/
theorem isSmallSetDoeblinMinorized_imcKernel_imcNormSmallMeasure {Q : Kernel X X}
    [IsSubMarkovKernel Q] {R₀ : Kernel X ℕ} [IsSubMarkovKernel R₀] {C : Set X} {ε : ℝ}
    {ν : Measure X} (hmin : IsSmallSetDoeblinMinorized Q C ε ν)
    (hpos : 0 < ∫ x, repAcceptProb R₀ x ∂ν) :
    IsSmallSetDoeblinMinorized (imcKernel Q R₀) (C ×ˢ {0})
      (ε * ∫ x, repAcceptProb R₀ x ∂ν) (imcNormSmallMeasure ν R₀) := by
  have : IsProbabilityMeasure ν := hmin.isProbabilityMeasure
  have hlint_eq := lintegral_ofReal_repAcceptProb_eq ν R₀
  have hlint_pos : 0 < ∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) ∂ν :=
    hlint_eq ▸ ENNReal.ofReal_pos.mpr hpos
  refine isSmallSetDoeblinMinorized_iff.mpr
    ⟨mul_nonneg hmin.eps_nonneg hpos.le, isProbabilityMeasure_imcNormSmallMeasure hpos, ?_⟩
  rintro ⟨x, n⟩ ⟨hx, hn⟩ B hB
  obtain rfl : n = 0 := mem_singleton_iff.mp hn
  set c : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) ∂ν
  rw [ENNReal.ofReal_mul hmin.eps_nonneg, ← hlint_eq,
    imcNormSmallMeasure_eq_smul ν R₀ hlint_pos, smul_apply, smul_eq_mul]
  have hcancel : ENNReal.ofReal ε * c * (c⁻¹ * imcSmallMeasure ν R₀ B) =
      ENNReal.ofReal ε * imcSmallMeasure ν R₀ B := by
    rw [show ENNReal.ofReal ε * c * (c⁻¹ * imcSmallMeasure ν R₀ B) =
      ENNReal.ofReal ε * (c * c⁻¹) * imcSmallMeasure ν R₀ B by ring,
      ENNReal.mul_inv_cancel hlint_pos.ne' (hlint_eq ▸ ENNReal.ofReal_ne_top), mul_one]
  rw [hcancel]
  simpa only [smul_apply, smul_eq_mul] using
    Measure.le_iff.mp (smul_imcSmallMeasure_le_imcKernel_zero hmin hx) B hB

/-- Exact formula `imcSmallMeasure ν R₀ (A ×ˢ {0}) = ∫⁻ x in A, R₀ x {1} ∂ν` for measurable `A`. -/
theorem imcSmallMeasure_prod_zero_eq (ν : Measure X) [IsFiniteMeasure ν] (R₀ : Kernel X ℕ)
    [IsSubMarkovKernel R₀] {A : Set X} (hA : MeasurableSet A) :
    imcSmallMeasure ν R₀ (A ×ˢ {0}) = ∫⁻ x in A, R₀ x {1} ∂ν := by
  rw [imcSmallMeasure_apply ν R₀ (hA.prod (measurableSet_singleton 0)), ← lintegral_indicator hA]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, show Prod.mk x ⁻¹' (A ×ˢ ({0} : Set ℕ)) = {0} by ext m; simp [hx],
      ofReal_repAcceptProb_mul_remRepKernel_singleton]
  · simp [hx, show Prod.mk x ⁻¹' (A ×ˢ ({0} : Set ℕ)) = ∅ by ext m; simp [hx]]

/-- If `0 < ν (imcAcceptSet R₀ η ∩ {x | 0 < R₀ x {1}})`, then `imcNormSmallMeasure ν R₀` assigns
strictly positive mass to `imcAcceptSet R₀ η ×ˢ {0}`. -/
theorem imcNormSmallMeasure_prod_zero_pos {ν : Measure X} [IsFiniteMeasure ν]
    {R₀ : Kernel X ℕ} [IsSubMarkovKernel R₀] {η : ℝ}
    (hν_pos : 0 < ν (imcAcceptSet R₀ η ∩ {x | 0 < R₀ x {1}})) :
    0 < imcNormSmallMeasure ν R₀ (imcAcceptSet R₀ η ×ˢ {0}) := by
  have hS1 : MeasurableSet {x : X | 0 < R₀ x {1}} :=
    measurableSet_lt measurable_const (R₀.measurable_coe (measurableSet_singleton 1))
  have hsmall_pos : 0 < imcSmallMeasure ν R₀ (imcAcceptSet R₀ η ×ˢ {0}) := by
    rw [imcSmallMeasure_prod_zero_eq ν R₀ (measurableSet_imcAcceptSet R₀ η),
      lintegral_pos_iff_support (R₀.measurable_coe (measurableSet_singleton 1))]
    convert (by rwa [Measure.restrict_apply hS1, inter_comm] :
      0 < (ν.restrict (imcAcceptSet R₀ η)) {x : X | 0 < R₀ x {1}}) using 2
    ext x; exact pos_iff_ne_zero.symm
  have hlint_pos : 0 < ∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) ∂ν := by
    rw [← imcSmallMeasure_univ ν R₀]; exact hsmall_pos.trans_le (measure_mono (subset_univ _))
  rw [imcNormSmallMeasure_eq_smul ν R₀ hlint_pos, smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos
    (ENNReal.inv_ne_zero.mpr ((lintegral_ofReal_repAcceptProb_eq ν R₀) ▸ ENNReal.ofReal_ne_top))
    hsmall_pos.ne'

/-- Combined small-set lift for `imcKernel Q R₀`: if `0 < ε`,
`IsSmallSetDoeblinMinorized Q (imcAcceptSet R₀ η) ε ν`, and `0 < ∫ x, repAcceptProb R₀ x ∂ν`,
then `imcNormSmallMeasure ν R₀` is a probability measure minorizing `imcKernel Q R₀` on
`imcAcceptSet R₀ η ×ˢ {0}` with positive weight `ε * ∫ x, repAcceptProb R₀ x ∂ν`, and assigns
positive mass to `imcAcceptSet R₀ η ×ˢ {0}` whenever
`0 < ν (imcAcceptSet R₀ η ∩ {x | 0 < R₀ x {1}})`. -/
theorem isSmallSetDoeblinMinorized_and_pos_imcNormSmallMeasure {Q : Kernel X X}
    [IsSubMarkovKernel Q] {R₀ : Kernel X ℕ} [IsSubMarkovKernel R₀] {η ε : ℝ} (hε : 0 < ε)
    {ν : Measure X} (hmin : IsSmallSetDoeblinMinorized Q (imcAcceptSet R₀ η) ε ν)
    (hpos : 0 < ∫ x, repAcceptProb R₀ x ∂ν) :
    IsProbabilityMeasure (imcNormSmallMeasure ν R₀) ∧
      0 < ε * ∫ x, repAcceptProb R₀ x ∂ν ∧
      IsSmallSetDoeblinMinorized (imcKernel Q R₀) (imcAcceptSet R₀ η ×ˢ {0})
        (ε * ∫ x, repAcceptProb R₀ x ∂ν) (imcNormSmallMeasure ν R₀) ∧
      (0 < ν (imcAcceptSet R₀ η ∩ {x | 0 < R₀ x {1}}) →
        0 < imcNormSmallMeasure ν R₀ (imcAcceptSet R₀ η ×ˢ {0})) := by
  have : IsProbabilityMeasure ν := hmin.isProbabilityMeasure
  exact ⟨isProbabilityMeasure_imcNormSmallMeasure hpos, mul_pos hε hpos,
    isSmallSetDoeblinMinorized_imcKernel_imcNormSmallMeasure hmin hpos,
    imcNormSmallMeasure_prod_zero_pos⟩

end SmallSetLift

/-! ### 2. Uniform Exponential Replica Moments (`HasUniformExpRepMoment`) and `perturbRepMeasure` -/

section UniformExpRepMoment

variable {X : Type*} [MeasurableSpace X]

/-- Uniform exponential replica-moment condition on a kernel `R₀ : Kernel X ℕ`: there exist
`β₀ > 1` and a finite bound `M < ⊤` such that `∫⁻ n, ENNReal.ofReal (β₀ ^ n) ∂(R₀ x) ≤ M` for
every `x : X`. -/
def HasUniformExpRepMoment (R₀ : Kernel X ℕ) : Prop :=
  ∃ β₀ > (1 : ℝ), ∃ M : ℝ≥0∞, M < ⊤ ∧
    ∀ x : X, ∫⁻ n : ℕ, ENNReal.ofReal (β₀ ^ n) ∂(R₀ x) ≤ M

/-- Definitional unfolding of `HasUniformExpRepMoment`. -/
theorem hasUniformExpRepMoment_def (R₀ : Kernel X ℕ) :
    HasUniformExpRepMoment R₀ =
      (∃ β₀ > (1 : ℝ), ∃ M : ℝ≥0∞, M < ⊤ ∧
        ∀ x : X, ∫⁻ n : ℕ, ENNReal.ofReal (β₀ ^ n) ∂(R₀ x) ≤ M) := by rfl

@[simp, grind =]
theorem hasUniformExpRepMoment_iff {R₀ : Kernel X ℕ} :
    HasUniformExpRepMoment R₀ ↔
      ∃ β₀ > (1 : ℝ), ∃ M : ℝ≥0∞, M < ⊤ ∧
        ∀ x : X, ∫⁻ n : ℕ, ENNReal.ofReal (β₀ ^ n) ∂(R₀ x) ≤ M := Iff.rfl

/-- Whenever `ϱ : X → ℝ` is measurable and bounded above (`∀ x, ϱ x ≤ B`), the minimum-variance
kernel `shiftedBernoulliNatKernel ϱ hϱ` satisfies `HasUniformExpRepMoment`. -/
theorem hasUniformExpRepMoment_shiftedBernoulliNatKernel {ϱ : X → ℝ} (hϱ : Measurable ϱ)
    {B : ℝ} (hle : ∀ x, ϱ x ≤ B) :
    HasUniformExpRepMoment (shiftedBernoulliNatKernel ϱ hϱ) := by
  refine ⟨2, one_lt_two, (ENNReal.ofReal 2) ^ (⌊B⌋₊ + 1),
    ENNReal.pow_lt_top ENNReal.ofReal_lt_top, fun x ↦ ?_⟩
  have hpow : (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ n)) = fun n ↦ (ENNReal.ofReal 2) ^ n :=
    funext fun n ↦ ENNReal.ofReal_pow zero_le_two n
  rw [hpow, shiftedBernoulliNatKernel_apply, lintegral_pow_shiftedBernoulliNatMeasure]
  have h2_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := ENNReal.one_le_ofReal.mpr one_le_two
  have hfl : ⌊ϱ x⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono (hle x)
  have hle0 : (ENNReal.ofReal 2) ^ ⌊ϱ x⌋₊ ≤ (ENNReal.ofReal 2) ^ (⌊B⌋₊ + 1) :=
    pow_le_pow_right' h2_ge1 (hfl.trans (Nat.le_succ _))
  have hle1 : (ENNReal.ofReal 2) ^ (⌊ϱ x⌋₊ + 1) ≤ (ENNReal.ofReal 2) ^ (⌊B⌋₊ + 1) :=
    pow_le_pow_right' h2_ge1 (Nat.add_le_add_right hfl 1)
  calc ENNReal.ofReal (1 - Int.fract (ϱ x)) * (ENNReal.ofReal 2) ^ ⌊ϱ x⌋₊ +
        ENNReal.ofReal (Int.fract (ϱ x)) * (ENNReal.ofReal 2) ^ (⌊ϱ x⌋₊ + 1)
    _ ≤ ENNReal.ofReal (1 - Int.fract (ϱ x)) * (ENNReal.ofReal 2) ^ (⌊B⌋₊ + 1) +
          ENNReal.ofReal (Int.fract (ϱ x)) * (ENNReal.ofReal 2) ^ (⌊B⌋₊ + 1) := by gcongr
    _ = (ENNReal.ofReal (1 - Int.fract (ϱ x)) + ENNReal.ofReal (Int.fract (ϱ x))) *
          (ENNReal.ofReal 2) ^ (⌊B⌋₊ + 1) := (add_mul _ _ _).symm
    _ = (ENNReal.ofReal 2) ^ (⌊B⌋₊ + 1) := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr (Int.fract_lt_one _).le) (Int.fract_nonneg _),
          sub_add_cancel, ENNReal.ofReal_one, one_mul]

/-- Explicit uniform exponential moment bound for `mhGeomRepKernel p` whenever `p` is bounded
away from zero by `a₀ > 0` (`∀ x, a₀ ≤ p x ∧ p x ≤ 1`) and `β₀ * (1 - a₀) < 1`. -/
theorem lintegral_pow_mhGeomRepKernel_le {p : X → ℝ} (hp : Measurable p) {a₀ : ℝ}
    (ha₀ : 0 < a₀) (hbdd : ∀ x, a₀ ≤ p x ∧ p x ≤ 1) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (hprod : β₀ * (1 - a₀) < 1) (x : X) :
    ∫⁻ n : ℕ, ENNReal.ofReal (β₀ ^ n) ∂(mhGeomRepKernel p x) ≤
      ENNReal.ofReal (β₀ / (1 - β₀ * (1 - a₀))) := by
  have hx_Ioc : 0 < p x ∧ p x ≤ 1 := ⟨ha₀.trans_le (hbdd x).1, (hbdd x).2⟩
  have ha₀_le1 : a₀ ≤ 1 := (hbdd x).1.trans (hbdd x).2
  have h1a₀ : 0 ≤ 1 - a₀ := sub_nonneg.mpr ha₀_le1
  have h1p : 0 ≤ 1 - p x := sub_nonneg.mpr (hbdd x).2
  rw [lintegral_countable' (fun n : ℕ ↦ ENNReal.ofReal (β₀ ^ n)),
    tsum_eq_zero_add' CompleteLattice.summable, mhGeomRepKernel_apply_zero hp hx_Ioc, mul_zero,
    zero_add]
  have hterm : ∀ m : ℕ, ENNReal.ofReal (β₀ ^ (m + 1)) * mhGeomRepKernel p x {m + 1} ≤
      ENNReal.ofReal (β₀ * (β₀ * (1 - a₀)) ^ m) := fun m ↦ by
    rw [mhGeomRepKernel_apply_succ hp hx_Ioc m, ← ENNReal.ofReal_mul (pow_nonneg hβ₀ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : β₀ ^ (m + 1) * (p x * (1 - p x) ^ m) = p x * β₀ * (β₀ * (1 - p x)) ^ m := by
      rw [pow_succ', mul_pow]; ring
    rw [heq]
    have hpow_le : (β₀ * (1 - p x)) ^ m ≤ (β₀ * (1 - a₀)) ^ m :=
      pow_le_pow_left₀ (mul_nonneg hβ₀ h1p)
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (hbdd x).1 1) hβ₀) m
    have hpβ : p x * β₀ ≤ β₀ := (mul_le_mul_of_nonneg_right (hbdd x).2 hβ₀).trans_eq (one_mul β₀)
    exact mul_le_mul hpβ hpow_le (pow_nonneg (mul_nonneg hβ₀ h1p) m) hβ₀
  have hsumm : Summable fun m : ℕ ↦ β₀ * (β₀ * (1 - a₀)) ^ m :=
    (summable_geometric_of_lt_one (mul_nonneg hβ₀ h1a₀) hprod).mul_left β₀
  calc ∑' m : ℕ, ENNReal.ofReal (β₀ ^ (m + 1)) * mhGeomRepKernel p x {m + 1}
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (β₀ * (β₀ * (1 - a₀)) ^ m) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' m : ℕ, β₀ * (β₀ * (1 - a₀)) ^ m) :=
        (ENNReal.ofReal_tsum_of_nonneg
          (fun m ↦ mul_nonneg hβ₀ (pow_nonneg (mul_nonneg hβ₀ h1a₀) m)) hsumm).symm
    _ = ENNReal.ofReal (β₀ / (1 - β₀ * (1 - a₀))) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hβ₀ h1a₀) hprod, ← div_eq_mul_inv]

/-- Whenever `0 < a₀` and `∀ x, a₀ ≤ p x ∧ p x ≤ 1`, the geometric replica kernel
`mhGeomRepKernel p` satisfies `HasUniformExpRepMoment`. -/
theorem hasUniformExpRepMoment_mhGeomRepKernel {p : X → ℝ} (hp : Measurable p) {a₀ : ℝ}
    (ha₀ : 0 < a₀) (hbdd : ∀ x, a₀ ≤ p x ∧ p x ≤ 1) :
    HasUniformExpRepMoment (mhGeomRepKernel p) := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    have ha₀_le1 : a₀ ≤ 1 := (hbdd x₀).1.trans (hbdd x₀).2
    rcases eq_or_lt_of_le ha₀_le1 with rfl | ha₀_lt1
    · refine ⟨2, one_lt_two, ENNReal.ofReal (2 / (1 - 2 * (1 - 1))), ENNReal.ofReal_lt_top,
        fun x ↦ lintegral_pow_mhGeomRepKernel_le hp ha₀ hbdd zero_le_two (by norm_num) x⟩
    · have h1a₀ : 0 < 1 - a₀ := sub_pos.mpr ha₀_lt1
      set β₀ : ℝ := (1 + (1 - a₀)⁻¹) / 2
      have hβ₀_gt1 : 1 < β₀ := by
        dsimp only [β₀]; linarith [(one_lt_inv₀ h1a₀).mpr (by linarith : 1 - a₀ < 1)]
      have hprod : β₀ * (1 - a₀) < 1 := by
        have heq : β₀ * (1 - a₀) = 1 - a₀ / 2 := by
          dsimp only [β₀]; field_simp [h1a₀.ne']; ring
        linarith
      exact ⟨β₀, hβ₀_gt1, ENNReal.ofReal (β₀ / (1 - β₀ * (1 - a₀))), ENNReal.ofReal_lt_top,
        fun x ↦ lintegral_pow_mhGeomRepKernel_le hp ha₀ hbdd (zero_lt_one.trans hβ₀_gt1).le hprod x⟩
  · exact ⟨2, one_lt_two, 0, ENNReal.zero_lt_top, fun x ↦ (hne ⟨x⟩).elim⟩

private noncomputable def perturbRepWeight (μ : Measure ℕ) (k : ℕ) (ε : ℝ) (n : ℕ) : ℝ≥0∞ :=
  if 2 ≤ k then
    if n = 0 then μ {0} - ENNReal.ofReal (((k : ℝ) - 1) / (k : ℝ) * ε) * μ {0}
    else if n = 1 then μ {1} + ENNReal.ofReal ε * μ {0}
    else if n = k then μ {k} - ENNReal.ofReal (ε / (k : ℝ)) * μ {0}
    else μ {n}
  else μ {n}

/-- Three-point mean-preserving mass transfer on `Measure ℕ`: for `2 ≤ k`, transfers mass
`((k - 1) / k) * ε * μ {0}` from `{0}` and `(1 / k) * ε * μ {0}` from `{k}` into `{1}`. -/
noncomputable def perturbRepMeasure (μ : Measure ℕ) (k : ℕ) (ε : ℝ) : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ perturbRepWeight μ k ε n • Measure.dirac n

/-- Definitional unfolding of `perturbRepMeasure`. -/
theorem perturbRepMeasure_def (μ : Measure ℕ) (k : ℕ) (ε : ℝ) :
    perturbRepMeasure μ k ε =
      Measure.sum fun n : ℕ ↦
        (if 2 ≤ k then
          if n = 0 then μ {0} - ENNReal.ofReal (((k : ℝ) - 1) / (k : ℝ) * ε) * μ {0}
          else if n = 1 then μ {1} + ENNReal.ofReal ε * μ {0}
          else if n = k then μ {k} - ENNReal.ofReal (ε / (k : ℝ)) * μ {0}
          else μ {n}
        else μ {n}) • Measure.dirac n := by rfl

@[simp, grind =]
theorem perturbRepMeasure_singleton (μ : Measure ℕ) (k : ℕ) (ε : ℝ) (n : ℕ) :
    perturbRepMeasure μ k ε {n} =
      if 2 ≤ k then
        if n = 0 then μ {0} - ENNReal.ofReal (((k : ℝ) - 1) / (k : ℝ) * ε) * μ {0}
        else if n = 1 then μ {1} + ENNReal.ofReal ε * μ {0}
        else if n = k then μ {k} - ENNReal.ofReal (ε / (k : ℝ)) * μ {0}
        else μ {n}
      else μ {n} := by
  rw [perturbRepMeasure, Measure.sum_apply _ (measurableSet_singleton n), tsum_eq_single n]
  · rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton n),
      Set.indicator_of_mem rfl, Pi.one_apply, smul_eq_mul, mul_one]
    rfl
  · intro m hm
    simp [Measure.dirac_apply' _ (measurableSet_singleton n), Ne.symm hm]

/-- When `2 ≤ k`, `0 < ε`, and `0 < μ {0}`, `perturbRepMeasure μ k ε` assigns strictly positive
mass to `{1}`. -/
theorem perturbRepMeasure_singleton_one_pos {μ : Measure ℕ} {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε : 0 < ε) (hμ0 : 0 < μ {0}) :
    0 < perturbRepMeasure μ k ε {1} := by
  simp only [perturbRepMeasure_singleton, hk, ↓reduceIte, one_ne_zero]
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hε).ne' hμ0.ne') le_add_self

private lemma tsum_split_three {k : ℕ} (hk : 2 ≤ k) (g : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, g n) = g 0 + g 1 + g k +
      ∑' n : ℕ, if n ∈ ({0, 1, k} : Finset ℕ) then 0 else g n := by
  let S : Finset ℕ := {0, 1, k}
  have hsplit : ∀ n : ℕ, g n = (if n ∈ S then g n else 0) + (if n ∈ S then 0 else g n) :=
    fun n ↦ by split_ifs <;> simp
  have hfin : (∑' n : ℕ, if n ∈ S then g n else 0) = g 0 + g 1 + g k := by
    rw [tsum_eq_sum (s := S) (fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ (hn h).elim),
      Finset.sum_congr rfl (fun n hn ↦ ite_eq_left_iff.mpr fun h ↦ (h hn).elim)]
    have h0_not : (0 : ℕ) ∉ ({1, k} : Finset ℕ) := by simp; omega
    have h1_not : (1 : ℕ) ∉ ({k} : Finset ℕ) := by simp; omega
    dsimp only [S]
    rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_singleton, add_assoc]
  rw [tsum_congr hsplit, tsum_add, hfin]

private lemma lintegral_perturbRepMeasure_split (μ : Measure ℕ) {k : ℕ} (hk : 2 ≤ k) (ε : ℝ)
    (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, f n ∂(perturbRepMeasure μ k ε) =
      (μ {0} - ENNReal.ofReal (((k : ℝ) - 1) / (k : ℝ) * ε) * μ {0}) * f 0 +
      (μ {1} + ENNReal.ofReal ε * μ {0}) * f 1 +
      (μ {k} - ENNReal.ofReal (ε / (k : ℝ)) * μ {0}) * f k +
      ∑' n : ℕ, if n ∈ ({0, 1, k} : Finset ℕ) then 0 else μ {n} * f n := by
  have hraw : ∫⁻ n, f n ∂(perturbRepMeasure μ k ε) = ∑' n : ℕ, perturbRepWeight μ k ε n * f n := by
    rw [perturbRepMeasure, lintegral_sum_measure]
    exact tsum_congr fun n ↦ by rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hk_ne0 : k ≠ 0 := by omega
  have hk_ne1 : k ≠ 1 := by omega
  rw [hraw, tsum_split_three hk]
  have hrest : ∀ n : ℕ, (if n ∈ ({0, 1, k} : Finset ℕ) then 0
        else perturbRepWeight μ k ε n * f n) =
      if n ∈ ({0, 1, k} : Finset ℕ) then 0 else μ {n} * f n := fun n ↦ by
    by_cases hn : n ∈ ({0, 1, k} : Finset ℕ)
    · simp [hn]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [perturbRepWeight, hk, hn.1, hn.2.1, hn.2.2]
  rw [tsum_congr hrest]
  simp [perturbRepWeight, hk, hk_ne0, hk_ne1]

private lemma lintegral_nat_split (μ : Measure ℕ) {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, f n ∂μ = μ {0} * f 0 + μ {1} * f 1 + μ {k} * f k +
      ∑' n : ℕ, if n ∈ ({0, 1, k} : Finset ℕ) then 0 else μ {n} * f n := by
  rw [lintegral_countable' f, tsum_congr (fun n ↦ mul_comm (f n) (μ {n})), tsum_split_three hk]

private lemma k_sub_one_div_mul_bounds {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    0 ≤ ((k : ℝ) - 1) / (k : ℝ) * ε ∧ ((k : ℝ) - 1) / (k : ℝ) * ε ≤ 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_nn : 0 ≤ (k : ℝ) - 1 := by linarith
  have hdiv_le1 : ((k : ℝ) - 1) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
  exact ⟨mul_nonneg (div_nonneg hk1_nn hk_pos.le) hε0, by nlinarith⟩

/-- When `2 ≤ k`, `0 ≤ ε`, `ε ≤ 1`, and `ENNReal.ofReal (ε / k) * μ {0} ≤ μ {k}`,
`perturbRepMeasure μ k ε` is a probability measure whenever `μ` is. -/
theorem isProbabilityMeasure_perturbRepMeasure {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hεk : ENNReal.ofReal (ε / (k : ℝ)) * μ {0} ≤ μ {k}) :
    IsProbabilityMeasure (perturbRepMeasure μ k ε) := by
  refine ⟨?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  obtain ⟨hk1_nn, hk1_le1⟩ := k_sub_one_div_mul_bounds hk hε0 hε1
  set a : ℝ≥0∞ := ENNReal.ofReal (((k : ℝ) - 1) / (k : ℝ) * ε) * μ {0}
  set b : ℝ≥0∞ := ENNReal.ofReal (ε / (k : ℝ)) * μ {0}
  have ha_le : a ≤ μ {0} := mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hk1_le1)
  have hab : a + b = ENNReal.ofReal ε * μ {0} := by
    rw [← add_mul, ← ENNReal.ofReal_add hk1_nn (div_nonneg hε0 hk_pos.le)]
    congr 2; field_simp [hk_pos.ne']; ring
  have h1 := lintegral_perturbRepMeasure_split μ hk ε (fun _ ↦ 1)
  have h2 := lintegral_nat_split μ hk (fun _ ↦ 1)
  simp only [lintegral_one, measure_univ, mul_one] at h1 h2
  rw [h1, h2]
  congr 1
  change (μ {0} - a) + (μ {1} + ENNReal.ofReal ε * μ {0}) + (μ {k} - b) = μ {0} + μ {1} + μ {k}
  rw [← hab]
  calc (μ {0} - a) + (μ {1} + (a + b)) + (μ {k} - b)
    _ = ((μ {0} - a) + a) + μ {1} + ((μ {k} - b) + b) := by ring
    _ = μ {0} + μ {1} + μ {k} := by rw [tsub_add_cancel_of_le ha_le, tsub_add_cancel_of_le hεk]

/-- Exact mean preservation of `perturbRepMeasure μ k ε`: when `2 ≤ k`, `0 ≤ ε`, and
`ENNReal.ofReal (ε / k) * μ {0} ≤ μ {k}`, the `ℝ≥0∞` first moment equals `∫⁻ n, (n : ℝ≥0∞) ∂μ`. -/
theorem lintegral_natCast_perturbRepMeasure {μ : Measure ℕ} {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hεk : ENNReal.ofReal (ε / (k : ℝ)) * μ {0} ≤ μ {k}) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(perturbRepMeasure μ k ε) = ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂μ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [lintegral_perturbRepMeasure_split μ hk ε (fun n ↦ (n : ℝ≥0∞)),
    lintegral_nat_split μ hk (fun n ↦ (n : ℝ≥0∞))]
  congr 1
  simp only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one]
  have hlhs_k : ENNReal.ofReal (ε / (k : ℝ)) * μ {0} * (k : ℝ≥0∞) = ENNReal.ofReal ε * μ {0} := by
    calc ENNReal.ofReal (ε / (k : ℝ)) * μ {0} * (k : ℝ≥0∞)
      _ = (ENNReal.ofReal (ε / (k : ℝ)) * ENNReal.ofReal (k : ℝ)) * μ {0} := by
          rw [ENNReal.ofReal_natCast]; ring
      _ = ENNReal.ofReal (ε / (k : ℝ) * (k : ℝ)) * μ {0} := by
          rw [← ENNReal.ofReal_mul (div_nonneg hε0 hk_pos.le)]
      _ = ENNReal.ofReal ε * μ {0} := by rw [div_mul_cancel₀ ε hk_pos.ne']
  have hmul_sub : (μ {k} - ENNReal.ofReal (ε / (k : ℝ)) * μ {0}) * (k : ℝ≥0∞) =
      μ {k} * (k : ℝ≥0∞) - ENNReal.ofReal ε * μ {0} := by
    rw [ENNReal.sub_mul (fun _ _ ↦ ENNReal.natCast_ne_top k), hlhs_k]
  have hle_prod : ENNReal.ofReal ε * μ {0} ≤ μ {k} * (k : ℝ≥0∞) := by
    rw [← hlhs_k]; gcongr
  rw [hmul_sub]
  calc μ {1} + ENNReal.ofReal ε * μ {0} + (μ {k} * (k : ℝ≥0∞) - ENNReal.ofReal ε * μ {0})
    _ = μ {1} + (μ {k} * (k : ℝ≥0∞) - ENNReal.ofReal ε * μ {0} + ENNReal.ofReal ε * μ {0}) := by
        ring
    _ = μ {1} + μ {k} * (k : ℝ≥0∞) := by rw [tsub_add_cancel_of_le hle_prod]

/-- Convexity contraction of exponential moments under `perturbRepMeasure`: for every `β₀ ≥ 1`,
`2 ≤ k`, `0 ≤ ε ≤ 1`, and `ENNReal.ofReal (ε / k) * μ {0} ≤ μ {k}`,
`∫⁻ n, ENNReal.ofReal (β₀ ^ n) ∂(perturbRepMeasure μ k ε) ≤ ∫⁻ n, ENNReal.ofReal (β₀ ^ n) ∂μ`. -/
theorem lintegral_pow_perturbRepMeasure_le {μ : Measure ℕ} {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεk : ENNReal.ofReal (ε / (k : ℝ)) * μ {0} ≤ μ {k})
    {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) :
    ∫⁻ n : ℕ, ENNReal.ofReal (β₀ ^ n) ∂(perturbRepMeasure μ k ε) ≤
      ∫⁻ n : ℕ, ENNReal.ofReal (β₀ ^ n) ∂μ := by
  let f : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (β₀ ^ n)
  rw [lintegral_perturbRepMeasure_split μ hk ε f, lintegral_nat_split μ hk f]
  refine add_le_add ?_ le_rfl
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hβ0_nn : 0 ≤ β₀ := zero_le_one.trans hβ₀
  obtain ⟨hk1_nn, hk1_le1⟩ := k_sub_one_div_mul_bounds hk hε0 hε1
  set a : ℝ≥0∞ := ENNReal.ofReal (((k : ℝ) - 1) / (k : ℝ) * ε) * μ {0}
  set b : ℝ≥0∞ := ENNReal.ofReal (ε / (k : ℝ)) * μ {0}
  have ha_le : a ≤ μ {0} := mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hk1_le1)
  have hconv : ENNReal.ofReal ε * μ {0} * f 1 ≤ a * f 0 + b * f k := by
    dsimp only [a, b, f]
    rw [pow_zero, pow_one]
    have hreal : ε * β₀ ≤ ((k : ℝ) - 1) / (k : ℝ) * ε * 1 + ε / (k : ℝ) * β₀ ^ k := by
      have hbern : (k : ℝ) * (β₀ - 1) ≤ β₀ ^ k - 1 := by
        linarith [one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ β₀) k]
      have hlin := mul_le_mul_of_nonneg_left hbern (div_nonneg hε0 hk_pos.le)
      have hrew : ε / (k : ℝ) * ((k : ℝ) * (β₀ - 1)) = ε * (β₀ - 1) := by field_simp [hk_pos.ne']
      rw [hrew] at hlin
      have hrhs : ((k : ℝ) - 1) / (k : ℝ) * ε * 1 + ε / (k : ℝ) * β₀ ^ k - ε * β₀ =
          ε / (k : ℝ) * (β₀ ^ k - 1) - ε * (β₀ - 1) := by field_simp [hk_pos.ne']; ring
      linarith
    calc ENNReal.ofReal ε * μ {0} * ENNReal.ofReal β₀
      _ = ENNReal.ofReal (ε * β₀) * μ {0} := by rw [ENNReal.ofReal_mul hε0]; ring
      _ ≤ ENNReal.ofReal (((k : ℝ) - 1) / (k : ℝ) * ε * 1 + ε / (k : ℝ) * β₀ ^ k) * μ {0} := by
          gcongr
      _ = ENNReal.ofReal (((k : ℝ) - 1) / (k : ℝ) * ε) * μ {0} * ENNReal.ofReal 1 +
            ENNReal.ofReal (ε / (k : ℝ)) * μ {0} * ENNReal.ofReal (β₀ ^ k) := by
          rw [ENNReal.ofReal_add (mul_nonneg hk1_nn zero_le_one)
            (mul_nonneg (div_nonneg hε0 hk_pos.le) (pow_nonneg hβ0_nn k)),
            ENNReal.ofReal_mul hk1_nn, ENNReal.ofReal_mul (div_nonneg hε0 hk_pos.le)]
          ring
  have hsub0 : (μ {0} - a) * f 0 + a * f 0 = μ {0} * f 0 := by
    rw [← add_mul, tsub_add_cancel_of_le ha_le]
  have hsubk : (μ {k} - b) * f k + b * f k = μ {k} * f k := by
    rw [← add_mul, tsub_add_cancel_of_le hεk]
  calc (μ {0} - a) * f 0 + (μ {1} + ENNReal.ofReal ε * μ {0}) * f 1 + (μ {k} - b) * f k
    _ = (μ {0} - a) * f 0 + μ {1} * f 1 + ENNReal.ofReal ε * μ {0} * f 1 + (μ {k} - b) * f k := by
        ring
    _ ≤ (μ {0} - a) * f 0 + μ {1} * f 1 + (a * f 0 + b * f k) + (μ {k} - b) * f k := by gcongr
    _ = ((μ {0} - a) * f 0 + a * f 0) + μ {1} * f 1 + ((μ {k} - b) * f k + b * f k) := by ring
    _ = μ {0} * f 0 + μ {1} * f 1 + μ {k} * f k := by rw [hsub0, hsubk]

/-- Existence of a valid perturbation parameter `ε > 0`: whenever `μ` is a probability measure on
`ℕ` with `0 < μ {0}` and `0 < μ {k}` for `2 ≤ k`, there exists `ε > 0` such that
`perturbRepMeasure μ k ε` is a probability measure with positive mass at `{1}` and `{k}`, identical
first moment, and non-increased exponential moments for all `β₀ ≥ 1`. -/
theorem exists_pos_perturbRepMeasure {μ : Measure ℕ} [IsProbabilityMeasure μ] {k : ℕ}
    (hk : 2 ≤ k) (hμ0 : 0 < μ {0}) (hμk : 0 < μ {k}) :
    ∃ ε > (0 : ℝ),
      IsProbabilityMeasure (perturbRepMeasure μ k ε) ∧
      0 < perturbRepMeasure μ k ε {1} ∧
      0 < perturbRepMeasure μ k ε {k} ∧
      (∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(perturbRepMeasure μ k ε) = ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂μ) ∧
      ∀ β₀ ≥ (1 : ℝ),
        ∫⁻ n : ℕ, ENNReal.ofReal (β₀ ^ n) ∂(perturbRepMeasure μ k ε) ≤
          ∫⁻ n : ℕ, ENNReal.ofReal (β₀ ^ n) ∂μ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h0_real : 0 < μ.real {0} := ENNReal.toReal_pos hμ0.ne' (measure_ne_top μ {0})
  have hk_real : 0 < μ.real {k} := ENNReal.toReal_pos hμk.ne' (measure_ne_top μ {k})
  set ε : ℝ := min 1 ((k : ℝ) * μ.real {k} / (2 * μ.real {0}))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (mul_pos hk_pos hk_real) (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hεk_lt : ENNReal.ofReal (ε / (k : ℝ)) * μ {0} < μ {k} := by
    have hreal_lt : ε / (k : ℝ) * μ.real {0} < μ.real {k} := by
      have hle : ε ≤ (k : ℝ) * μ.real {k} / (2 * μ.real {0}) := min_le_right _ _
      calc ε / (k : ℝ) * μ.real {0}
        _ ≤ ((k : ℝ) * μ.real {k} / (2 * μ.real {0})) / (k : ℝ) * μ.real {0} :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hk_pos.le) h0_real.le
        _ = μ.real {k} / 2 := by field_simp [hk_pos.ne', h0_real.ne']
        _ < μ.real {k} := half_lt_self hk_real
    rw [← ofReal_measureReal (μ := μ) (s := {0}), ← ofReal_measureReal (μ := μ) (s := {k}),
      ← ENNReal.ofReal_mul (div_nonneg hε_pos.le hk_pos.le)]
    exact (ENNReal.ofReal_lt_ofReal_iff hk_real).mpr hreal_lt
  have hpos_k : 0 < perturbRepMeasure μ k ε {k} := by
    have hk_ne0 : k ≠ 0 := by omega
    have hk_ne1 : k ≠ 1 := by omega
    simp only [perturbRepMeasure_singleton, hk, ↓reduceIte, hk_ne0, hk_ne1]
    exact tsub_pos_of_lt hεk_lt
  exact ⟨ε, hε_pos, isProbabilityMeasure_perturbRepMeasure hk hε_pos.le hε_le1 hεk_lt.le,
    perturbRepMeasure_singleton_one_pos hk hε_pos hμ0, hpos_k,
    lintegral_natCast_perturbRepMeasure hk hε_pos.le hεk_lt.le,
    fun _ hβ₀ ↦ lintegral_pow_perturbRepMeasure_le hk hε_pos.le hε_le1 hεk_lt.le hβ₀⟩

end UniformExpRepMoment

/-! ### 3. Kernel Accessibility (`IsAccessibleSet`) and Lifting (`imcAcceptKernel` / `imcKernel`) -/

section Accessibility

/-- A set `A : Set S` is *accessible* for a transition kernel `κ : Kernel S S` if from every
initial state `x : S` there exists `n : ℕ` with `0 < (κ ^ n) x A`. -/
def IsAccessibleSet {S : Type*} [MeasurableSpace S] (κ : Kernel S S) (A : Set S) : Prop :=
  ∀ x : S, ∃ n : ℕ, 0 < (κ ^ n) x A

/-- Definitional unfolding of `IsAccessibleSet`. -/
theorem isAccessibleSet_def {S : Type*} [MeasurableSpace S] (κ : Kernel S S) (A : Set S) :
    IsAccessibleSet κ A = (∀ x : S, ∃ n : ℕ, 0 < (κ ^ n) x A) := by rfl

@[simp, grind =]
theorem isAccessibleSet_iff {S : Type*} [MeasurableSpace S] {κ : Kernel S S} {A : Set S} :
    IsAccessibleSet κ A ↔ ∀ x : S, ∃ n : ℕ, 0 < (κ ^ n) x A := Iff.rfl

section RejectionAccessibility

variable {X : Type*} [MeasurableSpace X]

private lemma lintegral_sum_finset {ι : Type*} (μ : Measure X) (s : Finset ι)
    {g : ι → X → ℝ≥0∞} (hg : ∀ i ∈ s, Measurable (g i)) :
    ∫⁻ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫⁻ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hg a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_eq_accept_add_reject (Q : Kernel X X) {ρ : X → ℝ} (hρ : Measurable ρ)
    (hIcc : ∀ y, ρ y ∈ Icc 0 1) {f : X → ℝ≥0∞} (hf : Measurable f) (x : X) :
    ∫⁻ y, f y ∂(Q x) = ∫⁻ y, f y ∂(rejectionAcceptKernel Q ρ x) +
      ∫⁻ y, f y ∂(rejectionRejectKernel Q ρ x) := by
  have hm_acc : Measurable fun y ↦ ENNReal.ofReal (ρ y) := ENNReal.measurable_ofReal.comp hρ
  have hm_rej : Measurable fun y ↦ ENNReal.ofReal (1 - ρ y) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub hρ)
  rw [rejectionAcceptKernel_apply_of_le_one Q hρ (fun y ↦ (hIcc y).2) x,
    rejectionRejectKernel_apply_of_mem_Icc Q hρ hIcc x,
    lintegral_withDensity_eq_lintegral_mul _ hm_acc hf,
    lintegral_withDensity_eq_lintegral_mul _ hm_rej hf,
    ← lintegral_add_left (hm_acc.mul hf)]
  refine lintegral_congr fun y ↦ ?_
  simp only [Pi.mul_apply]
  rw [← add_mul, ← ENNReal.ofReal_add (hIcc y).1 (sub_nonneg.mpr (hIcc y).2), add_sub_cancel,
    ENNReal.ofReal_one, one_mul]

private lemma lintegral_pow_eq_reject_pow_add_sum (Q : Kernel X X) {ρ : X → ℝ} (hρ : Measurable ρ)
    (hIcc : ∀ y, ρ y ∈ Icc 0 1) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∀ (n : ℕ) (x : X), ∫⁻ z, f z ∂((Q ^ n) x) = ∫⁻ z, f z ∂((rejectionRejectKernel Q ρ ^ n) x) +
      ∑ j ∈ Finset.range n,
        ∫⁻ z, f z ∂((((Q ^ (n - 1 - j)) ∘ₖ rejectionAcceptKernel Q ρ) ∘ₖ
          (rejectionRejectKernel Q ρ ^ j)) x)
  | 0, x => by simp
  | n + 1, x => by
    let Qa := rejectionAcceptKernel Q ρ
    let Qr := rejectionRejectKernel Q ρ
    have hm_Qn : Measurable fun y ↦ ∫⁻ z, f z ∂((Q ^ n) y) :=
      (Measure.measurable_lintegral hf).comp (Q ^ n).measurable
    have hm_Qrn : Measurable fun y ↦ ∫⁻ z, f z ∂((Qr ^ n) y) :=
      (Measure.measurable_lintegral hf).comp (Qr ^ n).measurable
    have hm_term : ∀ j : ℕ, Measurable fun y ↦
        ∫⁻ z, f z ∂((((Q ^ (n - 1 - j)) ∘ₖ Qa) ∘ₖ (Qr ^ j)) y) := fun j ↦
      (Measure.measurable_lintegral hf).comp (((Q ^ (n - 1 - j)) ∘ₖ Qa) ∘ₖ (Qr ^ j)).measurable
    rw [Kernel.pow_add Q n 1, pow_one, Kernel.lintegral_comp _ _ x hf,
      lintegral_eq_accept_add_reject Q hρ hIcc hm_Qn x]
    have hacc_term : ∫⁻ y, (∫⁻ z, f z ∂((Q ^ n) y)) ∂(Qa x) =
        ∫⁻ z, f z ∂((((Q ^ n) ∘ₖ Qa) ∘ₖ (Qr ^ 0)) x) := by
      rw [pow_zero, Kernel.one_def, Kernel.comp_id, Kernel.lintegral_comp _ _ x hf]
    have hrej_term : ∫⁻ y, (∫⁻ z, f z ∂((Q ^ n) y)) ∂(Qr x) =
        ∫⁻ z, f z ∂((Qr ^ (n + 1)) x) +
          ∑ j ∈ Finset.range n, ∫⁻ z, f z ∂((((Q ^ (n - 1 - j)) ∘ₖ Qa) ∘ₖ (Qr ^ (j + 1))) x) := by
      simp_rw [lintegral_pow_eq_reject_pow_add_sum Q hρ hIcc hf n]
      rw [lintegral_add_left hm_Qrn, lintegral_sum_finset _ _ fun j _ ↦ hm_term j]
      congr 1
      · rw [Kernel.pow_add Qr n 1, pow_one, Kernel.lintegral_comp _ _ x hf]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Kernel.pow_add Qr j 1, pow_one, ← Kernel.comp_assoc, Kernel.lintegral_comp _ _ x hf]
    rw [hacc_term, hrej_term, Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    have hsum_eq : (∑ j ∈ Finset.range n,
          ∫⁻ z, f z ∂((((Q ^ (n - 1 - j)) ∘ₖ Qa) ∘ₖ (Qr ^ (j + 1))) x)) =
        ∑ j ∈ Finset.range n,
          ∫⁻ z, f z ∂((((Q ^ (n - (j + 1))) ∘ₖ Qa) ∘ₖ (Qr ^ (j + 1))) x) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hidx : n - 1 - j = n - (j + 1) := by omega
        rw [hidx]
    rw [hsum_eq]
    ring

/-- Kernel-composition domination of `rejectionAcceptKernel Q ρ ∘ₖ (Q ^ n)` by the first `n + 1`
powers of `rejectionSubKernel Q ρ`. -/
theorem rejectionAcceptKernel_comp_pow_le_sum (Q : Kernel X X) {ρ : X → ℝ} (hρ : Measurable ρ)
    (hIcc : ∀ y, ρ y ∈ Icc 0 1) {A : Set X} (hA : MeasurableSet A) (n : ℕ) (x : X) :
    (rejectionAcceptKernel Q ρ ∘ₖ (Q ^ n)) x A ≤
      ∑ m ∈ Finset.Icc 1 (n + 1), (rejectionSubKernel Q ρ ^ m) x A := by
  let Qa := rejectionAcceptKernel Q ρ
  let Qr := rejectionRejectKernel Q ρ
  let S := rejectionSubKernel Q ρ
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    have htele : (Qa ∘ₖ (Q ^ n)) x A = (Qa ∘ₖ (Qr ^ n)) x A +
        ∑ j ∈ Finset.range n,
          ∫⁻ y, (Qa ∘ₖ (Q ^ (n - 1 - j))) y A ∂((Qa ∘ₖ (Qr ^ j)) x) := by
      rw [Kernel.comp_apply' _ _ x hA,
        lintegral_pow_eq_reject_pow_add_sum Q hρ hIcc (Qa.measurable_coe hA) n x,
        Kernel.comp_apply' Qa (Qr ^ n) x hA]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ∫⁻ z, Qa z A ∂((((Q ^ (n - 1 - j)) ∘ₖ Qa) ∘ₖ (Qr ^ j)) x) = _
      rw [Kernel.comp_assoc, Kernel.lintegral_comp _ _ x (Qa.measurable_coe hA)]
      exact lintegral_congr fun y ↦ (Kernel.comp_apply' Qa (Q ^ (n - 1 - j)) y hA).symm
    have hfirst : (Qa ∘ₖ (Qr ^ n)) x A ≤ (S ^ 1) x A := by
      rw [pow_one]
      change (Qa ∘ₖ (Qr ^ n)) x A ≤ rejectionSubKernel Q ρ x A
      rw [rejectionSubKernel_def, Kernel.sum_apply' _ x hA]
      exact le_tsum (fun k ↦ (Qa ∘ₖ (Qr ^ k)) x A) n
    have hsecond : (∑ j ∈ Finset.range n,
          ∫⁻ y, (Qa ∘ₖ (Q ^ (n - 1 - j))) y A ∂((Qa ∘ₖ (Qr ^ j)) x)) ≤
        ∑ m ∈ Finset.Icc 1 n, (S ^ (m + 1)) x A := by
      have hterm : ∀ j ∈ Finset.range n,
          ∫⁻ y, (Qa ∘ₖ (Q ^ (n - 1 - j))) y A ∂((Qa ∘ₖ (Qr ^ j)) x) ≤
            ∑ m ∈ Finset.Icc 1 n, ∫⁻ y, (S ^ m) y A ∂((Qa ∘ₖ (Qr ^ j)) x) := fun j hj ↦ by
        have hj_lt : j < n := Finset.mem_range.mp hj
        have hlt : n - 1 - j < n := by omega
        have hsub : Finset.Icc 1 (n - 1 - j + 1) ⊆ Finset.Icc 1 n :=
          Finset.Icc_subset_Icc_right (by omega)
        calc ∫⁻ y, (Qa ∘ₖ (Q ^ (n - 1 - j))) y A ∂((Qa ∘ₖ (Qr ^ j)) x)
          _ ≤ ∫⁻ y, (∑ m ∈ Finset.Icc 1 (n - 1 - j + 1), (S ^ m) y A) ∂((Qa ∘ₖ (Qr ^ j)) x) :=
              lintegral_mono fun y ↦ ih (n - 1 - j) hlt y
          _ ≤ ∫⁻ y, (∑ m ∈ Finset.Icc 1 n, (S ^ m) y A) ∂((Qa ∘ₖ (Qr ^ j)) x) :=
              lintegral_mono fun y ↦ Finset.sum_le_sum_of_subset hsub
          _ = ∑ m ∈ Finset.Icc 1 n, ∫⁻ y, (S ^ m) y A ∂((Qa ∘ₖ (Qr ^ j)) x) :=
              lintegral_sum_finset _ _ fun m _ ↦ (S ^ m).measurable_coe hA
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hcomp_S : (S ^ (m + 1)) x A =
          ∑' j : ℕ, ∫⁻ y, (S ^ m) y A ∂((Qa ∘ₖ (Qr ^ j)) x) := by
        rw [Kernel.pow_add S m 1, pow_one, Kernel.comp_apply' _ _ x hA]
        change ∫⁻ y, (S ^ m) y A ∂(rejectionSubKernel Q ρ x) = _
        rw [rejectionSubKernel_def, Kernel.sum_apply, lintegral_sum_measure]
      rw [hcomp_S]
      exact sum_le_tsum (Finset.range n)
    have hsplit_Icc : (S ^ 1) x A + ∑ m ∈ Finset.Icc 1 n, (S ^ (m + 1)) x A =
        ∑ m ∈ Finset.Icc 1 (n + 1), (S ^ m) x A := by
      have hset : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp)]
      congr 1
      exact Finset.sum_bij (fun m _ ↦ m + 1)
        (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, by simp only [Finset.mem_Icc] at hk ⊢; omega, by
          simp only [Finset.mem_Icc] at hk; omega⟩)
        (fun _ _ ↦ rfl)
    rw [htele, ← hsplit_Icc]
    exact add_le_add hfirst hsecond

/-- Accessibility lift from `Q` to `rejectionSubKernel Q ρ` for any measurable set `A` on which
`ρ` is bounded away from zero (`∀ x ∈ A, ε_A ≤ ρ x` with `0 < ε_A`). -/
theorem isAccessibleSet_rejectionSubKernel (Q : Kernel X X) {ρ : X → ℝ} (hρ : Measurable ρ)
    (hIcc : ∀ y, ρ y ∈ Icc 0 1) {A : Set X} (hA : MeasurableSet A) {ε_A : ℝ} (hε : 0 < ε_A)
    (hlo : ∀ x ∈ A, ε_A ≤ ρ x) (hacc : IsAccessibleSet Q A) :
    IsAccessibleSet (rejectionSubKernel Q ρ) A := by
  intro x
  obtain ⟨n, hn⟩ := hacc x
  rcases n with _ | n
  · refine ⟨0, ?_⟩
    simpa using hn
  · have hQa_pos : 0 < (rejectionAcceptKernel Q ρ ∘ₖ (Q ^ n)) x A := by
      have h1 : ENNReal.ofReal ε_A * (Q ^ (n + 1)) x A ≤
          (rejectionAcceptKernel Q ρ ∘ₖ (Q ^ n)) x A := by
        rw [add_comm n 1, Kernel.pow_add Q 1 n, pow_one, Kernel.comp_apply' _ _ x hA,
          Kernel.comp_apply' _ _ x hA, ← lintegral_const_mul _ (Q.measurable_coe hA)]
        refine lintegral_mono fun y ↦ ?_
        rw [rejectionAcceptKernel_apply_of_le_one Q hρ (fun z ↦ (hIcc z).2) y,
          withDensity_apply _ hA, ← setLIntegral_const]
        exact setLIntegral_mono' hA fun z hz ↦ ENNReal.ofReal_le_ofReal (hlo z hz)
      exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hε).ne' hn.ne').trans_le h1
    have hsum_pos := hQa_pos.trans_le (rejectionAcceptKernel_comp_pow_le_sum Q hρ hIcc hA n x)
    by_contra hall
    push Not at hall
    have h0 : ∑ m ∈ Finset.Icc 1 (n + 1), (rejectionSubKernel Q ρ ^ m) x A = 0 :=
      Finset.sum_eq_zero fun m _ ↦ nonpos_iff_eq_zero.mp (hall m)
    exact hsum_pos.ne' h0

/-- Accessibility lift from `Q` to `imcAcceptKernel Q R₀` when `repAcceptProb R₀` is bounded away
from zero on `A`. -/
theorem isAccessibleSet_imcAcceptKernel {Q : Kernel X X} {R₀ : Kernel X ℕ}
    [IsSubMarkovKernel R₀] {A : Set X} (hA : MeasurableSet A) {ε_A : ℝ} (hε : 0 < ε_A)
    (hlo : ∀ x ∈ A, ε_A ≤ repAcceptProb R₀ x) (hacc : IsAccessibleSet Q A) :
    IsAccessibleSet (imcAcceptKernel Q R₀) A := by
  rw [imcAcceptKernel_def]
  exact isAccessibleSet_rejectionSubKernel Q (measurable_repAcceptProb R₀)
    (repAcceptProb_mem_Icc R₀) hA hε hlo hacc

private lemma tsum_antidiag_nat (F : ℕ → ℕ → ℝ≥0∞) :
    (∑' n' : ℕ, ∑' ℓ : ℕ, F n' ℓ) =
      ∑' M : ℕ, ∑ n' ∈ Finset.range (M + 1), F n' (M - n') := by
  have h1 : ∀ n' : ℕ, (∑' ℓ : ℕ, F n' ℓ) =
      ∑' M : ℕ, ∑' ℓ : ℕ, if M = n' + ℓ then F n' (M - n') else 0 := fun n' ↦ by
    have hpt : ∀ ℓ : ℕ, F n' ℓ = ∑' M : ℕ, if M = n' + ℓ then F n' (M - n') else 0 := fun ℓ ↦ by
      rw [tsum_eq_single (n' + ℓ) (fun M hM ↦ ite_eq_right_iff.mpr fun h ↦ (hM h).elim),
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Nat.add_sub_cancel_left]
    rw [tsum_congr hpt, tsum_comm]
  rw [tsum_congr h1, tsum_comm]
  refine tsum_congr fun M ↦ ?_
  have hinner : ∀ n' : ℕ, (∑' ℓ : ℕ, if M = n' + ℓ then F n' (M - n') else 0) =
      if n' < M + 1 then F n' (M - n') else 0 := fun n' ↦ by
    by_cases hlt : n' < M + 1
    · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hlt).elim,
        tsum_eq_single (M - n') (fun ℓ hℓ ↦ ite_eq_right_iff.mpr fun heq ↦ (hℓ (by omega)).elim),
        ite_eq_left_iff.mpr fun hnot ↦ (hnot (by omega)).elim]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hlt h).elim]
      exact tsum_eq_zero_iff.mpr fun ℓ ↦ ite_eq_right_iff.mpr fun heq ↦ (hlt (by omega)).elim
  rw [tsum_congr hinner, tsum_eq_sum (s := Finset.range (M + 1)) (fun n' hn' ↦
    ite_eq_right_iff.mpr fun hlt ↦ (hn' (Finset.mem_range.mpr hlt)).elim)]
  exact Finset.sum_congr rfl fun n' hn' ↦
    ite_eq_left_iff.mpr fun hnot ↦ (hnot (Finset.mem_range.mp hn')).elim

private lemma imcAcceptKernel_pow_le_tsum_imcKernel_pow (Q : Kernel X X) [IsSubMarkovKernel Q]
    (R₀ : Kernel X ℕ) {A : Set X} (hA : MeasurableSet A) :
    ∀ (m : ℕ) (x : X), (imcAcceptKernel Q R₀ ^ m) x A ≤
      ∑' ℓ : ℕ, (imcKernel Q R₀ ^ ℓ) (x, 0) (A ×ˢ {0})
  | 0, x => by
    have hB : MeasurableSet (A ×ˢ ({0} : Set ℕ)) := hA.prod (measurableSet_singleton 0)
    have h0 : (imcAcceptKernel Q R₀ ^ 0) x A = (imcKernel Q R₀ ^ 0) (x, 0) (A ×ˢ {0}) := by
      simp only [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply' _ hA,
        Measure.dirac_apply' _ hB]
      by_cases hx : x ∈ A <;> simp [hx]
    rw [h0]
    exact le_tsum (fun ℓ ↦ (imcKernel Q R₀ ^ ℓ) (x, 0) (A ×ˢ {0})) 0
  | m + 1, x => by
    let S := imcAcceptKernel Q R₀
    let R := remRepKernel R₀
    let P := imcKernel Q R₀
    let B : Set (X × ℕ) := A ×ˢ {0}
    have hB : MeasurableSet B := hA.prod (measurableSet_singleton 0)
    rw [Kernel.pow_add S m 1, pow_one, Kernel.comp_apply' _ _ x hA]
    have hih : ∫⁻ x', (S ^ m) x' A ∂(S x) ≤
        ∫⁻ x', (∑' ℓ : ℕ, (P ^ ℓ) (x', 0) B) ∂(S x) :=
      lintegral_mono fun x' ↦ imcAcceptKernel_pow_le_tsum_imcKernel_pow Q R₀ hA m x'
    have hm_P : ∀ ℓ : ℕ, Measurable fun x' : X ↦ (P ^ ℓ) (x', 0) B :=
      fun ℓ ↦ ((P ^ ℓ).measurable_coe hB).comp (measurable_id.prodMk measurable_const)
    have hexpand : ∫⁻ x', (∑' ℓ : ℕ, (P ^ ℓ) (x', 0) B) ∂(S x) =
        ∑' n' : ℕ, ∑' ℓ : ℕ, ∫⁻ x', R x' {n'} * (P ^ ℓ) (x', 0) B ∂(S x) := by
      rw [lintegral_tsum fun ℓ ↦ (hm_P ℓ).aemeasurable]
      have hR1 : ∀ (ℓ : ℕ) (x' : X), (P ^ ℓ) (x', 0) B =
          ∑' n' : ℕ, R x' {n'} * (P ^ ℓ) (x', 0) B := fun ℓ x' ↦ by
        rw [ENNReal.tsum_mul_right]
        have hsum1 : ∑' n' : ℕ, R x' {n'} = 1 := by
          have h1 : (1 : ℝ≥0∞) = ∫⁻ _, (1 : ℝ≥0∞) ∂(R x') := by simp
          rw [h1, lintegral_countable' (fun _ : ℕ ↦ (1 : ℝ≥0∞))]
          simp
        rw [hsum1, one_mul]
      have hterm_eq : ∀ ℓ : ℕ, ∫⁻ x', (P ^ ℓ) (x', 0) B ∂(S x) =
          ∑' n' : ℕ, ∫⁻ x', R x' {n'} * (P ^ ℓ) (x', 0) B ∂(S x) := fun ℓ ↦ by
        rw [lintegral_congr (hR1 ℓ)]
        exact lintegral_tsum fun n' ↦
          Measurable.aemeasurable
            ((R.measurable_coe (measurableSet_singleton n')).mul (hm_P ℓ))
      rw [tsum_congr hterm_eq, tsum_comm]
    have hM_bound : ∀ M : ℕ,
        (∑ n' ∈ Finset.range (M + 1), ∫⁻ x', R x' {n'} * (P ^ (M - n')) (x', 0) B ∂(S x)) ≤
          (P ^ (M + 1)) (x, 0) B := fun M ↦ by
      have hp1 : (P ^ (M + 1)) (x, 0) B =
          ∑' n' : ℕ, ∫⁻ x', R x' {n'} * (P ^ M) (x', n') B ∂(S x) := by
        rw [Kernel.pow_add P M 1, pow_one, Kernel.comp_apply' _ _ (x, 0) hB,
          lintegral_imcKernel_zero Q R₀ ((P ^ M).measurable_coe hB) x]
      rw [hp1]
      have hsub_sum : ∑ n' ∈ Finset.range (M + 1),
            (∫⁻ x', R x' {n'} * (P ^ M) (x', n') B ∂(S x)) ≤
          ∑' n' : ℕ, ∫⁻ x', R x' {n'} * (P ^ M) (x', n') B ∂(S x) :=
        sum_le_tsum (Finset.range (M + 1))
      refine (Finset.sum_le_sum fun n' hn' ↦ ?_).trans hsub_sum
      have hleM : n' ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn')
      refine lintegral_mono fun x' ↦ ?_
      have hcountdown : (P ^ M) (x', n') B = (P ^ (M - n')) (x', 0) B := by
        conv_lhs => rw [← Nat.sub_add_cancel hleM]
        rw [Kernel.pow_add P (M - n') n', Kernel.comp_apply,
          imcKernel_pow_self_eq_dirac_zero Q R₀ x' n',
          Measure.dirac_bind (Kernel.measurable _)]
      rw [hcountdown]
    calc ∫⁻ x', (S ^ m) x' A ∂(S x)
      _ ≤ ∑' n' : ℕ, ∑' ℓ : ℕ, ∫⁻ x', R x' {n'} * (P ^ ℓ) (x', 0) B ∂(S x) := hih.trans_eq hexpand
      _ = ∑' M : ℕ, ∑ n' ∈ Finset.range (M + 1),
            ∫⁻ x', R x' {n'} * (P ^ (M - n')) (x', 0) B ∂(S x) :=
          tsum_antidiag_nat _
      _ ≤ ∑' M : ℕ, (P ^ (M + 1)) (x, 0) B := tsum_le_tsum hM_bound
      _ ≤ ∑' ℓ : ℕ, (P ^ ℓ) (x, 0) B := by
          conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
          exact le_add_self

/-- Accessibility lift from `imcAcceptKernel Q R₀` on `A` to `imcKernel Q R₀` on `A ×ˢ {0}`. -/
theorem isAccessibleSet_imcKernel_of_imcAcceptKernel {Q : Kernel X X} [IsSubMarkovKernel Q]
    {R₀ : Kernel X ℕ} {A : Set X} (hA : MeasurableSet A)
    (haccS : IsAccessibleSet (imcAcceptKernel Q R₀) A) :
    IsAccessibleSet (imcKernel Q R₀) (A ×ˢ {0}) := by
  rintro ⟨x, k⟩
  obtain ⟨m, hm⟩ := haccS x
  have htsum_pos : 0 < ∑' ℓ : ℕ, (imcKernel Q R₀ ^ ℓ) (x, 0) (A ×ˢ {0}) :=
    hm.trans_le (imcAcceptKernel_pow_le_tsum_imcKernel_pow Q R₀ hA m x)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, 0 < (imcKernel Q R₀ ^ ℓ) (x, 0) (A ×ˢ {0}) := by
    by_contra hall; push Not at hall
    exact htsum_pos.ne' (tsum_eq_zero_iff.mpr fun ℓ ↦ nonpos_iff_eq_zero.mp (hall ℓ))
  refine ⟨ℓ + k, ?_⟩
  rw [Kernel.pow_add (imcKernel Q R₀) ℓ k, Kernel.comp_apply,
    imcKernel_pow_self_eq_dirac_zero Q R₀ x k,
    Measure.dirac_bind (Kernel.measurable _)]
  exact hℓ

/-- Accessibility lift from `Q` on `A` to `imcKernel Q R₀` on `A ×ˢ {0}` whenever
`repAcceptProb R₀` is bounded away from zero on `A`. -/
theorem isAccessibleSet_imcKernel_prod_zero {Q : Kernel X X} [IsSubMarkovKernel Q]
    {R₀ : Kernel X ℕ} [IsSubMarkovKernel R₀] {A : Set X} (hA : MeasurableSet A)
    {ε_A : ℝ} (hε : 0 < ε_A) (hlo : ∀ x ∈ A, ε_A ≤ repAcceptProb R₀ x)
    (hacc : IsAccessibleSet Q A) :
    IsAccessibleSet (imcKernel Q R₀) (A ×ˢ {0}) :=
  isAccessibleSet_imcKernel_of_imcAcceptKernel hA (isAccessibleSet_imcAcceptKernel hA hε hlo hacc)

end RejectionAccessibility

end Accessibility

/-! ### 4. `[Nontrivial]` Positive and Negative Witnesses on `Bool` -/

section BasicWitnesses

/-- Concrete `[Nontrivial]` positive witness on `Bool` simultaneously satisfying
`HasUniformExpRepMoment` and `IsAccessibleSet` on `imcKernel Q R₀`. -/
theorem exists_nontrivial_accessible_expRepMoment_bool :
    ∃ (Q : Kernel Bool Bool) (_ : IsMarkovKernel Q) (R₀ : Kernel Bool ℕ) (_ : IsMarkovKernel R₀),
      Nontrivial Bool ∧ HasUniformExpRepMoment R₀ ∧
      IsAccessibleSet Q (imcAcceptSet R₀ (1 / 2)) ∧
      IsAccessibleSet (imcKernel Q R₀) (imcAcceptSet R₀ (1 / 2) ×ˢ {0}) := by
  let π₀ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have : IsProbabilityMeasure π₀ := ⟨by simp [π₀, ENNReal.inv_two_add_inv_two]⟩
  let Q : Kernel Bool Bool := Kernel.const Bool π₀
  let R₀ : Kernel Bool ℕ := Kernel.const Bool (Measure.dirac 1)
  have hmom : HasUniformExpRepMoment R₀ :=
    ⟨2, one_lt_two, ENNReal.ofReal 2, ENNReal.ofReal_lt_top, fun _ ↦ by simp [R₀]⟩
  have hρ1 : ∀ b : Bool, repAcceptProb R₀ b = 1 := fun b ↦ by
    rw [repAcceptProb_eq_one_sub_zero R₀ b]; simp [R₀]
  have hC_univ : imcAcceptSet R₀ (1 / 2) = Set.univ := by
    ext b; simp only [mem_univ, iff_true, mem_imcAcceptSet_iff, hρ1 b]; norm_num
  have haccQ : IsAccessibleSet Q (imcAcceptSet R₀ (1 / 2)) := fun _ ↦ ⟨1, by
    rw [pow_one, hC_univ]; dsimp only [Q]; rw [Kernel.const_apply, measure_univ]
    exact zero_lt_one⟩
  exact ⟨Q, inferInstance, R₀, inferInstance, inferInstance, hmom, haccQ,
    isAccessibleSet_imcKernel_prod_zero (measurableSet_imcAcceptSet R₀ _) (by norm_num)
      (fun _ hx ↦ mem_imcAcceptSet_iff.mp hx) haccQ⟩

/-- Concrete `[Nontrivial]` negative witness on `Bool` refuting `HasUniformExpRepMoment`. -/
theorem exists_not_hasUniformExpRepMoment_bool :
    ∃ R₀ : Kernel Bool ℕ, Nontrivial Bool ∧ IsMarkovKernel R₀ ∧ ¬ HasUniformExpRepMoment R₀ := by
  let μ : Measure ℕ :=
    Measure.sum fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) • Measure.dirac (k * k)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.sum_apply _ .univ]
    simp only [smul_apply, Measure.dirac_apply' _ .univ, indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    have hsumm : Summable fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hfn : (fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1))) =
        fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) :=
      funext fun k ↦ by rw [pow_succ']
    rw [hfn, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num⟩
  let R₀ : Kernel Bool ℕ := Kernel.const Bool μ
  refine ⟨R₀, inferInstance, inferInstance, ?_⟩
  rintro ⟨β₀, hβ₀, M, hM_lt, hM_all⟩
  have hβ1 : 0 < β₀ - 1 := sub_pos.mpr hβ₀
  set K : ℕ := ⌊1 / (β₀ - 1)⌋₊ + 1
  have h2_le : 2 ≤ β₀ ^ K := by
    have h1 := (div_lt_iff₀ hβ1).mp (Nat.lt_floor_add_one (1 / (β₀ - 1)))
    have h2 := one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ β₀) K
    dsimp only [K] at h2 ⊢
    push_cast at h2
    linarith
  have hterm_ge : ∀ k ≥ K,
      ENNReal.ofReal (1 / 2) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) * ENNReal.ofReal (β₀ ^ (k * k)) := fun k hk ↦ by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk_pow : (2 : ℝ) ^ k ≤ β₀ ^ (k * k) := by
      calc (2 : ℝ) ^ k ≤ (β₀ ^ K) ^ k := pow_le_pow_left₀ zero_le_two h2_le k
        _ = β₀ ^ (K * k) := (pow_mul β₀ K k).symm
        _ ≤ β₀ ^ (k * k) := pow_le_pow_right₀ hβ₀.le (Nat.mul_le_mul_right k hk)
    calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ k := by
          rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
      _ ≤ (1 / 2 : ℝ) ^ (k + 1) * β₀ ^ (k * k) :=
          mul_le_mul_of_nonneg_left hk_pow (by positivity)
  set J : ℕ := ⌊2 * M.toReal⌋₊ + 1
  have hsum_le : (J : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤ M := by
    have hM_true := hM_all true
    simp only [R₀, Kernel.const_apply, μ, lintegral_sum_measure, lintegral_smul_measure,
      lintegral_dirac, smul_eq_mul] at hM_true
    calc (J : ℝ≥0∞) * ENNReal.ofReal (1 / 2)
      _ = ∑ _k ∈ Finset.Ico K (K + J), ENNReal.ofReal (1 / 2) := by simp
      _ ≤ ∑ k ∈ Finset.Ico K (K + J),
            ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) * ENNReal.ofReal (β₀ ^ (k * k)) :=
          Finset.sum_le_sum fun k hk ↦ hterm_ge k (Finset.mem_Ico.mp hk).1
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) * ENNReal.ofReal (β₀ ^ (k * k)) :=
          sum_le_tsum _
      _ ≤ M := hM_true
  have hgt : M < (J : ℝ≥0∞) * ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_toReal hM_lt.ne, ← ENNReal.ofReal_natCast J,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg J)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    have := Nat.lt_floor_add_one (2 * M.toReal)
    dsimp only [J]; push_cast; linarith
  exact hgt.not_ge hsum_le

/-- Concrete `[Nontrivial]` negative witness on `Bool` refuting `IsAccessibleSet`. -/
theorem exists_not_isAccessibleSet_bool :
    ∃ (Q : Kernel Bool Bool) (A : Set Bool),
      Nontrivial Bool ∧ IsMarkovKernel Q ∧ A.Nonempty ∧ ¬ IsAccessibleSet Q A := by
  refine ⟨Kernel.id, {true}, inferInstance, inferInstance, ⟨true, rfl⟩, fun hacc ↦ ?_⟩
  obtain ⟨n, hn⟩ := hacc false
  rw [← Kernel.one_def, one_pow n, Kernel.one_def, Kernel.id_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _)] at hn
  simp at hn

end BasicWitnesses

end Papers.arxiv_2207_08271
