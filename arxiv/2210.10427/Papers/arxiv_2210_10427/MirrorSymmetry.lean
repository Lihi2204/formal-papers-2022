module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oriane Blondel, "A note on the antisymmetry
   in the speed of a random walk in reversible dynamic random environment", arXiv:2210.10427,
   https://arxiv.org/abs/2210.10427, DOI: https://doi.org/10.1214/23-ecp514. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2210_10427.ContinuousWalkDefs

import Mathlib.Probability.IdentDistribIndep

/-!
# Jump Probabilities, Spatial Mirror Symmetry, and Asynchronous Crossing Witness

This module formalizes three structural observations accompanying Theorem 1 in
`arxiv-2210.10427`:

1. **Figure 1 jump laws** (`antisymmetry.tex`, L67–L75, L141–L147): for
   `ε ∈ [-1/2, 1/2]` and `U ~ Unif([0, 1])`, `discreteDir ε true U = ±1` with probability
   `1/2 ± ε` and `discreteDir ε false U = ±1` with probability `1/2 ∓ ε`.
2. **Spatial mirror symmetry characterization** (`antisymmetry.tex`, L86): under the reflection
   `x ↦ -x` (`mirrorConfig`, `mirrorDiscreteEnv`), the negated walk `-X^{0,-ε}` in `η` has the
   same distribution as `X^{0,ε}` in the mirror environment, so `v(-ε) = -v(ε)` holds if and
   only if `X^{0,ε}` has the same speed in `η` and its mirror image. In particular, any
   mirror-invariant environment satisfies `v(-ε) = -v(ε)`.
3. **Asynchronous vertex-clock crossing witness** (`antisymmetry.tex`, Remark at L237–L239):
   explicit 4-ring asynchronous trajectory counterexample showing that non-simultaneous jumps
   from neighboring sites can cause forward and backward walks with the same initial parity to
   cross.

## Main declarations

- `Papers.«arxiv-2210.10427».prob_discreteDir_true_eq_one`,
  `Papers.«arxiv-2210.10427».prob_discreteDir_true_eq_neg_one`,
  `Papers.«arxiv-2210.10427».prob_discreteDir_false_eq_one`,
  `Papers.«arxiv-2210.10427».prob_discreteDir_false_eq_neg_one`: exact jump probabilities of
  Figure 1.
- `Papers.«arxiv-2210.10427».mirrorConfig`,
  `Papers.«arxiv-2210.10427».mirrorDiscreteEnv`,
  `Papers.«arxiv-2210.10427».mirrorContEnv`: spatial reflection `x ↦ -x` on configurations and
  environments.
- `Papers.«arxiv-2210.10427».identDistrib_neg_discreteWalk_mirror`,
  `Papers.«arxiv-2210.10427».discrete_antisymmetry_iff_mirror_speed`,
  `Papers.«arxiv-2210.10427».discrete_antisymmetry_of_mirrorInvariant`: mirror symmetry
  equivalence and immediate antisymmetry for mirror-invariant environments.
- `Papers.«arxiv-2210.10427».asyncStepForward`,
  `Papers.«arxiv-2210.10427».asyncStepBackward`,
  `Papers.«arxiv-2210.10427».exists_async_crossing_witness`: explicit crossing counterexample for
  asynchronous vertex clocks.

## Source correspondence

- `antisymmetry.tex`:
  - Figure 1 (L67–L75) and Section 2.2 (L141–L147):
    `prob_discreteDir_*`.
  - Section 1, mirror symmetry discussion (L86): `mirrorConfig`, `mirrorDiscreteEnv`,
    `identDistrib_neg_discreteWalk_mirror`, `discrete_antisymmetry_iff_mirror_speed`,
    `discrete_antisymmetry_of_mirrorInvariant`.
  - Section 3, Remark on asynchronous vertex clocks (L237–L239):
    `exists_async_crossing_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2210_10427

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

/-! ### Exact jump probabilities (Figure 1) -/

section JumpProbabilities

private lemma uniform_Iic_measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : pdf.IsUniform U (Set.Icc (0 : ℝ) 1) P) {c : ℝ}
    (_hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    P {ω | U ω ≤ c} = ENNReal.ofReal c := by
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic c = Set.Icc (0 : ℝ) c := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.trans hc1⟩, h3⟩⟩
  change P (U ⁻¹' Set.Iic c) = ENNReal.ofReal c
  rw [hU.measure_preimage measurableSet_Iic, hinter, Real.volume_Icc, Real.volume_Icc,
    sub_zero, sub_zero, ENNReal.ofReal_one, div_one]

private lemma uniform_Ioi_measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : pdf.IsUniform U (Set.Icc (0 : ℝ) 1) P) {c : ℝ}
    (hc0 : 0 ≤ c) (_hc1 : c ≤ 1) :
    P {ω | c < U ω} = ENNReal.ofReal (1 - c) := by
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Ioi c = Set.Ioc c 1 := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hc0.trans h1.le, h2⟩, h1⟩⟩
  change P (U ⁻¹' Set.Ioi c) = ENNReal.ofReal (1 - c)
  rw [hU.measure_preimage measurableSet_Ioi, hinter, Real.volume_Ioc, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_one, div_one]

/-- Jump-right probability `1/2 + ε` on an occupied site. -/
theorem prob_discreteDir_true_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : pdf.IsUniform U (Set.Icc (0 : ℝ) 1) P)
    {ε : ℝ} (hε1 : -1 / 2 ≤ ε) (hε2 : ε ≤ 1 / 2) :
    P {ω | discreteDir ε true (U ω) = 1} = ENNReal.ofReal (1 / 2 + ε) := by
  have hset : {ω | discreteDir ε true (U ω) = 1} = {ω | U ω ≤ 1 / 2 + ε} := by
    ext ω
    simp only [Set.mem_ofPred_eq, discreteDir_true]
    split_ifs with h
    · exact iff_of_true (by decide) h
    · exact iff_of_false (by decide) h
  rw [hset]
  exact uniform_Iic_measure hU (by linarith) (by linarith)

/-- Jump-left probability `1/2 - ε` on an occupied site. -/
theorem prob_discreteDir_true_eq_neg_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : pdf.IsUniform U (Set.Icc (0 : ℝ) 1) P)
    {ε : ℝ} (hε1 : -1 / 2 ≤ ε) (hε2 : ε ≤ 1 / 2) :
    P {ω | discreteDir ε true (U ω) = -1} = ENNReal.ofReal (1 / 2 - ε) := by
  have hset : {ω | discreteDir ε true (U ω) = -1} = {ω | 1 / 2 + ε < U ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, discreteDir_true, one_div]
    split_ifs with h
    · exact ⟨fun h1 ↦ False.elim (by omega), fun h2 ↦ False.elim (not_lt.mpr h h2)⟩
    · exact ⟨fun _ ↦ lt_of_not_ge h, fun _ ↦ rfl⟩
  rw [hset, show (1 / 2 - ε : ℝ) = 1 - (1 / 2 + ε) by ring]
  exact uniform_Ioi_measure hU (by linarith) (by linarith)

/-- Jump-right probability `1/2 - ε` on an empty site. -/
theorem prob_discreteDir_false_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : pdf.IsUniform U (Set.Icc (0 : ℝ) 1) P)
    {ε : ℝ} (hε1 : -1 / 2 ≤ ε) (hε2 : ε ≤ 1 / 2) :
    P {ω | discreteDir ε false (U ω) = 1} = ENNReal.ofReal (1 / 2 - ε) := by
  have hset : {ω | discreteDir ε false (U ω) = 1} = {ω | U ω ≤ 1 / 2 - ε} := by
    ext ω
    simp only [Set.mem_ofPred_eq, discreteDir_false]
    split_ifs with h
    · exact iff_of_true (by decide) h
    · exact iff_of_false (by decide) h
  rw [hset]
  exact uniform_Iic_measure hU (by linarith) (by linarith)

/-- Jump-left probability `1/2 + ε` on an empty site. -/
theorem prob_discreteDir_false_eq_neg_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : pdf.IsUniform U (Set.Icc (0 : ℝ) 1) P)
    {ε : ℝ} (hε1 : -1 / 2 ≤ ε) (hε2 : ε ≤ 1 / 2) :
    P {ω | discreteDir ε false (U ω) = -1} = ENNReal.ofReal (1 / 2 + ε) := by
  have hset : {ω | discreteDir ε false (U ω) = -1} = {ω | 1 / 2 - ε < U ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, discreteDir_false, one_div]
    split_ifs with h
    · exact ⟨fun h1 ↦ False.elim (by omega), fun h2 ↦ False.elim (not_lt.mpr h h2)⟩
    · exact ⟨fun _ ↦ lt_of_not_ge h, fun _ ↦ rfl⟩
  rw [hset, show (1 / 2 + ε : ℝ) = 1 - (1 / 2 - ε) by ring]
  exact uniform_Ioi_measure hU (by linarith) (by linarith)

end JumpProbabilities

/-! ### Spatial mirror symmetry `x ↦ -x` and speed equivalence -/

section MirrorSymmetry

/-- Spatial mirror reflection `x ↦ -x` on Boolean spin configurations `ℤ → Bool`. -/
def mirrorConfig (ζ : ℤ → Bool) (x : ℤ) : Bool :=
  ζ (-x)

/-- Definitional expansion of `mirrorConfig`. -/
theorem mirrorConfig_def (ζ : ℤ → Bool) : mirrorConfig ζ = fun x ↦ ζ (-x) := rfl

/-- Evaluation of `mirrorConfig` at `x : ℤ`. -/
@[simp, grind =]
theorem mirrorConfig_apply (ζ : ℤ → Bool) (x : ℤ) : mirrorConfig ζ x = ζ (-x) := rfl

/-- Spatial mirror reflection is an involution on `ℤ → Bool`. -/
@[simp, grind =]
theorem mirrorConfig_mirrorConfig (ζ : ℤ → Bool) :
    mirrorConfig (mirrorConfig ζ) = ζ := by
  ext x
  simp

/-- Spatial mirror reflection `mirrorConfig` is measurable on `ℤ → Bool`. -/
@[fun_prop]
theorem measurable_mirrorConfig : Measurable mirrorConfig :=
  measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (-x)

/-- Spatial mirror reflection applied pointwise to a discrete-time environment. -/
def mirrorDiscreteEnv {Ω : Type*} (η : ℕ → Ω → ℤ → Bool) (n : ℕ) (ω : Ω) : ℤ → Bool :=
  mirrorConfig (η n ω)

/-- Definitional expansion of `mirrorDiscreteEnv`. -/
theorem mirrorDiscreteEnv_def {Ω : Type*} (η : ℕ → Ω → ℤ → Bool) (n : ℕ) (ω : Ω) :
    mirrorDiscreteEnv η n ω = mirrorConfig (η n ω) := rfl

/-- Evaluation of `mirrorDiscreteEnv` at site `x : ℤ`. -/
@[simp, grind =]
theorem mirrorDiscreteEnv_apply {Ω : Type*} (η : ℕ → Ω → ℤ → Bool) (n : ℕ) (ω : Ω) (x : ℤ) :
    mirrorDiscreteEnv η n ω x = η n ω (-x) := rfl

/-- Spatial mirror reflection applied pointwise to a continuous-time environment. -/
def mirrorContEnv {Ω : Type*} (η : ℝ≥0 → Ω → ℤ → Bool) (t : ℝ≥0) (ω : Ω) : ℤ → Bool :=
  mirrorConfig (η t ω)

/-- Definitional expansion of `mirrorContEnv`. -/
theorem mirrorContEnv_def {Ω : Type*} (η : ℝ≥0 → Ω → ℤ → Bool) (t : ℝ≥0) (ω : Ω) :
    mirrorContEnv η t ω = mirrorConfig (η t ω) := rfl

/-- Evaluation of `mirrorContEnv` at site `x : ℤ`. -/
@[simp, grind =]
theorem mirrorContEnv_apply {Ω : Type*} (η : ℝ≥0 → Ω → ℤ → Bool) (t : ℝ≥0) (ω : Ω) (x : ℤ) :
    mirrorContEnv η t ω x = η t ω (-x) := rfl

/-- Spatial mirror reflection preserves right-continuity of `t ↦ η t ω`. -/
theorem isRightContinuous_mirrorContEnv {Ω : Type*} {η : ℝ≥0 → Ω → ℤ → Bool}
    (hη : ∀ ω, IsRightContinuous (fun t ↦ η t ω)) (ω : Ω) :
    IsRightContinuous (fun t ↦ mirrorContEnv η t ω) := by
  intro t
  refine continuousWithinAt_pi.mpr fun x ↦ ?_
  simpa only [mirrorContEnv_apply] using (continuousWithinAt_pi.mp (hη ω t)) (-x)

private lemma uniform_map_eq_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P) :
    P.map X = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [hX.map_eq, ProbabilityTheory.cond]
  simp [Real.volume_Icc]

private lemma identDistrib_one_sub_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P) :
    IdentDistrib (fun ω ↦ 1 - X ω) X P P := by
  let f : ℝ → ℝ := fun u ↦ 1 - u
  have hf : Measurable f := measurable_const.sub measurable_id
  have hmp : MeasurePreserving f (volume : Measure ℝ) (volume : Measure ℝ) :=
    Measure.measurePreserving_sub_left volume 1
  have hmap : (volume.restrict (Set.Icc (0 : ℝ) 1)).map f =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
    ext s hs
    rw [Measure.map_apply hf hs, Measure.restrict_apply (hf hs), Measure.restrict_apply hs]
    have hpre : f ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 = f ⁻¹' (s ∩ Set.Icc (0 : ℝ) 1) := by
      ext u
      simp only [f, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
    rw [hpre]
    exact hmp.measure_preimage (hs.inter measurableSet_Icc).nullMeasurableSet
  refine ⟨(measurable_const.sub hX_meas).aemeasurable, hX_meas.aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ 1 - X ω) = f ∘ X := rfl
  rw [hcomp, ← Measure.map_map hf hX_meas, uniform_map_eq_Icc hX, hmap]

private lemma ae_ne_uniform_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P) (c : ℝ) :
    ∀ᵐ ω ∂P, X ω ≠ c := by
  rw [ae_iff, show {ω | ¬ X ω ≠ c} = X ⁻¹' {c} by ext ω; simp]
  rw [hX.measure_preimage (measurableSet_singleton c), Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, div_one]
  exact measure_mono_null Set.inter_subset_right Real.volume_singleton

/-- **Mirror symmetry distributional identity in discrete time**: for any environment `η` and
independent i.i.d. uniform `[0, 1]` draws `U`, the negated walk `-X^{0,-ε}` in `η` has the same
distribution in `ℕ → ℤ` as `X^{0,ε}` in the mirror environment `mirrorDiscreteEnv η`. -/
theorem identDistrib_neg_discreteWalk_mirror {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ε : ℝ) {η : ℕ → Ω → ℤ → Bool} {U : ℤ × ℕ → Ω → ℝ}
    (hη_meas : ∀ n, Measurable (η n)) (hU_meas : ∀ p, Measurable (U p))
    (hU_unif : ∀ p, pdf.IsUniform (U p) (Set.Icc (0 : ℝ) 1) P)
    (hU_indep : iIndepFun U P)
    (hUη_indep : IndepFun (fun ω p ↦ U p ω) (fun ω n ↦ η n ω) P) :
    IdentDistrib (fun ω n ↦ -discreteWalk (-ε) η U 0 n ω)
      (fun ω n ↦ discreteWalk ε (mirrorDiscreteEnv η) U 0 n ω) P P := by
  have := hU_indep.isProbabilityMeasure
  let κ : ℤ × ℕ → ℤ × ℕ := fun p ↦ (-p.1, p.2)
  have hκ : Function.Injective κ := by
    rintro ⟨x₁, k₁⟩ ⟨x₂, k₂⟩ h
    simp only [κ, Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  let U' : ℤ × ℕ → Ω → ℝ := fun p ω ↦ 1 - U (κ p) ω
  have hU'_id : IdentDistrib (fun ω p ↦ U' p ω) (fun ω p ↦ U p ω) P P := by
    have hind₁ : iIndepFun (fun p ω ↦ 1 - U (κ p) ω) P :=
      (hU_indep.precomp hκ).comp (fun _ u ↦ 1 - u) (fun _ ↦ measurable_const.sub measurable_id)
    refine IdentDistrib.pi (fun p ↦ ?_) hind₁ hU_indep
    refine (identDistrib_one_sub_uniform (hU_meas (κ p)) (hU_unif (κ p))).trans ?_
    exact ⟨(hU_meas (κ p)).aemeasurable, (hU_meas p).aemeasurable,
      (uniform_map_eq_Icc (hU_unif (κ p))).trans (uniform_map_eq_Icc (hU_unif p)).symm⟩
  let mFun : (ℕ → ℤ → Bool) → (ℕ → ℤ → Bool) := fun ζ n ↦ mirrorConfig (ζ n)
  have hmFun : Measurable mFun :=
    measurable_pi_iff.mpr fun n ↦ measurable_mirrorConfig.comp (measurable_pi_apply n)
  let rFun : (ℤ × ℕ → ℝ) → (ℤ × ℕ → ℝ) := fun u p ↦ 1 - u (κ p)
  have hrFun : Measurable rFun :=
    measurable_pi_iff.mpr fun p ↦ measurable_const.sub (measurable_pi_apply (κ p))
  have hmη : ∀ n, Measurable (mirrorDiscreteEnv η n) := fun n ↦
    measurable_mirrorConfig.comp (hη_meas n)
  have hmη_id : IdentDistrib (fun ω n ↦ mirrorDiscreteEnv η n ω)
      (fun ω n ↦ mirrorDiscreteEnv η n ω) P P :=
    IdentDistrib.refl (measurable_pi_iff.mpr hmη).aemeasurable
  have hind₁ : IndepFun (fun ω n ↦ mirrorDiscreteEnv η n ω) (fun ω p ↦ U' p ω) P :=
    hUη_indep.symm.comp hmFun hrFun
  have hind₂ : IndepFun (fun ω n ↦ mirrorDiscreteEnv η n ω) (fun ω p ↦ U p ω) P :=
    hUη_indep.symm.comp hmFun measurable_id
  have hpair := (hmη_id.prodMk hU'_id hind₁ hind₂).comp (measurable_discreteWalkDet ε 0)
  have hae_no : ∀ᵐ ω ∂P, ∀ p : ℤ × ℕ, U p ω ≠ 1 / 2 - ε ∧ U p ω ≠ 1 / 2 + ε := by
    rw [ae_all_iff]
    intro p
    exact (ae_ne_uniform_Icc (hU_unif p) (1 / 2 - ε)).and
      (ae_ne_uniform_Icc (hU_unif p) (1 / 2 + ε))
  have hae_lhs :
      (discreteWalkDet ε 0 ∘ fun ω ↦ ((fun n ↦ mirrorDiscreteEnv η n ω), (fun p ↦ U' p ω))) =ᵐ[P]
        fun ω n ↦ -discreteWalk (-ε) η U 0 n ω := by
    filter_upwards [hae_no] with ω hno
    ext n
    have harrow : ∀ y k,
        discreteDir ε (mirrorDiscreteEnv η k ω y) (U' (y, k) ω) =
          -discreteArrow (-ε) η U (-y) k ω := by
      intro y k
      have h1 : U (-y, k) ω ≠ 1 / 2 + (-ε) := by
        simpa [sub_eq_add_neg] using (hno (-y, k)).1
      have h2 : U (-y, k) ω ≠ 1 / 2 - (-ε) := by
        simpa [sub_neg_eq_add] using (hno (-y, k)).2
      have hneg := neg_discreteDir_eq (-ε) (η k ω (-y)) h1 h2
      rw [neg_neg] at hneg
      simpa [U', κ, mirrorDiscreteEnv_apply, discreteArrow_def] using hneg.symm
    have hdet :
        discreteWalkDet ε 0 ((fun n ↦ mirrorDiscreteEnv η n ω), (fun p ↦ U' p ω)) n =
          walkOfArrows (fun y k ↦ -discreteArrow (-ε) η U (-y) k ω) 0 n := by
      rw [discreteWalkDet_def]
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [walkOfArrows_succ, walkOfArrows_succ, ih]
        congr 1
        exact harrow _ k
    rw [Function.comp_apply, hdet]
    simpa [discreteWalk_def, neg_zero] using
      walkOfArrows_neg (fun y k ↦ discreteArrow (-ε) η U y k ω) 0 n
  have hrhs :
      (discreteWalkDet ε 0 ∘ fun ω ↦ ((fun n ↦ mirrorDiscreteEnv η n ω), (fun p ↦ U p ω))) =
        fun ω n ↦ discreteWalk ε (mirrorDiscreteEnv η) U 0 n ω := rfl
  rw [hrhs] at hpair
  exact (IdentDistrib.of_ae_eq hpair.aemeasurable_fst hae_lhs).symm.trans hpair

private lemma tendstoInMeasure_const_unique {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : Filter ι} [NeBot l] {f : ι → Ω → ℝ} {a b : ℝ}
    (ha : TendstoInMeasure P f l (fun _ ↦ a)) (hb : TendstoInMeasure P f l (fun _ ↦ b)) :
    a = b := by
  by_contra hne
  have hpos : 0 < |a - b| / 2 := half_pos (abs_sub_pos.mpr hne)
  have hta := (tendstoInMeasure_iff_dist.mp ha) (|a - b| / 2) hpos
  have htb := (tendstoInMeasure_iff_dist.mp hb) (|a - b| / 2) hpos
  have hsum : Tendsto (fun i ↦
      P {ω | |a - b| / 2 ≤ dist (f i ω) a} + P {ω | |a - b| / 2 ≤ dist (f i ω) b}) l (𝓝 0) := by
    simpa only [add_zero] using hta.add htb
  have hge : ∀ i, (1 : ℝ≥0∞) ≤
      P {ω | |a - b| / 2 ≤ dist (f i ω) a} + P {ω | |a - b| / 2 ≤ dist (f i ω) b} := by
    intro i
    calc
      (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P ({ω | |a - b| / 2 ≤ dist (f i ω) a} ∪ {ω | |a - b| / 2 ≤ dist (f i ω) b}) := by
        refine measure_mono fun ω _ ↦ ?_
        rw [Set.mem_union]
        by_contra! hnot
        have h1 : dist (f i ω) a < |a - b| / 2 := lt_of_not_ge hnot.1
        have h2 : dist (f i ω) b < |a - b| / 2 := lt_of_not_ge hnot.2
        have htri := dist_triangle_left a b (f i ω)
        rw [Real.dist_eq] at htri
        linarith
      _ ≤ _ := measure_union_le _ _
  have hlim : (1 : ℝ≥0∞) ≤ 0 := ge_of_tendsto hsum (Eventually.of_forall hge)
  exact absurd hlim (by simp)

/-- Equivalence between the weak LLN of `X^{0,-ε}` in `η` with speed `v₂` and the weak LLN of
`X^{0,ε}` in `mirrorDiscreteEnv η` with speed `-v₂`. -/
theorem tendstoInMeasure_mirrorDiscreteEnv_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ε : ℝ) {η : ℕ → Ω → ℤ → Bool} {U : ℤ × ℕ → Ω → ℝ}
    (hη_meas : ∀ n, Measurable (η n)) (hU_meas : ∀ p, Measurable (U p))
    (hU_unif : ∀ p, pdf.IsUniform (U p) (Set.Icc (0 : ℝ) 1) P)
    (hU_indep : iIndepFun U P)
    (hUη_indep : IndepFun (fun ω p ↦ U p ω) (fun ω n ↦ η n ω) P)
    (v₂ : ℝ) :
    TendstoInMeasure P (fun n ω ↦ (discreteWalk (-ε) η U 0 n ω : ℝ) / n) atTop (fun _ ↦ v₂) ↔
      TendstoInMeasure P
        (fun n ω ↦ (discreteWalk ε (mirrorDiscreteEnv η) U 0 n ω : ℝ) / n)
        atTop (fun _ ↦ -v₂) := by
  have hid := identDistrib_neg_discreteWalk_mirror ε hη_meas hU_meas hU_unif hU_indep hUη_indep
  have hmeas_eq (δ : ℝ) (n : ℕ) :
      P {ω | δ ≤ dist ((discreteWalk (-ε) η U 0 n ω : ℝ) / n) v₂} =
        P {ω | δ ≤ dist ((discreteWalk ε (mirrorDiscreteEnv η) U 0 n ω : ℝ) / n) (-v₂)} := by
    have hid_div :
        IdentDistrib (fun ω ↦ (-discreteWalk (-ε) η U 0 n ω : ℝ) / n)
          (fun ω ↦ (discreteWalk ε (mirrorDiscreteEnv η) U 0 n ω : ℝ) / n) P P := by
      have hid_n := (hid.comp (measurable_pi_apply n)).comp
        (measurable_of_countable (Int.cast : ℤ → ℝ))
      simpa only [Function.comp_def, Int.cast_neg] using hid_n.div_const (n : ℝ)
    let S : Set ℝ := {y | δ ≤ dist y (-v₂)}
    have hS : MeasurableSet S :=
      measurableSet_le measurable_const (measurable_id.dist measurable_const)
    have heq_set : {ω | δ ≤ dist ((discreteWalk (-ε) η U 0 n ω : ℝ) / n) v₂} =
        (fun ω ↦ (-discreteWalk (-ε) η U 0 n ω : ℝ) / n) ⁻¹' S := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, Real.dist_eq, neg_div]
      rw [show -((discreteWalk (-ε) η U 0 n ω : ℝ) / (n : ℝ)) - -v₂ =
        -((discreteWalk (-ε) η U 0 n ω : ℝ) / (n : ℝ) - v₂) by ring, abs_neg]
    rw [heq_set, hid_div.measure_mem_eq hS]
    rfl
  rw [tendstoInMeasure_iff_dist, tendstoInMeasure_iff_dist]
  constructor <;> intro h δ hδ
  · simpa only [← hmeas_eq δ] using h δ hδ
  · simpa only [hmeas_eq δ] using h δ hδ

/-- **Mirror symmetry characterization of speed antisymmetry**: `v₂ = -v₁` holds if and only if
the `ε`-walk has the same speed in `η` and in its mirror reflection `mirrorDiscreteEnv η`. -/
theorem discrete_antisymmetry_iff_mirror_speed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ε : ℝ) {η : ℕ → Ω → ℤ → Bool} {U : ℤ × ℕ → Ω → ℝ}
    (hη_meas : ∀ n, Measurable (η n)) (hU_meas : ∀ p, Measurable (U p))
    (hU_unif : ∀ p, pdf.IsUniform (U p) (Set.Icc (0 : ℝ) 1) P)
    (hU_indep : iIndepFun U P)
    (hUη_indep : IndepFun (fun ω p ↦ U p ω) (fun ω n ↦ η n ω) P)
    {v₁ v₂ v_mir : ℝ}
    (hv₂ : TendstoInMeasure P
      (fun n ω ↦ (discreteWalk (-ε) η U 0 n ω : ℝ) / n) atTop (fun _ ↦ v₂))
    (hvm : TendstoInMeasure P
      (fun n ω ↦ (discreteWalk ε (mirrorDiscreteEnv η) U 0 n ω : ℝ) / n) atTop (fun _ ↦ v_mir)) :
    v₂ = -v₁ ↔ v_mir = v₁ := by
  have := hU_indep.isProbabilityMeasure
  have hvm' := (tendstoInMeasure_mirrorDiscreteEnv_iff ε hη_meas hU_meas hU_unif
    hU_indep hUη_indep v₂).mp hv₂
  have heq : v_mir = -v₂ := tendstoInMeasure_const_unique hvm hvm'
  rw [heq]
  constructor <;> intro h <;> linarith

/-- **Immediate antisymmetry for mirror-invariant environments**: if `mirrorDiscreteEnv η` has the
same distribution as `η`, then `v₂ = -v₁` follows directly from spatial reflection without
invoking reversibility. -/
theorem discrete_antisymmetry_of_mirrorInvariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ε : ℝ) {η : ℕ → Ω → ℤ → Bool} {U : ℤ × ℕ → Ω → ℝ}
    (hη_meas : ∀ n, Measurable (η n)) (hU_meas : ∀ p, Measurable (U p))
    (hmirror : IdentDistrib (fun ω n ↦ mirrorDiscreteEnv η n ω) (fun ω n ↦ η n ω) P P)
    (hU_unif : ∀ p, pdf.IsUniform (U p) (Set.Icc (0 : ℝ) 1) P)
    (hU_indep : iIndepFun U P)
    (hUη_indep : IndepFun (fun ω p ↦ U p ω) (fun ω n ↦ η n ω) P)
    {v₁ v₂ : ℝ}
    (hv₁ : TendstoInMeasure P (fun n ω ↦ (discreteWalk ε η U 0 n ω : ℝ) / n) atTop (fun _ ↦ v₁))
    (hv₂ : TendstoInMeasure P
      (fun n ω ↦ (discreteWalk (-ε) η U 0 n ω : ℝ) / n) atTop (fun _ ↦ v₂)) :
    v₂ = -v₁ := by
  have := hU_indep.isProbabilityMeasure
  have hU_refl : IdentDistrib (fun ω p ↦ U p ω) (fun ω p ↦ U p ω) P P :=
    IdentDistrib.refl (measurable_pi_iff.mpr hU_meas).aemeasurable
  let mFun : (ℕ → ℤ → Bool) → (ℕ → ℤ → Bool) := fun ζ n ↦ mirrorConfig (ζ n)
  have hmFun : Measurable mFun :=
    measurable_pi_iff.mpr fun n ↦ measurable_mirrorConfig.comp (measurable_pi_apply n)
  have hind_mir : IndepFun (fun ω n ↦ mirrorDiscreteEnv η n ω) (fun ω p ↦ U p ω) P :=
    hUη_indep.symm.comp hmFun measurable_id
  have hwalk_id :=
    ((hmirror.prodMk hU_refl hind_mir hUη_indep.symm).comp (measurable_discreteWalkDet ε 0))
  have hvm : TendstoInMeasure P
      (fun n ω ↦ (discreteWalk ε (mirrorDiscreteEnv η) U 0 n ω : ℝ) / n) atTop (fun _ ↦ v₁) := by
    rw [tendstoInMeasure_iff_dist] at hv₁ ⊢
    intro δ hδ
    have heq (n : ℕ) :
        P {ω | δ ≤ dist ((discreteWalk ε (mirrorDiscreteEnv η) U 0 n ω : ℝ) / n) v₁} =
          P {ω | δ ≤ dist ((discreteWalk ε η U 0 n ω : ℝ) / n) v₁} := by
      have hid_div :
          IdentDistrib (fun ω ↦ (discreteWalk ε (mirrorDiscreteEnv η) U 0 n ω : ℝ) / n)
            (fun ω ↦ (discreteWalk ε η U 0 n ω : ℝ) / n) P P :=
        ((hwalk_id.comp (measurable_pi_apply n)).comp
          (measurable_of_countable (Int.cast : ℤ → ℝ))).div_const (n : ℝ)
      let S : Set ℝ := {y | δ ≤ dist y v₁}
      have hS : MeasurableSet S :=
        measurableSet_le measurable_const (measurable_id.dist measurable_const)
      exact hid_div.measure_mem_eq hS
    simpa only [← heq] using hv₁ δ hδ
  exact (discrete_antisymmetry_iff_mirror_speed ε hη_meas hU_meas hU_unif hU_indep hUη_indep
    hv₂ hvm).mpr rfl

end MirrorSymmetry

/-! ### Asynchronous vertex-clock crossing witness -/

section AsyncCrossingWitness

/-- Forward update over a chronologically ordered list of vertex-clock rings `(x_ring, arrow)`:
the walk jumps by `arrow` if and only if its current site matches `x_ring`. -/
def asyncStepForward (rings : List (ℤ × ℤ)) (x₀ : ℤ) : ℤ :=
  rings.foldl (fun y r ↦ if y = r.1 then y + r.2 else y) x₀

/-- Definitional expansion of `asyncStepForward`. -/
theorem asyncStepForward_def (rings : List (ℤ × ℤ)) (x₀ : ℤ) :
    asyncStepForward rings x₀ = rings.foldl (fun y r ↦ if y = r.1 then y + r.2 else y) x₀ := rfl

/-- Backward update over a chronologically ordered list of vertex-clock rings `(x_ring, arrow)`
starting from terminal position `x₁`: processes the rings in reverse chronological order and jumps
by `-arrow` whenever the current site matches `x_ring`. -/
def asyncStepBackward (rings : List (ℤ × ℤ)) (x₁ : ℤ) : ℤ :=
  rings.foldr (fun r y ↦ if y = r.1 then y - r.2 else y) x₁

/-- Definitional expansion of `asyncStepBackward`. -/
theorem asyncStepBackward_def (rings : List (ℤ × ℤ)) (x₁ : ℤ) :
    asyncStepBackward rings x₁ = rings.foldr (fun r y ↦ if y = r.1 then y - r.2 else y) x₁ := rfl

/-- **Asynchronous vertex-clock crossing witness**: unlike the synchronous discrete-time
construction, asynchronous site-clock updates on neighboring sites allow forward and backward
trajectories with the same initial parity to cross, yielding
`(\widehat{X}_0 - X_0)(\widehat{X}_T - X_T) < 0`. -/
theorem exists_async_crossing_witness :
    ∃ (rings : List (ℤ × ℤ)) (x₀ x₁ : ℤ),
      (∀ r ∈ rings, r.2 = 1 ∨ r.2 = -1) ∧
      Even (asyncStepBackward rings x₁ - x₀) ∧
      (asyncStepBackward rings x₁ - x₀) * (x₁ - asyncStepForward rings x₀) < 0 := by
  refine ⟨[(2, -1), (1, -1), (1, 1), (2, 1)], 2, 2, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp
  · exact ⟨-1, by decide⟩
  · decide

end AsyncCrossingWitness

end Papers.arxiv_2210_10427
