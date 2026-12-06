module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geyang Wang, Qi Wang, "On the size
   distribution of Levenshtein balls with radius one", arXiv:2204.02201 (2024-02-23 revision),
   https://arxiv.org/abs/2204.02201. Original paper copyright (c) 2022–2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2204_02201.CarrierBridges
public import Papers.arxiv_2204_02201.MAryDistribution

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Probability-Space Formulations for Independent Uniform Coordinates

This module lifts the finite-sum and discrete-measure results of Geyang Wang and Qi Wang,
*"On the size distribution of the fixed-length Levenshtein balls with radius one"*
(`arXiv:2204.02201`, 2024-02-23 revision), to arbitrary probability spaces
$(\Omega, \mathcal{F}, \mu)$ carrying
independent uniformly distributed random coordinates $X_1, \dots, X_n : \Omega \to \mathbb{Z}_m$
(`ProbabilityTheory.iIndepFun X μ`):

1. **Law of $\boldsymbol{X} = (X_1, \dots, X_n)$ and integral/conditional-expectation transfer**:
   - `measure_map_word_eq_uniformWordMeasure`: `μ.map (fun ω k ↦ X k ω) = uniformWordMeasure m n`.
   - `measureReal_preimage_word_eq`, `integrable_comp_word`, `integral_comp_word_eq_uniformExpect`.
   - `condExp_comp_word_coord_ae_eq`, `wordPrefixFiltrationOf`, and
     `condExp_comp_word_prefix_ae_eq`.
2. **Probability-space statements of Section 2 and Section 3 results**:
   - Lemma 2.2 (`integral_firstAltLen_iid`, `condExp_firstAltLen_iid`,
     `integral_lastAltLen_iid`, `condExp_lastAltLen_iid`).
   - Lemma 2.6 (`integral_sumAltSegLen_iid`, `integral_numAltSegments_iid`,
     `integral_numRuns_iid`, `integral_sumAltSegLenSq_iid`) and Theorem 2.8
     (`integral_card_fllBall_one_iid`).
   - Theorem 3.3 (`integral_card_fllBall_one_binary_iid`,
     `binary_fllBall_one_tail_ge_lambda_iid`, `binary_fllBall_one_tail_le_lambda_iid`,
     `binary_fllBall_one_upper_tail_iid`, `binary_fllBall_one_lower_tail_iid`).
   - Theorem 3.5 (`mary_fllBall_one_tail_ge_lambda_iid`,
     `mary_fllBall_one_tail_le_lambda_iid`, `mary_fllBall_one_upper_tail_iid`,
     `mary_fllBall_one_lower_tail_iid`).
3. **Coordinate-projection instantiation and non-vacuity (`iIndepFun_eval_uniformWordMeasure`,
   `nonvacuity_iid_coordinate_projections`)**:
   proving that the coordinate projections on `(Word m n, uniformWordMeasure m n)` satisfy all
   `iIndepFun` and uniform-marginal hypotheses and jointly witness all probability-space bounds.

## Source correspondence

* `fllball_arxiv.tex`, Lemma 2.2 (lines 122–130), Lemma 2.6
  (lines 195–208), Theorem 2.8 (lines 213–218), Theorem 3.3 (lines 325–335), and Theorem 3.5
  (lines 466–476).
-/

public section

namespace Papers.arxiv_2204_02201

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Pushforward Law and Transfer Identities -/

private lemma isFiniteMeasure_uniformWordMeasure (m n : ℕ) :
    IsFiniteMeasure (uniformWordMeasure m n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · constructor
      rw [uniformWordMeasure_def, smul_apply, smul_eq_mul, pow_zero, inv_one, one_mul,
        ← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ, Fintype.card_pi]
      simp [ENNReal.one_lt_top]
    · have hempty : IsEmpty (Word 0 n) := ⟨fun x ↦ Fin.elim0 (x ⟨0, hn⟩)⟩
      constructor
      rw [Set.univ_eq_empty_iff.mpr hempty, measure_empty]
      exact ENNReal.zero_lt_top
  · have : NeZero m := ⟨hm.ne'⟩
    infer_instance

/-- If `X : Fin n → Ω → Fin m` consists of measurable, independent, uniformly distributed random
variables on a probability space `(Ω, mΩ, μ)`, then the law of the random word
`fun ω k ↦ X k ω` equals `uniformWordMeasure m n`. -/
theorem measure_map_word_eq_uniformWordMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m n : ℕ} (X : Fin n → Ω → Fin m)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k j, μ.real {ω | X k ω = j} = 1 / (m : ℝ)) :
    μ.map (fun ω k ↦ X k ω) = uniformWordMeasure m n := by
  have hφ : Measurable (fun ω (k : Fin n) ↦ X k ω) := Measurable.of_eval hX_meas
  rw [Measure.ext_iff_singleton]
  intro x
  rw [Measure.map_apply hφ (measurableSet_singleton x), uniformWordMeasure_singleton]
  have hpre : (fun ω (k : Fin n) ↦ X k ω) ⁻¹' {x} = ⋂ k : Fin n, (X k) ⁻¹' {x k} := by
    ext ω
    simp [funext_iff]
  rw [hpre]
  have hs : ∀ k : Fin n,
      MeasurableSet[MeasurableSpace.comap (X k) inferInstance] ((X k) ⁻¹' {x k}) :=
    fun k ↦ ⟨{x k}, measurableSet_singleton (x k), rfl⟩
  rw [hX_indep.meas_iInter hs]
  have hcoord : ∀ k : Fin n, μ ((X k) ⁻¹' {x k}) = (m : ℝ≥0∞)⁻¹ := by
    intro k
    have hfin : μ ((X k) ⁻¹' {x k}) ≠ ⊤ := measure_ne_top μ _
    have hreal : μ.real ((X k) ⁻¹' {x k}) = 1 / (m : ℝ) := by
      simpa [Set.preimage, Set.mem_singleton_iff] using hX_unif k (x k)
    have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) (x k).2
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    rw [← ENNReal.ofReal_toReal hfin]
    change ENNReal.ofReal (μ.real ((X k) ⁻¹' {x k})) = (m : ℝ≥0∞)⁻¹
    rw [hreal, one_div, ENNReal.ofReal_inv_of_pos hm_real_pos, ENNReal.ofReal_natCast]
  simp only [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]

/-- Event probability transfer from `(Ω, μ, X)` to counting cardinality on `Word m n`. -/
theorem measureReal_preimage_word_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (X : Fin n → Ω → Fin m)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k j, μ.real {ω | X k ω = j} = 1 / (m : ℝ))
    (P : Word m n → Prop) [DecidablePred P] :
    μ.real {ω | P (fun k ↦ X k ω)} =
      (((Finset.univ : Finset (Word m n)).filter P).card : ℝ) / ((m : ℝ) ^ n) := by
  have hφ : Measurable (fun ω (k : Fin n) ↦ X k ω) := Measurable.of_eval hX_meas
  have hmap := measure_map_word_eq_uniformWordMeasure X hX_meas hX_indep hX_unif
  have hpre : {ω | P (fun k ↦ X k ω)} = (fun ω (k : Fin n) ↦ X k ω) ⁻¹' {x | P x} := rfl
  rw [hpre, Measure.real, ← Measure.map_apply hφ MeasurableSet.of_discrete, hmap]
  exact @uniformWordMeasure_real_apply m n {x | P x} ‹DecidablePred P›

/-- Any real-valued functional `g : Word m n → ℝ` composed with `fun ω k ↦ X k ω` is integrable
with respect to `μ`. -/
theorem integrable_comp_word {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (X : Fin n → Ω → Fin m)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k j, μ.real {ω | X k ω = j} = 1 / (m : ℝ)) (g : Word m n → ℝ) :
    Integrable (fun ω ↦ g (fun k ↦ X k ω)) μ := by
  have hφ : Measurable (fun ω (k : Fin n) ↦ X k ω) := Measurable.of_eval hX_meas
  have hmap := measure_map_word_eq_uniformWordMeasure X hX_meas hX_indep hX_unif
  have : IsFiniteMeasure (uniformWordMeasure m n) := isFiniteMeasure_uniformWordMeasure m n
  have hint : Integrable g (μ.map (fun ω k ↦ X k ω)) := by
    rw [hmap]
    exact Integrable.of_finite
  exact (integrable_map_measure StronglyMeasurable.of_discrete.aestronglyMeasurable
    hφ.aemeasurable).mp hint

/-- Expectation transfer from `(Ω, μ, X)` to `uniformExpect g`. -/
theorem integral_comp_word_eq_uniformExpect {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (X : Fin n → Ω → Fin m)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k j, μ.real {ω | X k ω = j} = 1 / (m : ℝ)) (g : Word m n → ℝ) :
    ∫ ω, g (fun k ↦ X k ω) ∂μ = uniformExpect g := by
  have hφ : Measurable (fun ω (k : Fin n) ↦ X k ω) := Measurable.of_eval hX_meas
  have hmap := measure_map_word_eq_uniformWordMeasure X hX_meas hX_indep hX_unif
  rw [← integral_map_of_stronglyMeasurable hφ StronglyMeasurable.of_discrete, hmap,
    uniformExpect_eq_integral]

/-- Conditional expectation transfer given a single coordinate `X idx`. -/
theorem condExp_comp_word_coord_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} [NeZero m] (X : Fin n → Ω → Fin m)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k j, μ.real {ω | X k ω = j} = 1 / (m : ℝ)) (idx : Fin n)
    (g : Word m n → ℝ) :
    μ[fun ω ↦ g (fun k ↦ X k ω) | MeasurableSpace.comap (X idx) inferInstance] =ᵐ[μ]
      fun ω ↦
        ((uniformWordMeasure m n)[g |
          MeasurableSpace.comap (fun y : Word m n ↦ y idx) inferInstance])
          (fun k ↦ X k ω) := by
  let φ : Ω → Word m n := fun ω k ↦ X k ω
  have hφ : Measurable φ := Measurable.of_eval hX_meas
  have hmap : μ.map φ = uniformWordMeasure m n :=
    measure_map_word_eq_uniformWordMeasure X hX_meas hX_indep hX_unif
  have hm_le : MeasurableSpace.comap (X idx) inferInstance ≤ mΩ := (hX_meas idx).comap_le
  have hmW :
      MeasurableSpace.comap (fun y : Word m n ↦ y idx) inferInstance ≤
        (inferInstance : MeasurableSpace (Word m n)) :=
    (measurable_pi_apply idx).comap_le
  let G : Word m n → ℝ :=
    (uniformWordMeasure m n)[g |
      MeasurableSpace.comap (fun y : Word m n ↦ y idx) inferInstance]
  have hφ_coord :
      @Measurable Ω (Word m n) (MeasurableSpace.comap (X idx) inferInstance)
        (MeasurableSpace.comap (fun y : Word m n ↦ y idx) inferInstance) φ := by
    rintro s ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩
  have hG_sm : StronglyMeasurable[MeasurableSpace.comap (X idx) inferInstance] (fun ω ↦ G (φ ω)) :=
    stronglyMeasurable_condExp.comp_measurable hφ_coord
  have hg_int : Integrable (fun ω ↦ g (φ ω)) μ :=
    integrable_comp_word X hX_meas hX_indep hX_unif g
  have hG_int : Integrable (fun ω ↦ G (φ ω)) μ :=
    integrable_comp_word X hX_meas hX_indep hX_unif G
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le hg_int (fun _ _ _ ↦ hG_int.integrableOn)
    (fun s hs _ ↦ ?_) hG_sm.aestronglyMeasurable).symm
  rcases hs with ⟨t, _, rfl⟩
  let S : Set (Word m n) := (fun y : Word m n ↦ y idx) ⁻¹' t
  have hpre : (X idx) ⁻¹' t = φ ⁻¹' S := rfl
  rw [hpre, ← setIntegral_map MeasurableSet.of_discrete
      StronglyMeasurable.of_discrete.aestronglyMeasurable hφ.aemeasurable,
    ← setIntegral_map MeasurableSet.of_discrete
      StronglyMeasurable.of_discrete.aestronglyMeasurable hφ.aemeasurable,
    hmap]
  have hS : MeasurableSet[MeasurableSpace.comap (fun y : Word m n ↦ y idx) inferInstance] S :=
    ⟨t, MeasurableSet.of_discrete, rfl⟩
  exact setIntegral_condExp hmW Integrable.of_finite hS

/-- The prefix filtration $\mathcal{F}_i = \sigma(X_1, \dots, X_{\min(i, n)})$ on
$(\Omega, m\Omega)$ generated by a measurable coordinate family `X : Fin n → Ω → Fin m`. -/
@[nolint defsWithUnderscore]
def wordPrefixFiltrationOf {Ω : Type*} {mΩ : MeasurableSpace Ω} {m n : ℕ}
    (X : Fin n → Ω → Fin m) (hX_meas : ∀ k, Measurable (X k)) : Filtration ℕ mΩ where
  seq i := MeasurableSpace.comap
    (fun ω ↦ prefixWord (fun k ↦ X k ω) (min i n) (min_le_right i n)) inferInstance
  mono' i j hij := by
    rintro s ⟨t, ht, rfl⟩
    have hij' : min i n ≤ min j n := by omega
    refine ⟨(fun u : Word m (min j n) ↦ prefixWord u (min i n) hij') ⁻¹' t,
      MeasurableSet.of_discrete, ?_⟩
    ext ω
    simp only [Set.mem_preimage]
    have hcomp :
        prefixWord (prefixWord (fun k ↦ X k ω) (min j n) (min_le_right j n)) (min i n) hij' =
          prefixWord (fun k ↦ X k ω) (min i n) (min_le_right i n) := by
      funext k
      rfl
    rw [hcomp]
  le' i := by
    have hmeas :
        Measurable (fun ω ↦ prefixWord (fun k ↦ X k ω) (min i n) (min_le_right i n)) :=
      Measurable.of_eval fun (k : Fin (min i n)) ↦
        hX_meas ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right i n)⟩
    exact hmeas.comap_le

/-- Conditional expectation transfer with respect to the prefix filtration
`wordPrefixFiltrationOf X hX_meas i`, identifying `μ[fun ω ↦ g (X · ω) | ℱ i]` with
`fun ω ↦ wordDoobMartingale g i (X · ω)` almost surely. -/
theorem condExp_comp_word_prefix_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} [NeZero m] (X : Fin n → Ω → Fin m)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k j, μ.real {ω | X k ω = j} = 1 / (m : ℝ)) (g : Word m n → ℝ) (i : ℕ) :
    μ[fun ω ↦ g (fun k ↦ X k ω) | wordPrefixFiltrationOf X hX_meas i] =ᵐ[μ]
      fun ω ↦ wordDoobMartingale g i (fun k ↦ X k ω) := by
  let φ : Ω → Word m n := fun ω k ↦ X k ω
  have hφ : Measurable φ := Measurable.of_eval hX_meas
  have hmap : μ.map φ = uniformWordMeasure m n :=
    measure_map_word_eq_uniformWordMeasure X hX_meas hX_indep hX_unif
  have hm_le : wordPrefixFiltrationOf X hX_meas i ≤ mΩ := (wordPrefixFiltrationOf X hX_meas).le i
  have hmW : wordPrefixFiltration m n i ≤ (inferInstance : MeasurableSpace (Word m n)) :=
    (wordPrefixFiltration m n).le i
  have hφ_pre :
      @Measurable Ω (Word m n) (wordPrefixFiltrationOf X hX_meas i)
        (wordPrefixFiltration m n i) φ := by
    rintro s ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩
  have hsm_W : StronglyMeasurable[wordPrefixFiltration m n i] (wordDoobMartingale g i) :=
    (martingale_wordDoobMartingale g).stronglyAdapted i
  have hsm : StronglyMeasurable[wordPrefixFiltrationOf X hX_meas i]
      (fun ω ↦ wordDoobMartingale g i (φ ω)) :=
    hsm_W.comp_measurable hφ_pre
  have hg_int : Integrable (fun ω ↦ g (φ ω)) μ :=
    integrable_comp_word X hX_meas hX_indep hX_unif g
  have hZ_int : Integrable (fun ω ↦ wordDoobMartingale g i (φ ω)) μ :=
    integrable_comp_word X hX_meas hX_indep hX_unif (wordDoobMartingale g i)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le hg_int (fun _ _ _ ↦ hZ_int.integrableOn)
    (fun s hs _ ↦ ?_) hsm.aestronglyMeasurable).symm
  rcases hs with ⟨t, _, rfl⟩
  let S : Set (Word m n) :=
    (fun y : Word m n ↦ prefixWord y (min i n) (min_le_right i n)) ⁻¹' t
  have hpre :
      (fun ω ↦ prefixWord (φ ω) (min i n) (min_le_right i n)) ⁻¹' t = φ ⁻¹' S :=
    rfl
  rw [hpre, ← setIntegral_map MeasurableSet.of_discrete
      StronglyMeasurable.of_discrete.aestronglyMeasurable hφ.aemeasurable,
    ← setIntegral_map MeasurableSet.of_discrete
      StronglyMeasurable.of_discrete.aestronglyMeasurable hφ.aemeasurable,
    hmap]
  have hS : MeasurableSet[wordPrefixFiltration m n i] S := ⟨t, MeasurableSet.of_discrete, rfl⟩
  rw [wordDoobMartingale_eq_condExp g i]
  exact setIntegral_condExp hmW Integrable.of_finite hS

/-! ### 2. Probability-Space Forms of Lemma 2.2, Lemma 2.6, and Theorem 2.8 -/

/-- **Lemma 2.2(1) (Eq. (1), unconditional)** on a probability space
`(Ω, μ)` with independent uniform coordinates `X : Fin n → Ω → Fin m`. -/
theorem integral_firstAltLen_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hm : 1 < m) (hn : 0 < n) (X : Fin n → Ω → Fin m)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k j, μ.real {ω | X k ω = j} = 1 / (m : ℝ)) :
    ∫ ω, (firstAltLen (fun k ↦ X k ω) : ℝ) ∂μ = 2 - 1 / ((m : ℝ) ^ (n - 1)) := by
  rw [integral_comp_word_eq_uniformExpect X hX_meas hX_indep hX_unif
    (fun y : Word m n ↦ (firstAltLen y : ℝ))]
  exact expect_firstAltLen hm hn

/-- **Lemma 2.2(1) (Eq. (1), conditional on $X_1$)** on a
probability space `(Ω, μ)` with independent uniform coordinates `X : Fin n → Ω → Fin m`. -/
theorem condExp_firstAltLen_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hm : 1 < m) (hn : 0 < n) (X : Fin n → Ω → Fin m)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k j, μ.real {ω | X k ω = j} = 1 / (m : ℝ)) :
    μ[fun ω ↦ (firstAltLen (fun k ↦ X k ω) : ℝ) |
        MeasurableSpace.comap (X ⟨0, hn⟩) inferInstance] =ᵐ[μ]
      fun _ ↦ 2 - 1 / ((m : ℝ) ^ (n - 1)) := by
  have : NeZero m := ⟨by omega⟩
  have htransfer := condExp_comp_word_coord_ae_eq X hX_meas hX_indep hX_unif ⟨0, hn⟩
    (fun y : Word m n ↦ (firstAltLen y : ℝ))
  refine htransfer.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact congrFun (condExp_firstAltLen_eq hm hn) (fun k ↦ X k ω)

/-- **Lemma 2.2(2) (Eq. (2), unconditional)** on a probability space
`(Ω, μ)` with independent uniform coordinates `X : Fin n → Ω → Fin m`. -/
theorem integral_lastAltLen_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hm : 1 < m) (hn : 0 < n) (X : Fin n → Ω → Fin m)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k j, μ.real {ω | X k ω = j} = 1 / (m : ℝ)) :
    ∫ ω, (lastAltLen (fun k ↦ X k ω) : ℝ) ∂μ = 2 - 1 / ((m : ℝ) ^ (n - 1)) := by
  rw [integral_comp_word_eq_uniformExpect X hX_meas hX_indep hX_unif
    (fun y : Word m n ↦ (lastAltLen y : ℝ))]
  exact expect_lastAltLen hm hn

/-- **Lemma 2.2(2) (Eq. (2), conditional on $X_n$)** on a
probability space `(Ω, μ)` with independent uniform coordinates `X : Fin n → Ω → Fin m`. -/
theorem condExp_lastAltLen_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hm : 1 < m) (hn : 0 < n) (X : Fin n → Ω → Fin m)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k j, μ.real {ω | X k ω = j} = 1 / (m : ℝ)) :
    μ[fun ω ↦ (lastAltLen (fun k ↦ X k ω) : ℝ) |
        MeasurableSpace.comap (X ⟨n - 1, by omega⟩) inferInstance] =ᵐ[μ]
      fun _ ↦ 2 - 1 / ((m : ℝ) ^ (n - 1)) := by
  have : NeZero m := ⟨by omega⟩
  have htransfer := condExp_comp_word_coord_ae_eq X hX_meas hX_indep hX_unif ⟨n - 1, by omega⟩
    (fun y : Word m n ↦ (lastAltLen y : ℝ))
  refine htransfer.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact congrFun (condExp_lastAltLen_eq hm hn) (fun k ↦ X k ω)

/-- **Lemma 2.6(1)** on a probability space `(Ω, μ, X)`. -/
theorem integral_sumAltSegLen_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (X : Fin n → Ω → Fin m)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k j, μ.real {ω | X k ω = j} = 1 / (m : ℝ)) :
    ∫ ω, (sumAltSegLen (fun k ↦ X k ω) : ℝ) ∂μ =
      (n : ℝ) + ((n : ℝ) - 2) * (((m : ℝ) - 1) * ((m : ℝ) - 2) / ((m : ℝ) ^ 2)) := by
  rw [integral_comp_word_eq_uniformExpect X hX_meas hX_indep hX_unif
    (fun y : Word m n ↦ (sumAltSegLen y : ℝ))]
  exact expect_sumAltSegLen hm hn

/-- **Lemma 2.6(2)** on a probability space `(Ω, μ, X)`. -/
theorem integral_numAltSegments_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (X : Fin n → Ω → Fin m)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k j, μ.real {ω | X k ω = j} = 1 / (m : ℝ)) :
    ∫ ω, (numAltSegments (fun k ↦ X k ω) : ℝ) ∂μ =
      1 + ((n : ℝ) - 2) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / ((m : ℝ) ^ 2) +
        ((n : ℝ) - 1) / (m : ℝ) := by
  rw [integral_comp_word_eq_uniformExpect X hX_meas hX_indep hX_unif
    (fun y : Word m n ↦ (numAltSegments y : ℝ))]
  exact expect_numAltSegments hm hn

/-- **Lemma 2.6(3)** on a probability space `(Ω, μ, X)`. -/
theorem integral_numRuns_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (X : Fin n → Ω → Fin m)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k j, μ.real {ω | X k ω = j} = 1 / (m : ℝ)) :
    ∫ ω, (numRuns (fun k ↦ X k ω) : ℝ) ∂μ = (n : ℝ) - ((n : ℝ) - 1) / (m : ℝ) := by
  rw [integral_comp_word_eq_uniformExpect X hX_meas hX_indep hX_unif
    (fun y : Word m n ↦ (numRuns y : ℝ))]
  exact expect_numRuns hm hn

/-- **Lemma 2.6(4) (Eq. (4))** on a
probability space `(Ω, μ, X)`. -/
theorem integral_sumAltSegLenSq_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (X : Fin n → Ω → Fin m)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k j, μ.real {ω | X k ω = j} = 1 / (m : ℝ)) :
    ∫ ω, (sumAltSegLenSq (fun k ↦ X k ω) : ℝ) ∂μ =
      (n : ℝ) * (4 * (m : ℝ) ^ 2 - 3 * (m : ℝ) + 2) / ((m : ℝ) ^ 2) +
        (6 * (m : ℝ) - 4) / ((m : ℝ) ^ 2) - 4 -
        (2 / ((m : ℝ) - 1)) * (1 - 1 / ((m : ℝ) ^ n)) + 2 / ((m : ℝ) ^ n) := by
  rw [integral_comp_word_eq_uniformExpect X hX_meas hX_indep hX_unif
    (fun y : Word m n ↦ (sumAltSegLenSq y : ℝ))]
  exact expect_sumAltSegLenSq hm hn

/-- **Theorem 2.8 (Eq. (5))** on a probability space `(Ω, μ)` with
independent uniform coordinates `X : Fin n → Ω → Fin m`. -/
theorem integral_card_fllBall_one_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (X : Fin n → Ω → Fin m)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k j, μ.real {ω | X k ω = j} = 1 / (m : ℝ)) :
    ∫ ω, ((fllBall 1 (fun k ↦ X k ω)).card : ℝ) ∂μ =
      (n : ℝ) ^ 2 * ((m : ℝ) + 1 / (m : ℝ) - 2) + 2 - (n : ℝ) / (m : ℝ) +
        (((m : ℝ) ^ (n - 1) - 1) / (((m : ℝ) ^ (n - 1)) * ((m : ℝ) - 1))) := by
  rw [integral_comp_word_eq_uniformExpect X hX_meas hX_indep hX_unif
    (fun y : Word m n ↦ ((fllBall 1 y).card : ℝ))]
  exact expect_card_fllBall_one hm hn

/-! ### 3. General Probability-Space Statements of Theorems 3.3 and 3.5 -/

private lemma binary_unif_forall {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {n : ℕ} (X : Fin n → Ω → Fin 2)
    (hX_unif : ∀ k, μ.real {ω | X k ω = 0} = 1 / 2 ∧ μ.real {ω | X k ω = 1} = 1 / 2) :
    ∀ k (j : Fin 2), μ.real {ω | X k ω = j} = 1 / ((2 : ℕ) : ℝ) := by
  intro k j
  rcases j with ⟨j, hj⟩
  have hj01 : j = 0 ∨ j = 1 := by omega
  rcases hj01 with rfl | rfl
  · simpa using (hX_unif k).1
  · simpa using (hX_unif k).2

/-- Expected size of the binary radius-$1$ FLL ball on a probability space `(Ω, μ)` with
independent uniform binary coordinates `X : Fin n → Ω → Fin 2`. -/
theorem integral_card_fllBall_one_binary_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 < n) (X : Fin n → Ω → Fin 2)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k, μ.real {ω | X k ω = 0} = 1 / 2 ∧ μ.real {ω | X k ω = 1} = 1 / 2) :
    ∫ ω, ((fllBall 1 (fun k ↦ X k ω)).card : ℝ) ∂μ =
      (n : ℝ) ^ 2 / 2 - (n : ℝ) / 2 - 1 / ((2 : ℝ) ^ (n - 1)) + 3 := by
  rw [integral_comp_word_eq_uniformExpect X hX_meas hX_indep (binary_unif_forall X hX_unif)
    (fun y : Word 2 n ↦ ((fllBall 1 y).card : ℝ))]
  exact expect_card_fllBall_one_binary hn

/-- Binary FLL ball Azuma upper-tail bound in $\lambda$-form on a probability space `(Ω, μ, X)`. -/
theorem binary_fllBall_one_tail_ge_lambda_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 < n) (X : Fin n → Ω → Fin 2)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k, μ.real {ω | X k ω = 0} = 1 / 2 ∧ μ.real {ω | X k ω = 1} = 1 / 2)
    {lam : ℝ} (hlam : 0 < lam) :
    μ.real {ω | lam ≤ ((fllBall 1 (fun k ↦ X k ω)).card : ℝ) -
        ∫ ω', ((fllBall 1 (fun k ↦ X k ω')).card : ℝ) ∂μ} ≤
      Real.exp (-2 * lam ^ 2 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) := by
  have hunif := binary_unif_forall X hX_unif
  rw [integral_comp_word_eq_uniformExpect X hX_meas hX_indep hunif
      (fun y : Word 2 n ↦ ((fllBall 1 y).card : ℝ)),
    measureReal_preimage_word_eq X hX_meas hX_indep hunif
      (fun x : Word 2 n ↦ lam ≤ ((fllBall 1 x).card : ℝ) -
        uniformExpect (fun y : Word 2 n ↦ ((fllBall 1 y).card : ℝ)))]
  simpa using binary_fllBall_one_tail_ge_lambda hn hlam

/-- Binary FLL ball Azuma lower-tail bound in $\lambda$-form on a probability space `(Ω, μ, X)`. -/
theorem binary_fllBall_one_tail_le_lambda_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 < n) (X : Fin n → Ω → Fin 2)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k, μ.real {ω | X k ω = 0} = 1 / 2 ∧ μ.real {ω | X k ω = 1} = 1 / 2)
    {lam : ℝ} (hlam : 0 < lam) :
    μ.real {ω | ((fllBall 1 (fun k ↦ X k ω)).card : ℝ) -
        ∫ ω', ((fllBall 1 (fun k ↦ X k ω')).card : ℝ) ∂μ ≤ -lam} ≤
      Real.exp (-2 * lam ^ 2 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) := by
  have hunif := binary_unif_forall X hX_unif
  rw [integral_comp_word_eq_uniformExpect X hX_meas hX_indep hunif
      (fun y : Word 2 n ↦ ((fllBall 1 y).card : ℝ)),
    measureReal_preimage_word_eq X hX_meas hX_indep hunif
      (fun x : Word 2 n ↦ ((fllBall 1 x).card : ℝ) -
        uniformExpect (fun y : Word 2 n ↦ ((fllBall 1 y).card : ℝ)) ≤ -lam)]
  simpa using binary_fllBall_one_tail_le_lambda hn hlam

/-- **Theorem 3.3 (Eq. (7))** on an
arbitrary probability space `(Ω, μ)` with independent uniform binary random variables
`X : Fin n → Ω → Fin 2`. -/
theorem binary_fllBall_one_upper_tail_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 3 < n) (X : Fin n → Ω → Fin 2)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k, μ.real {ω | X k ω = 0} = 1 / 2 ∧ μ.real {ω | X k ω = 1} = 1 / 2)
    {c : ℝ} (hc : 0 < c) :
    μ.real {ω | c * (n : ℝ) * Real.sqrt ((n : ℝ) - 1) ≤
        ((fllBall 1 (fun k ↦ X k ω)).card : ℝ) -
          ∫ ω', ((fllBall 1 (fun k ↦ X k ω')).card : ℝ) ∂μ} ≤
      Real.exp (-2 * c ^ 2) := by
  have hunif := binary_unif_forall X hX_unif
  rw [integral_comp_word_eq_uniformExpect X hX_meas hX_indep hunif
      (fun y : Word 2 n ↦ ((fllBall 1 y).card : ℝ)),
    measureReal_preimage_word_eq X hX_meas hX_indep hunif
      (fun x : Word 2 n ↦ c * (n : ℝ) * Real.sqrt ((n : ℝ) - 1) ≤
        ((fllBall 1 x).card : ℝ) - uniformExpect (fun y : Word 2 n ↦ ((fllBall 1 y).card : ℝ)))]
  simpa using binary_fllBall_one_upper_tail hn hc

/-- **Theorem 3.3 (Eq. (8))** on an
arbitrary probability space `(Ω, μ)` with independent uniform binary random variables
`X : Fin n → Ω → Fin 2`. -/
theorem binary_fllBall_one_lower_tail_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 3 < n) (X : Fin n → Ω → Fin 2)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k, μ.real {ω | X k ω = 0} = 1 / 2 ∧ μ.real {ω | X k ω = 1} = 1 / 2)
    {c : ℝ} (hc : 0 < c) :
    μ.real {ω | ((fllBall 1 (fun k ↦ X k ω)).card : ℝ) -
        ∫ ω', ((fllBall 1 (fun k ↦ X k ω')).card : ℝ) ∂μ ≤
          -(c * (n : ℝ) * Real.sqrt ((n : ℝ) - 1))} ≤
      Real.exp (-2 * c ^ 2) := by
  have hunif := binary_unif_forall X hX_unif
  rw [integral_comp_word_eq_uniformExpect X hX_meas hX_indep hunif
      (fun y : Word 2 n ↦ ((fllBall 1 y).card : ℝ)),
    measureReal_preimage_word_eq X hX_meas hX_indep hunif
      (fun x : Word 2 n ↦ ((fllBall 1 x).card : ℝ) -
        uniformExpect (fun y : Word 2 n ↦ ((fllBall 1 y).card : ℝ)) ≤
          -(c * (n : ℝ) * Real.sqrt ((n : ℝ) - 1)))]
  simpa using binary_fllBall_one_lower_tail hn hc

/-- $m$-ary FLL ball Azuma upper-tail bound in $\lambda$-form on a probability space
`(Ω, μ, X)`. -/
theorem mary_fllBall_one_tail_ge_lambda_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hm : 2 ≤ m) (hn : 1 < n) (X : Fin n → Ω → Fin m)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k j, μ.real {ω | X k ω = j} = 1 / (m : ℝ)) {lam : ℝ} (hlam : 0 < lam) :
    μ.real {ω | lam ≤ ((fllBall 1 (fun k ↦ X k ω)).card : ℝ) -
        ∫ ω', ((fllBall 1 (fun k ↦ X k ω')).card : ℝ) ∂μ} ≤
      Real.exp (-lam ^ 2 / (2 * ((n : ℝ) - 1) * (n : ℝ) ^ 2 * ((m : ℝ) + 1 / (m : ℝ)) ^ 2)) := by
  rw [integral_comp_word_eq_uniformExpect X hX_meas hX_indep hX_unif
      (fun y : Word m n ↦ ((fllBall 1 y).card : ℝ)),
    measureReal_preimage_word_eq X hX_meas hX_indep hX_unif
      (fun x : Word m n ↦ lam ≤ ((fllBall 1 x).card : ℝ) -
        uniformExpect (fun y : Word m n ↦ ((fllBall 1 y).card : ℝ)))]
  exact mary_fllBall_one_tail_ge_lambda hm hn hlam

/-- $m$-ary FLL ball Azuma lower-tail bound in $\lambda$-form on a probability space
`(Ω, μ, X)`. -/
theorem mary_fllBall_one_tail_le_lambda_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hm : 2 ≤ m) (hn : 1 < n) (X : Fin n → Ω → Fin m)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k j, μ.real {ω | X k ω = j} = 1 / (m : ℝ)) {lam : ℝ} (hlam : 0 < lam) :
    μ.real {ω | ((fllBall 1 (fun k ↦ X k ω)).card : ℝ) -
        ∫ ω', ((fllBall 1 (fun k ↦ X k ω')).card : ℝ) ∂μ ≤ -lam} ≤
      Real.exp (-lam ^ 2 / (2 * ((n : ℝ) - 1) * (n : ℝ) ^ 2 * ((m : ℝ) + 1 / (m : ℝ)) ^ 2)) := by
  rw [integral_comp_word_eq_uniformExpect X hX_meas hX_indep hX_unif
      (fun y : Word m n ↦ ((fllBall 1 y).card : ℝ)),
    measureReal_preimage_word_eq X hX_meas hX_indep hX_unif
      (fun x : Word m n ↦ ((fllBall 1 x).card : ℝ) -
        uniformExpect (fun y : Word m n ↦ ((fllBall 1 y).card : ℝ)) ≤ -lam)]
  exact mary_fllBall_one_tail_le_lambda hm hn hlam

/-- **Theorem 3.5 (Eq. (14))**
on an arbitrary probability space `(Ω, μ)` with independent uniform $m$-ary random variables
`X : Fin n → Ω → Fin m`. -/
theorem mary_fllBall_one_upper_tail_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hm : 2 < m) (hn : 3 < n) (X : Fin n → Ω → Fin m)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k j, μ.real {ω | X k ω = j} = 1 / (m : ℝ)) {c : ℝ} (hc : 0 < c) :
    μ.real {ω | c * ((m : ℝ) + 1 / (m : ℝ)) * (n : ℝ) * Real.sqrt ((n : ℝ) - 1) ≤
        ((fllBall 1 (fun k ↦ X k ω)).card : ℝ) -
          ∫ ω', ((fllBall 1 (fun k ↦ X k ω')).card : ℝ) ∂μ} ≤
      Real.exp (-c ^ 2 / 2) := by
  rw [integral_comp_word_eq_uniformExpect X hX_meas hX_indep hX_unif
      (fun y : Word m n ↦ ((fllBall 1 y).card : ℝ)),
    measureReal_preimage_word_eq X hX_meas hX_indep hX_unif
      (fun x : Word m n ↦ c * ((m : ℝ) + 1 / (m : ℝ)) * (n : ℝ) * Real.sqrt ((n : ℝ) - 1) ≤
        ((fllBall 1 x).card : ℝ) - uniformExpect (fun y : Word m n ↦ ((fllBall 1 y).card : ℝ)))]
  exact mary_fllBall_one_upper_tail hm hn hc

/-- **Theorem 3.5 (Eq. (15))**
on an arbitrary probability space `(Ω, μ)` with independent uniform $m$-ary random variables
`X : Fin n → Ω → Fin m`. -/
theorem mary_fllBall_one_lower_tail_iid {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hm : 2 < m) (hn : 3 < n) (X : Fin n → Ω → Fin m)
    (hX_meas : ∀ k, Measurable (X k)) (hX_indep : iIndepFun X μ)
    (hX_unif : ∀ k j, μ.real {ω | X k ω = j} = 1 / (m : ℝ)) {c : ℝ} (hc : 0 < c) :
    μ.real {ω | ((fllBall 1 (fun k ↦ X k ω)).card : ℝ) -
        ∫ ω', ((fllBall 1 (fun k ↦ X k ω')).card : ℝ) ∂μ ≤
          -(c * ((m : ℝ) + 1 / (m : ℝ)) * (n : ℝ) * Real.sqrt ((n : ℝ) - 1))} ≤
      Real.exp (-c ^ 2 / 2) := by
  rw [integral_comp_word_eq_uniformExpect X hX_meas hX_indep hX_unif
      (fun y : Word m n ↦ ((fllBall 1 y).card : ℝ)),
    measureReal_preimage_word_eq X hX_meas hX_indep hX_unif
      (fun x : Word m n ↦ ((fllBall 1 x).card : ℝ) -
        uniformExpect (fun y : Word m n ↦ ((fllBall 1 y).card : ℝ)) ≤
          -(c * ((m : ℝ) + 1 / (m : ℝ)) * (n : ℝ) * Real.sqrt ((n : ℝ) - 1)))]
  exact mary_fllBall_one_lower_tail hm hn hc

/-! ### 4. Coordinate-Projection Model and Intended-Domain Non-Vacuity -/

/-- Under `uniformWordMeasure m n` (`m ≠ 0`), the coordinate projections `fun k x ↦ x k` are
measurable, mutually independent (`iIndepFun`), and uniformly distributed on `Fin m`. -/
theorem iIndepFun_eval_uniformWordMeasure {m n : ℕ} [NeZero m] :
    (∀ k : Fin n, Measurable (fun x : Word m n ↦ x k)) ∧
    iIndepFun (fun k (x : Word m n) ↦ x k) (uniformWordMeasure m n) ∧
    (∀ k : Fin n, ∀ j : Fin m, (uniformWordMeasure m n).real {x : Word m n | x k = j} =
      1 / (m : ℝ)) := by
  refine ⟨fun k ↦ measurable_pi_apply k, ?_, ?_⟩
  · rw [uniformWordMeasure_eq_pi]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id
  · intro k j
    rw [uniformWordMeasure_eq_pi]
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ uniformSymbolMeasure m) k
    have hpre : {x : Word m n | x k = j} = (fun x : Word m n ↦ x k) ⁻¹' {j} := rfl
    rw [hpre, Measure.real, hmp.measure_preimage (measurableSet_singleton j).nullMeasurableSet]
    exact uniformSymbolMeasure_real_singleton j

/-- Intended-domain non-vacuity witness for the general probability-space `iIndepFun` theorems on
coordinate projections over `(Word 2 9, uniformWordMeasure 2 9)` and
`(Word 3 6, uniformWordMeasure 3 6)`. -/
theorem nonvacuity_iid_coordinate_projections :
    IsProbabilityMeasure (uniformWordMeasure 2 9) ∧
    IsProbabilityMeasure (uniformWordMeasure 3 6) ∧
    (∫ x : Word 2 9, ((fllBall 1 x).card : ℝ) ∂(uniformWordMeasure 2 9) = 39 - 1 / 256) ∧
    (uniformWordMeasure 2 9).real {x : Word 2 9 |
      (1 : ℝ) * (9 : ℝ) * Real.sqrt ((9 : ℝ) - 1) ≤
        ((fllBall 1 x).card : ℝ) -
          ∫ y : Word 2 9, ((fllBall 1 y).card : ℝ) ∂(uniformWordMeasure 2 9)} ≤
      Real.exp (-2 * (1 : ℝ) ^ 2) ∧
    (∫ x : Word 3 6, ((fllBall 1 x).card : ℝ) ∂(uniformWordMeasure 3 6) = 48 + 121 / 243) ∧
    (uniformWordMeasure 3 6).real {x : Word 3 6 |
      (1 : ℝ) * ((3 : ℝ) + 1 / (3 : ℝ)) * (6 : ℝ) * Real.sqrt ((6 : ℝ) - 1) ≤
        ((fllBall 1 x).card : ℝ) -
          ∫ y : Word 3 6, ((fllBall 1 y).card : ℝ) ∂(uniformWordMeasure 3 6)} ≤
      Real.exp (-(1 : ℝ) ^ 2 / 2) ∧
    (uniformWordMeasure 3 6).real {x : Word 3 6 |
      ((fllBall 1 x).card : ℝ) -
        ∫ y : Word 3 6, ((fllBall 1 y).card : ℝ) ∂(uniformWordMeasure 3 6) ≤
          -((1 : ℝ) * ((3 : ℝ) + 1 / (3 : ℝ)) * (6 : ℝ) * Real.sqrt ((6 : ℝ) - 1))} ≤
      Real.exp (-(1 : ℝ) ^ 2 / 2) := by
  have h2 := iIndepFun_eval_uniformWordMeasure (m := 2) (n := 9)
  have h3 := iIndepFun_eval_uniformWordMeasure (m := 3) (n := 6)
  have h2_bin :
      ∀ k : Fin 9, (uniformWordMeasure 2 9).real {x : Word 2 9 | x k = 0} = 1 / 2 ∧
        (uniformWordMeasure 2 9).real {x : Word 2 9 | x k = 1} = 1 / 2 := fun k ↦ by
    refine ⟨?_, ?_⟩
    · simpa using h2.2.2 k 0
    · simpa using h2.2.2 k 1
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · have h := integral_card_fllBall_one_binary_iid (by decide : 1 < 9)
      (fun k (x : Word 2 9) ↦ x k) h2.1 h2.2.1 h2_bin
    rw [show (fun x : Word 2 9 ↦ ((fllBall 1 x).card : ℝ)) =
      (fun x : Word 2 9 ↦ ((fllBall 1 fun k ↦ x k).card : ℝ)) from rfl, h]
    norm_num
  · simpa using binary_fllBall_one_upper_tail_iid (by decide : 3 < 9)
      (fun k (x : Word 2 9) ↦ x k) h2.1 h2.2.1 h2_bin (one_pos : (0 : ℝ) < 1)
  · have h := integral_card_fllBall_one_iid (by decide : 1 < 3) (by decide : 1 < 6)
      (fun k (x : Word 3 6) ↦ x k) h3.1 h3.2.1 h3.2.2
    rw [show (fun x : Word 3 6 ↦ ((fllBall 1 x).card : ℝ)) =
      (fun x : Word 3 6 ↦ ((fllBall 1 fun k ↦ x k).card : ℝ)) from rfl, h]
    norm_num
  · simpa using mary_fllBall_one_upper_tail_iid (by decide : 2 < 3) (by decide : 3 < 6)
      (fun k (x : Word 3 6) ↦ x k) h3.1 h3.2.1 h3.2.2 (one_pos : (0 : ℝ) < 1)
  · simpa using mary_fllBall_one_lower_tail_iid (by decide : 2 < 3) (by decide : 3 < 6)
      (fun k (x : Word 3 6) ↦ x k) h3.1 h3.2.1 h3.2.2 (one_pos : (0 : ℝ) < 1)

end Papers.arxiv_2204_02201
