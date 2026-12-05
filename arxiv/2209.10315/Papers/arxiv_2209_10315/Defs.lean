module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Khmelnitsky, Serge Haddad, Lina Ye,
   Benoît Barbot, Benedikt Bollig, Martin Leucker, Daniel Neider, Rajarshi Roy, "Analyzing
   Robustness of Angluin's L* Algorithm in Presence of Noise", arXiv:2209.10315,
   https://arxiv.org/abs/2209.10315, DOI: https://doi.org/10.4204/EPTCS.370.6. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Order.SymmDiff
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Core Definitions for Robustness of Angluin's L* Algorithm in Presence of Noise

Core mathematical definitions from Khmelnitsky et al., *Analyzing Robustness of Angluin's L\*
Algorithm in Presence of Noise* (`arXiv:2209.10315`, Sections 2, 3, and 5):

- Word distributions `PMF (List α)`, language measure and distance `languageDist`, the geometric
  word distribution `geomWordPMF`, and `informationGain` (Section 2, Section 3.1).
- Random languages `RandomLanguage α` modeled via Mathlib's infinite product probability measure
  `MeasureTheory.Measure.infinitePi` of independent Bernoulli draws over `List α` (Section 3.2).
- The three noise models: noisy output `noisyOutput`, noisy input `noisyInput` / `noisyInputDFA`
  (together with the coupled word perturbation `noisyWordPMF`), and counter DFAs
  `counterLanguage` (Section 3.2).
- Graph-theoretic reachability `DFAReaches`, bottom strongly connected components `IsBSCC`,
  `EqualLengthDistinguishing`, and `EveryCircuitInBSCC` for DFAs (Section 5).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2209_10315

section WordDistribution

variable {α : Type*}

/-- Probabilistic measure of a language `L` with respect to a word distribution `D`,
defined as `(D.toOuterMeasure {w | w ∈ L}).toReal = (∑' w, {w | w ∈ L}.indicator D w).toReal`
(Section 2). -/
noncomputable def languageMeasure (D : PMF (List α)) (L : Language α) : ℝ :=
  (D.toOuterMeasure {w | w ∈ L}).toReal

/-- Distance between two languages `L₁` and `L₂` with respect to a word distribution `D`,
defined as `d_D(L₁, L₂) = Pr_D(L₁ Δ L₂)` (Section 2). -/
noncomputable def languageDist (D : PMF (List α)) (L₁ L₂ : Language α) : ℝ :=
  languageMeasure D (symmDiff L₁ L₂)

/-- Formula expressing `languageDist` via `PMF.toOuterMeasure`. -/
theorem languageDist_eq_toOuterMeasure_toReal (D : PMF (List α)) (L₁ L₂ : Language α) :
    languageDist D L₁ L₂ = (D.toOuterMeasure {w | w ∈ symmDiff L₁ L₂}).toReal := by
  rfl

/-- Information gain of an extracted language `L_learned` relative to the original language
`L_orig` and noisy language `L_noisy` under distribution `D` (Section 3.1). -/
noncomputable def informationGain (D : PMF (List α))
    (L_orig L_noisy L_learned : Language α) : ℝ :=
  languageDist D L_orig L_noisy / languageDist D L_orig L_learned

/-- Language measure is nonnegative. -/
theorem languageMeasure_nonneg (D : PMF (List α)) (L : Language α) :
    0 ≤ languageMeasure D L := by
  unfold languageMeasure
  exact ENNReal.toReal_nonneg

/-- Language measure is at most `1`. -/
theorem languageMeasure_le_one (D : PMF (List α)) (L : Language α) :
    languageMeasure D L ≤ 1 := by
  unfold languageMeasure
  have hle : D.toOuterMeasure {w | w ∈ L} ≤ 1 := by
    calc
      D.toOuterMeasure {w | w ∈ L} ≤ D.toOuterMeasure Set.univ :=
        D.toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 := by simp [PMF.toOuterMeasure_apply]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- Language distance is nonnegative. -/
theorem languageDist_nonneg (D : PMF (List α)) (L₁ L₂ : Language α) :
    0 ≤ languageDist D L₁ L₂ :=
  languageMeasure_nonneg D _

/-- Language distance is at most `1`. -/
theorem languageDist_le_one (D : PMF (List α)) (L₁ L₂ : Language α) :
    languageDist D L₁ L₂ ≤ 1 :=
  languageMeasure_le_one D _

/-- Language distance is symmetric. -/
theorem languageDist_comm (D : PMF (List α)) (L₁ L₂ : Language α) :
    languageDist D L₁ L₂ = languageDist D L₂ L₁ := by
  simp only [languageDist, symmDiff_comm]

/-- Distance from a language to itself is `0`. -/
@[simp]
theorem languageDist_self (D : PMF (List α)) (L : Language α) :
    languageDist D L L = 0 := by
  unfold languageDist languageMeasure
  have hemp : {w : List α | w ∈ symmDiff L L} = ∅ := by
    ext w
    rw [Set.mem_ofPred_eq, symmDiff_self]
    exact iff_of_false (fun h ↦ h) (Set.notMem_empty w)
  rw [hemp]
  simp

/-- The real weight of word `w` under the geometric word distribution `D_μ` (Section 2):
`μ * ((1 - μ) / |α|) ^ |w|`. -/
noncomputable def geomWordWeight [Fintype α] (μ : ℝ) (w : List α) : ℝ :=
  μ * ((1 - μ) / (Fintype.card α : ℝ)) ^ w.length

/-- Formula for `geomWordWeight`. -/
theorem geomWordWeight_eq [Fintype α] (μ : ℝ) (w : List α) :
    geomWordWeight (α := α) μ w = μ * ((1 - μ) / (Fintype.card α : ℝ)) ^ w.length := by
  rfl

/-- Nonnegativity of the geometric word weight for `μ ∈ (0, 1)`. -/
theorem geomWordWeight_nonneg [Fintype α] {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (w : List α) :
    0 ≤ geomWordWeight (α := α) μ w := by
  unfold geomWordWeight
  exact mul_nonneg hμ0.le (pow_nonneg (div_nonneg (sub_nonneg.mpr hμ1.le) (Nat.cast_nonneg _)) _)

private lemma tsum_geomWordWeight_ennreal [Fintype α] [Nonempty α] {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    (∑' w : List α, ENNReal.ofReal (geomWordWeight (α := α) μ w)) = 1 := by
  let e : List α ≃ Σ n : ℕ, Fin n → α :=
    { toFun := fun w ↦ ⟨w.length, fun i ↦ w[i]⟩
      invFun := fun p ↦ List.ofFn p.2
      left_inv := fun w ↦ by simp
      right_inv := fun ⟨n, f⟩ ↦ by
        refine Sigma.ext (by simp) ?_
        apply Function.hfunext (by simp)
        intro i j hij
        have hval : ∀ {m : ℕ} (hm : m = n) (a : Fin m) (b : Fin n), HEq a b → a.1 = b.1 := by
          rintro _ rfl a b hab
          cases eq_of_heq hab
          rfl
        have hij' : i.1 = j.1 := hval (by simp) i j hij
        refine heq_of_eq ?_
        simp only [Fin.getElem_fin, List.getElem_ofFn]
        exact congrArg f (Fin.ext hij') }
  rw [← e.symm.tsum_eq]
  rw [tsum_sigma']
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlen : ∀ (n : ℕ) (f : Fin n → α),
      geomWordWeight (α := α) μ (e.symm ⟨n, f⟩) =
        μ * ((1 - μ) / (Fintype.card α : ℝ)) ^ n := by
    intro n f
    simp [e, geomWordWeight]
  have hinner : ∀ n : ℕ,
      (∑' f : Fin n → α, ENNReal.ofReal (geomWordWeight (α := α) μ (e.symm ⟨n, f⟩))) =
        ENNReal.ofReal (μ * (1 - μ) ^ n) := by
    intro n
    simp_rw [hlen n, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    rw [div_pow, Nat.cast_pow]
    have hc : ((Fintype.card α : ℝ) ^ n) ≠ 0 := pow_ne_zero n hcard_pos.ne'
    field_simp [hc]
  simp_rw [hinner]
  have hsum : HasSum (fun n : ℕ ↦ μ * (1 - μ) ^ n) (μ * (1 - (1 - μ))⁻¹) :=
    (hasSum_geometric_of_lt_one (sub_nonneg.mpr hμ1.le) (by linarith)).mul_left μ
  have hval : μ * (1 - (1 - μ))⁻¹ = 1 := by
    have hμne : μ ≠ 0 := hμ0.ne'
    field_simp [hμne]
    ring
  rw [hval] at hsum
  have hnonneg : ∀ n : ℕ, 0 ≤ μ * (1 - μ) ^ n := fun n ↦
    mul_nonneg hμ0.le (pow_nonneg (sub_nonneg.mpr hμ1.le) n)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

/-- The geometric word distribution `D_μ` over `α*` with parameter `μ ∈ (0, 1)` (Section 2):
`Pr_{D_μ}(w) = μ * ((1 - μ) / |α|) ^ |w|`. -/
noncomputable def geomWordPMF [Fintype α] [Nonempty α] {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) : PMF (List α) :=
  ⟨fun w ↦ ENNReal.ofReal (geomWordWeight (α := α) μ w),
    by
      rw [← tsum_geomWordWeight_ennreal (α := α) hμ0 hμ1]
      exact CompleteLattice.summable.hasSum⟩

/-- Evaluation of `geomWordPMF` at a word `w`. -/
@[simp]
theorem geomWordPMF_apply [Fintype α] [Nonempty α] {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (w : List α) :
    geomWordPMF (α := α) hμ0 hμ1 w = ENNReal.ofReal (geomWordWeight (α := α) μ w) := by
  rfl

/-- Real value of `geomWordPMF` at a word `w`. -/
theorem geomWordPMF_toReal [Fintype α] [Nonempty α] {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (w : List α) :
    (geomWordPMF (α := α) hμ0 hμ1 w).toReal = geomWordWeight (α := α) μ w := by
  rw [geomWordPMF_apply, ENNReal.toReal_ofReal (geomWordWeight_nonneg hμ0 hμ1 w)]

end WordDistribution

section RandomLanguages

variable {α : Type*}

/-- Converts an indicator outcome `ω : List α → Bool` into the corresponding language
`{w | ω w = true}`. -/
def toLanguage (ω : List α → Bool) : Language α :=
  {w | ω w = true}

/-- Membership characterization for `toLanguage`. -/
@[simp]
theorem mem_toLanguage {ω : List α → Bool} {w : List α} :
    w ∈ toLanguage ω ↔ ω w = true := by
  rfl

/-- A random language over `α` (Section 3.2): each word `w ∈ α*` is included independently with
probability `prob w ∈ [0, 1]`. -/
@[ext]
structure RandomLanguage (α : Type*) where
  /-- Inclusion probability `Pr(w ∈ R)` for each word `w`. -/
  prob : List α → ℝ
  /-- Inclusion probabilities are nonnegative. -/
  prob_nonneg : ∀ w, 0 ≤ prob w
  /-- Inclusion probabilities are at most `1`. -/
  prob_le_one : ∀ w, prob w ≤ 1

/-- The Bernoulli measure on `Bool` for a single word `w` under a random language `R`. -/
noncomputable def RandomLanguage.wordMeasure (R : RandomLanguage α) (w : List α) : Measure Bool :=
  bernoulliMeasure true false ⟨R.prob w, R.prob_nonneg w, R.prob_le_one w⟩

/-- `R.wordMeasure w` is a probability measure. -/
instance RandomLanguage.isProbabilityMeasure_wordMeasure (R : RandomLanguage α) (w : List α) :
    IsProbabilityMeasure (R.wordMeasure w) := by
  unfold RandomLanguage.wordMeasure
  infer_instance

/-- Probability of `{true}` under `R.wordMeasure w`. -/
@[simp]
theorem RandomLanguage.wordMeasure_true (R : RandomLanguage α) (w : List α) :
    R.wordMeasure w {true} = ENNReal.ofReal (R.prob w) := by
  unfold RandomLanguage.wordMeasure
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by decide)]
  exact (ENNReal.ofReal_eq_coe_nnreal (R.prob_nonneg w)).symm

/-- Probability of `{false}` under `R.wordMeasure w`. -/
@[simp]
theorem RandomLanguage.wordMeasure_false (R : RandomLanguage α) (w : List α) :
    R.wordMeasure w {false} = ENNReal.ofReal (1 - R.prob w) := by
  unfold RandomLanguage.wordMeasure
  rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by decide) rfl]
  exact (ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr (R.prob_le_one w))).symm

/-- The product probability measure on `List α → Bool` representing independent word membership
draws for a random language `R` (Section 3.2). -/
noncomputable def RandomLanguage.measure (R : RandomLanguage α) : Measure (List α → Bool) :=
  Measure.infinitePi (fun w ↦ R.wordMeasure w)

/-- `R.measure` is a probability measure. -/
instance RandomLanguage.isProbabilityMeasure (R : RandomLanguage α) :
    IsProbabilityMeasure R.measure := by
  unfold RandomLanguage.measure
  infer_instance

/-- Marginal probability that word `w` belongs to the random language `R`. -/
theorem RandomLanguage.measure_mem_word (R : RandomLanguage α) (w : List α) :
    R.measure {ω | w ∈ toLanguage ω} = ENNReal.ofReal (R.prob w) := by
  classical
  have hset : {ω : List α → Bool | w ∈ toLanguage ω} =
      Set.pi ({w} : Finset (List α)) (fun _ ↦ {true}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_toLanguage, Finset.coe_singleton, Set.mem_pi,
      Set.mem_singleton_iff, forall_eq]
  rw [hset, RandomLanguage.measure, Measure.infinitePi_pi]
  · simp
  · intro _ _
    exact measurableSet_singleton true

/-- Marginal probability that word `w` does not belong to the random language `R`. -/
theorem RandomLanguage.measure_notMem_word (R : RandomLanguage α) (w : List α) :
    R.measure {ω | w ∉ toLanguage ω} = ENNReal.ofReal (1 - R.prob w) := by
  classical
  have hset : {ω : List α → Bool | w ∉ toLanguage ω} =
      Set.pi ({w} : Finset (List α)) (fun _ ↦ {false}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_toLanguage, Bool.not_eq_true, Finset.coe_singleton,
      Set.mem_pi, Set.mem_singleton_iff, forall_eq]
  rw [hset, RandomLanguage.measure, Measure.infinitePi_pi]
  · simp
  · intro _ _
    exact measurableSet_singleton false

/-- Exact probability of realizing a prescribed subset `W ⊆ W₀` on a finite window `W₀`. -/
theorem RandomLanguage.measure_inter_finset [DecidableEq α] (R : RandomLanguage α)
    (W₀ W : Finset (List α)) (hW : W ⊆ W₀) :
    R.measure {ω | {w | w ∈ toLanguage ω} ∩ (W₀ : Set (List α)) = (W : Set (List α))} =
      ∏ w ∈ W₀, ENNReal.ofReal (if w ∈ W then R.prob w else 1 - R.prob w) := by
  have hset : {ω : List α → Bool |
      {w | w ∈ toLanguage ω} ∩ (W₀ : Set (List α)) = (W : Set (List α))} =
      Set.pi (W₀ : Set (List α)) (fun w ↦ if w ∈ W then {true} else {false}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe]
    constructor
    · intro h w hw
      by_cases hwW : w ∈ W
      · simp only [hwW, ↓reduceIte, Set.mem_singleton_iff]
        have hmem : w ∈ {w | w ∈ toLanguage ω} ∩ (W₀ : Set (List α)) := by
          rw [h]; exact hwW
        exact hmem.1
      · simp only [hwW, ↓reduceIte, Set.mem_singleton_iff]
        by_contra hne
        have htrue : ω w = true := by cases hω : ω w <;> simp_all
        have hmem : w ∈ (W : Set (List α)) := by rw [← h]; exact ⟨htrue, hw⟩
        exact hwW hmem
    · intro h
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_toLanguage, Finset.mem_coe]
      constructor
      · rintro ⟨htrue, hw0⟩
        by_contra hwW
        have hf := h w hw0
        simp [hwW, htrue] at hf
      · intro hwW
        have hw0 : w ∈ W₀ := hW hwW
        have ht := h w hw0
        simp only [hwW, ↓reduceIte, Set.mem_singleton_iff] at ht
        exact ⟨ht, hw0⟩
  rw [hset, RandomLanguage.measure, Measure.infinitePi_pi]
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    split_ifs <;> simp
  · intro w _
    split_ifs <;> exact measurableSet_singleton _

/-- Real-valued probability of realizing a prescribed subset `W ⊆ W₀` on a finite window `W₀`. -/
theorem RandomLanguage.measureReal_inter_finset [DecidableEq α] (R : RandomLanguage α)
    (W₀ W : Finset (List α)) (hW : W ⊆ W₀) :
    R.measure.real {ω | {w | w ∈ toLanguage ω} ∩ (W₀ : Set (List α)) = (W : Set (List α))} =
      ∏ w ∈ W₀, (if w ∈ W then R.prob w else 1 - R.prob w) := by
  rw [Measure.real, R.measure_inter_finset W₀ W hW, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_ofReal (R.prob_nonneg w)
  · exact ENNReal.toReal_ofReal (sub_nonneg.mpr (R.prob_le_one w))

/-- Upper bound on the cylinder probability over `W₀` when both inclusion and exclusion
probabilities are bounded by `c` on every word in `W₀`. -/
theorem RandomLanguage.measureReal_inter_finset_le_pow (R : RandomLanguage α)
    (W₀ W : Finset (List α)) (hW : W ⊆ W₀) {c : ℝ}
    (hc : ∀ w ∈ W₀, R.prob w ≤ c ∧ 1 - R.prob w ≤ c) :
    R.measure.real
        {ω | {w | w ∈ toLanguage ω} ∩ (W₀ : Set (List α)) = (W : Set (List α))} ≤
      c ^ W₀.card := by
  classical
  rw [R.measureReal_inter_finset W₀ W hW]
  calc
    ∏ w ∈ W₀, (if w ∈ W then R.prob w else 1 - R.prob w)
      ≤ ∏ _w ∈ W₀, c := by
        refine Finset.prod_le_prod₀ (fun w _ ↦ ?_) (fun w hw ↦ ?_)
        · split_ifs
          · exact R.prob_nonneg w
          · exact sub_nonneg.mpr (R.prob_le_one w)
        · split_ifs
          · exact (hc w hw).1
          · exact (hc w hw).2
    _ = c ^ W₀.card := by simp

end RandomLanguages

section NoiseModels

variable {α Q : Type*}

/-- **Noisy output perturbation** `L^{→ p}` of a language `L` with flip probability `p ∈ [0, 1]`
(Section 3.2): `Pr(w ∈ L^{→ p}) = (1 - p) 1_{w ∈ L} + p 1_{w ∉ L}`. -/
noncomputable def noisyOutput (L : Language α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    RandomLanguage α where
  prob w := by
    classical
    exact if w ∈ L then 1 - p else p
  prob_nonneg w := by
    classical
    split_ifs
    · linarith
    · exact hp0
  prob_le_one w := by
    classical
    split_ifs
    · linarith
    · exact hp1

/-- Inclusion probability under `noisyOutput` for a word in `L`. -/
theorem noisyOutput_prob_of_mem {L : Language α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {w : List α} (hw : w ∈ L) :
    (noisyOutput L hp0 hp1).prob w = 1 - p := by
  simp [noisyOutput, hw]

/-- Inclusion probability under `noisyOutput` for a word not in `L`. -/
theorem noisyOutput_prob_of_notMem {L : Language α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {w : List α} (hw : w ∉ L) :
    (noisyOutput L hp0 hp1).prob w = p := by
  simp [noisyOutput, hw]

/-- **DFA with noisy output** `L(A^{→ p})` (Section 3.2). -/
noncomputable def noisyOutputDFA (A : DFA α Q) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    RandomLanguage α :=
  noisyOutput A.accepts hp0 hp1

/-- Single-letter substitution probability in the noisy input model (Section 3.2):
`1 - p` if `a = b`, and `p / (|α| - 1)` if `a ≠ b`. -/
noncomputable def noisyLetterProb [Fintype α] (p : ℝ) (a b : α) : ℝ :=
  let _ := Classical.decEq α
  if a = b then 1 - p else p / ((Fintype.card α : ℝ) - 1)

/-- Single-letter substitution probability when `a = b`. -/
@[simp]
theorem noisyLetterProb_self [Fintype α] (p : ℝ) (a : α) :
    noisyLetterProb p a a = 1 - p := by
  simp [noisyLetterProb]

/-- Single-letter substitution probability when `a ≠ b`. -/
theorem noisyLetterProb_ne [Fintype α] (p : ℝ) {a b : α} (hab : a ≠ b) :
    noisyLetterProb p a b = p / ((Fintype.card α : ℝ) - 1) := by
  simp [noisyLetterProb, hab]

/-- Nonnegativity of `noisyLetterProb`. -/
theorem noisyLetterProb_nonneg [Fintype α] (hα : 1 < Fintype.card α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : α) :
    0 ≤ noisyLetterProb p a b := by
  classical
  have hden : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by
    have : (1 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hα
    linarith
  by_cases hab : a = b
  · subst hab; simp [hp1]
  · rw [noisyLetterProb_ne p hab]
    exact div_nonneg hp0 hden.le

/-- Positivity of `noisyLetterProb` when `0 < p < 1` and `|α| > 1`. -/
theorem noisyLetterProb_pos [Fintype α] (hα : 1 < Fintype.card α)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a b : α) :
    0 < noisyLetterProb p a b := by
  classical
  have hden : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by
    have : (1 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hα
    linarith
  by_cases hab : a = b
  · subst hab; simp [hp1]
  · rw [noisyLetterProb_ne p hab]
    exact div_pos hp0 hden

/-- Lower bound on `noisyLetterProb` by `min (p / (|α| - 1)) (1 - p)`. -/
theorem min_le_noisyLetterProb [Fintype α] (p : ℝ) (a b : α) :
    min (p / ((Fintype.card α : ℝ) - 1)) (1 - p) ≤ noisyLetterProb p a b := by
  classical
  by_cases hab : a = b
  · subst hab; simp
  · rw [noisyLetterProb_ne p hab]; exact min_le_left _ _

/-- The noisy letter substitution probabilities sum to `1` over all target letters `b ∈ α`. -/
theorem sum_noisyLetterProb [Fintype α] (hα : 1 < Fintype.card α) (p : ℝ) (a : α) :
    ∑ b : α, noisyLetterProb p a b = 1 := by
  classical
  have hden : ((Fintype.card α : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hα
    linarith
  calc
    ∑ b : α, noisyLetterProb p a b
      = noisyLetterProb p a a + ∑ b ∈ Finset.univ.erase a, noisyLetterProb p a b := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    _ = (1 - p) + ∑ b ∈ Finset.univ.erase a, p / ((Fintype.card α : ℝ) - 1) := by
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun b hb ↦ ?_
          exact noisyLetterProb_ne p (Finset.ne_of_mem_erase hb).symm
    _ = (1 - p) + ((Fintype.card α - 1 : ℕ) : ℝ) * (p / ((Fintype.card α : ℝ) - 1)) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, nsmul_eq_mul]
    _ = 1 := by
        have hcast : ((Fintype.card α - 1 : ℕ) : ℝ) = (Fintype.card α : ℝ) - 1 := by
          rw [Nat.cast_sub (le_of_lt hα), Nat.cast_one]
        rw [hcast]
        field_simp [hden]
        ring

/-- Single-letter substitution `PMF α` around `a` with noise probability `p`. -/
noncomputable def noisyLetterPMF [Fintype α] (hα : 1 < Fintype.card α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : α) : PMF α :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (noisyLetterProb p a b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ noisyLetterProb_nonneg hα hp0 hp1 a b),
      sum_noisyLetterProb hα p a, ENNReal.ofReal_one])

/-- Evaluation of `noisyLetterPMF`. -/
@[simp]
theorem noisyLetterPMF_apply [Fintype α] (hα : 1 < Fintype.card α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : α) :
    noisyLetterPMF hα hp0 hp1 a b = ENNReal.ofReal (noisyLetterProb p a b) := by
  unfold noisyLetterPMF
  exact PMF.ofFintype_apply _ b

/-- Word-to-word perturbation probability `Pr(w̃ = w')` for equal-length words `w` and `w'`,
equal to `0` if `w.length ≠ w'.length` (Section 3.2). -/
noncomputable def noisyWordProb [Fintype α] (p : ℝ) (w w' : List α) : ℝ :=
  if h : w.length = w'.length then
    ∏ i : Fin w.length, noisyLetterProb p w[i] (w'[i.1]'(h ▸ i.2))
  else 0

/-- Evaluation of `noisyWordProb` on a word `w` and a length-indexed word `List.ofFn f`. -/
theorem noisyWordProb_ofFn [Fintype α] (p : ℝ) (w : List α) (f : Fin w.length → α) :
    noisyWordProb p w (List.ofFn f) = ∏ i : Fin w.length, noisyLetterProb p w[i] (f i) := by
  unfold noisyWordProb
  split_ifs with hlen
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [List.getElem_ofFn]
  · exact (hlen List.length_ofFn.symm).elim

/-- `noisyWordProb` on empty words equals `1`. -/
@[simp]
theorem noisyWordProb_nil [Fintype α] (p : ℝ) : noisyWordProb (α := α) p [] [] = 1 := by
  unfold noisyWordProb
  simp

/-- `noisyWordProb` on singleton words equals `noisyLetterProb`. -/
@[simp]
theorem noisyWordProb_singleton [Fintype α] (p : ℝ) (a b : α) :
    noisyWordProb p [a] [b] = noisyLetterProb p a b := by
  unfold noisyWordProb
  simp

/-- `noisyWordProb` is strictly positive for equal-length words when `|α| > 1` and `0 < p < 1`. -/
theorem noisyWordProb_pos [Fintype α] (hα : 1 < Fintype.card α)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {w w' : List α} (h : w.length = w'.length) :
    0 < noisyWordProb p w w' := by
  unfold noisyWordProb
  split_ifs
  exact Finset.prod_pos fun i _ ↦ noisyLetterProb_pos hα hp0 hp1 _ _

/-- `noisyWordProb` is nonnegative for `p ∈ [0, 1]`. -/
theorem noisyWordProb_nonneg [Fintype α] (hα : 1 < Fintype.card α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w w' : List α) :
    0 ≤ noisyWordProb p w w' := by
  unfold noisyWordProb
  split_ifs
  · exact Finset.prod_nonneg fun i _ ↦ noisyLetterProb_nonneg hα hp0 hp1 _ _
  · exact le_rfl

/-- `noisyWordProb` factors multiplicatively across word concatenation of matching lengths. -/
theorem noisyWordProb_append [Fintype α] (p : ℝ) {u u' v v' : List α}
    (hu : u.length = u'.length) (hv : v.length = v'.length) :
    noisyWordProb p (u ++ v) (u' ++ v') = noisyWordProb p u u' * noisyWordProb p v v' := by
  have huv : (u ++ v).length = (u' ++ v').length := by simp [hu, hv]
  unfold noisyWordProb
  simp only [huv, hu, hv, ↓reduceDIte]
  let e : Fin u.length ⊕ Fin v.length ≃ Fin (u ++ v).length :=
    finSumFinEquiv.trans (finCongr List.length_append.symm)
  rw [← Fintype.prod_equiv e (fun x ↦ match x with
      | Sum.inl i => noisyLetterProb p u[i] (u'[i.1]'(hu ▸ i.2))
      | Sum.inr j => noisyLetterProb p v[j] (v'[j.1]'(hv ▸ j.2)))
    (fun i ↦ noisyLetterProb p (u ++ v)[i] ((u' ++ v')[i.1]'(huv ▸ i.2)))]
  · rw [Fintype.prod_sum_type]
  · rintro (i | j)
    · have hi1 : (e (Sum.inl i)).1 = i.1 := by simp [e]
      have hi2 : i.1 < u.length := i.2
      have hi3 : i.1 < u'.length := hu ▸ i.2
      simp only [Fin.getElem_fin, hi1, List.getElem_append_left hi2, List.getElem_append_left hi3]
    · have hj1 : (e (Sum.inr j)).1 = u.length + j.1 := by simp [e]
      have hj2 : ¬ (u.length + j.1 < u.length) := by omega
      have hj3 : ¬ (u.length + j.1 < u'.length) := by omega
      simp only [Fin.getElem_fin, hj1, List.getElem_append_right (le_of_not_gt hj2),
        List.getElem_append_right (le_of_not_gt hj3)]
      congr 2
      · simp
      · omega

/-- Lower bound on `noisyWordProb` for equal-length words `w` and `w'`. -/
theorem min_pow_le_noisyWordProb [Fintype α] (hα : 1 < Fintype.card α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {w w' : List α} (h : w.length = w'.length) :
    (min (p / ((Fintype.card α : ℝ) - 1)) (1 - p)) ^ w.length ≤ noisyWordProb p w w' := by
  unfold noisyWordProb
  split_ifs
  have hmin_nn : 0 ≤ min (p / ((Fintype.card α : ℝ) - 1)) (1 - p) := by
    refine le_min ?_ (sub_nonneg.mpr hp1)
    have hden : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by
      have : (1 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hα
      linarith
    exact div_nonneg hp0 hden.le
  calc
    (min (p / ((Fintype.card α : ℝ) - 1)) (1 - p)) ^ w.length
      = ∏ _i : Fin w.length, min (p / ((Fintype.card α : ℝ) - 1)) (1 - p) := by simp
    _ ≤ ∏ i : Fin w.length, noisyLetterProb p w[i] (w'[i.1]'(h ▸ i.2)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hmin_nn) (fun i _ ↦ min_le_noisyLetterProb p _ _)

/-- Sum of `noisyWordProb p w (List.ofFn f)` over all `f : Fin w.length → α` is `1`. -/
theorem sum_noisyWordProb_ofFn [Fintype α] (hα : 1 < Fintype.card α) (p : ℝ) (w : List α) :
    ∑ f : Fin w.length → α, noisyWordProb p w (List.ofFn f) = 1 := by
  simp_rw [noisyWordProb_ofFn]
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one fun i _ ↦ sum_noisyLetterProb hα p w[i]

/-- The noisy input inclusion probability `Pr(w ∈ L^{← p})` (Section 3.2):
`∑_{w' ∈ L, |w'| = |w|} ∏_{i=1}^{|w|} ((1 - p) 1_{a_i = b_i} + (p / (|α| - 1)) 1_{a_i ≠ b_i})`. -/
noncomputable def noisyInputProb [Fintype α] (L : Language α) (p : ℝ) (w : List α) : ℝ :=
  let _ := Classical.decPred (· ∈ L)
  ∑ f : Fin w.length → α, if List.ofFn f ∈ L then noisyWordProb p w (List.ofFn f) else 0

/-- Explicit finite-sum formula for `noisyInputProb`. -/
theorem noisyInputProb_eq_sum [Fintype α] (L : Language α) [DecidablePred (· ∈ L)]
    (p : ℝ) (w : List α) :
    noisyInputProb L p w =
      ∑ f : Fin w.length → α, if List.ofFn f ∈ L then noisyWordProb p w (List.ofFn f) else 0 := by
  unfold noisyInputProb
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hf : List.ofFn f ∈ L <;> simp [hf]

/-- `noisyInputProb` is nonnegative. -/
theorem noisyInputProb_nonneg [Fintype α] (hα : 1 < Fintype.card α)
    (L : Language α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : List α) :
    0 ≤ noisyInputProb L p w := by
  classical
  unfold noisyInputProb
  refine Finset.sum_nonneg fun f _ ↦ ?_
  split_ifs
  · exact noisyWordProb_nonneg hα hp0 hp1 w (List.ofFn f)
  · exact le_rfl

/-- `noisyInputProb` is at most `1`. -/
theorem noisyInputProb_le_one [Fintype α] (hα : 1 < Fintype.card α)
    (L : Language α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : List α) :
    noisyInputProb L p w ≤ 1 := by
  classical
  calc
    noisyInputProb L p w
      ≤ ∑ f : Fin w.length → α, noisyWordProb p w (List.ofFn f) := by
        unfold noisyInputProb
        refine Finset.sum_le_sum fun f _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact noisyWordProb_nonneg hα hp0 hp1 w (List.ofFn f)
    _ = 1 := sum_noisyWordProb_ofFn hα p w

/-- Complementarity identity for `noisyInputProb`: `Pr(w ∉ L^{← p}) = Pr(w ∈ (Lᶜ)^{← p})`. -/
theorem one_sub_noisyInputProb [Fintype α] (hα : 1 < Fintype.card α)
    (L : Language α) (p : ℝ) (w : List α) :
    1 - noisyInputProb L p w = noisyInputProb Lᶜ p w := by
  classical
  have hsum : noisyInputProb L p w + noisyInputProb Lᶜ p w = 1 := by
    unfold noisyInputProb
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ f : Fin w.length → α,
        (if List.ofFn f ∈ L then noisyWordProb p w (List.ofFn f) else 0) +
          (if List.ofFn f ∈ Lᶜ then noisyWordProb p w (List.ofFn f) else 0) =
          noisyWordProb p w (List.ofFn f) := by
      intro f
      have hcompl : List.ofFn f ∈ Lᶜ ↔ List.ofFn f ∉ L := Iff.rfl
      by_cases hf : List.ofFn f ∈ L
      · simp [hf, hcompl]
      · simp [hf, hcompl]
    simp_rw [hpt]
    exact sum_noisyWordProb_ofFn hα p w
  linarith

/-- **Noisy input perturbation** `L^{← p}` of a language `L` over an alphabet with `|α| > 1`
(Section 3.2). -/
noncomputable def noisyInput [Fintype α] (hα : 1 < Fintype.card α)
    (L : Language α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : RandomLanguage α where
  prob := noisyInputProb L p
  prob_nonneg := noisyInputProb_nonneg hα L hp0 hp1
  prob_le_one := noisyInputProb_le_one hα L hp0 hp1

/-- Inclusion probability of `noisyInput`. -/
@[simp]
theorem noisyInput_prob [Fintype α] (hα : 1 < Fintype.card α)
    (L : Language α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : List α) :
    (noisyInput hα L hp0 hp1).prob w = noisyInputProb L p w := by
  rfl

/-- **DFA with noisy input** `L(A^{← p})` (Section 3.2). -/
noncomputable def noisyInputDFA [Fintype α] (hα : 1 < Fintype.card α)
    (A : DFA α Q) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : RandomLanguage α :=
  noisyInput hα A.accepts hp0 hp1

/-- Inclusion probability of `noisyInputDFA`. -/
@[simp]
theorem noisyInputDFA_prob [Fintype α] (hα : 1 < Fintype.card α)
    (A : DFA α Q) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : List α) :
    (noisyInputDFA hα A hp0 hp1).prob w = noisyInputProb A.accepts p w := by
  rfl

/-- The coupled random word `w̃` obtained by independently perturbing every letter of `w`
according to `noisyLetterPMF` (Sections 3.2 and 5). -/
noncomputable def noisyWordPMF [Fintype α] (hα : 1 < Fintype.card α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : List α) : PMF (List α) :=
  (PMF.ofFintype (fun f : Fin w.length → α ↦ ENNReal.ofReal (noisyWordProb p w (List.ofFn f))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun f _ ↦ noisyWordProb_nonneg hα hp0 hp1 w (List.ofFn f)),
      sum_noisyWordProb_ofFn hα p w, ENNReal.ofReal_one])).map List.ofFn

/-- Probability that the coupled perturbed word `w̃` equals `w'`. -/
theorem noisyWordPMF_apply [Fintype α] (hα : 1 < Fintype.card α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w w' : List α) :
    noisyWordPMF hα hp0 hp1 w w' = ENNReal.ofReal (noisyWordProb p w w') := by
  classical
  unfold noisyWordPMF
  rw [PMF.map_apply]
  by_cases hlen : w.length = w'.length
  · let f₀ : Fin w.length → α := fun i ↦ w'[i.1]'(hlen ▸ i.2)
    have hf₀ : List.ofFn f₀ = w' := by
      apply List.ext_getElem (by simp [f₀, hlen])
      intro i hi1 hi2
      simp [f₀]
    rw [tsum_eq_single f₀]
    · simp [hf₀]
    · intro f hf
      have hne : w' ≠ List.ofFn f := by
        intro heq
        apply hf
        ext i
        have hi' : i.1 < w'.length := hlen ▸ i.2
        have hget := congrArg (fun l ↦ l[i.1]?) heq
        rw [List.getElem?_eq_getElem hi', List.getElem?_ofFn] at hget
        simp only [i.2, ↓reduceDIte] at hget
        exact (Option.some.inj hget).symm
      simp [hne]
  · have hzero : noisyWordProb p w w' = 0 := by
      unfold noisyWordProb
      simp only [hlen, ↓reduceDIte]
    rw [hzero, ENNReal.ofReal_zero]
    refine tsum_eq_zero_iff.mpr fun f ↦ ?_
    have hne : w' ≠ List.ofFn f := by
      intro heq
      apply hlen
      simpa using congrArg List.length heq.symm
    simp [hne]

/-- The coupled perturbed-word process `w̃` yields the exact same language membership probability
as `noisyInputProb L p w`. -/
theorem noisyWordPMF_toOuterMeasure [Fintype α] (hα : 1 < Fintype.card α)
    (L : Language α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : List α) :
    (noisyWordPMF hα hp0 hp1 w).toOuterMeasure {u | u ∈ L} =
      ENNReal.ofReal (noisyInputProb L p w) := by
  classical
  unfold noisyWordPMF
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_ofFintype_apply, tsum_fintype]
  unfold noisyInputProb
  rw [ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : List.ofFn f ∈ L
    · simp [Set.indicator_of_mem, hf]
    · simp [Set.indicator_of_notMem, hf]
  · intro f _
    split_ifs
    · exact noisyWordProb_nonneg hα hp0 hp1 w (List.ofFn f)
    · exact le_rfl

/-- Pushing forward independent perturbed-word draws `(w̃)_{w ∈ α*}` by membership in `L` produces
the exact law `(noisyInput hα L hp0 hp1).measure`. -/
theorem map_infinitePi_noisyWordPMF_eq_noisyInput [Fintype α]
    (hα : 1 < Fintype.card α) (L : Language α) [DecidablePred (· ∈ L)]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let _ : MeasurableSpace (List α) := ⊤
    (Measure.infinitePi (fun w : List α ↦ (noisyWordPMF hα hp0 hp1 w).toMeasure)).map
        (fun f w ↦ decide (f w ∈ L)) =
      (noisyInput hα L hp0 hp1).measure := by
  intro _
  have : DiscreteMeasurableSpace (List α) := ⟨fun _ ↦ trivial⟩
  have hmeas : ∀ _ : List α, Measurable (fun w' : List α ↦ decide (w' ∈ L)) :=
    fun _ ↦ measurable_of_countable _
  have hmap : (Measure.infinitePi (fun w : List α ↦ (noisyWordPMF hα hp0 hp1 w).toMeasure)).map
      (fun f w ↦ decide (f w ∈ L)) =
      Measure.infinitePi (fun w : List α ↦
        (noisyWordPMF hα hp0 hp1 w).toMeasure.map (fun w' ↦ decide (w' ∈ L))) :=
    Measure.infinitePi_map_pi (μ := fun w : List α ↦ (noisyWordPMF hα hp0 hp1 w).toMeasure)
      (f := fun _ w' ↦ decide (w' ∈ L)) hmeas
  rw [hmap]
  unfold RandomLanguage.measure
  congr 1
  ext w s hs
  have hsingle : ∀ x : Bool,
      ((noisyWordPMF hα hp0 hp1 w).toMeasure.map (fun w' ↦ decide (w' ∈ L))) {x} =
        ((noisyInput hα L hp0 hp1).wordMeasure w) {x} := by
    intro x
    rw [Measure.map_apply (hmeas w) (measurableSet_singleton x),
      PMF.toMeasure_apply _ MeasurableSet.of_discrete, ← PMF.toOuterMeasure_apply]
    cases x
    · have hpre : (fun w' : List α ↦ decide (w' ∈ L)) ⁻¹' {false} = {u | u ∈ Lᶜ} := by
        ext w'
        change decide (w' ∈ L) = false ↔ w' ∉ L
        simp
      rw [hpre, noisyWordPMF_toOuterMeasure hα Lᶜ hp0 hp1 w,
        RandomLanguage.wordMeasure_false, noisyInput_prob, one_sub_noisyInputProb hα L p w]
    · have hpre : (fun w' : List α ↦ decide (w' ∈ L)) ⁻¹' {true} = {u | u ∈ L} := by
        ext w'
        change decide (w' ∈ L) = true ↔ w' ∈ L
        simp
      rw [hpre, noisyWordPMF_toOuterMeasure hα L hp0 hp1 w,
        RandomLanguage.wordMeasure_true, noisyInput_prob]
  have hmeq : (noisyWordPMF hα hp0 hp1 w).toMeasure.map (fun w' ↦ decide (w' ∈ L)) =
      (noisyInput hα L hp0 hp1).wordMeasure w :=
    Measure.ext_iff_singleton.mpr hsingle
  rw [hmeq]

/-- Inductive counter function `c̄ : α* → ℤ` associated to `c : α ∪ {λ} → ℤ` (Section 3.2),
with `none` representing the empty word `λ` and `some a` representing letter `a ∈ α`. -/
def counterEval (c : Option α → ℤ) (w : List α) : ℤ :=
  w.foldl (fun acc a ↦ acc + c (some a)) (c none)

/-- Foldl characterization of `counterEval`. -/
theorem counterEval_eq_foldl (c : Option α → ℤ) (w : List α) :
    counterEval c w = w.foldl (fun acc a ↦ acc + c (some a)) (c none) := by
  rfl

/-- Counter evaluation on the empty word `λ` equals `c(λ)`. -/
@[simp]
theorem counterEval_nil (c : Option α → ℤ) : counterEval c [] = c none := by
  rfl

/-- Counter evaluation obeys `c̄(wa) = c̄(w) + c(a)`. -/
@[simp]
theorem counterEval_append_singleton (c : Option α → ℤ) (w : List α) (a : α) :
    counterEval c (w ++ [a]) = counterEval c w + c (some a) := by
  simp [counterEval]

/-- **Counter DFA language** `L(A_c) = L(A) ∪ {w ∈ α* | c̄(w) ≤ 0}` (Section 3.2). -/
def counterLanguage (A : DFA α Q) (c : Option α → ℤ) : Language α :=
  A.accepts ⊔ {w | counterEval c w ≤ 0}

/-- Membership characterization for `counterLanguage`. -/
theorem mem_counterLanguage {A : DFA α Q} {c : Option α → ℤ} {w : List α} :
    w ∈ counterLanguage A c ↔ w ∈ A.accepts ∨ counterEval c w ≤ 0 := by
  rfl

end NoiseModels

section DFAGraph

variable {α Q : Type*}

/-- Graph reachability in a DFA `A`: `q₁` reaches `q₂` iff there is a word `u` with
`A.evalFrom q₁ u = q₂`. -/
def DFAReaches (A : DFA α Q) (q₁ q₂ : Q) : Prop :=
  ∃ u : List α, A.evalFrom q₁ u = q₂

/-- Characterization of `DFAReaches`. -/
theorem dfaReaches_iff (A : DFA α Q) (q₁ q₂ : Q) :
    DFAReaches A q₁ q₂ ↔ ∃ u : List α, A.evalFrom q₁ u = q₂ := by
  rfl

/-- Reflexivity of DFA reachability. -/
theorem DFAReaches.refl (A : DFA α Q) (q : Q) : DFAReaches A q q :=
  ⟨[], rfl⟩

/-- Transitivity of DFA reachability. -/
theorem DFAReaches.trans {A : DFA α Q} {q₁ q₂ q₃ : Q}
    (h₁₂ : DFAReaches A q₁ q₂) (h₂₃ : DFAReaches A q₂ q₃) :
    DFAReaches A q₁ q₃ := by
  obtain ⟨u, rfl⟩ := h₁₂
  obtain ⟨v, rfl⟩ := h₂₃
  exact ⟨u ++ v, A.evalFrom_of_append q₁ u v⟩

/-- Single transition gives reachability. -/
theorem DFAReaches.step (A : DFA α Q) (q : Q) (a : α) :
    DFAReaches A q (A.step q a) :=
  ⟨[a], by simp⟩

/-- A **bottom strongly connected component (BSCC)** of a DFA `A` viewed as a directed graph
(Section 5): a nonempty set of states `C ⊆ Q` that is closed under all transitions and in which
every two states mutually reach each other. -/
def IsBSCC (A : DFA α Q) (C : Set Q) : Prop :=
  C.Nonempty ∧
  (∀ q ∈ C, ∀ a : α, A.step q a ∈ C) ∧
  (∀ q₁ ∈ C, ∀ q₂ ∈ C, DFAReaches A q₁ q₂)

/-- Characterization of `IsBSCC`. -/
theorem isBSCC_iff (A : DFA α Q) (C : Set Q) :
    IsBSCC A C ↔
      C.Nonempty ∧
      (∀ q ∈ C, ∀ a : α, A.step q a ∈ C) ∧
      (∀ q₁ ∈ C, ∀ q₂ ∈ C, DFAReaches A q₁ q₂) := by
  rfl

/-- A BSCC is nonempty. -/
theorem IsBSCC.nonempty {A : DFA α Q} {C : Set Q} (hC : IsBSCC A C) : C.Nonempty := by
  exact hC.1

/-- A BSCC is closed under single-letter transitions. -/
theorem IsBSCC.step_mem {A : DFA α Q} {C : Set Q} (hC : IsBSCC A C)
    {q : Q} (hq : q ∈ C) (a : α) : A.step q a ∈ C := by
  exact hC.2.1 q hq a

/-- Any two states in a BSCC reach each other. -/
theorem IsBSCC.reaches {A : DFA α Q} {C : Set Q} (hC : IsBSCC A C)
    {q₁ q₂ : Q} (hq₁ : q₁ ∈ C) (hq₂ : q₂ ∈ C) : DFAReaches A q₁ q₂ := by
  exact hC.2.2 q₁ hq₁ q₂ hq₂

/-- A BSCC is closed under multi-step evaluation on arbitrary words. -/
theorem IsBSCC.evalFrom_mem {A : DFA α Q} {C : Set Q} (hC : IsBSCC A C)
    {q : Q} (hq : q ∈ C) (u : List α) : A.evalFrom q u ∈ C := by
  induction u generalizing q with
  | nil => simpa using hq
  | cons a u ih =>
    rw [DFA.evalFrom_cons]
    exact ih (hC.2.1 q hq a)

/-- Any state reachable from a member of a BSCC lies in that BSCC. -/
theorem IsBSCC.mem_of_reaches {A : DFA α Q} {C : Set Q} (hC : IsBSCC A C)
    {q₁ q₂ : Q} (hq₁ : q₁ ∈ C) (h : DFAReaches A q₁ q₂) : q₂ ∈ C := by
  obtain ⟨u, rfl⟩ := h
  exact hC.evalFrom_mem hq₁ u

/-- A BSCC equals the set of states reachable from any of its elements. -/
theorem IsBSCC.eq_reachable_set {A : DFA α Q} {C : Set Q} (hC : IsBSCC A C)
    {q : Q} (hq : q ∈ C) : C = {q' | DFAReaches A q q'} := by
  ext q'
  exact ⟨fun hq' ↦ hC.2.2 q hq q' hq', fun h ↦ hC.mem_of_reaches hq h⟩

/-- Two BSCCs sharing a state must be identical. -/
theorem IsBSCC.eq_of_mem_inter {A : DFA α Q} {C₁ C₂ : Set Q}
    (hC₁ : IsBSCC A C₁) (hC₂ : IsBSCC A C₂) {q : Q} (hq₁ : q ∈ C₁) (hq₂ : q ∈ C₂) :
    C₁ = C₂ := by
  rw [hC₁.eq_reachable_set hq₁, hC₂.eq_reachable_set hq₂]

/-- A state `q` belongs to some BSCC iff every state reachable from `q` can reach `q` back. -/
theorem exists_isBSCC_mem_iff (A : DFA α Q) (q : Q) :
    (∃ C : Set Q, IsBSCC A C ∧ q ∈ C) ↔
      ∀ q' : Q, DFAReaches A q q' → DFAReaches A q' q := by
  constructor
  · rintro ⟨C, hC, hq⟩ q' hqq'
    exact hC.2.2 q' (hC.mem_of_reaches hq hqq') q hq
  · intro h
    refine ⟨{q' | DFAReaches A q q'}, ⟨⟨q, DFAReaches.refl A q⟩, ?_, ?_⟩, DFAReaches.refl A q⟩
    · intro q₁ hq₁ a
      exact hq₁.trans (DFAReaches.step A q₁ a)
    · intro q₁ hq₁ q₂ hq₂
      exact (h q₁ hq₁).trans hq₂

/-- A DFA `A` is **equal-length-distinguishing** (Section 5, Definition 1) if there exist
(possibly identical) BSCCs `C, C'` of `A`, states `q₁ ∈ C ∩ F` and `q₁' ∈ C' \ F`, and words
`w, w' ∈ α*` of equal length such that `A.eval w = q₁` and `A.eval w' = q₁'`. -/
def EqualLengthDistinguishing (A : DFA α Q) : Prop :=
  ∃ (C C' : Set Q) (q₁ q₁' : Q) (w w' : List α),
    IsBSCC A C ∧ IsBSCC A C' ∧
    q₁ ∈ C ∩ A.accept ∧ q₁' ∈ C' \ A.accept ∧
    A.eval w = q₁ ∧ A.eval w' = q₁' ∧ w.length = w'.length

/-- Characterization of `EqualLengthDistinguishing`. -/
theorem equalLengthDistinguishing_iff (A : DFA α Q) :
    EqualLengthDistinguishing A ↔
      ∃ (C C' : Set Q) (q₁ q₁' : Q) (w w' : List α),
        IsBSCC A C ∧ IsBSCC A C' ∧
        q₁ ∈ C ∩ A.accept ∧ q₁' ∈ C' \ A.accept ∧
        A.eval w = q₁ ∧ A.eval w' = q₁' ∧ w.length = w'.length := by
  rfl

/-- Every directed circuit (nonempty closed walk) of a DFA `A` belongs to some BSCC
(Section 5, hypothesis of Proposition 1). -/
def EveryCircuitInBSCC (A : DFA α Q) : Prop :=
  ∀ q : Q, (∃ u : List α, u ≠ [] ∧ A.evalFrom q u = q) → ∃ C : Set Q, IsBSCC A C ∧ q ∈ C

/-- Characterization of `EveryCircuitInBSCC`. -/
theorem everyCircuitInBSCC_iff (A : DFA α Q) :
    EveryCircuitInBSCC A ↔
      ∀ q : Q, (∃ u : List α, u ≠ [] ∧ A.evalFrom q u = q) → ∃ C : Set Q, IsBSCC A C ∧ q ∈ C := by
  rfl

end DFAGraph

end Papers.arxiv_2209_10315
