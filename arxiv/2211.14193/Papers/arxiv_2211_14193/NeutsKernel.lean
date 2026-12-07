module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Null recurrence and transience for a binomial catastrophe model in
   random environment", arXiv:2211.14193v2, https://arxiv.org/abs/2211.14193. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14193.NeutsModel
public import Papers.arxiv_2211_14193.Representation
public import TauCeti.Probability.Process.MarkovChain
public import PaperLib.Probability.BranchingProcess.Semigroup
public import Mathlib.Probability.Distributions.Geometric
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Section 3 & Section 5: Neuts' Markov Kernel, Compound Geometric Measure, and Invariance

This module characterizes the compound geometric influx law
`ProbabilityTheory.compoundRandomSumMeasure (ProbabilityTheory.geometricMeasure q) μZ` and
defines the homogeneous Markov transition kernel `neutsKernel` of Neuts' catastrophe chain `(Y_n)`
(Section 3, `main.tex:144-150`, and Section 5, `main.tex:584-615`) of Fontes, Machado, and Schinazi
(`arXiv:2211.14193v2`), proves mutual communication on `ℕ`, and establishes the exact PGF and
invariant-measure equivalences `invariant_neutsKernel_pCat_iff_catastropheKernel` and
`invariant_neutsKernel_iff_catastropheKernel` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2211_14193

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped ENNReal NNReal Topology unitInterval MeasureTheory

/-! ### Part 1: Compound geometric measure and PGF (`main.tex:612-615`) -/

private lemma isProb_bind {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {K : α → Measure ℕ} (hK : AEMeasurable K μ)
    [∀ a, IsProbabilityMeasure (K a)] : IsProbabilityMeasure (μ.bind K) :=
  ⟨by rw [Measure.bind_apply MeasurableSet.univ hK]; simp⟩

private lemma integrable_of_abs_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (hb : ∀ a, |f a| ≤ 1) :
    Integrable f μ :=
  Integrable.of_bound hf 1 (Eventually.of_forall fun a ↦ by simpa [Real.norm_eq_abs] using hb a)

private lemma abs_integral_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (hb : ∀ a, |f a| ≤ 1) :
    |∫ a, f a ∂μ| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono (integrable_of_abs_le_one hf
    hb).norm (integrable_const 1) fun a ↦ by rw [Real.norm_eq_abs]; exact hb a).trans_eq
    (by simp))

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℕ) :
    ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, f i = ∑ i ∈ Finset.range n, f (i + 1)
  | 0 => by simp
  | n + 1 => by
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm, Finset.sum_range_succ,
      sum_Icc_one_eq_sum_range f n]

/-- At `0`, `(compoundRandomSumMeasure (geometricMeasure q) μZ) {0} ≥ ENNReal.ofReal (q : ℝ)` for
`q ≠ 0`. -/
theorem compoundRandomSum_geometricMeasure_singleton_zero {q : unitInterval} (hq : q ≠ 0)
    (μZ : Measure ℕ) :
    ENNReal.ofReal (q : ℝ) ≤ compoundRandomSumMeasure (geometricMeasure q) μZ {0} := by
  rw [compoundRandomSumMeasure_apply]
  have hle := le_tsum (fun m : ℕ ↦ geometricMeasure q {m} * μZ.convolutionPower m {0}) 0
  simpa [geometricMeasure_singleton hq 0] using hle

/-- For any `k : ℕ` and `q ≠ 0`, `(compoundRandomSumMeasure (geometricMeasure q) μZ) {k} ≥
ENNReal.ofReal ((1 - (q : ℝ)) * (q : ℝ)) * μZ {k}`. -/
theorem compoundRandomSum_geometricMeasure_singleton_ge_succ {q : unitInterval} (hq : q ≠ 0)
    (μZ : Measure ℕ) [SFinite μZ] (k : ℕ) :
    ENNReal.ofReal ((1 - (q : ℝ)) * (q : ℝ)) * μZ {k} ≤
      compoundRandomSumMeasure (geometricMeasure q) μZ {k} := by
  rw [compoundRandomSumMeasure_apply]
  have hle := le_tsum (fun m : ℕ ↦ geometricMeasure q {m} * μZ.convolutionPower m {k}) 1
  simpa [geometricMeasure_singleton hq 1, Measure.convolutionPower_one] using hle

/-- Probability generating function of `compoundRandomSumMeasure (geometricMeasure q) μZ`
(`main.tex:612-615`): for `q ≠ 0` and `|s| ≤ 1`,
`G_{Z'}(s) = q / (1 - (1 - q) * G_Z(s))`. -/
theorem pgf_compoundRandomSum_geometricMeasure {q : unitInterval} (hq : q ≠ 0) (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (compoundRandomSumMeasure (geometricMeasure q) μZ) s =
      (q : ℝ) / (1 - (1 - (q : ℝ)) * pgf id μZ s) := by
  have hq0 : 0 < (q : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hq)
  have hmem : |(1 - (q : ℝ)) * pgf id μZ s| < 1 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr q.2.2)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr q.2.2) (abs_pgf_le_one μZ hs)).trans_lt
      (sub_lt_self 1 hq0)
  rw [pgf_compoundRandomSumMeasure _ _ (abs_le.mp hs), pgf_geometricMeasure hq hmem]

/-- Sample-path compound sum `∑_{i=1}^{G'} Z_i` has law `compoundRandomSumMeasure ν μZ`
(`main.tex:612-614`). -/
theorem hasLaw_compoundSum_eq_compoundRandomSumMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G' : Ω → ℕ} {Z : ℕ → Ω → ℕ} {ν μZ : Measure ℕ}
    (hG' : HasLaw G' ν P) (hZ_indep : iIndepFun (fun i ω ↦ Z (i + 1) ω) P)
    (hZ_law : ∀ i ≥ 1, HasLaw (Z i) μZ P) (hindep : IndepFun G' (fun ω i ↦ Z (i + 1) ω) P) :
    HasLaw (fun ω ↦ ∑ i ∈ Finset.Icc 1 (G' ω), Z i ω) (compoundRandomSumMeasure ν μZ) P := by
  have hraw := hZ_indep.hasLaw_sum_range_bind (fun i ↦ hZ_law (i + 1) (Nat.succ_pos i)) hG' hindep
  rwa [show (fun ω ↦ ∑ i ∈ Finset.Icc 1 (G' ω), Z i ω) = fun ω ↦ ∑ i ∈ Finset.range (G' ω),
    Z (i + 1) ω from funext fun ω ↦ sum_Icc_one_eq_sum_range (fun i ↦ Z i ω) (G' ω),
    compoundRandomSumMeasure_def]

/-! ### Part 2: Neuts' Markov kernel, positivity, communication, and PGF invariance
(`main.tex:144-150`, `594-600`) -/

/-- One-step conditional transition distribution of Neuts' chain `(Y_n)` from state `y : ℕ`
given catastrophe probability `pCat`, environment `q.1`, and influx `q.2` (`main.tex:146-149`). -/
noncomputable def neutsStepMeasure (pCat : unitInterval) (y : ℕ) (q : unitInterval × ℕ) :
    Measure ℕ :=
  ENNReal.ofReal (pCat : ℝ) • binomial y q.1 +
    ENNReal.ofReal (1 - (pCat : ℝ)) • Measure.dirac (y + q.2)

/-- Definitional unfolding of `neutsStepMeasure`. -/
theorem neutsStepMeasure_def (pCat : unitInterval) (y : ℕ) (q : unitInterval × ℕ) :
    neutsStepMeasure pCat y q = ENNReal.ofReal (pCat : ℝ) • binomial y q.1 +
      ENNReal.ofReal (1 - (pCat : ℝ)) • Measure.dirac (y + q.2) := by rfl

/-- Every conditional step distribution `neutsStepMeasure pCat y q` is a probability measure. -/
instance instIsProbabilityMeasureNeutsStepMeasure (pCat : unitInterval) (y : ℕ)
    (q : unitInterval × ℕ) : IsProbabilityMeasure (neutsStepMeasure pCat y q) :=
  ⟨by rw [neutsStepMeasure_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (unitInterval.nonneg pCat) (sub_nonneg.mpr (unitInterval.le_one pCat)),
    add_sub_cancel, ENNReal.ofReal_one]⟩

/-- Evaluation of `neutsStepMeasure pCat y q` on a singleton `{z}`. -/
theorem neutsStepMeasure_singleton (pCat : unitInterval) (y : ℕ) (q : unitInterval × ℕ) (z : ℕ) :
    neutsStepMeasure pCat y q {z} = ENNReal.ofReal (pCat : ℝ) * binomial y q.1 {z} +
      if y + q.2 = z then ENNReal.ofReal (1 - (pCat : ℝ)) else 0 := by
  rw [neutsStepMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton z)]
  congr 1; by_cases h : y + q.2 = z <;> simp [h]

/-- Measurability of `q ↦ neutsStepMeasure pCat y q`. -/
theorem measurable_neutsStepMeasure (pCat : unitInterval) (y : ℕ) :
    Measurable (neutsStepMeasure pCat y) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hsum : (fun q : unitInterval × ℕ ↦ neutsStepMeasure pCat y q s) =
      fun q ↦ ENNReal.ofReal (pCat : ℝ) * (∑ k ∈ Finset.Iic y,
          ENNReal.ofReal ((y.choose k : ℝ) * (q.1 : ℝ) ^ k * (1 - (q.1 : ℝ)) ^ (y - k)) *
            s.indicator 1 k) + ENNReal.ofReal (1 - (pCat : ℝ)) * s.indicator 1 (y + q.2) := by
    ext q
    simp only [neutsStepMeasure_def, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs, binomial_eq_sum_dirac, _root_.sum_apply]
  rw [hsum]
  exact (Measurable.const_mul (Finset.measurable_sum _ fun k _ ↦
    Measurable.mul_const (by fun_prop) _) _).add (Measurable.const_mul
    ((measurable_const.indicator hs).comp (measurable_const.add measurable_snd)) _)

/-- Homogeneous Markov transition kernel of Neuts' catastrophe chain `(Y_n)` with catastrophe
probability `pCat` and joint environment-influx law `ν` (`main.tex:146-149`, `594-600`). -/
noncomputable def neutsKernel (pCat : unitInterval) (ν : Measure (unitInterval × ℕ)) :
    Kernel ℕ ℕ where
  toFun y := ν.bind (neutsStepMeasure pCat y)
  measurable' := measurable_from_top

/-- Definitional unfolding of `neutsKernel`. -/
theorem neutsKernel_def (pCat : unitInterval) (ν : Measure (unitInterval × ℕ)) (y : ℕ) :
    neutsKernel pCat ν y = ν.bind (neutsStepMeasure pCat y) := by rfl

/-- Evaluation of `neutsKernel pCat ν y` on a set `s : Set ℕ`. -/
@[simp]
theorem neutsKernel_apply (pCat : unitInterval) (ν : Measure (unitInterval × ℕ)) (y : ℕ)
    (s : Set ℕ) : neutsKernel pCat ν y s = ∫⁻ q, neutsStepMeasure pCat y q s ∂ν := by
  rw [neutsKernel_def, Measure.bind_apply MeasurableSet.of_discrete
    (measurable_neutsStepMeasure pCat y).aemeasurable]

/-- When `ν` is a probability measure on `unitInterval × ℕ`, `neutsKernel pCat ν` is a Markov
kernel on `ℕ`. -/
instance instIsMarkovKernelNeutsKernel (pCat : unitInterval) (ν : Measure (unitInterval × ℕ))
    [IsProbabilityMeasure ν] : IsMarkovKernel (neutsKernel pCat ν) :=
  ⟨fun y ↦ ⟨by rw [neutsKernel_apply]; simp⟩⟩

/-- Singleton transition probability of `neutsKernel pCat ν`. -/
theorem neutsKernel_singleton (pCat : unitInterval) (ν : Measure (unitInterval × ℕ)) (y z : ℕ) :
    neutsKernel pCat ν y {z} = ∫⁻ q, (ENNReal.ofReal (pCat : ℝ) * binomial y q.1 {z} +
      if y + q.2 = z then ENNReal.ofReal (1 - (pCat : ℝ)) else 0) ∂ν := by
  rw [neutsKernel_apply]; exact lintegral_congr fun q ↦ neutsStepMeasure_singleton pCat y q z

private lemma neutsKernel_pos_of_set {pCat : unitInterval} {ν : Measure (unitInterval × ℕ)}
    {A : Set (unitInterval × ℕ)} (hν : 0 < ν A) (y z : ℕ)
    (hA : ∀ q ∈ A, neutsStepMeasure pCat y q {z} ≠ 0) : 0 < neutsKernel pCat ν y {z} := by
  have hmeas : Measurable (fun q : unitInterval × ℕ ↦ neutsStepMeasure pCat y q {z}) :=
    (Measure.measurable_coe (measurableSet_singleton z)).comp (measurable_neutsStepMeasure pCat y)
  rw [neutsKernel_apply, lintegral_pos_iff_support hmeas]
  exact lt_of_lt_of_le hν (measure_mono fun q hq ↦ hA q hq)

private lemma neutsStepMeasure_pos_of_binom {pCat : unitInterval} (hpCat : 0 < (pCat : ℝ))
    {y b : ℕ} {q : unitInterval × ℕ} (hb : 0 < binomial y q.1 {b}) :
    neutsStepMeasure pCat y q {b} ≠ 0 := by
  rw [neutsStepMeasure_singleton]
  exact (lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hpCat).ne' hb.ne')
    le_self_add).ne'

/-- One-step catastrophe jump to `0` has positive probability from `y` when `pCat > 0` and
`ν {q | q.1 < 1} > 0`. -/
theorem neutsKernel_singleton_zero_pos {pCat : unitInterval} (hpCat : 0 < (pCat : ℝ))
    {ν : Measure (unitInterval × ℕ)} (hν : 0 < ν {q : unitInterval × ℕ | (q.1 : ℝ) < 1})
    (y : ℕ) : 0 < neutsKernel pCat ν y {0} :=
  neutsKernel_pos_of_set hν y 0 fun q hq ↦ neutsStepMeasure_pos_of_binom hpCat
    ((binomial_singleton_pos_iff y 0 q.1).mpr ⟨Nat.zero_le y, Or.inr rfl,
      Or.inl fun h ↦ by
        simp only [Set.mem_ofPred_eq] at hq
        rw [h] at hq
        exact lt_irrefl (1 : ℝ) hq⟩)

/-- One-step catastrophe reduction `y → b` (`b ≤ y`) has positive probability when `pCat > 0` and
`ν {q | q.1 ∈ (0, 1)} > 0`. -/
theorem neutsKernel_singleton_of_le_pos {pCat : unitInterval} (hpCat : 0 < (pCat : ℝ))
    {ν : Measure (unitInterval × ℕ)}
    (hν : 0 < ν {q : unitInterval × ℕ | (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1})
    {b y : ℕ} (hby : b ≤ y) : 0 < neutsKernel pCat ν y {b} :=
  neutsKernel_pos_of_set hν y b fun q hq ↦ neutsStepMeasure_pos_of_binom hpCat
    ((binomial_singleton_pos_iff y b q.1).mpr ⟨hby,
      Or.inl fun h ↦ by
        simp only [Set.mem_ofPred_eq] at hq
        rw [h] at hq
        exact lt_irrefl (0 : ℝ) hq.1,
      Or.inl fun h ↦ by
        simp only [Set.mem_ofPred_eq] at hq
        rw [h] at hq
        exact lt_irrefl (1 : ℝ) hq.2⟩)

/-- One-step growth jump `y → y + k₀` has positive probability when `pCat < 1` and
`ν {q | q.2 = k₀} > 0`. -/
theorem neutsKernel_singleton_add_pos {pCat : unitInterval} (hpCat : (pCat : ℝ) < 1)
    {ν : Measure (unitInterval × ℕ)} {k₀ : ℕ} (hν : 0 < ν {q : unitInterval × ℕ | q.2 = k₀})
    (y : ℕ) : 0 < neutsKernel pCat ν y {y + k₀} := by
  refine neutsKernel_pos_of_set hν y (y + k₀) fun q (hq : q.2 = k₀) ↦ ?_
  simp only [neutsStepMeasure_singleton, hq, ↓reduceIte]
  exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (sub_pos.mpr hpCat)) le_add_self).ne'

/-- Under `pCat ∈ (0, 1)`, `ν {q | q.1 ∈ (0, 1)} > 0`, and `ν {q | q.2 = k₀} > 0` (`k₀ ≥ 1`),
every pair of states `x, y : ℕ` mutually communicates under `neutsKernel pCat ν`. -/
theorem communicates_neutsKernel {pCat : unitInterval} (hpCat : (pCat : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {ν : Measure (unitInterval × ℕ)} {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hν1 : 0 < ν {q : unitInterval × ℕ | (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1})
    (hν2 : 0 < ν {q : unitInterval × ℕ | q.2 = k₀}) (x y : ℕ) :
    (neutsKernel pCat ν).Communicates x y := by
  have hto0 (a : ℕ) : (neutsKernel pCat ν).Reaches a 0 := Kernel.reaches_of_pos
    (neutsKernel_singleton_zero_pos hpCat.1 (lt_of_lt_of_le hν1 (measure_mono fun _ hq ↦ hq.2)) a)
  have hmul_k0 (m : ℕ) : (neutsKernel pCat ν).Reaches 0 (m * k₀) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul]
      exact ih.trans (Kernel.reaches_of_pos (neutsKernel_singleton_add_pos hpCat.2 hν2 _))
  have hfrom0 (b : ℕ) : (neutsKernel pCat ν).Reaches 0 b := (hmul_k0 b).trans (Kernel.reaches_of_pos
    (neutsKernel_singleton_of_le_pos hpCat.1 hν1 (Nat.le_mul_of_pos_right b hk₀)))
  rw [Kernel.communicates_def]; exact ⟨(hto0 x).trans (hfrom0 y), (hto0 y).trans (hfrom0 x)⟩

/-- Any measure on `ℕ` assigning positive mass to `{k | 1 ≤ k}` charges some singleton `{k₀}`
with `k₀ ≥ 1`. -/
theorem exists_pos_singleton_of_pos_Ici {μZ : Measure ℕ} (hμ : 0 < μZ {k : ℕ | 1 ≤ k}) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ 0 < μZ {k₀} := by
  by_contra hnone
  push Not at hnone
  have hsub : {k : ℕ | 1 ≤ k} = ⋃ k₀ ∈ {k : ℕ | 1 ≤ k}, ({k₀} : Set ℕ) := by
    ext k; simp
  have hzero : μZ {k : ℕ | 1 ≤ k} = 0 := by
    rw [hsub, measure_biUnion_null_iff (Set.to_countable _)]
    intro k₀ hk₀
    exact le_antisymm (hnone k₀ hk₀) bot_le
  exact hμ.ne' hzero

/-- Every pair of states `x, y : ℕ` mutually communicates under the embedded catastrophe kernel
`catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure q) μZ))` whenever
`q ≠ 0`, `q ≠ 1`, `νβ {b | b ∈ (0, 1)} > 0`, and `μZ {k₀} > 0` for some `k₀ ≥ 1`. -/
theorem communicates_catastropheKernel_compoundRandomSum_geometricMeasure {q : unitInterval}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) {νβ : Measure unitInterval} {μZ : Measure ℕ}
    (hνβ : 0 < νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1})
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hμZ : 0 < μZ {k₀}) (x y : ℕ) :
    (catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure q) μZ))).Communicates
      x y := by
  let ν' := νβ.prod (compoundRandomSumMeasure (geometricMeasure q) μZ)
  have hq_pos : 0 < (q : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hq0)
  have hq_lt : (q : ℝ) < 1 := lt_of_le_of_ne q.2.2 (Subtype.coe_ne_coe.mpr hq1)
  have hν'_0 : 0 < ν' {p : unitInterval × ℕ | (p.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 = 0} := by
    have hsub : {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} ×ˢ ({0} : Set ℕ) ⊆
        {p : unitInterval × ℕ | (p.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 = 0} :=
      fun _ h ↦ ⟨h.1, h.2⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hνβ.ne' (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hq_pos)
      (compoundRandomSum_geometricMeasure_singleton_zero hq0 μZ)).ne'
  have hν'_k₀ : 0 < ν' {p : unitInterval × ℕ | (p.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 = k₀} := by
    have hsub : {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} ×ˢ ({k₀} : Set ℕ) ⊆
        {p : unitInterval × ℕ | (p.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 = k₀} :=
      fun _ h ↦ ⟨h.1, h.2⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hνβ.ne' (lt_of_lt_of_le
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (mul_pos (sub_pos.mpr hq_lt) hq_pos)).ne'
        hμZ.ne')
      (compoundRandomSum_geometricMeasure_singleton_ge_succ hq0 μZ k₀)).ne'
  have hto0 (a : ℕ) : (catastropheKernel ν').Reaches a 0 :=
    reaches_base_catastropheKernel hν'_0 a
  have hfrom0 (b : ℕ) : (catastropheKernel ν').Reaches 0 b := by
    by_cases hb : k₀ ≤ b
    · exact (reaches_base_catastropheKernel hν'_k₀ 0).trans
        (reaches_of_ge_catastropheKernel hk₀ hν'_k₀ hb)
    · have hb_le : b ≤ k₀ := le_of_not_ge hb
      refine (reaches_base_catastropheKernel hν'_k₀ 0).trans (Kernel.reaches_of_pos ?_)
      simpa using catastropheKernel_singleton_add_pos hν'_0 k₀ hb_le
  rw [Kernel.communicates_def]
  exact ⟨(hto0 x).trans (hfrom0 y), (hto0 y).trans (hfrom0 x)⟩

private lemma abs_one_sub_add_mul_le (b : unitInterval) {s : ℝ} (hs : |s| ≤ 1) :
    |1 - (b : ℝ) + (b : ℝ) * s| ≤ 1 := by
  rcases abs_le.mp hs with ⟨hs1, hs2⟩
  have hb0 := unitInterval.nonneg b; have hb1 := unitInterval.le_one b
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma abs_pow_surv_le_one (b : unitInterval) {s : ℝ} (hs : |s| ≤ 1) (x : ℕ) :
    |(1 - (b : ℝ) + (b : ℝ) * s) ^ x| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_one_sub_add_mul_le b hs)

private lemma integrable_pow_surv_prod (π : Measure ℕ) [IsFiniteMeasure π]
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] {s : ℝ} (hs : |s| ≤ 1) :
    Integrable (Function.uncurry fun (x : ℕ) (b : unitInterval) ↦
      (1 - (b : ℝ) + (b : ℝ) * s) ^ x) (π.prod νβ) :=
  integrable_of_abs_le_one (measurable_from_prod_countable_right fun x ↦ ((measurable_const.sub
    measurable_subtype_coe).add (measurable_subtype_coe.mul_const s)).pow_const
    x).aestronglyMeasurable fun p ↦ abs_pow_surv_le_one p.2 hs p.1

/-- One-step PGF identity for `neutsKernel pCat (νβ.prod μZ) ∘ₘ π` on `|s| ≤ 1`. -/
theorem pgf_neutsKernel_comp (pCat : unitInterval) (νβ : Measure unitInterval)
    [IsProbabilityMeasure νβ] (μZ : Measure ℕ) [IsProbabilityMeasure μZ]
    (π : Measure ℕ) [IsFiniteMeasure π] {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (neutsKernel pCat (νβ.prod μZ) ∘ₘ π) s =
      (pCat : ℝ) * (∫ b : unitInterval, ∫ x : ℕ, (1 - (b : ℝ) + (b : ℝ) * s) ^ x ∂π ∂νβ) +
        (1 - (pCat : ℝ)) * pgf id π s * pgf id μZ s := by
  have : IsFiniteMeasure (neutsKernel pCat (νβ.prod μZ) ∘ₘ π) := inferInstance
  rw [pgf_def]
  rw [Measure.integral_bind (neutsKernel pCat (νβ.prod μZ)).aemeasurable
    (integrable_pow_of_abs_le_one aemeasurable_id hs)]
  simp only [id_eq]
  have hp0 := unitInterval.nonneg pCat; have hp1 := unitInterval.le_one pCat
  have hstep (x : ℕ) : ∫ z : ℕ, s ^ z ∂(neutsKernel pCat (νβ.prod μZ) x) =
      (pCat : ℝ) * (∫ b : unitInterval, (1 - (b : ℝ) + (b : ℝ) * s) ^ x ∂νβ) +
        (1 - (pCat : ℝ)) * s ^ x * pgf id μZ s := by
    have := isProb_bind (νβ.prod μZ) (measurable_neutsStepMeasure pCat x).aemeasurable
    rw [neutsKernel_def, Measure.integral_bind (measurable_neutsStepMeasure pCat x).aemeasurable
      (integrable_pow_of_abs_le_one (X := fun z : ℕ ↦ z) aemeasurable_id hs)]
    have hq (q : unitInterval × ℕ) :
        ∫ z : ℕ, s ^ z ∂(neutsStepMeasure pCat x q) =
          (pCat : ℝ) * (1 - (q.1 : ℝ) + (q.1 : ℝ) * s) ^ x +
            (1 - (pCat : ℝ)) * s ^ x * s ^ q.2 := by
      have : IsFiniteMeasure (ENNReal.ofReal (pCat : ℝ) • binomial x q.1) :=
        (binomial x q.1).smul_finite ENNReal.ofReal_ne_top
      have : IsFiniteMeasure (ENNReal.ofReal (1 - (pCat : ℝ)) • Measure.dirac (x + q.2)) :=
        (Measure.dirac (x + q.2)).smul_finite ENNReal.ofReal_ne_top
      rw [neutsStepMeasure_def, integral_add_measure
        (integrable_pow_of_abs_le_one (X := fun z : ℕ ↦ z) aemeasurable_id hs)
        (integrable_pow_of_abs_le_one (X := fun z : ℕ ↦ z) aemeasurable_id hs),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), integral_dirac,
        pow_add, show ∫ z : ℕ, s ^ z ∂binomial x q.1 = (1 - (q.1 : ℝ) + (q.1 : ℝ) * s) ^ x by
          simpa [pgf_def] using pgf_binomial x q.1 s]; ring
    have hf1 : Integrable (fun q : unitInterval × ℕ ↦
        (pCat : ℝ) * (1 - (q.1 : ℝ) + (q.1 : ℝ) * s) ^ x) (νβ.prod μZ) :=
      integrable_of_abs_le_one (by fun_prop : Measurable _).aestronglyMeasurable fun q ↦ by
        rw [abs_mul, abs_of_nonneg hp0]
        have hq1 := abs_pow_surv_le_one q.1 hs x
        nlinarith [abs_nonneg ((1 - (q.1 : ℝ) + (q.1 : ℝ) * s) ^ x)]
    have hf2 : Integrable (fun q : unitInterval × ℕ ↦
        (1 - (pCat : ℝ)) * s ^ x * s ^ q.2) (νβ.prod μZ) :=
      integrable_of_abs_le_one
        (measurable_const.mul (Measurable.of_discrete.comp measurable_snd)).aestronglyMeasurable
        fun q ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp1), abs_pow, abs_pow]
          have h1 : |s| ^ x ≤ 1 := pow_le_one₀ (abs_nonneg _) hs
          have h2 : |s| ^ q.2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hs
          have h3 : (1 - (pCat : ℝ)) * |s| ^ x ≤ 1 := by nlinarith [pow_nonneg (abs_nonneg s) x]
          nlinarith [pow_nonneg (abs_nonneg s) q.2]
    simp_rw [hq]; rw [integral_add hf1 hf2]; congr 1
    · rw [integral_const_mul]
      have hpm := integral_prod_mul (μ := νβ) (ν := μZ)
        (fun b : unitInterval ↦ (1 - (b : ℝ) + (b : ℝ) * s) ^ x) (fun _ : ℕ ↦ (1 : ℝ))
      simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at hpm; rw [hpm]
    · simp_rw [mul_assoc, integral_const_mul]
      have hpm := integral_prod_mul (μ := νβ) (ν := μZ) (fun _ : unitInterval ↦ (1 : ℝ)) (s ^ ·)
      simp only [one_mul, mul_one, integral_const, probReal_univ, smul_eq_mul] at hpm
      rw [hpm, pgf_def]
      simp only [id_eq]
  have hg1 : Integrable (fun x : ℕ ↦
      (pCat : ℝ) * ∫ b : unitInterval, (1 - (b : ℝ) + (b : ℝ) * s) ^ x ∂νβ) π :=
    integrable_of_abs_le_one Measurable.of_discrete.aestronglyMeasurable fun x ↦ by
      rw [abs_mul, abs_of_nonneg hp0]
      have hint := abs_integral_le_one νβ (by fun_prop) (abs_pow_surv_le_one · hs x)
      nlinarith [abs_nonneg (∫ b : unitInterval, (1 - (b : ℝ) + (b : ℝ) * s) ^ x ∂νβ)]
  have hg2 : Integrable (fun x : ℕ ↦ (1 - (pCat : ℝ)) * s ^ x * pgf id μZ s) π :=
    integrable_of_abs_le_one Measurable.of_discrete.aestronglyMeasurable fun x ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp1), abs_pow]
      have h1 : |s| ^ x ≤ 1 := pow_le_one₀ (abs_nonneg _) hs
      have h2 := abs_pgf_le_one μZ hs
      have h3 : (1 - (pCat : ℝ)) * |s| ^ x ≤ 1 := by nlinarith [pow_nonneg (abs_nonneg s) x]
      nlinarith [abs_nonneg (pgf id μZ s)]
  simp_rw [hstep]; rw [integral_add hg1 hg2, integral_const_mul,
    integral_integral_swap (integrable_pow_surv_prod π νβ hs)]
  congr 1; simp only [integral_mul_const, integral_const_mul, pgf_def, id_eq]

/-- One-step PGF identity for `catastropheKernel (νβ.prod μZ') ∘ₘ π` on `|s| ≤ 1`. -/
theorem pgf_catastropheKernel_comp_prod (νβ : Measure unitInterval) [IsProbabilityMeasure νβ]
    (μZ' : Measure ℕ) [IsProbabilityMeasure μZ'] (π : Measure ℕ) [IsFiniteMeasure π]
    {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (catastropheKernel (νβ.prod μZ') ∘ₘ π) s =
      (∫ b : unitInterval, ∫ x : ℕ, (1 - (b : ℝ) + (b : ℝ) * s) ^ x ∂π ∂νβ) * pgf id μZ' s := by
  have : IsFiniteMeasure (catastropheKernel (νβ.prod μZ') ∘ₘ π) := inferInstance
  rw [pgf_def]
  rw [Measure.integral_bind (catastropheKernel (νβ.prod μZ')).aemeasurable
    (integrable_pow_of_abs_le_one aemeasurable_id hs)]
  simp only [id_eq]
  have hstep (x : ℕ) : ∫ z : ℕ, s ^ z ∂(catastropheKernel (νβ.prod μZ') x) =
      (∫ b : unitInterval, (1 - (b : ℝ) + (b : ℝ) * s) ^ x ∂νβ) * pgf id μZ' s := by
    have := isProb_bind (νβ.prod μZ') (measurable_catastropheStepMeasure x).aemeasurable
    rw [catastropheKernel_def, Measure.integral_bind (measurable_catastropheStepMeasure
      x).aemeasurable (integrable_pow_of_abs_le_one (X := fun z : ℕ ↦ z) aemeasurable_id hs)]
    simp_rw [show ∀ q : unitInterval × ℕ, ∫ z : ℕ, s ^ z ∂(catastropheStepMeasure x q) =
      (1 - (q.1 : ℝ) + (q.1 : ℝ) * s) ^ x * s ^ q.2 from fun q ↦ by
      simpa [pgf_def, mul_comm] using pgf_catastropheStepMeasure x q s]
    rw [pgf_def]; simp only [id_eq]
    exact integral_prod_mul (fun b : unitInterval ↦ (1 - (b : ℝ) + (b : ℝ) * s) ^ x)
      (fun z : ℕ ↦ s ^ z)
  simp_rw [hstep]; rw [integral_mul_const,
    integral_integral_swap (integrable_pow_surv_prod π νβ hs)]

/-- Exact invariance equivalence in `pCat : unitInterval` form (`main.tex:144-150`, `594-615`):
for `(pCat : ℝ) ∈ (0, 1)`, a finite measure `π` on `ℕ` is stationary for
`catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure pCat) μZ))` iff it is
stationary for `neutsKernel pCat (νβ.prod μZ)`. -/
theorem invariant_neutsKernel_pCat_iff_catastropheKernel {pCat : unitInterval}
    (hpCat : (pCat : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (νβ : Measure unitInterval) [IsProbabilityMeasure νβ]
    (μZ : Measure ℕ) [IsProbabilityMeasure μZ] (π : Measure ℕ) [IsFiniteMeasure π] :
    (catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure pCat) μZ))).Invariant
        π ↔
      (neutsKernel pCat (νβ.prod μZ)).Invariant π := by
  have hpCat0 : pCat ≠ 0 := fun h ↦ by
    have : (pCat : ℝ) = 0 := congrArg Subtype.val h
    linarith [hpCat.1]
  have h_iff (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] :
      κ.Invariant π ↔ Set.EqOn (pgf id (κ ∘ₘ π)) (pgf id π) (Set.Ioo (-1 : ℝ) 1) :=
    ⟨fun h _ _ ↦ by rw [Kernel.Invariant.def h], fun h ↦ measure_eq_of_pgf_eqOn h⟩
  rw [h_iff _, h_iff _]; refine forall₂_congr fun s hs ↦ ?_
  have hsabs : |s| ≤ 1 := abs_le.mpr ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  rw [pgf_catastropheKernel_comp_prod νβ (compoundRandomSumMeasure (geometricMeasure pCat) μZ)
    π hsabs, pgf_compoundRandomSum_geometricMeasure hpCat0 μZ hsabs,
    pgf_neutsKernel_comp pCat νβ μZ π hsabs]
  have hden : 1 - (1 - (pCat : ℝ)) * pgf id μZ s ≠ 0 := by
    have := (abs_le.mp (abs_pgf_le_one μZ hsabs)).2
    nlinarith [hpCat.1, hpCat.2]
  set J := ∫ b : unitInterval, ∫ x : ℕ, (1 - (b : ℝ) + (b : ℝ) * s) ^ x ∂π ∂νβ
  set h := pgf id μZ s; set g := pgf id π s
  constructor
  · intro heq
    have : J * (pCat : ℝ) = g * (1 - (1 - (pCat : ℝ)) * h) := by rw [← heq]; field_simp
    linarith
  · intro heq; have hmul : J * (pCat : ℝ) = g * (1 - (1 - (pCat : ℝ)) * h) := by linarith
    calc J * ((pCat : ℝ) / (1 - (1 - (pCat : ℝ)) * h))
        = (J * (pCat : ℝ)) / (1 - (1 - (pCat : ℝ)) * h) := by ring
      _ = g := by rw [hmul, mul_div_cancel_right₀ _ hden]

/-- Exact invariance equivalence in growth-parameter `p ∈ (0, 1)` form (`main.tex:144-150`,
`594-615`): a finite measure `π` on `ℕ` is stationary for
`catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure ⟨1 - p, ...⟩) μZ))` iff
it is stationary for `neutsKernel ⟨1 - p, ...⟩ (νβ.prod μZ)`. -/
theorem invariant_neutsKernel_iff_catastropheKernel {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (π : Measure ℕ) [IsFiniteMeasure π] :
    (catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ))).Invariant π ↔
      (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
        (νβ.prod μZ)).Invariant π :=
  invariant_neutsKernel_pCat_iff_catastropheKernel ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩ νβ μZ π

end Papers.arxiv_2211_14193
