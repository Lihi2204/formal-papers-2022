module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamadou Lamine Diop, William Kengne,
   "Statistical learning for $\psi$-weakly dependent processes", arXiv:2210.00088,
   https://arxiv.org/abs/2210.00088. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00088.Defs

import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Independence.InfinitePi

/-!
# Two-Sided Bernoulli Product Space and Window Shift Processes

Constructs the two-sided i.i.d. Bernoulli product probability space on `ℤ → Bool`, establishes
exact finite-cylinder probabilities, defines the uniform (`windowProcess`, `windowProcessEuc`) and
dyadically weighted (`dyadicWindowProcess`, `dyadicWindowProcessEuc`) two-sided $m$-dependent
moving-window processes, and proves strict stationarity and ergodicity via
`ProbabilityTheory.intShift`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `bernoulliBoolMeasure`, `twoSidedBernoulliMeasure`,
  `twoSidedBernoulliMeasure_real_forall_true`, `twoSidedBernoulliMeasure_real_forall_false`,
  `twoSidedBernoulliMeasure_real_exists_true`: two-sided Bernoulli product measure and exact
  finite-set cylinder probabilities.
- `weightedSum`, `windowSum`, `windowProcess`, `windowProcessEuc`, `dyadicWindowSum`,
  `dyadicWindowProcess`, `dyadicWindowProcessEuc`: moving-window processes in `ℝ × ℝ` and
  `EuclideanSpace ℝ (Fin 1) × ℝ`.
- `isTwoSidedErgodic_windowProcess`, `isTwoSidedErgodic_windowProcessEuc`,
  `isTwoSidedErgodic_dyadicWindowProcess`, `isTwoSidedErgodic_dyadicWindowProcessEuc`:
  two-sided shift ergodicity under `ProbabilityTheory.intShift`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2210_00088

section BernoulliProductMeasure

/-- Bernoulli probability measure on `Bool` giving mass `p` to `true` and `1 - p` to `false`. -/
def bernoulliBoolMeasure (p : ℝ≥0) (hp : p ≤ 1) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨(p : ℝ), p.coe_nonneg, hp⟩

lemma bernoulliBoolMeasure_def (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliBoolMeasure p hp =
      ProbabilityTheory.bernoulliMeasure true false ⟨(p : ℝ), p.coe_nonneg, hp⟩ := by
  rfl

instance instIsProbabilityMeasure_bernoulliBoolMeasure (p : ℝ≥0) (hp : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure p hp) := by
  rw [bernoulliBoolMeasure_def]
  infer_instance

lemma bernoulliBoolMeasure_real_singleton_true (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliBoolMeasure p hp).real {true} = (p : ℝ) := by
  rw [bernoulliBoolMeasure_def]
  simp [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
    ⟨(p : ℝ), p.coe_nonneg, hp⟩ (measurableSet_singleton true) (rfl : true ∈ ({true} : Set Bool))
    (by decide : false ∉ ({true} : Set Bool))]

lemma bernoulliBoolMeasure_real_singleton_false (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliBoolMeasure p hp).real {false} = 1 - (p : ℝ) := by
  rw [bernoulliBoolMeasure_def]
  simp [ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem
    ⟨(p : ℝ), p.coe_nonneg, hp⟩ (measurableSet_singleton false)
    (by decide : true ∉ ({false} : Set Bool)) (rfl : false ∈ ({false} : Set Bool))]

/-- Two-sided i.i.d. Bernoulli product measure on `ℤ → Bool`. -/
def twoSidedBernoulliMeasure (p : ℝ≥0) (hp : p ≤ 1) : Measure (ℤ → Bool) :=
  Measure.infinitePi fun _ : ℤ ↦ bernoulliBoolMeasure p hp

lemma twoSidedBernoulliMeasure_def (p : ℝ≥0) (hp : p ≤ 1) :
    twoSidedBernoulliMeasure p hp = Measure.infinitePi fun _ : ℤ ↦ bernoulliBoolMeasure p hp := by
  rfl

instance instIsProbabilityMeasure_twoSidedBernoulliMeasure (p : ℝ≥0) (hp : p ≤ 1) :
    IsProbabilityMeasure (twoSidedBernoulliMeasure p hp) := by
  rw [twoSidedBernoulliMeasure_def]
  infer_instance

private lemma twoSidedBernoulliMeasure_real_forall_eq (p : ℝ≥0) (hp : p ≤ 1)
    (S : Finset ℤ) (b : Bool) :
    (twoSidedBernoulliMeasure p hp).real {ω | ∀ j ∈ S, ω j = b} =
      ((bernoulliBoolMeasure p hp).real {b}) ^ S.card := by
  have hind := TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun _ : ℤ ↦ bernoulliBoolMeasure p hp)
  have hset : {ω : ℤ → Bool | ∀ j ∈ S, ω j = b} =
      ⋂ j ∈ S, (fun ω : ℤ → Bool ↦ ω j) ⁻¹' {b} := by
    ext ω; simp
  have hmeas : ∀ j ∈ S,
      MeasurableSet[(inferInstance : MeasurableSpace Bool).comap (fun ω : ℤ → Bool ↦ ω j)]
        ((fun ω : ℤ → Bool ↦ ω j) ⁻¹' {b}) := fun j _ ↦
    ⟨{b}, measurableSet_singleton b, rfl⟩
  have heval : ∀ j : ℤ,
      (twoSidedBernoulliMeasure p hp) ((fun ω : ℤ → Bool ↦ ω j) ⁻¹' {b}) =
        bernoulliBoolMeasure p hp {b} := fun j ↦ by
    rw [twoSidedBernoulliMeasure_def, ← Measure.map_apply (measurable_pi_apply j)
      (measurableSet_singleton b), Measure.infinitePi_map_eval]
  rw [measureReal_def, twoSidedBernoulliMeasure_def, hset, hind.meas_biInter hmeas]
  simp_rw [← twoSidedBernoulliMeasure_def, heval, Finset.prod_const, ENNReal.toReal_pow,
    measureReal_def]

lemma twoSidedBernoulliMeasure_real_forall_true (p : ℝ≥0) (hp : p ≤ 1) (S : Finset ℤ) :
    (twoSidedBernoulliMeasure p hp).real {ω | ∀ j ∈ S, ω j = true} = (p : ℝ) ^ S.card := by
  rw [twoSidedBernoulliMeasure_real_forall_eq, bernoulliBoolMeasure_real_singleton_true]

lemma twoSidedBernoulliMeasure_real_forall_false (p : ℝ≥0) (hp : p ≤ 1) (S : Finset ℤ) :
    (twoSidedBernoulliMeasure p hp).real {ω | ∀ j ∈ S, ω j = false} =
      (1 - (p : ℝ)) ^ S.card := by
  rw [twoSidedBernoulliMeasure_real_forall_eq, bernoulliBoolMeasure_real_singleton_false]

lemma twoSidedBernoulliMeasure_real_exists_true (p : ℝ≥0) (hp : p ≤ 1) (S : Finset ℤ) :
    (twoSidedBernoulliMeasure p hp).real {ω | ∃ j ∈ S, ω j = true} =
      1 - (1 - (p : ℝ)) ^ S.card := by
  have hcompl : {ω : ℤ → Bool | ∃ j ∈ S, ω j = true} =
      {ω : ℤ → Bool | ∀ j ∈ S, ω j = false}ᶜ := by
    ext ω
    change (∃ j ∈ S, ω j = true) ↔ ¬ ∀ j ∈ S, ω j = false
    push Not
    exact exists_congr fun j ↦ and_congr_right fun _ ↦ by cases ω j <;> simp
  have hmeas : MeasurableSet {ω : ℤ → Bool | ∀ j ∈ S, ω j = false} := by
    rw [show {ω : ℤ → Bool | ∀ j ∈ S, ω j = false} =
        ⋂ j ∈ S, (fun ω : ℤ → Bool ↦ ω j) ⁻¹' {false} by ext ω; simp]
    exact Finset.measurableSet_biInter S fun j _ ↦
      (measurable_pi_apply j) (measurableSet_singleton false)
  rw [hcompl, measureReal_compl hmeas, probReal_univ, twoSidedBernoulliMeasure_real_forall_false]

end BernoulliProductMeasure

section WindowProcessesAndErgodicity

/-- General weighted moving-window sum over past `m` Bernoulli coordinates at time `t`. -/
def weightedSum (w : ℕ → ℝ) (m : ℕ) (ω : ℤ → Bool) (t : ℤ) : ℝ :=
  ∑ j ∈ Finset.range m, w j * if ω (t - (j : ℤ)) then (1 : ℝ) else 0

lemma weightedSum_def (w : ℕ → ℝ) (m : ℕ) (ω : ℤ → Bool) (t : ℤ) :
    weightedSum w m ω t =
      ∑ j ∈ Finset.range m, w j * if ω (t - (j : ℤ)) then (1 : ℝ) else 0 := by
  rfl

lemma measurable_weightedSum (w : ℕ → ℝ) (m : ℕ) (t : ℤ) :
    Measurable (fun ω : ℤ → Bool ↦ weightedSum w m ω t) := by
  simp_rw [weightedSum_def]
  refine Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_
  exact (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
    (measurable_pi_apply (t - (j : ℤ)))

lemma weightedSum_intShift (w : ℕ → ℝ) (m : ℕ) (ω : ℤ → Bool) (t : ℤ) :
    weightedSum w m (ProbabilityTheory.intShift Bool ω) t = weightedSum w m ω (t + 1) := by
  simp only [weightedSum_def, ProbabilityTheory.intShift_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [show t - (j : ℤ) + 1 = t + 1 - (j : ℤ) by ring]

private lemma isTwoSidedErgodic_of_semiconj {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0) (hp : p ≤ 1) (Z : ℤ → (ℤ → Bool) → E)
    (hZ : ∀ t : ℤ, Measurable (Z t))
    (hcomm : ∀ (ω : ℤ → Bool) (t : ℤ), Z t (ProbabilityTheory.intShift Bool ω) = Z (t + 1) ω) :
    IsTwoSidedErgodic Z (twoSidedBernoulliMeasure p hp) := by
  rw [isTwoSidedErgodic_iff]
  refine ⟨hZ, ?_⟩
  let Φ : (ℤ → Bool) → (ℤ → E) := fun ω t ↦ Z t ω
  have hΦ : Measurable Φ := Measurable.of_eval hZ
  have hmp : MeasurePreserving Φ (twoSidedBernoulliMeasure p hp)
      ((twoSidedBernoulliMeasure p hp).map Φ) := ⟨hΦ, rfl⟩
  have herg := ProbabilityTheory.ergodic_intShift_infinitePi_const (bernoulliBoolMeasure p hp)
  rw [← twoSidedBernoulliMeasure_def] at herg
  refine hmp.ergodic_of_ergodic_semiconj herg ProbabilityTheory.measurable_intShift ?_
  intro ω
  ext t
  exact hcomm ω t

/-- Equal-weight two-sided `m`-dependent Bernoulli window sum. -/
def windowSum (m : ℕ) (δ : ℝ) (ω : ℤ → Bool) (t : ℤ) : ℝ :=
  δ * ∑ j ∈ Finset.range m, if ω (t - (j : ℤ)) then (1 : ℝ) else 0

lemma windowSum_def (m : ℕ) (δ : ℝ) (ω : ℤ → Bool) (t : ℤ) :
    windowSum m δ ω t = δ * ∑ j ∈ Finset.range m, if ω (t - (j : ℤ)) then (1 : ℝ) else 0 := by
  rfl

lemma windowSum_eq_weightedSum (m : ℕ) (δ : ℝ) (ω : ℤ → Bool) (t : ℤ) :
    windowSum m δ ω t = weightedSum (fun _ ↦ δ) m ω t := by
  rw [windowSum_def, weightedSum_def, Finset.mul_sum]

lemma windowSum_nonneg (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (ω : ℤ → Bool) (t : ℤ) :
    0 ≤ windowSum m δ ω t := by
  rw [windowSum_def]
  exact mul_nonneg hδ (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

lemma windowSum_le (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (ω : ℤ → Bool) (t : ℤ) :
    windowSum m δ ω t ≤ (m : ℝ) * δ := by
  rw [windowSum_def, mul_comm (m : ℝ) δ]
  refine mul_le_mul_of_nonneg_left ?_ hδ
  calc ∑ j ∈ Finset.range m, (if ω (t - (j : ℤ)) then (1 : ℝ) else 0)
      ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    _ = (m : ℝ) := by simp

lemma measurable_windowSum (m : ℕ) (δ : ℝ) (t : ℤ) :
    Measurable (fun ω : ℤ → Bool ↦ windowSum m δ ω t) := by
  simp_rw [windowSum_eq_weightedSum]
  exact measurable_weightedSum _ m t

/-- Two-sided `m`-dependent Bernoulli window process taking values in `ℝ × ℝ`. -/
def windowProcess (m : ℕ) (δ yConst : ℝ) (t : ℤ) (ω : ℤ → Bool) : ℝ × ℝ :=
  (windowSum m δ ω t, yConst)

lemma windowProcess_def (m : ℕ) (δ yConst : ℝ) (t : ℤ) :
    windowProcess m δ yConst t = fun ω ↦ (windowSum m δ ω t, yConst) := by
  rfl

@[simp]
lemma windowProcess_apply (m : ℕ) (δ yConst : ℝ) (t : ℤ) (ω : ℤ → Bool) :
    windowProcess m δ yConst t ω = (windowSum m δ ω t, yConst) := by
  rfl

lemma measurable_windowProcess (m : ℕ) (δ yConst : ℝ) (t : ℤ) :
    Measurable (windowProcess m δ yConst t) :=
  (measurable_windowSum m δ t).prodMk measurable_const

lemma windowProcess_fst_mem_Icc (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hmδ : (m : ℝ) * δ ≤ 1)
    (yConst : ℝ) (t : ℤ) (ω : ℤ → Bool) :
    (windowProcess m δ yConst t ω).1 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨windowSum_nonneg m hδ ω t, (windowSum_le m hδ ω t).trans hmδ⟩

/-- Two-sided `m`-dependent Bernoulli window process taking values in
`EuclideanSpace ℝ (Fin 1) × ℝ`. -/
def windowProcessEuc (m : ℕ) (δ yConst : ℝ) (t : ℤ) (ω : ℤ → Bool) :
    EuclideanSpace ℝ (Fin 1) × ℝ :=
  (WithLp.toLp 2 (fun _ : Fin 1 ↦ windowSum m δ ω t), yConst)

lemma windowProcessEuc_def (m : ℕ) (δ yConst : ℝ) (t : ℤ) :
    windowProcessEuc m δ yConst t =
      fun ω ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ windowSum m δ ω t), yConst) := by
  rfl

@[simp]
lemma windowProcessEuc_apply_fst_zero (m : ℕ) (δ yConst : ℝ) (t : ℤ) (ω : ℤ → Bool) :
    (windowProcessEuc m δ yConst t ω).1 0 = windowSum m δ ω t := by
  rfl

@[simp]
lemma windowProcessEuc_apply_snd (m : ℕ) (δ yConst : ℝ) (t : ℤ) (ω : ℤ → Bool) :
    (windowProcessEuc m δ yConst t ω).2 = yConst := by
  rfl

lemma measurable_windowProcessEuc (m : ℕ) (δ yConst : ℝ) (t : ℤ) :
    Measurable (windowProcessEuc m δ yConst t) := by
  have hlin : Continuous (fun r : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ r) :
      EuclideanSpace ℝ (Fin 1))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
  exact (hlin.measurable.comp (measurable_windowSum m δ t)).prodMk measurable_const

/-- Dyadically weighted two-sided `m`-dependent Bernoulli window sum. -/
def dyadicWindowSum (m : ℕ) (δ : ℝ) (ω : ℤ → Bool) (t : ℤ) : ℝ :=
  δ * ∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (j + 1) * if ω (t - (j : ℤ)) then (1 : ℝ) else 0

lemma dyadicWindowSum_def (m : ℕ) (δ : ℝ) (ω : ℤ → Bool) (t : ℤ) :
    dyadicWindowSum m δ ω t =
      δ * ∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (j + 1) *
        if ω (t - (j : ℤ)) then (1 : ℝ) else 0 := by
  rfl

lemma dyadicWindowSum_eq_weightedSum (m : ℕ) (δ : ℝ) (ω : ℤ → Bool) (t : ℤ) :
    dyadicWindowSum m δ ω t = weightedSum (fun j ↦ δ * (2 : ℝ)⁻¹ ^ (j + 1)) m ω t := by
  simp only [dyadicWindowSum_def, weightedSum_def, Finset.mul_sum, mul_assoc]

lemma sum_range_inv_two_pow_succ (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 : ℝ)⁻¹ ^ (k + 1) = 1 - (2 : ℝ)⁻¹ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

lemma dyadicWindowSum_nonneg (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (ω : ℤ → Bool) (t : ℤ) :
    0 ≤ dyadicWindowSum m δ ω t := by
  rw [dyadicWindowSum_def]
  exact mul_nonneg hδ (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (by positivity) (by split_ifs <;> norm_num))

lemma dyadicWindowSum_le (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (ω : ℤ → Bool) (t : ℤ) :
    dyadicWindowSum m δ ω t ≤ δ := by
  rw [dyadicWindowSum_def]
  calc δ * (∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (j + 1) *
          (if ω (t - (j : ℤ)) then (1 : ℝ) else 0))
      ≤ δ * (∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (j + 1)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hδ
        split_ifs
        · simp
        · simp
    _ = δ * (1 - (2 : ℝ)⁻¹ ^ m) := by rw [sum_range_inv_two_pow_succ]
    _ ≤ δ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hδ
        have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m := by positivity
        linarith
    _ = δ := mul_one δ

lemma measurable_dyadicWindowSum (m : ℕ) (δ : ℝ) (t : ℤ) :
    Measurable (fun ω : ℤ → Bool ↦ dyadicWindowSum m δ ω t) := by
  simp_rw [dyadicWindowSum_eq_weightedSum]
  exact measurable_weightedSum _ m t

/-- Dyadically weighted two-sided `m`-dependent Bernoulli process taking values in `ℝ × ℝ`. -/
def dyadicWindowProcess (m : ℕ) (δ yConst : ℝ) (t : ℤ) (ω : ℤ → Bool) : ℝ × ℝ :=
  (dyadicWindowSum m δ ω t, yConst)

lemma dyadicWindowProcess_def (m : ℕ) (δ yConst : ℝ) (t : ℤ) :
    dyadicWindowProcess m δ yConst t = fun ω ↦ (dyadicWindowSum m δ ω t, yConst) := by
  rfl

@[simp]
lemma dyadicWindowProcess_apply (m : ℕ) (δ yConst : ℝ) (t : ℤ) (ω : ℤ → Bool) :
    dyadicWindowProcess m δ yConst t ω = (dyadicWindowSum m δ ω t, yConst) := by
  rfl

lemma measurable_dyadicWindowProcess (m : ℕ) (δ yConst : ℝ) (t : ℤ) :
    Measurable (dyadicWindowProcess m δ yConst t) :=
  (measurable_dyadicWindowSum m δ t).prodMk measurable_const

lemma dyadicWindowProcess_fst_mem_Icc (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (yConst : ℝ) (t : ℤ) (ω : ℤ → Bool) :
    (dyadicWindowProcess m δ yConst t ω).1 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨dyadicWindowSum_nonneg m hδ ω t, (dyadicWindowSum_le m hδ ω t).trans hδ1⟩

/-- Dyadically weighted two-sided `m`-dependent Bernoulli process taking values in
`EuclideanSpace ℝ (Fin 1) × ℝ`. -/
def dyadicWindowProcessEuc (m : ℕ) (δ yConst : ℝ) (t : ℤ) (ω : ℤ → Bool) :
    EuclideanSpace ℝ (Fin 1) × ℝ :=
  (WithLp.toLp 2 (fun _ : Fin 1 ↦ dyadicWindowSum m δ ω t), yConst)

lemma dyadicWindowProcessEuc_def (m : ℕ) (δ yConst : ℝ) (t : ℤ) :
    dyadicWindowProcessEuc m δ yConst t =
      fun ω ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ dyadicWindowSum m δ ω t), yConst) := by
  rfl

@[simp]
lemma dyadicWindowProcessEuc_apply_fst_zero (m : ℕ) (δ yConst : ℝ) (t : ℤ) (ω : ℤ → Bool) :
    (dyadicWindowProcessEuc m δ yConst t ω).1 0 = dyadicWindowSum m δ ω t := by
  rfl

@[simp]
lemma dyadicWindowProcessEuc_apply_snd (m : ℕ) (δ yConst : ℝ) (t : ℤ) (ω : ℤ → Bool) :
    (dyadicWindowProcessEuc m δ yConst t ω).2 = yConst := by
  rfl

lemma measurable_dyadicWindowProcessEuc (m : ℕ) (δ yConst : ℝ) (t : ℤ) :
    Measurable (dyadicWindowProcessEuc m δ yConst t) := by
  have hlin : Continuous (fun r : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ r) :
      EuclideanSpace ℝ (Fin 1))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
  exact (hlin.measurable.comp (measurable_dyadicWindowSum m δ t)).prodMk measurable_const

theorem isTwoSidedErgodic_windowProcess (p : ℝ≥0) (hp : p ≤ 1) (m : ℕ) (δ yConst : ℝ) :
    IsTwoSidedErgodic (windowProcess m δ yConst) (twoSidedBernoulliMeasure p hp) := by
  refine isTwoSidedErgodic_of_semiconj p hp _ (measurable_windowProcess m δ yConst) fun ω t ↦ ?_
  simp only [windowProcess_apply, windowSum_eq_weightedSum, weightedSum_intShift]

theorem isTwoSidedErgodic_windowProcessEuc (p : ℝ≥0) (hp : p ≤ 1) (m : ℕ) (δ yConst : ℝ) :
    IsTwoSidedErgodic (windowProcessEuc m δ yConst) (twoSidedBernoulliMeasure p hp) := by
  refine isTwoSidedErgodic_of_semiconj p hp _ (measurable_windowProcessEuc m δ yConst)
    fun ω t ↦ ?_
  simp only [windowProcessEuc_def]
  ext i <;> simp [windowSum_eq_weightedSum, weightedSum_intShift]

theorem isTwoSidedErgodic_dyadicWindowProcess (p : ℝ≥0) (hp : p ≤ 1) (m : ℕ) (δ yConst : ℝ) :
    IsTwoSidedErgodic (dyadicWindowProcess m δ yConst) (twoSidedBernoulliMeasure p hp) := by
  refine isTwoSidedErgodic_of_semiconj p hp _ (measurable_dyadicWindowProcess m δ yConst)
    fun ω t ↦ ?_
  simp only [dyadicWindowProcess_apply, dyadicWindowSum_eq_weightedSum, weightedSum_intShift]

theorem isTwoSidedErgodic_dyadicWindowProcessEuc (p : ℝ≥0) (hp : p ≤ 1) (m : ℕ) (δ yConst : ℝ) :
    IsTwoSidedErgodic (dyadicWindowProcessEuc m δ yConst) (twoSidedBernoulliMeasure p hp) := by
  refine isTwoSidedErgodic_of_semiconj p hp _ (measurable_dyadicWindowProcessEuc m δ yConst)
    fun ω t ↦ ?_
  simp only [dyadicWindowProcessEuc_def]
  ext i <;> simp [dyadicWindowSum_eq_weightedSum, weightedSum_intShift]

end WindowProcessesAndErgodicity

end Papers.arxiv_2210_00088
