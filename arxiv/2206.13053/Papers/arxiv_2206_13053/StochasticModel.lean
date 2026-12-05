module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jungtaek Oh, "Run and Frequency quotas for
   q-binary trials", arXiv:2206.13053, https://arxiv.org/abs/2206.13053v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.ClassicalLimit
public import PaperLib.Analysis.QCalculus.QGauss
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2206_13053.CompositionSums
public import TauCeti.MeasureTheory.MeasurableSpace.List

/-!
# Stochastic Model of $q$-Binary Trials and $q$-Binomial Distribution

Sections 1 and 2 of Jungtaek Oh, *"Run and Frequency quotas for $q$-binary trials"*
(`arXiv:2206.13053v1`): prefix words and counts, the $q$-binary Markov measure via Ionescu--Tulcea's
theorem, cylinder inversion probabilities, conditional failure law (Eq. 1.2), classical IID
Bernoulli specialization at $q = 1$ and $q \to 1^-$ limit (Eq. 1.3), natural-number $q$-falling
factorials (Eqs. 2.2–2.3), the $q$-Newton binomial formula (Eq. 2.4), and the $q$-binomial
distribution (Eqs. 2.5–2.6).

## Main declarations

* `prefixWords`, `successCount`, `failureCount`
* `bernoulliMeasure`, `qBinaryKernel`, `qBinaryMeasure`
* `qBinaryMeasure_real_prefixWords_eq`, `qBinaryMeasure_real_prefixWords_mem_finset`,
  `qBinaryMeasure_real_prefixWords_mem_of_count_false`, `cond_qBinaryMeasure_real_eq_false`,
  `qBinaryMeasure_one_real_prefixWords_eq`, `iIndepFun_eval_qBinaryMeasure_one`,
  `qBinaryMeasure_one_real_eq_false`, `tendsto_qBinaryMeasure_real_prefixWords_mem_nhdsLT_one`
* `qFallingFactorialNat`, `qFallingFactorialNat_eq_div`,
  `qBinom_mul_qFactorial_eq_qFallingFactorialNat`, `prod_one_add_mul_pow_eq_sum_qBinom`,
  `sum_pow_zeroOnePairs_eq_qBinom`, `qBinaryMeasure_real_successCount_eq`,
  `qBinaryMeasure_one_real_successCount_eq`, `tendsto_qBinaryMeasure_real_successCount_nhdsLT_one`

## Source correspondence

* `q-sooner_and_laterf_combine_2022-12-03.tex`
  (`arXiv:2206.13053v1`):
  - `\label{failureprobofq}`: `qBinaryMeasure`, `qBinaryMeasure_real_prefixWords_eq`.
  - `\label{failureprobofq2}`: `cond_qBinaryMeasure_real_eq_false`.
  - `\label{bernoullifailureprob}`: `qBinaryMeasure_one_real_eq_false`,
    `iIndepFun_eval_qBinaryMeasure_one`.
  - Section 2 (`\label{q-binomialdist}`, Eqs. 2.1–2.6): `qFallingFactorialNat`,
    `qBinom_mul_qFactorial_eq_qFallingFactorialNat`, `prod_one_add_mul_pow_eq_sum_qBinom`,
    `qBinaryMeasure_real_successCount_eq`, `qBinaryMeasure_one_real_successCount_eq`,
    `tendsto_qBinaryMeasure_real_successCount_nhdsLT_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_13053

open Finset Filter MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal Topology

/-! ### Prefix words, success counts, and failure counts -/

section PrefixCounts

/-- Finite prefix word `[ω 0, …, ω (n - 1)]` of length `n` extracted from an infinite binary trial
trajectory `ω : ℕ → Bool`, where `ω k = true` models trial $X_{k+1} = 1$ (success) and
`ω k = false` models $X_{k+1} = 0$ (failure). -/
def prefixWords (n : ℕ) (ω : ℕ → Bool) : List Bool :=
  List.ofFn fun k : Fin n ↦ ω k

lemma prefixWords_def (n : ℕ) (ω : ℕ → Bool) :
    prefixWords n ω = List.ofFn fun k : Fin n ↦ ω k := rfl

@[simp, grind =]
theorem prefixWords_zero (ω : ℕ → Bool) : prefixWords 0 ω = [] := by
  simp [prefixWords_def]

@[grind =]
theorem prefixWords_succ (n : ℕ) (ω : ℕ → Bool) :
    prefixWords (n + 1) ω = prefixWords n ω ++ [ω n] := by
  rw [prefixWords_def, prefixWords_def, List.ofFn_succ', List.concat_eq_append]
  rfl

@[simp, grind =]
theorem length_prefixWords (n : ℕ) (ω : ℕ → Bool) : (prefixWords n ω).length = n := by
  simp [prefixWords_def]

theorem prefixWords_add (m n : ℕ) (ω : ℕ → Bool) :
    prefixWords (m + n) ω = prefixWords m ω ++ prefixWords n (fun k ↦ ω (m + k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, prefixWords_succ, ih, prefixWords_succ, List.append_assoc]

/-- Total number of successes (`true` entries) in the first `n` binary trials ($S_n$ / $Z_n$). -/
def successCount (n : ℕ) (ω : ℕ → Bool) : ℕ :=
  (prefixWords n ω).count true

lemma successCount_def (n : ℕ) (ω : ℕ → Bool) :
    successCount n ω = (prefixWords n ω).count true := rfl

/-- Total number of failures (`false` entries) in the first `n` binary trials
($F_n$ / $S_n^{(0)}$). -/
def failureCount (n : ℕ) (ω : ℕ → Bool) : ℕ :=
  (prefixWords n ω).count false

lemma failureCount_def (n : ℕ) (ω : ℕ → Bool) :
    failureCount n ω = (prefixWords n ω).count false := rfl

@[simp, grind =]
theorem successCount_zero (ω : ℕ → Bool) : successCount 0 ω = 0 := by
  simp [successCount_def]

@[simp, grind =]
theorem failureCount_zero (ω : ℕ → Bool) : failureCount 0 ω = 0 := by
  simp [failureCount_def]

theorem successCount_succ (n : ℕ) (ω : ℕ → Bool) :
    successCount (n + 1) ω = successCount n ω + if ω n = true then 1 else 0 := by
  rw [successCount_def, successCount_def, prefixWords_succ, List.count_append]
  cases ω n <;> simp

theorem failureCount_succ (n : ℕ) (ω : ℕ → Bool) :
    failureCount (n + 1) ω = failureCount n ω + if ω n = false then 1 else 0 := by
  rw [failureCount_def, failureCount_def, prefixWords_succ, List.count_append]
  cases ω n <;> simp

theorem successCount_add_failureCount (n : ℕ) (ω : ℕ → Bool) :
    successCount n ω + failureCount n ω = n := by
  rw [successCount_def, failureCount_def, count_true_add_count_false, length_prefixWords]

theorem successCount_le (n : ℕ) (ω : ℕ → Bool) : successCount n ω ≤ n := by
  have h := successCount_add_failureCount n ω
  omega

theorem failureCount_le (n : ℕ) (ω : ℕ → Bool) : failureCount n ω ≤ n := by
  have h := successCount_add_failureCount n ω
  omega

theorem monotone_successCount (ω : ℕ → Bool) : Monotone fun n ↦ successCount n ω :=
  monotone_nat_of_le_succ fun n ↦ by rw [successCount_succ]; omega

theorem monotone_failureCount (ω : ℕ → Bool) : Monotone fun n ↦ failureCount n ω :=
  monotone_nat_of_le_succ fun n ↦ by rw [failureCount_succ]; omega

@[fun_prop]
theorem measurable_prefixWords (n : ℕ) : Measurable (prefixWords n) := by
  have hm : Measurable (fun (ω : ℕ → Bool) (k : Fin n) ↦ ω k.val) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply k.val
  exact TauCeti.measurable_list_ofFn.comp hm

@[fun_prop]
theorem measurable_successCount (n : ℕ) : Measurable (successCount n) :=
  Measurable.of_discrete.comp (measurable_prefixWords n)

@[fun_prop]
theorem measurable_failureCount (n : ℕ) : Measurable (failureCount n) :=
  Measurable.of_discrete.comp (measurable_prefixWords n)

end PrefixCounts

/-! ### Clamped Bernoulli distribution and Ionescu--Tulcea construction of `qBinaryMeasure` -/

section MeasureConstruction

/-- Clamped Bernoulli probability measure on `Bool` assigning mass `min (max p 0) 1` to `true` and
`1 - min (max p 0) 1` to `false`. This is a probability measure unconditionally for all `p : ℝ`. -/
noncomputable def bernoulliMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (min (max p 0) 1) • Measure.dirac true +
    ENNReal.ofReal (1 - min (max p 0) 1) • Measure.dirac false

lemma bernoulliMeasure_def (p : ℝ) :
    bernoulliMeasure p =
      ENNReal.ofReal (min (max p 0) 1) • Measure.dirac true +
        ENNReal.ofReal (1 - min (max p 0) 1) • Measure.dirac false := rfl

private lemma clamp_nonneg (p : ℝ) : 0 ≤ min (max p 0) 1 :=
  le_min (le_max_right p 0) zero_le_one

private lemma clamp_le_one (p : ℝ) : min (max p 0) 1 ≤ 1 :=
  min_le_right _ _

private lemma clamp_eq_of_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    min (max p 0) 1 = p := by
  rw [max_eq_left hp0, min_eq_left hp1]

/-- `bernoulliMeasure p` is a probability measure on `Bool` for every real parameter `p`. -/
instance instIsProbabilityMeasureBernoulliMeasure (p : ℝ) :
    IsProbabilityMeasure (bernoulliMeasure p) where
  measure_univ := by
    simp only [bernoulliMeasure_def, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (clamp_nonneg p) (sub_nonneg.mpr (clamp_le_one p)),
      add_sub_cancel, ENNReal.ofReal_one]

@[simp]
theorem bernoulliMeasure_singleton_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliMeasure p {true} = ENNReal.ofReal p := by
  simp [bernoulliMeasure_def, clamp_eq_of_mem_Icc hp0 hp1]

@[simp]
theorem bernoulliMeasure_singleton_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliMeasure p {false} = ENNReal.ofReal (1 - p) := by
  simp [bernoulliMeasure_def, clamp_eq_of_mem_Icc hp0 hp1]

/-- Transition kernel at step `n` for $q$-binary trials: given the history `x : Iic n → Bool`,
if `i` failures (`false`) occurred among trials `0, …, n`, the next trial succeeds (`true`) with
probability `θ * q ^ i` and fails (`false`) with probability `1 - θ * q ^ i`. -/
noncomputable def qBinaryKernel (q θ : ℝ) (n : ℕ) : Kernel (Iic n → Bool) Bool where
  toFun x :=
    bernoulliMeasure (θ * q ^ #(Finset.univ.filter fun k : Iic n ↦ x k = false))
  measurable' := Measurable.of_discrete

lemma qBinaryKernel_apply (q θ : ℝ) (n : ℕ) (x : Iic n → Bool) :
    qBinaryKernel q θ n x =
      bernoulliMeasure (θ * q ^ #(Finset.univ.filter fun k : Iic n ↦ x k = false)) := rfl

/-- Each step kernel `qBinaryKernel q θ n` is a Markov kernel for all `q θ : ℝ`. -/
instance instIsMarkovKernelQBinaryKernel (q θ : ℝ) (n : ℕ) :
    IsMarkovKernel (qBinaryKernel q θ n) :=
  ⟨fun x ↦ by rw [qBinaryKernel_apply]; infer_instance⟩

/-- Infinite-horizon probability measure $P_{q, \theta}$ on `ℕ → Bool` for $q$-binary trials with
initial success parameter `θ` and geometric decay factor `q`, constructed via Ionescu--Tulcea's
theorem (`ProbabilityTheory.Kernel.trajMeasure`). -/
noncomputable def qBinaryMeasure (q θ : ℝ) : Measure (ℕ → Bool) :=
  Kernel.trajMeasure (bernoulliMeasure θ) (qBinaryKernel q θ)

lemma qBinaryMeasure_def (q θ : ℝ) :
    qBinaryMeasure q θ = Kernel.trajMeasure (bernoulliMeasure θ) (qBinaryKernel q θ) := rfl

/-- `qBinaryMeasure q θ` is a probability measure on `ℕ → Bool` for all `q θ : ℝ`. -/
instance instIsProbabilityMeasureQBinaryMeasure (q θ : ℝ) :
    IsProbabilityMeasure (qBinaryMeasure q θ) := by
  rw [qBinaryMeasure_def]
  infer_instance

end MeasureConstruction

/-! ### Binary inversions and cylinder probability formulas -/

section CylinderFormula

private lemma theta_mul_pow_mem_Icc {q θ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (i : ℕ) :
    0 ≤ θ * q ^ i ∧ θ * q ^ i ≤ 1 :=
  ⟨mul_nonneg hθ0 (pow_nonneg hq0 i),
    (mul_le_of_le_one_right hθ0 (pow_le_one₀ hq0 hq1)).trans hθ1⟩

private def tupleOfList (n : ℕ) (w : List Bool) : Π _ : Iic n, Bool :=
  fun k ↦ w.getD k.1 false

private lemma getElem_prefixWords {n k : ℕ} (ω : ℕ → Bool) (hk : k < (prefixWords n ω).length) :
    (prefixWords n ω)[k] = ω k := by
  simp [prefixWords_def]

private lemma prefixWords_eq_iff_frestrictLe (n : ℕ) (w : List Bool)
    (hw : w.length = n + 1) (ω : ℕ → Bool) :
    prefixWords (n + 1) ω = w ↔ frestrictLe n ω = tupleOfList n w := by
  constructor
  · intro h
    ext ⟨k, hk⟩
    have hk_lt : k < w.length := by have := mem_Iic.mp hk; omega
    have hget : (prefixWords (n + 1) ω).getD k false = w.getD k false := by rw [h]
    have hk_lt' : k < (prefixWords (n + 1) ω).length := by rw [length_prefixWords]; omega
    rw [List.getD_eq_getElem _ _ hk_lt', getElem_prefixWords] at hget
    simpa [frestrictLe_apply, tupleOfList] using hget
  · intro h
    apply List.ext_getElem (by simp [hw])
    intro k hk1 hk2
    rw [getElem_prefixWords]
    have hk_le : k ≤ n := by simp at hk1; omega
    have hfk := congr_fun h ⟨k, mem_Iic.mpr hk_le⟩
    simpa [frestrictLe_apply, tupleOfList, List.getD_eq_getElem, hk2] using hfk

private lemma prefixWords_snoc_iff_frestrictLe (n : ℕ) (w : List Bool) (b : Bool)
    (hw : w.length = n + 1) (ω : ℕ → Bool) :
    prefixWords (n + 2) ω = w ++ [b] ↔
      frestrictLe n ω = tupleOfList n w ∧ ω (n + 1) = b := by
  rw [show n + 2 = (n + 1) + 1 by rfl, prefixWords_succ]
  constructor
  · intro h
    have hlen : (prefixWords (n + 1) ω).length = w.length := by simp [hw]
    obtain ⟨hpref, hb⟩ := List.append_inj h hlen
    exact ⟨(prefixWords_eq_iff_frestrictLe n w hw ω).mp hpref, by simpa using hb⟩
  · rintro ⟨hf, hb⟩
    rw [(prefixWords_eq_iff_frestrictLe n w hw ω).mpr hf, hb]

private lemma card_false_tupleOfList (n : ℕ) (w : List Bool) (hw : w.length = n + 1) :
    #(Finset.univ.filter fun k : Iic n ↦ tupleOfList n w k = false) = w.count false := by
  have heq : w = List.ofFn (fun k : Fin (n + 1) ↦ w[k.1]'(by omega)) := by
    apply List.ext_getElem (by simp [hw])
    intro k hk1 hk2
    rw [List.getElem_ofFn]
  conv_rhs => rw [heq, List.count_ofFn]
  let e : Iic n ≃ Fin (n + 1) :=
    { toFun := fun k ↦ ⟨k.1, Nat.lt_succ_of_le (mem_Iic.mp k.2)⟩
      invFun := fun k ↦ ⟨k.1, mem_Iic.mpr (Nat.le_of_lt_succ k.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Finset.card_bij (fun k _ ↦ e k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun k hk ↦ ⟨e.symm k, ?_, e.apply_symm_apply k⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have hk_lt : k.1 < w.length := by have := mem_Iic.mp k.2; omega
    simpa [tupleOfList, List.getD_eq_getElem, hk_lt, e] using hk
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have hk_lt : k.1 < w.length := by omega
    simpa [tupleOfList, List.getD_eq_getElem, hk_lt, e] using hk

private lemma qBinaryMeasure_prefixWords_one (q θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (b : Bool) :
    qBinaryMeasure q θ {ω | prefixWords 1 ω = [b]} =
      if b then ENNReal.ofReal θ else ENNReal.ofReal (1 - θ) := by
  let S : Set (Π _ : Iic 0, Bool) := {tupleOfList 0 [b]}
  have hset : {ω : ℕ → Bool | prefixWords 1 ω = [b]} = frestrictLe 0 ⁻¹' S := by
    ext ω
    exact prefixWords_eq_iff_frestrictLe 0 [b] rfl ω
  have hmap : (qBinaryMeasure q θ).map (frestrictLe 0) =
      (bernoulliMeasure θ).map (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ Bool)).symm := by
    rw [qBinaryMeasure_def, Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have hmeas : MeasurableSet S := .of_discrete
  rw [hset, ← Measure.map_apply (measurable_frestrictLe 0) hmeas, hmap,
    Measure.map_apply (MeasurableEquiv.measurable _) hmeas]
  have hpre : (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ Bool)).symm ⁻¹' S = {b} := by
    ext x
    simp only [S, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      have h0 := congr_fun h ⟨0, mem_Iic.mpr le_rfl⟩
      simpa [MeasurableEquiv.piUnique, Unique.eq_default, tupleOfList] using h0
    · rintro rfl
      ext ⟨k, hk⟩
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (mem_Iic.mp hk)
      rfl
  rw [hpre]
  cases b <;> simp [hθ0, hθ1]

private lemma qBinaryMeasure_prefixWords_snoc {q θ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (n : ℕ) (w : List Bool) (hw : w.length = n + 1) (b : Bool) :
    qBinaryMeasure q θ {ω | prefixWords (n + 2) ω = w ++ [b]} =
      qBinaryMeasure q θ {ω | prefixWords (n + 1) ω = w} *
        (if b then ENNReal.ofReal (θ * q ^ w.count false)
          else ENNReal.ofReal (1 - θ * q ^ w.count false)) := by
  let S : Set (Π _ : Iic n, Bool) := {tupleOfList n w}
  have hset1 : {ω : ℕ → Bool | prefixWords (n + 2) ω = w ++ [b]} =
      (fun ω : ℕ → Bool ↦ (frestrictLe n ω, ω (n + 1))) ⁻¹' (S ×ˢ {b}) := by
    ext ω
    exact prefixWords_snoc_iff_frestrictLe n w b hw ω
  have hset0 : {ω : ℕ → Bool | prefixWords (n + 1) ω = w} = frestrictLe n ⁻¹' S := by
    ext ω
    exact prefixWords_eq_iff_frestrictLe n w hw ω
  have hm_pair : Measurable (fun ω : ℕ → Bool ↦ (frestrictLe n ω, ω (n + 1))) :=
    (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  have hm_S : MeasurableSet S := .of_discrete
  have hm_b : MeasurableSet ({b} : Set Bool) := .of_discrete
  rw [hset1, ← Measure.map_apply hm_pair (hm_S.prod hm_b), qBinaryMeasure_def,
    ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.compProd_apply_prod hm_S hm_b]
  have hlint :
      ∫⁻ a in S, qBinaryKernel q θ n a {b}
        ∂(Kernel.trajMeasure (X := fun _ ↦ Bool) (bernoulliMeasure θ) (qBinaryKernel q θ)).map
          (frestrictLe (π := fun _ ↦ Bool) n) =
        qBinaryMeasure q θ {ω | prefixWords (n + 1) ω = w} *
          qBinaryKernel q θ n (tupleOfList n w) {b} := by
    rw [show S = {tupleOfList n w} from rfl, Measure.restrict_singleton, lintegral_smul_measure,
      lintegral_dirac, smul_eq_mul,
      Measure.map_apply (measurable_frestrictLe n) hm_S, ← qBinaryMeasure_def, ← hset0]
  rw [hlint, qBinaryKernel_apply, card_false_tupleOfList n w hw, ← qBinaryMeasure_def]
  obtain ⟨hp0, hp1⟩ := theta_mul_pow_mem_Icc hq0 hq1 hθ0 hθ1 (w.count false)
  cases b <;> simp [hp0, hp1]

/-- Exact cylinder probability formula for $q$-binary trials: for $0 \le q \le 1$,
$0 \le \theta \le 1$, and any binary word `w : List Bool`, the probability of observing prefix `w`
in the first `w.length` trials is
$\theta^{\#\{1 \in w\}} q^{\mathrm{inv}(w)} \prod_{j=0}^{\#\{0 \in w\} - 1} (1 - \theta q^j)$. -/
theorem qBinaryMeasure_real_prefixWords_eq {q θ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (w : List Bool) :
    (qBinaryMeasure q θ).real {ω | prefixWords w.length ω = w} =
      θ ^ w.count true * q ^ zeroOnePairs w *
        ∏ j ∈ Finset.range (w.count false), (1 - θ * q ^ j) := by
  suffices h : qBinaryMeasure q θ {ω | prefixWords w.length ω = w} =
      ENNReal.ofReal (θ ^ w.count true * q ^ zeroOnePairs w *
        ∏ j ∈ Finset.range (w.count false), (1 - θ * q ^ j)) by
    have hnn : 0 ≤ θ ^ w.count true * q ^ zeroOnePairs w *
        ∏ j ∈ Finset.range (w.count false), (1 - θ * q ^ j) :=
      mul_nonneg (mul_nonneg (pow_nonneg hθ0 _) (pow_nonneg hq0 _))
        (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (theta_mul_pow_mem_Icc hq0 hq1 hθ0 hθ1 j).2)
    rw [Measure.real, h, ENNReal.toReal_ofReal hnn]
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    cases w with
    | nil =>
      simp only [List.nil_append]
      rw [show [b].length = 1 by rfl, qBinaryMeasure_prefixWords_one q θ hθ0 hθ1 b]
      cases b <;> simp
    | cons b₀ w' =>
      have hlen : (b₀ :: w').length = w'.length + 1 := rfl
      have hlen2 : ((b₀ :: w') ++ [b]).length = w'.length + 2 := by simp
      rw [hlen2, qBinaryMeasure_prefixWords_snoc hq0 hq1 hθ0 hθ1 w'.length (b₀ :: w') hlen b]
      rw [hlen] at ih
      rw [ih]
      have hbase_nn : 0 ≤ θ ^ (b₀ :: w').count true * q ^ zeroOnePairs (b₀ :: w') *
          ∏ j ∈ Finset.range ((b₀ :: w').count false), (1 - θ * q ^ j) :=
        mul_nonneg (mul_nonneg (pow_nonneg hθ0 _) (pow_nonneg hq0 _))
          (Finset.prod_nonneg fun j _ ↦
            sub_nonneg.mpr (theta_mul_pow_mem_Icc hq0 hq1 hθ0 hθ1 j).2)
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← ENNReal.ofReal_mul hbase_nn]
        congr 1
        have hct : ((b₀ :: w') ++ [false]).count true = (b₀ :: w').count true := by
          rw [List.count_append]; simp
        have hcf : ((b₀ :: w') ++ [false]).count false = (b₀ :: w').count false + 1 := by
          rw [List.count_append]; simp
        rw [hct, hcf, zeroOnePairs_append_false, Finset.prod_range_succ]
        ring
      · simp only [↓reduceIte]
        rw [← ENNReal.ofReal_mul hbase_nn]
        congr 1
        have hct : ((b₀ :: w') ++ [true]).count true = (b₀ :: w').count true + 1 := by
          rw [List.count_append]; simp
        have hcf : ((b₀ :: w') ++ [true]).count false = (b₀ :: w').count false := by
          rw [List.count_append]; simp
        rw [hct, hcf, zeroOnePairs_append_true, pow_add]
        ring

/-- Finite prefix-set probability sum reduction: for any finite set `S` of binary words of common
length `n`, the probability that `prefixWords n ω ∈ S` equals the sum of the cylinder probabilities
over `w ∈ S`. -/
theorem qBinaryMeasure_real_prefixWords_mem_finset {q θ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (n : ℕ) (S : Finset (List Bool)) (hS : ∀ w ∈ S, w.length = n) :
    (qBinaryMeasure q θ).real {ω | prefixWords n ω ∈ S} =
      ∑ w ∈ S, θ ^ w.count true * q ^ zeroOnePairs w *
        ∏ j ∈ Finset.range (w.count false), (1 - θ * q ^ j) := by
  have h_union : {ω : ℕ → Bool | prefixWords n ω ∈ S} =
      ⋃ w ∈ S, {ω : ℕ → Bool | prefixWords n ω = w} := by
    ext ω; simp
  have h_disj : Set.PairwiseDisjoint (S : Set (List Bool))
      (fun w ↦ {ω : ℕ → Bool | prefixWords n ω = w}) := by
    intro w₁ _ w₂ _ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  have h_meas : ∀ w ∈ S, MeasurableSet {ω : ℕ → Bool | prefixWords n ω = w} := fun w _ ↦
    measurable_prefixWords n (MeasurableSet.singleton w)
  rw [h_union, measureReal_biUnion_finset h_disj h_meas]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [← hS w hw, qBinaryMeasure_real_prefixWords_eq hq0 hq1 hθ0 hθ1 w]

/-- Fixed-failure-count specialization of `qBinaryMeasure_real_prefixWords_mem_finset`: if every
word `w ∈ S` has length `n` and `i` failures (`i ≤ n`), the common factor
$\theta^{n - i} \prod_{j=0}^{i-1} (1 - \theta q^j)$ pulls out of the inversion generating sum. -/
theorem qBinaryMeasure_real_prefixWords_mem_of_count_false {q θ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {n i : ℕ} (hi : i ≤ n) (S : Finset (List Bool))
    (hS : ∀ w ∈ S, w.length = n ∧ w.count false = i) :
    (qBinaryMeasure q θ).real {ω | prefixWords n ω ∈ S} =
      θ ^ (n - i) * (∏ j ∈ Finset.range i, (1 - θ * q ^ j)) *
        ∑ w ∈ S, q ^ zeroOnePairs w := by
  rw [qBinaryMeasure_real_prefixWords_mem_finset hq0 hq1 hθ0 hθ1 n S fun w hw ↦ (hS w hw).1,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain ⟨hlen, hfalse⟩ := hS w hw
  have htrue : w.count true = n - i := by
    have hsum := count_true_add_count_false w
    rw [hfalse, hlen, ← Nat.sub_add_cancel hi] at hsum
    exact Nat.add_right_cancel hsum
  rw [htrue, hfalse]
  ring

end CylinderFormula

/-! ### Conditional failure probability (Eq. 1.2) and classical Bernoulli limit (Eq. 1.3) -/

section ConditionalAndClassicalLimit

/-- Conditional probability of failure at 1-indexed trial `j` given `i - 1` prior failures in the
first `j - 1` trials (Equation 1.2):
$P_{q,\theta}(X_j = 0 \mid S_{j-1}^{(0)} = i - 1) = 1 - \theta q^{i - 1}$. -/
theorem cond_qBinaryMeasure_real_eq_false {q θ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j)
    (hc : qBinaryMeasure q θ {ω | failureCount (j - 1) ω = i - 1} ≠ 0) :
    ((qBinaryMeasure q θ)[|{ω | failureCount (j - 1) ω = i - 1}]).real {ω | ω (j - 1) = false} =
      1 - θ * q ^ (i - 1) := by
  let A : Set (ℕ → Bool) := {ω | failureCount (j - 1) ω = i - 1}
  let B : Set (ℕ → Bool) := {ω | ω (j - 1) = false}
  have hA : MeasurableSet A := measurable_failureCount (j - 1) (MeasurableSet.singleton (i - 1))
  have hS_sub : i - 1 ≤ j - 1 := Nat.sub_le_sub_right hij 1
  let S : Finset (List Bool) := (allBoolWords (j - 1)).filter fun w ↦ w.count false = i - 1
  have hS_spec : ∀ w ∈ S, w.length = j - 1 ∧ w.count false = i - 1 := by
    intro w hw
    simp only [S, Finset.mem_filter, mem_allBoolWords_iff] at hw
    exact hw
  have hA_eq : A = {ω | prefixWords (j - 1) ω ∈ S} := by
    ext ω
    simp [A, S, failureCount_def, mem_allBoolWords_iff]
  let S₀ : Finset (List Bool) := S.image (fun w ↦ w ++ [false])
  have hS₀_inj : Set.InjOn (fun w : List Bool ↦ w ++ [false]) (S : Set (List Bool)) := by
    intro w₁ _ w₂ _ h
    exact List.append_cancel_right h
  have hS₀_spec : ∀ u ∈ S₀, u.length = j ∧ u.count false = i := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    obtain ⟨hlen, hfalse⟩ := hS_spec w hw
    have hj_pos : 1 ≤ j := hi1.trans hij
    refine ⟨by simp [hlen]; omega, ?_⟩
    rw [List.count_append, hfalse]
    simp; omega
  have hAB_eq : A ∩ B = {ω | prefixWords j ω ∈ S₀} := by
    ext ω
    have hj_pos : 1 ≤ j := hi1.trans hij
    have hj_eq : j = (j - 1) + 1 := (Nat.sub_add_cancel hj_pos).symm
    simp only [Set.mem_inter_iff, hA_eq, Set.mem_ofPred_eq, B, S₀, Finset.mem_image]
    constructor
    · rintro ⟨hmem, hfalse⟩
      refine ⟨prefixWords (j - 1) ω, hmem, ?_⟩
      conv_rhs => rw [hj_eq, prefixWords_succ]
      rw [hfalse]
    · rintro ⟨w, hw, hpref⟩
      rw [hj_eq, prefixWords_succ] at hpref
      have hlen : w.length = (prefixWords (j - 1) ω).length := by simp [(hS_spec w hw).1]
      obtain ⟨hw_eq, hb_eq⟩ := List.append_inj hpref hlen
      exact ⟨hw_eq ▸ hw, by simpa using hb_eq.symm⟩
  have hprobA : (qBinaryMeasure q θ).real A =
      θ ^ (j - 1 - (i - 1)) * (∏ k ∈ Finset.range (i - 1), (1 - θ * q ^ k)) *
        ∑ w ∈ S, q ^ zeroOnePairs w := by
    rw [hA_eq]
    exact qBinaryMeasure_real_prefixWords_mem_of_count_false hq0 hq1 hθ0 hθ1 hS_sub S hS_spec
  have hprobAB : (qBinaryMeasure q θ).real (A ∩ B) =
      (qBinaryMeasure q θ).real A * (1 - θ * q ^ (i - 1)) := by
    rw [hAB_eq, qBinaryMeasure_real_prefixWords_mem_of_count_false hq0 hq1 hθ0 hθ1 hij S₀ hS₀_spec]
    have hsum_eq : (∑ u ∈ S₀, q ^ zeroOnePairs u) = ∑ w ∈ S, q ^ zeroOnePairs w := by
      rw [Finset.sum_image hS₀_inj]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [zeroOnePairs_append_false]
    have hsub_eq : j - i = j - 1 - (i - 1) := by omega
    have hprod_eq : (∏ k ∈ Finset.range i, (1 - θ * q ^ k)) =
        (∏ k ∈ Finset.range (i - 1), (1 - θ * q ^ k)) * (1 - θ * q ^ (i - 1)) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, Finset.prod_range_succ]
    rw [hsum_eq, hsub_eq, hprod_eq, hprobA]
    ring
  have hreal_ne : (qBinaryMeasure q θ).real A ≠ 0 := by
    rwa [measureReal_ne_zero_iff]
  change ((qBinaryMeasure q θ)[B | A]).toReal = 1 - θ * q ^ (i - 1)
  rw [cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change ((qBinaryMeasure q θ).real A)⁻¹ * (qBinaryMeasure q θ).real (A ∩ B) = 1 - θ * q ^ (i - 1)
  rw [hprobAB, inv_mul_cancel_left₀ hreal_ne]

/-- At $q = 1$, the cylinder probability of any binary word `w` reduces to the classical Bernoulli
product $\theta^{\#\{1 \in w\}} (1 - \theta)^{\#\{0 \in w\}}$. -/
theorem qBinaryMeasure_one_real_prefixWords_eq {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (w : List Bool) :
    (qBinaryMeasure 1 θ).real {ω | prefixWords w.length ω = w} =
      θ ^ w.count true * (1 - θ) ^ w.count false := by
  rw [qBinaryMeasure_real_prefixWords_eq zero_le_one le_rfl hθ0 hθ1 w]
  simp

private lemma qBinaryMeasure_one_eq_infinitePi (θ : ℝ) :
    qBinaryMeasure 1 θ = Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure θ := by
  let μ : ℕ → Measure Bool := fun _ ↦ bernoulliMeasure θ
  have hconst : qBinaryKernel 1 θ = fun n ↦ Kernel.const _ (μ (n + 1)) := by
    ext n x : 2
    simp [qBinaryKernel_apply, μ]
  have h0 : (bernoulliMeasure θ).map (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ Bool)).symm =
      Measure.pi (fun i : Iic 0 ↦ μ i) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Fintype.prod_unique, Measure.map_apply (MeasurableEquiv.measurable _) (.univ_pi hs)]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Subtype.forall]
    refine ⟨fun h ↦ ?_, fun h a ha ↦ ?_⟩
    · have h0' := h 0 (mem_Iic.mpr le_rfl)
      have hdef : (⟨0, mem_Iic.mpr le_rfl⟩ : Iic 0) = default := Subsingleton.elim _ _
      rwa [hdef] at h0'
    · have hdef : (⟨a, ha⟩ : Iic 0) = default := Subsingleton.elim _ _
      rwa [hdef]
  have htraj : Kernel.traj (X := fun _ ↦ Bool) (qBinaryKernel 1 θ) 0 =
      Kernel.traj (X := fun _ ↦ Bool) (fun n ↦ Kernel.const _ (μ (n + 1))) 0 := by
    refine Kernel.eq_traj (X := fun _ ↦ Bool) _ _ fun b ↦ ?_
    rw [Kernel.traj_map_frestrictLe, hconst]
  have hnat : qBinaryMeasure 1 θ = Measure.infinitePiNat (X := fun _ ↦ Bool) μ := by
    rw [qBinaryMeasure_def, Kernel.trajMeasure, htraj, h0, Measure.infinitePiNat]
  rw [hnat]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  have hcyl : Set.pi (s : Set ℕ) t ∈ measurableCylinders (fun _ : ℕ ↦ Bool) := by
    have heq : Set.pi (s : Set ℕ) t =
        cylinder s ((@Set.univ s).pi (fun i : s ↦ t i)) := by
      ext x; simp
    rw [heq]
    exact cylinder_mem_measurableCylinders _ _ (.univ_pi fun i ↦ ht i.1)
  rw [← Measure.piContent_eq_infinitePiNat μ hcyl, ← Measure.infinitePi_pi μ (fun i _ ↦ ht i)]
  have heq : Set.pi (s : Set ℕ) t =
      cylinder s ((@Set.univ s).pi (fun i : s ↦ t i)) := by
    ext x; simp
  rw [heq, piContent_cylinder _ (.univ_pi fun i ↦ ht i.1),
    cylinder, ← Measure.map_apply (measurable_restrict s) (.univ_pi fun i ↦ ht i.1),
    Measure.infinitePi_map_restrict]

/-- At $q = 1$, the coordinate variables `ω ↦ ω j` under `qBinaryMeasure 1 θ` are mutually
independent (`iIndepFun`), recovering the classical IID Bernoulli model. -/
theorem iIndepFun_eval_qBinaryMeasure_one (θ : ℝ) :
    iIndepFun (fun (j : ℕ) (ω : ℕ → Bool) ↦ ω j) (qBinaryMeasure 1 θ) := by
  rw [qBinaryMeasure_one_eq_infinitePi θ]
  exact iIndepFun_infinitePi fun _ ↦ measurable_id

/-- Equation (1.3): at $q = 1$ with $0 \le \theta \le 1$, every
trial has unconditional failure probability $P_{1,\theta}(X_{j+1} = 0) = 1 - \theta$. -/
theorem qBinaryMeasure_one_real_eq_false {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (j : ℕ) :
    (qBinaryMeasure 1 θ).real {ω | ω j = false} = 1 - θ := by
  have hpre : {ω : ℕ → Bool | ω j = false} = (fun ω : ℕ → Bool ↦ ω j) ⁻¹' {false} := rfl
  have hm_eval : Measurable (fun ω : ℕ → Bool ↦ ω j) := measurable_pi_apply j
  have heq : qBinaryMeasure 1 θ {ω | ω j = false} = bernoulliMeasure θ {false} := by
    rw [qBinaryMeasure_one_eq_infinitePi θ, hpre,
      ← Measure.map_apply hm_eval (.singleton false), Measure.infinitePi_map_eval]
  simp [Measure.real, heq, bernoulliMeasure_singleton_false hθ0 hθ1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hθ1)]

/-- As $q \to 1^-$, the $q$-binary probability of any finite prefix event
`{ω | prefixWords n ω ∈ S}` converges to its classical IID Bernoulli probability at $q = 1$. -/
theorem tendsto_qBinaryMeasure_real_prefixWords_mem_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n : ℕ) (S : Finset (List Bool))
    (hS : ∀ w ∈ S, w.length = n) :
    Tendsto (fun q : ℝ ↦ (qBinaryMeasure q θ).real {ω | prefixWords n ω ∈ S})
      (𝓝[<] 1) (𝓝 ((qBinaryMeasure 1 θ).real {ω | prefixWords n ω ∈ S})) := by
  have htarget :
      (qBinaryMeasure 1 θ).real {ω | prefixWords n ω ∈ S} =
        ∑ w ∈ S, θ ^ w.count true * (1 : ℝ) ^ zeroOnePairs w *
          ∏ j ∈ Finset.range (w.count false), (1 - θ * (1 : ℝ) ^ j) :=
    qBinaryMeasure_real_prefixWords_mem_finset zero_le_one le_rfl hθ0 hθ1 n S hS
  rw [htarget]
  have hpoly : Continuous (fun q : ℝ ↦
      ∑ w ∈ S, θ ^ w.count true * q ^ zeroOnePairs w *
        ∏ j ∈ Finset.range (w.count false), (1 - θ * q ^ j)) := by
    fun_prop
  refine (hpoly.tendsto 1 |>.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  exact (qBinaryMeasure_real_prefixWords_mem_finset hq.1.le hq.2.le hθ0 hθ1 n S hS).symm

end ConditionalAndClassicalLimit

/-! ### Section 2 $q$-falling factorials, $q$-Newton binomial, and $q$-binomial distribution -/

section QBinomialDist

/-- Natural-number $q$-falling factorial $[z]_{m, q} = \prod_{i=0}^{m-1} [z - i]_q$ over any
commutative semiring `R` (Section 2, Equation 2.2). -/
def qFallingFactorialNat {R : Type*} [CommSemiring R] (q : R) (z m : ℕ) : R :=
  ∏ i ∈ Finset.range m, QAnalogue.qInt q (z - i)

lemma qFallingFactorialNat_def {R : Type*} [CommSemiring R] (q : R) (z m : ℕ) :
    qFallingFactorialNat q z m = ∏ i ∈ Finset.range m, QAnalogue.qInt q (z - i) := rfl

@[simp, grind =]
theorem qFallingFactorialNat_zero_right {R : Type*} [CommSemiring R] (q : R) (z : ℕ) :
    qFallingFactorialNat q z 0 = 1 := by
  simp [qFallingFactorialNat_def]

theorem qFallingFactorialNat_succ_right {R : Type*} [CommSemiring R] (q : R) (z m : ℕ) :
    qFallingFactorialNat q z (m + 1) = qFallingFactorialNat q z m * QAnalogue.qInt q (z - m) := by
  rw [qFallingFactorialNat_def, qFallingFactorialNat_def, Finset.prod_range_succ]

/-- Quotient representation of $[z]_{m, q}$ over a field `K` when `q ≠ 1` and `m ≤ z`
(Equation 2.2):
$[z]_{m, q} = \frac{\prod_{i=0}^{m-1} (1 - q^{z - i})}{(1 - q)^m}$. -/
theorem qFallingFactorialNat_eq_div {K : Type*} [Field K] {q : K} (hq : q ≠ 1) {z m : ℕ}
    (hmz : m ≤ z) :
    qFallingFactorialNat q z m =
      (∏ i ∈ Finset.range m, (1 - q ^ (z - i))) / (1 - q) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmz' : m ≤ z := Nat.le_of_succ_le hmz
    rw [qFallingFactorialNat_succ_right, ih hmz', QCalculus.qInt_eq_one_sub_pow_div hq (z - m),
      Finset.prod_range_succ, pow_succ, div_mul_div_comm]

/-- At `z = m`, the $q$-falling factorial $[m]_{m, q}$ coincides with the $q$-factorial $[m]_q!$. -/
@[simp]
theorem qFallingFactorialNat_self {R : Type*} [CommSemiring R] (q : R) (m : ℕ) :
    qFallingFactorialNat q m m = QAnalogue.qFactorial q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [qFallingFactorialNat_def, ← Finset.prod_range_reflect, QAnalogue.qFactorial_def]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_lt : i < m + 1 := Finset.mem_range.mp hi
    congr 1
    omega

/-- Denominator-cleared $q$-binomial identity $\binom{n}{m}_q [m]_q! = [n]_{m, q}$ for `m ≤ n`
in any commutative semiring `R` (Equation 2.3). -/
theorem qBinom_mul_qFactorial_eq_qFallingFactorialNat {R : Type*} [CommSemiring R]
    (q : R) {n m : ℕ} (hmn : m ≤ n) :
    QAnalogue.qBinom q n m * QAnalogue.qFactorial q m = qFallingFactorialNat q n m := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hmn' : m ≤ n' := by omega
    calc
      QAnalogue.qBinom q (n' + 1) (m + 1) * QAnalogue.qFactorial q (m + 1)
        = (QAnalogue.qBinom q (n' + 1) (m + 1) * QAnalogue.qInt q (m + 1)) *
            QAnalogue.qFactorial q m := by
          rw [QAnalogue.qFactorial_succ]; ring
      _ = QAnalogue.qInt q (n' + 1) * (QAnalogue.qBinom q n' m * QAnalogue.qFactorial q m) := by
          rw [QAnalogue.qBinom_succ_mul_qInt]; ring
      _ = QAnalogue.qInt q (n' + 1) * qFallingFactorialNat q n' m := by
          rw [ih hmn']
      _ = qFallingFactorialNat q (n' + 1) (m + 1) := by
          conv_rhs => rw [qFallingFactorialNat_def, Finset.prod_range_succ']
          rw [Nat.sub_zero, mul_comm, qFallingFactorialNat_def]
          congr 1
          exact Finset.prod_congr rfl fun i _ ↦ by rw [Nat.succ_sub_succ_eq_sub]

/-- $q$-Newton binomial formula (Equation 2.4): in any commutative ring `R`,
$\prod_{i=0}^{n-1} (1 + z q^i) = \sum_{k=0}^n q^{\binom{k}{2}} \binom{n}{k}_q z^k$. -/
theorem prod_one_add_mul_pow_eq_sum_qBinom {R : Type*} [CommRing R] (z q : R) (n : ℕ) :
    (∏ i ∈ Finset.range n, (1 + z * q ^ i)) =
      ∑ k ∈ Finset.range (n + 1), q ^ (k.choose 2) * QAnalogue.qBinom q n k * z ^ k := by
  have hpoch : (∏ i ∈ Finset.range n, (1 + z * q ^ i)) = TauCeti.qPochhammer (-z) q n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, TauCeti.qPochhammer_succ, ih]; ring
  rw [hpoch, QCalculus.qPochhammer_eq_sum_qBinom]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_eq_neg_one_mul z, mul_pow]
  have hsq : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    (-1 : R) ^ k * q ^ k.choose 2 * QAnalogue.qBinom q n k * ((-1 : R) ^ k * z ^ k)
      = ((-1 : R) ^ k * (-1 : R) ^ k) * (q ^ k.choose 2 * QAnalogue.qBinom q n k * z ^ k) := by ring
    _ = q ^ k.choose 2 * QAnalogue.qBinom q n k * z ^ k := by rw [hsq, one_mul]

private lemma eq_replicate_false_of_count_true_eq_zero {w : List Bool} (h : w.count true = 0) :
    w = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons b u ih =>
    cases b
    · have hu : u.count true = 0 := by simpa using h
      rw [List.length_cons, List.replicate_succ, ← ih hu]
    · simp at h

/-- Inversion generating polynomial over binary words of length `n` with `r` occurrences of `true`:
$\sum_{w \in \{0, 1\}^n,\, \#\{1 \in w\} = r} q^{\mathrm{inv}(w)} = \binom{n}{r}_q$. -/
theorem sum_pow_zeroOnePairs_eq_qBinom {R : Type*} [CommSemiring R] (q : R) (n r : ℕ) :
    (∑ w ∈ (allBoolWords n).filter (fun w ↦ w.count true = r), q ^ zeroOnePairs w) =
      QAnalogue.qBinom q n r := by
  induction n generalizing r with
  | zero =>
    rw [allBoolWords_zero]
    cases r
    · have hf : ({[]} : Finset (List Bool)).filter (fun w ↦ w.count true = 0) = {[]} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl; rfl
      rw [hf]; simp
    · rename_i r
      have hf : ({[]} : Finset (List Bool)).filter (fun w ↦ w.count true = r + 1) = ∅ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl; simp
      rw [hf]; simp
  | succ n ih =>
    cases r with
    | zero =>
      have hfilter : (allBoolWords (n + 1)).filter (fun w ↦ w.count true = 0) =
          {List.replicate (n + 1) false} := by
        ext w
        simp only [Finset.mem_filter, mem_allBoolWords_iff, Finset.mem_singleton]
        refine ⟨fun ⟨hlen, hct⟩ ↦ hlen ▸ eq_replicate_false_of_count_true_eq_zero hct, ?_⟩
        rintro rfl
        simp [List.count_replicate]
      rw [hfilter, Finset.sum_singleton, zeroOnePairs_replicate, pow_zero,
        QAnalogue.qBinom_zero_right]
    | succ r =>
      let S₀ := ((allBoolWords n).filter (fun w ↦ w.count true = r + 1)).image (false :: ·)
      let S₁ := ((allBoolWords n).filter (fun w ↦ w.count true = r)).image (true :: ·)
      have hpart : (allBoolWords (n + 1)).filter (fun w ↦ w.count true = r + 1) = S₀ ∪ S₁ := by
        ext w
        simp only [Finset.mem_filter, mem_allBoolWords_iff, S₀, S₁, Finset.mem_union,
          Finset.mem_image]
        constructor
        · rintro ⟨hlen, hct⟩
          cases w with
          | nil => simp at hlen
          | cons b u =>
            cases b
            · left
              exact ⟨u, ⟨by simp at hlen; omega, by simpa using hct⟩, rfl⟩
            · right
              exact ⟨u, ⟨by simp at hlen; omega, by simp at hct; omega⟩, rfl⟩
        · rintro (⟨u, ⟨hlen, hct⟩, rfl⟩ | ⟨u, ⟨hlen, hct⟩, rfl⟩) <;> simp [hlen, hct]
      have hdisj : Disjoint S₀ S₁ := by
        refine Finset.disjoint_left.mpr fun w hw0 hw1 ↦ ?_
        rcases Finset.mem_image.mp hw0 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hw1 with ⟨_, _, h⟩
        cases h
      have hinj0 : Set.InjOn (false :: ·)
          (((allBoolWords n).filter (fun w ↦ w.count true = r + 1)) : Set (List Bool)) :=
        fun _ _ _ _ h ↦ List.cons.inj h |>.2
      have hinj1 : Set.InjOn (true :: ·)
          (((allBoolWords n).filter (fun w ↦ w.count true = r)) : Set (List Bool)) :=
        fun _ _ _ _ h ↦ List.cons.inj h |>.2
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj0, Finset.sum_image hinj1]
      have hsum0 :
          (∑ u ∈ (allBoolWords n).filter (fun w ↦ w.count true = r + 1),
            q ^ zeroOnePairs (false :: u)) =
          q ^ (r + 1) * QAnalogue.qBinom q n (r + 1) := by
        rw [← ih (r + 1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hct : u.count true = r + 1 := (Finset.mem_filter.mp hu).2
        rw [zeroOnePairs_cons_false, hct, pow_add]
      have hsum1 :
          (∑ u ∈ (allBoolWords n).filter (fun w ↦ w.count true = r),
            q ^ zeroOnePairs (true :: u)) =
          QAnalogue.qBinom q n r := by
        rw [← ih r]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [zeroOnePairs_cons_true]
      rw [hsum0, hsum1, QAnalogue.qBinom_succ_succ]

/-- Equation (2.5): probability mass function of the $q$-binomial
distribution for the total number of successes `successCount n` in `n` $q$-binary trials:
for $0 \le q \le 1$, $0 \le \theta \le 1$, and $r \le n$,
$P_{q,\theta}(Z_n = r) = \binom{n}{r}_q \theta^r \prod_{i=0}^{n - r - 1} (1 - \theta q^i)$. -/
theorem qBinaryMeasure_real_successCount_eq {q θ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {n r : ℕ} (hr : r ≤ n) :
    (qBinaryMeasure q θ).real {ω | successCount n ω = r} =
      QAnalogue.qBinom q n r * θ ^ r *
        ∏ i ∈ Finset.range (n - r), (1 - θ * q ^ i) := by
  let S := (allBoolWords n).filter (fun w ↦ w.count true = r)
  have hset : {ω : ℕ → Bool | successCount n ω = r} = {ω | prefixWords n ω ∈ S} := by
    ext ω
    simp [S, successCount_def, mem_allBoolWords_iff]
  have hS : ∀ w ∈ S, w.length = n ∧ w.count false = n - r := by
    intro w hw
    simp only [S, Finset.mem_filter, mem_allBoolWords_iff] at hw
    have hsum := count_true_add_count_false w
    exact ⟨hw.1, by omega⟩
  rw [hset,
    qBinaryMeasure_real_prefixWords_mem_of_count_false hq0 hq1 hθ0 hθ1 (Nat.sub_le n r) S hS,
    Nat.sub_sub_self hr, sum_pow_zeroOnePairs_eq_qBinom]
  ring

/-- Classical specialization at $q = 1$ of the $q$-binomial distribution (Equation 2.6):
$P_{1,\theta}(Z_n = r) = \binom{n}{r} \theta^r (1 - \theta)^{n - r}$. -/
theorem qBinaryMeasure_one_real_successCount_eq {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {n r : ℕ} (hr : r ≤ n) :
    (qBinaryMeasure 1 θ).real {ω | successCount n ω = r} =
      (n.choose r : ℝ) * θ ^ r * (1 - θ) ^ (n - r) := by
  rw [qBinaryMeasure_real_successCount_eq zero_le_one le_rfl hθ0 hθ1 hr]
  simp

/-- Convergence as $q \to 1^-$ of the $q$-binomial distribution to the classical binomial
distribution (Equation 2.6). -/
theorem tendsto_qBinaryMeasure_real_successCount_nhdsLT_one {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {n r : ℕ} (hr : r ≤ n) :
    Tendsto (fun q : ℝ ↦ (qBinaryMeasure q θ).real {ω | successCount n ω = r})
      (𝓝[<] 1) (𝓝 ((n.choose r : ℝ) * θ ^ r * (1 - θ) ^ (n - r))) := by
  let S := (allBoolWords n).filter (fun w ↦ w.count true = r)
  have hset : {ω : ℕ → Bool | successCount n ω = r} = {ω | prefixWords n ω ∈ S} := by
    ext ω
    simp [S, successCount_def, mem_allBoolWords_iff]
  simpa only [← hset, qBinaryMeasure_one_real_successCount_eq hθ0 hθ1 hr] using
    tendsto_qBinaryMeasure_real_prefixWords_mem_nhdsLT_one hθ0 hθ1 n S
      fun w hw ↦ (mem_allBoolWords_iff.mp (Finset.mem_of_mem_filter w hw))

end QBinomialDist

end Papers.arxiv_2206_13053


