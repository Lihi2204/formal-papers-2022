module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Taylor Jones, "Box-counting
   dimension and differentiability of box-like statistically self-affine functions",
   arXiv:2208.00035v1, https://arxiv.org/abs/2208.00035v1, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126909. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2208_00035.Symbolic

import Mathlib.Probability.StrongLaw

/-!
# Normal Numbers with Respect to a Unit Partition

Given a partition $0 = b_0 < b_1 < \dots < b_m = 1$ of $[0, 1]$ into $m \ge 2$ subintervals of
lengths $\vec{p} = (l_0, \dots, l_{m-1})$ (`Papers.«arxiv-2208.00035».UnitPartition`), this
module establishes the probabilistic law of greedy digit codings under Lebesgue probability measure
$\lambda$ on $[0, 1]$ and the combinatorial-analytic properties of $\vec{p}$-normal numbers:
* cylinder law $\lambda(\{x \mid \omega(x)|_{|w|} = w\}) = l_w$ and i.i.d. categorical law of the
  greedy digits $k \mapsto \omega(x)_k$ under `unitLebesgue`;
* digit counts $C_n^{(i)}(x)$ (`UnitPartition.digitCount`), $\vec{p}$-normality
  (`UnitPartition.IsNormal`), full Lebesgue measure, and strict interior containment
  $b_{\omega(x)|_n} < x < b_{(\omega(x)|_n)'}$;
* next occurrence $M_n(x) = \inf \{k > n \mid \omega(x)_k = \omega(x)_n\}$
  (`UnitPartition.nextSameDigit`) and sublinear gap $M_n(x) = n + o(n)$;
* maximal common basic-interval depth $n(\delta)$ (`UnitPartition.commonIntervalDepth`), the bounds
  $L^{M_{n(\delta)} + 1 - n(\delta)} l_{\omega|_{n(\delta)}} \le |\delta| \le
  l_{\omega|_{n(\delta)}}$, and $(l_{\omega|_{n(\delta)}} / |\delta|)^{1 / n(\delta)} \to 1$.

## Main declarations

* `Papers.«arxiv-2208.00035».unitLebesgue`,
  `Papers.«arxiv-2208.00035».UnitPartition.unitLebesgue_infPrefix_digitCode_eq`,
  `Papers.«arxiv-2208.00035».UnitPartition.identDistrib_digitCode`,
  `Papers.«arxiv-2208.00035».UnitPartition.iIndepFun_digitCode`: Lebesgue probability
  measure on $[0, 1]$, cylinder law, and i.i.d. digit coordinates.
* `Papers.«arxiv-2208.00035».UnitPartition.digitCount`,
  `Papers.«arxiv-2208.00035».UnitPartition.IsNormal`,
  `Papers.«arxiv-2208.00035».UnitPartition.ae_isNormal`,
  `Papers.«arxiv-2208.00035».UnitPartition.unitLebesgue_isNormal`,
  `Papers.«arxiv-2208.00035».UnitPartition.volume_Icc_inter_isNormal`: digit counts,
  $\vec{p}$-normality, and full Lebesgue measure.
* `Papers.«arxiv-2208.00035».UnitPartition.nextSameDigit`,
  `Papers.«arxiv-2208.00035».UnitPartition.tendsto_nextSameDigit_div`,
  `Papers.«arxiv-2208.00035».UnitPartition.isLittleO_nextSameDigit_sub`: next occurrence
  $M_n(x)$ and $M_n(x) = n + o(n)$.
* `Papers.«arxiv-2208.00035».UnitPartition.commonIntervalDepth`,
  `Papers.«arxiv-2208.00035».UnitPartition.minLen_pow_mul_wordLen_le_abs`,
  `Papers.«arxiv-2208.00035».UnitPartition.tendsto_log_wordLen_div_abs_div`,
  `Papers.«arxiv-2208.00035».UnitPartition.tendsto_wordLen_div_abs_rpow`: common basic
  interval depth $n(\delta)$ and length-to-increment asymptotics.

## Source correspondence

* `random-self-affine-functions.tex`:
  - `\label{eq:p-normal}`: `UnitPartition.digitCount`, `UnitPartition.IsNormal`.
  - `\label{lem:almost-all-normal}`: `unitLebesgue`, `UnitPartition.iIndepFun_digitCode`,
    `UnitPartition.ae_isNormal`, `UnitPartition.unitLebesgue_isNormal`,
    `UnitPartition.volume_Icc_inter_isNormal`.
  - `\label{lax lemma}`: `UnitPartition.nextSameDigit`,
    `UnitPartition.digitCount_nextSameDigit_add_one`,
    `UnitPartition.tendsto_nextSameDigit_div`, `UnitPartition.isLittleO_nextSameDigit_sub`.
  - `\label{p normal}`, `\label{eq:technical-inequalities}`: `UnitPartition.commonIntervalDepth`,
    `UnitPartition.tendsto_commonIntervalDepth_atTop`,
    `UnitPartition.minLen_pow_mul_wordLen_le_abs`,
    `UnitPartition.abs_le_wordLen_commonIntervalDepth`,
    `UnitPartition.tendsto_log_wordLen_div_abs_div`,
    `UnitPartition.tendsto_wordLen_div_abs_rpow`.

## Formalization notes

* `digitCode` is 0-based, so $M_{n(\delta)+1} - n(\delta)$ is `P.nextSameDigit x n + 1 - n`.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2208_00035

open ProbabilityTheory

/-! ### Lebesgue probability measure on $[0, 1]$ -/

/-- Lebesgue probability measure $\lambda$ on $[0, 1]$, realized on $\mathbb{R}$ by restricting
one-dimensional Lebesgue volume to $[0, 1]$. -/
noncomputable def unitLebesgue : Measure ℝ := Measure.restrict volume (Icc 0 1)

theorem unitLebesgue_def : unitLebesgue = Measure.restrict volume (Icc 0 1) := rfl

/-- Restricted Lebesgue measure on $[0, 1]$ coincides with restriction to $[0, 1)$ since $\{1\}$ is
a Lebesgue null set. -/
theorem unitLebesgue_eq_restrict_Ico : unitLebesgue = Measure.restrict volume (Ico 0 1) := by
  rw [unitLebesgue_def, ← restrict_Ico_eq_restrict_Icc]

/-- Restricted Lebesgue volume on $[0, 1]$ is a probability measure. -/
instance instIsProbabilityMeasureUnitLebesgue : IsProbabilityMeasure unitLebesgue where
  measure_univ := by
    rw [unitLebesgue_def, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num

/-- Restricted Lebesgue volume on $[0, 1]$ assigns measure zero to singletons. -/
instance instNullSingletonClassUnitLebesgue : NullSingletonClass unitLebesgue := by
  rw [unitLebesgue_def]
  infer_instance

/-- Every singleton has `unitLebesgue` measure zero. -/
theorem unitLebesgue_singleton_eq_zero (x : ℝ) : unitLebesgue {x} = 0 :=
  measure_singleton x

/-- Real-valued `unitLebesgue` measure of a half-open subinterval $[a, b) \subseteq [0, 1]$. -/
theorem unitLebesgue_real_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitLebesgue.real (Ico a b) = b - a := by
  rw [unitLebesgue_def, measureReal_restrict_apply measurableSet_Ico,
    inter_eq_left.mpr (Ico_subset_Icc_self.trans (Icc_subset_Icc ha hb)),
    Real.volume_real_Ico_of_le hab]

/-- `unitLebesgue` measure of a half-open subinterval $[a, b) \subseteq [0, 1]$. -/
theorem unitLebesgue_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitLebesgue (Ico a b) = ENNReal.ofReal (b - a) := by
  rw [← ofReal_measureReal (measure_ne_top unitLebesgue _), unitLebesgue_real_Ico ha hab hb]

/-- Real-valued `unitLebesgue` measure of a closed subinterval $[a, b] \subseteq [0, 1]$. -/
theorem unitLebesgue_real_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitLebesgue.real (Icc a b) = b - a := by
  rw [unitLebesgue_def, measureReal_restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc ha hb), Real.volume_real_Icc_of_le hab]

/-- `unitLebesgue` measure of a closed subinterval $[a, b] \subseteq [0, 1]$. -/
theorem unitLebesgue_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitLebesgue (Icc a b) = ENNReal.ofReal (b - a) := by
  rw [← ofReal_measureReal (measure_ne_top unitLebesgue _), unitLebesgue_real_Icc ha hab hb]

namespace UnitPartition

/-! ### Cylinder measure and i.i.d. digit law under `unitLebesgue` -/

section DigitLaw

variable {m : ℕ} (P : UnitPartition m)

/-- Under `unitLebesgue`, the cylinder event $\{x \mid \omega(x)|_{|w|} = w\}$ has probability
$l_w$. -/
theorem unitLebesgue_infPrefix_digitCode_eq (w : List (Fin m)) :
    unitLebesgue {x | infPrefix (P.digitCode x) w.length = w} = ENNReal.ofReal (P.wordLen w) := by
  rw [unitLebesgue_eq_restrict_Ico, Measure.restrict_apply' measurableSet_Ico, inter_comm]
  change volume {x : ℝ | x ∈ Ico 0 1 ∧ infPrefix (P.digitCode x) w.length = w} = _
  rw [P.setOf_mem_Ico_and_infPrefix_digitCode_eq (mem_wordsOfLength.mpr rfl), Real.volume_Ico,
    P.wordRightPt_sub_wordLeftPt]

/-- Under `unitLebesgue`, each digit $\omega(x)_k$ takes value $i \in \mathrm{Fin}\, m$ with
probability $l_i$. -/
theorem unitLebesgue_digitCode_eq (k : ℕ) (i : Fin m) :
    unitLebesgue {x | P.digitCode x k = i} = ENNReal.ofReal (P.len i) := by
  rw [unitLebesgue_eq_restrict_Ico, Measure.restrict_apply' measurableSet_Ico, inter_comm]
  change volume {x : ℝ | x ∈ Ico 0 1 ∧ P.digitCode x k = i} = _
  rw [P.setOf_mem_Ico_and_digitCode_eq k i, measure_biUnion_finset]
  · have hterm : ∀ w ∈ wordsOfLength m k,
        volume (Ico (P.wordLeftPt (w ++ [i])) (P.wordRightPt (w ++ [i]))) =
          ENNReal.ofReal (P.wordLen w) * ENNReal.ofReal (P.len i) := fun w _ ↦ by
      rw [Real.volume_Ico, P.wordRightPt_sub_wordLeftPt, P.wordLen_append, P.wordLen_singleton,
        ENNReal.ofReal_mul (P.wordLen_nonneg w)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ P.wordLen_nonneg w, P.sum_wordsOfLength_wordLen,
      ENNReal.ofReal_one, one_mul]
  · intro u hu v hv huv
    refine P.disjoint_wordIco_of_mem_wordsOfLength (n := k + 1)
      (mem_wordsOfLength.mpr (by simp [mem_wordsOfLength.mp hu]))
      (mem_wordsOfLength.mpr (by simp [mem_wordsOfLength.mp hv]))
      fun heq ↦ huv (List.append_inj_left' heq rfl)
  · exact fun _ _ ↦ measurableSet_Ico

private lemma unitLebesgue_preimage_digitCode (k : ℕ) (A : Set (Fin m)) [DecidablePred (· ∈ A)] :
    unitLebesgue ((fun x ↦ P.digitCode x k) ⁻¹' A) =
      ∑ i ∈ Finset.univ.filter (· ∈ A), ENNReal.ofReal (P.len i) := by
  have hpre : (fun x ↦ P.digitCode x k) ⁻¹' A =
      ⋃ i ∈ Finset.univ.filter (· ∈ A), {x | P.digitCode x k = i} := by ext x; simp
  rw [hpre, measure_biUnion_finset]
  · exact Finset.sum_congr rfl fun i _ ↦ P.unitLebesgue_digitCode_eq k i
  · intro i _ j _ hij
    simp only [Function.onFun, Set.disjoint_left]
    exact fun _ hxi hxj ↦ hij (hxi.symm.trans hxj)
  · exact fun i _ ↦ P.measurable_digitCode k (MeasurableSet.singleton i)

private lemma wordLen_ofFn {N : ℕ} (f : Fin N → Fin m) :
    P.wordLen (List.ofFn f) = ∏ k : Fin N, P.len (f k) := by
  rw [P.wordLen_def, List.map_ofFn, List.prod_ofFn]; rfl

/-- Every digit coordinate $x \mapsto \omega(x)_k$ has the same distribution as $\omega(x)_0$ under
`unitLebesgue`. -/
theorem identDistrib_digitCode (k : ℕ) :
    IdentDistrib (fun x ↦ P.digitCode x k) (fun x ↦ P.digitCode x 0) unitLebesgue unitLebesgue where
  aemeasurable_fst := (P.measurable_digitCode k).aemeasurable
  aemeasurable_snd := (P.measurable_digitCode 0).aemeasurable
  map_eq := Measure.ext_of_singleton fun i ↦ by
    rw [Measure.map_apply (P.measurable_digitCode k) (MeasurableSet.singleton i),
      Measure.map_apply (P.measurable_digitCode 0) (MeasurableSet.singleton i)]
    exact (P.unitLebesgue_digitCode_eq k i).trans (P.unitLebesgue_digitCode_eq 0 i).symm

/-- Under `unitLebesgue`, the greedy digit coordinates $(x \mapsto \omega(x)_k)_{k \in \mathbb{N}}$
are mutually independent. -/
theorem iIndepFun_digitCode : iIndepFun (fun k (x : ℝ) ↦ P.digitCode x k) unitLebesgue := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  let N : ℕ := S.sup id + 1
  have hSN : ∀ k ∈ S, k < N := fun k hk ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  let T : Fin N → Finset (Fin m) := fun k ↦
    if k.1 ∈ S then Finset.univ.filter (· ∈ sets k.1) else Finset.univ
  have hdecomp : (⋂ k ∈ S, (fun x ↦ P.digitCode x k) ⁻¹' sets k) ∩ Ico 0 1 =
      ⋃ f ∈ Fintype.piFinset T, Ico (P.wordLeftPt (List.ofFn f)) (P.wordRightPt (List.ofFn f)) := by
    ext x
    simp only [mem_inter_iff, mem_iInter, mem_preimage, mem_iUnion, exists_prop,
      Fintype.mem_piFinset]
    constructor
    · rintro ⟨hxS, hxIco⟩
      refine ⟨fun k ↦ P.digitCode x k.1, fun k ↦ ?_, ?_⟩
      · dsimp only [T]
        split_ifs with hk
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS k.1 hk⟩
        · exact Finset.mem_univ _
      · exact (P.infPrefix_digitCode_eq_iff_of_length hxIco List.length_ofFn).mp
          (infPrefix_def (P.digitCode x) N)
    · rintro ⟨f, hfT, hxf⟩
      have hxIco : x ∈ Ico 0 1 := ⟨(P.wordLeftPt_nonneg _).trans hxf.1,
        hxf.2.trans_le (P.wordRightPt_le_one _)⟩
      have hpref : infPrefix (P.digitCode x) N = List.ofFn f :=
        (P.infPrefix_digitCode_eq_iff_of_length hxIco List.length_ofFn).mpr hxf
      have hfun : (fun k : Fin N ↦ P.digitCode x k.1) = f :=
        List.ofFn_injective ((infPrefix_def (P.digitCode x) N).symm.trans hpref)
      refine ⟨fun k hk ↦ ?_, hxIco⟩
      have hkT := hfT ⟨k, hSN k hk⟩
      simp only [T, hk, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hkT
      exact congrFun hfun ⟨k, hSN k hk⟩ ▸ hkT
  have hlhs : unitLebesgue (⋂ k ∈ S, (fun x ↦ P.digitCode x k) ⁻¹' sets k) =
      volume ((⋂ k ∈ S, (fun x ↦ P.digitCode x k) ⁻¹' sets k) ∩ Ico 0 1) := by
    rw [unitLebesgue_eq_restrict_Ico, Measure.restrict_apply' measurableSet_Ico]
  rw [hlhs, hdecomp, measure_biUnion_finset]
  · have hsum : (∑ f ∈ Fintype.piFinset T,
        volume (Ico (P.wordLeftPt (List.ofFn f)) (P.wordRightPt (List.ofFn f)))) =
        ∏ k : Fin N, ∑ i ∈ T k, ENNReal.ofReal (P.len i) := by
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Real.volume_Ico, P.wordRightPt_sub_wordLeftPt, P.wordLen_ofFn f,
        ENNReal.ofReal_prod_of_nonneg fun k _ ↦ P.len_nonneg (f k)]
    let g : ℕ → ℝ≥0∞ := fun k ↦
      ∑ i ∈ (if k ∈ S then Finset.univ.filter (· ∈ sets k) else Finset.univ),
        ENNReal.ofReal (P.len i)
    have hfactor : ∀ k ∈ Finset.range N,
        g k = if k ∈ S then unitLebesgue ((fun x ↦ P.digitCode x k) ⁻¹' sets k) else 1 := by
      intro k _
      dsimp only [g]
      split_ifs with hk
      · exact (P.unitLebesgue_preimage_digitCode k (sets k)).symm
      · rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ P.len_nonneg i, P.sum_len, ENNReal.ofReal_one]
    have hsub : S ⊆ Finset.range N := fun k hk ↦ Finset.mem_range.mpr (hSN k hk)
    rw [hsum, show (∏ k : Fin N, ∑ i ∈ T k, ENNReal.ofReal (P.len i)) =
      ∏ k ∈ Finset.range N, g k from Fin.prod_univ_eq_prod_range g N,
      Finset.prod_congr rfl hfactor, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hsub]
  · exact fun f _ g _ hfg ↦ P.disjoint_wordIco_of_mem_wordsOfLength (n := N)
      (mem_wordsOfLength.mpr List.length_ofFn) (mem_wordsOfLength.mpr List.length_ofFn)
      (List.ofFn_injective.ne hfg)
  · exact fun _ _ ↦ measurableSet_Ico

end DigitLaw

/-! ### Digit occurrence counts, $\vec{p}$-normality, and full Lebesgue measure -/

section Normality

variable {m : ℕ}

/-- Number $C_n^{(i)}(x) = \#\{0 \le k < n \mid \omega(x)_k = i\}$ of occurrences of digit $i$
among the first $n$ digits of the greedy coding $\omega(x)$. -/
noncomputable def digitCount (P : UnitPartition m) (x : ℝ) (i : Fin m) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun k ↦ P.digitCode x k = i).card

/-- A point $x \in [0, 1]$ is $\vec{p}$-normal with respect to a unit partition $P$ if every digit
$i \in \mathrm{Fin}\, m$ appears in $\omega(x)$ with limiting frequency $l_i$:
$\lim_{n \to \infty} C_n^{(i)}(x) / n = l_i$. -/
def IsNormal (P : UnitPartition m) (x : ℝ) : Prop :=
  x ∈ Icc 0 1 ∧
    ∀ i : Fin m,
      Tendsto (fun n : ℕ ↦ (P.digitCount x i n : ℝ) / (n : ℝ)) atTop (𝓝 (P.len i))

variable (P : UnitPartition m)

theorem digitCount_def (x : ℝ) (i : Fin m) (n : ℕ) :
    P.digitCount x i n = ((Finset.range n).filter fun k ↦ P.digitCode x k = i).card := rfl

@[simp, grind =]
theorem digitCount_zero (x : ℝ) (i : Fin m) : P.digitCount x i 0 = 0 := by simp [digitCount]

/-- One-step recurrence $C_{n+1}^{(i)}(x) = C_n^{(i)}(x) + \mathbf{1}_{\omega(x)_n = i}$. -/
theorem digitCount_succ (x : ℝ) (i : Fin m) (n : ℕ) :
    P.digitCount x i (n + 1) = P.digitCount x i n + if P.digitCode x n = i then 1 else 0 := by
  rw [digitCount_def, digitCount_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

/-- Monotonicity of $n \mapsto C_n^{(i)}(x)$. -/
theorem digitCount_mono (x : ℝ) (i : Fin m) : Monotone (P.digitCount x i) :=
  fun _ _ h ↦ Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- Sum-of-indicators representation of $C_n^{(i)}(x)$ in $\mathbb{R}$. -/
theorem digitCount_eq_sum_indicator (x : ℝ) (i : Fin m) (n : ℕ) :
    (P.digitCount x i n : ℝ) =
      ∑ k ∈ Finset.range n, if P.digitCode x k = i then (1 : ℝ) else 0 := by
  rw [digitCount_def, Finset.card_filter]; push_cast; rfl

/-- At level $n$, no single digit occurs more than $n$ times. -/
theorem digitCount_le (x : ℝ) (i : Fin m) (n : ℕ) : P.digitCount x i n ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

@[simp]
theorem sum_digitCount (x : ℝ) (n : ℕ) : ∑ i : Fin m, P.digitCount x i n = n := by
  simp only [digitCount_def]
  simpa using (Finset.card_eq_sum_card_fiberwise (s := Finset.range n) (t := Finset.univ)
    (f := P.digitCode x) fun _ _ ↦ Finset.mem_univ _).symm

/-- Grouping a level-$n$ sum along the digits $\omega(x)_k$ weights each value $f(i)$ by
$C_n^{(i)}(x)$. -/
theorem sum_range_digitCode {β : Type*} [AddCommMonoid β] (x : ℝ) (n : ℕ) (f : Fin m → β) :
    ∑ k ∈ Finset.range n, f (P.digitCode x k) = ∑ i : Fin m, P.digitCount x i n • f i := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := P.digitCode x)
    fun _ _ ↦ Finset.mem_univ _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl fun k hk ↦ congrArg f (Finset.mem_filter.mp hk).2,
    Finset.sum_const, ← digitCount_def]

/-- Product decomposition $l_{\omega(x)|_n} = \prod_i l_i^{C_n^{(i)}(x)}$ of the basic-interval
length at level $n$. -/
theorem wordLen_infPrefix_eq_prod_pow_digitCount (x : ℝ) (n : ℕ) :
    P.wordLen (infPrefix (P.digitCode x) n) = ∏ i : Fin m, P.len i ^ P.digitCount x i n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [infPrefix_succ, P.wordLen_append, P.wordLen_singleton, ih]
    have hstep : ∀ i : Fin m, P.len i ^ P.digitCount x i (n + 1) =
        P.len i ^ P.digitCount x i n * if P.digitCode x n = i then P.len i else 1 := fun i ↦ by
      rw [P.digitCount_succ]
      split_ifs
      · exact pow_succ _ _
      · rw [add_zero, mul_one]
    simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]

theorem isNormal_def (x : ℝ) :
    P.IsNormal x = (x ∈ Icc 0 1 ∧ ∀ i : Fin m,
      Tendsto (fun n : ℕ ↦ (P.digitCount x i n : ℝ) / (n : ℝ)) atTop (𝓝 (P.len i))) := rfl

@[simp, grind =]
theorem isNormal_iff {x : ℝ} :
    P.IsNormal x ↔ x ∈ Icc 0 1 ∧ ∀ i : Fin m,
      Tendsto (fun n : ℕ ↦ (P.digitCount x i n : ℝ) / (n : ℝ)) atTop (𝓝 (P.len i)) := Iff.rfl

/-- Every $\vec{p}$-normal number lies in $[0, 1]$. -/
theorem IsNormal.mem_Icc {P : UnitPartition m} {x : ℝ} (hx : P.IsNormal x) : x ∈ Icc 0 1 := hx.1

/-- Limiting digit frequency of a $\vec{p}$-normal number. -/
theorem IsNormal.tendsto_digitCount_div {P : UnitPartition m} {x : ℝ} (hx : P.IsNormal x)
    (i : Fin m) :
    Tendsto (fun n : ℕ ↦ (P.digitCount x i n : ℝ) / (n : ℝ)) atTop (𝓝 (P.len i)) := hx.2 i

/-- Almost every point with respect to `unitLebesgue` is $\vec{p}$-normal. -/
theorem ae_isNormal : ∀ᵐ x ∂unitLebesgue, P.IsNormal x := by
  have hfreq : ∀ i : Fin m, ∀ᵐ x ∂unitLebesgue,
      Tendsto (fun n : ℕ ↦ (P.digitCount x i n : ℝ) / (n : ℝ)) atTop (𝓝 (P.len i)) := by
    intro i
    let φ : Fin m → ℝ := fun d ↦ if d = i then 1 else 0
    have hφ : Measurable φ := measurable_of_countable φ
    let X : ℕ → ℝ → ℝ := fun k x ↦ φ (P.digitCode x k)
    have hindep : Pairwise (Function.onFun (· ⟂ᵢ[unitLebesgue] ·) X) :=
      fun j k hjk ↦ (P.iIndepFun_digitCode.comp (fun _ ↦ φ) fun _ ↦ hφ).indepFun hjk
    have hident : ∀ k : ℕ, IdentDistrib (X k) (X 0) unitLebesgue unitLebesgue :=
      fun k ↦ (P.identDistrib_digitCode k).comp hφ
    have hX0_eq : X 0 = ({x : ℝ | P.digitCode x 0 = i}).indicator 1 := by
      ext x
      by_cases h : P.digitCode x 0 = i <;>
        simp only [X, φ, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, h, ↓reduceIte]
    have hmeas0 : MeasurableSet {x : ℝ | P.digitCode x 0 = i} :=
      P.measurable_digitCode 0 (MeasurableSet.singleton i)
    have hint : Integrable (X 0) unitLebesgue :=
      hX0_eq ▸ (integrable_const (1 : ℝ)).indicator hmeas0
    have hexp : ∫ x, X 0 x ∂unitLebesgue = P.len i := by
      rw [hX0_eq, integral_indicator_one hmeas0, measureReal_def, P.unitLebesgue_digitCode_eq 0 i,
        ENNReal.toReal_ofReal (P.len_nonneg i)]
    filter_upwards [ProbabilityTheory.strong_law_ae_real X hint hindep hident] with x hx
    simpa only [X, φ, ← P.digitCount_eq_sum_indicator x i, hexp] using hx
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_all_iff.mpr hfreq] with x hxIcc hx_lim
  exact ⟨hxIcc, hx_lim⟩

/-- The set of $\vec{p}$-normal numbers has `unitLebesgue` probability $1$. -/
theorem unitLebesgue_isNormal : unitLebesgue {x | P.IsNormal x} = 1 := by
  refine le_antisymm prob_le_one ?_
  have hcompl : unitLebesgue {x | P.IsNormal x}ᶜ = 0 := mem_ae_iff.mp P.ae_isNormal
  calc (1 : ℝ≥0∞) = unitLebesgue ({x | P.IsNormal x} ∪ {x | P.IsNormal x}ᶜ) := by
        rw [union_compl_self, measure_univ]
    _ ≤ unitLebesgue {x | P.IsNormal x} + unitLebesgue {x | P.IsNormal x}ᶜ := measure_union_le _ _
    _ = unitLebesgue {x | P.IsNormal x} := by rw [hcompl, add_zero]

/-- The set of $\vec{p}$-normal numbers in $[0, 1]$ has Lebesgue volume $1$. -/
theorem volume_Icc_inter_isNormal : volume (Icc 0 1 ∩ {x | P.IsNormal x}) = 1 := by
  rw [inter_comm, ← Measure.restrict_apply' measurableSet_Icc, ← unitLebesgue_def,
    P.unitLebesgue_isNormal]

/-- Every unit partition admits at least one $\vec{p}$-normal point in $[0, 1]$. -/
theorem exists_isNormal : ∃ x : ℝ, P.IsNormal x := P.ae_isNormal.exists

private lemma digitCount_eq_of_forall_ne {x : ℝ} {i : Fin m} {a b : ℕ} (hab : a ≤ b)
    (hne : ∀ k, a ≤ k → k < b → P.digitCode x k ≠ i) :
    P.digitCount x i b = P.digitCount x i a := by
  rw [digitCount_def, digitCount_def]
  congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨hkb, hki⟩ ↦ ⟨?_, hki⟩, fun ⟨hka, hki⟩ ↦ ⟨lt_of_lt_of_le hka hab, hki⟩⟩
  by_contra! hle
  exact hne k hle hkb hki

/-- For a $\vec{p}$-normal number $x$, the occurrence count $C_n^{(i)}(x)$ of every digit $i$
tends to $\infty$ as $n \to \infty$. -/
theorem tendsto_digitCount_atTop {x : ℝ} (hx : P.IsNormal x) (i : Fin m) :
    Tendsto (P.digitCount x i) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  have hpos : 0 < P.len i / 2 := half_pos (P.len_pos i)
  have hfreq :=
    (hx.tendsto_digitCount_div i).eventually (Ioi_mem_nhds (half_lt_self (P.len_pos i)))
  have hgrow := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((b : ℝ) / (P.len i / 2)))
  filter_upwards [hfreq, hgrow, eventually_ge_atTop 1] with n hn_div hn_ge hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hle_real : (b : ℝ) ≤ (P.digitCount x i n : ℝ) := by
    calc (b : ℝ) ≤ (P.len i / 2) * (n : ℝ) := by
          rw [mul_comm]; exact (div_le_iff₀ hpos).mp hn_ge
      _ ≤ (P.digitCount x i n : ℝ) := ((lt_div_iff₀ hn_pos).mp hn_div).le
  exact Nat.cast_le.mp hle_real

/-- In the greedy coding of a $\vec{p}$-normal number, every digit $i \in \mathrm{Fin}\, m$ appears
infinitely often. -/
theorem frequently_digitCode_eq {x : ℝ} (hx : P.IsNormal x) (i : Fin m) :
    ∃ᶠ k in atTop, P.digitCode x k = i := by
  by_contra hnot
  rw [Filter.not_frequently, Filter.eventually_atTop] at hnot
  obtain ⟨N, hN⟩ := hnot
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp
    (P.tendsto_digitCount_atTop hx i) (P.digitCount x i N + 1)).and (eventually_ge_atTop N))
  obtain ⟨hgt, hnN⟩ := hn n le_rfl
  have heq := P.digitCount_eq_of_forall_ne hnN fun k hNk _ ↦ hN k hNk
  linarith [hgt, heq]

/-- No $\vec{p}$-normal number equals $1$. -/
theorem ne_one_of_isNormal {x : ℝ} (hx : P.IsNormal x) : x ≠ 1 := by
  rintro rfl
  obtain ⟨k, _, hk⟩ := Filter.frequently_atTop.mp (P.frequently_digitCode_eq hx ⟨0, P.pos⟩) 0
  rw [P.digitCode_one, Fin.mk.injEq] at hk
  have hm : 2 ≤ m := P.two_le
  omega

/-- No $\vec{p}$-normal number coincides with a basic-interval left endpoint $b_w$. -/
theorem ne_wordLeftPt_of_isNormal {x : ℝ} (hx : P.IsNormal x) (w : List (Fin m)) :
    x ≠ P.wordLeftPt w := by
  rintro rfl
  obtain ⟨k, hk, hcode⟩ :=
    Filter.frequently_atTop.mp (P.frequently_digitCode_eq hx ⟨1, P.one_lt⟩) w.length
  rw [P.digitCode_wordLeftPt_eq_zero_mk w hk, Fin.mk.injEq] at hcode
  omega

/-- Every $\vec{p}$-normal number lies strictly inside $(0, 1)$. -/
theorem mem_Ioo_of_isNormal {x : ℝ} (hx : P.IsNormal x) : x ∈ Ioo 0 1 := by
  have hx0 : x ≠ 0 := by simpa using P.ne_wordLeftPt_of_isNormal hx []
  exact ⟨lt_of_le_of_ne hx.mem_Icc.1 hx0.symm,
    lt_of_le_of_ne hx.mem_Icc.2 (P.ne_one_of_isNormal hx)⟩

/-- Every $\vec{p}$-normal number lies strictly to the right of $b_{\omega(x)|_n}$ for all $n$. -/
theorem wordLeftPt_lt_of_isNormal {x : ℝ} (hx : P.IsNormal x) (n : ℕ) :
    P.wordLeftPt (infPrefix (P.digitCode x) n) < x :=
  lt_of_le_of_ne (P.mem_wordIcc_infPrefix hx.mem_Icc n).1
    (P.ne_wordLeftPt_of_isNormal hx _).symm

/-- Every $\vec{p}$-normal number lies strictly to the left of $b_{(\omega(x)|_n)'}$ for all $n$. -/
theorem lt_wordRightPt_of_isNormal {x : ℝ} (hx : P.IsNormal x) (n : ℕ) :
    x < P.wordRightPt (infPrefix (P.digitCode x) n) := by
  have hxIco : x ∈ Ico 0 1 := Ioo_subset_Ico_self (P.mem_Ioo_of_isNormal hx)
  have hiff := P.infPrefix_digitCode_eq_iff hxIco (infPrefix (P.digitCode x) n)
  rw [length_infPrefix] at hiff
  exact (hiff.mp rfl).2

end Normality

/-! ### Next occurrence of the current digit $M_n(x)$ -/

section NextSameDigit

variable {m : ℕ}

/-- Index $M_n(x) = \inf \{k > n \mid \omega(x)_k = \omega(x)_n\}$ of the next occurrence of the
$n$-th digit $\omega(x)_n$ in the greedy coding $\omega(x)$. -/
noncomputable def nextSameDigit (P : UnitPartition m) (x : ℝ) (n : ℕ) : ℕ :=
  sInf {k : ℕ | n < k ∧ P.digitCode x k = P.digitCode x n}

variable (P : UnitPartition m)

theorem nextSameDigit_def (x : ℝ) (n : ℕ) :
    P.nextSameDigit x n = sInf {k : ℕ | n < k ∧ P.digitCode x k = P.digitCode x n} := rfl

private lemma nonempty_nextSameDigitSet {x : ℝ} (hx : P.IsNormal x) (n : ℕ) :
    {k : ℕ | n < k ∧ P.digitCode x k = P.digitCode x n}.Nonempty := by
  obtain ⟨k, hk, hcode⟩ :=
    Filter.frequently_atTop.mp (P.frequently_digitCode_eq hx (P.digitCode x n)) (n + 1)
  exact ⟨k, hk, hcode⟩

/-- For a $\vec{p}$-normal number $x$, the next occurrence $M_n(x)$ strictly exceeds $n$. -/
theorem lt_nextSameDigit {x : ℝ} (hx : P.IsNormal x) (n : ℕ) : n < P.nextSameDigit x n :=
  (Nat.sInf_mem (P.nonempty_nextSameDigitSet hx n)).1

/-- For a $\vec{p}$-normal number $x$, the digit at $M_n(x)$ equals $\omega(x)_n$. -/
theorem digitCode_nextSameDigit {x : ℝ} (hx : P.IsNormal x) (n : ℕ) :
    P.digitCode x (P.nextSameDigit x n) = P.digitCode x n :=
  (Nat.sInf_mem (P.nonempty_nextSameDigitSet hx n)).2

/-- Strictly between $n$ and $M_n(x)$, the digit $\omega(x)_n$ does not appear. -/
theorem digitCode_ne_of_lt_nextSameDigit {x : ℝ} {n k : ℕ} (hnk : n < k)
    (hk : k < P.nextSameDigit x n) :
    P.digitCode x k ≠ P.digitCode x n :=
  fun h ↦ hk.not_ge (Nat.sInf_le ⟨hnk, h⟩)

/-- No occurrence of $\omega(x)_n$ lies in $\{n + 1, \dots, M_n(x) - 1\}$, so
$C_{M_n(x)}^{(\omega_n)}(x) = C_{n+1}^{(\omega_n)}(x)$. -/
theorem digitCount_nextSameDigit {x : ℝ} (hx : P.IsNormal x) (n : ℕ) :
    P.digitCount x (P.digitCode x n) (P.nextSameDigit x n) =
      P.digitCount x (P.digitCode x n) (n + 1) :=
  P.digitCount_eq_of_forall_ne (P.lt_nextSameDigit hx n) fun _ hnk hk ↦
    P.digitCode_ne_of_lt_nextSameDigit hnk hk

/-- Including position $M_n(x)$ increments the occurrence count of $\omega(x)_n$ by one beyond
position $n$: $C_{M_n(x)+1}^{(\omega_n)}(x) = C_{n+1}^{(\omega_n)}(x) + 1$. -/
theorem digitCount_nextSameDigit_add_one {x : ℝ} (hx : P.IsNormal x) (n : ℕ) :
    P.digitCount x (P.digitCode x n) (P.nextSameDigit x n + 1) =
      P.digitCount x (P.digitCode x n) (n + 1) + 1 := by
  rw [P.digitCount_succ, P.digitCode_nextSameDigit hx n, P.digitCount_nextSameDigit hx n]
  simp only [↓reduceIte]

/-- For a $\vec{p}$-normal number $x$, the ratio $M_n(x) / n$ converges to $1$ as $n \to \infty$. -/
theorem tendsto_nextSameDigit_div {x : ℝ} (hx : P.IsNormal x) :
    Tendsto (fun n : ℕ ↦ (P.nextSameDigit x n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have hM_atTop : Tendsto (P.nextSameDigit x) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (P.lt_nextSameDigit hx n).le) tendsto_id
  let g : Fin m → ℕ → ℝ := fun i n ↦
    ((P.digitCount x i (n + 1) : ℝ) / (n : ℝ)) /
      ((P.digitCount x i (P.nextSameDigit x n) : ℝ) / (P.nextSameDigit x n : ℝ))
  have hg_tendsto : ∀ i : Fin m, Tendsto (g i) atTop (𝓝 1) := fun i ↦ by
    have hsucc_div : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have hcongr : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) =ᶠ[atTop]
          (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; rw [add_div, div_self hn0]
      simpa using (tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).congr' hcongr.symm
    have hnum : Tendsto (fun n : ℕ ↦ (P.digitCount x i (n + 1) : ℝ) / (n : ℝ))
        atTop (𝓝 (P.len i)) := by
      have hmul := ((hx.tendsto_digitCount_div i).comp (tendsto_add_atTop_nat 1)).mul hsucc_div
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      dsimp only [Function.comp_apply]
      exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hdiv := hnum.div ((hx.tendsto_digitCount_div i).comp hM_atTop) (P.len_ne_zero i)
    rwa [div_self (P.len_ne_zero i)] at hdiv
  have hsum_zero : Tendsto (fun n : ℕ ↦ ∑ i : Fin m, |g i n - 1|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ ((hg_tendsto i).sub_const 1).abs
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [Real.norm_eq_abs]
  have hc_pos : 0 < P.digitCount x (P.digitCode x n) (n + 1) := by
    rw [P.digitCount_succ]; simp only [↓reduceIte]; omega
  have hgi : g (P.digitCode x n) n = (P.nextSameDigit x n : ℝ) / (n : ℝ) := by
    dsimp only [g]
    rw [P.digitCount_nextSameDigit hx n, div_div_div_comm,
      div_self (Nat.cast_ne_zero.mpr hc_pos.ne'), one_div, inv_div]
  exact hgi ▸ Finset.single_le_sum (fun j _ ↦ abs_nonneg (g j n - 1))
    (Finset.mem_univ (P.digitCode x n))

/-- For a $\vec{p}$-normal number $x$, $M_n(x) - n = o(n)$ as $n \to \infty$. -/
theorem isLittleO_nextSameDigit_sub {x : ℝ} (hx : P.IsNormal x) :
    (fun n : ℕ ↦ (P.nextSameDigit x n : ℝ) - (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [isLittleO_iff_tendsto']
  · have hcongr : (fun n : ℕ ↦ ((P.nextSameDigit x n : ℝ) - (n : ℝ)) / (n : ℝ)) =ᶠ[atTop]
        (fun n : ℕ ↦ (P.nextSameDigit x n : ℝ) / (n : ℝ) - 1) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]
    simpa using ((P.tendsto_nextSameDigit_div hx).sub_const 1).congr' hcongr.symm
  · filter_upwards [eventually_ge_atTop 1] with n hn hn0
    exact absurd hn0 (Nat.cast_ne_zero.mpr (by omega))

/-- For a $\vec{p}$-normal number $x$, $(M_n(x) + 1 - n) / n \to 0$ as $n \to \infty$. -/
theorem tendsto_nextSameDigit_succ_sub_div {x : ℝ} (hx : P.IsNormal x) :
    Tendsto (fun n : ℕ ↦ ((P.nextSameDigit x n + 1 - n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hsum := (P.isLittleO_nextSameDigit_sub hx).tendsto_div_nhds_zero.add
    (tendsto_const_nhds.div_atTop (a := (1 : ℝ)) tendsto_natCast_atTop_atTop)
  rw [add_zero] at hsum; refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [Nat.cast_sub ((P.lt_nextSameDigit hx n).le.trans (Nat.le_succ _)), Nat.cast_succ]; ring

end NextSameDigit

/-! ### Common basic-interval depth $n(\delta)$ and length-to-increment asymptotics -/

section CommonIntervalDepth

variable {m : ℕ}

/-- Largest level $n(\delta)$ such that both $x$ and $x + \delta$ belong to the closed basic
interval $[b_{\omega(x)|_n}, b_{(\omega(x)|_n)'}]$. -/
noncomputable def commonIntervalDepth (P : UnitPartition m) (x δ : ℝ) : ℕ :=
  sSup {n : ℕ |
    x ∈ Icc (P.wordLeftPt (infPrefix (P.digitCode x) n))
      (P.wordRightPt (infPrefix (P.digitCode x) n)) ∧
    x + δ ∈ Icc (P.wordLeftPt (infPrefix (P.digitCode x) n))
      (P.wordRightPt (infPrefix (P.digitCode x) n))}

variable (P : UnitPartition m)

theorem commonIntervalDepth_def (x δ : ℝ) :
    P.commonIntervalDepth x δ =
      sSup {n : ℕ |
        x ∈ Icc (P.wordLeftPt (infPrefix (P.digitCode x) n))
          (P.wordRightPt (infPrefix (P.digitCode x) n)) ∧
        x + δ ∈ Icc (P.wordLeftPt (infPrefix (P.digitCode x) n))
          (P.wordRightPt (infPrefix (P.digitCode x) n))} := rfl

private abbrev commonDepthSet (x δ : ℝ) : Set ℕ :=
  {n : ℕ |
    x ∈ Icc (P.wordLeftPt (infPrefix (P.digitCode x) n))
      (P.wordRightPt (infPrefix (P.digitCode x) n)) ∧
    x + δ ∈ Icc (P.wordLeftPt (infPrefix (P.digitCode x) n))
      (P.wordRightPt (infPrefix (P.digitCode x) n))}

private lemma nonempty_commonIntervalDepthSet {x δ : ℝ} (hx : x ∈ Icc 0 1)
    (hxδ : x + δ ∈ Icc 0 1) : (P.commonDepthSet x δ).Nonempty :=
  ⟨0, by simpa [commonDepthSet] using And.intro hx hxδ⟩

private lemma bddAbove_commonIntervalDepthSet {x δ : ℝ} (hδ : δ ≠ 0) :
    BddAbove (P.commonDepthSet x δ) := by
  have hpow : Tendsto (fun n : ℕ ↦ P.maxLen ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one P.maxLen_nonneg P.maxLen_lt_one
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hpow.eventually (gt_mem_nhds (abs_pos.mpr hδ)))
  refine ⟨N, fun n hn ↦ ?_⟩
  by_contra! hlt
  have habs : |δ| ≤ P.wordLen (infPrefix (P.digitCode x) n) := by
    rw [← P.wordRightPt_sub_wordLeftPt, abs_le]
    exact ⟨by linarith [hn.1.2, hn.2.1], by linarith [hn.1.1, hn.2.2]⟩
  have hlen : P.wordLen (infPrefix (P.digitCode x) n) ≤ P.maxLen ^ n := by
    simpa using P.wordLen_le_pow_maxLen (infPrefix (P.digitCode x) n)
  linarith [hN n hlt.le]

/-- For a $\vec{p}$-normal point $x$, $x$ lies in its basic interval at depth
`P.commonIntervalDepth x δ`. -/
theorem mem_wordIcc_commonIntervalDepth {x : ℝ} (hx : P.IsNormal x) (δ : ℝ) :
    x ∈ Icc (P.wordLeftPt (infPrefix (P.digitCode x) (P.commonIntervalDepth x δ)))
      (P.wordRightPt (infPrefix (P.digitCode x) (P.commonIntervalDepth x δ))) :=
  P.mem_wordIcc_infPrefix hx.mem_Icc (P.commonIntervalDepth x δ)

/-- When $x$ is $\vec{p}$-normal, $\delta \ne 0$, and $x + \delta \in [0, 1]$, the perturbed point
$x + \delta$ lies in the basic interval of $x$ at depth `P.commonIntervalDepth x δ`. -/
theorem add_mem_wordIcc_commonIntervalDepth {x δ : ℝ} (hx : P.IsNormal x) (hδ : δ ≠ 0)
    (hxδ : x + δ ∈ Icc 0 1) :
    x + δ ∈ Icc (P.wordLeftPt (infPrefix (P.digitCode x) (P.commonIntervalDepth x δ)))
      (P.wordRightPt (infPrefix (P.digitCode x) (P.commonIntervalDepth x δ))) :=
  (Nat.sSup_mem (P.nonempty_commonIntervalDepthSet hx.mem_Icc hxδ)
    (P.bddAbove_commonIntervalDepthSet hδ)).2

/-- Maximality of `P.commonIntervalDepth x δ`: for $\delta \ne 0$, $x + \delta$ does not belong to
the basic interval of $x$ at depth `P.commonIntervalDepth x δ + 1`. -/
theorem add_notMem_wordIcc_commonIntervalDepth_succ {x δ : ℝ} (hx : P.IsNormal x) (hδ : δ ≠ 0) :
    x + δ ∉ Icc (P.wordLeftPt (infPrefix (P.digitCode x) (P.commonIntervalDepth x δ + 1)))
      (P.wordRightPt (infPrefix (P.digitCode x) (P.commonIntervalDepth x δ + 1))) :=
  fun hmem ↦ Nat.not_succ_le_self _ <|
    le_csSup (P.bddAbove_commonIntervalDepthSet hδ) ⟨P.mem_wordIcc_infPrefix hx.mem_Icc _, hmem⟩

/-- For a $\vec{p}$-normal number $x$, the common basic-interval depth $n(\delta)$ tends to
$\infty$ as $\delta \to 0$ ($\delta \ne 0$). -/
theorem tendsto_commonIntervalDepth_atTop {x : ℝ} (hx : P.IsNormal x) :
    Tendsto (P.commonIntervalDepth x) (𝓝[≠] 0) atTop := by
  rw [tendsto_atTop]
  intro N
  let a := P.wordLeftPt (infPrefix (P.digitCode x) N)
  let b := P.wordRightPt (infPrefix (P.digitCode x) N)
  let r := min (x - a) (b - x)
  have hr : 0 < r :=
    lt_min (sub_pos.mpr (P.wordLeftPt_lt_of_isNormal hx N))
      (sub_pos.mpr (P.lt_wordRightPt_of_isNormal hx N))
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr), self_mem_nhdsWithin]
    with δ hball hne
  have habs : |δ| < r := by simpa [Real.dist_eq] using hball
  have h1 : -(x - a) < δ ∧ δ < x - a := abs_lt.mp (lt_of_lt_of_le habs (min_le_left _ _))
  have h2 : -(b - x) < δ ∧ δ < b - x := abs_lt.mp (lt_of_lt_of_le habs (min_le_right _ _))
  exact le_csSup (P.bddAbove_commonIntervalDepthSet hne)
    ⟨P.mem_wordIcc_infPrefix hx.mem_Icc N, by linarith, by linarith⟩

/-- Upper bound $|\delta| \le l_{\omega(x)|_{n(\delta)}}$ from common basic-interval containment. -/
theorem abs_le_wordLen_commonIntervalDepth {x δ : ℝ} (hx : P.IsNormal x) (hδ : δ ≠ 0)
    (hxδ : x + δ ∈ Icc 0 1) :
    |δ| ≤ P.wordLen (infPrefix (P.digitCode x) (P.commonIntervalDepth x δ)) := by
  have h1 := P.mem_wordIcc_commonIntervalDepth hx δ
  have h2 := P.add_mem_wordIcc_commonIntervalDepth hx hδ hxδ
  rw [← P.wordRightPt_sub_wordLeftPt, abs_le]
  exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩

private lemma minLen_pow_mul_wordLen_le_wordLen_append_singleton (x : ℝ) {n j : ℕ}
    (hnj : n ≤ j) (d : Fin m) :
    P.minLen ^ (j + 1 - n) * P.wordLen (infPrefix (P.digitCode x) n) ≤
      P.wordLen (infPrefix (P.digitCode x) j ++ [d]) := by
  obtain ⟨t, ht⟩ := infPrefix_isPrefix_of_le (P.digitCode x) hnj
  have htlen : (t ++ [d]).length = j + 1 - n := by
    have hlen := congrArg List.length ht
    simp only [length_infPrefix, List.length_append] at hlen
    simp only [List.length_append, List.length_singleton]; omega
  rw [show infPrefix (P.digitCode x) j ++ [d] = infPrefix (P.digitCode x) n ++ (t ++ [d]) by
    rw [← ht, List.append_assoc], P.wordLen_append, mul_comm]
  exact mul_le_mul_of_nonneg_left (htlen ▸ P.pow_minLen_le_wordLen (t ++ [d])) (P.wordLen_nonneg _)

/-- Lower bound $L^{M_{n(\delta)}(x) + 1 - n(\delta)} l_{\omega(x)|_{n(\delta)}} \le |\delta|$
bounding the worst-case run of boundary digits $0$ or $m - 1$ after level $n(\delta)$. -/
theorem minLen_pow_mul_wordLen_le_abs {x δ : ℝ} (hx : P.IsNormal x) (hδ : δ ≠ 0)
    (hxδ : x + δ ∈ Icc 0 1) :
    P.minLen ^ (P.nextSameDigit x (P.commonIntervalDepth x δ) + 1 - P.commonIntervalDepth x δ) *
        P.wordLen (infPrefix (P.digitCode x) (P.commonIntervalDepth x δ)) ≤ |δ| := by
  let n := P.commonIntervalDepth x δ
  let j := P.nextSameDigit x n
  have hnj : n < j := P.lt_nextSameDigit hx n
  have hcode_j : P.digitCode x j = P.digitCode x n := P.digitCode_nextSameDigit hx n
  have hxδ_n := P.add_mem_wordIcc_commonIntervalDepth hx hδ hxδ
  have hx_n1 := P.mem_wordIcc_infPrefix hx.mem_Icc (n + 1)
  have hxδ_not := P.add_notMem_wordIcc_commonIntervalDepth_succ hx hδ
  have hx_j1 := P.mem_wordIcc_infPrefix hx.mem_Icc (j + 1)
  have hpref_n1_j : infPrefix (P.digitCode x) (n + 1) <+: infPrefix (P.digitCode x) j :=
    infPrefix_isPrefix_of_le (P.digitCode x) hnj
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · let z : Fin m := ⟨0, P.pos⟩
    have hlt_n1 : x + δ < P.wordLeftPt (infPrefix (P.digitCode x) (n + 1)) := by
      by_contra! hge; exact hxδ_not ⟨hge, by linarith [hx_n1.2]⟩
    have hdn_pos : z < P.digitCode x n := by
      refine lt_of_le_of_ne (Nat.zero_le (P.digitCode x n).1) fun hzero ↦ ?_
      have hleft_eq : P.wordLeftPt (infPrefix (P.digitCode x) (n + 1)) =
          P.wordLeftPt (infPrefix (P.digitCode x) n) := by
        rw [infPrefix_succ, ← hzero, P.wordLeftPt_append_zero_mk]
      linarith [hxδ_n.1, hleft_eq]
    let v := infPrefix (P.digitCode x) j ++ [z]
    have hv_left : x + δ < P.wordLeftPt v :=
      hlt_n1.trans_le (P.wordLeftPt_mono_of_isPrefix (hpref_n1_j.trans ⟨[z], rfl⟩))
    have hv_right : P.wordRightPt v ≤ x :=
      (P.wordRightPt_le_wordLeftPt_of_append_cons_lt (infPrefix (P.digitCode x) j) [] []
        (hcode_j ▸ hdn_pos)).trans (infPrefix_succ (P.digitCode x) j ▸ hx_j1.1)
    refine (P.minLen_pow_mul_wordLen_le_wordLen_append_singleton x hnj.le z).trans ?_
    rw [abs_of_neg hneg, ← P.wordRightPt_sub_wordLeftPt]; linarith
  · let top : Fin m := ⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩
    have hgt_n1 : P.wordRightPt (infPrefix (P.digitCode x) (n + 1)) < x + δ := by
      by_contra! hle; exact hxδ_not ⟨by linarith [hx_n1.1], hle⟩
    have hdn_lt : P.digitCode x n < top := by
      refine lt_of_le_of_ne (Nat.le_sub_one_of_lt (P.digitCode x n).2) fun htop_eq ↦ ?_
      have hright_eq : P.wordRightPt (infPrefix (P.digitCode x) (n + 1)) =
          P.wordRightPt (infPrefix (P.digitCode x) n) := by
        rw [infPrefix_succ, htop_eq, P.wordRightPt_append_last_mk]
      linarith [hxδ_n.2, hright_eq]
    let v := infPrefix (P.digitCode x) j ++ [top]
    have hv_right : P.wordRightPt v < x + δ :=
      (P.wordRightPt_anti_of_isPrefix (hpref_n1_j.trans ⟨[top], rfl⟩)).trans_lt hgt_n1
    have hv_left : x ≤ P.wordLeftPt v :=
      (infPrefix_succ (P.digitCode x) j ▸ hx_j1.2).trans
        (P.wordRightPt_le_wordLeftPt_of_append_cons_lt (infPrefix (P.digitCode x) j) [] []
          (hcode_j ▸ hdn_lt))
    refine (P.minLen_pow_mul_wordLen_le_wordLen_append_singleton x hnj.le top).trans ?_
    rw [abs_of_pos hpos, ← P.wordRightPt_sub_wordLeftPt]; linarith

/-- Logarithmic form of the common-interval length asymptotic: for a $\vec{p}$-normal number $x$,
$\log(l_{\omega(x)|_{n(\delta)}} / |\delta|) / n(\delta) \to 0$ as $\delta \to 0$
($\delta \ne 0$). -/
theorem tendsto_log_wordLen_div_abs_div {x : ℝ} (hx : P.IsNormal x) :
    Tendsto
      (fun δ : ℝ ↦
        Real.log (P.wordLen (infPrefix (P.digitCode x) (P.commonIntervalDepth x δ)) / |δ|) /
          (P.commonIntervalDepth x δ : ℝ))
      (𝓝[≠] 0) (𝓝 0) := by
  have hxIoo := P.mem_Ioo_of_isNormal hx
  let r := min x (1 - x)
  have hr : 0 < r := lt_min hxIoo.1 (sub_pos.mpr hxIoo.2)
  have hdepth_atTop := P.tendsto_commonIntervalDepth_atTop hx
  have hupper_lim : Tendsto
      (fun δ : ℝ ↦
        (-Real.log P.minLen) *
          (((P.nextSameDigit x (P.commonIntervalDepth x δ) + 1 -
              P.commonIntervalDepth x δ : ℕ) : ℝ) /
            (P.commonIntervalDepth x δ : ℝ)))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using
      ((P.tendsto_nextSameDigit_succ_sub_div hx).comp hdepth_atTop).const_mul (-Real.log P.minLen)
  have hev_Icc : ∀ᶠ δ : ℝ in 𝓝[≠] 0, x + δ ∈ Icc 0 1 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr)] with δ hball
    have habs : |δ| < r := by simpa [Real.dist_eq] using hball
    have h1 := abs_lt.mp (lt_of_lt_of_le habs (min_le_left _ _))
    have h2 := abs_lt.mp (lt_of_lt_of_le habs (min_le_right _ _))
    exact ⟨by linarith, by linarith⟩
  have hev_ne : ∀ᶠ δ : ℝ in 𝓝[≠] 0, δ ≠ 0 := self_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [hev_Icc, hev_ne] with δ hxδ hne
    have hge_one : 1 ≤ P.wordLen (infPrefix (P.digitCode x) (P.commonIntervalDepth x δ)) / |δ| :=
      (one_le_div (abs_pos.mpr hne)).mpr (P.abs_le_wordLen_commonIntervalDepth hx hne hxδ)
    exact div_nonneg (Real.log_nonneg hge_one) (Nat.cast_nonneg _)
  · filter_upwards [hev_Icc, hev_ne] with δ hxδ hne
    let n := P.commonIntervalDepth x δ
    let k := P.nextSameDigit x n + 1 - n
    have habs_pos : 0 < |δ| := abs_pos.mpr hne
    have hdiv_le : P.wordLen (infPrefix (P.digitCode x) n) / |δ| ≤ (P.minLen ^ k)⁻¹ := by
      rw [div_le_iff₀ habs_pos, le_inv_mul_iff₀ (pow_pos P.minLen_pos k)]
      exact P.minLen_pow_mul_wordLen_le_abs hx hne hxδ
    have hlog_le : Real.log (P.wordLen (infPrefix (P.digitCode x) n) / |δ|) ≤
        (-Real.log P.minLen) * (k : ℝ) := by
      calc Real.log (P.wordLen (infPrefix (P.digitCode x) n) / |δ|)
          ≤ Real.log ((P.minLen ^ k)⁻¹) :=
            Real.log_le_log (div_pos (P.wordLen_pos _) habs_pos) hdiv_le
        _ = (-Real.log P.minLen) * (k : ℝ) := by rw [Real.log_inv, Real.log_pow]; ring
    calc Real.log (P.wordLen (infPrefix (P.digitCode x) n) / |δ|) / (n : ℝ)
        ≤ ((-Real.log P.minLen) * (k : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlog_le (Nat.cast_nonneg _)
      _ = (-Real.log P.minLen) * ((k : ℝ) / (n : ℝ)) := mul_div_assoc _ _ _

/-- For a $\vec{p}$-normal number $x$, the $n(\delta)$-th root
$(l_{\omega(x)|_{n(\delta)}} / |\delta|)^{1 / n(\delta)}$ converges to $1$ as $\delta \to 0$
($\delta \ne 0$). -/
theorem tendsto_wordLen_div_abs_rpow {x : ℝ} (hx : P.IsNormal x) :
    Tendsto
      (fun δ : ℝ ↦
        (P.wordLen (infPrefix (P.digitCode x) (P.commonIntervalDepth x δ)) / |δ|) ^
          (1 / (P.commonIntervalDepth x δ : ℝ)))
      (𝓝[≠] 0) (𝓝 1) := by
  have hexp := (Real.continuous_exp.tendsto 0).comp (P.tendsto_log_wordLen_div_abs_div hx)
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hne
  have hpos : 0 < P.wordLen (infPrefix (P.digitCode x) (P.commonIntervalDepth x δ)) / |δ| :=
    div_pos (P.wordLen_pos _) (abs_pos.mpr hne)
  dsimp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos hpos, mul_one_div]

end CommonIntervalDepth

end UnitPartition

end Papers.arxiv_2208_00035
