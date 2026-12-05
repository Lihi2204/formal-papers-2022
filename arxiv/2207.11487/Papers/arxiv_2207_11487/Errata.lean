module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dat Thai Van, "A note on convergence in
   mean for $d$-dimensional arrays of random vectors in Hilbert spaces under the Ces\`{a}ro
   uniform integrability", arXiv:2207.11487 (v1), https://arxiv.org/abs/2207.11487. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11487.Lattice
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Counterexample to the de La Vallée Poussin Sufficiency Criterion Without Nonnegativity

This module constructs an explicit counterexample on the probability space
`([0, 1], volume.restrict [0, 1])` showing that the sufficiency direction of the de La Vallée
Poussin criterion for Cesàro uniform integrability fails if the test function $\phi$ is not
assumed nonnegative (or bounded from below) on $[0, \infty)$.

Specifically, taking $\phi(t) = 0$ for $t \le 0$, $\phi(t) = -\lfloor 1/t \rfloor$ for
$0 < t \le 1$, and $\phi(t) = t^2$ for $t > 1$, we have $\phi(0) = 0$, $\phi$ measurable, and
$\phi(t)/t \to \infty$ as $t \to \infty$. For the $1$-dimensional array
$X_n(\omega) = (n_1 + 1)\mathbf{1}_{(-\infty, 1/(n_1+1))}(\omega) +
\frac{1}{n_1 + 1}\mathbf{1}_{[1/(n_1+1), \infty)}(\omega)$ on $[0, 1]$, every random variable
satisfies $\mathbb{E}[\phi(|X_n|)] = 1$, hence every Cesàro average of $\mathbb{E}[\phi(|X_i|)]$
equals $1$, yet $\{X_n\}$ fails to be uniformly integrable in the Cesàro sense.

## Main declarations

* `Papers.arxiv_2207_11487.counterexampleMeasure`: Lebesgue measure restricted to `[0, 1]`,
  with `counterexampleMeasure_def` and `isProbabilityMeasure_counterexampleMeasure`.
* `Papers.arxiv_2207_11487.counterexamplePhi`: the sign-changing test function $\phi$, with
  `counterexamplePhi_def`, `counterexamplePhi_zero`, `measurable_counterexamplePhi`, and
  `tendsto_counterexamplePhi_div_atTop`.
* `Papers.arxiv_2207_11487.counterexampleArray`: the $1$-dimensional counterexample array
  $\{X_n\}$, with `counterexampleArray_def`, `measurable_counterexampleArray`,
  `integrable_counterexampleArray`, `integrable_counterexamplePhi_comp`,
  `integral_counterexamplePhi_comp_eq_one`, `cesaroAvg_counterexamplePhi_eq_one`, and
  `not_cesaroUniformIntegrable_counterexampleArray`.
* `Papers.arxiv_2207_11487.theorem32_i_counterexample_without_nonneg`,
  `Papers.arxiv_2207_11487.theorem32_i_counterexample_without_nonneg_of_pos`: packaged existential
  counterexamples in $d = 1$ and every $d \ge 1$ under standard Lean axioms.

## Source correspondence

Cites `Dat.tex` (`arXiv:2207.11487v1`, Section 3):
* Section 3 (de La Vallée Poussin sufficiency criterion, statement (A) and part (i)):
  `counterexampleMeasure`, `counterexamplePhi`, `counterexampleArray`,
  `theorem32_i_counterexample_without_nonneg`, and
  `theorem32_i_counterexample_without_nonneg_of_pos`.

## Formalization Notes

* Section 3, de La Vallée Poussin criterion, statement (A) and part (i) (`arXiv:2207.11487`):
  statement discrepancy due to an omitted nonnegativity (or lower-boundedness) hypothesis on
  $\phi$ on $[0, \infty)$. In the proof, the bound
  $\mathbb{E}[\phi(|X_{\mathbf{i}}|) \mathbf{1}_{\{|X_{\mathbf{i}}| > a\}}] \le
  \mathbb{E}[\phi(|X_{\mathbf{i}}|)]$ requires $\phi \ge 0$ (and $K + 1 > 0$). Without
  nonnegativity, negative values of $\phi$ on $(0, a]$ can cancel large positive tail
  expectations on $\{|X_{\mathbf{i}}| > a\}$, as demonstrated by
  `theorem32_i_counterexample_without_nonneg`.
-/

@[expose] public section

namespace Papers.arxiv_2207_11487

open Filter Finset MeasureTheory
open scoped ENNReal Topology

/-! ### Probability space and sign-changing test function -/

/-- Lebesgue measure restricted to `[0, 1]`, serving as the underlying probability measure for
the counterexample. -/
noncomputable def counterexampleMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `counterexampleMeasure`. -/
theorem counterexampleMeasure_def :
    counterexampleMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) :=
  rfl

/-- `counterexampleMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_counterexampleMeasure :
    IsProbabilityMeasure counterexampleMeasure :=
  ⟨by simp [counterexampleMeasure_def]⟩

/-- The sign-changing test function $\phi : \mathbb{R} \to \mathbb{R}$ defined by $\phi(t) = 0$
for $t \le 0$, $\phi(t) = -\lfloor 1/t \rfloor$ for $0 < t \le 1$, and $\phi(t) = t^2$ for
$t > 1$. -/
noncomputable def counterexamplePhi (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then -((Nat.floor (1 / t) : ℕ) : ℝ) else t ^ 2

/-- Definitional unfolding of `counterexamplePhi`. -/
theorem counterexamplePhi_def (t : ℝ) :
    counterexamplePhi t =
      if t ≤ 0 then 0 else if t ≤ 1 then -((Nat.floor (1 / t) : ℕ) : ℝ) else t ^ 2 :=
  rfl

/-- Value of `counterexamplePhi` at `0`. -/
@[simp]
theorem counterexamplePhi_zero : counterexamplePhi 0 = 0 := by
  simp [counterexamplePhi_def]

/-- Measurability of `counterexamplePhi`. -/
theorem measurable_counterexamplePhi : Measurable counterexamplePhi := by
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  refine Measurable.ite measurableSet_Iic ?_ (measurable_id.pow_const 2)
  exact (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
    (Nat.measurable_floor (R := ℝ) |>.comp (measurable_const.div measurable_id)) |>.neg

/-- Superlinear growth $\phi(t) / t \to \infty$ as $t \to \infty$. -/
theorem tendsto_counterexamplePhi_div_atTop :
    Tendsto (fun t ↦ counterexamplePhi t / t) atTop atTop := by
  refine tendsto_id.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht0 : ¬ (t ≤ 0) := not_le.mpr (zero_lt_one.trans ht)
  have ht1 : ¬ (t ≤ 1) := not_le.mpr ht
  dsimp only [id]
  rw [counterexamplePhi_def]
  split_ifs
  field_simp

/-! ### Counterexample array and expectation calculation -/

/-- The $1$-dimensional array of random variables taking value $m + 1$ on
$(-\infty, \frac{1}{m + 1})$ and $\frac{1}{m + 1}$ on $[\frac{1}{m + 1}, \infty)$, where
$m = n_1 \ge 1$. -/
noncomputable def counterexampleArray (n : Lattice 1) (ω : ℝ) : ℝ :=
  let m : ℕ := (n 0 : ℕ)
  if ω < 1 / ((m : ℝ) + 1) then (m : ℝ) + 1 else 1 / ((m : ℝ) + 1)

/-- Definitional unfolding of `counterexampleArray`. -/
theorem counterexampleArray_def (n : Lattice 1) (ω : ℝ) :
    counterexampleArray n ω =
      if ω < 1 / (((n 0 : ℕ) : ℝ) + 1) then (((n 0 : ℕ) : ℝ) + 1)
      else 1 / (((n 0 : ℕ) : ℝ) + 1) :=
  rfl

/-- Each entry of `counterexampleArray` is measurable. -/
theorem measurable_counterexampleArray : ∀ n, Measurable (counterexampleArray n) := by
  intro n
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- Each entry of `counterexampleArray` is integrable with respect to `counterexampleMeasure`. -/
theorem integrable_counterexampleArray :
    ∀ n, Integrable (counterexampleArray n) counterexampleMeasure := by
  intro n
  have : IsProbabilityMeasure counterexampleMeasure := isProbabilityMeasure_counterexampleMeasure
  refine Integrable.of_bound (measurable_counterexampleArray n).aestronglyMeasurable
    (((n 0 : ℕ) : ℝ) + 1) (Filter.Eventually.of_forall fun ω ↦ ?_)
  let m : ℕ := (n 0 : ℕ)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (n 0).pos
  have hgt1 : (1 : ℝ) < (m : ℝ) + 1 := by linarith
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := zero_lt_one.trans hgt1
  have hinv_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := div_pos zero_lt_one hpos
  have hinv_le : 1 / ((m : ℝ) + 1) ≤ (m : ℝ) + 1 :=
    (div_le_one_of_le₀ hgt1.le hpos.le).trans hgt1.le
  rw [counterexampleArray_def, Real.norm_eq_abs]
  change |if ω < 1 / ((m : ℝ) + 1) then (m : ℝ) + 1 else 1 / ((m : ℝ) + 1)| ≤ (m : ℝ) + 1
  split_ifs
  · rw [abs_of_pos hpos]
  · rw [abs_of_pos hinv_pos]
    exact hinv_le

private lemma counterexample_eqOn_Ico (n : Lattice 1) :
    Set.EqOn (fun ω ↦ counterexamplePhi |counterexampleArray n ω|)
      (fun _ ↦ (((n 0 : ℕ) : ℝ) + 1) ^ 2)
      (Set.Ico 0 (1 / (((n 0 : ℕ) : ℝ) + 1))) := by
  intro ω hω
  dsimp only
  have hm1 : (1 : ℝ) ≤ ((n 0 : ℕ) : ℝ) := Nat.one_le_cast.mpr (n 0).pos
  have hgt1 : (1 : ℝ) < ((n 0 : ℕ) : ℝ) + 1 := by linarith
  have hpos : (0 : ℝ) < ((n 0 : ℕ) : ℝ) + 1 := zero_lt_one.trans hgt1
  have hlt : ω < 1 / (((n 0 : ℕ) : ℝ) + 1) := hω.2
  have hnot0 : ¬ (((n 0 : ℕ) : ℝ) + 1 ≤ 0) := not_le.mpr hpos
  have hnot1 : ¬ (((n 0 : ℕ) : ℝ) + 1 ≤ 1) := not_le.mpr hgt1
  rw [counterexampleArray_def]
  split_ifs
  rw [abs_of_pos hpos, counterexamplePhi_def]
  split_ifs
  rfl

private lemma counterexample_eqOn_Icc (n : Lattice 1) :
    Set.EqOn (fun ω ↦ counterexamplePhi |counterexampleArray n ω|)
      (fun _ ↦ -(((n 0 : ℕ) : ℝ) + 1))
      (Set.Icc (1 / (((n 0 : ℕ) : ℝ) + 1)) 1) := by
  intro ω hω
  dsimp only
  let m : ℕ := (n 0 : ℕ)
  let c : ℝ := 1 / ((m : ℝ) + 1)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (n 0).pos
  have hgt1 : (1 : ℝ) < (m : ℝ) + 1 := by linarith
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := zero_lt_one.trans hgt1
  have hc_pos : 0 < c := div_pos zero_lt_one hpos
  have hc_le_one : c ≤ 1 := div_le_one_of_le₀ hgt1.le hpos.le
  have hnotlt : ¬ (ω < c) := not_lt.mpr hω.1
  have hnot0 : ¬ (c ≤ 0) := not_le.mpr hc_pos
  rw [counterexampleArray_def]
  change counterexamplePhi |if ω < c then (m : ℝ) + 1 else c| = -((m : ℝ) + 1)
  split_ifs
  rw [abs_of_pos hc_pos, counterexamplePhi_def]
  split_ifs
  have hinv : 1 / c = ((m + 1 : ℕ) : ℝ) := by
    simp only [c, one_div_one_div, Nat.cast_add, Nat.cast_one]
  rw [hinv, Nat.floor_natCast]
  simp

private lemma counterexample_Ico_union_Icc (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Set.Ico 0 c ∪ Set.Icc c 1 = Set.Icc 0 1 := by
  ext ω
  simp only [Set.mem_union, Set.mem_Ico, Set.mem_Icc]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact ⟨h0, h1.le.trans hc1⟩
    · exact ⟨hc0.trans h0, h1⟩
  · rintro ⟨h0, h1⟩
    rcases lt_or_ge ω c with hlt | hge
    · exact Or.inl ⟨h0, hlt⟩
    · exact Or.inr ⟨hge, h1⟩

private lemma integrableOn_counterexample_left (n : Lattice 1) :
    IntegrableOn (fun ω ↦ counterexamplePhi |counterexampleArray n ω|)
      (Set.Ico 0 (1 / (((n 0 : ℕ) : ℝ) + 1))) volume := by
  refine (integrableOn_const (C := (((n 0 : ℕ) : ℝ) + 1) ^ 2)
    measure_Ico_lt_top.ne).congr_fun
    (fun ω hω ↦ (counterexample_eqOn_Ico n hω).symm) measurableSet_Ico

private lemma integrableOn_counterexample_right (n : Lattice 1) :
    IntegrableOn (fun ω ↦ counterexamplePhi |counterexampleArray n ω|)
      (Set.Icc (1 / (((n 0 : ℕ) : ℝ) + 1)) 1) volume := by
  refine (integrableOn_const (C := -(((n 0 : ℕ) : ℝ) + 1))
    measure_Icc_lt_top.ne).congr_fun
    (fun ω hω ↦ (counterexample_eqOn_Icc n hω).symm) measurableSet_Icc

/-- Each composition $\phi(|X_n|)$ is integrable with respect to `counterexampleMeasure`. -/
theorem integrable_counterexamplePhi_comp :
    ∀ n, Integrable (fun ω ↦ counterexamplePhi |counterexampleArray n ω|)
      counterexampleMeasure := by
  intro n
  let c : ℝ := 1 / (((n 0 : ℕ) : ℝ) + 1)
  have hpos : (0 : ℝ) < ((n 0 : ℕ) : ℝ) + 1 := by positivity
  have hc0 : 0 ≤ c := div_nonneg zero_le_one hpos.le
  have hc1 : c ≤ 1 := div_le_one_of_le₀ (by linarith) hpos.le
  rw [counterexampleMeasure_def]
  change IntegrableOn (fun ω ↦ counterexamplePhi |counterexampleArray n ω|)
    (Set.Icc 0 1) volume
  rw [← counterexample_Ico_union_Icc c hc0 hc1]
  exact integrableOn_union.mpr
    ⟨integrableOn_counterexample_left n, integrableOn_counterexample_right n⟩

/-- Every random variable $X_n$ satisfies $\mathbb{E}[\phi(|X_n|)] = 1$. -/
theorem integral_counterexamplePhi_comp_eq_one :
    ∀ n, ∫ ω, counterexamplePhi |counterexampleArray n ω| ∂counterexampleMeasure = 1 := by
  intro n
  let m : ℕ := (n 0 : ℕ)
  let c : ℝ := 1 / ((m : ℝ) + 1)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (n 0).pos
  have hgt1 : (1 : ℝ) < (m : ℝ) + 1 := by linarith
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := zero_lt_one.trans hgt1
  have hc0 : 0 ≤ c := div_nonneg zero_le_one hpos.le
  have hc1 : c ≤ 1 := div_le_one_of_le₀ hgt1.le hpos.le
  have hdisj : Disjoint (Set.Ico 0 c) (Set.Icc c 1) :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  rw [counterexampleMeasure_def, ← counterexample_Ico_union_Icc c hc0 hc1,
    setIntegral_union hdisj measurableSet_Icc
      (integrableOn_counterexample_left n) (integrableOn_counterexample_right n)]
  have hL : ∫ ω in Set.Ico 0 c, counterexamplePhi |counterexampleArray n ω| =
      c * ((m : ℝ) + 1) ^ 2 := by
    rw [setIntegral_congr_fun measurableSet_Ico (counterexample_eqOn_Ico n), setIntegral_const,
      smul_eq_mul, Real.volume_real_Ico, sub_zero, max_eq_left hc0]
  have hR : ∫ ω in Set.Icc c 1, counterexamplePhi |counterexampleArray n ω| =
      (1 - c) * (-((m : ℝ) + 1)) := by
    rw [setIntegral_congr_fun measurableSet_Icc (counterexample_eqOn_Icc n), setIntegral_const,
      smul_eq_mul, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hc1)]
  rw [hL, hR]
  dsimp [c]
  field_simp
  ring

/-- Every Cesàro average $\frac{1}{|n|} \sum_{i \prec n} \mathbb{E}[\phi(|X_i|)]$ equals $1$. -/
theorem cesaroAvg_counterexamplePhi_eq_one :
    ∀ n : Lattice 1,
      (latticeNorm n : ℝ)⁻¹ *
        ∑ i ∈ latticeIic n,
          ∫ ω, counterexamplePhi |counterexampleArray i ω| ∂counterexampleMeasure = 1 := by
  intro n
  simp_rw [integral_counterexamplePhi_comp_eq_one]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_latticeIic]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (latticeNorm_ne_zero n))

/-! ### Failure of Cesàro uniform integrability and packaged counterexample -/

private lemma one_le_tail_lintegral (i : Lattice 1) {a : ℝ}
    (ha : a < (((i 0 : ℕ) : ℝ) + 1)) :
    (1 : ℝ≥0∞) ≤
      ∫⁻ ω in {ω | a < |counterexampleArray i ω|},
        ‖counterexampleArray i ω‖ₑ ∂counterexampleMeasure := by
  let m : ℕ := (i 0 : ℕ)
  let c : ℝ := 1 / ((m : ℝ) + 1)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (i 0).pos
  have hgt1 : (1 : ℝ) < (m : ℝ) + 1 := by linarith
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := zero_lt_one.trans hgt1
  have hc1 : c ≤ 1 := div_le_one_of_le₀ hgt1.le hpos.le
  have hsub_tail : Set.Ico 0 c ⊆ {ω | a < |counterexampleArray i ω|} := by
    intro ω hω
    have hlt : ω < c := hω.2
    rw [Set.mem_ofPred_eq, counterexampleArray_def]
    change a < |if ω < c then (m : ℝ) + 1 else c|
    split_ifs
    rw [abs_of_pos hpos]
    exact ha
  have hsub_Icc : Set.Ico 0 c ⊆ Set.Icc 0 1 :=
    fun ω hω ↦ ⟨hω.1, hω.2.le.trans hc1⟩
  have hmeas_eq : counterexampleMeasure (Set.Ico 0 c) = ENNReal.ofReal c := by
    rw [counterexampleMeasure_def, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr hsub_Icc, Real.volume_Ico, sub_zero]
  have hcongr :
      ∫⁻ ω in Set.Ico 0 c, ‖counterexampleArray i ω‖ₑ ∂counterexampleMeasure =
        ∫⁻ _ω in Set.Ico 0 c, ENNReal.ofReal ((m : ℝ) + 1) ∂counterexampleMeasure := by
    refine setLIntegral_congr_fun measurableSet_Ico fun ω hω ↦ ?_
    have hlt : ω < c := hω.2
    rw [counterexampleArray_def]
    change ‖if ω < c then (m : ℝ) + 1 else c‖ₑ = ENNReal.ofReal ((m : ℝ) + 1)
    split_ifs
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hpos]
  calc
    (1 : ℝ≥0∞) = ENNReal.ofReal (((m : ℝ) + 1) * c) := by
      have hmul : ((m : ℝ) + 1) * c = 1 := by
        simp [c, hpos.ne']
      rw [hmul, ENNReal.ofReal_one]
    _ = ENNReal.ofReal ((m : ℝ) + 1) * ENNReal.ofReal c :=
      ENNReal.ofReal_mul hpos.le
    _ = ENNReal.ofReal ((m : ℝ) + 1) * counterexampleMeasure (Set.Ico 0 c) := by
      rw [hmeas_eq]
    _ = ∫⁻ _ω in Set.Ico 0 c, ENNReal.ofReal ((m : ℝ) + 1) ∂counterexampleMeasure := by
      rw [setLIntegral_const]
    _ = ∫⁻ ω in Set.Ico 0 c, ‖counterexampleArray i ω‖ₑ ∂counterexampleMeasure :=
      hcongr.symm
    _ ≤ ∫⁻ ω in {ω | a < |counterexampleArray i ω|},
          ‖counterexampleArray i ω‖ₑ ∂counterexampleMeasure :=
      lintegral_mono_set hsub_tail

/-- The counterexample array is not uniformly integrable in the Cesàro sense. -/
theorem not_cesaroUniformIntegrable_counterexampleArray :
    ¬ CesaroUniformIntegrable counterexampleArray counterexampleMeasure := by
  intro hCUI
  obtain ⟨a, ha⟩ :=
    cesaroUniformIntegrable_iff_forall_lt.mp hCUI (2 : ℝ≥0∞)⁻¹ (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt a
  let N : ℕ := max K 1
  have hN1 : 1 ≤ N := le_max_right K 1
  have haN : a < (N : ℝ) := lt_of_lt_of_le hK (Nat.cast_le.mpr (le_max_left K 1))
  let n : Lattice 1 := fun _ ↦ ⟨2 * N, by omega⟩
  have hnorm : latticeNorm n = 2 * N := by
    rw [latticeNorm_def, Fin.prod_univ_one]
    rfl
  let idx : ℕ → Lattice 1 :=
    fun k _ ↦ ⟨max k 1, Nat.succ_le_iff.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right k 1))⟩
  let s : Finset ℕ := Finset.Icc N (2 * N)
  have hinj : Set.InjOn idx s := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk₁1 : 1 ≤ k₁ := hN1.trans (Finset.mem_Icc.mp hk₁).1
    have hk₂1 : 1 ≤ k₂ := hN1.trans (Finset.mem_Icc.mp hk₂).1
    have h0 := congr_arg (fun x : Lattice 1 ↦ (x 0 : ℕ)) heq
    simpa [idx, max_eq_left hk₁1, max_eq_left hk₂1] using h0
  have himg_sub : s.image idx ⊆ latticeIic n := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    have hk1 : 1 ≤ k := hN1.trans (Finset.mem_Icc.mp hk).1
    have hk2N : k ≤ 2 * N := (Finset.mem_Icc.mp hk).2
    refine mem_latticeIic.mpr (lattice_le_iff.mpr fun r ↦ ?_)
    fin_cases r
    change max k 1 ≤ 2 * N
    omega
  have hsum_ge :
      ((N + 1 : ℕ) : ℝ≥0∞) ≤
        ∑ i ∈ latticeIic n,
          ∫⁻ ω in {ω | a < |counterexampleArray i ω|},
            ‖counterexampleArray i ω‖ₑ ∂counterexampleMeasure := by
    calc
      ((N + 1 : ℕ) : ℝ≥0∞) = ∑ _k ∈ s, (1 : ℝ≥0∞) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
        congr 1
        omega
      _ = ∑ _i ∈ s.image idx, (1 : ℝ≥0∞) :=
        (Finset.sum_image (f := fun _ : Lattice 1 ↦ (1 : ℝ≥0∞)) hinj).symm
      _ ≤ ∑ i ∈ s.image idx,
            ∫⁻ ω in {ω | a < |counterexampleArray i ω|},
              ‖counterexampleArray i ω‖ₑ ∂counterexampleMeasure := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
        have hk1 : 1 ≤ k := hN1.trans (Finset.mem_Icc.mp hk).1
        have ha_idx : a < (((idx k 0 : ℕ) : ℝ) + 1) := by
          have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1
          have hidx0 : ((idx k 0 : ℕ) : ℝ) = (k : ℝ) := by
            simp [idx, max_eq_left hk1]
          linarith
        exact one_le_tail_lintegral (idx k) ha_idx
      _ ≤ ∑ i ∈ latticeIic n,
            ∫⁻ ω in {ω | a < |counterexampleArray i ω|},
              ‖counterexampleArray i ω‖ₑ ∂counterexampleMeasure :=
        Finset.sum_le_sum_of_subset himg_sub
  have havg_lt :
      ((2 * N : ℕ) : ℝ≥0∞)⁻¹ * ((N + 1 : ℕ) : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ := by
    calc
      ((2 * N : ℕ) : ℝ≥0∞)⁻¹ * ((N + 1 : ℕ) : ℝ≥0∞)
          ≤ (latticeNorm n : ℝ≥0∞)⁻¹ *
              ∑ i ∈ latticeIic n,
                ∫⁻ ω in {ω | a < |counterexampleArray i ω|},
                  ‖counterexampleArray i ω‖ₑ ∂counterexampleMeasure := by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_left hsum_ge zero_le
      _ = cesaroTailAvg counterexampleArray counterexampleMeasure a n :=
        (cesaroTailAvg_def counterexampleArray counterexampleMeasure a n).symm
      _ < (2 : ℝ≥0∞)⁻¹ := ha n
  have h2N_ne_zero : ((2 * N : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2N_ne_top : ((2 * N : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (2 * N)
  have hstep1 :
      ((N + 1 : ℕ) : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ * ((2 * N : ℕ) : ℝ≥0∞) := by
    have hmul := ENNReal.mul_lt_mul_left h2N_ne_zero h2N_ne_top havg_lt
    rwa [mul_comm (((2 * N : ℕ) : ℝ≥0∞)⁻¹), mul_assoc,
      ENNReal.inv_mul_cancel h2N_ne_zero h2N_ne_top, mul_one] at hmul
  have hstep2 :
      (2 : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞) < ((2 * N : ℕ) : ℝ≥0∞) := by
    have hmul := ENNReal.mul_lt_mul_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hstep1
    rwa [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul] at hmul
  have hnat : 2 * (N + 1) < 2 * N := by
    have hcast : ((2 * (N + 1) : ℕ) : ℝ≥0∞) < ((2 * N : ℕ) : ℝ≥0∞) := by
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hstep2
    exact Nat.cast_lt.mp hcast
  omega

/-- Packaged counterexample refuting the literal statement of the de La Vallée Poussin sufficiency
criterion when nonnegativity of $\phi$ on $[0, \infty)$ is omitted. -/
theorem theorem32_i_counterexample_without_nonneg :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Lattice 1 → Ω → ℝ) (φ : ℝ → ℝ),
      (∀ n, Measurable (X n)) ∧
      (∀ n, Integrable (X n) μ) ∧
      Measurable φ ∧
      φ 0 = 0 ∧
      Tendsto (fun t ↦ φ t / t) atTop atTop ∧
      (∀ n, Integrable (fun ω ↦ φ |X n ω|) μ) ∧
      BddAbove (Set.range fun n : Lattice 1 ↦
        (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| ∂μ) ∧
      (∀ n : Lattice 1,
        (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| ∂μ = 1) ∧
      ¬ CesaroUniformIntegrable X μ :=
  ⟨ℝ, inferInstance, counterexampleMeasure, isProbabilityMeasure_counterexampleMeasure,
    counterexampleArray, counterexamplePhi, measurable_counterexampleArray,
    integrable_counterexampleArray, measurable_counterexamplePhi, counterexamplePhi_zero,
    tendsto_counterexamplePhi_div_atTop, integrable_counterexamplePhi_comp,
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (cesaroAvg_counterexamplePhi_eq_one n).le⟩,
    cesaroAvg_counterexamplePhi_eq_one, not_cesaroUniformIntegrable_counterexampleArray⟩

/-- Arbitrary positive dimension $d \ge 1$ counterexample refuting the literal statement of the
de La Vallée Poussin sufficiency criterion when nonnegativity of $\phi$ on $[0, \infty)$ is
omitted. -/
theorem theorem32_i_counterexample_without_nonneg_of_pos {d : ℕ} (hd : 0 < d) :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Lattice d → Ω → ℝ) (φ : ℝ → ℝ),
      (∀ n, Measurable (X n)) ∧
      (∀ n, Integrable (X n) μ) ∧
      Measurable φ ∧
      φ 0 = 0 ∧
      Tendsto (fun t ↦ φ t / t) atTop atTop ∧
      (∀ n, Integrable (fun ω ↦ φ |X n ω|) μ) ∧
      BddAbove (Set.range fun n : Lattice d ↦
        (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| ∂μ) ∧
      (∀ n : Lattice d,
        (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| ∂μ = 1) ∧
      ¬ CesaroUniformIntegrable X μ := by
  let r₀ : Fin d := ⟨0, hd⟩
  let X : Lattice d → ℝ → ℝ := fun n ω ↦ counterexampleArray (fun _ ↦ n r₀) ω
  have hmeas : ∀ n, Measurable (X n) := fun n ↦ measurable_counterexampleArray (fun _ ↦ n r₀)
  have hint : ∀ n, Integrable (X n) counterexampleMeasure := fun n ↦
    integrable_counterexampleArray (fun _ ↦ n r₀)
  have hphi_int : ∀ n, Integrable (fun ω ↦ counterexamplePhi |X n ω|) counterexampleMeasure :=
    fun n ↦ integrable_counterexamplePhi_comp (fun _ ↦ n r₀)
  have havg : ∀ n : Lattice d,
      (latticeNorm n : ℝ)⁻¹ *
        ∑ i ∈ latticeIic n, ∫ ω, counterexamplePhi |X i ω| ∂counterexampleMeasure = 1 := by
    intro n
    have hterm : ∀ i : Lattice d,
        ∫ ω, counterexamplePhi |X i ω| ∂counterexampleMeasure = 1 := fun i ↦
      integral_counterexamplePhi_comp_eq_one (fun _ ↦ i r₀)
    simp_rw [hterm]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_latticeIic]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (latticeNorm_ne_zero n))
  have hnot : ¬ CesaroUniformIntegrable X counterexampleMeasure := by
    intro hCUI
    obtain ⟨a, ha⟩ :=
      cesaroUniformIntegrable_iff_forall_lt.mp hCUI (2 : ℝ≥0∞)⁻¹ (by norm_num)
    obtain ⟨K, hK⟩ := exists_nat_gt a
    let N : ℕ := max K 1
    have hN1 : 1 ≤ N := le_max_right K 1
    have haN : a < (N : ℝ) := lt_of_lt_of_le hK (Nat.cast_le.mpr (le_max_left K 1))
    let n : Lattice d :=
      fun r ↦ if r = r₀ then ⟨2 * N, by omega⟩ else 1
    have hnorm : latticeNorm n = 2 * N := by
      rw [latticeNorm_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
      have hr₀ : (n r₀ : ℕ) = 2 * N := by simp [n]
      have hrest : ∏ r ∈ Finset.univ.erase r₀, (n r : ℕ) = 1 :=
        Finset.prod_eq_one fun r hr ↦ by
          have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
          simp [n, hne]
      rw [hr₀, hrest, mul_one]
    let idx : ℕ → Lattice d := fun k r ↦
      if r = r₀ then ⟨max k 1,
        Nat.succ_le_iff.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right k 1))⟩
      else 1
    let s : Finset ℕ := Finset.Icc N (2 * N)
    have hinj : Set.InjOn idx s := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hk₁1 : 1 ≤ k₁ := hN1.trans (Finset.mem_Icc.mp hk₁).1
      have hk₂1 : 1 ≤ k₂ := hN1.trans (Finset.mem_Icc.mp hk₂).1
      have h0 := congr_arg (fun x : Lattice d ↦ (x r₀ : ℕ)) heq
      simpa [idx, max_eq_left hk₁1, max_eq_left hk₂1] using h0
    have himg_sub : s.image idx ⊆ latticeIic n := by
      intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      have hk1 : 1 ≤ k := hN1.trans (Finset.mem_Icc.mp hk).1
      have hk2N : k ≤ 2 * N := (Finset.mem_Icc.mp hk).2
      refine mem_latticeIic.mpr (lattice_le_iff.mpr fun r ↦ ?_)
      by_cases hr : r = r₀
      · subst hr
        change max k 1 ≤ 2 * N
        omega
      · simp [idx, n, hr]
    have hsum_ge :
        ((N + 1 : ℕ) : ℝ≥0∞) ≤
          ∑ i ∈ latticeIic n,
            ∫⁻ ω in {ω | a < |X i ω|}, ‖X i ω‖ₑ ∂counterexampleMeasure := by
      calc
        ((N + 1 : ℕ) : ℝ≥0∞) = ∑ _k ∈ s, (1 : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
          congr 1
          omega
        _ = ∑ _i ∈ s.image idx, (1 : ℝ≥0∞) :=
          (Finset.sum_image (f := fun _ : Lattice d ↦ (1 : ℝ≥0∞)) hinj).symm
        _ ≤ ∑ i ∈ s.image idx,
              ∫⁻ ω in {ω | a < |X i ω|}, ‖X i ω‖ₑ ∂counterexampleMeasure := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
          have hk1 : 1 ≤ k := hN1.trans (Finset.mem_Icc.mp hk).1
          let i₁ : Lattice 1 := fun _ ↦ idx k r₀
          have ha_idx : a < (((i₁ 0 : ℕ) : ℝ) + 1) := by
            have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1
            have hidx0 : ((i₁ 0 : ℕ) : ℝ) = (k : ℝ) := by
              simp [i₁, idx, max_eq_left hk1]
            linarith
          have hsub_eq : (fun _ : Fin 1 ↦ idx k r₀) = i₁ := rfl
          change (1 : ℝ≥0∞) ≤
            ∫⁻ ω in {ω | a < |counterexampleArray (fun _ ↦ idx k r₀) ω|},
              ‖counterexampleArray (fun _ ↦ idx k r₀) ω‖ₑ ∂counterexampleMeasure
          rw [hsub_eq]
          exact one_le_tail_lintegral i₁ ha_idx
        _ ≤ ∑ i ∈ latticeIic n,
              ∫⁻ ω in {ω | a < |X i ω|}, ‖X i ω‖ₑ ∂counterexampleMeasure :=
          Finset.sum_le_sum_of_subset himg_sub
    have havg_lt :
        ((2 * N : ℕ) : ℝ≥0∞)⁻¹ * ((N + 1 : ℕ) : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ := by
      calc
        ((2 * N : ℕ) : ℝ≥0∞)⁻¹ * ((N + 1 : ℕ) : ℝ≥0∞)
            ≤ (latticeNorm n : ℝ≥0∞)⁻¹ *
                ∑ i ∈ latticeIic n,
                  ∫⁻ ω in {ω | a < |X i ω|}, ‖X i ω‖ₑ ∂counterexampleMeasure := by
          rw [hnorm]
          exact mul_le_mul_of_nonneg_left hsum_ge zero_le
        _ = cesaroTailAvg X counterexampleMeasure a n :=
          (cesaroTailAvg_def X counterexampleMeasure a n).symm
        _ < (2 : ℝ≥0∞)⁻¹ := ha n
    have h2N_ne_zero : ((2 * N : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2N_ne_top : ((2 * N : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (2 * N)
    have hstep1 :
        ((N + 1 : ℕ) : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ * ((2 * N : ℕ) : ℝ≥0∞) := by
      have hmul := ENNReal.mul_lt_mul_left h2N_ne_zero h2N_ne_top havg_lt
      rwa [mul_comm (((2 * N : ℕ) : ℝ≥0∞)⁻¹), mul_assoc,
        ENNReal.inv_mul_cancel h2N_ne_zero h2N_ne_top, mul_one] at hmul
    have hstep2 :
        (2 : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞) < ((2 * N : ℕ) : ℝ≥0∞) := by
      have hmul := ENNReal.mul_lt_mul_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hstep1
      rwa [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul] at hmul
    have hnat : 2 * (N + 1) < 2 * N := by
      have hcast : ((2 * (N + 1) : ℕ) : ℝ≥0∞) < ((2 * N : ℕ) : ℝ≥0∞) := by
        simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hstep2
      exact Nat.cast_lt.mp hcast
    omega
  exact ⟨ℝ, inferInstance, counterexampleMeasure, isProbabilityMeasure_counterexampleMeasure,
    X, counterexamplePhi, hmeas, hint, measurable_counterexamplePhi, counterexamplePhi_zero,
    tendsto_counterexamplePhi_div_atTop, hphi_int,
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (havg n).le⟩, havg, hnot⟩

end Papers.arxiv_2207_11487
