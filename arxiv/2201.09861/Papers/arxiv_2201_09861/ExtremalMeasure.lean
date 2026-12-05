module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Juškevičius, "The sharp form of the
   Kolmogorov–Rogozin inequality and a conjecture of Leader–Radcliffe", arXiv:2201.09861,
   https://arxiv.org/abs/2201.09861, DOI: https://doi.org/10.1112/blms.13132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09861.ArithProgMeasure

/-!
# The Juškevičius Extremal Measure `T(α)`

This module formalizes the Juškevičius extremal probability distributions `T(α)` (`α ∈ (0, 1]`)
as convex mixtures `(1 - τ) ν^(k + 1) + τ ν^k` of step-`2` arithmetic-progression uniform laws
(`arithProgMeasure`).

## Main declarations

* `Papers.arxiv_2201_09861.juskeviciusIntMeasure`,
  `Papers.arxiv_2201_09861.juskeviciusMeasure`: the extremal mixture law
  `T(α) = (1 - τ) ν^(k + 1) + τ ν^k` (`τ = k (k + 1) α - k` for `α ∈ [1 / (k + 1), 1 / k]`),
  with exact length-`2` concentration `α` attained on `(-1, 1]`, `{-1, 0, 1}` specialization on
  `[1 / 2, 1]`, single- and multi-parameter continuity in `α`, strictly decreasing continuous
  variance bijection `(0, 1] → [0, ∞)`, strict frequency bound for non-reciprocal `α ∈ (0, 1)`, and
  concrete evaluations at `α = 1 / 2`, `1 / 3`, and `4 / 9`.

## Source correspondence

Corresponds to `KolmRogArxiv.tex` (`arXiv:2201.09861v1`):
* Lines 134–137: definition of `T(α) = (1 - τ) ν^(k + 1) + τ ν^k`, unit-fraction
  specialization `T(1 / k) = ν^k`, and length-`2` concentration `Q_2(T(α)) = α`.
* Lines 156–165: variance of `T(α)` and `{-1, 0, 1}` specialization for `α ∈ [1 / 2, 1]`.
* Lines 294, 388: continuity of product probabilities of `T_i(α_i)` in `(α_1, ..., α_n)`.
* Lines 321, 331–338: strict frequency bounds and unique variance matching `α ∈ (0, 1]`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Finset Topology ComplexConjugate

namespace Papers.arxiv_2201_09861

noncomputable section

private lemma arithProgIntMeasure_singleton_ne_zero {k : ℕ} {z : ℤ} (hz : z ∈ arithProgSupport k) :
    arithProgIntMeasure k {z} ≠ 0 := by
  rw [arithProgIntMeasure_singleton, ite_eq_left hz]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k)

private lemma integral_intCast_eq_zero_of_map_neg {μ : Measure ℤ} (h : μ.map Neg.neg = μ) :
    ∫ z : ℤ, (z : ℝ) ∂μ = 0 := by
  have hsymm : ∫ z : ℤ, (z : ℝ) ∂μ = -∫ z : ℤ, (z : ℝ) ∂μ := by
    conv_lhs => rw [← h]
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    simp [integral_neg]
  linarith

private lemma cexp_mul_I_ne_one_of_abs_lt_two_pi {s : ℝ} (hs : |s| < 2 * Real.pi) (hs0 : s ≠ 0) :
    Complex.exp ((s : ℂ) * Complex.I) ≠ 1 := by
  intro hexp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have him := congrArg Complex.im hn
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_one, mul_zero, add_zero, zero_add, sub_zero] at him
  have hbs := abs_lt.mp hs
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · have hn_le : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn_neg
    nlinarith [hbs.1, Real.pi_pos]
  · simp only [Int.cast_zero, zero_mul] at him; exact hs0 (by linarith)
  · have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    nlinarith [hbs.2, Real.pi_pos]

private lemma cexp_mul_I_ne_one_of_mem_Icc_pi {t : ℝ} (ht : t ∈ Set.Icc (-Real.pi) Real.pi)
    (ht0 : t ≠ 0) :
    Complex.exp ((t : ℂ) * Complex.I) ≠ 1 :=
  cexp_mul_I_ne_one_of_abs_lt_two_pi
    (abs_lt.mpr ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩) ht0

private lemma measure_map_linear {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (a b : ℝ≥0∞) (μ ν : Measure α) :
    (a • μ + b • ν).map f = a • μ.map f + b • ν.map f := by
  ext s hs; simp [Measure.map_apply hf hs]

private lemma measureReal_smul_add_smul {α : Type*} [MeasurableSpace α] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : Set α) :
    (ENNReal.ofReal a • μ + ENNReal.ofReal b • ν).real s = a * μ.real s + b * ν.real s := by
  rw [measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ s))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν s)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb,
    ← measureReal_def, ← measureReal_def]

/-- The Juškevičius extremal integer-valued measure `T(α)` on `ℤ`: zero for `α ≤ 0`, `ν^1` for
`1 ≤ α`, and `(1 - τ) ν^(k + 1) + τ ν^k` for `0 < α < 1` where `k = ⌊1 / α⌋₊` and
`τ = k (k + 1) α - k`. -/
def juskeviciusIntMeasure (α : ℝ) : Measure ℤ :=
  if α ≤ 0 then 0
  else if 1 ≤ α then arithProgIntMeasure 1
  else
    let k := ⌊1 / α⌋₊
    let τ := (k : ℝ) * ((k : ℝ) + 1) * α - (k : ℝ)
    ENNReal.ofReal (1 - τ) • arithProgIntMeasure (k + 1) +
      ENNReal.ofReal τ • arithProgIntMeasure k

/-- Definitional expansion of `juskeviciusIntMeasure`. -/
theorem juskeviciusIntMeasure_def (α : ℝ) :
    juskeviciusIntMeasure α =
      if α ≤ 0 then 0
      else if 1 ≤ α then arithProgIntMeasure 1
      else
        let k := ⌊1 / α⌋₊
        let τ := (k : ℝ) * ((k : ℝ) + 1) * α - (k : ℝ)
        ENNReal.ofReal (1 - τ) • arithProgIntMeasure (k + 1) +
          ENNReal.ofReal τ • arithProgIntMeasure k :=
  rfl

/-- The Juškevičius extremal probability distribution `T(α)` on `ℝ`, defined as the pushforward of
`juskeviciusIntMeasure α` under `Int.cast : ℤ → ℝ`. -/
def juskeviciusMeasure (α : ℝ) : Measure ℝ :=
  (juskeviciusIntMeasure α).map (Int.cast : ℤ → ℝ)

/-- Definitional expansion of `juskeviciusMeasure`. -/
theorem juskeviciusMeasure_def (α : ℝ) :
    juskeviciusMeasure α = (juskeviciusIntMeasure α).map (Int.cast : ℤ → ℝ) :=
  rfl

theorem juskeviciusIntMeasure_of_nonpos {α : ℝ} (hα : α ≤ 0) : juskeviciusIntMeasure α = 0 := by
  rw [juskeviciusIntMeasure, ite_eq_left hα]

theorem juskeviciusMeasure_of_nonpos {α : ℝ} (hα : α ≤ 0) : juskeviciusMeasure α = 0 := by
  rw [juskeviciusMeasure, juskeviciusIntMeasure_of_nonpos hα, Measure.map_zero]

theorem juskeviciusIntMeasure_of_one_le {α : ℝ} (hα : 1 ≤ α) :
    juskeviciusIntMeasure α = arithProgIntMeasure 1 := by
  rw [juskeviciusIntMeasure, ite_eq_right (by linarith), ite_eq_left hα]

theorem juskeviciusMeasure_of_one_le {α : ℝ} (hα : 1 ≤ α) :
    juskeviciusMeasure α = arithProgMeasure 1 := by
  rw [juskeviciusMeasure, juskeviciusIntMeasure_of_one_le hα, arithProgMeasure_def]

@[simp] theorem juskeviciusIntMeasure_one : juskeviciusIntMeasure 1 = arithProgIntMeasure 1 :=
  juskeviciusIntMeasure_of_one_le le_rfl

@[simp] theorem juskeviciusMeasure_one : juskeviciusMeasure 1 = arithProgMeasure 1 :=
  juskeviciusMeasure_of_one_le le_rfl

/-- Every `α ∈ (0, 1]` lies in `[1 / (k + 1), 1 / k]` for some `k ≥ 1`. -/
theorem exists_nat_mem_Icc_of_mem_Ioc {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    ∃ k : ℕ, 1 ≤ k ∧ α ∈ Set.Icc (1 / ((k : ℝ) + 1)) (1 / (k : ℝ)) := by
  rcases eq_or_lt_of_le hα.2 with rfl | hlt
  · exact ⟨1, le_rfl, by norm_num⟩
  · let k := ⌊1 / α⌋₊
    have hdiv_gt : 1 < 1 / α := (one_lt_div hα.1).mpr hlt
    have hk : 1 ≤ k := Nat.le_floor (by exact_mod_cast hdiv_gt.le)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine ⟨k, hk, (div_le_iff₀ hk1_pos).mpr ?_, (le_div_iff₀ hk_pos).mpr ?_⟩
    · have := (div_lt_iff₀ hα.1).mp (Nat.lt_floor_add_one (1 / α)); linarith
    · have := (le_div_iff₀ hα.1).mp (Nat.floor_le (a := 1 / α) (by positivity)); linarith

/-- For `1 ≤ k` and `α ∈ [1 / (k + 1), 1 / k]`, the mixture weight `τ = k (k + 1) α - k` lies in
`[0, 1]`. -/
theorem juskeviciusMixtureWeight_mem_Icc {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα : α ∈ Set.Icc (1 / ((k : ℝ) + 1)) (1 / (k : ℝ))) :
    (k : ℝ) * ((k : ℝ) + 1) * α - (k : ℝ) ∈ Set.Icc 0 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlo : 1 ≤ ((k : ℝ) + 1) * α := by have := (div_le_iff₀ hk1_pos).mp hα.1; linarith
  have hhi : (k : ℝ) * α ≤ 1 := by have := (le_div_iff₀ hk_pos).mp hα.2; linarith
  constructor <;> nlinarith

/-- Exact mixture characterization of `juskeviciusIntMeasure α` on `[1 / (k + 1), 1 / k]`
(including both endpoints): with `τ = k (k + 1) α - k`, `0 ≤ τ ≤ 1` and
`juskeviciusIntMeasure α = (1 - τ) • ν^(k + 1) + τ • ν^k`. -/
theorem juskeviciusIntMeasure_eq_of_mem_Icc {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα : α ∈ Set.Icc (1 / ((k : ℝ) + 1)) (1 / (k : ℝ))) :
    let τ := (k : ℝ) * ((k : ℝ) + 1) * α - (k : ℝ)
    (0 ≤ τ ∧ τ ≤ 1) ∧
      juskeviciusIntMeasure α =
        ENNReal.ofReal (1 - τ) • arithProgIntMeasure (k + 1) +
          ENNReal.ofReal τ • arithProgIntMeasure k := by
  intro τ
  refine ⟨juskeviciusMixtureWeight_mem_Icc hk hα, ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα.1
  by_cases h1 : 1 ≤ α
  · have hk_le : (k : ℝ) ≤ 1 := (one_le_div hk_pos).mp (h1.trans hα.2)
    have hk_eq : k = 1 := Nat.le_antisymm (by exact_mod_cast hk_le) hk
    subst hk_eq
    have hα_eq : α = 1 := le_antisymm (by simpa using hα.2) h1
    subst hα_eq
    have hτ1 : τ = 1 := by dsimp only [τ]; ring
    rw [juskeviciusIntMeasure_one, hτ1]; simp
  · rw [juskeviciusIntMeasure, ite_eq_right hα_pos.not_ge, ite_eq_right h1]
    rcases eq_or_lt_of_le hα.1 with rfl | hgt
    · have hfl : ⌊1 / (1 / ((k : ℝ) + 1))⌋₊ = k + 1 := by
        rw [show 1 / (1 / ((k : ℝ) + 1)) = ((k + 1 : ℕ) : ℝ) by push_cast; field_simp,
          Nat.floor_natCast]
      have hτ0 : τ = 0 := by dsimp only [τ]; field_simp; ring
      dsimp only
      rw [hfl, hτ0, show ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) *
        (1 / ((k : ℝ) + 1)) - ((k + 1 : ℕ) : ℝ) = 1 by push_cast; field_simp; ring]
      simp
    · have hfl : ⌊1 / α⌋₊ = k := by
        rw [Nat.floor_eq_iff (by positivity)]
        refine ⟨(le_div_iff₀ hα_pos).mpr ?_, (div_lt_iff₀ hα_pos).mpr ?_⟩
        · have := (le_div_iff₀ hk_pos).mp hα.2; linarith
        · have := (div_lt_iff₀ hk1_pos).mp hgt; linarith
      dsimp only [τ]; rw [hfl]

/-- Exact mixture characterization of `juskeviciusMeasure α` on `[1 / (k + 1), 1 / k]`
(including both endpoints). -/
theorem juskeviciusMeasure_eq_of_mem_Icc {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα : α ∈ Set.Icc (1 / ((k : ℝ) + 1)) (1 / (k : ℝ))) :
    let τ := (k : ℝ) * ((k : ℝ) + 1) * α - (k : ℝ)
    (0 ≤ τ ∧ τ ≤ 1) ∧
      juskeviciusMeasure α =
        ENNReal.ofReal (1 - τ) • arithProgMeasure (k + 1) +
          ENNReal.ofReal τ • arithProgMeasure k := by
  intro τ
  obtain ⟨hτ, heq⟩ := juskeviciusIntMeasure_eq_of_mem_Icc hk hα
  exact ⟨hτ, by rw [juskeviciusMeasure, heq, measure_map_linear (measurable_of_countable _),
    arithProgMeasure_def, arithProgMeasure_def]⟩

/-- At `α = 1 / k` (`1 ≤ k`), `juskeviciusIntMeasure (1 / k) = arithProgIntMeasure k`. -/
theorem juskeviciusIntMeasure_inv_nat {k : ℕ} (hk : 1 ≤ k) :
    juskeviciusIntMeasure (1 / (k : ℝ)) = arithProgIntMeasure k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hmem : 1 / (k : ℝ) ∈ Set.Icc (1 / ((k : ℝ) + 1)) (1 / (k : ℝ)) :=
    ⟨one_div_le_one_div_of_le hk_pos (by linarith), le_rfl⟩
  obtain ⟨_, heq⟩ := juskeviciusIntMeasure_eq_of_mem_Icc hk hmem
  rw [heq, show (k : ℝ) * ((k : ℝ) + 1) * (1 / (k : ℝ)) - (k : ℝ) = 1 by field_simp; ring]
  simp

/-- At `α = 1 / k` (`1 ≤ k`), `juskeviciusMeasure (1 / k) = arithProgMeasure k`. -/
theorem juskeviciusMeasure_inv_nat {k : ℕ} (hk : 1 ≤ k) :
    juskeviciusMeasure (1 / (k : ℝ)) = arithProgMeasure k := by
  rw [juskeviciusMeasure, juskeviciusIntMeasure_inv_nat hk, arithProgMeasure_def]

/-- For every `0 < α`, `juskeviciusIntMeasure α` is a probability measure on `ℤ`. -/
theorem isProbabilityMeasure_juskeviciusIntMeasure {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (juskeviciusIntMeasure α) := by
  rcases le_or_gt 1 α with h1 | hlt
  · rw [juskeviciusIntMeasure_of_one_le h1]; infer_instance
  · obtain ⟨k, hk, hmem⟩ := exists_nat_mem_Icc_of_mem_Ioc ⟨hα, hlt.le⟩
    obtain ⟨⟨hτ0, hτ1⟩, heq⟩ := juskeviciusIntMeasure_eq_of_mem_Icc hk hmem
    have := isProbabilityMeasure_arithProgIntMeasure hk
    constructor
    rw [heq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, measure_univ,
      measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) hτ0]
    norm_num

/-- For every `0 < α`, `juskeviciusMeasure α` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_juskeviciusMeasure {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (juskeviciusMeasure α) := by
  have := isProbabilityMeasure_juskeviciusIntMeasure hα
  exact ⟨by rw [juskeviciusMeasure, Measure.map_apply (measurable_of_countable _) .univ,
    Set.preimage_univ, measure_univ]⟩

/-- `juskeviciusIntMeasure α` is finite for every `α : ℝ`. -/
instance instIsFiniteMeasureJuskeviciusIntMeasure (α : ℝ) :
    IsFiniteMeasure (juskeviciusIntMeasure α) := by
  rcases le_or_gt α 0 with hle | hgt
  · rw [juskeviciusIntMeasure_of_nonpos hle]; infer_instance
  · have := isProbabilityMeasure_juskeviciusIntMeasure hgt; infer_instance

/-- `juskeviciusMeasure α` is finite for every `α : ℝ`. -/
instance instIsFiniteMeasureJuskeviciusMeasure (α : ℝ) :
    IsFiniteMeasure (juskeviciusMeasure α) := by
  rw [juskeviciusMeasure]; infer_instance

private lemma juskeviciusIntMeasure_compl_Icc_eq_zero {α : ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hα : α ∈ Set.Ioc 0 1) (hK_bound : 1 / ((K : ℝ) + 1) ≤ α) :
    juskeviciusIntMeasure α (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ)ᶜ = 0 := by
  have h_of_Icc : ∀ {m : ℕ}, 1 ≤ m → m ≤ K →
      α ∈ Set.Icc (1 / ((m : ℝ) + 1)) (1 / (m : ℝ)) →
      juskeviciusIntMeasure α (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ)ᶜ = 0 := by
    intro m hm hmK hmem
    obtain ⟨_, heq⟩ := juskeviciusIntMeasure_eq_of_mem_Icc hm hmem
    have hsub : ∀ j ≤ K + 1, (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ)ᶜ ⊆
        (arithProgSupport j : Set ℤ)ᶜ := fun j hj z hz hmem_j ↦
      hz (by
        have hb := Finset.mem_Icc.mp (arithProgSupport_subset_Icc j (Finset.mem_coe.mp hmem_j))
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    rw [heq, add_apply, smul_apply, smul_apply,
      measure_mono_null (hsub (m + 1) (by omega)) (arithProgIntMeasure_compl_support (m + 1)),
      measure_mono_null (hsub m (by omega)) (arithProgIntMeasure_compl_support m),
      smul_zero, smul_zero, add_zero]
  rcases le_or_gt α (1 / (K : ℝ)) with hle | hgt
  · exact h_of_Icc hK le_rfl ⟨hK_bound, hle⟩
  · obtain ⟨m, hm, hmem⟩ := exists_nat_mem_Icc_of_mem_Ioc hα
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm_lt_K : m < K := by
      exact_mod_cast (one_div_lt_one_div hK_pos hm_pos).mp (hgt.trans_le hmem.2)
    exact h_of_Icc hm hm_lt_K.le hmem

/-! ### Symmetry, length-2 interval concentration, and `[1 / 2, 1]` specialization -/

/-- Negation symmetry of `juskeviciusIntMeasure α`. -/
@[simp]
theorem map_neg_juskeviciusIntMeasure (α : ℝ) :
    (juskeviciusIntMeasure α).map Neg.neg = juskeviciusIntMeasure α := by
  rcases le_or_gt α 0 with hle | hgt
  · rw [juskeviciusIntMeasure_of_nonpos hle, Measure.map_zero]
  · rcases le_or_gt 1 α with h1 | hlt
    · rw [juskeviciusIntMeasure_of_one_le h1, map_neg_arithProgIntMeasure]
    · obtain ⟨k, hk, hmem⟩ := exists_nat_mem_Icc_of_mem_Ioc ⟨hgt, hlt.le⟩
      obtain ⟨_, heq⟩ := juskeviciusIntMeasure_eq_of_mem_Icc hk hmem
      rw [heq, measure_map_linear measurable_neg, map_neg_arithProgIntMeasure,
        map_neg_arithProgIntMeasure]

/-- Negation symmetry of `juskeviciusMeasure α`. -/
@[simp]
theorem map_neg_juskeviciusMeasure (α : ℝ) :
    (juskeviciusMeasure α).map Neg.neg = juskeviciusMeasure α := by
  rw [juskeviciusMeasure, Measure.map_map measurable_neg (measurable_of_countable _),
    show (Neg.neg : ℝ → ℝ) ∘ (Int.cast : ℤ → ℝ) = (Int.cast : ℤ → ℝ) ∘ (Neg.neg : ℤ → ℤ) by
      ext z; simp,
    ← Measure.map_map (measurable_of_countable _) measurable_neg, map_neg_juskeviciusIntMeasure]

/-- For `α ∈ (0, 1]`, `{0, 1}` has exact `juskeviciusIntMeasure α`-mass `α`. -/
theorem juskeviciusIntMeasure_real_pair_zero_one {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    (juskeviciusIntMeasure α).real ({0, 1} : Set ℤ) = α := by
  obtain ⟨k, hk, hmem⟩ := exists_nat_mem_Icc_of_mem_Ioc hα
  obtain ⟨⟨hτ0, hτ1⟩, heq⟩ := juskeviciusIntMeasure_eq_of_mem_Icc hk hmem
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [heq, measureReal_smul_add_smul (by linarith) hτ0,
    arithProgIntMeasure_real_pair_zero_one (by omega), arithProgIntMeasure_real_pair_zero_one hk]
  push_cast; field_simp; ring

/-- For `α ∈ (0, 1]`, `(-1, 1]` has exact `juskeviciusMeasure α`-mass `α`. -/
theorem juskeviciusMeasure_real_Ioc_neg_one_one {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    (juskeviciusMeasure α).real (Set.Ioc (-1) 1) = α := by
  obtain ⟨k, hk, hmem⟩ := exists_nat_mem_Icc_of_mem_Ioc hα
  obtain ⟨⟨hτ0, hτ1⟩, heq⟩ := juskeviciusMeasure_eq_of_mem_Icc hk hmem
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [heq, measureReal_smul_add_smul (by linarith) hτ0,
    arithProgMeasure_real_Ioc_neg_one_one (by omega), arithProgMeasure_real_Ioc_neg_one_one hk]
  push_cast; field_simp; ring

/-- For `α ∈ (0, 1]` and every `x : ℝ`, `(juskeviciusMeasure α).real (Set.Ioc x (x + 2)) ≤ α`. -/
theorem juskeviciusMeasure_real_Ioc_add_two_le {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (x : ℝ) :
    (juskeviciusMeasure α).real (Set.Ioc x (x + 2)) ≤ α := by
  obtain ⟨k, hk, hmem⟩ := exists_nat_mem_Icc_of_mem_Ioc hα
  obtain ⟨⟨hτ0, hτ1⟩, heq⟩ := juskeviciusMeasure_eq_of_mem_Icc hk hmem
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [heq, measureReal_smul_add_smul (by linarith) hτ0]
  refine (add_le_add (mul_le_mul_of_nonneg_left
      (arithProgMeasure_real_Ioc_add_two_le (k := k + 1) (by omega) x) (by linarith))
    (mul_le_mul_of_nonneg_left (arithProgMeasure_real_Ioc_add_two_le hk x) hτ0)).trans_eq ?_
  push_cast; field_simp; ring

private lemma juskeviciusIntMeasure_real_singleton_of_mem_Icc_half_one {α : ℝ}
    (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) (z : ℤ) :
    (juskeviciusIntMeasure α).real {z} =
      (2 - 2 * α) * (if z ∈ ({-1, 1} : Finset ℤ) then (1 / 2 : ℝ) else 0) +
        (2 * α - 1) * (if z ∈ ({0} : Finset ℤ) then (1 : ℝ) else 0) := by
  have hmem : α ∈ Set.Icc (1 / (((1 : ℕ) : ℝ) + 1)) (1 / ((1 : ℕ) : ℝ)) := by norm_num; exact hα
  obtain ⟨⟨hτ0, hτ1⟩, heq⟩ := juskeviciusIntMeasure_eq_of_mem_Icc (k := 1) le_rfl hmem
  rw [heq, measureReal_smul_add_smul (by linarith) hτ0, arithProgIntMeasure_real_singleton,
    arithProgIntMeasure_real_singleton, arithProgSupport_two, arithProgSupport_one]
  push_cast; ring_nf

/-- For `α ∈ [1 / 2, 1]`, `juskeviciusIntMeasure α` assigns mass `2 α - 1` to `{0}`. -/
theorem juskeviciusIntMeasure_real_singleton_zero_of_mem_Icc {α : ℝ}
    (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) :
    (juskeviciusIntMeasure α).real {0} = 2 * α - 1 := by
  rw [juskeviciusIntMeasure_real_singleton_of_mem_Icc_half_one hα 0]; norm_num

/-- For `α ∈ [1 / 2, 1]`, `juskeviciusIntMeasure α` assigns mass `1 - α` to `{1}`. -/
theorem juskeviciusIntMeasure_real_singleton_one_of_mem_Icc {α : ℝ}
    (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) :
    (juskeviciusIntMeasure α).real {1} = 1 - α := by
  rw [juskeviciusIntMeasure_real_singleton_of_mem_Icc_half_one hα 1]; norm_num; ring

/-- For `α ∈ [1 / 2, 1]`, `juskeviciusIntMeasure α` assigns mass `1 - α` to `{-1}`. -/
theorem juskeviciusIntMeasure_real_singleton_neg_one_of_mem_Icc {α : ℝ}
    (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) :
    (juskeviciusIntMeasure α).real {-1} = 1 - α := by
  rw [juskeviciusIntMeasure_real_singleton_of_mem_Icc_half_one hα (-1)]; norm_num; ring

/-- For `α ∈ [1 / 2, 1]`, `juskeviciusIntMeasure α` is supported inside `{-1, 0, 1}`. -/
theorem juskeviciusIntMeasure_compl_three_point_of_mem_Icc {α : ℝ}
    (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) :
    juskeviciusIntMeasure α ({-1, 0, 1} : Set ℤ)ᶜ = 0 := by
  have heq_set : ({-1, 0, 1} : Set ℤ) = (Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) : Set ℤ) := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_Icc]
    omega
  rw [heq_set]
  exact juskeviciusIntMeasure_compl_Icc_eq_zero (K := 1) le_rfl ⟨by linarith [hα.1], hα.2⟩
    (by norm_num; exact hα.1)

/-! ### Continuity in `α` -/

private lemma continuousOn_Ioc_zero_one_of_forall_Icc {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (hf : ∀ k : ℕ, 1 ≤ k → ContinuousOn f (Set.Icc (1 / ((k : ℝ) + 1)) (1 / (k : ℝ)))) :
    ContinuousOn f (Set.Ioc 0 1) := by
  intro α₀ hα₀
  rcases lt_or_ge (1 / 2 : ℝ) α₀ with hhalf | hhalf
  · have hset : Set.Icc (1 / (((1 : ℕ) : ℝ) + 1)) (1 / ((1 : ℕ) : ℝ)) = Set.Icc (1 / 2 : ℝ) 1 := by
      norm_num
    have hI1 : ContinuousOn f (Set.Icc (1 / 2 : ℝ) 1) := hset ▸ hf 1 le_rfl
    refine (hI1.continuousWithinAt ⟨hhalf.le, hα₀.2⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Ioi (1 / 2 : ℝ), Ioi_mem_nhds hhalf, fun x hx ↦ ⟨hx.1.le, hx.2.2⟩⟩
  · let k := ⌊1 / α₀⌋₊
    have hdiv_ge : ((2 : ℕ) : ℝ) ≤ 1 / α₀ := by
      rw [Nat.cast_ofNat, le_div_iff₀ hα₀.1]; linarith
    have hk : 2 ≤ k := Nat.le_floor hdiv_ge
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlo : 1 / ((k : ℝ) + 1) < α₀ := by
      rw [div_lt_iff₀ hk1_pos]
      have := (div_lt_iff₀ hα₀.1).mp (Nat.lt_floor_add_one (1 / α₀)); linarith
    have hmid : α₀ ≤ 1 / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      have := (le_div_iff₀ hα₀.1).mp (Nat.floor_le (a := 1 / α₀) (by positivity)); linarith
    have hhi : α₀ < 1 / ((k - 1 : ℕ) : ℝ) :=
      hmid.trans_lt (one_div_lt_one_div_of_lt hkm1_pos (by exact_mod_cast (by omega : k - 1 < k)))
    let U := Set.Icc (1 / ((k : ℝ) + 1)) (1 / (k : ℝ)) ∪
      Set.Icc (1 / (k : ℝ)) (1 / ((k - 1 : ℕ) : ℝ))
    have hU_cont : ContinuousOn f U := by
      rw [continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
      refine ⟨hf k (by omega), ?_⟩
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) :=
        by exact_mod_cast Nat.sub_add_cancel (by omega)
      simpa [hcast] using hf (k - 1) (by omega)
    have hU_nhds : U ∈ 𝓝 α₀ :=
      Filter.mem_of_superset (Ioo_mem_nhds hlo hhi) fun x hx ↦
        if hx_le : x ≤ 1 / (k : ℝ) then Or.inl ⟨hx.1.le, hx_le⟩
        else Or.inr ⟨(not_le.mp hx_le).le, hx.2.le⟩
    exact (hU_cont.continuousAt hU_nhds).continuousWithinAt

/-- Single-parameter continuity: for each `z : ℤ`, `α ↦ (juskeviciusIntMeasure α).real {z}` is
continuous on `(0, 1]`. -/
theorem continuousOn_juskeviciusIntMeasure_real_singleton (z : ℤ) :
    ContinuousOn (fun α : ℝ ↦ (juskeviciusIntMeasure α).real {z}) (Set.Ioc 0 1) := by
  refine continuousOn_Ioc_zero_one_of_forall_Icc fun k hk ↦ ?_
  let g : ℝ → ℝ := fun α ↦
    (1 - ((k : ℝ) * ((k : ℝ) + 1) * α - (k : ℝ))) * (arithProgIntMeasure (k + 1)).real {z} +
      ((k : ℝ) * ((k : ℝ) + 1) * α - (k : ℝ)) * (arithProgIntMeasure k).real {z}
  refine (by fun_prop : Continuous g).continuousOn.congr fun α hα ↦ ?_
  obtain ⟨⟨hτ0, hτ1⟩, heq⟩ := juskeviciusIntMeasure_eq_of_mem_Icc hk hα
  rw [heq, measureReal_smul_add_smul (by linarith) hτ0]

private lemma measureReal_coe_finset {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (ν : Measure β) [IsFiniteMeasure ν] (T : Finset β) :
    ν.real (T : Set β) = ∑ z ∈ T, ν.real {z} := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq,
      measureReal_union (Set.disjoint_singleton_left.mpr (by simpa using ha)) s.measurableSet,
      Finset.sum_insert ha, ih]

/-- Multi-parameter continuity: for any finite index type `ι` (in particular `Fin n`) and any set
`s : Set (ι → ℤ)`, `α ↦ (Measure.pi (fun i ↦ juskeviciusIntMeasure (α i))).real s` is continuous on
`{α | ∀ i, α i ∈ (0, 1]}`. -/
theorem continuousOn_pi_juskeviciusIntMeasure_real {ι : Type*} [Fintype ι] (s : Set (ι → ℤ)) :
    ContinuousOn (fun α : ι → ℝ ↦ (Measure.pi (fun i ↦ juskeviciusIntMeasure (α i))).real s)
      {α | ∀ i, α i ∈ Set.Ioc 0 1} := by
  classical
  let D : Set (ι → ℝ) := {α | ∀ i, α i ∈ Set.Ioc 0 1}
  intro α₀ hα₀
  let c : ℝ :=
    if h : (Finset.univ : Finset ι).Nonempty then
      ((Finset.univ : Finset ι).inf' h α₀) / 2
    else 1 / 2
  have hc_pos : 0 < c := by
    dsimp only [c]; split_ifs with h
    · exact half_pos ((Finset.lt_inf'_iff h).mpr fun i _ ↦ (hα₀ i).1)
    · positivity
  have hc_lt : ∀ i : ι, c < α₀ i := fun i ↦ by
    have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
    dsimp only [c]; rw [dite_eq_left hne]
    linarith [Finset.inf'_le α₀ (Finset.mem_univ i),
      (Finset.lt_inf'_iff hne).mpr fun j _ ↦ (hα₀ j).1]
  let K : ℕ := ⌊1 / c⌋₊ + 1
  let box : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let B : Finset (ι → ℤ) := Fintype.piFinset (fun _ : ι ↦ box)
  let Bs : Finset (ι → ℤ) := B.filter (· ∈ s)
  let F : (ι → ℝ) → ℝ := fun α ↦ ∑ z ∈ Bs, ∏ i : ι, (juskeviciusIntMeasure (α i)).real {z i}
  have hprod_cwa : ∀ z : ι → ℤ,
      ContinuousWithinAt (fun α : ι → ℝ ↦ ∏ i : ι, (juskeviciusIntMeasure (α i)).real {z i})
        D α₀ := fun z ↦ by
    suffices ∀ S : Finset ι, ContinuousWithinAt
        (fun α : ι → ℝ ↦ ∏ i ∈ S, (juskeviciusIntMeasure (α i)).real {z i}) D α₀ from
      this Finset.univ
    intro S; induction S using Finset.induction with
    | empty => simpa using continuousWithinAt_const
    | insert i T hi ih =>
      simp_rw [Finset.prod_insert hi]
      have hi_cont : ContinuousOn
          (fun α : ι → ℝ ↦ (juskeviciusIntMeasure (α i)).real {z i}) D :=
        (continuousOn_juskeviciusIntMeasure_real_singleton (z i)).comp
          (continuous_apply i).continuousOn (fun α hα ↦ hα i)
      exact (hi_cont.continuousWithinAt hα₀).mul ih
  have hF_cwa : ContinuousWithinAt F D α₀ := by
    suffices ∀ T : Finset (ι → ℤ), ContinuousWithinAt
        (fun α : ι → ℝ ↦ ∑ z ∈ T, ∏ i : ι, (juskeviciusIntMeasure (α i)).real {z i}) D α₀ from
      this Bs
    intro T; induction T using Finset.induction with
    | empty => simpa using continuousWithinAt_const
    | insert z T hz ih => simp_rw [Finset.sum_insert hz]; exact (hprod_cwa z).add ih
  let W : Set (ι → ℝ) := {α | ∀ i : ι, c < α i}
  have hW_open : IsOpen W := by
    rw [show W = ⋂ i : ι, (fun α : ι → ℝ ↦ α i) ⁻¹' Set.Ioi c by ext α; simp [W]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)
  have hW_nhds : W ∩ D ∈ 𝓝[D] α₀ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨W, hW_open.mem_nhds hc_lt, Set.Subset.rfl⟩
  have h_eq : ∀ α ∈ W ∩ D,
      (Measure.pi (fun i ↦ juskeviciusIntMeasure (α i))).real s = F α := fun α hα ↦ by
    have : ∀ i : ι, IsProbabilityMeasure (juskeviciusIntMeasure (α i)) :=
      fun i ↦ isProbabilityMeasure_juskeviciusIntMeasure (hα.2 i).1
    let ν : Measure (ι → ℤ) := Measure.pi (fun i ↦ juskeviciusIntMeasure (α i))
    have hν_box : ∀ i : ι, juskeviciusIntMeasure (α i) (box : Set ℤ) = 1 := fun i ↦ by
      have hcK : 1 / ((K : ℝ) + 1) ≤ c := by
        have hfl : 1 / c < (K : ℝ) + 1 := by
          dsimp only [K]; push_cast; linarith [Nat.lt_floor_add_one (1 / c)]
        rw [div_le_iff₀ (by positivity)]; have := (div_lt_iff₀ hc_pos).mp hfl; linarith
      exact (prob_compl_eq_zero_iff box.measurableSet).mp
        (juskeviciusIntMeasure_compl_Icc_eq_zero (by omega) (hα.2 i) (hcK.trans (hα.1 i).le))
    have hν_Bc : ν (B : Set (ι → ℤ))ᶜ = 0 := (prob_compl_eq_zero_iff B.measurableSet).mpr <| by
      rw [show (B : Set (ι → ℤ)) = Set.univ.pi (fun _ : ι ↦ (box : Set ℤ)) by ext z; simp [B],
        Measure.pi_pi]; simp [hν_box]
    have hν_eq : ν s = ν (Bs : Set (ι → ℤ)) := by
      rw [show (Bs : Set (ι → ℤ)) = s ∩ (B : Set (ι → ℤ)) by ext z; simp [Bs, and_comm]]
      refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
      have hsub : s ⊆ s ∩ (B : Set (ι → ℤ)) ∪ (B : Set (ι → ℤ))ᶜ := fun z hz ↦
        if hzB : z ∈ (B : Set (ι → ℤ)) then Or.inl ⟨hz, hzB⟩ else Or.inr hzB
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [hν_Bc]))
    rw [show ν.real s = ν.real (Bs : Set (ι → ℤ)) by simp only [measureReal_def, hν_eq],
      measureReal_coe_finset ν Bs]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp only [ν]; rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    simp_rw [← measureReal_def]
  exact hF_cwa.congr_of_eventuallyEq (Filter.eventually_of_mem hW_nhds h_eq)
    (h_eq α₀ ⟨hc_lt, hα₀⟩)

/-! ### Mean, `MemLp`, variance, strict monotonicity, bijection, and frequency bound of `T(α)` -/

/-- `(Int.cast : ℤ → ℝ)` belongs to `L^p(juskeviciusIntMeasure α)` for every `α : ℝ` and
`p : ℝ≥0∞`. -/
theorem memLp_intCast_juskeviciusIntMeasure (α : ℝ) (p : ℝ≥0∞) :
    MemLp (Int.cast : ℤ → ℝ) p (juskeviciusIntMeasure α) := by
  rcases le_or_gt α 0 with hle | hgt
  · rw [juskeviciusIntMeasure_of_nonpos hle]; simp
  · rcases le_or_gt 1 α with h1 | hlt
    · rw [juskeviciusIntMeasure_of_one_le h1]
      exact memLp_intCast_arithProgIntMeasure 1 p
    · let K : ℕ := ⌊1 / α⌋₊ + 1
      refine MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable (K : ℝ) ?_
      have hK_le : 1 / ((K : ℝ) + 1) ≤ α := by
        have hfl : 1 / α < (K : ℝ) + 1 := by
          dsimp only [K]; push_cast; linarith [Nat.lt_floor_add_one (1 / α)]
        have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
        rw [div_le_iff₀ hK1_pos]; have := (div_lt_iff₀ hgt).mp hfl; linarith
      rw [ae_iff]
      refine measure_mono_null ?_
        (juskeviciusIntMeasure_compl_Icc_eq_zero (K := K) (by omega) ⟨hgt, hlt.le⟩ hK_le)
      intro z hz hmem; apply hz
      rw [Finset.mem_coe, Finset.mem_Icc] at hmem
      rw [Real.norm_eq_abs, ← Int.cast_abs]
      exact_mod_cast abs_le.mpr hmem

/-- The identity belongs to `L^p(juskeviciusMeasure α)` for every `α : ℝ` and `p : ℝ≥0∞`. -/
theorem memLp_id_juskeviciusMeasure (α : ℝ) (p : ℝ≥0∞) :
    MemLp id p (juskeviciusMeasure α) := by
  rw [juskeviciusMeasure, memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  exact memLp_intCast_juskeviciusIntMeasure α p

/-- `juskeviciusIntMeasure α` has mean `0` for every `α : ℝ`. -/
@[simp]
theorem integral_intCast_juskeviciusIntMeasure (α : ℝ) :
    ∫ z : ℤ, (z : ℝ) ∂(juskeviciusIntMeasure α) = 0 :=
  integral_intCast_eq_zero_of_map_neg (map_neg_juskeviciusIntMeasure α)

/-- `juskeviciusMeasure α` has mean `0` for every `α : ℝ`. -/
@[simp]
theorem integral_id_juskeviciusMeasure (α : ℝ) :
    ∫ x : ℝ, x ∂(juskeviciusMeasure α) = 0 := by
  rw [juskeviciusMeasure,
    integral_map (f := fun x : ℝ ↦ x) (measurable_of_countable _).aemeasurable
      measurable_id.aestronglyMeasurable,
    integral_intCast_juskeviciusIntMeasure]

/-- The variance of `Int.cast` under `juskeviciusIntMeasure α` agrees with the variance of `id`
under `juskeviciusMeasure α`. -/
theorem variance_intCast_juskeviciusIntMeasure_eq_variance_id (α : ℝ) :
    variance (Int.cast : ℤ → ℝ) (juskeviciusIntMeasure α) =
      variance id (juskeviciusMeasure α) :=
  (variance_id_map (measurable_of_countable _).aemeasurable).symm

/-- Explicit variance formula for `juskeviciusMeasure α` on `[1 / (k + 1), 1 / k]` (`1 ≤ k`):
`variance id (juskeviciusMeasure α) = (1 - τ) * (((k + 1)^2 - 1) / 3) + τ * ((k^2 - 1) / 3)`
where `τ = k (k + 1) α - k`. -/
theorem variance_juskeviciusMeasure_of_mem_Icc {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα : α ∈ Set.Icc (1 / ((k : ℝ) + 1)) (1 / (k : ℝ))) :
    let τ := (k : ℝ) * ((k : ℝ) + 1) * α - (k : ℝ)
    variance id (juskeviciusMeasure α) =
      (1 - τ) * ((((k : ℝ) + 1) ^ 2 - 1) / 3) + τ * (((k : ℝ) ^ 2 - 1) / 3) := by
  intro τ
  obtain ⟨⟨hτ0, hτ1⟩, heq⟩ := juskeviciusMeasure_eq_of_mem_Icc hk hα
  have hsq_succ : Integrable (fun x : ℝ ↦ id x ^ 2) (arithProgMeasure (k + 1)) :=
    (memLp_id_arithProgMeasure (k + 1) 2).integrable_sq
  have hsq_k : Integrable (fun x : ℝ ↦ id x ^ 2) (arithProgMeasure k) :=
    (memLp_id_arithProgMeasure k 2).integrable_sq
  rw [variance_of_integral_eq_zero measurable_id.aemeasurable (integral_id_juskeviciusMeasure α),
    heq, integral_add_measure (hsq_succ.smul_measure ENNReal.ofReal_ne_top)
      (hsq_k.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hτ0, smul_eq_mul, smul_eq_mul,
    ← variance_of_integral_eq_zero measurable_id.aemeasurable
      (integral_id_arithProgMeasure (k + 1)),
    ← variance_of_integral_eq_zero measurable_id.aemeasurable
      (integral_id_arithProgMeasure k),
    variance_id_arithProgMeasure (by omega), variance_id_arithProgMeasure hk]
  push_cast; rfl

/-- Explicit variance formula for `juskeviciusIntMeasure α` on `[1 / (k + 1), 1 / k]` (`1 ≤ k`). -/
theorem variance_intCast_juskeviciusIntMeasure_of_mem_Icc {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα : α ∈ Set.Icc (1 / ((k : ℝ) + 1)) (1 / (k : ℝ))) :
    let τ := (k : ℝ) * ((k : ℝ) + 1) * α - (k : ℝ)
    variance (Int.cast : ℤ → ℝ) (juskeviciusIntMeasure α) =
      (1 - τ) * ((((k : ℝ) + 1) ^ 2 - 1) / 3) + τ * (((k : ℝ) ^ 2 - 1) / 3) := by
  rw [variance_intCast_juskeviciusIntMeasure_eq_variance_id]
  exact variance_juskeviciusMeasure_of_mem_Icc hk hα

/-- On `[1 / 2, 1]`, the variance of `juskeviciusMeasure α` simplifies to `2 * (1 - α)`. -/
theorem variance_juskeviciusMeasure_of_mem_Icc_half_one {α : ℝ}
    (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) :
    variance id (juskeviciusMeasure α) = 2 * (1 - α) := by
  have hmem : α ∈ Set.Icc (1 / (((1 : ℕ) : ℝ) + 1)) (1 / ((1 : ℕ) : ℝ)) := by norm_num; exact hα
  rw [variance_juskeviciusMeasure_of_mem_Icc (k := 1) le_rfl hmem]; norm_num; ring

private lemma strictAntiOn_variance_Icc {k : ℕ} (hk : 1 ≤ k) :
    StrictAntiOn (fun α : ℝ ↦ variance id (juskeviciusMeasure α))
      (Set.Icc (1 / ((k : ℝ) + 1)) (1 / (k : ℝ))) := by
  intro x hx y hy hxy
  dsimp only
  rw [variance_juskeviciusMeasure_of_mem_Icc hk hx, variance_juskeviciusMeasure_of_mem_Icc hk hy]
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdiff :
      ((1 - ((k : ℝ) * ((k : ℝ) + 1) * x - (k : ℝ))) * ((((k : ℝ) + 1) ^ 2 - 1) / 3) +
        ((k : ℝ) * ((k : ℝ) + 1) * x - (k : ℝ)) * (((k : ℝ) ^ 2 - 1) / 3)) -
      ((1 - ((k : ℝ) * ((k : ℝ) + 1) * y - (k : ℝ))) * ((((k : ℝ) + 1) ^ 2 - 1) / 3) +
        ((k : ℝ) * ((k : ℝ) + 1) * y - (k : ℝ)) * (((k : ℝ) ^ 2 - 1) / 3)) =
      (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 3 * (y - x) := by ring
  have hpos : 0 < (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 3 * (y - x) :=
    mul_pos (by positivity) (sub_pos.mpr hxy)
  linarith

/-- `α ↦ variance id (juskeviciusMeasure α)` is strictly decreasing on `(0, 1]`. -/
theorem strictAntiOn_variance_juskeviciusMeasure :
    StrictAntiOn (fun α : ℝ ↦ variance id (juskeviciusMeasure α)) (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  obtain ⟨k₁, hk₁, hx_mem⟩ := exists_nat_mem_Icc_of_mem_Ioc hx
  obtain ⟨k₂, hk₂, hy_mem⟩ := exists_nat_mem_Icc_of_mem_Ioc hy
  rcases le_or_gt y (1 / (k₁ : ℝ)) with hy_le | hy_gt
  · exact strictAntiOn_variance_Icc hk₁ hx_mem ⟨hx_mem.1.trans hxy.le, hy_le⟩ hxy
  · have hk₁_pos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr (by omega)
    have hk₂_pos : (0 : ℝ) < k₂ := Nat.cast_pos.mpr (by omega)
    have hk₂_lt_k₁ : k₂ < k₁ := by
      exact_mod_cast (one_div_lt_one_div hk₁_pos hk₂_pos).mp (hy_gt.trans_le hy_mem.2)
    have hk₂1_le_k₁ : k₂ + 1 ≤ k₁ := by omega
    have h_left : variance id (juskeviciusMeasure (1 / (k₁ : ℝ))) ≤
        variance id (juskeviciusMeasure x) :=
      (strictAntiOn_variance_Icc hk₁).antitoneOn hx_mem
        ⟨one_div_le_one_div_of_le hk₁_pos (by linarith), le_rfl⟩ hx_mem.2
    have h_mid : variance id (juskeviciusMeasure (1 / ((k₂ + 1 : ℕ) : ℝ))) ≤
        variance id (juskeviciusMeasure (1 / (k₁ : ℝ))) := by
      rw [juskeviciusMeasure_inv_nat (by omega), juskeviciusMeasure_inv_nat hk₁,
        variance_id_arithProgMeasure (by omega), variance_id_arithProgMeasure hk₁]
      have hle_cast : ((k₂ + 1 : ℕ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₂1_le_k₁
      nlinarith [(by positivity : (0 : ℝ) ≤ ((k₂ + 1 : ℕ) : ℝ))]
    have hcast : 1 / ((k₂ + 1 : ℕ) : ℝ) = 1 / ((k₂ : ℝ) + 1) := by push_cast; rfl
    rcases eq_or_lt_of_le (hcast ▸ hy_mem.1) with heq | hlt
    · dsimp only
      rw [← heq] at hy_gt ⊢
      have hk_lt : k₂ + 1 < k₁ := by
        exact_mod_cast (one_div_lt_one_div hk₁_pos (by positivity)).mp hy_gt
      have h_mid_strict : variance id (juskeviciusMeasure (1 / ((k₂ + 1 : ℕ) : ℝ))) <
          variance id (juskeviciusMeasure (1 / (k₁ : ℝ))) := by
        rw [juskeviciusMeasure_inv_nat (by omega), juskeviciusMeasure_inv_nat hk₁,
          variance_id_arithProgMeasure (by omega), variance_id_arithProgMeasure hk₁]
        have hlt_cast : ((k₂ + 1 : ℕ) : ℝ) < (k₁ : ℝ) := by exact_mod_cast hk_lt
        nlinarith [(by positivity : (0 : ℝ) < ((k₂ + 1 : ℕ) : ℝ))]
      exact h_mid_strict.trans_le h_left
    · have h_right : variance id (juskeviciusMeasure y) <
          variance id (juskeviciusMeasure (1 / ((k₂ + 1 : ℕ) : ℝ))) := by
        rw [hcast]
        exact strictAntiOn_variance_Icc hk₂
          ⟨le_rfl, one_div_le_one_div_of_le hk₂_pos (by linarith)⟩ hy_mem (hcast ▸ hlt)
      exact h_right.trans_le (h_mid.trans h_left)

/-- `α ↦ variance id (juskeviciusMeasure α)` is continuous on `(0, 1]`. -/
theorem continuousOn_variance_juskeviciusMeasure :
    ContinuousOn (fun α : ℝ ↦ variance id (juskeviciusMeasure α)) (Set.Ioc 0 1) := by
  refine continuousOn_Ioc_zero_one_of_forall_Icc fun k hk ↦ ?_
  let g : ℝ → ℝ := fun α ↦
    (1 - ((k : ℝ) * ((k : ℝ) + 1) * α - (k : ℝ))) * ((((k : ℝ) + 1) ^ 2 - 1) / 3) +
      ((k : ℝ) * ((k : ℝ) + 1) * α - (k : ℝ)) * (((k : ℝ) ^ 2 - 1) / 3)
  exact (by fun_prop : Continuous g).continuousOn.congr fun α hα ↦
    variance_juskeviciusMeasure_of_mem_Icc hk hα

/-- At `α = 1`, `variance id (juskeviciusMeasure 1) = 0`. -/
theorem variance_juskeviciusMeasure_one : variance id (juskeviciusMeasure 1) = 0 := by
  rw [juskeviciusMeasure_one, variance_id_arithProgMeasure le_rfl]; norm_num

/-- `α ↦ variance id (juskeviciusMeasure α)` restricts to a bijection from `(0, 1]` onto
`[0, ∞)`. -/
theorem bijOn_variance_juskeviciusMeasure :
    Set.BijOn (fun α : ℝ ↦ variance id (juskeviciusMeasure α)) (Set.Ioc 0 1) (Set.Ici 0) := by
  refine ⟨fun α _ ↦ variance_nonneg _ _, strictAntiOn_variance_juskeviciusMeasure.injOn, ?_⟩
  intro y hy
  rw [Set.mem_Ici] at hy
  let K : ℕ := ⌈y⌉₊ + 2
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have h1K_le_one : 1 / (K : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ K)) hK_pos.le
  have hsub : Set.Icc (1 / (K : ℝ)) 1 ⊆ Set.Ioc 0 1 := fun α hα ↦
    ⟨lt_of_lt_of_le (by positivity) hα.1, hα.2⟩
  have hy_ceil : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have hv_top : y ≤ variance id (juskeviciusMeasure (1 / (K : ℝ))) := by
    rw [juskeviciusMeasure_inv_nat (by omega), variance_id_arithProgMeasure (by omega)]
    dsimp only [K]; push_cast
    nlinarith [(by positivity : (0 : ℝ) ≤ (⌈y⌉₊ : ℝ))]
  have hy_mem : y ∈ Set.Icc (variance id (juskeviciusMeasure 1))
      (variance id (juskeviciusMeasure (1 / (K : ℝ)))) := by
    rw [variance_juskeviciusMeasure_one]; exact ⟨hy, hv_top⟩
  obtain ⟨α, hα_mem, hα_eq⟩ :=
    intermediate_value_Icc' h1K_le_one (continuousOn_variance_juskeviciusMeasure.mono hsub) hy_mem
  exact ⟨α, hsub hα_mem, hα_eq⟩

/-- For `α ∈ (0, 1]`, `0 < variance id (juskeviciusMeasure α)` if and only if `α ∈ (0, 1)`. -/
theorem variance_juskeviciusMeasure_pos_iff {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    0 < variance id (juskeviciusMeasure α) ↔ α ∈ Set.Ioo 0 1 := by
  constructor
  · intro hpos
    refine ⟨hα.1, lt_of_le_of_ne hα.2 fun h1 ↦ ?_⟩
    rw [h1, variance_juskeviciusMeasure_one] at hpos
    exact lt_irrefl 0 hpos
  · intro hα_oo
    have hlt : variance id (juskeviciusMeasure 1) < variance id (juskeviciusMeasure α) :=
      strictAntiOn_variance_juskeviciusMeasure hα ⟨zero_lt_one, le_rfl⟩ hα_oo.2
    rwa [variance_juskeviciusMeasure_one] at hlt

/-- For non-reciprocal `α ∈ (0, 1)` (`∀ k ≥ 1, α ≠ 1 / k`) and every nonzero `t ∈ [-π, π]`,
`‖charFun (juskeviciusMeasure α) t‖ < 1`. -/
theorem norm_charFun_juskeviciusMeasure_lt_one_of_ne_inv_nat {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hne : ∀ k : ℕ, 1 ≤ k → α ≠ 1 / (k : ℝ)) {t : ℝ} (ht : t ∈ Set.Icc (-Real.pi) Real.pi)
    (ht0 : t ≠ 0) :
    ‖charFun (juskeviciusMeasure α) t‖ < 1 := by
  have := isProbabilityMeasure_juskeviciusIntMeasure hα.1
  obtain ⟨k, hk, hmem⟩ := exists_nat_mem_Icc_of_mem_Ioc ⟨hα.1, hα.2.le⟩
  obtain ⟨⟨_, _⟩, heq⟩ := juskeviciusIntMeasure_eq_of_mem_Icc hk hmem
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hα_gt : 1 / ((k : ℝ) + 1) < α :=
    lt_of_le_of_ne hmem.1 (by symm; simpa [Nat.cast_add, Nat.cast_one] using hne (k + 1) (by omega))
  have hτ_pos : 0 < (k : ℝ) * ((k : ℝ) + 1) * α - (k : ℝ) := by
    have := (div_lt_iff₀ (by positivity)).mp hα_gt; nlinarith
  have h1mτ_pos : 0 < 1 - ((k : ℝ) * ((k : ℝ) + 1) * α - (k : ℝ)) := by
    have := (lt_div_iff₀ hk_pos).mp (lt_of_le_of_ne hmem.2 (hne k hk)); nlinarith
  have hc1_ne := (ENNReal.ofReal_pos.mpr h1mτ_pos).ne'
  have hc2_ne := (ENNReal.ofReal_pos.mpr hτ_pos).ne'
  have h0_ne : juskeviciusIntMeasure α {0} ≠ 0 := by
    rw [heq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact fun h ↦ mul_ne_zero hc1_ne (arithProgIntMeasure_singleton_ne_zero
        (mem_arithProgSupport_iff_bounds_and_dvd.mpr ⟨by omega, by omega, ⟨m, by omega⟩⟩))
        (add_eq_zero.mp h).1
    · exact fun h ↦ mul_ne_zero hc2_ne (arithProgIntMeasure_singleton_ne_zero
        (mem_arithProgSupport_iff_bounds_and_dvd.mpr ⟨by omega, by omega, ⟨m, by omega⟩⟩))
        (add_eq_zero.mp h).2
  have h1_ne : juskeviciusIntMeasure α {1} ≠ 0 := by
    rw [heq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact fun h ↦ mul_ne_zero hc2_ne (arithProgIntMeasure_singleton_ne_zero
        (mem_arithProgSupport_iff_bounds_and_dvd.mpr ⟨by omega, by omega, ⟨m, by omega⟩⟩))
        (add_eq_zero.mp h).2
    · exact fun h ↦ mul_ne_zero hc1_ne (arithProgIntMeasure_singleton_ne_zero
        (mem_arithProgSupport_iff_bounds_and_dvd.mpr ⟨by omega, by omega, ⟨m + 1, by omega⟩⟩))
        (add_eq_zero.mp h).1
  rw [juskeviciusMeasure]
  refine norm_charFun_map_intCast_lt_one_of_atoms h0_ne h1_ne ?_
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, Int.cast_one, mul_one]
  exact (cexp_mul_I_ne_one_of_mem_Icc_pi ht ht0).symm

/-! ### Concrete `[Nontrivial]` witnesses: `α = 1 / 2`, `1 / 3`, and `4 / 9` -/

/-- At `α = 1 / 2`, `juskeviciusMeasure (1 / 2) = arithProgMeasure 2` (symmetric Rademacher law on
`{-1, 1}`). -/
theorem juskeviciusMeasure_one_half : juskeviciusMeasure (1 / 2 : ℝ) = arithProgMeasure 2 := by
  simpa using juskeviciusMeasure_inv_nat (k := 2) (by omega)

/-- The variance of `juskeviciusMeasure (1 / 2)` is `1`. -/
theorem variance_juskeviciusMeasure_one_half :
    variance id (juskeviciusMeasure (1 / 2 : ℝ)) = 1 := by
  rw [juskeviciusMeasure_one_half, variance_id_arithProgMeasure (by omega)]; norm_num

/-- At `α = 1 / 3`, `juskeviciusMeasure (1 / 3) = arithProgMeasure 3` (uniform on `{-2, 0, 2}`). -/
theorem juskeviciusMeasure_one_third : juskeviciusMeasure (1 / 3 : ℝ) = arithProgMeasure 3 := by
  simpa using juskeviciusMeasure_inv_nat (k := 3) (by omega)

/-- The variance of `juskeviciusMeasure (1 / 3)` is `8 / 3`. -/
theorem variance_juskeviciusMeasure_one_third :
    variance id (juskeviciusMeasure (1 / 3 : ℝ)) = 8 / 3 := by
  rw [juskeviciusMeasure_one_third, variance_id_arithProgMeasure (by omega)]; norm_num

/-- At `α = 4 / 9 ∈ [1 / 3, 1 / 2]` (`k = 2`, `τ = 2 / 3`), `juskeviciusIntMeasure (4 / 9)` is the
`(1 / 3, 2 / 3)` mixture of `arithProgIntMeasure 3` and `arithProgIntMeasure 2`. -/
theorem juskeviciusIntMeasure_four_ninths :
    juskeviciusIntMeasure (4 / 9 : ℝ) =
      ENNReal.ofReal (1 / 3) • arithProgIntMeasure 3 +
        ENNReal.ofReal (2 / 3) • arithProgIntMeasure 2 := by
  have hmem : (4 / 9 : ℝ) ∈ Set.Icc (1 / (((2 : ℕ) : ℝ) + 1)) (1 / ((2 : ℕ) : ℝ)) := by norm_num
  rw [(juskeviciusIntMeasure_eq_of_mem_Icc (k := 2) (by omega) hmem).2]; norm_num

/-- Exact singleton masses of `juskeviciusIntMeasure (4 / 9)` on `ℤ` (`1 / 9` at `±2` and `0`,
`1 / 3` at `±1`, and `0` elsewhere). -/
theorem juskeviciusIntMeasure_four_ninths_real_singletons :
    Nontrivial ℤ ∧
      (juskeviciusIntMeasure (4 / 9 : ℝ)).real {-2} = 1 / 9 ∧
      (juskeviciusIntMeasure (4 / 9 : ℝ)).real {-1} = 1 / 3 ∧
      (juskeviciusIntMeasure (4 / 9 : ℝ)).real {0} = 1 / 9 ∧
      (juskeviciusIntMeasure (4 / 9 : ℝ)).real {1} = 1 / 3 ∧
      (juskeviciusIntMeasure (4 / 9 : ℝ)).real {2} = 1 / 9 ∧
      juskeviciusIntMeasure (4 / 9 : ℝ) ({-2, -1, 0, 1, 2} : Set ℤ)ᶜ = 0 := by
  have hval : ∀ z : ℤ, (juskeviciusIntMeasure (4 / 9 : ℝ)).real {z} =
      (1 / 3 : ℝ) * (if z ∈ ({-2, 0, 2} : Finset ℤ) then (1 / 3 : ℝ) else 0) +
        (2 / 3 : ℝ) * (if z ∈ ({-1, 1} : Finset ℤ) then (1 / 2 : ℝ) else 0) := fun z ↦ by
    rw [juskeviciusIntMeasure_four_ninths, measureReal_smul_add_smul (by norm_num) (by norm_num),
      arithProgIntMeasure_real_singleton, arithProgIntMeasure_real_singleton,
      arithProgSupport_three, arithProgSupport_two]; norm_num
  refine ⟨inferInstance, by rw [hval]; norm_num, by rw [hval]; norm_num,
    by rw [hval]; norm_num, by rw [hval]; norm_num, by rw [hval]; norm_num, ?_⟩
  rw [show ({-2, -1, 0, 1, 2} : Set ℤ) = (Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ) : Set ℤ) by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_Icc]
    omega]
  exact juskeviciusIntMeasure_compl_Icc_eq_zero (K := 2) (by omega) (by norm_num) (by norm_num)

/-- The variance of `juskeviciusMeasure (4 / 9)` is `14 / 9`, matching the average variance of
`(1 / 2, 1 / 2, 1 / 3)`. -/
theorem variance_juskeviciusMeasure_four_ninths :
    variance id (juskeviciusMeasure (4 / 9 : ℝ)) = 14 / 9 ∧
      variance id (juskeviciusMeasure (1 / 2 : ℝ)) +
        variance id (juskeviciusMeasure (1 / 2 : ℝ)) +
        variance id (juskeviciusMeasure (1 / 3 : ℝ)) =
      3 * variance id (juskeviciusMeasure (4 / 9 : ℝ)) := by
  have hv49 : variance id (juskeviciusMeasure (4 / 9 : ℝ)) = 14 / 9 := by
    have hmem : (4 / 9 : ℝ) ∈ Set.Icc (1 / (((2 : ℕ) : ℝ) + 1)) (1 / ((2 : ℕ) : ℝ)) := by norm_num
    rw [variance_juskeviciusMeasure_of_mem_Icc (k := 2) (by omega) hmem]; norm_num
  exact ⟨hv49, by
    rw [variance_juskeviciusMeasure_one_half, variance_juskeviciusMeasure_one_third, hv49]
    norm_num⟩

end

end Papers.arxiv_2201_09861
