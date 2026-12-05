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

public import PaperLib.Probability.Combinatorics.LevyConcentration
public import Papers.arxiv_2201_09861.Representation
public import Papers.arxiv_2201_09861.UnitFractionBound
public import Papers.arxiv_2201_09861.ExtremalCharFun

import Mathlib.Topology.Sequences
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# The Sharp Kolmogorov–Rogozin Inequality

This module establishes the sharp Kolmogorov–Rogozin inequality bounding the Lévy concentration
function of a sum of independent real random variables at integer-multiple scales `2 * ℓ`
(`ℓ ≥ 1`) by the concentration of the corresponding sum of independent Juškevičius extremal
distributions `T_i(α_i)` (`juskeviciusMeasure`), together with centered-interval attainment
`(-ℓ, ℓ]`, saturation, and the open-interval and closed-interval variants. All results are proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_09861.levyConc_eq_levyConc_mul_const_mul`,
  `Papers.arxiv_2201_09861.not_levyConc_eq_levyConc_div_const_mul`: exact positive scalar
  rescaling identity `Q_h(X) = Q_{a h}(a X)` and concrete counterexample refuting the inverted
  rescaling formula `Q_h(X) = Q_{h / a}(a X)`.
* `Papers.arxiv_2201_09861.simple_rv_sum_Ioc_le_juskeviciusMeasure_inv_nat`,
  `Papers.arxiv_2201_09861.simple_rv_sum_Ioc_le_of_levyConc_eq_inv_nat`: unit-fraction simple
  random-variable anti-concentration bound comparing `(x - ℓ, x + ℓ]` probabilities of `∑ i, X i`
  against `(-ℓ, ℓ]` under independent `T_i(1 / k_i)` laws.
* `Papers.arxiv_2201_09861.probReal_sum_Ioc_le_juskeviciusMeasure_pi_centered`,
  `Papers.arxiv_2201_09861.levyConc_sum_pi_juskeviciusMeasure`: pointwise interval comparison
  against `(-ℓ, ℓ]` and centered-interval attainment for `∑ i, T_i(α_i)`.
* `Papers.arxiv_2201_09861.levyConc_sum_le_juskeviciusMeasure_pi`,
  `Papers.arxiv_2201_09861.levyConc_sum_le_of_hasLaw_juskeviciusMeasure`,
  `Papers.arxiv_2201_09861.levyConc_sum_eq_of_hasLaw_juskeviciusMeasure`: the sharp
  Kolmogorov–Rogozin inequality in product-measure and `HasLaw` forms, together with optimality
  when `X_i` has law `T_i(α_i)`.
* `Papers.arxiv_2201_09861.levyConcOpenMeasure_eq_levyConcMeasure`,
  `Papers.arxiv_2201_09861.levyConcOpen_eq_levyConc`,
  `Papers.arxiv_2201_09861.levyConcOpen_sum_le_juskeviciusMeasure_pi`,
  `Papers.arxiv_2201_09861.tendsto_levyConcMeasure_add_nhdsWithin_Ioi`,
  `Papers.arxiv_2201_09861.levyConcClosed_sum_le_juskeviciusMeasure_pi`,
  `Papers.arxiv_2201_09861.levyConcClosed_sum_le_levyConcClosed_juskeviciusMeasure_pi`:
  open-interval and closed-interval counterparts of the sharp Kolmogorov–Rogozin inequality.
* `Papers.arxiv_2201_09861.main_inequality_heterogeneous_witness`: concrete `[Nontrivial]`
  heterogeneous witness on `Fin 2` with `α = ![2 / 3, 1 / 2]` and `ℓ = 1`.

## Source correspondence

Corresponds to `KolmRogArxiv.tex` (`arXiv:2201.09861v1`):
* Line 138: positive scalar rescaling reduction to `h = 2`.
* Lines 140–150 (Theorem 1.2, , and centered-interval display): main inequality,
  optimality, and `(-ℓ, ℓ]` attainment for `T_1(α_1) + ⋯ + T_n(α_n)`.
* Line 174 (Remark): open-interval and closed-interval formulations.
* Lines 268–289 (Lemma 4.3, ): simple random-variable bound for `α_i = 1 / k_i`.
* Lines 292–317, 347–389 (Section 5 and Appendix): multilinear mixture expansion, quantile
  discretization, and continuity synthesis.

## Formalization Notes

* `KolmRogArxiv.tex` (`arXiv:2201.09861v1`), line 138: prints `Q_h(X) = Q_{h / a}(a X)` for
  `a > 0`; since `a X ∈ (y, y + a h] ↔ X ∈ (y / a, y / a + h]`, the true rescaling identity is
  `Q_h(X) = Q_{a h}(a X)` (`levyConc_eq_levyConc_mul_const_mul`), while `Q_h(X) = Q_{h / a}(a X)`
  is refuted on `arithProgMeasure 2` at `a = 1 / 2`, `h = 2`
  (`not_levyConc_eq_levyConc_div_const_mul`).
* `KolmRogArxiv.tex` (`arXiv:2201.09861v1`), lines 307, 310–314: lines 307 and 312 swap the
  superscripts `k_i` and `k_i + 1` relative to line 298, and lines 310–314 write `(-k, k]` in
  place of `(-ℓ, ℓ]`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2201_09861

/-! ### 1. Positive scalar rescaling and compiled-source erratum counterexample (line 138) -/

section Rescaling

/-- Positive scalar rescaling of the Lévy concentration function: for `0 < a`, scaling a random
variable `X` by `a` scales the interval length `h` by `a`, so `Q_h(X) = Q_{a h}(a X)`. -/
theorem levyConc_eq_levyConc_mul_const_mul {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} (hX : AEMeasurable X P) {a : ℝ} (ha : 0 < a) (h : ℝ) :
    levyConcHalfOpen X P h = levyConcHalfOpen (fun ω ↦ a * X ω) P (a * h) := by
  rw [levyConcHalfOpen_const_mul hX ha, mul_div_cancel_left₀ h ha.ne']

/-- Genuine-carrier counterexample refuting the inverted rescaling formula
`Q_h(X) = Q_{h / a}(a X)`: for `X = id` under `P = arithProgMeasure 2` with `a = 1 / 2` and
`h = 2`, the left-hand side equals `1 / 2` whereas the right-hand side equals `1`. -/
theorem not_levyConc_eq_levyConc_div_const_mul :
    ¬ ∀ (X : ℝ → ℝ) (P : Measure ℝ), IsProbabilityMeasure P → Measurable X →
      ∀ (a h : ℝ), 0 < a → 0 < h →
        levyConcHalfOpen X P h = levyConcHalfOpen (fun ω ↦ a * X ω) P (h / a) := by
  intro hall
  have hspec := hall id (arithProgMeasure 2) inferInstance measurable_id (1 / 2) 2
    (by norm_num) (by norm_num)
  have hlhs : levyConcHalfOpen id (arithProgMeasure 2) 2 = 1 / 2 := by
    rw [levyConcHalfOpen_def, Measure.map_id, levyConcMeasure_arithProgMeasure (by omega)]
    norm_num
  have hrhs_eq : levyConcHalfOpen (fun ω ↦ (1 / 2 : ℝ) * id ω) (arithProgMeasure 2) (2 / (1 / 2)) =
      levyConcMeasure (arithProgMeasure 2) 8 := by
    rw [levyConcHalfOpen_const_mul measurable_id.aemeasurable (by norm_num : (0 : ℝ) < 1 / 2),
      levyConcHalfOpen_def, Measure.map_id]
    norm_num
  have hfull : (arithProgMeasure 2).real (Set.Ioc (-4 : ℝ) (-4 + 8)) = 1 := by
    rw [arithProgMeasure_def, map_measureReal_apply (measurable_of_countable _) measurableSet_Ioc,
      measureReal_def]
    have hcompl : arithProgIntMeasure 2 ((Int.cast : ℤ → ℝ) ⁻¹' Set.Ioc (-4 : ℝ) (-4 + 8))ᶜ =
        0 := by
      refine measure_mono_null ?_ (arithProgIntMeasure_compl_support 2)
      intro z hz hmem
      apply hz
      rw [arithProgSupport_two] at hmem
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> simp <;> norm_num
    have hmeas : MeasurableSet ((Int.cast : ℤ → ℝ) ⁻¹' Set.Ioc (-4 : ℝ) (-4 + 8)) :=
      (measurable_of_countable _) measurableSet_Ioc
    rw [(prob_compl_eq_zero_iff hmeas).mp hcompl]
    norm_num
  have hrhs_ge : (1 : ℝ) ≤ levyConcMeasure (arithProgMeasure 2) 8 := by
    linarith [measureReal_Ioc_le_levyConcMeasure (arithProgMeasure 2) 8 (-4), hfull]
  linarith [hlhs, hspec, hrhs_eq, hrhs_ge]

end Rescaling

/-! ### 2. Multilinear product-measure mixture expansion and pushforward helpers -/

section MixtureHelpers

private lemma measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, ν i) t = ∑ i ∈ s, ν i t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a u ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma measure_pi_finset_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → Type*}
    [∀ i, Fintype (γ i)] (c : (i : ι) → γ i → ℝ≥0∞) (θ : (i : ι) → γ i → Measure ℝ)
    [∀ i l, IsFiniteMeasure (θ i l)] (hc : ∀ i l, c i l ≠ ⊤) :
    (Measure.pi fun i ↦ ∑ l : γ i, c i l • θ i l) =
      ∑ g : (i : ι) → γ i, (∏ i, c i (g i)) • Measure.pi (fun i ↦ θ i (g i)) := by
  have hfin : ∀ i, IsFiniteMeasure (∑ l : γ i, c i l • θ i l) := fun i ↦
    ⟨by
      rw [measure_finset_sum_apply]
      exact ENNReal.sum_lt_top.mpr fun l _ ↦ by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (hc i l).lt_top (measure_lt_top (θ i l) Set.univ)⟩
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [measure_finset_sum_apply]
  simp_rw [smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i l ↦ c i l * θ i l (s i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [measure_finset_sum_apply]
  simp_rw [smul_apply, smul_eq_mul]

private lemma probReal_sum_eq_pi_map_real {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {B : Set ℝ} (hB : MeasurableSet B) :
    P.real {ω | (∑ i, X i ω) ∈ B} =
      (Measure.pi fun i ↦ P.map (X i)).real {z : ι → ℝ | (∑ i, z i) ∈ B} := by
  have hsum_ae : AEMeasurable (fun ω ↦ ∑ i, X i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX i
  have hpi_meas : Measurable (fun z : ι → ℝ ↦ ∑ i, z i) := by fun_prop
  change P.real ((fun ω ↦ ∑ i, X i ω) ⁻¹' B) =
    (Measure.pi fun i ↦ P.map (X i)).real ((fun z : ι → ℝ ↦ ∑ i, z i) ⁻¹' B)
  rw [← map_measureReal_apply_of_aemeasurable hsum_ae hB, map_sum_eq_map_sum_pi hindep hX,
    map_measureReal_apply hpi_meas hB]

private lemma isProbabilityMeasure_uniformOfFinset_of_card_pos {S : Finset ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hcard : #S = k) :
    IsProbabilityMeasure (Measure.uniformOfFinset S) := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  exact isProbabilityMeasure_uniformOn S.finite_toSet (Finset.coe_nonempty.mpr hne)

private lemma measure_le_of_measureReal_le {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s t : Set α}
    (h : μ.real s ≤ ν.real t) :
    μ s ≤ ν t := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ s), ← ENNReal.ofReal_toReal (measure_ne_top ν t)]
  exact ENNReal.ofReal_le_ofReal h

private lemma pi_sum_real_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {B : Set ℝ} (hB : MeasurableSet B) :
    (Measure.pi μ).real {z : ι → ℝ | (∑ i, z i) ∈ B} =
      (Measure.pi fun j : κ ↦ μ (e.symm j)).real {w : κ → ℝ | (∑ j, w j) ∈ B} := by
  let Φ : (ι → ℝ) → (κ → ℝ) := fun z j ↦ z (e.symm j)
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e.symm j)
  have hmap : (Measure.pi μ).map Φ = Measure.pi (fun j : κ ↦ μ (e.symm j)) := by
    refine (Measure.pi_eq (μ := fun j : κ ↦ μ (e.symm j)) fun s hs ↦ ?_).symm
    rw [Measure.map_apply hΦ_meas (MeasurableSet.univ_pi hs)]
    have hpre : Φ ⁻¹' Set.univ.pi s = Set.univ.pi (fun i ↦ s (e i)) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Φ]
      exact ⟨fun h i ↦ by simpa using h (e i), fun h j ↦ by simpa using h (e.symm j)⟩
    rw [hpre, Measure.pi_pi]
    exact (Finset.prod_congr rfl fun i _ ↦
      congrArg (fun x ↦ μ x (s (e i))) (e.symm_apply_apply i).symm).trans
      (e.prod_comp (fun j : κ ↦ μ (e.symm j) (s j)))
  have hsum_meas : MeasurableSet {w : κ → ℝ | (∑ j, w j) ∈ B} :=
    (by fun_prop : Measurable (fun w : κ → ℝ ↦ ∑ j, w j)) hB
  rw [← hmap, map_measureReal_apply hΦ_meas hsum_meas]
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Φ, e.symm.sum_comp z]

end MixtureHelpers

/-! ### 3. Unit-fraction simple random-variable bound (Lemma 4.3, ) -/

section UnitFractionSimpleRV

/-- For independent simple real random variables `X i` with rational atom probabilities on finite
supports `S i` satisfying `levyConcHalfOpen (X i) P 2 ≤ 1 / k i` (`1 ≤ k i`), the probability that
`∑ i, X i` falls in any interval `(x - ℓ, x + ℓ]` is bounded above by the probability that the
sum of independent `juskeviciusMeasure (1 / k i)` variables falls in `(-ℓ, ℓ]`. -/
theorem simple_rv_sum_Ioc_le_juskeviciusMeasure_inv_nat {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) {S : ι → Finset ℝ}
    (hS : ∀ i, P {ω | X i ω ∉ (S i : Set ℝ)} = 0) {a b : ι → ℝ → ℕ}
    (hab : ∀ i, ∀ y ∈ S i, 1 ≤ b i y ∧ P.real {ω | X i ω = y} = (a i y : ℝ) / (b i y : ℝ))
    {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i)
    (hconc : ∀ i, levyConcHalfOpen (X i) P 2 ≤ 1 / (k i : ℝ)) (ℓ : ℕ) (x : ℝ) :
    P.real {ω | (∑ i, X i ω) ∈ Set.Ioc (x - (ℓ : ℝ)) (x + (ℓ : ℝ))} ≤
      (Measure.pi fun i ↦ juskeviciusMeasure (1 / (k i : ℝ))).real
        {z | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} := by
  classical
  rw [probReal_sum_eq_pi_map_real hindep hX measurableSet_Ioc]
  let μ : ι → Measure ℝ := fun i ↦ P.map (X i)
  have hμ_prob : ∀ i, IsProbabilityMeasure (μ i) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff (hX i)).mpr inferInstance
  have hJ_prob : ∀ i, IsProbabilityMeasure (juskeviciusMeasure (1 / (k i : ℝ))) := fun i ↦
    isProbabilityMeasure_juskeviciusMeasure (by
      have : (0 : ℝ) < k i := Nat.cast_pos.mpr (hk i); positivity)
  let L : ι → ℕ := fun i ↦ ∏ y ∈ S i, b i y
  have hrepr : ∀ i, 0 < L i ∧ ∃ B : Fin (L i) → Finset ℝ,
      (∀ l : Fin (L i), #(B l) = k i ∧ ∀ u ∈ B l, ∀ v ∈ B l, u ≠ v → 2 ≤ |u - v|) ∧
      μ i = ∑ l : Fin (L i), ENNReal.ofReal (1 / (L i : ℝ)) • Measure.uniformOfFinset (B l) := by
    intro i
    have hS_i : μ i (S i : Set ℝ)ᶜ = 0 := by
      rw [Measure.map_apply_of_aemeasurable (hX i) (S i).measurableSet.compl]
      exact hS i
    have hab_i : ∀ y ∈ S i, 1 ≤ b i y ∧ (μ i).real {y} = (a i y : ℝ) / (b i y : ℝ) :=
      fun y hy ↦ ⟨(hab i y hy).1, by
        rw [map_measureReal_apply_of_aemeasurable (hX i) (measurableSet_singleton y)]
        exact (hab i y hy).2⟩
    exact twoSeparatedFinset_repr_inv_nat hS_i hab_i (hk i)
      (levyConcHalfOpen_def (X i) P 2 ▸ hconc i)
  let B : (i : ι) → Fin (L i) → Finset ℝ := fun i ↦ (hrepr i).2.choose
  have hB : ∀ i (l : Fin (L i)),
      #(B i l) = k i ∧ ∀ u ∈ B i l, ∀ v ∈ B i l, u ≠ v → 2 ≤ |u - v| :=
    fun i ↦ (hrepr i).2.choose_spec.1
  have hμ_eq : ∀ i,
      μ i = ∑ l : Fin (L i), ENNReal.ofReal (1 / (L i : ℝ)) • Measure.uniformOfFinset (B i l) :=
    fun i ↦ (hrepr i).2.choose_spec.2
  have hB_prob : ∀ i l, IsProbabilityMeasure (Measure.uniformOfFinset (B i l)) :=
    fun i l ↦ isProbabilityMeasure_uniformOfFinset_of_card_pos (hk i) (hB i l).1
  have hJ_sum : ∀ i, juskeviciusMeasure (1 / (k i : ℝ)) =
      ∑ _l : Fin (L i),
        ENNReal.ofReal (1 / (L i : ℝ)) • juskeviciusMeasure (1 / (k i : ℝ)) := fun i ↦ by
    have hLi : (0 : ℝ) < L i := Nat.cast_pos.mpr (hrepr i).1
    have hnsmul : ∀ (c : ℕ) (ν : Measure ℝ), c • ν = (c : ℝ≥0∞) • ν := fun c ν ↦ by
      ext s _; simp [smul_apply]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hnsmul, smul_smul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hLi.le, mul_one_div_cancel hLi.ne',
      ENNReal.ofReal_one, one_smul]
  let c : (i : ι) → Fin (L i) → ℝ≥0∞ := fun i _ ↦ ENNReal.ofReal (1 / (L i : ℝ))
  let E₁ : Set (ι → ℝ) := {z | (∑ i, z i) ∈ Set.Ioc (x - (ℓ : ℝ)) (x + (ℓ : ℝ))}
  let E₂ : Set (ι → ℝ) := {z | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)}
  refine ENNReal.toReal_mono (measure_ne_top _ E₂) ?_
  have hpi₁ : Measure.pi μ =
      ∑ g : (i : ι) → Fin (L i),
        (∏ i, c i (g i)) • Measure.pi (fun i ↦ Measure.uniformOfFinset (B i (g i))) := by
    rw [show μ = fun i ↦ ∑ l : Fin (L i), c i l • Measure.uniformOfFinset (B i l) from
      funext hμ_eq]
    exact measure_pi_finset_sum c (fun i l ↦ Measure.uniformOfFinset (B i l))
      (fun _ _ ↦ ENNReal.ofReal_ne_top)
  have hpi₂ : (Measure.pi fun i ↦ juskeviciusMeasure (1 / (k i : ℝ))) =
      ∑ g : (i : ι) → Fin (L i),
        (∏ i, c i (g i)) • Measure.pi (fun i ↦ juskeviciusMeasure (1 / (k i : ℝ))) := by
    conv_lhs =>
      rw [show (fun i ↦ juskeviciusMeasure (1 / (k i : ℝ))) =
        fun i ↦ ∑ l : Fin (L i), c i l • juskeviciusMeasure (1 / (k i : ℝ)) from funext hJ_sum]
    exact measure_pi_finset_sum c (fun i _ ↦ juskeviciusMeasure (1 / (k i : ℝ)))
      (fun _ _ ↦ ENNReal.ofReal_ne_top)
  rw [hpi₁, hpi₂, measure_finset_sum_apply, measure_finset_sum_apply]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (measure_le_of_measureReal_le ?_) zero_le
  exact twoSeparated_uniformOfFinset_pi_sum_Ioc_le_juskeviciusMeasure hk
    (fun i ↦ (hB i (g i)).1) (fun i ↦ (hB i (g i)).2) (fun _ ↦ rfl) ℓ x

/-- Equality-hypothesis specialization of `simple_rv_sum_Ioc_le_juskeviciusMeasure_inv_nat` under
`levyConcHalfOpen (X i) P 2 = 1 / k i` (`1 ≤ k i`). -/
theorem simple_rv_sum_Ioc_le_of_levyConc_eq_inv_nat {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) {S : ι → Finset ℝ}
    (hS : ∀ i, P {ω | X i ω ∉ (S i : Set ℝ)} = 0) {a b : ι → ℝ → ℕ}
    (hab : ∀ i, ∀ y ∈ S i, 1 ≤ b i y ∧ P.real {ω | X i ω = y} = (a i y : ℝ) / (b i y : ℝ))
    {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i)
    (hconc : ∀ i, levyConcHalfOpen (X i) P 2 = 1 / (k i : ℝ)) (ℓ : ℕ) (x : ℝ) :
    P.real {ω | (∑ i, X i ω) ∈ Set.Ioc (x - (ℓ : ℝ)) (x + (ℓ : ℝ))} ≤
      (Measure.pi fun i ↦ juskeviciusMeasure (1 / (k i : ℝ))).real
        {z | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} :=
  simple_rv_sum_Ioc_le_juskeviciusMeasure_inv_nat hindep hX hS hab hk
    (fun i ↦ (hconc i).le) ℓ x

end UnitFractionSimpleRV

/-! ### 4. Discretized rational mixture, continuity synthesis, and Theorem 1.2 -/

section MainInequality

private lemma discretizeLaw_pi_sum_Ioc_le_of_rational {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) {M_disc : ℕ} (hM : 1 ≤ M_disc) {m n k : ι → ℕ}
    (hk : ∀ i, 1 ≤ k i) (hn : ∀ i, 1 ≤ n i)
    (hlo : ∀ i, 1 / ((k i : ℝ) + 1) < (m i : ℝ) / (n i : ℝ))
    (hhi : ∀ i, (m i : ℝ) / (n i : ℝ) ≤ 1 / (k i : ℝ))
    (hconc : ∀ i, levyConcMeasure (discretizeLaw (μ i) M_disc) 2 ≤ (m i : ℝ) / (n i : ℝ))
    (ℓ : ℕ) (x : ℝ) :
    (Measure.pi fun i ↦ discretizeLaw (μ i) M_disc).real
        {z | (∑ i, z i) ∈ Set.Ioc (x - (ℓ : ℝ)) (x + (ℓ : ℝ))} ≤
      (Measure.pi fun i ↦ juskeviciusMeasure ((m i : ℝ) / (n i : ℝ))).real
        {z | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} := by
  classical
  have _ : ∀ i, IsProbabilityMeasure (discretizeLaw (μ i) M_disc) :=
    fun i ↦ isProbabilityMeasure_discretizeLaw (μ i) hM
  have _ : ∀ i, IsProbabilityMeasure (juskeviciusMeasure ((m i : ℝ) / (n i : ℝ))) := fun i ↦
    isProbabilityMeasure_juskeviciusMeasure
      (lt_trans (div_pos zero_lt_one (by positivity)) (hlo i))
  let τ : ι → ℝ := fun i ↦ (k i : ℝ) * ((k i : ℝ) + 1) * ((m i : ℝ) / (n i : ℝ)) - (k i : ℝ)
  have hrepr := fun i ↦
    twoSeparatedFinset_repr_discretizeLaw (μ i) hM (hk i) (hn i) (hlo i) (hhi i) (hconc i)
  let P_d : ι → ℕ := fun i ↦ (hrepr i).2.choose
  have hP_spec := fun i ↦ (hrepr i).2.choose_spec
  let K_d : ι → ℕ := fun i ↦ (n i - k i * m i) * P_d i
  let L_d : ι → ℕ := fun i ↦ ((k i + 1) * m i - n i) * P_d i
  let A_d : (i : ι) → Fin (K_d i) → Finset ℝ := fun i ↦ (hP_spec i).2.2.2.2.2.2.2.choose
  let B_d : (i : ι) → Fin (L_d i) → Finset ℝ :=
    fun i ↦ (hP_spec i).2.2.2.2.2.2.2.choose_spec.choose
  have hAB_spec := fun i ↦ (hP_spec i).2.2.2.2.2.2.2.choose_spec.choose_spec
  let γ : ι → Type := fun i ↦ Fin (K_d i) ⊕ Fin (L_d i)
  let c : (i : ι) → γ i → ℝ≥0∞ := fun i ↦
    Sum.elim (fun _ ↦ ENNReal.ofReal ((1 - τ i) / (K_d i : ℝ)))
      (fun _ ↦ ENNReal.ofReal (τ i / (L_d i : ℝ)))
  let k_t : (i : ι) → γ i → ℕ := fun i ↦ Sum.elim (fun _ ↦ k i + 1) (fun _ ↦ k i)
  let S_t : (i : ι) → γ i → Finset ℝ := fun i ↦ Sum.elim (A_d i) (B_d i)
  have hk_t : ∀ i (l : γ i), 1 ≤ k_t i l := fun i l ↦ by
    have hki := hk i
    cases l <;> dsimp only [k_t, Sum.elim_inl, Sum.elim_inr] <;> omega
  have hcard_t : ∀ i (l : γ i), #(S_t i l) = k_t i l := fun i l ↦ by
    cases l with
    | inl j => exact (hAB_spec i).1 j |>.1
    | inr j => exact (hAB_spec i).2.1 j |>.1
  have hsep_t : ∀ i (l : γ i), ∀ u ∈ S_t i l, ∀ v ∈ S_t i l, u ≠ v → 2 ≤ |u - v| := fun i l ↦ by
    cases l with
    | inl j => exact (hAB_spec i).1 j |>.2
    | inr j => exact (hAB_spec i).2.1 j |>.2
  let θ₁ : (i : ι) → γ i → Measure ℝ := fun i l ↦ Measure.uniformOfFinset (S_t i l)
  let θ₂ : (i : ι) → γ i → Measure ℝ := fun i l ↦ arithProgMeasure (k_t i l)
  have _ : ∀ i l, IsProbabilityMeasure (θ₁ i l) :=
    fun i l ↦ isProbabilityMeasure_uniformOfFinset_of_card_pos (hk_t i l) (hcard_t i l)
  have _ : ∀ i l, IsProbabilityMeasure (θ₂ i l) :=
    fun i l ↦ isProbabilityMeasure_arithProgMeasure (hk_t i l)
  have hc_ne_top : ∀ i l, c i l ≠ ⊤ := fun i l ↦ by
    cases l <;> exact ENNReal.ofReal_ne_top
  have hdisc_sum : ∀ i, discretizeLaw (μ i) M_disc = ∑ l : γ i, c i l • θ₁ i l := fun i ↦ by
    rw [Fintype.sum_sum_type]
    exact (hAB_spec i).2.2
  have hjusk_sum : ∀ i,
      juskeviciusMeasure ((m i : ℝ) / (n i : ℝ)) = ∑ l : γ i, c i l • θ₂ i l := fun i ↦ by
    rw [Fintype.sum_sum_type]
    exact (sum_smul_arithProgMeasure_eq_juskeviciusMeasure (hk i) (hP_spec i).2.2.1
      ⟨(hlo i).le, hhi i⟩ (hP_spec i).2.2.2.2.1).symm
  let E₁ : Set (ι → ℝ) := {z | (∑ i, z i) ∈ Set.Ioc (x - (ℓ : ℝ)) (x + (ℓ : ℝ))}
  let E₂ : Set (ι → ℝ) := {z | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)}
  refine ENNReal.toReal_mono (measure_ne_top _ E₂) ?_
  have hpi₁ : (Measure.pi fun i ↦ discretizeLaw (μ i) M_disc) =
      ∑ g : (i : ι) → γ i, (∏ i, c i (g i)) • Measure.pi (fun i ↦ θ₁ i (g i)) := by
    rw [show (fun i ↦ discretizeLaw (μ i) M_disc) = fun i ↦ ∑ l : γ i, c i l • θ₁ i l from
      funext hdisc_sum]
    exact measure_pi_finset_sum c θ₁ hc_ne_top
  have hpi₂ : (Measure.pi fun i ↦ juskeviciusMeasure ((m i : ℝ) / (n i : ℝ))) =
      ∑ g : (i : ι) → γ i, (∏ i, c i (g i)) • Measure.pi (fun i ↦ θ₂ i (g i)) := by
    rw [show (fun i ↦ juskeviciusMeasure ((m i : ℝ) / (n i : ℝ))) =
      fun i ↦ ∑ l : γ i, c i l • θ₂ i l from funext hjusk_sum]
    exact measure_pi_finset_sum c θ₂ hc_ne_top
  rw [hpi₁, hpi₂, measure_finset_sum_apply, measure_finset_sum_apply]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (measure_le_of_measureReal_le ?_) zero_le
  exact twoSeparated_uniformOfFinset_pi_sum_Ioc_le (fun i ↦ hk_t i (g i))
    (fun i ↦ hcard_t i (g i)) (fun i ↦ hsep_t i (g i)) (fun _ ↦ rfl) ℓ x

private lemma exists_nat_mem_Ioc_of_mem_Ioc {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    ∃ k : ℕ, 1 ≤ k ∧ 1 / ((k : ℝ) + 1) < r ∧ r ≤ 1 / (k : ℝ) := by
  obtain ⟨k₀, hk₀, hmem⟩ := exists_nat_mem_Icc_of_mem_Ioc hr
  rcases eq_or_lt_of_le hmem.1 with rfl | hgt
  · refine ⟨k₀ + 1, by omega, ?_, by push_cast; exact le_rfl⟩
    have hk1_pos : (0 : ℝ) < ((k₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show (1 / ((k₀ : ℝ) + 1) : ℝ) = 1 / ((k₀ + 1 : ℕ) : ℝ) by push_cast; rfl]
    exact one_div_lt_one_div_of_lt hk1_pos (by linarith)
  · exact ⟨k₀, hk₀, hgt, hmem.2⟩

private lemma exists_rational_upper_approx {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioc 0 1) {M : ℕ}
    (hM : 1 ≤ M) :
    ∃ m n k : ℕ, 1 ≤ k ∧ 1 ≤ n ∧
      1 / ((k : ℝ) + 1) < (m : ℝ) / (n : ℝ) ∧
      (m : ℝ) / (n : ℝ) ≤ 1 / (k : ℝ) ∧
      min 1 (α₀ + 2 / (M : ℝ)) ≤ (m : ℝ) / (n : ℝ) ∧
      |(m : ℝ) / (n : ℝ) - α₀| ≤ 3 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases le_or_gt 1 (α₀ + 2 / (M : ℝ)) with htop | hlt
  · refine ⟨1, 1, 1, le_rfl, le_rfl, by norm_num, by norm_num, ?_, ?_⟩
    · rw [min_eq_left htop]
      norm_num
    · rw [Nat.cast_one, div_one, abs_of_nonneg (sub_nonneg.mpr hα₀.2)]
      have h23 : 2 / (M : ℝ) ≤ 3 / (M : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hM_pos.le
      linarith [hα₀.2]
  · have hbtwn : α₀ + 2 / (M : ℝ) < min 1 (α₀ + 3 / (M : ℝ)) := by
      refine lt_min hlt ?_
      have h23 : 2 / (M : ℝ) < 3 / (M : ℝ) :=
        div_lt_div_of_pos_right (by norm_num) hM_pos
      linarith
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hbtwn
    have hq_real_pos : (0 : ℝ) < (q : ℝ) := by
      have : (0 : ℝ) < 2 / (M : ℝ) := by positivity
      linarith [hα₀.1]
    have hq_pos : 0 < q := Rat.cast_pos.mp hq_real_pos
    let m : ℕ := q.num.toNat
    let n : ℕ := q.den
    have hn : 1 ≤ n := q.den_pos
    have hmn_eq : (m : ℝ) / (n : ℝ) = (q : ℝ) := by
      have hnum : (m : ℤ) = q.num := Int.toNat_of_nonneg (le_of_lt (Rat.num_pos.mpr hq_pos))
      rw [Rat.cast_def, ← hnum, Int.cast_natCast]
    have hq_le_one : (q : ℝ) ≤ 1 := hq_hi.le.trans (min_le_left _ _)
    obtain ⟨k, hk, hk_lo, hk_hi⟩ :=
      exists_nat_mem_Ioc_of_mem_Ioc ⟨hq_real_pos, hq_le_one⟩
    refine ⟨m, n, k, hk, hn, hmn_eq ▸ hk_lo, hmn_eq ▸ hk_hi, ?_, ?_⟩
    · rw [hmn_eq]
      exact (min_le_right _ _).trans hq_lo.le
    · rw [hmn_eq, abs_sub_le_iff]
      have hhi_add : (q : ℝ) < α₀ + 3 / (M : ℝ) := hq_hi.trans_le (min_le_right _ _)
      have : (0 : ℝ) < 2 / (M : ℝ) := by positivity
      have : (0 : ℝ) < 3 / (M : ℝ) := by positivity
      exact ⟨by linarith, by linarith⟩

private lemma pi_sum_Ioc_le_juskeviciusMeasure_fin {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {α : Fin d → ℝ} (hα : ∀ i, α i ∈ Set.Ioc 0 1)
    (hconc : ∀ i, levyConcMeasure (μ i) 2 ≤ α i) (ℓ : ℕ) (x : ℝ) :
    (Measure.pi μ).real {z : Fin d → ℝ | (∑ i, z i) ∈ Set.Ioc (x - (ℓ : ℝ)) (x + (ℓ : ℝ))} ≤
      (Measure.pi fun i ↦ juskeviciusMeasure (α i)).real
        {z : Fin d → ℝ | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} := by
  have hchoice := fun (M : ℕ) (i : Fin d) ↦
    exists_rational_upper_approx (hα i) (M := M + 1) (by omega)
  let m : ℕ → Fin d → ℕ := fun M i ↦ (hchoice M i).choose
  let n_den : ℕ → Fin d → ℕ := fun M i ↦ (hchoice M i).choose_spec.choose
  let k : ℕ → Fin d → ℕ := fun M i ↦ (hchoice M i).choose_spec.choose_spec.choose
  have hspec := fun M i ↦ (hchoice M i).choose_spec.choose_spec.choose_spec
  let q : ℕ → Fin d → ℝ := fun M i ↦ (m M i : ℝ) / (n_den M i : ℝ)
  have hdisc_le : ∀ M : ℕ,
      (Measure.pi fun i ↦ discretizeLaw (μ i) (M + 1)).real
          {z : Fin d → ℝ | (∑ i, z i) ∈ Set.Ioc (x - (ℓ : ℝ)) (x + (ℓ : ℝ))} ≤
        (Measure.pi fun i ↦ juskeviciusMeasure (q M i)).real
          {z : Fin d → ℝ | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} := fun M ↦ by
    refine discretizeLaw_pi_sum_Ioc_le_of_rational μ (by omega)
      (fun i ↦ (hspec M i).1) (fun i ↦ (hspec M i).2.1)
      (fun i ↦ (hspec M i).2.2.1) (fun i ↦ (hspec M i).2.2.2.1) (fun i ↦ ?_) ℓ x
    have _ : IsProbabilityMeasure (discretizeLaw (μ i) (M + 1)) :=
      isProbabilityMeasure_discretizeLaw (μ i) (by omega)
    have hle1 : levyConcMeasure (discretizeLaw (μ i) (M + 1)) 2 ≤ 1 :=
      levyConcMeasure_le_one _ 2
    have habs := abs_levyConcMeasure_discretizeLaw_sub_le (μ i) (m := M + 1) (by omega) 2
    have hle2 : levyConcMeasure (discretizeLaw (μ i) (M + 1)) 2 ≤
        α i + 2 / ((M + 1 : ℕ) : ℝ) := by
      linarith [(abs_sub_le_iff.mp habs).1, hconc i]
    exact (le_min hle1 hle2).trans (hspec M i).2.2.2.2.1
  have h_inv_tendsto : Tendsto (fun M : ℕ ↦ 1 / ((M + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun M ↦ ?_
    push_cast; rfl
  have hlhs : Tendsto
      (fun M : ℕ ↦ (Measure.pi fun i ↦ discretizeLaw (μ i) (M + 1)).real
        {z : Fin d → ℝ | (∑ i, z i) ∈ Set.Ioc (x - (ℓ : ℝ)) (x + (ℓ : ℝ))})
      atTop
      (𝓝 ((Measure.pi μ).real
        {z : Fin d → ℝ | (∑ i, z i) ∈ Set.Ioc (x - (ℓ : ℝ)) (x + (ℓ : ℝ))})) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_)
      (by simpa [mul_zero] using h_inv_tendsto.const_mul (2 * (d : ℝ)))
    rw [Real.norm_eq_abs]
    have hIoc : Set.Ioc (x - (ℓ : ℝ)) (x + (ℓ : ℝ)) =
        Set.Ioc (x - (ℓ : ℝ)) ((x - (ℓ : ℝ)) + 2 * (ℓ : ℝ)) := by
      congr 1; ring
    rw [hIoc]
    refine (abs_pi_sum_discretizeLaw_Ioc_sub_le μ (m := M + 1) (by omega)
      (x - (ℓ : ℝ)) (2 * (ℓ : ℝ))).trans_eq ?_
    push_cast; ring
  have hq_mem : ∀ M : ℕ, q M ∈ {β : Fin d → ℝ | ∀ i, β i ∈ Set.Ioc 0 1} := fun M i ↦ by
    have hk_pos : (0 : ℝ) < (k M i : ℝ) := Nat.cast_pos.mpr (hspec M i).1
    have hk1_pos : (0 : ℝ) < (k M i : ℝ) + 1 := by positivity
    exact ⟨lt_trans (by positivity) (hspec M i).2.2.1,
      ((hspec M i).2.2.2.1).trans (div_le_one_of_le₀
        (by exact_mod_cast (hspec M i).1) hk_pos.le)⟩
  have hq_tendsto : Tendsto q atTop (𝓝 α) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_)
      (by simpa [mul_zero] using h_inv_tendsto.const_mul 3)
    rw [Real.norm_eq_abs]
    refine ((hspec M i).2.2.2.2.2).trans_eq ?_
    push_cast; ring
  have hrhs : Tendsto
      (fun M : ℕ ↦ (Measure.pi fun i ↦ juskeviciusMeasure (q M i)).real
        {z : Fin d → ℝ | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)})
      atTop
      (𝓝 ((Measure.pi fun i ↦ juskeviciusMeasure (α i)).real
        {z : Fin d → ℝ | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)})) := by
    simp_rw [juskeviciusMeasure_pi_sum_mem_eq_intMeasure _ measurableSet_Ioc]
    let sInt : Set (Fin d → ℤ) :=
      {z : Fin d → ℤ | ((∑ i, z i : ℤ) : ℝ) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)}
    exact ((continuousOn_pi_juskeviciusIntMeasure_real sInt).continuousWithinAt hα).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hq_tendsto, Filter.Eventually.of_forall hq_mem⟩)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hdisc_le)

/-- **Pointwise interval comparison**: for mutually independent real random variables `X i`
(`i : ι`) satisfying `levyConcHalfOpen (X i) P 2 ≤ α i` with `α i ∈ [0, 1]`, and every integer
`ℓ ≥ 1` and `x : ℝ`, the probability that `∑ i, X i` lies in `(x - ℓ, x + ℓ]` is at most the
probability that `∑ i, z i` lies in `(-ℓ, ℓ]` under
`Measure.pi (fun i ↦ juskeviciusMeasure (α i))`. -/
theorem probReal_sum_Ioc_le_juskeviciusMeasure_pi_centered {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) {α : ι → ℝ}
    (hα : ∀ i, α i ∈ Set.Icc 0 1) (hconc : ∀ i, levyConcHalfOpen (X i) P 2 ≤ α i)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : ℝ) :
    P.real {ω | (∑ i, X i ω) ∈ Set.Ioc (x - (ℓ : ℝ)) (x + (ℓ : ℝ))} ≤
      (Measure.pi fun i ↦ juskeviciusMeasure (α i)).real
        {z | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} := by
  have hα_ioc : ∀ i, α i ∈ Set.Ioc 0 1 := fun i ↦
    ⟨(levyConcHalfOpen_pos (X i) P (by norm_num)).trans_le (hconc i), (hα i).2⟩
  have _ : ∀ i, IsProbabilityMeasure (juskeviciusMeasure (α i)) :=
    fun i ↦ isProbabilityMeasure_juskeviciusMeasure (hα_ioc i).1
  rcases isEmpty_or_nonempty ι with hemp | _hne
  · have h0_mem : (0 : ℝ) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ) := by
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
      exact ⟨by linarith, hℓ_pos.le⟩
    have huniv : {z : ι → ℝ | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} = Set.univ := by
      ext z
      simp [h0_mem]
    rw [huniv, probReal_univ]
    exact (measureReal_mono (μ := P) (Set.subset_univ _)).trans_eq probReal_univ
  · rw [probReal_sum_eq_pi_map_real hindep hX measurableSet_Ioc]
    have _ : ∀ i, IsProbabilityMeasure (P.map (X i)) :=
      fun i ↦ (Measure.isProbabilityMeasure_map_iff (hX i)).mpr inferInstance
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    rw [pi_sum_real_equiv e (fun i ↦ P.map (X i)) measurableSet_Ioc,
      pi_sum_real_equiv e (fun i ↦ juskeviciusMeasure (α i)) measurableSet_Ioc]
    exact pi_sum_Ioc_le_juskeviciusMeasure_fin (fun j ↦ P.map (X (e.symm j)))
      (fun j ↦ hα_ioc (e.symm j))
      (fun j ↦ levyConcHalfOpen_def (X (e.symm j)) P 2 ▸ hconc (e.symm j)) ℓ x

/-- **Centered-interval attainment for sums of independent `juskeviciusMeasure` laws**: for
`α i ∈ (0, 1]` and `ℓ ≥ 1`, the scale-`2 * ℓ` Lévy concentration of `∑ i, z i` under
`Measure.pi (fun i ↦ juskeviciusMeasure (α i))` equals the probability of `(-ℓ, ℓ]`. -/
theorem levyConc_sum_pi_juskeviciusMeasure {ι : Type*} [Fintype ι] {α : ι → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc 0 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    levyConcHalfOpen (fun z : ι → ℝ ↦ ∑ i, z i) (Measure.pi fun i ↦ juskeviciusMeasure (α i))
        (2 * (ℓ : ℝ)) =
      (Measure.pi fun i ↦ juskeviciusMeasure (α i)).real
        {z | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} := by
  let Q_pi : Measure (ι → ℝ) := Measure.pi fun i ↦ juskeviciusMeasure (α i)
  have _ : ∀ i, IsProbabilityMeasure (juskeviciusMeasure (α i)) :=
    fun i ↦ isProbabilityMeasure_juskeviciusMeasure (hα i).1
  have hsum_meas : Measurable (fun z : ι → ℝ ↦ ∑ i, z i) := by fun_prop
  refine le_antisymm ?_ ?_
  · rw [levyConcHalfOpen_le_iff hsum_meas.aemeasurable]
    intro x
    have hIoc : Set.Ioc x (x + 2 * (ℓ : ℝ)) =
        Set.Ioc ((x + (ℓ : ℝ)) - (ℓ : ℝ)) ((x + (ℓ : ℝ)) + (ℓ : ℝ)) := by
      congr 1 <;> ring
    rw [hIoc]
    have hindep_pi : iIndepFun (fun i (z : ι → ℝ) ↦ z i) Q_pi :=
      iIndepFun_pi (X := fun _ (y : ℝ) ↦ y) (fun _ ↦ aemeasurable_id)
    exact probReal_sum_Ioc_le_juskeviciusMeasure_pi_centered hindep_pi
      (fun i ↦ (measurable_pi_apply i).aemeasurable)
      (fun i ↦ ⟨(hα i).1.le, (hα i).2⟩)
      (fun i ↦ (levyConc_eval_pi_juskeviciusMeasure hα i).le) hℓ (x + (ℓ : ℝ))
  · have hge := probReal_Ioc_le_levyConcHalfOpen (P := Q_pi) hsum_meas.aemeasurable (2 * (ℓ : ℝ))
      (-(ℓ : ℝ))
    have hset : {z : ι → ℝ | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (-(ℓ : ℝ) + 2 * (ℓ : ℝ))} =
        {z : ι → ℝ | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} := by
      congr 1 with z
      have heq : -(ℓ : ℝ) + 2 * (ℓ : ℝ) = (ℓ : ℝ) := by ring
      rw [heq]
    rwa [hset] at hge

/-- **The sharp Kolmogorov–Rogozin inequality (product-measure form)**: for mutually independent
real random variables `X i` (`i : ι`) satisfying `levyConcHalfOpen (X i) P 2 ≤ α i` with
`α i ∈ [0, 1]`, and every integer `ℓ ≥ 1`, the scale-`2 * ℓ` concentration of `∑ i, X i` is at
most that of `∑ i, z i` under `Measure.pi (fun i ↦ juskeviciusMeasure (α i))`. -/
theorem levyConc_sum_le_juskeviciusMeasure_pi {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {α : ι → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1)
    (hconc : ∀ i, levyConcHalfOpen (X i) P 2 ≤ α i) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P (2 * (ℓ : ℝ)) ≤
      levyConcHalfOpen (fun z : ι → ℝ ↦ ∑ i, z i)
        (Measure.pi fun i ↦ juskeviciusMeasure (α i)) (2 * (ℓ : ℝ)) := by
  have hα_ioc : ∀ i, α i ∈ Set.Ioc 0 1 := fun i ↦
    ⟨(levyConcHalfOpen_pos (X i) P (by norm_num)).trans_le (hconc i), (hα i).2⟩
  rw [levyConc_sum_pi_juskeviciusMeasure hα_ioc hℓ,
    levyConcHalfOpen_le_iff (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX i)]
  intro x
  have hIoc : Set.Ioc x (x + 2 * (ℓ : ℝ)) =
      Set.Ioc ((x + (ℓ : ℝ)) - (ℓ : ℝ)) ((x + (ℓ : ℝ)) + (ℓ : ℝ)) := by
    congr 1 <;> ring
  rw [hIoc]
  exact probReal_sum_Ioc_le_juskeviciusMeasure_pi_centered hindep hX hα hconc hℓ (x + (ℓ : ℝ))

/-- **The sharp Kolmogorov–Rogozin inequality (`HasLaw` random-variable form)**: if `X i`
(`i : ι`) are mutually independent real random variables on `(Ω, P)` with
`levyConcHalfOpen (X i) P 2 ≤ α i` (`α i ∈ [0, 1]`), and `T i` (`i : ι`) are mutually
independent real random variables on `(Ω', P')` with `HasLaw (T i) (juskeviciusMeasure (α i)) P'`,
then for all `ℓ ≥ 1`,
`levyConcHalfOpen (∑ i, X i) P (2 * ℓ) ≤ levyConcHalfOpen (∑ i, T i) P' (2 * ℓ)`. -/
theorem levyConc_sum_le_of_hasLaw_juskeviciusMeasure {Ω Ω' ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {α : ι → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1)
    (hconc : ∀ i, levyConcHalfOpen (X i) P 2 ≤ α i) {T : ι → Ω' → ℝ} (hT_indep : iIndepFun T P')
    (hT_law : ∀ i, HasLaw (T i) (juskeviciusMeasure (α i)) P') {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P (2 * (ℓ : ℝ)) ≤
      levyConcHalfOpen (fun ω' ↦ ∑ i, T i ω') P' (2 * (ℓ : ℝ)) := by
  rw [levyConcHalfOpen_sum_eq_levyConcHalfOpen_sum_pi hT_indep (fun i ↦ (hT_law i).aemeasurable),
    show (fun i ↦ P'.map (T i)) = fun i ↦ juskeviciusMeasure (α i) from
      funext fun i ↦ (hT_law i).map_eq]
  exact levyConc_sum_le_juskeviciusMeasure_pi hindep hX hα hconc hℓ

/-- **Saturation and optimality**: when mutually independent random variables `X i` have laws
`juskeviciusMeasure (α i)` (`α i ∈ (0, 1]`), each coordinate has exact length-`2` concentration
`α i` and `∑ i, X i` achieves the upper bound `P(∑ i, T_i(α_i) ∈ (-ℓ, ℓ])` at scale `2 * ℓ`. -/
theorem levyConc_sum_eq_of_hasLaw_juskeviciusMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {X : ι → Ω → ℝ}
    (hindep : iIndepFun X P) {α : ι → ℝ} (hα : ∀ i, α i ∈ Set.Ioc 0 1)
    (hX_law : ∀ i, HasLaw (X i) (juskeviciusMeasure (α i)) P) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∀ i, levyConcHalfOpen (X i) P 2 = α i) ∧
      levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P (2 * (ℓ : ℝ)) =
        (Measure.pi fun i ↦ juskeviciusMeasure (α i)).real
          {z | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} := by
  refine ⟨fun i ↦ by
      rw [levyConcHalfOpen_def, (hX_law i).map_eq, levyConcMeasure_juskeviciusMeasure (hα i)],
    ?_⟩
  rw [levyConcHalfOpen_sum_eq_levyConcHalfOpen_sum_pi hindep (fun i ↦ (hX_law i).aemeasurable),
    show (fun i ↦ P.map (X i)) = fun i ↦ juskeviciusMeasure (α i) from
      funext fun i ↦ (hX_law i).map_eq,
    levyConc_sum_pi_juskeviciusMeasure hα hℓ]

end MainInequality

/-! ### 5. Open-interval and closed-interval variants (line 174 Remark) -/

section OpenAndClosedVariants

/-- For every finite Borel measure `μ` on `ℝ` and every scale `h : ℝ`, the open-interval Lévy
concentration `levyConcOpenMeasure μ h` coincides with the half-open concentration
`levyConcMeasure μ h`. -/
theorem levyConcOpenMeasure_eq_levyConcMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ) :
    levyConcOpenMeasure μ h = levyConcMeasure μ h := by
  refine le_antisymm (levyConcOpenMeasure_le_levyConcMeasure μ h) ?_
  rcases le_or_gt h 0 with hh | hh
  · rw [levyConcMeasure_of_nonpos μ hh]
    exact measureReal_nonneg.trans (measureReal_Ioo_le_levyConcOpenMeasure μ h 0)
  · rw [levyConcMeasure_le_iff μ]
    intro x
    let A : ℕ → Set ℝ := fun n ↦ Set.Ioc (x + h / ((n : ℝ) + 2)) (x + h)
    have hA_mono : Monotone A := fun m n hmn ↦ by
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
      have hdiv : h / ((n : ℝ) + 2) ≤ h / ((m : ℝ) + 2) :=
        div_le_div_of_nonneg_left hh.le hm2 hle
      exact Set.Ioc_subset_Ioc_left (by linarith)
    have hA_union : (⋃ n : ℕ, A n) = Set.Ioc x (x + h) := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_Ioc, A]
      refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      · have hpos : 0 < h / ((n : ℝ) + 2) := by positivity
        linarith
      · have hyx : 0 < y - x := sub_pos.mpr h1
        obtain ⟨n, hn⟩ := exists_nat_gt (h / (y - x))
        refine ⟨n, ?_, h2⟩
        have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hlt : h / (y - x) < (n : ℝ) + 2 := by linarith
        have hdiv : h / ((n : ℝ) + 2) < y - x :=
          (div_lt_iff₀ hn2).mpr (by have := (div_lt_iff₀ hyx).mp hlt; linarith)
        linarith
    have hopen_nonneg : 0 ≤ levyConcOpenMeasure μ h :=
      measureReal_nonneg.trans (measureReal_Ioo_le_levyConcOpenMeasure μ h 0)
    have hA_le : ∀ n : ℕ, μ (A n) ≤ ENNReal.ofReal (levyConcOpenMeasure μ h) := fun n ↦ by
      have hsub : A n ⊆ Set.Ioo (x + h / ((n : ℝ) + 2)) ((x + h / ((n : ℝ) + 2)) + h) := by
        intro y hy
        have hpos : 0 < h / ((n : ℝ) + 2) := by positivity
        exact ⟨hy.1, by linarith [hy.2]⟩
      have hreal_le : μ.real (A n) ≤ levyConcOpenMeasure μ h :=
        (measureReal_mono hsub).trans
          (measureReal_Ioo_le_levyConcOpenMeasure μ h (x + h / ((n : ℝ) + 2)))
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (A n))]
      exact ENNReal.ofReal_le_ofReal hreal_le
    have hmeas_le : μ (Set.Ioc x (x + h)) ≤ ENNReal.ofReal (levyConcOpenMeasure μ h) := by
      rw [← hA_union, hA_mono.measure_iUnion]
      exact iSup_le hA_le
    rw [measureReal_def, ← ENNReal.toReal_ofReal hopen_nonneg]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le

/-- Random-variable form of open-interval concentration equality: for any finite-measure space
`(Ω, P)` and `X : Ω → ℝ`, `levyConcOpen X P h = levyConcHalfOpen X P h`. -/
theorem levyConcOpen_eq_levyConc {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    [IsFiniteMeasure P] (h : ℝ) :
    levyConcOpen X P h = levyConcHalfOpen X P h := by
  rw [levyConcOpen_def, levyConcHalfOpen_def, levyConcOpenMeasure_eq_levyConcMeasure]

/-- **Open-interval sharp Kolmogorov–Rogozin inequality**: if mutually independent real random
variables `X i` (`i : ι`) satisfy `levyConcOpen (X i) P 2 ≤ α i` with `α i ∈ [0, 1]`, then for all
`ℓ ≥ 1`, `levyConcOpen` of `∑ i, X i` at scale `2 * ℓ` is at most that of `∑ i, z i` under
`Measure.pi (fun i ↦ juskeviciusMeasure (α i))`. -/
theorem levyConcOpen_sum_le_juskeviciusMeasure_pi {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {α : ι → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1)
    (hconc : ∀ i, levyConcOpen (X i) P 2 ≤ α i) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    levyConcOpen (fun ω ↦ ∑ i, X i ω) P (2 * (ℓ : ℝ)) ≤
      levyConcOpen (fun z : ι → ℝ ↦ ∑ i, z i)
        (Measure.pi fun i ↦ juskeviciusMeasure (α i)) (2 * (ℓ : ℝ)) := by
  have hconc_half : ∀ i, levyConcHalfOpen (X i) P 2 ≤ α i :=
    fun i ↦ levyConcOpen_eq_levyConc (X i) P 2 ▸ hconc i
  have _ : ∀ i, IsProbabilityMeasure (juskeviciusMeasure (α i)) := fun i ↦
    isProbabilityMeasure_juskeviciusMeasure
      ((levyConcHalfOpen_pos (X i) P (by norm_num)).trans_le (hconc_half i))
  rw [levyConcOpen_eq_levyConc, levyConcOpen_eq_levyConc]
  exact levyConc_sum_le_juskeviciusMeasure_pi hindep hX hα hconc_half hℓ

/-- **Right-continuity of `levyConcMeasure`**: as `ε → 0⁺`, `levyConcMeasure μ (h + ε)` converges
to the closed-interval concentration `levyConcClosedMeasure μ h`. -/
theorem tendsto_levyConcMeasure_add_nhdsWithin_Ioi (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ℝ) :
    Tendsto (fun ε : ℝ ↦ levyConcMeasure μ (h + ε)) (𝓝[>] 0) (𝓝 (levyConcClosedMeasure μ h)) := by
  let a : ℕ → ℝ := fun n ↦ levyConcMeasure μ (h + 1 / ((n : ℝ) + 1))
  let L : ℝ := ⨅ n : ℕ, a n
  have hC_le_L : levyConcClosedMeasure μ h ≤ L :=
    le_ciInf fun n ↦ levyConcClosedMeasure_le_levyConcMeasure_add μ h (by positivity)
  have hL_le_C : L ≤ levyConcClosedMeasure μ h := by
    rcases le_or_gt L 0 with hL0 | hL_pos
    · exact hL0.trans (measureReal_nonneg.trans (measureReal_Icc_le_levyConcClosedMeasure μ h 0))
    · let K_compl : ℕ → Set ℝ := fun m ↦ (Set.Icc (-(m : ℝ)) (m : ℝ))ᶜ
      have hK_anti : Antitone K_compl := fun i j hij ↦
        Set.compl_subset_compl.mpr
          (Set.Icc_subset_Icc (by exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr hij))
            (by exact_mod_cast hij))
      have hK_inter : (⋂ m : ℕ, K_compl m) = ∅ := by
        ext y
        simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
        obtain ⟨m, hm⟩ := exists_nat_ge |y|
        exact ⟨m, fun hy ↦ hy (abs_le.mp hm)⟩
      have hK_tendsto : Tendsto (fun m : ℕ ↦ μ.real (K_compl m)) atTop (𝓝 0) := by
        have hm_tendsto := tendsto_measure_iInter_atTop
          (fun m ↦ (isClosed_Icc.measurableSet.compl).nullMeasurableSet) hK_anti
          ⟨0, measure_ne_top μ _⟩
        rw [hK_inter, measure_empty] at hm_tendsto
        have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm_tendsto
        rw [ENNReal.toReal_zero] at hcomp
        exact hcomp.congr fun m ↦ (measureReal_def μ (K_compl m)).symm
      obtain ⟨m₀, hm₀⟩ :=
        (hK_tendsto.eventually (gt_mem_nhds (half_pos hL_pos))).exists
      let R : ℝ := (m₀ : ℝ) + 1
      have hR_compl : μ.real (Set.Icc (-R) R)ᶜ < L / 2 := by
        refine lt_of_le_of_lt (measureReal_mono (Set.compl_subset_compl.mpr ?_)) hm₀
        exact Set.Icc_subset_Icc (by dsimp only [R]; linarith) (by dsimp only [R]; linarith)
      let η : ℕ → ℝ := fun n ↦ min (L / 2) (1 / ((n : ℝ) + 2))
      have hx_exists : ∀ n : ℕ, ∃ x : ℝ,
          L - η n < μ.real (Set.Ioc x (x + (h + 1 / ((n : ℝ) + 1)))) := fun n ↦ by
        have hη_pos : 0 < η n := lt_min (half_pos hL_pos) (by positivity)
        have hL_le_an : L ≤ a n :=
          ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact levyConcMeasure_nonneg μ _⟩ n
        have hlt : L - η n < ⨆ x : ℝ, μ.real (Set.Ioc x (x + (h + 1 / ((n : ℝ) + 1)))) := by
          rw [← levyConcMeasure_def]
          linarith
        exact (lt_ciSup_iff (bddAbove_range_measureReal_Ioc μ _)).mp hlt
      let x_seq : ℕ → ℝ := fun n ↦ (hx_exists n).choose
      have hx_gt : ∀ n : ℕ,
          L - η n < μ.real (Set.Ioc (x_seq n) (x_seq n + (h + 1 / ((n : ℝ) + 1)))) :=
        fun n ↦ (hx_exists n).choose_spec
      have hx_mem : ∀ n : ℕ, x_seq n ∈ Set.Icc (-(R + h + 2)) R := fun n ↦ by
        have hhalf_lt : L / 2 <
            μ.real (Set.Ioc (x_seq n) (x_seq n + (h + 1 / ((n : ℝ) + 1)))) := by
          have : η n ≤ L / 2 := min_le_left _ _
          linarith [hx_gt n]
        refine ⟨?_, ?_⟩
        · by_contra hlo
          have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith) (by positivity)
          have hsub : Set.Ioc (x_seq n) (x_seq n + (h + 1 / ((n : ℝ) + 1))) ⊆
              (Set.Icc (-R) R)ᶜ := fun y hy hyR ↦ by
            linarith [hy.2, hyR.1]
          linarith [measureReal_mono (μ := μ) hsub, hR_compl]
        · by_contra hhi
          have hsub : Set.Ioc (x_seq n) (x_seq n + (h + 1 / ((n : ℝ) + 1))) ⊆
              (Set.Icc (-R) R)ᶜ := fun y hy hyR ↦ by
            linarith [hy.1, hyR.2]
          linarith [measureReal_mono (μ := μ) hsub, hR_compl]
      obtain ⟨x_star, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.isSeqCompact hx_mem
      let B : ℕ → Set ℝ :=
        fun j ↦ Set.Icc (x_star - 1 / ((j : ℝ) + 1)) (x_star + h + 1 / ((j : ℝ) + 1))
      have hB_anti : Antitone B := fun i j hij ↦ by
        have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hij 1)
        exact Set.Icc_subset_Icc (by linarith) (by linarith)
      have hB_inter : (⋂ j : ℕ, B j) = Set.Icc x_star (x_star + h) := by
        ext y
        simp only [Set.mem_iInter, Set.mem_Icc, B]
        refine ⟨fun hall ↦ ?_, fun hy j ↦ ?_⟩
        · have hinv : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          refine ⟨?_, ?_⟩
          · have hlim1 : Tendsto (fun j : ℕ ↦ x_star - 1 / ((j : ℝ) + 1)) atTop (𝓝 x_star) := by
              simpa using tendsto_const_nhds.sub hinv
            exact le_of_tendsto' hlim1 (fun j ↦ (hall j).1)
          · have hlim2 : Tendsto (fun j : ℕ ↦ x_star + h + 1 / ((j : ℝ) + 1))
                atTop (𝓝 (x_star + h)) := by
              simpa using tendsto_const_nhds.add hinv
            exact ge_of_tendsto' hlim2 (fun j ↦ (hall j).2)
        · have hpos : 0 < 1 / ((j : ℝ) + 1) := by positivity
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hL_le_B : ∀ j : ℕ, L ≤ μ.real (B j) := fun j ↦ by
        let δ : ℝ := 1 / ((j : ℝ) + 1)
        have hδ_pos : 0 < δ := by positivity
        have hev1 : ∀ᶠ k : ℕ in atTop, |x_seq (φ k) - x_star| < δ / 2 := by
          have := (Metric.tendsto_nhds.mp hφ_lim) (δ / 2) (half_pos hδ_pos)
          exact this.mono fun k hk ↦ by simpa [Real.dist_eq] using hk
        have hinv_φ : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
        have hev2 : ∀ᶠ k : ℕ in atTop, 1 / ((φ k : ℝ) + 1) < δ / 2 :=
          hinv_φ.eventually (gt_mem_nhds (half_pos hδ_pos))
        have hev_bound : ∀ᶠ k : ℕ in atTop, L - 1 / ((φ k : ℝ) + 2) ≤ μ.real (B j) := by
          filter_upwards [hev1, hev2] with k hk1 hk2
          have hsub : Set.Ioc (x_seq (φ k)) (x_seq (φ k) + (h + 1 / ((φ k : ℝ) + 1))) ⊆ B j := by
            intro y hy
            have habs := abs_lt.mp hk1
            exact ⟨by linarith [hy.1, habs.1], by linarith [hy.2, habs.2, hk2]⟩
          have hη_le : η (φ k) ≤ 1 / ((φ k : ℝ) + 2) := min_le_right _ _
          linarith [hx_gt (φ k), measureReal_mono (μ := μ) hsub]
        have hinv2_φ : Tendsto (fun k : ℕ ↦ L - 1 / ((φ k : ℝ) + 2)) atTop (𝓝 L) := by
          have h2 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat 1)
            refine this.congr fun n ↦ ?_
            dsimp only [Function.comp_apply]
            push_cast; ring
          simpa using tendsto_const_nhds.sub (h2.comp hφ_mono.tendsto_atTop)
        exact le_of_tendsto hinv2_φ hev_bound
      have hB_tendsto : Tendsto (fun j : ℕ ↦ μ.real (B j)) atTop
          (𝓝 (μ.real (Set.Icc x_star (x_star + h)))) := by
        have hm_tendsto := tendsto_measure_iInter_atTop
          (fun j ↦ isClosed_Icc.measurableSet.nullMeasurableSet) hB_anti
          ⟨0, measure_ne_top μ _⟩
        rw [hB_inter] at hm_tendsto
        have hcomp := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hm_tendsto
        rw [← measureReal_def] at hcomp
        exact hcomp.congr fun j ↦ (measureReal_def μ (B j)).symm
      exact (ge_of_tendsto' hB_tendsto hL_le_B).trans
        (measureReal_Icc_le_levyConcClosedMeasure μ h x_star)
  have hL_eq : L = levyConcClosedMeasure μ h := le_antisymm hL_le_C hC_le_L
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  obtain ⟨n, hn⟩ :=
    exists_lt_of_ciInf_lt (by linarith [hL_eq] : L < levyConcClosedMeasure μ h + δ)
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun ε hε_pos hε_dist ↦ ?_⟩
  rw [Set.mem_Ioi] at hε_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_dist
  have hlo : levyConcClosedMeasure μ h ≤ levyConcMeasure μ (h + ε) :=
    levyConcClosedMeasure_le_levyConcMeasure_add μ h hε_pos
  have hhi : levyConcMeasure μ (h + ε) ≤ a n :=
    levyConcMeasure_mono μ (by linarith)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

private lemma tendsto_levyConc_add_nhdsWithin_Ioi {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (h : ℝ) :
    Tendsto (fun ε : ℝ ↦ levyConcHalfOpen X P (h + ε)) (𝓝[>] 0) (𝓝 (levyConcClosed X P h)) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  simp_rw [levyConcHalfOpen_def, levyConcClosed_def]
  exact tendsto_levyConcMeasure_add_nhdsWithin_Ioi (P.map X) h

/-- **Closed-interval sharp Kolmogorov–Rogozin inequality (strong half-open extremal bound)**:
for mutually independent real random variables `X i` (`i : ι`) satisfying
`levyConcClosed (X i) P 2 ≤ α i` with `α i ∈ [0, 1]`, and every integer `ℓ ≥ 1`,
`levyConcClosed (∑ i, X i) P (2 * ℓ)` is bounded above by the half-open extremal concentration
`levyConcHalfOpen (∑ i, z i) (Measure.pi (fun i ↦ juskeviciusMeasure (α i))) (2 * ℓ)`. -/
theorem levyConcClosed_sum_le_juskeviciusMeasure_pi {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {α : ι → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1)
    (hconc : ∀ i, levyConcClosed (X i) P 2 ≤ α i) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    levyConcClosed (fun ω ↦ ∑ i, X i ω) P (2 * (ℓ : ℝ)) ≤
      levyConcHalfOpen (fun z : ι → ℝ ↦ ∑ i, z i)
        (Measure.pi fun i ↦ juskeviciusMeasure (α i)) (2 * (ℓ : ℝ)) := by
  have hα_ioc : ∀ i, α i ∈ Set.Ioc 0 1 := fun i ↦
    ⟨(levyConcHalfOpen_pos (X i) P (by norm_num)).trans_le
      ((levyConcHalfOpen_le_levyConcClosed (X i) P 2).trans (hconc i)), (hα i).2⟩
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hsum_ae : AEMeasurable (fun ω ↦ ∑ i, X i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX i
  have _ : IsProbabilityMeasure (P.map (fun ω ↦ ∑ i, X i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hsum_ae).mpr inferInstance
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  let r : ℕ → ℝ := fun m ↦ (2 * (ℓ : ℝ)) / (2 * (ℓ : ℝ) + ε m)
  let Y : ℕ → ι → Ω → ℝ := fun m i ω ↦ r m * X i ω
  let α_m : ℕ → ι → ℝ := fun m i ↦ max (α i) (levyConcHalfOpen (Y m i) P 2)
  have hαm_ioc : ∀ m i, α_m m i ∈ Set.Ioc 0 1 := fun m i ↦
    ⟨lt_of_lt_of_le (hα_ioc i).1 (le_max_left _ _),
      max_le (hα i).2 (levyConcHalfOpen_le_one (Y m i) P 2)⟩
  have hstep : ∀ m : ℕ,
      levyConcClosed (fun ω ↦ ∑ i, X i ω) P (2 * (ℓ : ℝ)) ≤
        (Measure.pi fun i ↦ juskeviciusMeasure (α_m m i)).real
          {z | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} := fun m ↦ by
    have hε_pos : 0 < ε m := by positivity
    have hr_pos : 0 < r m := by positivity
    have h1 : levyConcClosed (fun ω ↦ ∑ i, X i ω) P (2 * (ℓ : ℝ)) ≤
        levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P (2 * (ℓ : ℝ) + ε m) := by
      rw [levyConcClosed_def, levyConcHalfOpen_def]
      exact levyConcClosedMeasure_le_levyConcMeasure_add _ (2 * (ℓ : ℝ)) hε_pos
    have hsum_Y : (fun ω ↦ ∑ i, Y m i ω) = fun ω ↦ r m * ∑ i, X i ω := by
      ext ω
      exact (Finset.mul_sum Finset.univ (fun i ↦ X i ω) (r m)).symm
    have hdiv_sum : (2 * (ℓ : ℝ)) / r m = 2 * (ℓ : ℝ) + ε m := by
      dsimp only [r]
      have hden : 2 * (ℓ : ℝ) + ε m ≠ 0 := by positivity
      field_simp
    have h2 : levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P (2 * (ℓ : ℝ) + ε m) =
        levyConcHalfOpen (fun ω ↦ ∑ i, Y m i ω) P (2 * (ℓ : ℝ)) := by
      rw [hsum_Y, levyConcHalfOpen_const_mul hsum_ae hr_pos, hdiv_sum]
    have hY_indep : iIndepFun (Y m) P :=
      hindep.comp (fun _ y ↦ r m * y) (fun _ ↦ measurable_const_mul (r m))
    have hY_ae : ∀ i, AEMeasurable (Y m i) P := fun i ↦ (hX i).const_mul (r m)
    have h3 := levyConc_sum_le_juskeviciusMeasure_pi hY_indep hY_ae
      (fun i ↦ ⟨(hαm_ioc m i).1.le, (hαm_ioc m i).2⟩) (fun i ↦ le_max_right _ _) hℓ
    rw [levyConc_sum_pi_juskeviciusMeasure (hαm_ioc m) hℓ] at h3
    exact (h1.trans_eq h2).trans h3
  have hαm_tendsto : Tendsto α_m atTop (𝓝 α) := by
    rw [tendsto_pi_nhds]
    intro i
    have hdiv2 : ∀ m : ℕ, 2 / r m = 2 + ε m / (ℓ : ℝ) := fun m ↦ by
      dsimp only [r]
      have hden1 : 2 * (ℓ : ℝ) + ε m ≠ 0 := by positivity
      have hden2 : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
      field_simp
    have hY_conc : (fun m : ℕ ↦ levyConcHalfOpen (Y m i) P 2) =
        fun m : ℕ ↦ levyConcHalfOpen (X i) P (2 + ε m / (ℓ : ℝ)) := by
      ext m
      have hr_pos : 0 < r m := by positivity
      rw [levyConcHalfOpen_const_mul (hX i) hr_pos, hdiv2 m]
    have hδ_tendsto : Tendsto (fun m : ℕ ↦ ε m / (ℓ : ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun m ↦ by
        rw [Set.mem_Ioi]; positivity⟩
      have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [zero_div] using hε_lim.div_const (ℓ : ℝ)
    have hconc_lim : Tendsto (fun m : ℕ ↦ levyConcHalfOpen (Y m i) P 2) atTop
        (𝓝 (levyConcClosed (X i) P 2)) := by
      rw [hY_conc]
      exact (tendsto_levyConc_add_nhdsWithin_Ioi (hX i) 2).comp hδ_tendsto
    have hmax_lim : Tendsto (fun m : ℕ ↦ α_m m i) atTop
        (𝓝 (max (α i) (levyConcClosed (X i) P 2))) :=
      (tendsto_const_nhds.max hconc_lim)
    rwa [max_eq_left (hconc i)] at hmax_lim
  have hrhs_tendsto : Tendsto
      (fun m : ℕ ↦ (Measure.pi fun i ↦ juskeviciusMeasure (α_m m i)).real
        {z | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)})
      atTop
      (𝓝 ((Measure.pi fun i ↦ juskeviciusMeasure (α i)).real
        {z | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)})) := by
    simp_rw [juskeviciusMeasure_pi_sum_mem_eq_intMeasure _ measurableSet_Ioc]
    let sInt : Set (ι → ℤ) :=
      {z : ι → ℤ | ((∑ i, z i : ℤ) : ℝ) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)}
    have hcwa := (continuousOn_pi_juskeviciusIntMeasure_real sInt).continuousWithinAt hα_ioc
    exact hcwa.tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hαm_tendsto, Filter.Eventually.of_forall hαm_ioc⟩)
  rw [levyConc_sum_pi_juskeviciusMeasure hα_ioc hℓ]
  exact ge_of_tendsto' hrhs_tendsto hstep

/-- **Closed-interval sharp Kolmogorov–Rogozin inequality**: for mutually independent real random
variables `X i` (`i : ι`) satisfying `levyConcClosed (X i) P 2 ≤ α i` with `α i ∈ [0, 1]`, and
every integer `ℓ ≥ 1`, `levyConcClosed (∑ i, X i) P (2 * ℓ)` is at most
`levyConcClosed (∑ i, z i) (Measure.pi (fun i ↦ juskeviciusMeasure (α i))) (2 * ℓ)`. -/
theorem levyConcClosed_sum_le_levyConcClosed_juskeviciusMeasure_pi {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) {α : ι → ℝ}
    (hα : ∀ i, α i ∈ Set.Icc 0 1) (hconc : ∀ i, levyConcClosed (X i) P 2 ≤ α i)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    levyConcClosed (fun ω ↦ ∑ i, X i ω) P (2 * (ℓ : ℝ)) ≤
      levyConcClosed (fun z : ι → ℝ ↦ ∑ i, z i)
        (Measure.pi fun i ↦ juskeviciusMeasure (α i)) (2 * (ℓ : ℝ)) := by
  have _ : ∀ i, IsProbabilityMeasure (juskeviciusMeasure (α i)) := fun i ↦
    isProbabilityMeasure_juskeviciusMeasure
      ((levyConcHalfOpen_pos (X i) P (by norm_num)).trans_le
        ((levyConcHalfOpen_le_levyConcClosed (X i) P 2).trans (hconc i)))
  exact (levyConcClosed_sum_le_juskeviciusMeasure_pi hindep hX hα hconc hℓ).trans
    (levyConcHalfOpen_le_levyConcClosed _ _ _)

end OpenAndClosedVariants

/-! ### 6. Concrete `[Nontrivial]` heterogeneous non-vacuity witness -/

section Witnesses

/-- Concrete `[Nontrivial]` heterogeneous witness on `ι = Fin 2`, `α = ![2 / 3, 1 / 2]`, `ℓ = 1`
under `P = Measure.pi ![Measure.uniformOfFinset {0, 1, 3}, arithProgMeasure 2]`: all hypotheses of
`levyConc_sum_le_juskeviciusMeasure_pi` hold jointly, the coordinate concentrations equal `2 / 3`
and `1 / 2`, the extremal bound `levyConcHalfOpen (z_0 + z_1) (T(2 / 3) × T(1 / 2)) 2` equals
`1 / 2`, and `levyConcHalfOpen (X_0 + X_1) P 2 = 1 / 2`. -/
theorem main_inequality_heterogeneous_witness :
    let μ : Fin 2 → Measure ℝ := ![Measure.uniformOfFinset {0, 1, 3}, arithProgMeasure 2]
    let P : Measure (Fin 2 → ℝ) := Measure.pi μ
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i z ↦ z i
    let α : Fin 2 → ℝ := ![2 / 3, 1 / 2]
    Nontrivial (Fin 2 → ℝ) ∧
      IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ i : Fin 2, levyConcHalfOpen (X i) P 2 = α i) ∧
      levyConcHalfOpen (fun z : Fin 2 → ℝ ↦ ∑ i, z i)
          (Measure.pi fun i ↦ juskeviciusMeasure (α i)) 2 = 1 / 2 ∧
      levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P 2 = 1 / 2 := by
  classical
  intro μ P X α
  have hS0_card : #({0, 1, 3} : Finset ℝ) = 3 := by
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_singleton]
  have hμ0_prob : IsProbabilityMeasure (Measure.uniformOfFinset ({0, 1, 3} : Finset ℝ)) :=
    isProbabilityMeasure_uniformOfFinset_of_card_pos (by omega) hS0_card
  have hμ_prob : ∀ i : Fin 2, IsProbabilityMeasure (μ i) :=
    Fin.forall_fin_two.mpr ⟨by dsimp only [μ]; exact hμ0_prob,
      by dsimp only [μ]; exact isProbabilityMeasure_arithProgMeasure (by omega)⟩
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hindep : iIndepFun X P :=
    iIndepFun_pi (X := fun _ (y : ℝ) ↦ y) (fun _ ↦ aemeasurable_id)
  have hX_conc : ∀ i : Fin 2, levyConcHalfOpen (X i) P 2 = α i := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [levyConcHalfOpen_def, (measurePreserving_eval μ 0).map_eq]
      exact twoSeparatedFinset_repr_zero_one_three_witness.2.1
    · rw [levyConcHalfOpen_def, (measurePreserving_eval μ 1).map_eq]
      simp only [μ, α, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [levyConcMeasure_arithProgMeasure (by omega)]
      norm_num
  have hα_ioc : ∀ i : Fin 2, α i ∈ Set.Ioc 0 1 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> dsimp only [α] <;> constructor <;> norm_num
  have hα_icc : ∀ i : Fin 2, α i ∈ Set.Icc 0 1 :=
    fun i ↦ ⟨(hα_ioc i).1.le, (hα_ioc i).2⟩
  have hrhs_val :
      levyConcHalfOpen (fun z : Fin 2 → ℝ ↦ ∑ i, z i)
        (Measure.pi fun i ↦ juskeviciusMeasure (α i)) 2 = 1 / 2 := by
    have h2 : (2 : ℝ) = 2 * ((1 : ℕ) : ℝ) := by norm_num
    conv_lhs => rw [h2]
    rw [levyConc_sum_pi_juskeviciusMeasure hα_ioc le_rfl, Nat.cast_one,
      juskeviciusMeasure_pi_sum_mem_eq_intMeasure _ measurableSet_Ioc]
    let Q_int : Measure (Fin 2 → ℤ) := Measure.pi fun i ↦ juskeviciusIntMeasure (α i)
    have _ : ∀ i : Fin 2, IsProbabilityMeasure (juskeviciusIntMeasure (α i)) :=
      fun i ↦ isProbabilityMeasure_juskeviciusIntMeasure (hα_ioc i).1
    let box : Fin 2 → Finset ℤ := ![{-1, 0, 1}, {-1, 1}]
    let B : Finset (Fin 2 → ℤ) := Fintype.piFinset box
    let E : Set (Fin 2 → ℤ) := {z : Fin 2 → ℤ | ((∑ i, z i : ℤ) : ℝ) ∈ Set.Ioc (-1 : ℝ) 1}
    have hbox_prob : ∀ i : Fin 2, juskeviciusIntMeasure (α i) (box i : Set ℤ) = 1 := by
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · refine (prob_compl_eq_zero_iff (box 0).measurableSet).mp ?_
        simp only [box, α, Matrix.cons_val_zero, Finset.coe_insert, Finset.coe_singleton]
        exact juskeviciusIntMeasure_compl_three_point_of_mem_Icc ⟨by norm_num, by norm_num⟩
      · refine (prob_compl_eq_zero_iff (box 1).measurableSet).mp ?_
        simp only [box, α, Matrix.cons_val_one, Matrix.cons_val_zero]
        have h12 : (1 / 2 : ℝ) = 1 / ((2 : ℕ) : ℝ) := by norm_num
        rw [h12, juskeviciusIntMeasure_inv_nat (by omega), ← arithProgSupport_two]
        exact arithProgIntMeasure_compl_support 2
    have hB_compl : Q_int (B : Set (Fin 2 → ℤ))ᶜ = 0 :=
      (prob_compl_eq_zero_iff B.measurableSet).mpr <| by
        rw [show (B : Set (Fin 2 → ℤ)) = Set.univ.pi (fun i : Fin 2 ↦ (box i : Set ℤ)) by
          ext z; simp [B], Measure.pi_pi]
        simp [hbox_prob]
    let pairSet : Finset (Fin 2 → ℤ) := {![-1, 1], ![0, 1], ![1, -1]}
    have hinter_eq : E ∩ (B : Set (Fin 2 → ℤ)) = (pairSet : Set (Fin 2 → ℤ)) := by
      ext z
      dsimp only [E, B, box, pairSet]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.sum_univ_two, Finset.mem_coe,
        Fintype.mem_piFinset, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Finset.mem_insert, Finset.mem_singleton]
      have hz : ((z 0 + z 1 : ℤ) : ℝ) ∈ Set.Ioc (-1 : ℝ) 1 ↔ z 0 + z 1 = 0 ∨ z 0 + z 1 = 1 := by
        rw [Set.mem_Ioc]
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
        · have h1' : (-1 : ℤ) < z 0 + z 1 := by exact_mod_cast h1
          have h2' : z 0 + z 1 ≤ 1 := by exact_mod_cast h2
          omega
        · rcases h with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
      rw [hz]
      refine ⟨fun ⟨hsum, hz0, hz1⟩ ↦ ?_, fun hp ↦ ?_⟩
      · rcases hz0 with h0 | h0 | h0 <;> rcases hz1 with h1 | h1
        all_goals
          first
          | omega
          | (left; ext i; fin_cases i <;> simpa using ‹_›)
          | (right; left; ext i; fin_cases i <;> simpa using ‹_›)
          | (right; right; ext i; fin_cases i <;> simpa using ‹_›)
      · rcases hp with rfl | rfl | rfl <;> decide
    have hE_eq : Q_int E = Q_int (pairSet : Set (Fin 2 → ℤ)) := by
      rw [← hinter_eq]
      refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
      have hsub : E ⊆ E ∩ (B : Set (Fin 2 → ℤ)) ∪ (B : Set (Fin 2 → ℤ))ᶜ := fun z hz ↦
        if hzB : z ∈ (B : Set (Fin 2 → ℤ)) then Or.inl ⟨hz, hzB⟩ else Or.inr hzB
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [hB_compl]))
    have hne12 : (![-1, 1] : Fin 2 → ℤ) ≠ ![0, 1] := fun h ↦ by
      have := congrFun h 0; norm_num at this
    have hne13 : (![-1, 1] : Fin 2 → ℤ) ≠ ![1, -1] := fun h ↦ by
      have := congrFun h 0; norm_num at this
    have hne23 : (![0, 1] : Fin 2 → ℤ) ≠ ![1, -1] := fun h ↦ by
      have := congrFun h 0; norm_num at this
    have hsing : ∀ z : Fin 2 → ℤ,
        Q_int.real {z} =
          (juskeviciusIntMeasure (2 / 3 : ℝ)).real {z 0} *
            (juskeviciusIntMeasure (1 / 2 : ℝ)).real {z 1} := fun z ↦ by
      dsimp only [Q_int, α]
      rw [measureReal_def, Measure.pi_singleton, Fin.prod_univ_two, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def]
      rfl
    change Q_int.real E = 1 / 2
    rw [show Q_int.real E = Q_int.real (pairSet : Set (Fin 2 → ℤ)) by
      simp only [measureReal_def, hE_eq]]
    have hfin_real : ∀ T : Finset (Fin 2 → ℤ),
        Q_int.real (T : Set (Fin 2 → ℤ)) = ∑ z ∈ T, Q_int.real {z} := fun T ↦ by
      induction T using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.coe_insert, Set.insert_eq,
          measureReal_union (μ := Q_int) (Set.disjoint_singleton_left.mpr (by simpa using ha))
            s.measurableSet,
          Finset.sum_insert ha, ih]
    rw [hfin_real pairSet]
    dsimp only [pairSet]
    rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
      Finset.sum_singleton, hsing, hsing, hsing]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [juskeviciusIntMeasure_real_singleton_neg_one_of_mem_Icc ⟨by norm_num, by norm_num⟩,
      juskeviciusIntMeasure_real_singleton_one_of_mem_Icc ⟨by norm_num, by norm_num⟩,
      juskeviciusIntMeasure_real_singleton_zero_of_mem_Icc ⟨by norm_num, by norm_num⟩,
      juskeviciusIntMeasure_real_singleton_one_of_mem_Icc ⟨by norm_num, by norm_num⟩,
      juskeviciusIntMeasure_real_singleton_neg_one_of_mem_Icc ⟨by norm_num, by norm_num⟩]
    norm_num
  have hlhs_le : levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P 2 ≤ 1 / 2 := by
    have h2 : (2 : ℝ) = 2 * ((1 : ℕ) : ℝ) := by norm_num
    have hle := levyConc_sum_le_juskeviciusMeasure_pi hindep
      (fun i ↦ (measurable_pi_apply i).aemeasurable) hα_icc (fun i ↦ (hX_conc i).le) le_rfl
    rwa [← h2, hrhs_val] at hle
  have hlhs_ge : (1 / 2 : ℝ) ≤ levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P 2 := by
    have hge := probReal_Ioc_le_levyConcHalfOpen (P := P)
      (by fun_prop : Measurable (fun ω : Fin 2 → ℝ ↦ ∑ i, X i ω)).aemeasurable 2 0
    rw [zero_add] at hge
    let U₁ : Set (Fin 2 → ℝ) := Set.univ.pi ![({0, 1} : Set ℝ), ({1} : Set ℝ)]
    let U₂ : Set (Fin 2 → ℝ) := Set.univ.pi ![({3} : Set ℝ), ({-1} : Set ℝ)]
    have hdisj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun ω hω1 hω2 ↦ by
      have h1 : ω 1 = 1 := by simpa [U₁] using hω1 1 (Set.mem_univ 1)
      have h2 : ω 1 = -1 := by simpa [U₂] using hω2 1 (Set.mem_univ 1)
      linarith
    have hU₂_meas : MeasurableSet U₂ := MeasurableSet.univ_pi fun i ↦ by
      fin_cases i <;> simp
    have hsub : U₁ ∪ U₂ ⊆ {ω : Fin 2 → ℝ | (∑ i, X i ω) ∈ Set.Ioc (0 : ℝ) 2} := by
      intro ω hω
      dsimp only [X]
      rw [Set.mem_ofPred_eq, Fin.sum_univ_two, Set.mem_Ioc]
      rcases hω with hω1 | hω2
      · have h0 : ω 0 = 0 ∨ ω 0 = 1 := by simpa [U₁] using hω1 0 (Set.mem_univ 0)
        have h1 : ω 1 = 1 := by simpa [U₁] using hω1 1 (Set.mem_univ 1)
        rcases h0 with h0 | h0 <;> constructor <;> linarith
      · have h0 : ω 0 = 3 := by simpa [U₂] using hω2 0 (Set.mem_univ 0)
        have h1 : ω 1 = -1 := by simpa [U₂] using hω2 1 (Set.mem_univ 1)
        constructor <;> linarith
    have hμ0_pair : (Measure.uniformOfFinset ({0, 1, 3} : Finset ℝ)).real ({0, 1} : Set ℝ) =
        2 / 3 := by
      let μ₀ := Measure.uniformOfFinset ({0, 1, 3} : Finset ℝ)
      have h0 : μ₀.real ({0} : Set ℝ) = 1 / 3 := by
        rw [measureReal_def, Measure.uniformOfFinset_apply_singleton,
          ite_eq_left_iff.mpr (fun h ↦ absurd (by simp : (0 : ℝ) ∈ ({0, 1, 3} : Finset ℝ)) h),
          hS0_card]
        norm_num
      have h1 : μ₀.real ({1} : Set ℝ) = 1 / 3 := by
        rw [measureReal_def, Measure.uniformOfFinset_apply_singleton,
          ite_eq_left_iff.mpr (fun h ↦ absurd (by simp : (1 : ℝ) ∈ ({0, 1, 3} : Finset ℝ)) h),
          hS0_card]
        norm_num
      rw [Set.insert_eq,
        measureReal_union (μ := μ₀) (Set.disjoint_singleton.mpr (by norm_num))
          (measurableSet_singleton _),
        h0, h1]
      norm_num
    have hμ0_three : (Measure.uniformOfFinset ({0, 1, 3} : Finset ℝ)).real ({3} : Set ℝ) =
        1 / 3 := by
      rw [measureReal_def, Measure.uniformOfFinset_apply_singleton,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by simp : (3 : ℝ) ∈ ({0, 1, 3} : Finset ℝ)) h),
        hS0_card]
      norm_num
    have hμ1_one : (arithProgMeasure 2).real ({1} : Set ℝ) = 1 / 2 := by
      rw [arithProgMeasure_def, map_measureReal_apply (measurable_of_countable _)
        (measurableSet_singleton _)]
      have hpre : (Int.cast : ℤ → ℝ) ⁻¹' ({1} : Set ℝ) = ({1} : Set ℤ) := by
        ext z; simp
      rw [hpre, arithProgIntMeasure_real_singleton, arithProgSupport_two]
      norm_num
    have hμ1_neg : (arithProgMeasure 2).real ({-1} : Set ℝ) = 1 / 2 := by
      rw [arithProgMeasure_def, map_measureReal_apply (measurable_of_countable _)
        (measurableSet_singleton _)]
      have hpre : (Int.cast : ℤ → ℝ) ⁻¹' ({-1} : Set ℝ) = ({-1} : Set ℤ) := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by subst h; norm_num⟩
      rw [hpre, arithProgIntMeasure_real_singleton, arithProgSupport_two]
      norm_num
    have hU₁_val : P.real U₁ = 1 / 3 := by
      dsimp only [P, U₁, μ]
      rw [measureReal_def, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hμ0_pair, hμ1_one]
      norm_num
    have hU₂_val : P.real U₂ = 1 / 6 := by
      dsimp only [P, U₂, μ]
      rw [measureReal_def, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hμ0_three, hμ1_neg]
      norm_num
    have hunion_val : P.real (U₁ ∪ U₂) = 1 / 2 := by
      rw [measureReal_union hdisj hU₂_meas, hU₁_val, hU₂_val]
      norm_num
    exact hunion_val ▸ (measureReal_mono (μ := P) hsub).trans hge
  exact ⟨inferInstance, hP_prob, hindep, hX_conc, hrhs_val, le_antisymm hlhs_le hlhs_ge⟩

end Witnesses

end Papers.arxiv_2201_09861
