module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Saki, Usef Faghihi, "A Fundamental
   Probabilistic Fuzzy Logic Framework Suitable for Causal Reasoning", arXiv:2205.15016 (v1),
   https://arxiv.org/abs/2205.15016. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15016.DiscretePFL
public import TauCeti.Probability.Cdf.Density
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Density
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Measure-Theoretic Probabilistic Fuzzy Logic and Generalized Dirac Calculus

This module formalizes Appendix D and the general measure-theoretic core of Section 10 of Amir
Saki and Usef Faghihi, *"A Fundamental Probabilistic Fuzzy Logic Framework Suitable for Causal
Reasoning"* (`arXiv:2205.15016v1`). Continuous generalized PDFs, conditional laws, the rainfall
example, and Zadeh's PFL comparison continue in `Papers.«arxiv-2205.15016».ContinuousPFL`.

1. **Generalized PDFs, Dirac Delta & Heaviside Step Calculus (Appendix D)**:
   Discrete pushforwards (`map_eq_sum_dirac_of_mem_finset`); `heaviside a t` and its link with
   `(Measure.dirac a).real (Set.Iic t)` and `cdf (Measure.dirac a) t`; symbolic Dirac integrals;
   and decompositions against `mixedRefMeasure` and `countableMixedRefMeasure`.
2. **Canonical Continuous/General Experiment ($\star$) Realization**:
   Selection kernel `contExpKernel` and measure `contExpMeasure μX pA := μX ⊗ₘ contExpKernel pA`
   on `ℝ × Bool` with `contX`, `contXi`, `contSelectionEvent`, `contE`, and `experimentFiberProb`.
3. **General Measure-Theoretic Disintegration, Dirac Mixture & Expectation**:
   Piecewise law of $\xi_{X,A}$, Dirac-mixture laws (`map_xi_eq_withDensity_add_dirac`,
   `map_xi_eq_withDensity_diag_add_dirac`), and $\mathbb{E}(\xi_{X,A}) = x_A +
   \int_{\mathbb{R}} (x - x_A)\mathbb{P}(x \text{ is } A)\,\mathrm{d}\mathbb{P}_X(x)$.

## Main declarations

* Appendix D: `heaviside`, `dirac_real_Iic_eq_heaviside`, `cdf_dirac_eq_heaviside`,
  `setIntegral_dirac_Iic`, `setIntegral_volume_add_dirac_Iic`,
  `setIntegral_volume_add_dirac_Iic_eq_Iio`, `mixedRefMeasure`,
  `setIntegral_mixedRefMeasure_Iic`, `countableMixedRefMeasure`,
  `setIntegral_countableMixedRefMeasure_Iic`, `map_eq_sum_dirac_of_mem_finset`.
* Section 10 (general measure-theoretic core): `contExpKernel`, `contExpMeasure`, `contX`,
  `contSelectionEvent`, `contE`, `contXi`, `experimentFiberProb`, `map_contX_contExpMeasure`,
  `contXi_ae_eq_xiRV`, `contExpMeasure_real_omegaIsA`, `contExpMeasure_contXi_kernel_law`,
  `experimentFiberProb_eq_probReal_xiElem`, `experimentStar_law_of_cond_eq`,
  `probReal_xi_preimage_piecewise`, `map_xi_eq_withDensity_add_dirac`, `xiDiagonalProb`,
  `map_xi_eq_withDensity_diag_add_dirac`, `integrable_xi_of_experimentStar`,
  `integral_xi_eq_add_integral`, `integral_contXi_contExpMeasure`,
  `integral_xiRV_contExpMeasure`.

## Source correspondence

From `arXiv:2205.15016`
(`A_FUNDAMENTAL_PROBABILISTIC_FUZZY_LOGIC_FRAMEWORK_SUITABLE_FOR_CAUSAL_REASONING.tex`,
`arXiv:2205.15016v1`, lines 1156–1216 and 1868–1931): Appendix D (lines 1868–1931) and
Section 10 through Theorem `\label{expectedvalueingeneral}` (lines 1156–1216).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_15016

section Helpers

private lemma measure_eq_of_real_eq {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ s, MeasurableSet s → μ.real s = ν.real s) :
    μ = ν := by
  ext s hs; rw [← ENNReal.ofReal_toReal (measure_ne_top μ s),
    ← ENNReal.ofReal_toReal (measure_ne_top ν s)]; congr 1; exact h s hs
private lemma measureReal_add_apply {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : Set α) : (μ + ν).real s = μ.real s + ν.real s := by
  rw [measureReal_def, add_apply, ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top ν s),
    ← measureReal_def, ← measureReal_def]
private lemma measureReal_smul_ofReal_apply {α : Type*} [MeasurableSpace α] {c : ℝ}
    (hc : 0 ≤ c) (μ : Measure α) (s : Set α) : (ENNReal.ofReal c • μ).real s = c * μ.real s := by
  rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
    ← measureReal_def]
private lemma dirac_apply_of_notMem {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {a : α} {s : Set α} (h : a ∉ s) : Measure.dirac a s = 0 := by
  classical
  rw [Measure.dirac_apply, Set.indicator_of_notMem h]
private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (E : Set α) : (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_apply, ih, Finset.sum_insert hi]
private lemma integral_indicator_fun_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) :
    ∫ x, s.indicator (fun _ : α ↦ (1 : ℝ)) x ∂μ = μ.real s := by
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
private lemma integrable_mul_of_bdd_zero_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p g : α → ℝ} (hp : Measurable p) (hp₀ : ∀ x, 0 ≤ p x) (hp₁ : ∀ x, p x ≤ 1)
    (hg : Integrable g μ) : Integrable (fun x ↦ p x * g x) μ := by
  refine hg.mono (hp.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_; filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp₀ x)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hp₁ x)
private lemma setIntegral_add_measure_of_integrableOn {μ ν : Measure ℝ} {E : Set ℝ} {g : ℝ → ℝ}
    (hμ : IntegrableOn g E μ) (hν : IntegrableOn g E ν) :
    ∫ x in E, g x ∂(μ + ν) = (∫ x in E, g x ∂μ) + ∫ x in E, g x ∂ν := by
  rw [Measure.restrict_add, integral_add_measure hμ hν]
private lemma setIntegral_dirac_of_nonneg {a c : ℝ} (hc : 0 ≤ c) (E : Set ℝ) (g : ℝ → ℝ) :
    ∫ x in E, g x ∂(ENNReal.ofReal c • Measure.dirac a) =
      @ite ℝ (a ∈ E) (Classical.propDecidable _) (c * g a) 0 := by
  classical
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul,
    setIntegral_dirac g a E]; split_ifs <;> ring
private lemma isFiniteMeasure_withDensity_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) (hf₀ : ∀ x, 0 ≤ f x) :
    IsFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
  isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf₀)]; exact ENNReal.ofReal_ne_top)
private lemma isFiniteMeasure_smul_ofReal_dirac (c a : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac a) :=
  ⟨by rw [smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩
private lemma setIntegral_withDensity_ofReal {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) {E : Set ℝ} (hE : MeasurableSet E) :
    ∫ x in E, g x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) = ∫ x in E, f x * g x ∂μ := by
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g hE]
  exact setIntegral_congr_ae hE (ae_of_all _ fun x _ ↦ by
    rw [ENNReal.toReal_ofReal (hf₀ x), smul_eq_mul])
private lemma integrable_pA_of_bdd {μX : Measure ℝ} [IsFiniteMeasure μX]
    {pA : ℝ → ℝ} (hpA : Measurable pA) (hpA₀ : ∀ x, 0 ≤ pA x) (hpA₁ : ∀ x, pA x ≤ 1) :
    Integrable pA μX :=
  Integrable.of_bound hpA.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (hpA₀ x)]; exact hpA₁ x)
private lemma cond_isProbabilityMeasure_of_real_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Set Ω} (hE_pos : 0 < P.real E) :
    IsProbabilityMeasure (P[|E]) :=
  cond_isProbabilityMeasure (by
    rw [measureReal_def, ENNReal.toReal_pos_iff] at hE_pos; exact hE_pos.1.ne')

end Helpers

/-! ### Appendix D: Heaviside Step Function, Mixed Reference Measures, and Dirac Calculus -/

section AppendixD

/-- The Heaviside step function `U_a(t)`, equal to `0` for `t < a` and `1` for `a ≤ t`. -/
def heaviside (a t : ℝ) : ℝ := if t < a then 0 else 1
/-- Definitional unfolding of `heaviside`. -/
lemma heaviside_def (a t : ℝ) : heaviside a t = if t < a then 0 else 1 := rfl
/-- Pointwise evaluation of `heaviside`. -/
@[simp, grind =] lemma heaviside_apply (a t : ℝ) : heaviside a t = if t < a then 0 else 1 := rfl
/-- For `t < a`, `heaviside a t = 0`. -/
lemma heaviside_of_lt {a t : ℝ} (h : t < a) : heaviside a t = 0 := by simp [h]
/-- For `a ≤ t`, `heaviside a t = 1`. -/
lemma heaviside_of_le {a t : ℝ} (h : a ≤ t) : heaviside a t = 1 := by simp [not_lt.mpr h]

/-- `heaviside a` is monotone nondecreasing on `ℝ`. -/
lemma monotone_heaviside (a : ℝ) : Monotone (heaviside a) := by
  intro x y hxy; rw [heaviside_apply, heaviside_apply]; split_ifs with hxa hya hya
  · exact le_rfl
  · exact zero_le_one
  · exact absurd (lt_of_le_of_lt hxy hya) hxa
  · exact le_rfl

/-- `heaviside a` is Borel measurable on `ℝ`. -/
lemma measurable_heaviside (a : ℝ) : Measurable (heaviside a) := (monotone_heaviside a).measurable

/-- Away from `a`, `heaviside a` is continuous. -/
lemma continuousAt_heaviside {a t : ℝ} (h : t ≠ a) : ContinuousAt (heaviside a) t := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs; exact (heaviside_of_lt hs).symm
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs; exact (heaviside_of_le hs.le).symm

/-- Away from `a`, `heaviside a` has derivative `0`. -/
lemma hasDerivAt_heaviside {a t : ℝ} (h : t ≠ a) : HasDerivAt (heaviside a) 0 t := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs; exact heaviside_of_lt hs
  · refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs; exact heaviside_of_le hs.le

/-- `(Measure.dirac a).real (Set.Iic t) = heaviside a t`. -/
theorem dirac_real_Iic_eq_heaviside (a t : ℝ) :
    (Measure.dirac a).real (Set.Iic t) = heaviside a t := by
  rw [measureReal_def, heaviside_apply]; by_cases h : a ≤ t
  · rw [Measure.dirac_apply_of_mem h, ENNReal.toReal_one, ite_eq_right (not_lt.mpr h)]
  · rw [dirac_apply_of_notMem h, ENNReal.toReal_zero, ite_eq_left (lt_of_not_ge h)]

/-- `cdf (Measure.dirac a) t = heaviside a t`. -/
theorem cdf_dirac_eq_heaviside (a t : ℝ) : cdf (Measure.dirac a) t = heaviside a t := by
  rw [cdf_eq_real, dirac_real_Iic_eq_heaviside]

/-- Symbolic Dirac integral on `(-∞, t]`. -/
theorem setIntegral_dirac_Iic (a t : ℝ) (g : ℝ → ℝ) :
    ∫ x in Set.Iic t, g x ∂(Measure.dirac a) = if a ≤ t then g a else 0 :=
  setIntegral_dirac g a (Set.Iic t)

/-- Product form `∫ x in Set.Iic t, g x ∂(Measure.dirac a) = heaviside a t * g a`. -/
theorem setIntegral_dirac_Iic_eq_heaviside_mul (a t : ℝ) (g : ℝ → ℝ) :
    ∫ x in Set.Iic t, g x ∂(Measure.dirac a) = heaviside a t * g a := by
  rw [setIntegral_dirac_Iic, heaviside_apply]; by_cases h : a ≤ t <;> simp [h, not_lt.mpr]

/-- Symbolic Dirac integral over `ℝ`. -/
theorem integral_dirac_eq_eval (a : ℝ) (g : ℝ → ℝ) : ∫ x, g x ∂(Measure.dirac a) = g a :=
  integral_dirac g a

/-- Decomposition of the integral over `(-∞, t]` against `volume + Measure.dirac a` for `a ≤ t`. -/
theorem setIntegral_volume_add_dirac_Iic {a t : ℝ} (hat : a ≤ t) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Iic t) volume) :
    ∫ x in Set.Iic t, f x ∂(volume + Measure.dirac a) = (∫ x in Set.Iic t, f x) + f a := by
  rw [setIntegral_add_measure_of_integrableOn hf (integrable_dirac (by simp)).restrict,
    setIntegral_dirac f a (Set.Iic t), ite_eq_left (Set.mem_Iic.mpr hat)]

/-- Open-ray variant of `setIntegral_volume_add_dirac_Iic` using `Set.Iio t`. -/
theorem setIntegral_volume_add_dirac_Iic_eq_Iio {a t : ℝ} (hat : a ≤ t) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Iic t) volume) :
    ∫ x in Set.Iic t, f x ∂(volume + Measure.dirac a) = (∫ x in Set.Iio t, f x) + f a := by
  rw [setIntegral_volume_add_dirac_Iic hat hf, integral_Iic_eq_integral_Iio]

/-- Finite Lebesgue–Dirac mixture reference measure `t₀ • λ + ∑ (p.1 • δ_{p.2})` on `ℝ`. -/
def mixedRefMeasure (t₀ : ℝ) (atoms : List (ℝ × ℝ)) : Measure ℝ :=
  ENNReal.ofReal t₀ • volume + (atoms.map fun p ↦ ENNReal.ofReal p.1 • Measure.dirac p.2).sum
/-- Definitional unfolding of `mixedRefMeasure`. -/
lemma mixedRefMeasure_def (t₀ : ℝ) (atoms : List (ℝ × ℝ)) :
    mixedRefMeasure t₀ atoms = ENNReal.ofReal t₀ • volume +
      (atoms.map fun p ↦ ENNReal.ofReal p.1 • Measure.dirac p.2).sum := rfl

private lemma integrable_list_dirac_sum (g : ℝ → ℝ) (E : Set ℝ) :
    ∀ atoms : List (ℝ × ℝ),
      IntegrableOn g E (atoms.map fun p ↦ ENNReal.ofReal p.1 • Measure.dirac p.2).sum
  | [] => by simp [IntegrableOn]
  | p :: ps => by
    rw [List.map_cons, List.sum_cons]
    have h1 : IntegrableOn g E (ENNReal.ofReal p.1 • Measure.dirac p.2) := by
      rw [IntegrableOn, Measure.restrict_smul]
      exact (integrable_dirac (by simp)).restrict.smul_measure ENNReal.ofReal_ne_top
    exact h1.add_measure (integrable_list_dirac_sum g E ps)

private lemma setIntegral_list_dirac_sum (g : ℝ → ℝ) (E : Set ℝ) :
    ∀ atoms : List (ℝ × ℝ), (∀ p ∈ atoms, 0 ≤ p.1) →
      ∫ x in E, g x ∂(atoms.map fun p ↦ ENNReal.ofReal p.1 • Measure.dirac p.2).sum =
        (atoms.map fun p ↦ p.1 * @ite ℝ (p.2 ∈ E) (Classical.propDecidable _) (g p.2) 0).sum
  | [], _ => by simp
  | p :: ps, hpos => by
    classical
    have h1 : IntegrableOn g E (ENNReal.ofReal p.1 • Measure.dirac p.2) := by
      rw [IntegrableOn, Measure.restrict_smul]
      exact (integrable_dirac (by simp)).restrict.smul_measure ENNReal.ofReal_ne_top
    rw [List.map_cons, List.sum_cons,
      setIntegral_add_measure_of_integrableOn h1 (integrable_list_dirac_sum g E ps),
      setIntegral_dirac_of_nonneg (hpos p (List.mem_cons_self ..)) E g,
      setIntegral_list_dirac_sum g E ps (fun q hq ↦ hpos q (List.mem_cons_of_mem _ hq)),
      List.map_cons, List.sum_cons]; by_cases hp2 : p.2 ∈ E <;> simp [hp2]

/-- Linear decomposition of `∫ x in Set.Iic u, g x ∂(mixedRefMeasure t₀ atoms)`. -/
theorem setIntegral_mixedRefMeasure_Iic {t₀ u : ℝ} (ht₀ : 0 ≤ t₀) (atoms : List (ℝ × ℝ))
    (hatoms : ∀ p ∈ atoms, 0 ≤ p.1) {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Iic u) volume) :
    ∫ x in Set.Iic u, g x ∂(mixedRefMeasure t₀ atoms) =
      t₀ * (∫ x in Set.Iic u, g x) +
        (atoms.map fun p ↦ p.1 * (if p.2 ≤ u then g p.2 else 0)).sum := by
  rw [mixedRefMeasure_def, setIntegral_add_measure_of_integrableOn
      (by rw [IntegrableOn, Measure.restrict_smul]; exact hg.smul_measure ENNReal.ofReal_ne_top)
      (integrable_list_dirac_sum g (Set.Iic u) atoms),
    Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal ht₀, smul_eq_mul,
    setIntegral_list_dirac_sum g (Set.Iic u) atoms hatoms]; congr 1

/-- Countable Lebesgue–Dirac mixture reference measure `t₀ • λ + ∑ₙ tₙ • δ_{aₙ}` on `ℝ`. -/
def countableMixedRefMeasure (t₀ : ℝ) (t a : ℕ → ℝ) : Measure ℝ :=
  ENNReal.ofReal t₀ • volume + Measure.sum fun n ↦ ENNReal.ofReal (t n) • Measure.dirac (a n)
/-- Definitional unfolding of `countableMixedRefMeasure`. -/
lemma countableMixedRefMeasure_def (t₀ : ℝ) (t a : ℕ → ℝ) :
    countableMixedRefMeasure t₀ t a = ENNReal.ofReal t₀ • volume +
      Measure.sum fun n ↦ ENNReal.ofReal (t n) • Measure.dirac (a n) := rfl

/-- Linear decomposition of `∫ x in Set.Iic u, g x ∂(countableMixedRefMeasure t₀ t a)`. -/
theorem setIntegral_countableMixedRefMeasure_Iic {t₀ u : ℝ} (ht₀ : 0 ≤ t₀) {t a : ℕ → ℝ}
    (ht : ∀ n, 0 ≤ t n) {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Iic u) volume)
    (hsum : Summable (fun n ↦ t n * ‖g (a n)‖)) :
    ∫ x in Set.Iic u, g x ∂(countableMixedRefMeasure t₀ t a) =
      t₀ * (∫ x in Set.Iic u, g x) + ∑' n, t n * (if a n ≤ u then g (a n) else 0) := by
  let μs : ℕ → Measure ℝ := fun n ↦ ENNReal.ofReal (t n) • Measure.dirac (a n)
  have hterm_int : ∀ n, Integrable g ((μs n).restrict (Set.Iic u)) := fun n ↦ by
    dsimp [μs]; rw [Measure.restrict_smul]
    exact (integrable_dirac (by simp)).restrict.smul_measure ENNReal.ofReal_ne_top
  have hterm_norm : ∀ n, ∫ x, ‖g x‖ ∂((μs n).restrict (Set.Iic u)) ≤ t n * ‖g (a n)‖ := fun n ↦ by
    dsimp [μs]; rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (ht n),
      smul_eq_mul]; change t n * ∫ x in Set.Iic u, ‖g x‖ ∂(Measure.dirac (a n)) ≤ _
    rw [setIntegral_dirac (fun x ↦ ‖g x‖) (a n) (Set.Iic u)]; split_ifs
    · exact le_rfl
    · rw [mul_zero]; exact mul_nonneg (ht n) (abs_nonneg _)
  have hdir_sum := integrable_sum_measure hterm_int (Summable.of_nonneg_of_le
    (fun _ ↦ integral_nonneg fun x ↦ norm_nonneg (g x)) hterm_norm hsum)
  rw [countableMixedRefMeasure_def, setIntegral_add_measure_of_integrableOn
      (by rw [IntegrableOn, Measure.restrict_smul]; exact hg.smul_measure ENNReal.ofReal_ne_top)
      (by rw [IntegrableOn, Measure.restrict_sum_of_countable]; exact hdir_sum),
    Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal ht₀, smul_eq_mul]
  congr 1; rw [Measure.restrict_sum_of_countable, integral_sum_measure hdir_sum]
  refine tsum_congr fun n ↦ ?_; dsimp only [μs]
  rw [setIntegral_dirac_of_nonneg (a := a n) (ht n) (Set.Iic u) g]
  by_cases hle : a n ≤ u <;> simp [hle]

/-- Pushforward of a discrete random variable supported on `S : Finset ℝ` as a Dirac sum. -/
theorem map_eq_sum_dirac_of_mem_finset {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) {S : Finset ℝ}
    (hX_mem : ∀ ω, X ω ∈ S) :
    Measure.map X P = ∑ x ∈ S, ENNReal.ofReal (P.real (X ⁻¹' {x})) • Measure.dirac x := by
  classical
  ext E hE; rw [Measure.map_apply hX hE, finset_sum_measure_apply]
  have hpre : X ⁻¹' E = ⋃ x ∈ (S.filter (· ∈ E)), (X ⁻¹' {x}) := by
    ext ω; simp only [mem_preimage, mem_iUnion, Finset.mem_filter, mem_singleton_iff]
    exact ⟨fun hω ↦ ⟨X ω, ⟨hX_mem ω, hω⟩, rfl⟩, fun ⟨_, ⟨_, hxE⟩, h⟩ ↦ h ▸ hxE⟩
  have hdisj : Set.PairwiseDisjoint (↑(S.filter (· ∈ E)) : Set ℝ) (fun x ↦ X ⁻¹' {x}) := by
    intro x₁ _ x₂ _ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2))
  rw [hpre, measure_biUnion_finset hdisj (fun x _ ↦ hX (measurableSet_singleton x)),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; by_cases hxE : x ∈ E
  · simp [smul_apply, Measure.dirac_apply_of_mem hxE, hxE, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top P _)]
  · simp [smul_apply, dirac_apply_of_notMem hxE, hxE]

end AppendixD

/-! ### Canonical Continuous/General Experiment ($\star$) Realization via `Measure.compProd` -/

section CanonicalContinuous

/-- The Experiment ($\star$) selection Markov kernel sending `x : α` to the Bernoulli measure
on `Bool` with success probability `pA x` when `pA` is measurable. -/
noncomputable def contExpKernel {α : Type*} [MeasurableSpace α] (pA : α → ℝ) : Kernel α Bool :=
  @dite _ (Measurable pA) (Classical.dec _)
    (fun hpA ↦
      { toFun := fun x ↦ ENNReal.ofReal (pA x) • Measure.dirac true +
          ENNReal.ofReal (1 - pA x) • Measure.dirac false
        measurable' := by
          refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
          simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul]
          exact (hpA.ennreal_ofReal.mul measurable_const).add
            ((measurable_const.sub hpA).ennreal_ofReal.mul measurable_const) })
    (fun _ ↦ Kernel.const α (Measure.dirac false))

/-- Evaluation of `contExpKernel pA x` when `pA` is measurable. -/
@[simp, grind =] lemma contExpKernel_apply {α : Type*} [MeasurableSpace α] {pA : α → ℝ}
    (hpA : Measurable pA) (x : α) :
    contExpKernel pA x = ENNReal.ofReal (pA x) • Measure.dirac true +
      ENNReal.ofReal (1 - pA x) • Measure.dirac false := by
  dsimp [contExpKernel]; rw [dite_eq_left hpA]; rfl

/-- When `pA` is measurable with values in `[0, 1]`, `contExpKernel pA` is a Markov kernel. -/
lemma isMarkovKernel_contExpKernel {α : Type*} [MeasurableSpace α] {pA : α → ℝ}
    (hpA : Measurable pA) (hpA₀ : ∀ x, 0 ≤ pA x) (hpA₁ : ∀ x, pA x ≤ 1) :
    IsMarkovKernel (contExpKernel pA) where
  isProbabilityMeasure x := ⟨by
    rw [contExpKernel_apply hpA x, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (hpA₀ x) (sub_nonneg.mpr (hpA₁ x)), add_sub_cancel, ENNReal.ofReal_one]⟩

/-- Canonical Experiment ($\star$) probability measure `μX ⊗ₘ contExpKernel pA` on `ℝ × Bool`. -/
noncomputable def contExpMeasure (μX : Measure ℝ) (pA : ℝ → ℝ) : Measure (ℝ × Bool) :=
  μX ⊗ₘ contExpKernel pA
/-- Definitional unfolding of `contExpMeasure`. -/
lemma contExpMeasure_def (μX : Measure ℝ) (pA : ℝ → ℝ) :
    contExpMeasure μX pA = μX ⊗ₘ contExpKernel pA := rfl

/-- `contExpMeasure μX pA` is a probability measure when `μX` is and `pA : ℝ → [0, 1]`. -/
lemma isProbabilityMeasure_contExpMeasure (μX : Measure ℝ) [IsProbabilityMeasure μX]
    {pA : ℝ → ℝ} (hpA : Measurable pA) (hpA₀ : ∀ x, 0 ≤ pA x) (hpA₁ : ∀ x, pA x ≤ 1) :
    IsProbabilityMeasure (contExpMeasure μX pA) := by
  have : IsMarkovKernel (contExpKernel pA) := isMarkovKernel_contExpKernel hpA hpA₀ hpA₁
  rw [contExpMeasure_def]; infer_instance

/-- First coordinate random variable `X(x, b) = x` on `ℝ × Bool`. -/
def contX (ω : ℝ × Bool) : ℝ := ω.1
/-- Definitional unfolding of `contX`. -/
lemma contX_def (ω : ℝ × Bool) : contX ω = ω.1 := rfl
/-- Pointwise evaluation of `contX`. -/
@[simp, grind =] lemma contX_apply (ω : ℝ × Bool) : contX ω = ω.1 := rfl
/-- `contX` is Borel measurable. -/
lemma measurable_contX : Measurable contX := measurable_fst

/-- The raw selection event `{ω : ℝ × Bool | ω.2 = true}` on `ℝ × Bool`. -/
def contSelectionEvent : Set (ℝ × Bool) := {ω | ω.2 = true}
/-- Definitional unfolding of `contSelectionEvent`. -/
lemma contSelectionEvent_def : contSelectionEvent = {ω : ℝ × Bool | ω.2 = true} := rfl
/-- Membership characterization for `contSelectionEvent`. -/
@[simp, grind =] lemma mem_contSelectionEvent_iff (ω : ℝ × Bool) :
    ω ∈ contSelectionEvent ↔ ω.2 = true := Iff.rfl
/-- `contSelectionEvent` is measurable. -/
lemma measurableSet_contSelectionEvent : MeasurableSet contSelectionEvent :=
  measurable_snd (measurableSet_singleton true)

/-- Base-guarded selection event family `contE xA x` on `ℝ × Bool`. -/
def contE (xA x : ℝ) : Set (ℝ × Bool) := if x = xA then ∅ else contSelectionEvent
/-- Definitional unfolding of `contE`. -/
lemma contE_def (xA x : ℝ) : contE xA x = if x = xA then ∅ else contSelectionEvent := rfl
/-- Pointwise evaluation of `contE`. -/
@[simp, grind =] lemma contE_apply (xA x : ℝ) :
    contE xA x = if x = xA then ∅ else contSelectionEvent := rfl
/-- Every `contE xA x` is measurable. -/
lemma measurableSet_contE (xA x : ℝ) : MeasurableSet (contE xA x) := by
  rw [contE_def]; split_ifs
  · exact MeasurableSet.empty
  · exact measurableSet_contSelectionEvent

/-- Canonical Experiment ($\star$) random variable `if b = true then x else xA`. -/
def contXi (xA : ℝ) (ω : ℝ × Bool) : ℝ := if ω.2 = true then ω.1 else xA
/-- Definitional unfolding of `contXi`. -/
lemma contXi_def (xA : ℝ) (ω : ℝ × Bool) : contXi xA ω = if ω.2 = true then ω.1 else xA := rfl
/-- Pointwise evaluation of `contXi`. -/
@[simp, grind =] lemma contXi_apply (xA : ℝ) (ω : ℝ × Bool) :
    contXi xA ω = if ω.2 = true then ω.1 else xA := rfl
/-- `contXi xA` is Borel measurable. -/
lemma measurable_contXi (xA : ℝ) : Measurable (contXi xA) :=
  measurable_fst.ite measurableSet_contSelectionEvent measurable_const

/-- Fiberwise probability `\mathbb{1}_E(x) p_A(x) + \mathbb{1}_E(x_A)(1 - p_A(x))`. -/
def experimentFiberProb (pA : ℝ → ℝ) (xA : ℝ) (E : Set ℝ) (x : ℝ) : ℝ :=
  @ite ℝ (x ∈ E) (Classical.propDecidable _) (pA x) 0 +
    @ite ℝ (xA ∈ E) (Classical.propDecidable _) (1 - pA x) 0
/-- Definitional unfolding of `experimentFiberProb`. -/
lemma experimentFiberProb_def (pA : ℝ → ℝ) (xA : ℝ) (E : Set ℝ) (x : ℝ) :
    experimentFiberProb pA xA E x = @ite ℝ (x ∈ E) (Classical.propDecidable _) (pA x) 0 +
      @ite ℝ (xA ∈ E) (Classical.propDecidable _) (1 - pA x) 0 := rfl
/-- Pointwise evaluation of `experimentFiberProb`. -/
@[simp, grind =] lemma experimentFiberProb_apply (pA : ℝ → ℝ) (xA : ℝ) (E : Set ℝ) (x : ℝ) :
    experimentFiberProb pA xA E x = @ite ℝ (x ∈ E) (Classical.propDecidable _) (pA x) 0 +
      @ite ℝ (xA ∈ E) (Classical.propDecidable _) (1 - pA x) 0 := rfl

/-- When `xA ∈ E`, `experimentFiberProb pA xA E = fun x ↦ 1 - Eᶜ.indicator pA x`. -/
lemma experimentFiberProb_of_mem_base (pA : ℝ → ℝ) {xA : ℝ} {E : Set ℝ} (hxA : xA ∈ E) :
    experimentFiberProb pA xA E = fun x ↦ (1 : ℝ) - Eᶜ.indicator pA x := by
  ext x; rw [experimentFiberProb_apply]; by_cases hx : x ∈ E
  · rw [ite_eq_left hx, ite_eq_left hxA, Set.indicator_of_notMem (not_not_intro hx)]; ring
  · rw [ite_eq_right hx, ite_eq_left hxA, Set.indicator_of_mem (hx : x ∈ Eᶜ)]; ring

/-- When `xA ∉ E`, `experimentFiberProb pA xA E = E.indicator pA`. -/
lemma experimentFiberProb_of_notMem_base (pA : ℝ → ℝ) {xA : ℝ} {E : Set ℝ} (hxA : xA ∉ E) :
    experimentFiberProb pA xA E = E.indicator pA := by
  ext x; rw [experimentFiberProb_apply]; by_cases hx : x ∈ E
  · rw [ite_eq_left hx, ite_eq_right hxA, Set.indicator_of_mem hx, add_zero]
  · rw [ite_eq_right hx, ite_eq_right hxA, Set.indicator_of_notMem hx, add_zero]

/-- `experimentFiberProb pA xA E` is measurable whenever `pA` and `E` are measurable. -/
lemma measurable_experimentFiberProb {pA : ℝ → ℝ} (hpA : Measurable pA) (xA : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) : Measurable (experimentFiberProb pA xA E) := by
  classical
  by_cases hxA : xA ∈ E
  · rw [experimentFiberProb_of_mem_base pA hxA]; exact measurable_const.sub (hpA.indicator hE.compl)
  · rw [experimentFiberProb_of_notMem_base pA hxA]; exact hpA.indicator hE

/-- Under `contExpMeasure μX pA`, the first coordinate `contX` has law `μX`. -/
theorem map_contX_contExpMeasure (μX : Measure ℝ) [SFinite μX] {pA : ℝ → ℝ}
    (hpA : Measurable pA) (hpA₀ : ∀ x, 0 ≤ pA x) (hpA₁ : ∀ x, pA x ≤ 1) :
    Measure.map contX (contExpMeasure μX pA) = μX := by
  have : IsMarkovKernel (contExpKernel pA) := isMarkovKernel_contExpKernel hpA hpA₀ hpA₁
  rw [contExpMeasure_def]; exact Measure.fst_compProd μX (contExpKernel pA)

/-- Fiber probability of `{true}` under `contExpKernel pA x` equals `pA x`. -/
theorem contExpKernel_real_singleton_true {α : Type*} [MeasurableSpace α] {pA : α → ℝ}
    (hpA : Measurable pA) (x : α) (hpA₀ : 0 ≤ pA x) : (contExpKernel pA x).real {true} = pA x := by
  rw [measureReal_def, contExpKernel_apply hpA x, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_singleton true), dirac_apply_of_notMem (by simp)]
  simp [ENNReal.toReal_ofReal hpA₀]

/-- Fiber probability of `{false}` under `contExpKernel pA x` equals `1 - pA x`. -/
theorem contExpKernel_real_singleton_false {α : Type*} [MeasurableSpace α] {pA : α → ℝ}
    (hpA : Measurable pA) (x : α) (hpA₁ : pA x ≤ 1) :
    (contExpKernel pA x).real {false} = 1 - pA x := by
  rw [measureReal_def, contExpKernel_apply hpA x, add_apply, smul_apply, smul_apply,
    dirac_apply_of_notMem (by simp), Measure.dirac_apply_of_mem (Set.mem_singleton false)]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hpA₁)]

/-- Fiber conditional probability of `Prod.mk x ⁻¹' contSelectionEvent` given `X = x` is `pA x`. -/
theorem contExpKernel_real_contSelectionEvent {pA : ℝ → ℝ} (hpA : Measurable pA) (x : ℝ)
    (hpA₀ : 0 ≤ pA x) : (contExpKernel pA x).real (Prod.mk x ⁻¹' contSelectionEvent) = pA x := by
  rw [(by ext b; cases b <;> simp [contSelectionEvent_def] :
    Prod.mk x ⁻¹' contSelectionEvent = ({true} : Set Bool))]
  exact contExpKernel_real_singleton_true hpA x hpA₀

/-- At the base point `xA` where `pA xA = 0`, the fiber probability of `{true}` is `0`. -/
theorem contExpKernel_real_singleton_true_base {pA : ℝ → ℝ} (hpA : Measurable pA) {xA : ℝ}
    (hbase : pA xA = 0) : (contExpKernel pA xA).real {true} = 0 := by
  rw [contExpKernel_real_singleton_true hpA xA (by linarith), hbase]

/-- Fiber conditional probability of `contXi xA ∈ E` given `X = x` is `experimentFiberProb`. -/
theorem contExpKernel_real_preimage_contXi {pA : ℝ → ℝ} (hpA : Measurable pA) (xA x : ℝ)
    (hpA₀ : 0 ≤ pA x) (hpA₁ : 0 ≤ 1 - pA x) (E : Set ℝ) :
    (contExpKernel pA x).real (Prod.mk x ⁻¹' (contXi xA ⁻¹' E)) =
      experimentFiberProb pA xA E x := by
  rw [measureReal_def, contExpKernel_apply hpA x, add_apply, smul_apply, smul_apply,
    experimentFiberProb_apply]
  have ht : (true : Bool) ∈ Prod.mk x ⁻¹' (contXi xA ⁻¹' E) ↔ x ∈ E := by simp [contXi_apply]
  have hf : (false : Bool) ∈ Prod.mk x ⁻¹' (contXi xA ⁻¹' E) ↔ xA ∈ E := by simp [contXi_apply]
  by_cases hx : x ∈ E <;> by_cases hxA : xA ∈ E
  · rw [Measure.dirac_apply_of_mem (ht.mpr hx), Measure.dirac_apply_of_mem (hf.mpr hxA),
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hpA₀ hpA₁,
      ENNReal.toReal_ofReal (by linarith), ite_eq_left hx, ite_eq_left hxA]
  · rw [Measure.dirac_apply_of_mem (ht.mpr hx), dirac_apply_of_notMem (fun h ↦ hxA (hf.mp h)),
      smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero, ENNReal.toReal_ofReal hpA₀,
      ite_eq_left hx, ite_eq_right hxA, add_zero]
  · rw [dirac_apply_of_notMem (fun h ↦ hx (ht.mp h)), Measure.dirac_apply_of_mem (hf.mpr hxA),
      smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add, ENNReal.toReal_ofReal hpA₁,
      ite_eq_right hx, ite_eq_left hxA, zero_add]
  · rw [dirac_apply_of_notMem (fun h ↦ hx (ht.mp h)), dirac_apply_of_notMem (fun h ↦ hxA (hf.mp h)),
      smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero, ENNReal.toReal_zero,
      ite_eq_right hx, ite_eq_right hxA, add_zero]

/-- Because `pA xA = 0`, `{ω | ω.1 = xA ∧ ω.2 = true}` has `contExpMeasure` zero. -/
theorem contExpMeasure_base_selection_null (μX : Measure ℝ) [SFinite μX] {pA : ℝ → ℝ}
    (hpA : Measurable pA) (hpA₀ : ∀ x, 0 ≤ pA x) (hpA₁ : ∀ x, pA x ≤ 1) {xA : ℝ}
    (hbase : pA xA = 0) : contExpMeasure μX pA {ω | ω.1 = xA ∧ ω.2 = true} = 0 := by
  have : IsMarkovKernel (contExpKernel pA) := isMarkovKernel_contExpKernel hpA hpA₀ hpA₁
  rw [contExpMeasure_def, (by ext ⟨x, b⟩; simp :
    ({ω : ℝ × Bool | ω.1 = xA ∧ ω.2 = true} : Set (ℝ × Bool)) = {xA} ×ˢ {true}),
    Measure.compProd_apply_prod (measurableSet_singleton xA) (measurableSet_singleton true),
    lintegral_singleton']
  · simp [contExpKernel_apply hpA xA, hbase]
  · exact (contExpKernel pA).measurable_coe (measurableSet_singleton true)

/-- Since `pA xA = 0`, `contXi xA =ᵐ[contExpMeasure μX pA] xiRV contX xA (contE xA)`. -/
theorem contXi_ae_eq_xiRV (μX : Measure ℝ) [SFinite μX] {pA : ℝ → ℝ}
    (hpA : Measurable pA) (hpA₀ : ∀ x, 0 ≤ pA x) (hpA₁ : ∀ x, pA x ≤ 1) {xA : ℝ}
    (hbase : pA xA = 0) : contXi xA =ᵐ[contExpMeasure μX pA] xiRV contX xA (contE xA) := by
  refine measure_mono_null (t := {ω : ℝ × Bool | ω.1 = xA ∧ ω.2 = true}) ?_
    (contExpMeasure_base_selection_null μX hpA hpA₀ hpA₁ hbase)
  rintro ⟨x, b⟩ hne; simp only [Set.mem_ofPred_eq] at hne ⊢; by_cases hx : x = xA
  · refine ⟨hx, ?_⟩; subst hx; by_cases hb : b = true
    · exact hb
    · exfalso; apply hne; simp [contXi_apply, xiRV_apply, contX_apply, contE_apply]
  · exfalso; apply hne
    simp [contXi_apply, xiRV_apply, contX_apply, contE_apply, hx, contSelectionEvent_def]

section CanonicalProbLaws

variable (μX : Measure ℝ) [IsProbabilityMeasure μX] {pA : ℝ → ℝ}
  (hpA : Measurable pA) (hpA₀ : ∀ x, 0 ≤ pA x) (hpA₁ : ∀ x, pA x ≤ 1)
include μX hpA hpA₀ hpA₁

private lemma contExpMeasure_real_eq_integral {S : Set (ℝ × Bool)} (hS : MeasurableSet S) :
    (contExpMeasure μX pA).real S = ∫ x, (contExpKernel pA x).real (Prod.mk x ⁻¹' S) ∂μX := by
  have : IsMarkovKernel (contExpKernel pA) := isMarkovKernel_contExpKernel hpA hpA₀ hpA₁
  have : IsProbabilityMeasure (contExpMeasure μX pA) :=
    isProbabilityMeasure_contExpMeasure μX hpA hpA₀ hpA₁
  rw [← integral_indicator_fun_one hS, contExpMeasure_def]
  change ∫ ω, S.indicator (fun _ : ℝ × Bool ↦ (1 : ℝ)) ω ∂(μX ⊗ₘ contExpKernel pA) = _
  rw [Measure.integral_compProd ((integrable_const (1 : ℝ)).indicator hS)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  have hfib : (fun b : Bool ↦ S.indicator (fun _ : ℝ × Bool ↦ (1 : ℝ)) (x, b)) =
      (Prod.mk x ⁻¹' S).indicator (fun _ : Bool ↦ (1 : ℝ)) := rfl
  rw [hfib, integral_indicator_fun_one (Set.toFinite _).measurableSet]

/-- Total probability of `contSelectionEvent` under `contExpMeasure μX pA` is `∫ x, pA x ∂μX`. -/
theorem contExpMeasure_real_contSelectionEvent :
    (contExpMeasure μX pA).real contSelectionEvent = ∫ x, pA x ∂μX := by
  rw [contExpMeasure_real_eq_integral μX hpA hpA₀ hpA₁ measurableSet_contSelectionEvent]
  exact integral_congr_ae (ae_of_all _ fun x ↦ contExpKernel_real_contSelectionEvent hpA x (hpA₀ x))

/-- Total probability of `omegaIsA contX (contE xA)` under `contExpMeasure μX pA` is
`∫ x, pA x ∂μX` whenever `pA xA = 0`. -/
theorem contExpMeasure_real_omegaIsA {xA : ℝ} (hbase : pA xA = 0) :
    (contExpMeasure μX pA).real (omegaIsA contX (contE xA)) = ∫ x, pA x ∂μX := by
  have hae : omegaIsA contX (contE xA) =ᵐ[contExpMeasure μX pA] contSelectionEvent := by
    refine measure_mono_null (t := {ω : ℝ × Bool | ω.1 = xA ∧ ω.2 = true}) ?_
      (contExpMeasure_base_selection_null μX hpA hpA₀ hpA₁ hbase)
    rintro ⟨x, b⟩ hdiff
    have hiff : ¬((x, b) ∈ omegaIsA contX (contE xA) ↔ (x, b) ∈ contSelectionEvent) := by
      simpa using hdiff
    by_cases hx : x = xA
    · subst hx; by_cases hb : b = true
      · exact ⟨rfl, hb⟩
      · exfalso; apply hiff
        simp [omegaIsA_def, contX_apply, contE_apply, contSelectionEvent_def, hb]
    · exfalso; apply hiff
      simp [omegaIsA_def, contX_apply, contE_apply, hx, contSelectionEvent_def]
  rw [measureReal_congr hae]; exact contExpMeasure_real_contSelectionEvent μX hpA hpA₀ hpA₁

/-- `contXi xA` satisfies the Experiment ($\star$) conditional kernel law given `contX`. -/
theorem contExpMeasure_contXi_kernel_law (xA : ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
    (contExpMeasure μX pA).real (contXi xA ⁻¹' E) = ∫ x, experimentFiberProb pA xA E x ∂μX := by
  rw [contExpMeasure_real_eq_integral μX hpA hpA₀ hpA₁ (measurable_contXi xA hE)]
  exact integral_congr_ae (ae_of_all _ fun x ↦
    contExpKernel_real_preimage_contXi hpA xA x (hpA₀ x) (sub_nonneg.mpr (hpA₁ x)) E)

/-- When `pA xA = 0`, `xiRV contX xA (contE xA)` satisfies the Experiment ($\star$) kernel law. -/
theorem contExpMeasure_xiRV_kernel_law {xA : ℝ} (hbase : pA xA = 0) {E : Set ℝ}
    (hE : MeasurableSet E) :
    (contExpMeasure μX pA).real (xiRV contX xA (contE xA) ⁻¹' E) =
      ∫ x, experimentFiberProb pA xA E x ∂μX := by
  have hae : xiRV contX xA (contE xA) ⁻¹' E =ᵐ[contExpMeasure μX pA] contXi xA ⁻¹' E :=
    (contXi_ae_eq_xiRV μX hpA hpA₀ hpA₁ hbase).symm.preimage E
  rw [measureReal_congr hae]; exact contExpMeasure_contXi_kernel_law μX hpA hpA₀ hpA₁ xA hE

end CanonicalProbLaws

end CanonicalContinuous

/-! ### General Measure-Theoretic Disintegration, Mixture Representation & Expectation -/

section GeneralDisintegration

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {xA : ℝ} {pA : ℝ → ℝ} {ξ : Ω → ℝ}
  (hpA : Measurable pA) (hpA₀ : ∀ x, 0 ≤ pA x) (hpA₁ : ∀ x, pA x ≤ 1)
include hpA hpA₀ hpA₁

omit [IsProbabilityMeasure P] hpA hpA₀ hpA₁ in
/-- Fiberwise event probability of `xiElem x xA (E_sel x) ⁻¹' E` equals
`experimentFiberProb pA xA E x` whenever `P.real (E_sel x) = pA x` and `pA xA = 0`. -/
lemma experimentFiberProb_eq_probReal_xiElem [IsProbabilityMeasure P]
    {x : ℝ} {E_sel : ℝ → Set Ω} (hE_sel : MeasurableSet (E_sel x))
    (hpA_eq : P.real (E_sel x) = pA x) (hbase : pA xA = 0) (E : Set ℝ) :
    P.real (xiElem x xA (E_sel x) ⁻¹' E) = experimentFiberProb pA xA E x := by
  by_cases hx : x ∈ E <;> by_cases hxA : xA ∈ E
  · have hpre : xiElem x xA (E_sel x) ⁻¹' E = Set.univ := by
      ext ω; simp only [mem_preimage, xiElem_apply, mem_univ, iff_true]
      split_ifs <;> assumption
    rw [hpre, probReal_univ, experimentFiberProb_apply, ite_eq_left hx, ite_eq_left hxA]
    by_cases hxeq : x = xA
    · subst hxeq; rw [hbase]; ring
    · ring
  · have hpre : xiElem x xA (E_sel x) ⁻¹' E = E_sel x := by
      ext ω; simp only [mem_preimage, xiElem_apply]
      split_ifs with hω
      · simp [hω, hx]
      · simp [hω, hxA]
    rw [hpre, hpA_eq, experimentFiberProb_apply, ite_eq_left hx, ite_eq_right hxA, add_zero]
  · have hpre : xiElem x xA (E_sel x) ⁻¹' E = (E_sel x)ᶜ := by
      ext ω; simp only [mem_preimage, xiElem_apply, mem_compl_iff]
      split_ifs with hω
      · simp [hω, hx]
      · simp [hω, hxA]
    rw [hpre, probReal_compl_eq_one_sub hE_sel, hpA_eq, experimentFiberProb_apply,
      ite_eq_right hx, ite_eq_left hxA, zero_add]
  · have hpre : xiElem x xA (E_sel x) ⁻¹' E = ∅ := by
      ext ω; simp only [mem_preimage, xiElem_apply, mem_empty_iff_false, iff_false]
      split_ifs <;> assumption
    rw [hpre, measureReal_empty, experimentFiberProb_apply, ite_eq_right hx, ite_eq_right hxA,
      add_zero]

omit hpA hpA₀ hpA₁ in
/-- Derives the Experiment ($\star$) pushforward law `hξ_law` from the Appendix C.6 conditional
probability equation `P(ξ ∈ E ∩ X ∈ B) = ∫ x in B, P(ξ_{x,A} ∈ E) dP_X(x)` (Section 10, line
1163). -/
theorem experimentStar_law_of_cond_eq {E_sel : ℝ → Set Ω}
    (hE_sel : ∀ x, MeasurableSet (E_sel x)) (hpA_eq : ∀ x, P.real (E_sel x) = pA x)
    (hbase : pA xA = 0)
    (hcond : ∀ {E B : Set ℝ}, MeasurableSet E → MeasurableSet B →
      P.real (ξ ⁻¹' E ∩ X ⁻¹' B) =
        ∫ x in B, P.real (xiElem x xA (E_sel x) ⁻¹' E) ∂(Measure.map X P))
    {E : Set ℝ} (hE : MeasurableSet E) :
    P.real (ξ ⁻¹' E) = ∫ x, experimentFiberProb pA xA E x ∂(Measure.map X P) := by
  have h := hcond hE MeasurableSet.univ
  rw [Set.preimage_univ, Set.inter_univ, setIntegral_univ] at h
  rw [h]
  exact integral_congr_ae (ae_of_all _ fun x ↦
    experimentFiberProb_eq_probReal_xiElem (hE_sel x) (hpA_eq x) hbase E)

/-- Piecewise law of $\xi_{X,A}$ when `xA ∈ E`. -/
theorem probReal_xi_preimage_of_mem_base
    (hξ_law : ∀ {E : Set ℝ}, MeasurableSet E →
      P.real (ξ ⁻¹' E) = ∫ x, experimentFiberProb pA xA E x ∂(Measure.map X P))
    {E : Set ℝ} (hE : MeasurableSet E) (hxA : xA ∈ E) :
    P.real (ξ ⁻¹' E) = 1 - ∫ x in Eᶜ, pA x ∂(Measure.map X P) := by
  have hp_int : Integrable pA (Measure.map X P) := integrable_pA_of_bdd hpA hpA₀ hpA₁
  rw [hξ_law hE, experimentFiberProb_of_mem_base pA hxA,
    integral_sub (integrable_const (1 : ℝ)) (hp_int.indicator hE.compl),
    integral_const, probReal_univ, one_smul, integral_indicator hE.compl]

omit [IsProbabilityMeasure P] hpA hpA₀ hpA₁ in
/-- Piecewise law of $\xi_{X,A}$ when `xA ∉ E`. -/
theorem probReal_xi_preimage_of_notMem_base
    (hξ_law : ∀ {E : Set ℝ}, MeasurableSet E →
      P.real (ξ ⁻¹' E) = ∫ x, experimentFiberProb pA xA E x ∂(Measure.map X P))
    {E : Set ℝ} (hE : MeasurableSet E) (hxA : xA ∉ E) :
    P.real (ξ ⁻¹' E) = ∫ x in E, pA x ∂(Measure.map X P) := by
  rw [hξ_law hE, experimentFiberProb_of_notMem_base pA hxA, integral_indicator hE]

/-- Combined piecewise law of $\xi_{X,A}$ for every measurable `E : Set ℝ`. -/
theorem probReal_xi_preimage_piecewise
    (hξ_law : ∀ {E : Set ℝ}, MeasurableSet E →
      P.real (ξ ⁻¹' E) = ∫ x, experimentFiberProb pA xA E x ∂(Measure.map X P))
    {E : Set ℝ} (hE : MeasurableSet E) :
    P.real (ξ ⁻¹' E) = @ite ℝ (xA ∈ E) (Classical.propDecidable _)
      (1 - ∫ x in Eᶜ, pA x ∂(Measure.map X P)) (∫ x in E, pA x ∂(Measure.map X P)) := by
  classical
  split_ifs with hxA
  · exact probReal_xi_preimage_of_mem_base hpA hpA₀ hpA₁ hξ_law hE hxA
  · exact probReal_xi_preimage_of_notMem_base hξ_law hE hxA

/-- Total probability of `ξ ≠ xA` equals `∫ x, pA x ∂(Measure.map X P)` when `pA xA = 0`. -/
theorem probReal_xi_preimage_compl_base (hbase : pA xA = 0)
    (hξ_law : ∀ {E : Set ℝ}, MeasurableSet E →
      P.real (ξ ⁻¹' E) = ∫ x, experimentFiberProb pA xA E x ∂(Measure.map X P)) :
    P.real (ξ ⁻¹' {xA}ᶜ) = ∫ x, pA x ∂(Measure.map X P) := by
  have hp_int : Integrable pA (Measure.map X P) := integrable_pA_of_bdd hpA hpA₀ hpA₁
  rw [probReal_xi_preimage_of_notMem_base hξ_law (measurableSet_singleton xA).compl (by simp),
    ← integral_add_compl (measurableSet_singleton xA) hp_int, Measure.restrict_singleton,
    integral_smul_measure, integral_dirac, smul_eq_mul, hbase, mul_zero, zero_add]

/-- Total probability of `omegaIsA X E_sel` equals `∫ x, pA x ∂(Measure.map X P)`. -/
theorem probReal_omegaIsA_eq_integral (hbase : pA xA = 0) {E_sel : ℝ → Set Ω}
    (hE_base : P (E_sel xA) = 0)
    (hξ_law : ∀ {E : Set ℝ}, MeasurableSet E →
      P.real (xiRV X xA E_sel ⁻¹' E) = ∫ x, experimentFiberProb pA xA E x ∂(Measure.map X P)) :
    P.real (omegaIsA X E_sel) = ∫ x, pA x ∂(Measure.map X P) := by
  have hae : xiRV X xA E_sel ⁻¹' {xA}ᶜ =ᵐ[P] omegaIsA X E_sel := by
    have h := (xiRV_preimage_base_ae_eq X xA hE_base).compl; simpa [Set.preimage_compl] using h
  rw [← measureReal_congr hae]; exact probReal_xi_preimage_compl_base hpA hpA₀ hpA₁ hbase hξ_law

/-- Real-valued Dirac-mixture representation of `P.real (ξ ⁻¹' E)`. -/
theorem probReal_xi_preimage_eq_add_dirac
    (hξ_law : ∀ {E : Set ℝ}, MeasurableSet E →
      P.real (ξ ⁻¹' E) = ∫ x, experimentFiberProb pA xA E x ∂(Measure.map X P))
    {E : Set ℝ} (hE : MeasurableSet E) :
    P.real (ξ ⁻¹' E) = (∫ x in E, pA x ∂(Measure.map X P)) +
      (1 - ∫ x, pA x ∂(Measure.map X P)) * (Measure.dirac xA).real E := by
  have hp_int : Integrable pA (Measure.map X P) := integrable_pA_of_bdd hpA hpA₀ hpA₁
  by_cases hxA : xA ∈ E
  · rw [probReal_xi_preimage_of_mem_base hpA hpA₀ hpA₁ hξ_law hE hxA, measureReal_def,
      Measure.dirac_apply_of_mem hxA, ENNReal.toReal_one, mul_one,
      ← integral_add_compl hE hp_int]; ring
  · rw [probReal_xi_preimage_of_notMem_base hξ_law hE hxA, measureReal_def,
      dirac_apply_of_notMem hxA, ENNReal.toReal_zero, mul_zero, add_zero]

/-- Bounds `0 ≤ 1 - ∫ x, pA x ∂(Measure.map X P) ≤ 1` for the Dirac atom weight `α`. -/
lemma alpha_mem_Icc_of_experimentStar :
    0 ≤ 1 - ∫ x, pA x ∂(Measure.map X P) ∧ 1 - ∫ x, pA x ∂(Measure.map X P) ≤ 1 := by
  have hp_int : Integrable pA (Measure.map X P) := integrable_pA_of_bdd hpA hpA₀ hpA₁
  have h0 : 0 ≤ ∫ x, pA x ∂(Measure.map X P) := integral_nonneg hpA₀
  have h1 : ∫ x, pA x ∂(Measure.map X P) ≤ 1 :=
    (integral_mono hp_int (integrable_const 1) hpA₁).trans_eq (by simp)
  exact ⟨by linarith, by linarith⟩

/-- Measure-level Dirac-mixture representation of `Measure.map ξ P`. -/
theorem map_xi_eq_withDensity_add_dirac (hξ : Measurable ξ)
    (hξ_law : ∀ {E : Set ℝ}, MeasurableSet E →
      P.real (ξ ⁻¹' E) = ∫ x, experimentFiberProb pA xA E x ∂(Measure.map X P)) :
    Measure.map ξ P = (Measure.map X P).withDensity (fun x ↦ ENNReal.ofReal (pA x)) +
      ENNReal.ofReal (1 - ∫ x, pA x ∂(Measure.map X P)) • Measure.dirac xA := by
  let μX := Measure.map X P; have hp_int := integrable_pA_of_bdd (μX := μX) hpA hpA₀ hpA₁
  have hα := alpha_mem_Icc_of_experimentStar (P := P) (X := X) hpA hpA₀ hpA₁
  have : IsFiniteMeasure (μX.withDensity (fun x ↦ ENNReal.ofReal (pA x))) :=
    isFiniteMeasure_withDensity_ofReal hp_int hpA₀
  have : IsFiniteMeasure (ENNReal.ofReal (1 - ∫ x, pA x ∂μX) • Measure.dirac xA) :=
    isFiniteMeasure_smul_ofReal_dirac _ xA
  refine measure_eq_of_real_eq fun E hE ↦ ?_
  rw [map_measureReal_apply hξ hE, probReal_xi_preimage_eq_add_dirac hpA hpA₀ hpA₁ hξ_law hE,
    measureReal_add_apply,
    TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hpA₀) hE hpA.aemeasurable,
    measureReal_smul_ofReal_apply hα.1]

omit hpA hpA₀ hpA₁ in
/-- The diagonal selection probability `q_A(x) = \mathbb{P}(\xi_{x,A} = x)`. -/
def xiDiagonalProb (pA : ℝ → ℝ) (xA x : ℝ) : ℝ := if x = xA then 1 else pA x
omit hpA hpA₀ hpA₁ in
/-- Definitional unfolding of `xiDiagonalProb`. -/
lemma xiDiagonalProb_def (pA : ℝ → ℝ) (xA x : ℝ) :
    xiDiagonalProb pA xA x = if x = xA then 1 else pA x := rfl
omit hpA hpA₀ hpA₁ in
/-- Pointwise evaluation of `xiDiagonalProb`. -/
@[simp, grind =] lemma xiDiagonalProb_apply (pA : ℝ → ℝ) (xA x : ℝ) :
    xiDiagonalProb pA xA x = if x = xA then 1 else pA x := rfl
omit hpA hpA₀ hpA₁ in
/-- `xiDiagonalProb pA xA` is measurable when `pA` is measurable. -/
lemma measurable_xiDiagonalProb {pA : ℝ → ℝ} (hpA : Measurable pA) (xA : ℝ) :
    Measurable (xiDiagonalProb pA xA) := measurable_const.ite (measurableSet_singleton xA) hpA

omit hpA in
private lemma xiDiagonalProb_mem_Icc (xA x : ℝ) :
    0 ≤ xiDiagonalProb pA xA x ∧ xiDiagonalProb pA xA x ≤ 1 := by
  rw [xiDiagonalProb_apply]; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨hpA₀ x, hpA₁ x⟩

omit hpA hpA₀ hpA₁ in
private lemma setIntegral_xiDiagonalProb {μX : Measure ℝ} [IsFiniteMeasure μX] {pA : ℝ → ℝ}
    (hp_int : Integrable pA μX) (xA : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x in s, xiDiagonalProb pA xA x ∂μX =
      (∫ x in s, pA x ∂μX) + @ite ℝ (xA ∈ s) (Classical.propDecidable _)
        ((1 - pA xA) * μX.real {xA}) 0 := by
  classical
  have hfun : s.indicator (xiDiagonalProb pA xA) = fun x ↦ s.indicator pA x +
      ({xA} : Set ℝ).indicator (fun _ ↦ @ite ℝ (xA ∈ s) (Classical.propDecidable _)
        (1 - pA xA) 0) x := by
    ext x; by_cases hx : x = xA
    · rw [hx]; by_cases hxs : xA ∈ s <;> simp [hxs]
    · by_cases hxs : x ∈ s <;> simp [hx, hxs]
  rw [← integral_indicator hs, hfun, integral_add (hp_int.indicator hs)
      ((integrable_const _).indicator (measurableSet_singleton xA)),
    integral_indicator hs, integral_indicator (measurableSet_singleton xA),
    setIntegral_const, smul_eq_mul, mul_comm]; split_ifs <;> ring

/-- Diagonal Dirac-mixture representation of `Measure.map ξ P` with weight `β`. -/
theorem map_xi_eq_withDensity_diag_add_dirac (hξ : Measurable ξ)
    (hξ_law : ∀ {E : Set ℝ}, MeasurableSet E →
      P.real (ξ ⁻¹' E) = ∫ x, experimentFiberProb pA xA E x ∂(Measure.map X P)) :
    Measure.map ξ P =
      (Measure.map X P).withDensity (fun x ↦ ENNReal.ofReal (xiDiagonalProb pA xA x)) +
        ENNReal.ofReal (1 - ∫ x, xiDiagonalProb pA xA x ∂(Measure.map X P)) • Measure.dirac xA := by
  classical
  let μX := Measure.map X P; let q := xiDiagonalProb pA xA
  have hq_meas : Measurable q := measurable_xiDiagonalProb hpA xA
  have hq₀ : ∀ x, 0 ≤ q x := fun x ↦ (xiDiagonalProb_mem_Icc hpA₀ hpA₁ xA x).1
  have hq₁ : ∀ x, q x ≤ 1 := fun x ↦ (xiDiagonalProb_mem_Icc hpA₀ hpA₁ xA x).2
  have hp_int := integrable_pA_of_bdd (μX := μX) hpA hpA₀ hpA₁
  have hq_int := integrable_pA_of_bdd (μX := μX) hq_meas hq₀ hq₁
  have hβ := alpha_mem_Icc_of_experimentStar (P := P) (X := X) hq_meas hq₀ hq₁
  have : IsFiniteMeasure (μX.withDensity (fun x ↦ ENNReal.ofReal (q x))) :=
    isFiniteMeasure_withDensity_ofReal hq_int hq₀
  have : IsFiniteMeasure (ENNReal.ofReal (1 - ∫ x, q x ∂μX) • Measure.dirac xA) :=
    isFiniteMeasure_smul_ofReal_dirac _ xA
  refine measure_eq_of_real_eq fun E hE ↦ ?_
  rw [map_measureReal_apply hξ hE, probReal_xi_preimage_eq_add_dirac hpA hpA₀ hpA₁ hξ_law hE,
    measureReal_add_apply,
    TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hq₀) hE hq_meas.aemeasurable,
    measureReal_smul_ofReal_apply hβ.1, setIntegral_xiDiagonalProb hp_int xA hE]
  have htot := setIntegral_xiDiagonalProb hp_int xA MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, ite_eq_left (Set.mem_univ xA)] at htot
  by_cases hxA : xA ∈ E
  · rw [ite_eq_left hxA, measureReal_def, Measure.dirac_apply_of_mem hxA, ENNReal.toReal_one,
      htot]; ring
  · rw [ite_eq_right hxA, measureReal_def, dirac_apply_of_notMem hxA, ENNReal.toReal_zero]; ring

/-- If `X` is integrable (`Integrable id (Measure.map X P)`), then `ξ` is `P`-integrable. -/
theorem integrable_xi_of_experimentStar (hξ : Measurable ξ)
    (hξ_law : ∀ {E : Set ℝ}, MeasurableSet E →
      P.real (ξ ⁻¹' E) = ∫ x, experimentFiberProb pA xA E x ∂(Measure.map X P))
    (hX_int : Integrable (fun x : ℝ ↦ x) (Measure.map X P)) : Integrable ξ P := by
  have hid1 : Integrable (fun x : ℝ ↦ x)
      ((Measure.map X P).withDensity (fun x ↦ ENNReal.ofReal (pA x))) := by
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hpA.aemeasurable (ae_of_all _ hpA₀)]
    simpa [smul_eq_mul] using integrable_mul_of_bdd_zero_one hpA hpA₀ hpA₁ hX_int
  have hid : Integrable (fun x : ℝ ↦ x) (Measure.map ξ P) := by
    rw [map_xi_eq_withDensity_add_dirac hpA hpA₀ hpA₁ hξ hξ_law]
    exact hid1.add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  exact (integrable_map_measure measurable_id.aestronglyMeasurable hξ.aemeasurable).mp hid

/-- General expectation formula `∫ ω, ξ ω ∂P = xA + ∫ x, (x - xA) * pA x ∂(Measure.map X P)`. -/
theorem integral_xi_eq_add_integral (hξ : Measurable ξ)
    (hξ_law : ∀ {E : Set ℝ}, MeasurableSet E →
      P.real (ξ ⁻¹' E) = ∫ x, experimentFiberProb pA xA E x ∂(Measure.map X P))
    (hX_int : Integrable (fun x : ℝ ↦ x) (Measure.map X P)) :
    ∫ ω, ξ ω ∂P = xA + ∫ x, (x - xA) * pA x ∂(Measure.map X P) := by
  let μX := Measure.map X P; have hp_int := integrable_pA_of_bdd (μX := μX) hpA hpA₀ hpA₁
  have hxp_int := integrable_mul_of_bdd_zero_one hpA hpA₀ hpA₁ hX_int
  have hα := alpha_mem_Icc_of_experimentStar (P := P) (X := X) hpA hpA₀ hpA₁
  have hid1 : Integrable (fun x : ℝ ↦ x) (μX.withDensity (fun x ↦ ENNReal.ofReal (pA x))) := by
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hpA.aemeasurable (ae_of_all _ hpA₀)]
    simpa [smul_eq_mul] using hxp_int
  have hint_map : ∫ ω, ξ ω ∂P = ∫ x, x ∂(Measure.map ξ P) :=
    (integral_map hξ.aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [hint_map, map_xi_eq_withDensity_add_dirac hpA hpA₀ hpA₁ hξ hξ_law,
    integral_add_measure hid1 ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    TauCeti.Probability.integral_withDensity_ofReal hpA.aemeasurable (ae_of_all _ hpA₀),
    integral_smul_measure, ENNReal.toReal_ofReal hα.1, integral_dirac, smul_eq_mul,
    integral_congr_ae (ae_of_all _ fun x ↦ smul_eq_mul (pA x) x),
    (by ext x; ring : (fun x : ℝ ↦ (x - xA) * pA x) = fun x : ℝ ↦ pA x * x - xA * pA x),
    integral_sub hxp_int (hp_int.const_mul xA), integral_const_mul]; ring

end GeneralDisintegration

section CanonicalExpectation

variable (μX : Measure ℝ) [IsProbabilityMeasure μX] {pA : ℝ → ℝ}
  (hpA : Measurable pA) (hpA₀ : ∀ x, 0 ≤ pA x) (hpA₁ : ∀ x, pA x ≤ 1)
include μX hpA hpA₀ hpA₁

/-- Canonical expectation formula for `contXi xA` under `contExpMeasure μX pA`. -/
theorem integral_contXi_contExpMeasure (xA : ℝ) (hX_int : Integrable (fun x : ℝ ↦ x) μX) :
    ∫ ω, contXi xA ω ∂(contExpMeasure μX pA) = xA + ∫ x, (x - xA) * pA x ∂μX := by
  have : IsProbabilityMeasure (contExpMeasure μX pA) :=
    isProbabilityMeasure_contExpMeasure μX hpA hpA₀ hpA₁
  have hmap := map_contX_contExpMeasure μX hpA hpA₀ hpA₁
  have h := integral_xi_eq_add_integral (P := contExpMeasure μX pA) (X := contX)
    hpA hpA₀ hpA₁ (measurable_contXi xA)
    (fun hE ↦ by rw [hmap]; exact contExpMeasure_contXi_kernel_law μX hpA hpA₀ hpA₁ xA hE)
    (by rwa [hmap])
  rwa [hmap] at h

/-- Canonical expectation formula for `xiRV contX xA (contE xA)` under `contExpMeasure μX pA`. -/
theorem integral_xiRV_contExpMeasure {xA : ℝ} (hbase : pA xA = 0)
    (hX_int : Integrable (fun x : ℝ ↦ x) μX) :
    ∫ ω, xiRV contX xA (contE xA) ω ∂(contExpMeasure μX pA) = xA + ∫ x, (x - xA) * pA x ∂μX := by
  rw [← integral_congr_ae (contXi_ae_eq_xiRV μX hpA hpA₀ hpA₁ hbase)]
  exact integral_contXi_contExpMeasure μX hpA hpA₀ hpA₁ xA hX_int

end CanonicalExpectation

end Papers.arxiv_2205_15016
