module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Smoothness, Logistic Activation Bounds, and Parallel Deep Neural Network Carriers

Foundational definitions, smoothness properties, regularized empirical risks, and random weight
initialization laws under standard Lean axioms for Kohler and Krzyżak's convergence analysis of
over-parametrized deep neural network regression estimators trained by gradient descent
(`arXiv:2210.01443`, `main.tex`).

## Main declarations

* **`(p, C)`-smoothness on `ℝ^d`**: `coordWord`, `length_coordWord`, `iterPartialDeriv`,
  `hasIterPartialDeriv`, `hasIterPartialDeriv_of_contDiff`,
  `iterPartialDeriv_eq_coordinateDeriv`, `IsPCSmooth`, `isPCSmooth_def`,
  `IsPCSmooth.pos_p`, `IsPCSmooth.nonneg_const`, `IsPCSmooth.mono_const`,
  `isPCSmooth_iff_holder_of_le_one`, `IsPCSmooth.continuous_of_le_one`, `isPCSmooth_const`.
* **Logistic squasher regularity and derivative bounds**: `contDiff_sigmoid_top`,
  `contDiff_sigmoid_all`, `deriv_sigmoid_apply`, `iteratedDeriv_two_sigmoid`,
  `abs_sigmoid_le_one`, `abs_deriv_sigmoid_le_one`, `abs_iteratedDeriv_two_sigmoid_le_one`,
  `exists_abs_iteratedDeriv_sigmoid_le`.
* **Parallel DNN carrier, risk, and initialization**: `ParallelDNNIdx`, `parallelDNNIdxEquiv`,
  `card_parallelDNNIdx`, `ParallelDNNWeights`, `parallelOuterMask`, `parallelLayerAct`,
  `parallelSubNet`, `parallelDNN`, `parallelLayerAct_congr`, `parallelSubNet_congr`,
  `parallelDNN_congr`, `subNetProdEquiv`, `subNetSlice`, `norm_sq_parallelDNNWeights`,
  `parallelSubNet_subNetSlice`, `contDiff_parallelSubNet_x`, `contDiff_parallelDNN_x`,
  `contDiff_parallelSubNet_weights`, `contDiff_parallelDNN_weights`,
  `differentiable_parallelSubNet_weights`, `differentiable_parallelDNN_weights`, `regEmpRisk`,
  `regEmpRisk_nonneg`, `regEmpRisk_zero_outer`, `contDiff_regEmpRisk`, `differentiable_regEmpRisk`,
  `symUniformLaw`, `ae_abs_le_symUniformLaw`, `symUniformLaw_apply_Icc`, `symUniformLaw_real_Icc`,
  `initCoordLaw`, `initWeightLaw`, `map_eval_initWeightLaw`, `iIndepFun_eval_initWeightLaw`,
  `ae_outer_eq_zero_initWeightLaw`, `map_subNetSlice_initWeightLaw`,
  `iIndepFun_subNetSlice_initWeightLaw`.

## Source correspondence

* `main.tex` (`arXiv:2210.01443`):
  - `\label{se1de1}` (lines 253–297): `coordWord`, `iterPartialDeriv`, `hasIterPartialDeriv`,
    `IsPCSmooth`, `isPCSmooth_iff_holder_of_le_one`.
  - `\label{se2}`, `\label{se2eq1}`–`\label{se2eq5}` (lines 480–552): `Real.sigmoid` derivative
    bounds, `ParallelDNNIdx`, `ParallelDNNWeights`, `parallelLayerAct`, `parallelSubNet`,
    `parallelDNN`, `regEmpRisk`, `symUniformLaw`, `initCoordLaw`, `initWeightLaw`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ContDiff ENNReal Topology

/-! ### 1. `(p, C)`-smoothness on Euclidean space -/

section PCSmooth

/-- Canonical ascending coordinate word expanding a multi-index `α : Fin d → ℕ`. -/
def coordWord {d : ℕ} (α : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).flatMap fun j ↦ List.replicate (α j) j

/-- Definitional unfolding of `coordWord`. -/
theorem coordWord_def {d : ℕ} (α : Fin d → ℕ) :
    coordWord α = (List.finRange d).flatMap fun j ↦ List.replicate (α j) j := rfl

@[simp, grind =]
theorem coordWord_zero (d : ℕ) : coordWord (0 : Fin d → ℕ) = [] := by simp [coordWord]

@[simp, grind =]
theorem length_coordWord {d : ℕ} (α : Fin d → ℕ) :
    (coordWord α).length = ∑ j : Fin d, α j := by
  simp [coordWord, List.length_flatMap, Fin.sum_univ_def]

/-- Multi-indices summing to `0` produce the empty coordinate word. -/
theorem coordWord_eq_nil_of_sum_eq_zero {d : ℕ} {α : Fin d → ℕ} (hα : ∑ j : Fin d, α j = 0) :
    coordWord α = [] :=
  List.eq_nil_of_length_eq_zero ((length_coordWord α).trans hα)

/-- Classical iterated directional partial derivative `∂_{j₁} ⋯ ∂_{jₖ} m` along a word of
coordinate indices on `ℝ^d`, differentiating along the last index first via one-dimensional
`deriv`. -/
def iterPartialDeriv {d : ℕ} :
    List (Fin d) → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ
  | [], m => m
  | j :: js, m =>
    fun x ↦ deriv (fun t : ℝ ↦ iterPartialDeriv js m (x + t • EuclideanSpace.single j 1)) 0

@[simp, grind =]
theorem iterPartialDeriv_nil {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ) :
    iterPartialDeriv [] m = m := rfl

@[simp, grind =]
theorem iterPartialDeriv_cons {d : ℕ} (j : Fin d) (js : List (Fin d))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    iterPartialDeriv (j :: js) m x =
      deriv (fun t : ℝ ↦ iterPartialDeriv js m (x + t • EuclideanSpace.single j 1)) 0 := rfl

/-- Differentiating along a concatenated coordinate word differentiates along the suffix first. -/
theorem iterPartialDeriv_append {d : ℕ} (u v : List (Fin d))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) :
    iterPartialDeriv (u ++ v) m = iterPartialDeriv u (iterPartialDeriv v m) := by
  induction u with
  | nil => rfl
  | cons j js ih => funext x; simp only [List.cons_append, iterPartialDeriv_cons, ih]

/-- Recursive existence predicate for classical iterated partial derivatives along `w` everywhere
on `ℝ^d`, guarding one-dimensional `deriv` against junk values. -/
def hasIterPartialDeriv {d : ℕ} : List (Fin d) → (EuclideanSpace ℝ (Fin d) → ℝ) → Prop
  | [], _ => True
  | j :: js, m =>
    hasIterPartialDeriv js m ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        DifferentiableAt ℝ
          (fun t : ℝ ↦ iterPartialDeriv js m (x + t • EuclideanSpace.single j 1)) 0

@[simp]
theorem hasIterPartialDeriv_nil {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ) :
    hasIterPartialDeriv [] m := trivial

@[simp, grind =]
theorem hasIterPartialDeriv_cons {d : ℕ} (j : Fin d) (js : List (Fin d))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) :
    hasIterPartialDeriv (j :: js) m ↔
      hasIterPartialDeriv js m ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          DifferentiableAt ℝ
            (fun t : ℝ ↦ iterPartialDeriv js m (x + t • EuclideanSpace.single j 1)) 0 := Iff.rfl

private lemma hasIterPartialDeriv_and_eq_coordinateDeriv {d : ℕ} (w : List (Fin d))
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : ContDiff ℝ w.length m) :
    hasIterPartialDeriv w m ∧ iterPartialDeriv w m = TauCeti.coordinateDeriv w m := by
  induction w with
  | nil => exact ⟨trivial, by simp⟩
  | cons j js ih =>
    obtain ⟨hjs, heq⟩ := ih (hm.of_le (by exact_mod_cast Nat.le_succ js.length))
    have hdiff_coord : Differentiable ℝ (TauCeti.coordinateDeriv js m) :=
      (hm.coordinateDeriv_of_le js (by simp [add_comm])).differentiable one_ne_zero
    have hline : ∀ x : EuclideanSpace ℝ (Fin d),
        HasDerivAt
          (fun t : ℝ ↦ TauCeti.coordinateDeriv js m (x + t • EuclideanSpace.single j 1))
          (TauCeti.coordinateDeriv (j :: js) m x) 0 := fun x ↦ by
      have hcurve : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single j 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single j (1 : ℝ))).const_add x
      have hx0 : x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ) = x := by simp
      have hf : HasFDerivAt (TauCeti.coordinateDeriv js m)
          (fderiv ℝ (TauCeti.coordinateDeriv js m) x)
          (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
        rw [hx0]; exact (hdiff_coord x).hasFDerivAt
      rw [TauCeti.coordinateDeriv_cons]
      exact hf.comp_hasDerivAt 0 hcurve
    refine ⟨⟨hjs, fun x ↦ ?_⟩, funext fun x ↦ ?_⟩
    · rw [heq]; exact (hline x).differentiableAt
    · rw [iterPartialDeriv_cons, heq]; exact (hline x).deriv

/-- Every `C^|w|` function on `ℝ^d` admits classical iterated partial derivatives along `w`. -/
theorem hasIterPartialDeriv_of_contDiff {d : ℕ} {w : List (Fin d)}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : ContDiff ℝ w.length m) :
    hasIterPartialDeriv w m :=
  (hasIterPartialDeriv_and_eq_coordinateDeriv w hm).1

/-- On a `C^|w|` function, `iterPartialDeriv w m` coincides with `TauCeti.coordinateDeriv w m`. -/
theorem iterPartialDeriv_eq_coordinateDeriv {d : ℕ} {w : List (Fin d)}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : ContDiff ℝ w.length m) :
    iterPartialDeriv w m = TauCeti.coordinateDeriv w m :=
  (hasIterPartialDeriv_and_eq_coordinateDeriv w hm).2

/-- `(p, C)`-smoothness of `m : ℝ^d → ℝ`: `p = q + s` (`q : ℕ`, `0 < s ≤ 1`), and for every
multi-index `α : Fin d → ℕ` with `∑ j, α j = q`, `iterPartialDeriv (coordWord α) m` exists
everywhere and is `s`-Hölder continuous with constant `C` in the Euclidean norm. -/
def IsPCSmooth {d : ℕ} (p C : ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ (q : ℕ) (s : ℝ), 0 < s ∧ s ≤ 1 ∧ p = (q : ℝ) + s ∧
    ∀ α : Fin d → ℕ, ∑ j : Fin d, α j = q →
      hasIterPartialDeriv (coordWord α) m ∧
        ∀ x z : EuclideanSpace ℝ (Fin d),
          |iterPartialDeriv (coordWord α) m x - iterPartialDeriv (coordWord α) m z| ≤
            C * ‖x - z‖ ^ s

/-- Equivalence characterization of `IsPCSmooth`. -/
theorem isPCSmooth_def {d : ℕ} (p C : ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPCSmooth p C m ↔
      ∃ (q : ℕ) (s : ℝ), 0 < s ∧ s ≤ 1 ∧ p = (q : ℝ) + s ∧
        ∀ α : Fin d → ℕ, ∑ j : Fin d, α j = q →
          hasIterPartialDeriv (coordWord α) m ∧
            ∀ x z : EuclideanSpace ℝ (Fin d),
              |iterPartialDeriv (coordWord α) m x - iterPartialDeriv (coordWord α) m z| ≤
                C * ‖x - z‖ ^ s := Iff.rfl

/-- If `m` is `(p, C)`-smooth, then `0 < p`. -/
theorem IsPCSmooth.pos_p {d : ℕ} {p C : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : IsPCSmooth p C m) : 0 < p := by
  obtain ⟨q, s, hs0, _, rfl, _⟩ := hm
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  linarith

/-- For `1 ≤ d`, the Hölder constant `C` of a `(p, C)`-smooth function is nonnegative. -/
theorem IsPCSmooth.nonneg_const {d : ℕ} {p C : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hd : 1 ≤ d) (hm : IsPCSmooth p C m) : 0 ≤ C := by
  obtain ⟨q, s, _, _, _, hα⟩ := hm
  let j₀ : Fin d := ⟨0, hd⟩
  have hbound := (hα (Pi.single j₀ q) (by simp)).2 (EuclideanSpace.single j₀ 1) 0
  have hnorm : ‖EuclideanSpace.single j₀ (1 : ℝ) - 0‖ = 1 := by simp [PiLp.norm_single]
  rw [hnorm, Real.one_rpow, mul_one] at hbound
  exact (abs_nonneg _).trans hbound

/-- Monotonicity of `(p, C)`-smoothness in `C`. -/
theorem IsPCSmooth.mono_const {d : ℕ} {p C C' : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hCC' : C ≤ C') (hm : IsPCSmooth p C m) : IsPCSmooth p C' m := by
  obtain ⟨q, s, hs0, hs1, hp, hα⟩ := hm
  refine ⟨q, s, hs0, hs1, hp, fun α hsum ↦ ?_⟩
  obtain ⟨hhas, hhold⟩ := hα α hsum
  exact ⟨hhas, fun x z ↦ (hhold x z).trans
    (mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg (norm_nonneg _) _))⟩

/-- For `0 < p ≤ 1`, `(p, C)`-smoothness is equivalent to global `p`-Hölder continuity. -/
theorem isPCSmooth_iff_holder_of_le_one {d : ℕ} {p C : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsPCSmooth p C m ↔ ∀ x z : EuclideanSpace ℝ (Fin d), |m x - m z| ≤ C * ‖x - z‖ ^ p := by
  constructor
  · rintro ⟨q, s, hs0, _, hp_eq, hα⟩
    have hq_lt : (q : ℝ) < 1 := by linarith
    have hq0 : q = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hq_lt)
    subst hq0; have hps : p = s := by simpa using hp_eq
    subst hps; simpa using (hα 0 (by simp)).2
  · intro hhold
    refine ⟨0, p, hp0, hp1, by simp, fun α hsum ↦ ?_⟩
    rw [coordWord_eq_nil_of_sum_eq_zero hsum]; exact ⟨trivial, hhold⟩

/-- Every `(p, C)`-smooth function with `p ≤ 1` is continuous on `ℝ^d`. -/
theorem IsPCSmooth.continuous_of_le_one {d : ℕ} {p C : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hp1 : p ≤ 1) (hm : IsPCSmooth p C m) :
    Continuous m := by
  have hp0 : 0 < p := hm.pos_p
  have hhold := (isPCSmooth_iff_holder_of_le_one hp0 hp1).mp hm
  rw [continuous_iff_continuousAt]; intro z
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (a := fun x ↦ max C 0 * ‖x - z‖ ^ p) (fun x ↦ ?_) ?_
  · calc
      ‖m x - m z‖ = |m x - m z| := Real.norm_eq_abs _
      _ ≤ C * ‖x - z‖ ^ p := hhold x z
      _ ≤ max C 0 * ‖x - z‖ ^ p :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hnorm0 : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - z‖) (𝓝 z) (𝓝 0) := by
      simpa using (continuous_id.sub (continuous_const (y := z))).norm.tendsto z
    have hrpow : Tendsto (fun t : ℝ ↦ t ^ p) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp0.ne'] using
        (Real.continuousAt_rpow_const 0 p (Or.inr hp0.le)).tendsto
    simpa using (hrpow.comp hnorm0).const_mul (max C 0)

/-- Any constant function on `ℝ^d` is `(p, C)`-smooth for every `0 < p` and `0 ≤ C`. -/
theorem isPCSmooth_const {d : ℕ} {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (c : ℝ) :
    IsPCSmooth p C (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := by
  let q : ℕ := ⌈p⌉₊ - 1
  have hceil_pos : 1 ≤ ⌈p⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hp).ne'
  let s : ℝ := p - (q : ℝ)
  have hq_cast : (q : ℝ) = (⌈p⌉₊ : ℝ) - 1 := by simp [q, Nat.cast_sub hceil_pos]
  have hs_pos : 0 < s := by
    have hlt : (⌈p⌉₊ : ℝ) - 1 < p := by
      rcases eq_or_lt_of_le hceil_pos with h1 | _
      · rw [← h1, Nat.cast_one, sub_self]; exact hp
      · have hsub : ⌈p⌉₊ - 1 < ⌈p⌉₊ := Nat.sub_lt (Nat.ceil_pos.mpr hp) Nat.one_pos
        have hnot : ¬ p ≤ ((⌈p⌉₊ - 1 : ℕ) : ℝ) := fun hle ↦ (Nat.ceil_le.mpr hle).not_gt hsub
        simpa [Nat.cast_sub hceil_pos] using lt_of_not_ge hnot
    linarith [s, hq_cast]
  refine ⟨q, s, hs_pos, by linarith [Nat.le_ceil p, s, hq_cast], by ring, fun α _ ↦ ?_⟩
  have hc : ContDiff ℝ (coordWord α).length (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) :=
    contDiff_const
  refine ⟨hasIterPartialDeriv_of_contDiff hc, fun x z ↦ ?_⟩
  rcases eq_or_ne (coordWord α) [] with hnil | hne
  · simp [hnil, mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)]
  · rw [iterPartialDeriv_eq_coordinateDeriv hc, TauCeti.coordinateDeriv_const c hne]
    simp [mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)]

end PCSmooth

/-! ### 2. Smoothness and all-order derivative bounds for the logistic squasher -/

section LogisticSquasher

/-- The logistic squasher `Real.sigmoid` is `C^N` for every smoothness order `N`. -/
@[local fun_prop]
theorem contDiff_sigmoid_all (N : WithTop ℕ∞) : ContDiff ℝ N Real.sigmoid :=
  contDiff_sigmoid.of_le le_top

/-- The logistic squasher `Real.sigmoid` is `C^∞` smooth on `ℝ`. -/
@[local fun_prop]
theorem contDiff_sigmoid_top : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid_all ∞

/-- Pointwise first derivative `σ'(x) = σ(x)(1 - σ(x))` of `Real.sigmoid`. -/
theorem deriv_sigmoid_apply (x : ℝ) :
    deriv Real.sigmoid x = Real.sigmoid x * (1 - Real.sigmoid x) :=
  (Real.hasDerivAt_sigmoid x).deriv

/-- Pointwise second derivative `σ''(x) = σ(x)(1 - σ(x))(1 - 2σ(x))` of `Real.sigmoid`. -/
theorem iteratedDeriv_two_sigmoid (x : ℝ) :
    iteratedDeriv 2 Real.sigmoid x =
      Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sigmoid]
  have hs := Real.hasDerivAt_sigmoid x
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - Real.sigmoid y)
      (0 - Real.sigmoid x * (1 - Real.sigmoid x)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub hs
  have hprod : HasDerivAt (fun y : ℝ ↦ Real.sigmoid y * (1 - Real.sigmoid y))
      (Real.sigmoid x * (1 - Real.sigmoid x) * (1 - Real.sigmoid x) +
        Real.sigmoid x * (0 - Real.sigmoid x * (1 - Real.sigmoid x))) x := hs.mul h1
  rw [hprod.deriv]; ring

/-- The logistic squasher satisfies `|Real.sigmoid x| ≤ 1` for all `x : ℝ`. -/
theorem abs_sigmoid_le_one (x : ℝ) : |Real.sigmoid x| ≤ 1 := by
  rw [abs_of_nonneg (Real.sigmoid_nonneg x)]; exact Real.sigmoid_le_one x

/-- The first derivative of `Real.sigmoid` satisfies `|deriv Real.sigmoid x| ≤ 1`. -/
theorem abs_deriv_sigmoid_le_one (x : ℝ) : |deriv Real.sigmoid x| ≤ 1 := by
  rw [deriv_sigmoid_apply]
  have h0 := Real.sigmoid_nonneg x
  have h1 := Real.sigmoid_le_one x
  rw [abs_of_nonneg (by nlinarith)]; nlinarith

/-- The second derivative of `Real.sigmoid` satisfies `|iteratedDeriv 2 Real.sigmoid x| ≤ 1`. -/
theorem abs_iteratedDeriv_two_sigmoid_le_one (x : ℝ) :
    |iteratedDeriv 2 Real.sigmoid x| ≤ 1 := by
  rw [iteratedDeriv_two_sigmoid, abs_mul]
  have h0 := Real.sigmoid_nonneg x
  have h1 := Real.sigmoid_le_one x
  have ha : |Real.sigmoid x * (1 - Real.sigmoid x)| ≤ 1 := by
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  have hb : |1 - 2 * Real.sigmoid x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [abs_nonneg (1 - 2 * Real.sigmoid x)]

private lemma exists_poly_iteratedDeriv_sigmoid (k : ℕ) :
    ∃ P : Polynomial ℝ, ∀ x : ℝ, iteratedDeriv k Real.sigmoid x = P.eval (Real.sigmoid x) := by
  induction k with
  | zero => exact ⟨Polynomial.X, fun x ↦ by simp⟩
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P.derivative * (Polynomial.X * (1 - Polynomial.X)), fun x ↦ ?_⟩
    rw [iteratedDeriv_succ, funext hP]
    have hcomp : HasDerivAt (fun y : ℝ ↦ P.eval (Real.sigmoid y))
        (P.derivative.eval (Real.sigmoid x) * (Real.sigmoid x * (1 - Real.sigmoid x))) x :=
      (P.hasDerivAt (Real.sigmoid x)).comp x (Real.hasDerivAt_sigmoid x)
    rw [hcomp.deriv]; simp [Polynomial.eval_mul, Polynomial.eval_sub]

/-- Every `k`-th derivative of `Real.sigmoid` is uniformly bounded on `ℝ` by a positive
constant. -/
theorem exists_abs_iteratedDeriv_sigmoid_le (k : ℕ) :
    ∃ M > 0, ∀ x : ℝ, |iteratedDeriv k Real.sigmoid x| ≤ M := by
  obtain ⟨P, hP⟩ := exists_poly_iteratedDeriv_sigmoid k
  refine ⟨1 + ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|, ?_, fun x ↦ ?_⟩
  · have hsum : 0 ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  · rw [hP x, Polynomial.eval_eq_sum_range]
    calc
      |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * Real.sigmoid x ^ i| ≤
          ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i * Real.sigmoid x ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_pow]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (pow_le_one₀ (abs_nonneg _) (abs_sigmoid_le_one x))
      _ ≤ 1 + ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| := by linarith

end LogisticSquasher

/-! ### 3. Parallel deep neural network carrier, risk, and initialization law -/

section ParallelDNN

/-- Parameter index type for a parallel deep neural network with `K` subnetworks, input dimension
`d`, hidden width `r`, and depth `L`: `input` (layer `0`), `hidden` (layers `1, ..., L - 1`), and
`outer` (layer `L` linear combination weights). -/
inductive ParallelDNNIdx (K d r L : ℕ) : Type
  | input : Fin K → Fin r → Fin (d + 1) → ParallelDNNIdx K d r L
  | hidden : Fin (L - 1) → Fin K → Fin r → Fin (r + 1) → ParallelDNNIdx K d r L
  | outer : Fin K → ParallelDNNIdx K d r L
  deriving DecidableEq

/-- Boolean mask selecting the outer linear-combination weights of `ParallelDNNIdx K d r L`. -/
def parallelOuterMask {K d r L : ℕ} : ParallelDNNIdx K d r L → Bool
  | .outer _ => true
  | _ => false

@[simp, grind =]
theorem parallelOuterMask_input {K d r L : ℕ} (k : Fin K) (i : Fin r) (j : Fin (d + 1)) :
    parallelOuterMask (L := L) (.input k i j) = false := rfl

@[simp, grind =]
theorem parallelOuterMask_hidden {K d r L : ℕ} (l : Fin (L - 1)) (k : Fin K) (i : Fin r)
    (j : Fin (r + 1)) :
    parallelOuterMask (d := d) (.hidden l k i j) = false := rfl

@[simp, grind =]
theorem parallelOuterMask_outer {K d r L : ℕ} (k : Fin K) :
    parallelOuterMask (d := d) (r := r) (L := L) (.outer k) = true := rfl

/-- Canonical bijection between `ParallelDNNIdx K d r L` and the disjoint union of its three layer
index families. -/
def parallelDNNIdxEquiv (K d r L : ℕ) :
    ParallelDNNIdx K d r L ≃
      (Fin K × Fin r × Fin (d + 1)) ⊕ (Fin (L - 1) × Fin K × Fin r × Fin (r + 1)) ⊕ Fin K where
  toFun
    | .input k i j => .inl (k, i, j)
    | .hidden l k i j => .inr (.inl (l, k, i, j))
    | .outer k => .inr (.inr k)
  invFun
    | .inl (k, i, j) => .input k i j
    | .inr (.inl (l, k, i, j)) => .hidden l k i j
    | .inr (.inr k) => .outer k
  left_inv idx := by cases idx <;> rfl
  right_inv s := by rcases s with ⟨k, i, j⟩ | ⟨l, k, i, j⟩ | k <;> rfl

/-- Finite-type instance on `ParallelDNNIdx K d r L`. -/
instance instFintypeParallelDNNIdx (K d r L : ℕ) : Fintype (ParallelDNNIdx K d r L) :=
  Fintype.ofEquiv _ (parallelDNNIdxEquiv K d r L).symm

@[simp, grind =]
theorem card_parallelDNNIdx (K d r L : ℕ) :
    Fintype.card (ParallelDNNIdx K d r L) =
      K * (r * (d + 1)) + (L - 1) * (K * (r * (r + 1))) + K := by
  rw [Fintype.card_congr (parallelDNNIdxEquiv K d r L)]; simp [add_assoc]

/-- Euclidean parameter space `ℝ^{ParallelDNNIdx K d r L}` of a parallel deep neural network. -/
abbrev ParallelDNNWeights (K d r L : ℕ) : Type :=
  EuclideanSpace ℝ (ParallelDNNIdx K d r L)

private def parallelWeightProj {K d r L : ℕ} (idx : ParallelDNNIdx K d r L) :
    ParallelDNNWeights K d r L →L[ℝ] ℝ :=
  EuclideanSpace.proj idx

/-- Activation `f_{w, k, i}^{(l + 1)}(x)` of neuron `i : Fin r` at hidden layer `l + 1` of the
`k`-th parallel subnetwork with activation function `σ` (stabilizing once `l ≥ L - 1`). -/
def parallelLayerAct (σ : ℝ → ℝ) {K d r L : ℕ} (w : ParallelDNNWeights K d r L) (k : Fin K) :
    ℕ → Fin r → EuclideanSpace ℝ (Fin d) → ℝ
  | 0 => fun i x ↦ σ ((∑ j : Fin d, w (.input k i j.succ) * x j) + w (.input k i 0))
  | l + 1 =>
    if hl : l < L - 1 then
      fun i x ↦
        σ ((∑ j : Fin r, w (.hidden ⟨l, hl⟩ k i j.succ) * parallelLayerAct σ w k l j x) +
          w (.hidden ⟨l, hl⟩ k i 0))
    else
      parallelLayerAct σ w k l

@[simp, grind =]
theorem parallelLayerAct_zero (σ : ℝ → ℝ) {K d r L : ℕ} (w : ParallelDNNWeights K d r L)
    (k : Fin K) (i : Fin r) (x : EuclideanSpace ℝ (Fin d)) :
    parallelLayerAct σ w k 0 i x =
      σ ((∑ j : Fin d, w (.input k i j.succ) * x j) + w (.input k i 0)) := rfl

/-- One-step layer recurrence for `parallelLayerAct`. -/
theorem parallelLayerAct_succ (σ : ℝ → ℝ) {K d r L : ℕ} (w : ParallelDNNWeights K d r L)
    (k : Fin K) (l : ℕ) (i : Fin r) (x : EuclideanSpace ℝ (Fin d)) :
    parallelLayerAct σ w k (l + 1) i x =
      if hl : l < L - 1 then
        σ ((∑ j : Fin r, w (.hidden ⟨l, hl⟩ k i j.succ) * parallelLayerAct σ w k l j x) +
          w (.hidden ⟨l, hl⟩ k i 0))
      else parallelLayerAct σ w k l i x := by
  conv_lhs => unfold parallelLayerAct
  split_ifs with hl <;> rfl

@[simp, grind =]
theorem parallelLayerAct_succ_of_lt (σ : ℝ → ℝ) {K d r L : ℕ} (w : ParallelDNNWeights K d r L)
    (k : Fin K) {l : ℕ} (hl : l < L - 1) (i : Fin r) (x : EuclideanSpace ℝ (Fin d)) :
    parallelLayerAct σ w k (l + 1) i x =
      σ ((∑ j : Fin r, w (.hidden ⟨l, hl⟩ k i j.succ) * parallelLayerAct σ w k l j x) +
        w (.hidden ⟨l, hl⟩ k i 0)) := by simp [parallelLayerAct_succ, hl]

@[simp, grind =]
theorem parallelLayerAct_succ_of_ge (σ : ℝ → ℝ) {K d r L : ℕ} (w : ParallelDNNWeights K d r L)
    (k : Fin K) {l : ℕ} (hl : L - 1 ≤ l) (i : Fin r) (x : EuclideanSpace ℝ (Fin d)) :
    parallelLayerAct σ w k (l + 1) i x = parallelLayerAct σ w k l i x := by
  simp [parallelLayerAct_succ, not_lt.mpr hl]

/-- Output `f_{w, k, 1}^{(L)}(x)` of the `k`-th parallel subnetwork (`0` when `r = 0`). -/
def parallelSubNet (σ : ℝ → ℝ) {K d r L : ℕ} (w : ParallelDNNWeights K d r L) (k : Fin K)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hr : 0 < r then parallelLayerAct σ w k (L - 1) ⟨0, hr⟩ x else 0

/-- Definitional expansion of `parallelSubNet`. -/
theorem parallelSubNet_def (σ : ℝ → ℝ) {K d r L : ℕ} (w : ParallelDNNWeights K d r L)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    parallelSubNet σ w k x =
      if hr : 0 < r then parallelLayerAct σ w k (L - 1) ⟨0, hr⟩ x else 0 := rfl

@[simp, grind =]
theorem parallelSubNet_of_pos (σ : ℝ → ℝ) {K d r L : ℕ} (w : ParallelDNNWeights K d r L)
    (k : Fin K) (hr : 0 < r) (x : EuclideanSpace ℝ (Fin d)) :
    parallelSubNet σ w k x = parallelLayerAct σ w k (L - 1) ⟨0, hr⟩ x := by
  simp [parallelSubNet_def, hr]

@[simp, grind =]
theorem parallelSubNet_zero_width (σ : ℝ → ℝ) {K d L : ℕ} (w : ParallelDNNWeights K d 0 L)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) : parallelSubNet σ w k x = 0 := by
  simp [parallelSubNet_def]

/-- Output `f_w(x) = ∑_{k=1}^K w_{1, 1, k}^{(L)} f_{w, k, 1}^{(L)}(x)` of the parallel DNN. -/
def parallelDNN (σ : ℝ → ℝ) {K d r L : ℕ} (w : ParallelDNNWeights K d r L)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ k : Fin K, w (.outer k) * parallelSubNet σ w k x

/-- Definitional expansion of `parallelDNN`. -/
theorem parallelDNN_def (σ : ℝ → ℝ) {K d r L : ℕ} (w : ParallelDNNWeights K d r L)
    (x : EuclideanSpace ℝ (Fin d)) :
    parallelDNN σ w x = ∑ k : Fin K, w (.outer k) * parallelSubNet σ w k x := rfl

@[simp, grind =]
theorem parallelDNN_zero (σ : ℝ → ℝ) {K d r L : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    parallelDNN σ (0 : ParallelDNNWeights K d r L) x = 0 := by simp [parallelDNN]

/-- A parallel DNN with vanishing outer combination weights evaluates to `0` everywhere. -/
theorem parallelDNN_eq_zero_of_outer_eq_zero (σ : ℝ → ℝ) {K d r L : ℕ}
    {w : ParallelDNNWeights K d r L} (hw : ∀ k : Fin K, w (.outer k) = 0)
    (x : EuclideanSpace ℝ (Fin d)) : parallelDNN σ w x = 0 := by simp [parallelDNN, hw]

/-- Uniform bound on `parallelLayerAct` when `|σ| ≤ M`. -/
theorem abs_parallelLayerAct_le {σ : ℝ → ℝ} {M : ℝ} (hσ : ∀ t : ℝ, |σ t| ≤ M) {K d r L : ℕ}
    (w : ParallelDNNWeights K d r L) (k : Fin K) (l : ℕ) (i : Fin r)
    (x : EuclideanSpace ℝ (Fin d)) : |parallelLayerAct σ w k l i x| ≤ M := by
  induction l generalizing i with
  | zero => exact hσ _
  | succ l ih =>
    rw [parallelLayerAct_succ]; split_ifs
    · exact hσ _
    · exact ih i

/-- Uniform bound on `parallelSubNet` when `0 ≤ M` and `|σ| ≤ M`. -/
theorem abs_parallelSubNet_le {σ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hσ : ∀ t : ℝ, |σ t| ≤ M)
    {K d r L : ℕ} (w : ParallelDNNWeights K d r L) (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    |parallelSubNet σ w k x| ≤ M := by
  rw [parallelSubNet_def]; split_ifs with hr
  · exact abs_parallelLayerAct_le hσ w k (L - 1) ⟨0, hr⟩ x
  · simpa using hM

/-- With logistic activation, every subnetwork output is nonnegative. -/
theorem parallelSubNet_sigmoid_nonneg {K d r L : ℕ} (w : ParallelDNNWeights K d r L)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ parallelSubNet Real.sigmoid w k x := by
  rw [parallelSubNet_def]; split_ifs with hr
  · generalize L - 1 = m; induction m with
    | zero => exact Real.sigmoid_nonneg _
    | succ l ih =>
      rw [parallelLayerAct_succ]; split_ifs
      · exact Real.sigmoid_nonneg _
      · exact ih
  · exact le_rfl

/-- With logistic activation, every subnetwork output has magnitude at most `1`. -/
theorem abs_parallelSubNet_sigmoid_le_one {K d r L : ℕ} (w : ParallelDNNWeights K d r L)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) : |parallelSubNet Real.sigmoid w k x| ≤ 1 :=
  abs_parallelSubNet_le zero_le_one abs_sigmoid_le_one w k x

/-- Congruence of `parallelLayerAct` on the `k`-th subnetwork's input and hidden weights. -/
theorem parallelLayerAct_congr (σ : ℝ → ℝ) {K d r L : ℕ}
    {w w' : ParallelDNNWeights K d r L} {k : Fin K}
    (h_in : ∀ (i : Fin r) (j : Fin (d + 1)), w (.input k i j) = w' (.input k i j))
    (h_hid : ∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
      w (.hidden l k i j) = w' (.hidden l k i j))
    (l : ℕ) (i : Fin r) (x : EuclideanSpace ℝ (Fin d)) :
    parallelLayerAct σ w k l i x = parallelLayerAct σ w' k l i x := by
  induction l generalizing i with
  | zero => simp only [parallelLayerAct_zero, h_in]
  | succ l ih =>
    rw [parallelLayerAct_succ, parallelLayerAct_succ]; split_ifs with hl
    · simp only [h_hid, ih]
    · exact ih i

/-- Congruence of `parallelSubNet` on the `k`-th subnetwork's input and hidden weights. -/
theorem parallelSubNet_congr (σ : ℝ → ℝ) {K d r L : ℕ}
    {w w' : ParallelDNNWeights K d r L} {k : Fin K}
    (h_in : ∀ (i : Fin r) (j : Fin (d + 1)), w (.input k i j) = w' (.input k i j))
    (h_hid : ∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
      w (.hidden l k i j) = w' (.hidden l k i j))
    (x : EuclideanSpace ℝ (Fin d)) : parallelSubNet σ w k x = parallelSubNet σ w' k x := by
  rw [parallelSubNet_def, parallelSubNet_def]; split_ifs with hr
  · exact parallelLayerAct_congr σ h_in h_hid (L - 1) ⟨0, hr⟩ x
  · rfl

/-- Weight congruence of `parallelDNN`. -/
theorem parallelDNN_congr (σ : ℝ → ℝ) {K d r L : ℕ} {w w' : ParallelDNNWeights K d r L}
    (hw : w = w') (x : EuclideanSpace ℝ (Fin d)) : parallelDNN σ w x = parallelDNN σ w' x := by
  rw [hw]

/-- Canonical bijection factoring `ParallelDNNIdx K d r L` into `Fin K × ParallelDNNIdx 1 d r L`. -/
def subNetProdEquiv (K d r L : ℕ) : Fin K × ParallelDNNIdx 1 d r L ≃ ParallelDNNIdx K d r L where
  toFun
    | (k, .input _ i j) => .input k i j
    | (k, .hidden l _ i j) => .hidden l k i j
    | (k, .outer _) => .outer k
  invFun
    | .input k i j => (k, .input 0 i j)
    | .hidden l k i j => (k, .hidden l 0 i j)
    | .outer k => (k, .outer 0)
  left_inv p := by rcases p with ⟨k, _ | _ | _⟩ <;> simp [Fin.eq_zero]
  right_inv idx := by cases idx <;> rfl

/-- Continuous linear block-coordinate projection extracting the `k`-th subnetwork's parameter
slice from `ParallelDNNWeights K d r L` into `ParallelDNNWeights 1 d r L`. -/
def subNetSlice {K d r L : ℕ} (k : Fin K) :
    ParallelDNNWeights K d r L →L[ℝ] ParallelDNNWeights 1 d r L :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ toLp 2 fun idx ↦ w (subNetProdEquiv K d r L (k, idx))
      map_add' := fun w₁ w₂ ↦ by ext idx; simp
      map_smul' := fun c w ↦ by ext idx; simp }
    1
    (fun w ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      let emb : ParallelDNNIdx 1 d r L ↪ ParallelDNNIdx K d r L :=
        ⟨fun idx ↦ subNetProdEquiv K d r L (k, idx), fun a b hab ↦ by
          simpa using (subNetProdEquiv K d r L).injective hab⟩
      calc
        ∑ idx : ParallelDNNIdx 1 d r L, (w (emb idx)) ^ 2 =
            ∑ p ∈ Finset.univ.map emb, (w p) ^ 2 :=
              (Finset.sum_map Finset.univ emb (fun p ↦ (w p) ^ 2)).symm
        _ ≤ ∑ p : ParallelDNNIdx K d r L, (w p) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)

@[simp, grind =]
theorem subNetSlice_apply {K d r L : ℕ} (k : Fin K) (w : ParallelDNNWeights K d r L)
    (idx : ParallelDNNIdx 1 d r L) :
    subNetSlice k w idx = w (subNetProdEquiv K d r L (k, idx)) := rfl

/-- Orthogonal decomposition of the squared Euclidean norm across the `K` subnetwork slices. -/
theorem norm_sq_parallelDNNWeights {K d r L : ℕ} (w : ParallelDNNWeights K d r L) :
    ‖w‖ ^ 2 = ∑ k : Fin K, ‖subNetSlice k w‖ ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq, subNetSlice_apply]
  rw [← (subNetProdEquiv K d r L).sum_comp (fun p ↦ (w p) ^ 2), Fintype.sum_prod_type]

/-- Evaluating the `k`-th subnetwork on `w` agrees with evaluating the single-subnetwork model on
its projected parameter block `subNetSlice k w`. -/
@[simp, grind =]
theorem parallelSubNet_subNetSlice (σ : ℝ → ℝ) {K d r L : ℕ} (w : ParallelDNNWeights K d r L)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    parallelSubNet σ (subNetSlice k w) 0 x = parallelSubNet σ w k x := by
  rw [parallelSubNet_def, parallelSubNet_def]
  split_ifs with hr
  · have hlayer : ∀ (l : ℕ) (i : Fin r),
        parallelLayerAct σ (subNetSlice k w) 0 l i x = parallelLayerAct σ w k l i x := by
      intro l
      induction l with
      | zero => intro i; simp [subNetProdEquiv]
      | succ l ih =>
        intro i; rw [parallelLayerAct_succ, parallelLayerAct_succ]
        split_ifs with hl
        · simp [subNetProdEquiv, ih]
        · exact ih i
    exact hlayer (L - 1) ⟨0, hr⟩
  · rfl

/-- Joint `C^N` smoothness of `(w, x) ↦ parallelLayerAct σ w k l i x`. -/
theorem contDiff_parallelLayerAct_uncurry {N : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ N σ)
    {K d r L : ℕ} (k : Fin K) (l : ℕ) (i : Fin r) :
    ContDiff ℝ N (fun p : ParallelDNNWeights K d r L × EuclideanSpace ℝ (Fin d) ↦
      parallelLayerAct σ p.1 k l i p.2) := by
  induction l generalizing i with
  | zero =>
    refine hσ.comp (ContDiff.add (ContDiff.sum fun j _ ↦ ?_)
      (((parallelWeightProj (.input k i 0)).contDiff).comp contDiff_fst))
    exact (((parallelWeightProj (.input k i j.succ)).contDiff).comp contDiff_fst).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).comp contDiff_snd)
  | succ l ih =>
    by_cases hl : l < L - 1
    · simp only [parallelLayerAct_succ_of_lt _ _ _ hl]
      refine hσ.comp (ContDiff.add (ContDiff.sum fun j _ ↦ ?_)
        (((parallelWeightProj (.hidden ⟨l, hl⟩ k i 0)).contDiff).comp contDiff_fst))
      exact (((parallelWeightProj (.hidden ⟨l, hl⟩ k i j.succ)).contDiff).comp contDiff_fst).mul
        (ih j)
    · simp only [parallelLayerAct_succ_of_ge _ _ _ (not_lt.mp hl)]; exact ih i

/-- Joint `C^N` smoothness of `(w, x) ↦ parallelSubNet σ w k x`. -/
theorem contDiff_parallelSubNet_uncurry {N : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ N σ)
    {K d r L : ℕ} (k : Fin K) :
    ContDiff ℝ N (fun p : ParallelDNNWeights K d r L × EuclideanSpace ℝ (Fin d) ↦
      parallelSubNet σ p.1 k p.2) := by
  by_cases hr : 0 < r
  · simp only [parallelSubNet_of_pos _ _ _ hr]
    exact contDiff_parallelLayerAct_uncurry hσ k (L - 1) ⟨0, hr⟩
  · have hzero : (fun p : ParallelDNNWeights K d r L × EuclideanSpace ℝ (Fin d) ↦
        parallelSubNet σ p.1 k p.2) = fun _ ↦ 0 := by funext p; simp [parallelSubNet_def, hr]
    rw [hzero]; exact contDiff_const

/-- Joint `C^N` smoothness of `(w, x) ↦ parallelDNN σ w x`. -/
theorem contDiff_parallelDNN_uncurry {N : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ N σ)
    {K d r L : ℕ} :
    ContDiff ℝ N (fun p : ParallelDNNWeights K d r L × EuclideanSpace ℝ (Fin d) ↦
      parallelDNN σ p.1 p.2) :=
  ContDiff.sum fun k _ ↦ (((parallelWeightProj (.outer k)).contDiff).comp contDiff_fst).mul
    (contDiff_parallelSubNet_uncurry hσ k)

/-- Input-space `C^N` smoothness of `x ↦ parallelSubNet σ w k x`. -/
theorem contDiff_parallelSubNet_x {N : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ N σ)
    {K d r L : ℕ} (w : ParallelDNNWeights K d r L) (k : Fin K) :
    ContDiff ℝ N (fun x : EuclideanSpace ℝ (Fin d) ↦ parallelSubNet σ w k x) :=
  (contDiff_parallelSubNet_uncurry hσ k).comp (contDiff_const.prodMk contDiff_id)

/-- Input-space `C^N` smoothness of `x ↦ parallelDNN σ w x`. -/
theorem contDiff_parallelDNN_x {N : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ N σ)
    {K d r L : ℕ} (w : ParallelDNNWeights K d r L) : ContDiff ℝ N (parallelDNN σ w) :=
  (contDiff_parallelDNN_uncurry hσ).comp (contDiff_const.prodMk contDiff_id)

/-- Parameter-space `C^N` smoothness of `w ↦ parallelSubNet σ w k x`. -/
theorem contDiff_parallelSubNet_weights {N : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ N σ)
    {K d r L : ℕ} (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ N (fun w : ParallelDNNWeights K d r L ↦ parallelSubNet σ w k x) :=
  (contDiff_parallelSubNet_uncurry hσ k).comp (contDiff_id.prodMk contDiff_const)

/-- Parameter-space `C^N` smoothness of `w ↦ parallelDNN σ w x`. -/
theorem contDiff_parallelDNN_weights {N : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ N σ)
    {K d r L : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ N (fun w : ParallelDNNWeights K d r L ↦ parallelDNN σ w x) :=
  (contDiff_parallelDNN_uncurry hσ).comp (contDiff_id.prodMk contDiff_const)

private lemma differentiable_parallelLayerAct_weights {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    {K d r L : ℕ} (k : Fin K) (l : ℕ) (i : Fin r) (x : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (fun w : ParallelDNNWeights K d r L ↦ parallelLayerAct σ w k l i x) := by
  induction l generalizing i with
  | zero =>
    refine hσ.comp (Differentiable.add (Differentiable.fun_sum fun j _ ↦ ?_)
      (parallelWeightProj (.input k i 0)).differentiable)
    exact ((parallelWeightProj (.input k i j.succ)).differentiable).mul_const (x j)
  | succ l ih =>
    by_cases hl : l < L - 1
    · simp only [parallelLayerAct_succ_of_lt _ _ _ hl]
      refine hσ.comp (Differentiable.add (Differentiable.fun_sum fun j _ ↦ ?_)
        (parallelWeightProj (.hidden ⟨l, hl⟩ k i 0)).differentiable)
      exact ((parallelWeightProj (.hidden ⟨l, hl⟩ k i j.succ)).differentiable).mul (ih j)
    · simp only [parallelLayerAct_succ_of_ge _ _ _ (not_lt.mp hl)]; exact ih i

/-- Parameter-space differentiability of `w ↦ parallelSubNet σ w k x`. -/
theorem differentiable_parallelSubNet_weights {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    {K d r L : ℕ} (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (fun w : ParallelDNNWeights K d r L ↦ parallelSubNet σ w k x) := by
  by_cases hr : 0 < r
  · simp only [parallelSubNet_of_pos _ _ _ hr]
    exact differentiable_parallelLayerAct_weights hσ k (L - 1) ⟨0, hr⟩ x
  · have hzero : (fun w : ParallelDNNWeights K d r L ↦ parallelSubNet σ w k x) = fun _ ↦ 0 := by
      funext w; simp [parallelSubNet_def, hr]
    rw [hzero]; exact differentiable_const 0

/-- Parameter-space differentiability of `w ↦ parallelDNN σ w x`. -/
theorem differentiable_parallelDNN_weights {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    {K d r L : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (fun w : ParallelDNNWeights K d r L ↦ parallelDNN σ w x) :=
  Differentiable.fun_sum fun k _ ↦ ((parallelWeightProj (.outer k)).differentiable).mul
    (differentiable_parallelSubNet_weights hσ k x)

/-- Regularized empirical `L₂` risk
`F_n(w) = n⁻¹ ∑_{i=1}^n (Y_i - f_w(X_i))^2 + c_3 ∑_{k=1}^K (w_{1, 1, k}^{(L)})^2`
(guarded to `0` empirical average when `n = 0`). -/
def regEmpRisk (σ : ℝ → ℝ) {K d r L n : ℕ} (c3 : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w : ParallelDNNWeights K d r L) : ℝ :=
  (if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - parallelDNN σ w (X i)) ^ 2) +
    c3 * ∑ k : Fin K, (w (.outer k)) ^ 2

/-- Definitional expansion of `regEmpRisk`. -/
theorem regEmpRisk_def (σ : ℝ → ℝ) {K d r L n : ℕ} (c3 : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w : ParallelDNNWeights K d r L) :
    regEmpRisk σ c3 X Y w =
      (if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - parallelDNN σ w (X i)) ^ 2) +
        c3 * ∑ k : Fin K, (w (.outer k)) ^ 2 := rfl

@[simp, grind =]
theorem regEmpRisk_of_ne_zero (σ : ℝ → ℝ) {K d r L n : ℕ} (hn : n ≠ 0) (c3 : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w : ParallelDNNWeights K d r L) :
    regEmpRisk σ c3 X Y w =
      (n : ℝ)⁻¹ * (∑ i : Fin n, (Y i - parallelDNN σ w (X i)) ^ 2) +
        c3 * ∑ k : Fin K, (w (.outer k)) ^ 2 := by simp [regEmpRisk, hn]

@[simp, grind =]
theorem regEmpRisk_zero_samples (σ : ℝ → ℝ) {K d r L : ℕ} (c3 : ℝ)
    (X : Fin 0 → EuclideanSpace ℝ (Fin d)) (Y : Fin 0 → ℝ) (w : ParallelDNNWeights K d r L) :
    regEmpRisk σ c3 X Y w = c3 * ∑ k : Fin K, (w (.outer k)) ^ 2 := by simp [regEmpRisk]

/-- Nonnegativity of `regEmpRisk` whenever `0 ≤ c3`. -/
theorem regEmpRisk_nonneg (σ : ℝ → ℝ) {K d r L n : ℕ} {c3 : ℝ} (hc3 : 0 ≤ c3)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w : ParallelDNNWeights K d r L) :
    0 ≤ regEmpRisk σ c3 X Y w := by
  rw [regEmpRisk_def]
  refine add_nonneg ?_ (mul_nonneg hc3 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- When all outer weights vanish, `regEmpRisk` reduces to `n⁻¹ ∑_i Y_i^2`. -/
theorem regEmpRisk_zero_outer (σ : ℝ → ℝ) {K d r L n : ℕ} (c3 : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    {w : ParallelDNNWeights K d r L} (hw : ∀ k : Fin K, w (.outer k) = 0) :
    regEmpRisk σ c3 X Y w = if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i) ^ 2 := by
  rw [regEmpRisk_def]; simp [parallelDNN_eq_zero_of_outer_eq_zero σ hw, hw]

/-- `C^N` smoothness of `regEmpRisk σ c3 X Y` whenever `ContDiff ℝ N σ`. -/
theorem contDiff_regEmpRisk {N : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ N σ)
    {K d r L n : ℕ} (c3 : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    ContDiff ℝ N (fun w : ParallelDNNWeights K d r L ↦ regEmpRisk σ c3 X Y w) := by
  have hemp : ContDiff ℝ N (fun w : ParallelDNNWeights K d r L ↦
      if n = 0 then (0 : ℝ) else (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - parallelDNN σ w (X i)) ^ 2) := by
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]; exact contDiff_const
    · simp only [hn, ↓reduceIte]
      exact contDiff_const.mul (ContDiff.sum fun i _ ↦
        (contDiff_const.sub (contDiff_parallelDNN_weights hσ (X i))).pow 2)
  exact hemp.add (contDiff_const.mul (ContDiff.sum fun k _ ↦
    ((parallelWeightProj (.outer k)).contDiff).pow 2))

/-- Differentiability of `regEmpRisk σ c3 X Y` whenever `Differentiable ℝ σ`. -/
theorem differentiable_regEmpRisk {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    {K d r L n : ℕ} (c3 : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    Differentiable ℝ (fun w : ParallelDNNWeights K d r L ↦ regEmpRisk σ c3 X Y w) := by
  have hemp : Differentiable ℝ (fun w : ParallelDNNWeights K d r L ↦
      if n = 0 then (0 : ℝ) else (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - parallelDNN σ w (X i)) ^ 2) := by
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]; exact differentiable_const 0
    · simp only [hn, ↓reduceIte]
      refine (Differentiable.fun_sum fun i _ ↦ ?_).const_mul (n : ℝ)⁻¹
      have hdiff : Differentiable ℝ (fun w : ParallelDNNWeights K d r L ↦
          Y i - parallelDNN σ w (X i)) :=
        (differentiable_const (Y i)).sub (differentiable_parallelDNN_weights hσ (X i))
      simp_rw [sq]; exact hdiff.mul hdiff
  refine hemp.add ((Differentiable.fun_sum fun k _ ↦ ?_).const_mul c3)
  have hdiff := (parallelWeightProj (K := K) (d := d) (r := r) (L := L) (.outer k)).differentiable
  simp_rw [sq]; exact hdiff.mul hdiff

/-! #### Random weight initialization law -/

/-- Symmetric uniform probability distribution on `[-R, R]` when `0 < R` (`dirac 0` if `R ≤ 0`). -/
def symUniformLaw (R : ℝ) : Measure ℝ :=
  if 0 < R then (ENNReal.ofReal (2 * R))⁻¹ • Measure.restrict volume (Icc (-R) R)
  else Measure.dirac 0

/-- Definitional expansion of `symUniformLaw`. -/
theorem symUniformLaw_def (R : ℝ) : symUniformLaw R =
    if 0 < R then (ENNReal.ofReal (2 * R))⁻¹ • Measure.restrict volume (Icc (-R) R)
    else Measure.dirac 0 := rfl

@[simp, grind =]
theorem symUniformLaw_of_pos {R : ℝ} (hR : 0 < R) :
    symUniformLaw R = (ENNReal.ofReal (2 * R))⁻¹ • Measure.restrict volume (Icc (-R) R) := by
  simp [symUniformLaw, hR]

@[simp, grind =]
theorem symUniformLaw_of_le_zero {R : ℝ} (hR : R ≤ 0) : symUniformLaw R = Measure.dirac 0 := by
  simp [symUniformLaw, not_lt.mpr hR]

/-- Probability-measure instance on `symUniformLaw R`. -/
instance instIsProbabilityMeasureSymUniformLaw (R : ℝ) :
    IsProbabilityMeasure (symUniformLaw R) := by
  by_cases hR : 0 < R
  · refine ⟨?_⟩
    rw [symUniformLaw_of_pos hR, smul_apply, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_neg_eq_add, ← two_mul, smul_eq_mul]
    exact ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
  · rw [symUniformLaw_of_le_zero (not_lt.mp hR)]; infer_instance

/-- Under `symUniformLaw R`, draws satisfy `|z| ≤ max R 0` almost surely. -/
theorem ae_abs_le_symUniformLaw (R : ℝ) : ∀ᵐ z ∂symUniformLaw R, |z| ≤ max R 0 := by
  by_cases hR : 0 < R
  · have hmem : ∀ᵐ z ∂Measure.restrict volume (Icc (-R) R), |z| ≤ R := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz; exact abs_le.mpr hz
    rw [symUniformLaw_of_pos hR, max_eq_left hR.le]
    rw [ae_iff] at hmem ⊢; rw [smul_apply, smul_eq_mul, hmem, mul_zero]
  · rw [symUniformLaw_of_le_zero (not_lt.mp hR),
      ae_dirac_iff (isClosed_le continuous_abs continuous_const).measurableSet]
    exact abs_zero.trans_le (le_max_right R 0)

/-- Almost-sure bound `|z| ≤ R` under `symUniformLaw R` when `0 ≤ R`. -/
theorem ae_abs_le_of_nonneg_symUniformLaw {R : ℝ} (hR : 0 ≤ R) :
    ∀ᵐ z ∂symUniformLaw R, |z| ≤ R := by simpa [max_eq_left hR] using ae_abs_le_symUniformLaw R

/-- Measure of `[a, b] ⊆ [-R, R]` under `symUniformLaw R` (`0 < R`). -/
theorem symUniformLaw_apply_Icc {R a b : ℝ} (hR : 0 < R) (ha : -R ≤ a) (hb : b ≤ R) :
    symUniformLaw R (Icc a b) = ENNReal.ofReal ((b - a) / (2 * R)) := by
  rw [symUniformLaw_of_pos hR, smul_apply, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc ha hb), Real.volume_Icc, smul_eq_mul,
    ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv, mul_comm]

/-- Real-valued probability `(b - a) / (2 * R)` of `[a, b] ⊆ [-R, R]` under `symUniformLaw R`. -/
theorem symUniformLaw_real_Icc {R a b : ℝ} (hR : 0 < R) (ha : -R ≤ a) (hab : a ≤ b) (hb : b ≤ R) :
    (symUniformLaw R).real (Icc a b) = (b - a) / (2 * R) := by
  rw [Measure.real_def, symUniformLaw_apply_Icc hR ha hb]
  exact ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hab) (by positivity))

/-- Marginal initialization law of each weight coordinate in `ParallelDNNIdx K d r L`. -/
def initCoordLaw {K d r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) : ParallelDNNIdx K d r L → Measure ℝ
  | .input _ _ _ => symUniformLaw (c2 * Real.log n ^ 2 * (n : ℝ) ^ tau)
  | .hidden _ _ _ _ => symUniformLaw (c1 * Real.log n ^ 2)
  | .outer _ => Measure.dirac 0

@[simp, grind =]
theorem initCoordLaw_input {K d r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) (k : Fin K) (i : Fin r)
    (j : Fin (d + 1)) :
    initCoordLaw (L := L) c1 c2 tau n (.input k i j) =
      symUniformLaw (c2 * Real.log n ^ 2 * (n : ℝ) ^ tau) := rfl

@[simp, grind =]
theorem initCoordLaw_hidden {K d r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) (l : Fin (L - 1))
    (k : Fin K) (i : Fin r) (j : Fin (r + 1)) :
    initCoordLaw (d := d) c1 c2 tau n (.hidden l k i j) = symUniformLaw (c1 * Real.log n ^ 2) := rfl

@[simp, grind =]
theorem initCoordLaw_outer {K d r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) (k : Fin K) :
    initCoordLaw (d := d) (r := r) (L := L) c1 c2 tau n (.outer k) = Measure.dirac 0 := rfl

/-- Probability-measure instance on each coordinate marginal `initCoordLaw`. -/
instance instIsProbabilityMeasureInitCoordLaw {K d r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ)
    (idx : ParallelDNNIdx K d r L) :
    IsProbabilityMeasure (initCoordLaw c1 c2 tau n idx) := by
  cases idx <;> dsimp [initCoordLaw] <;> infer_instance

/-- Joint random weight initialization measure on `ParallelDNNWeights K d r L`. -/
def initWeightLaw {K d r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) :
    Measure (ParallelDNNWeights K d r L) :=
  Measure.map (EuclideanSpace.equiv (ParallelDNNIdx K d r L) ℝ).symm
    (Measure.pi (initCoordLaw c1 c2 tau n))

/-- Definitional expansion of `initWeightLaw`. -/
theorem initWeightLaw_def {K d r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) :
    initWeightLaw (K := K) (d := d) (r := r) (L := L) c1 c2 tau n =
      Measure.map (EuclideanSpace.equiv (ParallelDNNIdx K d r L) ℝ).symm
        (Measure.pi (initCoordLaw c1 c2 tau n)) := rfl

/-! #### Euclidean product-measure projection and block-slice helpers -/

/-- Marginal pushforward of coordinate `j` on `EuclideanSpace ℝ J` under a product measure. -/
theorem map_eval_euclideanPi {J : Type*} [Fintype J]
    (μ : J → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (j : J) :
    Measure.map (fun w : EuclideanSpace ℝ J ↦ w j)
        (Measure.map (EuclideanSpace.equiv J ℝ).symm (Measure.pi μ)) = μ j := by
  have hm1 : Measurable (fun w : EuclideanSpace ℝ J ↦ w j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  have hm2 : Measurable (EuclideanSpace.equiv J ℝ).symm :=
    (EuclideanSpace.equiv J ℝ).symm.continuous.measurable
  rw [Measure.map_map hm1 hm2]; exact (MeasureTheory.measurePreserving_eval μ j).map_eq

/-- Coordinatewise mutual independence on `EuclideanSpace ℝ J` under a mapped product measure. -/
theorem iIndepFun_eval_euclideanPi {J : Type*} [Fintype J]
    (μ : J → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] :
    iIndepFun (fun j (w : EuclideanSpace ℝ J) ↦ w j)
      (Measure.map (EuclideanSpace.equiv J ℝ).symm (Measure.pi μ)) := by
  let P := Measure.map (EuclideanSpace.equiv J ℝ).symm (Measure.pi μ)
  have hiff := iIndepFun_iff_map_fun_eq_pi_map (μ := P)
    (f := fun j (w : EuclideanSpace ℝ J) ↦ w j)
    (fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.aemeasurable)
  refine hiff.mpr ?_
  have hm1 : Measurable (fun (w : EuclideanSpace ℝ J) (j : J) ↦ w j) :=
    (EuclideanSpace.equiv J ℝ).continuous.measurable
  have hm2 : Measurable (EuclideanSpace.equiv J ℝ).symm :=
    (EuclideanSpace.equiv J ℝ).symm.continuous.measurable
  have hmap : P.map (fun w j ↦ w j) = Measure.pi μ := by
    change (Measure.map (EuclideanSpace.equiv J ℝ).symm (Measure.pi μ)).map (fun w j ↦ w j) = _
    rw [Measure.map_map hm1 hm2]
    have hid : ((fun (w : EuclideanSpace ℝ J) (j : J) ↦ w j) ∘
        (EuclideanSpace.equiv J ℝ).symm) = id := rfl
    rw [hid, Measure.map_id]
  rw [hmap]; congr 1; funext j; exact (map_eval_euclideanPi μ j).symm

private lemma map_reblock_pi {κ ι J : Type*} [Fintype κ] [Fintype ι] [Fintype J]
    (e : κ × ι ≃ J) (μ : J → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] :
    (Measure.pi μ).map (fun (u : J → ℝ) (k : κ) (i : ι) ↦ u (e (k, i))) =
      Measure.pi fun k : κ ↦ Measure.pi fun i : ι ↦ μ (e (k, i)) := by
  let reblock : (J → ℝ) → (κ → ι → ℝ) := fun u k i ↦ u (e (k, i))
  let unblock : (κ → ι → ℝ) → (J → ℝ) := fun g j ↦ g (e.symm j).1 (e.symm j).2
  have hm_reblock : Measurable reblock :=
    Measurable.of_eval fun k ↦ Measurable.of_eval fun i ↦ measurable_pi_apply (e (k, i))
  have hm_unblock : Measurable unblock :=
    Measurable.of_eval fun j ↦
      (measurable_pi_apply (e.symm j).2).comp (measurable_pi_apply (e.symm j).1)
  have h_unblock :
      (Measure.pi fun k : κ ↦ Measure.pi fun i : ι ↦ μ (e (k, i))).map unblock = Measure.pi μ := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hm_unblock (MeasurableSet.univ_pi hs)]
    have hpre : unblock ⁻¹' univ.pi s = univ.pi fun k ↦ univ.pi fun i ↦ s (e (k, i)) := by
      ext g; simp only [mem_preimage, mem_univ_pi, unblock]
      exact ⟨fun h k i ↦ by simpa using h (e (k, i)),
        fun h j ↦ by simpa using h (e.symm j).1 (e.symm j).2⟩
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi, ← Fintype.prod_prod_type (fun p : κ × ι ↦ μ (e p) (s (e p)))]
    exact e.prod_comp (fun j ↦ μ j (s j))
  have hid : reblock ∘ unblock = id := by funext g; ext k i; simp [reblock, unblock]
  rw [← h_unblock, Measure.map_map hm_reblock hm_unblock, hid, Measure.map_id]

/-- Joint pushforward of orthogonal block slices on `EuclideanSpace ℝ J` under a product measure. -/
theorem map_blockSlice_euclideanPi {κ ι J : Type*} [Fintype κ] [Fintype ι] [Fintype J]
    (e : κ × ι ≃ J) (μ : J → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (slice : κ → EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ ι)
    (hslice : ∀ k w i, slice k w i = w (e (k, i))) :
    (Measure.map (EuclideanSpace.equiv J ℝ).symm (Measure.pi μ)).map (fun w (k : κ) ↦ slice k w) =
      Measure.pi fun k : κ ↦
        Measure.map (EuclideanSpace.equiv ι ℝ).symm (Measure.pi fun i ↦ μ (e (k, i))) := by
  have hm_slices : Measurable (fun (w : EuclideanSpace ℝ J) (k : κ) ↦ slice k w) :=
    Measurable.of_eval fun k ↦ (slice k).continuous.measurable
  have hm_symmJ : Measurable (EuclideanSpace.equiv J ℝ).symm :=
    (EuclideanSpace.equiv J ℝ).symm.continuous.measurable
  have hm_symmI : Measurable (EuclideanSpace.equiv ι ℝ).symm :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable
  have hcomp :
      ((fun (w : EuclideanSpace ℝ J) (k : κ) ↦ slice k w) ∘ (EuclideanSpace.equiv J ℝ).symm) =
        (fun (g : κ → ι → ℝ) (k : κ) ↦ (EuclideanSpace.equiv ι ℝ).symm (g k)) ∘
          (fun (u : J → ℝ) (k : κ) (i : ι) ↦ u (e (k, i))) := by
    funext u; ext k i; exact hslice k ((EuclideanSpace.equiv J ℝ).symm u) i
  have hm_post : Measurable (fun (g : κ → ι → ℝ) (k : κ) ↦
      (EuclideanSpace.equiv ι ℝ).symm (g k)) :=
    Measurable.of_eval fun k ↦ hm_symmI.comp (measurable_pi_apply k)
  have hm_reb : Measurable (fun (u : J → ℝ) (k : κ) (i : ι) ↦ u (e (k, i))) :=
    Measurable.of_eval fun k ↦ Measurable.of_eval fun i ↦ measurable_pi_apply (e (k, i))
  rw [Measure.map_map hm_slices hm_symmJ, hcomp, ← Measure.map_map hm_post hm_reb,
    map_reblock_pi e μ, Measure.pi_map_pi (fun _ ↦ hm_symmI.aemeasurable)]

/-- Probability-measure instance on `initWeightLaw`. -/
instance instIsProbabilityMeasureInitWeightLaw {K d r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) :
    IsProbabilityMeasure (initWeightLaw (K := K) (d := d) (r := r) (L := L) c1 c2 tau n) := by
  unfold initWeightLaw; infer_instance

@[simp]
theorem map_eval_initWeightLaw {K d r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ)
    (idx : ParallelDNNIdx K d r L) :
    Measure.map (fun w : ParallelDNNWeights K d r L ↦ w idx)
      (initWeightLaw c1 c2 tau n) = initCoordLaw c1 c2 tau n idx :=
  map_eval_euclideanPi (initCoordLaw c1 c2 tau n) idx

/-- Mutual independence of all scalar weight coordinates under `initWeightLaw c1 c2 tau n`. -/
theorem iIndepFun_eval_initWeightLaw {K d r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) :
    iIndepFun (fun idx (w : ParallelDNNWeights K d r L) ↦ w idx) (initWeightLaw c1 c2 tau n) :=
  iIndepFun_eval_euclideanPi (initCoordLaw c1 c2 tau n)

/-- Under `initWeightLaw c1 c2 tau n`, all outer combination weights vanish almost surely. -/
theorem ae_outer_eq_zero_initWeightLaw {K d r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) :
    ∀ᵐ w ∂initWeightLaw (K := K) (d := d) (r := r) (L := L) c1 c2 tau n,
      ∀ k : Fin K, w (.outer k) = 0 := by
  rw [eventually_all]; intro k
  have hzero : ∀ᵐ z : ℝ ∂initCoordLaw (K := K) (d := d) (r := r) (L := L) c1 c2 tau n (.outer k),
      z = 0 := by rw [initCoordLaw_outer, ae_dirac_iff (measurableSet_singleton (0 : ℝ))]
  rw [← map_eval_initWeightLaw c1 c2 tau n (.outer k)] at hzero
  exact ae_of_ae_map (parallelWeightProj (.outer k)).continuous.measurable.aemeasurable hzero

/-- Almost-sure upper bound on input weights under `initWeightLaw`. -/
theorem ae_abs_input_le_initWeightLaw {K d r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) :
    ∀ᵐ w ∂initWeightLaw (K := K) (d := d) (r := r) (L := L) c1 c2 tau n,
      ∀ (k : Fin K) (i : Fin r) (j : Fin (d + 1)),
        |w (.input k i j)| ≤ max (c2 * Real.log n ^ 2 * (n : ℝ) ^ tau) 0 := by
  simp_rw [eventually_all]; intro k i j
  have hbound : ∀ᵐ z : ℝ ∂initCoordLaw (K := K) (d := d) (r := r) (L := L)
      c1 c2 tau n (.input k i j), |z| ≤ max (c2 * Real.log n ^ 2 * (n : ℝ) ^ tau) 0 := by
    rw [initCoordLaw_input]; exact ae_abs_le_symUniformLaw _
  rw [← map_eval_initWeightLaw c1 c2 tau n (.input k i j)] at hbound
  exact ae_of_ae_map (parallelWeightProj (.input k i j)).continuous.measurable.aemeasurable hbound

/-- Almost-sure upper bound on hidden weights under `initWeightLaw`. -/
theorem ae_abs_hidden_le_initWeightLaw {K d r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) :
    ∀ᵐ w ∂initWeightLaw (K := K) (d := d) (r := r) (L := L) c1 c2 tau n,
      ∀ (l : Fin (L - 1)) (k : Fin K) (i : Fin r) (j : Fin (r + 1)),
        |w (.hidden l k i j)| ≤ max (c1 * Real.log n ^ 2) 0 := by
  simp_rw [eventually_all]; intro l k i j
  have hbound : ∀ᵐ z : ℝ ∂initCoordLaw (K := K) (d := d) (r := r) (L := L)
      c1 c2 tau n (.hidden l k i j), |z| ≤ max (c1 * Real.log n ^ 2) 0 := by
    rw [initCoordLaw_hidden]; exact ae_abs_le_symUniformLaw _
  rw [← map_eval_initWeightLaw c1 c2 tau n (.hidden l k i j)] at hbound
  exact ae_of_ae_map
    (parallelWeightProj (.hidden l k i j)).continuous.measurable.aemeasurable hbound

private lemma map_tuple_subNetSlice_initWeightLaw {K d r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) :
    (initWeightLaw (K := K) (d := d) (r := r) (L := L) c1 c2 tau n).map
        (fun w (k : Fin K) ↦ subNetSlice k w) =
      Measure.pi fun _ : Fin K ↦ initWeightLaw (K := 1) (d := d) (r := r) (L := L) c1 c2 tau n := by
  refine (map_blockSlice_euclideanPi (subNetProdEquiv K d r L)
    (initCoordLaw c1 c2 tau n) subNetSlice (fun k w idx ↦ subNetSlice_apply k w idx)).trans ?_
  congr 1; funext k
  have hcoord : (fun idx : ParallelDNNIdx 1 d r L ↦
      initCoordLaw (K := K) (d := d) (r := r) (L := L) c1 c2 tau n
        (subNetProdEquiv K d r L (k, idx))) =
      initCoordLaw (K := 1) (d := d) (r := r) (L := L) c1 c2 tau n := by
    funext idx; cases idx <;> rfl
  rw [hcoord, initWeightLaw_def]

/-- Under `initWeightLaw`, each subnetwork parameter block `subNetSlice k` has law
`initWeightLaw (K := 1) c1 c2 tau n`. -/
@[simp]
theorem map_subNetSlice_initWeightLaw {K d r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) (k : Fin K) :
    Measure.map (subNetSlice k) (initWeightLaw (K := K) (d := d) (r := r) (L := L) c1 c2 tau n) =
      initWeightLaw (K := 1) (d := d) (r := r) (L := L) c1 c2 tau n := by
  have hmp := MeasureTheory.measurePreserving_eval
    (fun _ : Fin K ↦ initWeightLaw (K := 1) (d := d) (r := r) (L := L) c1 c2 tau n) k
  rw [← hmp.map_eq, ← map_tuple_subNetSlice_initWeightLaw (K := K) c1 c2 tau n,
    Measure.map_map (measurable_pi_apply k)
      (Measurable.of_eval fun j ↦ (subNetSlice j).continuous.measurable)]; rfl

/-- Block mutual independence of `(subNetSlice k)_{k : Fin K}` under `initWeightLaw`. -/
theorem iIndepFun_subNetSlice_initWeightLaw {K d r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) :
    iIndepFun (fun k : Fin K ↦ subNetSlice k)
      (initWeightLaw (K := K) (d := d) (r := r) (L := L) c1 c2 tau n) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (subNetSlice k).continuous.measurable.aemeasurable),
    map_tuple_subNetSlice_initWeightLaw]
  congr 1; funext k; exact (map_subNetSlice_initWeightLaw c1 c2 tau n k).symm

end ParallelDNN

end Papers.arxiv_2210_01443

end
