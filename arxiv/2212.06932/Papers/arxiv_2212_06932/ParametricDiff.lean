module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Klyuev, Sanjay Raman,
   "Multiplication Kernels for the Analytic Langlands Program in Genus Zero", arXiv:2212.06932,
   https://arxiv.org/abs/2212.06932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Differentiating Under the Integral Sign

This module formalizes Appendix A ("Differentiating under the Integral Sign") of
Daniil Klyuev and Sanjay Raman, *Multiplication Kernels for the Analytic Langlands Program
in Genus Zero* (`arXiv:2212.06932`), proved entirely under standard Lean axioms.

## Main results

* `lemDiffIntAbsolute_part1_of_deriv_le` and `lemDiffIntAbsolute_part1`: one-variable
  differentiation under the integral sign with a locally uniform integrable derivative bound.
* `iteratedPartial`, `ConstCoeffDiffOp`, `applyConstCoeffDiffOp`,
  `contDiffAt_integral_of_dominated_iteratedFDeriv`, and `lemDiffIntAbsolute_part2`:
  smoothness of parametric integrals and commutation of arbitrary constant-coefficient
  partial differential operators with integration.
* `exists_pos_coercive_compact_nhds`, `isOpen_posDef_preimage`,
  `integrable_norm_pow_mul_exp_neg_sq`, and `integral_exp_neg_half_quadForm`:
  openness and local uniform coercivity of positive-definite symmetric matrix families,
  polynomial-Gaussian integrability, and the multivariate Gaussian integral identity.
* `lemExponentIsGood`, `lemExponentIsGood_det_inv_sqrt`, and
  `lemExponentIsGood_bilinear_det_inv_sqrt`: differentiation under the integral sign for
  quadratic Gaussian exponentials `u ↦ exp (-1/2 * ⟪u, A(x) u⟫)` and computation of
  constant-coefficient differential operators applied to `(det A(x)) ^ (-1/2)`.
* `lemExponentIsGood_sqrt_det_counterexample` and
  `lemExponentIsGood_sqrt_det_matrix_counterexample`: counterexamples documenting that the
  exponent is `-1/2` rather than `+1/2` (`√(det A)`).
-/

namespace Papers.arxiv_2212_06932

open MeasureTheory Filter Set Topology
open scoped ContDiff InnerProductSpace

public section

/-! ### Part 1: One-variable differentiation under the integral sign -/

/-- One-variable differentiation under the integral sign under a locally uniform integrable bound
on the first partial derivative (strengthening the first part of Lemma A.1 by requiring only `C¹`
regularity and a first-derivative domination bound). -/
theorem lemDiffIntAbsolute_part1_of_deriv_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Set ℝ} {x₀ : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin n) → E}
    {M : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hf_smooth : ContDiffOn ℝ 1 (Function.uncurry f) (U ×ˢ Set.univ))
    (hf_int : ∀ x ∈ U, Integrable (f x) volume)
    (hV : V ∈ 𝓝 x₀) (hM_int : Integrable M volume)
    (hM_bound : ∀ x ∈ V, ∀ y, ‖deriv (fun t ↦ f t y) x‖ ≤ M y) :
    HasDerivAt (fun x ↦ ∫ y, f x y) (∫ y, deriv (fun t ↦ f t y) x₀) x₀ := by
  have hUV : V ∩ U ∈ 𝓝 x₀ := Filter.inter_mem hV (hU.mem_nhds hx₀)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (f x) volume :=
    Filter.eventually_of_mem (hU.mem_nhds hx₀) fun x hx ↦ (hf_int x hx).aestronglyMeasurable
  have hcont_fderiv :
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun t ↦ f t p.2) p.1) (U ×ˢ Set.univ) :=
    (hf_smooth.fderiv_left hU (n := 0)).continuousOn
  have hF'_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ deriv (fun t ↦ f t y) x₀) := by
    have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun t ↦ f t y) x₀ (1 : ℝ)) := by
      have hpair : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
          fderiv ℝ (fun t ↦ f t y) x₀) :=
        hcont_fderiv.comp_continuous (continuous_const.prodMk continuous_id)
          (fun y ↦ ⟨hx₀, Set.mem_univ y⟩)
      exact (ContinuousLinearMap.apply ℝ E (1 : ℝ)).continuous.comp hpair
    simpa [fderiv_apply_one_eq_deriv] using h1
  have hF'_meas : AEStronglyMeasurable (fun y ↦ deriv (fun t ↦ f t y) x₀) volume :=
    hF'_cont.aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂volume, ∀ x ∈ V ∩ U, ‖deriv (fun t ↦ f t y) x‖ ≤ M y :=
    Filter.Eventually.of_forall fun y x hx ↦ hM_bound x hx.1 y
  have h_diff : ∀ᵐ y ∂volume, ∀ x ∈ V ∩ U,
      HasDerivAt (fun t ↦ f t y) (deriv (fun t ↦ f t y) x) x := by
    refine Filter.Eventually.of_forall fun y x hx ↦ ?_
    have hslice : DifferentiableOn ℝ (fun t ↦ f t y) U := by
      have hcd : ContDiffOn ℝ 1 (fun t ↦ f t y) U :=
        hf_smooth.comp (contDiffOn_id.prodMk contDiffOn_const) (fun t ht ↦ ⟨ht, Set.mem_univ y⟩)
      exact hcd.differentiableOn one_ne_zero
    exact ((hslice x hx.2).differentiableAt (hU.mem_nhds hx.2)).hasDerivAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hUV hF_meas (hf_int x₀ hx₀)
    hF'_meas h_bound hM_int h_diff).2

/-- One-variable differentiation under the integral sign with a locally uniform integrable bound
on the sum of the first and second partial derivatives (applicable in particular to smooth
integrands). -/
theorem lemDiffIntAbsolute_part1 {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Set ℝ} {x₀ : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin n) → E}
    {M : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hf_smooth : ContDiffOn ℝ 2 (Function.uncurry f) (U ×ˢ Set.univ))
    (hf_int : ∀ x ∈ U, Integrable (f x) volume)
    (hV : V ∈ 𝓝 x₀) (hM_int : Integrable M volume)
    (hM_bound : ∀ x ∈ V, ∀ y,
      ‖deriv (fun t ↦ f t y) x‖ + ‖deriv (deriv (fun t ↦ f t y)) x‖ ≤ M y) :
    HasDerivAt (fun x ↦ ∫ y, f x y) (∫ y, deriv (fun t ↦ f t y) x₀) x₀ :=
  lemDiffIntAbsolute_part1_of_deriv_le hU hx₀ (hf_smooth.of_le (by norm_cast)) hf_int hV hM_int
    fun x hx y ↦ le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hM_bound x hx y)

/-! ### Part 2: Iterated partial derivatives and constant-coefficient differential operators -/

/-- Iterated coordinate partial derivative along a list of coordinate indices
`α = [i₁, …, i_k]` on `Fin m → ℝ`, acting by
`[] ↦ f` and `i :: is ↦ x ↦ fderiv ℝ (iteratedPartial is f) x (Pi.single i 1)`. -/
noncomputable def iteratedPartial {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : List (Fin m)) (f : (Fin m → ℝ) → E) : (Fin m → ℝ) → E :=
  TauCeti.iteratedFDerivAlong ℝ (α.map fun i ↦ Pi.single i (1 : ℝ)) f

/-- Unapplied recursion equation for `iteratedPartial` on the empty multi-index. -/
theorem iteratedPartial_nil_def {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin m → ℝ) → E) :
    iteratedPartial [] f = f := by
  simp [iteratedPartial]

/-- Pointwise evaluation of `iteratedPartial` on the empty multi-index. -/
@[simp]
theorem iteratedPartial_nil {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin m → ℝ) → E) (x : Fin m → ℝ) :
    iteratedPartial [] f x = f x := by
  simp [iteratedPartial]

/-- Unapplied recursion equation for `iteratedPartial` on a cons multi-index. -/
theorem iteratedPartial_cons_def {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin m) (is : List (Fin m)) (f : (Fin m → ℝ) → E) :
    iteratedPartial (i :: is) f =
      fun x ↦ fderiv ℝ (iteratedPartial is f) x (Pi.single i (1 : ℝ)) := by
  simp [iteratedPartial, TauCeti.iteratedFDerivAlong_cons]

/-- Pointwise evaluation of `iteratedPartial` on a cons multi-index. -/
@[simp]
theorem iteratedPartial_cons {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin m) (is : List (Fin m)) (f : (Fin m → ℝ) → E) (x : Fin m → ℝ) :
    iteratedPartial (i :: is) f x = fderiv ℝ (iteratedPartial is f) x (Pi.single i (1 : ℝ)) := by
  simp [iteratedPartial, TauCeti.iteratedFDerivAlong_cons_apply]

/-- Composition law for `iteratedPartial` along concatenated multi-indices. -/
theorem iteratedPartial_append {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α β : List (Fin m)) (f : (Fin m → ℝ) → E) :
    iteratedPartial (α ++ β) f = iteratedPartial α (iteratedPartial β f) := by
  simp [iteratedPartial, List.map_append, TauCeti.iteratedFDerivAlong_append]

/-- Locality of `iteratedPartial`: functions agreeing near `x` have the same iterated partial
derivatives at `x`. -/
theorem iteratedPartial_congr_of_eventuallyEq {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : (Fin m → ℝ) → E} {x : Fin m → ℝ} (h : f =ᶠ[𝓝 x] g) (α : List (Fin m)) :
    iteratedPartial α f x = iteratedPartial α g x :=
  (h.iteratedFDerivAlong (𝕜 := ℝ) (α.map fun i ↦ Pi.single i (1 : ℝ))).eq_of_nhds

/-- Constant scalar multiples commute with `iteratedPartial` at points of local `C^k`
regularity. -/
theorem iteratedPartial_const_smul {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin m → ℝ) → E} {x : Fin m → ℝ} (c : ℝ) (α : List (Fin m))
    (hf : ContDiffAt ℝ α.length f x) :
    iteratedPartial α (fun z ↦ c • f z) x = c • iteratedPartial α f x := by
  induction α generalizing x with
  | nil => simp
  | cons i is ih =>
    have hf_sub : ContDiffAt ℝ is.length f x := hf.of_le (by norm_cast; simp)
    have hev : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ is.length f z := hf_sub.eventually (by simp)
    have hfg : iteratedPartial is (fun z ↦ c • f z) =ᶠ[𝓝 x]
        fun z ↦ c • iteratedPartial is f z :=
      hev.mono fun z hz ↦ ih hz
    have hopen : ∃ U ∈ 𝓝 x, IsOpen U ∧ ContDiffOn ℝ ((is.length + 1 : ℕ) : WithTop ℕ∞) f U := by
      rcases hf.contDiffOn (m := (is.length + 1 : ℕ)) le_rfl (by simp) with ⟨V, hV, hcd⟩
      rcases _root_.mem_nhds_iff.mp hV with ⟨U, hUV, hUopen, hxU⟩
      exact ⟨U, hUopen.mem_nhds hxU, hUopen, hcd.mono hUV⟩
    rcases hopen with ⟨U, hU_nhds, hU_open, hfU⟩
    have hdiff_is : DifferentiableAt ℝ (iteratedPartial is f) x := by
      have hdiffOn : DifferentiableOn ℝ (iteratedPartial is f) U := by
        simpa [iteratedPartial] using
          hfU.differentiableOn_iteratedFDerivAlong hU_open (is.map fun j ↦ Pi.single j (1 : ℝ))
            (by simp; norm_cast; omega)
      exact hdiffOn.differentiableAt hU_nhds
    rw [iteratedPartial_cons, hfg.fderiv_eq]
    have hmul : HasFDerivAt (fun z ↦ c • iteratedPartial is f z)
        (c • fderiv ℝ (iteratedPartial is f) x) x :=
      hdiff_is.hasFDerivAt.const_smul c
    rw [hmul.fderiv, iteratedPartial_cons]
    simp

private theorem iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_of_contDiffAt {H E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : H → E} {k : ℕ} {v : Fin k → H} {x : H} (hf : ContDiffAt ℝ k f x) :
    TauCeti.iteratedFDerivAlong ℝ (List.ofFn v) f x =
      iteratedFDeriv ℝ k f x v := by
  induction k generalizing x with
  | zero =>
    simp [TauCeti.iteratedFDerivAlong_nil]
  | succ k ih =>
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
      hf.differentiableAt_iteratedFDeriv (by norm_cast; omega)
    have hev : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ k f z :=
      (hf.of_le (by norm_cast; omega)).eventually (by simp)
    have heq : TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun i : Fin k ↦ v i.succ) f =ᶠ[𝓝 x]
        fun z ↦ iteratedFDeriv ℝ k f z (Fin.tail v) :=
      hev.mono fun z hz ↦ ih (v := fun i : Fin k ↦ v i.succ) hz
    rw [List.ofFn_succ, TauCeti.iteratedFDerivAlong_cons_apply, heq.fderiv_eq,
      hdiff.iteratedFDeriv_succ_apply_left']

/-- Identification of `iteratedPartial α f x` with `iteratedFDeriv ℝ α.length f x` evaluated on
the corresponding tuple of standard basis vectors. -/
theorem iteratedPartial_eq_iteratedFDeriv {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin m → ℝ) → E} {α : List (Fin m)} {x : Fin m → ℝ}
    (hf : ContDiffAt ℝ α.length f x) :
    iteratedPartial α f x =
      iteratedFDeriv ℝ α.length f x (fun k ↦ Pi.single (α.get k) (1 : ℝ)) := by
  have hmap : α.map (fun i ↦ Pi.single i (1 : ℝ)) =
      List.ofFn (fun k : Fin α.length ↦ Pi.single (α.get k) (1 : ℝ)) := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp
  rw [iteratedPartial, hmap]
  exact iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_of_contDiffAt hf

/-- A constant-coefficient linear partial differential operator on `Fin m → ℝ`, represented as
a finite list of `(coefficient, multi-index)` terms. -/
abbrev ConstCoeffDiffOp (m : ℕ) := List (ℝ × List (Fin m))

/-- Action of a constant-coefficient differential operator on a function `(Fin m → ℝ) → E`. -/
noncomputable def applyConstCoeffDiffOp {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ConstCoeffDiffOp m) (f : (Fin m → ℝ) → E) (x : Fin m → ℝ) : E :=
  (D.map fun p ↦ p.1 • iteratedPartial p.2 f x).sum

/-- Unapplied definition of `applyConstCoeffDiffOp`. -/
theorem applyConstCoeffDiffOp_def {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ConstCoeffDiffOp m) (f : (Fin m → ℝ) → E) :
    applyConstCoeffDiffOp D f = fun x ↦ (D.map fun p ↦ p.1 • iteratedPartial p.2 f x).sum := by
  rfl

/-- Applying the empty constant-coefficient differential operator yields zero. -/
@[simp]
theorem applyConstCoeffDiffOp_nil {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin m → ℝ) → E) (x : Fin m → ℝ) :
    applyConstCoeffDiffOp ([] : ConstCoeffDiffOp m) f x = 0 := by
  simp [applyConstCoeffDiffOp]

/-- Cons expansion for `applyConstCoeffDiffOp`. -/
@[simp]
theorem applyConstCoeffDiffOp_cons {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (α : List (Fin m)) (D : ConstCoeffDiffOp m) (f : (Fin m → ℝ) → E) (x : Fin m → ℝ) :
    applyConstCoeffDiffOp ((c, α) :: D) f x =
      c • iteratedPartial α f x + applyConstCoeffDiffOp D f x := by
  simp [applyConstCoeffDiffOp]

/-- Evaluation of a single-term constant-coefficient differential operator. -/
theorem applyConstCoeffDiffOp_singleton {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (α : List (Fin m)) (f : (Fin m → ℝ) → E) (x : Fin m → ℝ) :
    applyConstCoeffDiffOp [(c, α)] f x = c • iteratedPartial α f x := by
  simp [applyConstCoeffDiffOp]

/-- Locality of `applyConstCoeffDiffOp` under eventual equality near `x`. -/
theorem applyConstCoeffDiffOp_congr_of_eventuallyEq {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ConstCoeffDiffOp m) {f g : (Fin m → ℝ) → E} {x : Fin m → ℝ} (h : f =ᶠ[𝓝 x] g) :
    applyConstCoeffDiffOp D f x = applyConstCoeffDiffOp D g x := by
  induction D with
  | nil => simp
  | cons p D ih =>
    rcases p with ⟨c, α⟩
    simp [iteratedPartial_congr_of_eventuallyEq h α, ih]

/-- Constant scalar multiples commute with `applyConstCoeffDiffOp` on locally smooth functions. -/
theorem applyConstCoeffDiffOp_const_smul {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ConstCoeffDiffOp m) {f : (Fin m → ℝ) → E} {x : Fin m → ℝ}
    (c : ℝ) (hf : ContDiffAt ℝ ∞ f x) :
    applyConstCoeffDiffOp D (fun z ↦ c • f z) x = c • applyConstCoeffDiffOp D f x := by
  induction D with
  | nil => simp
  | cons p D ih =>
    rcases p with ⟨a, α⟩
    rw [applyConstCoeffDiffOp_cons, applyConstCoeffDiffOp_cons, smul_add, ih,
      iteratedPartial_const_smul c α (hf.of_le (by simp)), smul_comm]

private theorem contDiffOn_iteratedFDeriv_left {H Y E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set H} {f : H → Y → E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ Set.univ)) (k : ℕ) :
    ContDiffOn ℝ ∞
      (fun p : H × Y ↦ iteratedFDeriv ℝ k (fun z ↦ f z p.2) p.1) (U ×ˢ Set.univ) := by
  induction k with
  | zero =>
    let e := (continuousMultilinearCurryFin0 ℝ H E).symm.toContinuousLinearEquiv
    have heq : (fun p : H × Y ↦ iteratedFDeriv ℝ 0 (fun z ↦ f z p.2) p.1) =
        fun p ↦ e (Function.uncurry f p) := by
      ext p m
      simp [e, Function.uncurry]
    rw [heq]
    exact e.contDiff.comp_contDiffOn hf
  | succ k ih =>
    let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ H) E).symm
      |>.toContinuousLinearEquiv
    have hfd : ContDiffOn ℝ ∞
        (fun p : H × Y ↦ fderiv ℝ (fun z ↦ iteratedFDeriv ℝ k (fun w ↦ f w p.2) z) p.1)
        (U ×ˢ Set.univ) := by
      have hih : ContDiffOn ℝ ∞
          (Function.uncurry fun z y ↦ iteratedFDeriv ℝ k (fun w ↦ f w y) z) (U ×ˢ Set.univ) := by
        have hunc : (Function.uncurry fun z y ↦ iteratedFDeriv ℝ k (fun w ↦ f w y) z) =
            fun p : H × Y ↦ iteratedFDeriv ℝ k (fun z ↦ f z p.2) p.1 := by
          ext ⟨z, y⟩ m; rfl
        rw [hunc]
        exact ih
      exact ContDiffOn.fderiv_left (𝕜 := ℝ)
        (f := fun z y ↦ iteratedFDeriv ℝ k (fun w ↦ f w y) z) hU (n := ∞) (by simpa using hih)
    have heq : (fun p : H × Y ↦ iteratedFDeriv ℝ (k + 1) (fun z ↦ f z p.2) p.1) =
        fun p ↦ e (fderiv ℝ (fun z ↦ iteratedFDeriv ℝ k (fun w ↦ f w p.2) z) p.1) := by
      ext p m
      simp [e, iteratedFDeriv_succ_eq_comp_left]
    rw [heq]
    exact e.contDiff.comp_contDiffOn hfd

private theorem hasFTaylorSeriesUpToOn_iteratedFDeriv_of_isOpen {H E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set H} (hs : IsOpen s) {g : H → E} (hg : ContDiffOn ℝ ∞ g s) (k : ℕ) :
    HasFTaylorSeriesUpToOn (k : WithTop ℕ∞) g (fun x i ↦ iteratedFDeriv ℝ i g x) s := by
  have hft : HasFTaylorSeriesUpToOn (k : WithTop ℕ∞) g (ftaylorSeriesWithin ℝ g s) s :=
    (hg.of_le (by simp)).ftaylorSeriesWithin hs.uniqueDiffOn
  refine ⟨fun x hx ↦ ?_, fun i hi x hx ↦ ?_, fun i hi ↦ ?_⟩
  · simp [iteratedFDeriv_zero_apply]
  · have hgAt : ContDiffAt ℝ ∞ g x := (hg x hx).contDiffAt (hs.mem_nhds hx)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ i g) x :=
      hgAt.differentiableAt_iteratedFDeriv (ENat.natCast_lt_of_coe_top_le_withTop le_rfl i)
    have hfd : HasFDerivAt (iteratedFDeriv ℝ i g)
        ((iteratedFDeriv ℝ (i + 1) g x).curryLeft) x := by
      have := hdiff.hasFDerivAt
      rwa [fderiv_iteratedFDeriv] at this
    exact hfd.hasFDerivWithinAt
  · have hcont := hft.cont i hi
    refine hcont.congr fun x hx ↦ ?_
    exact (iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn
      (((hg x hx).contDiffAt (hs.mem_nhds hx)).of_le (by simp)) hx).symm

/-- Smoothness and iterated Fréchet differentiation under the integral sign when every order
`k : ℕ` admits a locally uniform integrable bound near `x₀`. -/
theorem contDiffAt_integral_of_dominated_iteratedFDeriv {H : Type*} {n : ℕ} {E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set H} {x₀ : H} {f : H → EuclideanSpace ℝ (Fin n) → E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hf_smooth : ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ Set.univ))
    (hbound : ∀ k : ℕ, ∃ V ∈ 𝓝 x₀, ∃ M : EuclideanSpace ℝ (Fin n) → ℝ,
      Integrable M volume ∧ ∀ x ∈ V, ∀ y, ‖iteratedFDeriv ℝ k (fun z ↦ f z y) x‖ ≤ M y) :
    ContDiffAt ℝ ∞ (fun x ↦ ∫ y, f x y) x₀ ∧
      ∀ k : ℕ,
        iteratedFDeriv ℝ k (fun x ↦ ∫ y, f x y) x₀ =
          ∫ y, iteratedFDeriv ℝ k (fun z ↦ f z y) x₀ := by
  choose V hV M hMint hMle using hbound
  have hkey : ∀ k : ℕ, ∃ W : Set H, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      HasFTaylorSeriesUpToOn (k : WithTop ℕ∞) (fun x ↦ ∫ y, f x y)
        (fun x i ↦ ∫ y, iteratedFDeriv ℝ i (fun z ↦ f z y) x) W := by
    intro k
    have hVopen : ∀ i : ℕ, ∃ W_i : Set H, W_i ⊆ V i ∧ IsOpen W_i ∧ x₀ ∈ W_i :=
      fun i ↦ _root_.mem_nhds_iff.mp (hV i)
    choose W_i hW_sub hW_open hxW using hVopen
    let W : Set H := U ∩ ⋂ i ∈ Finset.Iic k, W_i i
    have hW_isOpen : IsOpen W :=
      hU.inter (isOpen_biInter_finset fun i _ ↦ hW_open i)
    have hx₀W : x₀ ∈ W := ⟨hx₀, Set.mem_iInter₂.mpr fun i _ ↦ hxW i⟩
    have hWU : W ⊆ U := Set.inter_subset_left
    have hWV : ∀ i ≤ k, W ⊆ V i := fun i hi x hx ↦
      hW_sub i (Set.mem_iInter₂.mp hx.2 i (Finset.mem_Iic.mpr hi))
    have hmeas : ∀ x ∈ W, ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) →
        AEStronglyMeasurable (fun y ↦ iteratedFDeriv ℝ i (fun z ↦ f z y) x) volume := by
      intro x hx i _
      have hcont := (contDiffOn_iteratedFDeriv_left hU hf_smooth i).continuousOn
      exact (hcont.comp_continuous (continuous_const.prodMk continuous_id)
        fun y ↦ ⟨hWU hx, Set.mem_univ y⟩).aestronglyMeasurable
    have h_bd : ∀ᵐ y ∂volume, ∀ x ∈ W, ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) →
        ‖iteratedFDeriv ℝ i (fun z ↦ f z y) x‖ ≤ M i y := by
      refine Filter.Eventually.of_forall fun y x hx i hi ↦ ?_
      have hik : i ≤ k := by exact_mod_cast hi
      exact hMle i x (hWV i hik hx) y
    have h_int : ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) → Integrable (M i) volume :=
      fun i _ ↦ hMint i
    have h_diff : ∀ᵐ y ∂volume, HasFTaylorSeriesUpToOn (k : WithTop ℕ∞) (fun z ↦ f z y)
        (fun x i ↦ iteratedFDeriv ℝ i (fun z ↦ f z y) x) W := by
      refine Filter.Eventually.of_forall fun y ↦ ?_
      have hslice : ContDiffOn ℝ ∞ (fun z ↦ f z y) W :=
        hf_smooth.comp (contDiffOn_id.prodMk contDiffOn_const)
          fun z hz ↦ ⟨hWU hz, Set.mem_univ y⟩
      exact hasFTaylorSeriesUpToOn_iteratedFDeriv_of_isOpen hW_isOpen hslice k
    exact ⟨W, hW_isOpen, hx₀W, hWU,
      hasFTaylorSeriesUpToOn_integral_of_le_bound hW_isOpen hmeas h_bd h_int h_diff⟩
  have hsmooth : ContDiffAt ℝ ∞ (fun x ↦ ∫ y, f x y) x₀ := by
    rw [contDiffAt_infty]
    intro k
    rcases hkey k with ⟨W, hW_open, hx₀W, _, hseries⟩
    exact (hseries.contDiffOn x₀ hx₀W).contDiffAt (hW_open.mem_nhds hx₀W)
  refine ⟨hsmooth, fun k ↦ ?_⟩
  rcases hkey k with ⟨W, hW_open, hx₀W, _, hseries⟩
  have heq := hseries.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) le_rfl
    hW_open.uniqueDiffOn hx₀W
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hW_open.uniqueDiffOn (hsmooth.of_le (by simp))
    hx₀W] at heq
  exact heq.symm

private theorem continuousMultilinearMap_norm_le_sum_basis {m k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin m → ℝ) E) :
    ‖L‖ ≤ ∑ σ : Fin k → Fin m, ‖L (fun j ↦ Pi.single (σ j) (1 : ℝ))‖ := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hexpand : ∀ (r : ℕ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ Fin m → ℝ) E)
      (w : Fin r → Fin m → ℝ),
      ‖M w‖ ≤ (∑ σ : Fin r → Fin m, ‖M (fun j ↦ Pi.single (σ j) (1 : ℝ))‖) * ∏ j, ‖w j‖ := by
    intro r
    induction r with
    | zero =>
      intro M w
      simp
    | succ r ih =>
      intro M w
      have hw0 : w 0 = ∑ i : Fin m, (w 0 i) • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have hmap : M w = ∑ i : Fin m, (w 0 i) • M.curryLeft (Pi.single i (1 : ℝ)) (Fin.tail w) := by
        have h1 : M w = M.curryLeft (w 0) (Fin.tail w) := by
          simp [ContinuousMultilinearMap.curryLeft_apply]
        nth_rw 1 [hw0] at h1
        rw [h1, map_sum, sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_apply]
      rw [hmap]
      calc
        ‖∑ i : Fin m, (w 0 i) • M.curryLeft (Pi.single i (1 : ℝ)) (Fin.tail w)‖
            ≤ ∑ i : Fin m, ‖(w 0 i) • M.curryLeft (Pi.single i (1 : ℝ)) (Fin.tail w)‖ :=
              norm_sum_le _ _
        _ = ∑ i : Fin m, |w 0 i| * ‖M.curryLeft (Pi.single i (1 : ℝ)) (Fin.tail w)‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin m, ‖w 0‖ *
              ((∑ τ : Fin r → Fin m,
                ‖M.curryLeft (Pi.single i (1 : ℝ)) (fun j ↦ Pi.single (τ j) (1 : ℝ))‖) *
                ∏ j : Fin r, ‖Fin.tail w j‖) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hi : |w 0 i| ≤ ‖w 0‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm (w 0) i
              exact mul_le_mul hi (ih (M.curryLeft (Pi.single i 1)) (Fin.tail w))
                (norm_nonneg _) (norm_nonneg _)
        _ = (∑ i : Fin m, ∑ τ : Fin r → Fin m,
              ‖M (fun j : Fin (r + 1) ↦
                Pi.single (Fin.cons (α := fun _ ↦ Fin m) i τ j) (1 : ℝ))‖) *
              ∏ j : Fin (r + 1), ‖w j‖ := by
              have hpull : ∀ i : Fin m,
                  ‖w 0‖ * ((∑ τ : Fin r → Fin m,
                    ‖M.curryLeft (Pi.single i (1 : ℝ)) (fun j ↦ Pi.single (τ j) (1 : ℝ))‖) *
                    ∏ j : Fin r, ‖Fin.tail w j‖) =
                  (∑ τ : Fin r → Fin m,
                    ‖M (fun j : Fin (r + 1) ↦
                      Pi.single (Fin.cons (α := fun _ ↦ Fin m) i τ j) (1 : ℝ))‖) *
                    (‖w 0‖ * ∏ j : Fin r, ‖w j.succ‖) := by
                intro i
                have hcongr : ∀ τ : Fin r → Fin m,
                    M.curryLeft (Pi.single i (1 : ℝ)) (fun j ↦ Pi.single (τ j) (1 : ℝ)) =
                      M (fun j : Fin (r + 1) ↦
                        Pi.single (Fin.cons (α := fun _ ↦ Fin m) i τ j) (1 : ℝ)) := by
                  intro τ
                  rw [ContinuousMultilinearMap.curryLeft_apply]
                  congr 1
                  ext j l
                  refine Fin.cases ?_ ?_ j <;> simp
                simp_rw [hcongr]
                simp only [Fin.tail]
                ring
              simp_rw [hpull, ← Finset.sum_mul, Fin.prod_univ_succ]
        _ = (∑ σ : Fin (r + 1) → Fin m, ‖M (fun j ↦ Pi.single (σ j) (1 : ℝ))‖) *
              ∏ j : Fin (r + 1), ‖w j‖ := by
              congr 1
              rw [← Finset.sum_product']
              let e : (Fin m × (Fin r → Fin m)) ≃ (Fin (r + 1) → Fin m) :=
                { toFun := fun p ↦ Fin.cons (α := fun _ ↦ Fin m) p.1 p.2
                  invFun := fun σ ↦ (σ 0, Fin.tail σ)
                  left_inv := fun ⟨i, τ⟩ ↦ by
                    refine Prod.ext (by simp) ?_
                    ext j; simp [Fin.tail]
                  right_inv := fun σ ↦ by
                    ext j
                    refine Fin.cases ?_ ?_ j <;> simp [Fin.tail] }
              exact Fintype.sum_equiv e _ _ fun ⟨i, τ⟩ ↦ rfl
  exact hexpand k L v

/-- Multi-variable differentiation under the integral sign (Lemma A.1, Part 2): if every iterated
coordinate partial derivative admits a locally uniform integrable domination bound near `x₀`,
then `x ↦ ∫ y, f x y` is smooth at `x₀` and commutes with every iterated partial derivative and
every constant-coefficient partial differential operator. -/
theorem lemDiffIntAbsolute_part2 {m n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Fin m → ℝ)} {x₀ : Fin m → ℝ} {f : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) → E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hf_smooth : ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ Set.univ))
    (hbound : ∀ α : List (Fin m), ∃ V ∈ 𝓝 x₀, ∃ M : EuclideanSpace ℝ (Fin n) → ℝ,
      Integrable M volume ∧ ∀ x ∈ V, ∀ y, ‖iteratedPartial α (fun z ↦ f z y) x‖ ≤ M y) :
    ContDiffAt ℝ ∞ (fun x ↦ ∫ y, f x y) x₀ ∧
      (∀ α : List (Fin m),
        iteratedPartial α (fun x ↦ ∫ y, f x y) x₀ =
          ∫ y, iteratedPartial α (fun z ↦ f z y) x₀) ∧
      (∀ D : ConstCoeffDiffOp m,
        applyConstCoeffDiffOp D (fun x ↦ ∫ y, f x y) x₀ =
          ∫ y, applyConstCoeffDiffOp D (fun z ↦ f z y) x₀) := by
  choose V hV M hMint hMle using hbound
  have hFDeriv_bound : ∀ k : ℕ, ∃ W ∈ 𝓝 x₀, ∃ B : EuclideanSpace ℝ (Fin n) → ℝ,
      Integrable B volume ∧ ∀ x ∈ W, ∀ y, ‖iteratedFDeriv ℝ k (fun z ↦ f z y) x‖ ≤ B y := by
    intro k
    have hsum_int : Integrable (fun y ↦ ∑ σ : Fin k → Fin m, M (List.ofFn σ) y) volume := by
      classical
      have haux : ∀ s : Finset (Fin k → Fin m),
          Integrable (fun y ↦ ∑ σ ∈ s, M (List.ofFn σ) y) volume := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simpa [Finset.sum_insert ha, Pi.add_def] using (hMint (List.ofFn a)).add ih
      exact haux Finset.univ
    refine ⟨U ∩ ⋂ σ : Fin k → Fin m, V (List.ofFn σ),
      Filter.inter_mem (hU.mem_nhds hx₀) (Filter.iInter_mem.mpr fun σ ↦ hV (List.ofFn σ)),
      fun y ↦ ∑ σ : Fin k → Fin m, M (List.ofFn σ) y, hsum_int, ?_⟩
    intro x hx y
    have hslice : ContDiffAt ℝ k (fun z ↦ f z y) x := by
      have hcd : ContDiffOn ℝ ∞ (fun z ↦ f z y) U :=
        hf_smooth.comp (contDiffOn_id.prodMk contDiffOn_const) fun z hz ↦ ⟨hz, Set.mem_univ y⟩
      exact ((hcd x hx.1).contDiffAt (hU.mem_nhds hx.1)).of_le (by simp)
    refine (continuousMultilinearMap_norm_le_sum_basis _).trans ?_
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    have hget : iteratedFDeriv ℝ k (fun z ↦ f z y) x (fun j ↦ Pi.single (σ j) (1 : ℝ)) =
        iteratedPartial (List.ofFn σ) (fun z ↦ f z y) x := by
      rw [iteratedPartial, List.map_ofFn]
      exact (iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_of_contDiffAt hslice).symm
    rw [hget]
    exact hMle (List.ofFn σ) x (Set.mem_iInter.mp hx.2 σ) y
  obtain ⟨hsmooth, hiter⟩ :=
    contDiffAt_integral_of_dominated_iteratedFDeriv hU hx₀ hf_smooth hFDeriv_bound
  have hiter_int : ∀ k : ℕ, Integrable (fun y ↦ iteratedFDeriv ℝ k (fun z ↦ f z y) x₀) volume := by
    intro k
    rcases hFDeriv_bound k with ⟨W, hW, B, hBint, hBle⟩
    have hmeas : AEStronglyMeasurable
        (fun y ↦ iteratedFDeriv ℝ k (fun z ↦ f z y) x₀) volume :=
      ((contDiffOn_iteratedFDeriv_left hU hf_smooth k).continuousOn.comp_continuous
        (continuous_const.prodMk continuous_id) fun y ↦ ⟨hx₀, Set.mem_univ y⟩).aestronglyMeasurable
    exact hBint.mono' hmeas (Filter.Eventually.of_forall fun y ↦ hBle x₀ (mem_of_mem_nhds hW) y)
  have hpartial : ∀ α : List (Fin m),
      iteratedPartial α (fun x ↦ ∫ y, f x y) x₀ =
        ∫ y, iteratedPartial α (fun z ↦ f z y) x₀ := by
    intro α
    rw [iteratedPartial_eq_iteratedFDeriv (hsmooth.of_le (by simp)), hiter α.length]
    rw [ContinuousMultilinearMap.integral_apply (hiter_int α.length)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hslice : ContDiffAt ℝ α.length (fun z ↦ f z y) x₀ := by
      have hcd : ContDiffOn ℝ ∞ (fun z ↦ f z y) U :=
        hf_smooth.comp (contDiffOn_id.prodMk contDiffOn_const) fun z hz ↦ ⟨hz, Set.mem_univ y⟩
      exact ((hcd x₀ hx₀).contDiffAt (hU.mem_nhds hx₀)).of_le (by simp)
    exact (iteratedPartial_eq_iteratedFDeriv hslice).symm
  have hpartial_int : ∀ α : List (Fin m),
      Integrable (fun y ↦ iteratedPartial α (fun z ↦ f z y) x₀) volume := by
    intro α
    have heq : (fun y ↦ iteratedPartial α (fun z ↦ f z y) x₀) =
        fun y ↦ iteratedFDeriv ℝ α.length (fun z ↦ f z y) x₀
          (fun k ↦ Pi.single (α.get k) (1 : ℝ)) := by
      ext y
      have hslice : ContDiffAt ℝ α.length (fun z ↦ f z y) x₀ := by
        have hcd : ContDiffOn ℝ ∞ (fun z ↦ f z y) U :=
          hf_smooth.comp (contDiffOn_id.prodMk contDiffOn_const) fun z hz ↦ ⟨hz, Set.mem_univ y⟩
        exact ((hcd x₀ hx₀).contDiffAt (hU.mem_nhds hx₀)).of_le (by simp)
      exact iteratedPartial_eq_iteratedFDeriv hslice
    rw [heq]
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.length ↦ Fin m → ℝ) E
      (fun k ↦ Pi.single (α.get k) (1 : ℝ))
    exact ev.integrable_comp (hiter_int α.length)
  refine ⟨hsmooth, hpartial, fun D ↦ ?_⟩
  induction D with
  | nil => simp
  | cons p D ih =>
    rcases p with ⟨c, α⟩
    have hsmul_int : ∀ (a : ℝ) (β : List (Fin m)),
        Integrable (fun y ↦ a • iteratedPartial β (fun z ↦ f z y) x₀) volume := fun a β ↦
      (hpartial_int β).smul a
    have hD_int : Integrable (fun y ↦ applyConstCoeffDiffOp D (fun z ↦ f z y) x₀) volume := by
      clear ih
      induction D with
      | nil => simp
      | cons q D' ihD =>
        rcases q with ⟨c', β⟩
        have hadd := (hsmul_int c' β).add ihD
        simpa [applyConstCoeffDiffOp_cons, Pi.add_def] using hadd
    simp only [applyConstCoeffDiffOp_cons, hpartial α, ih]
    rw [integral_add (hsmul_int c α) hD_int, integral_smul]

/-- Variant of `lemDiffIntAbsolute_part2` taking the domination hypothesis over all
constant-coefficient partial differential operators `D`, matching the statement of Lemma A.1(2). -/
theorem lemDiffIntAbsolute_part2_of_diffOp {m n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Fin m → ℝ)} {x₀ : Fin m → ℝ} {f : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) → E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hf_smooth : ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ Set.univ))
    (hbound : ∀ D : ConstCoeffDiffOp m, ∃ V ∈ 𝓝 x₀, ∃ M : EuclideanSpace ℝ (Fin n) → ℝ,
      Integrable M volume ∧ ∀ x ∈ V, ∀ y, ‖applyConstCoeffDiffOp D (fun z ↦ f z y) x‖ ≤ M y) :
    ContDiffAt ℝ ∞ (fun x ↦ ∫ y, f x y) x₀ ∧
      ∀ D : ConstCoeffDiffOp m,
        applyConstCoeffDiffOp D (fun x ↦ ∫ y, f x y) x₀ =
          ∫ y, applyConstCoeffDiffOp D (fun z ↦ f z y) x₀ := by
  have hα : ∀ α : List (Fin m), ∃ V ∈ 𝓝 x₀, ∃ M : EuclideanSpace ℝ (Fin n) → ℝ,
      Integrable M volume ∧ ∀ x ∈ V, ∀ y, ‖iteratedPartial α (fun z ↦ f z y) x‖ ≤ M y := by
    intro α
    rcases hbound [(1, α)] with ⟨V, hV, M, hMint, hMle⟩
    exact ⟨V, hV, M, hMint, fun x hx y ↦ by simpa using hMle x hx y⟩
  have h := lemDiffIntAbsolute_part2 hU hx₀ hf_smooth hα
  exact ⟨h.1, h.2.2⟩

/-! ### Part 3: Positive-definite matrix families and Gaussian integrals -/

private theorem inner_toEuclideanLin_eq_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ⟪u, M.toEuclideanLin u⟫_ℝ = ∑ i : Fin n, ∑ j : Fin n, M i j * (u i * u j) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, WithLp.ofLp_toLp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem inner_toEuclideanLin_eq_dotProduct_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ⟪u, M.toEuclideanLin u⟫_ℝ = star u.ofLp ⬝ᵥ (M.mulVec u.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm]

/-- A continuous family of symmetric matrices that is positive definite at `x₀` stays uniformly
coercive (and positive definite) on a compact closed ball around `x₀`. -/
theorem exists_pos_coercive_compact_nhds {m n : ℕ}
    {A : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x₀ : Fin m → ℝ}
    (hA_symm : ∀ x, (A x).IsSymm)
    (hA_cont : ∀ i j, Continuous fun x ↦ A x i j)
    (hx₀ : (A x₀).PosDef) :
    ∃ r > 0, ∃ ε > 0,
      Metric.closedBall x₀ r ⊆ {x | (A x).PosDef} ∧
      ∀ x ∈ Metric.closedBall x₀ r, ∀ u : EuclideanSpace ℝ (Fin n),
        ε * ‖u‖ ^ 2 ≤ ⟪u, (A x).toEuclideanLin u⟫_ℝ := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, one_pos, 1, one_pos, fun x _ ↦ ?_, fun x _ u ↦ ?_⟩
    · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
      · simpa [Matrix.IsHermitian, Matrix.IsSymm] using hA_symm x
      · exact False.elim (hv (Subsingleton.elim _ _))
    · have hu : u = 0 := Subsingleton.elim _ _
      simp [hu]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
    have hS_compact : IsCompact S := isCompact_sphere 0 1
    have hS_nonempty : S.Nonempty := by
      refine ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ (1 : ℝ), ?_⟩
      simp [S]
    let Φ : (Fin m → ℝ) × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun p ↦ ⟪p.2, (A p.1).toEuclideanLin p.2⟫_ℝ
    have hΦ_cont : Continuous Φ := by
      have heq : Φ = fun p ↦ ∑ i : Fin n, ∑ j : Fin n, A p.1 i j * (p.2 i * p.2 j) := by
        ext p; exact inner_toEuclideanLin_eq_sum (A p.1) p.2
      rw [heq]
      have hsum : ∀ (s : Finset (Fin n))
          (g : Fin n → (Fin m → ℝ) × EuclideanSpace ℝ (Fin n) → ℝ),
          (∀ i ∈ s, Continuous (g i)) → Continuous (fun p ↦ ∑ i ∈ s, g i p) := by
        intro s g hg
        classical
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          have hadd : Continuous (fun p ↦ g a p + ∑ i ∈ s, g i p) :=
            (hg a (Finset.mem_insert_self a s)).add
              (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
          simpa [Finset.sum_insert ha] using hadd
      refine hsum Finset.univ _ fun i _ ↦ hsum Finset.univ _ fun j _ ↦ ?_
      exact ((hA_cont i j).comp continuous_fst).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd))
    have hΦ_pos : ∀ u ∈ S, 0 < Φ (x₀, u) := by
      intro u hu
      have hu_ne : u ≠ 0 := by
        intro h0
        simp [S, h0] at hu
      have hofLp_ne : u.ofLp ≠ 0 := fun h ↦ hu_ne (WithLp.ofLp_injective 2 (by simpa using h))
      simpa [Φ, inner_toEuclideanLin_eq_dotProduct_mulVec] using hx₀.dotProduct_mulVec_pos hofLp_ne
    have hΦ₀_cont : ContinuousOn (fun u ↦ Φ (x₀, u)) S :=
      (hΦ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := hS_compact.exists_isMinOn hS_nonempty hΦ₀_cont
    set ε : ℝ := Φ (x₀, u₀) / 2
    have hε_pos : 0 < ε := half_pos (hΦ_pos u₀ hu₀S)
    have hopen_pre : IsOpen (Φ ⁻¹' Set.Ioi ε) := isOpen_Ioi.preimage hΦ_cont
    have hsub_pre : ({x₀} : Set (Fin m → ℝ)) ×ˢ S ⊆ Φ ⁻¹' Set.Ioi ε := by
      rintro ⟨x, u⟩ ⟨hx, hu⟩
      dsimp only at hx hu
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      have hle : Φ (x₀, u₀) ≤ Φ (x₀, u) := hu₀_min hu
      have hpos : 0 < Φ (x₀, u₀) := hΦ_pos u₀ hu₀S
      change ε < Φ (x₀, u)
      dsimp only [ε]
      linarith
    have hmem : Φ ⁻¹' Set.Ioi ε ∈ 𝓝ˢ (({x₀} : Set (Fin m → ℝ)) ×ˢ S) :=
      hopen_pre.mem_nhdsSet.mpr hsub_pre
    rw [isCompact_singleton.nhdsSet_prod_eq hS_compact, nhdsSet_singleton,
      Filter.mem_prod_iff] at hmem
    rcases hmem with ⟨V, hV, W, hW, hVW⟩
    have hVS : V ×ˢ S ⊆ Φ ⁻¹' Set.Ioi ε :=
      (Set.prod_mono_right (subset_of_mem_nhdsSet hW)).trans hVW
    rcases Metric.mem_nhds_iff.mp hV with ⟨δ, hδ_pos, hδ_sub⟩
    have hcoerc : ∀ x ∈ Metric.closedBall x₀ (δ / 2), ∀ u : EuclideanSpace ℝ (Fin n),
        ε * ‖u‖ ^ 2 ≤ Φ (x, u) := by
      intro x hx u
      by_cases hu : u = 0
      · simp [hu, Φ]
      · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
        let v : EuclideanSpace ℝ (Fin n) := (‖u‖⁻¹) • u
        have hvS : v ∈ S := by simp [S, v, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
        have hε_lt : ε < Φ (x, v) :=
          hVS ⟨hδ_sub (Metric.closedBall_subset_ball (by linarith) hx), hvS⟩
        have hscale : Φ (x, v) = (‖u‖ ^ 2)⁻¹ * Φ (x, u) := by
          simp only [Φ, v, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          ring
        rw [hscale] at hε_lt
        have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hnorm_pos
        have hmul := (mul_lt_mul_iff_right₀ hsq_pos).mpr hε_lt
        rw [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul] at hmul
        linarith
    refine ⟨δ / 2, half_pos hδ_pos, ε, hε_pos, fun x hx ↦ ?_, hcoerc⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · simpa [Matrix.IsHermitian, Matrix.IsSymm] using hA_symm x
    · let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
      have hu_ne : u ≠ 0 := fun h ↦ hv (by simpa [u] using congrArg WithLp.ofLp h)
      have hpos : 0 < ε * ‖u‖ ^ 2 := mul_pos hε_pos (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))
      have hle := hcoerc x hx u
      have heq : ⟪u, (A x).toEuclideanLin u⟫_ℝ = star v ⬝ᵥ (A x).mulVec v := by
        simpa [u] using inner_toEuclideanLin_eq_dotProduct_mulVec (A x) u
      linarith

/-- The positive-definite locus of a continuous family of symmetric matrices is open. -/
theorem isOpen_posDef_preimage {m n : ℕ} {A : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hA_symm : ∀ x, (A x).IsSymm)
    (hA_cont : ∀ i j, Continuous fun x ↦ A x i j) :
    IsOpen {x | (A x).PosDef} := by
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  obtain ⟨r, hr, _, _, hsub, _⟩ := exists_pos_coercive_compact_nhds hA_symm hA_cont hx₀
  exact Filter.mem_of_superset (Metric.closedBall_mem_nhds x₀ hr) hsub

/-- Polynomial-Gaussian integrability on `EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_norm_pow_mul_exp_neg_sq {n : ℕ} (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ N * Real.exp (-ε * ‖u‖ ^ 2)) volume := by
  let g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ :=
    SchwartzMap.gaussian (b := (ε : ℂ)) (by simpa using hε)
  have hint := g.integrable_pow_mul N (μ := volume)
  refine hint.congr (Filter.Eventually.of_forall fun u ↦ ?_)
  have hval : ‖g u‖ = Real.exp (-ε * ‖u‖ ^ 2) := by
    rw [SchwartzMap.gaussian_apply]
    have harg : (-(ε : ℂ) * (‖u‖ : ℂ) ^ 2) = ((-ε * ‖u‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal]
  dsimp only
  rw [hval]

/-- Multivariate Gaussian integral identity for a positive-definite real symmetric matrix `M`:
`∫ u, exp (-(1/2) ⟪u, M u⟫) = (2π)^(n/2) (det M)^(-1/2)`. -/
theorem integral_exp_neg_half_quadForm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∫ u : EuclideanSpace ℝ (Fin n),
      Real.exp (-(1 / 2 : ℝ) * ⟪u, M.toEuclideanLin u⟫_ℝ) =
      (2 * Real.pi) ^ ((n : ℝ) / 2) * M.det ^ (-(1 / 2 : ℝ)) := by
  have hS : M⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hM
  have hdet_pos : 0 < M.det := hM.det_pos
  have hdet_unit : IsUnit M.det := hdet_pos.ne'.isUnit
  have hinv_inv : (M⁻¹)⁻¹ = M := Matrix.nonsing_inv_nonsing_inv M hdet_unit
  have hdet_inv : (M⁻¹).det = M.det⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hprob :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS (0 : EuclideanSpace ℝ (Fin n))
  have hlint : ∫⁻ u : EuclideanSpace ℝ (Fin n),
      TauCeti.Probability.multivariateGaussianPDF 0 M⁻¹ u ∂volume = 1 := by
    have h1 :
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) M⁻¹) Set.univ = 1 :=
      measure_univ
    rw [hprob, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1
  have hpdf_int : Integrable (TauCeti.Probability.multivariateGaussianPDFReal 0 M⁻¹) volume := by
    refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 M⁻¹).aestronglyMeasurable,
      ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun u ↦ ‖TauCeti.Probability.multivariateGaussianPDFReal 0 M⁻¹ u‖ₑ) =
        TauCeti.Probability.multivariateGaussianPDF 0 M⁻¹ := by
      ext u
      rw [TauCeti.Probability.multivariateGaussianPDF_def,
        Real.eNorm_eq_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 M⁻¹ u)]
    rw [heq, hlint]
    exact ENNReal.one_lt_top
  have hpdf_integral_one :
      ∫ u : EuclideanSpace ℝ (Fin n),
        TauCeti.Probability.multivariateGaussianPDFReal 0 M⁻¹ u = 1 := by
    have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hpdf_int
      (Filter.Eventually.of_forall fun u ↦
        TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 M⁻¹ u)
    have heq :
        (fun u ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 M⁻¹ u)) =
        TauCeti.Probability.multivariateGaussianPDF 0 M⁻¹ := by
      ext u; simp [TauCeti.Probability.multivariateGaussianPDF_def]
    rw [heq, hlint] at hof
    exact ENNReal.ofReal_eq_one.mp hof
  have hpdf_rw : (fun u : EuclideanSpace ℝ (Fin n) ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 M⁻¹ u) =
      fun u ↦ ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (M⁻¹).det ^ (-(1 : ℝ) / 2)) *
        Real.exp (-(1 / 2 : ℝ) * ⟪u, M.toEuclideanLin u⟫_ℝ) := by
    ext u
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [Fintype.card_fin, sub_zero, hinv_inv]
    congr 2
    ring
  rw [hpdf_rw, integral_const_mul] at hpdf_integral_one
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hdet_rpow : (M⁻¹).det ^ (-(1 : ℝ) / 2) = M.det ^ ((1 : ℝ) / 2) := by
    rw [hdet_inv, Real.inv_rpow hdet_pos.le, ← Real.rpow_neg hdet_pos.le]
    congr 1
    ring
  rw [hdet_rpow] at hpdf_integral_one
  have hc_mul : ((2 * Real.pi) ^ ((n : ℝ) / 2) * M.det ^ (-(1 / 2 : ℝ))) *
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) * M.det ^ ((1 : ℝ) / 2)) = 1 := by
    have hz1 : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
    have hz2 : -(1 / 2 : ℝ) + (1 : ℝ) / 2 = 0 := by ring
    calc
      ((2 * Real.pi) ^ ((n : ℝ) / 2) * M.det ^ (-(1 / 2 : ℝ))) *
          ((2 * Real.pi) ^ (-(n : ℝ) / 2) * M.det ^ ((1 : ℝ) / 2))
          = ((2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2)) *
              (M.det ^ (-(1 / 2 : ℝ)) * M.det ^ ((1 : ℝ) / 2)) := by ring
      _ = (2 * Real.pi) ^ ((n : ℝ) / 2 + -(n : ℝ) / 2) *
            M.det ^ (-(1 / 2 : ℝ) + (1 : ℝ) / 2) := by
            rw [← Real.rpow_add h2pi_pos, ← Real.rpow_add hdet_pos]
      _ = 1 := by rw [hz1, hz2, Real.rpow_zero, Real.rpow_zero, mul_one]
  have hres := congrArg (((2 * Real.pi) ^ ((n : ℝ) / 2) * M.det ^ (-(1 / 2 : ℝ))) * ·)
    hpdf_integral_one
  rw [← mul_assoc, hc_mul, one_mul, mul_one] at hres
  exact hres

/-! ### Part 4: Lemma A.2 (`LemExponentIsGood`), bilinear specialization, and counterexample -/

private def SmoothPolyBound {m n : ℕ}
    (p : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry p) ∧
    ∀ (β : List (Fin m)) (K : Set (Fin m → ℝ)), IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ x ∈ K, ∀ u,
        |iteratedPartial β (fun z ↦ p z u) x| ≤ C * (1 + ‖u‖ ^ N)

private theorem pow_le_one_add_pow {r : ℝ} (hr : 0 ≤ r) {a b : ℕ} (hab : a ≤ b) :
    r ^ a ≤ 1 + r ^ b := by
  rcases le_total r 1 with h1 | h1
  · exact (pow_le_one₀ hr h1).trans (le_add_of_nonneg_right (pow_nonneg hr b))
  · exact (pow_le_pow_right₀ h1 hab).trans (le_add_of_nonneg_left zero_le_one)

private theorem smoothPolyBound_const {m n : ℕ} (c : ℝ) :
    SmoothPolyBound (fun (_ : Fin m → ℝ) (_ : EuclideanSpace ℝ (Fin n)) ↦ c) := by
  refine ⟨contDiff_const, fun β _ _ ↦ ?_⟩
  cases β with
  | nil =>
    refine ⟨|c|, abs_nonneg c, 0, fun _ _ _ ↦ ?_⟩
    simp
    linarith [abs_nonneg c]
  | cons i is =>
    refine ⟨0, le_rfl, 0, fun x _ _ ↦ ?_⟩
    have hzero : iteratedPartial (i :: is) (fun _ : Fin m → ℝ ↦ c) x = 0 := by
      simpa [iteratedPartial] using congrFun
        (TauCeti.iteratedFDerivAlong_cons_const (𝕜 := ℝ) (Pi.single i (1 : ℝ))
          (is.map fun j ↦ Pi.single j (1 : ℝ)) c) x
    simp [hzero]

private theorem abs_add_poly_bound {a b C₁ C₂ r : ℝ} {N₁ N₂ : ℕ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hr : 0 ≤ r)
    (ha : |a| ≤ C₁ * (1 + r ^ N₁)) (hb : |b| ≤ C₂ * (1 + r ^ N₂)) :
    |a + b| ≤ 2 * (C₁ + C₂) * (1 + r ^ max N₁ N₂) := by
  have h1 : 1 + r ^ N₁ ≤ 2 * (1 + r ^ max N₁ N₂) := by
    have := pow_le_one_add_pow hr (le_max_left N₁ N₂)
    linarith [pow_nonneg hr (max N₁ N₂)]
  have h2 : 1 + r ^ N₂ ≤ 2 * (1 + r ^ max N₁ N₂) := by
    have := pow_le_one_add_pow hr (le_max_right N₁ N₂)
    linarith [pow_nonneg hr (max N₁ N₂)]
  calc
    |a + b| ≤ |a| + |b| := abs_add_le _ _
    _ ≤ C₁ * (1 + r ^ N₁) + C₂ * (1 + r ^ N₂) := add_le_add ha hb
    _ ≤ C₁ * (2 * (1 + r ^ max N₁ N₂)) + C₂ * (2 * (1 + r ^ max N₁ N₂)) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hC₁) (mul_le_mul_of_nonneg_left h2 hC₂)
    _ = 2 * (C₁ + C₂) * (1 + r ^ max N₁ N₂) := by ring

private theorem smoothPolyBound_add {m n : ℕ}
    {p q : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : SmoothPolyBound p) (hq : SmoothPolyBound q) :
    SmoothPolyBound (fun x u ↦ p x u + q x u) := by
  refine ⟨hp.1.add hq.1, fun β K hK ↦ ?_⟩
  obtain ⟨C₁, hC₁, N₁, h1⟩ := hp.2 β K hK
  obtain ⟨C₂, hC₂, N₂, h2⟩ := hq.2 β K hK
  refine ⟨2 * (C₁ + C₂), by positivity, max N₁ N₂, fun x hx u ↦ ?_⟩
  have hpu : ContDiff ℝ ∞ (fun z ↦ p z u) := hp.1.comp (contDiff_id.prodMk contDiff_const)
  have hqu : ContDiff ℝ ∞ (fun z ↦ q z u) := hq.1.comp (contDiff_id.prodMk contDiff_const)
  have hadd : iteratedPartial β (fun z ↦ p z u + q z u) x =
      iteratedPartial β (fun z ↦ p z u) x + iteratedPartial β (fun z ↦ q z u) x := by
    have hfun : (fun z ↦ p z u + q z u) = (fun z ↦ p z u) + (fun z ↦ q z u) := rfl
    rw [hfun]
    simpa [iteratedPartial] using congrFun
      (TauCeti.iteratedFDerivAlong_add hpu hqu (β.map fun j ↦ Pi.single j (1 : ℝ)) (by simp)) x
  rw [hadd]
  exact abs_add_poly_bound hC₁ hC₂ (norm_nonneg u) (h1 x hx u) (h2 x hx u)

private theorem smoothPolyBound_partial {m n : ℕ} (i : Fin m)
    {p : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ} (hp : SmoothPolyBound p) :
    SmoothPolyBound (fun x u ↦ iteratedPartial [i] (fun z ↦ p z u) x) := by
  have hcd : ContDiff ℝ ∞ (fun q : (Fin m → ℝ) × EuclideanSpace ℝ (Fin n) ↦
      iteratedPartial [i] (fun z ↦ p z q.2) q.1) := by
    have hfd : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z ↦ p z q.2) q.1) (Set.univ ×ˢ Set.univ) :=
      ContDiffOn.fderiv_left (𝕜 := ℝ) (f := p) isOpen_univ (n := ∞)
        (by simpa [Set.univ_prod_univ] using hp.1.contDiffOn)
    have hfd' : ContDiff ℝ ∞ (fun q : (Fin m → ℝ) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z ↦ p z q.2) q.1) := by
      simpa [Set.univ_prod_univ, contDiffOn_univ] using hfd
    have hev := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp hfd'
    simpa [Function.comp_def, iteratedPartial_cons, iteratedPartial_nil_def] using hev
  refine ⟨hcd, fun β K hK ↦ ?_⟩
  obtain ⟨C, hC, N, hle⟩ := hp.2 (β ++ [i]) K hK
  refine ⟨C, hC, N, fun x hx u ↦ ?_⟩
  rw [show iteratedPartial β (fun z ↦ iteratedPartial [i] (fun w ↦ p w u) z) x =
      iteratedPartial (β ++ [i]) (fun w ↦ p w u) x by rw [iteratedPartial_append]]
  exact hle x hx u

private theorem smoothPolyBound_mul_aux {m n : ℕ} (β : List (Fin m)) :
    ∀ {p q : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ},
      SmoothPolyBound p → SmoothPolyBound q →
      ∀ (K : Set (Fin m → ℝ)), IsCompact K →
        ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ x ∈ K, ∀ u,
          |iteratedPartial β (fun z ↦ p z u * q z u) x| ≤ C * (1 + ‖u‖ ^ N) := by
  induction β with
  | nil =>
    intro p q hp hq K hK
    obtain ⟨C₁, hC₁, N₁, h1⟩ := hp.2 [] K hK
    obtain ⟨C₂, hC₂, N₂, h2⟩ := hq.2 [] K hK
    refine ⟨4 * C₁ * C₂, by positivity, N₁ + N₂, fun x hx u ↦ ?_⟩
    have hprod : (1 + ‖u‖ ^ N₁) * (1 + ‖u‖ ^ N₂) ≤ 4 * (1 + ‖u‖ ^ (N₁ + N₂)) := by
      have ha := pow_le_one_add_pow (norm_nonneg u) (Nat.le_add_right N₁ N₂)
      have hb := pow_le_one_add_pow (norm_nonneg u) (Nat.le_add_left N₂ N₁)
      have hsq : ‖u‖ ^ N₁ * ‖u‖ ^ N₂ = ‖u‖ ^ (N₁ + N₂) := (pow_add _ _ _).symm
      nlinarith [pow_nonneg (norm_nonneg u) (N₁ + N₂)]
    calc
      |iteratedPartial [] (fun z ↦ p z u * q z u) x|
          = |p x u| * |q x u| := by simp [abs_mul]
      _ ≤ (C₁ * (1 + ‖u‖ ^ N₁)) * (C₂ * (1 + ‖u‖ ^ N₂)) :=
            mul_le_mul (by simpa using h1 x hx u) (by simpa using h2 x hx u)
              (abs_nonneg _) (by positivity)
      _ = C₁ * C₂ * ((1 + ‖u‖ ^ N₁) * (1 + ‖u‖ ^ N₂)) := by ring
      _ ≤ C₁ * C₂ * (4 * (1 + ‖u‖ ^ (N₁ + N₂))) :=
            mul_le_mul_of_nonneg_left hprod (mul_nonneg hC₁ hC₂)
      _ = 4 * C₁ * C₂ * (1 + ‖u‖ ^ (N₁ + N₂)) := by ring
  | cons i is ih =>
    intro p q hp hq K hK
    have hp' := smoothPolyBound_partial i hp
    have hq' := smoothPolyBound_partial i hq
    obtain ⟨C₁, hC₁, N₁, h1⟩ := ih hp' hq K hK
    obtain ⟨C₂, hC₂, N₂, h2⟩ := ih hp hq' K hK
    refine ⟨2 * (C₁ + C₂), by positivity, max N₁ N₂, fun x hx u ↦ ?_⟩
    have hpu : ContDiff ℝ ∞ (fun z ↦ p z u) := hp.1.comp (contDiff_id.prodMk contDiff_const)
    have hqu : ContDiff ℝ ∞ (fun z ↦ q z u) := hq.1.comp (contDiff_id.prodMk contDiff_const)
    have hmul_cd : ContDiff ℝ ∞ (fun z ↦ p z u * q z u) := hpu.mul hqu
    have hperm : ((i :: is).map fun j ↦ Pi.single j (1 : ℝ)).Perm
        ((is ++ [i]).map fun j ↦ Pi.single j (1 : ℝ)) :=
      (List.perm_append_singleton i is).symm.map _
    have hstep1 : iteratedPartial (i :: is) (fun z ↦ p z u * q z u) x =
        iteratedPartial is (fun z ↦ iteratedPartial [i] (fun w ↦ p w u * q w u) z) x := by
      have hcomm := congrFun (hperm.iteratedFDerivAlong_eq hmul_cd (by simp)) x
      change iteratedPartial (i :: is) (fun z ↦ p z u * q z u) x =
        iteratedPartial (is ++ [i]) (fun z ↦ p z u * q z u) x at hcomm
      rwa [iteratedPartial_append] at hcomm
    have hleib : (fun z ↦ iteratedPartial [i] (fun w ↦ p w u * q w u) z) =
        fun z ↦ iteratedPartial [i] (fun w ↦ p w u) z * q z u +
          p z u * iteratedPartial [i] (fun w ↦ q w u) z := by
      ext z
      have hprod := ((hpu.differentiable (by simp) z).hasFDerivAt.mul
        (hqu.differentiable (by simp) z).hasFDerivAt).fderiv
      have hmul_fun : (fun w ↦ p w u * q w u) = (fun w ↦ p w u) * (fun w ↦ q w u) := rfl
      rw [iteratedPartial_cons, iteratedPartial_nil_def, iteratedPartial_cons,
        iteratedPartial_nil_def, iteratedPartial_cons, iteratedPartial_nil_def, hmul_fun, hprod]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hstep1, hleib]
    have ht1 : ContDiff ℝ ∞ (fun z ↦ iteratedPartial [i] (fun w ↦ p w u) z * q z u) :=
      (hp'.1.comp (contDiff_id.prodMk contDiff_const)).mul hqu
    have ht2 : ContDiff ℝ ∞ (fun z ↦ p z u * iteratedPartial [i] (fun w ↦ q w u) z) :=
      hpu.mul (hq'.1.comp (contDiff_id.prodMk contDiff_const))
    have hadd : iteratedPartial is
        (fun z ↦ iteratedPartial [i] (fun w ↦ p w u) z * q z u +
          p z u * iteratedPartial [i] (fun w ↦ q w u) z) x =
        iteratedPartial is (fun z ↦ iteratedPartial [i] (fun w ↦ p w u) z * q z u) x +
          iteratedPartial is (fun z ↦ p z u * iteratedPartial [i] (fun w ↦ q w u) z) x := by
      have hfun : (fun z ↦ iteratedPartial [i] (fun w ↦ p w u) z * q z u +
          p z u * iteratedPartial [i] (fun w ↦ q w u) z) =
          (fun z ↦ iteratedPartial [i] (fun w ↦ p w u) z * q z u) +
          (fun z ↦ p z u * iteratedPartial [i] (fun w ↦ q w u) z) := rfl
      rw [hfun]
      simpa [iteratedPartial] using congrFun
        (TauCeti.iteratedFDerivAlong_add ht1 ht2 (is.map fun j ↦ Pi.single j (1 : ℝ)) (by simp)) x
    rw [hadd]
    exact abs_add_poly_bound hC₁ hC₂ (norm_nonneg u) (h1 x hx u) (h2 x hx u)

private theorem smoothPolyBound_mul {m n : ℕ}
    {p q : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : SmoothPolyBound p) (hq : SmoothPolyBound q) :
    SmoothPolyBound (fun x u ↦ p x u * q x u) :=
  ⟨hp.1.mul hq.1, fun β K hK ↦ smoothPolyBound_mul_aux β hp hq K hK⟩

private theorem smoothPolyBound_finset_sum {ι : Type*} {m n : ℕ} (s : Finset ι)
    {p : ι → (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : ∀ i ∈ s, SmoothPolyBound (p i)) :
    SmoothPolyBound (fun x u ↦ ∑ i ∈ s, p i x u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smoothPolyBound_const (m := m) (n := n) 0
  | insert a s ha ih =>
    have h1 := hp a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using smoothPolyBound_add h1 h2

private theorem smoothPolyBound_quadForm {m n : ℕ}
    {A : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hA_smooth : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j) :
    SmoothPolyBound (fun x (u : EuclideanSpace ℝ (Fin n)) ↦
      -(1 / 2 : ℝ) * ⟪u, (A x).toEuclideanLin u⟫_ℝ) := by
  have heq : (fun x (u : EuclideanSpace ℝ (Fin n)) ↦ -(1 / 2 : ℝ) * ⟪u, (A x).toEuclideanLin u⟫_ℝ) =
      fun x u ↦ ∑ i : Fin n, ∑ j : Fin n, (-(1 / 2 : ℝ) * A x i j) * (u i * u j) := by
    ext x u
    rw [inner_toEuclideanLin_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  refine smoothPolyBound_finset_sum Finset.univ fun i _ ↦
    smoothPolyBound_finset_sum Finset.univ fun j _ ↦ ?_
  have hg : ContDiff ℝ ∞ (fun x ↦ -(1 / 2 : ℝ) * A x i j) := contDiff_const.mul (hA_smooth i j)
  have hproj_cd : ∀ k : Fin n,
      ContDiff ℝ ∞ (fun q : (Fin m → ℝ) × EuclideanSpace ℝ (Fin n) ↦ q.2 k) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).contDiff.comp contDiff_snd
  refine ⟨(hg.comp contDiff_fst).mul ((hproj_cd i).mul (hproj_cd j)), fun β K hK ↦ ?_⟩
  have hcont_β : Continuous (fun x ↦ |iteratedPartial β (fun z ↦ -(1 / 2 : ℝ) * A z i j) x|) := by
    have hcd : ContDiff ℝ ∞ (iteratedPartial β (fun z ↦ -(1 / 2 : ℝ) * A z i j)) := by
      simpa [iteratedPartial] using
        hg.iteratedFDerivAlong (m := ∞) (β.map fun k ↦ Pi.single k (1 : ℝ)) (by simp)
    exact hcd.continuous.abs
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont_β.continuousOn
  refine ⟨max B 0, le_max_right _ _, 2, fun x hx u ↦ ?_⟩
  have hsmul : iteratedPartial β (fun z ↦ (-(1 / 2 : ℝ) * A z i j) * (u i * u j)) x =
      (u i * u j) * iteratedPartial β (fun z ↦ -(1 / 2 : ℝ) * A z i j) x := by
    have hcomm : (fun z ↦ (-(1 / 2 : ℝ) * A z i j) * (u i * u j)) =
        fun z ↦ (u i * u j) • (-(1 / 2 : ℝ) * A z i j) := by
      ext z; simp [mul_comm]
    rw [hcomm, iteratedPartial_const_smul (u i * u j) β (hg.contDiffAt.of_le (by simp)),
      smul_eq_mul]
  rw [hsmul, abs_mul]
  have hu_le : |u i * u j| ≤ 1 + ‖u‖ ^ 2 := by
    rw [abs_mul]
    have hi : |u i| ≤ ‖u‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
    have hj : |u j| ≤ ‖u‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u j
    have hsq : |u i| * |u j| ≤ ‖u‖ ^ 2 := by
      calc |u i| * |u j| ≤ ‖u‖ * ‖u‖ := mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
        _ = ‖u‖ ^ 2 := (sq ‖u‖).symm
    linarith
  have hBx : |iteratedPartial β (fun z ↦ -(1 / 2 : ℝ) * A z i j) x| ≤ max B 0 := by
    have h1 := hB x hx
    rw [Real.norm_eq_abs, abs_abs] at h1
    exact h1.trans (le_max_left _ _)
  calc
    |u i * u j| * |iteratedPartial β (fun z ↦ -(1 / 2 : ℝ) * A z i j) x|
        ≤ (1 + ‖u‖ ^ 2) * max B 0 := mul_le_mul hu_le hBx (abs_nonneg _) (by positivity)
    _ = max B 0 * (1 + ‖u‖ ^ 2) := mul_comm _ _

private theorem iteratedPartial_exp_quadForm_structure {m n : ℕ}
    {A : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hA_smooth : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j) (α : List (Fin m)) :
    ∃ p : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ,
      SmoothPolyBound p ∧
      ∀ x (u : EuclideanSpace ℝ (Fin n)),
        iteratedPartial α (fun z ↦ Real.exp (-(1 / 2 : ℝ) * ⟪u, (A z).toEuclideanLin u⟫_ℝ)) x =
          p x u * Real.exp (-(1 / 2 : ℝ) * ⟪u, (A x).toEuclideanLin u⟫_ℝ) := by
  let Q : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x u ↦ -(1 / 2 : ℝ) * ⟪u, (A x).toEuclideanLin u⟫_ℝ
  have hQ : SmoothPolyBound Q := smoothPolyBound_quadForm hA_smooth
  induction α with
  | nil =>
    refine ⟨fun _ _ ↦ 1, smoothPolyBound_const 1, fun x u ↦ by simp⟩
  | cons i is ih =>
    rcases ih with ⟨p, hp, hpeq⟩
    let p' : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x u ↦ iteratedPartial [i] (fun z ↦ p z u) x +
        p x u * iteratedPartial [i] (fun z ↦ Q z u) x
    have hp' : SmoothPolyBound p' :=
      smoothPolyBound_add (smoothPolyBound_partial i hp)
        (smoothPolyBound_mul hp (smoothPolyBound_partial i hQ))
    refine ⟨p', hp', fun x u ↦ ?_⟩
    have hfun : iteratedPartial is (fun z ↦ Real.exp (Q z u)) =
        fun z ↦ p z u * Real.exp (Q z u) := funext fun z ↦ hpeq z u
    have hpu : DifferentiableAt ℝ (fun z ↦ p z u) x :=
      (hp.1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
    have hQu : DifferentiableAt ℝ (fun z ↦ Q z u) x :=
      (hQ.1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
    have hprod := (hpu.hasFDerivAt.mul (hQu.hasFDerivAt.exp)).fderiv
    have hmul_fun : (fun z ↦ p z u * Real.exp (Q z u)) =
        (fun z ↦ p z u) * (fun z ↦ Real.exp (Q z u)) := by
      ext z; rfl
    change iteratedPartial (i :: is) (fun z ↦ Real.exp (Q z u)) x = p' x u * Real.exp (Q x u)
    rw [iteratedPartial_cons, hfun, hmul_fun, hprod]
    simp only [p', iteratedPartial_cons, iteratedPartial_nil_def, FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Lemma A.2 (`LemExponentIsGood`): for any entrywise smooth family of symmetric matrices
`A(x)` that is positive definite at `x₀`, the Gaussian integrand
`f(x, u) = exp (-(1/2) ⟪u, A(x) u⟫)` is smooth on `{x | (A x).PosDef} × univ`, integrable for
every `x` in the positive-definite locus, and every iterated coordinate partial derivative
admits a locally uniform integrable domination bound near `x₀`. -/
theorem lemExponentIsGood {m n : ℕ}
    {A : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x₀ : Fin m → ℝ}
    (hA_symm : ∀ x, (A x).IsSymm)
    (hA_smooth : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j)
    (hx₀ : (A x₀).PosDef) :
    let f : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x u ↦ Real.exp (-(1 / 2 : ℝ) * ⟪u, (A x).toEuclideanLin u⟫_ℝ)
    ContDiffOn ℝ ∞ (Function.uncurry f) ({x | (A x).PosDef} ×ˢ Set.univ) ∧
      (∀ x ∈ {x | (A x).PosDef}, Integrable (f x) volume) ∧
      ∀ α : List (Fin m), ∃ V ∈ 𝓝 x₀, ∃ M : EuclideanSpace ℝ (Fin n) → ℝ,
        Integrable M volume ∧ ∀ x ∈ V, ∀ u, ‖iteratedPartial α (fun z ↦ f z u) x‖ ≤ M u := by
  intro f
  have hA_cont : ∀ i j, Continuous fun x ↦ A x i j := fun i j ↦ (hA_smooth i j).continuous
  have hQ_smooth : ContDiff ℝ ∞ (Function.uncurry fun x (u : EuclideanSpace ℝ (Fin n)) ↦
      -(1 / 2 : ℝ) * ⟪u, (A x).toEuclideanLin u⟫_ℝ) :=
    (smoothPolyBound_quadForm hA_smooth).1
  have hf_smooth : ContDiff ℝ ∞ (Function.uncurry f) := hQ_smooth.exp
  have hf_int : ∀ x ∈ {x | (A x).PosDef}, Integrable (f x) volume := by
    intro x hx
    obtain ⟨_, _, ε, hε, _, hcoerc⟩ := exists_pos_coercive_compact_nhds hA_symm hA_cont hx
    have hdom := integrable_norm_pow_mul_exp_neg_sq (n := n) 0 (half_pos hε)
    have hmeas : AEStronglyMeasurable (f x) volume :=
      (hf_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous.aestronglyMeasurable
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun u ↦ ?_)
    have h1 : ε * ‖u‖ ^ 2 ≤ ⟪u, (A x).toEuclideanLin u⟫_ℝ :=
      hcoerc x (Metric.mem_closedBall_self (by positivity)) u
    have h2 : -(1 / 2 : ℝ) * ⟪u, (A x).toEuclideanLin u⟫_ℝ ≤ -(ε / 2) * ‖u‖ ^ 2 := by linarith
    simpa [f, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using Real.exp_le_exp.mpr h2
  refine ⟨hf_smooth.contDiffOn, hf_int, fun α ↦ ?_⟩
  obtain ⟨r, hr, ε, hε, _, hcoerc⟩ := exists_pos_coercive_compact_nhds hA_symm hA_cont hx₀
  obtain ⟨p, hp, hpeq⟩ := iteratedPartial_exp_quadForm_structure hA_smooth α
  obtain ⟨C, hC, N, hple⟩ := hp.2 [] (Metric.closedBall x₀ r) (isCompact_closedBall x₀ r)
  let M : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun u ↦ (C + C * ‖u‖ ^ N) * Real.exp (-(ε / 2) * ‖u‖ ^ 2)
  have hM_int : Integrable M volume := by
    have h0 := (integrable_norm_pow_mul_exp_neg_sq (n := n) 0 (half_pos hε)).const_mul C
    have hN := (integrable_norm_pow_mul_exp_neg_sq (n := n) N (half_pos hε)).const_mul C
    refine (h0.add hN).congr (Filter.Eventually.of_forall fun u ↦ ?_)
    simp [M]
    ring
  refine ⟨Metric.closedBall x₀ r, Metric.closedBall_mem_nhds x₀ hr, M, hM_int, fun x hx u ↦ ?_⟩
  rw [hpeq x u, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hp_bd : |p x u| ≤ C + C * ‖u‖ ^ N := by
    have := hple x hx u
    simp only [iteratedPartial_nil] at this
    linarith
  have hexp_bd : Real.exp (-(1 / 2 : ℝ) * ⟪u, (A x).toEuclideanLin u⟫_ℝ) ≤
      Real.exp (-(ε / 2) * ‖u‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    have := hcoerc x hx u
    linarith
  exact mul_le_mul hp_bd hexp_bd (Real.exp_nonneg _) (by positivity)

/-- Application of Lemma A.2 to `(det A(x))^(-1/2)`: on the positive-definite locus,
`x ↦ (A x).det ^ (-1/2)` is smooth at `x₀` and any iterated partial derivative or
constant-coefficient partial differential operator applied to it equals `(2π)^(-n/2)` times
the integral of the differentiated Gaussian exponential. -/
theorem lemExponentIsGood_det_inv_sqrt {m n : ℕ}
    {A : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x₀ : Fin m → ℝ}
    (hA_symm : ∀ x, (A x).IsSymm)
    (hA_smooth : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j)
    (hx₀ : (A x₀).PosDef) :
    ContDiffAt ℝ ∞ (fun x ↦ (A x).det ^ (-(1 / 2 : ℝ))) x₀ ∧
      (∀ α : List (Fin m),
        iteratedPartial α (fun x ↦ (A x).det ^ (-(1 / 2 : ℝ))) x₀ =
          (2 * Real.pi) ^ (-(n : ℝ) / 2) *
            ∫ u : EuclideanSpace ℝ (Fin n),
              iteratedPartial α
                (fun z ↦ Real.exp (-(1 / 2 : ℝ) * ⟪u, (A z).toEuclideanLin u⟫_ℝ)) x₀) ∧
      (∀ D : ConstCoeffDiffOp m,
        applyConstCoeffDiffOp D (fun x ↦ (A x).det ^ (-(1 / 2 : ℝ))) x₀ =
          (2 * Real.pi) ^ (-(n : ℝ) / 2) *
            ∫ u : EuclideanSpace ℝ (Fin n),
              applyConstCoeffDiffOp D
                (fun z ↦ Real.exp (-(1 / 2 : ℝ) * ⟪u, (A z).toEuclideanLin u⟫_ℝ)) x₀) := by
  let U : Set (Fin m → ℝ) := {x | (A x).PosDef}
  let f : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x u ↦ Real.exp (-(1 / 2 : ℝ) * ⟪u, (A x).toEuclideanLin u⟫_ℝ)
  have hU_open : IsOpen U := isOpen_posDef_preimage hA_symm fun i j ↦ (hA_smooth i j).continuous
  obtain ⟨hf_smooth, _, hf_bound⟩ := lemExponentIsGood hA_symm hA_smooth hx₀
  obtain ⟨hg_smooth, hg_partial, hg_diffOp⟩ :=
    lemDiffIntAbsolute_part2 hU_open hx₀ hf_smooth hf_bound
  have heq : (fun x ↦ (A x).det ^ (-(1 / 2 : ℝ))) =ᶠ[𝓝 x₀]
      fun x ↦ (2 * Real.pi) ^ (-(n : ℝ) / 2) • ∫ u : EuclideanSpace ℝ (Fin n), f x u := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hx₀) fun x hx ↦ ?_
    have hgauss := integral_exp_neg_half_quadForm hx
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    dsimp only
    rw [smul_eq_mul, hgauss, ← mul_assoc, ← Real.rpow_add h2pi_pos]
    have hzero : -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 := by ring
    rw [hzero, Real.rpow_zero, one_mul]
  refine ⟨(hg_smooth.const_smul ((2 * Real.pi) ^ (-(n : ℝ) / 2))).congr_of_eventuallyEq heq,
    fun α ↦ ?_, fun D ↦ ?_⟩
  · rw [iteratedPartial_congr_of_eventuallyEq heq α,
      iteratedPartial_const_smul _ α (hg_smooth.of_le (by simp)), smul_eq_mul, hg_partial α]
  · rw [applyConstCoeffDiffOp_congr_of_eventuallyEq D heq,
      applyConstCoeffDiffOp_const_smul D _ hg_smooth, smul_eq_mul, hg_diffOp D]

/-- Linear matrix family `A(x) = ∑ k, x k • D k` for a finite family of matrices `D`. -/
def linearMatrixFamily {m n : ℕ} (D : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin m, x k • D k

/-- Unapplied definition of `linearMatrixFamily`. -/
theorem linearMatrixFamily_def {m n : ℕ} (D : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    linearMatrixFamily D = fun x ↦ ∑ k : Fin m, x k • D k := by
  rfl

/-- Entrywise evaluation of `linearMatrixFamily`. -/
@[simp]
theorem linearMatrixFamily_apply {m n : ℕ} (D : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin m → ℝ) (i j : Fin n) :
    linearMatrixFamily D x i j = ∑ k : Fin m, x k * D k i j := by
  simp [linearMatrixFamily, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Specialization of Lemma A.2 to the linear family `A(x) = ∑ k, x k • D k`. -/
theorem lemExponentIsGood_linear_det_inv_sqrt {m n : ℕ}
    {D : Fin m → Matrix (Fin n) (Fin n) ℝ} {x₀ : Fin m → ℝ}
    (hD_symm : ∀ k, (D k).IsSymm)
    (hx₀ : (linearMatrixFamily D x₀).PosDef) :
    ContDiffAt ℝ ∞ (fun x ↦ (linearMatrixFamily D x).det ^ (-(1 / 2 : ℝ))) x₀ ∧
      (∀ α : List (Fin m),
        iteratedPartial α (fun x ↦ (linearMatrixFamily D x).det ^ (-(1 / 2 : ℝ))) x₀ =
          (2 * Real.pi) ^ (-(n : ℝ) / 2) *
            ∫ u : EuclideanSpace ℝ (Fin n),
              iteratedPartial α
                (fun z ↦ Real.exp
                  (-(1 / 2 : ℝ) * ⟪u, (linearMatrixFamily D z).toEuclideanLin u⟫_ℝ)) x₀) ∧
      (∀ op : ConstCoeffDiffOp m,
        applyConstCoeffDiffOp op (fun x ↦ (linearMatrixFamily D x).det ^ (-(1 / 2 : ℝ))) x₀ =
          (2 * Real.pi) ^ (-(n : ℝ) / 2) *
            ∫ u : EuclideanSpace ℝ (Fin n),
              applyConstCoeffDiffOp op
                (fun z ↦ Real.exp
                  (-(1 / 2 : ℝ) * ⟪u, (linearMatrixFamily D z).toEuclideanLin u⟫_ℝ)) x₀) := by
  have hsymm : ∀ x, (linearMatrixFamily D x).IsSymm := by
    intro x
    ext i j
    simp only [Matrix.transpose_apply, linearMatrixFamily_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : D k j i = D k i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (hD_symm k).eq i) j
    rw [hk]
  have hsmooth : ∀ i j, ContDiff ℝ ∞ fun x ↦ linearMatrixFamily D x i j := by
    intro i j
    simp_rw [linearMatrixFamily_apply]
    refine ContDiff.sum fun k _ ↦ ?_
    exact (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) k).mul contDiff_const
  exact lemExponentIsGood_det_inv_sqrt hsymm hsmooth hx₀

/-- Bilinear matrix family `A(y, z) = ∑ k, ∑ l, (y k * z l) • D k l` with `(y, z)` encoded as
a vector in `Fin (p + q) → ℝ`. -/
def bilinearMatrixFamily {p q n : ℕ} (D : Fin p → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (p + q) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin p, ∑ l : Fin q, (x (Fin.castAdd q k) * x (Fin.natAdd p l)) • D k l

/-- Unapplied definition of `bilinearMatrixFamily`. -/
theorem bilinearMatrixFamily_def {p q n : ℕ} (D : Fin p → Fin q → Matrix (Fin n) (Fin n) ℝ) :
    bilinearMatrixFamily D =
      fun x ↦ ∑ k : Fin p, ∑ l : Fin q, (x (Fin.castAdd q k) * x (Fin.natAdd p l)) • D k l := by
  rfl

/-- Entrywise evaluation of `bilinearMatrixFamily`. -/
@[simp]
theorem bilinearMatrixFamily_apply {p q n : ℕ} (D : Fin p → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (p + q) → ℝ) (i j : Fin n) :
    bilinearMatrixFamily D x i j =
      ∑ k : Fin p, ∑ l : Fin q, (x (Fin.castAdd q k) * x (Fin.natAdd p l)) * D k l i j := by
  simp [bilinearMatrixFamily, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Specialization of Lemma A.2 to the bilinear family `A(y, z) = ∑ k l, (y k * z l) • D k l`. -/
theorem lemExponentIsGood_bilinear_det_inv_sqrt {p q n : ℕ}
    {D : Fin p → Fin q → Matrix (Fin n) (Fin n) ℝ} {x₀ : Fin (p + q) → ℝ}
    (hD_symm : ∀ k l, (D k l).IsSymm)
    (hx₀ : (bilinearMatrixFamily D x₀).PosDef) :
    ContDiffAt ℝ ∞ (fun x ↦ (bilinearMatrixFamily D x).det ^ (-(1 / 2 : ℝ))) x₀ ∧
      (∀ α : List (Fin (p + q)),
        iteratedPartial α (fun x ↦ (bilinearMatrixFamily D x).det ^ (-(1 / 2 : ℝ))) x₀ =
          (2 * Real.pi) ^ (-(n : ℝ) / 2) *
            ∫ u : EuclideanSpace ℝ (Fin n),
              iteratedPartial α
                (fun z ↦ Real.exp
                  (-(1 / 2 : ℝ) * ⟪u, (bilinearMatrixFamily D z).toEuclideanLin u⟫_ℝ)) x₀) ∧
      (∀ op : ConstCoeffDiffOp (p + q),
        applyConstCoeffDiffOp op (fun x ↦ (bilinearMatrixFamily D x).det ^ (-(1 / 2 : ℝ))) x₀ =
          (2 * Real.pi) ^ (-(n : ℝ) / 2) *
            ∫ u : EuclideanSpace ℝ (Fin n),
              applyConstCoeffDiffOp op
                (fun z ↦ Real.exp
                  (-(1 / 2 : ℝ) * ⟪u, (bilinearMatrixFamily D z).toEuclideanLin u⟫_ℝ)) x₀) := by
  have hsymm : ∀ x, (bilinearMatrixFamily D x).IsSymm := by
    intro x
    ext i j
    simp only [Matrix.transpose_apply, bilinearMatrixFamily_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hkl : D k l j i = D k l i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (hD_symm k l).eq i) j
    rw [hkl]
  have hsmooth : ∀ i j, ContDiff ℝ ∞ fun x ↦ bilinearMatrixFamily D x i j := by
    intro i j
    simp_rw [bilinearMatrixFamily_apply]
    refine ContDiff.sum fun k _ ↦ ContDiff.sum fun l _ ↦ ?_
    exact ((contDiff_apply ℝ (fun _ : Fin (p + q) ↦ ℝ) (Fin.castAdd q k)).mul
      (contDiff_apply ℝ (fun _ : Fin (p + q) ↦ ℝ) (Fin.natAdd p l))).mul contDiff_const
  exact lemExponentIsGood_det_inv_sqrt hsymm hsmooth hx₀

/-- Erratum counterexample (1D scalar form): for `A(x) = x` (`x > 0`), there is no constant `c`
such that `d/dx (√x) = c * ∫ u, d/dx exp (-(1/2) x u²)` for all `x > 0`. The true identity has
`x ^ (-1/2)` in place of `√x`. -/
theorem lemExponentIsGood_sqrt_det_counterexample :
    ¬ ∃ c : ℝ, ∀ x : ℝ, 0 < x →
      deriv (fun t ↦ Real.sqrt t) x =
        c * ∫ u : ℝ, deriv (fun t ↦ Real.exp (-(1 / 2 : ℝ) * t * u ^ 2)) x := by
  rintro ⟨c, hc⟩
  have hderiv_exp : ∀ x u : ℝ,
      deriv (fun t ↦ Real.exp (-(1 / 2 : ℝ) * t * u ^ 2)) x =
        -(1 / 2 : ℝ) * u ^ 2 * Real.exp (-(1 / 2 : ℝ) * x * u ^ 2) := by
    intro x u
    have hlin : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t * u ^ 2) (-(1 / 2 : ℝ) * u ^ 2) x := by
      have h1 := ((hasDerivAt_id x).const_mul (-(1 / 2 : ℝ))).mul_const (u ^ 2)
      simpa using h1
    have hexp := hlin.exp
    rw [hexp.deriv]
    ring
  have h1 := hc 1 zero_lt_one
  have h4 := hc 4 (by norm_num)
  have hd1 : deriv (fun t ↦ Real.sqrt t) 1 = (1 / 2 : ℝ) := by
    have := (Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) ≠ 0)).deriv
    simpa using this
  have hd4 : deriv (fun t ↦ Real.sqrt t) 4 = (1 / 4 : ℝ) := by
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have := (Real.hasDerivAt_sqrt (by norm_num : (4 : ℝ) ≠ 0)).deriv
    rw [this, hsqrt4]
    norm_num
  rw [hd1] at h1
  rw [hd4] at h4
  simp_rw [hderiv_exp] at h1 h4
  have hscale :
      ∫ u : ℝ, -(1 / 2 : ℝ) * u ^ 2 * Real.exp (-(1 / 2 : ℝ) * 1 * u ^ 2) =
        8 * ∫ u : ℝ, -(1 / 2 : ℝ) * u ^ 2 * Real.exp (-(1 / 2 : ℝ) * 4 * u ^ 2) := by
    let g : ℝ → ℝ := fun v ↦ -(1 / 2 : ℝ) * v ^ 2 * Real.exp (-(1 / 2 : ℝ) * 1 * v ^ 2)
    have hchg := MeasureTheory.Measure.integral_comp_mul_left g (2 : ℝ)
    have hcomp : (fun u : ℝ ↦ g (2 * u)) =
        fun u : ℝ ↦ 4 * (-(1 / 2 : ℝ) * u ^ 2 * Real.exp (-(1 / 2 : ℝ) * 4 * u ^ 2)) := by
      ext u
      simp only [g]
      rw [show -(1 / 2 : ℝ) * 1 * (2 * u) ^ 2 = -(1 / 2 : ℝ) * 4 * u ^ 2 by ring]
      ring
    rw [hcomp, integral_const_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹),
      smul_eq_mul] at hchg
    change ∫ v : ℝ, g v = 8 * ∫ u : ℝ, -(1 / 2 : ℝ) * u ^ 2 * Real.exp (-(1 / 2 : ℝ) * 4 * u ^ 2)
    linarith
  rw [hscale] at h1
  linarith

/-- Erratum counterexample (matrix form): for `n = 1` and `A(x) = x 0 • 1`, there is no constant
`c` such that `∂₀ (√(det A)) = c * ∫ u, ∂₀ exp (-(1/2) ⟪u, A(x) u⟫)` on `{x | (A x).PosDef}`. -/
theorem lemExponentIsGood_sqrt_det_matrix_counterexample :
    ¬ ∃ c : ℝ, ∀ x : Fin 1 → ℝ, (x 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef →
      iteratedPartial [0]
        (fun z : Fin 1 → ℝ ↦ Real.sqrt (z 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det) x =
        c * ∫ u : EuclideanSpace ℝ (Fin 1),
          iteratedPartial [0]
            (fun z : Fin 1 → ℝ ↦
              Real.exp (-(1 / 2 : ℝ) *
                ⟪u, (z 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin u⟫_ℝ))
            x := by
  rintro ⟨c, hc⟩
  apply lemExponentIsGood_sqrt_det_counterexample
  refine ⟨c, fun t ht ↦ ?_⟩
  let x : Fin 1 → ℝ := fun _ ↦ t
  have hinst := hc x (Matrix.PosDef.one.smul ht)
  have hdet : ∀ z : Fin 1 → ℝ, (z 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = z 0 := fun z ↦ by simp
  have hproj : HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
  have hlhs : iteratedPartial [0]
      (fun z : Fin 1 → ℝ ↦ Real.sqrt (z 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det) x =
      deriv (fun s ↦ Real.sqrt s) t := by
    simp_rw [hdet]
    have hd : HasDerivAt Real.sqrt (deriv Real.sqrt t) (x 0) :=
      (Real.hasDerivAt_sqrt ht.ne').deriv ▸ Real.hasDerivAt_sqrt ht.ne'
    have hcomp := hd.comp_hasFDerivAt x hproj
    have hfun : (fun z : Fin 1 → ℝ ↦ Real.sqrt (z 0)) = Real.sqrt ∘ (fun z : Fin 1 → ℝ ↦ z 0) :=
      rfl
    rw [iteratedPartial_cons, iteratedPartial_nil_def, hfun, hcomp.fderiv]
    simp
  have hquad : ∀ (z : Fin 1 → ℝ) (u : EuclideanSpace ℝ (Fin 1)),
      ⟪u, (z 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin u⟫_ℝ = z 0 * (u 0) ^ 2 := by
    intro z u; rw [inner_toEuclideanLin_eq_sum]; simp [sq]
  have hrhs_pt : ∀ u : EuclideanSpace ℝ (Fin 1),
      iteratedPartial [0]
        (fun z : Fin 1 → ℝ ↦
          Real.exp (-(1 / 2 : ℝ) *
            ⟪u, (z 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin u⟫_ℝ)) x =
      deriv (fun s ↦ Real.exp (-(1 / 2 : ℝ) * s * (u 0) ^ 2)) t := by
    intro u
    simp_rw [hquad]
    have hlin := ((hasDerivAt_id t).const_mul (-(1 / 2 : ℝ))).mul_const ((u 0) ^ 2)
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * s * (u 0) ^ 2))
        (deriv (fun s : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * s * (u 0) ^ 2)) t) (x 0) :=
      hlin.exp.deriv ▸ hlin.exp
    have hcomp := hd.comp_hasFDerivAt x hproj
    have hfun : (fun z : Fin 1 → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (z 0 * (u 0) ^ 2))) =
        (fun s : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * s * (u 0) ^ 2)) ∘ (fun z : Fin 1 → ℝ ↦ z 0) := by
      ext z; simp [mul_assoc]
    rw [iteratedPartial_cons, iteratedPartial_nil_def, hfun, hcomp.fderiv]
    simp
  rw [hlhs] at hinst
  simp_rw [hrhs_pt] at hinst
  let hme : MeasurableEquiv (EuclideanSpace ℝ (Fin 1)) ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).symm
  have h2 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving hme volume volume := h2.comp h1
  have hint_eq :
      ∫ u : EuclideanSpace ℝ (Fin 1), deriv (fun s ↦ Real.exp (-(1 / 2 : ℝ) * s * (u 0) ^ 2)) t =
      ∫ u : ℝ, deriv (fun s ↦ Real.exp (-(1 / 2 : ℝ) * s * u ^ 2)) t :=
    hmp.integral_comp hme.measurableEmbedding
      (fun u : ℝ ↦ deriv (fun s ↦ Real.exp (-(1 / 2 : ℝ) * s * u ^ 2)) t)
  rwa [hint_eq] at hinst

end

end Papers.arxiv_2212_06932
