module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kuruzov, Mohammad Alkousa, Fedor
   Stonyakin, Alexander Gasnikov, "Gradient-Type Methods For Decentralized Optimization Problems
   With Polyak-{\L}ojasiewicz Condition Over Time-Varying Networks", arXiv:2210.03810 (v2),
   https://arxiv.org/abs/2210.03810. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Optimization.Minimax.InexactDescent

/-!
# Problem Formulations, Smoothness, PL-to-QG Growth, and Saddle Block Smoothness

Formalizes the decentralized minimization and saddle-point objectives, global and local smoothness
transfers, the Polyak–Łojasiewicz condition and its quadratic-growth consequence, nearest optimal
point selection on proper spaces, and the logarithmic complexity bound `gradSteps` in Lean with
standard axioms for Kuruzov–Alkousa–Stonyakin–Gasnikov (`arXiv:2210.03810v2`).

## Main declarations

* `Papers.«arxiv-2210.03810».NodeVec`, `sumObj`, `sumGrad`, `stackedObj`, `stackedGrad`,
  `globalLip`, `localLip`, `IsLocalSmoothFamily`: decentralized minimization objectives, global
  and local smoothness constants, local smoothness family assumption, smoothness transfer to
  `sumObj` and `stackedObj`, and `L^2`-to-`L^1` integrability helpers.
* `Papers.«arxiv-2210.03810».optSet`, `nearestOpt`, `gradSteps`: optimal solution set, PL implies
  quadratic growth (`infDist_optSet_sq_le`, `norm_sub_nearestOpt_sq_le`), nearest optimal point
  selection on proper spaces, and the logarithmic iteration count `gradSteps` with contraction
  decay `pow_one_sub_div_mul_le_of_gradSteps_le`.
* `Papers.«arxiv-2210.03810».IsBlockSmooth`, `sumSaddle`, `sumGradX`, `sumGradY`, `stackedSaddle`,
  `stackedGradX`, `stackedGradY`, `IsLocalBlockSmoothFamily`: saddle-point block smoothness,
  slice smoothness, joint Fréchet differentiability and continuity, and block smoothness transfer
  to `sumSaddle` and `stackedSaddle`.

## Source correspondence

Read against `main.tex` (Section 1 and Section 2, `arXiv:2210.03810v2`):

* `\label{main_sum_problem}`, `\label{function_FX}`: `NodeVec`, `sumObj`, `sumGrad`, `stackedObj`,
  `stackedGrad`, `globalLip`, `localLip`.
* Assumption 2.1 (`\label{L_smooth_assump}`): `IsLocalSmoothFamily`,
  `IsLocalSmoothFamily.hasLipschitzGrad_sumObj`, `IsLocalSmoothFamily.hasLipschitzGrad_stackedObj`.
* Assumption 2.2 (`\label{PL_assump}`, `\label{PL_cond}`, `\label{QC_cond}`):
  `TauCeti.IsPolyakLojasiewicz`, `optSet`, `infDist_optSet_sq_le`, `nearestOpt`,
  `norm_sub_nearestOpt_sq_le`, `gradSteps`.
* `\label{base_saddle_point_problem}`, Assumption 2.3 (`\label{L_smooth_assump_sp}`):
  `IsBlockSmooth`, `sumSaddle`, `sumGradX`, `sumGradY`, `stackedSaddle`, `stackedGradX`,
  `stackedGradY`, `IsLocalBlockSmoothFamily`.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2210_03810

/-! ### 1. Node Vector Space and Sum/Stacked Objectives -/

section SumObjectives

/-- Node parameter vector space `ℝ^d` endowed with the Euclidean `ℓ²` inner product. -/
abbrev NodeVec (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Average network objective `f(x) = n⁻¹ * ∑ i, f i x` on a single node space `E`. -/
noncomputable def sumObj {n : ℕ} (f : Fin n → E → ℝ) (x : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i x
/-- Defining formula for `sumObj`. -/
theorem sumObj_def {E : Type*} {n : ℕ} (f : Fin n → E → ℝ) (x : E) :
    sumObj f x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := rfl
/-- Evaluation of `sumObj`. -/
@[simp, grind =] theorem sumObj_apply {E : Type*} {n : ℕ} (f : Fin n → E → ℝ) (x : E) :
    sumObj f x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := rfl

/-- Average network gradient `g(x) = n⁻¹ • ∑ i, g i x` on a single node space `E`. -/
noncomputable def sumGrad {n : ℕ} (g : Fin n → E → E) (x : E) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, g i x
/-- Defining formula for `sumGrad`. -/
theorem sumGrad_def {n : ℕ} (g : Fin n → E → E) (x : E) :
    sumGrad g x = (n : ℝ)⁻¹ • ∑ i : Fin n, g i x := rfl
/-- Evaluation of `sumGrad`. -/
@[simp, grind =] theorem sumGrad_apply {n : ℕ} (g : Fin n → E → E) (x : E) :
    sumGrad g x = (n : ℝ)⁻¹ • ∑ i : Fin n, g i x := rfl

/-- Stacked network objective `F(X) = ∑ i, f i (X i)` on `PiLp 2 (fun _ : Fin n ↦ E)`. -/
def stackedObj {n : ℕ} (f : Fin n → E → ℝ) (X : PiLp 2 fun _ : Fin n ↦ E) : ℝ :=
  ∑ i : Fin n, f i (X i)
/-- Defining formula for `stackedObj`. -/
theorem stackedObj_def {E : Type*} {n : ℕ} (f : Fin n → E → ℝ) (X : PiLp 2 fun _ : Fin n ↦ E) :
    stackedObj f X = ∑ i : Fin n, f i (X i) := rfl
/-- Evaluation of `stackedObj`. -/
@[simp, grind =] theorem stackedObj_apply {E : Type*} {n : ℕ} (f : Fin n → E → ℝ)
    (X : PiLp 2 fun _ : Fin n ↦ E) : stackedObj f X = ∑ i : Fin n, f i (X i) := rfl

/-- Stacked network gradient `∇F(X)` with `i`-th coordinate `g i (X i)`. -/
def stackedGrad {n : ℕ} (g : Fin n → E → E) (X : PiLp 2 fun _ : Fin n ↦ E) :
    PiLp 2 fun _ : Fin n ↦ E := WithLp.toLp 2 fun i ↦ g i (X i)
/-- Defining formula for `stackedGrad`. -/
theorem stackedGrad_def {E : Type*} {n : ℕ} (g : Fin n → E → E) (X : PiLp 2 fun _ : Fin n ↦ E) :
    stackedGrad g X = WithLp.toLp 2 fun i ↦ g i (X i) := rfl
/-- Coordinate evaluation of `stackedGrad`. -/
@[simp, grind =] theorem stackedGrad_apply {E : Type*} {n : ℕ} (g : Fin n → E → E)
    (X : PiLp 2 fun _ : Fin n ↦ E) (i : Fin n) : stackedGrad g X i = g i (X i) := rfl

/-- Global average smoothness constant `L_g = n⁻¹ * ∑ i, L i`. -/
noncomputable def globalLip {n : ℕ} (L : Fin n → ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, L i
/-- Defining formula for `globalLip`. -/
theorem globalLip_def {n : ℕ} (L : Fin n → ℝ) : globalLip L = (n : ℝ)⁻¹ * ∑ i : Fin n, L i := rfl
/-- Evaluation lemma for `globalLip`. -/
@[simp, grind =] theorem globalLip_apply {n : ℕ} (L : Fin n → ℝ) :
    globalLip L = (n : ℝ)⁻¹ * ∑ i : Fin n, L i := rfl

/-- Local maximum smoothness constant `L_l = max_i L i` (or `0` when `n = 0`). -/
def localLip {n : ℕ} (L : Fin n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then Finset.univ.sup' h L else 0
/-- Defining formula for `localLip`. -/
theorem localLip_def {n : ℕ} (L : Fin n → ℝ) : localLip L =
    if h : (Finset.univ : Finset (Fin n)).Nonempty then Finset.univ.sup' h L else 0 := rfl
/-- When `[NeZero n]`, `localLip L` simplifies directly to `Finset.univ.sup' _ L`. -/
@[simp, grind =] theorem localLip_apply {n : ℕ} [NeZero n] (L : Fin n → ℝ) :
    localLip L = Finset.univ.sup' Finset.univ_nonempty L := by
  rw [localLip_def]; exact dite_eq_left Finset.univ_nonempty

/-- Every coordinate bound `L i` is at most `localLip L`. -/
theorem le_localLip {n : ℕ} (L : Fin n → ℝ) (i : Fin n) : L i ≤ localLip L := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ i⟩
  rw [localLip_def, dite_eq_left hne]; exact Finset.le_sup' L (mem_univ i)

/-- Upper-bound characterization of `localLip L` for nonempty agent index sets. -/
theorem localLip_le_iff {n : ℕ} [NeZero n] {L : Fin n → ℝ} {B : ℝ} :
    localLip L ≤ B ↔ ∀ i : Fin n, L i ≤ B := by
  rw [localLip_apply]
  exact ⟨fun h i ↦ (Finset.le_sup' L (mem_univ i)).trans h,
    fun h ↦ Finset.sup'_le _ _ fun i _ ↦ h i⟩

/-- Nonnegativity of `localLip` from coordinatewise nonnegativity. -/
theorem localLip_nonneg {n : ℕ} {L : Fin n → ℝ} (h : ∀ i, 0 ≤ L i) : 0 ≤ localLip L := by
  rw [localLip_def]; split_ifs with hne
  · obtain ⟨i, hi⟩ := hne; exact (h i).trans (Finset.le_sup' L hi)
  · exact le_rfl

/-- Nonnegativity of `globalLip` from coordinatewise nonnegativity. -/
theorem globalLip_nonneg {n : ℕ} {L : Fin n → ℝ} (h : ∀ i, 0 ≤ L i) : 0 ≤ globalLip L :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ h i)

/-- Strict positivity of `globalLip` when `[NeZero n]` and every `L i > 0`. -/
theorem globalLip_pos {n : ℕ} [NeZero n] {L : Fin n → ℝ} (h : ∀ i, 0 < L i) :
    0 < globalLip L := mul_pos (inv_pos.2 (Nat.cast_pos.2 (NeZero.pos n)))
  (Finset.sum_pos (fun i _ ↦ h i) Finset.univ_nonempty)

/-- Strict positivity of `localLip` when `[NeZero n]` and every `L i > 0`. -/
theorem localLip_pos {n : ℕ} [NeZero n] {L : Fin n → ℝ} (h : ∀ i, 0 < L i) :
    0 < localLip L := (h 0).trans_le (le_localLip L 0)

/-- The average smoothness constant `globalLip L` never exceeds `localLip L`. -/
theorem globalLip_le_localLip {n : ℕ} (L : Fin n → ℝ) : globalLip L ≤ localLip L := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [localLip_def]
  · have : NeZero n := ⟨hn.ne'⟩
    have hsum : ∑ i : Fin n, L i ≤ (n : ℝ) * localLip L := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ le_localLip L i
    have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    calc globalLip L ≤ (n : ℝ)⁻¹ * ((n : ℝ) * localLip L) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = localLip L := by field_simp

/-- Local smoothness family: each agent objective `f i` has positive gradient Lipschitz constant
`L i > 0` with gradient `g i`. -/
def IsLocalSmoothFamily {n : ℕ} (L : Fin n → ℝ) (f : Fin n → E → ℝ) (g : Fin n → E → E) : Prop :=
  ∀ i : Fin n, 0 < L i ∧ TauCeti.HasLipschitzGrad (L i) (f i) (g i)
/-- Defining condition for `IsLocalSmoothFamily`. -/
theorem isLocalSmoothFamily_def {n : ℕ} (L : Fin n → ℝ) (f : Fin n → E → ℝ) (g : Fin n → E → E) :
    IsLocalSmoothFamily L f g =
      (∀ i : Fin n, 0 < L i ∧ TauCeti.HasLipschitzGrad (L i) (f i) (g i)) := rfl
/-- Characterization of `IsLocalSmoothFamily`. -/
@[simp, grind =] theorem isLocalSmoothFamily_iff {n : ℕ} {L : Fin n → ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} : IsLocalSmoothFamily L f g ↔
      ∀ i : Fin n, 0 < L i ∧ TauCeti.HasLipschitzGrad (L i) (f i) (g i) := Iff.rfl

/-- Coordinatewise `HasLipschitzGrad` extraction from `IsLocalSmoothFamily`. -/
theorem IsLocalSmoothFamily.hasLipschitzGrad {n : ℕ} {L : Fin n → ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} (h : IsLocalSmoothFamily L f g) (i : Fin n) :
    TauCeti.HasLipschitzGrad (L i) (f i) (g i) := (h i).2

/-- Global smoothness transfer: under `IsLocalSmoothFamily`, the average objective `sumObj f`
is `globalLip L`-smooth with gradient `sumGrad g`. -/
theorem IsLocalSmoothFamily.hasLipschitzGrad_sumObj {n : ℕ} {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} (h : IsLocalSmoothFamily L f g) :
    TauCeti.HasLipschitzGrad (globalLip L) (sumObj f) (sumGrad g) := by
  refine ⟨globalLip_nonneg fun i ↦ (h i).1.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsmul := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (h i).2.hasFDerivAt x).const_smul (n : ℝ)⁻¹
    have hlin : (n : ℝ)⁻¹ • (∑ i : Fin n, innerSL ℝ (g i x)) = innerSL ℝ (sumGrad g x) := by
      ext v; simp [sumGrad_apply]
    change HasFDerivAt ((n : ℝ)⁻¹ • fun z ↦ ∑ i : Fin n, f i z) (innerSL ℝ (sumGrad g x)) x
    rwa [← hlin]
  · calc ‖sumGrad g x - sumGrad g y‖
        = (n : ℝ)⁻¹ * ‖∑ i : Fin n, (g i x - g i y)‖ := by
          simp only [sumGrad_apply, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, L i * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (h i).2.lipschitz x y)
            (by positivity)
      _ = globalLip L * ‖x - y‖ := by rw [← Finset.sum_mul, globalLip_def, mul_assoc]

/-- Stacked smoothness transfer: under `IsLocalSmoothFamily`, the stacked objective `stackedObj f`
on `PiLp 2 (fun _ : Fin n ↦ E)` is `localLip L`-smooth with gradient `stackedGrad g`. -/
theorem IsLocalSmoothFamily.hasLipschitzGrad_stackedObj {n : ℕ} {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} (h : IsLocalSmoothFamily L f g) :
    TauCeti.HasLipschitzGrad (localLip L) (stackedObj f) (stackedGrad g) := by
  refine ⟨localLip_nonneg fun i ↦ (h i).1.le, fun X ↦ ?_, fun X Y ↦ ?_⟩
  · have hsum : HasFDerivAt (fun Z : PiLp 2 fun _ : Fin n ↦ E ↦ ∑ i : Fin n, f i (Z i))
        (∑ i : Fin n, (innerSL ℝ (g i (X i))).comp (PiLp.proj 2 (fun _ : Fin n ↦ E) i)) X :=
      HasFDerivAt.fun_sum fun i _ ↦ ((h i).2.hasFDerivAt (X i)).comp X
        (PiLp.proj 2 (fun _ : Fin n ↦ E) i).hasFDerivAt
    have hlin : (∑ i : Fin n, (innerSL ℝ (g i (X i))).comp
        (PiLp.proj 2 (fun _ : Fin n ↦ E) i)) = innerSL ℝ (stackedGrad g X) := by
      ext V; simp [PiLp.inner_apply, stackedGrad_apply]
    rwa [hlin] at hsum
  · have hsq : ‖stackedGrad g X - stackedGrad g Y‖ ^ 2 ≤ (localLip L * ‖X - Y‖) ^ 2 := by
      calc ‖stackedGrad g X - stackedGrad g Y‖ ^ 2
          = ∑ i : Fin n, ‖g i (X i) - g i (Y i)‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; rfl
        _ ≤ ∑ i : Fin n, (localLip L * ‖X i - Y i‖) ^ 2 := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (((h i).2.lipschitz (X i) (Y i)).trans
              (mul_le_mul_of_nonneg_right (le_localLip L i) (norm_nonneg _))) 2
        _ = (localLip L * ‖X - Y‖) ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum, PiLp.norm_sq_eq_of_L2 _ (X - Y)]; rfl
    exact le_of_sq_le_sq hsq (mul_nonneg (localLip_nonneg fun i ↦ (h i).1.le) (norm_nonneg _))

end InnerProduct

section IntegrabilityHelpers

/-- Quadratic-growth `L¹` integrability of `x ↦ f (X x)` when `f` has `L`-Lipschitz gradient
and `X` lies in `L²`. -/
theorem integrable_comp_of_memLp_two {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {g : E → E} (hL : TauCeti.HasLipschitzGrad L f g) {X : Ω → E}
    (hX2 : MemLp X 2 P) : Integrable (fun ω ↦ f (X ω)) P := by
  have hfm := hL.continuous.comp_aestronglyMeasurable hX2.aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ |f 0| + ‖g 0‖ * ‖X ω‖ + (L / 2) * ‖X ω‖ ^ 2) P :=
    ((integrable_const |f 0|).add ((hX2.norm.integrable one_le_two).const_mul ‖g 0‖)).add
      ((hX2.integrable_norm_pow (by decide)).const_mul (L / 2))
  refine hdom.mono hfm (Eventually.of_forall fun ω ↦ ?_)
  have hsand := hL.abs_sub_sub_inner_le 0 (X ω); rw [sub_zero] at hsand
  have hcs := abs_real_inner_le_norm (g 0) (X ω)
  have h1 : |f (X ω)| ≤ |f (X ω) - f 0 - ⟪g 0, X ω⟫| + |f 0 + ⟪g 0, X ω⟫| := by
    simpa [sub_add_cancel] using abs_add_le (f (X ω) - f 0 - ⟪g 0, X ω⟫) (f 0 + ⟪g 0, X ω⟫)
  have h2 := abs_add_le (f 0) ⟪g 0, X ω⟫
  have hrhs : 0 ≤ |f 0| + ‖g 0‖ * ‖X ω‖ + L / 2 * ‖X ω‖ ^ 2 := by
    have := hL.nonneg; positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs]; linarith

/-- Integrability of the shifted objective `ω ↦ f (X ω) - c` when `f` has `L`-Lipschitz gradient
and `X` lies in `L²` on a finite measure space. -/
theorem integrable_comp_sub_of_memLp_two {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {g : E → E} (hL : TauCeti.HasLipschitzGrad L f g) {X : Ω → E}
    (hX2 : MemLp X 2 P) (c : ℝ) : Integrable (fun ω ↦ f (X ω) - c) P :=
  (integrable_comp_of_memLp_two hL hX2).sub (integrable_const c)

/-- `L²` membership of `ω ↦ g (X ω)` when `f` has `L`-Lipschitz gradient and `X` lies in `L²`. -/
theorem memLp_grad_comp_of_memLp_two {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {g : E → E} (hL : TauCeti.HasLipschitzGrad L f g) {X : Ω → E}
    (hX2 : MemLp X 2 P) : MemLp (fun ω ↦ g (X ω)) 2 P := by
  refine ((hX2.norm.const_mul L).add (memLp_const ‖g 0‖)).mono'
    (hL.continuous_grad.comp_aestronglyMeasurable hX2.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have htri := norm_le_norm_sub_add (g (X ω)) (g 0)
  have hlip := hL.lipschitz (X ω) 0; rw [sub_zero] at hlip
  change ‖g (X ω)‖ ≤ L * ‖X ω‖ + ‖g 0‖; linarith

end IntegrabilityHelpers

end SumObjectives

/-! ### 2. Polyak–Łojasiewicz Optimal Set, PL-to-QG Growth, and Logarithmic Step Count -/

section PLToQG
section OptimalSet
/-- Optimal solution set `{x | f x = fStar}` for minimum value `fStar`. -/
def optSet {E : Type*} (f : E → ℝ) (fStar : ℝ) : Set E := {x : E | f x = fStar}

/-- Membership characterization for `optSet`. -/
@[simp, grind =]
theorem mem_optSet_iff {E : Type*} {f : E → ℝ} {fStar : ℝ} {x : E} :
    x ∈ optSet f fStar ↔ f x = fStar := Iff.rfl

/-- Every element of `optSet f fStar` is a global minimizer under `IsPolyakLojasiewicz`. -/
theorem isMinOn_of_mem_optSet {E : Type*} [NormedAddCommGroup E] {μ fStar : ℝ} {f : E → ℝ}
    {g : E → E} (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g) {xStar : E}
    (hx : xStar ∈ optSet f fStar) : IsMinOn f univ xStar :=
  fun y _ ↦ (mem_optSet_iff.1 hx).symm ▸ hPL.le_apply y

section OptimalSetProperties
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The optimal set `optSet f fStar` is closed when `(f, g)` has Lipschitz gradient. -/
theorem isClosed_optSet {L fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) : IsClosed (optSet f fStar) :=
  isClosed_singleton.preimage hL.continuous

/-- Every point of `optSet f fStar` is stationary (`g xStar = 0`) under smoothness + PL. -/
theorem grad_eq_zero_of_mem_optSet {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    {xStar : E} (hx : xStar ∈ optSet f fStar) : g xStar = 0 :=
  hL.grad_eq_zero_of_isMin (isMinOn_of_mem_optSet hPL hx)

/-- Under smoothness and the Polyak–Łojasiewicz condition, `x ∈ optSet f fStar ↔ g x = 0`. -/
theorem mem_optSet_iff_grad_eq_zero {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (x : E) : x ∈ optSet f fStar ↔ g x = 0 :=
  ⟨grad_eq_zero_of_mem_optSet hL hPL, fun hg ↦ mem_optSet_iff.2 (hPL.apply_eq_of_eq_zero hg)⟩

/-- Whenever `f` attains at least one value above `fStar` and `(optSet f fStar).Nonempty`,
the PL constant `μ` cannot exceed the gradient Lipschitz constant `L`. -/
theorem mu_le_of_hasLipschitzGrad_of_isPolyakLojasiewicz {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    {xStar : E} (hxStar : xStar ∈ optSet f fStar) (hne : ∃ x : E, f x ≠ fStar) : μ ≤ L := by
  obtain ⟨x, hx⟩ := hne
  have hpos : 0 < f x - fStar := sub_pos.2 ((hPL.le_apply x).lt_of_ne (Ne.symm hx))
  have h1 := hPL.two_mul_sub_le_norm_sq x
  have h2 := hL.norm_grad_sq_le_two_mul_sub_of_isMin (isMinOn_of_mem_optSet hPL hxStar) x
  rw [mem_optSet_iff.1 hxStar] at h2; nlinarith
end OptimalSetProperties
end OptimalSet

section PLToQGProof
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma pl_gd_step_bounds {L' μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hL' : TauCeti.HasLipschitzGrad L' f g) (hL'_pos : 0 < L')
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g) (m : ℕ) (u : E) :
    let η := (1 : ℝ) / ((m + 2 : ℝ) * L')
    let c := (1 : ℝ) - (1 : ℝ) / (2 * (m + 2 : ℝ))
    0 ≤ f (u - η • g u) - fStar ∧ f (u - η • g u) - fStar ≤ f u - fStar ∧
      η * c * ‖g u‖ ^ 2 ≤ (f u - fStar) - (f (u - η • g u) - fStar) ∧
      ‖(u - η • g u) - u‖ ≤ (1 / c) * Real.sqrt (2 / μ) *
        (Real.sqrt (f u - fStar) - Real.sqrt (f (u - η • g u) - fStar)) := by
  intro η c
  have hm_pos : (0 : ℝ) < m + 2 := by positivity
  have hη_pos : 0 < η := by positivity
  have hc_ge : (3 / 4 : ℝ) ≤ c := by
    have : (1 : ℝ) / (2 * (m + 2 : ℝ)) ≤ 1 / 4 := by gcongr; linarith
    dsimp [c]; linarith
  have hc_pos : 0 < c := by linarith
  have hstep := Optimization.exact_descent_step_le hL' η u
  have hcoef : η * (2 - η * L') / 2 = η * c := by
    dsimp [η, c]; have := hm_pos.ne'; have := hL'_pos.ne'; field_simp
  rw [hcoef] at hstep
  have hsub0 : 0 ≤ f (u - η • g u) - fStar := hPL.sub_nonneg _
  have hsub1 : f (u - η • g u) - fStar ≤ f u - fStar := by
    have h0 : 0 ≤ η * c * ‖g u‖ ^ 2 := by positivity
    linarith
  have hdrop : η * c * ‖g u‖ ^ 2 ≤ (f u - fStar) - (f (u - η • g u) - fStar) := by linarith
  refine ⟨hsub0, hsub1, hdrop, ?_⟩
  set φ0 := Real.sqrt (f u - fStar); set φ1 := Real.sqrt (f (u - η • g u) - fStar)
  have hφ_sub : 0 ≤ φ0 - φ1 := sub_nonneg.2 (Real.sqrt_le_sqrt hsub1)
  rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le]
  by_cases hg0 : ‖g u‖ = 0
  · rw [hg0, mul_zero]; positivity
  · have hg_pos : 0 < ‖g u‖ := (norm_nonneg _).lt_of_ne' hg0
    have hφ1_le : φ1 ≤ φ0 := Real.sqrt_le_sqrt hsub1
    have hsq_diff : φ0 ^ 2 - φ1 ^ 2 = (f u - fStar) - (f (u - η • g u) - fStar) := by
      rw [Real.sq_sqrt (hPL.sub_nonneg u), Real.sq_sqrt hsub0]
    have hprod : η * c * ‖g u‖ ^ 2 ≤ (φ0 - φ1) * (2 * φ0) :=
      (hdrop.trans hsq_diff.symm.le).trans
        ((by ring : φ0 ^ 2 - φ1 ^ 2 = (φ0 - φ1) * (φ0 + φ1)).le.trans
          (mul_le_mul_of_nonneg_left (by linarith) hφ_sub))
    have hpl_sqrt : φ0 ≤ ‖g u‖ / Real.sqrt (2 * μ) := by
      refine le_of_sq_le_sq ?_ (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      rw [Real.sq_sqrt (hPL.sub_nonneg u), div_pow,
        Real.sq_sqrt (mul_nonneg zero_le_two hPL.pos.le), le_div_iff₀ (mul_pos two_pos hPL.pos)]
      linarith [hPL.two_mul_sub_le_norm_sq u]
    have hsqrt_div : 2 / Real.sqrt (2 * μ) = Real.sqrt (2 / μ) := by
      have hμ := hPL.pos
      have h1 : (2 : ℝ) / Real.sqrt (2 * μ) = Real.sqrt (2 * 2) / Real.sqrt (2 * μ) := by
        rw [Real.sqrt_mul_self zero_le_two]
      rw [h1, ← Real.sqrt_div (mul_nonneg zero_le_two zero_le_two)]; congr 1; field_simp
    have hη_le : η * c * ‖g u‖ ≤ (φ0 - φ1) * Real.sqrt (2 / μ) := by
      refine le_of_mul_le_mul_left ?_ hg_pos
      calc ‖g u‖ * (η * c * ‖g u‖) = η * c * ‖g u‖ ^ 2 := by ring
        _ ≤ (φ0 - φ1) * (2 * (‖g u‖ / Real.sqrt (2 * μ))) :=
            hprod.trans (mul_le_mul_of_nonneg_left (by linarith) hφ_sub)
        _ = ‖g u‖ * ((φ0 - φ1) * Real.sqrt (2 / μ)) := by rw [← hsqrt_div]; ring
    refine le_of_mul_le_mul_left ?_ hc_pos
    have hc_ne : c ≠ 0 := hc_pos.ne'
    calc c * (η * ‖g u‖) = η * c * ‖g u‖ := by ring
      _ ≤ (φ0 - φ1) * Real.sqrt (2 / μ) := hη_le
      _ = c * ((1 / c) * Real.sqrt (2 / μ) * (φ0 - φ1)) := by field_simp

private lemma exists_mem_optSet_dist_le {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (x : E) (m : ℕ) :
    ∃ xStar ∈ optSet f fStar,
      ‖x - xStar‖ ≤ (1 / (1 - 1 / (2 * (m + 2 : ℝ)))) * Real.sqrt ((2 / μ) * (f x - fStar)) := by
  have hm_pos : (0 : ℝ) < m + 2 := by positivity
  let c : ℝ := 1 - 1 / (2 * (m + 2 : ℝ))
  have hc_pos : 0 < c := by
    have : (1 : ℝ) / (2 * (m + 2 : ℝ)) ≤ 1 / 4 := by gcongr; linarith
    dsimp [c]; linarith
  rcases (hPL.sub_nonneg x).eq_or_lt with h0 | hpos
  · refine ⟨x, by rw [mem_optSet_iff]; linarith, ?_⟩
    rw [sub_self, norm_zero, ← h0, mul_zero, Real.sqrt_zero, mul_zero]
  · let L' : ℝ := max L 1
    have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
    have hL' : TauCeti.HasLipschitzGrad L' f g := hL.mono (le_max_left L 1)
    let η : ℝ := 1 / ((m + 2 : ℝ) * L'); let z : ℕ → E := fun k ↦ (fun u ↦ u - η • g u)^[k] x
    let φ : ℕ → ℝ := fun k ↦ Real.sqrt (f (z k) - fStar)
    have hstep_k : ∀ k : ℕ, ‖z (k + 1) - z k‖ ≤ (1 / c) * Real.sqrt (2 / μ) * (φ k - φ (k + 1)) :=
      fun k ↦ by
        have hzk : z (k + 1) = z k - η • g (z k) := Function.iterate_succ_apply' _ k x
        dsimp only [φ, c]; rw [hzk]; exact (pl_gd_step_bounds hL' hL'_pos hPL m (z k)).2.2.2
    have hsum_bdd : ∀ N : ℕ,
        ∑ k ∈ range N, ‖z (k + 1) - z k‖ ≤ (1 / c) * Real.sqrt (2 / μ) * φ 0 := fun N ↦ by
      calc ∑ k ∈ range N, ‖z (k + 1) - z k‖
          ≤ ∑ k ∈ range N, ((1 / c) * Real.sqrt (2 / μ) * (φ k - φ (k + 1))) :=
            Finset.sum_le_sum fun k _ ↦ hstep_k k
        _ = (1 / c) * Real.sqrt (2 / μ) * (φ 0 - φ N) := by
            rw [← Finset.mul_sum, Finset.sum_range_sub']
        _ ≤ (1 / c) * Real.sqrt (2 / μ) * φ 0 := mul_le_mul_of_nonneg_left
            (by linarith [Real.sqrt_nonneg (f (z N) - fStar)]) (by positivity)
    have h_summable : Summable (fun k : ℕ ↦ dist (z k) (z (k + 1))) :=
      summable_of_sum_range_le (fun _ ↦ dist_nonneg) fun N ↦ by
        simpa [dist_eq_norm, norm_sub_rev] using hsum_bdd N
    obtain ⟨xStar, hxStar_lim⟩ :=
      cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist h_summable)
    have hη_in : η ∈ Ioo 0 (2 / L') :=
      ⟨by positivity, by rw [div_lt_div_iff₀ (mul_pos hm_pos hL'_pos) hL'_pos]; nlinarith⟩
    have hrate : ∀ k : ℕ,
        f (z k) - fStar ≤ (1 - 2 * μ * η * (1 - η * L' / 2)) ^ k * (f x - fStar) :=
      fun k ↦ (TauCeti.sub_le_pow_mul_of_isPolyakLojasiewicz hL'_pos
        hL'.apply_le_add_inner_add_div_norm_sq hPL hη_in x k).2.2
    have hc_pos_rate := (TauCeti.sub_le_pow_mul_of_isPolyakLojasiewicz hL'_pos
      hL'.apply_le_add_inner_add_div_norm_sq hPL hη_in x 0).1
    have h1c_nonneg : 0 ≤ 1 - 2 * μ * η * (1 - η * L' / 2) := by
      have h1 := (TauCeti.sub_le_pow_mul_of_isPolyakLojasiewicz hL'_pos
        hL'.apply_le_add_inner_add_div_norm_sq hPL hη_in x 1).2.1
      have h2 := hrate 1; simp only [pow_one] at h2
      exact nonneg_of_mul_nonneg_left (h1.trans h2) hpos
    have hpow_lim : Tendsto
        (fun k : ℕ ↦ (1 - 2 * μ * η * (1 - η * L' / 2)) ^ k * (f x - fStar)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1c_nonneg (by linarith)).mul_const
        (f x - fStar)
    have hf_lim : Tendsto (fun k : ℕ ↦ f (z k) - fStar) atTop (𝓝 (f xStar - fStar)) :=
      (hL.continuous.tendsto xStar |>.comp hxStar_lim).sub_const fStar
    have hle_zero := le_of_tendsto_of_tendsto hf_lim hpow_lim (Eventually.of_forall hrate)
    refine ⟨xStar, by rw [mem_optSet_iff]; linarith [hPL.le_apply xStar], ?_⟩
    refine le_of_tendsto ((tendsto_const_nhds.sub hxStar_lim).norm)
      (Eventually.of_forall fun N ↦ ?_)
    have htri : ‖x - z N‖ ≤ ∑ k ∈ range N, ‖z (k + 1) - z k‖ := by
      simpa [z, dist_eq_norm, norm_sub_rev] using dist_le_range_sum_dist z N
    refine htri.trans ((hsum_bdd N).trans ?_)
    have hz0 : f (z 0) - fStar = f x - fStar := rfl
    rw [mul_assoc]; dsimp [φ]
    rw [← Real.sqrt_mul (div_nonneg zero_le_two hPL.pos.le), hz0]

/-- Under smoothness and the Polyak–Łojasiewicz condition on a complete inner product space,
`optSet f fStar` is nonempty. -/
theorem optSet_nonempty {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g) :
    (optSet f fStar).Nonempty :=
  let ⟨xStar, hxStar, _⟩ := exists_mem_optSet_dist_le hL hPL 0 0; ⟨xStar, hxStar⟩

/-- Under smoothness and the Polyak–Łojasiewicz condition on a complete inner product space,
`sInf (Set.range f) = fStar`. -/
theorem sInf_range_eq_of_isPolyakLojasiewicz {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g) :
    sInf (Set.range f) = fStar := by
  obtain ⟨xStar, hxStar⟩ := optSet_nonempty hL hPL; exact le_antisymm
    (csInf_le ⟨fStar, by rintro _ ⟨x, rfl⟩; exact hPL.le_apply x⟩ ⟨xStar, hxStar⟩)
    (le_csInf (Set.range_nonempty f) (by rintro _ ⟨x, rfl⟩; exact hPL.le_apply x))

/-- **PL implies Quadratic Growth (QG) for the distance to `optSet f fStar`:**
`Metric.infDist x (optSet f fStar) ^ 2 ≤ (2 / μ) * (f x - fStar)`. -/
theorem infDist_optSet_sq_le {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (x : E) : Metric.infDist x (optSet f fStar) ^ 2 ≤ (2 / μ) * (f x - fStar) := by
  have hle_m : ∀ m : ℕ, Metric.infDist x (optSet f fStar) ≤
      (1 / (1 - 1 / (2 * (m + 2 : ℝ)))) * Real.sqrt ((2 / μ) * (f x - fStar)) := fun m ↦ by
    obtain ⟨xStar, hxStar, hdist⟩ := exists_mem_optSet_dist_le hL hPL x m
    exact (Metric.infDist_le_dist_of_mem hxStar).trans (by rwa [dist_eq_norm])
  have ht1 : Tendsto (fun m : ℕ ↦ (2 * (m + 2 : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.pos_mul_atTop zero_lt_two
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have ht2 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / (2 * (m + 2 : ℝ))) atTop (𝓝 (1 - 0)) := by
    simpa only [one_div] using tendsto_const_nhds.sub ht1
  have hlim : Tendsto
      (fun m : ℕ ↦ (1 / (1 - 1 / (2 * (m + 2 : ℝ)))) * Real.sqrt ((2 / μ) * (f x - fStar)))
      atTop (𝓝 ((1 / (1 - 0)) * Real.sqrt ((2 / μ) * (f x - fStar)))) :=
    (tendsto_const_nhds.div ht2 (by norm_num)).mul_const _
  rw [sub_zero, div_one, one_mul] at hlim
  have hsq :=
    pow_le_pow_left₀ Metric.infDist_nonneg (ge_of_tendsto hlim (Eventually.of_forall hle_m)) 2
  rwa [Real.sq_sqrt (mul_nonneg (div_nonneg zero_le_two hPL.pos.le) (hPL.sub_nonneg x))] at hsq
end PLToQGProof

section NearestOpt
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- Nearest optimal solution `x^* ∈ optSet f fStar` to `x` on a proper real inner product
space (`NodeVec d` or `PiLp 2 (fun _ : Fin n ↦ NodeVec d)`). -/
noncomputable def nearestOpt {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (x : E) : E :=
  ((isClosed_optSet hL).exists_infDist_eq_dist (optSet_nonempty hL hPL) x).choose

private lemma nearestOpt_spec {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (x : E) : nearestOpt hL hPL x ∈ optSet f fStar ∧
      Metric.infDist x (optSet f fStar) = dist x (nearestOpt hL hPL x) :=
  ((isClosed_optSet hL).exists_infDist_eq_dist (optSet_nonempty hL hPL) x).choose_spec

/-- The point `nearestOpt hL hPL x` lies in `optSet f fStar`. -/
theorem nearestOpt_mem_optSet {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (x : E) : nearestOpt hL hPL x ∈ optSet f fStar := (nearestOpt_spec hL hPL x).1

/-- Objective value at `nearestOpt hL hPL x` equals `fStar`. -/
theorem apply_nearestOpt {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (x : E) : f (nearestOpt hL hPL x) = fStar := mem_optSet_iff.1 (nearestOpt_mem_optSet hL hPL x)

/-- Gradient at `nearestOpt hL hPL x` vanishes. -/
theorem grad_nearestOpt {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (x : E) : g (nearestOpt hL hPL x) = 0 :=
  grad_eq_zero_of_mem_optSet hL hPL (nearestOpt_mem_optSet hL hPL x)

/-- Distance to `nearestOpt hL hPL x` equals the metric inf-distance to `optSet f fStar`. -/
theorem norm_sub_nearestOpt_eq_infDist {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (x : E) : ‖x - nearestOpt hL hPL x‖ = Metric.infDist x (optSet f fStar) := by
  rw [← dist_eq_norm, (nearestOpt_spec hL hPL x).2]

/-- Minimality of `‖x - nearestOpt hL hPL x‖` among all `z ∈ optSet f fStar`. -/
theorem norm_sub_nearestOpt_le {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (x : E) {z : E} (hz : z ∈ optSet f fStar) : ‖x - nearestOpt hL hPL x‖ ≤ ‖x - z‖ := by
  rw [norm_sub_nearestOpt_eq_infDist, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hz

/-- **Quadratic Growth (QG):** `‖x - nearestOpt hL hPL x‖ ^ 2 ≤ (2 / μ) * (f x - fStar)`. -/
theorem norm_sub_nearestOpt_sq_le {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (x : E) : ‖x - nearestOpt hL hPL x‖ ^ 2 ≤ (2 / μ) * (f x - fStar) := by
  rw [norm_sub_nearestOpt_eq_infDist]; exact infDist_optSet_sq_le hL hPL x
end NearestOpt

section GradSteps
/-- Logarithmic iteration count `⌈(L / μ) * log (gap / ε)⌉` for PL linear convergence. -/
noncomputable def gradSteps (L μ gap ε : ℝ) : ℕ := Nat.ceil ((L / μ) * Real.log (gap / ε))

/-- Defining formula for `gradSteps`. -/
theorem gradSteps_def (L μ gap ε : ℝ) :
    gradSteps L μ gap ε = Nat.ceil ((L / μ) * Real.log (gap / ε)) := rfl

/-- Monotonicity of `gradSteps` in the initial suboptimality gap `gap₁ ≤ gap₂`. -/
theorem gradSteps_mono_gap {L μ gap₁ gap₂ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε)
    (h0 : 0 ≤ gap₁) (hle : gap₁ ≤ gap₂) : gradSteps L μ gap₁ ε ≤ gradSteps L μ gap₂ ε := by
  rcases le_or_gt gap₁ ε with hsmall | hbig
  · have hlog : Real.log (gap₁ / ε) ≤ 0 := by
      rcases h0.eq_or_lt with rfl | hpos
      · simp
      · exact Real.log_nonpos (div_nonneg hpos.le hε.le) ((div_le_one hε).2 hsmall)
    rw [gradSteps_def, Nat.ceil_eq_zero.2 (mul_nonpos_of_nonneg_of_nonpos (div_pos hL hμ).le hlog)]
    exact Nat.zero_le _
  · refine Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ (div_pos hL hμ).le)
    exact Real.log_le_log (div_pos (hε.trans hbig) hε) (div_le_div_of_nonneg_right hle hε.le)

/-- Linear PL decay guarantee: whenever `gradSteps L μ gap ε ≤ N`, `(1 - μ / L) ^ N * gap ≤ ε`. -/
theorem pow_one_sub_div_mul_le_of_gradSteps_le {L μ gap ε : ℝ} {N : ℕ}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hgap : 0 ≤ gap) (hε : 0 < ε)
    (hN : gradSteps L μ gap ε ≤ N) : (1 - μ / L) ^ N * gap ≤ ε := by
  have h1_nonneg : 0 ≤ 1 - μ / L := sub_nonneg.2 ((div_le_one hL).2 hμL)
  have h1_le_one : 1 - μ / L ≤ 1 := by linarith [div_nonneg hμ.le hL.le]
  rcases le_or_gt gap ε with hsmall | hbig
  · exact (mul_le_mul_of_nonneg_right (pow_le_one₀ h1_nonneg h1_le_one) hgap).trans
      ((one_mul gap).le.trans hsmall)
  · have hgap_pos : 0 < gap := hε.trans hbig
    have hceil_pos : 0 < (L / μ) * Real.log (gap / ε) :=
      mul_pos (div_pos hL hμ) (Real.log_pos ((one_lt_div hε).2 hbig))
    have hle_N : (L / μ) * Real.log (gap / ε) ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hN)
    have hN_pos : 1 ≤ N := Nat.succ_le_of_lt (Nat.cast_pos.1 (hceil_pos.trans_le hle_N))
    rcases hμL.eq_or_lt with rfl | _
    · rw [div_self hμ.ne', sub_self, zero_pow (by omega : N ≠ 0), zero_mul]; exact hε.le
    · have hexp_bound : 1 - μ / L ≤ Real.exp (-(μ / L)) := by
        linarith [Real.add_one_le_exp (-(μ / L))]
      have hpow_le : (1 - μ / L) ^ N ≤ Real.exp (-(N : ℝ) * (μ / L)) :=
        (pow_le_pow_left₀ h1_nonneg hexp_bound N).trans_eq
          ((Real.exp_nat_mul (-(μ / L)) N).symm.trans (by ring_nf))
      have hlog_le : Real.log (gap / ε) ≤ (N : ℝ) * (μ / L) := by
        have hmul := mul_le_mul_of_nonneg_left hle_N (div_pos hμ hL).le
        have hcancel : (μ / L) * (L / μ) = 1 := by
          have := hL.ne'; have := hμ.ne'; field_simp
        rwa [← mul_assoc, hcancel, one_mul, mul_comm] at hmul
      refine (mul_le_mul_of_nonneg_right hpow_le hgap).trans ?_
      calc Real.exp (-(N : ℝ) * (μ / L)) * gap
          ≤ Real.exp (-Real.log (gap / ε)) * gap :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hgap
        _ = ε := by
            rw [Real.exp_neg, Real.exp_log (div_pos hgap_pos hε)]
            have := hε.ne'; have := hgap_pos.ne'; field_simp
end GradSteps
end PLToQG

/-! ### 3. Saddle-Point Block Smoothness -/

section SaddleSmoothness
section BlockDefs
variable {Ex Ey : Type*} [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]

/-- Saddle-point block Lipschitz smoothness: `φ : Ex → Ey → ℝ` has partial gradients `gx` and `gy`
satisfying block Lipschitz bounds
`‖gx x₁ y₁ - gx x₂ y₂‖ ≤ Lxx * ‖x₁ - x₂‖ + Lxy * ‖y₁ - y₂‖` and
`‖gy x₁ y₁ - gy x₂ y₂‖ ≤ Lyx * ‖x₁ - x₂‖ + Lyy * ‖y₁ - y₂‖`. -/
def IsBlockSmooth (Lxx Lxy Lyx Lyy : ℝ) (φ : Ex → Ey → ℝ)
    (gx : Ex → Ey → Ex) (gy : Ex → Ey → Ey) : Prop :=
  0 ≤ Lxx ∧ 0 ≤ Lxy ∧ 0 ≤ Lyx ∧ 0 ≤ Lyy ∧
    (∀ x : Ex, ∀ y : Ey, HasFDerivAt (fun x' ↦ φ x' y) (innerSL ℝ (gx x y)) x) ∧
    (∀ x : Ex, ∀ y : Ey, HasFDerivAt (fun y' ↦ φ x y') (innerSL ℝ (gy x y)) y) ∧
    (∀ x₁ x₂ : Ex, ∀ y₁ y₂ : Ey, ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ Lxx * ‖x₁ - x₂‖ + Lxy * ‖y₁ - y₂‖) ∧
    (∀ x₁ x₂ : Ex, ∀ y₁ y₂ : Ey, ‖gy x₁ y₁ - gy x₂ y₂‖ ≤ Lyx * ‖x₁ - x₂‖ + Lyy * ‖y₁ - y₂‖)

/-- Defining formula for `IsBlockSmooth`. -/
theorem isBlockSmooth_def (Lxx Lxy Lyx Lyy : ℝ) (φ : Ex → Ey → ℝ)
    (gx : Ex → Ey → Ex) (gy : Ex → Ey → Ey) :
    IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy =
      (0 ≤ Lxx ∧ 0 ≤ Lxy ∧ 0 ≤ Lyx ∧ 0 ≤ Lyy ∧
        (∀ x : Ex, ∀ y : Ey, HasFDerivAt (fun x' ↦ φ x' y) (innerSL ℝ (gx x y)) x) ∧
        (∀ x : Ex, ∀ y : Ey, HasFDerivAt (fun y' ↦ φ x y') (innerSL ℝ (gy x y)) y) ∧
        (∀ x₁ x₂ : Ex, ∀ y₁ y₂ : Ey,
          ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ Lxx * ‖x₁ - x₂‖ + Lxy * ‖y₁ - y₂‖) ∧
        (∀ x₁ x₂ : Ex, ∀ y₁ y₂ : Ey,
          ‖gy x₁ y₁ - gy x₂ y₂‖ ≤ Lyx * ‖x₁ - x₂‖ + Lyy * ‖y₁ - y₂‖)) := rfl

/-- Characterization of `IsBlockSmooth`. -/
@[simp, grind =]
theorem isBlockSmooth_iff {Lxx Lxy Lyx Lyy : ℝ} {φ : Ex → Ey → ℝ}
    {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey} :
    IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy ↔
      0 ≤ Lxx ∧ 0 ≤ Lxy ∧ 0 ≤ Lyx ∧ 0 ≤ Lyy ∧
        (∀ x : Ex, ∀ y : Ey, HasFDerivAt (fun x' ↦ φ x' y) (innerSL ℝ (gx x y)) x) ∧
        (∀ x : Ex, ∀ y : Ey, HasFDerivAt (fun y' ↦ φ x y') (innerSL ℝ (gy x y)) y) ∧
        (∀ x₁ x₂ : Ex, ∀ y₁ y₂ : Ey,
          ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ Lxx * ‖x₁ - x₂‖ + Lxy * ‖y₁ - y₂‖) ∧
        (∀ x₁ x₂ : Ex, ∀ y₁ y₂ : Ey,
          ‖gy x₁ y₁ - gy x₂ y₂‖ ≤ Lyx * ‖x₁ - x₂‖ + Lyy * ‖y₁ - y₂‖) := Iff.rfl

namespace IsBlockSmooth

/-- First-variable slice `x ↦ φ x y` has `Lxx`-Lipschitz gradient `x ↦ gx x y`. -/
theorem hasLipschitzGrad_fst {Lxx Lxy Lyx Lyy : ℝ} {φ : Ex → Ey → ℝ}
    {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (h : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (y : Ey) :
    TauCeti.HasLipschitzGrad Lxx (fun x ↦ φ x y) (fun x ↦ gx x y) :=
  ⟨h.1, fun x ↦ h.2.2.2.2.1 x y, fun x₁ x₂ ↦ by simpa using h.2.2.2.2.2.2.1 x₁ x₂ y y⟩

/-- Second-variable slice `y ↦ φ x y` has `Lyy`-Lipschitz gradient `y ↦ gy x y`. -/
theorem hasLipschitzGrad_snd {Lxx Lxy Lyx Lyy : ℝ} {φ : Ex → Ey → ℝ}
    {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (h : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (x : Ex) :
    TauCeti.HasLipschitzGrad Lyy (fun y ↦ φ x y) (fun y ↦ gy x y) :=
  ⟨h.2.2.2.1, fun y ↦ h.2.2.2.2.2.1 x y, fun y₁ y₂ ↦ by simpa using h.2.2.2.2.2.2.2 x x y₁ y₂⟩

/-- Negated second-variable slice `y ↦ -φ x y` has `Lyy`-Lipschitz gradient `y ↦ -gy x y`. -/
theorem hasLipschitzGrad_neg_snd {Lxx Lxy Lyx Lyy : ℝ} {φ : Ex → Ey → ℝ}
    {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (h : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (x : Ex) :
    TauCeti.HasLipschitzGrad Lyy (fun y ↦ -φ x y) (fun y ↦ -gy x y) :=
  (h.hasLipschitzGrad_snd x).neg

/-- Joint continuity of `gx` on `Ex × Ey`. -/
theorem continuous_gradX {Lxx Lxy Lyx Lyy : ℝ} {φ : Ex → Ey → ℝ}
    {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (h : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) : Continuous (Function.uncurry gx) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Lxx + Lxy)) fun p q ↦ ?_).continuous
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
    Real.coe_toNNReal _ (add_nonneg h.1 h.2.1)]
  have hx : ‖p.1 - q.1‖ ≤ dist p q := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have hy : ‖p.2 - q.2‖ ≤ dist p q := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  calc dist (gx p.1 p.2) (gx q.1 q.2) = ‖gx p.1 p.2 - gx q.1 q.2‖ := dist_eq_norm _ _
    _ ≤ Lxx * ‖p.1 - q.1‖ + Lxy * ‖p.2 - q.2‖ := h.2.2.2.2.2.2.1 p.1 q.1 p.2 q.2
    _ ≤ (Lxx + Lxy) * dist p q := by nlinarith [h.1, h.2.1]

/-- Joint continuity of `gy` on `Ex × Ey`. -/
theorem continuous_gradY {Lxx Lxy Lyx Lyy : ℝ} {φ : Ex → Ey → ℝ}
    {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (h : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) : Continuous (Function.uncurry gy) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Lyx + Lyy)) fun p q ↦ ?_).continuous
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
    Real.coe_toNNReal _ (add_nonneg h.2.2.1 h.2.2.2.1)]
  have hx : ‖p.1 - q.1‖ ≤ dist p q := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have hy : ‖p.2 - q.2‖ ≤ dist p q := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  calc dist (gy p.1 p.2) (gy q.1 q.2) = ‖gy p.1 p.2 - gy q.1 q.2‖ := dist_eq_norm _ _
    _ ≤ Lyx * ‖p.1 - q.1‖ + Lyy * ‖p.2 - q.2‖ := h.2.2.2.2.2.2.2 p.1 q.1 p.2 q.2
    _ ≤ (Lyx + Lyy) * dist p q := by nlinarith [h.2.2.1, h.2.2.2.1]

/-- Joint Fréchet differentiability of `Function.uncurry φ` at `(x, y)` with derivative
`ContinuousLinearMap.coprod (innerSL ℝ (gx x y)) (innerSL ℝ (gy x y))`. -/
theorem hasFDerivAt {Lxx Lxy Lyx Lyy : ℝ} {φ : Ex → Ey → ℝ}
    {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (h : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (x : Ex) (y : Ey) :
    HasFDerivAt (Function.uncurry φ)
      ((innerSL ℝ (gx x y)).coprod (innerSL ℝ (gy x y))) (x, y) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  set C : ℝ := Lxx / 2 + Lyy / 2 + Lxy + 1
  have hC_pos : 0 < C := by
    have := h.1; have := h.2.1; have := h.2.2.2.1; change 0 < Lxx / 2 + Lyy / 2 + Lxy + 1; linarith
  have hbound : ∀ dx : Ex, ∀ dy : Ey,
      |φ (x + dx) (y + dy) - φ x y - (⟪gx x y, dx⟫ + ⟪gy x y, dy⟫)| ≤ C * (max ‖dx‖ ‖dy‖) ^ 2 := by
    intro dx dy
    have hx_sand := (h.hasLipschitzGrad_fst (y + dy)).abs_sub_sub_inner_le x (x + dx)
    rw [add_sub_cancel_left] at hx_sand
    have hy_sand := (h.hasLipschitzGrad_snd x).abs_sub_sub_inner_le y (y + dy)
    rw [add_sub_cancel_left] at hy_sand
    have hgrad_x := h.2.2.2.2.2.2.1 x x (y + dy) y
    rw [sub_self, norm_zero, mul_zero, zero_add, add_sub_cancel_left] at hgrad_x
    have hcross : |⟪gx x (y + dy), dx⟫ - ⟪gx x y, dx⟫| ≤ Lxy * ‖dy‖ * ‖dx‖ := by
      rw [← inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgrad_x (norm_nonneg _))
    have hid : φ (x + dx) (y + dy) - φ x y - (⟪gx x y, dx⟫ + ⟪gy x y, dy⟫) =
        (φ (x + dx) (y + dy) - φ x (y + dy) - ⟪gx x (y + dy), dx⟫) +
          (⟪gx x (y + dy), dx⟫ - ⟪gx x y, dx⟫) + (φ x (y + dy) - φ x y - ⟪gy x y, dy⟫) := by ring
    have htri1 := abs_add_le
      ((φ (x + dx) (y + dy) - φ x (y + dy) - ⟪gx x (y + dy), dx⟫) +
        (⟪gx x (y + dy), dx⟫ - ⟪gx x y, dx⟫)) (φ x (y + dy) - φ x y - ⟪gy x y, dy⟫)
    have htri2 := abs_add_le (φ (x + dx) (y + dy) - φ x (y + dy) - ⟪gx x (y + dy), dx⟫)
      (⟪gx x (y + dy), dx⟫ - ⟪gx x y, dx⟫)
    have hsum_abs : |φ (x + dx) (y + dy) - φ x y - (⟪gx x y, dx⟫ + ⟪gy x y, dy⟫)| ≤
        Lxx / 2 * ‖dx‖ ^ 2 + Lxy * ‖dy‖ * ‖dx‖ + Lyy / 2 * ‖dy‖ ^ 2 := by rw [hid]; linarith
    have hm1 : ‖dx‖ ≤ max ‖dx‖ ‖dy‖ := le_max_left _ _
    have hm2 : ‖dy‖ ≤ max ‖dx‖ ‖dy‖ := le_max_right _ _
    have hmul_xy : ‖dy‖ * ‖dx‖ ≤ (max ‖dx‖ ‖dy‖) ^ 2 := by
      rw [sq]; exact mul_le_mul hm2 hm1 (norm_nonneg _) (le_trans (norm_nonneg _) hm2)
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm1 2)
      (div_nonneg h.1 zero_le_two)
    have h2 : Lxy * ‖dy‖ * ‖dx‖ ≤ Lxy * (max ‖dx‖ ‖dy‖) ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmul_xy h.2.1
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm2 2)
      (div_nonneg h.2.2.2.1 zero_le_two)
    have h4 : 0 ≤ (max ‖dx‖ ‖dy‖) ^ 2 := sq_nonneg _
    have hleC : Lxx / 2 * (max ‖dx‖ ‖dy‖) ^ 2 + Lxy * (max ‖dx‖ ‖dy‖) ^ 2 +
        Lyy / 2 * (max ‖dx‖ ‖dy‖) ^ 2 ≤ C * (max ‖dx‖ ‖dy‖) ^ 2 := by dsimp [C]; linarith
    linarith
  filter_upwards [Metric.ball_mem_nhds (0 : Ex × Ey) (div_pos hε hC_pos)] with d hd
  rw [mem_ball_zero_iff, Prod.norm_def] at hd
  have hlt : C * max ‖d.1‖ ‖d.2‖ < ε := by
    simpa only [mul_comm] using (lt_div_iff₀ hC_pos).1 hd
  change |φ (x + d.1) (y + d.2) - φ x y - (⟪gx x y, d.1⟫ + ⟪gy x y, d.2⟫)| ≤ ε * max ‖d.1‖ ‖d.2‖
  calc |φ (x + d.1) (y + d.2) - φ x y - (⟪gx x y, d.1⟫ + ⟪gy x y, d.2⟫)|
      ≤ (C * max ‖d.1‖ ‖d.2‖) * max ‖d.1‖ ‖d.2‖ := by simpa [sq, mul_assoc] using hbound d.1 d.2
    _ ≤ ε * max ‖d.1‖ ‖d.2‖ :=
        mul_le_mul_of_nonneg_right hlt.le (le_trans (norm_nonneg _) (le_max_left _ _))

/-- Joint continuity of `Function.uncurry φ` on `Ex × Ey`. -/
theorem continuous {Lxx Lxy Lyx Lyy : ℝ} {φ : Ex → Ey → ℝ}
    {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (h : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) : Continuous (Function.uncurry φ) :=
  continuous_iff_continuousAt.2 fun p ↦ (h.hasFDerivAt p.1 p.2).continuousAt
end IsBlockSmooth
end BlockDefs

section SaddleSums
/-- Average saddle objective `φ(x, y) = n⁻¹ * ∑ i, φ i x y`. -/
noncomputable def sumSaddle {Ex Ey : Type*} {n : ℕ} (φ : Fin n → Ex → Ey → ℝ) (x : Ex) (y : Ey) :
    ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, φ i x y
/-- Defining formula for `sumSaddle`. -/
theorem sumSaddle_def {Ex Ey : Type*} {n : ℕ} (φ : Fin n → Ex → Ey → ℝ) (x : Ex) (y : Ey) :
    sumSaddle φ x y = (n : ℝ)⁻¹ * ∑ i : Fin n, φ i x y := rfl
/-- Evaluation of `sumSaddle`. -/
@[simp, grind =] theorem sumSaddle_apply {Ex Ey : Type*} {n : ℕ} (φ : Fin n → Ex → Ey → ℝ)
    (x : Ex) (y : Ey) : sumSaddle φ x y = (n : ℝ)⁻¹ * ∑ i : Fin n, φ i x y := rfl

/-- Average `x`-gradient `n⁻¹ • ∑ i, gx i x y`. -/
noncomputable def sumGradX {Ex Ey : Type*} [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
    {n : ℕ} (gx : Fin n → Ex → Ey → Ex) (x : Ex) (y : Ey) : Ex := (n : ℝ)⁻¹ • ∑ i : Fin n, gx i x y
/-- Defining formula for `sumGradX`. -/
theorem sumGradX_def {Ex Ey : Type*} [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
    {n : ℕ} (gx : Fin n → Ex → Ey → Ex) (x : Ex) (y : Ey) :
    sumGradX gx x y = (n : ℝ)⁻¹ • ∑ i : Fin n, gx i x y := rfl
/-- Evaluation of `sumGradX`. -/
@[simp, grind =] theorem sumGradX_apply {Ex Ey : Type*} [NormedAddCommGroup Ex]
    [InnerProductSpace ℝ Ex] {n : ℕ} (gx : Fin n → Ex → Ey → Ex) (x : Ex) (y : Ey) :
    sumGradX gx x y = (n : ℝ)⁻¹ • ∑ i : Fin n, gx i x y := rfl

/-- Average `y`-gradient `n⁻¹ • ∑ i, gy i x y`. -/
noncomputable def sumGradY {Ex Ey : Type*} [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]
    {n : ℕ} (gy : Fin n → Ex → Ey → Ey) (x : Ex) (y : Ey) : Ey := (n : ℝ)⁻¹ • ∑ i : Fin n, gy i x y
/-- Defining formula for `sumGradY`. -/
theorem sumGradY_def {Ex Ey : Type*} [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]
    {n : ℕ} (gy : Fin n → Ex → Ey → Ey) (x : Ex) (y : Ey) :
    sumGradY gy x y = (n : ℝ)⁻¹ • ∑ i : Fin n, gy i x y := rfl
/-- Evaluation of `sumGradY`. -/
@[simp, grind =] theorem sumGradY_apply {Ex Ey : Type*} [NormedAddCommGroup Ey]
    [InnerProductSpace ℝ Ey] {n : ℕ} (gy : Fin n → Ex → Ey → Ey) (x : Ex) (y : Ey) :
    sumGradY gy x y = (n : ℝ)⁻¹ • ∑ i : Fin n, gy i x y := rfl

/-- Stacked saddle objective `Φ(X, Y) = ∑ i, φ i (X i) (Y i)`. -/
def stackedSaddle {Ex Ey : Type*} {n : ℕ} (φ : Fin n → Ex → Ey → ℝ)
    (X : PiLp 2 fun _ : Fin n ↦ Ex) (Y : PiLp 2 fun _ : Fin n ↦ Ey) : ℝ :=
  ∑ i : Fin n, φ i (X i) (Y i)
/-- Defining formula for `stackedSaddle`. -/
theorem stackedSaddle_def {Ex Ey : Type*} {n : ℕ} (φ : Fin n → Ex → Ey → ℝ)
    (X : PiLp 2 fun _ : Fin n ↦ Ex) (Y : PiLp 2 fun _ : Fin n ↦ Ey) :
    stackedSaddle φ X Y = ∑ i : Fin n, φ i (X i) (Y i) := rfl
/-- Evaluation of `stackedSaddle`. -/
@[simp, grind =] theorem stackedSaddle_apply {Ex Ey : Type*} {n : ℕ} (φ : Fin n → Ex → Ey → ℝ)
    (X : PiLp 2 fun _ : Fin n ↦ Ex) (Y : PiLp 2 fun _ : Fin n ↦ Ey) :
    stackedSaddle φ X Y = ∑ i : Fin n, φ i (X i) (Y i) := rfl

/-- Stacked `x`-gradient `(WithLp.toLp 2 fun i ↦ gx i (X i) (Y i))`. -/
def stackedGradX {Ex Ey : Type*} {n : ℕ} (gx : Fin n → Ex → Ey → Ex)
    (X : PiLp 2 fun _ : Fin n ↦ Ex) (Y : PiLp 2 fun _ : Fin n ↦ Ey) :
    PiLp 2 fun _ : Fin n ↦ Ex := WithLp.toLp 2 fun i ↦ gx i (X i) (Y i)
/-- Defining formula for `stackedGradX`. -/
theorem stackedGradX_def {Ex Ey : Type*} {n : ℕ} (gx : Fin n → Ex → Ey → Ex)
    (X : PiLp 2 fun _ : Fin n ↦ Ex) (Y : PiLp 2 fun _ : Fin n ↦ Ey) :
    stackedGradX gx X Y = WithLp.toLp 2 fun i ↦ gx i (X i) (Y i) := rfl
/-- Coordinate evaluation of `stackedGradX`. -/
@[simp, grind =] theorem stackedGradX_apply {Ex Ey : Type*} {n : ℕ} (gx : Fin n → Ex → Ey → Ex)
    (X : PiLp 2 fun _ : Fin n ↦ Ex) (Y : PiLp 2 fun _ : Fin n ↦ Ey) (i : Fin n) :
    stackedGradX gx X Y i = gx i (X i) (Y i) := rfl

/-- Stacked `y`-gradient `(WithLp.toLp 2 fun i ↦ gy i (X i) (Y i))`. -/
def stackedGradY {Ex Ey : Type*} {n : ℕ} (gy : Fin n → Ex → Ey → Ey)
    (X : PiLp 2 fun _ : Fin n ↦ Ex) (Y : PiLp 2 fun _ : Fin n ↦ Ey) :
    PiLp 2 fun _ : Fin n ↦ Ey := WithLp.toLp 2 fun i ↦ gy i (X i) (Y i)
/-- Defining formula for `stackedGradY`. -/
theorem stackedGradY_def {Ex Ey : Type*} {n : ℕ} (gy : Fin n → Ex → Ey → Ey)
    (X : PiLp 2 fun _ : Fin n ↦ Ex) (Y : PiLp 2 fun _ : Fin n ↦ Ey) :
    stackedGradY gy X Y = WithLp.toLp 2 fun i ↦ gy i (X i) (Y i) := rfl
/-- Coordinate evaluation of `stackedGradY`. -/
@[simp, grind =] theorem stackedGradY_apply {Ex Ey : Type*} {n : ℕ} (gy : Fin n → Ex → Ey → Ey)
    (X : PiLp 2 fun _ : Fin n ↦ Ex) (Y : PiLp 2 fun _ : Fin n ↦ Ey) (i : Fin n) :
    stackedGradY gy X Y i = gy i (X i) (Y i) := rfl

section SaddleFamily
variable {Ex Ey : Type*} [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]

/-- Local block smoothness family across all agents: every agent `i` satisfies `IsBlockSmooth` with
strictly positive constants `Lxx i, Lxy i, Lyx i, Lyy i`. -/
def IsLocalBlockSmoothFamily {n : ℕ} (Lxx Lxy Lyx Lyy : Fin n → ℝ)
    (φ : Fin n → Ex → Ey → ℝ) (gx : Fin n → Ex → Ey → Ex) (gy : Fin n → Ex → Ey → Ey) : Prop :=
  ∀ i : Fin n, 0 < Lxx i ∧ 0 < Lxy i ∧ 0 < Lyx i ∧ 0 < Lyy i ∧
    IsBlockSmooth (Lxx i) (Lxy i) (Lyx i) (Lyy i) (φ i) (gx i) (gy i)
/-- Defining condition for `IsLocalBlockSmoothFamily`. -/
theorem isLocalBlockSmoothFamily_def {n : ℕ} (Lxx Lxy Lyx Lyy : Fin n → ℝ)
    (φ : Fin n → Ex → Ey → ℝ) (gx : Fin n → Ex → Ey → Ex) (gy : Fin n → Ex → Ey → Ey) :
    IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy =
      (∀ i : Fin n, 0 < Lxx i ∧ 0 < Lxy i ∧ 0 < Lyx i ∧ 0 < Lyy i ∧
        IsBlockSmooth (Lxx i) (Lxy i) (Lyx i) (Lyy i) (φ i) (gx i) (gy i)) := rfl
/-- Characterization of `IsLocalBlockSmoothFamily`. -/
@[simp, grind =] theorem isLocalBlockSmoothFamily_iff {n : ℕ} {Lxx Lxy Lyx Lyy : Fin n → ℝ}
    {φ : Fin n → Ex → Ey → ℝ} {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey} :
    IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy ↔
      ∀ i : Fin n, 0 < Lxx i ∧ 0 < Lxy i ∧ 0 < Lyx i ∧ 0 < Lyy i ∧
        IsBlockSmooth (Lxx i) (Lxy i) (Lyx i) (Lyy i) (φ i) (gx i) (gy i) := Iff.rfl

/-- Average saddle objective `sumSaddle φ` satisfies `IsBlockSmooth` with `globalLip` constants. -/
theorem IsLocalBlockSmoothFamily.isBlockSmooth_sumSaddle {n : ℕ}
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    (h : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy) :
    IsBlockSmooth (globalLip Lxx) (globalLip Lxy) (globalLip Lyx) (globalLip Lyy)
      (sumSaddle φ) (sumGradX gx) (sumGradY gy) := by
  refine ⟨globalLip_nonneg fun i ↦ (h i).1.le, globalLip_nonneg fun i ↦ (h i).2.1.le,
    globalLip_nonneg fun i ↦ (h i).2.2.1.le, globalLip_nonneg fun i ↦ (h i).2.2.2.1.le,
    fun x y ↦ ?_, fun x y ↦ ?_, fun x₁ x₂ y₁ y₂ ↦ ?_, fun x₁ x₂ y₁ y₂ ↦ ?_⟩
  · have hsmul := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (h i).2.2.2.2.2.2.2.2.1 x y).const_smul (n : ℝ)⁻¹
    have hlin : (n : ℝ)⁻¹ • (∑ i : Fin n, innerSL ℝ (gx i x y)) = innerSL ℝ (sumGradX gx x y) := by
      ext v; simp [sumGradX_apply]
    change HasFDerivAt ((n : ℝ)⁻¹ • fun z ↦ ∑ i : Fin n, φ i z y) (innerSL ℝ (sumGradX gx x y)) x
    rwa [← hlin]
  · have hsmul := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (h i).2.2.2.2.2.2.2.2.2.1 x y).const_smul (n : ℝ)⁻¹
    have hlin : (n : ℝ)⁻¹ • (∑ i : Fin n, innerSL ℝ (gy i x y)) = innerSL ℝ (sumGradY gy x y) := by
      ext v; simp [sumGradY_apply]
    change HasFDerivAt ((n : ℝ)⁻¹ • fun z ↦ ∑ i : Fin n, φ i x z) (innerSL ℝ (sumGradY gy x y)) y
    rw [← hlin]; exact hsmul
  · calc ‖sumGradX gx x₁ y₁ - sumGradX gx x₂ y₂‖
        = (n : ℝ)⁻¹ * ‖∑ i : Fin n, (gx i x₁ y₁ - gx i x₂ y₂)‖ := by
          simp only [sumGradX_apply, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (Lxx i * ‖x₁ - x₂‖ + Lxy i * ‖y₁ - y₂‖) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
            (h i).2.2.2.2.2.2.2.2.2.2.1 x₁ x₂ y₁ y₂)) (by positivity)
      _ = globalLip Lxx * ‖x₁ - x₂‖ + globalLip Lxy * ‖y₁ - y₂‖ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, mul_add,
            globalLip_def, globalLip_def]; ring
  · calc ‖sumGradY gy x₁ y₁ - sumGradY gy x₂ y₂‖
        = (n : ℝ)⁻¹ * ‖∑ i : Fin n, (gy i x₁ y₁ - gy i x₂ y₂)‖ := by
          simp only [sumGradY_apply, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (Lyx i * ‖x₁ - x₂‖ + Lyy i * ‖y₁ - y₂‖) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
            (h i).2.2.2.2.2.2.2.2.2.2.2 x₁ x₂ y₁ y₂)) (by positivity)
      _ = globalLip Lyx * ‖x₁ - x₂‖ + globalLip Lyy * ‖y₁ - y₂‖ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, mul_add,
            globalLip_def, globalLip_def]; ring

private lemma piLp_const_norm_eq {n : ℕ} {E' : Type*} [NormedAddCommGroup E']
    {c : ℝ} (hc : 0 ≤ c) (W : PiLp 2 fun _ : Fin n ↦ E') :
    ‖(WithLp.toLp 2 fun i ↦ c * ‖W i‖ : PiLp 2 fun _ : Fin n ↦ ℝ)‖ = c * ‖W‖ := by
  have hsq : ‖(WithLp.toLp 2 fun i ↦ c * ‖W i‖ : PiLp 2 fun _ : Fin n ↦ ℝ)‖ ^ 2 =
      (c * ‖W‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin n, ‖c * ‖W i‖‖ ^ 2 = ∑ i : Fin n, c ^ 2 * ‖W i‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _)), mul_pow]
      _ = (c * ‖W‖) ^ 2 := by rw [← Finset.mul_sum, mul_pow, PiLp.norm_sq_eq_of_L2]
  exact le_antisymm (le_of_sq_le_sq hsq.le (mul_nonneg hc (norm_nonneg _)))
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

private lemma stacked_block_lip {n : ℕ} {A B : Fin n → ℝ} (hA : ∀ i, 0 ≤ A i)
    (hB : ∀ i, 0 ≤ B i) {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    [NormedAddCommGroup E₃] (G : PiLp 2 fun _ : Fin n ↦ E₁)
    (X₁ X₂ : PiLp 2 fun _ : Fin n ↦ E₂) (Y₁ Y₂ : PiLp 2 fun _ : Fin n ↦ E₃)
    (hpt : ∀ i, ‖G i‖ ≤ A i * ‖X₁ i - X₂ i‖ + B i * ‖Y₁ i - Y₂ i‖) :
    ‖G‖ ≤ localLip A * ‖X₁ - X₂‖ + localLip B * ‖Y₁ - Y₂‖ := by
  let u : PiLp 2 fun _ : Fin n ↦ ℝ := WithLp.toLp 2 fun i ↦ localLip A * ‖X₁ i - X₂ i‖
  let v : PiLp 2 fun _ : Fin n ↦ ℝ := WithLp.toLp 2 fun i ↦ localLip B * ‖Y₁ i - Y₂ i‖
  have hAnn := localLip_nonneg hA; have hBnn := localLip_nonneg hB
  have hu : ‖u‖ = localLip A * ‖X₁ - X₂‖ := piLp_const_norm_eq hAnn (X₁ - X₂)
  have hv : ‖v‖ = localLip B * ‖Y₁ - Y₂‖ := piLp_const_norm_eq hBnn (Y₁ - Y₂)
  have hsq : ‖G‖ ^ 2 ≤ ‖u + v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_right (le_localLip A i) (norm_nonneg (X₁ i - X₂ i))
    have h2 := mul_le_mul_of_nonneg_right (le_localLip B i) (norm_nonneg (Y₁ i - Y₂ i))
    have hpos : 0 ≤ u i + v i :=
      add_nonneg (mul_nonneg hAnn (norm_nonneg _)) (mul_nonneg hBnn (norm_nonneg _))
    simpa only [PiLp.add_apply, Real.norm_of_nonneg hpos] using
      pow_le_pow_left₀ (norm_nonneg _) ((hpt i).trans (add_le_add h1 h2)) 2
  exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans ((norm_add_le u v).trans (by rw [hu, hv]))

/-- Stacked saddle objective `stackedSaddle φ` satisfies `IsBlockSmooth` with `localLip`
constants. -/
theorem IsLocalBlockSmoothFamily.isBlockSmooth_stackedSaddle {n : ℕ}
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    (h : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy) :
    IsBlockSmooth (localLip Lxx) (localLip Lxy) (localLip Lyx) (localLip Lyy)
      (stackedSaddle φ) (stackedGradX gx) (stackedGradY gy) := by
  refine ⟨localLip_nonneg fun i ↦ (h i).1.le, localLip_nonneg fun i ↦ (h i).2.1.le,
    localLip_nonneg fun i ↦ (h i).2.2.1.le, localLip_nonneg fun i ↦ (h i).2.2.2.1.le,
    fun X Y ↦ ?_, fun X Y ↦ ?_, fun X₁ X₂ Y₁ Y₂ ↦ ?_, fun X₁ X₂ Y₁ Y₂ ↦ ?_⟩
  · have hsum : HasFDerivAt (fun Z : PiLp 2 fun _ : Fin n ↦ Ex ↦ ∑ i : Fin n, φ i (Z i) (Y i))
        (∑ i : Fin n, (innerSL ℝ (gx i (X i) (Y i))).comp
          (PiLp.proj 2 (fun _ : Fin n ↦ Ex) i)) X :=
      HasFDerivAt.fun_sum fun i _ ↦
        HasFDerivAt.comp (f := fun Z : PiLp 2 fun _ : Fin n ↦ Ex ↦ Z i)
          (g := fun x' : Ex ↦ φ i x' (Y i)) X ((h i).2.2.2.2.2.2.2.2.1 (X i) (Y i))
          (PiLp.proj 2 (fun _ : Fin n ↦ Ex) i).hasFDerivAt
    have hlin : (∑ i : Fin n, (innerSL ℝ (gx i (X i) (Y i))).comp
        (PiLp.proj 2 (fun _ : Fin n ↦ Ex) i)) = innerSL ℝ (stackedGradX gx X Y) := by
      ext V; simp [PiLp.inner_apply, stackedGradX_apply]
    rwa [hlin] at hsum
  · have hsum : HasFDerivAt (fun Z : PiLp 2 fun _ : Fin n ↦ Ey ↦ ∑ i : Fin n, φ i (X i) (Z i))
        (∑ i : Fin n, (innerSL ℝ (gy i (X i) (Y i))).comp
          (PiLp.proj 2 (fun _ : Fin n ↦ Ey) i)) Y :=
      HasFDerivAt.fun_sum fun i _ ↦
        HasFDerivAt.comp (f := fun Z : PiLp 2 fun _ : Fin n ↦ Ey ↦ Z i)
          (g := fun y' : Ey ↦ φ i (X i) y') Y ((h i).2.2.2.2.2.2.2.2.2.1 (X i) (Y i))
          (PiLp.proj 2 (fun _ : Fin n ↦ Ey) i).hasFDerivAt
    have hlin : (∑ i : Fin n, (innerSL ℝ (gy i (X i) (Y i))).comp
        (PiLp.proj 2 (fun _ : Fin n ↦ Ey) i)) = innerSL ℝ (stackedGradY gy X Y) := by
      ext V; simp [PiLp.inner_apply, stackedGradY_apply]
    rwa [hlin] at hsum
  · exact stacked_block_lip (fun i ↦ (h i).1.le) (fun i ↦ (h i).2.1.le)
      (stackedGradX gx X₁ Y₁ - stackedGradX gx X₂ Y₂) X₁ X₂ Y₁ Y₂
      fun i ↦ (h i).2.2.2.2.2.2.2.2.2.2.1 (X₁ i) (X₂ i) (Y₁ i) (Y₂ i)
  · exact stacked_block_lip (fun i ↦ (h i).2.2.1.le) (fun i ↦ (h i).2.2.2.1.le)
      (stackedGradY gy X₁ Y₁ - stackedGradY gy X₂ Y₂) X₁ X₂ Y₁ Y₂
      fun i ↦ (h i).2.2.2.2.2.2.2.2.2.2.2 (X₁ i) (X₂ i) (Y₁ i) (Y₂ i)

end SaddleFamily
end SaddleSums
end SaddleSmoothness

end Papers.arxiv_2210_03810
