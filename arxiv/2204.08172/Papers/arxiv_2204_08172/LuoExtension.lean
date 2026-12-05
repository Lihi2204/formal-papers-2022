module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xu Xu, Chao Zheng, "A new proof for global rigidity of vertex scaling on polyhedral surfaces",
arXiv:2204.08172 (arXiv:2204.08172v1), https://arxiv.org/abs/2204.08172. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/
public import PaperLib.Analysis.Convex.ConvexExtension
public import TauCeti.Analysis.Analytic.Submanifold.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed Continuous `1`-Forms and Luo's Analytic-Boundary Convex Extension

Coordinate differential `1`-forms on `Fin n → ℝ`, closed continuous `1`-forms via vanishing
triangle boundary integrals, the Poincaré lemma on open balls, and Luo's `C¹` convex and concave
extension theorems across real-analytic codimension-`1` submanifold boundaries.

## Main declarations

* `Papers.arxiv_2204_08172.oneFormCLM`, `Papers.arxiv_2204_08172.lineIntegral1Form`: coordinate
  `1`-form `∑ i, a x i dxⁱ` as a continuous linear functional and its radial segment integral
  `Convex.segmentPotential`.
* `Papers.arxiv_2204_08172.IsContinuous1Form`,
  `Papers.arxiv_2204_08172.IsClosedContinuous1Form`: continuous and closed continuous
  differential `1`-forms on subsets of `Fin n → ℝ`.
* `Papers.arxiv_2204_08172.isClosedContinuous1Form_of_hasFDerivAt`,
  `Papers.arxiv_2204_08172.isClosedContinuous1Form_of_contDiffOn_of_symm`,
  `Papers.arxiv_2204_08172.exists_hasFDerivAt_ball_of_isClosedContinuous1Form`: exact continuous
  `1`-forms and `C¹` `1`-forms with symmetric Jacobian are closed, and closed continuous `1`-forms
  admit local Fréchet primitives on open balls.
* `Papers.arxiv_2204_08172.luo_convex_extension_analytic`,
  `Papers.arxiv_2204_08172.luo_concave_extension_analytic`: Luo's `C¹` convex and concave
  extension theorems on `Fin n → ℝ` when `frontier A ∩ X` (if nonempty) is an
  `(n - 1)`-dimensional real-analytic submanifold and `atilde` extends `a` continuously by
  constants on connected components of `X \ A`.
* `Papers.arxiv_2204_08172.luo_convex_extension_analytic_witness`,
  `Papers.arxiv_2204_08172.luo_concave_extension_analytic_witness`: concrete two-dimensional
  witnesses on `Fin 2 → ℝ` with nonempty analytic boundary `frontier A ∩ X` confirming joint
  satisfiability of all hypotheses.

## Source correspondence

Read against `main.tex` (`arXiv:2204.08172v1`, Section 4,
lines 548–558):
* Definition in Section 4 (`\cite{L3}`, Definition 2.3, `main.tex:550-553`):
  `IsContinuous1Form`, `IsClosedContinuous1Form`,
  `exists_hasFDerivAt_ball_of_isClosedContinuous1Form`.
*  (`\cite{L3}`, Corollary 2.6, `main.tex:555-558`):
  `luo_convex_extension_analytic` and concave dual `luo_concave_extension_analytic` (applied to
  locally concave triangle energy potentials in Sections 4 and 5).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08172

open Convex Filter Set Topology

section OneFormAPI

variable {n : ℕ}

/-- Continuous linear functional `v ↦ ∑ i : Fin n, a x i * v i` representing the coordinate
differential `1`-form `∑ i, a_i(x) dxⁱ` at `x : Fin n → ℝ`. -/
noncomputable def oneFormCLM (a : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, a x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

/-- Definitional unfolding of `oneFormCLM`. -/
theorem oneFormCLM_def (a : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    oneFormCLM a x =
      ∑ i : Fin n, a x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := by
  rw [oneFormCLM]

@[simp, grind =]
theorem oneFormCLM_apply (a : (Fin n → ℝ) → (Fin n → ℝ)) (x v : Fin n → ℝ) :
    oneFormCLM a x v = ∑ i : Fin n, a x i * v i := by
  simp [oneFormCLM_def]

@[simp, grind =]
theorem oneFormCLM_zero (x : Fin n → ℝ) :
    oneFormCLM (0 : (Fin n → ℝ) → (Fin n → ℝ)) x = 0 := by
  ext v; simp

@[simp, grind =]
theorem oneFormCLM_neg (a : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    oneFormCLM (-a) x = -oneFormCLM a x := by
  ext v; simp [Finset.sum_neg_distrib]

@[simp, grind =]
theorem oneFormCLM_add (a b : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    oneFormCLM (a + b) x = oneFormCLM a x + oneFormCLM b x := by
  ext v; simp [add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem oneFormCLM_sub (a b : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    oneFormCLM (a - b) x = oneFormCLM a x - oneFormCLM b x := by
  ext v; simp [sub_mul, Finset.sum_sub_distrib]

@[simp, grind =]
theorem oneFormCLM_smul (c : ℝ) (a : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    oneFormCLM (c • a) x = c • oneFormCLM a x := by
  ext v; simp [mul_assoc, Finset.mul_sum]

/-- Evaluating `oneFormCLM a x` on the scaled standard basis vector `Pi.single i t` gives
`a x i * t`. -/
theorem oneFormCLM_single (a : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    oneFormCLM a x (Pi.single i t) = a x i * t := by
  rw [oneFormCLM_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp, grind =]
theorem oneFormCLM_eq_iff {a b : (Fin n → ℝ) → (Fin n → ℝ)} {x y : Fin n → ℝ} :
    oneFormCLM a x = oneFormCLM b y ↔ a x = b y := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by ext v; simp [h]⟩
  have hi := ContinuousLinearMap.ext_iff.mp h (Pi.single i 1)
  rw [oneFormCLM_single, oneFormCLM_single, mul_one, mul_one] at hi
  exact hi

/-- Straight-segment line integral of a coordinate `1`-form `a` from `x₀` to `x` in `Fin n → ℝ`,
defined via `segmentPotential (oneFormCLM a) x₀ x`. -/
noncomputable def lineIntegral1Form (a : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ x : Fin n → ℝ) : ℝ :=
  segmentPotential (oneFormCLM a) x₀ x

/-- Definitional unfolding of `lineIntegral1Form`. -/
theorem lineIntegral1Form_def (a : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ x : Fin n → ℝ) :
    lineIntegral1Form a x₀ x = segmentPotential (oneFormCLM a) x₀ x := by
  rw [lineIntegral1Form]

/-- Explicit coordinate interval-integral formula for `lineIntegral1Form`. -/
theorem lineIntegral1Form_eq_integral (a : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ x : Fin n → ℝ) :
    lineIntegral1Form a x₀ x =
      ∫ t in (0 : ℝ)..1, ∑ i : Fin n, a (x₀ + t • (x - x₀)) i * (x i - x₀ i) := by
  simp [lineIntegral1Form_def, segmentPotential_def]

@[simp, grind =]
theorem lineIntegral1Form_self (a : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    lineIntegral1Form a x₀ x₀ = 0 := by
  simp [lineIntegral1Form_def]

@[simp, grind =]
theorem lineIntegral1Form_zero (x₀ x : Fin n → ℝ) :
    lineIntegral1Form (0 : (Fin n → ℝ) → (Fin n → ℝ)) x₀ x = 0 := by
  rw [lineIntegral1Form_def, show oneFormCLM (0 : (Fin n → ℝ) → (Fin n → ℝ)) = 0 from
    funext fun y ↦ oneFormCLM_zero y, segmentPotential_zero]

@[simp, grind =]
theorem lineIntegral1Form_neg (a : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ x : Fin n → ℝ) :
    lineIntegral1Form (-a) x₀ x = -lineIntegral1Form a x₀ x := by
  rw [lineIntegral1Form_def, show oneFormCLM (-a) = -oneFormCLM a from
    funext fun y ↦ oneFormCLM_neg a y, segmentPotential_neg, ← lineIntegral1Form_def]

@[simp, grind =]
theorem lineIntegral1Form_smul (c : ℝ) (a : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ x : Fin n → ℝ) :
    lineIntegral1Form (c • a) x₀ x = c * lineIntegral1Form a x₀ x := by
  rw [lineIntegral1Form_def, show oneFormCLM (c • a) = c • oneFormCLM a from
    funext fun y ↦ oneFormCLM_smul c a y, segmentPotential_smul, smul_eq_mul,
    ← lineIntegral1Form_def]

/-- Evaluation of `lineIntegral1Form` for a spatially constant `1`-form `fun _ ↦ c`. -/
theorem lineIntegral1Form_const (c x₀ x : Fin n → ℝ) :
    lineIntegral1Form (fun _ ↦ c) x₀ x = ∑ i : Fin n, c i * (x i - x₀ i) := by
  have hconst : oneFormCLM (fun _ : Fin n → ℝ ↦ c) = fun _ ↦ oneFormCLM (fun _ ↦ c) 0 :=
    funext fun y ↦ by simp
  rw [lineIntegral1Form_def, hconst, segmentPotential_const]
  simp

/-- Reversing the endpoints of `lineIntegral1Form` negates the line integral. -/
theorem lineIntegral1Form_swap (a : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ x : Fin n → ℝ) :
    lineIntegral1Form a x x₀ = -lineIntegral1Form a x₀ x :=
  segmentPotential_swap (oneFormCLM a) x₀ x

/-- The segment integral of a constant `1`-form `fun _ ↦ c` from `x₀` has Fréchet derivative
`oneFormCLM (fun _ ↦ c) x` at every `x : Fin n → ℝ`. -/
theorem hasFDerivAt_lineIntegral1Form_const (c x₀ x : Fin n → ℝ) :
    HasFDerivAt (lineIntegral1Form (fun _ ↦ c) x₀) (oneFormCLM (fun _ ↦ c) x) x := by
  let L : (Fin n → ℝ) →L[ℝ] ℝ := oneFormCLM (fun _ ↦ c) x
  have heq : lineIntegral1Form (fun _ ↦ c) x₀ = fun y ↦ L y - L x₀ := by
    ext y
    rw [lineIntegral1Form_const]
    simp [L, mul_sub, Finset.sum_sub_distrib]
  rw [heq]
  exact L.hasFDerivAt.sub_const (L x₀)

end OneFormAPI

/-! ### Continuous and closed continuous differential `1`-forms -/

section Closed1Forms

variable {n : ℕ}

/-- A coordinate differential `1`-form `w = ∑ i, a_i(x) dxⁱ` is continuous on `U ⊆ Fin n → ℝ` if
each coefficient function `x ↦ a x i` is continuous on `U`. -/
def IsContinuous1Form (U : Set (Fin n → ℝ)) (a : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ i : Fin n, ContinuousOn (fun x ↦ a x i) U

/-- Definitional unfolding of `IsContinuous1Form`. -/
theorem isContinuous1Form_def (U : Set (Fin n → ℝ)) (a : (Fin n → ℝ) → (Fin n → ℝ)) :
    IsContinuous1Form U a ↔ ∀ i : Fin n, ContinuousOn (fun x ↦ a x i) U := by
  rw [IsContinuous1Form]

@[simp, grind =]
theorem isContinuous1Form_iff {U : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → (Fin n → ℝ)} :
    IsContinuous1Form U a ↔ ∀ i : Fin n, ContinuousOn (fun x ↦ a x i) U := by
  rw [IsContinuous1Form]

/-- `IsContinuous1Form U a` is equivalent to continuity of `oneFormCLM a` on `U`. -/
theorem continuousOn_oneFormCLM_iff {U : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → (Fin n → ℝ)} :
    ContinuousOn (oneFormCLM a) U ↔ IsContinuous1Form U a := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hi := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.comp_continuousOn h
    exact hi.congr fun x _ ↦ by
      simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, oneFormCLM_single, mul_one]
  · rw [show oneFormCLM a = fun x ↦ ∑ i ∈ Finset.univ,
      a x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i from
      funext fun x ↦ oneFormCLM_def a x]
    have hsum : ∀ s : Finset (Fin n), ContinuousOn
        (fun x ↦ ∑ i ∈ s, a x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
        U := fun s ↦ by
      classical
      refine Finset.induction_on s (by simp [continuousOn_const]) fun i s hi ih ↦ ?_
      simp only [Finset.sum_insert hi]
      exact ((h i).smul continuousOn_const).add ih
    exact hsum Finset.univ

/-- If `a` is a continuous `1`-form on `U`, then `oneFormCLM a` is continuous on `U`. -/
theorem IsContinuous1Form.continuousOn_oneFormCLM {U : Set (Fin n → ℝ)}
    {a : (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsContinuous1Form U a) :
    ContinuousOn (oneFormCLM a) U :=
  continuousOn_oneFormCLM_iff.mpr ha

/-- Monotonicity of `IsContinuous1Form` with respect to set inclusion. -/
theorem IsContinuous1Form.mono {U V : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsContinuous1Form V a) (hUV : U ⊆ V) : IsContinuous1Form U a :=
  fun i ↦ (ha i).mono hUV

/-- Any constant vector `c : Fin n → ℝ` defines a continuous `1`-form on any set `U`. -/
theorem isContinuous1Form_const (U : Set (Fin n → ℝ)) (c : Fin n → ℝ) :
    IsContinuous1Form U (fun _ ↦ c) :=
  fun _ ↦ continuousOn_const

/-- Negation preserves `IsContinuous1Form`. -/
theorem IsContinuous1Form.neg {U : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsContinuous1Form U a) : IsContinuous1Form U (-a) :=
  fun i ↦ (ha i).neg

/-- Addition preserves `IsContinuous1Form`. -/
theorem IsContinuous1Form.add {U : Set (Fin n → ℝ)} {a b : (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsContinuous1Form U a) (hb : IsContinuous1Form U b) : IsContinuous1Form U (a + b) :=
  fun i ↦ (ha i).add (hb i)

/-- Subtraction preserves `IsContinuous1Form`. -/
theorem IsContinuous1Form.sub {U : Set (Fin n → ℝ)} {a b : (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsContinuous1Form U a) (hb : IsContinuous1Form U b) : IsContinuous1Form U (a - b) :=
  fun i ↦ (ha i).sub (hb i)

/-- Scalar multiplication preserves `IsContinuous1Form`. -/
theorem IsContinuous1Form.smul {U : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → (Fin n → ℝ)}
    (c : ℝ) (ha : IsContinuous1Form U a) : IsContinuous1Form U (c • a) :=
  fun i ↦ continuousOn_const.mul (ha i)

/-- A differential `1`-form `w = ∑ i, a_i(x) dxⁱ` is a closed continuous `1`-form on `U` if `U` is
open, `a` is continuous on `U`, and the oriented boundary integral vanishes around every Euclidean
triangle `convexHull ℝ {x, y, z} ⊆ U`. -/
def IsClosedContinuous1Form (U : Set (Fin n → ℝ)) (a : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  IsOpen U ∧ IsContinuous1Form U a ∧
    ∀ x y z : Fin n → ℝ, convexHull ℝ {x, y, z} ⊆ U →
      lineIntegral1Form a x y + lineIntegral1Form a y z + lineIntegral1Form a z x = 0

/-- Definitional unfolding of `IsClosedContinuous1Form`. -/
theorem isClosedContinuous1Form_def (U : Set (Fin n → ℝ)) (a : (Fin n → ℝ) → (Fin n → ℝ)) :
    IsClosedContinuous1Form U a ↔
      IsOpen U ∧ IsContinuous1Form U a ∧
        ∀ x y z : Fin n → ℝ, convexHull ℝ {x, y, z} ⊆ U →
          lineIntegral1Form a x y + lineIntegral1Form a y z + lineIntegral1Form a z x = 0 := by
  rw [IsClosedContinuous1Form]

@[simp, grind =]
theorem isClosedContinuous1Form_iff {U : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → (Fin n → ℝ)} :
    IsClosedContinuous1Form U a ↔
      IsOpen U ∧ IsContinuous1Form U a ∧
        ∀ x y z : Fin n → ℝ, convexHull ℝ {x, y, z} ⊆ U →
          lineIntegral1Form a x y + lineIntegral1Form a y z + lineIntegral1Form a z x = 0 := by
  rw [IsClosedContinuous1Form]

/-- Domain openness extracted from `IsClosedContinuous1Form`. -/
theorem IsClosedContinuous1Form.isOpen {U : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsClosedContinuous1Form U a) : IsOpen U :=
  ha.1

/-- Coefficient continuity extracted from `IsClosedContinuous1Form`. -/
theorem IsClosedContinuous1Form.isContinuous1Form {U : Set (Fin n → ℝ)}
    {a : (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsClosedContinuous1Form U a) : IsContinuous1Form U a :=
  ha.2.1

/-- Negation preserves `IsClosedContinuous1Form`. -/
theorem IsClosedContinuous1Form.neg {U : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsClosedContinuous1Form U a) : IsClosedContinuous1Form U (-a) := by
  refine ⟨ha.1, ha.2.1.neg, fun x y z hτ ↦ ?_⟩
  simp only [lineIntegral1Form_neg]
  linarith [ha.2.2 x y z hτ]

/-- Any continuous `1`-form admitting a global Fréchet primitive on an open set `U` is closed on
`U`. -/
theorem isClosedContinuous1Form_of_hasFDerivAt {U : Set (Fin n → ℝ)}
    {a : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ} (hU : IsOpen U)
    (ha_cont : IsContinuous1Form U a) (hF : ∀ x ∈ U, HasFDerivAt F (oneFormCLM a x) x) :
    IsClosedContinuous1Form U a := by
  refine ⟨hU, ha_cont, fun x y z hτ ↦ ?_⟩
  have hseg : ∀ {u v : Fin n → ℝ}, u ∈ ({x, y, z} : Set (Fin n → ℝ)) →
      v ∈ ({x, y, z} : Set (Fin n → ℝ)) → lineIntegral1Form a u v = F v - F u := fun hu hv ↦
    segmentPotential_eq_sub_of_hasFDerivAt ha_cont.continuousOn_oneFormCLM hF
      ((segment_subset_convexHull hu hv).trans hτ)
  rw [hseg (by simp) (by simp), hseg (by simp) (by simp), hseg (by simp) (by simp)]
  ring

/-- **Poincaré lemma on open balls**: if `a` is a closed continuous `1`-form on `U` and
`Metric.ball p r ⊆ U` (`0 < r`), then the radial line integral `lineIntegral1Form a p` has Fréchet
derivative `oneFormCLM a x` at every `x ∈ Metric.ball p r`. -/
theorem exists_hasFDerivAt_ball_of_isClosedContinuous1Form {U : Set (Fin n → ℝ)}
    {a : (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsClosedContinuous1Form U a) {p : Fin n → ℝ} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball p r ⊆ U) :
    ∀ x ∈ Metric.ball p r, HasFDerivAt (lineIntegral1Form a p) (oneFormCLM a x) x := by
  intro x hx
  have hsub : ∀ y ∈ Metric.ball p r,
      lineIntegral1Form a p y - lineIntegral1Form a p x = lineIntegral1Form a x y := by
    intro y hy
    have hτ : convexHull ℝ ({p, x, y} : Set (Fin n → ℝ)) ⊆ U :=
      ((convex_ball p r).convexHull_subset_iff.mpr
        (insert_subset (Metric.mem_ball_self hr)
          (insert_subset hx (singleton_subset_iff.mpr hy)))).trans hball
    have htri := ha.2.2 p x y hτ
    rw [lineIntegral1Form_swap a p y] at htri
    linarith
  let g := oneFormCLM a
  have hg_cont : ContinuousOn g U := ha.2.1.continuousOn_oneFormCLM
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨rx, hrx, hbx⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x hx
  obtain ⟨δ, hδ, hg_δ⟩ :=
    Metric.continuousAt_iff.mp (hg_cont.continuousAt (ha.1.mem_nhds (hball hx))) ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) (lt_min hrx hδ)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hxh_rx : x + h ∈ Metric.ball x (min rx δ) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hh
  have hseg_min : segment ℝ x (x + h) ⊆ Metric.ball x (min rx δ) :=
    (convex_ball x (min rx δ)).segment_subset (Metric.mem_ball_self (lt_min hrx hδ)) hxh_rx
  have hxh_ball : x + h ∈ Metric.ball p r :=
    hbx (Metric.ball_subset_ball (min_le_left rx δ) hxh_rx)
  rw [hsub (x + h) hxh_ball]
  have hint : IntervalIntegrable (fun t : ℝ ↦ g (x + t • h) h) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact (ContinuousLinearMap.apply ℝ ℝ h).continuous.comp_continuousOn
      (hg_cont.comp (by fun_prop : Continuous fun t : ℝ ↦ x + t • h).continuousOn fun t ht ↦
        hball (hbx (Metric.ball_subset_ball (min_le_left rx δ) (hseg_min
          ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by module⟩))))
  have hpot : lineIntegral1Form a x (x + h) = ∫ t in (0 : ℝ)..1, g (x + t • h) h := by
    rw [lineIntegral1Form_def, segmentPotential_def, add_sub_cancel_left]
  have hdiff : lineIntegral1Form a x (x + h) - g x h =
      ∫ t in (0 : ℝ)..1, (g (x + t • h) - g x) h := by
    rw [hpot]
    simp only [sub_apply]
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp
  change ‖lineIntegral1Form a x (x + h) - g x h‖ ≤ ε * ‖h‖
  rw [hdiff]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * ‖h‖) fun t ht ↦ ?_).trans_eq
    (by simp)
  have ht' : t ∈ Icc (0 : ℝ) 1 := uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ uIoc_subset_uIcc ht
  have hz_δ : x + t • h ∈ Metric.ball x δ := Metric.ball_subset_ball (min_le_right rx δ)
    (hseg_min ⟨1 - t, t, sub_nonneg.mpr ht'.2, ht'.1, sub_add_cancel 1 t, by module⟩)
  exact ((g (x + t • h) - g x).le_opNorm h).trans
    (mul_le_mul_of_nonneg_right (by rw [← dist_eq_norm]; exact (hg_δ hz_δ).le) (norm_nonneg h))

private lemma hasFDerivAt_lineIntegral1Form_ball_of_contDiffOn_of_symm {p : Fin n → ℝ} {r : ℝ}
    (hr : 0 < r) {a : (Fin n → ℝ) → (Fin n → ℝ)} (ha : ContDiffOn ℝ 1 a (Metric.ball p r))
    (hsym : ∀ z ∈ Metric.ball p r, ∀ i j : Fin n,
      fderiv ℝ a z (Pi.single j 1) i = fderiv ℝ a z (Pi.single i 1) j) :
    ∀ x ∈ Metric.ball p r, HasFDerivAt (lineIntegral1Form a p) (oneFormCLM a x) x := by
  intro x₀ hx₀
  let proj : Fin n → (Fin n → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
  let α : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ := oneFormCLM a
  have hα : ContDiffOn ℝ 1 α (Metric.ball p r) := by
    have heq : α = fun x ↦ ∑ i : Fin n, (proj i (a x)) • proj i :=
      funext fun x ↦ oneFormCLM_def a x
    rw [heq]
    exact ContDiffOn.sum fun i _ ↦ ((proj i).contDiff.comp_contDiffOn ha).smul contDiffOn_const
  have hα_sym : ∀ z ∈ Metric.ball p r, ∀ u v : Fin n → ℝ,
      (fderiv ℝ α z u) v = (fderiv ℝ α z v) u := by
    intro z hz u v
    have ha_d : DifferentiableAt ℝ a z :=
      (ha.differentiableOn one_ne_zero z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    let L : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) :=
      ∑ i : Fin n, ((proj i).comp (fderiv ℝ a z)).smulRight (proj i)
    have hfd : HasFDerivAt α L z := by
      have heq : α = fun x ↦ ∑ i : Fin n, (proj i (a x)) • proj i :=
        funext fun x ↦ oneFormCLM_def a x
      rw [heq]
      exact HasFDerivAt.fun_sum fun i _ ↦
        ((proj i).hasFDerivAt.comp z ha_d.hasFDerivAt).smul_const (proj i)
    have heval : ∀ w₁ w₂ : Fin n → ℝ,
        (fderiv ℝ α z w₁) w₂ = ∑ i : Fin n, fderiv ℝ a z w₁ i * w₂ i := fun w₁ w₂ ↦ by
      rw [hfd.fderiv]
      simp only [L, sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, smul_apply, proj,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [heval u v, heval v u]
    have hexp : ∀ w : Fin n → ℝ, ∀ k : Fin n,
        fderiv ℝ a z w k = ∑ j : Fin n, w j * fderiv ℝ a z (Pi.single j 1) k := fun w k ↦ by
      have hw : w = ∑ j : Fin n, w j • Pi.single (M := fun _ : Fin n ↦ ℝ) j 1 := by
        ext m; simp [Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [hexp u, hexp v, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsym z hz i j]; ring
  let f : (Fin n → ℝ) → ℝ → ℝ := fun x t ↦ α (p + t • (x - p)) (x - p)
  have hpot : lineIntegral1Form a p = fun x ↦ ∫ t in (0 : ℝ)..1, f x t :=
    funext fun x ↦ by rw [lineIntegral1Form_def, segmentPotential_def]
  rw [hpot]
  have hmem_seg : ∀ x ∈ Metric.ball p r, ∀ t ∈ uIcc (0 : ℝ) 1,
      p + t • (x - p) ∈ Metric.ball p r := fun x hx t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    exact (show (1 - t) • p + t • x = p + t • (x - p) by module) ▸
      (convex_ball p r) (Metric.mem_ball_self hr) hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hcd_f : ContDiffOn ℝ 1 f.uncurry (Metric.ball p r ×ˢ uIcc (0 : ℝ) 1) :=
    (hα.comp (by fun_prop : ContDiff ℝ 1 (fun q : (Fin n → ℝ) × ℝ ↦ p + q.2 • (q.1 - p))).contDiffOn
      (s := Metric.ball p r ×ˢ uIcc (0 : ℝ) 1) fun q hq ↦ hmem_seg q.1 hq.1 q.2 hq.2).clm_apply
      (contDiff_fst.sub contDiff_const).contDiffOn
  refine (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    (Metric.isOpen_ball.mem_nhds hx₀) hcd_f).congr_fderiv ?_
  ext v
  have hderiv_at : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasFDerivAt (fun x ↦ f x t)
        (((fderiv ℝ α (p + t • (x₀ - p))).comp
          (t • ContinuousLinearMap.id ℝ (Fin n → ℝ))).flip (x₀ - p) +
          α (p + t • (x₀ - p))) x₀ := fun t ht ↦ by
    have hz := hmem_seg x₀ hx₀ t ht
    have hα_d :=
      (hα.differentiableOn one_ne_zero _ hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have haff : HasFDerivAt (fun x ↦ p + t • (x - p))
        (t • ContinuousLinearMap.id ℝ (Fin n → ℝ)) x₀ :=
      (((hasFDerivAt_id x₀).sub_const p).const_smul t).const_add p |>.congr_fderiv (by ext; simp)
    exact ((hα_d.hasFDerivAt.comp x₀ haff).clm_apply
      ((hasFDerivAt_id x₀).sub_const p)).congr_fderiv (add_comm _ _)
  have hcont_clm : ContinuousOn (fun t ↦ fderiv ℝ (fun x ↦ f x t) x₀) (Icc (0 : ℝ) 1) := by
    have hα_fd := hα.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
    have hp_c : ContinuousOn (fun t : ℝ ↦ p + t • (x₀ - p)) (Icc (0 : ℝ) 1) := by fun_prop
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, p + t • (x₀ - p) ∈ Metric.ball p r :=
      fun t ht ↦ hmem_seg x₀ hx₀ t (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
    refine ContinuousOn.congr ?_ fun t ht ↦
      (hderiv_at t (by rwa [uIcc_of_le zero_le_one])).fderiv
    exact (((ContinuousLinearMap.flipₗᵢ ℝ (Fin n → ℝ) (Fin n → ℝ) ℝ).continuous.comp_continuousOn
      ((hα_fd.comp hp_c hm).clm_comp (continuousOn_id.smul continuousOn_const))).clm_apply
      continuousOn_const).add (hα.continuousOn.comp hp_c hm)
  change (ContinuousLinearMap.apply ℝ ℝ v) (∫ t in (0 : ℝ)..1, fderiv ℝ (fun x ↦ f x t) x₀) = _
  rw [← (ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm
    (hcont_clm.intervalIntegrable_of_Icc zero_le_one)]
  simp only [ContinuousLinearMap.apply_apply]
  have hftc : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s * α (p + s • (x₀ - p)) v)
        ((fderiv ℝ (fun x ↦ f x t) x₀) v) t := fun t ht ↦ by
    have hz := hmem_seg x₀ hx₀ t ht
    have hα_d :=
      (hα.differentiableOn one_ne_zero _ hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hz_t : HasDerivAt (fun s : ℝ ↦ p + s • (x₀ - p)) (x₀ - p) t :=
      (((hasDerivAt_id' t).smul_const (x₀ - p)).const_add p).congr_deriv (one_smul _ _)
    have hval_t : HasDerivAt (fun s : ℝ ↦ α (p + s • (x₀ - p)) v)
        ((fderiv ℝ α (p + t • (x₀ - p)) (x₀ - p)) v) t :=
      ((hα_d.hasFDerivAt.comp_hasDerivAt t hz_t).clm_apply
        (hasDerivAt_const t v)).congr_deriv (by simp)
    refine ((hasDerivAt_id' t).mul hval_t).congr_deriv ?_
    rw [(hderiv_at t ht).fderiv]
    simp only [add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, one_mul]
    rw [hα_sym _ hz v (x₀ - p)]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
    ((continuous_eval_const v |>.comp_continuousOn hcont_clm).intervalIntegrable_of_Icc
      zero_le_one)]
  simp only [one_mul, zero_mul, sub_zero, α, oneFormCLM_def, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [one_smul, add_sub_cancel]

private lemma lineIntegral1Form_seg_add {a : (Fin n → ℝ) → (Fin n → ℝ)} {p q : Fin n → ℝ}
    (ha : ContinuousOn a (segment ℝ p q)) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    lineIntegral1Form a p (p + s • (q - p)) +
      lineIntegral1Form a (p + s • (q - p)) (p + t • (q - p)) =
      lineIntegral1Form a p (p + t • (q - p)) := by
  let g : ℝ → ℝ := fun r ↦ ∑ i : Fin n, a (p + r • (q - p)) i * (q i - p i)
  have hseg_mem : ∀ r ∈ Icc (0 : ℝ) 1, p + r • (q - p) ∈ segment ℝ p q := fun r hr ↦
    ⟨1 - r, r, sub_nonneg.mpr hr.2, hr.1, sub_add_cancel 1 r, by module⟩
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    continuousOn_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp_continuousOn (ha.comp
        (by fun_prop : Continuous fun r : ℝ ↦ p + r • (q - p)).continuousOn hseg_mem)).mul
        continuousOn_const
  have h1 : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      lineIntegral1Form a p (p + u • (q - p)) = ∫ r in (0 : ℝ)..u, g r := fun u hu0 hu1 ↦ by
    rcases eq_or_lt_of_le hu0 with rfl | hupos
    · simp
    · rw [lineIntegral1Form_eq_integral]
      have heq : (fun τ : ℝ ↦ ∑ i : Fin n, a (p + τ • ((p + u • (q - p)) - p)) i *
          ((p + u • (q - p)) i - p i)) = fun τ ↦ g (τ * u) * u := by
        ext τ; simp only [g, add_sub_cancel_left, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_smul τ u (q - p)]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [heq, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_mul_right (fun r ↦ g r) hupos.ne']
      simp only [zero_mul, one_mul, smul_eq_mul]
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hupos.ne', one_mul]
  have h2 : lineIntegral1Form a (p + s • (q - p)) (p + t • (q - p)) = ∫ r in s..t, g r := by
    rcases eq_or_lt_of_le hst with rfl | hst_lt
    · simp
    · have hts : 0 < t - s := sub_pos.mpr hst_lt
      rw [lineIntegral1Form_eq_integral]
      have heq : (fun τ : ℝ ↦ ∑ i : Fin n,
          a ((p + s • (q - p)) + τ • ((p + t • (q - p)) - (p + s • (q - p)))) i *
            ((p + t • (q - p)) i - (p + s • (q - p)) i)) =
          fun τ ↦ g (s + τ * (t - s)) * (t - s) := by
        ext τ; simp only [g, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpt : (p + s • (q - p)) + τ • ((p + t • (q - p)) - (p + s • (q - p))) =
            p + (s + τ * (t - s)) • (q - p) := by module
        rw [hpt]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [heq, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_mul_right (fun r ↦ g (s + r)) hts.ne',
        intervalIntegral.integral_comp_add_left]
      simp only [zero_mul, one_mul, add_zero, smul_eq_mul, add_sub_cancel]
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hts.ne', one_mul]
  rw [h1 s hs0 (hst.trans ht1), h2, h1 t (hs0.trans hst) ht1]
  have hint1 : IntervalIntegrable g MeasureTheory.volume 0 s :=
    (uIcc_of_le hs0 ▸ hg_cont.mono (Icc_subset_Icc le_rfl (hst.trans ht1))).intervalIntegrable
  have hint2 : IntervalIntegrable g MeasureTheory.volume s t :=
    (uIcc_of_le hst ▸ hg_cont.mono (Icc_subset_Icc hs0 ht1)).intervalIntegrable
  exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2

private lemma lineIntegral1Form_subdivide {a : (Fin n → ℝ) → (Fin n → ℝ)} {p q : Fin n → ℝ}
    (ha : ContinuousOn a (segment ℝ p q)) {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ Finset.range N,
      lineIntegral1Form a (p + ((k : ℝ) / N) • (q - p))
        (p + (((k + 1 : ℕ) : ℝ) / N) • (q - p)) = lineIntegral1Form a p q := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  suffices h : ∀ m ≤ N, ∑ k ∈ Finset.range m,
      lineIntegral1Form a (p + ((k : ℝ) / N) • (q - p))
        (p + (((k + 1 : ℕ) : ℝ) / N) • (q - p)) =
      lineIntegral1Form a p (p + ((m : ℝ) / N) • (q - p)) by
    have h1 := h N le_rfl
    rw [div_self hN_pos.ne', one_smul, add_sub_cancel] at h1
    exact h1
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
    exact lineIntegral1Form_seg_add ha (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hN_pos.le)
      (div_le_one_of_le₀ (by exact_mod_cast hm) hN_pos.le)

/-- A `C¹` coordinate differential `1`-form `a` on an open set `U ⊆ Fin n → ℝ` whose Jacobian
matrix `fderiv ℝ a z` is symmetric at every `z ∈ U` is a closed continuous `1`-form on `U`. -/
theorem isClosedContinuous1Form_of_contDiffOn_of_symm {U : Set (Fin n → ℝ)}
    {a : (Fin n → ℝ) → (Fin n → ℝ)} (hU : IsOpen U) (ha : ContDiffOn ℝ 1 a U)
    (hsym : ∀ z ∈ U, ∀ i j : Fin n,
      fderiv ℝ a z (Pi.single j 1) i = fderiv ℝ a z (Pi.single i 1) j) :
    IsClosedContinuous1Form U a := by
  refine ⟨hU, fun i ↦ (continuous_apply i).comp_continuousOn ha.continuousOn, fun x y z hτ ↦ ?_⟩
  let S : Set (Fin n → ℝ) := {x, y, z}
  let T : Set (Fin n → ℝ) := convexHull ℝ S
  have hS_fin : ({x, y, z} : Set (Fin n → ℝ)).Finite := by simp
  have hT_comp : IsCompact (convexHull ℝ ({x, y, z} : Set (Fin n → ℝ))) :=
    hS_fin.isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (ι := Unit) (c := fun _ ↦ U) hT_comp
    (fun _ ↦ hU) (fun w hw ↦ Set.mem_iUnion.mpr ⟨(), hτ hw⟩)
  let M : ℝ := max (‖y - x‖ + ‖z - x‖) 1
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * M / δ)
  have hN : 0 < N := by
    by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0; subst h0
    have : 0 < 2 * M / δ :=
      div_pos (mul_pos zero_lt_two (lt_of_lt_of_le zero_lt_one (le_max_right _ _))) hδ
    linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let P : ℕ → ℕ → Fin n → ℝ := fun i j ↦
    x + ((i : ℝ) / N) • (y - x) + ((j : ℝ) / N) • (z - x)
  have hP_mem : ∀ i j : ℕ, i + j ≤ N → P i j ∈ T := fun i j hij ↦ by
    have hxS : x ∈ T := subset_convexHull ℝ S (Set.mem_insert x _)
    have hyS : y ∈ T := subset_convexHull ℝ S (Set.mem_insert_of_mem x (Set.mem_insert y _))
    have hzS : z ∈ T := subset_convexHull ℝ S
      (Set.mem_insert_of_mem x (Set.mem_insert_of_mem y (Set.mem_singleton z)))
    rcases eq_or_lt_of_le (show j ≤ N by omega) with rfl | hjN
    · have hi0 : i = 0 := by omega
      have hPz : P i j = z := by
        simp only [P, hi0, Nat.cast_zero, zero_div, zero_smul, add_zero, div_self hN_pos.ne',
          one_smul, add_sub_cancel]
      rwa [hPz]
    · have hij' : (i : ℝ) + (j : ℝ) ≤ N := by exact_mod_cast hij
      have hjN' : (j : ℝ) < N := by exact_mod_cast hjN
      let c : ℝ := 1 - (j : ℝ) / N
      have hc : 0 < c := sub_pos.mpr ((div_lt_one hN_pos).mpr hjN')
      let w₁ : ℝ := (1 - (i : ℝ) / N - (j : ℝ) / N) / c
      let w₂ : ℝ := ((i : ℝ) / N) / c
      have hw₁ : 0 ≤ w₁ := div_nonneg (by
        rw [sub_sub, sub_nonneg, ← add_div]
        exact div_le_one_of_le₀ hij' hN_pos.le) hc.le
      have hw₂ : 0 ≤ w₂ := div_nonneg (by positivity) hc.le
      have hw12 : w₁ + w₂ = 1 := by
        dsimp [w₁, w₂, c]
        rw [← add_div, div_eq_one_iff_eq hc.ne']
        ring
      have hcomb : c • (w₁ • x + w₂ • y) + ((j : ℝ) / N) • z = P i j := by
        rw [smul_add, smul_smul, smul_smul]
        have hcw₁ : c * w₁ = 1 - (i : ℝ) / N - (j : ℝ) / N := mul_div_cancel₀ _ hc.ne'
        have hcw₂ : c * w₂ = (i : ℝ) / N := mul_div_cancel₀ _ hc.ne'
        rw [hcw₁, hcw₂]
        simp only [P]; module
      rw [← hcomb]
      exact (convex_convexHull ℝ S)
        ((convex_convexHull ℝ S) hxS hyS hw₁ hw₂ hw12)
        hzS hc.le (by positivity) (by dsimp [c]; ring)
  have hstep_lt : ∀ p q : Fin n → ℝ, dist p q ≤ ‖y - x‖ + ‖z - x‖ →
      dist p q / N < δ / 2 := fun p q hpq ↦ by
    have hle1 : dist p q ≤ M := hpq.trans (le_max_left _ _)
    have h1 : 2 * M < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN_gt
    rw [div_lt_div_iff₀ hN_pos zero_lt_two]
    nlinarith
  have htri_zero : ∀ p q r : Fin n → ℝ, p ∈ T → dist p q < δ → dist p r < δ →
      lineIntegral1Form a p q + lineIntegral1Form a q r + lineIntegral1Form a r p = 0 := by
    intro p q r hpT hpq hpr
    have hballU : Metric.ball p δ ⊆ U := (hleb p hpT).choose_spec
    have hprim := hasFDerivAt_lineIntegral1Form_ball_of_contDiffOn_of_symm hδ (ha.mono hballU)
      (fun w hw ↦ hsym w (hballU hw))
    have hcl := isClosedContinuous1Form_of_hasFDerivAt Metric.isOpen_ball
      (fun i ↦ (continuous_apply i).comp_continuousOn (ha.mono hballU).continuousOn) hprim
    exact hcl.2.2 p q r ((convex_ball p δ).convexHull_subset_iff.mpr
      (insert_subset (Metric.mem_ball_self hδ)
        (insert_subset (Metric.mem_ball.mpr (dist_comm p q ▸ hpq))
          (singleton_subset_iff.mpr (Metric.mem_ball.mpr (dist_comm p r ▸ hpr))))))
  have hup : ∀ i j : ℕ, i + j < N →
      lineIntegral1Form a (P i j) (P (i + 1) j) +
        lineIntegral1Form a (P (i + 1) j) (P i (j + 1)) +
        lineIntegral1Form a (P i (j + 1)) (P i j) = 0 := by
    intro i j hij
    refine htri_zero _ _ _ (hP_mem i j hij.le) ?_ ?_
    · have hd : dist (P i j) (P (i + 1) j) = ‖y - x‖ / N := by
        rw [dist_eq_norm]
        have hdiff : P i j - P (i + 1) j = -((1 / (N : ℝ)) • (y - x)) := by
          simp only [P, Nat.cast_add, Nat.cast_one]; module
        rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), one_div,
          inv_mul_eq_div]
      rw [hd, ← dist_eq_norm, dist_comm]
      exact (hstep_lt x y (by rw [dist_comm, dist_eq_norm]; linarith [norm_nonneg (z - x)])).trans
        (half_lt_self hδ)
    · have hd : dist (P i j) (P i (j + 1)) = ‖z - x‖ / N := by
        rw [dist_eq_norm]
        have hdiff : P i j - P i (j + 1) = -((1 / (N : ℝ)) • (z - x)) := by
          simp only [P, Nat.cast_add, Nat.cast_one]; module
        rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), one_div,
          inv_mul_eq_div]
      rw [hd, ← dist_eq_norm, dist_comm]
      exact (hstep_lt x z (by rw [dist_comm, dist_eq_norm]; linarith [norm_nonneg (y - x)])).trans
        (half_lt_self hδ)
  have hdown : ∀ i j : ℕ, i + j + 1 < N →
      lineIntegral1Form a (P (i + 1) j) (P (i + 1) (j + 1)) +
        lineIntegral1Form a (P (i + 1) (j + 1)) (P i (j + 1)) +
        lineIntegral1Form a (P i (j + 1)) (P (i + 1) j) = 0 := by
    intro i j hij
    refine htri_zero _ _ _ (hP_mem (i + 1) j (by omega)) ?_ ?_
    · have hd : dist (P (i + 1) j) (P (i + 1) (j + 1)) = ‖z - x‖ / N := by
        rw [dist_eq_norm]
        have hdiff : P (i + 1) j - P (i + 1) (j + 1) = -((1 / (N : ℝ)) • (z - x)) := by
          simp only [P, Nat.cast_add, Nat.cast_one]; module
        rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), one_div,
          inv_mul_eq_div]
      rw [hd, ← dist_eq_norm, dist_comm]
      exact (hstep_lt x z (by rw [dist_comm, dist_eq_norm]; linarith [norm_nonneg (y - x)])).trans
        (half_lt_self hδ)
    · have hd : dist (P (i + 1) j) (P i (j + 1)) ≤ (‖y - x‖ + ‖z - x‖) / N := by
        rw [dist_eq_norm]
        have hdiff : P (i + 1) j - P i (j + 1) =
            (1 / (N : ℝ)) • ((y - x) - (z - x)) := by
          simp only [P, Nat.cast_add, Nat.cast_one]; module
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (norm_sub_le _ _) hN_pos.le
      have h1 : 2 * M < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN_gt
      have hle1 : ‖y - x‖ + ‖z - x‖ ≤ M := le_max_left _ _
      have hstep_sum : (‖y - x‖ + ‖z - x‖) / N < δ / 2 := by
        rw [div_lt_div_iff₀ hN_pos zero_lt_two]; nlinarith
      exact lt_of_le_of_lt hd (hstep_sum.trans (half_lt_self hδ))
  have hrow : ∀ j : ℕ, j < N →
      (∑ i ∈ Finset.range (N - j), lineIntegral1Form a (P i j) (P (i + 1) j)) +
        lineIntegral1Form a (P (N - j) j) (P (N - j - 1) (j + 1)) +
        (∑ i ∈ Finset.range (N - j - 1),
          lineIntegral1Form a (P (i + 1) (j + 1)) (P i (j + 1))) +
        lineIntegral1Form a (P 0 (j + 1)) (P 0 j) = 0 := by
    have hrow_aux : ∀ m j : ℕ, m + j < N →
        (∑ i ∈ Finset.range (m + 1), lineIntegral1Form a (P i j) (P (i + 1) j)) +
          lineIntegral1Form a (P (m + 1) j) (P m (j + 1)) +
          (∑ i ∈ Finset.range m,
            lineIntegral1Form a (P (i + 1) (j + 1)) (P i (j + 1))) +
          lineIntegral1Form a (P 0 (j + 1)) (P 0 j) = 0 := by
      intro m
      induction m with
      | zero =>
        intro j hj
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
          Finset.sum_empty, add_zero]
        exact hup 0 j hj
      | succ m ih =>
        intro j hj
        have hdown_m := hdown m j (by omega)
        have ih' := ih j (by omega)
        rw [Finset.sum_range_succ] at ih'
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        have hvert_cancel : lineIntegral1Form a (P (m + 1) (j + 1)) (P (m + 1) j) =
            -lineIntegral1Form a (P (m + 1) j) (P (m + 1) (j + 1)) :=
          lineIntegral1Form_swap a (P (m + 1) j) (P (m + 1) (j + 1))
        have hup_last := hup (m + 1) j hj
        have hdiag_cancel : lineIntegral1Form a (P (m + 1) j) (P m (j + 1)) =
            -lineIntegral1Form a (P m (j + 1)) (P (m + 1) j) :=
          lineIntegral1Form_swap a (P m (j + 1)) (P (m + 1) j)
        linarith
    intro j hj
    have hm_eq : N - j = (N - j - 1) + 1 := by omega
    rw [hm_eq, Nat.add_sub_cancel]
    exact hrow_aux (N - j - 1) j (by omega)
  have hgrid : (∑ i ∈ Finset.range N, lineIntegral1Form a (P i 0) (P (i + 1) 0)) +
      (∑ j ∈ Finset.range N, lineIntegral1Form a (P (N - j) j) (P (N - j - 1) (j + 1))) +
      (∑ j ∈ Finset.range N, lineIntegral1Form a (P 0 (j + 1)) (P 0 j)) = 0 := by
    have hsum_rows : ∑ j ∈ Finset.range N,
        ((∑ i ∈ Finset.range (N - j), lineIntegral1Form a (P i j) (P (i + 1) j)) +
          lineIntegral1Form a (P (N - j) j) (P (N - j - 1) (j + 1)) +
          (∑ i ∈ Finset.range (N - j - 1),
            lineIntegral1Form a (P (i + 1) (j + 1)) (P i (j + 1))) +
          lineIntegral1Form a (P 0 (j + 1)) (P 0 j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hrow j (Finset.mem_range.mp hj)
    have hhoriz_telescope : ∀ k : ℕ, k ≤ N →
        ∑ j ∈ Finset.range k,
          ((∑ i ∈ Finset.range (N - j), lineIntegral1Form a (P i j) (P (i + 1) j)) +
            (∑ i ∈ Finset.range (N - j - 1),
              lineIntegral1Form a (P (i + 1) (j + 1)) (P i (j + 1)))) =
        (∑ i ∈ Finset.range N, lineIntegral1Form a (P i 0) (P (i + 1) 0)) +
          (∑ i ∈ Finset.range (N - k),
            lineIntegral1Form a (P (i + 1) k) (P i k)) := by
      intro k hk
      induction k with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, Nat.sub_zero]
        symm
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [lineIntegral1Form_swap a (P i 0) (P (i + 1) 0)]; ring
      | succ k ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
        have htop_cancel :
            (∑ i ∈ Finset.range (N - k), lineIntegral1Form a (P (i + 1) k) (P i k)) +
              (∑ i ∈ Finset.range (N - k), lineIntegral1Form a (P i k) (P (i + 1) k)) = 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [lineIntegral1Form_swap a (P i k) (P (i + 1) k)]; ring
        have hsub_eq : N - (k + 1) = N - k - 1 := by omega
        rw [hsub_eq]
        linarith
    have htN := hhoriz_telescope N le_rfl
    simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero] at htN
    simp only [Finset.sum_add_distrib] at hsum_rows htN
    linarith
  have hxy : ∑ i ∈ Finset.range N, lineIntegral1Form a (P i 0) (P (i + 1) 0) =
      lineIntegral1Form a x y := by
    have hsub : segment ℝ x y ⊆ U :=
      (segment_subset_convexHull (by simp : x ∈ ({x, y, z} : Set (Fin n → ℝ))) (by simp)).trans hτ
    rw [← lineIntegral1Form_subdivide (ha.continuousOn.mono hsub) hN]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1 <;> simp [P]
  have hyz : ∑ j ∈ Finset.range N, lineIntegral1Form a (P (N - j) j) (P (N - j - 1) (j + 1)) =
      lineIntegral1Form a y z := by
    have hsub : segment ℝ y z ⊆ U :=
      (segment_subset_convexHull (by simp : y ∈ ({x, y, z} : Set (Fin n → ℝ))) (by simp)).trans hτ
    rw [← lineIntegral1Form_subdivide (ha.continuousOn.mono hsub) hN]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : j ≤ N := (Finset.mem_range.mp hj).le
    have hj2 : j + 1 ≤ N := Finset.mem_range.mp hj
    have h1 : P (N - j) j = y + ((j : ℝ) / N) • (z - y) := by
      have hsubN : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := Nat.cast_sub hj1
      have hdiv : ((N - j : ℕ) : ℝ) / N = 1 - (j : ℝ) / N := by
        rw [hsubN, sub_div, div_self hN_pos.ne']
      simp only [P, hdiv]; module
    have h2 : P (N - j - 1) (j + 1) = y + (((j + 1 : ℕ) : ℝ) / N) • (z - y) := by
      have hsubN : ((N - j - 1 : ℕ) : ℝ) = (N : ℝ) - ((j + 1 : ℕ) : ℝ) := by
        have : N - j - 1 = N - (j + 1) := by omega
        rw [this, Nat.cast_sub hj2]
      have hdiv : ((N - j - 1 : ℕ) : ℝ) / N = 1 - (((j + 1 : ℕ) : ℝ) / N) := by
        rw [hsubN, sub_div, div_self hN_pos.ne']
      simp only [P, hdiv]; module
    rw [h1, h2]
  have hzx : ∑ j ∈ Finset.range N, lineIntegral1Form a (P 0 (j + 1)) (P 0 j) =
      lineIntegral1Form a z x := by
    have hsub : segment ℝ x z ⊆ U :=
      (segment_subset_convexHull (by simp : x ∈ ({x, y, z} : Set (Fin n → ℝ))) (by simp)).trans hτ
    have hrev := lineIntegral1Form_subdivide (ha.continuousOn.mono hsub) hN
    rw [lineIntegral1Form_swap a x z, ← hrev, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lineIntegral1Form_swap]
    congr 2 <;> simp [P]
  linarith

end Closed1Forms

/-! ### Luo's convex and concave extension theorems across analytic submanifolds -/

section LuoAnalyticExtension

variable {n : ℕ}

/-- Along any straight segment `segment ℝ x y ⊆ A` on which `Φ` has Fréchet derivative
`oneFormCLM atilde` and `atilde` agrees with continuous `a`, `Φ y - Φ x` equals
`lineIntegral1Form a x y`. -/
theorem lineIntegral1Form_sub_eq_of_segment_subset {A : Set (Fin n → ℝ)}
    {a atilde : (Fin n → ℝ) → (Fin n → ℝ)} {Φ : (Fin n → ℝ) → ℝ}
    (ha_cont : IsContinuous1Form A a) (hext : Set.EqOn atilde a A)
    (hΦ : ∀ z ∈ A, HasFDerivAt Φ (oneFormCLM atilde z) z) {x y : Fin n → ℝ}
    (hseg : segment ℝ x y ⊆ A) : Φ y - Φ x = lineIntegral1Form a x y :=
  (segmentPotential_eq_sub_of_hasFDerivAt ha_cont.continuousOn_oneFormCLM
    (fun z hz ↦ by rw [← oneFormCLM_eq_iff.mpr (hext hz)]; exact hΦ z hz) hseg).symm

/-- Two primitives of the same `1`-form `oneFormCLM a` on a preconnected open set `A` that agree at
a basepoint `base ∈ A` agree everywhere on `A`. -/
theorem eqOn_of_hasFDerivAt_oneFormCLM {A : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → (Fin n → ℝ)}
    {Φ F : (Fin n → ℝ) → ℝ} {base : Fin n → ℝ} (hA_open : IsOpen A) (hA_conn : IsPreconnected A)
    (hbase : base ∈ A) (hΦ : ∀ x ∈ A, HasFDerivAt Φ (oneFormCLM a x) x)
    (hF : ∀ x ∈ A, HasFDerivAt F (oneFormCLM a x) x) (h0 : Φ base = F base) :
    Set.EqOn Φ F A := by
  intro x hx
  have hd : ∀ z ∈ A, HasFDerivAt (Φ - F) 0 z := fun z hz ↦ by
    simpa [sub_self] using (hΦ z hz).sub (hF z hz)
  have hconst := hA_open.is_const_of_fderiv_eq_zero hA_conn
    (fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hd z hz).fderiv) hx hbase
  simp only [Pi.sub_apply] at hconst
  linarith

private lemma pos_dim_of_frontier_nonempty {X A : Set (Fin n → ℝ)} (hA_open : IsOpen A)
    {p : Fin n → ℝ} (hp : p ∈ frontier A ∩ X) : 1 ≤ n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  subst hn0
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp at hp
  · have hpA : p ∈ A := Subsingleton.elim p x₀ ▸ hx₀
    rw [hA_open.frontier_eq] at hp
    exact hp.1.2 hpA

private lemma subset_or_subset_sdiff_of_disjoint_frontier {X A S : Set (Fin n → ℝ)}
    (hA_open : IsOpen A) (hSX : S ⊆ X) (hS_conn : IsPreconnected S)
    (hdisj : Disjoint S (frontier A)) : S ⊆ A ∨ S ⊆ X \ A := by
  by_contra hnot
  rcases not_or.mp hnot with ⟨h1, h2⟩
  obtain ⟨x₁, hx₁S, hx₁nA⟩ := Set.not_subset.mp h1
  obtain ⟨x₂, hx₂S, hx₂n⟩ := Set.not_subset.mp h2
  have hx₂A : x₂ ∈ A := by by_contra h; exact hx₂n ⟨hSX hx₂S, h⟩
  have hcov : S ⊆ A ∪ (closure A)ᶜ := fun z hzS ↦ by
    by_cases hzA : z ∈ A
    · exact Or.inl hzA
    · refine Or.inr fun hz_cl ↦ disjoint_left.mp hdisj hzS ?_
      rw [hA_open.frontier_eq]; exact ⟨hz_cl, hzA⟩
  obtain ⟨z, _, hzA, hzncl⟩ := hS_conn A (closure A)ᶜ hA_open isClosed_closure.isOpen_compl hcov
    ⟨x₂, hx₂S, hx₂A⟩ ⟨x₁, hx₁S, fun hcl ↦ disjoint_left.mp hdisj hx₁S
      (by rw [hA_open.frontier_eq]; exact ⟨hcl, hx₁nA⟩)⟩
  exact hzncl (subset_closure hzA)

private lemma hasFDerivAt_local_of_flat_halfspace {B : Set (Fin n → ℝ)} (hB_open : IsOpen B)
    {y₀ : Fin n → ℝ} (hy₀B : y₀ ∈ B) (i₀ : Fin n) (hy₀_zero : y₀ i₀ = 0)
    {s : ℝ} (hs_sq : s * s = 1) {g : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ)}
    (hg_cont : ContinuousOn g B)
    (hloc_pos : ∀ q ∈ B, 0 < s * q i₀ → ∃ V, IsOpen V ∧ q ∈ V ∧ ∃ F_V : (Fin n → ℝ) → ℝ,
      ∀ y ∈ B ∩ V, 0 < s * y i₀ → HasFDerivAt F_V (g y) y)
    (hzero_neg : ∀ y ∈ B, s * y i₀ < 0 → g y = 0) :
    ∃ U ⊆ B, IsOpen U ∧ y₀ ∈ U ∧ ∃ F_U : (Fin n → ℝ) → ℝ, ∀ y ∈ U, HasFDerivAt F_U (g y) y := by
  let ℓ : (Fin n → ℝ) →L[ℝ] ℝ :=
    s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i₀
  let v₀ : Fin n → ℝ := s • Pi.single i₀ 1
  let P : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.id ℝ (Fin n → ℝ) - ℓ.smulRight v₀
  have hℓ_apply : ∀ y : Fin n → ℝ, ℓ y = s * y i₀ := fun y ↦ by simp [ℓ]
  have hℓv₀ : ℓ v₀ = 1 := by simp [ℓ, v₀, hs_sq]
  have hPv₀ : P v₀ = 0 := by simp [P, hℓv₀]
  have hdecomp : ∀ y : Fin n → ℝ, P y + ℓ y • v₀ = y := fun y ↦ by simp [P]
  have hℓP : ∀ y : Fin n → ℝ, ℓ (P y) = 0 := fun y ↦ by simp [P, hℓv₀]
  obtain ⟨U, hUB, hUo, _, hy₀U, F_U, hFU⟩ := hasFDerivAt_local_of_graph_const hB_open hy₀B hdecomp
    hPv₀ hℓv₀ hℓP (ψ := fun _ ↦ 0) (Lψ := 0) one_pos (fun _ _ _ _ ↦ by simp) (fun _ ↦ rfl)
    (by simp [hℓ_apply, hy₀_zero]) hg_cont
    (fun q hqB hq_pos ↦ by
      rw [hℓ_apply] at hq_pos
      obtain ⟨V, hVo, hqV, F_V, hFV⟩ := hloc_pos q hqB hq_pos
      exact ⟨V, hVo, hqV, F_V, fun y hy hy_pos ↦ hFV y hy (by rwa [← hℓ_apply])⟩)
    (c₀ := 0) (fun y hyB hy_neg ↦ hzero_neg y hyB (by rwa [← hℓ_apply]))
  exact ⟨U, hUB, hUo, hy₀U, F_U, hFU⟩

private lemma continuousOn_halfspace_trunc {B : Set (Fin n → ℝ)} (hB_open : IsOpen B)
    (i₀ : Fin n) {s : ℝ} (hs_sq : s * s = 1) {b : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ)}
    (hb_cont : ContinuousOn b B) (hb_zero : ∀ y ∈ B, y i₀ = 0 → b y = 0) :
    ContinuousOn (fun y ↦ if 0 < s * y i₀ then b y else 0) B := by
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hs_sq; exact zero_ne_one hs_sq
  intro y hyB
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_trichotomy 0 (s * y i₀) with hy_pos | hy_zero | hy_neg
  · refine (hb_cont.continuousAt (hB_open.mem_nhds hyB)).congr ?_
    filter_upwards [(isOpen_lt continuous_const
      (continuous_const.mul (continuous_apply i₀))).mem_nhds hy_pos] with z hz
    change 0 < s * z i₀ at hz
    split_ifs
    rfl
  · have hyi : y i₀ = 0 := (mul_eq_zero.mp hy_zero.symm).resolve_left hs_ne
    have hby : b y = 0 := hb_zero y hyB hyi
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hb_δ⟩ :=
      Metric.continuousAt_iff.mp (hb_cont.continuousAt (hB_open.mem_nhds hyB)) ε hε
    refine ⟨δ, hδ, fun {z} hz ↦ ?_⟩
    split_ifs with h1 h2
    · linarith
    · rw [← hby]; exact hb_δ hz
    · linarith
    · simpa using hε
  · refine (continuousAt_const (y := (0 : (Fin n → ℝ) →L[ℝ] ℝ))).congr ?_
    filter_upwards [(isOpen_lt (continuous_const.mul (continuous_apply i₀))
      continuous_const).mem_nhds hy_neg] with z hz
    change s * z i₀ < 0 at hz
    split_ifs with h1
    · linarith
    · rfl

private lemma chart_ball_const_and_sides {X A : Set (Fin n → ℝ)}
    {atilde : (Fin n → ℝ) → (Fin n → ℝ)} (hA_open : IsOpen A)
    (hconst_comp : ∀ x ∈ X \ A, ∀ y ∈ connectedComponentIn (X \ A) x, atilde y = atilde x)
    {e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {p : Fin n → ℝ} (hp : p ∈ frontier A ∩ X) (hpe : p ∈ e.source) (he_src_X : e.source ⊆ X)
    {i₀ : Fin n} (he_mem : ∀ x ∈ e.source, x ∈ frontier A ∩ X ↔ e x i₀ = 0)
    {δ : ℝ} (hδ : 0 < δ) (hB_target : Metric.ball (e p) δ ⊆ e.target) :
    let B : Set (Fin n → ℝ) := Metric.ball (e p) δ
    let W_ball : Set (Fin n → ℝ) := e.source ∩ e ⁻¹' B
    W_ball = e.symm '' B ∧
      (e.symm '' {y ∈ B | 0 < (1 : ℝ) * y i₀} ⊆ A ∨
        e.symm '' {y ∈ B | 0 < (1 : ℝ) * y i₀} ⊆ X \ A) ∧
      (e.symm '' {y ∈ B | 0 < (-1 : ℝ) * y i₀} ⊆ A ∨
        e.symm '' {y ∈ B | 0 < (-1 : ℝ) * y i₀} ⊆ X \ A) ∧
      (∀ y ∈ B, y i₀ = 0 → e.symm y ∈ X \ A) ∧
      (∀ x ∈ W_ball ∩ (X \ A), atilde x = atilde p) := by
  intro B W_ball
  let y₀ : Fin n → ℝ := e p
  have hy₀B : y₀ ∈ B := Metric.mem_ball_self hδ
  have hW_ball_eq : W_ball = e.symm '' B := by
    ext x; refine ⟨fun ⟨hxs, hxB⟩ ↦ ⟨e x, hxB, e.left_inv hxs⟩, ?_⟩
    rintro ⟨y, hyB, rfl⟩
    refine ⟨e.map_target (hB_target hyB), ?_⟩
    change e (e.symm y) ∈ B
    rwa [e.right_inv (hB_target hyB)]
  let ℓ₀ : (Fin n → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i₀
  let B_pos : Set (Fin n → ℝ) := B ∩ ℓ₀ ⁻¹' Ioi 0
  let B_neg : Set (Fin n → ℝ) := B ∩ ℓ₀ ⁻¹' Iio 0
  let H_B : Set (Fin n → ℝ) := B ∩ ℓ₀ ⁻¹' {0}
  have hconv_slice : ∀ I : Set ℝ, Convex ℝ I → IsPreconnected (e.symm '' (B ∩ ℓ₀ ⁻¹' I)) :=
    fun I hI ↦ (((convex_ball y₀ δ).inter (hI.linear_preimage ℓ₀.toLinearMap)).isPreconnected
      ).image e.symm (e.continuousOn_symm.mono (inter_subset_left.trans hB_target))
  have hdisj_side : ∀ I : Set ℝ, (0 : ℝ) ∉ I →
      Disjoint (e.symm '' (B ∩ ℓ₀ ⁻¹' I)) (frontier A) := by
    intro I h0I
    rw [disjoint_left]
    rintro _ ⟨y, ⟨hyB, hyI⟩, rfl⟩ hfr
    have hys : e.symm y ∈ e.source := e.map_target (hB_target hyB)
    have hyz : e (e.symm y) i₀ = 0 := (he_mem (e.symm y) hys).mp ⟨hfr, he_src_X hys⟩
    rw [e.right_inv (hB_target hyB)] at hyz
    exact h0I (hyz ▸ hyI)
  have hside_pos : e.symm '' B_pos ⊆ A ∨ e.symm '' B_pos ⊆ X \ A :=
    subset_or_subset_sdiff_of_disjoint_frontier hA_open
      (by rintro _ ⟨y, hy, rfl⟩; exact he_src_X (e.map_target (hB_target hy.1)))
      (hconv_slice (Ioi 0) (convex_Ioi 0)) (hdisj_side (Ioi 0) (lt_irrefl 0))
  have hside_neg : e.symm '' B_neg ⊆ A ∨ e.symm '' B_neg ⊆ X \ A :=
    subset_or_subset_sdiff_of_disjoint_frontier hA_open
      (by rintro _ ⟨y, hy, rfl⟩; exact he_src_X (e.map_target (hB_target hy.1)))
      (hconv_slice (Iio 0) (convex_Iio 0)) (hdisj_side (Iio 0) (lt_irrefl 0))
  have hHB_sdiff : ∀ y ∈ B, y i₀ = 0 → e.symm y ∈ X \ A := fun y hyB hy0 ↦ by
    have hys : e.symm y ∈ e.source := e.map_target (hB_target hyB)
    have hfr : e.symm y ∈ frontier A ∩ X :=
      (he_mem (e.symm y) hys).mpr (by rwa [e.right_inv (hB_target hyB)])
    rw [hA_open.frontier_eq] at hfr
    exact ⟨hfr.2, hfr.1.2⟩
  have hW_sdiff_pre : IsPreconnected (W_ball ∩ (X \ A)) := by
    let I_sdiff : Set ℝ := {t : ℝ | (0 < t → e.symm '' B_pos ⊆ X \ A) ∧
      (t < 0 → e.symm '' B_neg ⊆ X \ A)}
    have hI_conv : Convex ℝ I_sdiff := by
      intro t₁ ht₁ t₂ ht₂ u v hu hv huv
      refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
      · by_cases h1 : 0 < t₁
        · exact ht₁.1 h1
        · exact ht₂.1 (by dsimp at hpos; nlinarith)
      · by_cases h1 : t₁ < 0
        · exact ht₁.2 h1
        · exact ht₂.2 (by dsimp at hneg; nlinarith)
    have hW_inter_eq : W_ball ∩ (X \ A) = e.symm '' (B ∩ ℓ₀ ⁻¹' I_sdiff) := by
      ext x; constructor
      · rintro ⟨hxW, hx_sdiff⟩
        rw [hW_ball_eq] at hxW
        obtain ⟨y, hyB, rfl⟩ := hxW
        refine ⟨y, ⟨hyB, ?_, ?_⟩, rfl⟩
        · intro hy_pos
          exact hside_pos.resolve_left fun hsubA ↦ hx_sdiff.2 (hsubA ⟨y, ⟨hyB, hy_pos⟩, rfl⟩)
        · intro hy_neg
          exact hside_neg.resolve_left fun hsubA ↦ hx_sdiff.2 (hsubA ⟨y, ⟨hyB, hy_neg⟩, rfl⟩)
      · rintro ⟨y, ⟨hyB, hyI⟩, rfl⟩
        refine ⟨hW_ball_eq.symm ▸ ⟨y, hyB, rfl⟩, ?_⟩
        rcases lt_trichotomy 0 (ℓ₀ y) with hy_pos | hy_zero | hy_neg
        · exact hyI.1 hy_pos ⟨y, ⟨hyB, hy_pos⟩, rfl⟩
        · exact hHB_sdiff y hyB hy_zero.symm
        · exact hyI.2 hy_neg ⟨y, ⟨hyB, hy_neg⟩, rfl⟩
    rw [hW_inter_eq]
    exact hconv_slice I_sdiff hI_conv
  have hp_notA : p ∉ A := by
    have hp_fr := hp.1; rw [hA_open.frontier_eq] at hp_fr; exact hp_fr.2
  have hp_W_sdiff : p ∈ W_ball ∩ (X \ A) := ⟨⟨hpe, hy₀B⟩, hp.2, hp_notA⟩
  have hB_pos_eq : {y ∈ B | 0 < (1 : ℝ) * y i₀} = B_pos := by ext y; simp [B_pos, ℓ₀]
  have hB_neg_eq : {y ∈ B | 0 < (-1 : ℝ) * y i₀} = B_neg := by ext y; simp [B_neg, ℓ₀]
  exact ⟨hW_ball_eq, hB_pos_eq.symm ▸ hside_pos, hB_neg_eq.symm ▸ hside_neg, hHB_sdiff,
    fun x hx ↦ hconst_comp p ⟨hp.2, hp_notA⟩ x
      (hW_sdiff_pre.subset_connectedComponentIn hp_W_sdiff inter_subset_right hx)⟩

private lemma exists_local_const_and_primitive_at_frontier {X A : Set (Fin n → ℝ)}
    {a atilde : (Fin n → ℝ) → (Fin n → ℝ)} (hX_open : IsOpen X) (hA_open : IsOpen A)
    (hM : (frontier A ∩ X).Nonempty → TauCeti.IsAnalyticSubmanifold (n - 1) (frontier A ∩ X))
    (ha_closed : IsClosedContinuous1Form A a) (hatilde_cont : IsContinuous1Form X atilde)
    (hext : Set.EqOn atilde a A)
    (hconst_comp : ∀ x ∈ X \ A, ∀ y ∈ connectedComponentIn (X \ A) x, atilde y = atilde x)
    {p : Fin n → ℝ} (hp : p ∈ frontier A ∩ X) :
    ∃ W ⊆ X, IsOpen W ∧ p ∈ W ∧ (∀ x ∈ W ∩ (X \ A), atilde x = atilde p) ∧
      ∃ F_W : (Fin n → ℝ) → ℝ, ∀ x ∈ W, HasFDerivAt F_W (oneFormCLM atilde x) x := by
  have hn1 : 1 ≤ n := pos_dim_of_frontier_nonempty hA_open hp
  let i₀ : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨e₀, hpe₀, he₀⟩ := (hM ⟨p, hp⟩).exists_isAnalyticChart p hp
  let e := e₀.restrOpen X hX_open
  have he : TauCeti.IsAnalyticChart (n - 1) (frontier A ∩ X) e := he₀.restrOpen hX_open
  have hpe : p ∈ e.source := ⟨hpe₀, hp.2⟩
  have he_src_X : e.source ⊆ X := inter_subset_right
  have he_mem : ∀ x ∈ e.source, x ∈ frontier A ∩ X ↔ e x i₀ = 0 := fun x hxe ↦ by
    rw [he.mem_iff hxe]
    exact ⟨fun h ↦ h i₀ (by simp [i₀]), fun h j hj ↦ by
      have hjeq : j = i₀ := Fin.ext (by dsimp [i₀]; omega)
      rwa [hjeq]⟩
  let y₀ : Fin n → ℝ := e p
  have hy₀_zero : y₀ i₀ = 0 := (he_mem p hpe).mp hp
  obtain ⟨δ, hδ, hB_target⟩ := Metric.isOpen_iff.mp e.open_target y₀ (e.map_source hpe)
  let B : Set (Fin n → ℝ) := Metric.ball y₀ δ
  have hy₀B : y₀ ∈ B := Metric.mem_ball_self hδ
  let W_ball : Set (Fin n → ℝ) := e.source ∩ e ⁻¹' B
  obtain ⟨hW_ball_eq, hside_pos, hside_neg, hHB_sdiff, hatilde_const⟩ :=
    chart_ball_const_and_sides hA_open hconst_comp hp hpe he_src_X he_mem hδ hB_target
  let c₀ : Fin n → ℝ := atilde p
  let c_clm : (Fin n → ℝ) →L[ℝ] ℝ := oneFormCLM (fun _ ↦ c₀) p
  let atilde' : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ atilde x - c₀
  have hatilde'_cont : ContinuousOn (oneFormCLM atilde') X :=
    (hatilde_cont.sub (isContinuous1Form_const X c₀)).continuousOn_oneFormCLM
  have hatilde_split : ∀ x, oneFormCLM atilde x = oneFormCLM atilde' x + c_clm := fun x ↦ by
    ext v; simp [atilde', c_clm, sub_mul, Finset.sum_sub_distrib]
  let b : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ) := fun y ↦
    (oneFormCLM atilde' (e.symm y)).comp (fderiv ℝ e.symm y)
  have hb_cont : ContinuousOn b B :=
    (hatilde'_cont.comp (e.continuousOn_symm.mono hB_target) fun y hyB ↦
      he_src_X (e.map_target (hB_target hyB))).clm_comp
      (fun y hyB ↦
        ((he.analyticOnNhd_symm y (hB_target hyB)).fderiv).continuousAt.continuousWithinAt)
  have hb_zero_sdiff : ∀ y ∈ B, e.symm y ∈ X \ A → b y = 0 := fun y hyB hy_sdiff ↦ by
    have h0 : atilde' (e.symm y) = 0 :=
      sub_eq_zero.mpr (hatilde_const (e.symm y) ⟨hW_ball_eq.symm ▸ ⟨y, hyB, rfl⟩, hy_sdiff⟩)
    have hclm0 : oneFormCLM atilde' (e.symm y) = 0 := by ext v; simp [h0]
    simp [b, hclm0]
  have hb_zero_HB : ∀ y ∈ B, y i₀ = 0 → b y = 0 := fun y hyB hy0 ↦
    hb_zero_sdiff y hyB (hHB_sdiff y hyB hy0)
  have hhalf_prim : ∀ (s : ℝ), s * s = 1 →
      (e.symm '' {y ∈ B | 0 < s * y i₀} ⊆ A ∨ e.symm '' {y ∈ B | 0 < s * y i₀} ⊆ X \ A) →
      ∃ U_s ⊆ B, IsOpen U_s ∧ y₀ ∈ U_s ∧ ∃ G_s : (Fin n → ℝ) → ℝ,
        ∀ y ∈ U_s, HasFDerivAt G_s (if 0 < s * y i₀ then b y else 0) y := by
    intro s hs_sq hside_s
    refine hasFDerivAt_local_of_flat_halfspace Metric.isOpen_ball hy₀B i₀ hy₀_zero hs_sq
      (continuousOn_halfspace_trunc Metric.isOpen_ball i₀ hs_sq hb_cont hb_zero_HB)
      (fun q hqB hq_pos ↦ ?_) (fun y _ hy_neg ↦ by
        split_ifs with h
        · linarith
        · rfl)
    rcases hside_s with hsubA | hsub_sdiff
    · have hqA : e.symm q ∈ A := hsubA ⟨q, ⟨hqB, hq_pos⟩, rfl⟩
      obtain ⟨r_q, hr_q, hbq⟩ := Metric.isOpen_iff.mp hA_open (e.symm q) hqA
      have hball_prim := exists_hasFDerivAt_ball_of_isClosedContinuous1Form ha_closed hr_q hbq
      let V : Set (Fin n → ℝ) := e.target ∩ e.symm ⁻¹' Metric.ball (e.symm q) r_q
      have hV_open : IsOpen V := e.symm.isOpen_inter_preimage Metric.isOpen_ball
      let Φ_q : (Fin n → ℝ) → ℝ := lineIntegral1Form a (e.symm q) - c_clm
      refine ⟨V, hV_open, ⟨hB_target hqB, Metric.mem_ball_self hr_q⟩, Φ_q ∘ e.symm,
        fun y ⟨hyB, _, hy_ball⟩ hy_pos ↦ ?_⟩
      split_ifs
      have hd_Φ : HasFDerivAt Φ_q (oneFormCLM atilde' (e.symm y)) (e.symm y) := by
        have hd1 := hball_prim (e.symm y) hy_ball
        rw [← oneFormCLM_eq_iff.mpr (hext (hbq hy_ball)), hatilde_split] at hd1
        exact (hd1.sub c_clm.hasFDerivAt).congr_fderiv (add_sub_cancel_right _ _)
      exact hd_Φ.comp y (he.analyticOnNhd_symm y (hB_target hyB)).differentiableAt.hasFDerivAt
    · refine ⟨univ, isOpen_univ, mem_univ q, 0, fun y ⟨hyB, _⟩ hy_pos ↦ ?_⟩
      split_ifs
      rw [hb_zero_sdiff y hyB (hsub_sdiff ⟨y, ⟨hyB, hy_pos⟩, rfl⟩)]
      exact hasFDerivAt_const 0 y
  obtain ⟨U₁, hU₁B, hU₁o, hy₀U₁, G₁, hG₁⟩ := hhalf_prim 1 (by ring) hside_pos
  obtain ⟨U₂, hU₂B, hU₂o, hy₀U₂, G₂, hG₂⟩ := hhalf_prim (-1) (by ring) hside_neg
  let U_y : Set (Fin n → ℝ) := U₁ ∩ U₂
  let G : (Fin n → ℝ) → ℝ := fun y ↦ G₁ y + G₂ y
  have hG_deriv : ∀ y ∈ U_y, HasFDerivAt G (b y) y := fun y ⟨hy₁, hy₂⟩ ↦ by
    have hd := (hG₁ y hy₁).add (hG₂ y hy₂)
    have hsum : (if 0 < 1 * y i₀ then b y else 0) + (if 0 < -1 * y i₀ then b y else 0) = b y := by
      split_ifs with h1 h2
      · linarith
      · exact add_zero (b y)
      · exact zero_add (b y)
      · rw [add_zero]; exact (hb_zero_HB y (hU₁B hy₁) (by linarith)).symm
    rwa [hsum] at hd
  let W : Set (Fin n → ℝ) := e.source ∩ e ⁻¹' U_y
  have hW_open : IsOpen W := e.isOpen_inter_preimage (hU₁o.inter hU₂o)
  have hW_sub_ball : W ⊆ W_ball := inter_subset_inter_right e.source
    (preimage_mono (inter_subset_left.trans hU₁B))
  refine ⟨W, inter_subset_left.trans he_src_X, hW_open, ⟨hpe, hy₀U₁, hy₀U₂⟩,
    fun x hx ↦ hatilde_const x ⟨hW_sub_ball hx.1, hx.2⟩, fun x ↦ G (e x) + c_clm x, fun x hxW ↦ ?_⟩
  have hxs : x ∈ e.source := hxW.1
  have hex_t : e x ∈ e.target := e.map_source hxs
  have hd_e : HasFDerivAt e (fderiv ℝ e x) x :=
    (he.analyticOnNhd x hxs).differentiableAt.hasFDerivAt
  have hd_es : HasFDerivAt e.symm (fderiv ℝ e.symm (e x)) (e x) :=
    (he.analyticOnNhd_symm (e x) hex_t).differentiableAt.hasFDerivAt
  have hleft : (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) =
      ContinuousLinearMap.id ℝ (Fin n → ℝ) :=
    (hd_es.comp x hd_e).unique <|
      (hasFDerivAt_id x).congr_of_eventuallyEq (e.eventually_left_inverse hxs)
  have hd_comp : HasFDerivAt (fun z ↦ G (e z)) (oneFormCLM atilde' x) x := by
    refine ((hG_deriv (e x) hxW.2).comp x hd_e).congr_fderiv ?_
    dsimp [b]
    rw [e.left_inv hxs, ContinuousLinearMap.comp_assoc, hleft, ContinuousLinearMap.comp_id]
  rw [hatilde_split x]
  exact hd_comp.add c_clm.hasFDerivAt

/-- **Luo's `C¹` Convex Extension Theorem across Real-Analytic Codimension-`1` Boundaries**:
let `X ⊆ Fin n → ℝ` be open and convex, `A ⊆ X` be open such that `frontier A ∩ X` (when nonempty)
is an `(n - 1)`-dimensional real-analytic submanifold, and `a` be a closed continuous `1`-form on
`A` whose local line-integral primitives `lineIntegral1Form a p` are locally convex on `A`. If
`atilde` is continuous on `X`, extends `a` from `A`, and is constant on each connected component of
`X \ A`, then for any `base ∈ X`, `lineIntegral1Form atilde base` is `C¹`-smooth and convex on `X`
with Fréchet derivative `oneFormCLM atilde`, recovers `lineIntegral1Form a x y` along segments in
`A`, and agrees with any primitive `F` of `a` on preconnected `A` normalized by `F base = 0`. -/
theorem luo_convex_extension_analytic {X A : Set (Fin n → ℝ)}
    {a atilde : (Fin n → ℝ) → (Fin n → ℝ)} {base : Fin n → ℝ}
    (hX_open : IsOpen X) (hX_conv : Convex ℝ X)
    (hA_sub : A ⊆ X) (hA_open : IsOpen A)
    (hM : (frontier A ∩ X).Nonempty → TauCeti.IsAnalyticSubmanifold (n - 1) (frontier A ∩ X))
    (ha_closed : IsClosedContinuous1Form A a)
    (hloc_conv : ∀ p ∈ A, ∃ U ⊆ A, IsOpen U ∧ Convex ℝ U ∧ p ∈ U ∧
      ConvexOn ℝ U (lineIntegral1Form a p))
    (hatilde_cont : IsContinuous1Form X atilde)
    (hext : Set.EqOn atilde a A)
    (hconst_comp : ∀ x ∈ X \ A, ∀ y ∈ connectedComponentIn (X \ A) x, atilde y = atilde x)
    (hbase : base ∈ X) :
    ConvexOn ℝ X (lineIntegral1Form atilde base) ∧
      ContDiffOn ℝ 1 (lineIntegral1Form atilde base) X ∧
      (∀ x ∈ X, HasFDerivAt (lineIntegral1Form atilde base) (oneFormCLM atilde x) x) ∧
      (∀ x y : Fin n → ℝ, segment ℝ x y ⊆ A →
        lineIntegral1Form atilde base y - lineIntegral1Form atilde base x =
          lineIntegral1Form a x y) ∧
      (∀ F : (Fin n → ℝ) → ℝ, base ∈ A → IsPreconnected A →
        (∀ x ∈ A, HasFDerivAt F (oneFormCLM a x) x) → F base = 0 →
        Set.EqOn (lineIntegral1Form atilde base) F A) := by
  have hsdiff_data : ∀ p : ↑(X \ A), ∃ W ⊆ X, IsOpen W ∧ p.1 ∈ W ∧
      (∀ x ∈ W ∩ (X \ A), atilde x = atilde p.1) ∧
      ∃ F_W : (Fin n → ℝ) → ℝ, ∀ x ∈ W, HasFDerivAt F_W (oneFormCLM atilde x) x := by
    rintro ⟨p, hpX, hpA⟩
    by_cases hp_cl : p ∈ closure A
    · have hp_fr : p ∈ frontier A ∩ X := by
        rw [hA_open.frontier_eq]; exact ⟨⟨hp_cl, hpA⟩, hpX⟩
      exact exists_local_const_and_primitive_at_frontier hX_open hA_open hM ha_closed
        hatilde_cont hext hconst_comp hp_fr
    · obtain ⟨r, hr, hbr⟩ :=
        Metric.isOpen_iff.mp (hX_open.sdiff isClosed_closure) p ⟨hpX, hp_cl⟩
      let B_p := Metric.ball p r
      have hBp_sdiff : B_p ⊆ X \ A :=
        hbr.trans (sdiff_subset_sdiff_right subset_closure)
      have hBp_const : ∀ x ∈ B_p, atilde x = atilde p := fun x hxB ↦
        hconst_comp p ⟨hpX, hpA⟩ x
          ((convex_ball p r).isPreconnected.subset_connectedComponentIn
            (Metric.mem_ball_self hr) hBp_sdiff hxB)
      let L : (Fin n → ℝ) →L[ℝ] ℝ := oneFormCLM (fun _ ↦ atilde p) p
      refine ⟨B_p, fun x hx ↦ (hbr hx).1, Metric.isOpen_ball, Metric.mem_ball_self hr,
        fun x hx ↦ hBp_const x hx.1, L, fun x hxB ↦ ?_⟩
      have hL : oneFormCLM atilde x = L := by simp [L, hBp_const x hxB]
      rw [hL]; exact L.hasFDerivAt
  choose W_fn hWX hW_open hpW hW_const F_fn hF_deriv using hsdiff_data
  obtain ⟨s, hs_cnt, hs_union⟩ := TopologicalSpace.isOpen_iUnion_countable W_fn hW_open
  have : Countable s := hs_cnt.to_subtype
  let K : s → Set (Fin n → ℝ) := fun q ↦ W_fn q.1 ∩ (X \ A)
  have hcov : X \ A ⊆ ⋃ q : s, K q := fun x hx ↦ by
    have hxU : x ∈ ⋃ p : ↑(X \ A), W_fn p := mem_iUnion.mpr ⟨⟨x, hx⟩, hpW ⟨x, hx⟩⟩
    rw [← hs_union] at hxU
    obtain ⟨p, hp_s, hxp⟩ := mem_iUnion₂.mp hxU
    exact mem_iUnion.mpr ⟨⟨p, hp_s⟩, hxp, hx⟩
  have hconst_K : ∀ q : s, ∀ x ∈ X ∩ K q, ∀ y ∈ X ∩ K q,
      oneFormCLM atilde x = oneFormCLM atilde y := fun q x hx y hy ↦ by
    rw [oneFormCLM_eq_iff, hW_const q.1 x hx.2, hW_const q.1 y hy.2]
  have hA_conv : ∀ p ∈ A, ∃ U ⊆ A, IsOpen U ∧ Convex ℝ U ∧ p ∈ U ∧
      ∃ F_U : (Fin n → ℝ) → ℝ, (∀ y ∈ U, HasFDerivAt F_U (oneFormCLM atilde y) y) ∧
        ConvexOn ℝ U F_U := fun p hpA ↦ by
    obtain ⟨U₀, hU₀A, hU₀o, _, hpU₀, hconv₀⟩ := hloc_conv p hpA
    obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hU₀o p hpU₀
    have hball_prim :=
      exists_hasFDerivAt_ball_of_isClosedContinuous1Form ha_closed hr (hbr.trans hU₀A)
    exact ⟨Metric.ball p r, hbr.trans hU₀A, Metric.isOpen_ball, convex_ball p r,
      Metric.mem_ball_self hr, lineIntegral1Form a p,
      fun y hy ↦ by rw [oneFormCLM_eq_iff.mpr (hext (hU₀A (hbr hy)))]; exact hball_prim y hy,
      hconv₀.subset hbr (convex_ball p r)⟩
  have hloc : ∀ p ∈ X, ∃ U, IsOpen U ∧ p ∈ U ∧
      ∃ F_U : (Fin n → ℝ) → ℝ, ∀ y ∈ X ∩ U, HasFDerivAt F_U (oneFormCLM atilde y) y := by
    intro p hpX
    by_cases hpA : p ∈ A
    · obtain ⟨U, _, hUo, _, hpU, F_U, hFU, _⟩ := hA_conv p hpA
      exact ⟨U, hUo, hpU, F_U, fun y hy ↦ hFU y hy.2⟩
    · exact ⟨W_fn ⟨p, hpX, hpA⟩, hW_open ⟨p, hpX, hpA⟩, hpW ⟨p, hpX, hpA⟩,
        F_fn ⟨p, hpX, hpA⟩, fun y hy ↦ hF_deriv ⟨p, hpX, hpA⟩ y hy.2⟩
  obtain ⟨hconv_ext, hc1_ext, hderiv_ext⟩ :=
    luo_convex_extension hX_open hX_conv hbase hatilde_cont.continuousOn_oneFormCLM hloc
      hA_sub hA_open hA_conv hcov hconst_K
  refine ⟨hconv_ext, hc1_ext, hderiv_ext, ?_, ?_⟩
  · intro x y hseg
    exact lineIntegral1Form_sub_eq_of_segment_subset ha_closed.2.1 hext
      (fun z hz ↦ hderiv_ext z (hA_sub hz)) hseg
  · intro F hbaseA hA_conn hF hF0
    exact eqOn_of_hasFDerivAt_oneFormCLM hA_open hA_conn hbaseA
      (fun x hx ↦ by rw [← oneFormCLM_eq_iff.mpr (hext hx)]; exact hderiv_ext x (hA_sub hx))
      hF (by rw [lineIntegral1Form_self, hF0])

/-- **Luo's `C¹` Concave Extension Theorem across Real-Analytic Codimension-`1` Boundaries**:
concave dual of `luo_convex_extension_analytic`. -/
theorem luo_concave_extension_analytic {X A : Set (Fin n → ℝ)}
    {a atilde : (Fin n → ℝ) → (Fin n → ℝ)} {base : Fin n → ℝ}
    (hX_open : IsOpen X) (hX_conv : Convex ℝ X)
    (hA_sub : A ⊆ X) (hA_open : IsOpen A)
    (hM : (frontier A ∩ X).Nonempty → TauCeti.IsAnalyticSubmanifold (n - 1) (frontier A ∩ X))
    (ha_closed : IsClosedContinuous1Form A a)
    (hloc_conc : ∀ p ∈ A, ∃ U ⊆ A, IsOpen U ∧ Convex ℝ U ∧ p ∈ U ∧
      ConcaveOn ℝ U (lineIntegral1Form a p))
    (hatilde_cont : IsContinuous1Form X atilde)
    (hext : Set.EqOn atilde a A)
    (hconst_comp : ∀ x ∈ X \ A, ∀ y ∈ connectedComponentIn (X \ A) x, atilde y = atilde x)
    (hbase : base ∈ X) :
    ConcaveOn ℝ X (lineIntegral1Form atilde base) ∧
      ContDiffOn ℝ 1 (lineIntegral1Form atilde base) X ∧
      (∀ x ∈ X, HasFDerivAt (lineIntegral1Form atilde base) (oneFormCLM atilde x) x) ∧
      (∀ x y : Fin n → ℝ, segment ℝ x y ⊆ A →
        lineIntegral1Form atilde base y - lineIntegral1Form atilde base x =
          lineIntegral1Form a x y) ∧
      (∀ F : (Fin n → ℝ) → ℝ, base ∈ A → IsPreconnected A →
        (∀ x ∈ A, HasFDerivAt F (oneFormCLM a x) x) → F base = 0 →
        Set.EqOn (lineIntegral1Form atilde base) F A) := by
  have hneg := luo_convex_extension_analytic hX_open hX_conv hA_sub hA_open hM ha_closed.neg
    (fun p hp ↦ by
      obtain ⟨U, hUA, hUo, hUc, hpU, hconc⟩ := hloc_conc p hp
      refine ⟨U, hUA, hUo, hUc, hpU, ?_⟩
      rw [show lineIntegral1Form (-a) p = -lineIntegral1Form a p from
        funext fun y ↦ lineIntegral1Form_neg a p y]
      exact hconc.neg)
    hatilde_cont.neg (fun x hx ↦ by simp [hext hx])
    (fun x hx y hy ↦ by simp [hconst_comp x hx y hy]) hbase
  rw [show lineIntegral1Form (-atilde) base = -lineIntegral1Form atilde base from
    funext fun y ↦ lineIntegral1Form_neg atilde base y] at hneg
  refine ⟨neg_convexOn_iff.mp hneg.1, ?_,
    fun x hx ↦ by simpa using (hneg.2.2.1 x hx).neg, fun x y hseg ↦ ?_,
    fun F hbaseA hA_conn hF hF0 x hxA ↦ ?_⟩
  · simpa using hneg.2.1.neg
  · have h1 := hneg.2.2.2.1 x y hseg
    simp only [Pi.neg_apply, lineIntegral1Form_neg] at h1
    linarith
  · have h2 := hneg.2.2.2.2 (-F) hbaseA hA_conn
      (fun z hz ↦ by simpa using (hF z hz).neg) (by simp [hF0]) hxA
    simp only [Pi.neg_apply, neg_inj] at h2
    exact h2

end LuoAnalyticExtension

/-! ### Non-degenerate two-dimensional witnesses -/

section Witnesses

private lemma frontier_upperHalfPlane_eq :
    frontier {x : Fin 2 → ℝ | 0 < x 1} = {x : Fin 2 → ℝ | x 1 = 0} := by
  let A : Set (Fin 2 → ℝ) := {x | 0 < x 1}
  let e₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hA_open : IsOpen A := isOpen_lt continuous_const (continuous_apply 1)
  have hcl : closure A = {x : Fin 2 → ℝ | 0 ≤ x 1} := by
    refine Subset.antisymm
      (closure_minimal (fun x (hx : 0 < x 1) ↦ hx.le)
        (isClosed_le continuous_const (continuous_apply 1)))
      fun x (hx : 0 ≤ x 1) ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    refine ⟨x + (ε / 2) • e₁, ?_, ?_⟩
    · change 0 < x 1 + (ε / 2) * e₁ 1
      simp [e₁]; linarith
    · rw [dist_eq_norm, show x - (x + (ε / 2) • e₁) = -((ε / 2) • e₁) by module,
        norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hle : ‖e₁‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; fin_cases i <;> simp [e₁]
      linarith [mul_le_of_le_one_right (by positivity : 0 ≤ ε / 2) hle]
  rw [hA_open.frontier_eq, hcl]
  ext x
  simp only [A, Set.mem_sdiff, mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

private lemma isAnalyticSubmanifold_frontier_upperHalfPlane :
    TauCeti.IsAnalyticSubmanifold (2 - 1) (frontier {x : Fin 2 → ℝ | 0 < x 1} ∩ Set.univ) := by
  rw [inter_univ, frontier_upperHalfPlane_eq]
  convert TauCeti.isAnalyticSubmanifold_coordSubspace (𝕜 := ℝ) (d := 1) (n := 2) (by decide) using 1
  ext x; simp only [mem_ofPred_eq]
  exact ⟨fun hx1 i hi ↦ by fin_cases i <;> simp_all, fun h ↦ h 1 le_rfl⟩

/-- Non-degenerate two-dimensional witness on `Fin 2 → ℝ` across the real-analytic hyperplane
boundary `{x : Fin 2 → ℝ | x 1 = 0}`, confirming that all hypotheses of
`luo_convex_extension_analytic` (with nonempty `frontier A ∩ X`) are jointly satisfiable. -/
theorem luo_convex_extension_analytic_witness :
    let A : Set (Fin 2 → ℝ) := {x | 0 < x 1}
    let a : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ if i = 0 then 1 else x 1
    let atilde : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ if i = 0 then 1 else max (x 1) 0
    let base : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    (frontier A ∩ Set.univ).Nonempty ∧
      IsClosedContinuous1Form A a ∧
      ConvexOn ℝ Set.univ (lineIntegral1Form atilde base) ∧
      ContDiffOn ℝ 1 (lineIntegral1Form atilde base) Set.univ ∧
      (∀ x : Fin 2 → ℝ, HasFDerivAt (lineIntegral1Form atilde base) (oneFormCLM atilde x) x) ∧
      Set.EqOn (lineIntegral1Form atilde base) (fun x ↦ x 0 + (x 1) ^ 2 / 2 - 1 / 2) A := by
  intro A a atilde base
  have hfr_ne : (frontier A ∩ Set.univ).Nonempty := by
    rw [inter_univ, frontier_upperHalfPlane_eq]; exact ⟨0, rfl⟩
  let F : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + (x 1) ^ 2 / 2 - 1 / 2
  have hF_deriv : ∀ x : Fin 2 → ℝ, HasFDerivAt F (oneFormCLM a x) x := fun x ↦ by
    let p₀ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    let p₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    have hsq : HasFDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((1 : ℝ →L[ℝ] ℝ).smulRight (x 1)) (p₁ x) :=
      (((hasDerivAt_pow 2 (x 1)).div_const 2).congr_deriv (by ring)).hasFDerivAt
    have hd1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (y 1) ^ 2 / 2)
        (((1 : ℝ →L[ℝ] ℝ).smulRight (x 1)).comp p₁) x :=
      hsq.comp x p₁.hasFDerivAt
    refine ((p₀.hasFDerivAt.add hd1).sub_const (1 / 2)).congr_fderiv ?_
    ext v; simp [Fin.sum_univ_two, a, p₀, p₁, mul_comm]
  have ha_cont : IsContinuous1Form A a := fun i ↦ by
    fin_cases i
    · exact continuousOn_const
    · exact (continuous_apply 1).continuousOn
  have ha_closed : IsClosedContinuous1Form A a :=
    isClosedContinuous1Form_of_hasFDerivAt (isOpen_lt continuous_const (continuous_apply 1))
      ha_cont (fun x _ ↦ hF_deriv x)
  have hA_open : IsOpen A := isOpen_lt continuous_const (continuous_apply 1)
  have hA_conv : Convex ℝ A := (convex_Ioi 0).linear_preimage
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).toLinearMap
  have hloc_conv : ∀ p ∈ A, ∃ U ⊆ A, IsOpen U ∧ Convex ℝ U ∧ p ∈ U ∧
      ConvexOn ℝ U (lineIntegral1Form a p) := fun p hpA ↦ by
    refine ⟨A, Subset.rfl, hA_open, hA_conv, hpA, ?_⟩
    have hFp_conv : ConvexOn ℝ A (fun y ↦ F y - F p) := by
      refine ⟨hA_conv, fun x _ y _ u v hu hv huv ↦ ?_⟩
      simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hdiff : (u + v) * (u * (x 0 + x 1 ^ 2 / 2 - 1 / 2 - (p 0 + p 1 ^ 2 / 2 - 1 / 2)) +
            v * (y 0 + y 1 ^ 2 / 2 - 1 / 2 - (p 0 + p 1 ^ 2 / 2 - 1 / 2))) -
          ((u + v) * (u * x 0 + v * y 0) + (u * x 1 + v * y 1) ^ 2 / 2 -
            (u + v) ^ 2 * (1 / 2 + p 0 + p 1 ^ 2 / 2 - 1 / 2)) =
          u * v * (x 1 - y 1) ^ 2 / 2 := by ring
      rw [huv, one_mul, one_mul, one_pow, one_mul] at hdiff
      linarith [show 0 ≤ u * v * (x 1 - y 1) ^ 2 / 2 by positivity]
    exact hFp_conv.congr fun y hyA ↦ (segmentPotential_eq_sub_of_hasFDerivAt
      ha_cont.continuousOn_oneFormCLM (fun z _ ↦ hF_deriv z) (hA_conv.segment_subset hpA hyA)).symm
  have hatilde_cont : IsContinuous1Form Set.univ atilde := fun i ↦ by
    fin_cases i
    · exact continuousOn_const
    · exact ((continuous_apply 1).max continuous_const).continuousOn
  have hext : Set.EqOn atilde a A := fun x (hx : 0 < x 1) ↦ by
    ext i; fin_cases i <;> simp [atilde, a, max_eq_left hx.le]
  have hconst_comp : ∀ x ∈ Set.univ \ A, ∀ y ∈ connectedComponentIn (Set.univ \ A) x,
      atilde y = atilde x := fun x hx y hy ↦ by
    have hx1 : x 1 ≤ 0 := not_lt.mp hx.2
    have hy1 : y 1 ≤ 0 := not_lt.mp (connectedComponentIn_subset (Set.univ \ A) x hy).2
    ext i; fin_cases i <;> simp [atilde, max_eq_right hx1, max_eq_right hy1]
  have hres := luo_convex_extension_analytic isOpen_univ convex_univ (subset_univ A) hA_open
    (fun _ ↦ isAnalyticSubmanifold_frontier_upperHalfPlane) ha_closed hloc_conv hatilde_cont hext
    hconst_comp (mem_univ base)
  refine ⟨hfr_ne, ha_closed, hres.1, hres.2.1, fun x ↦ hres.2.2.1 x (mem_univ x),
    hres.2.2.2.2 F (by simp [A, base]) hA_conv.isPreconnected (fun x _ ↦ hF_deriv x)
      (by simp [F, base])⟩

/-- Non-degenerate two-dimensional concave witness on `Fin 2 → ℝ` confirming joint satisfiability
of all hypotheses of `luo_concave_extension_analytic`. -/
theorem luo_concave_extension_analytic_witness :
    let A : Set (Fin 2 → ℝ) := {x | 0 < x 1}
    let atilde : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ if i = 0 then -1 else -max (x 1) 0
    let base : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    (frontier A ∩ Set.univ).Nonempty ∧
      ConcaveOn ℝ Set.univ (lineIntegral1Form atilde base) ∧
      ContDiffOn ℝ 1 (lineIntegral1Form atilde base) Set.univ ∧
      (∀ x : Fin 2 → ℝ, HasFDerivAt (lineIntegral1Form atilde base) (oneFormCLM atilde x) x) := by
  intro A atilde base
  obtain ⟨hfr, _, hconv, hc1, hderiv, _⟩ := luo_convex_extension_analytic_witness
  let atilde₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ if i = 0 then 1 else max (x 1) 0
  have heq : atilde = -atilde₀ := by ext x i; fin_cases i <;> simp [atilde, atilde₀]
  have hpot : lineIntegral1Form atilde base = -lineIntegral1Form atilde₀ base :=
    funext fun x ↦ by rw [heq, lineIntegral1Form_neg]; rfl
  exact ⟨hfr, hpot ▸ hconv.neg, hpot ▸ hc1.neg,
    fun x ↦ by rw [hpot, heq, oneFormCLM_neg]; exact (hderiv x).neg⟩

end Witnesses

end Papers.arxiv_2204_08172
