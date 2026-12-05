module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Senbao Jiang, Xiaofan Li, "A Modified Trapezoidal Rule for a Class of Weakly Singular Integrals
in n Dimensions", arXiv:2208.09753 (v1), https://arxiv.org/abs/2208.09753. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.MultivariatePoissonSummation
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions, Weakly Singular Kernels, Cutoff, and Derivative Bounds

This module establishes the Euclidean coordinate infrastructure, admissible weakly singular kernels,
the smooth radial cutoff function `Ψ`, the punctured-hole trapezoidal rule `T_h^0`, and the
derivative growth bounds for weakly singular kernels and their products with monomials.

## Main declarations

* `natVec`, `monomial`, `flipCoord`, `flipCoordLIE`, `IsRadiallySymmetric`:
  coordinate-space operations on `ℝⁿ` (together with `EuclideanSpace.intPoint` from
  `PaperLib.Analysis.Fourier.MultivariatePoissonSummation` and `norm_intPoint_ge_one`).
* `partialDerivPow`, `multiIndexWord`,
  `multiPartialDeriv`: iterated coordinate and multi-index derivatives,
  including `iteratedFDeriv_eq_zero_iff_multiPartialDeriv`, `partialDerivPow_mul`, and
  `partialDerivPow_comp_smul`.
* `WeaklySingularKernel`: admissible weakly singular kernels on `ℝⁿ \ {0}`
  satisfying the dilation and coordinate reflection symmetry properties, together with dilation
  scaling, smoothness off the origin, local integrability, annulus limit existence, the general
  monomial kernel family `monomialKernel`, and concrete 3D kernels `kernelS1` and `kernelS2`.
* `radialCutoff`: smooth radially symmetric cutoff function `Ψ` vanishing on
  the ball of radius `1 / 2` and equal to `1` outside the open unit ball, with compactly supported
  derivatives of all positive orders.
* `puncturedTrapezoidal`, `fullTrapezoidal`: the
  punctured-hole and full trapezoidal rules and their splitting identity via `radialCutoff`.
* `exists_smooth_angular_partialDerivPow`,
  `exists_bound_partialDerivPow_kernel`,
  `exists_bound_partialDerivPow_kernel_mul_monomial`: higher-order partial
  derivative bounds for weakly singular kernels and their products with monomials.

## Source correspondence

Corresponds to Sections 2.1–2.2, 3, and 5 of Senbao Jiang and Xiaofan Li, *A Modified Trapezoidal
Rule for a Class of Weakly Singular Integrals in $n$ Dimensions* (`arXiv:2208.09753v1`):
* Section 2.1 (Notations): `natVec`, `monomial`, `flipCoord`, `IsRadiallySymmetric`,
  `partialDerivPow`, `multiPartialDeriv`.
* Section 2.2 (`subsection:Mod Trapz`, `eq:dilation cond`, `eq:symmetry`, Remark 2.1):
  `WeaklySingularKernel`, `WeaklySingularKernel.dilation`, `WeaklySingularKernel.hasLimit_annulus`,
  `monomialKernel`.
* Equations (126), (198)–(205), (209), (211) (`Punctured_Hole_Trapez`, `Cut-offFunction`,
  `SplitbyPsi`): `radialCutoff`, `puncturedTrapezoidal`, `fullTrapezoidal`,
  `puncturedTrapezoidal_eq_fullTrapezoidal_mul_radialCutoff`,
  `integral_sub_puncturedTrapezoidal_eq_split`.
* Section 3, `\label{lemma:ZeroLemmaErrorBound}` (lines 214–231):
  `exists_smooth_angular_partialDerivPow`, `exists_bound_partialDerivPow_kernel`.
* Section 3, `\label{lemma:FirstLemmainErrorBound}` (`ErrorBoundLemma1`, lines 233–249):
  `exists_bound_partialDerivPow_kernel_mul_monomial`.
* Section 5 (`eq:s_1`, `eq:s_2`, lines 892–893): `kernelS1`, `kernelS2`.

## Formalization notes

* In the displayed chain-rule expansion in the proof of `lemma:ZeroLemmaErrorBound` (lines 226–228
  of `arXiv:2208.09753v1`), a typographical slip omits the factor `ρ_k(x / |x|)` next to
  `(δ - n - k) x_j / |x|`. The recurrence
  `ρ_{k+1}(u) = (δ - n - k) u_j ρ_k(u) + ∂_j ρ_k(u) - ∑_i ∂_i ρ_k(u) u_i u_j` is smooth on `ℝⁿ`
  and yields the stated derivative bound unchanged.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09753

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

section BasicOps

variable {n : ℕ}

/-- Every nonzero integer lattice point has Euclidean norm at least `1`. -/
theorem norm_intPoint_ge_one {β : Fin n → ℤ} (hβ : β ≠ 0) :
    1 ≤ ‖EuclideanSpace.intPoint β‖ := by
  have ⟨i, hi⟩ : ∃ i : Fin n, β i ≠ 0 := by
    by_contra h
    push Not at h
    exact hβ (funext h)
  have h1 : (1 : ℝ) ≤ |(β i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  exact h1.trans (EuclideanSpace.abs_le_norm_intPoint β i)

/-- Embed a natural-number multi-index `ξ : Fin n → ℕ` into `EuclideanSpace ℝ (Fin n)`. -/
def natVec (ξ : Fin n → ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (ξ i : ℝ))

theorem natVec_def (ξ : Fin n → ℕ) :
    natVec ξ = WithLp.toLp 2 (fun i ↦ (ξ i : ℝ)) := by rfl

@[simp]
theorem natVec_apply (ξ : Fin n → ℕ) (i : Fin n) : natVec ξ i = (ξ i : ℝ) := by rfl

@[simp]
theorem natVec_zero : natVec (0 : Fin n → ℕ) = 0 := by
  ext i
  simp [natVec_def]

/-- Multi-index monomial `x ^ ξ = ∏ i, (x i) ^ (ξ i)` on `EuclideanSpace ℝ (Fin n)`. -/
def monomial (ξ : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, x i ^ ξ i

theorem monomial_def (ξ : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    monomial ξ x = ∏ i : Fin n, x i ^ ξ i := by rfl

@[simp]
theorem monomial_zero (x : EuclideanSpace ℝ (Fin n)) : monomial 0 x = 1 := by
  simp [monomial_def]

/-- Homogeneity of a multi-index monomial under scalar multiplication. -/
theorem monomial_smul (ξ : Fin n → ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    monomial ξ (c • x) = c ^ (∑ i : Fin n, ξ i) * monomial ξ x := by
  simp only [monomial_def, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

/-- Pointwise bound `|x ^ ξ| ≤ ‖x‖ ^ |ξ|₁` for a multi-index monomial on `ℝⁿ`. -/
theorem abs_monomial_le (ξ : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    |monomial ξ x| ≤ ‖x‖ ^ (∑ i : Fin n, ξ i) := by
  rw [monomial_def, Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i) _

/-- Every multi-index monomial is `C^∞` on `ℝⁿ`. -/
theorem contDiff_monomial (ξ : Fin n → ℕ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (monomial ξ) := by
  have heq : monomial ξ = fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, x i ^ ξ i :=
    funext fun x ↦ monomial_def ξ x
  rw [heq]
  have hprod : ∀ s : Finset (Fin n),
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i ∈ s, x i ^ ξ i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff).pow (ξ a)).mul ih
  exact hprod Finset.univ

/-- Reflect the `j`-th coordinate of a vector `x ∈ ℝⁿ`: negates `x j` and leaves other
coordinates unchanged. -/
def flipCoord (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ if i = j then -x i else x i)

theorem flipCoord_def (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    flipCoord j x = WithLp.toLp 2 (fun i ↦ if i = j then -x i else x i) := by rfl

@[simp]
theorem flipCoord_apply (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    flipCoord j x i = if i = j then -x i else x i := by rfl

theorem flipCoord_apply_same (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    flipCoord j x j = -x j := by
  simp [flipCoord_apply]

theorem flipCoord_apply_ne (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : i ≠ j) :
    flipCoord j x i = x i := by
  simp [flipCoord_apply, hi]

@[simp]
theorem flipCoord_involutive (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    flipCoord j (flipCoord j x) = x := by
  ext i
  by_cases hi : i = j <;> simp [flipCoord_apply, hi]

@[simp]
theorem flipCoord_zero (j : Fin n) : flipCoord j (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i
  by_cases hi : i = j <;> simp [flipCoord_apply, hi]

@[simp]
theorem norm_flipCoord (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖flipCoord j x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = j <;> simp [flipCoord_apply, hi]

@[simp]
theorem flipCoord_eq_zero_iff (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    flipCoord j x = 0 ↔ x = 0 := by
  rw [← norm_eq_zero, norm_flipCoord, norm_eq_zero]

/-- Coordinate reflection `flipCoord j` bundled as a linear isometry equivalence on
`EuclideanSpace ℝ (Fin n)`. -/
def flipCoordLIE (j : Fin n) : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := flipCoord j
  invFun := flipCoord j
  left_inv := flipCoord_involutive j
  right_inv := flipCoord_involutive j
  map_add' x y := by
    ext i
    by_cases hi : i = j
    · simp [flipCoord_apply, hi]
      ring
    · simp [flipCoord_apply, hi]
  map_smul' c x := by
    ext i
    by_cases hi : i = j <;> simp [flipCoord_apply, hi]
  norm_map' := norm_flipCoord j

@[simp]
theorem flipCoordLIE_apply (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    flipCoordLIE j x = flipCoord j x := by rfl

@[simp]
theorem flipCoordLIE_symm (j : Fin n) : (flipCoordLIE j).symm = flipCoordLIE j := by rfl

/-- Coordinate reflection preserves Lebesgue measure on `ℝⁿ`. -/
theorem measurePreserving_flipCoord (j : Fin n) :
    MeasurePreserving (flipCoord j) volume volume :=
  (flipCoordLIE j).measurePreserving

/-- Evaluating a multi-index monomial at a reflected vector multiplies by `(-1) ^ (ξ j)`. -/
theorem monomial_flipCoord (ξ : Fin n → ℕ) (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    monomial ξ (flipCoord j x) = (-1 : ℝ) ^ ξ j * monomial ξ x := by
  rw [monomial_def, monomial_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hrest :
      ∏ i ∈ Finset.univ.erase j, flipCoord j x i ^ ξ i =
        ∏ i ∈ Finset.univ.erase j, x i ^ ξ i :=
    Finset.prod_congr rfl fun i hi ↦ by rw [flipCoord_apply_ne _ _ (Finset.ne_of_mem_erase hi)]
  rw [hrest, flipCoord_apply_same, neg_eq_neg_one_mul, mul_pow, mul_assoc]

/-- A real-valued function on `ℝⁿ` is radially symmetric if its value depends only on the
Euclidean norm `‖x‖`. -/
def IsRadiallySymmetric (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x y, ‖x‖ = ‖y‖ → g x = g y

@[simp]
theorem isRadiallySymmetric_iff (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsRadiallySymmetric g ↔ ∀ x y, ‖x‖ = ‖y‖ → g x = g y := Iff.rfl

/-- Iterated `k`-th partial derivative `∂_j^k f` in coordinate `j`. -/
def partialDerivPow (j : Fin n) (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  TauCeti.coordinateDeriv (List.replicate k j) f

theorem partialDerivPow_def (j : Fin n) (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    partialDerivPow j k f = TauCeti.coordinateDeriv (List.replicate k j) f := by rfl

@[simp]
theorem partialDerivPow_zero (j : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    partialDerivPow j 0 f = f := by
  rw [partialDerivPow_def, List.replicate_zero, TauCeti.coordinateDeriv_nil]

/-- Step formula for `partialDerivPow`: the `(k + 1)`-th coordinate derivative is the directional
derivative of the `k`-th coordinate derivative along `e_j`. -/
theorem partialDerivPow_succ (j : Fin n) (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDerivPow j (k + 1) f x =
      fderiv ℝ (partialDerivPow j k f) x (EuclideanSpace.single j 1) := by
  simp only [partialDerivPow_def, List.replicate_succ, TauCeti.coordinateDeriv_cons]

/-- First-order coordinate partial derivative `∂_j f(x) = Df(x)(e_j)`. -/
theorem partialDerivPow_one (j : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDerivPow j 1 f x = fderiv ℝ f x (EuclideanSpace.single j 1) := by
  simpa using partialDerivPow_succ j 0 f x

/-- Composition of iterated coordinate partial derivatives in the same coordinate. -/
theorem partialDerivPow_add_order (j : Fin n) (k l : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    partialDerivPow j (k + l) f = partialDerivPow j k (partialDerivPow j l f) := by
  rw [partialDerivPow_def, partialDerivPow_def, partialDerivPow_def, List.replicate_add,
    TauCeti.coordinateDeriv_append]

/-- Locality of `partialDerivPow`: functions agreeing near `x` have equal coordinate derivatives at
`x`. -/
theorem partialDerivPow_congr_of_eventuallyEq {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : f =ᶠ[𝓝 x] g) (j : Fin n) (k : ℕ) :
    partialDerivPow j k f x = partialDerivPow j k g x :=
  (h.coordinateDeriv (List.replicate k j)).eq_of_nhds

/-- Positive-order coordinate partial derivatives vanish at points where `f` is locally constant. -/
theorem partialDerivPow_eq_zero_of_eventuallyEq_const {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} (h : f =ᶠ[𝓝 x] fun _ ↦ c) (j : Fin n) {k : ℕ}
    (hk : 1 ≤ k) : partialDerivPow j k f x = 0 := by
  rw [partialDerivPow_congr_of_eventuallyEq h j k, partialDerivPow_def,
    TauCeti.coordinateDeriv_const c (by simp [Nat.ne_of_gt hk]), Pi.zero_apply]

/-- Differentiating a `C^N` function on an open set `k` times in coordinate `j` yields a `C^m`
function whenever `m + k ≤ N`. -/
theorem contDiffOn_partialDerivPow {m N : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hf : ContDiffOn ℝ N f U) (hU : IsOpen U)
    (j : Fin n) (k : ℕ) (hm : m + k ≤ N) :
    ContDiffOn ℝ m (partialDerivPow j k f) U := by
  rw [partialDerivPow_def, TauCeti.coordinateDeriv_eq_iteratedFDerivAlong]
  exact hf.iteratedFDerivAlong hU _ (by simpa using hm)

/-- Differentiating a globally `C^N` function `k` times in coordinate `j` yields a `C^m` function
whenever `m + k ≤ N`. -/
theorem contDiff_partialDerivPow {m N : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ N f) (j : Fin n) (k : ℕ) (hm : m + k ≤ N) :
    ContDiff ℝ m (partialDerivPow j k f) :=
  hf.coordinateDeriv_of_le (List.replicate k j) (by simpa using hm)

/-- Canonical coordinate word with `α j` copies of each `j : Fin n` in increasing order. -/
def multiIndexWord (α : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun j ↦ List.replicate (α j) j

theorem multiIndexWord_def (α : Fin n → ℕ) :
    multiIndexWord α = (List.finRange n).flatMap fun j ↦ List.replicate (α j) j := by rfl

@[simp]
theorem length_multiIndexWord (α : Fin n → ℕ) :
    (multiIndexWord α).length = ∑ j : Fin n, α j := by
  rw [multiIndexWord_def, List.length_flatMap]
  simp only [List.length_replicate]
  exact (Fin.sum_univ_def α).symm

/-- Multi-index partial derivative `∂^α f` along `multiIndexWord α`. -/
def multiPartialDeriv (α : Fin n → ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  TauCeti.coordinateDeriv (multiIndexWord α) f

theorem multiPartialDeriv_def (α : Fin n → ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    multiPartialDeriv α f = TauCeti.coordinateDeriv (multiIndexWord α) f := by rfl

@[simp]
theorem multiPartialDeriv_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    multiPartialDeriv 0 f = f := by
  have hword : multiIndexWord (0 : Fin n → ℕ) = [] := by
    rw [← List.length_eq_zero_iff, length_multiIndexWord]
    simp
  rw [multiPartialDeriv_def, hword, TauCeti.coordinateDeriv_nil]

private lemma count_multiIndexWord (α : Fin n → ℕ) (j : Fin n) :
    (multiIndexWord α).count j = α j := by
  rw [multiIndexWord_def]
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have hmem : j ∈ List.finRange n := List.mem_finRange j
  generalize List.finRange n = l at hnodup hmem
  induction l with
  | nil => cases hmem
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.flatMap_cons, List.count_append, List.count_replicate]
    rcases List.mem_cons.1 hmem with rfl | ht
    · have hzero : (t.flatMap fun b ↦ List.replicate (α b) b).count j = 0 := by
        rw [List.count_eq_zero]
        intro hma
        rw [List.mem_flatMap] at hma
        obtain ⟨b, hb, hab⟩ := hma
        rw [List.mem_replicate] at hab
        exact hnodup.1 (hab.2 ▸ hb)
      simp [hzero]
    · have hne : a ≠ j := fun h ↦ hnodup.1 (h ▸ ht)
      simp [hne, ih hnodup.2 ht]

private lemma perm_multiIndexWord_of_word (w : List (Fin n)) :
    w.Perm (multiIndexWord (fun j ↦ w.count j)) := by
  rw [List.perm_iff_count]
  intro j
  rw [count_multiIndexWord]

/-- Vanishing of all `k`-th order multi-index partial derivatives of a `C^m` function (`k ≤ m`) at
the origin is equivalent to vanishing of the `k`-th iterated Fréchet derivative at `0`. -/
theorem iteratedFDeriv_eq_zero_iff_multiPartialDeriv {m : WithTop ℕ∞} {k : ℕ}
    (hk : (k : WithTop ℕ∞) ≤ m) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ m f) :
    (∀ α : Fin n → ℕ, (∑ j, α j) = k → multiPartialDeriv α f 0 = 0) ↔
      iteratedFDeriv ℝ k f 0 = 0 := by
  have hfk : ContDiff ℝ k f := hf.of_le hk
  constructor
  · intro hα
    rw [← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    refine (TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv hfk 0).trans_eq ?_
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [norm_eq_zero]
    let w : List (Fin n) := List.ofFn r
    let α : Fin n → ℕ := fun j ↦ w.count j
    have hperm : w.Perm (multiIndexWord α) := perm_multiIndexWord_of_word w
    have hlen : ∑ j : Fin n, α j = k := by
      rw [← length_multiIndexWord α, ← hperm.length_eq, List.length_ofFn]
    have hcomm : TauCeti.coordinateDeriv w f 0 = multiPartialDeriv α f 0 := by
      rw [multiPartialDeriv_def, TauCeti.coordinateDeriv_eq_iteratedFDerivAlong,
        TauCeti.coordinateDeriv_eq_iteratedFDerivAlong]
      exact congrFun ((hperm.map _).iteratedFDerivAlong_eq hfk (by simp [w])) 0
    rw [hcomm, hα α hlen]
  · intro h0 α hlen
    have hlen' : (multiIndexWord α).length = k := by rw [length_multiIndexWord, hlen]
    rw [multiPartialDeriv_def,
      TauCeti.coordinateDeriv_eq_iteratedFDeriv _ (by simpa [hlen'] using hfk)]
    have hzero : iteratedFDeriv ℝ (multiIndexWord α).length f 0 = 0 := by
      cases hlen'
      exact h0
    simp [hzero]

/-- Leibniz product rule for the `k`-th coordinate partial derivative `∂_j^k (f * g)` on an open
set `U` where `f` and `g` are `C^k`. -/
theorem partialDerivPow_mul {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (j : Fin n) (k : ℕ)
    (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) :
    partialDerivPow j k (fun y ↦ f y * g y) x =
      ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * partialDerivPow j (k - l) f x * partialDerivPow j l g x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hf_le : ContDiffOn ℝ k f U := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have hg_le : ContDiffOn ℝ k g U := hg.of_le (by exact_mod_cast Nat.le_succ k)
    have hev : partialDerivPow j k (fun y ↦ f y * g y) =ᶠ[𝓝 x]
        fun y ↦ ∑ l ∈ Finset.range (k + 1),
          (k.choose l : ℝ) * partialDerivPow j (k - l) f y * partialDerivPow j l g y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hf_le hg_le hy
    have hdiff_f : ∀ l ≤ k, DifferentiableAt ℝ (partialDerivPow j (k - l) f) x := fun l hl ↦ by
      have hcd : ContDiffOn ℝ 1 (partialDerivPow j (k - l) f) U :=
        contDiffOn_partialDerivPow hf hU j (k - l) (by
          have : 1 + (k - l) ≤ k + 1 := by omega
          exact_mod_cast this)
      exact (hcd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
    have hdiff_g : ∀ l ≤ k, DifferentiableAt ℝ (partialDerivPow j l g) x := fun l hl ↦ by
      have hcd : ContDiffOn ℝ 1 (partialDerivPow j l g) U :=
        contDiffOn_partialDerivPow hg hU j l (by
          have : 1 + l ≤ k + 1 := by omega
          exact_mod_cast this)
      exact (hcd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
    rw [partialDerivPow_succ, hev.fderiv_eq]
    have hterm_diff : ∀ l ∈ Finset.range (k + 1),
        DifferentiableAt ℝ (fun y ↦ (k.choose l : ℝ) * partialDerivPow j (k - l) f y *
          partialDerivPow j l g y) x := fun l hl ↦ by
      have hle : l ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      exact ((hdiff_f l hle).const_mul _).mul (hdiff_g l hle)
    have hfsum : fderiv ℝ (fun y ↦ ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * partialDerivPow j (k - l) f y * partialDerivPow j l g y) x =
        ∑ l ∈ Finset.range (k + 1),
          fderiv ℝ (fun y ↦ (k.choose l : ℝ) * partialDerivPow j (k - l) f y *
            partialDerivPow j l g y) x :=
      fderiv_fun_sum hterm_diff
    rw [hfsum, sum_apply]
    have hterm_val : ∀ l ∈ Finset.range (k + 1),
        fderiv ℝ (fun y ↦ (k.choose l : ℝ) * partialDerivPow j (k - l) f y *
          partialDerivPow j l g y) x (EuclideanSpace.single j 1) =
          (k.choose l : ℝ) * partialDerivPow j (k - l + 1) f x * partialDerivPow j l g x +
          (k.choose l : ℝ) * partialDerivPow j (k - l) f x * partialDerivPow j (l + 1) g x := by
      intro l hl
      have hle : l ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      have h1 : HasFDerivAt (fun y ↦ (k.choose l : ℝ) * partialDerivPow j (k - l) f y)
          ((k.choose l : ℝ) • fderiv ℝ (partialDerivPow j (k - l) f) x) x :=
        (hdiff_f l hle).hasFDerivAt.const_mul _
      have h2 := h1.mul (hdiff_g l hle).hasFDerivAt
      have hfd : fderiv ℝ (fun y ↦ (k.choose l : ℝ) * partialDerivPow j (k - l) f y *
          partialDerivPow j l g y) x = _ := h2.fderiv
      rw [hfd]
      simp only [add_apply, smul_apply, smul_eq_mul, partialDerivPow_succ]
      ring
    rw [Finset.sum_congr rfl hterm_val, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun l ↦ ((k + 1).choose l : ℝ) *
      partialDerivPow j (k + 1 - l) f x * partialDerivPow j l g x)]
    rw [Finset.sum_range_succ' (fun l ↦ (k.choose l : ℝ) *
      partialDerivPow j (k - l + 1) f x * partialDerivPow j l g x)]
    rw [Finset.sum_range_succ (fun l ↦ (k.choose l : ℝ) *
      partialDerivPow j (k - l) f x * partialDerivPow j (l + 1) g x)]
    have hcomb :
        ∑ l ∈ Finset.range k,
            (k.choose (l + 1) : ℝ) * partialDerivPow j (k - (l + 1) + 1) f x *
              partialDerivPow j (l + 1) g x +
          ∑ l ∈ Finset.range k,
            (k.choose l : ℝ) * partialDerivPow j (k - l) f x *
              partialDerivPow j (l + 1) g x =
        ∑ l ∈ Finset.range k,
          ((k + 1).choose (l + 1) : ℝ) * partialDerivPow j (k + 1 - (l + 1)) f x *
            partialDerivPow j (l + 1) g x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlk : l < k := Finset.mem_range.1 hl
      have hsub : k - (l + 1) + 1 = k - l := by omega
      have hsub' : k + 1 - (l + 1) = k - l := by omega
      rw [hsub, hsub', Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [Finset.sum_range_succ (fun l ↦ ((k + 1).choose (l + 1) : ℝ) *
      partialDerivPow j (k + 1 - (l + 1)) f x * partialDerivPow j (l + 1) g x)]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_one,
      one_mul]
    rw [← hcomb]
    ring

/-- Scaling chain rule for `partialDerivPow j k`: differentiating `x ↦ f (c • x)` `k` times
multiplies the derivative by `c ^ k`. -/
theorem partialDerivPow_comp_smul {f : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) (j : Fin n) (k : ℕ)
    (hf : ContDiff ℝ k f) (x : EuclideanSpace ℝ (Fin n)) :
    partialDerivPow j k (fun y ↦ f (c • y)) x = c ^ k * partialDerivPow j k f (c • x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hf_le : ContDiff ℝ k f := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have hdk : DifferentiableAt ℝ (partialDerivPow j k f) (c • x) :=
      ((contDiff_partialDerivPow hf j k (by
        have : (1 : WithTop ℕ∞) + k ≤ (k + 1 : ℕ) := by
          norm_cast
          omega
        exact this)).differentiable one_ne_zero) (c • x)
    have hfun : partialDerivPow j k (fun y ↦ f (c • y)) =
        fun y ↦ c ^ k * partialDerivPow j k f (c • y) :=
      funext fun y ↦ ih hf_le y
    rw [partialDerivPow_succ, hfun]
    have hsmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ c • y)
        (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
      (hasFDerivAt_id x).const_smul c
    have hcomp : HasFDerivAt (fun y ↦ c ^ k * partialDerivPow j k f (c • y))
        (c ^ k • ((fderiv ℝ (partialDerivPow j k f) (c • x)).comp
          (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) x :=
      (hdk.hasFDerivAt.comp x hsmul).const_mul (c ^ k)
    rw [hcomp.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, map_smul, partialDerivPow_succ]
    ring

end BasicOps

section WeaklySingularKernel

/-- An admissible weakly singular kernel `s` on `ℝⁿ \ {0}` with singularity order `δ ∈ (0, n)` and
`κ ≤ n` odd coordinates, satisfying the dilation representation `s(x) = ‖x‖^(δ - n) ρ(x / ‖x‖)`
with smooth nonzero angular factor `ρ` and coordinate reflection symmetry. -/
structure WeaklySingularKernel (n : ℕ) where
  /-- Underlying kernel function `ℝⁿ → ℝ`. -/
  toFun : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Singularity exponent `δ ∈ (0, n)`. -/
  δ : ℝ
  /-- Positivity `0 < δ`. -/
  hδ_pos : 0 < δ
  /-- Upper bound `δ < n`. -/
  hδ_lt : δ < n
  /-- Number `κ` of coordinates in which the kernel is odd. -/
  κ : ℕ
  /-- Bound `κ ≤ n`. -/
  hκ : κ ≤ n
  /-- Smooth angular profile `ρ : ℝⁿ → ℝ` used in `s(x) = ‖x‖^(δ - n) ρ(x / ‖x‖)`. -/
  ρ : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Smoothness of `ρ` on `ℝⁿ`. -/
  hρ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) ρ
  /-- Nontriviality `ρ ≠ 0`. -/
  hρ_ne : ρ ≠ 0
  /-- Dilation representation on `ℝⁿ \ {0}`. -/
  dilation_eq : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
    toFun x = ‖x‖ ^ (δ - n) * ρ (‖x‖⁻¹ • x)
  /-- Coordinate reflection symmetry: odd in indices `< κ` and even in indices `≥ κ`. -/
  symm_eq : ∀ (j : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ≠ 0 →
    toFun (flipCoord j x) = if j.val < κ then -toFun x else toFun x

/-- Coercion of `WeaklySingularKernel n` to a function `ℝⁿ → ℝ`. -/
instance {n : ℕ} : CoeFun (WeaklySingularKernel n) (fun _ ↦ EuclideanSpace ℝ (Fin n) → ℝ) where
  coe := WeaklySingularKernel.toFun

namespace WeaklySingularKernel

variable {n : ℕ}

@[simp]
theorem coe_mk (toFun : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ) (hδ_pos : 0 < δ) (hδ_lt : δ < n)
    (κ : ℕ) (hκ : κ ≤ n) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) ρ) (hρ_ne : ρ ≠ 0)
    (dilation_eq : ∀ x, x ≠ 0 → toFun x = ‖x‖ ^ (δ - n) * ρ (‖x‖⁻¹ • x))
    (symm_eq : ∀ j x, x ≠ 0 → toFun (flipCoord j x) = if j.val < κ then -toFun x else toFun x) :
    ((⟨toFun, δ, hδ_pos, hδ_lt, κ, hκ, ρ, hρ_smooth, hρ_ne, dilation_eq, symm_eq⟩ :
      WeaklySingularKernel n) : EuclideanSpace ℝ (Fin n) → ℝ) = toFun := rfl

/-- Existence of an admissible weakly singular kernel forces the ambient dimension `n` to be
positive (`0 < δ < n`). -/
theorem n_pos (s : WeaklySingularKernel n) : 0 < n := by
  have h : (0 : ℝ) < (n : ℝ) := lt_trans s.hδ_pos s.hδ_lt
  exact_mod_cast h

/-- Positive homogeneity (dilation property): `s(h • x) = h^(δ - n) * s(x)` for `x ≠ 0` and
`h > 0`. -/
theorem dilation (s : WeaklySingularKernel n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {h : ℝ}
    (hh : 0 < h) : s (h • x) = h ^ (s.δ - n) * s x := by
  have hhx : h • x ≠ 0 := smul_ne_zero hh.ne' hx
  rw [s.dilation_eq (h • x) hhx, s.dilation_eq x hx]
  have hnorm : ‖h • x‖ = h * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  rw [hnorm, Real.mul_rpow hh.le (norm_nonneg x), mul_inv, smul_smul,
    show h⁻¹ * ‖x‖⁻¹ * h = ‖x‖⁻¹ by field_simp [hh.ne'], mul_assoc]

/-- Every admissible weakly singular kernel is `C^∞` on `ℝⁿ \ {0}`. -/
theorem contDiffOn_compl_zero (s : WeaklySingularKernel n) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) s ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
  have haux : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ (s.δ - n) * s.ρ (‖x‖⁻¹ • x)) {0}ᶜ := by
    intro x hx
    have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.1 hx
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
    have hnorm : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
      contDiffAt_norm ℝ hx0
    have hrpow : ContDiffAt ℝ (∞ : WithTop ℕ∞)
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (s.δ - n)) x :=
      (Real.contDiffAt_rpow_const_of_ne hnx).comp x hnorm
    have hunit : ContDiffAt ℝ (∞ : WithTop ℕ∞)
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹ • y) x :=
      (hnorm.inv hnx).smul contDiffAt_id
    exact (hrpow.mul (s.hρ_smooth.contDiffAt.comp x hunit)).contDiffWithinAt
  exact haux.congr fun x hx ↦ s.dilation_eq x (Set.mem_compl_singleton_iff.1 hx)

/-- Pointwise radial growth bound `|s(x)| ≤ M * ‖x‖^(δ - n)` on `ℝⁿ \ {0}`. -/
theorem exists_norm_le (s : WeaklySingularKernel n) :
    ∃ M ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → |s x| ≤ M * ‖x‖ ^ (s.δ - n) := by
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_closedBall 0 1
  have hcont : Continuous fun x ↦ |s.ρ x| := s.hρ_smooth.continuous.abs
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x hx ↦ ?_⟩
  rw [s.dilation_eq x hx, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg x) _)
  have hu : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (norm_pos_iff.2 hx), inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hle : |s.ρ (‖x‖⁻¹ • x)| ≤ M := by
    simpa [Real.norm_eq_abs] using hM (‖x‖⁻¹ • x) hu
  exact hle.trans (le_max_left M 0)

private lemma volume_singleton_zero (s : WeaklySingularKernel n) :
    volume ({0} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using s.n_pos)
  exact MeasureTheory.measure_singleton 0

/-- Every admissible weakly singular kernel is a.e. strongly measurable with respect to Lebesgue
measure on `ℝⁿ`. -/
theorem aestronglyMeasurable (s : WeaklySingularKernel n) :
    AEStronglyMeasurable (s : EuclideanSpace ℝ (Fin n) → ℝ) volume := by
  have hcont : ContinuousOn (s : EuclideanSpace ℝ (Fin n) → ℝ) ({0}ᶜ) :=
    s.contDiffOn_compl_zero.continuousOn
  have hmeas_compl : MeasurableSet ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    (MeasurableSet.singleton 0).compl
  have hae : (fun x ↦ Set.indicator ({0}ᶜ) s x) =ᵐ[volume] s := by
    filter_upwards [compl_mem_ae_iff.2 s.volume_singleton_zero] with x hx
    exact Set.indicator_of_mem hx _
  have hind : AEStronglyMeasurable (Set.indicator ({0}ᶜ) (s : EuclideanSpace ℝ (Fin n) → ℝ))
      volume :=
    (aestronglyMeasurable_indicator_iff hmeas_compl).2 (hcont.aestronglyMeasurable hmeas_compl)
  exact hind.congr hae

/-- Every admissible weakly singular kernel is integrable on every ball `B(0, R)`. -/
theorem integrableOn_ball (s : WeaklySingularKernel n) (R : ℝ) :
    IntegrableOn (s : EuclideanSpace ℝ (Fin n) → ℝ) (Metric.ball 0 R) volume := by
  obtain ⟨M, _, hM⟩ := s.exists_norm_le
  have hd : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    exact s.n_pos
  have hα : (n : ℝ) - s.δ < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    linarith [s.hδ_pos]
  have hdecay : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R),
      ‖s x‖ ≤ M * ‖x‖ ^ (-((n : ℝ) - s.δ)) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [compl_mem_ae_iff.2 s.volume_singleton_zero] with x hx
    have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.1 hx
    rw [Real.norm_eq_abs, show -((n : ℝ) - s.δ) = s.δ - n by ring]
    exact hM x hx0
  exact MeasureTheory.integrableOn_ball_of_norm_le_rpow hd hα hdecay s.aestronglyMeasurable

/-- The product of an admissible weakly singular kernel with any monomial is integrable on every
ball `B(0, R)`. -/
theorem integrableOn_ball_mul_monomial (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) (R : ℝ) :
    IntegrableOn (fun x ↦ s x * monomial ξ x) (Metric.ball 0 R) volume := by
  by_cases hR : 0 < R
  · have hbd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖monomial ξ x‖ ≤ R ^ (∑ i : Fin n, ξ i) := fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_monomial_le ξ x).trans
        (pow_le_pow_left₀ (norm_nonneg x) (le_of_lt (by simpa [Metric.mem_ball] using hx)) _)
    refine ((s.integrableOn_ball R).norm.mul_const (R ^ (∑ i : Fin n, ξ i))).mono' ?_ ?_
    · exact s.aestronglyMeasurable.restrict.mul
        (contDiff_monomial ξ).continuous.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbd x hx) (norm_nonneg _)
  · have hemp : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R = ∅ :=
      Metric.ball_eq_empty.2 (not_lt.1 hR)
    rw [hemp]
    exact integrableOn_empty

/-- Existence of the improper annulus integral limit `lim_{h → 0⁺} ∫_{h < ‖x‖ ≤ 1} s(x) dx`. -/
theorem hasLimit_annulus (s : WeaklySingularKernel n) :
    ∃ L : ℝ, Filter.Tendsto
      (fun h ↦ ∫ x in {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖ ∧ ‖x‖ ≤ 1}, s x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  refine ⟨∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, s x, ?_⟩
  have hint : IntegrableOn (s : EuclideanSpace ℝ (Fin n) → ℝ)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) volume :=
    (s.integrableOn_ball 2).mono_set (Metric.closedBall_subset_ball (by norm_num))
  have hmeas_set (h : ℝ) :
      MeasurableSet {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖ ∧ ‖x‖ ≤ 1} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hsub (h : ℝ) :
      {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖ ∧ ‖x‖ ≤ 1} ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := fun x hx ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
  have heq (h : ℝ) :
      (∫ x in {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖ ∧ ‖x‖ ≤ 1}, s x) =
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          ({x : EuclideanSpace ℝ (Fin n) | h < ‖x‖ ∧ ‖x‖ ≤ 1}).indicator s x := by
    rw [← integral_indicator (hmeas_set h), ← integral_indicator measurableSet_closedBall]
    congr 1
    funext x
    by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖ ∧ ‖x‖ ≤ 1}
    · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub h hx)]
    · by_cases hx1 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
      · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem hx1]
      · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx1]
  simp_rw [heq]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖s x‖) ?_ ?_
    hint.norm ?_
  · refine Filter.Eventually.of_forall fun h ↦ ?_
    exact s.aestronglyMeasurable.restrict.indicator (hmeas_set h)
  · refine Filter.Eventually.of_forall fun h ↦ Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖ ∧ ‖x‖ ≤ 1}
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  · filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (compl_mem_ae_iff.2 s.volume_singleton_zero)] with x hx1 hx0
    have hnpos : 0 < ‖x‖ := norm_pos_iff.2 (Set.mem_compl_singleton_iff.1 hx0)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hnpos] with h hh
    have hmem : x ∈ {y : EuclideanSpace ℝ (Fin n) | h < ‖y‖ ∧ ‖y‖ ≤ 1} :=
      ⟨hh.2, by simpa [Metric.mem_closedBall, dist_zero_right] using hx1⟩
    exact (Set.indicator_of_mem hmem _).symm

end WeaklySingularKernel

/-- General monomial weakly singular kernel `s(x) = x ^ α / ‖x‖ ^ r` on `ℝⁿ \ {0}` where
`∑ i, α i < r < ∑ i, α i + n`, with the first `κ` exponents odd and the remaining `n - κ`
exponents even. -/
def monomialKernel {n : ℕ} (α : Fin n → ℕ) (r : ℝ) (κ : ℕ) (hκ : κ ≤ n)
    (hr_gt : (∑ i : Fin n, α i : ℝ) < r) (hr_lt : r < (∑ i : Fin n, α i : ℝ) + n)
    (hparity : ∀ j : Fin n, Odd (α j) ↔ j.val < κ) : WeaklySingularKernel n where
  toFun x := monomial α x / ‖x‖ ^ r
  δ := (∑ i : Fin n, α i : ℝ) + n - r
  hδ_pos := by linarith
  hδ_lt := by linarith
  κ := κ
  hκ := hκ
  ρ := monomial α
  hρ_smooth := contDiff_monomial α
  hρ_ne := by
    intro h
    have h1 := congrFun h (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)))
    simp [monomial_def] at h1
  dilation_eq x hx := by
    have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [monomial_smul]
    have hexp : ‖x‖ ^ ((∑ i : Fin n, α i : ℝ) + n - r - n) * ‖x‖⁻¹ ^ (∑ i : Fin n, α i) =
        (‖x‖ ^ r)⁻¹ := by
      have h1 : (∑ i : Fin n, α i : ℝ) + n - r - n = (∑ i : Fin n, α i : ℕ) - r := by
        push_cast
        ring
      rw [h1, inv_pow, ← Real.rpow_natCast ‖x‖ (∑ i : Fin n, α i), ← Real.rpow_neg hnx.le,
        ← Real.rpow_add hnx, ← Real.rpow_neg hnx.le]
      congr 1
      ring
    calc monomial α x / ‖x‖ ^ r
        = (‖x‖ ^ r)⁻¹ * monomial α x := by rw [div_eq_mul_inv, mul_comm]
      _ = (‖x‖ ^ ((∑ i : Fin n, α i : ℝ) + n - r - n) * ‖x‖⁻¹ ^ (∑ i : Fin n, α i)) *
            monomial α x := by rw [hexp]
      _ = ‖x‖ ^ ((∑ i : Fin n, α i : ℝ) + n - r - n) *
            (‖x‖⁻¹ ^ (∑ i : Fin n, α i) * monomial α x) := by ring
  symm_eq j x _ := by
    rw [monomial_flipCoord, norm_flipCoord]
    by_cases hj : j.val < κ
    · have hodd : Odd (α j) := (hparity j).2 hj
      rw [ite_eq_left_iff.2 (fun h ↦ absurd hj h), Odd.neg_one_pow hodd]
      ring
    · have heven : Even (α j) := Nat.not_odd_iff_even.1 (fun h ↦ hj ((hparity j).1 h))
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h hj), Even.neg_one_pow heven]
      ring

@[simp]
theorem monomialKernel_apply {n : ℕ} (α : Fin n → ℕ) (r : ℝ) (κ : ℕ) (hκ : κ ≤ n)
    (hr_gt : (∑ i : Fin n, α i : ℝ) < r) (hr_lt : r < (∑ i : Fin n, α i : ℝ) + n)
    (hparity : ∀ j : Fin n, Odd (α j) ↔ j.val < κ) (x : EuclideanSpace ℝ (Fin n)) :
    monomialKernel α r κ hκ hr_gt hr_lt hparity x = monomial α x / ‖x‖ ^ r := by rfl

private theorem sum_oddEvenExp {n : ℕ} (hn : 0 < n) (j : Fin n) (hj : 0 < j.val) (m k : ℕ) :
    ∑ i : Fin n, (if i = ⟨0, hn⟩ then 2 * m + 1 else if i = j then 2 * k else 0) =
      2 * (m + k) + 1 := by
  have hj0 : j ≠ ⟨0, hn⟩ := fun h ↦ by simp [h] at hj
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hn⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hj0, Finset.mem_univ j⟩),
    Finset.sum_eq_zero fun i hi ↦ by
      simp [(Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1, (Finset.mem_erase.1 hi).1]]
  simp only [↓reduceIte, hj0]
  omega

/-- Weakly singular kernel `s(x) = x₁^(2m+1) x_j^(2k) / ‖x‖^r` with `0 < j.val`, `m, k ∈ ℕ`,
and `2(m + k) + 1 < r < 2(m + k) + 1 + n`, having `κ = 1` odd coordinate and singularity order
`δ = 2(m + k) + 1 + n - r`. -/
def monomialKernel_odd_even {n : ℕ} (hn : 0 < n) (j : Fin n) (hj : 0 < j.val) (m k : ℕ) (r : ℝ)
    (hr_gt : (2 * (m + k) + 1 : ℝ) < r) (hr_lt : r < (2 * (m + k) + 1 : ℝ) + n) :
    WeaklySingularKernel n :=
  let α : Fin n → ℕ := fun i ↦ if i = ⟨0, hn⟩ then 2 * m + 1 else if i = j then 2 * k else 0
  have hsumR : (∑ i : Fin n, α i : ℝ) = (2 * (m + k) + 1 : ℝ) := by
    rw [← Nat.cast_sum, sum_oddEvenExp hn j hj m k]; push_cast; ring
  monomialKernel α r 1 (by omega) (by rwa [hsumR]) (by rwa [hsumR]) fun i ↦ by
    by_cases hi0 : i = ⟨0, hn⟩
    · subst hi0; simp [α]
    · have hne : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      have hnotlt : ¬i.val < 1 := by omega
      simp only [α, hi0, ↓reduceIte, hnotlt, iff_false]
      split_ifs
      · exact Nat.not_odd_iff_even.2 ⟨k, by omega⟩
      · exact Nat.not_odd_iff_even.2 ⟨0, rfl⟩

@[simp]
theorem monomialKernel_odd_even_apply {n : ℕ} (hn : 0 < n) (j : Fin n) (hj : 0 < j.val)
    (m k : ℕ) (r : ℝ) (hr_gt : (2 * (m + k) + 1 : ℝ) < r)
    (hr_lt : r < (2 * (m + k) + 1 : ℝ) + n) (x : EuclideanSpace ℝ (Fin n)) :
    monomialKernel_odd_even hn j hj m k r hr_gt hr_lt x =
      x ⟨0, hn⟩ ^ (2 * m + 1) * x j ^ (2 * k) / ‖x‖ ^ r := by
  change monomial (fun i : Fin n ↦ if i = ⟨0, hn⟩ then 2 * m + 1 else if i = j then 2 * k else 0)
    x / ‖x‖ ^ r = _
  congr 1
  have hj0 : j ≠ ⟨0, hn⟩ := fun h ↦ by simp [h] at hj
  rw [monomial_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨0, hn⟩),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hj0, Finset.mem_univ j⟩),
    Finset.prod_eq_one fun i hi ↦ by
      simp [(Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1, (Finset.mem_erase.1 hi).1]]
  simp [hj0]

@[simp]
theorem monomialKernel_odd_even_δ {n : ℕ} (hn : 0 < n) (j : Fin n) (hj : 0 < j.val)
    (m k : ℕ) (r : ℝ) (hr_gt : (2 * (m + k) + 1 : ℝ) < r)
    (hr_lt : r < (2 * (m + k) + 1 : ℝ) + n) :
    (monomialKernel_odd_even hn j hj m k r hr_gt hr_lt).δ = (2 * (m + k) + 1 : ℝ) + n - r := by
  simp only [monomialKernel_odd_even, monomialKernel]
  rw [← Nat.cast_sum, sum_oddEvenExp hn j hj m k]; push_cast; ring

@[simp]
theorem monomialKernel_odd_even_κ {n : ℕ} (hn : 0 < n) (j : Fin n) (hj : 0 < j.val)
    (m k : ℕ) (r : ℝ) (hr_gt : (2 * (m + k) + 1 : ℝ) < r)
    (hr_lt : r < (2 * (m + k) + 1 : ℝ) + n) :
    (monomialKernel_odd_even hn j hj m k r hr_gt hr_lt).κ = 1 := by rfl

/-- After a coordinate permutation placing all odd-exponent variables first, any monomial kernel
`x ^ α / ‖x‖ ^ r` with `∑ i, α i < r < ∑ i, α i + n` is an admissible `WeaklySingularKernel n`
with `δ = ∑ i, α i + n - r` and `κ` equal to the number of odd exponents. -/
theorem exists_perm_monomialKernel {n : ℕ} (α : Fin n → ℕ) (r : ℝ)
    (hr_gt : (∑ i : Fin n, α i : ℝ) < r) (hr_lt : r < (∑ i : Fin n, α i : ℝ) + n) :
    ∃ (σ : Equiv.Perm (Fin n)) (s : WeaklySingularKernel n),
      s.δ = (∑ i : Fin n, α i : ℝ) + n - r ∧
      s.κ = (Finset.univ.filter fun i : Fin n ↦ Odd (α i)).card ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        s x = monomial α (WithLp.toLp 2 (fun i ↦ x (σ i))) / ‖x‖ ^ r := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ Odd (α i)
  have hκ : S.card ≤ n := by simpa using S.card_le_univ
  have hcard : S.card + Sᶜ.card = n := by simp
  let e : Fin n ≃ Fin n :=
    ((finCongr hcard).symm.trans finSumFinEquiv.symm).trans
      ((Equiv.sumCongr (S.orderIsoOfFin rfl).toEquiv
        ((Sᶜ.orderIsoOfFin rfl).toEquiv.trans
          (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))).trans
        (Equiv.sumCompl (· ∈ S)))
  have he_mem : ∀ j : Fin n, e j ∈ S ↔ j.val < S.card := fun j ↦ by
    by_cases hj : j.val < S.card
    · have h2 : finSumFinEquiv.symm ((finCongr hcard).symm j) = Sum.inl ⟨j.val, hj⟩ :=
        finSumFinEquiv.symm_apply_eq.2 (Fin.ext (by simp))
      exact iff_of_true (by
        simp only [e, Equiv.trans_apply, h2, Equiv.sumCongr_apply, Sum.map_inl,
          Equiv.sumCompl_apply_inl]
        exact ((S.orderIsoOfFin rfl) ⟨j.val, hj⟩).2) hj
    · have hj' : j.val - S.card < Sᶜ.card := by omega
      have h2 : finSumFinEquiv.symm ((finCongr hcard).symm j) = Sum.inr ⟨j.val - S.card, hj'⟩ :=
        finSumFinEquiv.symm_apply_eq.2 (Fin.ext (by simp; omega))
      exact iff_of_false (by
        simp only [e, Equiv.trans_apply, h2, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.sumCompl_apply_inr, Equiv.subtypeEquivRight_apply_coe]
        exact Finset.mem_compl.1 ((Sᶜ.orderIsoOfFin rfl) ⟨j.val - S.card, hj'⟩).2) hj
  have hparity : ∀ j : Fin n, Odd ((α ∘ e) j) ↔ j.val < S.card := fun j ↦ by
    simpa [S, Function.comp_apply] using he_mem j
  have hsum : (∑ i : Fin n, (α ∘ e) i : ℝ) = (∑ i : Fin n, α i : ℝ) :=
    Equiv.sum_comp e (fun i ↦ (α i : ℝ))
  refine ⟨e.symm, monomialKernel (α ∘ e) r S.card hκ (by rwa [hsum]) (by rwa [hsum]) hparity,
    ?_, rfl, fun x ↦ ?_⟩
  · change (∑ i : Fin n, (α ∘ e) i : ℝ) + n - r = (∑ i : Fin n, α i : ℝ) + n - r; rw [hsum]
  · rw [monomialKernel_apply]; congr 1; rw [monomial_def, monomial_def]
    simpa [Function.comp_apply] using Equiv.prod_comp e (fun i ↦ x (e.symm i) ^ α i)

/-- Concrete 3D weakly singular kernel `s₁(x) = x₁² / ‖x‖^(7/2)` with `δ = 3 / 2` and `κ = 0`. -/
def kernelS1 : WeaklySingularKernel 3 :=
  monomialKernel ![2, 0, 0] (7 / 2) 0 (by omega)
    (by simp [Fin.sum_univ_three]; norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)
    (fun j ↦ by fin_cases j <;> simp)

@[simp]
theorem kernelS1_apply (x : EuclideanSpace ℝ (Fin 3)) :
    kernelS1 x = x 0 ^ 2 / ‖x‖ ^ (7 / 2 : ℝ) := by
  simp [kernelS1, monomial_def, Fin.prod_univ_three]

/-- Concrete 3D weakly singular kernel `s₂(x) = x₁ / ‖x‖²` with `δ = 2` and `κ = 1`. -/
def kernelS2 : WeaklySingularKernel 3 :=
  monomialKernel ![1, 0, 0] 2 1 (by omega)
    (by simp [Fin.sum_univ_three])
    (by simp [Fin.sum_univ_three]; norm_num)
    (fun j ↦ by fin_cases j <;> simp)

@[simp]
theorem kernelS2_apply (x : EuclideanSpace ℝ (Fin 3)) :
    kernelS2 x = x 0 / ‖x‖ ^ (2 : ℝ) := by
  simp [kernelS2, monomial_def, Fin.prod_univ_three]

end WeaklySingularKernel

section RadialCutoff

/-- Smooth radially symmetric cutoff function `Ψ : ℝⁿ → ℝ` satisfying `Ψ(x) = 0` for `‖x‖ ≤ 1/2`
and `Ψ(x) = 1` for `‖x‖ ≥ 1`. -/
def radialCutoff (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - (ContDiffBump.mk (c := (0 : ℝ)) (1 / 2) 1 (by norm_num) (by norm_num)) ‖x‖

theorem radialCutoff_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    radialCutoff n x =
      1 - (ContDiffBump.mk (c := (0 : ℝ)) (1 / 2) 1 (by norm_num) (by norm_num)) ‖x‖ := by rfl

/-- `radialCutoff n` is radially symmetric on `ℝⁿ`. -/
theorem isRadiallySymmetric_radialCutoff (n : ℕ) :
    IsRadiallySymmetric (radialCutoff n) := fun _ _ h ↦ by
  simp [radialCutoff_def, h]

/-- `radialCutoff n` vanishes on the closed ball of radius `1 / 2` around the origin. -/
theorem radialCutoff_eq_zero_of_norm_le {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ 1 / 2) : radialCutoff n x = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  change 1 - b ‖x‖ = 0
  have hmem : ‖x‖ ∈ Metric.closedBall (0 : ℝ) b.rIn := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x),
      b] using hx
  rw [b.one_of_mem_closedBall hmem, sub_self]

/-- `radialCutoff n` equals `1` outside the open unit ball (`1 ≤ ‖x‖`). -/
theorem radialCutoff_eq_one_of_one_le_norm {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : 1 ≤ ‖x‖) : radialCutoff n x = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  change 1 - b ‖x‖ = 1
  have hle : b.rOut ≤ dist ‖x‖ (0 : ℝ) := by
    simpa [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), b] using hx
  rw [b.zero_of_le_dist hle, sub_zero]

@[simp]
theorem radialCutoff_zero (n : ℕ) : radialCutoff n 0 = 0 :=
  radialCutoff_eq_zero_of_norm_le (by simp)

/-- `radialCutoff n x` takes values in `[0, 1]`. -/
theorem radialCutoff_mem_Icc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    radialCutoff n x ∈ Set.Icc (0 : ℝ) 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  change 1 - b ‖x‖ ∈ Set.Icc (0 : ℝ) 1
  exact ⟨sub_nonneg.2 b.le_one, sub_le_self 1 b.nonneg⟩

/-- `radialCutoff n` is infinitely differentiable (`C^∞`) on `ℝⁿ`. -/
theorem contDiff_radialCutoff (n : ℕ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (radialCutoff n) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ∈
        𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
      Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) (by norm_num)
    have hev : radialCutoff n =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hball] with y hy
      exact radialCutoff_eq_zero_of_norm_le (le_of_lt (by simpa [Metric.mem_ball] using hy))
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · change ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - b ‖y‖) x
    exact contDiffAt_const.sub (b.contDiffAt.comp x (contDiffAt_norm ℝ hx))

/-- `1 - radialCutoff n` has compact support (contained in the closed unit ball). -/
theorem hasCompactSupport_one_sub_radialCutoff (n : ℕ) :
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 - radialCutoff n x) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hx (by rw [radialCutoff_eq_one_of_one_le_norm hgt.le, sub_self])

/-- Positive-order coordinate partial derivatives of `radialCutoff n` vanish inside
`‖x‖ < 1 / 2`. -/
theorem partialDerivPow_radialCutoff_eq_zero_of_norm_lt {n : ℕ} (j : Fin n) {k : ℕ} (hk : 1 ≤ k)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1 / 2) :
    partialDerivPow j k (radialCutoff n) x = 0 := by
  have hev : radialCutoff n =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact radialCutoff_eq_zero_of_norm_le (le_of_lt hy)
  exact partialDerivPow_eq_zero_of_eventuallyEq_const hev j hk

/-- Positive-order coordinate partial derivatives of `radialCutoff n` vanish outside `1 < ‖x‖`. -/
theorem partialDerivPow_radialCutoff_eq_zero_of_one_lt_norm {n : ℕ} (j : Fin n) {k : ℕ} (hk : 1 ≤ k)
    {x : EuclideanSpace ℝ (Fin n)} (hx : 1 < ‖x‖) :
    partialDerivPow j k (radialCutoff n) x = 0 := by
  have hev : radialCutoff n =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact radialCutoff_eq_one_of_one_le_norm (le_of_lt hy)
  exact partialDerivPow_eq_zero_of_eventuallyEq_const hev j hk

/-- Every positive-order coordinate partial derivative of `radialCutoff n` has compact support. -/
theorem hasCompactSupport_partialDerivPow_radialCutoff {n : ℕ} (j : Fin n) {k : ℕ} (hk : 1 ≤ k) :
    HasCompactSupport (partialDerivPow j k (radialCutoff n)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hx (partialDerivPow_radialCutoff_eq_zero_of_one_lt_norm j hk hgt)

end RadialCutoff

section Trapezoidal

variable {n : ℕ}

/-- Punctured-hole trapezoidal rule `T_h^0[f] = h^n ∑_{β ∈ ℤⁿ \ {0}} f(h • β)` on `ℝⁿ`. -/
def puncturedTrapezoidal (h : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  h ^ n * ∑' β : {β : Fin n → ℤ // β ≠ 0}, f (h • EuclideanSpace.intPoint β.1)

theorem puncturedTrapezoidal_def (h : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    puncturedTrapezoidal h f =
      h ^ n * ∑' β : {β : Fin n → ℤ // β ≠ 0}, f (h • EuclideanSpace.intPoint β.1) := by
  rfl

/-- Full trapezoidal rule `T_h[f] = h^n ∑_{β ∈ ℤⁿ} f(h • β)` on `ℝⁿ`. -/
def fullTrapezoidal (h : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  h ^ n * ∑' β : Fin n → ℤ, f (h • EuclideanSpace.intPoint β)

theorem fullTrapezoidal_def (h : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    fullTrapezoidal h f = h ^ n * ∑' β : Fin n → ℤ, f (h • EuclideanSpace.intPoint β) := by rfl

/-- Punctured-hole trapezoidal rule equals the full trapezoidal rule of `f(x) * Ψ(x / h)` for
`h > 0`, since `Ψ(0) = 0` and `Ψ(β) = 1` for every nonzero lattice point `β ∈ ℤⁿ \ {0}`. -/
theorem puncturedTrapezoidal_eq_fullTrapezoidal_mul_radialCutoff {h : ℝ} (hh : 0 < h)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    puncturedTrapezoidal h f =
      fullTrapezoidal h (fun x ↦ f x * radialCutoff n (h⁻¹ • x)) := by
  rw [puncturedTrapezoidal_def, fullTrapezoidal_def]
  congr 1
  let g : (Fin n → ℤ) → ℝ := fun β ↦
    f (h • EuclideanSpace.intPoint β) * radialCutoff n (h⁻¹ • (h • EuclideanSpace.intPoint β))
  have hsub :
      (∑' β : {β : Fin n → ℤ // β ≠ 0}, f (h • EuclideanSpace.intPoint β.1)) =
        ∑' β : {β : Fin n → ℤ // β ≠ 0}, g β.1 := by
    refine tsum_congr fun β ↦ ?_
    simp only [g, smul_smul, inv_mul_cancel₀ hh.ne', one_smul,
      radialCutoff_eq_one_of_one_le_norm (norm_intPoint_ge_one β.2), mul_one]
  rw [hsub]
  have hsupp : Function.support g ⊆ {β : Fin n → ℤ | β ≠ 0} := by
    intro β hβ
    rw [Function.mem_support] at hβ
    change β ≠ 0
    rintro rfl
    exact hβ (by simp [g])
  exact tsum_subtype_eq_of_support_subset hsupp

/-- Splitting identity for the quadrature error `∫ f - T_h^0[f]` via the smooth radial cutoff
`Ψ`. -/
theorem integral_sub_puncturedTrapezoidal_eq_split {h : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf1 : Integrable (fun x ↦ f x * (1 - radialCutoff n (h⁻¹ • x))) volume)
    (hf2 : Integrable (fun x ↦ f x * radialCutoff n (h⁻¹ • x)) volume) :
    (∫ x, f x) - puncturedTrapezoidal h f =
      (∫ x, f x * (1 - radialCutoff n (h⁻¹ • x))) +
        ((∫ x, f x * radialCutoff n (h⁻¹ • x)) -
          fullTrapezoidal h (fun x ↦ f x * radialCutoff n (h⁻¹ • x))) := by
  have hsum : (∫ x, f x) =
      (∫ x, f x * (1 - radialCutoff n (h⁻¹ • x))) +
        ∫ x, f x * radialCutoff n (h⁻¹ • x) := by
    rw [← integral_add hf1 hf2]
    congr 1
    funext x
    ring
  rw [hsum, puncturedTrapezoidal_eq_fullTrapezoidal_mul_radialCutoff hh f]
  ring

end Trapezoidal

section DerivativeBounds

variable {n : ℕ}

private lemma hasFDerivAt_norm_ne_zero {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖)
      ((‖x‖⁻¹ : ℝ) • innerSL ℝ x) x := by
  have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx)
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (‖y‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) • (2 • innerSL ℝ x)) x :=
    (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x hsq
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (‖y‖ ^ 2)) = fun y ↦ ‖y‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  rw [heq] at hcomp
  convert hcomp using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Real.sqrt_sq (norm_nonneg x),
    nsmul_eq_mul]
  field_simp [norm_ne_zero_iff.2 hx]
  ring

private lemma hasFDerivAt_norm_rpow {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (p : ℝ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ p)
      ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * ‖x‖ ^ (p - 1)) ‖x‖ :=
    Real.hasDerivAt_rpow_const (Or.inl hnx.ne')
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ p)
      ((p * ‖x‖ ^ (p - 1)) • ((‖x‖⁻¹ : ℝ) • innerSL ℝ x)) x :=
    hrpow.comp_hasFDerivAt x (hasFDerivAt_norm_ne_zero hx)
  convert hcomp using 1
  ext v
  have hr : ‖x‖ ^ (p - 1) * ‖x‖⁻¹ = ‖x‖ ^ (p - 2) := by
    rw [← Real.rpow_neg_one ‖x‖, ← Real.rpow_add hnx]
    ring_nf
  change (p * ‖x‖ ^ (p - 2)) * ⟪x, v⟫ = (p * ‖x‖ ^ (p - 1)) * (‖x‖⁻¹ * ⟪x, v⟫)
  rw [← hr]
  ring

private lemma hasFDerivAt_normalize {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹ • y)
      ((‖x‖⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        ((‖x‖ ^ (3 : ℕ))⁻¹ • (innerSL ℝ x).smulRight x)) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹)
      ((-(‖x‖ ^ (2 : ℕ))⁻¹) • ((‖x‖⁻¹ : ℝ) • innerSL ℝ x)) x :=
    (hasDerivAt_inv hnx.ne').comp_hasFDerivAt x (hasFDerivAt_norm_ne_zero hx)
  have hsmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹ • y)
      ((‖x‖⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        ((-(‖x‖ ^ (2 : ℕ))⁻¹) • ((‖x‖⁻¹ : ℝ) • innerSL ℝ x)).smulRight x) x :=
    hinv.smul (hasFDerivAt_id x)
  convert hsmul using 1
  ext1 v
  change ‖x‖⁻¹ • v - (‖x‖ ^ (3 : ℕ))⁻¹ • (⟪x, v⟫ • x) =
    ‖x‖⁻¹ • v + (-(‖x‖ ^ (2 : ℕ))⁻¹ * (‖x‖⁻¹ * ⟪x, v⟫)) • x
  rw [sub_eq_add_neg]
  congr 1
  rw [← neg_smul, smul_smul]
  congr 1
  field_simp [hnx.ne']

/-- Structural angular representation of `∂_j^k s`: for every `k : ℕ` and `j : Fin n`, there
exists a smooth function `ρ_k : ℝⁿ → ℝ` such that `∂_j^k s(x) = ‖x‖^(δ - n - k) ρ_k(x / ‖x‖)` for
all `x ≠ 0`. -/
theorem exists_smooth_angular_partialDerivPow (s : WeaklySingularKernel n) (j : Fin n) (k : ℕ) :
    ∃ ρ_k : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) ρ_k ∧
      ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        partialDerivPow j k s x = ‖x‖ ^ (s.δ - n - k) * ρ_k (‖x‖⁻¹ • x) := by
  induction k with
  | zero =>
    refine ⟨s.ρ, s.hρ_smooth, fun x hx ↦ ?_⟩
    simpa [partialDerivPow_zero] using s.dilation_eq x hx
  | succ k ih =>
    obtain ⟨ρ_k, hρ_k, hrepr⟩ := ih
    let ρ_next : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦
      (s.δ - n - k) * u j * ρ_k u +
        partialDerivPow j 1 ρ_k u -
        ∑ i : Fin n, partialDerivPow i 1 ρ_k u * u i * u j
    refine ⟨ρ_next, ?_, fun x hx ↦ ?_⟩
    · have hcoord : ∀ i : Fin n,
          ContDiff ℝ (∞ : WithTop ℕ∞) (fun u : EuclideanSpace ℝ (Fin n) ↦ u i) :=
        fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff
      have hderiv : ∀ i : Fin n, ContDiff ℝ (∞ : WithTop ℕ∞) (partialDerivPow i 1 ρ_k) :=
        fun i ↦ contDiff_partialDerivPow hρ_k i 1 (by simp)
      refine (((contDiff_const.mul (hcoord j)).mul hρ_k).add (hderiv j)).sub ?_
      exact ContDiff.sum fun i _ ↦ ((hderiv i).mul (hcoord i)).mul (hcoord j)
    · have hopen : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := isClosed_singleton.isOpen_compl
      have hev : partialDerivPow j k s =ᶠ[𝓝 x]
          fun y ↦ ‖y‖ ^ (s.δ - n - k) * ρ_k (‖y‖⁻¹ • y) := by
        filter_upwards [hopen.mem_nhds (Set.mem_compl_singleton_iff.2 hx)] with y hy
        exact hrepr y (Set.mem_compl_singleton_iff.1 hy)
      rw [partialDerivPow_succ, hev.fderiv_eq]
      have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
      set u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
      have hu_j : u j = ‖x‖⁻¹ * x j := rfl
      have hpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (s.δ - n - k))
          (((s.δ - n - k) * ‖x‖ ^ (s.δ - n - k - 2)) • innerSL ℝ x) x :=
        hasFDerivAt_norm_rpow hx (s.δ - n - k)
      have hρ_comp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ρ_k (‖y‖⁻¹ • y))
          ((fderiv ℝ ρ_k u).comp
            ((‖x‖⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
              ((‖x‖ ^ (3 : ℕ))⁻¹ • (innerSL ℝ x).smulRight x))) x :=
        (hρ_k.differentiable (by simp) u).hasFDerivAt.comp x (hasFDerivAt_normalize hx)
      have hmul := hpow.mul hρ_comp
      have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
          ‖y‖ ^ (s.δ - n - k) * ρ_k (‖y‖⁻¹ • y)) x = _ := hmul.fderiv
      rw [hfd]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial,
        one_mul, smul_eq_mul, map_sub, map_smul]
      have hfderiv_x : fderiv ℝ ρ_k u x = ∑ i : Fin n, x i * partialDerivPow i 1 ρ_k u := by
        simpa [partialDerivPow_one, smul_eq_mul] using
          (fderiv ℝ ρ_k u).apply_eq_sum_single x
      rw [hfderiv_x, ← partialDerivPow_one j ρ_k u]
      have hexp1 : ‖x‖ ^ (s.δ - n - (k + 1 : ℕ)) = ‖x‖ ^ (s.δ - n - k) * ‖x‖⁻¹ := by
        rw [← Real.rpow_neg_one ‖x‖, ← Real.rpow_add hnx]
        push_cast
        ring_nf
      have hexp2 : ‖x‖ ^ (s.δ - n - k - 2) = ‖x‖ ^ (s.δ - n - k) * (‖x‖ ^ (2 : ℕ))⁻¹ := by
        rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_neg hnx.le, ← Real.rpow_add hnx]
        ring_nf
      rw [hexp1, hexp2]
      have hu_i : ∀ i : Fin n, u i = ‖x‖⁻¹ * x i := fun _ ↦ rfl
      have hsum_eq :
          (‖x‖ ^ (3 : ℕ))⁻¹ * (x j * ∑ i : Fin n, x i * partialDerivPow i 1 ρ_k u) =
            ‖x‖⁻¹ * ∑ i : Fin n, partialDerivPow i 1 ρ_k u * u i * u j := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hu_i i, hu_j]
        field_simp [hnx.ne']
      rw [hsum_eq]
      simp only [ρ_next, hu_j]
      set S : ℝ := ∑ i : Fin n, partialDerivPow i 1 ρ_k u * u i * (‖x‖⁻¹ * x j)
      change ‖x‖ ^ (s.δ - ↑n - ↑k) * (‖x‖⁻¹ * partialDerivPow j 1 ρ_k u - ‖x‖⁻¹ * S) +
          ρ_k u * ((s.δ - ↑n - ↑k) * (‖x‖ ^ (s.δ - ↑n - ↑k) * (‖x‖ ^ 2)⁻¹) * x j) =
        ‖x‖ ^ (s.δ - ↑n - ↑k) * ‖x‖⁻¹ *
          ((s.δ - ↑n - ↑k) * (‖x‖⁻¹ * x j) * ρ_k u + partialDerivPow j 1 ρ_k u - S)
      field_simp [hnx.ne']
      ring

/-- Pointwise derivative growth bound for an admissible weakly singular kernel: for every
`j : Fin n` and `k : ℕ`, there exists `A > 0` such that `|∂_j^k s(x)| ≤ A / ‖x‖^(n - δ + k)` for
all `x ≠ 0`. -/
theorem exists_bound_partialDerivPow_kernel (s : WeaklySingularKernel n) (j : Fin n) (k : ℕ) :
    ∃ A > 0, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      |partialDerivPow j k s x| ≤ A / ‖x‖ ^ ((n : ℝ) - s.δ + k) := by
  obtain ⟨ρ_k, hρ_k, hrepr⟩ := exists_smooth_angular_partialDerivPow s j k
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_closedBall 0 1
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hρ_k.continuous.abs.continuousOn
  refine ⟨max M 0 + 1, by positivity, fun x hx ↦ ?_⟩
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [hrepr x hx, abs_mul, abs_of_nonneg (Real.rpow_nonneg hnx.le _)]
  have hu : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hnx, inv_mul_cancel₀ hnx.ne']
  have hρ_le : |ρ_k (‖x‖⁻¹ • x)| ≤ max M 0 + 1 := by
    have h1 : |ρ_k (‖x‖⁻¹ • x)| ≤ M := by simpa [Real.norm_eq_abs] using hM _ hu
    linarith [le_max_left M 0]
  rw [div_eq_mul_inv, ← Real.rpow_neg hnx.le,
    show -((n : ℝ) - s.δ + k) = s.δ - n - k by ring, mul_comm]
  exact mul_le_mul_of_nonneg_right hρ_le (Real.rpow_nonneg hnx.le _)

private lemma partialDerivPow_monomial_bound (η : Fin n → ℕ) (j : Fin n) (l : ℕ) :
    ∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      |partialDerivPow j l (monomial η) x| ≤ C * ‖x‖ ^ ((∑ i : Fin n, η i : ℝ) - l) := by
  suffices hformula : ∀ (m : ℕ) (α : Fin n → ℕ),
      ∃ (c : ℝ) (α' : Fin n → ℕ),
        (c = 0 ∨ (∑ i, α' i) + m = ∑ i, α i) ∧
        ∀ x, partialDerivPow j m (monomial α) x = c * monomial α' x by
    obtain ⟨c, α', hdeg, hval⟩ := hformula l η
    refine ⟨|c|, abs_nonneg c, fun x hx ↦ ?_⟩
    rw [hval x, abs_mul]
    rcases hdeg with rfl | hdeg
    · simp
    · have hmon := abs_monomial_le α' x
      have hexp : ‖x‖ ^ (∑ i : Fin n, α' i) = ‖x‖ ^ ((∑ i : Fin n, η i : ℝ) - l) := by
        rw [← Real.rpow_natCast]
        congr 1
        have hdeg' : ((∑ i : Fin n, α' i : ℕ) : ℝ) + (l : ℝ) = ((∑ i : Fin n, η i : ℕ) : ℝ) := by
          exact_mod_cast hdeg
        push_cast at hdeg' ⊢
        linarith
      rw [← hexp]
      exact mul_le_mul_of_nonneg_left hmon (abs_nonneg c)
  intro m
  induction m with
  | zero =>
    intro α
    exact ⟨1, α, Or.inr (by simp), fun x ↦ by simp⟩
  | succ m ih =>
    intro α
    obtain ⟨c, α', hdeg, hval⟩ := ih α
    by_cases hαj : α' j = 0
    · refine ⟨0, 0, Or.inl rfl, fun x ↦ ?_⟩
      rw [partialDerivPow_succ, show partialDerivPow j m (monomial α) = fun y ↦ c * monomial α' y
        from funext hval]
      have hderiv0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ c * monomial α' y)
          (c • fderiv ℝ (monomial α') x) x :=
        ((contDiff_monomial α').differentiable (by simp) x).hasFDerivAt.const_mul c
      have hconst : (fun t : ℝ ↦ c * monomial α' (x + t • EuclideanSpace.single j 1)) =
          fun _ ↦ c * monomial α' x := by
        funext t
        congr 1
        rw [monomial_def, monomial_def]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hij : i = j
        · subst hij
          simp [hαj]
        · simp [PiLp.add_apply, PiLp.smul_apply, hij]
      have hline : HasDerivAt (fun t : ℝ ↦ c * monomial α' (x + t • EuclideanSpace.single j 1))
          (fderiv ℝ (fun y ↦ c * monomial α' y) x (EuclideanSpace.single j 1)) 0 := by
        have h1 : HasFDerivAt (fun y ↦ c * monomial α' y)
            (fderiv ℝ (fun y ↦ c * monomial α' y) x) (x + (0 : ℝ) • EuclideanSpace.single j 1) := by
          simpa using hderiv0.differentiableAt.hasFDerivAt
        have h2 : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single j 1)
            (EuclideanSpace.single j 1) 0 := by
          simpa using
            (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j 1) |>.const_add x
        exact h1.comp_hasDerivAt 0 h2
      rw [hconst] at hline
      simpa using hline.unique (hasDerivAt_const 0 (c * monomial α' x))
    · let α'' : Fin n → ℕ := Function.update α' j (α' j - 1)
      have hα''_j : α'' j = α' j - 1 := Function.update_self j (α' j - 1) α'
      refine ⟨c * (α' j : ℝ), α'', ?_, fun x ↦ ?_⟩
      · rcases hdeg with rfl | hdeg
        · exact Or.inl (by simp)
        · right
          have hsum : (∑ i : Fin n, α'' i) + 1 = ∑ i : Fin n, α' i := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            have hrest : ∑ i ∈ Finset.univ.erase j, α'' i = ∑ i ∈ Finset.univ.erase j, α' i :=
              Finset.sum_congr rfl fun i hi ↦
                Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
            rw [hrest, hα''_j]
            omega
          omega
      · rw [partialDerivPow_succ, show partialDerivPow j m (monomial α) = fun y ↦ c * monomial α' y
          from funext hval]
        have hrest_eq : ∀ y : EuclideanSpace ℝ (Fin n),
            monomial α' y = (∏ i ∈ Finset.univ.erase j, y i ^ α' i) * y j ^ α' j := fun y ↦ by
          rw [monomial_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_comm]
        have hline_fun : (fun t : ℝ ↦ c * monomial α' (x + t • EuclideanSpace.single j 1)) =
            fun t ↦ (c * ∏ i ∈ Finset.univ.erase j, x i ^ α' i) * (x j + t) ^ α' j := by
          funext t
          rw [hrest_eq]
          have hprod :
              ∏ i ∈ Finset.univ.erase j,
                  ((x + t • EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n)) i) ^ α' i =
                ∏ i ∈ Finset.univ.erase j, x i ^ α' i := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hij : i ≠ j := Finset.ne_of_mem_erase hi
            simp [PiLp.add_apply, PiLp.smul_apply, hij]
          rw [hprod]
          have hjcoord :
              (x + t • EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n)) j = x j + t := by
            simp [PiLp.add_apply, PiLp.smul_apply]
          rw [hjcoord]
          ring
        have hdiff_y : DifferentiableAt ℝ (fun y ↦ c * monomial α' y) x :=
          ((contDiff_monomial α').differentiable (by simp) x).const_mul c
        have hline1 : HasDerivAt (fun t : ℝ ↦ c * monomial α' (x + t • EuclideanSpace.single j 1))
            (fderiv ℝ (fun y ↦ c * monomial α' y) x (EuclideanSpace.single j 1)) 0 := by
          have h1 : HasFDerivAt (fun y ↦ c * monomial α' y)
              (fderiv ℝ (fun y ↦ c * monomial α' y) x)
              (x + (0 : ℝ) • EuclideanSpace.single j 1) := by
            simpa using hdiff_y.hasFDerivAt
          have h2 : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single j 1)
              (EuclideanSpace.single j 1) 0 := by
            simpa using
              (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j 1) |>.const_add x
          exact h1.comp_hasDerivAt 0 h2
        have hline2 : HasDerivAt
            (fun t : ℝ ↦ (c * ∏ i ∈ Finset.univ.erase j, x i ^ α' i) * (x j + t) ^ α' j)
            ((c * ∏ i ∈ Finset.univ.erase j, x i ^ α' i) * ((α' j : ℝ) * x j ^ (α' j - 1))) 0 := by
          have hpow : HasDerivAt (fun t : ℝ ↦ (x j + t) ^ α' j)
              ((α' j : ℝ) * (x j + 0) ^ (α' j - 1) * 1) 0 :=
            ((hasDerivAt_id (0 : ℝ)).const_add (x j)).pow (α' j)
          simpa using hpow.const_mul (c * ∏ i ∈ Finset.univ.erase j, x i ^ α' i)
        rw [hline_fun] at hline1
        rw [hline1.unique hline2]
        have hmon'' : monomial α'' x =
            x j ^ (α' j - 1) * ∏ i ∈ Finset.univ.erase j, x i ^ α' i := by
          rw [monomial_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hα''_j]
          congr 1
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hupd : α'' i = α' i := Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
          rw [hupd]
        rw [hmon'']
        ring

/-- Pointwise derivative growth bound for the product of an admissible weakly singular kernel with
a monomial: for every `η : Fin n → ℕ`, `k : ℕ`, and `j : Fin n`, there exists `A > 0` such that
`|∂_j^k (s(x) * x^η)| ≤ A / ‖x‖^(n - δ + k - |η|₁)` for all `x ≠ 0`. -/
theorem exists_bound_partialDerivPow_kernel_mul_monomial (s : WeaklySingularKernel n)
    (η : Fin n → ℕ) (k : ℕ) (j : Fin n) :
    ∃ A > 0, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      |partialDerivPow j k (fun y ↦ s y * monomial η y) x| ≤
        A / ‖x‖ ^ ((n : ℝ) - s.δ + k - (∑ i : Fin n, η i : ℕ)) := by
  have hterm : ∀ l ∈ Finset.range (k + 1), ∃ A_l > 0,
      ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        |(k.choose l : ℝ) * partialDerivPow j (k - l) s x *
          partialDerivPow j l (monomial η) x| ≤
          A_l / ‖x‖ ^ ((n : ℝ) - s.δ + k - (∑ i : Fin n, η i : ℕ)) := by
    intro l hl
    have hlk : l ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    obtain ⟨A₁, hA₁, hbd₁⟩ := exists_bound_partialDerivPow_kernel s j (k - l)
    obtain ⟨C₂, hC₂, hbd₂⟩ := partialDerivPow_monomial_bound η j l
    refine ⟨(k.choose l : ℝ) * A₁ * C₂ + 1, by positivity, fun x hx ↦ ?_⟩
    have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h1 := hbd₁ x hx
    have h2 := hbd₂ x hx
    have hprod :
        (k.choose l : ℝ) * |partialDerivPow j (k - l) s x| *
            |partialDerivPow j l (monomial η) x| ≤
          (k.choose l : ℝ) * (A₁ / ‖x‖ ^ ((n : ℝ) - s.δ + (k - l : ℕ))) *
            (C₂ * ‖x‖ ^ ((∑ i : Fin n, η i : ℝ) - l)) := by
      gcongr
    refine hprod.trans ?_
    have hexp :
        (A₁ / ‖x‖ ^ ((n : ℝ) - s.δ + (k - l : ℕ))) * (C₂ * ‖x‖ ^ ((∑ i : Fin n, η i : ℝ) - l)) =
          (A₁ * C₂) / ‖x‖ ^ ((n : ℝ) - s.δ + k - (∑ i : Fin n, η i : ℕ)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hnx.le, ← Real.rpow_neg hnx.le]
      have hkl : ((k - l : ℕ) : ℝ) = (k : ℝ) - l := Nat.cast_sub hlk
      calc A₁ * ‖x‖ ^ (-((n : ℝ) - s.δ + (k - l : ℕ))) *
              (C₂ * ‖x‖ ^ ((∑ i : Fin n, η i : ℝ) - l))
          = (A₁ * C₂) * (‖x‖ ^ (-((n : ℝ) - s.δ + (k - l : ℕ))) *
              ‖x‖ ^ ((∑ i : Fin n, η i : ℝ) - l)) := by ring
        _ = (A₁ * C₂) * ‖x‖ ^ (-((n : ℝ) - s.δ + (k - l : ℕ)) +
              ((∑ i : Fin n, η i : ℝ) - l)) := by rw [← Real.rpow_add hnx]
        _ = (A₁ * C₂) * ‖x‖ ^ (-((n : ℝ) - s.δ + k - (∑ i : Fin n, η i : ℕ))) := by
            congr 2
            rw [hkl]
            push_cast
            ring
    rw [mul_assoc, hexp, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hnx.le _)
  choose A_fn hA_pos hA_bd using hterm
  refine ⟨(∑ l ∈ Finset.range (k + 1), if h : l ∈ Finset.range (k + 1) then A_fn l h else 0) + 1,
    ?_, fun x hx ↦ ?_⟩
  · have hnn : 0 ≤ ∑ l ∈ Finset.range (k + 1),
        if h : l ∈ Finset.range (k + 1) then A_fn l h else 0 :=
      Finset.sum_nonneg fun l hl ↦ by
        simp [hl, (hA_pos l hl).le]
    linarith
  · have hopen : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := isClosed_singleton.isOpen_compl
    have hs_cd : ContDiffOn ℝ k (s : EuclideanSpace ℝ (Fin n) → ℝ) {0}ᶜ :=
      s.contDiffOn_compl_zero.of_le (by simp)
    have hm_cd : ContDiffOn ℝ k (monomial η) {0}ᶜ :=
      ((contDiff_monomial η).of_le (by simp)).contDiffOn
    rw [partialDerivPow_mul hopen j k hs_cd hm_cd (Set.mem_compl_singleton_iff.2 hx)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum_le :
        ∑ l ∈ Finset.range (k + 1),
            |(k.choose l : ℝ) * partialDerivPow j (k - l) s x *
              partialDerivPow j l (monomial η) x| ≤
          ∑ l ∈ Finset.range (k + 1),
            (if h : l ∈ Finset.range (k + 1) then A_fn l h else 0) /
              ‖x‖ ^ ((n : ℝ) - s.δ + k - (∑ i : Fin n, η i : ℕ)) := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      simp only [hl, ↓reduceDIte]
      exact hA_bd l hl x hx
    refine hsum_le.trans ?_
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg x) _)

end DerivativeBounds

end Papers.arxiv_2208_09753

end
