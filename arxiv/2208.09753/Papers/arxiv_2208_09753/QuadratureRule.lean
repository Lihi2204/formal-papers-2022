module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Senbao Jiang, Xiaofan Li, "A Modified Trapezoidal Rule for a Class of Weakly Singular Integrals
in n Dimensions", arXiv:2208.09753 (v1), https://arxiv.org/abs/2208.09753. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2208_09753.ErrorEstimates
public import Papers.arxiv_2208_09753.NonSingularity

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Modified Trapezoidal Rule System and Parity Vanishing Infrastructure

This module defines the $n$-dimensional modified trapezoidal rule $Q_h^p$, the linear system
determining the step-dependent correction weights $\omega(h)$ and limiting weights $\bar{\omega}$,
shifted multi-index exponents, parity vanishing under coordinate reflections, and polynomial Taylor
approximation around the origin.

## Main declarations

* Shifted exponents and parity vanishing:
  - `shiftedExponent`
  - `l1Norm_shiftedExponent`
  - `cast_l1Norm_shiftedExponent`
  - `monomial_shiftedExponent_intPoint`
  - `integral_mul_kernel_monomial_eq_zero_of_parity`
  - `puncturedTrapezoidal_mul_kernel_monomial_eq_zero_of_parity`
  - `quadratureConst_eq_zero_of_parity`
  - `sum_signOrbit_oddParitySign_monomial_eq_zero_of_parity`
  - `exists_nonnegGrid_shiftedExponent_of_parity`
  - `abs_oddParitySign_le_one`
  - `contDiff_one_sub_radialCutoff`
  - `isRadiallySymmetric_one_sub_radialCutoff`
  - `multiPartialDeriv_one_sub_radialCutoff_eq_zero`
* Modified trapezoidal rule and linear system:
  - `fullWeight`
  - `correctionTerm`
  - `modifiedTrapezoidal`
  - `diagMatrixG`
  - `rhsVec`
  - `limitRhsVec`
  - `limitWeights`
  - `weightsAtStep`
  - `matrixLinearSystem_iff_exact_monomials`
  - `setIntegral_compl_zero_mul_kernel`
* Polynomial decay and Taylor approximation helpers:
  - `hasPolyDecayDeriv_sub`
  - `taylorCoeff`
  - `taylorPoly`
  - `taylorPoly_approx_properties`
  - `correctionTerm_shiftedExponent_eq`

## Source correspondence

Corresponds to Section 2.2 (`FirstCoeffLinearSystem`, `SecondCorrectedTrapezRule`, `A^p`,
`MatrixK`, `MatrixLinearSystem`, `RHSofLinearSystem`, equations `(128)`–`(167)`) and the parity
vanishing (`OddpowerI`, `eq:Ap discrete sum`) and Taylor decomposition steps of Section 3 of
Senbao Jiang and Xiaofan Li, *A Modified Trapezoidal Rule for a Class of Weakly Singular Integrals
in $n$ Dimensions* (`arXiv:2208.09753v1`).

## Formalization notes

* In `\label{MatrixK}` (line 160), the source writes `G_{i,j} = g(\beta h) \delta_{i,j}, \beta \in
  \mathcal{G}_j`; since `g` is radially symmetric, `g(\beta h) = g(\eta_j h)` for all `\beta \in
  \mathcal{G}_{\eta_j}`, matching `diagMatrixG`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09753

open Filter Matrix MeasureTheory Metric Set Topology
open scoped BigOperators Real

section ShiftedExponentsAndParity

/-- Shifted even/odd exponent multi-index `2 * ξ_l - 1` for `l < κ` and `2 * ξ_l` for `l ≥ κ`. -/
def shiftedExponent {n : ℕ} (κ : ℕ) (ξ : Fin n → ℕ) : Fin n → ℕ :=
  fun l ↦ if l.val < κ then 2 * ξ l - 1 else 2 * ξ l

theorem shiftedExponent_def {n : ℕ} (κ : ℕ) (ξ : Fin n → ℕ) :
    shiftedExponent κ ξ = fun l ↦ if l.val < κ then 2 * ξ l - 1 else 2 * ξ l := by rfl

@[simp]
theorem shiftedExponent_apply {n : ℕ} (κ : ℕ) (ξ : Fin n → ℕ) (l : Fin n) :
    shiftedExponent κ ξ l = if l.val < κ then 2 * ξ l - 1 else 2 * ξ l := by rfl

private lemma sum_ite_lt_kappa {n κ : ℕ} (hκ : κ ≤ n) :
    ∑ l : Fin n, (if l.val < κ then 1 else 0) = κ := by
  rw [← Finset.card_filter]
  exact (Finset.card_bij (fun (l : Fin n) _ ↦ l.val)
    (fun l hl ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hl).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun b hb ↦ ⟨⟨b, lt_of_lt_of_le (Finset.mem_range.mp hb) hκ⟩,
      by simp [Finset.mem_range.mp hb], rfl⟩)).trans (Finset.card_range κ)

/-- For `ξ ∈ nonnegGrid n κ p` with `κ ≤ n`, `κ ≤ 2 * |ξ|₁` and
`|shiftedExponent κ ξ|₁ = 2 * |ξ|₁ - κ`. -/
theorem l1Norm_shiftedExponent {n κ p : ℕ} {ξ : Fin n → ℕ}
    (hξ : ξ ∈ nonnegGrid n κ p) (hκ : κ ≤ n) :
    κ ≤ 2 * l1Norm ξ ∧ l1Norm (shiftedExponent κ ξ) = 2 * l1Norm ξ - κ := by
  have hpos := (mem_nonnegGrid.mp hξ).2
  have hsum : l1Norm (shiftedExponent κ ξ) +
      ∑ l : Fin n, (if l.val < κ then 1 else 0) = 2 * l1Norm ξ := by
    rw [l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : l.val < κ
    · have := hpos l hl; simp [shiftedExponent_apply, hl]; omega
    · simp [shiftedExponent_apply, hl]
  rw [sum_ite_lt_kappa hκ] at hsum; omega

/-- Real-valued cast identity for `|shiftedExponent κ ξ|₁` when `ξ ∈ nonnegGrid n κ p` and
`κ ≤ n`. -/
theorem cast_l1Norm_shiftedExponent {n κ p : ℕ} {ξ : Fin n → ℕ}
    (hξ : ξ ∈ nonnegGrid n κ p) (hκ : κ ≤ n) :
    (l1Norm (shiftedExponent κ ξ) : ℝ) = 2 * (l1Norm ξ : ℝ) - (κ : ℝ) := by
  obtain ⟨hle, hsub⟩ := l1Norm_shiftedExponent hξ hκ
  rw [hsub, Nat.cast_sub hle]; push_cast; ring

/-- Evaluation of the monomial with exponent `shiftedExponent κ ξ` at an integer lattice vector. -/
theorem monomial_shiftedExponent_intPoint {n : ℕ} (κ : ℕ) (ξ : Fin n → ℕ) (β : Fin n → ℤ) :
    monomial (shiftedExponent κ ξ) (EuclideanSpace.intPoint β) =
      ∏ l : Fin n, (β l : ℝ) ^ (if l.val < κ then 2 * ξ l - 1 else 2 * ξ l) := by
  simp [monomial_def, EuclideanSpace.intPoint_apply, shiftedExponent_apply]

private def flipInt {n : ℕ} (j : Fin n) (β : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ if i = j then -β i else β i

private lemma flipInt_involutive {n : ℕ} (j : Fin n) (β : Fin n → ℤ) :
    flipInt j (flipInt j β) = β := by ext i; by_cases hi : i = j <;> simp [flipInt, hi]

private lemma flipInt_eq_zero_iff {n : ℕ} (j : Fin n) (β : Fin n → ℤ) :
    flipInt j β = 0 ↔ β = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; ext i; simp [flipInt]⟩
  have hi := congrFun h i; by_cases hij : i = j <;> simp_all [flipInt]

private lemma smul_intPoint_flipInt {n : ℕ} (j : Fin n) (h : ℝ) (β : Fin n → ℤ) :
    h • EuclideanSpace.intPoint (flipInt j β) = flipCoord j (h • EuclideanSpace.intPoint β) := by
  have hint : EuclideanSpace.intPoint (flipInt j β) = flipCoord j (EuclideanSpace.intPoint β) := by
    ext i
    by_cases hi : i = j <;> simp [flipInt, EuclideanSpace.intPoint_apply, flipCoord_apply, hi]
  rw [hint, ← flipCoordLIE_apply, ← flipCoordLIE_apply, (flipCoordLIE j).map_smul]

private lemma mem_signOrbit_flipInt {n : ℕ} {η : Fin n → ℕ} {β : Fin n → ℤ} (j : Fin n)
    (hβ : β ∈ signOrbit η) : flipInt j β ∈ signOrbit η := by
  rw [mem_signOrbit] at hβ ⊢; intro l; by_cases hl : l = j
  · subst hl; simp [flipInt, hβ l]
  · simp [flipInt, hl, hβ l]

private lemma oddParitySign_flipInt {n κ : ℕ} (j : Fin n) (β : Fin n → ℤ) :
    oddParitySign κ (flipInt j β) =
      if j.val < κ then -oddParitySign κ β else oddParitySign κ β := by
  rw [oddParitySign_def, oddParitySign_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hrest : ∏ i ∈ Finset.univ.erase j,
      (if i.val < κ then (Int.sign (flipInt j β i) : ℝ) else 1) =
      ∏ i ∈ Finset.univ.erase j, (if i.val < κ then (Int.sign (β i) : ℝ) else 1) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [flipInt, Finset.ne_of_mem_erase hi]
  rw [hrest]; by_cases hj : j.val < κ
  · simp only [hj, ↓reduceIte, flipInt, Int.sign_neg, Int.cast_neg]; ring
  · simp [hj]

/-- Every odd-parity sign product takes value in `[-1, 1]`. -/
theorem abs_oddParitySign_le_one {n : ℕ} (κ : ℕ) (β : Fin n → ℤ) :
    |oddParitySign κ β| ≤ 1 := by
  rw [oddParitySign_def, Finset.abs_prod]
  refine (Finset.prod_induction (fun i ↦ |if i.val < κ then (Int.sign (β i) : ℝ) else 1|)
    (fun x ↦ 0 ≤ x ∧ x ≤ 1)
    (fun a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦ ⟨mul_nonneg ha0 hb0,
      (mul_le_mul_of_nonneg_left hb1 ha0).trans (by linarith)⟩)
    ⟨zero_le_one, le_rfl⟩ fun l _ ↦ ?_).2
  split_ifs
  · rcases lt_trichotomy (β l) 0 with hlt | heq | hgt
    · rw [Int.sign_eq_neg_one_of_neg hlt]; norm_num
    · rw [heq]; norm_num
    · rw [Int.sign_eq_one_of_pos hgt]; norm_num
  · norm_num

private lemma mul_kernel_monomial_flipCoord {n : ℕ} (s : WeaklySingularKernel n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsRadiallySymmetric g) (α : Fin n → ℕ)
    {j : Fin n} (hj : (j.val < s.κ ∧ Even (α j)) ∨ (s.κ ≤ j.val ∧ Odd (α j)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    g (flipCoord j x) * s (flipCoord j x) * monomial α (flipCoord j x) =
      -(g x * s x * monomial α x) := by
  rw [(isRadiallySymmetric_iff g).1 hg _ _ (norm_flipCoord j x), s.symm_eq j x hx,
    monomial_flipCoord]
  rcases hj with ⟨hjk, hev⟩ | ⟨hjk, hodd⟩
  · simp [hjk, Even.neg_one_pow hev]
  · simp [not_lt.2 hjk, Odd.neg_one_pow hodd]

/-- Parity vanishing of the continuous integral `∫ g(x) s(x) x^α dx` when `g` is radially
symmetric and either `α_j` is even for some `j < s.κ` or `α_j` is odd for some `j ≥ s.κ`. -/
theorem integral_mul_kernel_monomial_eq_zero_of_parity {n : ℕ} (s : WeaklySingularKernel n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsRadiallySymmetric g) (α : Fin n → ℕ)
    (hpar : ∃ j : Fin n, (j.val < s.κ ∧ Even (α j)) ∨ (s.κ ≤ j.val ∧ Odd (α j))) :
    ∫ x, g x * s x * monomial α x = 0 := by
  obtain ⟨j, hj⟩ := hpar
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ g x * s x * monomial α x
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using s.n_pos)
  let me := (flipCoordLIE j).toHomeomorph.toMeasurableEquiv
  have hme : (me : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = flipCoord j :=
    funext (flipCoordLIE_apply j)
  have hcomp : ∫ x, f (flipCoord j x) = ∫ x, f x := by
    have hmp : MeasurePreserving me volume volume := by
      simpa [hme] using measurePreserving_flipCoord j
    simpa [hme] using hmp.integral_comp' f
  have hae : (fun x ↦ f (flipCoord j x)) =ᵐ[volume] fun x ↦ -f x := by
    filter_upwards [compl_mem_ae_iff.2
      (MeasureTheory.measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
      with x hx using mul_kernel_monomial_flipCoord s hg α hj (Set.mem_compl_singleton_iff.1 hx)
  have hneg : ∫ x, f (flipCoord j x) = -(∫ x, f x) := by rw [integral_congr_ae hae, integral_neg]
  change ∫ x, f x = 0; linarith

/-- Parity vanishing of the punctured-hole trapezoidal rule `T_h^0[g · s · x^α]` when `g` is
radially symmetric and `α` violates the kernel parity condition in at least one coordinate. -/
theorem puncturedTrapezoidal_mul_kernel_monomial_eq_zero_of_parity {n : ℕ}
    (s : WeaklySingularKernel n) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsRadiallySymmetric g) (α : Fin n → ℕ) (h : ℝ)
    (hpar : ∃ j : Fin n, (j.val < s.κ ∧ Even (α j)) ∨ (s.κ ≤ j.val ∧ Odd (α j))) :
    puncturedTrapezoidal h (fun x ↦ g x * s x * monomial α x) = 0 := by
  by_cases hh : h = 0
  · subst hh; rw [puncturedTrapezoidal_def, zero_pow s.n_pos.ne', zero_mul]
  · obtain ⟨j, hj⟩ := hpar
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ g x * s x * monomial α x
    let e : {β : Fin n → ℤ // β ≠ 0} ≃ {β : Fin n → ℤ // β ≠ 0} :=
      { toFun := fun β ↦ ⟨flipInt j β.1, fun h0 ↦ β.2 ((flipInt_eq_zero_iff j β.1).1 h0)⟩
        invFun := fun β ↦ ⟨flipInt j β.1, fun h0 ↦ β.2 ((flipInt_eq_zero_iff j β.1).1 h0)⟩
        left_inv := fun β ↦ Subtype.ext (flipInt_involutive j β.1)
        right_inv := fun β ↦ Subtype.ext (flipInt_involutive j β.1) }
    have htsum : (∑' β : {β : Fin n → ℤ // β ≠ 0}, f (h • EuclideanSpace.intPoint β.1)) =
        ∑' β : {β : Fin n → ℤ // β ≠ 0}, -(f (h • EuclideanSpace.intPoint β.1)) := by
      rw [← e.tsum_eq (fun β : {β : Fin n → ℤ // β ≠ 0} ↦ f (h • EuclideanSpace.intPoint β.1))]
      refine tsum_congr fun β ↦ ?_
      change f (h • EuclideanSpace.intPoint (flipInt j β.1)) = -f (h • EuclideanSpace.intPoint β.1)
      rw [smul_intPoint_flipInt]
      exact mul_kernel_monomial_flipCoord s hg α hj (smul_ne_zero hh (by simp [β.2]))
    rw [tsum_neg] at htsum
    have hsum0 : (∑' β : {β : Fin n → ℤ // β ≠ 0}, f (h • EuclideanSpace.intPoint β.1)) = 0 := by
      linarith
    rw [puncturedTrapezoidal_def]; change h ^ n * _ = 0; rw [hsum0, mul_zero]

/-- Smoothness of the inner cutoff `1 - radialCutoff n`. -/
theorem contDiff_one_sub_radialCutoff (n : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 - radialCutoff n x) :=
  contDiff_const.sub (contDiff_radialCutoff n)

/-- Radial symmetry of `1 - radialCutoff n`. -/
theorem isRadiallySymmetric_one_sub_radialCutoff (n : ℕ) :
    IsRadiallySymmetric (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 - radialCutoff n x) :=
  (isRadiallySymmetric_iff _).2 fun x y hxy ↦ by
    simp [(isRadiallySymmetric_iff _).1 (isRadiallySymmetric_radialCutoff n) x y hxy]

private lemma one_sub_radialCutoff_eventuallyEq_one (n : ℕ) :
    (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 - radialCutoff n x) =ᶠ[𝓝 0] fun _ ↦ (1 : ℝ) := by
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin n)) := Metric.ball_mem_nhds 0 (by norm_num)
  filter_upwards [hball] with y hy
  rw [radialCutoff_eq_zero_of_norm_le
    (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)), sub_zero]

/-- All positive-order partial derivatives of `1 - radialCutoff n` vanish at the origin. -/
theorem multiPartialDeriv_one_sub_radialCutoff_eq_zero {n : ℕ} (α : Fin n → ℕ)
    (hα : 1 ≤ ∑ i : Fin n, α i) :
    multiPartialDeriv α (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 - radialCutoff n x) 0 = 0 := by
  have hne : multiIndexWord α ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, length_multiIndexWord]; exact hα
  rw [multiPartialDeriv_def,
    ((one_sub_radialCutoff_eventuallyEq_one n).coordinateDeriv (multiIndexWord α)).eq_of_nhds,
    TauCeti.coordinateDeriv_const (1 : ℝ) hne, Pi.zero_apply]

/-- Parity vanishing of the quadrature limit constant `c(α)` when `α` violates the kernel
parity condition in at least one coordinate. -/
theorem quadratureConst_eq_zero_of_parity {n : ℕ} (s : WeaklySingularKernel n) (α : Fin n → ℕ)
    (hpar : ∃ j : Fin n, (j.val < s.κ ∧ Even (α j)) ∨ (s.κ ≤ j.val ∧ Odd (α j))) :
    quadratureConst s α = 0 := by
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 1 - radialCutoff n x
  let N : ℕ := Nat.floor (max (((0 : ℕ) : ℝ) + 1 + s.δ + (∑ i : Fin n, α i : ℕ)) (n : ℝ)) + 1
  have hN : max (((0 : ℕ) : ℝ) + 1 + s.δ + (∑ i : Fin n, α i : ℕ)) (n : ℝ) < N := by
    simp only [N, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  obtain ⟨C, hCpos, hC⟩ := secondMainTheorem_compact (N := N) (p := 0)
    ((contDiff_one_sub_radialCutoff n).of_le (by simp))
    (hasCompactSupport_one_sub_radialCutoff n) s α hN (fun β h1 h0 ↦ by omega)
  have hint0 := integral_mul_kernel_monomial_eq_zero_of_parity s
    (isRadiallySymmetric_one_sub_radialCutoff n) α hpar
  have htrap0 : ∀ h : ℝ, puncturedTrapezoidal h (fun x ↦ g₀ x * s x * monomial α x) = 0 :=
    fun h ↦ puncturedTrapezoidal_mul_kernel_monomial_eq_zero_of_parity s
      (isRadiallySymmetric_one_sub_radialCutoff n) α h hpar
  have hg0 : (1 : ℝ) - radialCutoff n 0 = 1 := by simp [radialCutoff_zero]
  have hbd : ∀ h : ℝ, 0 < h → |quadratureConst s α| ≤ C * h := fun h hh ↦ by
    have h1 := hC h hh
    change |(∫ x, g₀ x * s x * monomial α x) -
        puncturedTrapezoidal h (fun x ↦ g₀ x * s x * monomial α x) -
        (1 - radialCutoff n 0) * h ^ ((∑ i : Fin n, α i : ℕ) + s.δ) * quadratureConst s α| ≤
      C * h ^ (((0 : ℕ) : ℝ) + 1 + s.δ + (∑ i : Fin n, α i : ℕ)) at h1
    rw [hint0, htrap0 h, hg0, sub_zero, zero_sub, one_mul, abs_neg, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hh.le _)] at h1
    have hsplit : h ^ (((0 : ℕ) : ℝ) + 1 + s.δ + (∑ i : Fin n, α i : ℕ)) =
        h ^ ((∑ i : Fin n, α i : ℕ) + s.δ) * h := by
      calc h ^ (((0 : ℕ) : ℝ) + 1 + s.δ + (∑ i : Fin n, α i : ℕ))
          = h ^ (((∑ i : Fin n, α i : ℕ) + s.δ) + 1) := by congr 1; ring
        _ = h ^ ((∑ i : Fin n, α i : ℕ) + s.δ) * h ^ (1 : ℝ) := Real.rpow_add hh _ _
        _ = h ^ ((∑ i : Fin n, α i : ℕ) + s.δ) * h := by rw [Real.rpow_one]
    rw [hsplit] at h1
    exact le_of_mul_le_mul_left (by linarith : h ^ ((∑ i : Fin n, α i : ℕ) + s.δ) *
      |quadratureConst s α| ≤ h ^ ((∑ i : Fin n, α i : ℕ) + s.δ) * (C * h))
      (Real.rpow_pos_of_pos hh _)
  by_contra hne; have habs : 0 < |quadratureConst s α| := abs_pos.2 hne
  have h1 := hbd (|quadratureConst s α| / (2 * C)) (by positivity)
  have h2 : C * (|quadratureConst s α| / (2 * C)) = |quadratureConst s α| / 2 := by
    field_simp [hCpos.ne']
  linarith

/-- Parity vanishing of the sign-orbit sum `∑_{β ∈ G_η} sgn(∏_{j<κ} β_j) (h β)^α` when `α`
violates the parity condition in at least one coordinate. -/
theorem sum_signOrbit_oddParitySign_monomial_eq_zero_of_parity {n κ p : ℕ}
    (α : Fin n → ℕ) (η : nonnegGrid n κ p) (h : ℝ)
    (hpar : ∃ j : Fin n, (j.val < κ ∧ Even (α j)) ∨ (κ ≤ j.val ∧ Odd (α j))) :
    ∑ β ∈ signOrbit η.1, oddParitySign κ β * monomial α (h • EuclideanSpace.intPoint β) = 0 := by
  obtain ⟨j, hj⟩ := hpar
  let term : (Fin n → ℤ) → ℝ :=
    fun β ↦ oddParitySign κ β * monomial α (h • EuclideanSpace.intPoint β)
  have hterm : ∀ β ∈ signOrbit η.1, term (flipInt j β) = -term β := fun β _ ↦ by
    simp only [term, oddParitySign_flipInt, smul_intPoint_flipInt, monomial_flipCoord]
    rcases hj with ⟨hjk, hev⟩ | ⟨hjk, hodd⟩
    · simp [hjk, Even.neg_one_pow hev]
    · simp [not_lt.2 hjk, Odd.neg_one_pow hodd]
  have hsum_eq : ∑ β ∈ signOrbit η.1, term β = ∑ β ∈ signOrbit η.1, term (flipInt j β) :=
    Finset.sum_bij (fun β _ ↦ flipInt j β) (fun β hβ ↦ mem_signOrbit_flipInt j hβ)
      (fun _ _ _ _ hab ↦ by simpa [flipInt_involutive] using congrArg (flipInt j) hab)
      (fun β hβ ↦ ⟨flipInt j β, mem_signOrbit_flipInt j hβ, flipInt_involutive j β⟩)
      (fun β _ ↦ by simp [term, flipInt_involutive])
  have hsum_neg : ∑ β ∈ signOrbit η.1, term (flipInt j β) = -(∑ β ∈ signOrbit η.1, term β) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  change ∑ β ∈ signOrbit η.1, term β = 0; linarith

/-- Unique representation of every multi-index `α` with `|α|₁ ≤ 2p - κ + 1` matching the kernel
parity pattern (`α_j` odd for `j < κ` and even for `j ≥ κ`) as `shiftedExponent s.κ ξ.1` for a
unique `ξ ∈ nonnegGrid n s.κ p`. -/
theorem exists_nonnegGrid_shiftedExponent_of_parity {n p : ℕ} (s : WeaklySingularKernel n)
    (hκp : s.κ ≤ 2 * p) (α : Fin n → ℕ) (hα_deg : l1Norm α ≤ 2 * p - s.κ + 1)
    (hα_odd : ∀ j : Fin n, j.val < s.κ → Odd (α j))
    (hα_even : ∀ j : Fin n, s.κ ≤ j.val → Even (α j)) :
    ∃! ξ : nonnegGrid n s.κ p, shiftedExponent s.κ ξ.1 = α := by
  let ξ₀ : Fin n → ℕ := fun j ↦ if j.val < s.κ then (α j + 1) / 2 else α j / 2
  have hshift : shiftedExponent s.κ ξ₀ = α := by
    ext j; by_cases hj : j.val < s.κ
    · obtain ⟨k, hk⟩ := hα_odd j hj; simp [shiftedExponent_apply, ξ₀, hj]; omega
    · obtain ⟨k, hk⟩ := hα_even j (not_lt.1 hj); simp [shiftedExponent_apply, ξ₀, hj]; omega
  have hpos : ∀ j : Fin n, j.val < s.κ → 0 < ξ₀ j := fun j hj ↦ by
    obtain ⟨k, hk⟩ := hα_odd j hj; simp [ξ₀, hj]; omega
  have hsum2 : l1Norm α + ∑ l : Fin n, (if l.val < s.κ then 1 else 0) = 2 * l1Norm ξ₀ := by
    rw [← hshift, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : l.val < s.κ
    · have := hpos l hl; simp [shiftedExponent_apply, hl]; omega
    · simp [shiftedExponent_apply, hl]
  rw [sum_ite_lt_kappa s.hκ] at hsum2
  refine ⟨⟨ξ₀, mem_nonnegGrid.mpr ⟨by omega, hpos⟩⟩, hshift,
    fun η hη ↦ Subtype.ext (funext fun j ↦ ?_)⟩
  have hj := congrFun hη j
  by_cases hjk : j.val < s.κ
  · have := (mem_nonnegGrid.mp η.2).2 j hjk
    simp only [shiftedExponent_apply, hjk, ↓reduceIte] at hj; simp [ξ₀, hjk]; omega
  · simp only [shiftedExponent_apply, hjk, ↓reduceIte] at hj; simp [ξ₀, hjk]; omega

end ShiftedExponentsAndParity

section ModifiedTrapezoidalSystem

/-- Full-grid signed correction weight `sgn(∏_{j<κ} β_j) w_{|β|}` on `fullGrid n κ p`. -/
def fullWeight {n κ p : ℕ} (w : nonnegGrid n κ p → ℝ) (β : fullGrid n κ p) : ℝ :=
  oddParitySign κ β.1 * w ⟨fun l ↦ (β.1 l).natAbs, by
    rw [mem_nonnegGrid]; have hβ := mem_fullGrid.mp β.2
    exact ⟨hβ.1, fun i hi ↦ Int.natAbs_pos.mpr (hβ.2 i hi)⟩⟩

theorem fullWeight_def {n κ p : ℕ} (w : nonnegGrid n κ p → ℝ) :
    fullWeight w = fun β : fullGrid n κ p ↦
      oddParitySign κ β.1 * w ⟨fun l ↦ (β.1 l).natAbs, by
        rw [mem_nonnegGrid]; have hβ := mem_fullGrid.mp β.2
        exact ⟨hβ.1, fun i hi ↦ Int.natAbs_pos.mpr (hβ.2 i hi)⟩⟩ := by rfl

@[simp]
theorem fullWeight_apply {n κ p : ℕ} (w : nonnegGrid n κ p → ℝ) (β : fullGrid n κ p) :
    fullWeight w β = oddParitySign κ β.1 * w ⟨fun l ↦ (β.1 l).natAbs, by
      rw [mem_nonnegGrid]; have hβ := mem_fullGrid.mp β.2
      exact ⟨hβ.1, fun i hi ↦ Int.natAbs_pos.mpr (hβ.2 i hi)⟩⟩ := by rfl

/-- Singularity correction term `A_h^p[φ]` around the origin for the modified trapezoidal rule. -/
def correctionTerm {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (w : nonnegGrid n s.κ p → ℝ) (h : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  h ^ s.δ * ∑ η : nonnegGrid n s.κ p, w η *
    ∑ β ∈ signOrbit η.1, oddParitySign s.κ β * φ (h • EuclideanSpace.intPoint β)

theorem correctionTerm_def {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (w : nonnegGrid n s.κ p → ℝ) (h : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    correctionTerm s p w h φ = h ^ s.δ * ∑ η : nonnegGrid n s.κ p, w η *
      ∑ β ∈ signOrbit η.1, oddParitySign s.κ β * φ (h • EuclideanSpace.intPoint β) := by rfl

/-- Equivalence between `correctionTerm` summed over sign orbits and over the full grid
`fullGrid n s.κ p`. -/
theorem correctionTerm_eq_sum_fullGrid {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (w : nonnegGrid n s.κ p → ℝ) (h : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    correctionTerm s p w h φ =
      h ^ s.δ *
        ∑ β : fullGrid n s.κ p, fullWeight w β * φ (h • EuclideanSpace.intPoint β.1) := by
  classical
  rw [correctionTerm_def]; congr 1
  let g : (Fin n → ℤ) → ℝ := fun β ↦
    if hmem : β ∈ fullGrid n s.κ p then
      fullWeight w ⟨β, hmem⟩ * φ (h • EuclideanSpace.intPoint β)
    else 0
  have hbi : ∑ β ∈ fullGrid n s.κ p, g β =
      ∑ η ∈ nonnegGrid n s.κ p, ∑ β ∈ signOrbit η, g β := by
    rw [fullGrid_eq_biUnion_signOrbit, Finset.sum_biUnion (pairwiseDisjoint_signOrbit n s.κ p)]
  have hfull :
      ∑ β : fullGrid n s.κ p, fullWeight w β * φ (h • EuclideanSpace.intPoint β.1) =
        ∑ β ∈ fullGrid n s.κ p, g β := by
    rw [← Finset.sum_coe_sort (fullGrid n s.κ p) g]
    refine Finset.sum_congr rfl fun β _ ↦ ?_; dsimp only [g]; rw [dite_eq_left β.2]
  rw [hfull, hbi, ← Finset.sum_coe_sort (nonnegGrid n s.κ p)]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hmem : β ∈ fullGrid n s.κ p := by
    rw [fullGrid_eq_biUnion_signOrbit]; exact Finset.mem_biUnion.2 ⟨η.1, η.2, hβ⟩
  have hsub : (⟨fun l ↦ (β l).natAbs, by
      rw [mem_nonnegGrid]; have hβf := mem_fullGrid.mp hmem
      exact ⟨hβf.1, fun i hi ↦ Int.natAbs_pos.mpr (hβf.2 i hi)⟩⟩ : nonnegGrid n s.κ p) = η :=
    Subtype.ext (funext (mem_signOrbit.1 hβ))
  dsimp only [g]; rw [dite_eq_left hmem, fullWeight_apply, hsub]; ring

/-- The modified trapezoidal rule `Q_h^p[φ · s] = T_h^0[φ · s] + A_h^p[φ]`. -/
def modifiedTrapezoidal {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (w : nonnegGrid n s.κ p → ℝ) (h : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  puncturedTrapezoidal h (fun x ↦ φ x * s x) + correctionTerm s p w h φ

theorem modifiedTrapezoidal_def {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (w : nonnegGrid n s.κ p → ℝ) (h : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    modifiedTrapezoidal s p w h φ =
      puncturedTrapezoidal h (fun x ↦ φ x * s x) + correctionTerm s p w h φ := by rfl

/-- Full-grid formulation of the modified trapezoidal rule. -/
theorem modifiedTrapezoidal_eq_sum_fullGrid {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (w : nonnegGrid n s.κ p → ℝ) (h : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    modifiedTrapezoidal s p w h φ =
      puncturedTrapezoidal h (fun x ↦ φ x * s x) +
        h ^ s.δ *
          ∑ β : fullGrid n s.κ p, fullWeight w β * φ (h • EuclideanSpace.intPoint β.1) := by
  rw [modifiedTrapezoidal_def, correctionTerm_eq_sum_fullGrid]

/-- Diagonal test-function matrix `G(h) = diag(g(h • η))` indexed by `nonnegGrid n κ p`. -/
def diagMatrixG (n κ p : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ) :
    Matrix (nonnegGrid n κ p) (nonnegGrid n κ p) ℝ :=
  Matrix.diagonal fun η ↦ g (h • natVec η.1)

theorem diagMatrixG_def (n κ p : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ) :
    diagMatrixG n κ p g h = Matrix.diagonal fun η ↦ g (h • natVec η.1) := by rfl

@[simp]
theorem diagMatrixG_apply_same (n κ p : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (η : nonnegGrid n κ p) :
    diagMatrixG n κ p g h η η = g (h • natVec η.1) := by simp [diagMatrixG_def]

@[simp]
theorem diagMatrixG_apply_ne (n κ p : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    {ξ η : nonnegGrid n κ p} (hne : ξ ≠ η) :
    diagMatrixG n κ p g h ξ η = 0 := by simp [diagMatrixG_def, Matrix.diagonal_apply_ne _ hne]

/-- For a radially symmetric function `g`, `g(h • β)` is constant on each sign orbit `G_η` and
equals `g(h • η)`. -/
theorem apply_smul_intPoint_eq_natVec_of_mem_signOrbit {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsRadiallySymmetric g) {η : Fin n → ℕ} {β : Fin n → ℤ} (hβ : β ∈ signOrbit η)
    (h : ℝ) : g (h • EuclideanSpace.intPoint β) = g (h • natVec η) := by
  refine (isRadiallySymmetric_iff g).1 hg _ _ ?_
  rw [norm_smul, norm_smul]; congr 1
  simp only [EuclideanSpace.norm_eq]; congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [EuclideanSpace.intPoint_apply, natVec_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  exact_mod_cast (by rw [← mem_signOrbit.1 hβ l, Int.natAbs_sq] : (β l) ^ 2 = ((η l : ℤ)) ^ 2)

/-- Right-hand side vector `c(h)` of the step-dependent linear system `K G(h) ω(h) = c(h)`. -/
def rhsVec {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ) : nonnegGrid n s.κ p → ℝ :=
  fun ξ ↦ (1 / h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ)) *
    ((∫ x, g x * s x * monomial (shiftedExponent s.κ ξ.1) x) -
      puncturedTrapezoidal h (fun x ↦ g x * s x * monomial (shiftedExponent s.κ ξ.1) x))

theorem rhsVec_def {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ) :
    rhsVec s p g h = fun ξ ↦
      (1 / h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ)) *
        ((∫ x, g x * s x * monomial (shiftedExponent s.κ ξ.1) x) -
          puncturedTrapezoidal h
            (fun x ↦ g x * s x * monomial (shiftedExponent s.κ ξ.1) x)) := by rfl

@[simp]
theorem rhsVec_apply {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ) (ξ : nonnegGrid n s.κ p) :
    rhsVec s p g h ξ = (1 / h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ)) *
      ((∫ x, g x * s x * monomial (shiftedExponent s.κ ξ.1) x) -
        puncturedTrapezoidal h
          (fun x ↦ g x * s x * monomial (shiftedExponent s.κ ξ.1) x)) := by rfl

/-- Limiting right-hand side vector `C` with entries `quadratureConst s (shiftedExponent s.κ ξ)`. -/
def limitRhsVec {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ) : nonnegGrid n s.κ p → ℝ :=
  fun ξ ↦ quadratureConst s (shiftedExponent s.κ ξ.1)

theorem limitRhsVec_def {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ) :
    limitRhsVec s p = fun ξ ↦ quadratureConst s (shiftedExponent s.κ ξ.1) := by rfl

@[simp]
theorem limitRhsVec_apply {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (ξ : nonnegGrid n s.κ p) :
    limitRhsVec s p ξ = quadratureConst s (shiftedExponent s.κ ξ.1) := by rfl

/-- Limiting correction weights `ω̄ = K⁻¹ C` independent of `h` and `g`. -/
def limitWeights {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ) : nonnegGrid n s.κ p → ℝ :=
  (coeffMatrix n s.κ p)⁻¹ *ᵥ limitRhsVec s p

theorem limitWeights_def {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ) :
    limitWeights s p = (coeffMatrix n s.κ p)⁻¹ *ᵥ limitRhsVec s p := by rfl

/-- The limiting weights satisfy `K *ᵥ ω̄ = C`. -/
theorem coeffMatrix_mulVec_limitWeights {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ) :
    coeffMatrix n s.κ p *ᵥ limitWeights s p = limitRhsVec s p := by
  have hdet : IsUnit (coeffMatrix n s.κ p).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_coeffMatrix n s.κ p s.hκ)
  rw [limitWeights_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Uniqueness of the limiting weights: `K *ᵥ w = C` if and only if `w = ω̄`. -/
theorem coeffMatrix_mulVec_eq_limitRhsVec_iff {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (w : nonnegGrid n s.κ p → ℝ) :
    coeffMatrix n s.κ p *ᵥ w = limitRhsVec s p ↔ w = limitWeights s p := by
  refine ⟨fun hw ↦ ?_, by rintro rfl; exact coeffMatrix_mulVec_limitWeights s p⟩
  have hdet : IsUnit (coeffMatrix n s.κ p).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_coeffMatrix n s.κ p s.hκ)
  rw [limitWeights_def, ← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- Step-dependent correction weights `ω(h) = G(h)⁻¹ K⁻¹ c(h)`. -/
def weightsAtStep {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ) : nonnegGrid n s.κ p → ℝ :=
  (diagMatrixG n s.κ p g h)⁻¹ *ᵥ ((coeffMatrix n s.κ p)⁻¹ *ᵥ rhsVec s p g h)

theorem weightsAtStep_def {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ) :
    weightsAtStep s p g h =
      (diagMatrixG n s.κ p g h)⁻¹ *ᵥ ((coeffMatrix n s.κ p)⁻¹ *ᵥ rhsVec s p g h) := by rfl

/-- Evaluation of `correctionTerm` on radially symmetric `g` times a shifted monomial. -/
theorem correctionTerm_shiftedExponent_eq {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsRadiallySymmetric g) {h : ℝ} (hh : 0 < h)
    (w : nonnegGrid n s.κ p → ℝ) (ξ : nonnegGrid n s.κ p) :
    correctionTerm s p w h (fun x ↦ g x * monomial (shiftedExponent s.κ ξ.1) x) =
      h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ) *
        ∑ η : nonnegGrid n s.κ p, coeffMatrix n s.κ p ξ η * g (h • natVec η.1) * w η := by
  rw [correctionTerm_def]
  have hinner : ∀ η ∈ (Finset.univ : Finset (nonnegGrid n s.κ p)),
      w η * ∑ β ∈ signOrbit η.1,
          oddParitySign s.κ β *
            (g (h • EuclideanSpace.intPoint β) *
              monomial (shiftedExponent s.κ ξ.1) (h • EuclideanSpace.intPoint β)) =
        h ^ (l1Norm (shiftedExponent s.κ ξ.1)) *
          (coeffMatrix n s.κ p ξ η * g (h • natVec η.1) * w η) := fun η _ ↦ by
    have hterm : ∀ β ∈ signOrbit η.1,
        oddParitySign s.κ β *
            (g (h • EuclideanSpace.intPoint β) *
              monomial (shiftedExponent s.κ ξ.1) (h • EuclideanSpace.intPoint β)) =
          g (h • natVec η.1) * h ^ (l1Norm (shiftedExponent s.κ ξ.1)) *
            (oddParitySign s.κ β * ∏ l : Fin n,
              (β l : ℝ) ^ (if l.val < s.κ then 2 * ξ.1 l - 1 else 2 * ξ.1 l)) := fun β hβ ↦ by
      rw [apply_smul_intPoint_eq_natVec_of_mem_signOrbit hg hβ h, monomial_smul,
        ← l1Norm_def, monomial_shiftedExponent_intPoint]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← coeffMatrix_apply]; ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← mul_assoc]; congr 1
  rw [← Real.rpow_natCast h (l1Norm (shiftedExponent s.κ ξ.1)), ← Real.rpow_add hh,
    cast_l1Norm_shiftedExponent ξ.2 s.hκ]
  congr 1; ring

/-- Equivalence between the matrix linear system `(K G(h)) ω = c(h)` and exactness of `Q_h^p` on
all shifted monomials `g(x) x^{2ξ - ∑_{j<κ} e_j}` for `ξ ∈ nonnegGrid n s.κ p`. -/
theorem matrixLinearSystem_iff_exact_monomials {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsRadiallySymmetric g) {h : ℝ} (hh : 0 < h)
    (w : nonnegGrid n s.κ p → ℝ) :
    (coeffMatrix n s.κ p * diagMatrixG n s.κ p g h) *ᵥ w = rhsVec s p g h ↔
      ∀ ξ : nonnegGrid n s.κ p,
        ∫ x, g x * s x * monomial (shiftedExponent s.κ ξ.1) x =
          modifiedTrapezoidal s p w h (fun x ↦ g x * monomial (shiftedExponent s.κ ξ.1) x) := by
  have hmul : ∀ ξ : nonnegGrid n s.κ p,
      ((coeffMatrix n s.κ p * diagMatrixG n s.κ p g h) *ᵥ w) ξ =
        ∑ η : nonnegGrid n s.κ p, coeffMatrix n s.κ p ξ η * g (h • natVec η.1) * w η := fun ξ ↦ by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun η _ ↦ by rw [diagMatrixG_def, Matrix.mul_diagonal]
  have hpt : ∀ ξ : nonnegGrid n s.κ p,
      puncturedTrapezoidal h (fun x ↦ g x * monomial (shiftedExponent s.κ ξ.1) x * s x) =
        puncturedTrapezoidal h (fun x ↦ g x * s x * monomial (shiftedExponent s.κ ξ.1) x) :=
    fun ξ ↦ by congr 1; funext x; ring
  constructor
  · intro hsys ξ; have hξ := congrFun hsys ξ; rw [hmul ξ, rhsVec_apply] at hξ
    have hpne : h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ) ≠ 0 :=
      (Real.rpow_pos_of_pos hh _).ne'
    have hprod_eq : h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ) *
        ∑ η : nonnegGrid n s.κ p, coeffMatrix n s.κ p ξ η * g (h • natVec η.1) * w η =
      (∫ x, g x * s x * monomial (shiftedExponent s.κ ξ.1) x) -
        puncturedTrapezoidal h (fun x ↦ g x * s x * monomial (shiftedExponent s.κ ξ.1) x) := by
      rw [hξ]; field_simp [hpne]
    rw [modifiedTrapezoidal_def, hpt ξ, correctionTerm_shiftedExponent_eq s p hg hh w ξ, hprod_eq]
    ring
  · intro hexact; ext ξ; have hξ := hexact ξ
    rw [modifiedTrapezoidal_def, hpt ξ, correctionTerm_shiftedExponent_eq s p hg hh w ξ] at hξ
    rw [hmul ξ, rhsVec_apply]
    have hpne : h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ) ≠ 0 :=
      (Real.rpow_pos_of_pos hh _).ne'
    have hsub :
        (∫ x, g x * s x * monomial (shiftedExponent s.κ ξ.1) x) -
            puncturedTrapezoidal h (fun x ↦ g x * s x * monomial (shiftedExponent s.κ ξ.1) x) =
          h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ) *
            ∑ η : nonnegGrid n s.κ p, coeffMatrix n s.κ p ξ η * g (h • natVec η.1) * w η := by
      linarith
    rw [hsub]; field_simp [hpne]

/-- Puncturing the origin does not change the Lebesgue integral of `φ * s` over `ℝⁿ`. -/
theorem setIntegral_compl_zero_mul_kernel {n : ℕ} (s : WeaklySingularKernel n)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))), φ x * s x) = ∫ x, φ x * s x := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using s.n_pos)
  have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    compl_mem_ae_iff.2 (MeasureTheory.measure_singleton 0)
  rw [Measure.restrict_eq_self_of_ae_mem hae]

end ModifiedTrapezoidalSystem

section TaylorAndDecayHelpers

/-- Difference of two `HasPolyDecayDeriv N` functions preserves `HasPolyDecayDeriv N`. -/
theorem hasPolyDecayDeriv_sub {n N : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : HasPolyDecayDeriv N f₁) (hf₂ : HasPolyDecayDeriv N f₂) :
    HasPolyDecayDeriv N (fun x ↦ f₁ x - f₂ x) where
  contDiff := hf₁.contDiff.sub hf₂.contDiff
  decay k m hm := by
    obtain ⟨B₁, _, hbd₁⟩ := hf₁.decay k m hm; obtain ⟨B₂, _, hbd₂⟩ := hf₂.decay k m hm
    refine ⟨B₁ + B₂, by positivity, fun x ↦ ?_⟩
    have hmN : (m : WithTop ℕ∞) ≤ N := by exact_mod_cast hm
    rw [show iteratedFDeriv ℝ m (fun y ↦ f₁ y - f₂ y) x =
        iteratedFDeriv ℝ m f₁ x - iteratedFDeriv ℝ m f₂ x from iteratedFDeriv_sub_apply
        ((hf₁.contDiff.of_le hmN).contDiffAt) ((hf₂.contDiff.of_le hmN).contDiffAt)]
    calc (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ m f₁ x - iteratedFDeriv ℝ m f₂ x‖
        ≤ (1 + ‖x‖) ^ k * (‖iteratedFDeriv ℝ m f₁ x‖ + ‖iteratedFDeriv ℝ m f₂ x‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ = (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ m f₁ x‖ +
            (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ m f₂ x‖ := by ring
      _ ≤ B₁ + B₂ := add_le_add (hbd₁ x) (hbd₂ x)

private lemma count_multiIndexWord_local {n : ℕ} (α : Fin n → ℕ) (j : Fin n) :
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
        rw [List.count_eq_zero]; intro hma; obtain ⟨b, hb, hab⟩ := List.mem_flatMap.1 hma
        exact hnodup.1 ((List.mem_replicate.1 hab).2 ▸ hb)
      simp [hzero]
    · have hne : a ≠ j := fun h ↦ hnodup.1 (h ▸ ht)
      rw [beq_false_of_ne hne, ite_eq_right Bool.false_ne_true, zero_add]; exact ih hnodup.2 ht

private lemma fderiv_monomial_single {n : ℕ} (γ : Fin n → ℕ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (monomial γ) x (EuclideanSpace.single j 1) =
      (γ j : ℝ) * monomial (Function.update γ j (γ j - 1)) x := by
  have hrest : ∀ y : EuclideanSpace ℝ (Fin n),
      monomial γ y = (∏ i ∈ Finset.univ.erase j, y i ^ γ i) * y j ^ γ j := fun y ↦ by
    rw [monomial_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_comm]
  have hline_fun : (fun t : ℝ ↦ monomial γ (x + t • EuclideanSpace.single j 1)) =
      fun t ↦ (∏ i ∈ Finset.univ.erase j, x i ^ γ i) * (x j + t) ^ γ j := by
    funext t; rw [hrest]
    have hprod : ∏ i ∈ Finset.univ.erase j,
        ((x + t • EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n)) i) ^ γ i =
        ∏ i ∈ Finset.univ.erase j, x i ^ γ i := Finset.prod_congr rfl fun i hi ↦
      by simp [PiLp.add_apply, PiLp.smul_apply, Finset.ne_of_mem_erase hi]
    rw [hprod]; simp [PiLp.add_apply, PiLp.smul_apply]
  have hline1 : HasDerivAt (fun t : ℝ ↦ monomial γ (x + t • EuclideanSpace.single j 1))
      (fderiv ℝ (monomial γ) x (EuclideanSpace.single j 1)) 0 :=
    (by simpa using ((contDiff_monomial γ).differentiable (by simp) x).hasFDerivAt :
      HasFDerivAt (monomial γ) (fderiv ℝ (monomial γ) x)
        (x + (0 : ℝ) • EuclideanSpace.single j 1)).comp_hasDerivAt 0
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j 1) |>.const_add x)
  have hline2 : HasDerivAt
      (fun t : ℝ ↦ (∏ i ∈ Finset.univ.erase j, x i ^ γ i) * (x j + t) ^ γ j)
      ((∏ i ∈ Finset.univ.erase j, x i ^ γ i) * ((γ j : ℝ) * x j ^ (γ j - 1))) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (x j)).pow (γ j)).const_mul
      (∏ i ∈ Finset.univ.erase j, x i ^ γ i)
  rw [hline_fun] at hline1; rw [hline1.unique hline2]
  by_cases hγj : γ j = 0
  · simp [hγj]
  · have hmon : monomial (Function.update γ j (γ j - 1)) x =
        x j ^ (γ j - 1) * ∏ i ∈ Finset.univ.erase j, x i ^ γ i := by
      rw [monomial_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
      congr 1; exact Finset.prod_congr rfl fun i hi ↦
        by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hmon]; ring

private lemma coordinateDeriv_monomial {n : ℕ} (w : List (Fin n)) (α : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.coordinateDeriv w (monomial α) x =
      (∏ i : Fin n, ((α i).descFactorial (w.count i) : ℝ)) *
        monomial (fun i ↦ α i - w.count i) x := by
  induction w generalizing x with
  | nil => simp [monomial_def]
  | cons j js ih =>
    rw [TauCeti.coordinateDeriv_cons, show TauCeti.coordinateDeriv js (monomial α) = fun y ↦
      (∏ i : Fin n, ((α i).descFactorial (js.count i) : ℝ)) *
        monomial (fun i ↦ α i - js.count i) y from funext ih]
    let Cjs : ℝ := ∏ i : Fin n, ((α i).descFactorial (js.count i) : ℝ)
    let γ : Fin n → ℕ := fun i ↦ α i - js.count i
    have hfd : fderiv ℝ (fun y ↦ Cjs * monomial γ y) x (EuclideanSpace.single j 1) =
        Cjs * ((γ j : ℝ) * monomial (Function.update γ j (γ j - 1)) x) := by
      have hf := ((contDiff_monomial γ).differentiable (by simp) x).hasFDerivAt.const_mul Cjs
      rw [hf.fderiv, smul_apply, smul_eq_mul, fderiv_monomial_single]
    have hupd : Function.update γ j (γ j - 1) = fun i ↦ α i - (j :: js).count i := by
      ext i; by_cases hij : i = j
      · subst hij; simp only [Function.update_self, List.count_cons_self, γ]; omega
      · simp [hij, Ne.symm hij, γ]
    have hcoeff : Cjs * (γ j : ℝ) =
        ∏ i : Fin n, ((α i).descFactorial ((j :: js).count i) : ℝ) := by
      have hsplit : Cjs = (∏ i ∈ Finset.univ.erase j, ((α i).descFactorial (js.count i) : ℝ)) *
          ((α j).descFactorial (js.count j) : ℝ) :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm.trans (mul_comm _ _)
      have hrest : ∏ i ∈ Finset.univ.erase j, ((α i).descFactorial (js.count i) : ℝ) =
          ∏ i ∈ Finset.univ.erase j, ((α i).descFactorial ((j :: js).count i) : ℝ) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [Ne.symm (Finset.ne_of_mem_erase hi)]
      have hfac : ((α j).descFactorial (js.count j) : ℝ) * (γ j : ℝ) =
          ((α j).descFactorial ((j :: js).count j) : ℝ) := by
        rw [List.count_cons_self, mul_comm]
        exact_mod_cast Nat.descFactorial_succ (α j) (js.count j)
      rw [hsplit, mul_assoc, hfac, hrest, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_comm]
    rw [hfd, hupd, ← mul_assoc, hcoeff]

private lemma multiPartialDeriv_monomial_zero {n : ℕ} (β α : Fin n → ℕ) :
    multiPartialDeriv β (monomial α) 0 =
      if α = β then ∏ i : Fin n, ((α i).factorial : ℝ) else 0 := by
  rw [multiPartialDeriv_def, coordinateDeriv_monomial]; simp only [count_multiIndexWord_local]
  by_cases h : α = β
  · subst h
    have hm : monomial (fun l ↦ α l - α l) (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
      simp [monomial_def]
    rw [ite_eq_left rfl, hm, mul_one]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [Nat.descFactorial_self]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, α i ≠ β i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.descFactorial_of_lt hlt]), zero_mul]
    · have hm : monomial (fun l ↦ α l - β l) 0 = 0 := by
        rw [monomial_def]; exact Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [Nat.sub_ne_zero_of_lt hgt])
      rw [hm, mul_zero]

/-- Multi-index Taylor coefficient `(α!)⁻¹ ∂^α φ(0)`. -/
def taylorCoeff {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (α : Fin n → ℕ) : ℝ :=
  (∏ i : Fin n, ((α i).factorial : ℝ))⁻¹ * multiPartialDeriv α φ 0

theorem taylorCoeff_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (α : Fin n → ℕ) :
    taylorCoeff φ α = (∏ i : Fin n, ((α i).factorial : ℝ))⁻¹ * multiPartialDeriv α φ 0 := by
  rfl

@[simp]
theorem taylorCoeff_zero {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    taylorCoeff φ 0 = φ 0 := by
  simp [taylorCoeff_def]

/-- Degree-`p'` multivariate Taylor polynomial of `φ` at the origin. -/
def taylorPoly {n : ℕ} (p' : ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ α : nonnegGrid n 0 p', taylorCoeff φ α.1 * monomial α.1 x

theorem taylorPoly_def {n : ℕ} (p' : ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    taylorPoly p' φ = fun x ↦ ∑ α : nonnegGrid n 0 p', taylorCoeff φ α.1 * monomial α.1 x := by
  rfl

@[simp]
theorem taylorPoly_apply {n : ℕ} (p' : ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly p' φ x = ∑ α : nonnegGrid n 0 p', taylorCoeff φ α.1 * monomial α.1 x := by rfl

/-- Cut-off Taylor polynomial regularity, remainder regularity, and vanishing of all derivatives of
orders `≤ p'` at the origin. -/
theorem taylorPoly_approx_properties {n N : ℕ} (p' : ℕ) (hp'N : p' + 1 ≤ N)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : HasPolyDecayDeriv N φ) :
    HasPolyDecayDeriv N (fun x ↦ taylorPoly p' φ x * (1 - radialCutoff n x)) ∧
      HasPolyDecayDeriv N (fun x ↦ φ x - taylorPoly p' φ x * (1 - radialCutoff n x)) ∧
      (∀ β : Fin n → ℕ, ∑ i : Fin n, β i ≤ p' →
        multiPartialDeriv β (fun x ↦ φ x - taylorPoly p' φ x * (1 - radialCutoff n x)) 0 = 0) := by
  let phiTilde : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ taylorPoly p' φ x * (1 - radialCutoff n x)
  have hP_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (taylorPoly p' φ) :=
    ContDiff.sum fun α _ ↦ contDiff_const.mul (contDiff_monomial α.1)
  have hphiTilde_dec : HasPolyDecayDeriv N phiTilde :=
    HasPolyDecayDeriv.of_contDiff_hasCompactSupport
      ((hP_cd.mul (contDiff_one_sub_radialCutoff n)).of_le (by simp))
      (hasCompactSupport_one_sub_radialCutoff n).mul_left
  refine ⟨hphiTilde_dec, hasPolyDecayDeriv_sub hφ hphiTilde_dec, fun β hβ ↦ ?_⟩
  have hev : (fun x ↦ φ x - phiTilde x) =ᶠ[𝓝 0] fun x ↦ φ x - taylorPoly p' φ x := by
    filter_upwards [one_sub_radialCutoff_eventuallyEq_one n] with y hy; simp [phiTilde, hy]
  rw [multiPartialDeriv_def, (hev.coordinateDeriv (multiIndexWord β)).eq_of_nhds]
  have hβN : (∑ i : Fin n, β i : WithTop ℕ∞) ≤ N :=
    by exact_mod_cast hβ.trans (Nat.le_trans (Nat.le_succ p') hp'N)
  have hlen : (multiIndexWord β).length = ∑ i, β i := length_multiIndexWord β
  rw [show (fun x ↦ φ x - taylorPoly p' φ x) = φ + (-taylorPoly p' φ) from
      funext fun _ ↦ sub_eq_add_neg _ _,
    TauCeti.coordinateDeriv_add (multiIndexWord β) (by simpa [hlen] using hφ.contDiff.of_le hβN)
      (by simpa [hlen, Pi.neg_def] using (hP_cd.of_le (by simp)).neg),
    TauCeti.coordinateDeriv_neg, Pi.add_apply, Pi.neg_apply,
    ← multiPartialDeriv_def, ← multiPartialDeriv_def]
  have hsum_fn : taylorPoly p' φ =
      ∑ α : nonnegGrid n 0 p', fun x ↦ taylorCoeff φ α.1 * monomial α.1 x := by
    ext x; simp [taylorPoly]
  have hP_deriv : multiPartialDeriv β (taylorPoly p' φ) 0 = multiPartialDeriv β φ 0 := by
    rw [multiPartialDeriv_def, hsum_fn, TauCeti.coordinateDeriv_sum (multiIndexWord β) fun α _ ↦
      ((contDiff_const.mul (contDiff_monomial α.1)).of_le (by simp)), Finset.sum_apply]
    have hterm : ∀ α : nonnegGrid n 0 p',
        TauCeti.coordinateDeriv (multiIndexWord β)
            (fun x ↦ taylorCoeff φ α.1 * monomial α.1 x) 0 =
          if α.1 = β then multiPartialDeriv β φ 0 else 0 := fun α ↦ by
      rw [show (fun x ↦ taylorCoeff φ α.1 * monomial α.1 x) =
          taylorCoeff φ α.1 • monomial α.1 from rfl,
        TauCeti.coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul, ← multiPartialDeriv_def,
        multiPartialDeriv_monomial_zero]
      by_cases hαβ : α.1 = β
      · have hne : (∏ i : Fin n, ((β i).factorial : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun i _ ↦ by positivity
        simp only [hαβ, ↓reduceIte, taylorCoeff]; field_simp [hne]
      · simp [hαβ]
    rw [Finset.sum_congr rfl fun α _ ↦ hterm α]
    have hβ_mem : β ∈ nonnegGrid n 0 p' :=
      mem_nonnegGrid.mpr
        ⟨by rw [l1Norm_def]; exact hβ, fun _ h0 ↦ False.elim (Nat.not_lt_zero _ h0)⟩
    rw [Finset.sum_eq_single (⟨β, hβ_mem⟩ : nonnegGrid n 0 p')]
    · simp
    · intro α _ hne; exact ite_eq_right fun h ↦ hne (Subtype.ext h)
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hP_deriv, add_neg_cancel]

end TaylorAndDecayHelpers

end Papers.arxiv_2208_09753

end
