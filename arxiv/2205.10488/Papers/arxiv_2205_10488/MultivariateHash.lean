module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andriyan Bilyk, Javad Doliskani, Zhiyong
   Gong, "Cryptanalysis of Three Quantum Money Schemes", arXiv:2205.10488,
   https://arxiv.org/abs/2205.10488. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10488.Preliminaries
public import Mathlib.LinearAlgebra.AffineSpace.Independent

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Section 4: Quantum Money From Multivariate Hash Functions

This module formalizes Section 4 (`main.tex:476-567`) of Bilyk, Doliskani, and Gong
(`arXiv:2205.10488`), cryptanalyzing Zhandry's quantum lightning / multivariate-hash quantum money
scheme (2017/2019):

* **Multivariate quadratic hash & NAMCR (`main.tex:478-488`)**: `IsUpperTriangular`, `quadHash`,
  `IsNonAffine`, and `IsNonAffineMultiCollision`.
* **Mini-bolts, phase states, and Fact 4.1 (`main.tex:498-507`)**: `fiberCount`, `miniBolt`,
  `phaseState`, `orthonormal_miniBolt`, `fact_span_miniBolt_eq_span_phaseState`, and
  `finrank_boltSpan_eq_pow_of_surjective`.
* **Cryptanalysis superposition identities (`main.tex:519-539`)**:
  - `sum_phaseState_orth_eq`: exact identity
    `∑_{r · y = 0} |φ_r⟩ = (2^(n-1) / 2^(m/2)) (√C₀ |⚡₀'⟩ + √C_y |⚡_y'⟩) = ... |ψ_y⟩`
    (correcting the omitted square roots in `equ:0-y-bolt`, `main.tex:525`).
  - `counterexample_eq_0_y_bolt_missing_sqrt`: explicit quadratic hash showing the unrooted
    `C₀ |⚡₀'⟩ + C_y |⚡_y'⟩` in `main.tex:525` is not proportional to `∑_{r · y = 0} |φ_r⟩` when
    `C₀ ≠ C_y`.
  - `hashEvalState_zeroOrYState` (`equ:0-y-bolt-1`), `measureProb_secondRegister_eq`, and
    `postMeasure_secondRegister_eq_miniBolt`.
* **Attack algorithm & uncomputation reduction (`main.tex:540-566`)**:
  `kernelSuperposition`, `entangledKernelPhaseState`, `attack_step4_exact_of_uncompute`,
  `attack_step4_approx_of_uncompute`, `attack_repeat_successProb`, and the unconditional
  non-degenerate witness `witness_balanced_quadHash_attack`.
-/

public section

namespace Papers.arxiv_2205_10488

open Matrix Finset Cslib.Quantum
open scoped BigOperators

/-! ### Multivariate quadratic hash functions and NAMCR (`main.tex:478-488`) -/

section QuadHashDefs

/-- An `m × m` matrix over `𝔽₂` is upper triangular (`main.tex:478`). -/
def IsUpperTriangular {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) : Prop :=
  ∀ i j : Fin m, j < i → A i j = 0

/-- The multivariate quadratic hash function `f_𝒜(x) = (xᵀ A₁ x, …, xᵀ Aₙ x)`
(`main.tex:479-484`). -/
def quadHash {m n : ℕ} (A : Fin n → Matrix (Fin m) (Fin m) (ZMod 2))
    (x : Fin m → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ f2Dot x ((A i).mulVec x)

/-- A family of `k + 1` points in `𝔽₂ᵐ` is non-affine when they are affinely independent
(i.e. span a `k`-dimensional affine subspace, `main.tex:487`). -/
def IsNonAffine {m k : ℕ} (pts : Fin (k + 1) → (Fin m → ZMod 2)) : Prop :=
  AffineIndependent (ZMod 2) pts

/-- A `(k + 1)`-non-affine multi-collision for `f : 𝔽₂ᵐ → 𝔽₂ⁿ` (`main.tex:487`). -/
def IsNonAffineMultiCollision {m n k : ℕ}
    (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (pts : Fin (k + 1) → (Fin m → ZMod 2)) : Prop :=
  IsNonAffine pts ∧ ∀ i j : Fin (k + 1), f (pts i) = f (pts j)

end QuadHashDefs

/-! ### Mini-bolts, phase states, and Fact 4.1 (`main.tex:498-507`) -/

section MiniBoltsAndPhaseStates

variable {m n : ℕ}

/-- Fiber size `C_y = #{ x ∈ 𝔽₂ᵐ : f(x) = y }` (`main.tex:521`). -/
def fiberCount (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (y : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun x ↦ f x = y).card

/-- Normalized mini-bolt state `|⚡_y'⟩ = C_y^{-1/2} ∑_{f(x) = y} |x⟩` (`main.tex:499, 520`).
For `C_y = 0` this totalizes to `0`; all theorems guard `0 < fiberCount f y`. -/
noncomputable def miniBolt (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (y : Fin n → ZMod 2) : EuclideanSpace ℂ (Fin m → ZMod 2) :=
  WithLp.toLp 2 fun x ↦
    if f x = y then (((Real.sqrt (fiberCount f y : ℝ))⁻¹ : ℝ) : ℂ) else 0

theorem miniBolt_ofLp (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (y : Fin n → ZMod 2) (x : Fin m → ZMod 2) :
    (miniBolt f y).ofLp x =
      if f x = y then (((Real.sqrt (fiberCount f y : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
  simp [miniBolt]

/-- A mini-bolt `|⚡_y'⟩` is a unit vector whenever `C_y > 0`. -/
theorem norm_miniBolt (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)) {y : Fin n → ZMod 2}
    (hy : 0 < fiberCount f y) : ‖miniBolt f y‖ = 1 := by
  have hpos : (0 : ℝ) < (fiberCount f y : ℝ) := Nat.cast_pos.mpr hy
  have hsq : ‖miniBolt f y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Fin m → ZMod 2,
        ‖(miniBolt f y).ofLp x‖ ^ 2 = if f x = y then (fiberCount f y : ℝ)⁻¹ else 0 := fun x ↦ by
      rw [miniBolt_ofLp]
      by_cases hfx : f x = y
      · simp [hfx, Complex.norm_real, inv_pow, Real.sq_sqrt hpos.le]
      · simp [hfx]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← fiberCount,
      mul_inv_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (miniBolt f y)]

/-- Mini-bolts for distinct serial numbers are orthogonal (`main.tex:502`). -/
theorem inner_miniBolt_eq_zero_of_ne (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    {y₁ y₂ : Fin n → ZMod 2} (hne : y₁ ≠ y₂) :
    inner ℂ (miniBolt f y₁) (miniBolt f y₂) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases h1 : f x = y₁
  · rw [Pi.star_apply, miniBolt_ofLp, miniBolt_ofLp]
    simp [h1, hne]
  · rw [Pi.star_apply, miniBolt_ofLp, miniBolt_ofLp]
    simp [h1]

/-- Nonempty mini-bolts form an orthonormal family (`main.tex:502`). -/
theorem orthonormal_miniBolt (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)) :
    Orthonormal ℂ (fun y : { z : Fin n → ZMod 2 // 0 < fiberCount f z } ↦ miniBolt f y.1) := by
  rw [orthonormal_iff_ite]
  intro y₁ y₂
  by_cases h : y₁ = y₂
  · subst h
    rw [inner_self_eq_norm_sq_to_K, norm_miniBolt f y₁.2]
    simp
  · have hne : y₁.1 ≠ y₂.1 := fun hval ↦ h (Subtype.ext hval)
    simp [h, inner_miniBolt_eq_zero_of_ne f hne]

/-- Phase state `|φ_r⟩ = 2^{-m/2} ∑_{x ∈ 𝔽₂ᵐ} (-1)^{r · f(x)} |x⟩` (`main.tex:505`). -/
noncomputable def phaseState (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (r : Fin n → ZMod 2) : EuclideanSpace ℂ (Fin m → ZMod 2) :=
  WithLp.toLp 2 fun x ↦
    (((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℝ) : ℂ) * f2Sign (f2Dot r (f x))

theorem phaseState_ofLp (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (r : Fin n → ZMod 2) (x : Fin m → ZMod 2) :
    (phaseState f r).ofLp x =
      (((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℝ) : ℂ) * f2Sign (f2Dot r (f x)) := by
  simp [phaseState]

/-- Every phase state `|φ_r⟩` is a unit vector. -/
theorem norm_phaseState (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (r : Fin n → ZMod 2) :
    ‖phaseState f r‖ = 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hsq : ‖phaseState f r‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Fin m → ZMod 2, ‖(phaseState f r).ofLp x‖ ^ 2 = ((2 : ℝ) ^ m)⁻¹ := fun x ↦ by
      rw [phaseState_ofLp, norm_mul, norm_f2Sign, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt hpos.le]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_inv_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (phaseState f r)]

/-- Expansion of `|φ_r⟩` in the mini-bolt basis. -/
theorem phaseState_eq_sum_miniBolt (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (r : Fin n → ZMod 2) :
    phaseState f r =
      ∑ z : Fin n → ZMod 2,
        ((((Real.sqrt ((2 : ℝ) ^ m))⁻¹ * Real.sqrt (fiberCount f z : ℝ) : ℝ) : ℂ) *
          f2Sign (f2Dot r z)) • miniBolt f z := by
  ext x
  simp only [phaseState_ofLp, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, miniBolt_ofLp]
  rw [Finset.sum_eq_single (f x)]
  · simp only [↓reduceIte]
    have hpos : (0 : ℝ) < (fiberCount f (f x) : ℝ) := by
      have hmem : x ∈ Finset.univ.filter (fun u ↦ f u = f x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hmem⟩)
    have hsq : Real.sqrt (fiberCount f (f x) : ℝ) * (Real.sqrt (fiberCount f (f x) : ℝ))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne'
    have hsqC : ((Real.sqrt (fiberCount f (f x) : ℝ) : ℝ) : ℂ) *
        (((Real.sqrt (fiberCount f (f x) : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast hsq
    calc
      (((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℝ) : ℂ) * f2Sign (f2Dot r (f x))
        = (((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℝ) : ℂ) * f2Sign (f2Dot r (f x)) * 1 := (mul_one _).symm
      _ = (((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℝ) : ℂ) * f2Sign (f2Dot r (f x)) *
            (((Real.sqrt (fiberCount f (f x) : ℝ) : ℝ) : ℂ) *
              (((Real.sqrt (fiberCount f (f x) : ℝ))⁻¹ : ℝ) : ℂ)) := by rw [hsqC]
      _ = ((((Real.sqrt ((2 : ℝ) ^ m))⁻¹ * Real.sqrt (fiberCount f (f x) : ℝ) : ℝ) : ℂ) *
            f2Sign (f2Dot r (f x))) *
            (((Real.sqrt (fiberCount f (f x) : ℝ))⁻¹ : ℝ) : ℂ) := by
          push_cast; ring
  · intro z _ hz
    simp [Ne.symm hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Inverse Walsh–Hadamard expansion expressing each mini-bolt as a sum of phase states. -/
theorem sum_f2Sign_phaseState_eq (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (z : Fin n → ZMod 2) :
    ∑ r : Fin n → ZMod 2, f2Sign (f2Dot r z) • phaseState f r =
      ((((2 : ℝ) ^ n * Real.sqrt (fiberCount f z : ℝ) / Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ)) •
        miniBolt f z := by
  ext x
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    phaseState_ofLp, miniBolt_ofLp]
  have hfac :
      ∑ r : Fin n → ZMod 2,
        f2Sign (f2Dot r z) * ((((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℝ) : ℂ) * f2Sign (f2Dot r (f x))) =
      (((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℝ) : ℂ) *
        ∑ r : Fin n → ZMod 2, f2Sign (f2Dot r (f x + z)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [f2Dot_add_right, f2Sign_add]
    ring
  rw [hfac, sum_f2Sign_univ]
  have hiff : f x + z = 0 ↔ f x = z := zmod2_add_eq_zero_iff (f x) z
  by_cases hfx : f x = z
  · have hpos : (0 : ℝ) < (fiberCount f z : ℝ) := by
      have hmem : x ∈ Finset.univ.filter (fun u ↦ f u = z) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hmem⟩)
    have hsqC : ((Real.sqrt (fiberCount f z : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt (fiberCount f z : ℝ) : ℂ)⁻¹) = 1 := by
      exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne'
    have hfz0 : f x + z = 0 := hiff.mpr hfx
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hfz0 hc, ite_eq_left_iff.mpr fun hc ↦ absurd hfx hc]
    push_cast
    calc
      ((Real.sqrt ((2 : ℝ) ^ m) : ℂ)⁻¹) * (2 : ℂ) ^ n
        = ((2 : ℂ) ^ n / (Real.sqrt ((2 : ℝ) ^ m) : ℂ)) * 1 := by ring
      _ = ((2 : ℂ) ^ n / (Real.sqrt ((2 : ℝ) ^ m) : ℂ)) *
            ((Real.sqrt (fiberCount f z : ℝ) : ℂ) *
              ((Real.sqrt (fiberCount f z : ℝ) : ℂ)⁻¹)) := by rw [hsqC]
      _ = (2 : ℂ) ^ n * (Real.sqrt (fiberCount f z : ℝ) : ℂ) / (Real.sqrt ((2 : ℝ) ^ m) : ℂ) *
            ((Real.sqrt (fiberCount f z : ℝ) : ℂ)⁻¹) := by ring
  · have hne0 : f x + z ≠ 0 := fun h ↦ hfx (hiff.mp h)
    simp [hfx, hne0]

/-- **Fact 4.1 (`main.tex:503-507`, Zhandry 2017)**: the mini-bolt states `{ |⚡_z'⟩ : C_z > 0 }`
and the phase states `{ |φ_r⟩ : r ∈ 𝔽₂ⁿ }` span the exact same subspace `B ⊆ ℂ^(𝔽₂ᵐ)`. -/
theorem fact_span_miniBolt_eq_span_phaseState (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)) :
    Submodule.span ℂ { v | ∃ z : Fin n → ZMod 2, 0 < fiberCount f z ∧ v = miniBolt f z } =
      Submodule.span ℂ (Set.range (phaseState f)) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro v ⟨z, hz, rfl⟩
    have hsum := sum_f2Sign_phaseState_eq f z
    have hcoef_ne :
        ((((2 : ℝ) ^ n * Real.sqrt (fiberCount f z : ℝ) /
          Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ)) ≠ 0 := by
      have hpos : 0 < (2 : ℝ) ^ n * Real.sqrt (fiberCount f z : ℝ) / Real.sqrt ((2 : ℝ) ^ m) := by
        have hzR : (0 : ℝ) < (fiberCount f z : ℝ) := Nat.cast_pos.mpr hz
        positivity
      exact_mod_cast hpos.ne'
    have hmem_sum :
        (∑ r : Fin n → ZMod 2, f2Sign (f2Dot r z) • phaseState f r) ∈
          Submodule.span ℂ (Set.range (phaseState f)) :=
      Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    rw [hsum] at hmem_sum
    have hscaled := Submodule.smul_mem _
      ((((2 : ℝ) ^ n * Real.sqrt (fiberCount f z : ℝ) / Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ))⁻¹
      hmem_sum
    rw [smul_smul, inv_mul_cancel₀ hcoef_ne, one_smul] at hscaled
    exact hscaled
  · rw [Submodule.span_le]
    rintro v ⟨r, rfl⟩
    rw [phaseState_eq_sum_miniBolt]
    refine Submodule.sum_mem _ fun z _ ↦ ?_
    by_cases hz : 0 < fiberCount f z
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, hz, rfl⟩)
    · have hz0 : fiberCount f z = 0 := Nat.eq_zero_of_not_pos hz
      simp [hz0]

/-- When `f` is surjective, the bolt subspace `B` has dimension `2^n` (`main.tex:502`). -/
theorem finrank_boltSpan_eq_pow_of_surjective (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (hsurj : Function.Surjective f) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (phaseState f))) = 2 ^ n := by
  have hpos : ∀ z : Fin n → ZMod 2, 0 < fiberCount f z := fun z ↦ by
    obtain ⟨x, hx⟩ := hsurj z
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hspan : Submodule.span ℂ (Set.range (miniBolt f)) =
      Submodule.span ℂ (Set.range (phaseState f)) := by
    rw [← fact_span_miniBolt_eq_span_phaseState]
    congr 1
    ext v
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨z, hpos z, rfl⟩
    · rintro ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
  have horth : Orthonormal ℂ (miniBolt f) := by
    rw [orthonormal_iff_ite]
    intro z₁ z₂
    by_cases h : z₁ = z₂
    · subst h
      rw [inner_self_eq_norm_sq_to_K, norm_miniBolt f (hpos z₁)]
      simp
    · simp [h, inner_miniBolt_eq_zero_of_ne f h]
  rw [← hspan, finrank_span_eq_card horth.linearIndependent]
  simp [Fintype.card_pi, ZMod.card]

/-- Inner product of two phase states in terms of fiber counts. -/
theorem inner_phaseState (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (r₁ r₂ : Fin n → ZMod 2) :
    inner ℂ (phaseState f r₁) (phaseState f r₂) =
      (((2 : ℝ) ^ m)⁻¹ : ℂ) *
        ∑ z : Fin n → ZMod 2, (fiberCount f z : ℂ) * f2Sign (f2Dot (r₁ + r₂) z) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hsq :
      ((((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℝ) : ℂ)) = (((2 : ℝ) ^ m)⁻¹ : ℂ) := by
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos]
    push_cast
    rfl
  have hstep :
      ∑ x : Fin m → ZMod 2, (phaseState f r₂).ofLp x * star ((phaseState f r₁).ofLp x) =
        (((2 : ℝ) ^ m)⁻¹ : ℂ) * ∑ x : Fin m → ZMod 2, f2Sign (f2Dot (r₁ + r₂) (f x)) := by
    rw [← hsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [phaseState_ofLp, phaseState_ofLp, star_mul, star_f2Sign, Complex.star_def,
      Complex.conj_ofReal, f2Dot_add_left, f2Sign_add]
    ring
  change ∑ x : Fin m → ZMod 2, (phaseState f r₂).ofLp x * star ((phaseState f r₁).ofLp x) = _
  rw [hstep]
  congr 1
  have hpart :
      ∑ x : Fin m → ZMod 2, f2Sign (f2Dot (r₁ + r₂) (f x)) =
        ∑ z : Fin n → ZMod 2,
          ∑ _x ∈ Finset.univ.filter (fun x ↦ f x = z), f2Sign (f2Dot (r₁ + r₂) z) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := f)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [hpart]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← fiberCount]

/-- When `f` is balanced (`C_z = 2^(m - n)` for all `z`, `n ≤ m`), the phase states `{|φ_r⟩}`
are orthonormal. -/
theorem orthonormal_phaseState_of_balanced (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (hnm : n ≤ m) (hbal : ∀ z : Fin n → ZMod 2, fiberCount f z = 2 ^ (m - n)) :
    Orthonormal ℂ (phaseState f) := by
  rw [orthonormal_iff_ite]
  intro r₁ r₂
  rw [inner_phaseState]
  have hsum :
      ∑ z : Fin n → ZMod 2, (fiberCount f z : ℂ) * f2Sign (f2Dot (r₁ + r₂) z) =
        ((2 : ℂ) ^ (m - n)) * ∑ z : Fin n → ZMod 2, f2Sign (f2Dot z (r₁ + r₂)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hbal z, f2Dot_comm]
    push_cast
    rfl
  rw [hsum, sum_f2Sign_univ]
  have hiff : r₁ + r₂ = 0 ↔ r₁ = r₂ := zmod2_add_eq_zero_iff r₁ r₂
  by_cases h : r₁ = r₂
  · have h0 : r₁ + r₂ = 0 := hiff.mpr h
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd h0 hc, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
    have hpow : (2 : ℂ) ^ (m - n) * (2 : ℂ) ^ n = (2 : ℂ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hnm]
    rw [hpow]
    push_cast
    exact inv_mul_cancel₀ (pow_ne_zero m (by norm_num))
  · have hne0 : r₁ + r₂ ≠ 0 := fun hc ↦ h (hiff.mp hc)
    simp [h, hne0]

end MiniBoltsAndPhaseStates

/-! ### Cryptanalysis of Zhandry's scheme (`main.tex:517-567`) -/

section ZhandryCryptanalysis

variable {m n : ℕ}

/-- The set `X_y = { x ∈ 𝔽₂ᵐ : f(x) = 0 ∨ f(x) = y }` (`main.tex:527`). -/
def zeroOrYSet (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (y : Fin n → ZMod 2) :
    Finset (Fin m → ZMod 2) :=
  Finset.univ.filter fun x ↦ f x = 0 ∨ f x = y

theorem card_zeroOrYSet (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)) {y : Fin n → ZMod 2}
    (hy : y ≠ 0) :
    (zeroOrYSet f y).card = fiberCount f 0 + fiberCount f y := by
  have hdisj : Disjoint (Finset.univ.filter fun x ↦ f x = 0)
      (Finset.univ.filter fun x ↦ f x = y) := by
    rw [Finset.disjoint_filter]
    intro x _ h0 h1
    exact hy (h1.symm.trans h0)
  have hunion : zeroOrYSet f y =
      (Finset.univ.filter fun x ↦ f x = 0) ∪ (Finset.univ.filter fun x ↦ f x = y) := by
    ext x; simp [zeroOrYSet]
  rw [hunion, Finset.card_union_of_disjoint hdisj, fiberCount, fiberCount]

/-- Uniform superposition `|ψ_y⟩ = (#X_y)^{-1/2} ∑_{x ∈ X_y} |x⟩` (`main.tex:528`). -/
noncomputable def zeroOrYState (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (y : Fin n → ZMod 2) : EuclideanSpace ℂ (Fin m → ZMod 2) :=
  WithLp.toLp 2 fun x ↦
    if x ∈ zeroOrYSet f y then (((Real.sqrt ((zeroOrYSet f y).card : ℝ))⁻¹ : ℝ) : ℂ) else 0

theorem zeroOrYState_ofLp (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (y : Fin n → ZMod 2) (x : Fin m → ZMod 2) :
    (zeroOrYState f y).ofLp x =
      if x ∈ zeroOrYSet f y then
        (((Real.sqrt ((zeroOrYSet f y).card : ℝ))⁻¹ : ℝ) : ℂ)
      else 0 := by
  simp [zeroOrYState]

theorem norm_zeroOrYState (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)) {y : Fin n → ZMod 2}
    (hpos : 0 < (zeroOrYSet f y).card) : ‖zeroOrYState f y‖ = 1 := by
  have hposR : (0 : ℝ) < ((zeroOrYSet f y).card : ℝ) := Nat.cast_pos.mpr hpos
  have hsq : ‖zeroOrYState f y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Fin m → ZMod 2,
        ‖(zeroOrYState f y).ofLp x‖ ^ 2 =
          if x ∈ zeroOrYSet f y then ((zeroOrYSet f y).card : ℝ)⁻¹ else 0 := fun x ↦ by
      rw [zeroOrYState_ofLp]
      by_cases hmem : x ∈ zeroOrYSet f y
      · simp [hmem, Complex.norm_real, inv_pow, Real.sq_sqrt hposR.le]
      · simp [hmem]
    simp_rw [hterm]
    rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ zeroOrYSet f y) = zeroOrYSet f y by
      ext x; simp, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hposR.ne']
  nlinarith [norm_nonneg (zeroOrYState f y)]

/-- Hyperplane `{ r ∈ 𝔽₂ⁿ : r · y = 0 }` of `𝔽₂ⁿ`. -/
def dotKerSubspace (y : Fin n → ZMod 2) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := { r | f2Dot r y = 0 }
  zero_mem' := f2Dot_zero_left y
  add_mem' {r₁ r₂} h₁ h₂ := by
    change f2Dot (r₁ + r₂) y = 0
    rw [f2Dot_add_left, h₁, h₂, add_zero]
  smul_mem' c r hr := by
    change f2Dot (c • r) y = 0
    rw [f2Dot_smul_left, hr, mul_zero]

@[simp]
theorem mem_dotKerSubspace {y r : Fin n → ZMod 2} : r ∈ dotKerSubspace y ↔ f2Dot r y = 0 :=
  Iff.rfl

/-- For `y ≠ 0`, the hyperplane `{ r ∈ 𝔽₂ⁿ : r · y = 0 }` has cardinality `2^(n - 1)`
(`main.tex:543`). -/
theorem card_dotKerSubspace {y : Fin n → ZMod 2} (hy : y ≠ 0) :
    (Finset.univ.filter fun r : Fin n → ZMod 2 ↦ f2Dot r y = 0).card = 2 ^ (n - 1) := by
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    exact hy (Subsingleton.elim _ _)
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun r ↦ f2Dot r y
      map_add' := fun r₁ r₂ ↦ f2Dot_add_left r₁ r₂ y
      map_smul' := fun c r ↦ f2Dot_smul_left c r y }
  have hex : ∃ i : Fin n, y i = 1 := by
    by_contra hall
    push Not at hall
    apply hy
    ext i
    rcases zmod2_eq_zero_or_one (y i) with h0 | h1
    · exact h0
    · exact absurd h1 (hall i)
  obtain ⟨i₀, hi₀⟩ := hex
  let u : Fin n → ZMod 2 := Pi.single i₀ 1
  have hu : φ u = 1 := by
    change f2Dot (Pi.single i₀ 1) y = 1
    rw [f2Dot_single_left, hi₀]
  have hbij : (Finset.univ.filter fun r : Fin n → ZMod 2 ↦ φ r = 0).card =
      (Finset.univ.filter fun r : Fin n → ZMod 2 ↦ ¬ φ r = 0).card := by
    refine Finset.card_bij (fun r _ ↦ r + u) ?_ ?_ ?_
    · intro r hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_add, (Finset.mem_filter.mp hr).2, zero_add, hu]
      decide
    · intro r₁ _ r₂ _ h12; exact add_right_cancel h12
    · intro t ht
      have ht1 : φ t = 1 :=
        (zmod2_eq_zero_or_one (φ t)).resolve_left (Finset.mem_filter.mp ht).2
      refine ⟨t + u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by rw [add_assoc, zmod2_add_self, add_zero]⟩
      rw [map_add, ht1, hu]
      decide
  have hpart := card_filter_add_card_filter_not (Finset.univ : Finset (Fin n → ZMod 2))
    (fun r ↦ φ r = 0)
  rw [Finset.card_univ] at hpart
  have htot : Fintype.card (Fin n → ZMod 2) = 2 * 2 ^ (n - 1) := by
    rw [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  change (Finset.univ.filter fun r : Fin n → ZMod 2 ↦ φ r = 0).card = 2 ^ (n - 1)
  omega

/-- **Repaired Equation `equ:0-y-bolt` (`main.tex:523-528`)**: for `y ≠ 0`,
`∑_{r · y = 0} |φ_r⟩ = (2^(n-1) / 2^(m/2)) (√C₀ |⚡₀'⟩ + √C_y |⚡_y'⟩)`. -/
theorem sum_phaseState_orth_eq (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    {y : Fin n → ZMod 2} (hy : y ≠ 0) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ f2Dot r y = 0), phaseState f r =
      (((2 : ℝ) ^ (n - 1) / Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ) •
        ((((Real.sqrt (fiberCount f 0 : ℝ) : ℝ) : ℂ) • miniBolt f 0) +
         (((Real.sqrt (fiberCount f y : ℝ) : ℝ) : ℂ) • miniBolt f y)) := by
  classical
  have hchar : ∀ z : Fin n → ZMod 2,
      ∑ r ∈ Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ f2Dot r y = 0), f2Sign (f2Dot r z) =
        if z = 0 ∨ z = y then ((2 : ℂ) ^ (n - 1)) else 0 := by
    intro z
    have hsub := sum_f2Sign_subspace (dotKerSubspace y) z
    have hfilt : Finset.univ.filter (· ∈ dotKerSubspace y) =
        Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ f2Dot r y = 0) := by
      ext r; simp
    have hcard : (Finset.univ.filter (· ∈ dotKerSubspace y)).card = 2 ^ (n - 1) := by
      rw [hfilt]; exact card_dotKerSubspace hy
    have hiff : (∀ r ∈ dotKerSubspace y, f2Dot r z = 0) ↔ z = 0 ∨ z = y := by
      constructor
      · intro hz
        have hker : dotKerSubspace y ≤ dotKerSubspace z := fun r hr ↦ hz r hr
        by_cases hz0 : z = 0
        · exact Or.inl hz0
        · right
          have hcard_eq : (Finset.univ.filter fun r : Fin n → ZMod 2 ↦ f2Dot r y = 0).card =
              (Finset.univ.filter fun r : Fin n → ZMod 2 ↦ f2Dot r z = 0).card := by
            rw [card_dotKerSubspace hy, card_dotKerSubspace hz0]
          have hsub_fin : (Finset.univ.filter fun r : Fin n → ZMod 2 ↦ f2Dot r y = 0) ⊆
              (Finset.univ.filter fun r : Fin n → ZMod 2 ↦ f2Dot r z = 0) := fun r hr ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hker (Finset.mem_filter.mp hr).2⟩
          have heq_fin := Finset.eq_of_subset_of_card_le hsub_fin hcard_eq.ge
          have heq_dot : ∀ r : Fin n → ZMod 2, f2Dot r y = f2Dot r z := fun r ↦ by
            have hmem_iff : f2Dot r y = 0 ↔ f2Dot r z = 0 := by
              have hr := Finset.ext_iff.mp heq_fin r
              simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hr
            rcases zmod2_eq_zero_or_one (f2Dot r y) with ha | ha <;>
              rcases zmod2_eq_zero_or_one (f2Dot r z) with hb | hb <;>
              simp [ha, hb] at hmem_iff ⊢
          ext i
          have hi := heq_dot (Pi.single i 1)
          simpa using hi.symm
      · rintro (rfl | rfl) r hr
        · exact f2Dot_zero_right r
        · exact hr
    rw [← Finset.sum_filter, hfilt] at hsub
    rw [hfilt] at hcard
    rw [hsub, hcard]
    simp only [hiff, Nat.cast_pow, Nat.cast_ofNat]
  ext x
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, phaseState_ofLp, miniBolt_ofLp]
  have hpull :
      ∑ r ∈ Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ f2Dot r y = 0),
        (((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℝ) : ℂ) * f2Sign (f2Dot r (f x)) =
      (((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℝ) : ℂ) *
        ∑ r ∈ Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ f2Dot r y = 0),
          f2Sign (f2Dot r (f x)) := by
    rw [Finset.mul_sum]
  rw [hpull, hchar (f x)]
  by_cases h0 : f x = 0
  · have hpos : (0 : ℝ) < (fiberCount f 0 : ℝ) := by
      have hmem : x ∈ Finset.univ.filter (fun u ↦ f u = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hmem⟩)
    have hsq : ((Real.sqrt (fiberCount f 0 : ℝ) : ℝ) : ℂ) *
        (((Real.sqrt (fiberCount f 0 : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne'
    simp only [h0, hy.symm, true_or, ↓reduceIte, mul_zero, add_zero]
    rw [hsq]
    push_cast
    ring
  · by_cases h1 : f x = y
    · have hpos : (0 : ℝ) < (fiberCount f y : ℝ) := by
        have hmem : x ∈ Finset.univ.filter (fun u ↦ f u = y) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hmem⟩)
      have hsq : ((Real.sqrt (fiberCount f y : ℝ) : ℝ) : ℂ) *
          (((Real.sqrt (fiberCount f y : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne'
      simp only [h1, hy, or_true, ↓reduceIte, mul_zero, zero_add]
      rw [hsq]
      push_cast
      ring
    · simp [h0, h1]

/-- Normalized form of `sum_phaseState_orth_eq`: the sum `∑_{r · y = 0} |φ_r⟩` is proportional
to `|ψ_y⟩` (`main.tex:527-528, 553`). -/
theorem sum_phaseState_orth_eq_zeroOrYState (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    {y : Fin n → ZMod 2} (hy : y ≠ 0) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ f2Dot r y = 0), phaseState f r =
      ((((2 : ℝ) ^ (n - 1) * Real.sqrt ((zeroOrYSet f y).card : ℝ) /
        Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ)) • zeroOrYState f y := by
  rw [sum_phaseState_orth_eq f hy]
  ext x
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    miniBolt_ofLp, zeroOrYState_ofLp, zeroOrYSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h0 : f x = 0
  · have hpos0 : (0 : ℝ) < (fiberCount f 0 : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩)
    have hposX : (0 : ℝ) < ((zeroOrYSet f y).card : ℝ) :=
      Nat.cast_pos.mpr
        (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h0⟩⟩)
    have hsq0 : ((Real.sqrt (fiberCount f 0 : ℝ) : ℝ) : ℂ) *
        (((Real.sqrt (fiberCount f 0 : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos0).ne'
    have hsqX : ((Real.sqrt ((zeroOrYSet f y).card : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt ((zeroOrYSet f y).card : ℝ) : ℂ)⁻¹) = 1 := by
      exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr hposX).ne'
    simp only [h0, hy.symm, true_or, ↓reduceIte]
    rw [mul_zero, add_zero, hsq0, mul_one]
    push_cast
    calc
      (2 : ℂ) ^ (n - 1) / (Real.sqrt ((2 : ℝ) ^ m) : ℂ)
        = (2 : ℂ) ^ (n - 1) / (Real.sqrt ((2 : ℝ) ^ m) : ℂ) * 1 := (mul_one _).symm
      _ = (2 : ℂ) ^ (n - 1) / (Real.sqrt ((2 : ℝ) ^ m) : ℂ) *
            ((Real.sqrt ((zeroOrYSet f y).card : ℝ) : ℂ) *
              ((Real.sqrt ((zeroOrYSet f y).card : ℝ) : ℂ)⁻¹)) := by rw [hsqX]
      _ = (2 : ℂ) ^ (n - 1) * (Real.sqrt ((zeroOrYSet f y).card : ℝ) : ℂ) /
            (Real.sqrt ((2 : ℝ) ^ m) : ℂ) *
            ((Real.sqrt ((zeroOrYSet f y).card : ℝ) : ℂ)⁻¹) := by ring
  · by_cases h1 : f x = y
    · have hpos1 : (0 : ℝ) < (fiberCount f y : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩)
      have hposX : (0 : ℝ) < ((zeroOrYSet f y).card : ℝ) :=
        Nat.cast_pos.mpr
          (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h1⟩⟩)
      have hsq1 : ((Real.sqrt (fiberCount f y : ℝ) : ℝ) : ℂ) *
          (((Real.sqrt (fiberCount f y : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos1).ne'
      have hsqX : ((Real.sqrt ((zeroOrYSet f y).card : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt ((zeroOrYSet f y).card : ℝ) : ℂ)⁻¹) = 1 := by
        exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr hposX).ne'
      simp only [h1, hy, or_true, ↓reduceIte]
      rw [mul_zero, zero_add, hsq1, mul_one]
      push_cast
      calc
        (2 : ℂ) ^ (n - 1) / (Real.sqrt ((2 : ℝ) ^ m) : ℂ)
          = (2 : ℂ) ^ (n - 1) / (Real.sqrt ((2 : ℝ) ^ m) : ℂ) * 1 := (mul_one _).symm
        _ = (2 : ℂ) ^ (n - 1) / (Real.sqrt ((2 : ℝ) ^ m) : ℂ) *
              ((Real.sqrt ((zeroOrYSet f y).card : ℝ) : ℂ) *
                ((Real.sqrt ((zeroOrYSet f y).card : ℝ) : ℂ)⁻¹)) := by rw [hsqX]
        _ = (2 : ℂ) ^ (n - 1) * (Real.sqrt ((zeroOrYSet f y).card : ℝ) : ℂ) /
              (Real.sqrt ((2 : ℝ) ^ m) : ℂ) *
              ((Real.sqrt ((zeroOrYSet f y).card : ℝ) : ℂ)⁻¹) := by ring
    · simp [h0, h1]

/-- **Counterexample to the omitted square roots in `equ:0-y-bolt` (`main.tex:525`)**:
for the upper-triangular quadratic hash `f(x₁, x₂) = x₁² + x₁ x₂ + x₂²` (`m = 2, n = 1`),
`C₀ = 1` and `C₁ = 3`, so `C₀ |⚡₀'⟩ + C₁ |⚡₁'⟩` is not proportional to `∑_{r · 1 = 0} |φ_r⟩`. -/
theorem counterexample_eq_0_y_bolt_missing_sqrt :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      fun _ ↦ Matrix.of fun i j ↦ if i ≤ j then 1 else 0
    let f := quadHash A
    let y : Fin 1 → ZMod 2 := fun _ ↦ 1
    IsUpperTriangular (A 0) ∧
      fiberCount f 0 = 1 ∧ fiberCount f y = 3 ∧
      ¬ ∃ c : ℂ, c • ((fiberCount f 0 : ℂ) • miniBolt f 0 +
          (fiberCount f y : ℂ) • miniBolt f y) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin 1 → ZMod 2 ↦ f2Dot r y = 0), phaseState f r := by
  intro A f y
  have hUT : IsUpperTriangular (A 0) := by
    intro i j hji
    have hnot : ¬ i ≤ j := not_le.mpr hji
    simp [A, hnot]
  have hf_val : ∀ x : Fin 2 → ZMod 2, f x 0 = x 0 * x 0 + x 0 * x 1 + x 1 * x 1 := fun x ↦ by
    simp only [f, quadHash, f2Dot_eq_sum, Matrix.mulVec, dotProduct, A, Matrix.of_apply,
      Fin.sum_univ_two]
    have hlt : ¬ (1 : Fin 2) ≤ (0 : Fin 2) := by decide
    have h00 : (0 : Fin 2) ≤ (0 : Fin 2) := le_rfl
    have h01 : (0 : Fin 2) ≤ (1 : Fin 2) := by decide
    have h11 : (1 : Fin 2) ≤ (1 : Fin 2) := le_rfl
    simp only [h00, h01, h11, hlt, ↓reduceIte, one_mul, zero_mul, zero_add]
    ring
  have hf00 : f ![0, 0] = 0 := by
    ext i; rw [Fin.eq_zero i, hf_val]; simp
  have hf10 : f ![1, 0] = y := by
    ext i; rw [Fin.eq_zero i, hf_val]; simp [y]
  have hf01 : f ![0, 1] = y := by
    ext i; rw [Fin.eq_zero i, hf_val]; simp [y]
  have hf11 : f ![1, 1] = y := by
    ext i
    rw [Fin.eq_zero i, hf_val]
    change (1 : ZMod 2) * 1 + 1 * 1 + 1 * 1 = 1
    decide
  have hC0 : fiberCount f 0 = 1 := by
    have hfilt : Finset.univ.filter (fun x : Fin 2 → ZMod 2 ↦ f x = 0) = {![0, 0]} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
      rw [hx]
      rcases zmod2_eq_zero_or_one (x 0) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (x 1) with hb | hb <;>
        simp [ha, hb, hf00, hf10, hf01, hf11, funext_iff, y]
    simp [fiberCount, hfilt]
  have hC1 : fiberCount f y = 3 := by
    have hfilt : Finset.univ.filter (fun x : Fin 2 → ZMod 2 ↦ f x = y) =
        {![1, 0], ![0, 1], ![1, 1]} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
      rw [hx]
      rcases zmod2_eq_zero_or_one (x 0) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (x 1) with hb | hb <;>
        simp [ha, hb, hf00, hf10, hf01, hf11, funext_iff, y]
    rw [fiberCount, hfilt]
    decide
  refine ⟨hUT, hC0, hC1, ?_⟩
  rintro ⟨c, hc⟩
  have hy_ne : y ≠ 0 := by intro h; exact absurd (congrFun h 0) (by decide)
  rw [sum_phaseState_orth_eq f hy_ne] at hc
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2 → ZMod 2) ↦ v.ofLp ![0, 0]) hc
  have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin 2 → ZMod 2) ↦ v.ofLp ![1, 0]) hc
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    miniBolt_ofLp, hf00, hf10, ↓reduceIte, hy_ne, hy_ne.symm, mul_zero, add_zero, zero_add,
    hC0, hC1] at h1 h2
  have hc_val : c = (((2 : ℝ) ^ (1 - 1) / Real.sqrt ((2 : ℝ) ^ 2) : ℝ) : ℂ) := by
    simpa using h1
  rw [hc_val] at h2
  have h2_re := congrArg Complex.re h2
  have h2_simp : ((2 : ℝ) ^ (1 - 1) / Real.sqrt ((2 : ℝ) ^ 2)) * (3 * (Real.sqrt 3)⁻¹) =
      ((2 : ℝ) ^ (1 - 1) / Real.sqrt ((2 : ℝ) ^ 2)) * (Real.sqrt 3 * (Real.sqrt 3)⁻¹) := by
    simpa [← Complex.ofReal_mul, ← Complex.ofReal_inv] using h2_re
  have hcoef : (0 : ℝ) < (2 : ℝ) ^ (1 - 1) / Real.sqrt ((2 : ℝ) ^ 2) := by positivity
  have hcancel := mul_left_cancel₀ hcoef.ne' h2_simp
  have hinv : (Real.sqrt 3 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3eq : (3 : ℝ) = Real.sqrt 3 := mul_right_cancel₀ hinv hcancel
  have h9eq3 : (3 : ℝ) * 3 = 3 := by
    calc (3 : ℝ) * 3 = Real.sqrt 3 * Real.sqrt 3 := congrArg₂ (· * ·) h3eq h3eq
      _ = 3 := Real.mul_self_sqrt (by norm_num)
  norm_num at h9eq3

/-- Reversible hash-evaluation unitary `U_f |x, b⟩ = |x, b + f(x)⟩` on `𝔽₂ᵐ × 𝔽₂ⁿ`. -/
def hashEvalUnitary (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)) :
    Matrix ((Fin m → ZMod 2) × (Fin n → ZMod 2)) ((Fin m → ZMod 2) × (Fin n → ZMod 2)) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.2 = q.2 + f q.1 then 1 else 0

theorem hashEvalUnitary_mem_unitaryGroup (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)) :
    hashEvalUnitary f ∈ unitaryGroup ((Fin m → ZMod 2) × (Fin n → ZMod 2)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext p r
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    hashEvalUnitary, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (p.1, p.2 + f p.1)]
  · have hcan : p.2 + f p.1 + f p.1 = p.2 := by rw [add_assoc, zmod2_add_self, add_zero]
    simp only [true_and, hcan, ↓reduceIte, one_mul]
    by_cases hpr : p = r
    · subst hpr; simp
    · have hnot : ¬ (r.1 = p.1 ∧ r.2 = p.2) := by
        rintro ⟨h1, h2⟩
        exact hpr (Prod.ext h1.symm h2.symm)
      simp [hpr, hnot]
  · intro q _ hq
    have hnot : ¬ (p.1 = q.1 ∧ p.2 = q.2 + f q.1) := by
      rintro ⟨h1, h2⟩
      apply hq
      ext1
      · exact h1.symm
      · rw [h1, h2, add_assoc, zmod2_add_self, add_zero]
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- State obtained by computing `f` into a fresh `|0⟩` register: `U_f (|ψ⟩ ⊗ |0⟩)`. -/
noncomputable def hashEvalState (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (ψ : EuclideanSpace ℂ (Fin m → ZMod 2)) :
    EuclideanSpace ℂ ((Fin m → ZMod 2) × (Fin n → ZMod 2)) :=
  WithLp.toLp 2 fun p ↦ if p.2 = f p.1 then ψ.ofLp p.1 else 0

theorem hashEvalState_ofLp (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (ψ : EuclideanSpace ℂ (Fin m → ZMod 2)) (p : (Fin m → ZMod 2) × (Fin n → ZMod 2)) :
    (hashEvalState f ψ).ofLp p = if p.2 = f p.1 then ψ.ofLp p.1 else 0 := by
  simp [hashEvalState]

/-- Applying `hashEvalUnitary f` to `|ψ⟩ ⊗ |0⟩` produces `hashEvalState f ψ`. -/
theorem hashEvalUnitary_mulVec_zero (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (ψ : EuclideanSpace ℂ (Fin m → ZMod 2)) :
    WithLp.toLp 2
        ((hashEvalUnitary f) *ᵥ (fun q : (Fin m → ZMod 2) × (Fin n → ZMod 2) ↦
          if q.2 = 0 then ψ.ofLp q.1 else 0)) =
      hashEvalState f ψ := by
  ext ⟨x, b⟩
  simp only [Matrix.mulVec, dotProduct, hashEvalUnitary, Matrix.of_apply, hashEvalState_ofLp]
  rw [Finset.sum_eq_single (x, 0)]
  · simp
  · intro ⟨x', b'⟩ _ hne
    by_cases hb' : b' = 0
    · subst hb'
      have hx' : x ≠ x' := fun h ↦ hne (Prod.ext h.symm rfl)
      simp [hx']
    · simp [hb']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Equation `equ:0-y-bolt-1` (`main.tex:530-533`)**: computing `f` into an auxiliary register
on `|ψ_y⟩` yields `(#X_y)^{-1/2} (√C₀ |⚡₀'⟩|0⟩ + √C_y |⚡_y'⟩|y⟩)`. -/
theorem hashEvalState_zeroOrYState (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    {y : Fin n → ZMod 2} (hy : y ≠ 0) :
    hashEvalState f (zeroOrYState f y) =
      (((Real.sqrt ((zeroOrYSet f y).card : ℝ))⁻¹ : ℝ) : ℂ) •
        ((((Real.sqrt (fiberCount f 0 : ℝ) : ℝ) : ℂ) •
            WithLp.toLp 2 (fun p : (Fin m → ZMod 2) × (Fin n → ZMod 2) ↦
              (miniBolt f 0).ofLp p.1 * (ket (0 : Fin n → ZMod 2)).ofLp p.2)) +
         (((Real.sqrt (fiberCount f y : ℝ) : ℝ) : ℂ) •
            WithLp.toLp 2 (fun p : (Fin m → ZMod 2) × (Fin n → ZMod 2) ↦
              (miniBolt f y).ofLp p.1 * (ket y).ofLp p.2))) := by
  ext ⟨x, b⟩
  simp only [hashEvalState_ofLp, zeroOrYState_ofLp, WithLp.ofLp_smul, WithLp.ofLp_add,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, miniBolt_ofLp, ket_apply, zeroOrYSet,
    Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h0 : f x = 0
  · have hpos0 : (0 : ℝ) < (fiberCount f 0 : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩)
    have hsq0 : ((Real.sqrt (fiberCount f 0 : ℝ) : ℝ) : ℂ) *
        (((Real.sqrt (fiberCount f 0 : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos0).ne'
    by_cases hb : b = 0
    · subst hb
      simp only [h0, hy.symm, true_or, ↓reduceIte]
      rw [mul_one, zero_mul, mul_zero, add_zero, hsq0, mul_one]
    · simp [h0, hy.symm, hb]
  · by_cases h1 : f x = y
    · have hpos1 : (0 : ℝ) < (fiberCount f y : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩)
      have hsq1 : ((Real.sqrt (fiberCount f y : ℝ) : ℝ) : ℂ) *
          (((Real.sqrt (fiberCount f y : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos1).ne'
      by_cases hb : b = y
      · subst hb
        simp only [h1, hy, or_true, ↓reduceIte]
        rw [mul_one, zero_mul, mul_zero, zero_add, hsq1, mul_one]
      · simp [h1, hy, hb]
    · simp [h0, h1]

/-- **Measurement success probability (`main.tex:536-537`)**: measuring the second register of
`U_f (|ψ_y⟩|0⟩)` yields outcome `y` with probability `C_y / (C₀ + C_y)`. -/
theorem measureProb_secondRegister_eq (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    {y : Fin n → ZMod 2} (hy : y ≠ 0) :
    measureProb (hashEvalState f (zeroOrYState f y))
      (Finset.univ.filter fun p : (Fin m → ZMod 2) × (Fin n → ZMod 2) ↦ p.2 = y) =
      (fiberCount f y : ℝ) / ((fiberCount f 0 + fiberCount f y : ℕ) : ℝ) := by
  by_cases hpos : 0 < (zeroOrYSet f y).card
  · have hposR : (0 : ℝ) < ((zeroOrYSet f y).card : ℝ) := Nat.cast_pos.mpr hpos
    rw [measureProb]
    have hsum :
        ∑ p ∈ Finset.univ.filter (fun p : (Fin m → ZMod 2) × (Fin n → ZMod 2) ↦ p.2 = y),
          ‖(hashEvalState f (zeroOrYState f y)).ofLp p‖ ^ 2 =
        ∑ x : Fin m → ZMod 2,
          if f x = y then ((zeroOrYSet f y).card : ℝ)⁻¹ else 0 := by
      have hbij :
          ∑ p ∈ Finset.univ.filter (fun p : (Fin m → ZMod 2) × (Fin n → ZMod 2) ↦ p.2 = y),
            ‖(hashEvalState f (zeroOrYState f y)).ofLp p‖ ^ 2 =
          ∑ x : Fin m → ZMod 2,
            ‖(hashEvalState f (zeroOrYState f y)).ofLp (x, y)‖ ^ 2 := by
        refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h12
          exact Prod.ext h12 ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
        · intro x _
          exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro p hp
          have hp2 := (Finset.mem_filter.mp hp).2
          rw [← hp2]
      rw [hbij]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [hashEvalState_ofLp, zeroOrYState_ofLp, zeroOrYSet, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases hfx : f x = y
      · simp [hfx, Complex.norm_real, inv_pow]
      · simp [Ne.symm hfx, hfx]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← fiberCount,
      ← div_eq_mul_inv, card_zeroOrYSet f hy]
  · have hzero : (zeroOrYSet f y).card = 0 := Nat.eq_zero_of_not_pos hpos
    rw [card_zeroOrYSet f hy] at hzero
    have hCy0 : fiberCount f y = 0 := by omega
    rw [hCy0, Nat.cast_zero, zero_div, measureProb]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    simp [hashEvalState_ofLp, zeroOrYState_ofLp, card_zeroOrYSet f hy, hzero]

/-- **Post-measurement state (`main.tex:534`)**: projecting `U_f (|ψ_y⟩|0⟩)` onto second-register
outcome `y` and renormalizing recovers the exact mini-bolt `|⚡_y'⟩`. -/
theorem postMeasure_secondRegister_eq_miniBolt (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    {y : Fin n → ZMod 2} (hy : y ≠ 0) (hCy : 0 < fiberCount f y) :
    let raw : EuclideanSpace ℂ (Fin m → ZMod 2) :=
      WithLp.toLp 2 fun x ↦ (hashEvalState f (zeroOrYState f y)).ofLp (x, y)
    (((‖raw‖⁻¹ : ℝ) : ℂ) • raw) = miniBolt f y := by
  intro raw
  have hXpos : 0 < (zeroOrYSet f y).card := by
    rw [card_zeroOrYSet f hy]; omega
  have hXposR : (0 : ℝ) < ((zeroOrYSet f y).card : ℝ) := Nat.cast_pos.mpr hXpos
  have hCyR : (0 : ℝ) < (fiberCount f y : ℝ) := Nat.cast_pos.mpr hCy
  have hraw : ∀ x : Fin m → ZMod 2,
      raw.ofLp x = if f x = y then
        (((Real.sqrt ((zeroOrYSet f y).card : ℝ))⁻¹ : ℝ) : ℂ) else 0 := fun x ↦ by
    simp only [raw, hashEvalState_ofLp, zeroOrYState_ofLp, zeroOrYSet, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hfx : f x = y
    · simp [hfx]
    · simp [Ne.symm hfx, hfx]
  have hnorm_sq : ‖raw‖ ^ 2 = (fiberCount f y : ℝ) / ((zeroOrYSet f y).card : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Fin m → ZMod 2,
        ‖raw.ofLp x‖ ^ 2 = if f x = y then ((zeroOrYSet f y).card : ℝ)⁻¹ else 0 := fun x ↦ by
      rw [hraw x]
      by_cases hfx : f x = y
      · simp [hfx, Complex.norm_real, inv_pow, Real.sq_sqrt hXposR.le]
      · simp [hfx]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← fiberCount, div_eq_mul_inv]
  have hnorm : ‖raw‖ = Real.sqrt (fiberCount f y : ℝ) / Real.sqrt ((zeroOrYSet f y).card : ℝ) := by
    rw [← Real.sqrt_div hCyR.le, ← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  ext x
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hraw x, miniBolt_ofLp]
  by_cases hfx : f x = y
  · simp only [hfx, ↓reduceIte, hnorm]
    have h1 : (Real.sqrt ((zeroOrYSet f y).card : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hXposR).ne'
    have h2 : (Real.sqrt (fiberCount f y : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hCyR).ne'
    push_cast
    field_simp [h1, h2]
  · simp [hfx]

/-! ### Attack Steps 1–6 and Theorem `thm:cmpt-r` uncomputation reduction (`main.tex:540-566`) -/

/-- Step 2 (`equ:sup-y-ker`, `main.tex:543`): uniform superposition over `{ r : r · y = 0 }`. -/
noncomputable def kernelSuperposition (y : Fin n → ZMod 2) :
    EuclideanSpace ℂ (Fin n → ZMod 2) :=
  WithLp.toLp 2 fun r ↦
    if f2Dot r y = 0 then (((Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ : ℝ) : ℂ) else 0

theorem norm_kernelSuperposition {y : Fin n → ZMod 2} (hy : y ≠ 0) :
    ‖kernelSuperposition y‖ = 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have hsq : ‖kernelSuperposition y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ r : Fin n → ZMod 2,
        ‖(kernelSuperposition y).ofLp r‖ ^ 2 =
          if f2Dot r y = 0 then ((2 : ℝ) ^ (n - 1))⁻¹ else 0 := fun r ↦ by
      by_cases hr : f2Dot r y = 0
      · simp [kernelSuperposition, hr, Complex.norm_real, inv_pow, Real.sq_sqrt hpos.le]
      · simp [kernelSuperposition, hr]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, card_dotKerSubspace hy, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, mul_inv_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (kernelSuperposition y)]

/-- Step 3 (`equ:y-ker-phi`, `main.tex:548`): entangled state
`2^{-(n-1)/2} ∑_{r · y = 0} |r⟩ |φ_r⟩`. -/
noncomputable def entangledKernelPhaseState (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (y : Fin n → ZMod 2) :
    EuclideanSpace ℂ ((Fin n → ZMod 2) × (Fin m → ZMod 2)) :=
  (((Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ : ℝ) : ℂ) •
    ∑ r ∈ Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ f2Dot r y = 0),
      WithLp.toLp 2 fun p : (Fin n → ZMod 2) × (Fin m → ZMod 2) ↦
        (ket r).ofLp p.1 * (phaseState f r).ofLp p.2

theorem norm_entangledKernelPhaseState (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    {y : Fin n → ZMod 2} (hy : y ≠ 0) :
    ‖entangledKernelPhaseState f y‖ = 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have hsq : ‖entangledKernelPhaseState f y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hinner : ∀ r : Fin n → ZMod 2,
        ∑ x : Fin m → ZMod 2, ‖(entangledKernelPhaseState f y).ofLp (r, x)‖ ^ 2 =
          if f2Dot r y = 0 then ((2 : ℝ) ^ (n - 1))⁻¹ else 0 := by
      intro r
      by_cases hr : f2Dot r y = 0
      · have hval : ∀ x : Fin m → ZMod 2,
            (entangledKernelPhaseState f y).ofLp (r, x) =
              (((Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ : ℝ) : ℂ) * (phaseState f r).ofLp x := by
          intro x
          simp only [entangledKernelPhaseState, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
            Finset.sum_apply, smul_eq_mul, ket_apply]
          congr 1
          rw [Finset.sum_eq_single r]
          · simp
          · intro r' _ hr'; simp [Ne.symm hr']
          · intro hmem
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩) hmem
        simp_rw [hval, norm_mul, mul_pow]
        rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, norm_phaseState, one_pow, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt hpos.le,
          ite_eq_left_iff.mpr fun hc ↦ absurd hr hc]
      · have hval : ∀ x : Fin m → ZMod 2, (entangledKernelPhaseState f y).ofLp (r, x) = 0 := by
          intro x
          simp only [entangledKernelPhaseState, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
            Finset.sum_apply, smul_eq_mul, ket_apply]
          rw [Finset.sum_eq_zero]
          · ring
          · intro r' hr'
            have hne : r ≠ r' := fun h ↦ hr (h ▸ (Finset.mem_filter.mp hr').2)
            simp [hne]
        simp_rw [hval]
        simp [hr]
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, card_dotKerSubspace hy, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, mul_inv_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (entangledKernelPhaseState f y)]

/-- **Step 4 exact uncomputation (`equ:y-ker-uncmp`, `main.tex:550-554`)**: on a balanced hash
`f : 𝔽₂ᵐ → 𝔽₂ⁿ`, any unitary `W` realizing Theorem `thm:cmpt-r` (`W (|r⟩|φ_r⟩) = |0⟩|φ_r⟩`)
maps `entangledKernelPhaseState f y` exactly to `|0⟩ ⊗ |ψ_y⟩`. -/
theorem attack_step4_exact_of_uncompute (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (hnm : n ≤ m) (hbal : ∀ z : Fin n → ZMod 2, fiberCount f z = 2 ^ (m - n))
    {y : Fin n → ZMod 2} (hy : y ≠ 0)
    (W : Matrix ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ℂ)
    (hW : ∀ r : Fin n → ZMod 2, f2Dot r y = 0 →
      WithLp.toLp 2 (W *ᵥ (fun p ↦ (ket r).ofLp p.1 * (phaseState f r).ofLp p.2)) =
        WithLp.toLp 2 (fun p ↦ (ket (0 : Fin n → ZMod 2)).ofLp p.1 * (phaseState f r).ofLp p.2)) :
    WithLp.toLp 2 (W *ᵥ (entangledKernelPhaseState f y).ofLp) =
      WithLp.toLp 2 (fun p ↦
        (ket (0 : Fin n → ZMod 2)).ofLp p.1 * (zeroOrYState f y).ofLp p.2) := by
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    exact hy (Subsingleton.elim _ _)
  have hXcard : (zeroOrYSet f y).card = 2 ^ (m - n + 1) := by
    rw [card_zeroOrYSet f hy, hbal 0, hbal y, pow_succ, mul_two]
  have hscale :
      ((Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ : ℝ) *
        ((2 : ℝ) ^ (n - 1) * Real.sqrt ((zeroOrYSet f y).card : ℝ) /
          Real.sqrt ((2 : ℝ) ^ m)) = 1 := by
    rw [hXcard]
    have hpow : (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (m - n + 1) = (2 : ℝ) ^ m := by
      rw [← pow_add]
      congr 1
      omega
    have h1 : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ (n - 1)) := Real.sqrt_pos.mpr (by positivity)
    have h2 : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ m) := Real.sqrt_pos.mpr (by positivity)
    have hsq1 : Real.sqrt ((2 : ℝ) ^ (n - 1)) * Real.sqrt ((2 : ℝ) ^ (n - 1)) =
        (2 : ℝ) ^ (n - 1) := Real.mul_self_sqrt (by positivity)
    have hprod : Real.sqrt ((2 : ℝ) ^ (n - 1)) * Real.sqrt ((2 : ℝ) ^ (m - n + 1)) =
        Real.sqrt ((2 : ℝ) ^ m) := by
      rw [← Real.sqrt_mul (by positivity), hpow]
    push_cast
    field_simp [h1.ne', h2.ne']
    calc
      (2 : ℝ) ^ (n - 1) * Real.sqrt ((2 : ℝ) ^ (m - n + 1))
        = Real.sqrt ((2 : ℝ) ^ (n - 1)) *
            (Real.sqrt ((2 : ℝ) ^ (n - 1)) * Real.sqrt ((2 : ℝ) ^ (m - n + 1))) := by
          rw [← mul_assoc, hsq1]
      _ = Real.sqrt ((2 : ℝ) ^ (n - 1)) * Real.sqrt ((2 : ℝ) ^ m) := by rw [hprod]
  have hlin :
      WithLp.toLp 2 (W *ᵥ (entangledKernelPhaseState f y).ofLp) =
        (((Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ : ℝ) : ℂ) •
          ∑ r ∈ Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ f2Dot r y = 0),
            WithLp.toLp 2 (fun p : (Fin n → ZMod 2) × (Fin m → ZMod 2) ↦
              (ket (0 : Fin n → ZMod 2)).ofLp p.1 * (phaseState f r).ofLp p.2) := by
    have hvec : (entangledKernelPhaseState f y).ofLp =
        (((Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ : ℝ) : ℂ) •
          ∑ r ∈ Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ f2Dot r y = 0),
            (fun p : (Fin n → ZMod 2) × (Fin m → ZMod 2) ↦
              (ket r).ofLp p.1 * (phaseState f r).ofLp p.2) := by
      ext p
      simp [entangledKernelPhaseState]
    ext p
    rw [WithLp.ofLp_toLp, hvec, Matrix.mulVec_smul, Matrix.mulVec_sum]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hWr := congrArg (fun v : EuclideanSpace ℂ ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ↦
      v.ofLp p) (hW r (Finset.mem_filter.mp hr).2)
    exact hWr
  rw [hlin]
  ext ⟨r₀, x⟩
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  have hsum_phi := congrArg (fun v : EuclideanSpace ℂ (Fin m → ZMod 2) ↦ v.ofLp x)
    (sum_phaseState_orth_eq_zeroOrYState f hy)
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul] at hsum_phi
  rw [hsum_phi]
  have hscaleC :
      (((Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ : ℝ) : ℂ) *
        ((((2 : ℝ) ^ (n - 1) * Real.sqrt ((zeroOrYSet f y).card : ℝ) /
          Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ)) = 1 := by
    exact_mod_cast hscale
  calc
    (((Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ : ℝ) : ℂ) *
        ((ket (0 : Fin n → ZMod 2)).ofLp r₀ *
          ((((2 : ℝ) ^ (n - 1) * Real.sqrt ((zeroOrYSet f y).card : ℝ) /
            Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ) * (zeroOrYState f y).ofLp x))
      = ((((Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ : ℝ) : ℂ) *
          ((((2 : ℝ) ^ (n - 1) * Real.sqrt ((zeroOrYSet f y).card : ℝ) /
            Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ))) *
          ((ket (0 : Fin n → ZMod 2)).ofLp r₀ * (zeroOrYState f y).ofLp x) := by ring
    _ = (ket (0 : Fin n → ZMod 2)).ofLp r₀ * (zeroOrYState f y).ofLp x := by
        rw [hscaleC, one_mul]

/-- **Step 4 approximate perturbation bound (`main.tex:550-554`)**: if `W` uncomputes `r` from
`|φ_r⟩` with per-state error at most `ε`, then `W` maps `entangledKernelPhaseState f y` within
Euclidean distance `√(2^(n - 1)) · ε` of `|0⟩ ⊗ (2^{-(n-1)/2} ∑_{r · y = 0} |φ_r⟩)`. -/
theorem attack_step4_approx_of_uncompute (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    {y : Fin n → ZMod 2} (hy : y ≠ 0)
    (W : Matrix ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ℂ)
    {ε : ℝ}
    (hW : ∀ r : Fin n → ZMod 2, f2Dot r y = 0 →
      ‖WithLp.toLp 2 (W *ᵥ (fun p ↦ (ket r).ofLp p.1 * (phaseState f r).ofLp p.2)) -
        WithLp.toLp 2 (fun p ↦
          (ket (0 : Fin n → ZMod 2)).ofLp p.1 * (phaseState f r).ofLp p.2)‖ ≤ ε) :
    ‖WithLp.toLp 2 (W *ᵥ (entangledKernelPhaseState f y).ofLp) -
      (((Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ : ℝ) : ℂ) •
        ∑ r ∈ Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ f2Dot r y = 0),
          WithLp.toLp 2 (fun p : (Fin n → ZMod 2) × (Fin m → ZMod 2) ↦
            (ket (0 : Fin n → ZMod 2)).ofLp p.1 * (phaseState f r).ofLp p.2)‖ ≤
      Real.sqrt ((2 : ℝ) ^ (n - 1)) * ε := by
  have hdiff :
      WithLp.toLp 2 (W *ᵥ (entangledKernelPhaseState f y).ofLp) -
        (((Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ : ℝ) : ℂ) •
          ∑ r ∈ Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ f2Dot r y = 0),
            WithLp.toLp 2 (fun p : (Fin n → ZMod 2) × (Fin m → ZMod 2) ↦
              (ket (0 : Fin n → ZMod 2)).ofLp p.1 * (phaseState f r).ofLp p.2) =
      (((Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ : ℝ) : ℂ) •
        ∑ r ∈ Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ f2Dot r y = 0),
          (WithLp.toLp 2 (W *ᵥ (fun p ↦ (ket r).ofLp p.1 * (phaseState f r).ofLp p.2)) -
            WithLp.toLp 2 (fun p ↦
              (ket (0 : Fin n → ZMod 2)).ofLp p.1 * (phaseState f r).ofLp p.2)) := by
    have hvec : (entangledKernelPhaseState f y).ofLp =
        (((Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ : ℝ) : ℂ) •
          ∑ r ∈ Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ f2Dot r y = 0),
            (fun p : (Fin n → ZMod 2) × (Fin m → ZMod 2) ↦
              (ket r).ofLp p.1 * (phaseState f r).ofLp p.2) := by
      ext p; simp [entangledKernelPhaseState]
    ext p
    rw [WithLp.ofLp_sub, WithLp.ofLp_toLp, hvec, Matrix.mulVec_smul, Matrix.mulVec_sum]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply,
      Finset.sum_apply, smul_eq_mul, Finset.sum_sub_distrib, mul_sub]
  rw [hdiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    (Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ *
        ‖∑ r ∈ Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ f2Dot r y = 0),
          (WithLp.toLp 2 (W *ᵥ (fun p ↦ (ket r).ofLp p.1 * (phaseState f r).ofLp p.2)) -
            WithLp.toLp 2 (fun p ↦
              (ket (0 : Fin n → ZMod 2)).ofLp p.1 * (phaseState f r).ofLp p.2))‖
      ≤ (Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ *
          ∑ r ∈ Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ f2Dot r y = 0),
            ‖WithLp.toLp 2 (W *ᵥ (fun p ↦ (ket r).ofLp p.1 * (phaseState f r).ofLp p.2)) -
              WithLp.toLp 2 (fun p ↦
                (ket (0 : Fin n → ZMod 2)).ofLp p.1 * (phaseState f r).ofLp p.2)‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ (Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ *
          ∑ _r ∈ Finset.univ.filter (fun r : Fin n → ZMod 2 ↦ f2Dot r y = 0), ε := by
        gcongr with r hr
        exact hW r (Finset.mem_filter.mp hr).2
    _ = (Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ * ((2 : ℝ) ^ (n - 1) * ε) := by
        rw [Finset.sum_const, card_dotKerSubspace hy, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = Real.sqrt ((2 : ℝ) ^ (n - 1)) * ε := by
        have hpos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ (n - 1)) := Real.sqrt_pos.mpr (by positivity)
        have hsq : Real.sqrt ((2 : ℝ) ^ (n - 1)) * Real.sqrt ((2 : ℝ) ^ (n - 1)) =
            (2 : ℝ) ^ (n - 1) := Real.mul_self_sqrt (by positivity)
        calc
          (Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ * ((2 : ℝ) ^ (n - 1) * ε)
            = (Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ *
                ((Real.sqrt ((2 : ℝ) ^ (n - 1)) * Real.sqrt ((2 : ℝ) ^ (n - 1))) * ε) := by
              rw [hsq]
          _ = ((Real.sqrt ((2 : ℝ) ^ (n - 1)))⁻¹ * Real.sqrt ((2 : ℝ) ^ (n - 1))) *
                (Real.sqrt ((2 : ℝ) ^ (n - 1)) * ε) := by ring
          _ = Real.sqrt ((2 : ℝ) ^ (n - 1)) * ε := by rw [inv_mul_cancel₀ hpos.ne', one_mul]

/-- Repeated-trial success amplification (`main.tex:534, 565`): if each independent round succeeds
with probability `p ∈ [c, 1]`, then `t` rounds succeed with probability at least
`1 - (1 - c)^t`. -/
theorem attack_repeat_successProb {p c : ℝ} (hcp : c ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    1 - (1 - c) ^ t ≤ 1 - (1 - p) ^ t := by
  have h1 : 0 ≤ 1 - p := by linarith
  have h2 : 1 - p ≤ 1 - c := by linarith
  have hpow : (1 - p) ^ t ≤ (1 - c) ^ t := pow_le_pow_left₀ h1 h2 t
  linarith

/-- **Unconditional non-degenerate intended-domain witness for Section 4**: for `m = 2, n = 1`
and the upper-triangular matrix `A₁ = diag(1, 0)`, the quadratic hash `f(x₁, x₂) = x₁` is
balanced (`C₀ = C₁ = 2`), the phase states are orthonormal, an explicit uncomputation unitary `W`
exists, and Step 4 + Step 6 recover `|⚡₁'⟩` with exact probability `1/2` per trial. -/
theorem witness_balanced_quadHash_attack :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      fun _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let f := quadHash A
    let y : Fin 1 → ZMod 2 := fun _ ↦ 1
    IsUpperTriangular (A 0) ∧
      (∀ z : Fin 1 → ZMod 2, fiberCount f z = 2 ^ (2 - 1)) ∧
      Orthonormal ℂ (phaseState f) ∧
      (∃ W ∈ unitaryGroup ((Fin 1 → ZMod 2) × (Fin 2 → ZMod 2)) ℂ,
        WithLp.toLp 2 (W *ᵥ (entangledKernelPhaseState f y).ofLp) =
          WithLp.toLp 2 (fun p ↦
            (ket (0 : Fin 1 → ZMod 2)).ofLp p.1 * (zeroOrYState f y).ofLp p.2)) ∧
      measureProb (hashEvalState f (zeroOrYState f y))
        (Finset.univ.filter fun p : (Fin 2 → ZMod 2) × (Fin 1 → ZMod 2) ↦ p.2 = y) =
          1 / 2 := by
  intro A f y
  have hUT : IsUpperTriangular (A 0) := by
    intro i j hji
    have hi0 : i ≠ 0 := by intro h; subst h; exact absurd hji (Fin.not_lt_zero _)
    simp [A, hi0]
  have hf_val : ∀ x : Fin 2 → ZMod 2, f x = fun _ ↦ x 0 := by
    intro x; ext i; fin_cases i
    simp only [f, quadHash, f2Dot_eq_sum, Matrix.mulVec, dotProduct, A, Matrix.of_apply,
      Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    simp only [h10, false_and, ↓reduceIte, zero_mul, add_zero, mul_zero]
    rcases zmod2_eq_zero_or_one (x 0) with h | h <;> simp [h]
  have hbal : ∀ z : Fin 1 → ZMod 2, fiberCount f z = 2 ^ (2 - 1) := by
    intro z
    have hfilt : (Finset.univ.filter fun x : Fin 2 → ZMod 2 ↦ f x = z) =
        {![z 0, 0], ![z 0, 1]} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hf_val]
      have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
      constructor
      · intro h
        have h0 : x 0 = z 0 := congrFun h 0
        rw [hx, h0]
        rcases zmod2_eq_zero_or_one (x 1) with hb | hb
        · exact Or.inl (by rw [hb])
        · exact Or.inr (by rw [hb])
      · rintro (rfl | rfl) <;> ext i <;> fin_cases i <;> rfl
    rw [fiberCount, hfilt, Finset.card_pair]
    · norm_num
    · intro h
      have h1 := congrFun h 1
      simp at h1
  have hy_ne : y ≠ 0 := by intro h; exact absurd (congrFun h 0) (by decide)
  refine ⟨hUT, hbal, orthonormal_phaseState_of_balanced f (by omega) hbal, ?_, ?_⟩
  · refine ⟨1, (unitaryGroup _ ℂ).one_mem, ?_⟩
    refine attack_step4_exact_of_uncompute f (by omega) hbal hy_ne 1 ?_
    intro r hr
    have hr0 : r = 0 := by
      ext i; fin_cases i
      have hdot : r 0 * 1 = 0 := by
        simpa [f2Dot_eq_sum, y, Fin.sum_univ_one] using hr
      simpa using hdot
    subst hr0
    simp
  · rw [measureProb_secondRegister_eq f hy_ne, hbal 0, hbal y]
    norm_num

end ZhandryCryptanalysis

end Papers.arxiv_2205_10488
