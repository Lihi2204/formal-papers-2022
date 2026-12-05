module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinying Li, Yun Shang, "Improvement of
   quantum walk-based search algorithms in single marked vertex graphs", arXiv:2209.04162,
   https://arxiv.org/abs/2209.04162. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2209_04162.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Szegedy Quantum Walk Operator and Spectral Decomposition (Lemma 2)

This module formalizes the bipartite quantum walk operator `W(P) = V(P)† · S · V(P) · R_{v₀}`
on `Λ_V ⊗ Λ_V` (`main.tex:144-156`) and its complete spectral decomposition in terms of the
discriminant matrix `D(P)` (**Lemma 2**, `lem:spectrum`, `main.tex:403-411`):

* Explicit real Householder unitary `householderUnitary` mapping `|v₀⟩` to any real unit vector
  `u` (also reused to construct the state-preparation unitary `V_q` in quantum fast-forwarding).
* Unitary state-preparation operator `walkPrepare` (`V(P)`), swap operator `swapUnitary` (`S`),
  reflection operator `reflectInit` (`R_{v₀}`), and quantum walk operator `walkOperator` (`W(P)`).
* Fundamental discriminant projection identity `projInit v₀ (W(P) (|ψ⟩ ⊗ |v₀⟩)) = D(P)|ψ⟩ ⊗ |v₀⟩`
  and the `1`-eigenvector identity `W(P) (|π⟩ ⊗ |v₀⟩) = |π⟩ ⊗ |v₀⟩` (`main.tex:170, 602-612`).
* **Lemma 2 (`lem:spectrum`)**: Every real eigenvalue `λ_k` of `D(P)` lies in `[-1, 1]` (and in
  `[0, 1]` when `P` is positive semidefinite); writing `λ_k = cos φ_k`, `W(P)` leaves invariant
  the mutually orthogonal subspaces `ℬ_k = span{|v_k⟩|v₀⟩, |v_k^⊥⟩}` on which
  `W(P) |Ψ_k^±⟩ = e^{± i φ_k} |Ψ_k^±⟩` and
  `projInit v₀ (W(P)^l (|v_k⟩|v₀⟩)) = cos(l φ_k) |v_k⟩|v₀⟩`.
-/

public section

namespace Papers.arxiv_2209_04162

open Cslib.Probability Cslib.Probability.MarkovChain Cslib.Quantum Matrix
open Finset BigOperators

section MatrixActionHelpers

variable {ι : Type*} [Fintype ι]

/-- Apply a matrix `A : Matrix ι ι ℂ` to a state vector in `EuclideanSpace ℂ ι`. -/
noncomputable def applyMatrix (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (A *ᵥ ψ.ofLp)

/-- Coordinate formula for `applyMatrix`. -/
@[simp]
theorem applyMatrix_apply (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) (i : ι) :
    (applyMatrix A ψ).ofLp i = (A *ᵥ ψ.ofLp) i := by
  rfl

/-- `applyMatrix 1` is the identity. -/
@[simp]
theorem applyMatrix_one [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) :
    applyMatrix (1 : Matrix ι ι ℂ) ψ = ψ := by
  ext i
  simp [applyMatrix_apply]

/-- `applyMatrix` is multiplicative in the matrix argument. -/
theorem applyMatrix_mul (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    applyMatrix (A * B) ψ = applyMatrix A (applyMatrix B ψ) := by
  ext i
  change ((A * B) *ᵥ ψ.ofLp) i = (A *ᵥ (B *ᵥ ψ.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- `applyMatrix` is additive in the vector argument. -/
theorem applyMatrix_add (A : Matrix ι ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    applyMatrix A (ψ + φ) = applyMatrix A ψ + applyMatrix A φ := by
  ext i
  simp [applyMatrix_apply, Matrix.mulVec_add]

/-- `applyMatrix` preserves scalar multiplication. -/
theorem applyMatrix_smul (A : Matrix ι ι ℂ) (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    applyMatrix A (c • ψ) = c • applyMatrix A ψ := by
  ext i
  simp [applyMatrix_apply, Matrix.mulVec_smul]

/-- `applyMatrix` distributes over finite sums of vectors. -/
theorem applyMatrix_sum {κ : Type*} (s : Finset κ) (A : Matrix ι ι ℂ)
    (f : κ → EuclideanSpace ℂ ι) :
    applyMatrix A (∑ k ∈ s, f k) = ∑ k ∈ s, applyMatrix A (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i
    simp [applyMatrix_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, applyMatrix_add, ih, Finset.sum_insert ha]

/-- `applyMatrix` preserves `0`. -/
@[simp]
theorem applyMatrix_zero (A : Matrix ι ι ℂ) : applyMatrix A 0 = 0 := by
  ext i
  simp [applyMatrix_apply]

/-- `applyMatrix` preserves negation. -/
theorem applyMatrix_neg (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    applyMatrix A (-ψ) = -applyMatrix A ψ := by
  ext i
  simp [applyMatrix_apply, Matrix.mulVec_neg]

/-- `applyMatrix` preserves subtraction. -/
theorem applyMatrix_sub (A : Matrix ι ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    applyMatrix A (ψ - φ) = applyMatrix A ψ - applyMatrix A φ := by
  ext i
  simp [applyMatrix_apply, Matrix.mulVec_sub]

/-- Adjoint inner-product law for `applyMatrix`: `⟪ψ, A φ⟫ = ⟪Aᴴ ψ, φ⟫`. -/
theorem inner_applyMatrix (A : Matrix ι ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    inner ℂ ψ (applyMatrix A φ) = inner ℂ (applyMatrix A.conjTranspose ψ) φ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (A *ᵥ φ.ofLp) ⬝ᵥ star ψ.ofLp = φ.ofLp ⬝ᵥ star (Aᴴ *ᵥ ψ.ofLp)
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, dotProduct_comm (A *ᵥ φ.ofLp),
    Matrix.dotProduct_mulVec, dotProduct_comm]

/-- Unitary matrices preserve inner products on `EuclideanSpace ℂ ι`. -/
theorem inner_applyMatrix_unitary [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ)
    (ψ φ : EuclideanSpace ℂ ι) :
    inner ℂ (applyMatrix (U : Matrix ι ι ℂ) ψ) (applyMatrix (U : Matrix ι ι ℂ) φ) =
      inner ℂ ψ φ := by
  rw [inner_applyMatrix, ← applyMatrix_mul]
  have hU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [hU, applyMatrix_one]

/-- Unitary matrices preserve Euclidean norms on `EuclideanSpace ℂ ι`. -/
theorem norm_applyMatrix_unitary [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    ‖applyMatrix (U : Matrix ι ι ℂ) ψ‖ = ‖ψ‖ := by
  have h := inner_applyMatrix_unitary U ψ ψ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖applyMatrix (U : Matrix ι ι ℂ) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg (applyMatrix (U : Matrix ι ι ℂ) ψ), norm_nonneg ψ]

/-- Unitary matrices preserve powers under `applyMatrix`. -/
theorem applyMatrix_unitary_pow [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ) (n : ℕ)
    (ψ : EuclideanSpace ℂ ι) :
    applyMatrix ((U ^ n : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) ψ =
      applyMatrix ((U : Matrix ι ι ℂ) ^ n) ψ := by
  rfl

end MatrixActionHelpers

section Householder

variable {ι : Type*} [DecidableEq ι]

/-- Real Householder reflection matrix mapping the standard basis vector `e_{v₀}` to a real
unit vector `u` (`∑ y, (u y)^2 = 1`). -/
noncomputable def householderRealMatrix (u : ι → ℝ) (v₀ : ι) : Matrix ι ι ℝ :=
  if u v₀ = 1 then
    1
  else
    Matrix.of fun i j ↦
      (if i = j then 1 else 0) -
        (u i - if i = v₀ then 1 else 0) * (u j - if j = v₀ then 1 else 0) / (1 - u v₀)

/-- Entry formula for `householderRealMatrix` when `u v₀ ≠ 1`. -/
theorem householderRealMatrix_apply_of_ne {u : ι → ℝ} (v₀ : ι) (hne : u v₀ ≠ 1) (i j : ι) :
    householderRealMatrix u v₀ i j =
      (if i = j then 1 else 0) -
        (u i - if i = v₀ then 1 else 0) * (u j - if j = v₀ then 1 else 0) / (1 - u v₀) := by
  unfold householderRealMatrix
  simp only [hne, ↓reduceIte, Matrix.of_apply]

/-- `householderRealMatrix` is symmetric. -/
theorem householderRealMatrix_transpose (u : ι → ℝ) (v₀ : ι) :
    (householderRealMatrix u v₀)ᵀ = householderRealMatrix u v₀ := by
  unfold householderRealMatrix
  split_ifs
  · exact Matrix.transpose_one
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      ring

/-- `householderRealMatrix` is involutive (`H * H = 1`) whenever `u` is a unit vector. -/
theorem householderRealMatrix_mul_self [Fintype ι] {u : ι → ℝ} (v₀ : ι)
    (hu : ∑ y : ι, u y ^ 2 = 1) :
    householderRealMatrix u v₀ * householderRealMatrix u v₀ = 1 := by
  unfold householderRealMatrix
  split_ifs with h1
  · simp
  · have hle : u v₀ ^ 2 ≤ 1 := by
      rw [← hu]
      exact Finset.single_le_sum (f := fun y ↦ u y ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ v₀)
    have hlt : u v₀ < 1 := by
      have hle1 : u v₀ ≤ 1 := by nlinarith
      exact lt_of_le_of_ne hle1 h1
    have hc : 1 - u v₀ ≠ 0 := (sub_pos.mpr hlt).ne'
    let w : ι → ℝ := fun i ↦ u i - if i = v₀ then 1 else 0
    have hw_sq : ∑ j : ι, w j ^ 2 = 2 * (1 - u v₀) := by
      have hterm : ∀ j : ι, w j ^ 2 = u j ^ 2 - 2 * (if j = v₀ then u j else 0) +
          (if j = v₀ then 1 else 0) := by
        intro j
        dsimp [w]
        split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq', Finset.sum_ite_eq', hu]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ j : ι,
        ((if i = j then (1 : ℝ) else 0) - w i * w j / (1 - u v₀)) *
          ((if j = k then (1 : ℝ) else 0) - w j * w k / (1 - u v₀)) =
        (if j = i then (if j = k then (1 : ℝ) else 0) else 0) -
          (if j = i then w j * w k / (1 - u v₀) else 0) -
          (if j = k then w i * w j / (1 - u v₀) else 0) +
          w i * w k / (1 - u v₀) ^ 2 * w j ^ 2 := by
      intro j
      by_cases hji : j = i <;> by_cases hjk : j = k
      · subst hji; subst hjk
        simp only [↓reduceIte]
        field_simp [hc]; ring
      · subst hji
        simp only [hjk, ↓reduceIte]
        field_simp [hc]; ring
      · subst hjk
        have hij : i ≠ j := Ne.symm hji
        simp only [hij, hji, ↓reduceIte]
        field_simp [hc]; ring
      · have hij : i ≠ j := Ne.symm hji
        simp only [hij, hji, hjk, ↓reduceIte]
        field_simp [hc]; ring
    change ∑ j : ι, ((if i = j then (1 : ℝ) else 0) - w i * w j / (1 - u v₀)) *
      ((if j = k then (1 : ℝ) else 0) - w j * w k / (1 - u v₀)) = if i = k then 1 else 0
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq', hw_sq]
    simp only [Finset.mem_univ, ↓reduceIte]
    field_simp [hc]
    ring

/-- The column `v₀` of `householderRealMatrix u v₀` equals `u` whenever `∑ y, (u y)^2 = 1`. -/
theorem householderRealMatrix_apply_col [Fintype ι] {u : ι → ℝ} (v₀ : ι)
    (hu : ∑ y : ι, u y ^ 2 = 1) (i : ι) : householderRealMatrix u v₀ i v₀ = u i := by
  unfold householderRealMatrix
  split_ifs with h1
  · rw [Matrix.one_apply]
    by_cases hi : i = v₀
    · subst hi; simp [h1]
    · simp only [hi, ↓reduceIte]
      have hrest : ∑ y ∈ Finset.univ.erase v₀, u y ^ 2 = 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun y ↦ u y ^ 2) (Finset.mem_univ v₀)
        rw [h1, one_pow] at hsplit
        linarith
      have hi0 : u i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hrest i
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      exact (sq_eq_zero_iff.mp hi0).symm
  · have hle : u v₀ ^ 2 ≤ 1 := by
      rw [← hu]
      exact Finset.single_le_sum (f := fun y ↦ u y ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ v₀)
    have hc : 1 - u v₀ ≠ 0 := by
      have hle1 : u v₀ ≤ 1 := by nlinarith
      exact (sub_pos.mpr (lt_of_le_of_ne hle1 h1)).ne'
    simp only [Matrix.of_apply, ↓reduceIte]
    by_cases hi : i = v₀
    · subst hi
      simp only [↓reduceIte]
      field_simp [hc]
      ring
    · simp only [hi, ↓reduceIte]
      field_simp [hc]
      ring

/-- Complex unitary matrix obtained from the real Householder reflection mapping `|v₀⟩` to `u`. -/
noncomputable def householderUnitary [Fintype ι] (u : ι → ℝ) (v₀ : ι)
    (hu : ∑ y : ι, u y ^ 2 = 1) : Matrix.unitaryGroup ι ℂ :=
  ⟨(householderRealMatrix u v₀).map Complex.ofReal, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hstar : star ((householderRealMatrix u v₀).map Complex.ofReal) =
        (householderRealMatrix u v₀).map Complex.ofReal := by
      ext i j
      simp only [Matrix.star_apply, Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal]
      have h := congrFun (congrFun (householderRealMatrix_transpose u v₀) i) j
      simp only [Matrix.transpose_apply] at h
      exact congrArg Complex.ofReal h
    rw [hstar]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    have hmul := congrFun (congrFun (householderRealMatrix_mul_self v₀ hu) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    rw [hmul]
    by_cases hij : i = j <;> simp [hij]⟩

/-- Action of `householderUnitary` on the basis ket `|v₀⟩`: maps `|v₀⟩` to `∑ i, u i |i⟩`. -/
theorem applyMatrix_householderUnitary_ket [Fintype ι] (u : ι → ℝ) (v₀ : ι)
    (hu : ∑ y : ι, u y ^ 2 = 1) :
    applyMatrix (householderUnitary u v₀ hu : Matrix ι ι ℂ) (ket v₀) =
      WithLp.toLp 2 (fun i ↦ (u i : ℂ)) := by
  ext i
  rw [applyMatrix_apply, Matrix.mulVec, dotProduct]
  have hterm : ∀ j : ι, (householderUnitary u v₀ hu : Matrix ι ι ℂ) i j * (ket v₀).ofLp j =
      if j = v₀ then (householderRealMatrix u v₀ i v₀ : ℂ) else 0 := by
    intro j
    rw [ket_apply]
    by_cases hj : j = v₀
    · subst hj
      simp only [↓reduceIte, mul_one]
      rfl
    · simp [hj]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  exact congrArg Complex.ofReal (householderRealMatrix_apply_col v₀ hu i)

end Householder

section QuantumWalkOperator

variable {V : Type*}

/-- Unit-norm proof for the square-root transition amplitudes of a Markov chain row. -/
private theorem sum_sq_sqrt_step [Fintype V] (P : MarkovChain V) (x : V) :
    ∑ y : V, Real.sqrt (P x y).toReal ^ 2 = 1 := by
  simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]
  exact Cslib.Probability.PMF.sum_toReal (P x)

/-- State-preparation unitary `V(P)` on `Λ_V ⊗ Λ_V` satisfying
`V(P) (|x⟩ ⊗ |v₀⟩) = |x⟩ ⊗ ∑_y √(P_{x,y}) |y⟩` (`main.tex:147`). -/
noncomputable def walkPrepare [Fintype V] [DecidableEq V] (P : MarkovChain V) (v₀ : V) :
    Matrix.unitaryGroup (V × V) ℂ :=
  ⟨Matrix.of fun p q ↦
      if p.1 = q.1 then
        (householderRealMatrix (fun z ↦ Real.sqrt (P p.1 z).toReal) v₀ p.2 q.2 : ℂ)
      else 0,
    by
      rw [Matrix.mem_unitaryGroup_iff]
      ext ⟨x, y⟩ ⟨x', y'⟩
      rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
      have hinner : ∀ a b : V,
          (if x = a then
              (householderRealMatrix (fun z ↦ Real.sqrt (P x z).toReal) v₀ y b : ℂ) else 0) *
            star (if x' = a then
              (householderRealMatrix (fun z ↦ Real.sqrt (P x' z).toReal) v₀ y' b : ℂ) else 0) =
          if a = x then
            (if x = x' then
              ((householderRealMatrix (fun z ↦ Real.sqrt (P x z).toReal) v₀ y b *
                householderRealMatrix (fun z ↦ Real.sqrt (P x z).toReal) v₀ b y' : ℝ) : ℂ)
            else 0)
          else 0 := by
        intro a b
        by_cases hax : a = x
        · subst hax
          by_cases hxx' : a = x'
          · subst hxx'
            simp only [↓reduceIte, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
            congr 2
            have htr := congrFun (congrFun (householderRealMatrix_transpose
              (fun z ↦ Real.sqrt (P a z).toReal) v₀) b) y'
            simpa only [Matrix.transpose_apply] using htr
          · have hx'a : x' ≠ a := Ne.symm hxx'
            simp [hxx', hx'a]
        · have hxa : x ≠ a := Ne.symm hax
          simp [hax, hxa]
      simp only [Matrix.star_apply, Matrix.of_apply]
      simp_rw [hinner]
      rw [Finset.sum_eq_single x (fun a _ hax ↦ by simp [hax]) (by simp)]
      simp only [↓reduceIte]
      by_cases hxx' : x = x'
      · subst hxx'
        simp only [↓reduceIte, Prod.mk.injEq, true_and]
        rw [← Complex.ofReal_sum]
        have hmul := congrFun (congrFun
          (householderRealMatrix_mul_self v₀ (sum_sq_sqrt_step P x)) y) y'
        rw [Matrix.mul_apply, Matrix.one_apply] at hmul
        rw [hmul]
        split_ifs <;> simp
      · simp [hxx']⟩

/-- Action of `V(P)` on `|x⟩ ⊗ |v₀⟩`: `V(P) (|x⟩ ⊗ |v₀⟩) = |x⟩ ⊗ ∑_y √(P_{x,y}) |y⟩`
(`main.tex:147`). -/
theorem walkPrepare_apply_ket [Fintype V] [DecidableEq V] (P : MarkovChain V) (v₀ x : V) :
    applyMatrix (walkPrepare P v₀ : Matrix (V × V) (V × V) ℂ) (prodState (ket x) (ket v₀)) =
      prodState (ket x) (WithLp.toLp 2 fun y ↦ (Real.sqrt (P x y).toReal : ℂ)) := by
  ext ⟨a, b⟩
  rw [applyMatrix_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hterm : ∀ x' y' : V,
      (walkPrepare P v₀ : Matrix (V × V) (V × V) ℂ) (a, b) (x', y') *
        (prodState (ket x) (ket v₀)).ofLp (x', y') =
      if x' = x then (if y' = v₀ then
        (if a = x then (householderRealMatrix (fun z ↦ Real.sqrt (P a z).toReal) v₀ b v₀ : ℂ)
          else 0)
      else 0) else 0 := by
    intro x' y'
    rw [prodState_apply, ket_apply, ket_apply]
    change (if a = x' then
      (householderRealMatrix (fun z ↦ Real.sqrt (P a z).toReal) v₀ b y' : ℂ) else 0) *
        ((if x' = x then (1 : ℂ) else 0) * (if y' = v₀ then (1 : ℂ) else 0)) = _
    by_cases hx' : x' = x <;> by_cases hy' : y' = v₀
    · subst hx'; subst hy'
      simp
    · subst hx'; simp [hy']
    · subst hy'; simp [hx']
    · simp [hx', hy']
  simp_rw [hterm]
  rw [Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [hx']) (by simp)]
  simp only [↓reduceIte, prodState_apply, ket_apply]
  rw [Finset.sum_eq_single v₀ (fun y' _ hy' ↦ by simp [hy']) (by simp)]
  simp only [↓reduceIte]
  by_cases hax : a = x
  · subst hax
    simp only [↓reduceIte, one_mul]
    exact congrArg Complex.ofReal
      (householderRealMatrix_apply_col v₀ (sum_sq_sqrt_step P a) b)
  · simp [hax]

/-- The unitary swap operator `S` on `Λ_V ⊗ Λ_V`: `S |x⟩|y⟩ = |y⟩|x⟩` (`main.tex:150`). -/
noncomputable def swapUnitary [Fintype V] [DecidableEq V] : Matrix.unitaryGroup (V × V) ℂ :=
  ⟨Matrix.of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨x, y⟩ ⟨x', y'⟩
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    simp only [Matrix.star_apply, Matrix.of_apply]
    have hterm : ∀ a b : V,
        (if x = b ∧ y = a then (1 : ℂ) else 0) *
          star (if x' = b ∧ y' = a then (1 : ℂ) else 0) =
        if a = y then (if b = x then (if x' = x ∧ y' = y then 1 else 0) else 0) else 0 := by
      intro a b
      by_cases hay : a = y <;> by_cases hbx : b = x
      · subst hay; subst hbx
        by_cases h : x' = b ∧ y' = a <;> simp [h]
      · subst hay; simp [hbx, Ne.symm hbx]
      · subst hbx; simp [hay, Ne.symm hay]
      · simp [hay, Ne.symm hay, Ne.symm hbx]
    simp_rw [hterm]
    rw [Finset.sum_eq_single y (fun a _ hay ↦ by simp [hay]) (by simp)]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single x (fun b _ hbx ↦ by simp [hbx]) (by simp)]
    simp only [↓reduceIte, Prod.mk.injEq]
    by_cases h : x = x' ∧ y = y'
    · rcases h with ⟨rfl, rfl⟩
      simp
    · have h' : ¬(x' = x ∧ y' = y) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
      simp [h, h']⟩

/-- `swapUnitary` is self-adjoint (`star S = S`). -/
theorem swapUnitary_star [Fintype V] [DecidableEq V] :
    star (swapUnitary : Matrix.unitaryGroup (V × V) ℂ) = swapUnitary := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  change star (if x' = y ∧ y' = x then (1 : ℂ) else 0) = if x = y' ∧ y = x' then 1 else 0
  by_cases h : x = y' ∧ y = x'
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have h' : ¬(x' = y ∧ y' = x) := fun ⟨h1, h2⟩ ↦ h ⟨h2.symm, h1.symm⟩
    simp [h, h']

/-- `swapUnitary` is an involution (`S * S = 1`). -/
theorem swapUnitary_mul_self [Fintype V] [DecidableEq V] :
    (swapUnitary : Matrix.unitaryGroup (V × V) ℂ) * swapUnitary = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp (swapUnitary (V := V)).2
  ext p q
  have hst : star (swapUnitary (V := V) : Matrix (V × V) (V × V) ℂ) =
      (swapUnitary (V := V) : Matrix (V × V) (V × V) ℂ) :=
    congrArg Subtype.val (swapUnitary_star (V := V))
  rw [hst] at h
  exact congrFun (congrFun h p) q

/-- The reflection operator `R_{v₀} = I ⊗ (2 |v₀⟩⟨v₀| - I)` on `Λ_V ⊗ Λ_V` (`main.tex:155`). -/
noncomputable def reflectInit [Fintype V] [DecidableEq V] (v₀ : V) :
    Matrix.unitaryGroup (V × V) ℂ :=
  ⟨Matrix.of fun p q ↦ if p = q then (if p.2 = v₀ then 1 else -1) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    have hterm : ∀ r : V × V,
        (if p = r then (if p.2 = v₀ then (1 : ℂ) else -1) else 0) *
          star (if q = r then (if q.2 = v₀ then (1 : ℂ) else -1) else 0) =
        if r = p then (if q = p then 1 else 0) else 0 := by
      intro r
      by_cases hrp : r = p
      · subst hrp
        by_cases hqp : q = r
        · subst hqp; by_cases hv : q.2 = v₀ <;> simp [hv]
        · simp [hqp]
      · simp [hrp, Ne.symm hrp]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Ne.symm hpq]⟩

/-- Action of `reflectInit v₀` on a state `Ψ`: keeps `y = v₀` coordinates and negates `y ≠ v₀`. -/
theorem reflectInit_apply [Fintype V] [DecidableEq V] (v₀ : V) (Ψ : EuclideanSpace ℂ (V × V))
    (p : V × V) :
    (applyMatrix (reflectInit v₀ : Matrix (V × V) (V × V) ℂ) Ψ).ofLp p =
      (if p.2 = v₀ then 1 else -1) * Ψ.ofLp p := by
  rw [applyMatrix_apply, Matrix.mulVec, dotProduct]
  have hterm : ∀ q : V × V,
      (reflectInit v₀ : Matrix (V × V) (V × V) ℂ) p q * Ψ.ofLp q =
        if q = p then (if p.2 = v₀ then 1 else -1) * Ψ.ofLp p else 0 := by
    intro q
    change (if p = q then (if p.2 = v₀ then (1 : ℂ) else -1) else 0) * Ψ.ofLp q = _
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [hqp, Ne.symm hqp]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- `reflectInit v₀` fixes any product state `|ψ⟩ ⊗ |v₀⟩`. -/
theorem reflectInit_prodState_init [Fintype V] [DecidableEq V] (v₀ : V)
    (ψ : EuclideanSpace ℂ V) :
    applyMatrix (reflectInit v₀ : Matrix (V × V) (V × V) ℂ) (prodState ψ (ket v₀)) =
      prodState ψ (ket v₀) := by
  ext ⟨x, y⟩
  rw [reflectInit_apply, prodState_apply, ket_apply]
  by_cases hy : y = v₀ <;> simp [hy]

/-- The **conjugate swap reflection** `U₁(P) = V(P)† · S · V(P)` on `Λ_V ⊗ Λ_V`. -/
noncomputable def walkReflection [Fintype V] [DecidableEq V] (P : MarkovChain V) (v₀ : V) :
    Matrix.unitaryGroup (V × V) ℂ :=
  star (walkPrepare P v₀) * swapUnitary * walkPrepare P v₀

/-- `walkReflection P v₀` is self-adjoint (`U₁† = U₁`). -/
theorem walkReflection_star [Fintype V] [DecidableEq V] (P : MarkovChain V) (v₀ : V) :
    star (walkReflection P v₀) = walkReflection P v₀ := by
  unfold walkReflection
  simp [mul_assoc, swapUnitary_star]

/-- `walkReflection P v₀` is an involution (`U₁ * U₁ = 1`). -/
theorem walkReflection_mul_self [Fintype V] [DecidableEq V] (P : MarkovChain V) (v₀ : V) :
    walkReflection P v₀ * walkReflection P v₀ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp (walkReflection P v₀).2
  ext p q
  have hst : star (walkReflection P v₀ : Matrix (V × V) (V × V) ℂ) =
      (walkReflection P v₀ : Matrix (V × V) (V × V) ℂ) :=
    congrArg Subtype.val (walkReflection_star P v₀)
  rw [hst] at h
  exact congrFun (congrFun h p) q

/-- The **Szegedy quantum walk operator** `W(P) = V(P)† · S · V(P) · R_{v₀}` on `Λ_V ⊗ Λ_V`
(`main.tex:144`). -/
noncomputable def walkOperator [Fintype V] [DecidableEq V] (P : MarkovChain V) (v₀ : V) :
    Matrix.unitaryGroup (V × V) ℂ :=
  walkReflection P v₀ * reflectInit v₀

/-- Orthogonal projection `Π_{v₀} = I ⊗ |v₀⟩⟨v₀|` onto `Λ_V ⊗ ℂ|v₀⟩`. -/
noncomputable def projInit [DecidableEq V] (v₀ : V) (Ψ : EuclideanSpace ℂ (V × V)) :
    EuclideanSpace ℂ (V × V) :=
  WithLp.toLp 2 fun p ↦ if p.2 = v₀ then Ψ.ofLp p else 0

/-- Coordinate formula for `projInit`. -/
@[simp]
theorem projInit_apply [DecidableEq V] (v₀ : V) (Ψ : EuclideanSpace ℂ (V × V)) (p : V × V) :
    (projInit v₀ Ψ).ofLp p = if p.2 = v₀ then Ψ.ofLp p else 0 := by
  rfl

/-- `projInit v₀` is linear (additive). -/
theorem projInit_add [DecidableEq V] (v₀ : V) (Ψ Φ : EuclideanSpace ℂ (V × V)) :
    projInit v₀ (Ψ + Φ) = projInit v₀ Ψ + projInit v₀ Φ := by
  ext p
  simp only [PiLp.add_apply, projInit_apply]
  split_ifs <;> simp

/-- `projInit v₀` is linear (homogeneous). -/
theorem projInit_smul [DecidableEq V] (v₀ : V) (c : ℂ) (Ψ : EuclideanSpace ℂ (V × V)) :
    projInit v₀ (c • Ψ) = c • projInit v₀ Ψ := by
  ext p
  simp only [PiLp.smul_apply, smul_eq_mul, projInit_apply]
  split_ifs <;> simp

/-- `projInit v₀` fixes `|ψ⟩ ⊗ |v₀⟩`. -/
theorem projInit_prodState_init [DecidableEq V] (v₀ : V) (ψ : EuclideanSpace ℂ V) :
    projInit v₀ (prodState ψ (ket v₀)) = prodState ψ (ket v₀) := by
  ext ⟨x, y⟩
  simp only [projInit_apply, prodState_apply, ket_apply]
  by_cases hy : y = v₀ <;> simp [hy]

/-- `projInit v₀` does not increase norm. -/
theorem norm_projInit_le [Fintype V] [DecidableEq V] (v₀ : V) (Ψ : EuclideanSpace ℂ (V × V)) :
    ‖projInit v₀ Ψ‖ ≤ ‖Ψ‖ := by
  have hsq : ‖projInit v₀ Ψ‖ ^ 2 ≤ ‖Ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [projInit_apply]
    split_ifs
    · exact le_rfl
    · simp
  nlinarith [norm_nonneg (projInit v₀ Ψ), norm_nonneg Ψ]

/-- Pythagorean decomposition `‖Ψ‖² = ‖projInit v₀ Ψ‖² + ‖Ψ - projInit v₀ Ψ‖²`. -/
theorem norm_sq_eq_projInit_add_compl [Fintype V] [DecidableEq V] (v₀ : V)
    (Ψ : EuclideanSpace ℂ (V × V)) :
    ‖Ψ‖ ^ 2 = ‖projInit v₀ Ψ‖ ^ 2 + ‖Ψ - projInit v₀ Ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [PiLp.sub_apply, projInit_apply]
  by_cases hp : p.2 = v₀ <;> simp [hp]

/-- Relation between `reflectInit v₀` and `projInit v₀`:
`R_{v₀} Ψ = 2 · projInit v₀ Ψ - Ψ`. -/
theorem reflectInit_eq_two_projInit_sub [Fintype V] [DecidableEq V] (v₀ : V)
    (Ψ : EuclideanSpace ℂ (V × V)) :
    applyMatrix (reflectInit v₀ : Matrix (V × V) (V × V) ℂ) Ψ = 2 • projInit v₀ Ψ - Ψ := by
  ext p
  simp only [reflectInit_apply, PiLp.sub_apply, PiLp.smul_apply, projInit_apply,
    nsmul_eq_mul, Nat.cast_ofNat]
  by_cases hp : p.2 = v₀
  · simp [hp]; ring
  · simp [hp]

/-- If `projInit v₀ Ψ = 0`, then `R_{v₀} Ψ = -Ψ`. -/
theorem reflectInit_of_projInit_eq_zero [Fintype V] [DecidableEq V] {v₀ : V}
    {Ψ : EuclideanSpace ℂ (V × V)} (h : projInit v₀ Ψ = 0) :
    applyMatrix (reflectInit v₀ : Matrix (V × V) (V × V) ℂ) Ψ = -Ψ := by
  rw [reflectInit_eq_two_projInit_sub, h]
  simp

/-- **Fundamental Discriminant Block Identity**: For every `x, y ∈ V`,
`⟨x, v₀ | U₁(P) | y, v₀⟩ = D(P)_{x,y}`. -/
theorem inner_walkReflection_ket [Fintype V] [DecidableEq V] (P : MarkovChain V) (v₀ x y : V) :
    inner ℂ (prodState (ket x) (ket v₀))
      (applyMatrix (walkReflection P v₀ : Matrix (V × V) (V × V) ℂ)
        (prodState (ket y) (ket v₀))) =
      (discriminantMatrix P x y : ℂ) := by
  have h1 : applyMatrix (walkReflection P v₀ : Matrix (V × V) (V × V) ℂ)
      (prodState (ket y) (ket v₀)) =
      applyMatrix (star (walkPrepare P v₀ : Matrix (V × V) (V × V) ℂ))
        (applyMatrix (swapUnitary (V := V) : Matrix (V × V) (V × V) ℂ)
          (applyMatrix (walkPrepare P v₀ : Matrix (V × V) (V × V) ℂ)
            (prodState (ket y) (ket v₀)))) := by
    simp only [walkReflection, Submonoid.coe_mul, applyMatrix_mul]
    rfl
  rw [h1, inner_applyMatrix, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
    walkPrepare_apply_ket, walkPrepare_apply_ket]
  have hswap : applyMatrix (swapUnitary (V := V) : Matrix (V × V) (V × V) ℂ)
      (prodState (ket y) (WithLp.toLp 2 fun z ↦ (Real.sqrt (P y z).toReal : ℂ))) =
      prodState (WithLp.toLp 2 fun z ↦ (Real.sqrt (P y z).toReal : ℂ)) (ket y) := by
    ext ⟨a, b⟩
    rw [applyMatrix_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hterm : ∀ u w : V,
        (swapUnitary (V := V) : Matrix (V × V) (V × V) ℂ) (a, b) (u, w) *
          (prodState (ket y) (WithLp.toLp 2 fun z ↦ (Real.sqrt (P y z).toReal : ℂ))).ofLp (u, w) =
        if u = b then (if w = a then
          (if b = y then (Real.sqrt (P y a).toReal : ℂ) else 0) else 0) else 0 := by
      intro u w
      rw [prodState_apply, ket_apply]
      change (if a = w ∧ b = u then (1 : ℂ) else 0) *
        ((if u = y then (1 : ℂ) else 0) * (Real.sqrt (P y w).toReal : ℂ)) = _
      by_cases hub : u = b <;> by_cases hwa : w = a
      · subst hub; subst hwa; by_cases hby : u = y <;> simp [hby]
      · subst hub; simp [hwa, Ne.symm hwa]
      · subst hwa; simp [hub, Ne.symm hub]
      · simp [hub, Ne.symm hub, Ne.symm hwa]
    simp_rw [hterm]
    rw [Finset.sum_eq_single b (fun u _ hub ↦ by simp [hub]) (by simp)]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a (fun w _ hwa ↦ by simp [hwa]) (by simp)]
    simp only [↓reduceIte, prodState_apply, ket_apply]
    by_cases hby : b = y <;> simp [hby]
  rw [hswap, inner_prodState, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
  have hleft : ∑ a : V, (Real.sqrt (P y a).toReal : ℂ) * star ((ket x).ofLp a) =
      (Real.sqrt (P y x).toReal : ℂ) := by
    have hterm : ∀ a : V, (Real.sqrt (P y a).toReal : ℂ) * star ((ket x).ofLp a) =
        if a = x then (Real.sqrt (P y x).toReal : ℂ) else 0 := by
      intro a
      by_cases hax : a = x
      · subst hax; simp [ket_apply]
      · simp [ket_apply, hax]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  have hright : ∑ b : V, (ket y).ofLp b * star (Real.sqrt (P x b).toReal : ℂ) =
      (Real.sqrt (P x y).toReal : ℂ) := by
    have hterm : ∀ b : V, (ket y).ofLp b * star (Real.sqrt (P x b).toReal : ℂ) =
        if b = y then (Real.sqrt (P x y).toReal : ℂ) else 0 := by
      intro b
      by_cases hby : b = y
      · subst hby; simp [ket_apply]
      · simp [ket_apply, hby]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  change (∑ a : V, (Real.sqrt (P y a).toReal : ℂ) * star ((ket x).ofLp a)) *
      (∑ b : V, (ket y).ofLp b * star (Real.sqrt (P x b).toReal : ℂ)) = _
  rw [hleft, hright, ← Complex.ofReal_mul, discriminantMatrix_apply,
    ← Real.sqrt_mul ENNReal.toReal_nonneg, mul_comm]

/-- **Discriminant Projection Identity**:
`Π_{v₀} U₁(P) (|ψ⟩ ⊗ |v₀⟩) = (D(P) |ψ⟩) ⊗ |v₀⟩` (and identically for `W(P)`). -/
theorem projInit_walkReflection_prodState [Fintype V] [DecidableEq V] (P : MarkovChain V) (v₀ : V)
    (ψ : EuclideanSpace ℂ V) :
    projInit v₀ (applyMatrix (walkReflection P v₀ : Matrix (V × V) (V × V) ℂ)
      (prodState ψ (ket v₀))) =
      prodState (applyMatrix ((discriminantMatrix P).map Complex.ofReal) ψ) (ket v₀) := by
  ext ⟨x, y⟩
  simp only [projInit_apply, prodState_apply, ket_apply]
  by_cases hy : y = v₀
  · subst hy
    simp only [↓reduceIte, mul_one]
    have hcoord : (applyMatrix (walkReflection P y : Matrix (V × V) (V × V) ℂ)
        (prodState ψ (ket y))).ofLp (x, y) =
        inner ℂ (prodState (ket x) (ket y))
          (applyMatrix (walkReflection P y : Matrix (V × V) (V × V) ℂ)
            (prodState ψ (ket y))) := by
      rw [prodState_ket, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hterm : ∀ p : V × V,
          (applyMatrix (walkReflection P y : Matrix (V × V) (V × V) ℂ)
            (prodState ψ (ket y))).ofLp p * star ((ket (x, y)).ofLp p) =
          if p = (x, y) then
            (applyMatrix (walkReflection P y : Matrix (V × V) (V × V) ℂ)
              (prodState ψ (ket y))).ofLp (x, y)
          else 0 := by
        intro p
        rw [ket_apply]
        by_cases hp : p = (x, y) <;> simp [hp]
      change _ = ∑ p : V × V,
        (applyMatrix (walkReflection P y : Matrix (V × V) (V × V) ℂ)
          (prodState ψ (ket y))).ofLp p * star ((ket (x, y)).ofLp p)
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hcoord]
    have hdecomp : prodState ψ (ket y) =
        ∑ z : V, ψ.ofLp z • prodState (ket z) (ket y) := by
      ext ⟨a, b⟩
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      have hterm : ∀ z : V, (ψ.ofLp z • prodState (ket z) (ket y)).ofLp (a, b) =
          if z = a then ψ.ofLp a * (if b = y then 1 else 0) else 0 := by
        intro z
        simp only [PiLp.smul_apply, smul_eq_mul, prodState_apply, ket_apply]
        by_cases hza : z = a
        · subst hza; simp
        · simp [hza, Ne.symm hza]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, prodState_apply, ket_apply]
    rw [hdecomp, applyMatrix_sum, inner_sum]
    simp_rw [applyMatrix_smul, inner_smul_right, inner_walkReflection_ket]
    rw [applyMatrix_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp [mul_comm]
  · simp [hy]

/-- `Π_{v₀} W(P) (|ψ⟩ ⊗ |v₀⟩) = (D(P) |ψ⟩) ⊗ |v₀⟩`. -/
theorem projInit_walkOperator_prodState [Fintype V] [DecidableEq V] (P : MarkovChain V) (v₀ : V)
    (ψ : EuclideanSpace ℂ V) :
    projInit v₀ (applyMatrix (walkOperator P v₀ : Matrix (V × V) (V × V) ℂ)
      (prodState ψ (ket v₀))) =
      prodState (applyMatrix ((discriminantMatrix P).map Complex.ofReal) ψ) (ket v₀) := by
  have hW : applyMatrix (walkOperator P v₀ : Matrix (V × V) (V × V) ℂ)
      (prodState ψ (ket v₀)) =
      applyMatrix (walkReflection P v₀ : Matrix (V × V) (V × V) ℂ)
        (prodState ψ (ket v₀)) := by
    simp only [walkOperator, Submonoid.coe_mul, applyMatrix_mul, reflectInit_prodState_init]
  rw [hW, projInit_walkReflection_prodState]

/-- Matrix entry formula for `walkPrepare`. -/
theorem walkPrepare_entry [Fintype V] [DecidableEq V] (P : MarkovChain V) (v₀ : V) (p q : V × V) :
    (walkPrepare P v₀ : Matrix (V × V) (V × V) ℂ) p q =
      if p.1 = q.1 then
        (householderRealMatrix (fun z ↦ Real.sqrt (P p.1 z).toReal) v₀ p.2 q.2 : ℂ)
      else 0 := by
  rfl

/-- Matrix entry formula for `swapUnitary`. -/
theorem swapUnitary_entry [Fintype V] [DecidableEq V] (p q : V × V) :
    (swapUnitary (V := V) : Matrix (V × V) (V × V) ℂ) p q =
      if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by
  rfl

/-- Matrix entry formula for `reflectInit`. -/
theorem reflectInit_entry [Fintype V] [DecidableEq V] (v₀ : V) (p q : V × V) :
    (reflectInit v₀ : Matrix (V × V) (V × V) ℂ) p q =
      if p = q then (if p.2 = v₀ then 1 else -1) else 0 := by
  rfl

/-- Product factorization of `walkOperator`. -/
theorem walkOperator_eq_prod [Fintype V] [DecidableEq V] (P : MarkovChain V) (v₀ : V) :
    (walkOperator P v₀ : Matrix (V × V) (V × V) ℂ) =
      (walkPrepare P v₀ : Matrix (V × V) (V × V) ℂ)ᴴ *
        (swapUnitary (V := V) : Matrix (V × V) (V × V) ℂ) *
        (walkPrepare P v₀ : Matrix (V × V) (V × V) ℂ) *
        (reflectInit v₀ : Matrix (V × V) (V × V) ℂ) := by
  rfl

/-- **1-Eigenvector Theorem (`main.tex:170, 602-612`)**: For any reversible Markov chain `P`
with stationary distribution `π`, `W(P) (|π⟩ ⊗ |v₀⟩) = |π⟩ ⊗ |v₀⟩`. -/
theorem walkOperator_quantumStationary [Fintype V] [DecidableEq V] {P : MarkovChain V}
    {π : PMF V} (hrev : P.IsReversible π) (v₀ : V) :
    applyMatrix (walkOperator P v₀ : Matrix (V × V) (V × V) ℂ)
      (prodState (quantumStationary π) (ket v₀)) =
      prodState (quantumStationary π) (ket v₀) := by
  let Φ := prodState (quantumStationary π) (ket v₀)
  let Ψ := applyMatrix (walkOperator P v₀ : Matrix (V × V) (V × V) ℂ) Φ
  have hproj : projInit v₀ Ψ = Φ := by
    change projInit v₀ (applyMatrix (walkOperator P v₀ : Matrix (V × V) (V × V) ℂ)
      (prodState (quantumStationary π) (ket v₀))) = _
    rw [projInit_walkOperator_prodState]
    congr 1
    ext x
    exact congrFun (discriminantMatrix_complex_mulVec_quantumStationary hrev) x
  have hnorm : ‖Ψ‖ = ‖Φ‖ := norm_applyMatrix_unitary (walkOperator P v₀) Φ
  have hpyth := norm_sq_eq_projInit_add_compl v₀ Ψ
  rw [hproj, hnorm] at hpyth
  have hcompl0 : ‖Ψ - Φ‖ ^ 2 = 0 := by linarith
  have hsub0 : Ψ - Φ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hcompl0)
  exact sub_eq_zero.mp hsub0

end QuantumWalkOperator

section SpectrumLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complexified `k`-th orthonormal eigenvector `|v_k⟩ ∈ ℂ^V` of `D(P)` (`lem:spectrum`). -/
noncomputable def discEigenvector (P : MarkovChain V) (k : V) : EuclideanSpace ℂ V :=
  WithLp.toLp 2 fun x ↦ ((discriminantMatrix_isHermitian P).eigenvectorBasis k x : ℂ)

/-- Coordinate formula for `discEigenvector`. -/
theorem discEigenvector_apply (P : MarkovChain V) (k x : V) :
    (discEigenvector P k).ofLp x =
      ((discriminantMatrix_isHermitian P).eigenvectorBasis k x : ℂ) := by
  rfl

/-- Real `k`-th eigenvalue `λ_k` of `D(P)` (`lem:spectrum`). -/
noncomputable def discEigenvalue (P : MarkovChain V) (k : V) : ℝ :=
  (discriminantMatrix_isHermitian P).eigenvalues k

/-- Semantic equality connecting `discEigenvalue` to `Matrix.IsHermitian.eigenvalues`. -/
theorem discEigenvalue_eq_eigenvalues (P : MarkovChain V) (k : V) :
    discEigenvalue P k = (discriminantMatrix_isHermitian P).eigenvalues k := by
  rfl

/-- Real eigenvector equation `D(P) *ᵥ v_k = λ_k • v_k` for the real orthonormal eigenbasis
of `D(P)`. -/
theorem discriminantMatrix_mulVec_eigenvectorBasis (P : MarkovChain V) (k : V) :
    discriminantMatrix P *ᵥ ((discriminantMatrix_isHermitian P).eigenvectorBasis k).ofLp =
      discEigenvalue P k • ((discriminantMatrix_isHermitian P).eigenvectorBasis k).ofLp := by
  rw [discEigenvalue_eq_eigenvalues]
  exact (discriminantMatrix_isHermitian P).mulVec_eigenvectorBasis k

/-- The complexified eigenvectors `|v_k⟩` are orthonormal in `EuclideanSpace ℂ V`. -/
theorem discEigenvector_orthonormal (P : MarkovChain V) :
    Orthonormal ℂ (discEigenvector P) := by
  have horth := (discriminantMatrix_isHermitian P).eigenvectorBasis.orthonormal
  rw [orthonormal_iff_ite] at horth ⊢
  intro i j
  have hij := horth i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hij
  have hreal : ∑ x : V, (discEigenvector P j).ofLp x * star ((discEigenvector P i).ofLp x) =
      ((∑ x : V, ((discriminantMatrix_isHermitian P).eigenvectorBasis j).ofLp x *
        (((discriminantMatrix_isHermitian P).eigenvectorBasis i).ofLp x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [discEigenvector]
  simp only [star_trivial] at hij
  change ∑ x : V, (discEigenvector P j).ofLp x * star ((discEigenvector P i).ofLp x) = _
  rw [hreal, hij]
  split_ifs <;> simp

/-- `|v_k⟩` is a unit vector. -/
theorem norm_discEigenvector (P : MarkovChain V) (k : V) :
    ‖discEigenvector P k‖ = 1 :=
  (discEigenvector_orthonormal P).1 k

/-- Eigenvector equation `D(P) |v_k⟩ = λ_k |v_k⟩` in `EuclideanSpace ℂ V`. -/
theorem applyMatrix_discriminant_eigenvector (P : MarkovChain V) (k : V) :
    applyMatrix ((discriminantMatrix P).map Complex.ofReal) (discEigenvector P k) =
      (discEigenvalue P k : ℂ) • discEigenvector P k := by
  ext x
  have hreal := congrFun ((discriminantMatrix_isHermitian P).mulVec_eigenvectorBasis k) x
  simp only [applyMatrix_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, PiLp.smul_apply,
    smul_eq_mul, discEigenvector, discEigenvalue]
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hreal
  exact_mod_cast hreal

/-- Expansion of any vector `ψ ∈ ℂ^V` in the orthonormal eigenbasis `{|v_k⟩}` of `D(P)`. -/
theorem eq_sum_inner_discEigenvector (P : MarkovChain V) (ψ : EuclideanSpace ℂ V) :
    ψ = ∑ k : V, inner ℂ (discEigenvector P k) ψ • discEigenvector P k := by
  let b := (discriminantMatrix_isHermitian P).eigenvectorBasis
  let ψRe : EuclideanSpace ℝ V := WithLp.toLp 2 fun x ↦ (ψ.ofLp x).re
  let ψIm : EuclideanSpace ℝ V := WithLp.toLp 2 fun x ↦ (ψ.ofLp x).im
  have hRe := (b.sum_repr' ψRe).symm
  have hIm := (b.sum_repr' ψIm).symm
  have hinner : ∀ k : V, inner ℂ (discEigenvector P k) ψ =
      (inner ℝ (b k) ψRe : ℂ) + Complex.I * (inner ℝ (b k) ψIm : ℂ) := by
    intro k
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, dotProduct,
      Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change ψ.ofLp x * star ((b k).ofLp x : ℂ) =
      ((ψ.ofLp x).re * (b k).ofLp x : ℝ) + Complex.I * ((ψ.ofLp x).im * (b k).ofLp x : ℝ)
    apply Complex.ext <;> simp
  ext x
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hxRe := congrArg (fun u : EuclideanSpace ℝ V ↦ u.ofLp x) hRe
  have hxIm := congrArg (fun u : EuclideanSpace ℝ V ↦ u.ofLp x) hIm
  rw [WithLp.ofLp_sum, Finset.sum_apply] at hxRe hxIm
  apply Complex.ext
  · rw [Complex.re_sum]
    have hterm : ∀ k : V, ((inner ℂ (discEigenvector P k) ψ • discEigenvector P k).ofLp x).re =
        (inner ℝ (b k) ψRe • b k).ofLp x := by
      intro k
      rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hinner k]
      change (((inner ℝ (b k) ψRe : ℂ) + Complex.I * (inner ℝ (b k) ψIm : ℂ)) *
        ((b k).ofLp x : ℂ)).re = inner ℝ (b k) ψRe * (b k).ofLp x
      simp
    simp_rw [hterm]
    exact hxRe
  · rw [Complex.im_sum]
    have hterm : ∀ k : V, ((inner ℂ (discEigenvector P k) ψ • discEigenvector P k).ofLp x).im =
        (inner ℝ (b k) ψIm • b k).ofLp x := by
      intro k
      rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hinner k]
      change (((inner ℝ (b k) ψRe : ℂ) + Complex.I * (inner ℝ (b k) ψIm : ℂ)) *
        ((b k).ofLp x : ℂ)).im = inner ℝ (b k) ψIm * (b k).ofLp x
      simp
    simp_rw [hterm]
    exact hxIm

/-- Every eigenvalue `λ_k` of `D(P)` satisfies `|λ_k| ≤ 1` (`main.tex:139, 406`). -/
theorem abs_discEigenvalue_le_one (P : MarkovChain V) (k : V) :
    |discEigenvalue P k| ≤ 1 := by
  have hproj := projInit_walkOperator_prodState P k (discEigenvector P k)
  rw [applyMatrix_discriminant_eigenvector, prodState_smul_left] at hproj
  have hle := norm_projInit_le k (applyMatrix (walkOperator P k : Matrix (V × V) (V × V) ℂ)
    (prodState (discEigenvector P k) (ket k)))
  rw [hproj, norm_applyMatrix_unitary, norm_smul, norm_prodState, norm_discEigenvector,
    norm_ket, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at hle
  exact hle

/-- For a positive semidefinite reversible Markov chain `P` with strictly positive stationary
distribution `π`, every eigenvalue `λ_k` of `D(P)` lies in `[0, 1]` (`main.tex:139`). -/
theorem discEigenvalue_nonneg {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π)
    (hpos : ∀ x : V, 0 < (π x).toReal) (hpsd : IsPositiveSemidefinite P π) (k : V) :
    0 ≤ discEigenvalue P k := by
  let v := (discriminantMatrix_isHermitian P).eigenvectorBasis k
  let f : V → ℝ := fun x ↦ v.ofLp x / Real.sqrt (π x).toReal
  have hq : ∑ x : V, (π x).toReal * f x * P.stepOp f x = discEigenvalue P k := by
    have hstep : ∀ x : V, (π x).toReal * f x * P.stepOp f x =
        v.ofLp x * (discriminantMatrix P *ᵥ v.ofLp) x := by
      intro x
      rw [stepOp_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hsqx : 0 < Real.sqrt (π x).toReal := Real.sqrt_pos.mpr (hpos x)
      have hsqy : 0 < Real.sqrt (π y).toReal := Real.sqrt_pos.mpr (hpos y)
      have hmul := discriminantMatrix_mul_sqrt_eq hrev x y
      have hfx : (π x).toReal * f x = Real.sqrt (π x).toReal * v.ofLp x := by
        dsimp [f]
        have hxsq : Real.sqrt (π x).toReal * Real.sqrt (π x).toReal = (π x).toReal :=
          Real.mul_self_sqrt (hpos x).le
        calc (π x).toReal * (v.ofLp x / Real.sqrt (π x).toReal)
            = Real.sqrt (π x).toReal * Real.sqrt (π x).toReal *
                (v.ofLp x / Real.sqrt (π x).toReal) := by rw [hxsq]
          _ = Real.sqrt (π x).toReal * v.ofLp x := by field_simp [hsqx.ne']
      rw [hfx]
      dsimp [f]
      calc Real.sqrt (π x).toReal * v.ofLp x *
              ((P x y).toReal * (v.ofLp y / Real.sqrt (π y).toReal))
          = v.ofLp x * ((Real.sqrt (π x).toReal * (P x y).toReal) / Real.sqrt (π y).toReal) *
              v.ofLp y := by ring
        _ = v.ofLp x * ((discriminantMatrix P x y * Real.sqrt (π y).toReal) /
              Real.sqrt (π y).toReal) * v.ofLp y := by rw [← hmul]
        _ = v.ofLp x * (discriminantMatrix P x y * v.ofLp y) := by
              field_simp [hsqy.ne']
    simp_rw [hstep]
    have heig : ∀ x : V, (discriminantMatrix P *ᵥ v.ofLp) x = discEigenvalue P k * v.ofLp x :=
      fun x ↦ congrFun ((discriminantMatrix_isHermitian P).mulVec_eigenvectorBasis k) x
    simp_rw [heig]
    have hsum : ∑ x : V, v.ofLp x * (discEigenvalue P k * v.ofLp x) =
        discEigenvalue P k * ∑ x : V, v.ofLp x ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum]
    have hnorm : ∑ x : V, v.ofLp x ^ 2 = 1 := by
      have h1 := (discriminantMatrix_isHermitian P).eigenvectorBasis.orthonormal.1 k
      have h2 : ‖v‖ ^ 2 = 1 := by rw [h1, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    rw [hnorm, mul_one]
  rw [← hq]
  exact hpsd.nonneg f

/-- Eigenphase `φ_k = arccos(λ_k) ∈ [0, π]` of the `k`-th eigenvalue of `D(P)` (`lem:spectrum`). -/
noncomputable def discEigenphase (P : MarkovChain V) (k : V) : ℝ :=
  Real.arccos (discEigenvalue P k)

/-- `cos (discEigenphase P k) = discEigenvalue P k` (`main.tex:406`). -/
theorem cos_discEigenphase (P : MarkovChain V) (k : V) :
    Real.cos (discEigenphase P k) = discEigenvalue P k := by
  have h := abs_le.mp (abs_discEigenvalue_le_one P k)
  exact Real.cos_arccos h.1 h.2

/-- For a positive semidefinite chain, `0 ≤ discEigenphase P k ≤ π / 2`. -/
theorem discEigenphase_mem_Icc {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π)
    (hpos : ∀ x : V, 0 < (π x).toReal) (hpsd : IsPositiveSemidefinite P π) (k : V) :
    discEigenphase P k ∈ Set.Icc 0 (Real.pi / 2) := by
  constructor
  · exact Real.arccos_nonneg _
  · exact Real.arccos_le_pi_div_two.mpr (discEigenvalue_nonneg hrev hpos hpsd k)

/-- Orthogonal partner vector `|v_k^⊥⟩ ∈ Λ_V ⊗ (ℂ|v₀⟩)^⊥` in the 2D Szegedy invariant subspace
`ℬ_k` (`lem:spectrum`, `main.tex:409-410`), defined for `|λ_k| < 1` (and `0` when `|λ_k| = 1`). -/
noncomputable def walkPartner (P : MarkovChain V) (v₀ k : V) : EuclideanSpace ℂ (V × V) :=
  if |discEigenvalue P k| < 1 then
    ((-(Real.sin (discEigenphase P k))⁻¹ : ℝ) : ℂ) •
      (applyMatrix (walkReflection P v₀ : Matrix (V × V) (V × V) ℂ)
          (prodState (discEigenvector P k) (ket v₀)) -
        (discEigenvalue P k : ℂ) • prodState (discEigenvector P k) (ket v₀))
  else
    0

/-- `projInit v₀ (walkPartner P v₀ k) = 0`: `|v_k^⊥⟩` is orthogonal to `Λ_V ⊗ ℂ|v₀⟩`. -/
theorem projInit_walkPartner (P : MarkovChain V) (v₀ k : V) :
    projInit v₀ (walkPartner P v₀ k) = 0 := by
  unfold walkPartner
  split_ifs
  · rw [projInit_smul]
    have hsub : projInit v₀
        (applyMatrix (walkReflection P v₀ : Matrix (V × V) (V × V) ℂ)
            (prodState (discEigenvector P k) (ket v₀)) -
          (discEigenvalue P k : ℂ) • prodState (discEigenvector P k) (ket v₀)) = 0 := by
      rw [sub_eq_add_neg, projInit_add, projInit_walkReflection_prodState,
        applyMatrix_discriminant_eigenvector, prodState_smul_left]
      have hneg : projInit v₀
          (-((discEigenvalue P k : ℂ) • prodState (discEigenvector P k) (ket v₀))) =
          -((discEigenvalue P k : ℂ) • prodState (discEigenvector P k) (ket v₀)) := by
        rw [← neg_one_smul ℂ, projInit_smul, projInit_smul, projInit_prodState_init, neg_one_smul]
      rw [hneg, add_neg_cancel]
    rw [hsub, smul_zero]
  · ext p; simp

/-- `sin (discEigenphase P k) > 0` whenever `|discEigenvalue P k| < 1`. -/
theorem sin_discEigenphase_pos {P : MarkovChain V} {k : V} (hlt : |discEigenvalue P k| < 1) :
    0 < Real.sin (discEigenphase P k) := by
  rw [discEigenphase, Real.sin_arccos]
  apply Real.sqrt_pos.mpr
  have h := abs_lt.mp hlt
  nlinarith

/-- `|v_k^⊥⟩` is orthogonal to `|v_j⟩ ⊗ |v₀⟩` for every `j, k`. -/
theorem inner_prodState_walkPartner (P : MarkovChain V) (v₀ j k : V) :
    inner ℂ (prodState (discEigenvector P j) (ket v₀)) (walkPartner P v₀ k) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_eq_zero fun ⟨x, y⟩ _ ↦ ?_
  by_cases hy : y = v₀
  · subst hy
    have h0 := congrArg (fun Ψ : EuclideanSpace ℂ (V × V) ↦ Ψ.ofLp (x, y))
      (projInit_walkPartner P y k)
    simp only [projInit_apply, ↓reduceIte, PiLp.zero_apply] at h0
    rw [h0, zero_mul]
  · simp [prodState_apply, ket_apply, hy]

/-- Inner product of two `|v_k⟩ ⊗ |v₀⟩` states is `δ_{j,k}`. -/
private theorem inner_prodState_discEigenvector (P : MarkovChain V) (v₀ j k : V) :
    inner ℂ (prodState (discEigenvector P j) (ket v₀))
      (prodState (discEigenvector P k) (ket v₀)) = if j = k then 1 else 0 := by
  rw [inner_prodState, inner_self_eq_norm_sq_to_K, norm_ket]
  simp only [map_one, one_pow, mul_one]
  exact (orthonormal_iff_ite.mp (discEigenvector_orthonormal P)) j k

/-- Inner products among the partner vectors `|v_k^⊥⟩`: they are orthonormal for `|λ_k| < 1`
and mutually orthogonal across all `j ≠ k`. -/
theorem inner_walkPartner (P : MarkovChain V) (v₀ j k : V) :
    inner ℂ (walkPartner P v₀ j) (walkPartner P v₀ k) =
      if j = k ∧ |discEigenvalue P j| < 1 then 1 else 0 := by
  by_cases hj : |discEigenvalue P j| < 1
  · by_cases hk : |discEigenvalue P k| < 1
    · have hsinj := sin_discEigenphase_pos hj
      unfold walkPartner
      simp only [hj, hk, ↓reduceIte]
      rw [inner_smul_left, inner_smul_right]
      simp only [Complex.conj_ofReal]
      let a_j := prodState (discEigenvector P j) (ket v₀)
      let a_k := prodState (discEigenvector P k) (ket v₀)
      let U₁ := (walkReflection P v₀ : Matrix (V × V) (V × V) ℂ)
      have hUa_j : inner ℂ (applyMatrix U₁ a_j) (applyMatrix U₁ a_k) = inner ℂ a_j a_k :=
        inner_applyMatrix_unitary (walkReflection P v₀) a_j a_k
      have hU_cross1 : inner ℂ (applyMatrix U₁ a_j) a_k =
          (discEigenvalue P j : ℂ) * inner ℂ a_j a_k := by
        have hinner_proj : inner ℂ (applyMatrix U₁ a_j) a_k =
            inner ℂ (projInit v₀ (applyMatrix U₁ a_j)) a_k := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
            dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
          by_cases hy : y = v₀ <;> simp [projInit_apply, a_k, prodState_apply, ket_apply, hy]
        rw [hinner_proj, projInit_walkReflection_prodState,
          applyMatrix_discriminant_eigenvector, prodState_smul_left, inner_smul_left]
        simp only [Complex.conj_ofReal]
        rfl
      have hU_cross2 : inner ℂ a_j (applyMatrix U₁ a_k) =
          (discEigenvalue P k : ℂ) * inner ℂ a_j a_k := by
        have hinner_proj : inner ℂ a_j (applyMatrix U₁ a_k) =
            inner ℂ a_j (projInit v₀ (applyMatrix U₁ a_k)) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
            dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
          by_cases hy : y = v₀ <;> simp [projInit_apply, a_j, prodState_apply, ket_apply, hy]
        rw [hinner_proj, projInit_walkReflection_prodState,
          applyMatrix_discriminant_eigenvector, prodState_smul_left, inner_smul_right]
      have hinner_a : inner ℂ a_j a_k = if j = k then 1 else 0 :=
        inner_prodState_discEigenvector P v₀ j k
      have hexp :
          inner ℂ (applyMatrix U₁ a_j - (discEigenvalue P j : ℂ) • a_j)
            (applyMatrix U₁ a_k - (discEigenvalue P k : ℂ) • a_k) =
          (1 - (discEigenvalue P j : ℂ) * (discEigenvalue P k : ℂ)) * inner ℂ a_j a_k := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, hUa_j, hU_cross1, hU_cross2]
        simp only [Complex.conj_ofReal]
        ring
      change (((-(Real.sin (discEigenphase P j))⁻¹ : ℝ) : ℂ) *
        (((-(Real.sin (discEigenphase P k))⁻¹ : ℝ) : ℂ) *
          inner ℂ (applyMatrix U₁ a_j - (discEigenvalue P j : ℂ) • a_j)
            (applyMatrix U₁ a_k - (discEigenvalue P k : ℂ) • a_k))) = _
      rw [hexp, hinner_a]
      by_cases hjk : j = k
      · subst hjk
        simp only [and_self, ↓reduceIte, mul_one]
        have hsin_sq : Real.sin (discEigenphase P j) ^ 2 = 1 - discEigenvalue P j ^ 2 := by
          rw [← cos_discEigenphase P j]
          linarith [Real.sin_sq_add_cos_sq (discEigenphase P j)]
        have hreal : (-(Real.sin (discEigenphase P j))⁻¹) *
            ((-(Real.sin (discEigenphase P j))⁻¹) *
              (1 - discEigenvalue P j * discEigenvalue P j)) = 1 := by
          have h1 : 1 - discEigenvalue P j * discEigenvalue P j =
              Real.sin (discEigenphase P j) ^ 2 := by rw [hsin_sq]; ring
          rw [h1]
          field_simp [hsinj.ne']
        exact_mod_cast hreal
      · simp [hjk]
    · unfold walkPartner
      simp only [hj, hk, ↓reduceIte, inner_zero_right]
      have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
      simp [hjk]
  · unfold walkPartner
    simp [hj]

/-- Action of `W(P)` on `|v_k⟩ ⊗ |v₀⟩`:
`W(P) (|v_k⟩ ⊗ |v₀⟩) = cos(φ_k) (|v_k⟩ ⊗ |v₀⟩) - sin(φ_k) |v_k^⊥⟩` (`lem:spectrum`). -/
theorem walkOperator_apply_eigenvector (P : MarkovChain V) (v₀ k : V) :
    applyMatrix (walkOperator P v₀ : Matrix (V × V) (V × V) ℂ)
      (prodState (discEigenvector P k) (ket v₀)) =
      (Real.cos (discEigenphase P k) : ℂ) • prodState (discEigenvector P k) (ket v₀) -
        (Real.sin (discEigenphase P k) : ℂ) • walkPartner P v₀ k := by
  have hW : applyMatrix (walkOperator P v₀ : Matrix (V × V) (V × V) ℂ)
      (prodState (discEigenvector P k) (ket v₀)) =
      applyMatrix (walkReflection P v₀ : Matrix (V × V) (V × V) ℂ)
        (prodState (discEigenvector P k) (ket v₀)) := by
    simp only [walkOperator, Submonoid.coe_mul, applyMatrix_mul, reflectInit_prodState_init]
  rw [hW, cos_discEigenphase]
  by_cases hlt : |discEigenvalue P k| < 1
  · have hsin := sin_discEigenphase_pos hlt
    unfold walkPartner
    simp only [hlt, ↓reduceIte, smul_smul, ← Complex.ofReal_mul]
    have hmul : Real.sin (discEigenphase P k) * -(Real.sin (discEigenphase P k))⁻¹ = -1 := by
      field_simp [hsin.ne']
    rw [hmul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, sub_neg_eq_add]
    abel
  · have hle := abs_discEigenvalue_le_one P k
    have habs : |discEigenvalue P k| = 1 := le_antisymm hle (le_of_not_gt hlt)
    have hsin0 : Real.sin (discEigenphase P k) = 0 := by
      rw [discEigenphase, Real.sin_arccos]
      have hsq : discEigenvalue P k ^ 2 = 1 := by
        rw [← sq_abs, habs, one_pow]
      simp [hsq]
    rw [hsin0, Complex.ofReal_zero, zero_smul, sub_zero]
    let Φ := prodState (discEigenvector P k) (ket v₀)
    let Ψ := applyMatrix (walkReflection P v₀ : Matrix (V × V) (V × V) ℂ) Φ
    have hproj : projInit v₀ Ψ = (discEigenvalue P k : ℂ) • Φ := by
      change projInit v₀ (applyMatrix (walkReflection P v₀ : Matrix (V × V) (V × V) ℂ)
        (prodState (discEigenvector P k) (ket v₀))) = _
      rw [projInit_walkReflection_prodState, applyMatrix_discriminant_eigenvector,
        prodState_smul_left]
    have hnorm : ‖Ψ‖ = 1 := by
      rw [norm_applyMatrix_unitary, norm_prodState, norm_discEigenvector, norm_ket, mul_one]
    have hnorm_proj : ‖projInit v₀ Ψ‖ = 1 := by
      rw [hproj, norm_smul, Complex.norm_real, Real.norm_eq_abs, habs, one_mul, norm_prodState,
        norm_discEigenvector, norm_ket, mul_one]
    have hpyth := norm_sq_eq_projInit_add_compl v₀ Ψ
    rw [hnorm, hnorm_proj] at hpyth
    have hcompl0 : ‖Ψ - projInit v₀ Ψ‖ ^ 2 = 0 := by linarith
    have hsub0 : Ψ - projInit v₀ Ψ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hcompl0)
    rw [← hproj]
    exact sub_eq_zero.mp hsub0

/-- Action of `W(P)` on `|v_k^⊥⟩` for `|λ_k| < 1`:
`W(P) |v_k^⊥⟩ = sin(φ_k) (|v_k⟩ ⊗ |v₀⟩) + cos(φ_k) |v_k^⊥⟩` (`lem:spectrum`). -/
theorem walkOperator_apply_walkPartner (P : MarkovChain V) (v₀ k : V)
    (hlt : |discEigenvalue P k| < 1) :
    applyMatrix (walkOperator P v₀ : Matrix (V × V) (V × V) ℂ) (walkPartner P v₀ k) =
      (Real.sin (discEigenphase P k) : ℂ) • prodState (discEigenvector P k) (ket v₀) +
        (Real.cos (discEigenphase P k) : ℂ) • walkPartner P v₀ k := by
  have hR : applyMatrix (reflectInit v₀ : Matrix (V × V) (V × V) ℂ) (walkPartner P v₀ k) =
      -walkPartner P v₀ k :=
    reflectInit_of_projInit_eq_zero (projInit_walkPartner P v₀ k)
  have hW : applyMatrix (walkOperator P v₀ : Matrix (V × V) (V × V) ℂ) (walkPartner P v₀ k) =
      -applyMatrix (walkReflection P v₀ : Matrix (V × V) (V × V) ℂ) (walkPartner P v₀ k) := by
    simp only [walkOperator, Submonoid.coe_mul, applyMatrix_mul, hR, applyMatrix_neg]
  rw [hW]
  have hsin := sin_discEigenphase_pos hlt
  let a := prodState (discEigenvector P k) (ket v₀)
  let U₁ := (walkReflection P v₀ : Matrix (V × V) (V × V) ℂ)
  have hU₁sq : U₁ * U₁ = 1 := congrArg Subtype.val (walkReflection_mul_self P v₀)
  have hU₁_a : applyMatrix U₁ a =
      (Real.cos (discEigenphase P k) : ℂ) • a -
        (Real.sin (discEigenphase P k) : ℂ) • walkPartner P v₀ k := by
    have h := walkOperator_apply_eigenvector P v₀ k
    simp only [walkOperator, Submonoid.coe_mul, applyMatrix_mul, reflectInit_prodState_init] at h
    exact h
  have hbp : walkPartner P v₀ k =
      ((-(Real.sin (discEigenphase P k))⁻¹ : ℝ) : ℂ) •
        (applyMatrix U₁ a - (Real.cos (discEigenphase P k) : ℂ) • a) := by
    unfold walkPartner
    simp only [hlt, ↓reduceIte, cos_discEigenphase]
    rfl
  have hU₁b : applyMatrix U₁ (walkPartner P v₀ k) =
      ((-(Real.sin (discEigenphase P k))⁻¹ : ℝ) : ℂ) •
        (a - (Real.cos (discEigenphase P k) : ℂ) • applyMatrix U₁ a) := by
    conv_lhs => rw [hbp]
    rw [applyMatrix_smul, applyMatrix_sub, ← applyMatrix_mul, hU₁sq, applyMatrix_one,
      applyMatrix_smul]
  rw [hU₁b, hU₁_a]
  have h1 : (Real.sin (discEigenphase P k))⁻¹ * (1 - Real.cos (discEigenphase P k) ^ 2) =
      Real.sin (discEigenphase P k) := by
    have hsc : 1 - Real.cos (discEigenphase P k) ^ 2 = Real.sin (discEigenphase P k) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (discEigenphase P k)]
    rw [hsc]
    field_simp [hsin.ne']
  have h2 : (Real.sin (discEigenphase P k))⁻¹ *
      (Real.cos (discEigenphase P k) * Real.sin (discEigenphase P k)) =
      Real.cos (discEigenphase P k) := by
    field_simp [hsin.ne']
  have h1c : ((Real.sin (discEigenphase P k) : ℂ))⁻¹ *
      (1 - (Real.cos (discEigenphase P k) : ℂ) * (Real.cos (discEigenphase P k) : ℂ)) =
      (Real.sin (discEigenphase P k) : ℂ) := by
    have : 1 - (Real.cos (discEigenphase P k) : ℂ) * (Real.cos (discEigenphase P k) : ℂ) =
        ((1 - Real.cos (discEigenphase P k) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_inv, ← Complex.ofReal_mul, h1]
  have h2c : ((Real.sin (discEigenphase P k) : ℂ))⁻¹ *
      ((Real.cos (discEigenphase P k) : ℂ) * (Real.sin (discEigenphase P k) : ℂ)) =
      (Real.cos (discEigenphase P k) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, h2]
  ext p
  simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_neg, Complex.ofReal_inv]
  have halg :
      -(-(Real.sin (discEigenphase P k) : ℂ)⁻¹ *
        (a.ofLp p -
          (Real.cos (discEigenphase P k) : ℂ) *
            ((Real.cos (discEigenphase P k) : ℂ) * a.ofLp p -
              (Real.sin (discEigenphase P k) : ℂ) * (walkPartner P v₀ k).ofLp p))) =
      ((Real.sin (discEigenphase P k) : ℂ)⁻¹ *
          (1 - (Real.cos (discEigenphase P k) : ℂ) * (Real.cos (discEigenphase P k) : ℂ))) *
          a.ofLp p +
        ((Real.sin (discEigenphase P k) : ℂ)⁻¹ *
          ((Real.cos (discEigenphase P k) : ℂ) * (Real.sin (discEigenphase P k) : ℂ))) *
          (walkPartner P v₀ k).ofLp p := by ring
  rw [halg, h1c, h2c]

/-- The Szegedy eigenvector `|Ψ_k^+⟩ = (|v_k⟩|v₀⟩ + i |v_k^⊥⟩) / √2` (`lem:spectrum`,
`main.tex:409`). -/
noncomputable def walkEigenvectorPlus (P : MarkovChain V) (v₀ k : V) :
    EuclideanSpace ℂ (V × V) :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (prodState (discEigenvector P k) (ket v₀) + Complex.I • walkPartner P v₀ k)

/-- The Szegedy eigenvector `|Ψ_k^-⟩ = (|v_k⟩|v₀⟩ - i |v_k^⊥⟩) / √2` (`lem:spectrum`,
`main.tex:409`). -/
noncomputable def walkEigenvectorMinus (P : MarkovChain V) (v₀ k : V) :
    EuclideanSpace ℂ (V × V) :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (prodState (discEigenvector P k) (ket v₀) - Complex.I • walkPartner P v₀ k)

/-- **Lemma 2 (`lem:spectrum`, `main.tex:407`) — Plus eigenvector**:
For `|λ_k| < 1`, `W(P) |Ψ_k^+⟩ = e^{i φ_k} |Ψ_k^+⟩`. -/
theorem walkOperator_eigenvectorPlus (P : MarkovChain V) (v₀ k : V)
    (hlt : |discEigenvalue P k| < 1) :
    applyMatrix (walkOperator P v₀ : Matrix (V × V) (V × V) ℂ) (walkEigenvectorPlus P v₀ k) =
      Complex.exp (Complex.I * (discEigenphase P k : ℂ)) • walkEigenvectorPlus P v₀ k := by
  unfold walkEigenvectorPlus
  rw [applyMatrix_smul, applyMatrix_add, applyMatrix_smul,
    walkOperator_apply_eigenvector, walkOperator_apply_walkPartner P v₀ k hlt,
    mul_comm Complex.I, Complex.exp_mul_I]
  ext p
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_cos, Complex.ofReal_sin]
  have hI2 : Complex.I ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
  ring_nf
  rw [hI2]
  ring

/-- **Lemma 2 (`lem:spectrum`, `main.tex:407`) — Minus eigenvector**:
For `|λ_k| < 1`, `W(P) |Ψ_k^-⟩ = e^{-i φ_k} |Ψ_k^-⟩`. -/
theorem walkOperator_eigenvectorMinus (P : MarkovChain V) (v₀ k : V)
    (hlt : |discEigenvalue P k| < 1) :
    applyMatrix (walkOperator P v₀ : Matrix (V × V) (V × V) ℂ) (walkEigenvectorMinus P v₀ k) =
      Complex.exp (-Complex.I * (discEigenphase P k : ℂ)) • walkEigenvectorMinus P v₀ k := by
  unfold walkEigenvectorMinus
  rw [applyMatrix_smul, applyMatrix_sub, applyMatrix_smul,
    walkOperator_apply_eigenvector, walkOperator_apply_walkPartner P v₀ k hlt]
  have hexp : Complex.exp (-Complex.I * (discEigenphase P k : ℂ)) =
      Complex.cos (discEigenphase P k : ℂ) -
        Complex.I * Complex.sin (discEigenphase P k : ℂ) := by
    have h1 : -Complex.I * (discEigenphase P k : ℂ) = (-(discEigenphase P k : ℂ)) * Complex.I := by
      ring
    rw [h1, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hexp]
  ext p
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_cos, Complex.ofReal_sin]
  have hI2 : Complex.I ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
  ring_nf
  rw [hI2]
  ring

/-- Helper identity `(√2 : ℂ)⁻¹ * ((√2 : ℂ)⁻¹ * 2) = 1`. -/
private theorem inv_sqrt_two_mul_two :
    ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt 2 : ℂ)⁻¹) * 2) = 1 := by
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  field_simp [hne]
  exact hsq.symm

/-- Decomposition `|v_k⟩|v₀⟩ = (|Ψ_k^+⟩ + |Ψ_k^-⟩) / √2` (`main.tex:409, 425`). -/
theorem prodState_discEigenvector_eq_plus_add_minus (P : MarkovChain V) (v₀ k : V) :
    prodState (discEigenvector P k) (ket v₀) =
      ((Real.sqrt 2 : ℂ)⁻¹) • (walkEigenvectorPlus P v₀ k + walkEigenvectorMinus P v₀ k) := by
  unfold walkEigenvectorPlus walkEigenvectorMinus
  ext p
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  calc (prodState (discEigenvector P k) (ket v₀)).ofLp p
      = 1 * (prodState (discEigenvector P k) (ket v₀)).ofLp p := (one_mul _).symm
    _ = ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt 2 : ℂ)⁻¹) * 2) *
          (prodState (discEigenvector P k) (ket v₀)).ofLp p := by rw [inv_sqrt_two_mul_two]
    _ = _ := by ring

/-- Shared bilinear inner-product formula for the complex Szegedy eigenvectors `|Ψ_j^±⟩`. -/
private theorem inner_walkEigenvector_aux (P : MarkovChain V) (v₀ j k : V)
    (hj : |discEigenvalue P j| < 1) (c₁ c₂ : ℂ) :
    inner ℂ (((Real.sqrt 2 : ℂ)⁻¹) •
        (prodState (discEigenvector P j) (ket v₀) + c₁ • walkPartner P v₀ j))
      (((Real.sqrt 2 : ℂ)⁻¹) •
        (prodState (discEigenvector P k) (ket v₀) + c₂ • walkPartner P v₀ k)) =
      if j = k then
        ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt 2 : ℂ)⁻¹) * (1 + (starRingEnd ℂ) c₁ * c₂))
      else 0 := by
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_prodState_walkPartner, inner_walkPartner, inner_prodState_discEigenvector]
  have hrev : inner ℂ (walkPartner P v₀ j) (prodState (discEigenvector P k) (ket v₀)) = 0 := by
    rw [← inner_conj_symm, inner_prodState_walkPartner, map_zero]
  rw [hrev, map_inv₀, Complex.conj_ofReal]
  simp only [mul_zero, zero_add, add_zero]
  by_cases hjk : j = k
  · subst hjk; simp only [hj, and_self, ↓reduceIte, mul_one]
  · simp [hjk]

private theorem walkEigenvectorMinus_eq_add (P : MarkovChain V) (v₀ m : V) :
    walkEigenvectorMinus P v₀ m =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        (prodState (discEigenvector P m) (ket v₀) + (-Complex.I) • walkPartner P v₀ m) := by
  unfold walkEigenvectorMinus; rw [neg_smul, sub_eq_add_neg]

/-- Mutual orthogonality of `|Ψ_j^+⟩` and `|Ψ_k^+⟩` (`lem:spectrum`, `main.tex:410, 436`). -/
theorem inner_walkEigenvectorPlus_plus (P : MarkovChain V) (v₀ j k : V)
    (hj : |discEigenvalue P j| < 1) :
    inner ℂ (walkEigenvectorPlus P v₀ j) (walkEigenvectorPlus P v₀ k) =
      if j = k then 1 else 0 := by
  unfold walkEigenvectorPlus
  rw [inner_walkEigenvector_aux P v₀ j k hj Complex.I Complex.I]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]
    rw [show (1 : ℂ) + 1 = 2 by norm_num, inv_sqrt_two_mul_two]
  · simp [hjk]

/-- Mutual orthogonality of `|Ψ_j^-⟩` and `|Ψ_k^-⟩` (`lem:spectrum`). -/
theorem inner_walkEigenvectorMinus_minus (P : MarkovChain V) (v₀ j k : V)
    (hj : |discEigenvalue P j| < 1) :
    inner ℂ (walkEigenvectorMinus P v₀ j) (walkEigenvectorMinus P v₀ k) =
      if j = k then 1 else 0 := by
  rw [walkEigenvectorMinus_eq_add, walkEigenvectorMinus_eq_add,
    inner_walkEigenvector_aux P v₀ j k hj (-Complex.I) (-Complex.I)]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, map_neg, Complex.conj_I, neg_neg, mul_neg, Complex.I_mul_I]
    rw [show (1 : ℂ) + 1 = 2 by norm_num, inv_sqrt_two_mul_two]
  · simp [hjk]

/-- Orthogonality of `|Ψ_j^+⟩` and `|Ψ_k^-⟩` (`lem:spectrum`). -/
theorem inner_walkEigenvectorPlus_minus (P : MarkovChain V) (v₀ j k : V)
    (hj : |discEigenvalue P j| < 1) :
    inner ℂ (walkEigenvectorPlus P v₀ j) (walkEigenvectorMinus P v₀ k) = 0 := by
  rw [walkEigenvectorPlus, walkEigenvectorMinus_eq_add,
    inner_walkEigenvector_aux P v₀ j k hj Complex.I (-Complex.I)]
  by_cases hjk : j = k
  · subst hjk; simp [Complex.conj_I, Complex.I_mul_I]
  · simp [hjk]

/-- Power action of `W(P)^l` on `|v_k⟩ ⊗ |v₀⟩` (Chebyshev rotation identity):
for `|λ_k| < 1`, `W(P)^l (|v_k⟩|v₀⟩) = cos(l φ_k) |v_k⟩|v₀⟩ - sin(l φ_k) |v_k^⊥⟩`. -/
theorem walkOperator_pow_apply_eigenvector (P : MarkovChain V) (v₀ k : V)
    (hlt : |discEigenvalue P k| < 1) (l : ℕ) :
    applyMatrix ((walkOperator P v₀ : Matrix (V × V) (V × V) ℂ) ^ l)
      (prodState (discEigenvector P k) (ket v₀)) =
      (Real.cos (l * discEigenphase P k) : ℂ) • prodState (discEigenvector P k) (ket v₀) -
        (Real.sin (l * discEigenphase P k) : ℂ) • walkPartner P v₀ k := by
  induction l with
  | zero =>
    simp
  | succ l ih =>
    rw [pow_succ', applyMatrix_mul, ih, applyMatrix_sub, applyMatrix_smul, applyMatrix_smul,
      walkOperator_apply_eigenvector, walkOperator_apply_walkPartner P v₀ k hlt]
    ext p
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Nat.cast_succ,
      add_mul, one_mul, Real.cos_add, Real.sin_add, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul]
    ring

/-- **Chebyshev Projection Identity**: For EVERY `k : V` (including `|λ_k| = 1`) and EVERY `l : ℕ`,
`Π_{v₀} W(P)^l (|v_k⟩ ⊗ |v₀⟩) = cos(l φ_k) (|v_k⟩ ⊗ |v₀⟩)`. -/
theorem projInit_walkOperator_pow_eigenvector (P : MarkovChain V) (v₀ k : V) (l : ℕ) :
    projInit v₀ (applyMatrix ((walkOperator P v₀ : Matrix (V × V) (V × V) ℂ) ^ l)
      (prodState (discEigenvector P k) (ket v₀))) =
      (Real.cos (l * discEigenphase P k) : ℂ) • prodState (discEigenvector P k) (ket v₀) := by
  by_cases hlt : |discEigenvalue P k| < 1
  · rw [walkOperator_pow_apply_eigenvector P v₀ k hlt l, sub_eq_add_neg, projInit_add,
      projInit_smul, projInit_prodState_init]
    have hneg : projInit v₀ (-((Real.sin (l * discEigenphase P k) : ℂ) • walkPartner P v₀ k)) =
        0 := by
      rw [← neg_one_smul ℂ, projInit_smul, projInit_smul, projInit_walkPartner, smul_zero,
        smul_zero]
    rw [hneg, add_zero]
  · have hle := abs_discEigenvalue_le_one P k
    have habs : |discEigenvalue P k| = 1 := le_antisymm hle (le_of_not_gt hlt)
    have hsin0 : Real.sin (discEigenphase P k) = 0 := by
      rw [discEigenphase, Real.sin_arccos]
      have hsq : discEigenvalue P k ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
      simp [hsq]
    have hstep : applyMatrix (walkOperator P v₀ : Matrix (V × V) (V × V) ℂ)
        (prodState (discEigenvector P k) (ket v₀)) =
        (discEigenvalue P k : ℂ) • prodState (discEigenvector P k) (ket v₀) := by
      rw [walkOperator_apply_eigenvector, cos_discEigenphase, hsin0]
      simp
    have hpow : ∀ m : ℕ,
        applyMatrix ((walkOperator P v₀ : Matrix (V × V) (V × V) ℂ) ^ m)
          (prodState (discEigenvector P k) (ket v₀)) =
        ((discEigenvalue P k : ℂ) ^ m) • prodState (discEigenvector P k) (ket v₀) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', applyMatrix_mul, ihm, applyMatrix_smul, hstep, smul_smul, ← pow_succ]
    rw [hpow l, projInit_smul, projInit_prodState_init]
    congr 1
    rcases eq_or_eq_neg_of_abs_eq habs with h1 | hm1
    · have hφ : discEigenphase P k = 0 := by
        rw [discEigenphase, h1, Real.arccos_one]
      rw [h1, hφ]
      simp
    · have hφ : discEigenphase P k = Real.pi := by
        rw [discEigenphase, hm1, Real.arccos_neg_one]
      rw [hm1, hφ, Real.cos_nat_mul_pi]
      simp

end SpectrumLemma

end Papers.arxiv_2209_04162
