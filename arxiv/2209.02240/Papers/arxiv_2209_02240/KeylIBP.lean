/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Gao, Nengkun Yu, "Sample optimal
   tomography of quantum Markov chains", arXiv:2209.02240, https://arxiv.org/abs/2209.02240,
   DOI: https://doi.org/10.1109/TIT.2025.3584694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/


public import Papers.arxiv_2209_02240.SchurWeylKeyl

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral

/-!
# Lie-Algebra Differential Action and Haar Integration by Parts for Keyl Measurement

This module establishes the differential action `derivTensorPow` of `gl(d, ℂ)` on `(ℂ^d)^{⊗ n}`,
its highest-weight annihilation and weight action on Slater vectors, and Haar right-invariance
integration by parts over `U(d)` via explicit 2×2 real and complex Givens rotations.

## Main definitions

* `Papers.arxiv_2209_02240.derivTensorPow`: Lie-algebra differential action on `(ℂ^d)^{⊗ n}`.

## Main results

* `Papers.arxiv_2209_02240.derivTensorPow_single_lt_mulVec_slaterVec`:
  highest-weight annihilation.
* `Papers.arxiv_2209_02240.derivTensorPow_single_diag_mulVec_slaterVec`: weight equation.
* `Papers.arxiv_2209_02240.haar_ibp_single`: Haar right-invariance integration by parts.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum TauCeti MeasureTheory
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate

public section

/-! ### Lie-algebra differential tensor action `derivTensorPow` and highest-weight action -/

section DerivTensorPow

/-- Lie-algebra differential action `dπ(X) = ∑_{k : Fin n} (I ⊗ ⋯ ⊗ X_k ⊗ ⋯ ⊗ I)` of a
`d × d` matrix `X` on `(ℂ^d)^{⊗ n}`. -/
def derivTensorPow {n d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ∑ k : Fin n, Matrix.of fun x y =>
    X (x k) (y k) * ∏ i ∈ Finset.univ.erase k, (if x i = y i then (1 : ℂ) else 0)

/-- Entry formula for `derivTensorPow`. -/
theorem derivTensorPow_apply {n d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (x y : Fin n → Fin d) :
    derivTensorPow (n := n) X x y =
      ∑ k : Fin n,
        X (x k) (y k) * ∏ i ∈ Finset.univ.erase k, (if x i = y i then (1 : ℂ) else 0) := by
  simp [derivTensorPow, Matrix.sum_apply]

/-- `derivTensorPow` is additive. -/
theorem derivTensorPow_add {n d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    derivTensorPow (n := n) (X + Y) = derivTensorPow X + derivTensorPow Y := by
  ext x y
  simp only [derivTensorPow_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- `derivTensorPow` is `ℂ`-linear. -/
theorem derivTensorPow_smul {n d : ℕ} (c : ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    derivTensorPow (n := n) (c • X) = c • derivTensorPow X := by
  ext x y
  simp only [derivTensorPow_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- `derivTensorPow` preserves subtraction. -/
theorem derivTensorPow_sub {n d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    derivTensorPow (n := n) (X - Y) = derivTensorPow X - derivTensorPow Y := by
  ext x y
  simp only [derivTensorPow_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- `derivTensorPow` commutes with conjugate transpose. -/
theorem derivTensorPow_conjTranspose {n d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    (derivTensorPow (n := n) X)ᴴ = derivTensorPow Xᴴ := by
  ext x y
  rw [conjTranspose_apply, derivTensorPow_apply, derivTensorPow_apply, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul']
  congr 1
  rw [star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : y i = x i
  · simp [h]
  · have h' : x i ≠ y i := Ne.symm h
    simp [h, h']

/-- `derivTensorPow` commutes with every permutation matrix `permTensorMatrix n d π`. -/
theorem commute_permTensorMatrix_derivTensorPow {n d : ℕ} (π : Equiv.Perm (Fin n))
    (X : Matrix (Fin d) (Fin d) ℂ) :
    permTensorMatrix n d π * derivTensorPow X = derivTensorPow X * permTensorMatrix n d π := by
  ext x y
  have hL : (permTensorMatrix n d π * derivTensorPow (n := n) X) x y =
      derivTensorPow (n := n) X (fun i => x (π i)) y := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (fun i => x (π i))]
    · simp [permTensorMatrix_apply]
    · intro z _ hz
      have hne : x ≠ fun i => z (π.symm i) := by
        intro h; apply hz; funext i; rw [h]; simp
      simp [permTensorMatrix_apply, hne]
    · simp
  have hR : (derivTensorPow (n := n) X * permTensorMatrix n d π) x y =
      derivTensorPow (n := n) X x (fun i => y (π.symm i)) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (fun i => y (π.symm i))]
    · simp [permTensorMatrix_apply]
    · intro z _ hz
      simp [permTensorMatrix_apply, hz]
    · simp
  rw [hL, hR, derivTensorPow_apply, derivTensorPow_apply]
  refine (Equiv.sum_comp π.symm _).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.apply_symm_apply]
  congr 1
  refine Finset.prod_bij (fun i _ => π i)
    (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
      intro h; apply hi; exact π.injective (by simpa using h))
    (fun a _ b _ h => π.injective h)
    (fun j hj => ⟨π.symm j, by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
      intro h; apply hj; exact π.symm.injective h, by simp⟩)
    (fun i _ => by simp)

/-- Unitary tensor conjugation acts on `derivTensorPow` by single-copy conjugation:
`U^{⊗ n} · dπ(X) · (Uᴴ)^{⊗ n} = dπ(U X Uᴴ)`. -/
theorem derivTensorPow_conj_tensorPowerState {n d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * derivTensorPow X *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ =
      derivTensorPow ((U : Matrix (Fin d) (Fin d) ℂ) * X *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) := by
  set U₀ : Matrix (Fin d) (Fin d) ℂ := (U : Matrix (Fin d) (Fin d) ℂ)
  have hUUh : U₀ * U₀ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  simp only [derivTensorPow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ext x y
  simp only [Matrix.mul_apply, of_apply, tensorPowerState_conjTranspose, tensorPowerState_apply]
  -- Simplify inner product (U^{⊗ n} * S_k) x z
  have hinner : ∀ z : Fin n → Fin d,
      (∑ w : Fin n → Fin d, (∏ i : Fin n, U₀ (x i) (w i)) *
          (X (w k) (z k) * ∏ i ∈ Finset.univ.erase k, if w i = z i then (1 : ℂ) else 0)) =
        (U₀ * X) (x k) (z k) * ∏ i ∈ Finset.univ.erase k, U₀ (x i) (z i) := by
    intro z
    let img : Fin d → (Fin n → Fin d) := fun c => Function.update z k c
    have hinj : Function.Injective img := fun c₁ c₂ h => by
      have := congrFun h k; simpa [img] using this
    have hzero : ∀ w : Fin n → Fin d, w ∉ Finset.univ.image img →
        (∏ i : Fin n, U₀ (x i) (w i)) *
          (X (w k) (z k) * ∏ i ∈ Finset.univ.erase k, if w i = z i then (1 : ℂ) else 0) = 0 := by
      intro w hw
      have hex : ∃ i ∈ Finset.univ.erase k, w i ≠ z i := by
        by_contra hall
        push Not at hall
        apply hw
        refine Finset.mem_image.mpr ⟨w k, Finset.mem_univ _, ?_⟩
        funext i
        by_cases hik : i = k
        · subst hik; simp [img]
        · simp [img, hik, hall i (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ _⟩)]
      rcases hex with ⟨i, hi, hne⟩
      have hprod0 : ∏ j ∈ Finset.univ.erase k, (if w j = z j then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero hi (by simp [hne])
      simp [hprod0]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image img))
      (fun w _ hw => hzero w hw), Finset.sum_image (fun a _ b _ h => hinj h)]
    have hterm : ∀ c : Fin d,
        (∏ i : Fin n, U₀ (x i) (img c i)) *
          (X (img c k) (z k) * ∏ i ∈ Finset.univ.erase k, if img c i = z i then (1 : ℂ) else 0) =
        (U₀ (x k) c * X c (z k)) * ∏ i ∈ Finset.univ.erase k, U₀ (x i) (z i) := by
      intro c
      rw [← Finset.mul_prod_erase Finset.univ (fun i => U₀ (x i) (img c i)) (Finset.mem_univ k)]
      have hone : ∏ i ∈ Finset.univ.erase k, (if img c i = z i then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun i hi => by
          simp [img, (Finset.mem_erase.mp hi).1]
      have hrest : ∏ i ∈ Finset.univ.erase k, U₀ (x i) (img c i) =
          ∏ i ∈ Finset.univ.erase k, U₀ (x i) (z i) :=
        Finset.prod_congr rfl fun i hi => by simp [img, (Finset.mem_erase.mp hi).1]
      rw [hone, mul_one, hrest]
      simp only [img, Function.update_self]
      ring
    simp_rw [hterm, ← Finset.sum_mul, Matrix.mul_apply]
  simp_rw [hinner]
  have hfac : ∀ z : Fin n → Fin d,
      ((U₀ * X) (x k) (z k) * ∏ i ∈ Finset.univ.erase k, U₀ (x i) (z i)) *
        ∏ i : Fin n, U₀ᴴ (z i) (y i) =
      ∏ i : Fin n, (if i = k then (U₀ * X) (x i) (z i) * U₀ᴴ (z i) (y i)
        else U₀ (x i) (z i) * U₀ᴴ (z i) (y i)) := by
    intro z
    rw [← Finset.mul_prod_erase Finset.univ (fun i => U₀ᴴ (z i) (y i)) (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ
        (fun i => if i = k then (U₀ * X) (x i) (z i) * U₀ᴴ (z i) (y i)
          else U₀ (x i) (z i) * U₀ᴴ (z i) (y i)) (Finset.mem_univ k)]
    simp only [↓reduceIte]
    have hrest : ∏ i ∈ Finset.univ.erase k,
        (if i = k then (U₀ * X) (x i) (z i) * U₀ᴴ (z i) (y i)
          else U₀ (x i) (z i) * U₀ᴴ (z i) (y i)) =
        (∏ i ∈ Finset.univ.erase k, U₀ (x i) (z i)) *
          (∏ i ∈ Finset.univ.erase k, U₀ᴴ (z i) (y i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    rw [hrest]; ring
  simp_rw [hfac]
  rw [← Fintype.prod_sum (fun (i : Fin n) (c : Fin d) =>
    if i = k then (U₀ * X) (x i) c * U₀ᴴ c (y i) else U₀ (x i) c * U₀ᴴ c (y i))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [↓reduceIte, ← Matrix.mul_apply]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hne : i ≠ k := (Finset.mem_erase.mp hi).1
  simp only [hne, ↓reduceIte, ← Matrix.mul_apply, hUUh, Matrix.one_apply]

/-- Trace of `derivTensorPow X * ρ^{⊗ n}` equals `n * Tr(X * ρ)` for any density matrix `ρ`. -/
theorem trace_derivTensorPow_mul_tensorPowerState {n d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℂ) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    (derivTensorPow (n := n) X * tensorPowerState n ρ).trace = (n : ℂ) * (X * ρ).trace := by
  simp only [derivTensorPow, Finset.sum_mul, trace_sum]
  have hterm : ∀ k : Fin n,
      ((Matrix.of fun x y : Fin n → Fin d =>
          X (x k) (y k) * ∏ i ∈ Finset.univ.erase k, if x i = y i then (1 : ℂ) else 0) *
        tensorPowerState n ρ).trace = (X * ρ).trace := by
    intro k
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, of_apply, tensorPowerState_apply]
    have hinner : ∀ x : Fin n → Fin d,
        ∑ y : Fin n → Fin d,
            (X (x k) (y k) * ∏ i ∈ Finset.univ.erase k, if x i = y i then (1 : ℂ) else 0) *
            ∏ i : Fin n, ρ (y i) (x i) =
          (X * ρ) (x k) (x k) * ∏ i ∈ Finset.univ.erase k, ρ (x i) (x i) := by
      intro x
      let img : Fin d → (Fin n → Fin d) := fun c => Function.update x k c
      have hinj : Function.Injective img := fun c₁ c₂ h => by
        have := congrFun h k; simpa [img] using this
      have hzero : ∀ y : Fin n → Fin d, y ∉ Finset.univ.image img →
          (X (x k) (y k) * ∏ i ∈ Finset.univ.erase k, if x i = y i then (1 : ℂ) else 0) *
            ∏ i : Fin n, ρ (y i) (x i) = 0 := by
        intro y hy
        have hex : ∃ i ∈ Finset.univ.erase k, x i ≠ y i := by
          by_contra hall
          push Not at hall
          apply hy
          refine Finset.mem_image.mpr ⟨y k, Finset.mem_univ _, ?_⟩
          funext i
          by_cases hik : i = k
          · subst hik; simp [img]
          · simp [img, hik, (hall i (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ _⟩)).symm]
        rcases hex with ⟨i, hi, hne⟩
        have hprod0 : ∏ j ∈ Finset.univ.erase k, (if x j = y j then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero hi (by simp [hne])
        simp [hprod0]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image img))
        (fun y _ hy => hzero y hy), Finset.sum_image (fun a _ b _ h => hinj h)]
      have ht : ∀ c : Fin d,
          (X (x k) (img c k) * ∏ i ∈ Finset.univ.erase k, if x i = img c i then (1 : ℂ) else 0) *
            ∏ i : Fin n, ρ (img c i) (x i) =
          (X (x k) c * ρ c (x k)) * ∏ i ∈ Finset.univ.erase k, ρ (x i) (x i) := by
        intro c
        rw [← Finset.mul_prod_erase Finset.univ (fun i => ρ (img c i) (x i)) (Finset.mem_univ k)]
        have hone : ∏ i ∈ Finset.univ.erase k, (if x i = img c i then (1 : ℂ) else 0) = 1 :=
          Finset.prod_eq_one fun i hi => by simp [img, (Finset.mem_erase.mp hi).1]
        have hrest : ∏ i ∈ Finset.univ.erase k, ρ (img c i) (x i) =
            ∏ i ∈ Finset.univ.erase k, ρ (x i) (x i) :=
          Finset.prod_congr rfl fun i hi => by simp [img, (Finset.mem_erase.mp hi).1]
        rw [hone, mul_one, hrest]
        simp only [img, Function.update_self]
        ring
      simp_rw [ht, ← Finset.sum_mul, Matrix.mul_apply]
    simp_rw [hinner]
    have hfac : ∀ x : Fin n → Fin d,
        (X * ρ) (x k) (x k) * ∏ i ∈ Finset.univ.erase k, ρ (x i) (x i) =
          ∏ i : Fin n, (if i = k then (X * ρ) (x i) (x i) else ρ (x i) (x i)) := by
      intro x
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i => if i = k then (X * ρ) (x i) (x i) else ρ (x i) (x i)) (Finset.mem_univ k)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    simp_rw [hfac]
    rw [← Fintype.prod_sum (fun (i : Fin n) (c : Fin d) =>
      if i = k then (X * ρ) c c else ρ c c)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [↓reduceIte]
    have htr1 : ∏ i ∈ Finset.univ.erase k, ∑ c : Fin d,
        (if i = k then (X * ρ) c c else ρ c c) = 1 :=
      Finset.prod_eq_one fun i hi => by
        simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]
        exact hρ.trace_eq_one
    rw [htr1, mul_one]
    simp only [Matrix.mul_apply]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Product rule for a finite product of `ℂ`-valued functions of a real variable. -/
private theorem hasDerivAt_finset_prod_complex {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) (f' : ι → ℂ) (t₀ : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t)
      (∑ k ∈ s, f' k * ∏ i ∈ s.erase k, f i t₀) t₀ := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t₀ (1 : ℂ)
  | insert a s ha ih =>
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hmul := hfa.mul hfs
      have hfun : (fun t => ∏ i ∈ insert a s, f i t) =
          fun t => f a t * ∏ i ∈ s, f i t := funext fun t => Finset.prod_insert ha
      rw [hfun]
      convert hmul using 1
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hka : a ≠ k := fun h => ha (h ▸ hk)
      rw [Finset.erase_insert_of_ne hka, Finset.prod_insert (by simp [ha])]
      ring

/-- Entrywise derivative of `t ↦ tensorPowerState n (V t)` at `t = 0` for any smooth curve `V`
passing through `1` with tangent `X`. -/
theorem hasDerivAt_tensorPowerState_entry {n d : ℕ}
    (V : ℝ → Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ)
    (hV0 : V 0 = 1) (hVd : ∀ a b : Fin d, HasDerivAt (fun t : ℝ => V t a b) (X a b) 0)
    (x y : Fin n → Fin d) :
    HasDerivAt (fun t : ℝ => tensorPowerState n (V t) x y) (derivTensorPow X x y) 0 := by
  have hfn : (fun t : ℝ => tensorPowerState n (V t) x y) =
      fun t => ∏ i : Fin n, V t (x i) (y i) := funext fun t => tensorPowerState_apply n (V t) x y
  rw [hfn, derivTensorPow_apply]
  have hd := hasDerivAt_finset_prod_complex Finset.univ
    (fun i t => V t (x i) (y i)) (fun i => X (x i) (y i)) 0 (fun i _ => hVd (x i) (y i))
  convert hd using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => by simp [hV0, Matrix.one_apply]

/-- **Highest-weight annihilation**: for `a < b`, the raising operator `dπ(E_{a,b})` annihilates
the Slater-determinant highest-weight vector `|v_μ⟩`. -/
theorem derivTensorPow_single_lt_mulVec_slaterVec {n d : ℕ} (μ : n.Partition)
    (hμ : μ.parts.card ≤ d) {a b : Fin d} (hab : a < b) :
    derivTensorPow (n := n) (Matrix.single a b (1 : ℂ)) *ᵥ slaterVec n d μ hμ = 0 := by
  let V : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => 1 + (t : ℂ) • Matrix.single a b (1 : ℂ)
  have hV0 : V 0 = 1 := by simp [V]
  have hVd : ∀ r s : Fin d,
      HasDerivAt (fun t : ℝ => V t r s) (Matrix.single a b (1 : ℂ) r s) 0 := by
    intro r s
    have h1 : HasDerivAt (fun t : ℝ => ((1 : Matrix (Fin d) (Fin d) ℂ) r s) +
        (t : ℂ) * Matrix.single a b (1 : ℂ) r s)
        (0 + (1 : ℂ) * Matrix.single a b (1 : ℂ) r s) 0 :=
      (hasDerivAt_const 0 _).add (Complex.ofRealCLM.hasDerivAt.mul_const _)
    simpa only [V, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_add, one_mul] using h1
  have hVut : ∀ t : ℝ, (V t).IsUpperTriangular := by
    intro t r s hsr
    have hne_rs : r ≠ s := ne_of_gt hsr
    have hne_ab : ¬ (a = r ∧ b = s) := fun ⟨hr, hs⟩ => by
      subst hr; subst hs; exact lt_asymm hab hsr
    simp [V, hne_rs, hne_ab]
  have hVdiag : ∀ (t : ℝ) (r : Fin d), V t r r = 1 := by
    intro t r
    have hne : ¬ (a = r ∧ b = r) := fun ⟨hr1, hr2⟩ => (ne_of_lt hab) (hr1.trans hr2.symm)
    simp [V, hne]
  have hconst : ∀ t : ℝ, tensorPowerState n (V t) *ᵥ slaterVec n d μ hμ = slaterVec n d μ hμ := by
    intro t
    rw [slaterVec_eq_smul_rawSlaterVec, Matrix.mulVec_smul,
      tensorPowerState_upperTriangular_mulVec_rawSlaterVec μ hμ (hVut t)]
    have hprod1 : ∏ r : Fin d, (V t r r) ^ partRowLen μ r = 1 :=
      Finset.prod_eq_one fun r _ => by rw [hVdiag t r, one_pow]
    rw [hprod1, one_smul]
  ext x
  have h1 : HasDerivAt (fun t : ℝ => (tensorPowerState n (V t) *ᵥ slaterVec n d μ hμ) x)
      ((derivTensorPow (n := n) (Matrix.single a b (1 : ℂ)) *ᵥ slaterVec n d μ hμ) x) 0 := by
    simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun y _ =>
      (hasDerivAt_tensorPowerState_entry V (Matrix.single a b 1) hV0 hVd x y).mul_const _
  have h2 : HasDerivAt (fun t : ℝ => (tensorPowerState n (V t) *ᵥ slaterVec n d μ hμ) x) 0 0 := by
    have heq : (fun t : ℝ => (tensorPowerState n (V t) *ᵥ slaterVec n d μ hμ) x) =
        fun _ => slaterVec n d μ hμ x := funext fun t => congrFun (hconst t) x
    rw [heq]; exact hasDerivAt_const 0 _
  exact h1.unique h2

/-- **Weight equation**: the diagonal Cartan operator `dπ(E_{a,a})` acts on `|v_μ⟩` by the
row length `partRowLen μ a`. -/
theorem derivTensorPow_single_diag_mulVec_slaterVec {n d : ℕ} (μ : n.Partition)
    (hμ : μ.parts.card ≤ d) (a : Fin d) :
    derivTensorPow (n := n) (Matrix.single a a (1 : ℂ)) *ᵥ slaterVec n d μ hμ =
      (partRowLen μ a : ℂ) • slaterVec n d μ hμ := by
  let V : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => 1 + (t : ℂ) • Matrix.single a a (1 : ℂ)
  have hV0 : V 0 = 1 := by simp [V]
  have hVd : ∀ r s : Fin d,
      HasDerivAt (fun t : ℝ => V t r s) (Matrix.single a a (1 : ℂ) r s) 0 := by
    intro r s
    have h1 : HasDerivAt (fun t : ℝ => ((1 : Matrix (Fin d) (Fin d) ℂ) r s) +
        (t : ℂ) * Matrix.single a a (1 : ℂ) r s)
        (0 + (1 : ℂ) * Matrix.single a a (1 : ℂ) r s) 0 :=
      (hasDerivAt_const 0 _).add (Complex.ofRealCLM.hasDerivAt.mul_const _)
    simpa only [V, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_add, one_mul] using h1
  have hVut : ∀ t : ℝ, (V t).IsUpperTriangular := by
    intro t r s hsr
    have hne : r ≠ s := ne_of_gt hsr
    have hne2 : ¬ (a = r ∧ a = s) := fun ⟨hr, hs⟩ => hne (hr.symm.trans hs)
    simp [V, hne, hne2]
  have hVpow : ∀ t : ℝ,
      tensorPowerState n (V t) *ᵥ slaterVec n d μ hμ =
        ((1 + (t : ℂ)) ^ partRowLen μ a) • slaterVec n d μ hμ := by
    intro t
    rw [slaterVec_eq_smul_rawSlaterVec, Matrix.mulVec_smul,
      tensorPowerState_upperTriangular_mulVec_rawSlaterVec μ hμ (hVut t), smul_comm]
    congr 1
    rw [Finset.prod_eq_single a]
    · simp [V]
    · intro r _ hr; simp [V, hr.symm]
    · simp
  ext x
  have h1 : HasDerivAt (fun t : ℝ => (tensorPowerState n (V t) *ᵥ slaterVec n d μ hμ) x)
      ((derivTensorPow (n := n) (Matrix.single a a (1 : ℂ)) *ᵥ slaterVec n d μ hμ) x) 0 := by
    simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun y _ =>
      (hasDerivAt_tensorPowerState_entry V (Matrix.single a a 1) hV0 hVd x y).mul_const _
  have h2 : HasDerivAt (fun t : ℝ => (tensorPowerState n (V t) *ᵥ slaterVec n d μ hμ) x)
      (((partRowLen μ a : ℂ) • slaterVec n d μ hμ) x) 0 := by
    have heq : (fun t : ℝ => (tensorPowerState n (V t) *ᵥ slaterVec n d μ hμ) x) =
        fun t : ℝ => ((1 + (t : ℂ)) ^ partRowLen μ a) * slaterVec n d μ hμ x :=
      funext fun t => by rw [hVpow t]; rfl
    rw [heq]
    have hlin : HasDerivAt (fun t : ℝ => (1 : ℂ) + (t : ℂ)) (1 : ℂ) 0 := by
      simpa only [Complex.ofReal_one] using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp).const_add (1 : ℂ)
    have hpow := (hlin.pow (partRowLen μ a)).mul_const (slaterVec n d μ hμ x)
    simpa [Pi.smul_apply, smul_eq_mul] using hpow
  exact h1.unique h2

/-- Left multiplication of `slaterProj` by raising operator `dπ(E_{a,b})` (`a < b`) is `0`. -/
theorem derivTensorPow_single_lt_mul_slaterProj {n d : ℕ} (μ : n.Partition)
    (hμ : μ.parts.card ≤ d) {a b : Fin d} (hab : a < b) :
    derivTensorPow (n := n) (Matrix.single a b (1 : ℂ)) * slaterProj n d μ hμ = 0 := by
  ext x y
  simp only [Matrix.mul_apply, slaterProj_apply, Matrix.zero_apply]
  have hfac : ∑ z, derivTensorPow (n := n) (Matrix.single a b (1 : ℂ)) x z *
        (slaterVec n d μ hμ z * star (slaterVec n d μ hμ y)) =
      (derivTensorPow (n := n) (Matrix.single a b (1 : ℂ)) *ᵥ slaterVec n d μ hμ) x *
        star (slaterVec n d μ hμ y) := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hfac, derivTensorPow_single_lt_mulVec_slaterVec μ hμ hab]
  simp

/-- Right multiplication of `slaterProj` by lowering operator `dπ(E_{a,b})` (`b < a`) is `0`. -/
theorem slaterProj_mul_derivTensorPow_single_gt {n d : ℕ} (μ : n.Partition)
    (hμ : μ.parts.card ≤ d) {a b : Fin d} (hba : b < a) :
    slaterProj n d μ hμ * derivTensorPow (n := n) (Matrix.single a b (1 : ℂ)) = 0 := by
  have h := congrArg Matrix.conjTranspose (derivTensorPow_single_lt_mul_slaterProj μ hμ hba)
  rw [conjTranspose_mul, (isHermitian_slaterProj n d μ hμ).eq, derivTensorPow_conjTranspose,
    conjTranspose_zero] at h
  have hs : (Matrix.single b a (1 : ℂ))ᴴ = Matrix.single a b (1 : ℂ) := by
    ext r s; simp [conjTranspose_apply, Matrix.single_apply, and_comm]
  rwa [hs] at h

/-- Right multiplication of `slaterProj` by `dπ(E_{a,a})` scales by `partRowLen μ a`. -/
theorem slaterProj_mul_derivTensorPow_single_diag {n d : ℕ} (μ : n.Partition)
    (hμ : μ.parts.card ≤ d) (a : Fin d) :
    slaterProj n d μ hμ * derivTensorPow (n := n) (Matrix.single a a (1 : ℂ)) =
      (partRowLen μ a : ℂ) • slaterProj n d μ hμ := by
  have hL : derivTensorPow (n := n) (Matrix.single a a (1 : ℂ)) * slaterProj n d μ hμ =
      (partRowLen μ a : ℂ) • slaterProj n d μ hμ := by
    ext x y
    simp only [Matrix.mul_apply, slaterProj_apply, Matrix.smul_apply, smul_eq_mul]
    have hfac : ∑ z, derivTensorPow (n := n) (Matrix.single a a (1 : ℂ)) x z *
          (slaterVec n d μ hμ z * star (slaterVec n d μ hμ y)) =
        (derivTensorPow (n := n) (Matrix.single a a (1 : ℂ)) *ᵥ slaterVec n d μ hμ) x *
          star (slaterVec n d μ hμ y) := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hfac, derivTensorPow_single_diag_mulVec_slaterVec μ hμ a]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h := congrArg Matrix.conjTranspose hL
  rw [conjTranspose_mul, (isHermitian_slaterProj n d μ hμ).eq, derivTensorPow_conjTranspose,
    conjTranspose_smul] at h
  have hs : (Matrix.single a a (1 : ℂ))ᴴ = Matrix.single a a (1 : ℂ) := by
    ext r s; simp [conjTranspose_apply, Matrix.single_apply, and_comm]
  rw [hs, (isHermitian_slaterProj n d μ hμ).eq] at h
  simpa using h

end DerivTensorPow

/-! ### Givens rotations, Haar integration by parts, and Keyl's unbiasedness identity -/

section KeylUnbiased

/-- Real 2×2 Givens rotation in the `(a, b)` plane (`a ≠ b`), generating `E_{a,b} - E_{b,a}`. -/
private noncomputable def givensReal {d : ℕ} (a b : Fin d) (t : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun r s =>
    if r = a ∧ s = a then (Real.cos t : ℂ)
    else if r = a ∧ s = b then (Real.sin t : ℂ)
    else if r = b ∧ s = a then -(Real.sin t : ℂ)
    else if r = b ∧ s = b then (Real.cos t : ℂ)
    else if r = s then 1 else 0

/-- Complex 2×2 Givens rotation in the `(a, b)` plane (`a ≠ b`), generating
`i (E_{a,b} + E_{b,a})`. -/
private noncomputable def givensImag {d : ℕ} (a b : Fin d) (t : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun r s =>
    if r = a ∧ s = a then (Real.cos t : ℂ)
    else if r = a ∧ s = b then Complex.I * (Real.sin t : ℂ)
    else if r = b ∧ s = a then Complex.I * (Real.sin t : ℂ)
    else if r = b ∧ s = b then (Real.cos t : ℂ)
    else if r = s then 1 else 0

private theorem givensReal_mem_unitary {d : ℕ} {a b : Fin d} (hab : a ≠ b) (t : ℝ) :
    givensReal a b t ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hsc : (Real.cos t : ℂ) * (Real.cos t : ℂ) + (Real.sin t : ℂ) * (Real.sin t : ℂ) = 1 := by
    exact_mod_cast (by simpa [sq] using Real.cos_sq_add_sin_sq t)
  ext r s
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_eq_conjTranspose, conjTranspose_apply, givensReal, of_apply]
  by_cases hra : r = a
  · subst hra
    rw [← Finset.sum_subset (Finset.subset_univ ({r, b} : Finset (Fin d)))]
    · rw [Finset.sum_pair hab]
      by_cases hsb : s = b
      · subst hsb
        simp only [↓reduceIte, hab, Ne.symm hab, and_self, and_false, false_and, star_neg,
          Complex.star_def, Complex.conj_ofReal]
        ring
      · by_cases hsr : s = r
        · subst hsr
          simp only [↓reduceIte, hab, Ne.symm hab, and_self, false_and, star_neg,
            Complex.star_def, Complex.conj_ofReal]
          linear_combination hsc
        · simp only [↓reduceIte, hab, Ne.symm hab, hsb, hsr, Ne.symm hsr, Ne.symm hsb,
            and_self, and_false, false_and, mul_zero, add_zero]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
  · by_cases hrb : r = b
    · subst hrb
      rw [← Finset.sum_subset (Finset.subset_univ ({a, r} : Finset (Fin d)))]
      · rw [Finset.sum_pair hab]
        by_cases hsa : s = a
        · subst hsa
          simp only [↓reduceIte, hab, Ne.symm hab, and_self, and_false, false_and,
            Complex.star_def, Complex.conj_ofReal]
          ring
        · by_cases hsr : s = r
          · subst hsr
            simp only [↓reduceIte, Ne.symm hab, and_self, and_false, false_and,
              Complex.star_def, Complex.conj_ofReal]
            linear_combination hsc
          · simp only [↓reduceIte, hab, Ne.symm hab, hsa, hsr, Ne.symm hsr, Ne.symm hsa,
              and_self, and_false, false_and, mul_zero, add_zero]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2]
    · rw [Finset.sum_eq_single r]
      · by_cases hrs : r = s
        · subst hrs; simp [hra, hrb]
        · simp [hra, hrb, hrs]
      · intro k _ hk; simp [hra, hrb, hk]
      · simp

private theorem givensImag_mem_unitary {d : ℕ} {a b : Fin d} (hab : a ≠ b) (t : ℝ) :
    givensImag a b t ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hsc : (Real.cos t : ℂ) * (Real.cos t : ℂ) + (Real.sin t : ℂ) * (Real.sin t : ℂ) = 1 := by
    exact_mod_cast (by simpa [sq] using Real.cos_sq_add_sin_sq t)
  ext r s
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_eq_conjTranspose, conjTranspose_apply, givensImag, of_apply]
  by_cases hra : r = a
  · subst hra
    rw [← Finset.sum_subset (Finset.subset_univ ({r, b} : Finset (Fin d)))]
    · rw [Finset.sum_pair hab]
      by_cases hsb : s = b
      · subst hsb
        simp only [↓reduceIte, hab, Ne.symm hab, and_self, and_false, false_and, star_mul',
          Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
        ring
      · by_cases hsr : s = r
        · subst hsr
          simp only [↓reduceIte, hab, Ne.symm hab, and_self, false_and, star_mul',
            Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
          have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination hsc - (Real.sin t : ℂ) ^ 2 * hI2
        · simp only [↓reduceIte, hab, Ne.symm hab, hsb, hsr, Ne.symm hsr, Ne.symm hsb,
            and_self, and_false, false_and, mul_zero, add_zero]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
  · by_cases hrb : r = b
    · subst hrb
      rw [← Finset.sum_subset (Finset.subset_univ ({a, r} : Finset (Fin d)))]
      · rw [Finset.sum_pair hab]
        by_cases hsa : s = a
        · subst hsa
          simp only [↓reduceIte, hab, Ne.symm hab, and_self, and_false, false_and, star_mul',
            Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
          ring
        · by_cases hsr : s = r
          · subst hsr
            simp only [↓reduceIte, Ne.symm hab, and_self, and_false, false_and, star_mul',
              Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
            have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
            linear_combination hsc - (Real.sin t : ℂ) ^ 2 * hI2
          · simp only [↓reduceIte, hab, Ne.symm hab, hsa, hsr, Ne.symm hsr, Ne.symm hsa,
              and_self, and_false, false_and, mul_zero, add_zero]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2]
    · rw [Finset.sum_eq_single r]
      · by_cases hrs : r = s
        · subst hrs; simp [hra, hrb]
        · simp [hra, hrb, hrs]
      · intro k _ hk; simp [hra, hrb, hk]
      · simp

private theorem givensReal_zero {d : ℕ} {a b : Fin d} (hab : a ≠ b) :
    givensReal a b 0 = 1 := by
  ext r s; by_cases hr : r = a <;> by_cases hs : s = a <;>
    by_cases hrb : r = b <;> by_cases hsb : s = b <;>
    simp [givensReal, Matrix.one_apply, hr, hs, hrb, hsb, hab, Ne.symm hab]

private theorem givensImag_zero {d : ℕ} {a b : Fin d} (hab : a ≠ b) :
    givensImag a b 0 = 1 := by
  ext r s; by_cases hr : r = a <;> by_cases hs : s = a <;>
    by_cases hrb : r = b <;> by_cases hsb : s = b <;>
    simp [givensImag, Matrix.one_apply, hr, hs, hrb, hsb, hab, Ne.symm hab]

private theorem hasDerivAt_givensReal {d : ℕ} {a b : Fin d} (hab : a ≠ b) (r s : Fin d) :
    HasDerivAt (fun t : ℝ => givensReal a b t r s)
      ((Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ)) r s) 0 := by
  have hcos : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (0 : ℂ) 0 := by
    simpa only [Real.sin_zero, neg_zero, Complex.ofReal_zero] using
      (Real.hasDerivAt_cos 0).ofReal_comp
  have hsin : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (1 : ℂ) 0 := by
    simpa only [Real.cos_zero, Complex.ofReal_one] using (Real.hasDerivAt_sin 0).ofReal_comp
  simp only [givensReal, of_apply, Matrix.sub_apply, Matrix.single_apply]
  by_cases h1 : r = a ∧ s = a
  · rcases h1 with ⟨rfl, rfl⟩
    simp only [↓reduceIte, hab, Ne.symm hab, and_false, false_and, sub_self]
    exact hcos
  · by_cases h2 : r = a ∧ s = b
    · rcases h2 with ⟨rfl, rfl⟩
      simp only [↓reduceIte, and_self, hab, Ne.symm hab, and_false, sub_zero]
      exact hsin
    · by_cases h3 : r = b ∧ s = a
      · rcases h3 with ⟨rfl, rfl⟩
        simp only [↓reduceIte, and_self, hab, Ne.symm hab, zero_sub]
        exact hsin.neg
      · by_cases h4 : r = b ∧ s = b
        · rcases h4 with ⟨rfl, rfl⟩
          simp only [↓reduceIte, hab, Ne.symm hab, and_false, false_and, sub_self]
          exact hcos
        · have h2' : ¬ (a = r ∧ b = s) := fun ⟨hr, hs⟩ => h2 ⟨hr.symm, hs.symm⟩
          have h3' : ¬ (b = r ∧ a = s) := fun ⟨hr, hs⟩ => h3 ⟨hr.symm, hs.symm⟩
          simp only [h1, h2, h3, h4, h2', h3', ↓reduceIte, sub_self]
          by_cases hrs : r = s
          · simp only [hrs, ↓reduceIte]; exact hasDerivAt_const (0 : ℝ) (1 : ℂ)
          · simp only [hrs, ↓reduceIte]; exact hasDerivAt_const (0 : ℝ) (0 : ℂ)

private theorem hasDerivAt_givensImag {d : ℕ} {a b : Fin d} (hab : a ≠ b) (r s : Fin d) :
    HasDerivAt (fun t : ℝ => givensImag a b t r s)
      ((Complex.I • (Matrix.single a b (1 : ℂ) + Matrix.single b a (1 : ℂ))) r s) 0 := by
  have hcos : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (0 : ℂ) 0 := by
    simpa only [Real.sin_zero, neg_zero, Complex.ofReal_zero] using
      (Real.hasDerivAt_cos 0).ofReal_comp
  have hsin : HasDerivAt (fun t : ℝ => Complex.I * (Real.sin t : ℂ)) Complex.I 0 := by
    have h : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (1 : ℂ) 0 := by
      simpa only [Real.cos_zero, Complex.ofReal_one] using (Real.hasDerivAt_sin 0).ofReal_comp
    simpa using h.const_mul Complex.I
  simp only [givensImag, of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
    smul_eq_mul]
  by_cases h1 : r = a ∧ s = a
  · rcases h1 with ⟨rfl, rfl⟩
    simp only [↓reduceIte, hab, Ne.symm hab, and_false, false_and, add_zero, mul_zero]
    exact hcos
  · by_cases h2 : r = a ∧ s = b
    · rcases h2 with ⟨rfl, rfl⟩
      simp only [↓reduceIte, and_self, hab, Ne.symm hab, and_false, add_zero, mul_one]
      exact hsin
    · by_cases h3 : r = b ∧ s = a
      · rcases h3 with ⟨rfl, rfl⟩
        simp only [↓reduceIte, and_self, hab, Ne.symm hab, zero_add, mul_one]
        exact hsin
      · by_cases h4 : r = b ∧ s = b
        · rcases h4 with ⟨rfl, rfl⟩
          simp only [↓reduceIte, hab, Ne.symm hab, and_false, false_and, add_zero, mul_zero]
          exact hcos
        · have h2' : ¬ (a = r ∧ b = s) := fun ⟨hr, hs⟩ => h2 ⟨hr.symm, hs.symm⟩
          have h3' : ¬ (b = r ∧ a = s) := fun ⟨hr, hs⟩ => h3 ⟨hr.symm, hs.symm⟩
          simp only [h1, h2, h3, h4, h2', h3', ↓reduceIte, add_zero, mul_zero]
          by_cases hrs : r = s
          · simp only [hrs, ↓reduceIte]; exact hasDerivAt_const (0 : ℝ) (1 : ℂ)
          · simp only [hrs, ↓reduceIte]; exact hasDerivAt_const (0 : ℝ) (0 : ℂ)

/-- **Haar right-invariance integration by parts** along any differentiable unitary curve `V(t)`
with `V(0) = 1` and skew-Hermitian tangent `X` (`Xᴴ = -X`). -/
private theorem haar_ibp_unitary_curve {n d : ℕ}
    (V : ℝ → Matrix.unitaryGroup (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ)
    (hV0 : (V 0 : Matrix (Fin d) (Fin d) ℂ) = 1)
    (hVd : ∀ r s : Fin d, HasDerivAt (fun t : ℝ => (V t : Matrix (Fin d) (Fin d) ℂ) r s) (X r s) 0)
    (hXskew : Xᴴ = -X)
    (A : Matrix (Fin d) (Fin d) ℂ) (P : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (i j : Fin d) (x y : Fin n → Fin d) :
    let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
    (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      ((U : Matrix (Fin d) (Fin d) ℂ) * (X * A - A * X) *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
      (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * P *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y ∂(unitaryHaarProb d)) +
    (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      ((U : Matrix (Fin d) (Fin d) ℂ) * A * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
      (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) *
        (derivTensorPow (n := n) X * P - P * derivTensorPow (n := n) X) *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y ∂(unitaryHaarProb d)) = 0 := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
  have hmeas_eq := unitaryHaarProb_eq d
  -- Define the smooth curves B(t) = V(t) A V(t)ᴴ and Q(t) = V(t)^{⊗ n} P (V(t)ᴴ)^{⊗ n}
  let B : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t =>
    (V t : Matrix (Fin d) (Fin d) ℂ) * A * (V t : Matrix (Fin d) (Fin d) ℂ)ᴴ
  let Q : ℝ → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ := fun t =>
    tensorPowerState n (V t : Matrix (Fin d) (Fin d) ℂ) * P *
      (tensorPowerState n (V t : Matrix (Fin d) (Fin d) ℂ))ᴴ
  -- Derivative of (V t)ᴴ r s is Xᴴ r s = (-X) r s
  have hconj_deriv : ∀ {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' 0 →
      HasDerivAt (fun t => star (f t)) (star f') 0 := by
    intro f f' hf
    have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hf
    have hval : Complex.conjCLE.toContinuousLinearMap f' = star f' := by simp
    rw [hval] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)
  have hVhd : ∀ r s : Fin d,
      HasDerivAt (fun t : ℝ => (V t : Matrix (Fin d) (Fin d) ℂ)ᴴ r s) ((-X) r s) 0 := by
    intro r s
    have hval : star (X s r) = (-X) r s := by
      have := congrFun (congrFun hXskew r) s
      simpa [conjTranspose_apply] using this
    rw [← hval]
    exact hconj_deriv (hVd s r)
  have hBd : ∀ p q : Fin d, HasDerivAt (fun t : ℝ => B t p q) ((X * A - A * X) p q) 0 := by
    intro p q
    have hsum : (fun t : ℝ => B t p q) = fun t =>
        ∑ r : Fin d, ∑ s : Fin d,
          (V t : Matrix (Fin d) (Fin d) ℂ) p r * A r s *
            (V t : Matrix (Fin d) (Fin d) ℂ)ᴴ s q := by
      funext t
      simp only [B, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hsum]
    have hd := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun s (_ : s ∈ Finset.univ) =>
        ((hVd p r).mul_const (A r s)).mul (hVhd s q)
    convert hd using 1
    simp only [hV0, conjTranspose_one, Matrix.one_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.neg_apply]
    have hsplit : ∑ r : Fin d, ∑ s : Fin d,
          (X p r * A r s * (if s = q then 1 else 0) +
            (if p = r then 1 else 0) * A r s * -X s q) =
        (∑ r : Fin d, ∑ s : Fin d, X p r * A r s * (if s = q then 1 else 0)) -
        (∑ r : Fin d, ∑ s : Fin d, (if p = r then 1 else 0) * A r s * X s q) := by
      simp_rw [mul_neg, ← sub_eq_add_neg, Finset.sum_sub_distrib]
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => by simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => by simp
  have hVtd : ∀ u v : Fin n → Fin d,
      HasDerivAt (fun t : ℝ => tensorPowerState n (V t : Matrix (Fin d) (Fin d) ℂ) u v)
        (derivTensorPow (n := n) X u v) 0 :=
    hasDerivAt_tensorPowerState_entry (fun t => (V t : Matrix (Fin d) (Fin d) ℂ)) X hV0 hVd
  have hVthd : ∀ u v : Fin n → Fin d,
      HasDerivAt (fun t : ℝ => (tensorPowerState n (V t : Matrix (Fin d) (Fin d) ℂ))ᴴ u v)
        ((-derivTensorPow (n := n) X) u v) 0 := by
    intro u v
    have hval : star (derivTensorPow (n := n) X v u) = (-derivTensorPow (n := n) X) u v := by
      have hct : (derivTensorPow (n := n) X)ᴴ = -derivTensorPow (n := n) X := by
        rw [derivTensorPow_conjTranspose, hXskew,
          show -X = (-1 : ℂ) • X by simp, derivTensorPow_smul]; simp
      have := congrFun (congrFun hct u) v
      simpa [conjTranspose_apply] using this
    rw [← hval]
    exact hconj_deriv (hVtd v u)
  have hQd : ∀ u v : Fin n → Fin d,
      HasDerivAt (fun t : ℝ => Q t u v)
        ((derivTensorPow (n := n) X * P - P * derivTensorPow (n := n) X) u v) 0 := by
    intro u v
    have hsum : (fun t : ℝ => Q t u v) = fun t =>
        ∑ w : Fin n → Fin d, ∑ z : Fin n → Fin d,
          tensorPowerState n (V t : Matrix (Fin d) (Fin d) ℂ) u w * P w z *
            (tensorPowerState n (V t : Matrix (Fin d) (Fin d) ℂ))ᴴ z v := by
      funext t
      simp only [Q, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hsum]
    have hd := HasDerivAt.fun_sum fun w (_ : w ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun z (_ : z ∈ Finset.univ) =>
        ((hVtd u w).mul_const (P w z)).mul (hVthd z v)
    convert hd using 1
    simp only [hV0, tensorPowerState_one, conjTranspose_one, Matrix.one_apply, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.neg_apply]
    have hsplit : ∑ w : Fin n → Fin d, ∑ z : Fin n → Fin d,
          (derivTensorPow (n := n) X u w * P w z * (if z = v then 1 else 0) +
            (if u = w then 1 else 0) * P w z * -derivTensorPow (n := n) X z v) =
        (∑ w : Fin n → Fin d, ∑ z : Fin n → Fin d,
          derivTensorPow (n := n) X u w * P w z * (if z = v then 1 else 0)) -
        (∑ w : Fin n → Fin d, ∑ z : Fin n → Fin d,
          (if u = w then 1 else 0) * P w z * derivTensorPow (n := n) X z v) := by
      simp_rw [mul_neg, ← sub_eq_add_neg, Finset.sum_sub_distrib]
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => by simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => by simp
  -- Bilinear expansion of ∫ U, (U * M * Uᴴ)_{i,j} * (U^{⊗ n} * N * (Uᴴ)^{⊗ n})_{x,y}
  let coeff (p q : Fin d) (u v : Fin n → Fin d) : ℂ :=
    ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      ((U : Matrix (Fin d) (Fin d) ℂ) i p * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ q j) *
      (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) x u *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ v y) ∂(unitaryHaarProb d)
  have hint_c : ∀ p q u v, Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      ((U : Matrix (Fin d) (Fin d) ℂ) i p * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ q j) *
      (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) x u *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ v y)) (unitaryHaarProb d) := by
    intro p q u v
    rw [hmeas_eq]
    have hcU : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (U : Matrix (Fin d) (Fin d) ℂ) := continuous_subtype_val
    have hc1 : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (U : Matrix (Fin d) (Fin d) ℂ) i p :=
      (continuous_apply p).comp ((continuous_apply i).comp hcU)
    have hc2 : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ q j :=
      continuous_star.comp ((continuous_apply q).comp ((continuous_apply j).comp hcU))
    have hcT := continuous_tensorPowerState_unitary n d
    have hc3 : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) x u :=
      (continuous_apply u).comp ((continuous_apply x).comp hcT)
    have hc4 : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ v y :=
      continuous_star.comp ((continuous_apply v).comp ((continuous_apply y).comp hcT))
    exact ((hc1.mul hc2).mul (hc3.mul hc4)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hexpand : ∀ (M : Matrix (Fin d) (Fin d) ℂ) (N : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ),
      (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * N *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y ∂(unitaryHaarProb d)) =
      ∑ p : Fin d, ∑ q : Fin d, ∑ u : Fin n → Fin d, ∑ v : Fin n → Fin d,
        coeff p q u v * (M p q * N u v) := by
    intro M N
    have hpt : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * N *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y =
        ∑ p : Fin d, ∑ q : Fin d, ∑ u : Fin n → Fin d, ∑ v : Fin n → Fin d,
          (((U : Matrix (Fin d) (Fin d) ℂ) i p * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ q j) *
            (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) x u *
              (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ v y)) *
          (M p q * N u v) := by
      intro U
      have h1 : ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j =
          ∑ p : Fin d, ∑ q : Fin d,
            (U : Matrix (Fin d) (Fin d) ℂ) i p * M p q * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ q j := by
        simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      have h2 : (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * N *
            (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y =
          ∑ u : Fin n → Fin d, ∑ v : Fin n → Fin d,
            tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) x u * N u v *
              (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ v y := by
        simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      rw [h1, h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_finsetSum _ fun p _ =>
      MeasureTheory.integrable_finsetSum _ fun q _ =>
        MeasureTheory.integrable_finsetSum _ fun u _ =>
          MeasureTheory.integrable_finsetSum _ fun v _ => (hint_c p q u v).mul_const _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun q _ =>
      MeasureTheory.integrable_finsetSum _ fun u _ =>
        MeasureTheory.integrable_finsetSum _ fun v _ => (hint_c p q u v).mul_const _]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun u _ =>
      MeasureTheory.integrable_finsetSum _ fun v _ => (hint_c p q u v).mul_const _]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun v _ => (hint_c p q u v).mul_const _]
    refine Finset.sum_congr rfl fun v _ => MeasureTheory.integral_mul_const _ _
  -- Define F(t) = ∫ U, f(U * V(t)) = constant in t by Haar right invariance
  let F : ℝ → ℂ := fun t =>
    ∑ p : Fin d, ∑ q : Fin d, ∑ u : Fin n → Fin d, ∑ v : Fin n → Fin d,
      coeff p q u v * (B t p q * Q t u v)
  have hF_const : ∀ t : ℝ, F t = F 0 := by
    intro t
    have hFt : F t = ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((U : Matrix (Fin d) (Fin d) ℂ) * B t * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * Q t *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y ∂(unitaryHaarProb d) :=
      (hexpand (B t) (Q t)).symm
    have hF0 : F 0 = ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((U : Matrix (Fin d) (Fin d) ℂ) * A * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * P *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y ∂(unitaryHaarProb d) := by
      have hB0 : B 0 = A := by simp [B, hV0]
      have hQ0 : Q 0 = P := by simp [Q, hV0, tensorPowerState_one]
      dsimp only [F]
      rw [← hexpand (B 0) (Q 0), hB0, hQ0]
    rw [hFt, hF0]
    have hshift : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((U : Matrix (Fin d) (Fin d) ℂ) * B t * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * Q t *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y =
        (((U * V t : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A *
          ((U * V t : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
        (tensorPowerState n ((U * V t : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
          P * (tensorPowerState n
            ((U * V t : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y := by
      intro U
      simp only [B, Q, Submonoid.coe_mul, conjTranspose_mul, ← tensorPowerState_mul,
        Matrix.mul_assoc]
    simp_rw [hshift, hmeas_eq]
    exact MeasureTheory.integral_mul_right_eq_self
      (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        ((U : Matrix (Fin d) (Fin d) ℂ) * A * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * P *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y) (V t)
  have hFd1 : HasDerivAt F
      (∑ p : Fin d, ∑ q : Fin d, ∑ u : Fin n → Fin d, ∑ v : Fin n → Fin d,
        coeff p q u v *
          ((X * A - A * X) p q * P u v +
            A p q * (derivTensorPow (n := n) X * P - P * derivTensorPow (n := n) X) u v)) 0 := by
    have hB0 : B 0 = A := by simp [B, hV0]
    have hQ0 : Q 0 = P := by simp [Q, hV0, tensorPowerState_one]
    have hd := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) =>
        HasDerivAt.fun_sum fun u (_ : u ∈ Finset.univ) =>
          HasDerivAt.fun_sum fun v (_ : v ∈ Finset.univ) =>
            ((hBd p q).mul (hQd u v)).const_mul (coeff p q u v)
    simpa [F, hB0, hQ0] using hd
  have hFd2 : HasDerivAt F 0 0 := by
    have heq : F = fun _ => F 0 := funext hF_const
    rw [heq]; exact hasDerivAt_const 0 _
  have hzero := hFd1.unique hFd2
  rw [hexpand (X * A - A * X) P, hexpand A (derivTensorPow X * P - P * derivTensorPow X)]
  rw [← hzero]
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- **Complexified Haar integration by parts** for elementary raising matrices `E_{a,b}` (`a ≠ b`),
obtained by combining `givensReal a b` and `givensImag a b`. -/
theorem haar_ibp_single {n d : ℕ} {a b : Fin d} (hab : a ≠ b)
    (A : Matrix (Fin d) (Fin d) ℂ) (P : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (i j : Fin d) (x y : Fin n → Fin d) :
    let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
    (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      ((U : Matrix (Fin d) (Fin d) ℂ) *
        (Matrix.single a b (1 : ℂ) * A - A * Matrix.single a b (1 : ℂ)) *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
      (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * P *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y ∂(unitaryHaarProb d)) +
    (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      ((U : Matrix (Fin d) (Fin d) ℂ) * A * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
      (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) *
        (derivTensorPow (n := n) (Matrix.single a b (1 : ℂ)) * P -
          P * derivTensorPow (n := n) (Matrix.single a b (1 : ℂ))) *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y ∂(unitaryHaarProb d)) = 0 := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
  have hmeas_eq := unitaryHaarProb_eq d
  let XR : Matrix (Fin d) (Fin d) ℂ := Matrix.single a b 1 - Matrix.single b a 1
  let XI : Matrix (Fin d) (Fin d) ℂ := Complex.I • (Matrix.single a b 1 + Matrix.single b a 1)
  have hXRskew : XRᴴ = -XR := by
    ext r s; simp [XR, conjTranspose_apply, Matrix.single_apply, and_comm]
  have hXIskew : XIᴴ = -XI := by
    have hsym : (Matrix.single a b (1 : ℂ) + Matrix.single b a (1 : ℂ))ᴴ =
        Matrix.single a b (1 : ℂ) + Matrix.single b a (1 : ℂ) := by
      ext r s; simp [conjTranspose_apply, Matrix.single_apply, and_comm, add_comm]
    simp only [XI, conjTranspose_smul, hsym, Complex.star_def, Complex.conj_I, neg_smul]
  have hE : Matrix.single a b (1 : ℂ) = ((2 : ℂ)⁻¹) • XR - (Complex.I / 2) • XI := by
    ext r s
    simp only [XR, XI, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    by_cases h1 : r = a ∧ s = b
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [↓reduceIte, hab, Ne.symm hab, and_false, sub_zero, add_zero]
      calc (1 : ℂ) = 2⁻¹ * 1 - (Complex.I * Complex.I) / 2 := by rw [hI2]; ring
        _ = 2⁻¹ * 1 - Complex.I / 2 * (Complex.I * 1) := by ring
    · by_cases h2 : r = b ∧ s = a
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [↓reduceIte, hab, Ne.symm hab, and_false, zero_sub, zero_add]
        calc (0 : ℂ) = 2⁻¹ * (-1) - (Complex.I * Complex.I) / 2 := by rw [hI2]; ring
          _ = 2⁻¹ * -1 - Complex.I / 2 * (Complex.I * 1) := by ring
      · have h1' : ¬ (a = r ∧ b = s) := fun ⟨hr, hs⟩ => h1 ⟨hr.symm, hs.symm⟩
        have h2' : ¬ (b = r ∧ a = s) := fun ⟨hr, hs⟩ => h2 ⟨hr.symm, hs.symm⟩
        simp [h1', h2']
  have h1 := haar_ibp_unitary_curve (fun t => ⟨givensReal a b t, givensReal_mem_unitary hab t⟩)
    XR (givensReal_zero hab) (hasDerivAt_givensReal hab) hXRskew A P i j x y
  have h2 := haar_ibp_unitary_curve (fun t => ⟨givensImag a b t, givensImag_mem_unitary hab t⟩)
    XI (givensImag_zero hab) (hasDerivAt_givensImag hab) hXIskew A P i j x y
  -- Integrability helper for arbitrary M, N
  have hint_MN : ∀ (M : Matrix (Fin d) (Fin d) ℂ)
      (N : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ),
      Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * N *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y) (unitaryHaarProb d) := by
    intro M N
    rw [hmeas_eq]
    have hcU : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (U : Matrix (Fin d) (Fin d) ℂ) := continuous_subtype_val
    have hcUh : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ :=
      continuous_pi fun r => continuous_pi fun s =>
        continuous_star.comp ((continuous_apply r).comp ((continuous_apply s).comp hcU))
    have hcT := continuous_tensorPowerState_unitary n d
    have hcTh : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ :=
      continuous_pi fun r => continuous_pi fun s =>
        continuous_star.comp ((continuous_apply r).comp ((continuous_apply s).comp hcT))
    have hc1 : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j :=
      (continuous_apply j).comp ((continuous_apply i).comp
        ((hcU.mul continuous_const).mul hcUh))
    have hc2 : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * N *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y :=
      (continuous_apply y).comp ((continuous_apply x).comp
        ((hcT.mul continuous_const).mul hcTh))
    exact (hc1.mul hc2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomm1 : Matrix.single a b (1 : ℂ) * A - A * Matrix.single a b (1 : ℂ) =
      (2 : ℂ)⁻¹ • (XR * A - A * XR) - (Complex.I / 2) • (XI * A - A * XI) := by
    rw [hE]; ext r s; simp [Matrix.sub_mul, Matrix.mul_sub]
    ring
  have hcomm2 : derivTensorPow (n := n) (Matrix.single a b (1 : ℂ)) * P -
        P * derivTensorPow (n := n) (Matrix.single a b (1 : ℂ)) =
      (2 : ℂ)⁻¹ • (derivTensorPow (n := n) XR * P - P * derivTensorPow (n := n) XR) -
        (Complex.I / 2) • (derivTensorPow (n := n) XI * P - P * derivTensorPow (n := n) XI) := by
    rw [hE, derivTensorPow_sub, derivTensorPow_smul, derivTensorPow_smul]
    ext u v
    simp [Matrix.sub_mul, Matrix.mul_sub]
    ring
  have hL : (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((U : Matrix (Fin d) (Fin d) ℂ) *
          (Matrix.single a b (1 : ℂ) * A - A * Matrix.single a b (1 : ℂ)) *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * P *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y ∂(unitaryHaarProb d)) =
      (2 : ℂ)⁻¹ * (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((U : Matrix (Fin d) (Fin d) ℂ) * (XR * A - A * XR) *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * P *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y ∂(unitaryHaarProb d)) -
      (Complex.I / 2) * (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((U : Matrix (Fin d) (Fin d) ℂ) * (XI * A - A * XI) *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * P *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y ∂(unitaryHaarProb d)) := by
    rw [hcomm1]
    have hpt : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((U : Matrix (Fin d) (Fin d) ℂ) *
            ((2 : ℂ)⁻¹ • (XR * A - A * XR) - (Complex.I / 2) • (XI * A - A * XI)) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * P *
            (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y =
        (2 : ℂ)⁻¹ * (((U : Matrix (Fin d) (Fin d) ℂ) * (XR * A - A * XR) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * P *
            (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y) -
        (Complex.I / 2) * (((U : Matrix (Fin d) (Fin d) ℂ) * (XI * A - A * XI) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * P *
            (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y) := by
      intro U
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_sub ((hint_MN _ _).const_mul _) ((hint_MN _ _).const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hR : (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((U : Matrix (Fin d) (Fin d) ℂ) * A * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) *
          (derivTensorPow (n := n) (Matrix.single a b (1 : ℂ)) * P -
            P * derivTensorPow (n := n) (Matrix.single a b (1 : ℂ))) *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y ∂(unitaryHaarProb d)) =
      (2 : ℂ)⁻¹ * (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((U : Matrix (Fin d) (Fin d) ℂ) * A * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) *
          (derivTensorPow (n := n) XR * P - P * derivTensorPow (n := n) XR) *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y ∂(unitaryHaarProb d)) -
      (Complex.I / 2) * (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((U : Matrix (Fin d) (Fin d) ℂ) * A * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) *
          (derivTensorPow (n := n) XI * P - P * derivTensorPow (n := n) XI) *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y ∂(unitaryHaarProb d)) := by
    rw [hcomm2]
    have hpt : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((U : Matrix (Fin d) (Fin d) ℂ) * A * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) *
          ((2 : ℂ)⁻¹ • (derivTensorPow (n := n) XR * P - P * derivTensorPow (n := n) XR) -
            (Complex.I / 2) • (derivTensorPow (n := n) XI * P - P * derivTensorPow (n := n) XI)) *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y =
        (2 : ℂ)⁻¹ * (((U : Matrix (Fin d) (Fin d) ℂ) * A * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) *
            (derivTensorPow (n := n) XR * P - P * derivTensorPow (n := n) XR) *
            (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y) -
        (Complex.I / 2) * (((U : Matrix (Fin d) (Fin d) ℂ) * A *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) *
            (derivTensorPow (n := n) XI * P - P * derivTensorPow (n := n) XI) *
            (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y) := by
      intro U
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_sub ((hint_MN _ _).const_mul _) ((hint_MN _ _).const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [hL, hR]
  linear_combination (2 : ℂ)⁻¹ * h1 - (Complex.I / 2) * h2


end KeylUnbiased

end

end Papers.arxiv_2209_02240
