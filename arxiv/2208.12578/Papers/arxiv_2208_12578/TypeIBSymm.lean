module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Al-Zoubi, Alev Kelleci, Tareq
   Hamadneh, "Surfaces of coordinate finite type in the Lorentz-Minkowski 3-space",
   arXiv:2208.12578 (v1), https://arxiv.org/abs/2208.12578. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12578.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Type IB Surfaces of Revolution: Reflection Symmetries and Shared Forms

Ambient Lorentzian reflections (`reflXZEquiv`, `negYEquiv`), sign-reduction invariance for
`typeIBParam`, branch connectedness (`g'^2 - f'^2 = ±1`), and shared first and second
fundamental forms for `typeIBParam f g` (`x(s, θ) = (f(s) sinh θ, g(s), f(s) cosh θ)`) under
`lorentzPPMSign` in `arXiv:2208.12578v1` (Section 2, line 141).

## Main declarations

- `reflXZEquiv`, `signedInner_reflXZEquiv`, `reflXZEquiv_typeIBParam`, `reflXZEquiv_typeIBNormal`
- `negYEquiv`, `signedInner_negYEquiv`, `negYEquiv_typeIBParam`, `negYEquiv_typeIBNormal`
- `typeIB_negF_invariance`, `typeIB_negG_invariance`
- `typeIB_unitSpeed_or_const`, `typeIB_deriv_pos_or_neg`
- `typeIBParam_firstFundForm`, `typeIBParam_secondFundForm`

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`, Section 2, line 141):
  companion spacelike-axis surface of revolution `typeIBParam`.
-/

public section

open scoped BigOperators Matrix
open PseudoEuclidean

namespace Papers.arxiv_2208_12578

private lemma fin2_update_zero (s θ t : ℝ) :
    Function.update (![s, θ] : Fin 2 → ℝ) 0 t = ![t, θ] := by
  ext i; fin_cases i <;> simp

private lemma fin2_update_one (s θ u : ℝ) :
    Function.update (![s, θ] : Fin 2 → ℝ) 1 u = ![s, u] := by
  ext i; fin_cases i <;> simp

private lemma contDiffOn_diffAt {n : WithTop ℕ∞} {a b s : ℝ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ n h (Set.Ioo a b)) (hn : n ≠ 0) (hs : s ∈ Set.Ioo a b) :
    DifferentiableAt ℝ h s :=
  (hh.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt hn

private lemma contDiffOn_deriv_diffAt {a b s : ℝ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (Set.Ioo a b)) (hs : s ∈ Set.Ioo a b) :
    DifferentiableAt ℝ (deriv h) s := by
  have h1 : ContDiffOn ℝ 1 (deriv h) (Set.Ioo a b) :=
    hh.deriv_of_isOpen isOpen_Ioo (by norm_num)
  exact contDiffOn_diffAt h1 (by norm_num) hs

/-! ### 1. Ambient Reflections and Sign-Reduction Invariance -/

/-- Linear involution `(x, y, z) ↦ (-x, y, -z)` preserving `lorentzPPMSign`. -/
def reflXZEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![-v 0, v 1, -v 2]
  invFun v := ![-v 0, v 1, -v 2]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp

@[simp, grind =] theorem reflXZEquiv_apply (v : Fin 3 → ℝ) :
    reflXZEquiv v = ![-v 0, v 1, -v 2] := by rfl

@[simp, grind =] theorem reflXZEquiv_symm_apply (v : Fin 3 → ℝ) :
    reflXZEquiv.symm v = ![-v 0, v 1, -v 2] := by rfl

/-- `reflXZEquiv` preserves `signedInner lorentzPPMSign`. -/
theorem signedInner_reflXZEquiv (u v : Fin 3 → ℝ) :
    signedInner lorentzPPMSign (reflXZEquiv u) (reflXZEquiv v) =
      signedInner lorentzPPMSign u v := by
  simp only [signedInner_lorentzPPMSign, reflXZEquiv_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Linear involution `(x, y, z) ↦ (x, -y, z)` preserving `lorentzPPMSign`. -/
def negYEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 0, -v 1, v 2]
  invFun v := ![v 0, -v 1, v 2]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp

@[simp, grind =] theorem negYEquiv_apply (v : Fin 3 → ℝ) :
    negYEquiv v = ![v 0, -v 1, v 2] := by rfl

@[simp, grind =] theorem negYEquiv_symm_apply (v : Fin 3 → ℝ) :
    negYEquiv.symm v = ![v 0, -v 1, v 2] := by rfl

/-- `negYEquiv` preserves `signedInner lorentzPPMSign`. -/
theorem signedInner_negYEquiv (u v : Fin 3 → ℝ) :
    signedInner lorentzPPMSign (negYEquiv u) (negYEquiv v) =
      signedInner lorentzPPMSign u v := by
  simp only [signedInner_lorentzPPMSign, negYEquiv_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- `reflXZEquiv` replaces `f` by `-f` in `typeIBParam f g`. -/
theorem reflXZEquiv_typeIBParam (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    reflXZEquiv (typeIBParam f g y) = typeIBParam (-f) g y := by
  ext i; fin_cases i <;> simp [typeIBParam_def, neg_mul]

/-- `reflXZEquiv` maps `typeIBNormal f g` to `-typeIBNormal (-f) g`. -/
theorem reflXZEquiv_typeIBNormal (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    reflXZEquiv (typeIBNormal f g y) = -typeIBNormal (-f) g y := by
  ext i
  fin_cases i <;> simp [typeIBNormal_def]

/-- `negYEquiv` replaces `g` by `-g` in `typeIBParam f g`. -/
theorem negYEquiv_typeIBParam (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    negYEquiv (typeIBParam f g y) = typeIBParam f (-g) y := by
  ext i; fin_cases i <;> simp [typeIBParam_def]

/-- `negYEquiv` maps `typeIBNormal f g` to `-typeIBNormal f (-g)`. -/
theorem negYEquiv_typeIBNormal (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    negYEquiv (typeIBNormal f g y) = -typeIBNormal f (-g) y := by
  ext i
  fin_cases i <;> simp [typeIBNormal_def, neg_mul]

private lemma coordPartial_signMap {n : ℕ} {σ : Fin 3 → ℝ} (hσ : ∀ a, σ a ≠ 0)
    (T : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (hT : ∀ v a, T v a = σ a * v a)
    (i : Fin n) (Ψ : (Fin n → ℝ) → Fin 3 → ℝ) (x : Fin n → ℝ) :
    coordPartial i (fun y ↦ T (Ψ y)) x = T (coordPartial i Ψ x) := by
  by_cases hd : DifferentiableAt ℝ (fun t ↦ Ψ (Function.update x i t)) (x i)
  · have hpi : ∀ a, HasDerivAt (fun t ↦ T (Ψ (Function.update x i t)) a)
        (σ a * coordPartial i Ψ x a) (x i) := fun a ↦ by
      have ha : HasDerivAt (fun t ↦ Ψ (Function.update x i t) a)
          (coordPartial i Ψ x a) (x i) := by
        simpa [coordPartial_def] using (hasDerivAt_pi.mp hd.hasDerivAt) a
      simpa [hT] using ha.const_mul (σ a)
    rw [HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr hpi)]
    ext a; exact (hT _ a).symm
  · have hnd : ¬ DifferentiableAt ℝ (fun t ↦ T (Ψ (Function.update x i t))) (x i) := by
      intro hdT
      apply hd
      rw [differentiableAt_pi] at hdT ⊢
      intro a
      have heq : (fun t ↦ Ψ (Function.update x i t) a) =
          fun t ↦ (σ a)⁻¹ * T (Ψ (Function.update x i t)) a := by
        ext t; rw [hT, inv_mul_cancel_left₀ (hσ a)]
      rw [heq]
      exact (hdT a).const_mul (σ a)⁻¹
    rw [coordPartial_def, coordPartial_def, deriv_zero_of_not_differentiableAt hnd,
      deriv_zero_of_not_differentiableAt hd, map_zero]

private lemma secondPartial_signMap {n : ℕ} {σ : Fin 3 → ℝ} (hσ : ∀ a, σ a ≠ 0)
    (T : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (hT : ∀ v a, T v a = σ a * v a)
    (i j : Fin n) (Ψ : (Fin n → ℝ) → Fin 3 → ℝ) (x : Fin n → ℝ) :
    secondPartial i j (fun y ↦ T (Ψ y)) x = T (secondPartial i j Ψ x) := by
  have hfun : coordPartial j (fun y ↦ T (Ψ y)) = fun y ↦ T (coordPartial j Ψ y) :=
    funext fun y ↦ coordPartial_signMap hσ T hT j Ψ y
  rw [secondPartial_def, hfun, coordPartial_signMap hσ T hT, secondPartial_def]

private lemma signMap_invariance {σ : Fin 3 → ℝ} (hσ2 : ∀ a, σ a ^ 2 = 1)
    (T : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (hT : ∀ v a, T v a = σ a * v a)
    (hinner : ∀ u v, signedInner lorentzPPMSign (T u) (T v) = signedInner lorentzPPMSign u v)
    (Ψ N : (Fin 2 → ℝ) → Fin 3 → ℝ) (U : Set (Fin 2 → ℝ)) :
    (IsNonParabolicOn lorentzPPMSign (fun y ↦ T (Ψ y)) (fun y ↦ T (N y)) U ↔
      IsNonParabolicOn lorentzPPMSign Ψ N U) ∧
    (IsMinimalHypersurfaceOn lorentzPPMSign (fun y ↦ T (Ψ y)) (fun y ↦ T (N y)) U ↔
      IsMinimalHypersurfaceOn lorentzPPMSign Ψ N U) ∧
    (IsCoordFiniteTypeIII lorentzPPMSign (fun y ↦ T (Ψ y)) (fun y ↦ T (N y)) U ↔
      IsCoordFiniteTypeIII lorentzPPMSign Ψ N U) := by
  have hσ : ∀ a, σ a ≠ 0 := fun a h0 ↦ by have h1 := hσ2 a; rw [h0] at h1; norm_num at h1
  have hI : ∀ x, firstFundForm lorentzPPMSign (fun y ↦ T (Ψ y)) x =
      firstFundForm lorentzPPMSign Ψ x := fun x ↦ by
    ext i j; simp only [firstFundForm_apply, coordPartial_signMap hσ T hT, hinner]
  have hII : ∀ x, secondFundForm lorentzPPMSign (fun y ↦ T (Ψ y)) (fun y ↦ T (N y)) x =
      secondFundForm lorentzPPMSign Ψ N x := fun x ↦ by
    ext i j; simp only [secondFundForm_apply, secondPartial_signMap hσ T hT, hinner]
  have hUN : ∀ x, IsUnitNormalAt lorentzPPMSign (fun y ↦ T (Ψ y)) (fun y ↦ T (N y)) x ↔
      IsUnitNormalAt lorentzPPMSign Ψ N x := fun x ↦ by
    simp only [isUnitNormalAt_iff, coordPartial_signMap hσ T hT, hinner]
  have hS : ∀ x, shapeOp lorentzPPMSign (fun y ↦ T (Ψ y)) (fun y ↦ T (N y)) x =
      shapeOp lorentzPPMSign Ψ N x := fun x ↦ by
    simp only [shapeOp_def, hI, hII]
  have hK : ∀ x, gaussCurv lorentzPPMSign (fun y ↦ T (Ψ y)) (fun y ↦ T (N y)) x =
      gaussCurv lorentzPPMSign Ψ N x := fun x ↦ by
    simp only [gaussCurv_def, hinner, hI, hII]
  have hH : ∀ x, meanCurv lorentzPPMSign (fun y ↦ T (Ψ y)) (fun y ↦ T (N y)) x =
      meanCurv lorentzPPMSign Ψ N x := fun x ↦ by
    simp only [meanCurv_def, hinner, hS]
  have hIII : thirdFundForm lorentzPPMSign (fun y ↦ T (N y)) =
      thirdFundForm lorentzPPMSign N := funext fun x ↦ by
    ext i j; simp only [thirdFundForm_apply, coordPartial_signMap hσ T hT, hinner]
  have hLap : ∀ x, thirdFundLaplacianVec lorentzPPMSign (fun y ↦ T (N y)) (fun y ↦ T (Ψ y)) x =
      T (thirdFundLaplacianVec lorentzPPMSign N Ψ x) := fun x ↦ by
    ext a
    have hfun : (fun y ↦ T (Ψ y) a) = fun y ↦ σ a * Ψ y a := funext fun y ↦ hT (Ψ y) a
    rw [thirdFundLaplacianVec_apply, thirdFundLaplacian_def, hIII, hT, hfun,
      coordBeltramiLaplacian_smul, ← thirdFundLaplacian_def, ← thirdFundLaplacianVec_apply]
  refine ⟨?_, ?_, ?_⟩
  · simp only [isNonParabolicOn_iff, isNonDegenerateAt_iff, hI, hUN, hK]
  · simp only [isMinimalHypersurfaceOn_iff, isNonDegenerateAt_iff, hI, hUN, hH]
  · constructor
    · intro hA
      obtain ⟨A, hA⟩ := isCoordFiniteTypeIII_iff.mp hA
      refine isCoordFiniteTypeIII_iff.mpr ⟨Matrix.of fun i j ↦ σ i * A i j * σ j,
        satisfiesMatrixLaplaceIII_iff.mpr fun x hx ↦ ?_⟩
      have hx' := (satisfiesMatrixLaplaceIII_iff.mp hA) x hx
      rw [hLap] at hx'
      ext i
      have hcon : σ i * T (thirdFundLaplacianVec lorentzPPMSign N Ψ x) i =
          σ i * A.mulVec (fun a ↦ T (Ψ x) a) i := congr_arg (σ i * ·) (congr_fun hx' i)
      rw [hT, ← mul_assoc, ← sq, hσ2 i, one_mul] at hcon
      rw [hcon, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.of_apply, hT]
      ring
    · intro hB
      obtain ⟨B, hB⟩ := isCoordFiniteTypeIII_iff.mp hB
      refine isCoordFiniteTypeIII_iff.mpr ⟨Matrix.of fun i j ↦ σ i * B i j * σ j,
        satisfiesMatrixLaplaceIII_iff.mpr fun x hx ↦ ?_⟩
      rw [hLap]
      ext i
      rw [hT, congr_fun ((satisfiesMatrixLaplaceIII_iff.mp hB) x hx) i, Matrix.mulVec,
        dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.of_apply, hT]
      trans σ i * (B i j * (σ j ^ 2 * Ψ x j))
      · rw [hσ2 j, one_mul]
      · ring

private lemma negNormal_invariance (Ψ N : (Fin 2 → ℝ) → Fin 3 → ℝ) (U : Set (Fin 2 → ℝ)) :
    (IsNonParabolicOn lorentzPPMSign Ψ (-N) U ↔ IsNonParabolicOn lorentzPPMSign Ψ N U) ∧
    (IsMinimalHypersurfaceOn lorentzPPMSign Ψ (-N) U ↔
      IsMinimalHypersurfaceOn lorentzPPMSign Ψ N U) ∧
    (IsCoordFiniteTypeIII lorentzPPMSign Ψ (-N) U ↔
      IsCoordFiniteTypeIII lorentzPPMSign Ψ N U) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [isNonParabolicOn_iff, gaussCurv_neg]
  · simp [isMinimalHypersurfaceOn_iff, meanCurv_neg]
  · simp [isCoordFiniteTypeIII_iff, satisfiesMatrixLaplaceIII_iff]

private lemma reflXZ_sign_apply (v : Fin 3 → ℝ) (a : Fin 3) :
    reflXZEquiv v a = ![-1, 1, -1] a * v a := by
  fin_cases a <;> simp

private lemma negY_sign_apply (v : Fin 3 → ℝ) (a : Fin 3) :
    negYEquiv v a = ![1, -1, 1] a * v a := by
  fin_cases a <;> simp

/-- Negating `f` preserves non-parabolicity, minimality, finite `III`-type, quadrics, and both
spacelike-axis catenoids for `typeIBParam f g`. -/
theorem typeIB_negF_invariance (f g : ℝ → ℝ) (U : Set (Fin 2 → ℝ)) (c : ℝ) :
    (IsNonParabolicOn lorentzPPMSign (typeIBParam (-f) g) (typeIBNormal (-f) g) U ↔
      IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) U) ∧
    (IsMinimalHypersurfaceOn lorentzPPMSign (typeIBParam (-f) g) (typeIBNormal (-f) g) U ↔
      IsMinimalHypersurfaceOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) U) ∧
    (IsCoordFiniteTypeIII lorentzPPMSign (typeIBParam (-f) g) (typeIBNormal (-f) g) U ↔
      IsCoordFiniteTypeIII lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) U) ∧
    (IsOnPseudosphere lorentzPPMSign (typeIBParam (-f) g) U c ↔
      IsOnPseudosphere lorentzPPMSign (typeIBParam f g) U c) ∧
    (IsOnHyperbolicSpace lorentzPPMSign (typeIBParam (-f) g) U c ↔
      IsOnHyperbolicSpace lorentzPPMSign (typeIBParam f g) U c) ∧
    (IsCatenoidSecondKind (typeIBParam (-f) g) U ↔
      IsCatenoidSecondKind (typeIBParam f g) U) ∧
    (IsCatenoidFourthKind (typeIBParam (-f) g) U ↔
      IsCatenoidFourthKind (typeIBParam f g) U) := by
  have hp : typeIBParam (-f) g = fun y ↦ reflXZEquiv (typeIBParam f g y) :=
    funext fun y ↦ (reflXZEquiv_typeIBParam f g y).symm
  have hn : typeIBNormal (-f) g = -(fun y ↦ reflXZEquiv (typeIBNormal f g y)) := by
    ext y a
    have h := congr_fun (reflXZEquiv_typeIBNormal f g y) a
    simp only [Pi.neg_apply] at h ⊢
    linarith
  have hσ2 : ∀ a : Fin 3, (![-1, 1, -1] : Fin 3 → ℝ) a ^ 2 = 1 := fun a ↦ by
    fin_cases a <;> norm_num
  have h1 := signMap_invariance hσ2 reflXZEquiv reflXZ_sign_apply signedInner_reflXZEquiv
    (typeIBParam f g) (typeIBNormal f g) U
  have h2 := negNormal_invariance (fun y ↦ reflXZEquiv (typeIBParam f g y))
    (fun y ↦ reflXZEquiv (typeIBNormal f g y)) U
  rw [hp, hn]
  refine ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2, ?_, ?_, ?_, ?_⟩
  · simp only [isOnPseudosphere_iff, mem_pseudoSphere_iff, sub_zero, signedInner_reflXZEquiv]
  · simp only [isOnHyperbolicSpace_iff, mem_pseudoHyperbolicSphere_iff, sub_zero,
      signedInner_reflXZEquiv]
  · simp [isCatenoidSecondKind_def, reflXZEquiv_apply]
  · simp [isCatenoidFourthKind_def, reflXZEquiv_apply]

/-- Negating `g` preserves non-parabolicity, minimality, finite `III`-type, quadrics, and both
spacelike-axis catenoids for `typeIBParam f g`. -/
theorem typeIB_negG_invariance (f g : ℝ → ℝ) (U : Set (Fin 2 → ℝ)) (c : ℝ) :
    (IsNonParabolicOn lorentzPPMSign (typeIBParam f (-g)) (typeIBNormal f (-g)) U ↔
      IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) U) ∧
    (IsMinimalHypersurfaceOn lorentzPPMSign (typeIBParam f (-g)) (typeIBNormal f (-g)) U ↔
      IsMinimalHypersurfaceOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) U) ∧
    (IsCoordFiniteTypeIII lorentzPPMSign (typeIBParam f (-g)) (typeIBNormal f (-g)) U ↔
      IsCoordFiniteTypeIII lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) U) ∧
    (IsOnPseudosphere lorentzPPMSign (typeIBParam f (-g)) U c ↔
      IsOnPseudosphere lorentzPPMSign (typeIBParam f g) U c) ∧
    (IsOnHyperbolicSpace lorentzPPMSign (typeIBParam f (-g)) U c ↔
      IsOnHyperbolicSpace lorentzPPMSign (typeIBParam f g) U c) ∧
    (IsCatenoidSecondKind (typeIBParam f (-g)) U ↔
      IsCatenoidSecondKind (typeIBParam f g) U) ∧
    (IsCatenoidFourthKind (typeIBParam f (-g)) U ↔
      IsCatenoidFourthKind (typeIBParam f g) U) := by
  have hp : typeIBParam f (-g) = fun y ↦ negYEquiv (typeIBParam f g y) :=
    funext fun y ↦ (negYEquiv_typeIBParam f g y).symm
  have hn : typeIBNormal f (-g) = -(fun y ↦ negYEquiv (typeIBNormal f g y)) := by
    ext y a
    have h := congr_fun (negYEquiv_typeIBNormal f g y) a
    simp only [Pi.neg_apply] at h ⊢
    linarith
  have hσ2 : ∀ a : Fin 3, (![1, -1, 1] : Fin 3 → ℝ) a ^ 2 = 1 := fun a ↦ by
    fin_cases a <;> norm_num
  have h1 := signMap_invariance hσ2 negYEquiv negY_sign_apply signedInner_negYEquiv
    (typeIBParam f g) (typeIBNormal f g) U
  have h2 := negNormal_invariance (fun y ↦ negYEquiv (typeIBParam f g y))
    (fun y ↦ negYEquiv (typeIBNormal f g y)) U
  rw [hp, hn]
  refine ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2, ?_, ?_, ?_, ?_⟩
  · simp only [isOnPseudosphere_iff, mem_pseudoSphere_iff, sub_zero, signedInner_negYEquiv]
  · simp only [isOnHyperbolicSpace_iff, mem_pseudoHyperbolicSphere_iff, sub_zero,
      signedInner_negYEquiv]
  · simp only [isCatenoidSecondKind_def, negYEquiv_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    constructor <;> rintro ⟨a, g₀, ha, h⟩ <;> refine ⟨a, -g₀, ha, fun y hy ↦ ?_⟩
    · have h' := h y hy
      rwa [show (-typeIBParam f g y 1 - g₀) / a = -((typeIBParam f g y 1 - -g₀) / a) by ring,
        Real.cos_neg] at h'
    · have h' := h y hy
      rwa [show (-typeIBParam f g y 1 - -g₀) / a = -((typeIBParam f g y 1 - g₀) / a) by ring,
        Real.cos_neg]
  · simp only [isCatenoidFourthKind_def, negYEquiv_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    constructor <;> rintro ⟨a, g₀, ha, h⟩ <;> refine ⟨a, -g₀, ha, fun y hy ↦ ?_⟩
    · have h' := h y hy
      rw [show (-typeIBParam f g y 1 - g₀) / a = -((typeIBParam f g y 1 - -g₀) / a) by ring,
        Real.sinh_neg, mul_neg, neg_sq] at h'
      exact h'
    · have h' := h y hy
      rw [show (-typeIBParam f g y 1 - -g₀) / a = -((typeIBParam f g y 1 - g₀) / a) by ring,
        Real.sinh_neg, mul_neg, neg_sq]
      exact h'

/-- On `(a, b)`, a `C³` profile satisfying `g'^2 - f'^2 = ±1` pointwise satisfies either
`g'^2 - f'^2 = +1` everywhere or `g'^2 - f'^2 = -1` everywhere. -/
theorem typeIB_unitSpeed_or_const {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = 1 ∨
      deriv g s ^ 2 - deriv f s ^ 2 = -1) :
    (∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = 1) ∨
      (∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = -1) := by
  have hf1 : ContinuousOn (deriv f) (Set.Ioo a b) :=
    (hf.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).continuousOn
  have hg1 : ContinuousOn (deriv g) (Set.Ioo a b) :=
    (hg.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).continuousOn
  have hc1 : ContinuousOn (fun s ↦ deriv g s ^ 2 - deriv f s ^ 2 - 1) (Set.Ioo a b) :=
    ((hg1.pow 2).sub (hf1.pow 2)).sub continuousOn_const
  have hc2 : ContinuousOn (fun s ↦ deriv g s ^ 2 - deriv f s ^ 2 + 1) (Set.Ioo a b) :=
    ((hg1.pow 2).sub (hf1.pow 2)).add continuousOn_const
  have hres := or_forall_eq_zero_of_isPreconnected isPreconnected_Ioo hc1 hc2
    (fun s hs ↦ by rcases hunit s hs with h | h <;> [left; right] <;> linarith)
    (fun s _ h1 h2 ↦ by linarith)
  rcases hres with h | h
  · left; intro s hs; linarith [h s hs]
  · right; intro s hs; linarith [h s hs]

/-- A nowhere-vanishing `C¹` derivative on `(a, b)` has constant sign. -/
theorem typeIB_deriv_pos_or_neg {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 u (Set.Ioo a b)) (hne : ∀ s ∈ Set.Ioo a b, deriv u s ≠ 0) :
    (∀ s ∈ Set.Ioo a b, 0 < deriv u s) ∨ (∀ s ∈ Set.Ioo a b, deriv u s < 0) := by
  have hu1 : ContinuousOn (deriv u) (Set.Ioo a b) :=
    (hu.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).continuousOn
  by_cases hne_int : (Set.Ioo a b).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne_int
    have hconn : IsPreconnected (deriv u '' Set.Ioo a b) := isPreconnected_Ioo.image (deriv u) hu1
    rcases lt_or_gt_of_ne (hne s₀ hs₀) with hneg | hpos
    · right; intro s hs; by_contra hge; push Not at hge
      rcases hconn.ordConnected.out ⟨s₀, hs₀, rfl⟩ ⟨s, hs, rfl⟩ ⟨le_of_lt hneg, hge⟩ with
        ⟨t, ht, ht0⟩
      exact hne t ht ht0
    · left; intro s hs; by_contra hle; push Not at hle
      rcases hconn.ordConnected.out ⟨s, hs, rfl⟩ ⟨s₀, hs₀, rfl⟩ ⟨hle, le_of_lt hpos⟩ with
        ⟨t, ht, ht0⟩
      exact hne t ht ht0
  · left; intro s hs; exact False.elim (hne_int ⟨s, hs⟩)

/-! ### 2. Shared First and Second Fundamental Forms of `typeIBParam` -/

private lemma typeIBParam_coordPartial_zero {f g : ℝ → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) (θ : ℝ) :
    coordPartial 0 (typeIBParam f g) ![s, θ] =
      ![deriv f s * Real.sinh θ, deriv g s, deriv f s * Real.cosh θ] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
  match a with
  | 0 => simpa [fin2_update_zero, typeIBParam_zero] using hf.hasDerivAt.mul_const (Real.sinh θ)
  | 1 => simpa [fin2_update_zero, typeIBParam_one] using hg.hasDerivAt
  | 2 => simpa [fin2_update_zero, typeIBParam_two] using hf.hasDerivAt.mul_const (Real.cosh θ)

private lemma typeIBParam_coordPartial_one (f g : ℝ → ℝ) (s θ : ℝ) :
    coordPartial 1 (typeIBParam f g) ![s, θ] =
      ![f s * Real.cosh θ, 0, f s * Real.sinh θ] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
  match a with
  | 0 => simpa [fin2_update_one, typeIBParam_zero] using (Real.hasDerivAt_sinh θ).const_mul (f s)
  | 1 => simpa [fin2_update_one, typeIBParam_one] using hasDerivAt_const θ (g s)
  | 2 => simpa [fin2_update_one, typeIBParam_two] using (Real.hasDerivAt_cosh θ).const_mul (f s)

/-- First fundamental form of `typeIBParam f g`: `I = diag(g'^2 - f'^2, f^2)`. -/
theorem typeIBParam_firstFundForm {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    firstFundForm lorentzPPMSign (typeIBParam f g) ![s, θ] =
      Matrix.diagonal ![deriv g s ^ 2 - deriv f s ^ 2, f s ^ 2] := by
  have h0 := typeIBParam_coordPartial_zero
    (contDiffOn_diffAt hf (by norm_num) hs) (contDiffOn_diffAt hg (by norm_num) hs) θ
  have h1 := typeIBParam_coordPartial_one f g s θ
  ext i j
  rw [firstFundForm_apply, signedInner_lorentzPPMSign]
  fin_cases i <;> fin_cases j <;>
    simp only [h0, h1, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · calc deriv f s * Real.sinh θ * (deriv f s * Real.sinh θ) + deriv g s * deriv g s -
          deriv f s * Real.cosh θ * (deriv f s * Real.cosh θ)
        = deriv g s ^ 2 - deriv f s ^ 2 * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) := by ring
      _ = deriv g s ^ 2 - deriv f s ^ 2 := by rw [Real.cosh_sq_sub_sinh_sq θ, mul_one]
  · ring
  · ring
  · calc f s * Real.cosh θ * (f s * Real.cosh θ) + 0 * 0 -
          f s * Real.sinh θ * (f s * Real.sinh θ)
        = f s ^ 2 * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) := by ring
      _ = f s ^ 2 := by rw [Real.cosh_sq_sub_sinh_sq θ, mul_one]

/-- Second fundamental form of `typeIBParam f g` relative to `typeIBNormal f g`:
`II = diag(-f'' g' + g'' f', -f g')`. -/
theorem typeIBParam_secondFundForm {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    secondFundForm lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, θ] =
      Matrix.diagonal
        ![-deriv (deriv f) s * deriv g s + deriv (deriv g) s * deriv f s,
          -f s * deriv g s] := by
  have hf0 : DifferentiableAt ℝ f s := contDiffOn_diffAt hf (by norm_num) hs
  have hg0 : DifferentiableAt ℝ g s := contDiffOn_diffAt hg (by norm_num) hs
  have hf1 : DifferentiableAt ℝ (deriv f) s := contDiffOn_deriv_diffAt (hf.of_le (by norm_num)) hs
  have hg1 : DifferentiableAt ℝ (deriv g) s := contDiffOn_deriv_diffAt (hg.of_le (by norm_num)) hs
  have h00 : secondPartial 0 0 (typeIBParam f g) ![s, θ] =
      ![deriv (deriv f) s * Real.sinh θ, deriv (deriv g) s,
        deriv (deriv f) s * Real.cosh θ] := by
    have hev : (fun t ↦ coordPartial 0 (typeIBParam f g) (Function.update ![s, θ] 0 t)) =ᶠ[nhds s]
        fun t ↦ ![deriv f t * Real.sinh θ, deriv g t, deriv f t * Real.cosh θ] := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      rw [fin2_update_zero]
      exact typeIBParam_coordPartial_zero
        (contDiffOn_diffAt hf (by norm_num) ht) (contDiffOn_diffAt hg (by norm_num) ht) θ
    refine HasDerivAt.secondPartial_eq ((hasDerivAt_pi.mpr fun a ↦ ?_).congr_of_eventuallyEq hev)
    match a with
    | 0 => simpa using hf1.hasDerivAt.mul_const (Real.sinh θ)
    | 1 => simpa using hg1.hasDerivAt
    | 2 => simpa using hf1.hasDerivAt.mul_const (Real.cosh θ)
  have h01 : secondPartial 0 1 (typeIBParam f g) ![s, θ] =
      ![deriv f s * Real.cosh θ, 0, deriv f s * Real.sinh θ] := by
    have heq : (fun t ↦ coordPartial 1 (typeIBParam f g) (Function.update ![s, θ] 0 t)) =
        fun t ↦ ![f t * Real.cosh θ, 0, f t * Real.sinh θ] := by
      ext t a; rw [fin2_update_zero, typeIBParam_coordPartial_one]
    refine HasDerivAt.secondPartial_eq ?_
    rw [heq]; refine hasDerivAt_pi.mpr fun a ↦ ?_
    match a with
    | 0 => simpa using hf0.hasDerivAt.mul_const (Real.cosh θ)
    | 1 => simpa using hasDerivAt_const s (0 : ℝ)
    | 2 => simpa using hf0.hasDerivAt.mul_const (Real.sinh θ)
  have h10 : secondPartial 1 0 (typeIBParam f g) ![s, θ] =
      ![deriv f s * Real.cosh θ, 0, deriv f s * Real.sinh θ] := by
    have heq : (fun u ↦ coordPartial 0 (typeIBParam f g) (Function.update ![s, θ] 1 u)) =
        fun u ↦ ![deriv f s * Real.sinh u, deriv g s, deriv f s * Real.cosh u] := by
      ext u a; rw [fin2_update_one, typeIBParam_coordPartial_zero hf0 hg0]
    refine HasDerivAt.secondPartial_eq ?_
    rw [heq]; refine hasDerivAt_pi.mpr fun a ↦ ?_
    match a with
    | 0 => simpa using (Real.hasDerivAt_sinh θ).const_mul (deriv f s)
    | 1 => simpa using hasDerivAt_const θ (deriv g s)
    | 2 => simpa using (Real.hasDerivAt_cosh θ).const_mul (deriv f s)
  have h11 : secondPartial 1 1 (typeIBParam f g) ![s, θ] =
      ![f s * Real.sinh θ, 0, f s * Real.cosh θ] := by
    have heq : (fun u ↦ coordPartial 1 (typeIBParam f g) (Function.update ![s, θ] 1 u)) =
        fun u ↦ ![f s * Real.cosh u, 0, f s * Real.sinh u] := by
      ext u a; rw [fin2_update_one, typeIBParam_coordPartial_one]
    refine HasDerivAt.secondPartial_eq ?_
    rw [heq]; refine hasDerivAt_pi.mpr fun a ↦ ?_
    match a with
    | 0 => simpa using (Real.hasDerivAt_cosh θ).const_mul (f s)
    | 1 => simpa using hasDerivAt_const θ (0 : ℝ)
    | 2 => simpa using (Real.hasDerivAt_sinh θ).const_mul (f s)
  ext i j
  rw [secondFundForm_apply, signedInner_lorentzPPMSign]
  fin_cases i <;> fin_cases j <;>
    simp only [h00, h01, h10, h11, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      typeIBNormal_zero, typeIBNormal_one, typeIBNormal_two,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · calc deriv (deriv f) s * Real.sinh θ * (deriv g s * Real.sinh θ) +
          deriv (deriv g) s * deriv f s -
          deriv (deriv f) s * Real.cosh θ * (deriv g s * Real.cosh θ)
        = -deriv (deriv f) s * deriv g s * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) +
          deriv (deriv g) s * deriv f s := by ring
      _ = -deriv (deriv f) s * deriv g s + deriv (deriv g) s * deriv f s := by
          rw [Real.cosh_sq_sub_sinh_sq θ, mul_one]
  · ring
  · ring
  · calc f s * Real.sinh θ * (deriv g s * Real.sinh θ) + 0 * deriv f s -
          f s * Real.cosh θ * (deriv g s * Real.cosh θ)
        = -f s * deriv g s * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) := by ring
      _ = -f s * deriv g s := by rw [Real.cosh_sq_sub_sinh_sq θ, mul_one]

/-- Squared causal norm `⟨n, n⟩ = f'^2 - g'^2` of `typeIBNormal f g`. -/
theorem typeIBNormal_signedInner_self (f g : ℝ → ℝ) (s θ : ℝ) :
    signedInner lorentzPPMSign (typeIBNormal f g ![s, θ]) (typeIBNormal f g ![s, θ]) =
      deriv f s ^ 2 - deriv g s ^ 2 := by
  rw [signedInner_lorentzPPMSign]
  simp only [typeIBNormal_zero, typeIBNormal_one, typeIBNormal_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  calc deriv g s * Real.sinh θ * (deriv g s * Real.sinh θ) + deriv f s * deriv f s -
        deriv g s * Real.cosh θ * (deriv g s * Real.cosh θ)
      = deriv f s ^ 2 - deriv g s ^ 2 * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) := by ring
    _ = deriv f s ^ 2 - deriv g s ^ 2 := by rw [Real.cosh_sq_sub_sinh_sq θ, mul_one]

/-- Unit normal verification for `typeIBParam f g` whenever `(f'^2 - g'^2)^2 = 1`. -/
theorem typeIBParam_isUnitNormalAt {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    {s : ℝ} (hsq : (deriv f s ^ 2 - deriv g s ^ 2) ^ 2 = 1)
    (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    IsUnitNormalAt lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, θ] := by
  refine ⟨by rw [typeIBNormal_signedInner_self, hsq], fun i ↦ ?_⟩
  have h0 := typeIBParam_coordPartial_zero
    (contDiffOn_diffAt hf (by norm_num) hs) (contDiffOn_diffAt hg (by norm_num) hs) θ
  have h1 := typeIBParam_coordPartial_one f g s θ
  rw [signedInner_lorentzPPMSign]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, h0, typeIBNormal_zero, typeIBNormal_one,
      typeIBNormal_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    calc deriv f s * Real.sinh θ * (deriv g s * Real.sinh θ) + deriv g s * deriv f s -
          deriv f s * Real.cosh θ * (deriv g s * Real.cosh θ)
        = deriv f s * deriv g s * (1 - (Real.cosh θ ^ 2 - Real.sinh θ ^ 2)) := by ring
      _ = 0 := by rw [Real.cosh_sq_sub_sinh_sq θ, sub_self, mul_zero]
  · simp only [Fin.mk_one, Fin.isValue, h1, typeIBNormal_zero, typeIBNormal_one,
      typeIBNormal_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring

end Papers.arxiv_2208_12578
