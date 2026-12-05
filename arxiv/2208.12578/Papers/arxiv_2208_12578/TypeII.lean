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

public import Papers.arxiv_2208_12578.TypeIIPlus
public import Papers.arxiv_2208_12578.TypeIIMinus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Type II Surfaces of Revolution: Symmetries, Converses, and Classification (Theorem 10)

Ambient reflections (`reflXYEquiv`, `negZEquiv`), sign-reduction invariance, branch connectedness
(`f'² - g'² = ±1`), converse `Δ^{III} x = A x` proofs, and unified Type II classification
(`typeII_coordFiniteTypeIII_iff`, `typeII_minimal_catenoid`) for `typeIIParam f g` under
`lorentzPPMSign` in `arXiv:2208.12578v1` (Section 3, eqs. `(3.58)--(3.105)`).

## Source correspondence & formalization notes
- `main.tex` (`arXiv:2208.12578v1`, Section 3, lines 479--724).
- Branch note: lines 578--580 claim `S²₁(0, c)` occurs on `II+`; `typeIIPlus_no_pseudosphere`
  disproves it, while `II-` realizes `S²₁(0, c)` (`TypeIIMinus.lean`).
-/

public section

open scoped BigOperators Matrix
open PseudoEuclidean

namespace Papers.arxiv_2208_12578

private lemma fin2_eta (y : Fin 2 → ℝ) : ![y 0, y 1] = y := by ext i; fin_cases i <;> rfl

private lemma contDiffOn_diffAt {n : WithTop ℕ∞} {a b s : ℝ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ n h (Set.Ioo a b)) (hn : n ≠ 0) (hs : s ∈ Set.Ioo a b) :
    DifferentiableAt ℝ h s :=
  (hh.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt hn

private lemma sq_sub_sq_eq_one_ne_zero {x y : ℝ} (h : x ^ 2 - y ^ 2 = 1) : x ≠ 0 :=
  fun h0 ↦ by rw [h0] at h; nlinarith [sq_nonneg y]

/-! ### 1. Ambient Reflections and Sign-Reduction Invariance -/

/-- Linear involution `(x, y, z) ↦ (-x, -y, z)` preserving `lorentzPPMSign`. -/
def reflXYEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![-v 0, -v 1, v 2]; invFun v := ![-v 0, -v 1, v 2]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp

@[simp, grind =] theorem reflXYEquiv_apply (v : Fin 3 → ℝ) :
    reflXYEquiv v = ![-v 0, -v 1, v 2] := by rfl

@[simp, grind =] theorem reflXYEquiv_symm_apply (v : Fin 3 → ℝ) :
    reflXYEquiv.symm v = ![-v 0, -v 1, v 2] := by rfl

/-- `reflXYEquiv` preserves `signedInner lorentzPPMSign`. -/
theorem signedInner_reflXYEquiv (u v : Fin 3 → ℝ) :
    signedInner lorentzPPMSign (reflXYEquiv u) (reflXYEquiv v) =
      signedInner lorentzPPMSign u v := by
  simp only [signedInner_lorentzPPMSign, reflXYEquiv_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

/-- Linear involution `(x, y, z) ↦ (x, y, -z)` preserving `lorentzPPMSign`. -/
def negZEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 0, v 1, -v 2]; invFun v := ![v 0, v 1, -v 2]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp

@[simp, grind =] theorem negZEquiv_apply (v : Fin 3 → ℝ) :
    negZEquiv v = ![v 0, v 1, -v 2] := by rfl

@[simp, grind =] theorem negZEquiv_symm_apply (v : Fin 3 → ℝ) :
    negZEquiv.symm v = ![v 0, v 1, -v 2] := by rfl

/-- `negZEquiv` preserves `signedInner lorentzPPMSign`. -/
theorem signedInner_negZEquiv (u v : Fin 3 → ℝ) :
    signedInner lorentzPPMSign (negZEquiv u) (negZEquiv v) =
      signedInner lorentzPPMSign u v := by
  simp only [signedInner_lorentzPPMSign, negZEquiv_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

/-- `reflXYEquiv` replaces `f` by `-f` in `typeIIParam f g`. -/
theorem reflXYEquiv_typeIIParam (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    reflXYEquiv (typeIIParam f g y) = typeIIParam (-f) g y := by
  ext i; fin_cases i <;> simp [typeIIParam_def, neg_mul]

/-- `reflXYEquiv` maps `typeIINormal f g` to `-typeIINormal (-f) g`. -/
theorem reflXYEquiv_typeIINormal (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    reflXYEquiv (typeIINormal f g y) = -typeIINormal (-f) g y := by
  ext i; fin_cases i <;> simp [typeIINormal_def]

/-- `negZEquiv` replaces `g` by `-g` in `typeIIParam f g`. -/
theorem negZEquiv_typeIIParam (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    negZEquiv (typeIIParam f g y) = typeIIParam f (-g) y := by
  ext i; fin_cases i <;> simp [typeIIParam_def]

/-- `negZEquiv` maps `typeIINormal f g` to `-typeIINormal f (-g)`. -/
theorem negZEquiv_typeIINormal (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    negZEquiv (typeIINormal f g y) = -typeIINormal f (-g) y := by
  ext i; fin_cases i <;> simp [typeIINormal_def, neg_mul]

private lemma coordPartial_signMap {n : ℕ} {σ : Fin 3 → ℝ} (hσ : ∀ a, σ a ≠ 0)
    (T : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (hT : ∀ v a, T v a = σ a * v a)
    (i : Fin n) (Ψ : (Fin n → ℝ) → Fin 3 → ℝ) (x : Fin n → ℝ) :
    coordPartial i (fun y ↦ T (Ψ y)) x = T (coordPartial i Ψ x) := by
  by_cases hd : DifferentiableAt ℝ (fun t ↦ Ψ (Function.update x i t)) (x i)
  · rw [HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ by
      simpa [hT, coordPartial_def] using ((hasDerivAt_pi.mp hd.hasDerivAt) a).const_mul (σ a))]
    ext a; exact (hT _ a).symm
  · have hnd : ¬ DifferentiableAt ℝ (fun t ↦ T (Ψ (Function.update x i t))) (x i) := fun hdT ↦
      hd <| differentiableAt_pi.mpr fun a ↦ by
        rw [show (fun t ↦ Ψ (Function.update x i t) a) = fun t ↦ (σ a)⁻¹ *
          T (Ψ (Function.update x i t)) a by ext t; rw [hT, inv_mul_cancel_left₀ (hσ a)]]
        exact ((differentiableAt_pi.mp hdT) a).const_mul (σ a)⁻¹
    rw [coordPartial_def, coordPartial_def, deriv_zero_of_not_differentiableAt hnd,
      deriv_zero_of_not_differentiableAt hd, map_zero]

private lemma signMap_negNormal_invariance (σ : Fin 3 → ℝ) (hσ2 : ∀ a, σ a ^ 2 = 1)
    (T : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (hT : ∀ v a, T v a = σ a * v a)
    (hinner : ∀ u v, signedInner lorentzPPMSign (T u) (T v) = signedInner lorentzPPMSign u v)
    (Ψ N : (Fin 2 → ℝ) → Fin 3 → ℝ) (U : Set (Fin 2 → ℝ)) (c : ℝ) :
    (IsNonParabolicOn lorentzPPMSign (fun y ↦ T (Ψ y)) (-(fun y ↦ T (N y))) U ↔
      IsNonParabolicOn lorentzPPMSign Ψ N U) ∧
    (IsMinimalHypersurfaceOn lorentzPPMSign (fun y ↦ T (Ψ y)) (-(fun y ↦ T (N y))) U ↔
      IsMinimalHypersurfaceOn lorentzPPMSign Ψ N U) ∧
    (IsCoordFiniteTypeIII lorentzPPMSign (fun y ↦ T (Ψ y)) (-(fun y ↦ T (N y))) U ↔
      IsCoordFiniteTypeIII lorentzPPMSign Ψ N U) ∧
    (IsOnPseudosphere lorentzPPMSign (fun y ↦ T (Ψ y)) U c ↔
      IsOnPseudosphere lorentzPPMSign Ψ U c) ∧
    (IsOnHyperbolicSpace lorentzPPMSign (fun y ↦ T (Ψ y)) U c ↔
      IsOnHyperbolicSpace lorentzPPMSign Ψ U c) := by
  have hσ : ∀ a, σ a ≠ 0 := fun a h0 ↦ by have h1 := hσ2 a; rw [h0] at h1; norm_num at h1
  have h2 (i j : Fin 2) (x) :
      secondPartial i j (fun y ↦ T (Ψ y)) x = T (secondPartial i j Ψ x) := by
    rw [secondPartial_def, show coordPartial j (fun y ↦ T (Ψ y)) = fun y ↦ T (coordPartial j Ψ y)
      from funext fun y ↦ coordPartial_signMap hσ T hT j Ψ y, coordPartial_signMap hσ T hT,
      secondPartial_def]
  have hI x : firstFundForm lorentzPPMSign (fun y ↦ T (Ψ y)) x =
      firstFundForm lorentzPPMSign Ψ x := by
    ext i j; simp only [firstFundForm_apply, coordPartial_signMap hσ T hT, hinner]
  have hII x : secondFundForm lorentzPPMSign (fun y ↦ T (Ψ y)) (fun y ↦ T (N y)) x =
      secondFundForm lorentzPPMSign Ψ N x := by
    ext i j; simp only [secondFundForm_apply, h2, hinner]
  have hUN x : IsUnitNormalAt lorentzPPMSign (fun y ↦ T (Ψ y)) (fun y ↦ T (N y)) x ↔
      IsUnitNormalAt lorentzPPMSign Ψ N x := by
    simp only [isUnitNormalAt_iff, coordPartial_signMap hσ T hT, hinner]
  have hK x : gaussCurv lorentzPPMSign (fun y ↦ T (Ψ y)) (fun y ↦ T (N y)) x =
      gaussCurv lorentzPPMSign Ψ N x := by simp only [gaussCurv_def, hinner, hI, hII]
  have hH x : meanCurv lorentzPPMSign (fun y ↦ T (Ψ y)) (fun y ↦ T (N y)) x =
      meanCurv lorentzPPMSign Ψ N x := by simp only [meanCurv_def, hinner, shapeOp_def, hI, hII]
  have hLap x : thirdFundLaplacianVec lorentzPPMSign (fun y ↦ T (N y)) (fun y ↦ T (Ψ y)) x =
      T (thirdFundLaplacianVec lorentzPPMSign N Ψ x) := by
    have hIII : thirdFundForm lorentzPPMSign (fun y ↦ T (N y)) = thirdFundForm lorentzPPMSign N :=
      funext fun z ↦ by
        ext i j; simp only [thirdFundForm_apply, coordPartial_signMap hσ T hT, hinner]
    ext a; rw [thirdFundLaplacianVec_apply, thirdFundLaplacian_def, hIII, hT,
      show (fun y ↦ T (Ψ y) a) = fun y ↦ σ a * Ψ y a from funext fun y ↦ hT (Ψ y) a,
      coordBeltramiLaplacian_smul, ← thirdFundLaplacian_def, ← thirdFundLaplacianVec_apply]
  let conj (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ σ i * M i j * σ j
  have hconj (M : Matrix (Fin 3) (Fin 3) ℝ) : conj (conj M) = M := by
    ext i j; simp only [conj, Matrix.of_apply]
    calc σ i * (σ i * M i j * σ j) * σ j = σ i ^ 2 * M i j * σ j ^ 2 := by ring
      _ = M i j := by rw [hσ2 i, hσ2 j]; ring
  have hSat A : SatisfiesMatrixLaplaceIII lorentzPPMSign (fun y ↦ T (Ψ y))
      (-(fun y ↦ T (N y))) (conj A) U ↔ SatisfiesMatrixLaplaceIII lorentzPPMSign Ψ N A U := by
    simp only [satisfiesMatrixLaplaceIII_iff, thirdFundLaplacianVec_neg]
    refine forall₂_congr fun x _ ↦ ?_
    have hR : (conj A).mulVec (fun a ↦ T (Ψ x) a) = T (A.mulVec (Ψ x)) := by
      ext i; simp only [Matrix.mulVec, dotProduct, conj, Matrix.of_apply, hT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc σ i * A i j * σ j * (σ j * Ψ x j) = σ i * (A i j * (σ j ^ 2 * Ψ x j)) := by ring
        _ = σ i * (A i j * Ψ x j) := by rw [hσ2 j, one_mul]
    rw [hLap, hR]
    exact ⟨fun h ↦ by ext i; exact mul_left_cancel₀ (hσ i) (by simpa [hT] using congr_fun h i),
      fun h ↦ by rw [h]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [isNonParabolicOn_iff, isNonDegenerateAt_iff, isUnitNormalAt_neg, gaussCurv_neg,
      neg_sq, one_pow, one_mul, hI, hUN, hK]
  · simp only [isMinimalHypersurfaceOn_iff, isNonDegenerateAt_iff, isUnitNormalAt_neg,
      meanCurv_neg, neg_eq_zero, hI, hUN, hH]
  · simp only [isCoordFiniteTypeIII_iff]
    exact ⟨fun ⟨B, hB⟩ ↦ ⟨conj B, (hSat (conj B)).mp (by rwa [hconj])⟩,
      fun ⟨A, hA⟩ ↦ ⟨conj A, (hSat A).mpr hA⟩⟩
  · simp only [isOnPseudosphere_iff, mem_pseudoSphere_iff, sub_zero, hinner]
  · simp only [isOnHyperbolicSpace_iff, mem_pseudoHyperbolicSphere_iff, sub_zero, hinner]

private lemma catenoid_negZ_iff {P : ℝ → ℝ} (hP : ∀ x, P (-x) ^ 2 = P x ^ 2)
    (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ) (U : Set (Fin 2 → ℝ)) :
    (∃ a g₀, 0 < a ∧ ∀ y ∈ U, Ψ y 0 ^ 2 + Ψ y 1 ^ 2 = (a * P ((-Ψ y 2 - g₀) / a)) ^ 2) ↔
      (∃ a g₀, 0 < a ∧ ∀ y ∈ U, Ψ y 0 ^ 2 + Ψ y 1 ^ 2 = (a * P ((Ψ y 2 - g₀) / a)) ^ 2) := by
  constructor <;> rintro ⟨a, g₀, ha, h⟩ <;> refine ⟨a, -g₀, ha, fun y hy ↦ ?_⟩ <;>
    have h' := h y hy
  · rwa [show (-Ψ y 2 - g₀) / a = -((Ψ y 2 - -g₀) / a) by ring, mul_pow, hP, ← mul_pow] at h'
  · rwa [show (-Ψ y 2 - -g₀) / a = -((Ψ y 2 - g₀) / a) by ring, mul_pow, hP, ← mul_pow]

/-- Negating `f` preserves non-parabolicity, minimality, finite `III`-type, quadrics, and
catenoids of the 1st and 3rd kind for `typeIIParam f g`. -/
theorem typeII_negF_invariance (f g : ℝ → ℝ) (U : Set (Fin 2 → ℝ)) (c : ℝ) :
    (IsNonParabolicOn lorentzPPMSign (typeIIParam (-f) g) (typeIINormal (-f) g) U ↔
      IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g) U) ∧
    (IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam (-f) g) (typeIINormal (-f) g) U ↔
      IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g) U) ∧
    (IsCoordFiniteTypeIII lorentzPPMSign (typeIIParam (-f) g) (typeIINormal (-f) g) U ↔
      IsCoordFiniteTypeIII lorentzPPMSign (typeIIParam f g) (typeIINormal f g) U) ∧
    (IsOnPseudosphere lorentzPPMSign (typeIIParam (-f) g) U c ↔
      IsOnPseudosphere lorentzPPMSign (typeIIParam f g) U c) ∧
    (IsOnHyperbolicSpace lorentzPPMSign (typeIIParam (-f) g) U c ↔
      IsOnHyperbolicSpace lorentzPPMSign (typeIIParam f g) U c) ∧
    (IsCatenoidFirstKind (typeIIParam (-f) g) U ↔ IsCatenoidFirstKind (typeIIParam f g) U) ∧
    (IsCatenoidThirdKind (typeIIParam (-f) g) U ↔ IsCatenoidThirdKind (typeIIParam f g) U) := by
  have h1 := signMap_negNormal_invariance ![-1, -1, 1] (fun a ↦ by fin_cases a <;> norm_num)
    reflXYEquiv (fun v a ↦ by fin_cases a <;> simp) signedInner_reflXYEquiv
    (typeIIParam f g) (typeIINormal f g) U c
  rw [show typeIIParam (-f) g = fun y ↦ reflXYEquiv (typeIIParam f g y) from
      funext fun y ↦ (reflXYEquiv_typeIIParam f g y).symm,
    show typeIINormal (-f) g = -(fun y ↦ reflXYEquiv (typeIINormal f g y)) from by
      ext y; rw [Pi.neg_apply, reflXYEquiv_typeIINormal, neg_neg]]
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, ?_, ?_⟩ <;>
    simp [isCatenoidFirstKind_def, isCatenoidThirdKind_def, reflXYEquiv_apply]

/-- Negating `g` preserves non-parabolicity, minimality, finite `III`-type, quadrics, and
catenoids of the 1st and 3rd kind for `typeIIParam f g`. -/
theorem typeII_negG_invariance (f g : ℝ → ℝ) (U : Set (Fin 2 → ℝ)) (c : ℝ) :
    (IsNonParabolicOn lorentzPPMSign (typeIIParam f (-g)) (typeIINormal f (-g)) U ↔
      IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g) U) ∧
    (IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam f (-g)) (typeIINormal f (-g)) U ↔
      IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g) U) ∧
    (IsCoordFiniteTypeIII lorentzPPMSign (typeIIParam f (-g)) (typeIINormal f (-g)) U ↔
      IsCoordFiniteTypeIII lorentzPPMSign (typeIIParam f g) (typeIINormal f g) U) ∧
    (IsOnPseudosphere lorentzPPMSign (typeIIParam f (-g)) U c ↔
      IsOnPseudosphere lorentzPPMSign (typeIIParam f g) U c) ∧
    (IsOnHyperbolicSpace lorentzPPMSign (typeIIParam f (-g)) U c ↔
      IsOnHyperbolicSpace lorentzPPMSign (typeIIParam f g) U c) ∧
    (IsCatenoidFirstKind (typeIIParam f (-g)) U ↔ IsCatenoidFirstKind (typeIIParam f g) U) ∧
    (IsCatenoidThirdKind (typeIIParam f (-g)) U ↔ IsCatenoidThirdKind (typeIIParam f g) U) := by
  have h1 := signMap_negNormal_invariance ![1, 1, -1] (fun a ↦ by fin_cases a <;> norm_num)
    negZEquiv (fun v a ↦ by fin_cases a <;> simp) signedInner_negZEquiv
    (typeIIParam f g) (typeIINormal f g) U c
  rw [show typeIIParam f (-g) = fun y ↦ negZEquiv (typeIIParam f g y) from
      funext fun y ↦ (negZEquiv_typeIIParam f g y).symm,
    show typeIINormal f (-g) = -(fun y ↦ negZEquiv (typeIINormal f g y)) from by
      ext y; rw [Pi.neg_apply, negZEquiv_typeIINormal, neg_neg]]
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, ?_, ?_⟩
  · simp only [isCatenoidFirstKind_def, negZEquiv_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact catenoid_negZ_iff (fun x ↦ by rw [Real.sinh_neg, neg_sq]) (typeIIParam f g) U
  · simp only [isCatenoidThirdKind_def, negZEquiv_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact catenoid_negZ_iff (fun x ↦ by rw [Real.cos_neg]) (typeIIParam f g) U

/-! ### 2. Connectedness Helpers -/

/-- On `(a, b)`, a `C³` profile satisfying `f'^2 - g'^2 = ±1` pointwise satisfies either
`f'^2 - g'^2 = +1` everywhere or `f'^2 - g'^2 = -1` everywhere. -/
theorem typeII_unitSpeed_or_const {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = 1 ∨
      deriv f s ^ 2 - deriv g s ^ 2 = -1) :
    (∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = 1) ∨
      (∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = -1) := by
  have hd : ContinuousOn (fun s ↦ deriv f s ^ 2 - deriv g s ^ 2) (Set.Ioo a b) :=
    ((hf.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).continuousOn.pow 2).sub
      ((hg.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).continuousOn.pow 2)
  rcases or_forall_eq_zero_of_isPreconnected isPreconnected_Ioo
      (hd.sub (continuousOn_const (c := 1))) (hd.add (continuousOn_const (c := 1)))
      (fun s hs ↦ by
        simp only [Pi.sub_apply, Pi.add_apply]
        rcases hunit s hs with h | h <;> [left; right] <;> linarith)
      (fun s _ h1 h2 ↦ by simp only [Pi.sub_apply, Pi.add_apply] at h1 h2; linarith) with h | h
  · left; intro s hs; have := h s hs; simp only [Pi.sub_apply] at this; linarith
  · right; intro s hs; have := h s hs; simp only [Pi.add_apply] at this; linarith

/-- A nowhere-vanishing `C¹` derivative on `(a, b)` has constant sign. -/
theorem typeII_deriv_pos_or_neg {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 u (Set.Ioo a b)) (hne : ∀ s ∈ Set.Ioo a b, deriv u s ≠ 0) :
    (∀ s ∈ Set.Ioo a b, 0 < deriv u s) ∨ (∀ s ∈ Set.Ioo a b, deriv u s < 0) := by
  rcases (Set.Ioo a b).eq_empty_or_nonempty with hemp | ⟨s₀, hs₀⟩
  · left; simp [hemp]
  · have hconn := isPreconnected_Ioo.image (deriv u)
      (hu.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).continuousOn
    rcases lt_or_gt_of_ne (hne s₀ hs₀) with hneg | hpos
    · right; intro s hs; by_contra hge
      obtain ⟨t, ht, ht0⟩ := hconn.ordConnected.out ⟨s₀, hs₀, rfl⟩ ⟨s, hs, rfl⟩
        ⟨hneg.le, not_lt.mp hge⟩
      exact hne t ht ht0
    · left; intro s hs; by_contra hle
      obtain ⟨t, ht, ht0⟩ := hconn.ordConnected.out ⟨s, hs, rfl⟩ ⟨s₀, hs₀, rfl⟩
        ⟨not_lt.mp hle, hpos.le⟩
      exact hne t ht ht0

/-! ### 3. Converse Directions (`H = 0`, `H^2(0, c)`, `S^2_1(0, c)`) -/

private lemma typeII_minimal_of_r_zero {a b : ℝ} {J : Set ℝ} {f g r : ℝ → ℝ}
    (hr0 : ∀ s ∈ Set.Ioo a b, r s = 0)
    (hL0 : ∀ {s}, s ∈ Set.Ioo a b → ∀ θ, r s = 0 → deriv r s = 0 →
      thirdFundLaplacianVec lorentzPPMSign (typeIINormal f g) (typeIIParam f g) ![s, θ] 0 = 0 ∧
      thirdFundLaplacianVec lorentzPPMSign (typeIINormal f g) (typeIIParam f g) ![s, θ] 1 = 0 ∧
      thirdFundLaplacianVec lorentzPPMSign (typeIINormal f g) (typeIIParam f g) ![s, θ] 2 = 0) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J) := by
  refine isCoordFiniteTypeIII_iff.mpr ⟨0, satisfiesMatrixLaplaceIII_iff.mpr fun y hy ↦ ?_⟩
  rw [mem_paramRect_iff] at hy
  have hev : r =ᶠ[nhds (y 0)] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy.1) hr0
  have hL := hL0 hy.1 (y 1) (hr0 _ hy.1) (by rw [hev.deriv_eq, deriv_const])
  rw [← fin2_eta y]; ext i; simp only [Matrix.zero_mulVec, Pi.zero_apply]
  fin_cases i <;> [exact hL.1; exact hL.2.1; exact hL.2.2]

private lemma typeII_profile_sq_diff {a b k : ℝ} {J : Set ℝ} {f g : ℝ → ℝ} (hJne : J.Nonempty)
    (hmem : ∀ y ∈ paramRect (Set.Ioo a b) J,
      signedInner lorentzPPMSign (typeIIParam f g y) (typeIIParam f g y) = k) :
    ∀ s ∈ Set.Ioo a b, f s ^ 2 - g s ^ 2 = k := fun s hs ↦ by
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have h := hmem ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)
  rw [signedInner_lorentzPPMSign] at h
  simp only [typeIIParam_zero, typeIIParam_one, typeIIParam_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linear_combination h - f s ^ 2 * Real.cos_sq_add_sin_sq θ₀

private lemma typeII_quadric_coordFiniteTypeIII {a b c : ℝ} {J : Set ℝ} (σ : ℝ)
    {f g φ u v r : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hσ2 : σ ^ 2 = 1)
    (hf' : ∀ t ∈ Set.Ioo a b, deriv f t = u t) (hg' : ∀ t ∈ Set.Ioo a b, deriv g t = v t)
    (hu_d : ∀ {t}, t ∈ Set.Ioo a b → HasDerivAt u (v t * deriv φ t) t)
    (hv_d : ∀ {t}, t ∈ Set.Ioo a b → HasDerivAt v (u t * deriv φ t) t)
    (huv : ∀ t ∈ Set.Ioo a b, u t ^ 2 - v t ^ 2 = σ)
    (hr_eq : ∀ t, r t = 1 / deriv φ t + f t / v t)
    (hsq : ∀ t ∈ Set.Ioo a b, f t ^ 2 - g t ^ 2 = -σ * c ^ 2)
    (hv0 : ∀ t ∈ Set.Ioo a b, v t ≠ 0) (hφ'0 : ∀ t ∈ Set.Ioo a b, deriv φ t ≠ 0)
    (hL_eq : ∀ {s}, s ∈ Set.Ioo a b → ∀ θ,
      thirdFundLaplacianVec lorentzPPMSign (typeIINormal f g) (typeIIParam f g) ![s, θ] 0 =
        -σ * (r s * v s + deriv r s * u s / deriv φ s) * Real.cos θ ∧
      thirdFundLaplacianVec lorentzPPMSign (typeIINormal f g) (typeIIParam f g) ![s, θ] 1 =
        -σ * (r s * v s + deriv r s * u s / deriv φ s) * Real.sin θ ∧
      thirdFundLaplacianVec lorentzPPMSign (typeIINormal f g) (typeIIParam f g) ![s, θ] 2 =
        -σ * (r s * u s + deriv r s * v s / deriv φ s)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J) := by
  have hσ : σ ≠ 0 := fun h0 ↦ by rw [h0] at hσ2; norm_num at hσ2
  have hf_d {s} (hs : s ∈ Set.Ioo a b) : HasDerivAt f (u s) s := by
    rw [← hf' _ hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
  have hg_d {s} (hs : s ∈ Set.Ioo a b) : HasDerivAt g (v s) s := by
    rw [← hg' _ hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
  have horth s (hs : s ∈ Set.Ioo a b) : f s * u s - g s * v s = 0 := by
    have hqd : HasDerivAt (fun t ↦ f t ^ 2 - g t ^ 2) (2 * (f s * u s - g s * v s)) s := by
      convert ((hf_d hs).fun_pow 2).fun_sub ((hg_d hs).fun_pow 2) using 1; ring
    have hev : (fun t ↦ f t ^ 2 - g t ^ 2) =ᶠ[nhds s] fun _ ↦ -σ * c ^ 2 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hsq
    linarith [hqd.deriv, hev.deriv_eq, deriv_const s (-σ * c ^ 2)]
  have hfφ s (hs : s ∈ Set.Ioo a b) : f s * deriv φ s = v s := by
    have hd := ((hf_d hs).fun_mul (hu_d hs)).fun_sub ((hg_d hs).fun_mul (hv_d hs))
    have hev : (fun t ↦ f t * u t - g t * v t) =ᶠ[nhds s] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) horth
    have h0 : deriv φ s * (g s * u s - f s * v s) = σ := by
      have h := hd.deriv; rw [hev.deriv_eq, deriv_const] at h; linear_combination h + huv s hs
    exact mul_left_cancel₀ hσ <| by
      linear_combination v s * h0 + (f s * deriv φ s) * (huv s hs).symm +
        (deriv φ s * u s) * horth s hs
  have hr_two s (hs : s ∈ Set.Ioo a b) : r s = 2 * f s / v s := by
    rw [hr_eq s]; field_simp [hφ'0 s hs, hv0 s hs]; linarith [hfφ s hs]
  have hr'0 s (hs : s ∈ Set.Ioo a b) : deriv r s = 0 := by
    have hd := ((hf_d hs).const_mul 2).div (hv_d hs) (hv0 s hs)
    rw [(hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hr_two)).deriv,
      show 2 * u s * v s - 2 * f s * (u s * deriv φ s) =
        2 * u s * (v s - f s * deriv φ s) by ring, hfφ s hs]
    ring
  refine isCoordFiniteTypeIII_iff.mpr ⟨(-2 * σ : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ),
    satisfiesMatrixLaplaceIII_iff.mpr fun y hy ↦ ?_⟩
  rw [mem_paramRect_iff] at hy
  have hL := hL_eq hy.1 (y 1); have hvs := hv0 (y 0) hy.1; rw [← fin2_eta y]
  set L := thirdFundLaplacianVec lorentzPPMSign (typeIINormal f g) (typeIIParam f g) ![y 0, y 1]
  ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, typeIIParam_zero, typeIIParam_one, typeIIParam_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases i
  · change L 0 = _; rw [show L 0 = _ from hL.1, hr_two _ hy.1, hr'0 _ hy.1]
    simp only [↓reduceIte, Fin.zero_eta, Fin.isValue, Fin.reduceEq, mul_one, mul_zero, add_zero,
      zero_mul, zero_div]; field_simp [hvs]
  · change L 1 = _; rw [show L 1 = _ from hL.2.1, hr_two _ hy.1, hr'0 _ hy.1]
    simp only [↓reduceIte, Fin.mk_one, Fin.isValue, Fin.reduceEq, mul_one, mul_zero, add_zero,
      zero_add, zero_mul, zero_div]; field_simp [hvs]
  · change L 2 = _; rw [show L 2 = _ from hL.2.2, hr_two _ hy.1, hr'0 _ hy.1]
    simp only [↓reduceIte, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, mul_one, mul_zero,
      zero_add, zero_mul, zero_div]; field_simp [hvs]; linarith [horth (y 0) hy.1]

/-- Every non-parabolic minimal `II+` surface satisfies `Δ^{III} x = 0`. -/
theorem typeIIPlus_minimal_implies_coordFiniteTypeIII {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hJne : J.Nonempty) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b))
    (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = 1)
    (hf_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv f s)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J) := by
  obtain ⟨φ, hφ, hf', hg'⟩ := exists_hypAngle_of_sq_sub_sq_eq_one hg hunit hf_pos
  have hne := typeIIPlus_angle_ne_zero hJne hf hg hφ hf' hg' hnp
  obtain ⟨θ₀, hθ₀⟩ := hJne
  refine typeII_minimal_of_r_zero (r := typeIIPlusR f φ) (fun s hs ↦ ?_) fun hs θ hrs hr's ↦ ?_
  · obtain ⟨hf0, _, _, hsh0, hφ'0⟩ := hne s hs
    have hH0 :=
      ((isMinimalHypersurfaceOn_iff.mp hmin) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)).2.2
    rw [(typeIIPlus_curvatures hf hg hφ hf' hg' hs hf0 θ₀).2.2] at hH0
    rw [typeIIPlusR_def]; field_simp [hφ'0, hsh0, hf0] at hH0 ⊢; linarith
  · have hL := typeIIPlus_thirdFundLaplacianVec hf hg hφ hf' hg' hs
      (hne _ hs).2.2.2.2 (hne _ hs).2.2.2.1 θ
    refine ⟨?_, ?_, ?_⟩ <;> [rw [hL.1]; rw [hL.2.1]; rw [hL.2.2]] <;> rw [hrs, hr's] <;> ring

/-- Every non-parabolic `II+` surface lying on `H^2(0, c)` satisfies `Δ^{III} x = -2 x`. -/
theorem typeIIPlus_hyperbolic_implies_coordFiniteTypeIII {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    {c : ℝ} (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = 1)
    (hf_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv f s)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hhyp : IsOnHyperbolicSpace lorentzPPMSign (typeIIParam f g)
      (paramRect (Set.Ioo a b) J) c) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J) := by
  obtain ⟨φ, hφ, hf', hg'⟩ := exists_hypAngle_of_sq_sub_sq_eq_one hg hunit hf_pos
  have hne := typeIIPlus_angle_ne_zero hJne hf hg hφ hf' hg' hnp
  have hsq := typeII_profile_sq_diff hJne fun y hy ↦ by
    simpa [mem_pseudoHyperbolicSphere_iff] using (isOnHyperbolicSpace_iff.mp hhyp) y hy
  refine typeII_quadric_coordFiniteTypeIII (c := c) 1 hf hg (by norm_num) hf' hg'
    (fun ht ↦ (Real.hasDerivAt_cosh _).comp _ (contDiffOn_diffAt hφ (by norm_num) ht).hasDerivAt)
    (fun ht ↦ (Real.hasDerivAt_sinh _).comp _ (contDiffOn_diffAt hφ (by norm_num) ht).hasDerivAt)
    (fun t _ ↦ Real.cosh_sq_sub_sinh_sq (φ t)) (typeIIPlusR_def f φ)
    (fun s hs ↦ by linarith [hsq s hs])
    (fun s hs ↦ (hne s hs).2.2.2.1) (fun s hs ↦ (hne s hs).2.2.2.2) fun hs θ ↦ ?_
  have hL :=
    typeIIPlus_thirdFundLaplacianVec hf hg hφ hf' hg' hs (hne _ hs).2.2.2.2 (hne _ hs).2.2.2.1 θ
  refine ⟨?_, ?_, ?_⟩ <;> [rw [hL.1]; rw [hL.2.1]; rw [hL.2.2]] <;> ring

/-- Every non-parabolic minimal `II-` surface satisfies `Δ^{III} x = 0`. -/
theorem typeIIMinus_minimal_implies_coordFiniteTypeIII {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hJne : J.Nonempty) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b))
    (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = -1)
    (hg_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv g s)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J) := by
  obtain ⟨φ, hφ, hg', hf'⟩ := exists_hypAngle_of_sq_sub_sq_eq_one hf
    (fun s hs ↦ by linarith [hunit s hs]) hg_pos
  have hne := typeIIMinus_angle_ne_zero hJne hf hg hφ hg' hf' hnp
  obtain ⟨θ₀, hθ₀⟩ := hJne
  refine typeII_minimal_of_r_zero (r := typeIIMinusR f φ) (fun s hs ↦ ?_) fun hs θ hrs hr's ↦ ?_
  · obtain ⟨hf0, _, hφ'0⟩ := hne s hs
    have hH0 :=
      ((isMinimalHypersurfaceOn_iff.mp hmin) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)).2.2
    rw [(typeIIMinus_curvatures hf hg hφ hg' hf' hs hf0 θ₀).2.2] at hH0
    have hcosh0 : Real.cosh (φ s) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    rw [typeIIMinusR_def]; field_simp [hφ'0, hcosh0, hf0] at hH0 ⊢; linarith
  · have hL := typeIIMinus_thirdFundLaplacianVec hf hg hφ hg' hf' hs (hne _ hs).2.2 θ
    refine ⟨?_, ?_, ?_⟩ <;> [rw [hL.1]; rw [hL.2.1]; rw [hL.2.2]] <;> rw [hrs, hr's] <;> ring

/-- Every non-parabolic `II-` surface lying on `S^2_1(0, c)` satisfies `Δ^{III} x = 2 x`. -/
theorem typeIIMinus_pseudosphere_implies_coordFiniteTypeIII {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    {c : ℝ} (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = -1)
    (hg_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv g s)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hsph : IsOnPseudosphere lorentzPPMSign (typeIIParam f g)
      (paramRect (Set.Ioo a b) J) c) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J) := by
  obtain ⟨φ, hφ, hg', hf'⟩ := exists_hypAngle_of_sq_sub_sq_eq_one hf
    (fun s hs ↦ by linarith [hunit s hs]) hg_pos
  have hne := typeIIMinus_angle_ne_zero hJne hf hg hφ hg' hf' hnp
  have hsq := typeII_profile_sq_diff hJne fun y hy ↦ by
    simpa [mem_pseudoSphere_iff] using (isOnPseudosphere_iff.mp hsph) y hy
  refine typeII_quadric_coordFiniteTypeIII (c := c) (-1) hf hg (by norm_num) hf' hg'
    (fun ht ↦ (Real.hasDerivAt_sinh _).comp _ (contDiffOn_diffAt hφ (by norm_num) ht).hasDerivAt)
    (fun ht ↦ (Real.hasDerivAt_cosh _).comp _ (contDiffOn_diffAt hφ (by norm_num) ht).hasDerivAt)
    (fun t _ ↦ by linarith [Real.cosh_sq_sub_sinh_sq (φ t)]) (typeIIMinusR_def f φ)
    (fun s hs ↦ by linarith [hsq s hs])
    (fun _ _ ↦ ne_of_gt (Real.cosh_pos _)) (fun s hs ↦ (hne s hs).2.2) fun hs θ ↦ ?_
  have hL := typeIIMinus_thirdFundLaplacianVec hf hg hφ hg' hf' hs (hne _ hs).2.2 θ
  refine ⟨?_, ?_, ?_⟩ <;> [rw [hL.1]; rw [hL.2.1]; rw [hL.2.2]] <;> ring

/-! ### 4. Branch and Unified Type II Classification (Theorem 10) -/

/-- Classification of non-parabolic `II+` surfaces (`f'^2 - g'^2 = +1`, `f' > 0`): such a
surface satisfies `Δ^{III} x = A x` iff it is minimal or lies on `H^2(0, c)` (`c > 0`). -/
theorem typeIIPlus_coordFiniteTypeIII_iff {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = 1)
    (hf_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv f s)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
        (paramRect (Set.Ioo a b) J) ↔
      IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
        (paramRect (Set.Ioo a b) J) ∨
      ∃ c : ℝ, 0 < c ∧
        IsOnHyperbolicSpace lorentzPPMSign (typeIIParam f g) (paramRect (Set.Ioo a b) J) c := by
  refine ⟨fun hft ↦ ?_, ?_⟩
  · obtain ⟨A, hA⟩ := isCoordFiniteTypeIII_iff.mp hft
    obtain ⟨φ, hφ, hf', hg'⟩ := exists_hypAngle_of_sq_sub_sq_eq_one hg hunit hf_pos
    obtain ⟨_, h1, _, hr, hr'1, hr'2⟩ :=
      typeIIPlus_matrix_diag hab hJ hJne hf hg hφ hf' hg' hnp hA
    by_cases heq : A 0 0 = A 2 2
    · by_cases hlam0 : A 0 0 = 0
      · exact Or.inl <| typeIIPlus_caseI_minimal hf hg hφ hf' hg' hnp fun s hs ↦ by
          have h := hr s hs; rw [← heq, hlam0] at h; simpa using h
      · exact Or.inr <| typeIIPlus_caseII_hyperbolic hab hJne hf hg hφ hf' hg' hnp hlam0
          (fun s hs ↦ by have h := hr'1 s hs; rwa [← heq] at h)
          (fun s hs ↦ by have h := hr'2 s hs; rw [← heq] at h; simpa using h)
    · exact False.elim (typeIIPlus_casesIII_V_false hab hJne hf hg hφ hf' hg' hnp heq h1 hr'2)
  · rintro (hmin | ⟨c, _, hhyp⟩)
    · exact typeIIPlus_minimal_implies_coordFiniteTypeIII hJne hf hg hunit hf_pos hnp hmin
    · exact typeIIPlus_hyperbolic_implies_coordFiniteTypeIII hJne hf hg hunit hf_pos hnp hhyp

/-- Classification of non-parabolic spacelike Type II surfaces (`f'^2 - g'^2 = +1`, arbitrary
sign of `f'`) satisfying `Δ^{III} x = A x`. -/
theorem typeIIPlus_coordFiniteTypeIII_iff_anySign {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = 1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
        (paramRect (Set.Ioo a b) J) ↔
      IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
        (paramRect (Set.Ioo a b) J) ∨
      ∃ c : ℝ, 0 < c ∧
        IsOnHyperbolicSpace lorentzPPMSign (typeIIParam f g) (paramRect (Set.Ioo a b) J) c := by
  rcases typeII_deriv_pos_or_neg hf (fun s hs ↦ sq_sub_sq_eq_one_ne_zero (hunit s hs)) with
    hf_pos | hf_neg
  · exact typeIIPlus_coordFiniteTypeIII_iff hab hJ hJne hf hg hunit hf_pos hnp
  · have hinv := typeII_negF_invariance f g (paramRect (Set.Ioo a b) J)
    have hfneg : ContDiffOn ℝ 3 (-f) (Set.Ioo a b) := hf.neg
    have hiff := typeIIPlus_coordFiniteTypeIII_iff hab hJ hJne hfneg hg
      (fun s hs ↦ by rw [deriv.neg, neg_sq]; exact hunit s hs)
      (fun s hs ↦ by rw [deriv.neg, neg_pos]; exact hf_neg s hs) ((hinv 0).1.mpr hnp)
    rw [← (hinv 0).2.2.1, ← (hinv 0).2.1, hiff]
    exact or_congr Iff.rfl (exists_congr fun c ↦ and_congr Iff.rfl (hinv c).2.2.2.2.1)

/-- Every non-parabolic minimal spacelike Type II surface (`f'^2 - g'^2 = +1`, arbitrary sign of
`f'`) is an open part of a catenoid of the 1st kind. -/
theorem typeIIPlus_minimal_isCatenoidFirstKind_anySign {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = 1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCatenoidFirstKind (typeIIParam f g) (paramRect (Set.Ioo a b) J) := by
  rcases typeII_deriv_pos_or_neg hf (fun s hs ↦ sq_sub_sq_eq_one_ne_zero (hunit s hs)) with
    hf_pos | hf_neg
  · exact typeIIPlus_minimal_isCatenoidFirstKind hab hJne hf hg hunit hf_pos hnp hmin
  · have hinv := typeII_negF_invariance f g (paramRect (Set.Ioo a b) J) 0
    have hfneg : ContDiffOn ℝ 3 (-f) (Set.Ioo a b) := hf.neg
    exact hinv.2.2.2.2.2.1.mp (typeIIPlus_minimal_isCatenoidFirstKind hab hJne hfneg hg
      (fun s hs ↦ by rw [deriv.neg, neg_sq]; exact hunit s hs)
      (fun s hs ↦ by rw [deriv.neg, neg_pos]; exact hf_neg s hs)
      (hinv.1.mpr hnp) (hinv.2.1.mpr hmin))

/-- Classification of non-parabolic `II-` surfaces (`f'^2 - g'^2 = -1`, `g' > 0`): such a
surface satisfies `Δ^{III} x = A x` iff it is minimal or lies on `S^2_1(0, c)` (`c > 0`). -/
theorem typeIIMinus_coordFiniteTypeIII_iff {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = -1)
    (hg_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv g s)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
        (paramRect (Set.Ioo a b) J) ↔
      IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
        (paramRect (Set.Ioo a b) J) ∨
      ∃ c : ℝ, 0 < c ∧
        IsOnPseudosphere lorentzPPMSign (typeIIParam f g) (paramRect (Set.Ioo a b) J) c := by
  refine ⟨fun hft ↦ ?_, ?_⟩
  · obtain ⟨A, hA⟩ := isCoordFiniteTypeIII_iff.mp hft
    obtain ⟨φ, hφ, hg', hf'⟩ := exists_hypAngle_of_sq_sub_sq_eq_one hf
      (fun s hs ↦ by linarith [hunit s hs]) hg_pos
    obtain ⟨_, h1, _, hr, hr'1, hr'2⟩ :=
      typeIIMinus_matrix_diag hab hJ hJne hf hg hφ hg' hf' hnp hA
    by_cases heq : A 0 0 = A 2 2
    · by_cases hlam0 : A 0 0 = 0
      · exact Or.inl <| typeIIMinus_caseI_minimal hf hg hφ hg' hf' hnp fun s hs ↦ by
          have h := hr s hs; rw [← heq, hlam0] at h; simpa using h
      · exact Or.inr <| typeIIMinus_caseII_pseudosphere hab hJne hf hg hφ hg' hf' hnp hlam0
          (fun s hs ↦ by have h := hr'1 s hs; rwa [← heq] at h)
          (fun s hs ↦ by have h := hr'2 s hs; rw [← heq] at h; simpa using h)
    · exact False.elim (typeIIMinus_casesIII_V_false hab hJne hf hg hφ hg' hf' hnp heq h1 hr'2)
  · rintro (hmin | ⟨c, _, hsph⟩)
    · exact typeIIMinus_minimal_implies_coordFiniteTypeIII hJne hf hg hunit hg_pos hnp hmin
    · exact typeIIMinus_pseudosphere_implies_coordFiniteTypeIII hJne hf hg hunit hg_pos hnp hsph

/-- Classification of non-parabolic timelike Type II surfaces (`f'^2 - g'^2 = -1`, arbitrary sign
of `g'`) satisfying `Δ^{III} x = A x`. -/
theorem typeIIMinus_coordFiniteTypeIII_iff_anySign {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = -1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
        (paramRect (Set.Ioo a b) J) ↔
      IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
        (paramRect (Set.Ioo a b) J) ∨
      ∃ c : ℝ, 0 < c ∧
        IsOnPseudosphere lorentzPPMSign (typeIIParam f g) (paramRect (Set.Ioo a b) J) c := by
  rcases typeII_deriv_pos_or_neg hg
      (fun s hs ↦ sq_sub_sq_eq_one_ne_zero (y := deriv f s) (by linarith [hunit s hs])) with
    hg_pos | hg_neg
  · exact typeIIMinus_coordFiniteTypeIII_iff hab hJ hJne hf hg hunit hg_pos hnp
  · have hinv := typeII_negG_invariance f g (paramRect (Set.Ioo a b) J)
    have hgneg : ContDiffOn ℝ 3 (-g) (Set.Ioo a b) := hg.neg
    have hiff := typeIIMinus_coordFiniteTypeIII_iff hab hJ hJne hf hgneg
      (fun s hs ↦ by rw [deriv.neg, neg_sq]; exact hunit s hs)
      (fun s hs ↦ by rw [deriv.neg, neg_pos]; exact hg_neg s hs) ((hinv 0).1.mpr hnp)
    rw [← (hinv 0).2.2.1, ← (hinv 0).2.1, hiff]
    exact or_congr Iff.rfl (exists_congr fun c ↦ and_congr Iff.rfl (hinv c).2.2.2.1)

/-- Every non-parabolic minimal timelike Type II surface (`f'^2 - g'^2 = -1`, arbitrary sign of
`g'`) is an open part of a catenoid of the 3rd kind. -/
theorem typeIIMinus_minimal_isCatenoidThirdKind_anySign {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = -1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCatenoidThirdKind (typeIIParam f g) (paramRect (Set.Ioo a b) J) := by
  rcases typeII_deriv_pos_or_neg hg
      (fun s hs ↦ sq_sub_sq_eq_one_ne_zero (y := deriv f s) (by linarith [hunit s hs])) with
    hg_pos | hg_neg
  · exact typeIIMinus_minimal_isCatenoidThirdKind hab hJne hf hg hunit hg_pos hnp hmin
  · have hinv := typeII_negG_invariance f g (paramRect (Set.Ioo a b) J) 0
    have hgneg : ContDiffOn ℝ 3 (-g) (Set.Ioo a b) := hg.neg
    exact hinv.2.2.2.2.2.2.mp (typeIIMinus_minimal_isCatenoidThirdKind hab hJne hf hgneg
      (fun s hs ↦ by rw [deriv.neg, neg_sq]; exact hunit s hs)
      (fun s hs ↦ by rw [deriv.neg, neg_pos]; exact hg_neg s hs)
      (hinv.1.mpr hnp) (hinv.2.1.mpr hmin))

/-- Unified classification of non-parabolic Type II surfaces of revolution
`x(s, θ) = (f(s) cos θ, f(s) sin θ, g(s))` (`f'^2 - g'^2 = ±1`, arbitrary profile signs) of
coordinate finite `III`-type: `Δ^{III} x = A x` iff the surface is minimal, lies
on `S^2_1(0, c)`, or lies on `H^2(0, c)` (`c > 0`). -/
theorem typeII_coordFiniteTypeIII_iff {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = 1 ∨
      deriv f s ^ 2 - deriv g s ^ 2 = -1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
        (paramRect (Set.Ioo a b) J) ↔
      IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
        (paramRect (Set.Ioo a b) J) ∨
      (∃ c : ℝ, 0 < c ∧
        IsOnPseudosphere lorentzPPMSign (typeIIParam f g) (paramRect (Set.Ioo a b) J) c) ∨
      (∃ c : ℝ, 0 < c ∧
        IsOnHyperbolicSpace lorentzPPMSign (typeIIParam f g) (paramRect (Set.Ioo a b) J) c) := by
  rcases typeII_unitSpeed_or_const hf hg hunit with hplus | hminus
  · have hiff := typeIIPlus_coordFiniteTypeIII_iff_anySign hab hJ hJne hf hg hplus hnp
    refine ⟨fun hft ↦ (hiff.mp hft).elim Or.inl (Or.inr ∘ Or.inr), ?_⟩
    rintro (hmin | ⟨_, _, hsph⟩ | hhyp)
    · exact hiff.mpr (Or.inl hmin)
    · exact False.elim (typeIIPlus_no_pseudosphere hab hJne hf hg hplus hsph)
    · exact hiff.mpr (Or.inr hhyp)
  · have hiff := typeIIMinus_coordFiniteTypeIII_iff_anySign hab hJ hJne hf hg hminus hnp
    refine ⟨fun hft ↦ (hiff.mp hft).elim Or.inl (Or.inr ∘ Or.inl), ?_⟩
    rintro (hmin | hsph | ⟨_, _, hhyp⟩)
    · exact hiff.mpr (Or.inl hmin)
    · exact hiff.mpr (Or.inr hsph)
    · exact False.elim (typeIIMinus_no_hyperbolic hab hJne hf hg hminus hhyp)

/-- Every non-parabolic minimal Type II surface of revolution (`f'^2 - g'^2 = ±1`, arbitrary
profile signs) is an open part of a catenoid of the 1st kind (`II+`) or 3rd kind (`II-`). -/
theorem typeII_minimal_catenoid {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = 1 ∨
      deriv f s ^ 2 - deriv g s ^ 2 = -1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCatenoidFirstKind (typeIIParam f g) (paramRect (Set.Ioo a b) J) ∨
      IsCatenoidThirdKind (typeIIParam f g) (paramRect (Set.Ioo a b) J) := by
  rcases typeII_unitSpeed_or_const hf hg hunit with hplus | hminus
  · exact Or.inl (typeIIPlus_minimal_isCatenoidFirstKind_anySign hab hJne hf hg hplus hnp hmin)
  · exact Or.inr (typeIIMinus_minimal_isCatenoidThirdKind_anySign hab hJne hf hg hminus hnp hmin)

end Papers.arxiv_2208_12578
