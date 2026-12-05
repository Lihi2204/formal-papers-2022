module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhao, Bo Hou, "The cohomology of
   left-symmetric conformal algebra and its applications", arXiv:2210.00466,
   https://arxiv.org/abs/2210.00466. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00466.LeftSymmCohomology
public import Papers.arxiv_2210_00466.ChomSubAdjModule
public import Papers.arxiv_2210_00466.LieCohomologySqPart2

/-!
# Left-Symmetric Conformal Coboundary Operator and Commutative Diagram

This module formalizes the coboundary operator $\delta : C^n(A, M) \to C^{n+1}(A, M)$ and
Lemma 3.12 (`\label{diagram}`) from Section 3.2 of Zhao and Hou (*The cohomology of left-symmetric
conformal algebra and its applications*, `arXiv:2210.00466`, `main.tex:350-427`) under standard
Lean axioms:

1. **Coboundary formula (`main.tex:351-360`)**: `leftSymmCoboundaryFun`, degree-$1$ module
   coboundary `leftSymmModuleCoboundaryOne`, and the $K$-linear coboundary operator
   `leftSymmCoboundary : LeftSymmCochain K A M m →ₗ[K] LeftSymmCochain K A M (m + 1)`.
2. **Commutative diagram (Lemma 3.12, `\label{diagram}`)**: `leftSymmCoboundaryFun_cochainPhi`
   and `leftSymmCoboundary_cochainPhi`, proving $\delta \circ \Phi = \Phi \circ d$.

## Main declarations

- `Papers.«arxiv-2210.00466».leftSymmCoboundaryFun`,
  `Papers.«arxiv-2210.00466».leftSymmModuleCoboundaryOne`,
  `Papers.«arxiv-2210.00466».leftSymmCoboundary`,
  `Papers.«arxiv-2210.00466».leftSymmCoboundary_apply`
- `Papers.«arxiv-2210.00466».leftSymmCoboundaryFun_cochainPhi`,
  `Papers.«arxiv-2210.00466».leftSymmCoboundary_cochainPhi`
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section LeftSymmCoboundaryDefs

private lemma snoc_last_eq_update {α : Type*} {m : ℕ} (f : Fin m → α) (x y : α) :
    Fin.snoc (α := fun _ ↦ α) f y =
      Function.update (Fin.snoc (α := fun _ ↦ α) f x) (Fin.last m) y := by
  ext r; refine Fin.lastCases (by simp) (fun j ↦ by simp) r

private lemma snoc_cons_zero_eq_update {α : Type*} {m : ℕ} (f : Fin m → α) (x y z : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.cons y f) z =
      Function.update (Fin.snoc (α := fun _ ↦ α) (Fin.cons x f) z) 0 y := by
  ext j
  refine Fin.lastCases (by simp) (fun t ↦ Fin.cases (by simp) (fun s ↦ ?_) t) j
  rw [Fin.snoc_castSucc, Fin.cons_succ, Function.update_of_ne (by simp [Fin.ext_iff]),
    Fin.snoc_castSucc, Fin.cons_succ]

variable (K A M : Type*) [CommRing K]
  [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
  [LeftSymmetricConformalAlgebra K A]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
  [LeftSymmetricConformalModule K A M]

private def faceLeftTailSubst (m : ℕ) (i : Fin (m + 1)) (k : Fin m) :
    MvPolynomial (Fin (m + 1)) K[X] :=
  MvPolynomial.X (i.succAbove k)

private def leftSymmFaceLeftTerm (m : ℕ) (η : LeftSymmCochain K A M m)
    (a : Fin (m + 2) → A) (i : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K ⊗[K] M :=
  (-1 : ℤ) ^ i.val •
    evalMapAt K M (Fin (m + 1)) (MvPolynomial.X i)
      (LeftSymmetricConformalModule.lsmul (a i.castSucc))
      (polySubst K M (faceLeftTailSubst K m i) (η (a ∘ i.castSucc.succAbove)))

private def leftSymmFaceRightTerm (m : ℕ) (η : LeftSymmCochain K A M m)
    (a : Fin (m + 2) → A) (i : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K ⊗[K] M :=
  (-1 : ℤ) ^ i.val •
    evalMapAt K M (Fin (m + 1)) (∑ k : Fin (m + 1), MvPolynomial.X k)
      ((LeftSymmetricConformalModule.rsmul (K := K)).flip (a (Fin.last (m + 1))))
      (polySubst K M (faceLeftTailSubst K m i)
        (η (Fin.snoc (α := fun _ ↦ A) (fun k : Fin m ↦ a (i.succAbove k).castSucc)
          (a i.castSucc))))

private def leftSymmLastTailMap (m : ℕ) (η : LeftSymmCochain K A M m)
    (a : Fin (m + 2) → A) (i : Fin (m + 1)) :
    A →ₗ[K] (MvPolynomial (Fin (m + 1)) K ⊗[K] M) where
  toFun x := polySubst K M (faceLeftTailSubst K m i)
    (η (Fin.snoc (α := fun _ ↦ A) (fun k : Fin m ↦ a (i.succAbove k).castSucc) x))
  map_add' x y := by
    rw [snoc_last_eq_update _ x (x + y), η.map_update_add,
      ← snoc_last_eq_update _ x x, ← snoc_last_eq_update _ x y, map_add]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [snoc_last_eq_update _ x (c • x), η.map_update_smul,
      ← snoc_last_eq_update _ x x, map_smul]

omit [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalModule K A M] in
@[simp]
private lemma leftSymmLastTailMap_apply (m : ℕ) (η : LeftSymmCochain K A M m)
    (a : Fin (m + 2) → A) (i : Fin (m + 1)) (x : A) :
    leftSymmLastTailMap K A M m η a i x =
      polySubst K M (faceLeftTailSubst K m i)
        (η (Fin.snoc (α := fun _ ↦ A) (fun k : Fin m ↦ a (i.succAbove k).castSucc) x)) := rfl

private def leftSymmLastProdTerm (m : ℕ) (η : LeftSymmCochain K A M m)
    (a : Fin (m + 2) → A) (i : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K ⊗[K] M :=
  (-1 : ℤ) ^ i.val •
    extendMvPoly K (leftSymmLastTailMap K A M m η a i)
      (evalOnePolyAt K A (Fin (m + 1)) (MvPolynomial.X i)
        (LeftSymmetricConformalAlgebra.lprod (a i.castSucc) (a (Fin.last (m + 1)))))

private def leftSymmBracketSubst (m' : ℕ) (r s : Fin (m' + 2)) (hrs : r < s) :
    Fin (m' + 1) → MvPolynomial (Fin (m' + 2)) K[X] :=
  Fin.cases (MvPolynomial.X r + MvPolynomial.X s)
    (fun k : Fin m' ↦ MvPolynomial.X (skipTwo r s hrs k))

private def leftSymmBracketTailMap (m' : ℕ) (η : LeftSymmCochain K A M (m' + 1))
    (a : Fin (m' + 3) → A) (r s : Fin (m' + 2)) (hrs : r < s) :
    A →ₗ[K] (MvPolynomial (Fin (m' + 2)) K ⊗[K] M) where
  toFun x :=
    polySubst K M (leftSymmBracketSubst K m' r s hrs)
      (η (Fin.snoc (α := fun _ ↦ A)
        (Fin.cons x (fun k : Fin m' ↦ a (skipTwo r s hrs k).castSucc))
        (a (Fin.last (m' + 2)))))
  map_add' x y := by
    rw [snoc_cons_zero_eq_update _ x (x + y), η.map_update_add,
      ← snoc_cons_zero_eq_update _ x x, ← snoc_cons_zero_eq_update _ x y, map_add]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [snoc_cons_zero_eq_update _ x (c • x), η.map_update_smul,
      ← snoc_cons_zero_eq_update _ x x, map_smul]

omit [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalModule K A M] in
@[simp]
private lemma leftSymmBracketTailMap_apply (m' : ℕ) (η : LeftSymmCochain K A M (m' + 1))
    (a : Fin (m' + 3) → A) (r s : Fin (m' + 2)) (hrs : r < s) (x : A) :
    leftSymmBracketTailMap K A M m' η a r s hrs x =
      polySubst K M (leftSymmBracketSubst K m' r s hrs)
        (η (Fin.snoc (α := fun _ ↦ A)
          (Fin.cons x (fun k : Fin m' ↦ a (skipTwo r s hrs k).castSucc))
          (a (Fin.last (m' + 2))))) := rfl

private def leftSymmBracketTerm (m' : ℕ) (η : LeftSymmCochain K A M (m' + 1))
    (a : Fin (m' + 3) → A) (r s : Fin (m' + 2)) (hrs : r < s) :
    MvPolynomial (Fin (m' + 2)) K ⊗[K] M :=
  (-1 : ℤ) ^ (r.val + s.val) •
    extendMvPoly K (leftSymmBracketTailMap K A M m' η a r s hrs)
      (evalOnePolyAt K A (Fin (m' + 2)) (MvPolynomial.X r)
        (LeftSymmetricConformalAlgebra.lprod (a r.castSucc) (a s.castSucc) -
          substNegShift K A
            (LeftSymmetricConformalAlgebra.lprod (a s.castSucc) (a r.castSucc))))

private def leftSymmBracketSum :
    (m : ℕ) → LeftSymmCochain K A M m → (Fin (m + 2) → A) →
      MvPolynomial (Fin (m + 1)) K ⊗[K] M
  | 0, _, _ => 0
  | m' + 1, η, a =>
    ∑ p : OrdPair (m' + 2), leftSymmBracketTerm K A M m' η a p.1.1 p.1.2 p.2

/-- Raw evaluation formula for the left-symmetric conformal coboundary
$(\delta \eta)_{\lambda_0, \dots, \lambda_m}(a_0, \dots, a_{m+1})$ (`main.tex:351-360`). -/
def leftSymmCoboundaryFun (m : ℕ) (η : LeftSymmCochain K A M m) (a : Fin (m + 2) → A) :
    MvPolynomial (Fin (m + 1)) K ⊗[K] M :=
  (∑ i : Fin (m + 1), leftSymmFaceLeftTerm K A M m η a i) +
    (∑ i : Fin (m + 1), leftSymmFaceRightTerm K A M m η a i) -
    (∑ i : Fin (m + 1), leftSymmLastProdTerm K A M m η a i) +
    leftSymmBracketSum K A M m η a

private lemma leftSymmCoboundaryFun_add (m : ℕ) (η₁ η₂ : LeftSymmCochain K A M m)
    (a : Fin (m + 2) → A) :
    leftSymmCoboundaryFun K A M m (η₁ + η₂) a =
      leftSymmCoboundaryFun K A M m η₁ a + leftSymmCoboundaryFun K A M m η₂ a := by
  have h1 : ∀ i, leftSymmFaceLeftTerm K A M m (η₁ + η₂) a i =
      leftSymmFaceLeftTerm K A M m η₁ a i + leftSymmFaceLeftTerm K A M m η₂ a i := fun i ↦ by
    simp only [leftSymmFaceLeftTerm, LeftSymmCochain.add_apply, map_add, smul_add]
  have h2 : ∀ i, leftSymmFaceRightTerm K A M m (η₁ + η₂) a i =
      leftSymmFaceRightTerm K A M m η₁ a i + leftSymmFaceRightTerm K A M m η₂ a i := fun i ↦ by
    simp only [leftSymmFaceRightTerm, LeftSymmCochain.add_apply, map_add, smul_add]
  have h3 : ∀ i, leftSymmLastProdTerm K A M m (η₁ + η₂) a i =
      leftSymmLastProdTerm K A M m η₁ a i + leftSymmLastProdTerm K A M m η₂ a i := fun i ↦ by
    have htl : leftSymmLastTailMap K A M m (η₁ + η₂) a i =
        leftSymmLastTailMap K A M m η₁ a i + leftSymmLastTailMap K A M m η₂ a i :=
      LinearMap.ext fun x ↦ by simp [LeftSymmCochain.add_apply]
    simp only [leftSymmLastProdTerm, htl, extendMvPoly_add_left, smul_add]
  have h4 : leftSymmBracketSum K A M m (η₁ + η₂) a =
      leftSymmBracketSum K A M m η₁ a + leftSymmBracketSum K A M m η₂ a := by
    cases m with
    | zero => simp [leftSymmBracketSum]
    | succ m' =>
      simp only [leftSymmBracketSum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have htl : leftSymmBracketTailMap K A M m' (η₁ + η₂) a p.1.1 p.1.2 p.2 =
          leftSymmBracketTailMap K A M m' η₁ a p.1.1 p.1.2 p.2 +
            leftSymmBracketTailMap K A M m' η₂ a p.1.1 p.1.2 p.2 :=
        LinearMap.ext fun x ↦ by simp [LeftSymmCochain.add_apply]
      simp only [leftSymmBracketTerm, htl, extendMvPoly_add_left, smul_add]
  simp only [leftSymmCoboundaryFun, h1, h2, h3, h4, Finset.sum_add_distrib]
  abel

private lemma leftSymmCoboundaryFun_smul (m : ℕ) (c : K) (η : LeftSymmCochain K A M m)
    (a : Fin (m + 2) → A) :
    leftSymmCoboundaryFun K A M m (c • η) a =
      c • leftSymmCoboundaryFun K A M m η a := by
  have h1 : ∀ i, leftSymmFaceLeftTerm K A M m (c • η) a i =
      c • leftSymmFaceLeftTerm K A M m η a i := fun i ↦ by
    simp only [leftSymmFaceLeftTerm, LeftSymmCochain.smul_apply, map_smul, smul_comm _ c]
  have h2 : ∀ i, leftSymmFaceRightTerm K A M m (c • η) a i =
      c • leftSymmFaceRightTerm K A M m η a i := fun i ↦ by
    simp only [leftSymmFaceRightTerm, LeftSymmCochain.smul_apply, map_smul, smul_comm _ c]
  have h3 : ∀ i, leftSymmLastProdTerm K A M m (c • η) a i =
      c • leftSymmLastProdTerm K A M m η a i := fun i ↦ by
    have htl : leftSymmLastTailMap K A M m (c • η) a i =
        c • leftSymmLastTailMap K A M m η a i :=
      LinearMap.ext fun x ↦ by simp [LeftSymmCochain.smul_apply]
    simp only [leftSymmLastProdTerm, htl, extendMvPoly_smul_left, smul_comm _ c]
  have h4 : leftSymmBracketSum K A M m (c • η) a =
      c • leftSymmBracketSum K A M m η a := by
    cases m with
    | zero => simp [leftSymmBracketSum]
    | succ m' =>
      simp only [leftSymmBracketSum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have htl : leftSymmBracketTailMap K A M m' (c • η) a p.1.1 p.1.2 p.2 =
          c • leftSymmBracketTailMap K A M m' η a p.1.1 p.1.2 p.2 :=
        LinearMap.ext fun x ↦ by simp [LeftSymmCochain.smul_apply]
      simp only [leftSymmBracketTerm, htl, extendMvPoly_smul_left, smul_comm _ c]
  simp only [leftSymmCoboundaryFun, h1, h2, h3, h4, ← Finset.smul_sum, smul_add, smul_sub]

end LeftSymmCoboundaryDefs

section DegreeOneCoboundary

variable {K A M : Type*} [CommRing K]
  [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
  [LeftSymmetricConformalAlgebra K A]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
  [LeftSymmetricConformalModule K A M]

/-- The $1$-coboundary $\delta g \in C^2(A, M)$ of a $K[\partial]$-linear map
$g : A \to_{K[\partial]} M$, given by
$(\delta g)_\lambda(a, b) = a_\lambda g(b) + g(a)_\lambda b - g(a_\lambda b)$. -/
def leftSymmModuleCoboundaryOne (g : A →ₗ[K[X]] M) : LeftSymmTwoCochain K A M where
  toBilin :=
    { toFun := fun a ↦
        { toFun := fun b ↦
            LeftSymmetricConformalModule.lsmul a (g b) +
              LeftSymmetricConformalModule.rsmul (g a) b -
              PolynomialModule.map K (g.restrictScalars K)
                (LeftSymmetricConformalAlgebra.lprod a b)
          map_add' := fun _ _ ↦ by simp only [map_add]; abel
          map_smul' := fun _ _ ↦ by
            simp only [RingHom.id_apply, g.map_smul_of_tower, map_smul, smul_add, smul_sub] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          g.map_smul_of_tower, map_smul, smul_add, smul_sub] }
  map_partial_left' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, g.map_smul,
      LeftSymmetricConformalModule.lsmul_partial_left,
      LeftSymmetricConformalModule.rsmul_partial_left,
      LeftSymmetricConformalAlgebra.lprod_partial_left,
      map_neg, PolynomialModule.map_smul, Algebra.algebraMap_self, Polynomial.map_id,
      smul_add, smul_sub, neg_sub]
    abel
  map_partial_right' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, g.map_smul,
      LeftSymmetricConformalModule.lsmul_partial_right,
      LeftSymmetricConformalModule.rsmul_partial_right,
      LeftSymmetricConformalAlgebra.lprod_partial_right,
      map_add, map_sub, polyMap_shiftMul]

@[simp]
theorem leftSymmModuleCoboundaryOne_apply (g : A →ₗ[K[X]] M) (a b : A) :
    leftSymmModuleCoboundaryOne g a b =
      LeftSymmetricConformalModule.lsmul a (g b) +
        LeftSymmetricConformalModule.rsmul (g a) b -
        PolynomialModule.map K (g.restrictScalars K)
          (LeftSymmetricConformalAlgebra.lprod a b) := by
  rfl

private lemma leftSymmCoboundaryFun_zero_eq_twoEquiv (η : LeftSymmCochain K A M 0)
    (a : Fin 2 → A) :
    leftSymmCoboundaryFun K A M 0 η a =
      (leftSymmCochainTwoEquiv K A M).symm
        (leftSymmModuleCoboundaryOne (leftSymmCochainOneEquiv K A M η)) a := by
  let g := leftSymmCochainOneEquiv K A M η
  have hη : η = (leftSymmCochainOneEquiv K A M).symm g :=
    ((leftSymmCochainOneEquiv K A M).symm_apply_apply η).symm
  let gMap : A →ₗ[K] (MvPolynomial (Fin 1) K ⊗[K] M) :=
    { toFun := fun x ↦ (1 : MvPolynomial (Fin 1) K) ⊗ₜ[K] g x
      map_add' := fun x y ↦ by simp [map_add, tmul_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        have hgc : g (c • x) = c • g x := by
          rw [← IsScalarTower.algebraMap_smul K[X] c x, g.map_smul,
            IsScalarTower.algebraMap_smul]
        rw [hgc, tmul_smul] }
  have htail : leftSymmLastTailMap K A M 0 η a 0 = gMap := LinearMap.ext fun x ↦ by
    dsimp only [gMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [leftSymmLastTailMap_apply, hη, leftSymmCochainOneEquiv_symm_apply,
      show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last, polySubst_one_tmul]
  have hext : ∀ P : PolynomialModule K A,
      extendMvPoly K gMap (evalOnePolyAt K A (Fin 1) (MvPolynomial.X 0) P) =
        evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0)
          (PolynomialModule.map K (g.restrictScalars K) P) := fun P ↦ by
    induction P using PolynomialModule.induction_linear with
    | zero => simp
    | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single k x =>
      have hg_part : ∀ y : A, gMap ((Polynomial.X : K[X]) • y) =
          polyEndHom K M (Fin 1) (MvPolynomial.C Polynomial.X) (gMap y) := fun y ↦ by
        simp only [gMap, LinearMap.coe_mk, AddHom.coe_mk, g.map_smul, polyEndHom_C_tmul]
      rw [PolynomialModule.map_single, evalOnePolyAt_single, evalOnePolyAt_single,
        extendMvPoly_polyEndHom_one_tmul K gMap (MvPolynomial.C Polynomial.X) hg_part,
        map_pow, substPartial_X]
      rfl
  rw [leftSymmCoboundaryFun, leftSymmBracketSum, add_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    leftSymmFaceLeftTerm, leftSymmFaceRightTerm, leftSymmLastProdTerm, Fin.val_zero, pow_zero,
    one_smul]
  have ha0 : (a ∘ (0 : Fin 1).castSucc.succAbove) = ![a 1] := by
    ext i; fin_cases i; rfl
  have ha1 : Fin.snoc (α := fun _ ↦ A) (fun k : Fin 0 ↦ a ((0 : Fin 1).succAbove k).castSucc)
      (a (0 : Fin 1).castSucc) = ![a 0] := by
    ext i; fin_cases i; rfl
  have hlhs1 : polySubst K M (faceLeftTailSubst K 0 0) (η (a ∘ (0 : Fin 1).castSucc.succAbove)) =
      (1 : MvPolynomial (Fin 1) K) ⊗ₜ[K] g (a 1) := by
    rw [ha0, hη, leftSymmCochainOneEquiv_symm_apply, polySubst_one_tmul]; rfl
  have hlhs2 : polySubst K M (faceLeftTailSubst K 0 0)
      (η (Fin.snoc (α := fun _ ↦ A) (fun k : Fin 0 ↦ a ((0 : Fin 1).succAbove k).castSucc)
        (a (0 : Fin 1).castSucc))) =
      (1 : MvPolynomial (Fin 1) K) ⊗ₜ[K] g (a 0) := by
    rw [ha1, hη, leftSymmCochainOneEquiv_symm_apply, polySubst_one_tmul]; rfl
  change evalMapAt K M (Fin 1) (MvPolynomial.X 0)
      (LeftSymmetricConformalModule.lsmul (a 0))
      (polySubst K M (faceLeftTailSubst K 0 0) (η (a ∘ (0 : Fin 1).castSucc.succAbove))) +
    evalMapAt K M (Fin 1) (MvPolynomial.X 0)
      ((LeftSymmetricConformalModule.rsmul (K := K)).flip (a 1))
      (polySubst K M (faceLeftTailSubst K 0 0)
        (η (Fin.snoc (α := fun _ ↦ A) (fun k : Fin 0 ↦ a ((0 : Fin 1).succAbove k).castSucc)
          (a (0 : Fin 1).castSucc)))) -
    extendMvPoly K (leftSymmLastTailMap K A M 0 η a 0)
      (evalOnePolyAt K A (Fin 1) (MvPolynomial.X 0)
        (LeftSymmetricConformalAlgebra.lprod (a 0) (a 1))) = _
  rw [hlhs1, hlhs2, htail]
  rw [evalMapAt_one_tmul, evalMapAt_one_tmul, hext]
  change evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0)
      (LeftSymmetricConformalModule.lsmul (a 0) (g (a 1))) +
    evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0)
      (LeftSymmetricConformalModule.rsmul (g (a 0)) (a 1)) -
    evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0)
      (PolynomialModule.map K (g.restrictScalars K)
        (LeftSymmetricConformalAlgebra.lprod (a 0) (a 1))) = _
  rw [← map_add, ← map_sub, leftSymmCochainTwoEquiv_symm_apply,
    leftSymmModuleCoboundaryOne_apply]

end DegreeOneCoboundary

section DiagramLemma312

section DiagramHelpers

variable (K : Type*) [CommRing K]

private def phiSubst (m : ℕ) (j : Fin m) : MvPolynomial (Fin (m + 1)) K[X] :=
  MvPolynomial.X j.castSucc

private lemma substPartial_phi_spectralCoord (m : ℕ)
    (p : MvPolynomial (Fin (m + 2)) K[X])
    (hp : p = ∑ j : Fin (m + 2), MvPolynomial.X j) (r : Fin (m + 2)) :
    substPartial K (-p)
        (polySubstAlg K (phiSubst K (m + 1)) (cochainSpectralCoord K (m + 1) r)) =
      MvPolynomial.X r := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) r
  · rw [cochainSpectralCoord_last, map_sub, map_neg, map_sum, polySubstAlg_C,
      map_sub, map_neg, map_sum, substPartial_C_X, neg_neg, hp, Fin.sum_univ_castSucc]
    simp only [polySubstAlg_X, phiSubst, substPartial_X]
    abel
  · rw [cochainSpectralCoord_castSucc, polySubstAlg_X, phiSubst, substPartial_X]

private lemma phi_cochainFaceSubst_eq (m : ℕ) (i : Fin (m + 2)) (k : Fin m) :
    polySubstAlg K (phiSubst K (m + 1)) (cochainFaceSubst K m i k) =
      MvPolynomial.X (i.succAbove k.castSucc) := by
  rw [cochainFaceSubst_apply]
  have hlt : (i.succAbove k.castSucc).val < m + 1 := by
    by_cases h : k.castSucc.castSucc < i
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]
      exact Nat.lt_trans k.isLt (Nat.lt_succ_self _)
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
      exact Nat.succ_lt_succ k.isLt
  let j : Fin (m + 1) := ⟨(i.succAbove k.castSucc).val, hlt⟩
  have hj : j.castSucc = i.succAbove k.castSucc := by ext; rfl
  rw [← hj, cochainSpectralCoord_castSucc, polySubstAlg_X, phiSubst]

end DiagramHelpers

section ChomEvalHelpers

variable (K A M : Type*) [CommRing K]
  [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]

private lemma evalMapAt_chomEvalAt_polySubst_substPartial {σ τ : Type*}
    (p : MvPolynomial τ K[X])
    (b : A) (f₁ f₂ : σ → MvPolynomial τ K[X])
    (hf : ∀ s : σ, substPartial K (-p) (f₁ s) = substPartial K (-p) (f₂ s))
    (w : MvPolynomial σ K ⊗[K] ConformalLinearMap K A M) :
    evalMapAt K M τ p (chomEvalAt K M b) (polySubst K (ConformalLinearMap K A M) f₁ w) =
      evalMapAt K M τ p (chomEvalAt K M b) (polySubst K (ConformalLinearMap K A M) f₂ w) := by
  have hanti : ∀ g : ConformalLinearMap K A M,
      chomEvalAt K M b ((Polynomial.X : K[X]) • g) =
        -((Polynomial.X : K[X]) • chomEvalAt K M b g) := fun g ↦ g.partial_smul_apply b
  have haeval : ∀ q : MvPolynomial σ K,
      substPartial K (-p) (MvPolynomial.aeval f₁ q) =
        substPartial K (-p) (MvPolynomial.aeval f₂ q) := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C c => simp [Polynomial.C_eq_algebraMap]
    | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X q s hq => simp only [map_mul, MvPolynomial.aeval_X, hq, hf s]
  induction w using TensorProduct.inductionOn with
  | tmul q g =>
    rw [polySubst_tmul, polySubst_tmul,
      evalMapAt_polyEndHom_of_anticonformal K p _ hanti,
      evalMapAt_polyEndHom_of_anticonformal K p _ hanti, haeval q]
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma evalMapAt_chomEvalAt_evalMapAt_substPartial {τ : Type*}
    (p : MvPolynomial τ K[X]) (hp : ∀ ξ : MvPolynomial τ K[X], substPartial K ξ p = p)
    (b : A) {N : Type*} [AddCommGroup N] [Module K N]
    (q : MvPolynomial τ K[X]) (F : N →ₗ[K] PolynomialModule K (ConformalLinearMap K A M))
    (w : MvPolynomial τ K ⊗[K] N) :
    evalMapAt K M τ p (chomEvalAt K M b) (evalMapAt K (ConformalLinearMap K A M) τ q F w) =
      evalMapAt K M τ p (chomEvalAt K M b)
        (evalMapAt K (ConformalLinearMap K A M) τ (substPartial K (-p) q) F w) := by
  induction w using TensorProduct.inductionOn with
  | tmul r n =>
    simp only [evalMapAt_tmul, evalMapAt_smul]
    congr 1
    exact evalMapAt_chomEvalAt_evalOnePolyAt_substPartial K A M p q hp b (F n)
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Module K[X] A] [IsScalarTower K K[X] A] in
private lemma evalMapAt_extendMvPoly {τ N P : Type*} [AddCommGroup N] [Module K N]
    [AddCommGroup P] [Module K P]
    (p : MvPolynomial τ K[X]) (F : N →ₗ[K] PolynomialModule K M)
    (G : P →ₗ[K] (MvPolynomial τ K ⊗[K] N)) (w : MvPolynomial τ K ⊗[K] P) :
    evalMapAt K M τ p F (extendMvPoly K G w) =
      extendMvPoly K ((evalMapAt K M τ p F).comp G) w := by
  induction w using TensorProduct.inductionOn with
  | tmul q x => simp [extendMvPoly_tmul, evalMapAt_smul]
  | add u v hu hv => simp only [map_add, hu, hv]

end ChomEvalHelpers

variable (K A M : Type*) [CommRing K]
  [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
  [LeftSymmetricConformalAlgebra K A]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
  [LeftSymmetricConformalModule K A M]

private lemma leftSymmCoboundaryFun_cochainPhi_face [Module.Finite K[X] A] (m : ℕ)
    (γ : LieConformalCochain K (SubAdjacentLie A) (ConformalLinearMap K A M) m)
    (a : Fin (m + 3) → A) (i : Fin (m + 2)) :
    let p : MvPolynomial (Fin (m + 2)) K[X] := ∑ j : Fin (m + 2), MvPolynomial.X j
    let b : A := a (Fin.last (m + 2))
    let u : Fin (m + 2) → SubAdjacentLie A := fun j ↦ (SubAdjacentLie.equiv K A).symm (a j.castSucc)
    evalMapAt K M (Fin (m + 2)) p (chomEvalAt K M b)
        (polySubst K (ConformalLinearMap K A M) (phiSubst K (m + 1))
          (lieFaceTerm K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ u i)) =
      leftSymmFaceLeftTerm K A M (m + 1) (cochainPhi K A M m γ) a i +
        leftSymmFaceRightTerm K A M (m + 1) (cochainPhi K A M m γ) a i -
        leftSymmLastProdTerm K A M (m + 1) (cochainPhi K A M m γ) a i := by
  intro p b u
  have hp_free : ∀ ξ : MvPolynomial (Fin (m + 2)) K[X], substPartial K ξ p = p := by
    intro ξ; dsimp only [p]; simp only [map_sum, substPartial_X]
  have hsub_tot : p - MvPolynomial.X i = ∑ k : Fin (m + 1), MvPolynomial.X (i.succAbove k) := by
    dsimp only [p]
    rw [Fin.sum_univ_succAbove (fun j ↦ (MvPolynomial.X j : MvPolynomial (Fin (m + 2)) K[X])) i]
    abel
  have hphi_sub : (phiSubst K (m + 1)) =
      fun s : Fin (m + 1) ↦ MvPolynomial.map (algebraMap K K[X]) (MvPolynomial.X s.castSucc) :=
    funext fun s ↦ by simp [phiSubst]
  simp only [lieFaceTerm_def, map_zsmul]
  rw [hphi_sub, polySubst_evalMapAt,
    evalMapAt_chomEvalAt_evalMapAt_substPartial K A M p hp_free b,
    ← hphi_sub, substPartial_phi_spectralCoord K m p rfl i]
  have hphi_face_fn :
      (fun k : Fin m ↦ polySubstAlg K (phiSubst K (m + 1)) (cochainFaceSubst K m i k)) =
        fun k : Fin m ↦ MvPolynomial.X (i.succAbove k.castSucc) :=
    funext fun k ↦ phi_cochainFaceSubst_eq K m i k
  have hcomp_face :
      polySubst K (ConformalLinearMap K A M) (phiSubst K (m + 1))
          (polySubst K (ConformalLinearMap K A M) (cochainFaceSubst K m i)
            (γ (u ∘ i.succAbove))) =
        polySubst K (ConformalLinearMap K A M)
          (fun k : Fin m ↦ MvPolynomial.X (i.succAbove k.castSucc))
          (γ (u ∘ i.succAbove)) := by
    rw [polySubst_comp, hphi_face_fn]
  rw [hcomp_face]
  have hsub1 : (faceLeftTailSubst K (m + 1) i) =
      fun s : Fin (m + 1) ↦ MvPolynomial.map (algebraMap K K[X])
        (MvPolynomial.X (i.succAbove s)) :=
    funext fun s ↦ by simp [faceLeftTailSubst]
  have hp_eq : polySubstAlg K (fun s : Fin (m + 1) ↦ MvPolynomial.map (algebraMap K K[X])
      (MvPolynomial.X (i.succAbove s))) (∑ k : Fin (m + 1), MvPolynomial.X k) =
      p - MvPolynomial.X i := by
    simp [hsub_tot]
  have hphi_sub_inner :
      (fun k : Fin m ↦ polySubstAlg K
          (fun s : Fin (m + 1) ↦ MvPolynomial.map (algebraMap K K[X])
            (MvPolynomial.X (i.succAbove s)))
          (MvPolynomial.X k.castSucc : MvPolynomial (Fin (m + 1)) K[X])) =
        fun k : Fin m ↦ MvPolynomial.X (i.succAbove k.castSucc) :=
    funext fun k ↦ by simp
  have h_inner_phi1 :
      polySubst K M (faceLeftTailSubst K (m + 1) i)
          (cochainPhi K A M m γ (a ∘ i.castSucc.succAbove)) =
        evalMapAt K M (Fin (m + 2)) (p - MvPolynomial.X i) (chomEvalAt K M b)
          (polySubst K (ConformalLinearMap K A M)
            (fun k : Fin m ↦ MvPolynomial.X (i.succAbove k.castSucc))
            (γ (u ∘ i.succAbove))) := by
    rw [cochainPhi_apply, cochainPhiFun_def]
    have hlast1 : (a ∘ i.castSucc.succAbove) (Fin.last (m + 1)) = b := by
      simp only [Function.comp_apply, b]
      congr 1
      have hle : i.castSucc ≤ (Fin.last (m + 1)).castSucc := by
        simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_last]
        exact Nat.le_of_lt_succ i.isLt
      rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succ_last]
    have hu1 : (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm
        ((a ∘ i.castSucc.succAbove) r.castSucc)) = u ∘ i.succAbove := by
      ext r
      simp only [Function.comp_apply, u]
      have hsucc : i.castSucc.succAbove r.castSucc = (i.succAbove r).castSucc := by
        by_cases h : r.castSucc < i
        · have h' : r.castSucc.castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.mpr h
          rw [Fin.succAbove_of_castSucc_lt _ _ h', Fin.succAbove_of_castSucc_lt _ _ h]
        · have hle : i ≤ r.castSucc := le_of_not_gt h
          have hle' : i.castSucc ≤ r.castSucc.castSucc := Fin.castSucc_le_castSucc_iff.mpr hle
          rw [Fin.succAbove_of_le_castSucc _ _ hle', Fin.succAbove_of_le_castSucc _ _ hle]
          rfl
      rw [hsucc]
    rw [hlast1, hu1, hsub1, polySubst_evalMapAt, polySubst_comp, hp_eq, hphi_sub_inner]
  have h_inner_phi2 :
      polySubst K M (faceLeftTailSubst K (m + 1) i)
          (cochainPhi K A M m γ
            (Fin.snoc (α := fun _ ↦ A) (fun k : Fin (m + 1) ↦ a (i.succAbove k).castSucc)
              (a i.castSucc))) =
        evalMapAt K M (Fin (m + 2)) (p - MvPolynomial.X i) (chomEvalAt K M (a i.castSucc))
          (polySubst K (ConformalLinearMap K A M)
            (fun k : Fin m ↦ MvPolynomial.X (i.succAbove k.castSucc))
            (γ (u ∘ i.succAbove))) := by
    rw [cochainPhi_apply, cochainPhiFun_def, Fin.snoc_last]
    have hu2 : (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm
        (Fin.snoc (α := fun _ ↦ A) (fun k : Fin (m + 1) ↦ a (i.succAbove k).castSucc)
          (a i.castSucc) r.castSucc)) = u ∘ i.succAbove := by
      ext r; simp [u]
    rw [hu2, hsub1, polySubst_evalMapAt, polySubst_comp, hp_eq, hphi_sub_inner]
  have h_inner_phi3 : ∀ x : A,
      leftSymmLastTailMap K A M (m + 1) (cochainPhi K A M m γ) a i x =
        evalMapAt K M (Fin (m + 2)) (p - MvPolynomial.X i) (chomEvalAt K M x)
          (polySubst K (ConformalLinearMap K A M)
            (fun k : Fin m ↦ MvPolynomial.X (i.succAbove k.castSucc))
            (γ (u ∘ i.succAbove))) := by
    intro x
    rw [leftSymmLastTailMap_apply, cochainPhi_apply, cochainPhiFun_def, Fin.snoc_last]
    have hu3 : (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm
        (Fin.snoc (α := fun _ ↦ A) (fun k : Fin (m + 1) ↦ a (i.succAbove k).castSucc)
          x r.castSucc)) = u ∘ i.succAbove := by
      ext r; simp [u]
    rw [hu3, hsub1, polySubst_evalMapAt, polySubst_comp, hp_eq, hphi_sub_inner]
  let evalChomMap (w : MvPolynomial (Fin (m + 2)) K ⊗[K] ConformalLinearMap K A M) :
      A →ₗ[K] (MvPolynomial (Fin (m + 2)) K ⊗[K] M) :=
    { toFun := fun x ↦ evalMapAt K M (Fin (m + 2)) (p - MvPolynomial.X i) (chomEvalAt K M x) w
      map_add' := fun x y ↦ by
        have hch : chomEvalAt K M (x + y) = chomEvalAt K M x + chomEvalAt K M y :=
          LinearMap.ext fun f ↦ f.map_add x y
        rw [hch, evalMapAt_add_left]
      map_smul' := fun c x ↦ by
        have hch : chomEvalAt K M (c • x) = c • chomEvalAt K M x :=
          LinearMap.ext fun f ↦ f.map_smul c x
        rw [hch, evalMapAt_smul_left, RingHom.id_apply] }
  have hxi_free : ∀ ξ : MvPolynomial (Fin (m + 2)) K[X],
      substPartial K ξ (MvPolynomial.X i) = MvPolynomial.X i := fun ξ ↦ by simp
  have hterm_w : ∀ w : MvPolynomial (Fin (m + 2)) K ⊗[K] ConformalLinearMap K A M,
      evalMapAt K M (Fin (m + 2)) p (chomEvalAt K M b)
          (evalMapAt K (ConformalLinearMap K A M) (Fin (m + 2)) (MvPolynomial.X i)
            (chomSubAdjLsmul K A M (u i)) w) =
        evalMapAt K M (Fin (m + 2)) (MvPolynomial.X i)
            (LeftSymmetricConformalModule.lsmul (a i.castSucc))
            (evalMapAt K M (Fin (m + 2)) (p - MvPolynomial.X i) (chomEvalAt K M b) w) +
          evalMapAt K M (Fin (m + 2)) p
              ((LeftSymmetricConformalModule.rsmul (K := K)).flip b)
              (evalMapAt K M (Fin (m + 2)) (p - MvPolynomial.X i)
                (chomEvalAt K M (a i.castSucc)) w) -
            extendMvPoly K (evalChomMap w)
              (evalOnePolyAt K A (Fin (m + 2)) (MvPolynomial.X i)
                (LeftSymmetricConformalAlgebra.lprod (a i.castSucc) b)) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul q f =>
      simp only [evalMapAt_tmul, evalMapAt_smul, chomSubAdjLsmul_eval K A M p
        (MvPolynomial.X i) hp_free hxi_free (u i) f b, smul_add, smul_sub, chomEvalAt_apply]
      have hu_val : (u i).val = a i.castSucc := rfl
      rw [hu_val]
      suffices h3 :
          q • evalMapAt K M (Fin (m + 2)) (p - MvPolynomial.X i) f.toLinearMap
              (evalOnePolyAt K A (Fin (m + 2)) (MvPolynomial.X i)
                (LeftSymmetricConformalAlgebra.lprod (a i.castSucc) b)) =
            extendMvPoly K (evalChomMap (q ⊗ₜ[K] f))
              (evalOnePolyAt K A (Fin (m + 2)) (MvPolynomial.X i)
                (LeftSymmetricConformalAlgebra.lprod (a i.castSucc) b)) by
        rw [h3]
      generalize evalOnePolyAt K A (Fin (m + 2)) (MvPolynomial.X i)
        (LeftSymmetricConformalAlgebra.lprod (a i.castSucc) b) = P
      induction P using TensorProduct.inductionOn with
      | tmul q' x =>
        simp only [evalMapAt_tmul, extendMvPoly_tmul, evalChomMap, LinearMap.coe_mk,
          AddHom.coe_mk, chomEvalAt_apply, ConformalLinearMap.toLinearMap_apply]
        rw [smul_smul, smul_smul, mul_comm]
      | add P₁ P₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
    | add w₁ w₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂]
      have hext_add : evalChomMap (w₁ + w₂) = evalChomMap w₁ + evalChomMap w₂ :=
        LinearMap.ext fun x ↦ by simp [evalChomMap]
      rw [hext_add, extendMvPoly_add_left]
      abel
  have hlsmul :
      (LieConformalModule.lsmul (K := K) (R := SubAdjacentLie A)
        (M := ConformalLinearMap K A M)) = chomSubAdjLsmul K A M := rfl
  rw [hlsmul, hterm_w]
  have htail_eq : leftSymmLastTailMap K A M (m + 1) (cochainPhi K A M m γ) a i =
      evalChomMap (polySubst K (ConformalLinearMap K A M)
        (fun k : Fin m ↦ MvPolynomial.X (i.succAbove k.castSucc))
        (γ (u ∘ i.succAbove))) := LinearMap.ext fun x ↦ h_inner_phi3 x
  rw [leftSymmFaceLeftTerm, leftSymmFaceRightTerm, leftSymmLastProdTerm, h_inner_phi1,
    h_inner_phi2, htail_eq]
  simp only [smul_add, smul_sub]
  rfl

private lemma extendMvPoly_lTensor {τ N₁ N₂ M' : Type*} [AddCommGroup N₁] [Module K N₁]
    [AddCommGroup N₂] [Module K N₂] [AddCommGroup M'] [Module K M']
    (H : N₁ →ₗ[K] N₂) (G : N₂ →ₗ[K] (MvPolynomial τ K ⊗[K] M'))
    (w : MvPolynomial τ K ⊗[K] N₁) :
    extendMvPoly K G (LinearMap.lTensor (MvPolynomial τ K) H w) =
      extendMvPoly K (G.comp H) w := by
  induction w using TensorProduct.inductionOn with
  | tmul q n => simp [extendMvPoly_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [LeftSymmetricConformalModule K A M] in
private lemma leftSymmCoboundaryFun_cochainPhi_bracket (m : ℕ)
    (γ : LieConformalCochain K (SubAdjacentLie A) (ConformalLinearMap K A M) m)
    (a : Fin (m + 3) → A) (q : OrdPair (m + 2)) :
    let p : MvPolynomial (Fin (m + 2)) K[X] := ∑ j : Fin (m + 2), MvPolynomial.X j
    let b : A := a (Fin.last (m + 2))
    let u : Fin (m + 2) → SubAdjacentLie A := fun j ↦ (SubAdjacentLie.equiv K A).symm (a j.castSucc)
    evalMapAt K M (Fin (m + 2)) p (chomEvalAt K M b)
        (polySubst K (ConformalLinearMap K A M) (phiSubst K (m + 1))
          (lieBracketTerm K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ u
            q.1.1 q.1.2 q.2)) =
      leftSymmBracketTerm K A M m (cochainPhi K A M m γ) a q.1.1 q.1.2 q.2 := by
  intro p b u
  rcases q with ⟨⟨r, s⟩, hrs⟩
  rw [lieBracketTerm_def, leftSymmBracketTerm]
  simp only [map_zsmul]
  congr 1
  have hr_lt : r.val < m + 1 := by
    have := s.isLt
    change r.val < s.val at hrs
    omega
  let r₀ : Fin (m + 1) := ⟨r.val, hr_lt⟩
  have hr0 : r₀.castSucc = r := by ext; rfl
  have hr_coord : polySubstAlg K (phiSubst K (m + 1)) (cochainSpectralCoord K (m + 1) r) =
      MvPolynomial.X r := by
    rw [← hr0, cochainSpectralCoord_castSucc, polySubstAlg_X, phiSubst]
  have hbr_eq : LieConformalAlgebra.bracket (u r) (u s) =
      PolynomialModule.map K
        ((SubAdjacentLie.equiv K A).symm.toLinearMap.restrictScalars K)
        (LeftSymmetricConformalAlgebra.lprod (a r.castSucc) (a s.castSucc) -
          substNegShift K A
            (LeftSymmetricConformalAlgebra.lprod (a s.castSucc) (a r.castSucc))) := by
    change PolynomialModule.map K
        ((SubAdjacentLie.equiv K A).symm.toLinearMap.restrictScalars K)
        (SubAdjacentLie.subAdjBracket K A (u r).val (u s).val) = _
    rw [SubAdjacentLie.subAdjBracket_apply]
    rfl
  have hq₀ : ∀ q₁ : MvPolynomial (Fin (m + 1)) K,
      MvPolynomial.aeval (phiSubst K (m + 1)) q₁ =
        MvPolynomial.map (algebraMap K K[X])
          (MvPolynomial.aeval (fun j : Fin (m + 1) ↦ MvPolynomial.X j.castSucc) q₁) := by
    intro q₁
    induction q₁ using MvPolynomial.induction_on with
    | C c => simp [Polynomial.C_eq_algebraMap]
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
    | mul_X x₁ j hx₁ =>
      simp only [map_mul, MvPolynomial.aeval_X, phiSubst, hx₁, MvPolynomial.map_X]
  have hq₀_alg : ∀ q₁ : MvPolynomial (Fin (m + 1)) K,
      polySubstAlg K (phiSubst K (m + 1)) (MvPolynomial.map (algebraMap K K[X]) q₁) =
        MvPolynomial.map (algebraMap K K[X])
          (MvPolynomial.aeval (fun j : Fin (m + 1) ↦ MvPolynomial.X j.castSucc) q₁) := by
    intro q₁
    induction q₁ using MvPolynomial.induction_on with
    | C c => simp
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
    | mul_X x₁ j hx₁ =>
      simp only [map_mul, MvPolynomial.map_X, polySubstAlg_X, phiSubst, MvPolynomial.aeval_X, hx₁]
  have hp_subst : polySubst K (ConformalLinearMap K A M) (phiSubst K (m + 1))
      (extendMvPoly K
        (lieBracketTailMap K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ u r s hrs)
        (evalOnePolyAt K (SubAdjacentLie A) (Fin (m + 1)) (cochainSpectralCoord K (m + 1) r)
          (LieConformalAlgebra.bracket (u r) (u s)))) =
      extendMvPoly K
        ((polySubst K (ConformalLinearMap K A M) (phiSubst K (m + 1))).comp
          (lieBracketTailMap K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ u r s hrs))
        (evalOnePolyAt K (SubAdjacentLie A) (Fin (m + 2)) (MvPolynomial.X r)
          (PolynomialModule.map K
            ((SubAdjacentLie.equiv K A).symm.toLinearMap.restrictScalars K)
            (LeftSymmetricConformalAlgebra.lprod (a r.castSucc) (a s.castSucc) -
              substNegShift K A
                (LeftSymmetricConformalAlgebra.lprod (a s.castSucc) (a r.castSucc))))) := by
    have h1 : ∀ w : MvPolynomial (Fin (m + 1)) K ⊗[K] SubAdjacentLie A,
        polySubst K (ConformalLinearMap K A M) (phiSubst K (m + 1))
            (extendMvPoly K
              (lieBracketTailMap K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ u r s hrs)
              w) =
          extendMvPoly K
            ((polySubst K (ConformalLinearMap K A M) (phiSubst K (m + 1))).comp
              (lieBracketTailMap K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ u r s hrs))
            (polySubst K (SubAdjacentLie A) (phiSubst K (m + 1)) w) := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul q₀ x₀ =>
        rw [extendMvPoly_tmul, polySubst_tmul,
          ← polyEndHom_map_algebraMap K (ConformalLinearMap K A M) (Fin (m + 1)) q₀,
          polySubst_polyEndHom, hq₀_alg, hq₀, polyEndHom_map_algebraMap,
          polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul, mul_one, extendMvPoly_tmul,
          LinearMap.comp_apply]
      | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]
    rw [h1, polySubst_evalOnePolyAt, hr_coord, hbr_eq]
  rw [hp_subst, evalMapAt_extendMvPoly, ← evalOnePolyAt_map]
  have hcomp_tail :
      ((evalMapAt K M (Fin (m + 2)) p (chomEvalAt K M b)).comp
        ((polySubst K (ConformalLinearMap K A M) (phiSubst K (m + 1))).comp
          (lieBracketTailMap K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ u r s hrs))).comp
        ((SubAdjacentLie.equiv K A).symm.toLinearMap.restrictScalars K) =
        leftSymmBracketTailMap K A M m (cochainPhi K A M m γ) a r s hrs := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      lieBracketTailMap_apply, leftSymmBracketTailMap_apply]
    rw [cochainPhi_apply, cochainPhiFun_def, Fin.snoc_last]
    have hsub_lb : (leftSymmBracketSubst K m r s hrs) =
        fun j : Fin (m + 1) ↦ MvPolynomial.map (algebraMap K K[X])
          (Fin.cases (MvPolynomial.X r + MvPolynomial.X s)
            (fun k : Fin m ↦ MvPolynomial.X (skipTwo r s hrs k)) j) := by
      funext j
      refine Fin.cases (by simp [leftSymmBracketSubst]) (fun k ↦ by simp [leftSymmBracketSubst]) j
    have hu_lb :
        (fun t : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm
          (Fin.snoc (α := fun _ ↦ A)
            (Fin.cons x (fun k : Fin m ↦ a (skipTwo r s hrs k).castSucc)) b t.castSucc)) =
          Fin.cons ((SubAdjacentLie.equiv K A).symm x) (u ∘ skipTwo r s hrs) := by
      ext t
      refine Fin.cases (by simp) (fun k ↦ ?_) t
      rw [Fin.cons_succ, Fin.snoc_castSucc, Fin.cons_succ]
      rfl
    have hp_lb :
        polySubstAlg K (fun j : Fin (m + 1) ↦ MvPolynomial.map (algebraMap K K[X])
            (Fin.cases (MvPolynomial.X r + MvPolynomial.X s)
              (fun k : Fin m ↦ MvPolynomial.X (skipTwo r s hrs k)) j))
            (∑ i : Fin (m + 1), MvPolynomial.X i) = p := by
      rw [map_sum, Fin.sum_univ_succ]
      simp only [polySubstAlg_X, Fin.cases_zero, Fin.cases_succ, ← map_sum, ← map_add]
      have hsum_k := sum_skipTwo r s hrs
        (fun t : Fin (m + 2) ↦ (MvPolynomial.X t : MvPolynomial (Fin (m + 2)) K))
      rw [hsum_k]
      simp [p]
    dsimp only [b]
    rw [hu_lb, hsub_lb, polySubst_evalMapAt, hp_lb, polySubst_comp, polySubst_comp]
    refine evalMapAt_chomEvalAt_polySubst_substPartial K A M p b _ _ (fun k ↦ ?_) _
    cases m with
    | zero => exact Fin.elim0 k
    | succ m' =>
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · rw [cochainBracketSubst_zero, map_add, map_add,
          substPartial_phi_spectralCoord K (m' + 1) p rfl r,
          substPartial_phi_spectralCoord K (m' + 1) p rfl s,
          polySubstAlg_X, Fin.castSucc_zero, Fin.cases_zero, map_add, MvPolynomial.map_X,
          MvPolynomial.map_X, map_add, substPartial_X, substPartial_X]
      · rw [cochainBracketSubst_succ]
        have hskip_lt : (skipTwo r s hrs j.castSucc).val < m' + 2 := by
          have h1 := (skipTwo_strictMono r s hrs) (Fin.castSucc_lt_last j)
          have h2 := (skipTwo r s hrs (Fin.last m')).isLt
          exact lt_of_lt_of_le h1 (Nat.le_of_lt_succ h2)
        let w₀ : Fin (m' + 2) := ⟨(skipTwo r s hrs j.castSucc).val, hskip_lt⟩
        have hw₀ : w₀.castSucc = skipTwo r s hrs j.castSucc := by ext; rfl
        rw [← hw₀, cochainSpectralCoord_castSucc, polySubstAlg_X, phiSubst, substPartial_X, hw₀,
          polySubstAlg_X, Fin.castSucc_succ, Fin.cases_succ, MvPolynomial.map_X, substPartial_X]
  rw [extendMvPoly_lTensor, hcomp_tail]

/-- Lemma 3.12 (`\label{diagram}`, raw formula): $\delta(\Phi(\gamma)) = \Phi(d(\gamma))$ for
every $\gamma \in C^{m+1}_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M))$. -/
theorem leftSymmCoboundaryFun_cochainPhi [Module.Finite K[X] A] (m : ℕ)
    (γ : LieConformalCochain K (SubAdjacentLie A) (ConformalLinearMap K A M) m)
    (a : Fin (m + 3) → A) :
    leftSymmCoboundaryFun K A M (m + 1) (cochainPhi K A M m γ) a =
      cochainPhi K A M (m + 1)
        (lieCoboundary K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ) a := by
  let p : MvPolynomial (Fin (m + 2)) K[X] := ∑ j : Fin (m + 2), MvPolynomial.X j
  let b : A := a (Fin.last (m + 2))
  let u : Fin (m + 2) → SubAdjacentLie A := fun j ↦ (SubAdjacentLie.equiv K A).symm (a j.castSucc)
  have hphi_rhs :
      cochainPhi K A M (m + 1)
          (lieCoboundary K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ) a =
        (∑ i : Fin (m + 2),
          evalMapAt K M (Fin (m + 2)) p (chomEvalAt K M b)
            (polySubst K (ConformalLinearMap K A M) (phiSubst K (m + 1))
              (lieFaceTerm K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ u i))) +
        ∑ q : OrdPair (m + 2),
          evalMapAt K M (Fin (m + 2)) p (chomEvalAt K M b)
            (polySubst K (ConformalLinearMap K A M) (phiSubst K (m + 1))
              (lieBracketTerm K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ u
                q.1.1 q.1.2 q.2)) := by
    simp only [cochainPhi_apply, cochainPhiFun_def, lieCoboundary_apply, lieCoboundaryFun_def,
      map_add, map_sum]
    rfl
  rw [hphi_rhs, leftSymmCoboundaryFun]
  have hface : ∀ i : Fin (m + 2),
      evalMapAt K M (Fin (m + 2)) p (chomEvalAt K M b)
          (polySubst K (ConformalLinearMap K A M) (phiSubst K (m + 1))
            (lieFaceTerm K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ u i)) =
        leftSymmFaceLeftTerm K A M (m + 1) (cochainPhi K A M m γ) a i +
          leftSymmFaceRightTerm K A M (m + 1) (cochainPhi K A M m γ) a i -
          leftSymmLastProdTerm K A M (m + 1) (cochainPhi K A M m γ) a i :=
    leftSymmCoboundaryFun_cochainPhi_face K A M m γ a
  have hbr : ∀ q : OrdPair (m + 2),
      evalMapAt K M (Fin (m + 2)) p (chomEvalAt K M b)
          (polySubst K (ConformalLinearMap K A M) (phiSubst K (m + 1))
            (lieBracketTerm K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ u
              q.1.1 q.1.2 q.2)) =
        leftSymmBracketTerm K A M m (cochainPhi K A M m γ) a q.1.1 q.1.2 q.2 :=
    leftSymmCoboundaryFun_cochainPhi_bracket K A M m γ a
  simp_rw [hface]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, leftSymmBracketSum]
  simp_rw [hbr]

/-- The left-symmetric conformal coboundary operator
$\delta : C^n(A, M) \to C^{n+1}(A, M)$ (`main.tex:351-360`) for every $n = m + 1 \ge 1$ on any
finite $K[\partial]$-module $A$. -/
def leftSymmCoboundary [Module.Finite K[X] A] (m : ℕ) :
    LeftSymmCochain K A M m →ₗ[K] LeftSymmCochain K A M (m + 1) where
  toFun η :=
    match m, η with
    | 0, η => (leftSymmCochainTwoEquiv K A M).symm
        (leftSymmModuleCoboundaryOne (leftSymmCochainOneEquiv K A M η))
    | m' + 1, η =>
      let γ := (cochainPhiEquiv K A M m').symm η
      cochainPhi K A M (m' + 1)
        (lieCoboundaryLinearMap K (SubAdjacentLie A) (ConformalLinearMap K A M) m' γ)
  map_add' η₁ η₂ := by
    cases m with
    | zero =>
      dsimp only
      apply LeftSymmCochain.ext; intro a
      rw [← leftSymmCoboundaryFun_zero_eq_twoEquiv, LeftSymmCochain.add_apply,
        ← leftSymmCoboundaryFun_zero_eq_twoEquiv, ← leftSymmCoboundaryFun_zero_eq_twoEquiv,
        leftSymmCoboundaryFun_add]
    | succ m' => simp only [map_add]
  map_smul' c η := by
    cases m with
    | zero =>
      dsimp only [RingHom.id_apply]
      apply LeftSymmCochain.ext; intro a
      rw [← leftSymmCoboundaryFun_zero_eq_twoEquiv, LeftSymmCochain.smul_apply,
        ← leftSymmCoboundaryFun_zero_eq_twoEquiv, leftSymmCoboundaryFun_smul]
    | succ m' => simp only [RingHom.id_apply, map_smul]

@[simp]
theorem leftSymmCoboundary_apply [Module.Finite K[X] A] (m : ℕ)
    (η : LeftSymmCochain K A M m) (a : Fin (m + 2) → A) :
    leftSymmCoboundary K A M m η a = leftSymmCoboundaryFun K A M m η a := by
  cases m with
  | zero => exact (leftSymmCoboundaryFun_zero_eq_twoEquiv η a).symm
  | succ m' =>
    have hlin : lieCoboundaryLinearMap K (SubAdjacentLie A) (ConformalLinearMap K A M) m'
          ((cochainPhiEquiv K A M m').symm η) =
        lieCoboundary K (SubAdjacentLie A) (ConformalLinearMap K A M) m'
          ((cochainPhiEquiv K A M m').symm η) :=
      LieConformalCochain.ext (lieCoboundaryLinearMap_apply K (SubAdjacentLie A)
        (ConformalLinearMap K A M) m' _)
    change cochainPhi K A M (m' + 1)
        (lieCoboundaryLinearMap K (SubAdjacentLie A) (ConformalLinearMap K A M) m'
          ((cochainPhiEquiv K A M m').symm η)) a = _
    rw [hlin, ← leftSymmCoboundaryFun_cochainPhi, cochainPhi_cochainPhiEquiv_symm]

@[simp]
theorem leftSymmCoboundary_zero [Module.Finite K[X] A] (η : LeftSymmCochain K A M 0) :
    leftSymmCoboundary K A M 0 η =
      (leftSymmCochainTwoEquiv K A M).symm
        (leftSymmModuleCoboundaryOne (leftSymmCochainOneEquiv K A M η)) := by
  rfl

/-- **Lemma 3.12** (`\label{diagram}`, `main.tex:371-427`): the commutative square
$\delta \circ \Phi = \Phi \circ d$ between the Lie conformal complex of $g(A)$ with coefficients
in $\mathrm{CHom}(A, M)$ and the left-symmetric conformal complex of $A$ with coefficients in $M$.
-/
theorem leftSymmCoboundary_cochainPhi [Module.Finite K[X] A] (m : ℕ)
    (γ : LieConformalCochain K (SubAdjacentLie A) (ConformalLinearMap K A M) m) :
    leftSymmCoboundary K A M (m + 1) (cochainPhi K A M m γ) =
      cochainPhi K A M (m + 1)
        (lieCoboundary K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ) := by
  apply LeftSymmCochain.ext
  intro a
  rw [leftSymmCoboundary_apply]
  exact leftSymmCoboundaryFun_cochainPhi K A M m γ a

end DiagramLemma312

end Papers.arxiv_2210_00466
