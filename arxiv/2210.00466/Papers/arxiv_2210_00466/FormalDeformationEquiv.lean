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

public import Papers.arxiv_2210_00466.FormalPowerSeries

/-!
# Formal 1-Parameter Deformations, Sub-Adjacent Lie Deformations, and Equivalence

This module formalizes Definitions 5.1–5.2, Proposition 5.3, Definition 5.4, and Theorem 5.5
(`main.tex:637`) of Zhao and Hou (*The cohomology of left-symmetric conformal algebra and its
applications*, `arXiv:2210.00466`, lines 586–652), under standard Lean axioms:

1. **Formal $1$-parameter deformations (Definitions 5.1–5.2)**: `thetaZero`, `IsFormalDeformation`
   (Eq. (16), `main.tex:599`), `isFormalDeformation_iff`, `isFormalDeformation_iff_formalSpace`,
   `lieBracketZero`, `IsLieFormalDeformation`, and `isLieFormalDeformation_iff_formalSpace`.
2. **Sub-adjacent Lie deformation (Proposition 5.3)**: `lieJacobiCross_toLieTwoCochain` and
   `IsFormalDeformation.toSubAdjacentLie`.
3. **Equivalence of formal deformations and second cohomology (Definition 5.4, Theorem 5.5)**:
   `trivialFormalDeform`, `isFormalDeformation_trivial`, `IsFormalDeformationHom`
   (Eq. (17), `main.tex:633`), `AreEquivalentFormalDeformations`, `IsTrivialFormalDeformation`,
   `IsFormalDeformation.of_hom`,
   `isTwoCocycle_one_of_isFormalDeformation` (Eq. (18), `main.tex:643`),
   `isFormalDeformationHom_one_sub_eq_coboundary`,
   `equivalent_formalDeformations_sub_one_eq_coboundary`, and
   `equivalent_formalDeformations_cohomologyClass_eq` (`main.tex:637`).
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section LocalAntidiag

private lemma sum_antidiagonal_assoc' {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → ℕ → M) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1, F q.1 q.2 p.2 =
      ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2, F p.1 q.1 q.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun y ↦ ⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩)
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨⟨ij, k⟩, ⟨i, j⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨⟨i, jk⟩, ⟨j, k⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨⟨ij, k⟩, ⟨i, j⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
    exact Sigma.ext (Prod.ext hx.2 rfl) (heq_of_eq rfl)
  · rintro ⟨⟨i, jk⟩, ⟨j, k⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
    exact Sigma.ext (Prod.ext rfl hy.2) (heq_of_eq rfl)

private lemma sum_antidiagonal_swap' {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → M) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, F p.1 p.2 = ∑ p ∈ Finset.antidiagonal n, F p.2 p.1 :=
  Finset.sum_equiv (Equiv.prodComm ℕ ℕ)
    (fun p ↦ by simp [Finset.mem_antidiagonal, add_comm]) (fun _ _ ↦ rfl)

private lemma sum_antidiagonal_2_2' {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → ℕ → ℕ → M) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n,
        ∑ a ∈ Finset.antidiagonal p.1, ∑ b ∈ Finset.antidiagonal p.2, F a.1 a.2 b.1 b.2 =
      ∑ u ∈ Finset.antidiagonal n,
        ∑ v ∈ Finset.antidiagonal u.1, ∑ w ∈ Finset.antidiagonal u.2, F v.1 w.1 v.2 w.2 := by
  rw [sum_antidiagonal_assoc' (fun i j z ↦ ∑ b ∈ Finset.antidiagonal z, F i j b.1 b.2)]
  have hmid : ∀ (i s : ℕ),
      ∑ q ∈ Finset.antidiagonal s, ∑ b ∈ Finset.antidiagonal q.2, F i q.1 b.1 b.2 =
        ∑ q ∈ Finset.antidiagonal s, ∑ b ∈ Finset.antidiagonal q.2, F i b.1 q.1 b.2 := by
    intro i s
    rw [← sum_antidiagonal_assoc' (fun x y z ↦ F i x y z)]
    trans ∑ p ∈ Finset.antidiagonal s, ∑ q ∈ Finset.antidiagonal p.1, F i q.2 q.1 p.2
    · refine Finset.sum_congr rfl fun p _ ↦ sum_antidiagonal_swap' (fun x y ↦ F i x y p.2) p.1
    · exact sum_antidiagonal_assoc' (fun x y z ↦ F i y x z) s
  rw [Finset.sum_congr rfl fun p _ ↦ hmid p.1 p.2]
  exact (sum_antidiagonal_assoc'
    (fun i j z ↦ ∑ w ∈ Finset.antidiagonal z, F i w.1 j w.2) n).symm

private lemma sum_antidiag3_rot {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → ℕ → ℕ → M) (n : ℕ) :
    ∑ w ∈ Finset.antidiagonal n, ∑ α ∈ Finset.antidiagonal w.1, ∑ β ∈ Finset.antidiagonal α.2,
        F α.1 β.1 w.2 β.2 =
      ∑ w ∈ Finset.antidiagonal n, ∑ α ∈ Finset.antidiagonal w.2, ∑ β ∈ Finset.antidiagonal α.2,
        F α.1 β.1 β.2 w.1 := by
  have h1 :
      ∑ w ∈ Finset.antidiagonal n, ∑ α ∈ Finset.antidiagonal w.1, ∑ β ∈ Finset.antidiagonal α.2,
          F α.1 β.1 w.2 β.2 =
        ∑ w ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal w.1, ∑ r ∈ Finset.antidiagonal q.2,
          F r.1 r.2 w.2 q.1 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← sum_antidiagonal_assoc' (fun α₁ β₁ β₂ ↦ F α₁ β₁ w.2 β₂) w.1]
    exact sum_antidiagonal_swap' (fun q₁ q₂ ↦ ∑ r ∈ Finset.antidiagonal q₁, F r.1 r.2 w.2 q₂) w.1
  rw [h1, sum_antidiagonal_assoc' (fun q₁ q₂ w₂ ↦
    ∑ r ∈ Finset.antidiagonal q₂, F r.1 r.2 w₂ q₁) n]
  exact Finset.sum_congr rfl fun w _ ↦
    sum_antidiagonal_assoc' (fun r₁ r₂ α₂ ↦ F r₁ r₂ α₂ w.1) w.2

end LocalAntidiag

section FormalDeformationDefs

section LeftSymmDef

variable (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
  [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A]

/-- The undeformed $\lambda$-product $\theta_0(a, b) = a_\lambda b$ as a conformal $2$-cochain
in $C^2(A, A)$. -/
@[expose] def thetaZero : LeftSymmTwoCochain K A A where
  toBilin := LeftSymmetricConformalAlgebra.lprod (K := K)
  map_partial_left' := LeftSymmetricConformalAlgebra.lprod_partial_left
  map_partial_right' := LeftSymmetricConformalAlgebra.lprod_partial_right

variable {K A}

@[simp]
theorem thetaZero_apply (a b : A) :
    thetaZero K A a b = LeftSymmetricConformalAlgebra.lprod (K := K) a b := rfl

@[simp]
theorem thetaZero_toBilin :
    (thetaZero K A).toBilin = LeftSymmetricConformalAlgebra.lprod (K := K) := rfl

/-- Definition 5.1: a formal $1$-parameter deformation of a left-symmetric conformal algebra $A$
is a formal power series $\theta_t = \sum_{i \ge 0} \theta_i t^i$ with $\theta_i \in C^2(A, A)$,
$\theta_0 = \theta$, satisfying the degree-$n$ associator symmetry Eq. (16) for all
$n \ge 0$. -/
@[expose] def IsFormalDeformation (θ : ℕ → LeftSymmTwoCochain K A A) : Prop :=
  θ 0 = thetaZero K A ∧
    ∀ (n : ℕ) (a b c : A),
      ∑ p ∈ Finset.antidiagonal n,
        leftSymmAssocCross (θ p.1).toBilin (θ p.2).toBilin a b c = 0

/-- Equivalence of `IsFormalDeformation` with the verbatim equation Eq. (16) of
Zhao–Hou (`main.tex:600`). -/
theorem isFormalDeformation_iff (θ : ℕ → LeftSymmTwoCochain K A A) :
    IsFormalDeformation θ ↔
      θ 0 = thetaZero K A ∧
        ∀ (n : ℕ) (a b c : A),
          ∑ p ∈ Finset.antidiagonal n,
            (evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
                ((θ p.1).toBilin.flip c)
                (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (θ p.2 a b)) -
              evalMapAt K A (Fin 2) (MvPolynomial.X 0) (θ p.1 a)
                (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (θ p.2 b c))) =
            ∑ p ∈ Finset.antidiagonal n,
              (evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
                  ((θ p.1).toBilin.flip c)
                  (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (θ p.2 b a)) -
                evalMapAt K A (Fin 2) (MvPolynomial.X 1) (θ p.1 b)
                  (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (θ p.2 a c))) := by
  simp only [IsFormalDeformation, leftSymmAssocCross_def, LeftSymmTwoCochain.toBilin_apply,
    Finset.sum_sub_distrib, sub_eq_zero]
  rfl

/-- Equivalence of `IsFormalDeformation` with the formal conformal left-symmetry identity
on `FormalDeformSpace K A` (`A[[t]]`). -/
theorem isFormalDeformation_iff_formalSpace (θ : ℕ → LeftSymmTwoCochain K A A) :
    IsFormalDeformation θ ↔
      θ 0 = thetaZero K A ∧
        ∀ x y z : FormalDeformSpace K A,
          formalAssocCross (fun n ↦ (θ n).toBilin) (fun n ↦ (θ n).toBilin) x y z = 0 := by
  refine ⟨fun ⟨h0, hassoc⟩ ↦ ⟨h0, fun x y z ↦ FormalDeformSpace.ext_coeff fun n ↦ ?_⟩,
    fun ⟨h0, hform⟩ ↦ ⟨h0, fun n a b c ↦ ?_⟩⟩
  · rw [coeffSeries_formalAssocCross, map_zero]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun rk _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun xy _ ↦ hassoc u.1 _ _ _
  · have hn := congrArg (FormalDeformSpace.coeffSeries K (MvPolynomial (Fin 2) K ⊗[K] A) n)
      (hform (FormalDeformSpace.constSeries K A a) (FormalDeformSpace.constSeries K A b)
        (FormalDeformSpace.constSeries K A c))
    rw [coeffSeries_formalAssocCross, map_zero] at hn
    have had0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
    rw [Finset.sum_eq_single (n, 0)] at hn
    · simp only [had0, Finset.sum_singleton, FormalDeformSpace.coeffSeries_constSeries,
        ↓reduceIte] at hn
      exact hn
    · rintro ⟨u₁, u₂⟩ hu hne
      rw [Finset.mem_antidiagonal] at hu
      have hu2 : u₂ ≠ 0 := fun h ↦ hne (Prod.ext (by omega) h)
      refine Finset.sum_eq_zero fun ij _ ↦ Finset.sum_eq_zero fun rk hrk ↦
        Finset.sum_eq_zero fun xy hxy ↦ ?_
      rw [Finset.mem_antidiagonal] at hrk hxy
      rcases (by omega : rk.2 ≠ 0 ∨ xy.1 ≠ 0 ∨ xy.2 ≠ 0) with h | h | h <;>
        simp [FormalDeformSpace.coeffSeries_constSeries, h, leftSymmAssocCross_def,
          evalMapAt_zero_left]
    · simp [Finset.mem_antidiagonal]

end LeftSymmDef

section LieDef

variable (K R : Type*) [CommRing K] [AddCommGroup R] [Module K R]
  [Module K[X] R] [IsScalarTower K K[X] R] [LieConformalAlgebra K R]

/-- The undeformed Lie conformal $\lambda$-bracket as a $2$-cochain in
$C^2_{\mathrm{Lie}}(R, R)$. -/
def lieBracketZero : LieTwoCochain K R R where
  toBilin := LieConformalAlgebra.bracket (K := K)
  map_partial_left' := LieConformalAlgebra.bracket_partial_left
  map_partial_right' := LieConformalAlgebra.bracket_partial_right
  map_skew' := LieConformalAlgebra.bracket_skew

variable {K R}

/-- Definition 5.2: a formal $1$-parameter deformation of a Lie conformal algebra $R$ is a
series $\theta_t = \sum_{i \ge 0} \theta_i t^i$ with $\theta_i \in C^2_{\mathrm{Lie}}(R, R)$,
$\theta_0 = [\cdot_\lambda \cdot]$, satisfying the degree-$n$ formal Jacobi identity. -/
@[expose] def IsLieFormalDeformation (θ : ℕ → LieTwoCochain K R R) : Prop :=
  θ 0 = lieBracketZero K R ∧
    ∀ (n : ℕ) (a b c : R),
      ∑ p ∈ Finset.antidiagonal n,
        lieJacobiCross (θ p.1).toBilin (θ p.2).toBilin a b c = 0

/-- Equivalence of `IsLieFormalDeformation` with the formal Jacobi identity on
`FormalDeformSpace K R` (`R[[t]]`). -/
theorem isLieFormalDeformation_iff_formalSpace (θ : ℕ → LieTwoCochain K R R) :
    IsLieFormalDeformation θ ↔
      θ 0 = lieBracketZero K R ∧
        ∀ x y z : FormalDeformSpace K R,
          formalJacobiCross (fun n ↦ (θ n).toBilin) (fun n ↦ (θ n).toBilin) x y z = 0 := by
  refine ⟨fun ⟨h0, hjac⟩ ↦ ⟨h0, fun x y z ↦ FormalDeformSpace.ext_coeff fun n ↦ ?_⟩,
    fun ⟨h0, hform⟩ ↦ ⟨h0, fun n a b c ↦ ?_⟩⟩
  · rw [coeffSeries_formalJacobiCross, map_zero]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun rk _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun xy _ ↦ hjac u.1 _ _ _
  · have hn := congrArg (FormalDeformSpace.coeffSeries K (MvPolynomial (Fin 2) K ⊗[K] R) n)
      (hform (FormalDeformSpace.constSeries K R a) (FormalDeformSpace.constSeries K R b)
        (FormalDeformSpace.constSeries K R c))
    rw [coeffSeries_formalJacobiCross, map_zero] at hn
    have had0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
    rw [Finset.sum_eq_single (n, 0)] at hn
    · simp only [had0, Finset.sum_singleton, FormalDeformSpace.coeffSeries_constSeries,
        ↓reduceIte] at hn
      exact hn
    · rintro ⟨u₁, u₂⟩ hu hne
      rw [Finset.mem_antidiagonal] at hu
      have hu2 : u₂ ≠ 0 := fun h ↦ hne (Prod.ext (by omega) h)
      refine Finset.sum_eq_zero fun ij _ ↦ Finset.sum_eq_zero fun rk hrk ↦
        Finset.sum_eq_zero fun xy hxy ↦ ?_
      rw [Finset.mem_antidiagonal] at hrk hxy
      rcases (by omega : rk.2 ≠ 0 ∨ xy.1 ≠ 0 ∨ xy.2 ≠ 0) with h | h | h <;>
        simp [FormalDeformSpace.coeffSeries_constSeries, h, lieJacobiCross_def,
          evalMapAt_zero_left]
    · simp [Finset.mem_antidiagonal]

end LieDef

end FormalDeformationDefs

section SubAdjacentDeformation

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
  [Module K[X] A] [IsScalarTower K K[X] A]

private lemma twoCochain_flip_anticonformal (ω : LeftSymmTwoCochain K A A) (z : A) :
    ∀ x : A, ω.toBilin.flip z ((Polynomial.X : K[X]) • x) =
      -((Polynomial.X : K[X]) • ω.toBilin.flip z x) :=
  fun x ↦ ω.map_partial_left x z

private lemma twoCochain_conformal (ω : LeftSymmTwoCochain K A A) (z : A) :
    ∀ x : A, ω.toBilin z ((Polynomial.X : K[X]) • x) = shiftMul K A (ω.toBilin z x) :=
  fun x ↦ ω.map_partial_right z x

private lemma evalMapAt_skewCochain_expand (B : LeftSymmTwoCochain K A A)
    (p : MvPolynomial (Fin 2) K[X]) (x : A) (P Q : PolynomialModule K A)
    (q : MvPolynomial (Fin 2) K[X]) :
    evalMapAt K A (Fin 2) p
        (B.toBilin x - (substNegShift K A).comp (B.toBilin.flip x))
        (evalOnePolyAt K A (Fin 2) q (P - substNegShift K A Q)) =
      evalMapAt K A (Fin 2) p (B.toBilin x) (evalOnePolyAt K A (Fin 2) q P) -
        evalMapAt K A (Fin 2) p (B.toBilin x)
          (evalOnePolyAt K A (Fin 2) (-MvPolynomial.C Polynomial.X - q) Q) -
        evalMapAt K A (Fin 2) (-MvPolynomial.C Polynomial.X - p) (B.toBilin.flip x)
          (evalOnePolyAt K A (Fin 2) q P) +
        evalMapAt K A (Fin 2) (-MvPolynomial.C Polynomial.X - p) (B.toBilin.flip x)
          (evalOnePolyAt K A (Fin 2) (-MvPolynomial.C Polynomial.X - q) Q) := by
  rw [evalMapAt_sub_left, evalMapAt_substNegShift]
  simp only [map_sub, evalOnePolyAt_substNegShift]
  abel

private lemma evalMapAt_skewCochain_flip_expand (B : LeftSymmTwoCochain K A A)
    (p : MvPolynomial (Fin 2) K[X]) (z : A) (P Q : PolynomialModule K A)
    (q : MvPolynomial (Fin 2) K[X]) :
    evalMapAt K A (Fin 2) p
        (B.toBilin.flip z - (substNegShift K A).comp (B.toBilin z))
        (evalOnePolyAt K A (Fin 2) q (P - substNegShift K A Q)) =
      evalMapAt K A (Fin 2) p (B.toBilin.flip z) (evalOnePolyAt K A (Fin 2) q P) -
        evalMapAt K A (Fin 2) p (B.toBilin.flip z)
          (evalOnePolyAt K A (Fin 2) (-MvPolynomial.C Polynomial.X - q) Q) -
        evalMapAt K A (Fin 2) (-MvPolynomial.C Polynomial.X - p) (B.toBilin z)
          (evalOnePolyAt K A (Fin 2) q P) +
        evalMapAt K A (Fin 2) (-MvPolynomial.C Polynomial.X - p) (B.toBilin z)
          (evalOnePolyAt K A (Fin 2) (-MvPolynomial.C Polynomial.X - q) Q) := by
  rw [evalMapAt_sub_left, evalMapAt_substNegShift]
  simp only [map_sub, evalOnePolyAt_substNegShift]
  abel

/-- Term-by-term identity expressing the cross-Jacobi expression of skew-symmetrized
$2$-cochains `B₁.toLieTwoCochain` and `B₂.toLieTwoCochain` as a linear combination of
cross-associators `leftSymmAssocCross B₁.toBilin B₂.toBilin`. -/
theorem lieJacobiCross_toLieTwoCochain (B₁ B₂ : LeftSymmTwoCochain K A A)
    (a b c : SubAdjacentLie A) :
    lieJacobiCross B₁.toLieTwoCochain.toBilin B₂.toLieTwoCochain.toBilin a b c =
      LinearMap.lTensor (MvPolynomial (Fin 2) K)
        (((SubAdjacentLie.equiv K A).symm.toLinearMap).restrictScalars K)
        (-leftSymmAssocCross B₁.toBilin B₂.toBilin a.val b.val c.val +
          polySubst K A
            (fun i ↦ if i = 0 then MvPolynomial.X 0 else
              -MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1)
            (leftSymmAssocCross B₁.toBilin B₂.toBilin a.val c.val b.val) -
          polySubst K A
            (fun i ↦ if i = 0 then MvPolynomial.X 1 else
              -MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1)
            (leftSymmAssocCross B₁.toBilin B₂.toBilin b.val c.val a.val)) := by
  let e : A →ₗ[K[X]] SubAdjacentLie A := (SubAdjacentLie.equiv K A).symm.toLinearMap
  let hM : A →ₗ[K] SubAdjacentLie A := e.restrictScalars K
  let x0 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 1
  let dX : MvPolynomial (Fin 2) K[X] := MvPolynomial.C Polynomial.X
  let sk₁ : A →ₗ[K] A →ₗ[K] PolynomialModule K A :=
    { toFun := fun x ↦ B₁.toBilin x - (substNegShift K A).comp (B₁.toBilin.flip x)
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp [map_add]; abel
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        simp only [RingHom.id_apply, map_smul, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.smul_apply, smul_sub] }
  let sk₂ : A →ₗ[K] A →ₗ[K] PolynomialModule K A :=
    { toFun := fun x ↦ B₂.toBilin x - (substNegShift K A).comp (B₂.toBilin.flip x)
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp [map_add]; abel
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        simp only [RingHom.id_apply, map_smul, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.smul_apply, smul_sub] }
  have hF1 : ∀ (x : SubAdjacentLie A) (y : A),
      PolynomialModule.map K hM (sk₁ x.val y) =
        B₁.toLieTwoCochain.toBilin x (e y) := fun _ _ ↦ rfl
  have hFflip : ∀ (z : SubAdjacentLie A) (y : A),
      PolynomialModule.map K hM (sk₁.flip z.val y) =
        B₁.toLieTwoCochain.toBilin.flip z (e y) := fun _ _ ↦ rfl
  have hB2 : ∀ x y : SubAdjacentLie A,
      B₂.toLieTwoCochain.toBilin x y = PolynomialModule.map K hM (sk₂ x.val y.val) :=
    fun _ _ ↦ rfl
  have hlt : LinearMap.lTensor (MvPolynomial (Fin 2) K) hM
      (lieJacobiCross sk₁ sk₂ a.val b.val c.val) =
      lieJacobiCross B₁.toLieTwoCochain.toBilin B₂.toLieTwoCochain.toBilin a b c := by
    rw [lieJacobiCross_def, lieJacobiCross_def, map_sub, map_add, hB2 b c, hB2 a b, hB2 a c,
      evalMapAt_lTensor K hM e _ _ _ (hF1 a) _, evalOnePolyAt_map K A (Fin 2) e,
      evalMapAt_lTensor K hM e _ _ _ (hFflip c) _, evalOnePolyAt_map K A (Fin 2) e,
      evalMapAt_lTensor K hM e _ _ _ (hF1 b) _, evalOnePolyAt_map K A (Fin 2) e]
  rw [← hlt]
  congr 1
  have hl := evalMapAt_skewCochain_expand B₁ x0 a.val (B₂ b.val c.val) (B₂ c.val b.val) x1
  have hr1 := evalMapAt_skewCochain_flip_expand B₁ (x0 + x1) c.val
    (B₂ a.val b.val) (B₂ b.val a.val) x0
  have hr2 := evalMapAt_skewCochain_expand B₁ x1 b.val (B₂ a.val c.val) (B₂ c.val a.val) x0
  have hflip1 :
      evalMapAt K A (Fin 2) (x0 + x1) (B₁.toBilin.flip c.val)
          (evalOnePolyAt K A (Fin 2) (-dX - x0) (B₂ b.val a.val)) =
        evalMapAt K A (Fin 2) (x0 + x1) (B₁.toBilin.flip c.val)
          (evalOnePolyAt K A (Fin 2) x1 (B₂ b.val a.val)) := by
    have hid := polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K MvPolynomial.X
      (x0 + x1) (-dX - x0) (x0 + x1) x1 (B₁.toBilin.flip c.val)
      (twoCochain_flip_anticonformal B₁ c.val) (by simp [x0, x1])
      (by
        dsimp only [x0, x1, dX]
        simp only [map_sub, map_neg, substPartial_C, substPartial_X, Polynomial.aeval_X,
          polySubstAlg_X, map_add]
        ring)
      (B₂ b.val a.val)
    simpa only [polySubst_X] using hid
  have hflip3 :
      evalMapAt K A (Fin 2) (-dX - x0 - x1) (B₁.toBilin c.val)
          (evalOnePolyAt K A (Fin 2) (-dX - x0) (B₂ b.val a.val)) =
        evalMapAt K A (Fin 2) (-dX - x0 - x1) (B₁.toBilin c.val)
          (evalOnePolyAt K A (Fin 2) x1 (B₂ b.val a.val)) := by
    have hid := polySubst_evalMapAt_evalOnePolyAt_conformal_eq K MvPolynomial.X
      (-dX - x0 - x1) (-dX - x0) (-dX - x0 - x1) x1 (B₁.toBilin c.val)
      (twoCochain_conformal B₁ c.val) (by simp [x0, x1, dX])
      (by
        dsimp only [x0, x1, dX]
        simp only [map_sub, map_neg, substPartial_C, substPartial_X, Polynomial.aeval_X,
          polySubstAlg_X, map_add]
        ring)
      (B₂ b.val a.val)
    simpa only [polySubst_X] using hid
  let g1 : Fin 2 → MvPolynomial (Fin 2) K[X] :=
    fun i ↦ if i = 0 then MvPolynomial.X 0 else
      -MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1
  have hg1_0 : polySubstAlg K g1 (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [g1]
  have hg1_1 : polySubstAlg K g1 (MvPolynomial.X 1) =
      -MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1 := by simp [g1]
  have hg1_assoc : polySubst K A g1 (leftSymmAssocCross B₁.toBilin B₂.toBilin a.val c.val b.val) =
      evalMapAt K A (Fin 2) (-dX - x1) (B₁.toBilin.flip b.val)
          (evalOnePolyAt K A (Fin 2) x0 (B₂ a.val c.val)) -
        evalMapAt K A (Fin 2) x0 (B₁.toBilin a.val)
          (evalOnePolyAt K A (Fin 2) (-dX - x1) (B₂ c.val b.val)) -
        (evalMapAt K A (Fin 2) (-dX - x1) (B₁.toBilin.flip b.val)
          (evalOnePolyAt K A (Fin 2) (-dX - x0) (B₂ c.val a.val)) -
        evalMapAt K A (Fin 2) (-dX - x0 - x1) (B₁.toBilin c.val)
          (evalOnePolyAt K A (Fin 2) x0 (B₂ a.val b.val))) := by
    rw [leftSymmAssocCross_def]
    change polySubst K A g1
        (evalMapAt K A (Fin 2) (x0 + x1) (B₁.toBilin.flip b.val)
            (evalOnePolyAt K A (Fin 2) x0 (B₂ a.val c.val)) -
          evalMapAt K A (Fin 2) x0 (B₁.toBilin a.val)
            (evalOnePolyAt K A (Fin 2) x1 (B₂ c.val b.val)) -
          (evalMapAt K A (Fin 2) (x0 + x1) (B₁.toBilin.flip b.val)
            (evalOnePolyAt K A (Fin 2) x1 (B₂ c.val a.val)) -
          evalMapAt K A (Fin 2) x1 (B₁.toBilin c.val)
            (evalOnePolyAt K A (Fin 2) x0 (B₂ a.val b.val)))) = _
    have h1 := polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K g1 (x0 + x1) x0
      (-dX - x1) x0 (B₁.toBilin.flip b.val) (twoCochain_flip_anticonformal B₁ b.val)
      (by dsimp only [x0, x1, dX]; rw [map_add, hg1_0, hg1_1]; ring) (by simp [x0, g1])
      (B₂ a.val c.val)
    have h2 := polySubst_evalMapAt_evalOnePolyAt_conformal_eq K g1 x0 x1
      x0 (-dX - x1) (B₁.toBilin a.val) (twoCochain_conformal B₁ a.val) hg1_0
      (by
        dsimp only [x0, x1, dX]
        simp only [map_sub, map_neg, substPartial_C, substPartial_X, Polynomial.aeval_X, hg1_1]
        ring)
      (B₂ c.val b.val)
    have h3 := polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K g1 (x0 + x1) x1
      (-dX - x1) (-dX - x0) (B₁.toBilin.flip b.val) (twoCochain_flip_anticonformal B₁ b.val)
      (by dsimp only [x0, x1, dX]; rw [map_add, hg1_0, hg1_1]; ring)
      (by
        dsimp only [x0, x1, dX]
        simp only [map_sub, map_neg, substPartial_C, substPartial_X, Polynomial.aeval_X, hg1_1]
        ring)
      (B₂ c.val a.val)
    have h4 := polySubst_evalMapAt_evalOnePolyAt_conformal_eq K g1 x1 x0
      (-dX - x0 - x1) x0 (B₁.toBilin c.val) (twoCochain_conformal B₁ c.val) hg1_1
      (by simp [x0, g1]) (B₂ a.val b.val)
    simp only [map_sub, h1, h2, h3, h4]
  let g2 : Fin 2 → MvPolynomial (Fin 2) K[X] :=
    fun i ↦ if i = 0 then MvPolynomial.X 1 else
      -MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1
  have hg2_0 : polySubstAlg K g2 (MvPolynomial.X 0) = MvPolynomial.X 1 := by simp [g2]
  have hg2_1 : polySubstAlg K g2 (MvPolynomial.X 1) =
      -MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1 := by simp [g2]
  have hg2_assoc : polySubst K A g2 (leftSymmAssocCross B₁.toBilin B₂.toBilin b.val c.val a.val) =
      evalMapAt K A (Fin 2) (-dX - x0) (B₁.toBilin.flip a.val)
          (evalOnePolyAt K A (Fin 2) x1 (B₂ b.val c.val)) -
        evalMapAt K A (Fin 2) x1 (B₁.toBilin b.val)
          (evalOnePolyAt K A (Fin 2) (-dX - x0) (B₂ c.val a.val)) -
        (evalMapAt K A (Fin 2) (-dX - x0) (B₁.toBilin.flip a.val)
          (evalOnePolyAt K A (Fin 2) (-dX - x1) (B₂ c.val b.val)) -
        evalMapAt K A (Fin 2) (-dX - x0 - x1) (B₁.toBilin c.val)
          (evalOnePolyAt K A (Fin 2) x1 (B₂ b.val a.val))) := by
    rw [leftSymmAssocCross_def]
    change polySubst K A g2
        (evalMapAt K A (Fin 2) (x0 + x1) (B₁.toBilin.flip a.val)
            (evalOnePolyAt K A (Fin 2) x0 (B₂ b.val c.val)) -
          evalMapAt K A (Fin 2) x0 (B₁.toBilin b.val)
            (evalOnePolyAt K A (Fin 2) x1 (B₂ c.val a.val)) -
          (evalMapAt K A (Fin 2) (x0 + x1) (B₁.toBilin.flip a.val)
            (evalOnePolyAt K A (Fin 2) x1 (B₂ c.val b.val)) -
          evalMapAt K A (Fin 2) x1 (B₁.toBilin c.val)
            (evalOnePolyAt K A (Fin 2) x0 (B₂ b.val a.val)))) = _
    have h1 := polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K g2 (x0 + x1) x0
      (-dX - x0) x1 (B₁.toBilin.flip a.val) (twoCochain_flip_anticonformal B₁ a.val)
      (by dsimp only [x0, x1, dX]; rw [map_add, hg2_0, hg2_1]; ring) (by simp [x0, x1, g2])
      (B₂ b.val c.val)
    have h2 := polySubst_evalMapAt_evalOnePolyAt_conformal_eq K g2 x0 x1
      x1 (-dX - x0) (B₁.toBilin b.val) (twoCochain_conformal B₁ b.val) hg2_0
      (by
        dsimp only [x0, x1, dX]
        simp only [map_sub, map_neg, substPartial_C, substPartial_X, Polynomial.aeval_X, hg2_1]
        ring)
      (B₂ c.val a.val)
    have h3 := polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K g2 (x0 + x1) x1
      (-dX - x0) (-dX - x1) (B₁.toBilin.flip a.val) (twoCochain_flip_anticonformal B₁ a.val)
      (by dsimp only [x0, x1, dX]; rw [map_add, hg2_0, hg2_1]; ring)
      (by
        dsimp only [x0, x1, dX]
        simp only [map_sub, map_neg, substPartial_C, substPartial_X, Polynomial.aeval_X, hg2_1]
        ring)
      (B₂ c.val b.val)
    have h4 := polySubst_evalMapAt_evalOnePolyAt_conformal_eq K g2 x1 x0
      (-dX - x0 - x1) x1 (B₁.toBilin c.val) (twoCochain_conformal B₁ c.val) hg2_1
      (by simp [x0, x1, g2]) (B₂ b.val a.val)
    simp only [map_sub, h1, h2, h3, h4]
  change evalMapAt K A (Fin 2) x0 (sk₁ a.val) (evalOnePolyAt K A (Fin 2) x1 (sk₂ b.val c.val)) -
      (evalMapAt K A (Fin 2) (x0 + x1) (sk₁.flip c.val)
        (evalOnePolyAt K A (Fin 2) x0 (sk₂ a.val b.val)) +
      evalMapAt K A (Fin 2) x1 (sk₁ b.val) (evalOnePolyAt K A (Fin 2) x0 (sk₂ a.val c.val))) = _
  change evalMapAt K A (Fin 2) x0
        (B₁.toBilin a.val - (substNegShift K A).comp (B₁.toBilin.flip a.val))
        (evalOnePolyAt K A (Fin 2) x1 (B₂ b.val c.val - substNegShift K A (B₂ c.val b.val))) -
      (evalMapAt K A (Fin 2) (x0 + x1)
        (B₁.toBilin.flip c.val - (substNegShift K A).comp (B₁.toBilin c.val))
        (evalOnePolyAt K A (Fin 2) x0 (B₂ a.val b.val - substNegShift K A (B₂ b.val a.val))) +
      evalMapAt K A (Fin 2) x1
        (B₁.toBilin b.val - (substNegShift K A).comp (B₁.toBilin.flip b.val))
        (evalOnePolyAt K A (Fin 2) x0 (B₂ a.val c.val - substNegShift K A (B₂ c.val a.val)))) = _
  rw [hl, hr1, hr2, leftSymmAssocCross_def, hg1_assoc, hg2_assoc]
  have hnorm : -dX - (x0 + x1) = -dX - x0 - x1 := by ring
  dsimp only [x0, x1, dX, LeftSymmTwoCochain.toBilin_apply] at hflip1 hflip3 hnorm ⊢
  rw [hnorm, hflip1, hflip3]
  abel

/-- Proposition 5.3: if $\theta_t$ is a formal $1$-parameter deformation of a left-symmetric
conformal algebra $A$, then $\Theta_t = \sum_{n \ge 0} \tilde{\theta}_n t^n$ with
$\tilde{\theta}_n(a, b) = \theta_n(a, b) - \theta_n(-\partial - \lambda)(b, a)$ is a formal
$1$-parameter deformation of the sub-adjacent Lie conformal algebra $g(A)$ (`SubAdjacentLie A`). -/
theorem IsFormalDeformation.toSubAdjacentLie [LeftSymmetricConformalAlgebra K A]
    {θ : ℕ → LeftSymmTwoCochain K A A} (hθ : IsFormalDeformation θ) :
    IsLieFormalDeformation (fun n ↦ (θ n).toLieTwoCochain) := by
  refine ⟨?_, fun n a b c ↦ ?_⟩
  · refine LieTwoCochain.ext fun x y ↦ ?_
    dsimp only
    rw [hθ.1]
    rfl
  · simp_rw [lieJacobiCross_toLieTwoCochain, ← map_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, ← map_sum]
    rw [hθ.2 n a.val b.val c.val, hθ.2 n a.val c.val b.val, hθ.2 n b.val c.val a.val]
    simp

end SubAdjacentDeformation

section EquivalenceAndCohomology

/-- The trivial formal $1$-parameter deformation $\theta_0 + 0 \cdot t + 0 \cdot t^2 + \cdots$. -/
@[expose] def trivialFormalDeform (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A] :
    ℕ → LeftSymmTwoCochain K A A
  | 0 => thetaZero K A
  | _ + 1 => 0

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
  [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A]

@[simp]
theorem trivialFormalDeform_zero : trivialFormalDeform K A 0 = thetaZero K A := rfl

@[simp]
theorem trivialFormalDeform_succ (n : ℕ) : trivialFormalDeform K A (n + 1) = 0 := rfl

theorem isFormalDeformation_trivial :
    IsFormalDeformation (trivialFormalDeform K A) := by
  refine ⟨rfl, fun n a b c ↦ ?_⟩
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rcases p with ⟨i, j⟩
  cases i with
  | zero =>
    cases j with
    | zero =>
      exact sub_eq_zero.mpr (LeftSymmetricConformalAlgebra.lprod_assoc_symm a b c)
    | succ j =>
      change leftSymmAssocCross _ (0 : A →ₗ[K] A →ₗ[K] PolynomialModule K A) a b c = 0
      exact leftSymmAssocCross_zero_right _ a b c
  | succ i =>
    change leftSymmAssocCross (0 : A →ₗ[K] A →ₗ[K] PolynomialModule K A) _ a b c = 0
    exact leftSymmAssocCross_zero_left _ a b c

/-- Definition 5.4: a formal equivalence $\phi_t = \sum_{i \ge 0} \phi_i t^i$
($\phi_0 = \mathrm{id}$, $\phi_i \in \mathrm{CHom}(A, A)$) from $(A[[t]], \theta'_t)$ to
$(A[[t]], \theta_t)$, satisfying Eq. (17) (`main.tex:634`). -/
@[expose] def IsFormalDeformationHom (θ θ' : ℕ → LeftSymmTwoCochain K A A)
    (φ : ℕ → (A →ₗ[K[X]] A)) : Prop :=
  φ 0 = LinearMap.id ∧
    ∀ (n : ℕ) (a b : A),
      ∑ p ∈ Finset.antidiagonal n,
        PolynomialModule.map K ((φ p.1).restrictScalars K) (θ' p.2 a b) =
      ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
        θ p.1 (φ q.1 a) (φ q.2 b)

/-- Two formal $1$-parameter deformations $\theta_t$ and $\theta'_t$ are equivalent if there
exists a formal isomorphism $\phi_t$ from $(A[[t]], \theta'_t)$ to $(A[[t]], \theta_t)$. -/
@[expose] def AreEquivalentFormalDeformations (θ θ' : ℕ → LeftSymmTwoCochain K A A) : Prop :=
  ∃ φ : ℕ → (A →ₗ[K[X]] A), IsFormalDeformationHom θ θ' φ

/-- A formal $1$-parameter deformation $\theta_t$ is trivial if it is equivalent to the trivial
deformation $\theta_0$. -/
@[expose] def IsTrivialFormalDeformation (θ : ℕ → LeftSymmTwoCochain K A A) : Prop :=
  AreEquivalentFormalDeformations (trivialFormalDeform K A) θ

private lemma polyMap_zero_lin {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (Q : PolynomialModule K M) :
    PolynomialModule.map K (0 : M →ₗ[K] N) Q = 0 := by
  induction Q using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | single k m => simp

private lemma polyMap_comp_lin {M N P : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]
    (f : N →ₗ[K] P) (g : M →ₗ[K] N) (Q : PolynomialModule K M) :
    PolynomialModule.map K f (PolynomialModule.map K g Q) =
      PolynomialModule.map K (f.comp g) Q := by
  induction Q using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single k m => simp

private lemma polyMap_id_lin {M : Type*} [AddCommGroup M] [Module K M]
    (Q : PolynomialModule K M) :
    PolynomialModule.map K (LinearMap.id : M →ₗ[K] M) Q = Q := by
  induction Q using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single k m => simp

private lemma polyMap_sum_lin {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {ι : Type*} (s : Finset ι)
    (f : ι → M →ₗ[K] N) (Q : PolynomialModule K M) :
    PolynomialModule.map K (∑ i ∈ s, f i) Q = ∑ i ∈ s, PolynomialModule.map K (f i) Q := by
  induction Q using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq, Finset.sum_add_distrib]
  | single k m =>
    ext j
    simp [Finsupp.single_apply]

private lemma evalMapAt_sum_left {M : Type*} [AddCommGroup M] [Module K M]
    [Module K[X] M] [IsScalarTower K K[X] M] {ι : Type*} (s : Finset ι)
    (p : MvPolynomial (Fin 2) K[X]) (F : ι → M →ₗ[K] PolynomialModule K M)
    (v : MvPolynomial (Fin 2) K ⊗[K] M) :
    evalMapAt K M (Fin 2) p (∑ i ∈ s, F i) v =
      ∑ i ∈ s, evalMapAt K M (Fin 2) p (F i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalMapAt_zero_left]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, evalMapAt_add_left, ih, Finset.sum_insert ha]

private lemma formalEnd_left_cancel {M N : Type*} [AddCommGroup M] [Module K[X] M]
    [AddCommGroup N] (φ : ℕ → (M →ₗ[K[X]] M)) (h0 : φ 0 = LinearMap.id)
    (T : (M →ₗ[K[X]] M) → N → N) (hTid : ∀ y, T LinearMap.id y = y) (f g : ℕ → N)
    (hconv : ∀ n, ∑ p ∈ Finset.antidiagonal n, T (φ p.1) (f p.2) =
      ∑ p ∈ Finset.antidiagonal n, T (φ p.1) (g p.2)) :
    ∀ n, f n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := hconv n
    have hmem : (0, n) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (zero_add n)
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at hn
    have hrest :
        ∑ p ∈ (Finset.antidiagonal n).erase (0, n), T (φ p.1) (f p.2) =
          ∑ p ∈ (Finset.antidiagonal n).erase (0, n), T (φ p.1) (g p.2) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp
      have hi : p.1 ≠ 0 := fun h ↦ hp.1 (Prod.ext h (by omega))
      rw [ih p.2 (by omega)]
    rw [hrest] at hn
    simpa [h0, hTid] using add_right_cancel hn

private lemma formalEnd_left_cancel_poly {M : Type*} [AddCommGroup M] [Module K M]
    [Module K[X] M] [IsScalarTower K K[X] M] (φ : ℕ → (M →ₗ[K[X]] M))
    (h0 : φ 0 = LinearMap.id) (f g : ℕ → PolynomialModule K M)
    (hconv : ∀ n, ∑ p ∈ Finset.antidiagonal n,
        PolynomialModule.map K ((φ p.1).restrictScalars K) (f p.2) =
      ∑ p ∈ Finset.antidiagonal n,
        PolynomialModule.map K ((φ p.1).restrictScalars K) (g p.2)) :
    ∀ n, f n = g n :=
  formalEnd_left_cancel φ h0 (fun u ↦ PolynomialModule.map K (u.restrictScalars K))
    (fun y ↦ by simp [polyMap_id_lin]) f g hconv

private lemma formalEnd_left_cancel_lTensor {M : Type*} [AddCommGroup M] [Module K M]
    [Module K[X] M] [IsScalarTower K K[X] M] (φ : ℕ → (M →ₗ[K[X]] M))
    (h0 : φ 0 = LinearMap.id) (f g : ℕ → MvPolynomial (Fin 2) K ⊗[K] M)
    (hconv : ∀ n, ∑ p ∈ Finset.antidiagonal n,
        LinearMap.lTensor (MvPolynomial (Fin 2) K) ((φ p.1).restrictScalars K) (f p.2) =
      ∑ p ∈ Finset.antidiagonal n,
        LinearMap.lTensor (MvPolynomial (Fin 2) K) ((φ p.1).restrictScalars K) (g p.2)) :
    ∀ n, f n = g n :=
  formalEnd_left_cancel φ h0
    (fun u ↦ LinearMap.lTensor (MvPolynomial (Fin 2) K) (u.restrictScalars K))
    (fun y ↦ by simp [LinearMap.lTensor_id]) f g hconv

omit [LeftSymmetricConformalAlgebra K A] in
theorem IsFormalDeformationHom.refl (θ : ℕ → LeftSymmTwoCochain K A A) :
    IsFormalDeformationHom θ θ (formalEndId K A) := by
  refine ⟨rfl, fun n a b ↦ ?_⟩
  rw [Finset.sum_eq_single (0, n), Finset.sum_eq_single (n, 0)]
  · simp [polyMap_id_lin]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hj : j ≠ 0 := fun h ↦ hne (Prod.ext (by omega) h)
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [Finset.mem_antidiagonal] at hq
    rcases q with ⟨q₁, q₂⟩
    cases q₁ with
    | zero =>
      cases q₂ with
      | zero => omega
      | succ _ => simp
    | succ _ => simp
  · simp [Finset.mem_antidiagonal]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    cases i with
    | zero => exact False.elim (hne (Prod.ext rfl (by omega)))
    | succ _ => simp [polyMap_zero_lin]
  · simp [Finset.mem_antidiagonal]

omit [LeftSymmetricConformalAlgebra K A] in
theorem IsFormalDeformationHom.comp {θ₁ θ₂ θ₃ : ℕ → LeftSymmTwoCochain K A A}
    {φ ψ : ℕ → (A →ₗ[K[X]] A)} (hφ : IsFormalDeformationHom θ₁ θ₂ φ)
    (hψ : IsFormalDeformationHom θ₂ θ₃ ψ) :
    IsFormalDeformationHom θ₁ θ₃ (formalEndComp φ ψ) := by
  refine ⟨by simp [formalEndComp_apply, hφ.1, hψ.1], fun n a b ↦ ?_⟩
  calc
    ∑ p ∈ Finset.antidiagonal n,
        PolynomialModule.map K ((formalEndComp φ ψ p.1).restrictScalars K) (θ₃ p.2 a b)
      = ∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.1,
          PolynomialModule.map K ((φ r.1).restrictScalars K)
            (PolynomialModule.map K ((ψ r.2).restrictScalars K) (θ₃ p.2 a b)) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hres : (formalEndComp φ ψ p.1).restrictScalars K =
            ∑ r ∈ Finset.antidiagonal p.1,
              ((φ r.1).restrictScalars K).comp ((ψ r.2).restrictScalars K) := by
          ext x; simp [formalEndComp_apply]
        rw [hres, polyMap_sum_lin]
        exact Finset.sum_congr rfl fun r _ ↦ (polyMap_comp_lin _ _ _).symm
    _ = ∑ u ∈ Finset.antidiagonal n,
          PolynomialModule.map K ((φ u.1).restrictScalars K)
            (∑ v ∈ Finset.antidiagonal u.2,
              PolynomialModule.map K ((ψ v.1).restrictScalars K) (θ₃ v.2 a b)) := by
        rw [sum_antidiagonal_assoc' (fun r₁ r₂ j ↦
          PolynomialModule.map K ((φ r₁).restrictScalars K)
            (PolynomialModule.map K ((ψ r₂).restrictScalars K) (θ₃ j a b))) n]
        exact Finset.sum_congr rfl fun u _ ↦ (map_sum _ _ _).symm
    _ = ∑ u ∈ Finset.antidiagonal n, ∑ v ∈ Finset.antidiagonal u.2,
          ∑ w ∈ Finset.antidiagonal v.2,
            PolynomialModule.map K ((φ u.1).restrictScalars K)
              (θ₂ v.1 (ψ w.1 a) (ψ w.2 b)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [hψ.2 u.2 a b, map_sum]
        exact Finset.sum_congr rfl fun v _ ↦ map_sum _ _ _
    _ = ∑ u ∈ Finset.antidiagonal n, ∑ w ∈ Finset.antidiagonal u.2,
          ∑ v ∈ Finset.antidiagonal w.1,
            PolynomialModule.map K ((φ u.1).restrictScalars K)
              (θ₂ v.1 (ψ v.2 a) (ψ w.2 b)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        exact (sum_antidiagonal_assoc' (fun v₁ w₁ w₂ ↦
          PolynomialModule.map K ((φ u.1).restrictScalars K)
            (θ₂ v₁ (ψ w₁ a) (ψ w₂ b))) u.2).symm
    _ = ∑ w ∈ Finset.antidiagonal n, ∑ u ∈ Finset.antidiagonal w.1,
          ∑ v ∈ Finset.antidiagonal u.2,
            PolynomialModule.map K ((φ u.1).restrictScalars K)
              (θ₂ v.1 (ψ v.2 a) (ψ w.2 b)) :=
        (sum_antidiagonal_assoc' (fun u₁ v₁ w₂ ↦
          ∑ v ∈ Finset.antidiagonal v₁,
            PolynomialModule.map K ((φ u₁).restrictScalars K)
              (θ₂ v.1 (ψ v.2 a) (ψ w₂ b))) n).symm
    _ = ∑ w ∈ Finset.antidiagonal n, ∑ s ∈ Finset.antidiagonal w.1,
          ∑ p ∈ Finset.antidiagonal s.2, ∑ q ∈ Finset.antidiagonal p.2,
            θ₁ p.1 (φ q.1 (ψ s.1 a)) (φ q.2 (ψ w.2 b)) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hsw :
            ∑ u ∈ Finset.antidiagonal w.1, ∑ v ∈ Finset.antidiagonal u.2,
                PolynomialModule.map K ((φ u.1).restrictScalars K)
                  (θ₂ v.1 (ψ v.2 a) (ψ w.2 b)) =
              ∑ u ∈ Finset.antidiagonal w.1, ∑ v ∈ Finset.antidiagonal u.1,
                PolynomialModule.map K ((φ u.2).restrictScalars K)
                  (θ₂ v.1 (ψ v.2 a) (ψ w.2 b)) :=
          sum_antidiagonal_swap' (fun u₁ u₂ ↦
            ∑ v ∈ Finset.antidiagonal u₂,
              PolynomialModule.map K ((φ u₁).restrictScalars K)
                (θ₂ v.1 (ψ v.2 a) (ψ w.2 b))) w.1
        rw [hsw]
        have hswv :
            ∑ u ∈ Finset.antidiagonal w.1, ∑ v ∈ Finset.antidiagonal u.1,
                PolynomialModule.map K ((φ u.2).restrictScalars K)
                  (θ₂ v.1 (ψ v.2 a) (ψ w.2 b)) =
              ∑ u ∈ Finset.antidiagonal w.1, ∑ v ∈ Finset.antidiagonal u.1,
                PolynomialModule.map K ((φ u.2).restrictScalars K)
                  (θ₂ v.2 (ψ v.1 a) (ψ w.2 b)) :=
          Finset.sum_congr rfl fun u _ ↦ sum_antidiagonal_swap' (fun v₁ v₂ ↦
            PolynomialModule.map K ((φ u.2).restrictScalars K)
              (θ₂ v₁ (ψ v₂ a) (ψ w.2 b))) u.1
        rw [hswv]
        rw [sum_antidiagonal_assoc' (fun v₂ v₁ u₂ ↦
          PolynomialModule.map K ((φ u₂).restrictScalars K)
            (θ₂ v₁ (ψ v₂ a) (ψ w.2 b))) w.1]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [sum_antidiagonal_swap' (fun q₁ q₂ ↦
          PolynomialModule.map K ((φ q₂).restrictScalars K)
            (θ₂ q₁ (ψ s.1 a) (ψ w.2 b))) s.2]
        rw [hφ.2 s.2 (ψ s.1 a) (ψ w.2 b)]
    _ = ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
          θ₁ p.1 (formalEndComp φ ψ q.1 a) (formalEndComp φ ψ q.2 b) := by
        have hsw1 :
            ∑ w ∈ Finset.antidiagonal n, ∑ s ∈ Finset.antidiagonal w.1,
                ∑ p ∈ Finset.antidiagonal s.2, ∑ q ∈ Finset.antidiagonal p.2,
                  θ₁ p.1 (φ q.1 (ψ s.1 a)) (φ q.2 (ψ w.2 b)) =
              ∑ w ∈ Finset.antidiagonal n, ∑ s ∈ Finset.antidiagonal w.1,
                ∑ p ∈ Finset.antidiagonal s.1, ∑ q ∈ Finset.antidiagonal p.2,
                  θ₁ p.1 (φ q.1 (ψ s.2 a)) (φ q.2 (ψ w.2 b)) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          exact sum_antidiagonal_swap' (fun s₁ s₂ ↦
            ∑ p ∈ Finset.antidiagonal s₂, ∑ q ∈ Finset.antidiagonal p.2,
              θ₁ p.1 (φ q.1 (ψ s₁ a)) (φ q.2 (ψ w.2 b))) w.1
        rw [hsw1]
        rw [sum_antidiagonal_assoc' (fun s₁ s₂ w₂ ↦
          ∑ p ∈ Finset.antidiagonal s₁, ∑ q ∈ Finset.antidiagonal p.2,
            θ₁ p.1 (φ q.1 (ψ s₂ a)) (φ q.2 (ψ w₂ b))) n]
        have hcomm :
            ∑ u ∈ Finset.antidiagonal n, ∑ v ∈ Finset.antidiagonal u.2,
                ∑ p ∈ Finset.antidiagonal u.1, ∑ q ∈ Finset.antidiagonal p.2,
                  θ₁ p.1 (φ q.1 (ψ v.1 a)) (φ q.2 (ψ v.2 b)) =
              ∑ u ∈ Finset.antidiagonal n, ∑ p ∈ Finset.antidiagonal u.1,
                ∑ v ∈ Finset.antidiagonal u.2, ∑ q ∈ Finset.antidiagonal p.2,
                  θ₁ p.1 (φ q.1 (ψ v.1 a)) (φ q.2 (ψ v.2 b)) :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
        rw [hcomm]
        rw [sum_antidiagonal_assoc' (fun p₁ p₂ u₂ ↦
          ∑ v ∈ Finset.antidiagonal u₂, ∑ r ∈ Finset.antidiagonal p₂,
            θ₁ p₁ (φ r.1 (ψ v.1 a)) (φ r.2 (ψ v.2 b))) n]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hcomm_u :
            ∑ q ∈ Finset.antidiagonal u.2, ∑ v ∈ Finset.antidiagonal q.2,
                ∑ r ∈ Finset.antidiagonal q.1,
                  θ₁ u.1 (φ r.1 (ψ v.1 a)) (φ r.2 (ψ v.2 b)) =
              ∑ q ∈ Finset.antidiagonal u.2, ∑ r ∈ Finset.antidiagonal q.1,
                ∑ v ∈ Finset.antidiagonal q.2,
                  θ₁ u.1 (φ r.1 (ψ v.1 a)) (φ r.2 (ψ v.2 b)) :=
          Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
        rw [hcomm_u, sum_antidiagonal_2_2' (fun r₁ r₂ v₁ v₂ ↦
          θ₁ u.1 (φ r₁ (ψ v₁ a)) (φ r₂ (ψ v₂ b))) u.2]
        simp only [formalEndComp_apply, LinearMap.sum_apply, LinearMap.comp_apply,
          ← LeftSymmTwoCochain.toBilin_apply, map_sum]
        exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm

omit [LeftSymmetricConformalAlgebra K A] in
theorem IsFormalDeformationHom.symm {θ₁ θ₂ : ℕ → LeftSymmTwoCochain K A A}
    {φ : ℕ → (A →ₗ[K[X]] A)} (hφ : IsFormalDeformationHom θ₁ θ₂ φ) :
    IsFormalDeformationHom θ₂ θ₁ (formalEndInv φ) := by
  let ψ := formalEndInv φ
  have hcompR : formalEndComp φ ψ = formalEndId K A :=
    formalEndComp_formalEndInv_right hφ.1
  refine ⟨formalEndInv_zero φ, fun n a b ↦ ?_⟩
  refine formalEnd_left_cancel_poly φ hφ.1
    (fun m ↦ ∑ p ∈ Finset.antidiagonal m,
      PolynomialModule.map K ((ψ p.1).restrictScalars K) (θ₁ p.2 a b))
    (fun m ↦ ∑ p ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal p.2,
      θ₂ p.1 (ψ q.1 a) (ψ q.2 b))
    (fun m ↦ ?_) n
  have hlhs :
      ∑ r ∈ Finset.antidiagonal m,
          PolynomialModule.map K ((φ r.1).restrictScalars K)
            (∑ p ∈ Finset.antidiagonal r.2,
              PolynomialModule.map K ((ψ p.1).restrictScalars K) (θ₁ p.2 a b)) =
        θ₁ m a b := by
    simp_rw [map_sum, polyMap_comp_lin]
    rw [← sum_antidiagonal_assoc' (fun r₁ p₁ p₂ ↦
      PolynomialModule.map K (((φ r₁).restrictScalars K).comp ((ψ p₁).restrictScalars K))
        (θ₁ p₂ a b)) m]
    have hsum :
        ∑ p ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal p.1,
            PolynomialModule.map K (((φ q.1).restrictScalars K).comp ((ψ q.2).restrictScalars K))
              (θ₁ p.2 a b) =
          ∑ p ∈ Finset.antidiagonal m,
            PolynomialModule.map K ((formalEndComp φ ψ p.1).restrictScalars K) (θ₁ p.2 a b) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hres : (formalEndComp φ ψ p.1).restrictScalars K =
          ∑ q ∈ Finset.antidiagonal p.1,
            ((φ q.1).restrictScalars K).comp ((ψ q.2).restrictScalars K) := by
        ext x; simp [formalEndComp_apply]
      rw [hres, polyMap_sum_lin]
    rw [hsum, hcompR, Finset.sum_eq_single (0, m)]
    · simp [polyMap_id_lin]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      cases i with
      | zero => exact False.elim (hne (Prod.ext rfl (by omega)))
      | succ _ => simp [polyMap_zero_lin]
    · simp [Finset.mem_antidiagonal]
  have hrhs :
      ∑ r ∈ Finset.antidiagonal m,
          PolynomialModule.map K ((φ r.1).restrictScalars K)
            (∑ p ∈ Finset.antidiagonal r.2, ∑ q ∈ Finset.antidiagonal p.2,
              θ₂ p.1 (ψ q.1 a) (ψ q.2 b)) =
        θ₁ m a b := by
    simp_rw [map_sum]
    rw [← sum_antidiagonal_assoc' (fun r₁ p₁ p₂ ↦
      ∑ q ∈ Finset.antidiagonal p₂,
        PolynomialModule.map K ((φ r₁).restrictScalars K) (θ₂ p₁ (ψ q.1 a) (ψ q.2 b))) m]
    have hswap :
        ∑ p ∈ Finset.antidiagonal m, ∑ t ∈ Finset.antidiagonal p.1,
            ∑ q ∈ Finset.antidiagonal p.2,
              PolynomialModule.map K ((φ t.1).restrictScalars K) (θ₂ t.2 (ψ q.1 a) (ψ q.2 b)) =
          ∑ p ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal p.2,
            ∑ t ∈ Finset.antidiagonal p.1,
              PolynomialModule.map K ((φ t.1).restrictScalars K) (θ₂ t.2 (ψ q.1 a) (ψ q.2 b)) :=
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
    rw [hswap]
    have happly :
        ∑ p ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal p.2,
            ∑ t ∈ Finset.antidiagonal p.1,
              PolynomialModule.map K ((φ t.1).restrictScalars K) (θ₂ t.2 (ψ q.1 a) (ψ q.2 b)) =
          ∑ p ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal p.2,
            ∑ u ∈ Finset.antidiagonal p.1, ∑ v ∈ Finset.antidiagonal u.2,
              θ₁ u.1 (φ v.1 (ψ q.1 a)) (φ v.2 (ψ q.2 b)) := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      exact hφ.2 p.1 (ψ q.1 a) (ψ q.2 b)
    rw [happly]
    have hback :
        ∑ p ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal p.2,
            ∑ u ∈ Finset.antidiagonal p.1, ∑ v ∈ Finset.antidiagonal u.2,
              θ₁ u.1 (φ v.1 (ψ q.1 a)) (φ v.2 (ψ q.2 b)) =
          ∑ p ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal p.2,
            θ₁ p.1 (formalEndComp φ ψ q.1 a) (formalEndComp φ ψ q.2 b) := by
      have hcomm :
          ∑ p ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal p.2,
              ∑ u ∈ Finset.antidiagonal p.1, ∑ v ∈ Finset.antidiagonal u.2,
                θ₁ u.1 (φ v.1 (ψ q.1 a)) (φ v.2 (ψ q.2 b)) =
            ∑ p ∈ Finset.antidiagonal m, ∑ u ∈ Finset.antidiagonal p.1,
              ∑ q ∈ Finset.antidiagonal p.2, ∑ v ∈ Finset.antidiagonal u.2,
                θ₁ u.1 (φ v.1 (ψ q.1 a)) (φ v.2 (ψ q.2 b)) :=
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
      rw [hcomm]
      rw [sum_antidiagonal_assoc' (fun u₁ u₂ p₂ ↦
        ∑ q ∈ Finset.antidiagonal p₂, ∑ v ∈ Finset.antidiagonal u₂,
          θ₁ u₁ (φ v.1 (ψ q.1 a)) (φ v.2 (ψ q.2 b))) m]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hcomm2 :
          ∑ w ∈ Finset.antidiagonal u.2, ∑ q ∈ Finset.antidiagonal w.2,
              ∑ v ∈ Finset.antidiagonal w.1,
                θ₁ u.1 (φ v.1 (ψ q.1 a)) (φ v.2 (ψ q.2 b)) =
            ∑ w ∈ Finset.antidiagonal u.2, ∑ v ∈ Finset.antidiagonal w.1,
              ∑ q ∈ Finset.antidiagonal w.2,
                θ₁ u.1 (φ v.1 (ψ q.1 a)) (φ v.2 (ψ q.2 b)) :=
        Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm
      rw [hcomm2]
      rw [sum_antidiagonal_2_2' (fun v₁ v₂ q₁ q₂ ↦
        θ₁ u.1 (φ v₁ (ψ q₁ a)) (φ v₂ (ψ q₂ b))) u.2]
      simp only [formalEndComp_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        ← LeftSymmTwoCochain.toBilin_apply, map_sum]
      exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
    rw [hback, hcompR, Finset.sum_eq_single (m, 0)]
    · have had0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
      simp only [had0, Finset.sum_singleton, formalEndId_zero, LinearMap.id_apply]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      cases j with
      | zero => exact False.elim (hne (Prod.ext (by omega) rfl))
      | succ k =>
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        rw [Finset.mem_antidiagonal] at hq
        rcases q with ⟨q₁, q₂⟩
        cases q₁ with
        | zero =>
          cases q₂ with
          | zero => omega
          | succ _ => simp
        | succ _ => simp
    · simp [Finset.mem_antidiagonal]
  exact hlhs.trans hrhs.symm

omit [LeftSymmetricConformalAlgebra K A] in
theorem AreEquivalentFormalDeformations.refl (θ : ℕ → LeftSymmTwoCochain K A A) :
    AreEquivalentFormalDeformations θ θ :=
  ⟨formalEndId K A, IsFormalDeformationHom.refl θ⟩

omit [LeftSymmetricConformalAlgebra K A] in
theorem AreEquivalentFormalDeformations.symm {θ₁ θ₂ : ℕ → LeftSymmTwoCochain K A A}
    (h : AreEquivalentFormalDeformations θ₁ θ₂) :
    AreEquivalentFormalDeformations θ₂ θ₁ :=
  let ⟨φ, hφ⟩ := h; ⟨formalEndInv φ, hφ.symm⟩

omit [LeftSymmetricConformalAlgebra K A] in
theorem AreEquivalentFormalDeformations.trans {θ₁ θ₂ θ₃ : ℕ → LeftSymmTwoCochain K A A}
    (h₁₂ : AreEquivalentFormalDeformations θ₁ θ₂)
    (h₂₃ : AreEquivalentFormalDeformations θ₂ θ₃) :
    AreEquivalentFormalDeformations θ₁ θ₃ :=
  let ⟨φ, hφ⟩ := h₁₂; let ⟨ψ, hψ⟩ := h₂₃; ⟨formalEndComp φ ψ, hφ.comp hψ⟩

omit [LeftSymmetricConformalAlgebra K A] in
private lemma conv_evalMapAt_hom {θ θ' : ℕ → LeftSymmTwoCochain K A A}
    {φ : ℕ → (A →ₗ[K[X]] A)} (hφ : IsFormalDeformationHom θ θ' φ)
    (p : MvPolynomial (Fin 2) K[X]) (x : A) (V : ℕ → MvPolynomial (Fin 2) K ⊗[K] A) (m : ℕ) :
    ∑ r ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal r.2,
        evalMapAt K A (Fin 2) p
          ((PolynomialModule.map K ((φ r.1).restrictScalars K)).comp ((θ' q.1).toBilin x))
          (V q.2) =
      ∑ u ∈ Finset.antidiagonal m, ∑ v ∈ Finset.antidiagonal u.2,
        ∑ w ∈ Finset.antidiagonal v.2,
          evalMapAt K A (Fin 2) p (θ u.1 (φ w.1 x))
            (LinearMap.lTensor (MvPolynomial (Fin 2) K) ((φ w.2).restrictScalars K) (V v.1)) := by
  calc
    ∑ r ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal r.2,
        evalMapAt K A (Fin 2) p
          ((PolynomialModule.map K ((φ r.1).restrictScalars K)).comp ((θ' q.1).toBilin x))
          (V q.2)
      = ∑ s ∈ Finset.antidiagonal m, ∑ r ∈ Finset.antidiagonal s.1,
          evalMapAt K A (Fin 2) p
            ((PolynomialModule.map K ((φ r.1).restrictScalars K)).comp ((θ' r.2).toBilin x))
            (V s.2) :=
        (sum_antidiagonal_assoc' (fun r₁ q₁ q₂ ↦
          evalMapAt K A (Fin 2) p
            ((PolynomialModule.map K ((φ r₁).restrictScalars K)).comp ((θ' q₁).toBilin x))
            (V q₂)) m).symm
    _ = ∑ s ∈ Finset.antidiagonal m, ∑ u ∈ Finset.antidiagonal s.1,
          ∑ w ∈ Finset.antidiagonal u.2,
            evalMapAt K A (Fin 2) p (θ u.1 (φ w.1 x))
              (LinearMap.lTensor (MvPolynomial (Fin 2) K) ((φ w.2).restrictScalars K)
                (V s.2)) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hlin :
            ∑ r ∈ Finset.antidiagonal s.1,
                (PolynomialModule.map K ((φ r.1).restrictScalars K)).comp ((θ' r.2).toBilin x) =
              ∑ u ∈ Finset.antidiagonal s.1, ∑ w ∈ Finset.antidiagonal u.2,
                ((θ u.1).toBilin (φ w.1 x)).comp ((φ w.2).restrictScalars K) := by
          refine LinearMap.ext fun y ↦ ?_
          simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
            LeftSymmTwoCochain.toBilin_apply]
          exact hφ.2 s.1 x y
        rw [← evalMapAt_sum_left, hlin, evalMapAt_sum_left]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [evalMapAt_sum_left]
        exact Finset.sum_congr rfl fun w _ ↦ evalMapAt_comp_left (φ w.2) p _ _
    _ = ∑ u ∈ Finset.antidiagonal m, ∑ v ∈ Finset.antidiagonal u.2,
          ∑ w ∈ Finset.antidiagonal v.2,
            evalMapAt K A (Fin 2) p (θ u.1 (φ w.1 x))
              (LinearMap.lTensor (MvPolynomial (Fin 2) K) ((φ w.2).restrictScalars K)
                (V v.1)) := by
        rw [sum_antidiagonal_assoc' (fun u₁ w₁₂ s₂ ↦
          ∑ w ∈ Finset.antidiagonal w₁₂,
            evalMapAt K A (Fin 2) p (θ u₁ (φ w.1 x))
              (LinearMap.lTensor (MvPolynomial (Fin 2) K) ((φ w.2).restrictScalars K)
                (V s₂))) m]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        exact sum_antidiagonal_swap' (fun w₁₂ s₂ ↦
          ∑ w ∈ Finset.antidiagonal w₁₂,
            evalMapAt K A (Fin 2) p (θ u.1 (φ w.1 x))
              (LinearMap.lTensor (MvPolynomial (Fin 2) K) ((φ w.2).restrictScalars K)
                (V s₂))) u.2

omit [LeftSymmetricConformalAlgebra K A] in
private lemma conv_evalMapAt_flip_hom {θ θ' : ℕ → LeftSymmTwoCochain K A A}
    {φ : ℕ → (A →ₗ[K[X]] A)} (hφ : IsFormalDeformationHom θ θ' φ)
    (p : MvPolynomial (Fin 2) K[X]) (z : A) (V : ℕ → MvPolynomial (Fin 2) K ⊗[K] A) (m : ℕ) :
    ∑ r ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal r.2,
        evalMapAt K A (Fin 2) p
          ((PolynomialModule.map K ((φ r.1).restrictScalars K)).comp ((θ' q.1).toBilin.flip z))
          (V q.2) =
      ∑ u ∈ Finset.antidiagonal m, ∑ v ∈ Finset.antidiagonal u.2,
        ∑ w ∈ Finset.antidiagonal v.2,
          evalMapAt K A (Fin 2) p ((θ u.1).toBilin.flip (φ w.2 z))
            (LinearMap.lTensor (MvPolynomial (Fin 2) K) ((φ w.1).restrictScalars K) (V v.1)) := by
  calc
    ∑ r ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal r.2,
        evalMapAt K A (Fin 2) p
          ((PolynomialModule.map K ((φ r.1).restrictScalars K)).comp ((θ' q.1).toBilin.flip z))
          (V q.2)
      = ∑ s ∈ Finset.antidiagonal m, ∑ r ∈ Finset.antidiagonal s.1,
          evalMapAt K A (Fin 2) p
            ((PolynomialModule.map K ((φ r.1).restrictScalars K)).comp ((θ' r.2).toBilin.flip z))
            (V s.2) :=
        (sum_antidiagonal_assoc' (fun r₁ q₁ q₂ ↦
          evalMapAt K A (Fin 2) p
            ((PolynomialModule.map K ((φ r₁).restrictScalars K)).comp ((θ' q₁).toBilin.flip z))
            (V q₂)) m).symm
    _ = ∑ s ∈ Finset.antidiagonal m, ∑ u ∈ Finset.antidiagonal s.1,
          ∑ w ∈ Finset.antidiagonal u.2,
            evalMapAt K A (Fin 2) p ((θ u.1).toBilin.flip (φ w.2 z))
              (LinearMap.lTensor (MvPolynomial (Fin 2) K) ((φ w.1).restrictScalars K)
                (V s.2)) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hlin :
            ∑ r ∈ Finset.antidiagonal s.1,
                (PolynomialModule.map K ((φ r.1).restrictScalars K)).comp
                  ((θ' r.2).toBilin.flip z) =
              ∑ u ∈ Finset.antidiagonal s.1, ∑ w ∈ Finset.antidiagonal u.2,
                ((θ u.1).toBilin.flip (φ w.2 z)).comp ((φ w.1).restrictScalars K) := by
          refine LinearMap.ext fun y ↦ ?_
          simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
            LinearMap.flip_apply, LeftSymmTwoCochain.toBilin_apply]
          exact hφ.2 s.1 y z
        rw [← evalMapAt_sum_left, hlin, evalMapAt_sum_left]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [evalMapAt_sum_left]
        exact Finset.sum_congr rfl fun w _ ↦ evalMapAt_comp_left (φ w.1) p _ _
    _ = ∑ u ∈ Finset.antidiagonal m, ∑ v ∈ Finset.antidiagonal u.2,
          ∑ w ∈ Finset.antidiagonal v.2,
            evalMapAt K A (Fin 2) p ((θ u.1).toBilin.flip (φ w.2 z))
              (LinearMap.lTensor (MvPolynomial (Fin 2) K) ((φ w.1).restrictScalars K)
                (V v.1)) := by
        rw [sum_antidiagonal_assoc' (fun u₁ w₁₂ s₂ ↦
          ∑ w ∈ Finset.antidiagonal w₁₂,
            evalMapAt K A (Fin 2) p ((θ u₁).toBilin.flip (φ w.2 z))
              (LinearMap.lTensor (MvPolynomial (Fin 2) K) ((φ w.1).restrictScalars K)
                (V s₂))) m]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        exact sum_antidiagonal_swap' (fun w₁₂ s₂ ↦
          ∑ w ∈ Finset.antidiagonal w₁₂,
            evalMapAt K A (Fin 2) p ((θ u.1).toBilin.flip (φ w.2 z))
              (LinearMap.lTensor (MvPolynomial (Fin 2) K) ((φ w.1).restrictScalars K)
                (V s₂))) u.2

private lemma sum_antidiag4_right {M : Type*} [AddCommMonoid M]
    (G : ℕ → ℕ → ℕ → ℕ → ℕ → M) (m : ℕ) :
    ∑ u ∈ Finset.antidiagonal m, ∑ w ∈ Finset.antidiagonal u.2,
        ∑ α ∈ Finset.antidiagonal w.2, ∑ β ∈ Finset.antidiagonal α.2,
          G u.1 α.1 w.1 β.1 β.2 =
      ∑ t ∈ Finset.antidiagonal m, ∑ ij ∈ Finset.antidiagonal t.1,
        ∑ rk ∈ Finset.antidiagonal ij.2, ∑ xy ∈ Finset.antidiagonal rk.1,
          G ij.1 xy.1 rk.2 t.2 xy.2 := by
  calc
    ∑ u ∈ Finset.antidiagonal m, ∑ w ∈ Finset.antidiagonal u.2,
        ∑ α ∈ Finset.antidiagonal w.2, ∑ β ∈ Finset.antidiagonal α.2,
          G u.1 α.1 w.1 β.1 β.2
      = ∑ u ∈ Finset.antidiagonal m, ∑ w ∈ Finset.antidiagonal u.2,
          ∑ α ∈ Finset.antidiagonal w.1, ∑ β ∈ Finset.antidiagonal α.2,
            G u.1 α.1 w.2 β.1 β.2 :=
        Finset.sum_congr rfl fun u _ ↦ sum_antidiagonal_swap' (fun w₁ w₂ ↦
          ∑ α ∈ Finset.antidiagonal w₂, ∑ β ∈ Finset.antidiagonal α.2,
            G u.1 α.1 w₁ β.1 β.2) u.2
    _ = ∑ u ∈ Finset.antidiagonal m, ∑ w ∈ Finset.antidiagonal u.2,
          ∑ α ∈ Finset.antidiagonal w.1, ∑ β ∈ Finset.antidiagonal α.1,
            G u.1 α.2 w.2 β.1 β.2 :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦
          sum_antidiagonal_swap' (fun α₁ α₂ ↦
            ∑ β ∈ Finset.antidiagonal α₂, G u.1 α₁ w.2 β.1 β.2) w.1
    _ = ∑ u ∈ Finset.antidiagonal m, ∑ w ∈ Finset.antidiagonal u.2,
          ∑ β ∈ Finset.antidiagonal w.1, ∑ q ∈ Finset.antidiagonal β.2,
            G u.1 q.2 w.2 β.1 q.1 :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦
          sum_antidiagonal_assoc' (fun β₁ q₁ α₂ ↦ G u.1 α₂ w.2 β₁ q₁) w.1
    _ = ∑ u ∈ Finset.antidiagonal m, ∑ β ∈ Finset.antidiagonal u.2,
          ∑ rk ∈ Finset.antidiagonal β.2, ∑ q ∈ Finset.antidiagonal rk.1,
            G u.1 q.2 rk.2 β.1 q.1 :=
        Finset.sum_congr rfl fun u _ ↦
          sum_antidiagonal_assoc' (fun β₁ rk₁ w₂ ↦
            ∑ q ∈ Finset.antidiagonal rk₁, G u.1 q.2 w₂ β₁ q.1) u.2
    _ = ∑ u ∈ Finset.antidiagonal m, ∑ β ∈ Finset.antidiagonal u.2,
          ∑ rk ∈ Finset.antidiagonal β.2, ∑ xy ∈ Finset.antidiagonal rk.1,
            G u.1 xy.1 rk.2 β.1 xy.2 :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun β _ ↦
          Finset.sum_congr rfl fun rk _ ↦
            sum_antidiagonal_swap' (fun q₁ q₂ ↦ G u.1 q₂ rk.2 β.1 q₁) rk.1
    _ = ∑ u ∈ Finset.antidiagonal m, ∑ β ∈ Finset.antidiagonal u.2,
          ∑ rk ∈ Finset.antidiagonal β.1, ∑ xy ∈ Finset.antidiagonal rk.1,
            G u.1 xy.1 rk.2 β.2 xy.2 :=
        Finset.sum_congr rfl fun u _ ↦ sum_antidiagonal_swap' (fun β₁ β₂ ↦
          ∑ rk ∈ Finset.antidiagonal β₂, ∑ xy ∈ Finset.antidiagonal rk.1,
            G u.1 xy.1 rk.2 β₁ xy.2) u.2
    _ = ∑ t ∈ Finset.antidiagonal m, ∑ ij ∈ Finset.antidiagonal t.1,
          ∑ rk ∈ Finset.antidiagonal ij.2, ∑ xy ∈ Finset.antidiagonal rk.1,
            G ij.1 xy.1 rk.2 t.2 xy.2 :=
        (sum_antidiagonal_assoc' (fun u₁ β₂ t₂ ↦
          ∑ rk ∈ Finset.antidiagonal β₂, ∑ xy ∈ Finset.antidiagonal rk.1,
            G u₁ xy.1 rk.2 t₂ xy.2) m).symm

private lemma sum_antidiag4_left {M : Type*} [AddCommMonoid M]
    (G : ℕ → ℕ → ℕ → ℕ → ℕ → M) (m : ℕ) :
    ∑ u ∈ Finset.antidiagonal m, ∑ w ∈ Finset.antidiagonal u.2,
        ∑ α ∈ Finset.antidiagonal w.1, ∑ β ∈ Finset.antidiagonal α.2,
          G u.1 α.1 β.1 β.2 w.2 =
      ∑ t ∈ Finset.antidiagonal m, ∑ ij ∈ Finset.antidiagonal t.1,
        ∑ rk ∈ Finset.antidiagonal ij.2, ∑ xy ∈ Finset.antidiagonal rk.1,
          G ij.1 xy.1 xy.2 rk.2 t.2 := by
  calc
    ∑ u ∈ Finset.antidiagonal m, ∑ w ∈ Finset.antidiagonal u.2,
        ∑ α ∈ Finset.antidiagonal w.1, ∑ β ∈ Finset.antidiagonal α.2,
          G u.1 α.1 β.1 β.2 w.2
      = ∑ t ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal t.1,
          ∑ α ∈ Finset.antidiagonal q.2, ∑ β ∈ Finset.antidiagonal α.2,
            G q.1 α.1 β.1 β.2 t.2 :=
        (sum_antidiagonal_assoc' (fun u₁ w₁ w₂ ↦
          ∑ α ∈ Finset.antidiagonal w₁, ∑ β ∈ Finset.antidiagonal α.2,
            G u₁ α.1 β.1 β.2 w₂) m).symm
    _ = ∑ t ∈ Finset.antidiagonal m, ∑ ij ∈ Finset.antidiagonal t.1,
          ∑ rk ∈ Finset.antidiagonal ij.2, ∑ xy ∈ Finset.antidiagonal rk.1,
            G ij.1 xy.1 xy.2 rk.2 t.2 :=
        Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun ij _ ↦
          (sum_antidiagonal_assoc' (fun r₁ β₁ β₂ ↦ G ij.1 r₁ β₁ β₂ t.2) ij.2).symm

/-- Transporting `IsFormalDeformation` along an equivalence `φ : (A[[t]], θ') → (A[[t]], θ)`. -/
theorem IsFormalDeformation.of_hom {θ θ' : ℕ → LeftSymmTwoCochain K A A}
    {φ : ℕ → (A →ₗ[K[X]] A)} (hθ : IsFormalDeformation θ)
    (hφ : IsFormalDeformationHom θ θ' φ) :
    IsFormalDeformation θ' := by
  refine ⟨?_, fun n a b c ↦ ?_⟩
  · ext x y
    have h0 := hφ.2 0 x y
    have had0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
    simp only [had0, Finset.sum_singleton, hφ.1,
      LinearMap.restrictScalars_id, polyMap_id_lin, LinearMap.id_apply] at h0
    rw [h0, hθ.1]
  · refine formalEnd_left_cancel_lTensor φ hφ.1
      (fun m ↦ ∑ p ∈ Finset.antidiagonal m,
        leftSymmAssocCross (θ' p.1).toBilin (θ' p.2).toBilin a b c)
      (fun _ ↦ 0) (fun m ↦ ?_) n
    simp only [map_zero, Finset.sum_const_zero]
    simp_rw [map_sum, lTensor_leftSymmAssocCross, LeftSymmTwoCochain.toBilin_apply,
      Finset.sum_sub_distrib]
    rw [conv_evalMapAt_flip_hom hφ (MvPolynomial.X 0 + MvPolynomial.X 1) c
        (fun j ↦ evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (θ' j a b)) m,
      conv_evalMapAt_hom hφ (MvPolynomial.X 0) a
        (fun j ↦ evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (θ' j b c)) m,
      conv_evalMapAt_flip_hom hφ (MvPolynomial.X 0 + MvPolynomial.X 1) c
        (fun j ↦ evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (θ' j b a)) m,
      conv_evalMapAt_hom hφ (MvPolynomial.X 1) b
        (fun j ↦ evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (θ' j a c)) m]
    have hflip_aux : ∀ (q : MvPolynomial (Fin 2) K[X]) (x y : A),
        ∑ u ∈ Finset.antidiagonal m, ∑ v ∈ Finset.antidiagonal u.2,
            ∑ w ∈ Finset.antidiagonal v.2,
              evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
                ((θ u.1).toBilin.flip (φ w.2 c))
                (LinearMap.lTensor (MvPolynomial (Fin 2) K) ((φ w.1).restrictScalars K)
                  (evalOnePolyAt K A (Fin 2) q (θ' v.1 x y))) =
          ∑ u ∈ Finset.antidiagonal m, ∑ w ∈ Finset.antidiagonal u.2,
            ∑ α ∈ Finset.antidiagonal w.2, ∑ β ∈ Finset.antidiagonal α.2,
              evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
                ((θ u.1).toBilin.flip (φ w.1 c))
                (evalOnePolyAt K A (Fin 2) q (θ α.1 (φ β.1 x) (φ β.2 y))) := by
      intro q x y
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp_rw [evalOnePolyAt_map]
      rw [← sum_antidiagonal_assoc' (fun v₁ w₁ w₂ ↦
        evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
          ((θ u.1).toBilin.flip (φ w₂ c))
          (evalOnePolyAt K A (Fin 2) q
            (PolynomialModule.map K ((φ w₁).restrictScalars K) (θ' v₁ x y)))) u.2]
      rw [sum_antidiagonal_swap' (fun t₁ w₂ ↦
        ∑ t ∈ Finset.antidiagonal t₁,
          evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
            ((θ u.1).toBilin.flip (φ w₂ c))
            (evalOnePolyAt K A (Fin 2) q
              (PolynomialModule.map K ((φ t.2).restrictScalars K) (θ' t.1 x y)))) u.2]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [sum_antidiagonal_swap' (fun v₁ w₁ ↦
        evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
          ((θ u.1).toBilin.flip (φ w.1 c))
          (evalOnePolyAt K A (Fin 2) q
            (PolynomialModule.map K ((φ w₁).restrictScalars K) (θ' v₁ x y)))) w.2]
      simp_rw [← map_sum]
      rw [hφ.2 w.2 x y]
    have hleft_aux : ∀ (q₁ q₂ : MvPolynomial (Fin 2) K[X]) (x y : A),
        ∑ u ∈ Finset.antidiagonal m, ∑ v ∈ Finset.antidiagonal u.2,
            ∑ w ∈ Finset.antidiagonal v.2,
              evalMapAt K A (Fin 2) q₁ (θ u.1 (φ w.1 x))
                (LinearMap.lTensor (MvPolynomial (Fin 2) K) ((φ w.2).restrictScalars K)
                  (evalOnePolyAt K A (Fin 2) q₂ (θ' v.1 y c))) =
          ∑ u ∈ Finset.antidiagonal m, ∑ w ∈ Finset.antidiagonal u.2,
            ∑ α ∈ Finset.antidiagonal w.1, ∑ β ∈ Finset.antidiagonal α.2,
              evalMapAt K A (Fin 2) q₁ (θ u.1 (φ w.2 x))
                (evalOnePolyAt K A (Fin 2) q₂ (θ α.1 (φ β.1 y) (φ β.2 c))) := by
      intro q₁ q₂ x y
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp_rw [evalOnePolyAt_map]
      have hsw :
          ∑ v ∈ Finset.antidiagonal u.2, ∑ w ∈ Finset.antidiagonal v.2,
              evalMapAt K A (Fin 2) q₁ (θ u.1 (φ w.1 x))
                (evalOnePolyAt K A (Fin 2) q₂
                  (PolynomialModule.map K ((φ w.2).restrictScalars K) (θ' v.1 y c))) =
            ∑ v ∈ Finset.antidiagonal u.2, ∑ w ∈ Finset.antidiagonal v.2,
              evalMapAt K A (Fin 2) q₁ (θ u.1 (φ w.2 x))
                (evalOnePolyAt K A (Fin 2) q₂
                  (PolynomialModule.map K ((φ w.1).restrictScalars K) (θ' v.1 y c))) :=
        Finset.sum_congr rfl fun v _ ↦ sum_antidiagonal_swap' (fun w₁ w₂ ↦
          evalMapAt K A (Fin 2) q₁ (θ u.1 (φ w₁ x))
            (evalOnePolyAt K A (Fin 2) q₂
              (PolynomialModule.map K ((φ w₂).restrictScalars K) (θ' v.1 y c)))) v.2
      rw [hsw, ← sum_antidiagonal_assoc' (fun v₁ w₁ w₂ ↦
        evalMapAt K A (Fin 2) q₁ (θ u.1 (φ w₂ x))
          (evalOnePolyAt K A (Fin 2) q₂
            (PolynomialModule.map K ((φ w₁).restrictScalars K) (θ' v₁ y c)))) u.2]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [sum_antidiagonal_swap' (fun v₁ w₁ ↦
        evalMapAt K A (Fin 2) q₁ (θ u.1 (φ w.2 x))
          (evalOnePolyAt K A (Fin 2) q₂
            (PolynomialModule.map K ((φ w₁).restrictScalars K) (θ' v₁ y c)))) w.1]
      simp_rw [← map_sum]
      rw [hφ.2 w.1 y c]
    have hswap3 :
        ∑ u ∈ Finset.antidiagonal m, ∑ w ∈ Finset.antidiagonal u.2,
            ∑ α ∈ Finset.antidiagonal w.2, ∑ β ∈ Finset.antidiagonal α.2,
              evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
                ((θ u.1).toBilin.flip (φ w.1 c))
                (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1)
                  (θ α.1 (φ β.1 b) (φ β.2 a))) =
          ∑ u ∈ Finset.antidiagonal m, ∑ w ∈ Finset.antidiagonal u.2,
            ∑ α ∈ Finset.antidiagonal w.2, ∑ β ∈ Finset.antidiagonal α.2,
              evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
                ((θ u.1).toBilin.flip (φ w.1 c))
                (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1)
                  (θ α.1 (φ β.2 b) (φ β.1 a))) :=
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦
        Finset.sum_congr rfl fun α _ ↦ sum_antidiagonal_swap' (fun b₁ b₂ ↦
          evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
            ((θ u.1).toBilin.flip (φ w.1 c))
            (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1)
              (θ α.1 (φ b₁ b) (φ b₂ a)))) α.2
    have hswap4 :
        ∑ u ∈ Finset.antidiagonal m, ∑ w ∈ Finset.antidiagonal u.2,
            ∑ α ∈ Finset.antidiagonal w.1, ∑ β ∈ Finset.antidiagonal α.2,
              evalMapAt K A (Fin 2) (MvPolynomial.X 1) (θ u.1 (φ w.2 b))
                (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0)
                  (θ α.1 (φ β.1 a) (φ β.2 c))) =
          ∑ u ∈ Finset.antidiagonal m, ∑ w ∈ Finset.antidiagonal u.2,
            ∑ α ∈ Finset.antidiagonal w.2, ∑ β ∈ Finset.antidiagonal α.2,
              evalMapAt K A (Fin 2) (MvPolynomial.X 1) (θ u.1 (φ β.2 b))
                (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0)
                  (θ α.1 (φ β.1 a) (φ w.1 c))) :=
      Finset.sum_congr rfl fun u _ ↦ sum_antidiag3_rot (fun j k₁ k₂ k₃ ↦
        evalMapAt K A (Fin 2) (MvPolynomial.X 1) (θ u.1 (φ k₂ b))
          (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (θ j (φ k₁ a) (φ k₃ c)))) u.2
    rw [hflip_aux (MvPolynomial.X 0) a b, hleft_aux (MvPolynomial.X 0) (MvPolynomial.X 1) a b,
      hflip_aux (MvPolynomial.X 1) b a, hswap3,
      hleft_aux (MvPolynomial.X 1) (MvPolynomial.X 0) b a, hswap4,
      sum_antidiag4_right (fun i j k₁ k₂ k₃ ↦
        evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) ((θ i).toBilin.flip (φ k₁ c))
          (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (θ j (φ k₂ a) (φ k₃ b)))) m,
      sum_antidiag4_left (fun i j k₁ k₂ k₃ ↦
        evalMapAt K A (Fin 2) (MvPolynomial.X 0) (θ i (φ k₃ a))
          (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (θ j (φ k₁ b) (φ k₂ c)))) m,
      sum_antidiag4_right (fun i j k₁ k₂ k₃ ↦
        evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) ((θ i).toBilin.flip (φ k₁ c))
          (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (θ j (φ k₃ b) (φ k₂ a)))) m,
      sum_antidiag4_right (fun i j k₁ k₂ k₃ ↦
        evalMapAt K A (Fin 2) (MvPolynomial.X 1) (θ i (φ k₃ b))
          (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (θ j (φ k₂ a) (φ k₁ c)))) m]
    simp_rw [← Finset.sum_sub_distrib]
    have hcoe : ∀ (c : LeftSymmTwoCochain K A A) (x : A), c x = c.toBilin x :=
      fun c x ↦ LinearMap.ext fun y ↦ (LeftSymmTwoCochain.toBilin_apply c x y).symm
    have hterm :
        ∀ (t ij rk xy : ℕ × ℕ),
          (evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
              ((θ ij.1).toBilin.flip (φ rk.2 c))
              (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (θ xy.1 (φ t.2 a) (φ xy.2 b))) -
            evalMapAt K A (Fin 2) (MvPolynomial.X 0) (θ ij.1 (φ t.2 a))
              (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (θ xy.1 (φ xy.2 b) (φ rk.2 c)))) -
          (evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
              ((θ ij.1).toBilin.flip (φ rk.2 c))
              (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (θ xy.1 (φ xy.2 b) (φ t.2 a))) -
            evalMapAt K A (Fin 2) (MvPolynomial.X 1) (θ ij.1 (φ xy.2 b))
              (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (θ xy.1 (φ t.2 a) (φ rk.2 c)))) =
          leftSymmAssocCross (θ ij.1).toBilin (θ xy.1).toBilin
            (φ t.2 a) (φ xy.2 b) (φ rk.2 c) := by
      intro _ _ _ _
      simp only [leftSymmAssocCross_def, LeftSymmTwoCochain.toBilin_apply, hcoe]
    trans ∑ t ∈ Finset.antidiagonal m, ∑ ij ∈ Finset.antidiagonal t.1,
        ∑ rk ∈ Finset.antidiagonal ij.2, ∑ xy ∈ Finset.antidiagonal rk.1,
          leftSymmAssocCross (θ ij.1).toBilin (θ xy.1).toBilin
            (φ t.2 a) (φ xy.2 b) (φ rk.2 c)
    · exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun ij _ ↦
        Finset.sum_congr rfl fun rk _ ↦ Finset.sum_congr rfl fun xy _ ↦ hterm t ij rk xy
    rw [← sum_antidiag4_right (fun i j k₁ k₂ k₃ ↦
      leftSymmAssocCross (θ i).toBilin (θ j).toBilin (φ k₂ a) (φ k₃ b) (φ k₁ c)) m]
    rw [sum_antidiagonal_swap' (fun u₁ u₂ ↦
      ∑ w ∈ Finset.antidiagonal u₂, ∑ α ∈ Finset.antidiagonal w.2, ∑ β ∈ Finset.antidiagonal α.2,
        leftSymmAssocCross (θ u₁).toBilin (θ α.1).toBilin (φ β.1 a) (φ β.2 b) (φ w.1 c)) m]
    rw [sum_antidiagonal_assoc' (fun w₁ w₂ u₂ ↦
      ∑ α ∈ Finset.antidiagonal w₂, ∑ β ∈ Finset.antidiagonal α.2,
        leftSymmAssocCross (θ u₂).toBilin (θ α.1).toBilin (φ β.1 a) (φ β.2 b) (φ w₁ c)) m]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [sum_antidiagonal_swap' (fun q₁ q₂ ↦
      ∑ α ∈ Finset.antidiagonal q₁, ∑ β ∈ Finset.antidiagonal α.2,
        leftSymmAssocCross (θ q₂).toBilin (θ α.1).toBilin (φ β.1 a) (φ β.2 b) (φ s.1 c)) s.2]
    rw [← sum_antidiagonal_assoc' (fun w₁ α₁ α₂ ↦
      ∑ β ∈ Finset.antidiagonal α₂,
        leftSymmAssocCross (θ w₁).toBilin (θ α₁).toBilin (φ β.1 a) (φ β.2 b) (φ s.1 c)) s.2]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun β _ ↦ hθ.2 b.1 _ _ _

/-- Theorem 5.5(1) (`main.tex:637`): for any formal $1$-parameter deformation $\theta_t$ of
$A$, the linear term $\theta_1$ is a $2$-cocycle in $Z^2(A, A)$ (Eq. (18), `main.tex:643`). -/
theorem isTwoCocycle_one_of_isFormalDeformation {θ : ℕ → LeftSymmTwoCochain K A A}
    (hθ : IsFormalDeformation θ) :
    IsLeftSymmTwoCocycle (θ 1) := by
  intro a b c
  have h1 := hθ.2 1 a b c
  have had1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [had1, Finset.sum_pair (by decide), hθ.1, thetaZero_toBilin] at h1
  exact h1

/-- Theorem 5.5(2) (explicit coboundary formula): if $\phi_t$ is a formal equivalence from
$(A[[t]], \theta'_t)$ to $(A[[t]], \theta_t)$, then
$\theta'_1 - \theta_1 = \delta \phi_1$ (`main.tex:650`). -/
theorem isFormalDeformationHom_one_sub_eq_coboundary
    {θ θ' : ℕ → LeftSymmTwoCochain K A A} {φ : ℕ → (A →ₗ[K[X]] A)}
    (hθ : IsFormalDeformation θ) (hθ' : IsFormalDeformation θ')
    (hφ : IsFormalDeformationHom θ θ' φ) :
    θ' 1 - θ 1 = leftSymmCoboundaryOne (φ 1) := by
  refine LeftSymmTwoCochain.ext fun a b ↦ ?_
  have h1 := hφ.2 1 a b
  have had1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have had0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
  rw [had1, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    had0, had1, Finset.sum_singleton, Finset.sum_pair (by decide)] at h1
  simp only [hφ.1, hθ.1, hθ'.1, thetaZero_apply, LinearMap.restrictScalars_id,
    polyMap_id_lin, LinearMap.id_apply] at h1
  rw [LeftSymmTwoCochain.sub_apply, leftSymmCoboundaryOne_apply, sub_eq_iff_eq_add]
  calc
    (θ' 1 a b : PolynomialModule K A) =
        (θ' 1 a b + PolynomialModule.map K ((φ 1).restrictScalars K)
          (LeftSymmetricConformalAlgebra.lprod (K := K) a b)) -
        PolynomialModule.map K ((φ 1).restrictScalars K)
          (LeftSymmetricConformalAlgebra.lprod (K := K) a b) := by abel
    _ = (LeftSymmetricConformalAlgebra.lprod (K := K) a (φ 1 b) +
          LeftSymmetricConformalAlgebra.lprod (K := K) (φ 1 a) b + θ 1 a b) -
        PolynomialModule.map K ((φ 1).restrictScalars K)
          (LeftSymmetricConformalAlgebra.lprod (K := K) a b) := by rw [h1]
    _ = LeftSymmetricConformalAlgebra.lprod (K := K) (φ 1 a) b +
          LeftSymmetricConformalAlgebra.lprod (K := K) a (φ 1 b) -
          PolynomialModule.map K ((φ 1).restrictScalars K)
            (LeftSymmetricConformalAlgebra.lprod (K := K) a b) + θ 1 a b := by abel

/-- Theorem 5.5(2): equivalent formal $1$-parameter deformations differ at first order by a
$2$-coboundary $\theta'_1 - \theta_1 = \delta \phi_1$. -/
theorem equivalent_formalDeformations_sub_one_eq_coboundary
    {θ θ' : ℕ → LeftSymmTwoCochain K A A}
    (hθ : IsFormalDeformation θ) (hθ' : IsFormalDeformation θ')
    (heq : AreEquivalentFormalDeformations θ θ') :
    ∃ N : A →ₗ[K[X]] A, θ' 1 - θ 1 = leftSymmCoboundaryOne N :=
  let ⟨φ, hφ⟩ := heq
  ⟨φ 1, isFormalDeformationHom_one_sub_eq_coboundary hθ hθ' hφ⟩

/-- Theorem 5.5(2) (`main.tex:637`): the cohomology class $[\theta_1] \in H^2(A, A)$
depends only on the equivalence class of the formal $1$-parameter deformation $\theta_t$. -/
theorem equivalent_formalDeformations_cohomologyClass_eq
    {θ θ' : ℕ → LeftSymmTwoCochain K A A}
    (hθ : IsFormalDeformation θ) (hθ' : IsFormalDeformation θ')
    (heq : AreEquivalentFormalDeformations θ θ') :
    (Submodule.Quotient.mk (⟨θ' 1, isTwoCocycle_one_of_isFormalDeformation hθ'⟩ :
        LeftSymmTwoCocycle K A) : LeftSymmSecondCohomology K A) =
      Submodule.Quotient.mk ⟨θ 1, isTwoCocycle_one_of_isFormalDeformation hθ⟩ := by
  rw [Submodule.Quotient.eq]
  obtain ⟨N, hN⟩ := equivalent_formalDeformations_sub_one_eq_coboundary hθ hθ' heq
  exact ⟨N, hN⟩

end EquivalenceAndCohomology

end Papers.arxiv_2210_00466
