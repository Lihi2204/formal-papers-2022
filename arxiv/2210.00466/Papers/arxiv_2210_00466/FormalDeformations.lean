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

public import Papers.arxiv_2210_00466.FormalDeformationEquiv
public import Papers.arxiv_2210_00466.Modules

/-!
# All-Orders Formal Deformation Rigidity of Left-Symmetric Conformal Algebras

This module formalizes Theorem 5.6 of Zhao and Hou (*The cohomology of left-symmetric conformal
algebra and its applications*, `arXiv:2210.00466`, lines 654–665), under standard Lean axioms:

1. **Conjugation and step automorphisms**: `conjugateDeform`,
   `isFormalDeformationHom_conjugateDeform`, `stepHom`, `isTwoCocycle_lowest_nonzero`, and
   `conjugateDeform_stepHom_zero`.
2. **All-orders rigidity (Theorem 5.6, `main.tex:654`)**:
   `isTrivialFormalDeformation_of_subsingleton_cohomology`, showing that if $H^2(A, A) = 0$
   (`Subsingleton (LeftSymmSecondCohomology K A)`), then every formal $1$-parameter deformation
   $\theta_t$ of $A$ is equivalent to the trivial deformation $\theta_0$ via an infinite product
   $\Phi_t = \prod_{n \ge 1} (\mathrm{id}_A - \eta_n t^n)$ stabilized at each degree.
3. **Sharpness, sanity checks, and codomain analysis**:
   `exists_nontrivial_formalDeformation_nonrigid` (non-rigidity of the abelian conformal structure
   on `CurrentLeftSymm ℚ ℚ`), `isTrivialFormalDeformation_trivialPartial` (rigidity on
   `TrivialPartial ℚ`), `formalCoeffLprod`, and `exists_unbounded_lambda_degree_formalSeries`
   (showing why $(A[\lambda])[[t]]$ rather than $(A[[t]])[\lambda]$ is the codomain on unbounded
   formal series).

## Main declarations

- `Papers.arxiv_2210_00466.conjugateDeform`,
  `Papers.arxiv_2210_00466.isFormalDeformationHom_conjugateDeform`
- `Papers.arxiv_2210_00466.stepHom`,
  `Papers.arxiv_2210_00466.isTwoCocycle_lowest_nonzero`
- `Papers.arxiv_2210_00466.isTrivialFormalDeformation_of_subsingleton_cohomology`
- `Papers.arxiv_2210_00466.exists_nontrivial_formalDeformation_nonrigid`,
  `Papers.arxiv_2210_00466.isTrivialFormalDeformation_trivialPartial`,
  `Papers.arxiv_2210_00466.formalCoeffLprod`,
  `Papers.arxiv_2210_00466.exists_unbounded_lambda_degree_formalSeries`
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section LocalHelpers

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

private lemma polyMap_zero_lin {K M N : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (Q : PolynomialModule K M) :
    PolynomialModule.map K (0 : M →ₗ[K] N) Q = 0 := by
  induction Q using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | single k m => simp

private lemma polyMap_id_lin {K M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] (Q : PolynomialModule K M) :
    PolynomialModule.map K (LinearMap.id : M →ₗ[K] M) Q = Q := by
  induction Q using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single k m => simp

private lemma polyMap_comp_lin {K M N P : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup P] [Module K P]
    (f : N →ₗ[K] P) (g : M →ₗ[K] N) (Q : PolynomialModule K M) :
    PolynomialModule.map K f (PolynomialModule.map K g Q) =
      PolynomialModule.map K (f.comp g) Q := by
  induction Q using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single k m => simp

private lemma polyMap_sum_lin {K M N : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {ι : Type*} (s : Finset ι) (f : ι → M →ₗ[K] N) (Q : PolynomialModule K M) :
    PolynomialModule.map K (∑ i ∈ s, f i) Q = ∑ i ∈ s, PolynomialModule.map K (f i) Q := by
  induction Q using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq, Finset.sum_add_distrib]
  | single k m =>
    ext j
    simp [Finsupp.single_apply]

private lemma polyMap_X_smul_lin {K M N : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : M →ₗ[K] N) (Q : PolynomialModule K M) :
    PolynomialModule.map K f ((Polynomial.X : K[X]) • Q) =
      (Polynomial.X : K[X]) • PolynomialModule.map K f Q := by
  simp only [PolynomialModule.map_smul, Algebra.algebraMap_self, Polynomial.map_id]

end LocalHelpers

section StepHom

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K[X] A]

/-- Elementary formal automorphism $\psi_t = \mathrm{id}_A + \eta t^m$ ($m \ge 1$). -/
def stepHom (m : ℕ) (η : A →ₗ[K[X]] A) (k : ℕ) : A →ₗ[K[X]] A :=
  if k = 0 then LinearMap.id else if k = m then η else 0

private lemma stepHom_zero {m : ℕ} (hm : 1 ≤ m) (η : A →ₗ[K[X]] A) :
    stepHom m η 0 = LinearMap.id := by
  have _ := hm
  simp [stepHom]

private lemma stepHom_lt {m k : ℕ} (hk0 : 1 ≤ k) (hkm : k < m) (η : A →ₗ[K[X]] A) :
    stepHom m η k = 0 := by
  have h1 : k ≠ 0 := by omega
  have h2 : k ≠ m := by omega
  simp [stepHom, h1, h2]

private lemma stepHom_self {m : ℕ} (hm : 1 ≤ m) (η : A →ₗ[K[X]] A) :
    stepHom m η m = η := by
  have h1 : m ≠ 0 := by omega
  simp [stepHom, h1]

private lemma formalEndInv_stepHom_lt {m k : ℕ} (hk0 : 1 ≤ k) (hkm : k < m)
    (η : A →ₗ[K[X]] A) :
    formalEndInv (stepHom m η) k = 0 := by
  cases k with
  | zero => omega
  | succ j =>
    rw [formalEndInv_succ, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [stepHom_lt (by omega) (by omega) η, LinearMap.zero_comp]

private lemma formalEndInv_stepHom_self {m : ℕ} (hm : 1 ≤ m) (η : A →ₗ[K[X]] A) :
    formalEndInv (stepHom m η) m = -η := by
  cases m with
  | zero => omega
  | succ j =>
    rw [formalEndInv_succ, Finset.sum_eq_single ⟨0, Nat.zero_lt_succ j⟩]
    · simp [stepHom_self hm η]
    · intro i _ hi0
      have hi : 1 ≤ i.1 := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
      rw [stepHom_lt (by omega) (by omega) η, LinearMap.zero_comp]
    · simp

end StepHom

section AllOrdersRigidity

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
  [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A]

/-- Conjugation $\theta'_t = \psi_t^{-1} \circ \theta_t \circ (\psi_t \otimes \psi_t)$
(`main.tex:662`). -/
def conjugateDeform (θ : ℕ → LeftSymmTwoCochain K A A)
    (ψ : ℕ → (A →ₗ[K[X]] A)) (n : ℕ) : LeftSymmTwoCochain K A A where
  toBilin :=
    { toFun := fun a ↦
        { toFun := fun b ↦
            ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
              ∑ r ∈ Finset.antidiagonal q.2,
                PolynomialModule.map K ((formalEndInv ψ p.1).restrictScalars K)
                  (θ q.1 (ψ r.1 a) (ψ r.2 b))
          map_add' := fun b₁ b₂ ↦ by simp only [map_add, Finset.sum_add_distrib]
          map_smul' := fun c b ↦ by
            simp only [RingHom.id_apply, LinearMap.map_smul_of_tower, map_smul,
              Finset.smul_sum] }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          LeftSymmTwoCochain.map_add_left, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ LinearMap.ext fun b ↦ by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.map_smul_of_tower,
          LeftSymmTwoCochain.map_smul_left, map_smul, LinearMap.smul_apply, Finset.smul_sum] }
  map_partial_left' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.map_smul,
      LeftSymmTwoCochain.map_partial_left, map_neg, polyMap_X_smul_lin,
      Finset.sum_neg_distrib, ← Finset.smul_sum]
  map_partial_right' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.map_smul,
      LeftSymmTwoCochain.map_partial_right, polyMap_shiftMul, map_sum]

omit [LeftSymmetricConformalAlgebra K A] in
theorem isFormalDeformationHom_conjugateDeform (θ : ℕ → LeftSymmTwoCochain K A A)
    {ψ : ℕ → (A →ₗ[K[X]] A)} (h0 : ψ 0 = LinearMap.id) :
    IsFormalDeformationHom θ (conjugateDeform θ ψ) ψ := by
  refine ⟨h0, fun n a b ↦ ?_⟩
  have hcomp := formalEndComp_formalEndInv_right h0
  calc
    ∑ u ∈ Finset.antidiagonal n,
        PolynomialModule.map K ((ψ u.1).restrictScalars K) (conjugateDeform θ ψ u.2 a b)
      = ∑ u ∈ Finset.antidiagonal n, ∑ p ∈ Finset.antidiagonal u.2,
          ∑ q ∈ Finset.antidiagonal p.2, ∑ r ∈ Finset.antidiagonal q.2,
            PolynomialModule.map K (((ψ u.1).restrictScalars K).comp
              ((formalEndInv ψ p.1).restrictScalars K)) (θ q.1 (ψ r.1 a) (ψ r.2 b)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        change PolynomialModule.map K ((ψ u.1).restrictScalars K)
            (∑ p ∈ Finset.antidiagonal u.2, ∑ q ∈ Finset.antidiagonal p.2,
              ∑ r ∈ Finset.antidiagonal q.2,
                PolynomialModule.map K ((formalEndInv ψ p.1).restrictScalars K)
                  (θ q.1 (ψ r.1 a) (ψ r.2 b))) = _
        simp_rw [map_sum, polyMap_comp_lin]
    _ = ∑ s ∈ Finset.antidiagonal n, ∑ t ∈ Finset.antidiagonal s.1,
          ∑ q ∈ Finset.antidiagonal s.2, ∑ r ∈ Finset.antidiagonal q.2,
            PolynomialModule.map K (((ψ t.1).restrictScalars K).comp
              ((formalEndInv ψ t.2).restrictScalars K)) (θ q.1 (ψ r.1 a) (ψ r.2 b)) :=
        (sum_antidiagonal_assoc' (fun u₁ p₁ p₂ ↦
          ∑ q ∈ Finset.antidiagonal p₂, ∑ r ∈ Finset.antidiagonal q.2,
            PolynomialModule.map K (((ψ u₁).restrictScalars K).comp
              ((formalEndInv ψ p₁).restrictScalars K)) (θ q.1 (ψ r.1 a) (ψ r.2 b))) n).symm
    _ = ∑ s ∈ Finset.antidiagonal n,
          PolynomialModule.map K ((formalEndComp ψ (formalEndInv ψ) s.1).restrictScalars K)
            (∑ q ∈ Finset.antidiagonal s.2, ∑ r ∈ Finset.antidiagonal q.2,
              θ q.1 (ψ r.1 a) (ψ r.2 b)) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hres : (formalEndComp ψ (formalEndInv ψ) s.1).restrictScalars K =
            ∑ t ∈ Finset.antidiagonal s.1,
              ((ψ t.1).restrictScalars K).comp ((formalEndInv ψ t.2).restrictScalars K) := by
          ext x; simp [formalEndComp_apply]
        rw [hres, polyMap_sum_lin]
        simp_rw [map_sum]
    _ = ∑ q ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal q.2,
          θ q.1 (ψ r.1 a) (ψ r.2 b) := by
        rw [hcomp, Finset.sum_eq_single (0, n)]
        · simp [polyMap_id_lin]
        · rintro ⟨i, j⟩ hij hne
          rw [Finset.mem_antidiagonal] at hij
          cases i with
          | zero => exact False.elim (hne (Prod.ext rfl (by omega)))
          | succ _ => simp [polyMap_zero_lin]
        · simp [Finset.mem_antidiagonal]

/-- If $\theta_k = 0$ for all $1 \le k < m$ ($m \ge 1$), then $\theta_m$ is a $2$-cocycle. -/
theorem isTwoCocycle_lowest_nonzero {θ : ℕ → LeftSymmTwoCochain K A A}
    (hθ : IsFormalDeformation θ) {m : ℕ} (hm : 1 ≤ m)
    (hlow : ∀ k, 1 ≤ k → k < m → θ k = 0) :
    IsLeftSymmTwoCocycle (θ m) := by
  intro a b c
  have h := hθ.2 m a b c
  have hsub : ({(0, m), (m, 0)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal m := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [Finset.mem_antidiagonal]
  rw [← Finset.sum_subset hsub] at h
  · rw [Finset.sum_pair (by intro heq; have := (Prod.mk.inj heq).1; omega),
      hθ.1, thetaZero_toBilin] at h
    exact h
  · rintro ⟨i, j⟩ hij hnot
    rw [Finset.mem_antidiagonal] at hij
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hi0 : i ≠ 0 := fun h ↦ hnot.1 (Prod.ext h (by omega))
    have him : i ≠ m := fun h ↦ hnot.2 (Prod.ext h (by omega))
    rw [hlow i (by omega) (by omega)]
    change leftSymmAssocCross (0 : A →ₗ[K] A →ₗ[K] PolynomialModule K A) _ a b c = 0
    exact leftSymmAssocCross_zero_left _ a b c

private lemma conjugateDeform_stepHom_zero {θ : ℕ → LeftSymmTwoCochain K A A}
    (h0 : θ 0 = thetaZero K A) {m : ℕ} (hm : 1 ≤ m)
    (hlow : ∀ k, 1 ≤ k → k < m → θ k = 0) {η₀ : A →ₗ[K[X]] A}
    (hcob : θ m = leftSymmCoboundaryOne η₀) :
    ∀ k, 1 ≤ k → k ≤ m → conjugateDeform θ (stepHom m (-η₀)) k = 0 := by
  let ψ := stepHom m (-η₀)
  intro k hk1 hkm
  refine LeftSymmTwoCochain.ext fun a b ↦ ?_
  change ∑ p ∈ Finset.antidiagonal k, ∑ q ∈ Finset.antidiagonal p.2,
      ∑ r ∈ Finset.antidiagonal q.2,
        PolynomialModule.map K ((formalEndInv ψ p.1).restrictScalars K)
          (θ q.1 (ψ r.1 a) (ψ r.2 b)) = 0
  by_cases hlt : k < m
  · refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦
      Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_antidiagonal] at hp hq hr
    by_cases hp1 : p.1 = 0
    · by_cases hr1 : r.1 = 0
      · by_cases hr2 : r.2 = 0
        · have hq1 : 1 ≤ q.1 ∧ q.1 < m := ⟨by omega, by omega⟩
          rw [hlow q.1 hq1.1 hq1.2]
          simp
        · have hr2' : stepHom m (-η₀) r.2 = 0 := stepHom_lt (by omega) (by omega) (-η₀)
          change PolynomialModule.map K _ (θ q.1 _ (stepHom m (-η₀) r.2 b)) = 0
          rw [hr2', LinearMap.zero_apply, LeftSymmTwoCochain.map_zero_right, map_zero]
      · have hr1' : stepHom m (-η₀) r.1 = 0 := stepHom_lt (by omega) (by omega) (-η₀)
        change PolynomialModule.map K _ (θ q.1 (stepHom m (-η₀) r.1 a) _) = 0
        rw [hr1', LinearMap.zero_apply, LeftSymmTwoCochain.map_zero_left, map_zero]
    · have hp1' : formalEndInv (stepHom m (-η₀)) p.1 = 0 :=
        formalEndInv_stepHom_lt (by omega) (by omega) (-η₀)
      change PolynomialModule.map K ((formalEndInv (stepHom m (-η₀)) p.1).restrictScalars K) _ = 0
      rw [hp1', LinearMap.restrictScalars_zero, polyMap_zero_lin]
  · have hkeq : k = m := by omega
    subst k
    have houter :
        ∑ p ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal p.2,
            ∑ r ∈ Finset.antidiagonal q.2,
              PolynomialModule.map K ((formalEndInv ψ p.1).restrictScalars K)
                (θ q.1 (ψ r.1 a) (ψ r.2 b)) =
          PolynomialModule.map K ((formalEndInv ψ m).restrictScalars K) (θ 0 (ψ 0 a) (ψ 0 b)) +
            ∑ q ∈ Finset.antidiagonal m, ∑ r ∈ Finset.antidiagonal q.2,
              PolynomialModule.map K ((formalEndInv ψ 0).restrictScalars K)
                (θ q.1 (ψ r.1 a) (ψ r.2 b)) := by
      have hsub : ({(m, 0), (0, m)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal m := by
        intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
        · simp
        · rw [Finset.mem_singleton] at hp'; subst hp'; simp
      rw [← Finset.sum_subset hsub, Finset.sum_pair (by intro h; have := (Prod.mk.inj h).1; omega)]
      · simp
      · rintro ⟨i, j⟩ hij hnot
        rw [Finset.mem_antidiagonal] at hij
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hi0 : i ≠ 0 := fun h ↦ hnot.2 (Prod.ext h (by omega))
        have him : i ≠ m := fun h ↦ hnot.1 (Prod.ext h (by omega))
        have hinv0 : formalEndInv ψ i = 0 := formalEndInv_stepHom_lt (by omega) (by omega) (-η₀)
        refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
        rw [hinv0, LinearMap.restrictScalars_zero, polyMap_zero_lin]
    have hmid :
        ∑ q ∈ Finset.antidiagonal m, ∑ r ∈ Finset.antidiagonal q.2,
            PolynomialModule.map K ((formalEndInv ψ 0).restrictScalars K)
              (θ q.1 (ψ r.1 a) (ψ r.2 b)) =
          PolynomialModule.map K ((formalEndInv ψ 0).restrictScalars K) (θ m (ψ 0 a) (ψ 0 b)) +
            ∑ r ∈ Finset.antidiagonal m,
              PolynomialModule.map K ((formalEndInv ψ 0).restrictScalars K)
                (θ 0 (ψ r.1 a) (ψ r.2 b)) := by
      have hsub : ({(m, 0), (0, m)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal m := by
        intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
        · simp
        · rw [Finset.mem_singleton] at hp'; subst hp'; simp
      rw [← Finset.sum_subset hsub, Finset.sum_pair (by intro h; have := (Prod.mk.inj h).1; omega)]
      · simp
      · rintro ⟨i, j⟩ hij hnot
        rw [Finset.mem_antidiagonal] at hij
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hi0 : i ≠ 0 := fun h ↦ hnot.2 (Prod.ext h (by omega))
        have him : i ≠ m := fun h ↦ hnot.1 (Prod.ext h (by omega))
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [hlow i (by omega) (by omega)]
        simp
    have hinner :
        ∑ r ∈ Finset.antidiagonal m,
            PolynomialModule.map K ((formalEndInv ψ 0).restrictScalars K)
              (θ 0 (ψ r.1 a) (ψ r.2 b)) =
          PolynomialModule.map K ((formalEndInv ψ 0).restrictScalars K) (θ 0 (ψ m a) (ψ 0 b)) +
            PolynomialModule.map K ((formalEndInv ψ 0).restrictScalars K)
              (θ 0 (ψ 0 a) (ψ m b)) := by
      have hsub : ({(m, 0), (0, m)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal m := by
        intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
        · simp
        · rw [Finset.mem_singleton] at hp'; subst hp'; simp
      rw [← Finset.sum_subset hsub, Finset.sum_pair (by intro h; have := (Prod.mk.inj h).1; omega)]
      · rintro ⟨i, j⟩ hij hnot
        rw [Finset.mem_antidiagonal] at hij
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hi0 : i ≠ 0 := fun h ↦ hnot.2 (Prod.ext h (by omega))
        have him : i ≠ m := fun h ↦ hnot.1 (Prod.ext h (by omega))
        have hψi : ψ i = 0 := stepHom_lt (by omega) (by omega) (-η₀)
        rw [hψi, LinearMap.zero_apply, LeftSymmTwoCochain.map_zero_left, map_zero]
    rw [houter, hmid, hinner]
    have hψ0 : ψ 0 = LinearMap.id := stepHom_zero hm (-η₀)
    have hψm : ψ m = -η₀ := stepHom_self hm (-η₀)
    have hinv_m : formalEndInv ψ m = η₀ := by
      rw [formalEndInv_stepHom_self hm (-η₀), neg_neg]
    rw [formalEndInv_zero, hinv_m, hψ0, hψm, h0, hcob]
    simp only [LinearMap.restrictScalars_id, polyMap_id_lin, LinearMap.id_apply,
      LinearMap.neg_apply, thetaZero_apply, LeftSymmTwoCochain.map_neg_left,
      LeftSymmTwoCochain.map_neg_right, leftSymmCoboundaryOne_apply]
    abel

section StateDef
variable (K A)

private structure RigidityState
    (θ₀ : ℕ → LeftSymmTwoCochain K A A) (m : ℕ) where
  deform : ℕ → LeftSymmTwoCochain K A A
  hom : ℕ → (A →ₗ[K[X]] A)
  isDeform : IsFormalDeformation deform
  isHom : IsFormalDeformationHom θ₀ deform hom
  vanish : ∀ k, 1 ≤ k → k ≤ m → deform k = 0

end StateDef

private def rigidityStep (hsub : Subsingleton (LeftSymmSecondCohomology K A))
    {θ₀ : ℕ → LeftSymmTwoCochain K A A} (hθ₀ : IsFormalDeformation θ₀) :
    ∀ m : ℕ, RigidityState K A θ₀ m
  | 0 =>
    { deform := θ₀
      hom := formalEndId K A
      isDeform := hθ₀
      isHom := IsFormalDeformationHom.refl θ₀
      vanish := fun k hk1 hk0 ↦ by omega }
  | m + 1 =>
    let st := rigidityStep hsub hθ₀ m
    have hcoc : IsLeftSymmTwoCocycle (st.deform (m + 1)) :=
      isTwoCocycle_lowest_nonzero st.isDeform (by omega)
        (fun k hk1 hkm ↦ st.vanish k hk1 (by omega))
    have hmem : (⟨st.deform (m + 1), hcoc⟩ : LeftSymmTwoCocycle K A) ∈
        LeftSymmTwoCoboundarySubmodule K A := by
      rw [← Submodule.Quotient.mk_eq_zero]
      exact hsub.elim _ 0
    let η₀ := Classical.choose hmem
    have hη₀ : st.deform (m + 1) = leftSymmCoboundaryOne η₀ := Classical.choose_spec hmem
    let ψ := stepHom (m + 1) (-η₀)
    have hψ0 : ψ 0 = LinearMap.id := stepHom_zero (by omega) (-η₀)
    have hψhom : IsFormalDeformationHom st.deform (conjugateDeform st.deform ψ) ψ :=
      isFormalDeformationHom_conjugateDeform st.deform hψ0
    { deform := conjugateDeform st.deform ψ
      hom := formalEndComp st.hom ψ
      isDeform := st.isDeform.of_hom hψhom
      isHom := st.isHom.comp hψhom
      vanish := conjugateDeform_stepHom_zero st.isDeform.1 (by omega)
        (fun k hk1 hkm ↦ st.vanish k hk1 (by omega)) hη₀ }

private lemma rigidityStep_hom_stable (hsub : Subsingleton (LeftSymmSecondCohomology K A))
    {θ₀ : ℕ → LeftSymmTwoCochain K A A} (hθ₀ : IsFormalDeformation θ₀)
    (m k : ℕ) (hkm : k ≤ m) :
    (rigidityStep hsub hθ₀ (m + 1)).hom k = (rigidityStep hsub hθ₀ m).hom k := by
  change formalEndComp (rigidityStep hsub hθ₀ m).hom (stepHom (m + 1) _) k = _
  rw [formalEndComp_apply, Finset.sum_eq_single (k, 0)]
  · simp [stepHom]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hj0 : j ≠ 0 := fun h ↦ hne (Prod.ext (by omega) h)
    have hjm : j < m + 1 := by omega
    rw [stepHom_lt (by omega) hjm _, LinearMap.comp_zero]
  · simp [Finset.mem_antidiagonal]

private lemma rigidityStep_hom_eq_diag (hsub : Subsingleton (LeftSymmSecondCohomology K A))
    {θ₀ : ℕ → LeftSymmTwoCochain K A A} (hθ₀ : IsFormalDeformation θ₀)
    {n k : ℕ} (hkn : k ≤ n) :
    (rigidityStep hsub hθ₀ n).hom k = (rigidityStep hsub hθ₀ k).hom k := by
  induction n with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; rfl
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hkn with hlt | rfl
    · rw [rigidityStep_hom_stable hsub hθ₀ m k (by omega), ih (by omega)]
    · rfl

/-- Theorem 5.6 (`main.tex:654`): if $H^2(A, A) = 0$
(`Subsingleton (LeftSymmSecondCohomology K A)`), then every formal $1$-parameter deformation
$\theta_t$ of $A$ is equivalent to the trivial deformation $\theta_0$. -/
theorem isTrivialFormalDeformation_of_subsingleton_cohomology
    (hsub : Subsingleton (LeftSymmSecondCohomology K A))
    {θ : ℕ → LeftSymmTwoCochain K A A} (hθ : IsFormalDeformation θ) :
    IsTrivialFormalDeformation θ := by
  let Φ : ℕ → (A →ₗ[K[X]] A) := fun n ↦ (rigidityStep hsub hθ n).hom n
  have hΦ : IsFormalDeformationHom θ (trivialFormalDeform K A) Φ := by
    refine ⟨(rigidityStep hsub hθ 0).isHom.1, fun n a b ↦ ?_⟩
    have hn := (rigidityStep hsub hθ n).isHom.2 n a b
    have hlhs :
        ∑ p ∈ Finset.antidiagonal n,
            PolynomialModule.map K ((Φ p.1).restrictScalars K)
              (trivialFormalDeform K A p.2 a b) =
          ∑ p ∈ Finset.antidiagonal n,
            PolynomialModule.map K
              (((rigidityStep hsub hθ n).hom p.1).restrictScalars K)
              ((rigidityStep hsub hθ n).deform p.2 a b) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      have hhom : Φ p.1 = (rigidityStep hsub hθ n).hom p.1 :=
        (rigidityStep_hom_eq_diag hsub hθ (by omega)).symm
      have hdef : trivialFormalDeform K A p.2 = (rigidityStep hsub hθ n).deform p.2 := by
        cases h : p.2 with
        | zero =>
          rw [trivialFormalDeform_zero, (rigidityStep hsub hθ n).isDeform.1]
        | succ j =>
          rw [trivialFormalDeform_succ,
            (rigidityStep hsub hθ n).vanish (j + 1) (by omega) (by omega)]
      rw [hhom, hdef]
    have hrhs :
        ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
            θ p.1 (Φ q.1 a) (Φ q.2 b) =
          ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
            θ p.1 ((rigidityStep hsub hθ n).hom q.1 a)
              ((rigidityStep hsub hθ n).hom q.2 b) := by
      refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Finset.mem_antidiagonal] at hp hq
      dsimp only [Φ]
      conv_rhs =>
        rw [rigidityStep_hom_eq_diag hsub hθ (k := q.1) (by omega),
          rigidityStep_hom_eq_diag hsub hθ (k := q.2) (by omega)]
    rw [hlhs, hrhs]
    exact hn
  exact ⟨formalEndInv Φ, hΦ.symm⟩

end AllOrdersRigidity

section NonVacuityAndObstruction

/-- Non-vacuity and sharpness of Theorem 5.6: on the abelian left-symmetric conformal algebra on
`CurrentLeftSymm ℚ ℚ` (with zero $\lambda$-product), the current $\lambda$-product
`currentLprod ℚ ℚ` defines a genuine formal $1$-parameter deformation $\theta_t = t \omega_1$
that is **not** equivalent to the trivial deformation. -/
theorem exists_nontrivial_formalDeformation_nonrigid :
    ∃ (inst : LeftSymmetricConformalAlgebra ℚ (CurrentLeftSymm ℚ ℚ))
      (θ : ℕ → LeftSymmTwoCochain ℚ (CurrentLeftSymm ℚ ℚ) (CurrentLeftSymm ℚ ℚ)),
      @IsFormalDeformation ℚ (CurrentLeftSymm ℚ ℚ) _ _ _ _ _ inst θ ∧
        ¬ @IsTrivialFormalDeformation ℚ (CurrentLeftSymm ℚ ℚ) _ _ _ _ _ inst θ := by
  let _ : LeftPreLieRing ℚ :=
    { assoc_symm' := fun x y z ↦ by simp [associator]; ring }
  let _ : LeftPreLieAlgebra ℚ ℚ := {}
  let instCur : LeftSymmetricConformalAlgebra ℚ (CurrentLeftSymm ℚ ℚ) :=
    CurrentLeftSymm.instLeftSymmetricConformalAlgebra ℚ ℚ
  let instZero : LeftSymmetricConformalAlgebra ℚ (CurrentLeftSymm ℚ ℚ) :=
    { lprod := 0
      lprod_partial_left := fun _ _ ↦ by simp
      lprod_partial_right := fun _ _ ↦ by simp
      lprod_assoc_symm := fun _ _ _ ↦ by simp }
  let ω₁ : LeftSymmTwoCochain ℚ (CurrentLeftSymm ℚ ℚ) (CurrentLeftSymm ℚ ℚ) :=
    { toBilin := currentLprod ℚ ℚ
      map_partial_left' := instCur.lprod_partial_left
      map_partial_right' := instCur.lprod_partial_right }
  let θ : ℕ → LeftSymmTwoCochain ℚ (CurrentLeftSymm ℚ ℚ) (CurrentLeftSymm ℚ ℚ)
    | 0 => @thetaZero ℚ (CurrentLeftSymm ℚ ℚ) _ _ _ _ _ instZero
    | 1 => ω₁
    | _ + 2 => 0
  have hθ0 : θ 0 = 0 := by ext a b; rfl
  have hz : (0 : LeftSymmTwoCochain ℚ (CurrentLeftSymm ℚ ℚ) (CurrentLeftSymm ℚ ℚ)).toBilin = 0 :=
    rfl
  have hθ_def : @IsFormalDeformation ℚ (CurrentLeftSymm ℚ ℚ) _ _ _ _ _ instZero θ := by
    refine ⟨rfl, fun n a b c ↦ ?_⟩
    cases n with
    | zero =>
      simp [hθ0, hz, leftSymmAssocCross_zero_left]
    | succ m =>
      cases m with
      | zero =>
        have had1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
        rw [had1, Finset.sum_pair (by decide)]
        simp [hθ0, hz, leftSymmAssocCross_zero_left, leftSymmAssocCross_zero_right]
      | succ k =>
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        rcases p with ⟨i, j⟩
        rcases i with _ | _ | i'
        · simp [hθ0, hz, leftSymmAssocCross_zero_left]
        · rcases j with _ | _ | j'
          · omega
          · have hk0 : k = 0 := by omega
            subst hk0
            exact sub_eq_zero.mpr (instCur.lprod_assoc_symm a b c)
          · simp [θ, hz, leftSymmAssocCross_zero_right]
        · simp [θ, hz, leftSymmAssocCross_zero_left]
  refine ⟨instZero, θ, hθ_def, ?_⟩
  rintro ⟨φ, hφ⟩
  have hcob := @isFormalDeformationHom_one_sub_eq_coboundary ℚ (CurrentLeftSymm ℚ ℚ)
    _ _ _ _ _ instZero
    (@trivialFormalDeform ℚ (CurrentLeftSymm ℚ ℚ) _ _ _ _ _ instZero) θ φ
    (@isFormalDeformation_trivial ℚ (CurrentLeftSymm ℚ ℚ) _ _ _ _ _ instZero)
    hθ_def hφ
  have h1 := congrArg (fun ω ↦ ω (CurrentLeftSymm.tmul 1 1) (CurrentLeftSymm.tmul 1 1)) hcob
  have hl0 : @LeftSymmetricConformalAlgebra.lprod ℚ (CurrentLeftSymm ℚ ℚ) _ _ _ _ _ instZero = 0 :=
    rfl
  simp only [θ, trivialFormalDeform_succ, sub_zero, leftSymmCoboundaryOne_apply, hl0,
    LinearMap.zero_apply, add_zero, map_zero] at h1
  have hval : ω₁ (CurrentLeftSymm.tmul 1 1) (CurrentLeftSymm.tmul 1 1) =
      PolynomialModule.single ℚ 0 (CurrentLeftSymm.tmul 1 1) := by
    change currentLprod ℚ ℚ (CurrentLeftSymm.tmul 1 1) (CurrentLeftSymm.tmul 1 1) = _
    rw [currentLprod_tmul]
    simp
  rw [hval] at h1
  have he0 : (CurrentLeftSymm.tmul (1 : ℚ[X]) (1 : ℚ)) ≠ 0 := by
    intro h0
    have hlin := congrArg (fun x : CurrentLeftSymm ℚ ℚ ↦ TensorProduct.rid ℚ ℚ[X] x.val) h0
    rw [CurrentLeftSymm.tmul_val] at hlin
    simp at hlin
  exact he0 (by
    simpa using congrArg
      (fun P : PolynomialModule ℚ (CurrentLeftSymm ℚ ℚ) ↦ P.coeff 0) h1)

private lemma polyModule_coeff_X_smul {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    (Q : PolynomialModule K M) (j : ℕ) :
    ((Polynomial.X : K[X]) • Q).coeff (j + 1) = Q.coeff j := by
  induction Q using PolynomialModule.induction_linear with
  | zero => simp
  | add u v hu hv => simp [PolynomialModule.coeff_add, hu, hv]
  | single r c =>
    rw [← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_single,
      one_smul, PolynomialModule.coeff_single, PolynomialModule.coeff_single]
    by_cases hr : r = j
    · subst hr
      rw [show (1 + r) = r + 1 by omega, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · have hne : 1 + r ≠ j + 1 := by omega
      rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_of_ne (Ne.symm hr)]

/-- Sanity check of Theorem 5.6 on `TrivialPartial ℚ`: since $H^2(A, A) = 0$ on the zero
left-symmetric conformal algebra `TrivialPartial ℚ`, every formal $1$-parameter deformation is
trivial. -/
theorem isTrivialFormalDeformation_trivialPartial :
    let _ : LeftSymmetricConformalAlgebra ℚ (TrivialPartial ℚ) :=
      { lprod := 0
        lprod_partial_left := fun _ _ ↦ by simp
        lprod_partial_right := fun _ _ ↦ by simp
        lprod_assoc_symm := fun _ _ _ ↦ by simp }
    ∀ {θ : ℕ → LeftSymmTwoCochain ℚ (TrivialPartial ℚ) (TrivialPartial ℚ)},
      IsFormalDeformation θ → IsTrivialFormalDeformation θ := by
  intro instTP θ hθ
  refine isTrivialFormalDeformation_of_subsingleton_cohomology ?_ hθ
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  induction q₁ using Submodule.Quotient.induction_on with
  | H c₁ =>
    induction q₂ using Submodule.Quotient.induction_on with
    | H c₂ =>
      rw [Submodule.Quotient.eq]
      have hzero : ∀ (ω : LeftSymmTwoCochain ℚ (TrivialPartial ℚ) (TrivialPartial ℚ))
          (x y : TrivialPartial ℚ), ω x y = 0 := by
        intro ω x y
        have hX : ((Polynomial.X : ℚ[X]) • ω x y) = 0 := by
          have h := (ω.map_partial_left x y).symm
          rw [trivialPartial_X_smul, ω.map_zero_left] at h
          exact neg_eq_zero.mp h
        refine PolynomialModule.coeff_injective (Finsupp.ext fun j ↦ ?_)
        rw [← polyModule_coeff_X_smul (ω x y) j, hX]
        simp
      have hl0 : @LeftSymmetricConformalAlgebra.lprod ℚ (TrivialPartial ℚ) _ _ _ _ _ instTP = 0 :=
        rfl
      refine ⟨0, LeftSymmTwoCochain.ext fun a b ↦ ?_⟩
      rw [Submodule.coe_sub, LeftSymmTwoCochain.sub_apply, hzero c₁.1 a b, hzero c₂.1 a b,
        sub_zero, leftSymmCoboundaryOne_apply]
      simp [hl0]

/-- Coefficient at $t^n \lambda^k$ of the formal Cauchy-convolved $\lambda$-product of two
power series `x y : FormalDeformSpace K A`. -/
@[expose]
def formalCoeffLprod {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A]
    (n k : ℕ) (x y : FormalDeformSpace K A) : A :=
  ∑ p ∈ Finset.antidiagonal n,
    (LeftSymmetricConformalAlgebra.lprod (K := K)
      (FormalDeformSpace.coeffSeries K A p.1 x)
      (FormalDeformSpace.coeffSeries K A p.2 y)).coeff k

/-- Codomain obstruction: whenever $A$ has a nonzero $\lambda$-product $a_\lambda b \neq 0$,
applying the formal $\lambda$-product to the unbounded power series
$x(t) = \sum_{n \ge 0} (\partial^n a) t^n \in A[[t]]$ and $y(t) = b \in A[[t]]$ yields
coefficients of arbitrarily high $\lambda$-degree as $n \to \infty$, so the product lives in
$(A[\lambda])[[t]]$ rather than $(A[[t]])[\lambda]$. -/
theorem exists_unbounded_lambda_degree_formalSeries {K A : Type*} [CommRing K]
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    [LeftSymmetricConformalAlgebra K A]
    (hne : ∃ a b : A, LeftSymmetricConformalAlgebra.lprod (K := K) a b ≠ 0) :
    ∃ x y : FormalDeformSpace K A, ∀ D : ℕ, ∃ n k : ℕ, D ≤ k ∧ formalCoeffLprod n k x y ≠ 0 := by
  obtain ⟨a, b, hab⟩ := hne
  have hk₀ : ∃ k₀ : ℕ, (LeftSymmetricConformalAlgebra.lprod (K := K) a b).coeff k₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hab (PolynomialModule.coeff_injective (Finsupp.ext hall))
  obtain ⟨k₀, hk₀⟩ := hk₀
  let x : FormalDeformSpace K A :=
    FormalDeformSpace.ofFn K A fun n ↦ (Polynomial.X : K[X]) ^ n • a
  let y : FormalDeformSpace K A := FormalDeformSpace.constSeries K A b
  refine ⟨x, y, fun D ↦ ⟨D, D + k₀, Nat.le_add_right D k₀, ?_⟩⟩
  rw [formalCoeffLprod, Finset.sum_eq_single (D, 0)]
  · simp only [x, y, FormalDeformSpace.coeffSeries_ofFn, FormalDeformSpace.coeffSeries_constSeries,
      ↓reduceIte]
    have hpow : ∀ m : ℕ,
        LeftSymmetricConformalAlgebra.lprod (K := K) ((Polynomial.X : K[X]) ^ m • a) b =
          (-Polynomial.X : K[X]) ^ m • LeftSymmetricConformalAlgebra.lprod (K := K) a b := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_smul, LeftSymmetricConformalAlgebra.lprod_partial_left, ih,
          pow_succ', mul_smul, neg_smul]
    rw [hpow D]
    have hneg : (-Polynomial.X : K[X]) ^ D = (-1 : K[X]) ^ D * Polynomial.X ^ D := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hneg, mul_smul]
    have hX : ∀ (m : ℕ) (P : PolynomialModule K A),
        ((Polynomial.X : K[X]) ^ m • P).coeff (m + k₀) = P.coeff k₀ := by
      intro m
      induction m with
      | zero => intro P; simp
      | succ m ih =>
        intro P
        rw [pow_succ', mul_smul, Nat.succ_add, polyModule_coeff_X_smul, ih]
    have hneg_alg : (-1 : K[X]) ^ D = algebraMap K K[X] ((-1 : K) ^ D) := by
      rw [← Polynomial.C_eq_algebraMap, map_pow, map_neg, map_one]
    have hsmul_K : ∀ (c : K) (Q : PolynomialModule K A) (k : ℕ),
        (c • Q).coeff k = c • Q.coeff k := fun c Q k ↦
      congrArg (fun f : ℕ →₀ A ↦ f k)
        ((PolynomialModule.coeffLinearEquiv (S := K) (R := K) (M := A)).map_smul c Q)
    rw [hneg_alg, IsScalarTower.algebraMap_smul, hsmul_K, hX]
    intro h0
    have h0' := congrArg (fun v : A ↦ (-1 : K) ^ D • v) h0
    simp only [smul_zero, ← mul_smul, ← mul_pow, neg_mul, one_mul, neg_neg, one_pow,
      one_smul] at h0'
    exact hk₀ h0'
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hj0 : j ≠ 0 := fun h ↦ hne (Prod.ext (by omega) h)
    simp [y, hj0]
  · simp [Finset.mem_antidiagonal]

end NonVacuityAndObstruction

end Papers.arxiv_2210_00466
