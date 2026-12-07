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

public import Papers.arxiv_2210_00466.ConformalAlgebra
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Cohomology of Lie Conformal Algebras

This module formalizes the Bakalov–Kac–Voronov cochain complex and cohomology of a Lie conformal
algebra $R$ with coefficients in a conformal $R$-module $M$ from Section 2 of Zhao and Hou
(*The cohomology of left-symmetric conformal algebra and its applications*, `arXiv:2210.00466`):

1. **Conformal $n$-cochains $C^n_{\mathrm{Lie}}(R, M) = \mathrm{CHom}(R^{\otimes n}, M)$**:
   `LieConformalCochain` (parameterized by `m : ℕ` for `n = m + 1 ≥ 1`), satisfying conformal
   antilinearity (Eq. (1), `main.tex:209`), conformal right-equivariance (Eq. (2), `main.tex:209`),
   and skew-symmetry (Eq. (3), `main.tex:212`), equipped with `AddCommGroup`, `Module K`,
   `Module K[X]`, full $S_{m+1}$-equivariance `map_perm`, and `lieCochainOneEquiv`.
2. **Coboundary operators $d_0$ and $d_n$**: `lieCoboundaryZero` on
   `LieConformalZeroCochain K M := M ⧸ LinearMap.range (partialEnd K M)` and `lieCoboundary`
   mapping `LieConformalCochain K R M m` to `LieConformalCochain K R M (m + 1)`.
3. **Complex property ($d^2 = 0$, Lemma 2.4)**: `lieCoboundary_comp_lieCoboundaryZero` and
   `lieCoboundary_comp_lieCoboundary`, proved unconditionally under standard Lean axioms.
4. **Cocycles, coboundaries, and cohomology $H^*_{\mathrm{Lie}}(R, M)$**:
   `LieConformalCocycle`, `LieConformalCoboundary`, `LieConformalCohomology`, and
   `lieCocycleOne_iff_isConformalDerivation`.

## Main declarations

- `Papers.arxiv_2210_00466.LieConformalCochain`,
  `Papers.arxiv_2210_00466.lieCochainOneEquiv`
- `Papers.arxiv_2210_00466.LieConformalZeroCochain`,
  `Papers.arxiv_2210_00466.lieCoboundaryZero`,
  `Papers.arxiv_2210_00466.lieCoboundary`,
  `Papers.arxiv_2210_00466.lieCoboundaryLinearMap`
- `Papers.arxiv_2210_00466.lieCoboundary_comp_lieCoboundaryZero`,
  `Papers.arxiv_2210_00466.lieCoboundary_comp_lieCoboundary`
- `Papers.arxiv_2210_00466.LieConformalCocycle`,
  `Papers.arxiv_2210_00466.LieConformalCoboundary`,
  `Papers.arxiv_2210_00466.LieConformalCohomology`,
  `Papers.arxiv_2210_00466.IsConformalDerivation`,
  `Papers.arxiv_2210_00466.lieCocycleOne_iff_isConformalDerivation`
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section SpectralCoords

variable (K : Type*) [CommRing K]

/-- The $(m + 1)$-tuple of spectral variables $(\lambda_0, \dots, \lambda_{m-1},
-\partial - \lambda_0 - \dots - \lambda_{m-1})$ in `MvPolynomial (Fin m) K[X]`. -/
def cochainSpectralCoord (m : ℕ) (r : Fin (m + 1)) : MvPolynomial (Fin m) K[X] :=
  Fin.lastCases (-MvPolynomial.C Polynomial.X - ∑ i : Fin m, MvPolynomial.X i)
    (fun i ↦ MvPolynomial.X i) r

@[simp]
theorem cochainSpectralCoord_castSucc (m : ℕ) (i : Fin m) :
    cochainSpectralCoord K m i.castSucc = MvPolynomial.X i :=
  Fin.lastCases_castSucc i

@[simp]
theorem cochainSpectralCoord_last (m : ℕ) :
    cochainSpectralCoord K m (Fin.last m) =
      -MvPolynomial.C Polynomial.X - ∑ i : Fin m, MvPolynomial.X i :=
  Fin.lastCases_last

theorem sum_cochainSpectralCoord (m : ℕ) :
    ∑ r : Fin (m + 1), cochainSpectralCoord K m r = -MvPolynomial.C Polynomial.X := by
  rw [Fin.sum_univ_castSucc]
  simp only [cochainSpectralCoord_castSucc, cochainSpectralCoord_last]
  abel

/-- Spectral variable substitution induced by a permutation $\sigma \in S_{m+1}$, sending
$\lambda_i$ ($i < m$) to `cochainSpectralCoord K m (σ i.castSucc)`. -/
@[expose]
def cochainPermSubst (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    MvPolynomial (Fin m) K[X] :=
  cochainSpectralCoord K m (σ i.castSucc)

theorem cochainPermSubst_apply (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    cochainPermSubst K m σ i = cochainSpectralCoord K m (σ i.castSucc) := rfl

theorem polySubstAlg_cochainPermSubst_spectralCoord (m : ℕ)
    (σ : Equiv.Perm (Fin (m + 1))) (r : Fin (m + 1)) :
    polySubstAlg K (cochainPermSubst K m σ) (cochainSpectralCoord K m r) =
      cochainSpectralCoord K m (σ r) := by
  refine Fin.lastCases ?_ ?_ r
  · rw [cochainSpectralCoord_last]
    simp only [map_sub, map_neg, map_sum, polySubstAlg_C, polySubstAlg_X]
    have hsum : ∑ i : Fin m, cochainPermSubst K m σ i + cochainSpectralCoord K m (σ (Fin.last m)) =
        -MvPolynomial.C Polynomial.X := by
      have h1 : ∑ r' : Fin (m + 1), cochainSpectralCoord K m (σ r') =
          ∑ r' : Fin (m + 1), cochainSpectralCoord K m r' :=
        Equiv.sum_comp σ (cochainSpectralCoord K m)
      rw [Fin.sum_univ_castSucc] at h1
      change ∑ i : Fin m, cochainSpectralCoord K m (σ i.castSucc) +
        cochainSpectralCoord K m (σ (Fin.last m)) = -MvPolynomial.C Polynomial.X
      rw [h1, sum_cochainSpectralCoord]
    have hsub : ∑ i : Fin m, cochainPermSubst K m σ i =
        -MvPolynomial.C Polynomial.X - cochainSpectralCoord K m (σ (Fin.last m)) :=
      eq_sub_of_add_eq hsum
    rw [hsub]
    abel
  · intro i
    simp [cochainPermSubst]

theorem cochainPermSubst_one (m : ℕ) :
    cochainPermSubst K m 1 = MvPolynomial.X := by
  funext i
  simp [cochainPermSubst]

theorem cochainPermSubst_mul (m : ℕ) (σ τ : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    polySubstAlg K (cochainPermSubst K m σ) (cochainPermSubst K m τ i) =
      cochainPermSubst K m (σ * τ) i := by
  simp only [cochainPermSubst, polySubstAlg_cochainPermSubst_spectralCoord, Equiv.Perm.coe_mul,
    Function.comp_apply]

theorem polySubst_cochainPermSubst_one {M : Type*} [AddCommGroup M] [Module K M]
    [Module K[X] M] [IsScalarTower K K[X] M] (m : ℕ) (v : MvPolynomial (Fin m) K ⊗[K] M) :
    polySubst K M (cochainPermSubst K m 1) v = v := by
  rw [cochainPermSubst_one, polySubst_X]

theorem polySubst_cochainPermSubst_mul {M : Type*} [AddCommGroup M] [Module K M]
    [Module K[X] M] [IsScalarTower K K[X] M] (m : ℕ)
    (σ τ : Equiv.Perm (Fin (m + 1))) (v : MvPolynomial (Fin m) K ⊗[K] M) :
    polySubst K M (cochainPermSubst K m σ) (polySubst K M (cochainPermSubst K m τ) v) =
      polySubst K M (cochainPermSubst K m (σ * τ)) v := by
  rw [polySubst_comp]
  congr 2
  funext i
  exact cochainPermSubst_mul K m σ τ i

/-- Extend a $K$-linear map `G : N →ₗ[K] (MvPolynomial τ K ⊗[K] M)` $MvPolynomial τ K$-linearly
to `(MvPolynomial τ K ⊗[K] N) →ₗ[K] (MvPolynomial τ K ⊗[K] M)`. -/
def extendMvPoly {N M : Type*} [AddCommGroup N] [Module K N]
    [AddCommGroup M] [Module K M] {τ : Type*}
    (G : N →ₗ[K] (MvPolynomial τ K ⊗[K] M)) :
    (MvPolynomial τ K ⊗[K] N) →ₗ[K] (MvPolynomial τ K ⊗[K] M) :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun (q : MvPolynomial τ K) (n : N) ↦ q • G n)
    (fun q₁ q₂ n ↦ by rw [add_smul])
    (fun r q n ↦ by rw [Algebra.smul_def, mul_smul, IsScalarTower.algebraMap_smul])
    (fun q n₁ n₂ ↦ by rw [map_add, smul_add])
    (fun r q n ↦ by rw [map_smul, smul_comm])

@[simp]
theorem extendMvPoly_tmul {N M : Type*} [AddCommGroup N] [Module K N]
    [AddCommGroup M] [Module K M] {τ : Type*}
    (G : N →ₗ[K] (MvPolynomial τ K ⊗[K] M)) (q : MvPolynomial τ K) (n : N) :
    extendMvPoly K G (q ⊗ₜ[K] n) = q • G n := by
  simp [extendMvPoly]

theorem extendMvPoly_one_tmul {N M : Type*} [AddCommGroup N] [Module K N]
    [AddCommGroup M] [Module K M] {τ : Type*}
    (G : N →ₗ[K] (MvPolynomial τ K ⊗[K] M)) (n : N) :
    extendMvPoly K G (1 ⊗ₜ[K] n) = G n := by
  rw [extendMvPoly_tmul, one_smul]

theorem extendMvPoly_smul {N M : Type*} [AddCommGroup N] [Module K N]
    [AddCommGroup M] [Module K M] {τ : Type*}
    (G : N →ₗ[K] (MvPolynomial τ K ⊗[K] M)) (r : MvPolynomial τ K)
    (v : MvPolynomial τ K ⊗[K] N) :
    extendMvPoly K G (r • v) = r • extendMvPoly K G v := by
  induction v using TensorProduct.inductionOn with
  | tmul q n => rw [smul_tmul', smul_eq_mul, extendMvPoly_tmul, extendMvPoly_tmul, mul_smul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

private lemma polyEndHom_algebraMap {M : Type*} [AddCommGroup M] [Module K M]
    [Module K[X] M] [IsScalarTower K K[X] M] {τ : Type*} (c : K)
    (v : MvPolynomial τ K ⊗[K] M) :
    polyEndHom K M τ (algebraMap K (MvPolynomial τ K[X]) c) v = c • v := by
  rw [AlgHom.commutes, Module.algebraMap_end_apply]

theorem extendMvPoly_polyEndHom_one_tmul {N M : Type*} [AddCommGroup N] [Module K N]
    [Module K[X] N] [IsScalarTower K K[X] N]
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M] {τ : Type*}
    (G : N →ₗ[K] (MvPolynomial τ K ⊗[K] M)) (ξ : MvPolynomial τ K[X])
    (hG : ∀ n, G ((Polynomial.X : K[X]) • n) = polyEndHom K M τ ξ (G n))
    (r : MvPolynomial τ K[X]) (n : N) :
    extendMvPoly K G (polyEndHom K N τ r (1 ⊗ₜ[K] n)) =
      polyEndHom K M τ (substPartial K ξ r) (G n) := by
  induction r using MvPolynomial.induction_on generalizing n with
  | C g =>
    induction g using Polynomial.induction_on' generalizing n with
    | add g₁ g₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | monomial k c =>
      have hpow : ∀ (j : ℕ) (x : N),
          G (((Polynomial.X : K[X]) ^ j) • x) = polyEndHom K M τ (ξ ^ j) (G x) := by
        intro j x
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', mul_smul, hG, ih, pow_succ', map_mul, mul_apply_eq_comp]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, polyEndHom_C_tmul,
        mul_smul, IsScalarTower.algebraMap_smul, extendMvPoly_one_tmul, map_smul, hpow,
        substPartial_C, map_mul (Polynomial.aeval ξ), AlgHom.commutes,
        map_pow (Polynomial.aeval ξ), Polynomial.aeval_X, map_mul (polyEndHom K M τ),
        mul_apply_eq_comp, polyEndHom_algebraMap]
  | add r₁ r₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | mul_X r s h =>
    have hX : ∀ w : MvPolynomial τ K ⊗[K] N,
        extendMvPoly K G (polyEndHom K N τ (MvPolynomial.X s) w) =
          polyEndHom K M τ (MvPolynomial.X s) (extendMvPoly K G w) := by
      intro w
      have h1 : (MvPolynomial.X s : MvPolynomial τ K[X]) =
          MvPolynomial.map Polynomial.C (MvPolynomial.X s) := by simp
      rw [h1, polyEndHom_map_C, extendMvPoly_smul, polyEndHom_map_C]
    rw [mul_comm r (MvPolynomial.X s), map_mul, mul_apply_eq_comp, hX, h,
      map_mul (substPartial K ξ), substPartial_X, ← mul_apply_eq_comp,
      ← map_mul (polyEndHom K M τ)]

theorem extendMvPoly_evalOnePolyAt {N M : Type*} [AddCommGroup N] [Module K N]
    [Module K[X] N] [IsScalarTower K K[X] N]
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M] {τ : Type*}
    (G : N →ₗ[K] (MvPolynomial τ K ⊗[K] M)) (ξ : MvPolynomial τ K[X])
    (hG : ∀ n, G ((Polynomial.X : K[X]) • n) = polyEndHom K M τ ξ (G n))
    (q : MvPolynomial τ K[X]) (P : PolynomialModule K N) :
    extendMvPoly K G (evalOnePolyAt K N τ q P) =
      evalPolyEnd (polyEndHom K M τ (substPartial K ξ q)) G P := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single k n =>
    rw [evalOnePolyAt_single, extendMvPoly_polyEndHom_one_tmul K G ξ hG]
    conv_rhs =>
      rw [evalPolyEnd_single, ← map_pow (polyEndHom K M τ), ← map_pow (substPartial K ξ)]

theorem extendMvPoly_evalOnePolyAt_single {N M : Type*} [AddCommGroup N] [Module K N]
    [Module K[X] N] [IsScalarTower K K[X] N]
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M] {τ : Type*}
    (G : N →ₗ[K] (MvPolynomial τ K ⊗[K] M)) (ξ : MvPolynomial τ K[X])
    (hG : ∀ n, G ((Polynomial.X : K[X]) • n) = polyEndHom K M τ ξ (G n))
    (q : MvPolynomial τ K[X]) (k : ℕ) (n : N) :
    extendMvPoly K G (evalOnePolyAt K N τ q (PolynomialModule.single K k n)) =
      polyEndHom K M τ (substPartial K ξ q ^ k) (G n) := by
  rw [extendMvPoly_evalOnePolyAt K G ξ hG, evalPolyEnd_single, ← map_pow (polyEndHom K M τ)]

theorem polySubst_extendMvPoly {N M : Type*} [AddCommGroup N] [Module K N]
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M] {σ τ : Type*}
    (f : σ → MvPolynomial τ K[X]) (G : N →ₗ[K] (MvPolynomial σ K ⊗[K] M))
    (v : MvPolynomial σ K ⊗[K] N) :
    polySubst K M f (extendMvPoly K G v) =
      TensorProduct.lift (LinearMap.mk₂ K
        (fun (q : MvPolynomial σ K) (n : N) ↦
          polyEndHom K M τ (MvPolynomial.aeval f q) (polySubst K M f (G n)))
        (fun q₁ q₂ n ↦ by simp)
        (fun r q n ↦ by simp only [map_smul, LinearMap.smul_apply])
        (fun q n₁ n₂ ↦ by simp)
        (fun r q n ↦ by simp)) v := by
  induction v using TensorProduct.inductionOn with
  | tmul q n =>
    simp only [extendMvPoly_tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    rw [← polyEndHom_map_C K M σ q, polySubst_polyEndHom]
    have haeval : polySubstAlg K f (MvPolynomial.map Polynomial.C q) =
        MvPolynomial.aeval f q := by
      induction q using MvPolynomial.induction_on with
      | C c => simp [Polynomial.C_eq_algebraMap]
      | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X q s h =>
        simp only [map_mul, MvPolynomial.map_X, polySubstAlg_X, MvPolynomial.aeval_X, h]
    rw [haeval]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

end SpectralCoords

section CochainSpace

/-- A Lie conformal $(m + 1)$-cochain $\gamma \in C^{m+1}_{\mathrm{Lie}}(R, M) =
\mathrm{CHom}(R^{\otimes(m+1)}, M)$ satisfying conformal antilinearity (Eq. (1), `main.tex:209`),
conformal right-equivariance (Eq. (2), `main.tex:209`), and skew-symmetry
(Eq. (3), `main.tex:212`). -/
structure LieConformalCochain (K R M : Type*) [CommRing K]
    [AddCommGroup R] [Module K R] [Module K[X] R] [IsScalarTower K K[X] R]
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    (m : ℕ) where
  /-- Underlying $K$-multilinear map $R^{m+1} \to M[\lambda_0, \dots, \lambda_{m-1}]$. -/
  toMultilinearMap :
    MultilinearMap (RingHom.id K) (fun _ : Fin (m + 1) ↦ R) (MvPolynomial (Fin m) K ⊗[K] M)
  /-- Conformal antilinearity in the first $m$ arguments (Eq. (1), `main.tex:209`). -/
  map_partial_castSucc' (i : Fin m) (a : Fin (m + 1) → R) :
    toMultilinearMap (Function.update a i.castSucc ((Polynomial.X : K[X]) • a i.castSucc)) =
      polyEndHom K M (Fin m) (-MvPolynomial.X i) (toMultilinearMap a)
  /-- Conformal right-equivariance in the last argument (Eq. (2), `main.tex:209`). -/
  map_partial_last' (a : Fin (m + 1) → R) :
    toMultilinearMap (Function.update a (Fin.last m) ((Polynomial.X : K[X]) • a (Fin.last m))) =
      polyEndHom K M (Fin m) (MvPolynomial.C Polynomial.X + ∑ i : Fin m, MvPolynomial.X i)
        (toMultilinearMap a)
  /-- Skew-symmetry under transpositions of the first $m$ arguments
  (Eq. (3), `main.tex:212`, part 1). -/
  map_swap_castSucc' (i j : Fin m) (hij : i ≠ j) (a : Fin (m + 1) → R) :
    toMultilinearMap (a ∘ Equiv.swap i.castSucc j.castSucc) =
      -polySubst K M (cochainPermSubst K m (Equiv.swap i.castSucc j.castSucc)) (toMultilinearMap a)
  /-- Skew-symmetry under transpositions with the last argument
  (Eq. (3), `main.tex:212`, part 2). -/
  map_swap_last' (i : Fin m) (a : Fin (m + 1) → R) :
    toMultilinearMap (a ∘ Equiv.swap i.castSucc (Fin.last m)) =
      -polySubst K M (cochainPermSubst K m (Equiv.swap i.castSucc (Fin.last m)))
        (toMultilinearMap a)

namespace LieConformalCochain

variable {K R M : Type*} [CommRing K]
  [AddCommGroup R] [Module K R] [Module K[X] R] [IsScalarTower K K[X] R]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
  {m : ℕ}

instance instFunLike :
    FunLike (LieConformalCochain K R M m) (Fin (m + 1) → R) (MvPolynomial (Fin m) K ⊗[K] M) where
  coe γ := γ.toMultilinearMap
  coe_injective γ₁ γ₂ h := by
    cases γ₁; cases γ₂; congr 1; exact MultilinearMap.ext (congrFun h)

@[ext]
theorem ext {γ₁ γ₂ : LieConformalCochain K R M m} (h : ∀ a, γ₁ a = γ₂ a) : γ₁ = γ₂ :=
  DFunLike.ext γ₁ γ₂ h

@[simp]
theorem coe_mk
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin (m + 1) ↦ R)
      (MvPolynomial (Fin m) K ⊗[K] M))
    (h1 h2 h3 h4) (a : Fin (m + 1) → R) :
    (⟨f, h1, h2, h3, h4⟩ : LieConformalCochain K R M m) a = f a := rfl

theorem toMultilinearMap_apply (γ : LieConformalCochain K R M m) (a : Fin (m + 1) → R) :
    γ.toMultilinearMap a = γ a := rfl

@[simp]
theorem map_update_add (γ : LieConformalCochain K R M m) (a : Fin (m + 1) → R)
    (r : Fin (m + 1)) (x y : R) :
    γ (Function.update a r (x + y)) = γ (Function.update a r x) + γ (Function.update a r y) :=
  γ.toMultilinearMap.map_update_add a r x y

@[simp]
theorem map_update_smul (γ : LieConformalCochain K R M m) (a : Fin (m + 1) → R)
    (r : Fin (m + 1)) (c : K) (x : R) :
    γ (Function.update a r (c • x)) = c • γ (Function.update a r x) :=
  γ.toMultilinearMap.map_update_smul a r c x

@[simp]
theorem map_update_zero (γ : LieConformalCochain K R M m) (a : Fin (m + 1) → R)
    (r : Fin (m + 1)) :
    γ (Function.update a r 0) = 0 :=
  γ.toMultilinearMap.map_update_zero a r

theorem map_partial_castSucc (γ : LieConformalCochain K R M m) (i : Fin m)
    (a : Fin (m + 1) → R) :
    γ (Function.update a i.castSucc ((Polynomial.X : K[X]) • a i.castSucc)) =
      polyEndHom K M (Fin m) (-MvPolynomial.X i) (γ a) :=
  γ.map_partial_castSucc' i a

theorem map_partial_last (γ : LieConformalCochain K R M m) (a : Fin (m + 1) → R) :
    γ (Function.update a (Fin.last m) ((Polynomial.X : K[X]) • a (Fin.last m))) =
      polyEndHom K M (Fin m) (MvPolynomial.C Polynomial.X + ∑ i : Fin m, MvPolynomial.X i)
        (γ a) :=
  γ.map_partial_last' a

theorem map_swap_castSucc (γ : LieConformalCochain K R M m) (i j : Fin m) (hij : i ≠ j)
    (a : Fin (m + 1) → R) :
    γ (a ∘ Equiv.swap i.castSucc j.castSucc) =
      -polySubst K M (cochainPermSubst K m (Equiv.swap i.castSucc j.castSucc)) (γ a) :=
  γ.map_swap_castSucc' i j hij a

theorem map_swap_last (γ : LieConformalCochain K R M m) (i : Fin m)
    (a : Fin (m + 1) → R) :
    γ (a ∘ Equiv.swap i.castSucc (Fin.last m)) =
      -polySubst K M (cochainPermSubst K m (Equiv.swap i.castSucc (Fin.last m))) (γ a) :=
  γ.map_swap_last' i a

/-- Unified conformal sesquilinearity in all `m + 1` slots:
$\gamma(\mathrm{update}\,a\,r\,(\partial a_r)) = -\lambda_r\,\gamma(a)$. -/
theorem map_partial (γ : LieConformalCochain K R M m) (r : Fin (m + 1))
    (a : Fin (m + 1) → R) :
    γ (Function.update a r ((Polynomial.X : K[X]) • a r)) =
      polyEndHom K M (Fin m) (-cochainSpectralCoord K m r) (γ a) := by
  refine Fin.lastCases ?_ ?_ r
  · rw [map_partial_last, cochainSpectralCoord_last]
    congr 2; abel
  · intro i
    rw [map_partial_castSucc, cochainSpectralCoord_castSucc]

theorem map_poly_smul (γ : LieConformalCochain K R M m) (r : Fin (m + 1))
    (p : K[X]) (a : Fin (m + 1) → R) :
    γ (Function.update a r (p • a r)) =
      polyEndHom K M (Fin m) (Polynomial.aeval (-cochainSpectralCoord K m r) p) (γ a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_smul, map_update_add, hp, hq, Polynomial.aeval_add, map_add, LinearMap.add_apply]
  | monomial k c =>
    have hpow : ∀ (j : ℕ) (b : Fin (m + 1) → R),
        γ (Function.update b r (((Polynomial.X : K[X]) ^ j) • b r)) =
          polyEndHom K M (Fin m) ((-cochainSpectralCoord K m r) ^ j) (γ b) := by
      intro j b
      induction j with
      | zero => simp
      | succ j ih =>
        have hupd : Function.update b r (((Polynomial.X : K[X]) ^ (j + 1)) • b r) =
            Function.update (Function.update b r (((Polynomial.X : K[X]) ^ j) • b r)) r
              ((Polynomial.X : K[X]) •
                (Function.update b r (((Polynomial.X : K[X]) ^ j) • b r) r)) := by
          rw [Function.update_self, Function.update_idem, ← mul_smul, ← pow_succ']
        rw [hupd, map_partial, ih, pow_succ', map_mul, mul_apply_eq_comp]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, mul_smul,
      IsScalarTower.algebraMap_smul, map_update_smul, hpow,
      map_mul (Polynomial.aeval (-cochainSpectralCoord K m r)), AlgHom.commutes,
      map_pow (Polynomial.aeval (-cochainSpectralCoord K m r)), Polynomial.aeval_X,
      map_mul (polyEndHom K M (Fin m)), mul_apply_eq_comp, polyEndHom_algebraMap]

/-- Unified transposition skew-symmetry for any distinct slots `r ≠ s` in `Fin (m + 1)`. -/
theorem map_swap (γ : LieConformalCochain K R M m) (r s : Fin (m + 1)) (hrs : r ≠ s)
    (a : Fin (m + 1) → R) :
    γ (a ∘ Equiv.swap r s) =
      -polySubst K M (cochainPermSubst K m (Equiv.swap r s)) (γ a) := by
  revert hrs
  refine Fin.lastCases ?_ ?_ r <;> refine Fin.lastCases ?_ ?_ s
  · intro hrs
    exact absurd rfl hrs
  · intro j _
    rw [Equiv.swap_comm]
    exact γ.map_swap_last' j a
  · intro i _
    exact γ.map_swap_last' i a
  · intro i j hrs
    rw [Equiv.swap_comm]
    exact γ.map_swap_castSucc' i j (fun h ↦ hrs (congrArg Fin.castSucc h.symm)) a

/-- Full $S_{m+1}$-equivariance of a Lie conformal $(m + 1)$-cochain. -/
theorem map_perm (γ : LieConformalCochain K R M m) (σ : Equiv.Perm (Fin (m + 1)))
    (a : Fin (m + 1) → R) :
    γ (a ∘ σ) =
      Equiv.Perm.sign σ • polySubst K M (cochainPermSubst K m σ⁻¹) (γ a) := by
  revert a
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    intro a
    simp [polySubst_cochainPermSubst_one]
  | swap_mul f x y hxy ih =>
    intro a
    have hcomp : a ∘ ⇑(Equiv.swap x y * f) = (a ∘ Equiv.swap x y) ∘ ⇑f := by
      funext k; simp [Equiv.Perm.coe_mul]
    rw [hcomp, ih (a ∘ Equiv.swap x y), γ.map_swap x y hxy a, Units.smul_def, map_neg,
      polySubst_cochainPermSubst_mul, mul_inv_rev, Equiv.Perm.sign_mul, Equiv.swap_inv,
      Equiv.Perm.sign_swap hxy, smul_neg, mul_smul, Units.smul_def, Units.val_neg, Units.val_one,
      neg_smul, one_smul]
    rfl

instance instZero : Zero (LieConformalCochain K R M m) where
  zero :=
    { toMultilinearMap := 0
      map_partial_castSucc' := fun _ _ ↦ by simp
      map_partial_last' := fun _ ↦ by simp
      map_swap_castSucc' := fun _ _ _ _ ↦ by simp
      map_swap_last' := fun _ _ ↦ by simp }

@[simp]
theorem zero_apply (a : Fin (m + 1) → R) : (0 : LieConformalCochain K R M m) a = 0 := rfl

instance instAdd : Add (LieConformalCochain K R M m) where
  add γ₁ γ₂ :=
    { toMultilinearMap := γ₁.toMultilinearMap + γ₂.toMultilinearMap
      map_partial_castSucc' := fun i a ↦ by
        simp only [add_apply, toMultilinearMap_apply, map_add, γ₁.map_partial_castSucc,
          γ₂.map_partial_castSucc]
      map_partial_last' := fun a ↦ by
        simp only [add_apply, toMultilinearMap_apply, map_add, γ₁.map_partial_last,
          γ₂.map_partial_last]
      map_swap_castSucc' := fun i j hij a ↦ by
        simp only [add_apply, toMultilinearMap_apply, map_add, γ₁.map_swap_castSucc i j hij,
          γ₂.map_swap_castSucc i j hij, neg_add]
      map_swap_last' := fun i a ↦ by
        simp only [add_apply, toMultilinearMap_apply, map_add, γ₁.map_swap_last i,
          γ₂.map_swap_last i, neg_add] }

@[simp]
theorem add_apply (γ₁ γ₂ : LieConformalCochain K R M m) (a : Fin (m + 1) → R) :
    (γ₁ + γ₂) a = γ₁ a + γ₂ a := rfl

instance instNeg : Neg (LieConformalCochain K R M m) where
  neg γ :=
    { toMultilinearMap := -γ.toMultilinearMap
      map_partial_castSucc' := fun i a ↦ by
        simp only [neg_apply, toMultilinearMap_apply, map_neg, γ.map_partial_castSucc]
      map_partial_last' := fun a ↦ by
        simp only [neg_apply, toMultilinearMap_apply, map_neg, γ.map_partial_last]
      map_swap_castSucc' := fun i j hij a ↦ by
        simp only [neg_apply, toMultilinearMap_apply, map_neg, γ.map_swap_castSucc i j hij]
      map_swap_last' := fun i a ↦ by
        simp only [neg_apply, toMultilinearMap_apply, map_neg, γ.map_swap_last i] }

@[simp]
theorem neg_apply (γ : LieConformalCochain K R M m) (a : Fin (m + 1) → R) :
    (-γ) a = -γ a := rfl

instance instSub : Sub (LieConformalCochain K R M m) where
  sub γ₁ γ₂ :=
    { toMultilinearMap := γ₁.toMultilinearMap - γ₂.toMultilinearMap
      map_partial_castSucc' := fun i a ↦ by
        simp only [sub_apply, toMultilinearMap_apply, map_sub, γ₁.map_partial_castSucc,
          γ₂.map_partial_castSucc]
      map_partial_last' := fun a ↦ by
        simp only [sub_apply, toMultilinearMap_apply, map_sub, γ₁.map_partial_last,
          γ₂.map_partial_last]
      map_swap_castSucc' := fun i j hij a ↦ by
        simp only [sub_apply, toMultilinearMap_apply, map_sub, γ₁.map_swap_castSucc i j hij,
          γ₂.map_swap_castSucc i j hij, neg_sub]
        abel
      map_swap_last' := fun i a ↦ by
        simp only [sub_apply, toMultilinearMap_apply, map_sub, γ₁.map_swap_last i,
          γ₂.map_swap_last i, neg_sub]
        abel }

@[simp]
theorem sub_apply (γ₁ γ₂ : LieConformalCochain K R M m) (a : Fin (m + 1) → R) :
    (γ₁ - γ₂) a = γ₁ a - γ₂ a := rfl

instance instSMulNat : SMul ℕ (LieConformalCochain K R M m) where
  smul n γ :=
    { toMultilinearMap := n • γ.toMultilinearMap
      map_partial_castSucc' := fun i a ↦ by
        change n • γ (Function.update a i.castSucc ((Polynomial.X : K[X]) • a i.castSucc)) =
          polyEndHom K M (Fin m) (-MvPolynomial.X i) (n • γ a)
        rw [γ.map_partial_castSucc, map_nsmul]
      map_partial_last' := fun a ↦ by
        change n • γ (Function.update a (Fin.last m) ((Polynomial.X : K[X]) • a (Fin.last m))) =
          polyEndHom K M (Fin m) (MvPolynomial.C Polynomial.X + ∑ i : Fin m, MvPolynomial.X i)
            (n • γ a)
        rw [γ.map_partial_last, map_nsmul]
      map_swap_castSucc' := fun i j hij a ↦ by
        change n • γ (a ∘ Equiv.swap i.castSucc j.castSucc) =
          -polySubst K M (cochainPermSubst K m (Equiv.swap i.castSucc j.castSucc)) (n • γ a)
        rw [γ.map_swap_castSucc i j hij, map_nsmul, smul_neg]
      map_swap_last' := fun i a ↦ by
        change n • γ (a ∘ Equiv.swap i.castSucc (Fin.last m)) =
          -polySubst K M (cochainPermSubst K m (Equiv.swap i.castSucc (Fin.last m))) (n • γ a)
        rw [γ.map_swap_last i, map_nsmul, smul_neg] }

instance instSMulInt : SMul ℤ (LieConformalCochain K R M m) where
  smul z γ :=
    { toMultilinearMap := z • γ.toMultilinearMap
      map_partial_castSucc' := fun i a ↦ by
        change z • γ (Function.update a i.castSucc ((Polynomial.X : K[X]) • a i.castSucc)) =
          polyEndHom K M (Fin m) (-MvPolynomial.X i) (z • γ a)
        rw [γ.map_partial_castSucc, map_zsmul]
      map_partial_last' := fun a ↦ by
        change z • γ (Function.update a (Fin.last m) ((Polynomial.X : K[X]) • a (Fin.last m))) =
          polyEndHom K M (Fin m) (MvPolynomial.C Polynomial.X + ∑ i : Fin m, MvPolynomial.X i)
            (z • γ a)
        rw [γ.map_partial_last, map_zsmul]
      map_swap_castSucc' := fun i j hij a ↦ by
        change z • γ (a ∘ Equiv.swap i.castSucc j.castSucc) =
          -polySubst K M (cochainPermSubst K m (Equiv.swap i.castSucc j.castSucc)) (z • γ a)
        rw [γ.map_swap_castSucc i j hij, map_zsmul, smul_neg]
      map_swap_last' := fun i a ↦ by
        change z • γ (a ∘ Equiv.swap i.castSucc (Fin.last m)) =
          -polySubst K M (cochainPermSubst K m (Equiv.swap i.castSucc (Fin.last m))) (z • γ a)
        rw [γ.map_swap_last i, map_zsmul, smul_neg] }

instance instAddCommGroup : AddCommGroup (LieConformalCochain K R M m) :=
  Function.Injective.addCommGroup
    (LieConformalCochain.toMultilinearMap : LieConformalCochain K R M m → _)
    (fun γ₁ γ₂ h ↦ by cases γ₁; cases γ₂; cases h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instSMulK : SMul K (LieConformalCochain K R M m) where
  smul c γ :=
    { toMultilinearMap := c • γ.toMultilinearMap
      map_partial_castSucc' := fun i a ↦ by
        change c • γ (Function.update a i.castSucc ((Polynomial.X : K[X]) • a i.castSucc)) =
          polyEndHom K M (Fin m) (-MvPolynomial.X i) (c • γ a)
        rw [γ.map_partial_castSucc, map_smul]
      map_partial_last' := fun a ↦ by
        change c • γ (Function.update a (Fin.last m) ((Polynomial.X : K[X]) • a (Fin.last m))) =
          polyEndHom K M (Fin m) (MvPolynomial.C Polynomial.X + ∑ i : Fin m, MvPolynomial.X i)
            (c • γ a)
        rw [γ.map_partial_last, map_smul]
      map_swap_castSucc' := fun i j hij a ↦ by
        change c • γ (a ∘ Equiv.swap i.castSucc j.castSucc) =
          -polySubst K M (cochainPermSubst K m (Equiv.swap i.castSucc j.castSucc)) (c • γ a)
        rw [γ.map_swap_castSucc i j hij, map_smul, smul_neg]
      map_swap_last' := fun i a ↦ by
        change c • γ (a ∘ Equiv.swap i.castSucc (Fin.last m)) =
          -polySubst K M (cochainPermSubst K m (Equiv.swap i.castSucc (Fin.last m))) (c • γ a)
        rw [γ.map_swap_last i, map_smul, smul_neg] }

@[simp]
theorem smul_apply (c : K) (γ : LieConformalCochain K R M m) (a : Fin (m + 1) → R) :
    (c • γ) a = c • γ a := rfl

instance instModuleK : Module K (LieConformalCochain K R M m) where
  one_smul _ := ext fun _ ↦ one_smul K _
  mul_smul c d γ := ext fun a ↦ by
    simp only [smul_apply]
    exact mul_smul c d (γ a)
  smul_zero c := ext fun a ↦ by
    simp only [smul_apply, zero_apply]
    exact smul_zero c
  smul_add c γ₁ γ₂ := ext fun a ↦ by
    simp only [smul_apply, add_apply]
    exact smul_add c (γ₁ a) (γ₂ a)
  add_smul c d γ := ext fun a ↦ by
    simp only [smul_apply, add_apply, add_smul]
  zero_smul _ := ext fun _ ↦ zero_smul K _

private lemma polyEndHom_comm (p q : MvPolynomial (Fin m) K[X])
    (v : MvPolynomial (Fin m) K ⊗[K] M) :
    polyEndHom K M (Fin m) p (polyEndHom K M (Fin m) q v) =
      polyEndHom K M (Fin m) q (polyEndHom K M (Fin m) p v) := by
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]

instance instSMulPoly : SMul K[X] (LieConformalCochain K R M m) where
  smul p γ :=
    { toMultilinearMap := (polyEndHom K M (Fin m) (MvPolynomial.C p)).compMultilinearMap
        γ.toMultilinearMap
      map_partial_castSucc' := fun i a ↦ by
        simp only [LinearMap.compMultilinearMap_apply, toMultilinearMap_apply,
          γ.map_partial_castSucc, polyEndHom_comm]
      map_partial_last' := fun a ↦ by
        simp only [LinearMap.compMultilinearMap_apply, toMultilinearMap_apply, γ.map_partial_last,
          polyEndHom_comm]
      map_swap_castSucc' := fun i j hij a ↦ by
        simp only [LinearMap.compMultilinearMap_apply, toMultilinearMap_apply,
          γ.map_swap_castSucc' i j hij, map_neg, polySubst_polyEndHom, polySubstAlg_C]
      map_swap_last' := fun i a ↦ by
        simp only [LinearMap.compMultilinearMap_apply, toMultilinearMap_apply,
          γ.map_swap_last' i, map_neg, polySubst_polyEndHom, polySubstAlg_C] }

@[simp]
theorem poly_smul_apply (p : K[X]) (γ : LieConformalCochain K R M m) (a : Fin (m + 1) → R) :
    (p • γ) a = polyEndHom K M (Fin m) (MvPolynomial.C p) (γ a) := rfl

instance instModulePoly : Module K[X] (LieConformalCochain K R M m) where
  one_smul _ := ext fun _ ↦ by simp [poly_smul_apply]
  mul_smul _ _ _ := ext fun _ ↦ by simp [poly_smul_apply, map_mul, mul_apply_eq_comp]
  smul_zero p := ext fun a ↦ by simp [poly_smul_apply]
  smul_add p γ₁ γ₂ := ext fun a ↦ by simp [poly_smul_apply, map_add]
  add_smul p q γ := ext fun a ↦ by simp [poly_smul_apply, map_add]
  zero_smul γ := ext fun a ↦ by simp [poly_smul_apply]

instance instIsScalarTower : IsScalarTower K K[X] (LieConformalCochain K R M m) where
  smul_assoc r p γ := ext fun a ↦ by
    have hr : MvPolynomial.C (algebraMap K K[X] r) =
        algebraMap K (MvPolynomial (Fin m) K[X]) r := by
      rw [IsScalarTower.algebraMap_apply K K[X] (MvPolynomial (Fin m) K[X]),
        MvPolynomial.algebraMap_eq]
    simp only [poly_smul_apply, smul_apply, Polynomial.smul_eq_C_mul, Polynomial.C_eq_algebraMap,
      map_mul, hr, AlgHom.commutes, mul_apply_eq_comp, Module.algebraMap_end_apply]

end LieConformalCochain

section DegreeOneEquiv

variable (K R M : Type*) [CommRing K]
  [AddCommGroup R] [Module K R] [Module K[X] R] [IsScalarTower K K[X] R]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]

/-- Canonical $K$-linear equivalence `(MvPolynomial (Fin 0) K ⊗[K] M) ≃ₗ[K] M`. -/
def mvPolyZeroEquiv : (MvPolynomial (Fin 0) K ⊗[K] M) ≃ₗ[K] M :=
  (LinearEquiv.rTensor M (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toLinearEquiv).trans
    (TensorProduct.lid K M)

omit [Module K[X] M] [IsScalarTower K K[X] M] in
@[simp]
theorem mvPolyZeroEquiv_tmul (q : MvPolynomial (Fin 0) K) (v : M) :
    mvPolyZeroEquiv K M (q ⊗ₜ[K] v) = (MvPolynomial.isEmptyAlgEquiv K (Fin 0) q) • v := by
  simp [mvPolyZeroEquiv]

omit [Module K[X] M] [IsScalarTower K K[X] M] in
@[simp]
theorem mvPolyZeroEquiv_symm_apply (v : M) :
    (mvPolyZeroEquiv K M).symm v = 1 ⊗ₜ[K] v := by
  simp [mvPolyZeroEquiv]

theorem mvPolyZeroEquiv_polyEndHom_C (p : K[X]) (w : MvPolynomial (Fin 0) K ⊗[K] M) :
    mvPolyZeroEquiv K M (polyEndHom K M (Fin 0) (MvPolynomial.C p) w) =
      p • mvPolyZeroEquiv K M w := by
  induction w using TensorProduct.inductionOn with
  | tmul q v =>
    simp only [polyEndHom_C_tmul, mvPolyZeroEquiv_tmul, smul_comm _ p]
  | add x y hx hy =>
    simp only [map_add, hx, hy, smul_add]

private lemma aeval_C_X_eq_C (p : K[X]) :
    Polynomial.aeval (MvPolynomial.C Polynomial.X : MvPolynomial (Fin 0) K[X]) p =
      MvPolynomial.C p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.C_eq_algebraMap, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K K[X] (MvPolynomial (Fin 0) K[X]),
      MvPolynomial.algebraMap_eq, ← map_pow, ← map_mul, ← Polynomial.C_eq_algebraMap]

/-- Canonical $K[\partial]$-linear isomorphism
`LieConformalCochain K R M 0 ≃ₗ[K[X]] (R →ₗ[K[X]] M)` identifying $C^1_{\mathrm{Lie}}(R, M)$ with
$\mathrm{Hom}_{K[\partial]}(R, M)$ (`main.tex:232`). -/
def lieCochainOneEquiv : LieConformalCochain K R M 0 ≃ₗ[K[X]] (R →ₗ[K[X]] M) where
  toFun γ :=
    { toFun := fun a ↦ mvPolyZeroEquiv K M (γ ![a])
      map_add' := fun a b ↦ by
        have h : (![a + b] : Fin 1 → R) = Function.update ![a] 0 (a + b) := by
          ext i; fin_cases i; rfl
        have ha : Function.update (![a] : Fin 1 → R) 0 a = ![a] := by
          ext i; fin_cases i; rfl
        have hb : Function.update (![a] : Fin 1 → R) 0 b = ![b] := by
          ext i; fin_cases i; rfl
        rw [h, γ.map_update_add, ha, hb, map_add]
      map_smul' := fun p a ↦ by
        simp only [RingHom.id_apply]
        have h : (![p • a] : Fin 1 → R) =
            Function.update ![a] (Fin.last 0) (p • (![a] (Fin.last 0))) := by
          ext i; fin_cases i; rfl
        rw [h, γ.map_poly_smul (Fin.last 0) p ![a]]
        have hc : Polynomial.aeval (-cochainSpectralCoord K 0 (Fin.last 0)) p =
            MvPolynomial.C p := by
          rw [cochainSpectralCoord_last]
          have h0 : -(-MvPolynomial.C Polynomial.X - ∑ i : Fin 0, MvPolynomial.X i) =
              (MvPolynomial.C Polynomial.X : MvPolynomial (Fin 0) K[X]) := by simp
          rw [h0, aeval_C_X_eq_C]
        rw [hc, mvPolyZeroEquiv_polyEndHom_C] }
  invFun g :=
    { toMultilinearMap :=
        { toFun := fun a ↦ (mvPolyZeroEquiv K M).symm (g (a 0))
          map_update_add' := fun _ i a b ↦ by fin_cases i; simp [TensorProduct.tmul_add]
          map_update_smul' := fun _ i c a ↦ by
            fin_cases i
            have hg : g (c • a) = c • g a := by
              rw [← IsScalarTower.algebraMap_smul K[X] c a, g.map_smul,
                IsScalarTower.algebraMap_smul]
            simp [hg] }
      map_partial_castSucc' := fun i ↦ Fin.elim0 i
      map_partial_last' := fun a ↦ by
        dsimp only [MultilinearMap.coe_mk]
        have h0_eq : (0 : Fin (0 + 1)) = Fin.last 0 := rfl
        rw [h0_eq, Function.update_self, mvPolyZeroEquiv_symm_apply, mvPolyZeroEquiv_symm_apply,
          g.map_smul]
        have h0 : (MvPolynomial.C Polynomial.X : MvPolynomial (Fin 0) K[X]) +
            ∑ i : Fin 0, MvPolynomial.X i = MvPolynomial.C Polynomial.X := by simp
        rw [h0, polyEndHom_C_tmul]
      map_swap_castSucc' := fun i ↦ Fin.elim0 i
      map_swap_last' := fun i ↦ Fin.elim0 i }
  left_inv γ := LieConformalCochain.ext fun a ↦ by
    have ha : (![a 0] : Fin 1 → R) = a := by ext i; fin_cases i; rfl
    simp [ha]
  right_inv g := LinearMap.ext fun a ↦ by simp
  map_add' γ₁ γ₂ := by
    ext a
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [LieConformalCochain.add_apply, map_add]
  map_smul' p γ := LinearMap.ext fun a ↦ by
    simp [LieConformalCochain.poly_smul_apply, mvPolyZeroEquiv_polyEndHom_C]

@[simp]
theorem lieCochainOneEquiv_apply (γ : LieConformalCochain K R M 0) (a : R) :
    lieCochainOneEquiv K R M γ a = mvPolyZeroEquiv K M (γ ![a]) := by
  simp [lieCochainOneEquiv]

@[simp]
theorem lieCochainOneEquiv_symm_apply (g : R →ₗ[K[X]] M) (a : Fin 1 → R) :
    (lieCochainOneEquiv K R M).symm g a = 1 ⊗ₜ[K] g (a 0) := by
  simp [lieCochainOneEquiv]

/-- Natural $K$-linear map `ConformalLinearMap K R M →ₗ[K] LieConformalCochain K R M 0`
sending $f_\lambda$ to its constant term $f_0$. -/
def lieCochainOneOfCHom : ConformalLinearMap K R M →ₗ[K] LieConformalCochain K R M 0 where
  toFun f := (lieCochainOneEquiv K R M).symm (ConformalLinearMap.zeroEval f)
  map_add' f₁ f₂ := by rw [map_add, map_add]
  map_smul' r f := by
    dsimp only [RingHom.id_apply]
    rw [map_smul, ← IsScalarTower.algebraMap_smul K[X] r (ConformalLinearMap.zeroEval f),
      LinearEquiv.map_smul, IsScalarTower.algebraMap_smul]

@[simp]
theorem lieCochainOneOfCHom_apply (f : ConformalLinearMap K R M) (a : Fin 1 → R) :
    lieCochainOneOfCHom K R M f a = 1 ⊗ₜ[K] (f (a 0)).coeff 0 := by
  simp [lieCochainOneOfCHom]

/-- On a free $K[\partial]$-module $R$, lift a degree-$1$ Lie conformal cochain to a conformal
linear map in $\mathrm{CHom}(R, M)$ via `ConformalLinearMap.liftOfFree`. -/
@[expose]
def lieCochainOneToCHomOfFree [Module.Free K[X] R] :
    LieConformalCochain K R M 0 →ₗ[K] ConformalLinearMap K R M where
  toFun γ := ConformalLinearMap.liftOfFree (lieCochainOneEquiv K R M γ)
  map_add' γ₁ γ₂ := ConformalLinearMap.ext fun a ↦ by
    rw [map_add]
    change (((Module.Free.chooseBasis K[X] R).repr a).sum fun i p ↦
        Polynomial.aeval (shiftMul K M) p
          (PolynomialModule.single K 0
            ((lieCochainOneEquiv K R M γ₁ + lieCochainOneEquiv K R M γ₂)
              (Module.Free.chooseBasis K[X] R i)))) =
      (((Module.Free.chooseBasis K[X] R).repr a).sum fun i p ↦
        Polynomial.aeval (shiftMul K M) p
          (PolynomialModule.single K 0
            (lieCochainOneEquiv K R M γ₁ (Module.Free.chooseBasis K[X] R i)))) +
      (((Module.Free.chooseBasis K[X] R).repr a).sum fun i p ↦
        Polynomial.aeval (shiftMul K M) p
          (PolynomialModule.single K 0
            (lieCochainOneEquiv K R M γ₂ (Module.Free.chooseBasis K[X] R i))))
    have hfun : (fun (i : Module.Free.ChooseBasisIndex K[X] R) (p : K[X]) ↦
        Polynomial.aeval (shiftMul K M) p
          (PolynomialModule.single K 0
            ((lieCochainOneEquiv K R M γ₁ + lieCochainOneEquiv K R M γ₂)
              (Module.Free.chooseBasis K[X] R i)))) =
        (fun (i : Module.Free.ChooseBasisIndex K[X] R) (p : K[X]) ↦
          Polynomial.aeval (shiftMul K M) p
            (PolynomialModule.single K 0
              (lieCochainOneEquiv K R M γ₁ (Module.Free.chooseBasis K[X] R i))) +
          Polynomial.aeval (shiftMul K M) p
            (PolynomialModule.single K 0
              (lieCochainOneEquiv K R M γ₂ (Module.Free.chooseBasis K[X] R i)))) := by
      funext i p
      simp [PolynomialModule.single_add]
    rw [hfun, Finsupp.sum_add]
  map_smul' r γ := ConformalLinearMap.ext fun a ↦ by
    have hsm : lieCochainOneEquiv K R M (r • γ) = r • lieCochainOneEquiv K R M γ := by
      rw [← IsScalarTower.algebraMap_smul K[X] r γ, LinearEquiv.map_smul,
        IsScalarTower.algebraMap_smul]
    change (((Module.Free.chooseBasis K[X] R).repr a).sum fun i p ↦
        Polynomial.aeval (shiftMul K M) p
          (PolynomialModule.single K 0
            ((lieCochainOneEquiv K R M (r • γ)) (Module.Free.chooseBasis K[X] R i)))) =
      r • (((Module.Free.chooseBasis K[X] R).repr a).sum fun i p ↦
        Polynomial.aeval (shiftMul K M) p
          (PolynomialModule.single K 0
            ((lieCochainOneEquiv K R M γ) (Module.Free.chooseBasis K[X] R i))))
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    simp [hsm, PolynomialModule.single_smul]

@[simp]
theorem lieCochainOneToCHomOfFree_apply [Module.Free K[X] R]
    (γ : LieConformalCochain K R M 0) :
    lieCochainOneToCHomOfFree K R M γ =
      ConformalLinearMap.liftOfFree (lieCochainOneEquiv K R M γ) := rfl

theorem lieCochainOneOfCHom_lieCochainOneToCHomOfFree [Module.Free K[X] R]
    (γ : LieConformalCochain K R M 0) :
    lieCochainOneOfCHom K R M (lieCochainOneToCHomOfFree K R M γ) = γ := by
  apply (lieCochainOneEquiv K R M).injective
  rw [lieCochainOneOfCHom, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
    lieCochainOneToCHomOfFree_apply, ConformalLinearMap.zeroEval_liftOfFree]

end DegreeOneEquiv

end CochainSpace

section IndexSimplicial

variable (K : Type*) [CommRing K]

/-- Spectral parameter substitution for the $r$-th face map
$a \mapsto a \circ r.\mathrm{succAbove}$, sending $\lambda_k$ ($k < m$) to
`cochainSpectralCoord K (m + 1) (r.succAbove k.castSucc)`. -/
@[expose]
def cochainFaceSubst (m : ℕ) (r : Fin (m + 2)) (k : Fin m) :
    MvPolynomial (Fin (m + 1)) K[X] :=
  cochainSpectralCoord K (m + 1) (r.succAbove k.castSucc)

theorem cochainFaceSubst_apply (m : ℕ) (r : Fin (m + 2)) (k : Fin m) :
    cochainFaceSubst K m r k = cochainSpectralCoord K (m + 1) (r.succAbove k.castSucc) := rfl

theorem polySubstAlg_cochainFaceSubst_spectralCoord_castSucc (m : ℕ)
    (r : Fin (m + 2)) (k : Fin m) :
    polySubstAlg K (cochainFaceSubst K m r) (cochainSpectralCoord K m k.castSucc) =
      cochainSpectralCoord K (m + 1) (r.succAbove k.castSucc) := by
  simp [cochainFaceSubst]

theorem polySubstAlg_cochainFaceSubst_spectralCoord_last (m : ℕ) (r : Fin (m + 2)) :
    polySubstAlg K (cochainFaceSubst K m r) (cochainSpectralCoord K m (Fin.last m)) =
      cochainSpectralCoord K (m + 1) r +
        cochainSpectralCoord K (m + 1) (r.succAbove (Fin.last m)) := by
  rw [cochainSpectralCoord_last]
  simp only [map_sub, map_neg, map_sum, polySubstAlg_C, polySubstAlg_X]
  have h1 := Fin.sum_univ_succAbove (cochainSpectralCoord K (m + 1)) r
  rw [sum_cochainSpectralCoord, Fin.sum_univ_castSucc (f := fun i : Fin (m + 1) ↦
    cochainSpectralCoord K (m + 1) (r.succAbove i))] at h1
  change -MvPolynomial.C Polynomial.X =
    cochainSpectralCoord K (m + 1) r +
      (∑ k : Fin m, cochainFaceSubst K m r k +
        cochainSpectralCoord K (m + 1) (r.succAbove (Fin.last m))) at h1
  have h2 : ∑ k : Fin m, cochainFaceSubst K m r k =
      -MvPolynomial.C Polynomial.X -
        (cochainSpectralCoord K (m + 1) r +
          cochainSpectralCoord K (m + 1) (r.succAbove (Fin.last m))) :=
    eq_sub_of_add_eq (by simpa [add_assoc, add_left_comm] using h1.symm)
  rw [h2]
  abel

/-- Strictly monotone embedding `Fin m → Fin (m + 2)` omitting `r < s`. -/
@[expose]
def skipTwo {m : ℕ} (r s : Fin (m + 2)) (hrs : r < s) (k : Fin m) : Fin (m + 2) :=
  s.succAbove ((r.castPred (Fin.ne_last_of_lt hrs)).succAbove k)

theorem skipTwo_apply {m : ℕ} (r s : Fin (m + 2)) (hrs : r < s) (k : Fin m) :
    skipTwo r s hrs k = s.succAbove ((r.castPred (Fin.ne_last_of_lt hrs)).succAbove k) := rfl

theorem skipTwo_strictMono {m : ℕ} (r s : Fin (m + 2)) (hrs : r < s) :
    StrictMono (skipTwo r s hrs) :=
  (Fin.strictMono_succAbove s).comp
    (Fin.strictMono_succAbove (r.castPred (Fin.ne_last_of_lt hrs)))

theorem skipTwo_injective {m : ℕ} (r s : Fin (m + 2)) (hrs : r < s) :
    Function.Injective (skipTwo r s hrs) :=
  (skipTwo_strictMono r s hrs).injective

private lemma succAbove_castPred_eq {m : ℕ} (r s : Fin (m + 2)) (hrs : r < s) :
    s.succAbove (r.castPred (Fin.ne_last_of_lt hrs)) = r := by
  have hlt : (r.castPred (Fin.ne_last_of_lt hrs)).castSucc < s := by
    rw [Fin.castSucc_castPred]; exact hrs
  rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.castSucc_castPred]

theorem skipTwo_ne_left {m : ℕ} (r s : Fin (m + 2)) (hrs : r < s) (k : Fin m) :
    skipTwo r s hrs k ≠ r := by
  intro h
  exact Fin.succAbove_ne _ _
    (Fin.succAbove_right_injective (h.trans (succAbove_castPred_eq r s hrs).symm))

theorem skipTwo_ne_right {m : ℕ} (r s : Fin (m + 2)) (hrs : r < s) (k : Fin m) :
    skipTwo r s hrs k ≠ s :=
  Fin.succAbove_ne s _

theorem sum_skipTwo {α : Type*} [AddCommMonoid α] {m : ℕ} (r s : Fin (m + 2)) (hrs : r < s)
    (f : Fin (m + 2) → α) :
    f r + f s + ∑ k : Fin m, f (skipTwo r s hrs k) = ∑ x : Fin (m + 2), f x := by
  have hs := Fin.sum_univ_succAbove f s
  have hr := Fin.sum_univ_succAbove (fun y ↦ f (s.succAbove y)) (r.castPred (Fin.ne_last_of_lt hrs))
  rw [succAbove_castPred_eq r s hrs] at hr
  rw [hs, hr]
  simp only [skipTwo]
  abel

/-- Spectral parameter substitution for the bracket face map omitting `r < s`, placing
$\lambda_r + \lambda_s$ in slot $0$ and the remaining coordinates in slots $1, \dots, m - 1$. -/
@[expose]
def cochainBracketSubst :
    (m : ℕ) → (r s : Fin (m + 2)) → r < s → Fin m → MvPolynomial (Fin (m + 1)) K[X]
  | 0, _, _, _ => Fin.elim0
  | m' + 1, r, s, hrs =>
    Fin.cases (cochainSpectralCoord K (m' + 2) r + cochainSpectralCoord K (m' + 2) s)
      (fun k : Fin m' ↦ cochainSpectralCoord K (m' + 2) (skipTwo r s hrs k.castSucc))

@[simp]
theorem cochainBracketSubst_zero {m' : ℕ} (r s : Fin (m' + 3)) (hrs : r < s) :
    cochainBracketSubst K (m' + 1) r s hrs 0 =
      cochainSpectralCoord K (m' + 2) r + cochainSpectralCoord K (m' + 2) s := rfl

@[simp]
theorem cochainBracketSubst_succ {m' : ℕ} (r s : Fin (m' + 3)) (hrs : r < s) (k : Fin m') :
    cochainBracketSubst K (m' + 1) r s hrs k.succ =
      cochainSpectralCoord K (m' + 2) (skipTwo r s hrs k.castSucc) := rfl

theorem polySubstAlg_cochainBracketSubst_zero {m : ℕ} (r s : Fin (m + 2)) (hrs : r < s) :
    polySubstAlg K (cochainBracketSubst K m r s hrs) (cochainSpectralCoord K m 0) =
      cochainSpectralCoord K (m + 1) r + cochainSpectralCoord K (m + 1) s := by
  cases m with
  | zero =>
    have hr : r = 0 := by
      ext; have := r.isLt; have := s.isLt; change r.val < s.val at hrs; simp; omega
    have hs : s = 1 := by
      ext; have := r.isLt; have := s.isLt; change r.val < s.val at hrs; simp; omega
    subst hr; subst hs
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    have h1 : (1 : Fin 2) = Fin.last 1 := rfl
    have h0' : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
    conv_lhs => rw [h0, cochainSpectralCoord_last]
    conv_rhs =>
      rw [h0', h1, cochainSpectralCoord_castSucc, cochainSpectralCoord_last, Fin.sum_univ_one]
    simp
  | succ m' =>
    have h0 : (0 : Fin (m' + 2)) = (0 : Fin (m' + 1)).castSucc := rfl
    rw [h0, cochainSpectralCoord_castSucc, polySubstAlg_X]
    simp [cochainBracketSubst]

theorem polySubstAlg_cochainBracketSubst_succ {m : ℕ} (r s : Fin (m + 2)) (hrs : r < s)
    (k : Fin m) :
    polySubstAlg K (cochainBracketSubst K m r s hrs) (cochainSpectralCoord K m k.succ) =
      cochainSpectralCoord K (m + 1) (skipTwo r s hrs k) := by
  cases m with
  | zero => exact Fin.elim0 k
  | succ m' =>
    refine Fin.lastCases ?_ ?_ k
    · rw [Fin.succ_last, cochainSpectralCoord_last]
      simp only [map_sub, map_neg, map_sum, polySubstAlg_C, polySubstAlg_X]
      rw [Fin.sum_univ_succ]
      simp only [cochainBracketSubst, Fin.cases_zero, Fin.cases_succ]
      have htot := sum_skipTwo r s hrs (cochainSpectralCoord K (m' + 2))
      rw [sum_cochainSpectralCoord, Fin.sum_univ_castSucc] at htot
      have hsub : cochainSpectralCoord K (m' + 2) r + cochainSpectralCoord K (m' + 2) s +
          ∑ j : Fin m', cochainSpectralCoord K (m' + 2) (skipTwo r s hrs j.castSucc) =
            -MvPolynomial.C Polynomial.X -
              cochainSpectralCoord K (m' + 2) (skipTwo r s hrs (Fin.last m')) := by
        apply eq_sub_of_add_eq
        simpa [add_assoc] using htot
      rw [hsub]
      abel
    · intro j
      have hj : (j.castSucc.succ : Fin (m' + 2)) = j.succ.castSucc := rfl
      rw [hj, cochainSpectralCoord_castSucc, polySubstAlg_X]
      simp [cochainBracketSubst]

/-- Equivalence between `Fin n` and `{x : Fin (n + 1) // x ≠ r}` given by `r.succAbove`. -/
@[expose]
def faceEquiv {n : ℕ} (r : Fin (n + 1)) : Fin n ≃ {x : Fin (n + 1) // x ≠ r} :=
  Equiv.ofBijective (fun k ↦ ⟨r.succAbove k, Fin.succAbove_ne r k⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h ↦ Fin.succAbove_right_injective (Subtype.ext_iff.mp h), ?_⟩
    simp [Fintype.card_subtype_compl]

private def insFace {n : ℕ} (r : Fin (n + 1)) : Fin n ⊕ Fin 1 ≃ Fin (n + 1) :=
  (Equiv.sumCongr (faceEquiv r) (Equiv.refl (Fin 1))).trans
    { toFun
        | Sum.inl ⟨x, _⟩ => x
        | Sum.inr _ => r
      invFun x := if hx : x = r then Sum.inr 0 else Sum.inl ⟨x, hx⟩
      left_inv := fun x ↦ by
        rcases x with ⟨y, hy⟩ | u
        · simp [hy]
        · fin_cases u; simp
      right_inv := fun x ↦ by
        by_cases hx : x = r <;> simp [hx] }

private lemma insFace_inl {n : ℕ} (r : Fin (n + 1)) (k : Fin n) :
    insFace r (Sum.inl k) = r.succAbove k := rfl

private lemma insFace_inr {n : ℕ} (r : Fin (n + 1)) (u : Fin 1) :
    insFace r (Sum.inr u) = r := rfl

private lemma insFace_castSucc {n : ℕ} (i : Fin n) :
    (insFace i.castSucc).trans (insFace i.succ).symm =
      Equiv.permCongr (insFace i.succ).symm (Equiv.swap i.castSucc i.succ) := by
  apply Equiv.ext
  intro x
  simp only [Equiv.trans_apply, Equiv.permCongr_apply, Equiv.symm_symm]
  apply (insFace i.succ).injective
  simp only [Equiv.apply_symm_apply]
  cases x with
  | inl k =>
    simp only [insFace_inl]
    rcases lt_trichotomy k i with hlt | rfl | hgt
    · have h1 : k.castSucc ≠ i.castSucc := Fin.ne_of_lt hlt
      have h2 : k.castSucc ≠ i.succ := Fin.ne_of_lt (Nat.lt_succ_of_lt hlt)
      rw [Fin.succAbove_of_castSucc_lt _ _ (by exact hlt),
        Fin.succAbove_of_castSucc_lt _ _ (Nat.lt_succ_of_lt hlt),
        Equiv.swap_apply_of_ne_of_ne h1 h2]
    · rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ,
        Fin.succAbove_of_le_castSucc _ _ le_rfl, Equiv.swap_apply_left]
    · have h1 : k.succ ≠ i.castSucc := Fin.ne_of_gt (Nat.lt_succ_of_lt hgt)
      have h2 : k.succ ≠ i.succ := Fin.ne_of_gt (Fin.succ_lt_succ_iff.mpr hgt)
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (le_of_lt hgt)),
        Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt),
        Equiv.swap_apply_of_ne_of_ne h1 h2]
  | inr u =>
    fin_cases u
    simp [insFace_inr]

private lemma sign_insFace_trans_symm {n : ℕ} (r s : Fin (n + 1)) :
    Equiv.Perm.sign ((insFace r).trans (insFace s).symm) =
      (-1 : ℤˣ) ^ (r.val + s.val) := by
  suffices h : ∀ (t : Fin (n + 1)),
      Equiv.Perm.sign ((insFace t).trans (insFace (Fin.last n)).symm) =
        (-1 : ℤˣ) ^ (n - t.val) by
    have hcomp : (insFace r).trans (insFace s).symm =
        ((insFace s).trans (insFace (Fin.last n)).symm)⁻¹ *
          ((insFace r).trans (insFace (Fin.last n)).symm) := by
      ext x
      simp [Equiv.Perm.coe_mul]
    rw [hcomp, Equiv.Perm.sign_mul, map_inv, h r, h s]
    have hinv : ((-1 : ℤˣ) ^ (n - s.val))⁻¹ = (-1 : ℤˣ) ^ (n - s.val) := by
      rw [← inv_pow]; congr 1
    rw [hinv, ← pow_add]
    have hpar : (n - s.val) + (n - r.val) + (r.val + s.val) = 2 * n := by omega
    have h2 : (-1 : ℤˣ) ^ ((n - s.val) + (n - r.val) + (r.val + s.val)) = 1 := by
      rw [hpar, pow_mul]; norm_num
    have hcalc : (-1 : ℤˣ) ^ (n - s.val + (n - r.val)) =
        (-1 : ℤˣ) ^ (n - s.val + (n - r.val)) *
          ((-1 : ℤˣ) ^ (r.val + s.val) * (-1 : ℤˣ) ^ (r.val + s.val)) := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hcalc, ← mul_assoc, ← pow_add, h2, one_mul]
  intro t
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n - t.val = k := ⟨n - t.val, rfl⟩
  induction k generalizing t with
  | zero =>
    have ht : t = Fin.last n := by ext; simp; omega
    subst ht
    simp
  | succ k ih =>
    have ht_lt : t.val < n := by omega
    let i : Fin n := ⟨t.val, ht_lt⟩
    have ht_eq : t = i.castSucc := rfl
    have hsucc : n - i.succ.val = k := by simp [i]; omega
    have hstep : (insFace i.castSucc).trans (insFace (Fin.last n)).symm =
        ((insFace i.succ).trans (insFace (Fin.last n)).symm) *
          ((insFace i.castSucc).trans (insFace i.succ).symm) := by
      ext x
      simp [Equiv.Perm.coe_mul]
    rw [ht_eq, hstep, Equiv.Perm.sign_mul, ih i.succ hsucc, insFace_castSucc,
      Equiv.Perm.sign_permCongr, Equiv.Perm.sign_swap (Fin.ne_of_lt (Nat.lt_succ_self i)),
      ← pow_succ]
    congr 1
    simp [i]; omega

/-- Induced permutation on `Fin n` transporting `r.succAbove` along `τ`. -/
def facePerm {n : ℕ} (r : Fin (n + 1)) (τ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin n) :=
  let eτ : {x : Fin (n + 1) // x ≠ r} ≃ {x : Fin (n + 1) // x ≠ τ r} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨τ x, fun h ↦ hx (τ.injective h)⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨τ.symm y, fun h ↦ hy (by rw [← h, Equiv.apply_symm_apply])⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Equiv.symm_apply_apply τ x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (Equiv.apply_symm_apply τ y) }
  ((faceEquiv r).trans eτ).trans (faceEquiv (τ r)).symm

theorem succAbove_facePerm {n : ℕ} (r : Fin (n + 1)) (τ : Equiv.Perm (Fin (n + 1)))
    (k : Fin n) :
    (τ r).succAbove (facePerm r τ k) = τ (r.succAbove k) := by
  have h := congrArg Subtype.val
    ((faceEquiv (τ r)).apply_symm_apply
      ⟨τ (r.succAbove k), fun h ↦ Fin.succAbove_ne r k (τ.injective h)⟩)
  exact h

theorem sign_facePerm {n : ℕ} (r : Fin (n + 1)) (τ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm.sign (facePerm r τ) =
      (-1 : ℤˣ) ^ (r.val + (τ r).val) * Equiv.Perm.sign τ := by
  have hconj : Equiv.Perm.sumCongr (facePerm r τ) (1 : Equiv.Perm (Fin 1)) =
      Equiv.permCongr (insFace (τ r)).symm τ * ((insFace r).trans (insFace (τ r)).symm) := by
    ext x
    cases x with
    | inl k =>
      apply (insFace (τ r)).injective
      simp [insFace_inl, succAbove_facePerm, Equiv.Perm.coe_mul]
    | inr u =>
      fin_cases u
      apply (insFace (τ r)).injective
      simp [insFace_inr, Equiv.Perm.coe_mul]
  have hsign1 : Equiv.Perm.sign (Equiv.Perm.sumCongr (facePerm r τ) (1 : Equiv.Perm (Fin 1))) =
      Equiv.Perm.sign (facePerm r τ) := by
    rw [Equiv.Perm.sign_sumCongr, map_one, mul_one]
  rw [← hsign1, hconj, Equiv.Perm.sign_mul, Equiv.Perm.sign_permCongr, sign_insFace_trans_symm,
    mul_comm]

/-- Equivalence between `Fin m` and `{x : Fin (m + 2) // x ≠ r ∧ x ≠ s}` given by
`skipTwo r s hrs`. -/
@[expose]
def skipTwoEquiv {m : ℕ} (r s : Fin (m + 2)) (hrs : r < s) :
    Fin m ≃ {x : Fin (m + 2) // x ≠ r ∧ x ≠ s} :=
  Equiv.ofBijective (fun k ↦ ⟨skipTwo r s hrs k, skipTwo_ne_left r s hrs k,
      skipTwo_ne_right r s hrs k⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h ↦ skipTwo_injective r s hrs (Subtype.ext_iff.mp h), ?_⟩
    have hcard :
        Fintype.card {x : Fin (m + 2) // x ≠ r ∧ x ≠ s} + 2 = Fintype.card (Fin (m + 2)) := by
      have h1 : Fintype.card {x : Fin (m + 2) // x ≠ s} = m + 1 := by
        simp [Fintype.card_subtype_compl]
      let e : {x : Fin (m + 2) // x ≠ r ∧ x ≠ s} ≃
          {y : {x : Fin (m + 2) // x ≠ s} // y ≠ ⟨r, Fin.ne_of_lt hrs⟩} :=
        { toFun := fun ⟨x, hxr, hxs⟩ ↦ ⟨⟨x, hxs⟩, fun h ↦ hxr (Subtype.ext_iff.mp h)⟩
          invFun := fun ⟨⟨x, hxs⟩, hxr⟩ ↦ ⟨x, fun h ↦ hxr (Subtype.ext h), hxs⟩
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      rw [Fintype.card_congr e, Fintype.card_subtype_compl, h1]
      simp
    simp at hcard
    simp [hcard]

/-- Induced permutation on `Fin m` transporting `skipTwo r s hrs` along `τ` (`τ r < τ s`). -/
def bracketTailPerm {m : ℕ} (r s : Fin (m + 2)) (hrs : r < s)
    (τ : Equiv.Perm (Fin (m + 2))) (hτ : τ r < τ s) : Equiv.Perm (Fin m) :=
  let eτ : {x : Fin (m + 2) // x ≠ r ∧ x ≠ s} ≃ {x : Fin (m + 2) // x ≠ τ r ∧ x ≠ τ s} :=
    { toFun := fun ⟨x, hxr, hxs⟩ ↦
        ⟨τ x, fun h ↦ hxr (τ.injective h), fun h ↦ hxs (τ.injective h)⟩
      invFun := fun ⟨y, hyr, hys⟩ ↦
        ⟨τ.symm y, fun h ↦ hyr (by rw [← h, Equiv.apply_symm_apply]),
         fun h ↦ hys (by rw [← h, Equiv.apply_symm_apply])⟩
      left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (Equiv.symm_apply_apply τ _)
      right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (Equiv.apply_symm_apply τ _) }
  ((skipTwoEquiv r s hrs).trans eτ).trans (skipTwoEquiv (τ r) (τ s) hτ).symm

theorem skipTwo_bracketTailPerm {m : ℕ} (r s : Fin (m + 2)) (hrs : r < s)
    (τ : Equiv.Perm (Fin (m + 2))) (hτ : τ r < τ s) (k : Fin m) :
    skipTwo (τ r) (τ s) hτ (bracketTailPerm r s hrs τ hτ k) = τ (skipTwo r s hrs k) := by
  have h := congrArg Subtype.val
    ((skipTwoEquiv (τ r) (τ s) hτ).apply_symm_apply
      ⟨τ (skipTwo r s hrs k),
       fun h ↦ skipTwo_ne_left r s hrs k (τ.injective h),
       fun h ↦ skipTwo_ne_right r s hrs k (τ.injective h)⟩)
  exact h

private def insTwo {m : ℕ} (r s : Fin (m + 2)) (hrs : r < s) :
    Fin m ⊕ (Fin 1 ⊕ Fin 1) ≃ Fin (m + 2) :=
  (Equiv.sumAssoc (Fin m) (Fin 1) (Fin 1)).symm.trans
    ((Equiv.sumCongr (insFace (r.castPred (Fin.ne_last_of_lt hrs))) (Equiv.refl (Fin 1))).trans
      (insFace s))

private lemma insTwo_inl {m : ℕ} (r s : Fin (m + 2)) (hrs : r < s) (k : Fin m) :
    insTwo r s hrs (Sum.inl k) = skipTwo r s hrs k := rfl

private lemma insTwo_inr_inl {m : ℕ} (r s : Fin (m + 2)) (hrs : r < s) (u : Fin 1) :
    insTwo r s hrs (Sum.inr (Sum.inl u)) = r :=
  succAbove_castPred_eq r s hrs

private lemma insTwo_inr_inr {m : ℕ} (r s : Fin (m + 2)) (hrs : r < s) (u : Fin 1) :
    insTwo r s hrs (Sum.inr (Sum.inr u)) = s := rfl

theorem sign_bracketTailPerm {m : ℕ} (r s : Fin (m + 2)) (hrs : r < s)
    (τ : Equiv.Perm (Fin (m + 2))) (hτ : τ r < τ s) :
    Equiv.Perm.sign (bracketTailPerm r s hrs τ hτ) =
      (-1 : ℤˣ) ^ (r.val + s.val + (τ r).val + (τ s).val) * Equiv.Perm.sign τ := by
  have hconj : Equiv.Perm.sumCongr (bracketTailPerm r s hrs τ hτ)
      (1 : Equiv.Perm (Fin 1 ⊕ Fin 1)) =
      Equiv.permCongr (insTwo (τ r) (τ s) hτ).symm τ *
        ((insTwo r s hrs).trans (insTwo (τ r) (τ s) hτ).symm) := by
    ext x
    rcases x with k | (u | u)
    · apply (insTwo (τ r) (τ s) hτ).injective
      simp [insTwo_inl, skipTwo_bracketTailPerm, Equiv.Perm.coe_mul]
    · apply (insTwo (τ r) (τ s) hτ).injective
      simp [insTwo_inr_inl, Equiv.Perm.coe_mul]
    · apply (insTwo (τ r) (τ s) hτ).injective
      simp [insTwo_inr_inr, Equiv.Perm.coe_mul]
  have hsign1 : Equiv.Perm.sign (Equiv.Perm.sumCongr (bracketTailPerm r s hrs τ hτ)
      (1 : Equiv.Perm (Fin 1 ⊕ Fin 1))) =
      Equiv.Perm.sign (bracketTailPerm r s hrs τ hτ) := by
    rw [Equiv.Perm.sign_sumCongr, map_one, mul_one]
  let pFace : Equiv.Perm (Fin m ⊕ Fin 1) :=
    (insFace (r.castPred (Fin.ne_last_of_lt hrs))).trans
      (insFace ((τ r).castPred (Fin.ne_last_of_lt hτ))).symm
  let eR : (Fin m ⊕ Fin 1) ⊕ Fin 1 ≃ Fin (m + 1) ⊕ Fin 1 :=
    Equiv.sumCongr (insFace ((τ r).castPred (Fin.ne_last_of_lt hτ))) (Equiv.refl (Fin 1))
  have htrans : (insTwo r s hrs).trans (insTwo (τ r) (τ s) hτ).symm =
      Equiv.permCongr (Equiv.sumAssoc (Fin m) (Fin 1) (Fin 1))
        (Equiv.permCongr eR.symm ((insFace s).trans (insFace (τ s)).symm) *
          Equiv.Perm.sumCongr (α := Fin m ⊕ Fin 1) (β := Fin 1)
            pFace (1 : Equiv.Perm (Fin 1))) := by
    ext x
    apply (insTwo (τ r) (τ s) hτ).injective
    rw [Equiv.trans_apply, Equiv.apply_symm_apply]
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.coe_mul, Function.comp_apply]
    change insTwo r s hrs x =
      insFace (τ s) (eR ((Equiv.sumAssoc (Fin m) (Fin 1) (Fin 1)).symm
        ((Equiv.sumAssoc (Fin m) (Fin 1) (Fin 1)) (eR.symm (((insFace s).trans (insFace (τ s)).symm)
          (eR ((Equiv.Perm.sumCongr (α := Fin m ⊕ Fin 1) (β := Fin 1)
            pFace (1 : Equiv.Perm (Fin 1))) ((Equiv.sumAssoc (Fin m) (Fin 1) (Fin 1)).symm x))))))))
    rw [Equiv.symm_apply_apply (Equiv.sumAssoc (Fin m) (Fin 1) (Fin 1)),
      Equiv.apply_symm_apply eR, Equiv.trans_apply, Equiv.apply_symm_apply (insFace (τ s))]
    rcases x with k | (u | u)
    · simp only [insTwo_inl, skipTwo, Equiv.sumAssoc_symm_apply_inl, Equiv.Perm.sumCongr_apply,
        Sum.map_inl, Equiv.Perm.coe_one, eR, Equiv.sumCongr_apply, Equiv.coe_refl, pFace,
        Equiv.trans_apply, Equiv.apply_symm_apply, insFace_inl]
    · simp only [insTwo_inr_inl, Equiv.sumAssoc_symm_apply_inr_inl, Equiv.Perm.sumCongr_apply,
        Sum.map_inl, Equiv.Perm.coe_one, eR, Equiv.sumCongr_apply, Equiv.coe_refl, pFace,
        Equiv.trans_apply, Equiv.apply_symm_apply, insFace_inl, insFace_inr]
      exact (succAbove_castPred_eq r s hrs).symm
    · rfl
  rw [← hsign1, hconj, Equiv.Perm.sign_mul, Equiv.Perm.sign_permCongr, htrans,
    Equiv.Perm.sign_permCongr, Equiv.Perm.sign_mul, Equiv.Perm.sign_permCongr,
    Equiv.Perm.sign_sumCongr, map_one, mul_one, sign_insFace_trans_symm,
    sign_insFace_trans_symm, mul_comm]
  simp only [Fin.coe_castPred]
  rw [← pow_add]
  congr 1
  ring

end IndexSimplicial

end Papers.arxiv_2210_00466
