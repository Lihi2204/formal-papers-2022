module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudra Narayan Padhan, Ibrahem Yakzan Hasan,
   Sushree Sangeeta Pradhan, "On the dimension of non-abelian tensor square of Lie
   superalgebras", arXiv:2209.09514 (v1), https://arxiv.org/abs/2209.09514v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_09514.Basic
public import Papers.arxiv_2209_09514.QuadraticFunctor
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Sum.Order

import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Binary Decomposition, Free Bases, Dimension Formulas, and Tensor Injectivity for `Γ(M)`

This module develops the structural and basis-level theory of Whitehead's universal quadratic
superfunctor `Gamma` constructed in `Papers.arxiv_2209_09514.QuadraticFunctor`: the binary
direct-sum decomposition `Γ(M ⊕ N) ≃ₗ[R] Γ(M) × Γ(N) × (M ⊗_R N)`, ordered homogeneous free
bases for `Γ(M)`, `Γ(M)_0`, and `Γ(M)_1`, finite-dimensional superdimension formulas, the `A(0 | 2)`
ungraded-vs-graded counterexample, and injectivity of `gammaToSymTensor : Γ(M) →ₗ[R] M ⊗_R M`
for free superspaces.

## Main declarations

- `Papers.arxiv_2209_09514.gammaProdEquiv`,
  `Papers.arxiv_2209_09514.mem_gammaGrading_prod_iff`: canonical parity-preserving isomorphism
  `Γ(M ⊕ N) ≃ₗ[R] Γ(M) × Γ(N) × (M ⊗_R N)`.
- `Papers.arxiv_2209_09514.gammaBasis`, `Papers.arxiv_2209_09514.gammaEvenBasis`,
  `Papers.arxiv_2209_09514.gammaOddBasis`,
  `Papers.arxiv_2209_09514.finrank_gammaGrading_zero`,
  `Papers.arxiv_2209_09514.finrank_gammaGrading_zero_eq`,
  `Papers.arxiv_2209_09514.finrank_gammaGrading_one`: ordered free bases for `Γ(M)`, `Γ(M)_0`,
  and `Γ(M)_1`, together with finite-dimensional superdimension formulas.
- `Papers.arxiv_2209_09514.oddPlaneGrading`,
  `Papers.arxiv_2209_09514.bGamma_oddPlaneGrading_ne_comm`,
  `Papers.arxiv_2209_09514.not_exists_ungraded_quadratic_bGamma_oddPlaneGrading`: concrete
  obstruction showing that on a `2`-dimensional purely odd superspace when `2` is invertible,
  `bGamma` is graded-symmetric rather than symmetric and cannot arise from a single ungraded map.
- `Papers.arxiv_2209_09514.gammaToSymTensor`,
  `Papers.arxiv_2209_09514.gammaToSymTensor_injective`: canonical even homomorphism
  `Γ(M) →ₗ[R] M ⊗_R M` and its injectivity whenever `M_0` and `M_1` are free `R`-modules.

## Source correspondence

- `main.tex` (`arXiv:2209.09514v1`), Section 3, lines 400–440:
  - Proposition 3.8 (`\label{pro310}`, lines 400–403): `gammaProdEquiv`.
  - Proposition 3.11 (`\label{th3.3}`, lines 436–439): `gammaBasis`, `gammaEvenBasis`,
    `gammaOddBasis`, `finrank_gammaGrading_zero`, `finrank_gammaGrading_one`.
  - Symmetrized-tensor injectivity (used for Proposition 3.12):
    `gammaToSymTensor_injective`.

## Formalization Notes

- In `arXiv:2209.09514v1`, Section 3, Definition 3.9 (lines 409–416) defines an ungraded quadratic
  map `φ : M → N` on the whole module `M` with symmetric polarization `φ(m + m') - φ(m) - φ(m')`,
  whereas Proposition 3.10 (lines 423–426) calls the pair `γ_M = (γ_0, b_γ)` with
  `γ_0 : M_0 → Γ(M)` (written `Γ(M_0)` in line 424) and `b_γ : M × M → Γ(M)` a quadratic map.
  Because `b_γ` is Koszul-symmetric (`x ⊗ y = (-1)^{|x||y|} y ⊗ x`) rather than symmetric on odd
  elements, `b_γ` cannot be the polarization of any ungraded map `φ : M → Γ(M)` when `M_1` has
  rank at least `2` and `2` is invertible (`not_exists_ungraded_quadratic_bGamma_oddPlaneGrading`);
  meanwhile `γ_0` is an ungraded quadratic map on `M_0` valued in `Γ(M)`
  (`isQuadraticMap_gammaZero`), and the full universal data is accurately captured by the graded
  notion `IsSuperQuadraticPair` (`isSuperQuadraticPair_gamma`).
-/

@[expose] public section

namespace Papers.arxiv_2209_09514

open scoped TensorProduct

private lemma units_smul_mem {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) (u : ℤˣ) {x : M} (hx : x ∈ S) : u • x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> [simpa; simpa using S.neg_mem hx]

private lemma map_units_smul {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) :
    f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-! ### 4. Direct-Sum Decomposition `Γ(M ⊕ N) ≃ₗ[R] Γ(M) × Γ(N) × (M ⊗_R N)` -/

section GammaProd
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]

/-- Cross-term `R`-bilinear map `(M × N) →ₗ[R] (M × N) →ₗ[R] TensorProduct R M N` sending
homogeneous pairs `(x, y)` to `x.1 ⊗ₜ y.2 + (-1)^{|x||y|} y.1 ⊗ₜ x.2`. -/
def crossBilin : (M × N) →ₗ[R] (M × N) →ₗ[R] TensorProduct R M N :=
  LinearMap.mk₂ R
    (fun x y ↦
      x.1 ⊗ₜ[R] y.2 + y.1 ⊗ₜ[R] Superalgebra.proj 𝒩 0 x.2 +
        Superalgebra.parityInvolution ℳ y.1 ⊗ₜ[R] Superalgebra.proj 𝒩 1 x.2)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, TensorProduct.add_tmul,
        TensorProduct.tmul_add]; abel)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_add])
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, TensorProduct.add_tmul,
        TensorProduct.tmul_add]; abel)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_add])

private lemma crossBilin_apply_of_mem {i j : ZMod 2} {x y : M × N}
    (hx : x ∈ prodSuperGrading ℳ 𝒩 i) (hy : y ∈ prodSuperGrading ℳ 𝒩 j) :
    crossBilin ℳ 𝒩 x y =
      x.1 ⊗ₜ[R] y.2 + Superalgebra.koszulSign i j • (y.1 ⊗ₜ[R] x.2) := by
  simp only [crossBilin, LinearMap.mk₂_apply]
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · rw [Superalgebra.proj_of_mem_same 𝒩 hx.2,
      Superalgebra.proj_of_mem_ne 𝒩 hx.2 (by decide), TensorProduct.tmul_zero, add_zero,
      Superalgebra.koszulSign_zero_left, one_smul]
  · rw [Superalgebra.proj_of_mem_ne 𝒩 hx.2 (by decide),
      Superalgebra.proj_of_mem_same 𝒩 hx.2, TensorProduct.tmul_zero, add_zero,
      ← Superalgebra.parityTwist_one ℳ, Superalgebra.parityTwist_apply_of_mem ℳ 1 hy.1,
      Superalgebra.koszulSign_comm j 1]
    rcases Int.units_eq_one_or (Superalgebra.koszulSign 1 j) with h | h
    · simp [h]
    · simp [h, TensorProduct.neg_tmul]

lemma isSuperQuadraticPair_prod :
    IsSuperQuadraticPair
      (prodSuperGrading ℳ 𝒩)
      (fun i ↦ (gammaGrading ℳ i).prod ((gammaGrading 𝒩 i).prod (tensorSuperGrading ℳ 𝒩 i)))
      (fun pn₀ ↦
        (gammaZero ℳ ⟨pn₀.1.1, pn₀.2.1⟩,
          (gammaZero 𝒩 ⟨pn₀.1.2, pn₀.2.2⟩, pn₀.1.1 ⊗ₜ[R] pn₀.1.2)))
      (LinearMap.mk₂ R
        (fun x y ↦ (bGamma ℳ x.1 y.1, (bGamma 𝒩 x.2 y.2, crossBilin ℳ 𝒩 x y)))
        (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)
        (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pn₀
    exact ⟨gammaZero_mem_zero ℳ _, gammaZero_mem_zero 𝒩 _,
      by simpa using tmul_mem_tensorSuperGrading ℳ 𝒩 pn₀.2.1 pn₀.2.2⟩
  · intro i j x y hx hy
    refine ⟨bGamma_mem_grading ℳ hx.1 hy.1, bGamma_mem_grading 𝒩 hx.2 hy.2, ?_⟩
    change crossBilin ℳ 𝒩 x y ∈ tensorSuperGrading ℳ 𝒩 (i + j)
    rw [crossBilin_apply_of_mem ℳ 𝒩 hx hy]
    refine add_mem (tmul_mem_tensorSuperGrading ℳ 𝒩 hx.1 hy.2) ?_
    rw [add_comm i j]
    exact units_smul_mem _ _ (tmul_mem_tensorSuperGrading ℳ 𝒩 hy.1 hx.2)
  · intro r pn₀
    refine Prod.ext (gammaZero_smul ℳ r ⟨pn₀.1.1, pn₀.2.1⟩)
      (Prod.ext (gammaZero_smul 𝒩 r ⟨pn₀.1.2, pn₀.2.2⟩) ?_)
    change (r • pn₀.1.1) ⊗ₜ[R] (r • pn₀.1.2) = (r ^ 2) • (pn₀.1.1 ⊗ₜ[R] pn₀.1.2)
    rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, ← sq]
  · intro pn₀ pn'₀
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change gammaZero ℳ (⟨pn₀.1.1, pn₀.2.1⟩ + ⟨pn'₀.1.1, pn'₀.2.1⟩) -
          gammaZero ℳ ⟨pn₀.1.1, pn₀.2.1⟩ - gammaZero ℳ ⟨pn'₀.1.1, pn'₀.2.1⟩ =
        bGamma ℳ pn₀.1.1 pn'₀.1.1
      rw [gammaZero_add]; abel
    · change gammaZero 𝒩 (⟨pn₀.1.2, pn₀.2.2⟩ + ⟨pn'₀.1.2, pn'₀.2.2⟩) -
          gammaZero 𝒩 ⟨pn₀.1.2, pn₀.2.2⟩ - gammaZero 𝒩 ⟨pn'₀.1.2, pn'₀.2.2⟩ =
        bGamma 𝒩 pn₀.1.2 pn'₀.1.2
      rw [gammaZero_add]; abel
    · change (pn₀.1.1 + pn'₀.1.1) ⊗ₜ[R] (pn₀.1.2 + pn'₀.1.2) -
          pn₀.1.1 ⊗ₜ[R] pn₀.1.2 - pn'₀.1.1 ⊗ₜ[R] pn'₀.1.2 =
        crossBilin ℳ 𝒩 pn₀.1 pn'₀.1
      rw [crossBilin_apply_of_mem ℳ 𝒩 pn₀.2 pn'₀.2, Superalgebra.koszulSign_zero_left, one_smul,
        TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add]
      abel
  · intro i j x y hx hy
    refine Prod.ext (bGamma_comm_of_mem ℳ hx.1 hy.1)
      (Prod.ext (bGamma_comm_of_mem 𝒩 hx.2 hy.2) ?_)
    change crossBilin ℳ 𝒩 x y = Superalgebra.koszulSign i j • crossBilin ℳ 𝒩 y x
    rw [crossBilin_apply_of_mem ℳ 𝒩 hx hy, crossBilin_apply_of_mem ℳ 𝒩 hy hx, smul_add, smul_smul,
      Superalgebra.koszulSign_comm j i, Superalgebra.koszulSign_mul_self, one_smul, add_comm]
  · intro y hy
    refine Prod.ext (bGamma_self_of_mem_one ℳ hy.1)
      (Prod.ext (bGamma_self_of_mem_one 𝒩 hy.2) ?_)
    change crossBilin ℳ 𝒩 y y = 0
    rw [crossBilin_apply_of_mem ℳ 𝒩 hy hy, Superalgebra.koszulSign_one_one, Units.neg_smul,
      one_smul, add_neg_cancel]

omit [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] in
lemma isHomogeneous_inl_prod :
    TauCeti.LinearMap.IsHomogeneous (LinearMap.inl R M N) ℳ (prodSuperGrading ℳ 𝒩) 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun i _ hx ↦ by
    rw [add_zero]; exact ⟨hx, zero_mem (𝒩 i)⟩

omit [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] in
lemma isHomogeneous_inr_prod :
    TauCeti.LinearMap.IsHomogeneous (LinearMap.inr R M N) 𝒩 (prodSuperGrading ℳ 𝒩) 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun i _ hy ↦ by
    rw [add_zero]; exact ⟨zero_mem (ℳ i), hy⟩

/-- Canonical cross-term lift `M ⊗_R N →ₗ[R] Γ(M ⊕ N)` sending `m ⊗ₜ n` to `b_γ((m, 0), (0, n))`. -/
noncomputable def gammaProdCrossLift :
    TensorProduct R M N →ₗ[R] Gamma (prodSuperGrading ℳ 𝒩) :=
  TensorProduct.lift <|
    LinearMap.mk₂ R (fun m n ↦ bGamma (prodSuperGrading ℳ 𝒩) (m, 0) (0, n))
      (fun m₁ m₂ n ↦ by
        rw [show (m₁ + m₂, (0 : N)) = (m₁, (0 : N)) + (m₂, (0 : N)) by ext <;> simp, map_add,
          LinearMap.add_apply])
      (fun r m n ↦ by
        rw [show (r • m, (0 : N)) = r • (m, (0 : N)) by ext <;> simp, map_smul,
          LinearMap.smul_apply])
      (fun m n₁ n₂ ↦ by
        rw [show ((0 : M), n₁ + n₂) = ((0 : M), n₁) + ((0 : M), n₂) by ext <;> simp, map_add])
      (fun r m n ↦ by
        rw [show ((0 : M), r • n) = r • ((0 : M), n) by ext <;> simp, map_smul])

/-- Canonical `R`-linear isomorphism `Γ(M ⊕ N) ≃ₗ[R] Γ(M) × Γ(N) × (M ⊗_R N)` for any two
`R`-superspaces `(M, ℳ)` and `(N, 𝒩)`. -/
noncomputable def gammaProdEquiv :
    Gamma (prodSuperGrading ℳ 𝒩) ≃ₗ[R]
      Gamma ℳ × Gamma 𝒩 × TensorProduct R M N :=
  let fwd : Gamma (prodSuperGrading ℳ 𝒩) →ₗ[R]
      Gamma ℳ × Gamma 𝒩 × TensorProduct R M N :=
    gammaLift (isSuperQuadraticPair_prod ℳ 𝒩)
  let inv : Gamma ℳ × Gamma 𝒩 × TensorProduct R M N →ₗ[R]
      Gamma (prodSuperGrading ℳ 𝒩) :=
    (gammaMap (isHomogeneous_inl_prod ℳ 𝒩)).coprod
      ((gammaMap (isHomogeneous_inr_prod ℳ 𝒩)).coprod (gammaProdCrossLift ℳ 𝒩))
  LinearEquiv.ofLinearMap fwd inv
    (LinearMap.ext fun p ↦ by
      have h1 : (fwd.comp inv).comp
          (LinearMap.inl R (Gamma ℳ) (Gamma 𝒩 × TensorProduct R M N)) =
          LinearMap.inl R (Gamma ℳ) (Gamma 𝒩 × TensorProduct R M N) :=
        gamma_hom_ext ℳ
          (fun m₀ ↦ by
            simp only [fwd, inv, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.coprod_apply,
              map_zero, add_zero, gammaMap_gammaZero, gammaLift_gammaZero]
            refine Prod.ext rfl (Prod.ext ?_ (TensorProduct.tmul_zero N (m₀ : M)))
            change gammaZero 𝒩 0 = 0
            exact gammaZero_zero 𝒩)
          (fun m m' ↦ by
            simp only [fwd, inv, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.coprod_apply,
              map_zero, add_zero, gammaMap_bGamma, gammaLift_bGamma, LinearMap.mk₂_apply]
            exact Prod.ext rfl (Prod.ext (by simp) (by simp [crossBilin])))
      have h2 : ((fwd.comp inv).comp
            (LinearMap.inr R (Gamma ℳ) (Gamma 𝒩 × TensorProduct R M N))).comp
            (LinearMap.inl R (Gamma 𝒩) (TensorProduct R M N)) =
          (LinearMap.inr R (Gamma ℳ) (Gamma 𝒩 × TensorProduct R M N)).comp
            (LinearMap.inl R (Gamma 𝒩) (TensorProduct R M N)) :=
        gamma_hom_ext 𝒩
          (fun n₀ ↦ by
            simp only [fwd, inv, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
              LinearMap.coprod_apply, map_zero, zero_add, add_zero, gammaMap_gammaZero,
              gammaLift_gammaZero]
            refine Prod.ext ?_ (Prod.ext rfl (TensorProduct.zero_tmul M (n₀ : N)))
            change gammaZero ℳ 0 = 0
            exact gammaZero_zero ℳ)
          (fun n n' ↦ by
            simp only [fwd, inv, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
              LinearMap.coprod_apply, map_zero, zero_add, add_zero, gammaMap_bGamma,
              gammaLift_bGamma, LinearMap.mk₂_apply]
            exact Prod.ext (by simp) (Prod.ext rfl (by simp [crossBilin])))
      have h3 : ((fwd.comp inv).comp
            (LinearMap.inr R (Gamma ℳ) (Gamma 𝒩 × TensorProduct R M N))).comp
            (LinearMap.inr R (Gamma 𝒩) (TensorProduct R M N)) =
          (LinearMap.inr R (Gamma ℳ) (Gamma 𝒩 × TensorProduct R M N)).comp
            (LinearMap.inr R (Gamma 𝒩) (TensorProduct R M N)) :=
        TensorProduct.ext' fun m n ↦ by
          simp [fwd, inv, gammaProdCrossLift, crossBilin]
      rcases p with ⟨u, v, t⟩
      have hsplit : (u, (v, t)) = (u, 0) + (0, (v, 0)) + (0, (0, t)) := by ext <;> simp
      rw [hsplit, map_add, map_add, LinearMap.id_apply]
      simpa using congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (DFunLike.congr_fun h1 u) (DFunLike.congr_fun h2 v))
        (DFunLike.congr_fun h3 t))
    (gamma_hom_ext_of_mem (prodSuperGrading ℳ 𝒩)
      (fun pn₀ ↦ by
        simp only [fwd, inv, gammaProdCrossLift, LinearMap.comp_apply, LinearMap.id_apply,
          gammaLift_gammaZero, LinearMap.coprod_apply, gammaMap_gammaZero,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.inl_apply, LinearMap.inr_apply]
        have hadd := gammaZero_add (prodSuperGrading ℳ 𝒩)
          ⟨(pn₀.1.1, 0), pn₀.2.1, zero_mem _⟩ ⟨(0, pn₀.1.2), zero_mem _, pn₀.2.2⟩
        have hpn :
            (⟨(pn₀.1.1, 0), pn₀.2.1, zero_mem _⟩ : ↥(prodSuperGrading ℳ 𝒩 0)) +
              ⟨(0, pn₀.1.2), zero_mem _, pn₀.2.2⟩ = pn₀ :=
          Subtype.ext (Prod.ext (add_zero _) (zero_add _))
        rw [hpn] at hadd; rw [hadd, add_assoc])
      (fun i j x hx y hy ↦ by
        simp only [fwd, inv, gammaProdCrossLift, LinearMap.comp_apply, LinearMap.id_apply,
          gammaLift_bGamma, LinearMap.mk₂_apply, crossBilin_apply_of_mem ℳ 𝒩 hx hy,
          LinearMap.coprod_apply, gammaMap_bGamma, LinearMap.inl_apply, LinearMap.inr_apply,
          map_add, map_units_smul, TensorProduct.lift.tmul]
        have hcomm :
            Superalgebra.koszulSign i j •
                bGamma (prodSuperGrading ℳ 𝒩) (y.1, 0) (0, x.2) =
              bGamma (prodSuperGrading ℳ 𝒩) (0, x.2) (y.1, 0) :=
          (bGamma_comm_of_mem (prodSuperGrading ℳ 𝒩)
            (show ((0 : M), x.2) ∈ prodSuperGrading ℳ 𝒩 i from ⟨zero_mem _, hx.2⟩)
            (show (y.1, (0 : N)) ∈ prodSuperGrading ℳ 𝒩 j from ⟨hy.1, zero_mem _⟩)).symm
        rw [hcomm]
        calc
          bGamma (prodSuperGrading ℳ 𝒩) (x.1, 0) (y.1, 0) +
              (bGamma (prodSuperGrading ℳ 𝒩) (0, x.2) (0, y.2) +
                (bGamma (prodSuperGrading ℳ 𝒩) (x.1, 0) (0, y.2) +
                  bGamma (prodSuperGrading ℳ 𝒩) (0, x.2) (y.1, 0)))
            = (bGamma (prodSuperGrading ℳ 𝒩) (x.1, 0) (y.1, 0) +
                  bGamma (prodSuperGrading ℳ 𝒩) (x.1, 0) (0, y.2)) +
                (bGamma (prodSuperGrading ℳ 𝒩) (0, x.2) (y.1, 0) +
                  bGamma (prodSuperGrading ℳ 𝒩) (0, x.2) (0, y.2)) := by abel
          _ = bGamma (prodSuperGrading ℳ 𝒩) ((x.1, 0) + (0, x.2)) ((y.1, 0) + (0, y.2)) := by
            rw [← map_add (bGamma (prodSuperGrading ℳ 𝒩) (x.1, 0)),
              ← map_add (bGamma (prodSuperGrading ℳ 𝒩) (0, x.2)),
              ← LinearMap.add_apply, ← map_add]
          _ = bGamma (prodSuperGrading ℳ 𝒩) x y := by
            rw [Prod.mk_add_mk, Prod.mk_add_mk, add_zero, zero_add, add_zero, zero_add]))

/-- Evaluation of `gammaProdEquiv ℳ 𝒩` on `gammaZero`. -/
@[simp, grind =]
theorem gammaProdEquiv_gammaZero (pn₀ : ↥(prodSuperGrading ℳ 𝒩 0)) :
    gammaProdEquiv ℳ 𝒩 (gammaZero (prodSuperGrading ℳ 𝒩) pn₀) =
      (gammaZero ℳ ⟨pn₀.1.1, pn₀.2.1⟩,
        (gammaZero 𝒩 ⟨pn₀.1.2, pn₀.2.2⟩, pn₀.1.1 ⊗ₜ[R] pn₀.1.2)) := by
  change gammaLift (isSuperQuadraticPair_prod ℳ 𝒩) _ = _
  rw [gammaLift_gammaZero]

/-- Evaluation of `gammaProdEquiv ℳ 𝒩` on homogeneous pairs in `bGamma`. -/
theorem gammaProdEquiv_bGamma_of_mem {i j : ZMod 2} {x y : M × N}
    (hx : x ∈ prodSuperGrading ℳ 𝒩 i) (hy : y ∈ prodSuperGrading ℳ 𝒩 j) :
    gammaProdEquiv ℳ 𝒩 (bGamma (prodSuperGrading ℳ 𝒩) x y) =
      (bGamma ℳ x.1 y.1,
        (bGamma 𝒩 x.2 y.2, x.1 ⊗ₜ[R] y.2 + Superalgebra.koszulSign i j • (y.1 ⊗ₜ[R] x.2))) := by
  change gammaLift (isSuperQuadraticPair_prod ℳ 𝒩) _ = _
  rw [gammaLift_bGamma, LinearMap.mk₂_apply, crossBilin_apply_of_mem ℳ 𝒩 hx hy]

/-- Evaluation of `(gammaProdEquiv ℳ 𝒩).symm` on `(u, (v, m ⊗ₜ n))`. -/
@[simp, grind =]
theorem gammaProdEquiv_symm_tmul (u : Gamma ℳ) (v : Gamma 𝒩) (m : M) (n : N) :
    (gammaProdEquiv ℳ 𝒩).symm (u, (v, m ⊗ₜ[R] n)) =
      gammaMap (isHomogeneous_inl_prod ℳ 𝒩) u +
        gammaMap (isHomogeneous_inr_prod ℳ 𝒩) v +
        bGamma (prodSuperGrading ℳ 𝒩) (m, 0) (0, n) := by
  change ((gammaMap (isHomogeneous_inl_prod ℳ 𝒩)).coprod
      ((gammaMap (isHomogeneous_inr_prod ℳ 𝒩)).coprod (gammaProdCrossLift ℳ 𝒩)))
      (u, (v, m ⊗ₜ[R] n)) = _
  simp [gammaProdCrossLift, add_assoc]

/-- Parity preservation of `gammaProdEquiv ℳ 𝒩`: an element of `Γ(M ⊕ N)` has parity `k` if and
only if its image lies in `Γ(M)_k × Γ(N)_k × (M ⊗_R N)_k`. -/
theorem mem_gammaGrading_prod_iff (k : ZMod 2) (z : Gamma (prodSuperGrading ℳ 𝒩)) :
    z ∈ gammaGrading (prodSuperGrading ℳ 𝒩) k ↔
      gammaProdEquiv ℳ 𝒩 z ∈
        (gammaGrading ℳ k).prod ((gammaGrading 𝒩 k).prod (tensorSuperGrading ℳ 𝒩 k)) := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · simpa [gammaProdEquiv, add_zero] using
      (isHomogeneous_gammaLift (isSuperQuadraticPair_prod ℳ 𝒩)).map_mem hz
  · obtain ⟨hu, hv, ht⟩ := hz
    have hinl := (isHomogeneous_gammaMap (isHomogeneous_inl_prod ℳ 𝒩)).map_mem hu
    have hinr := (isHomogeneous_gammaMap (isHomogeneous_inr_prod ℳ 𝒩)).map_mem hv
    rw [add_zero] at hinl hinr
    have hcross : gammaProdCrossLift ℳ 𝒩 (gammaProdEquiv ℳ 𝒩 z).2.2 ∈
        gammaGrading (prodSuperGrading ℳ 𝒩) k := by
      rcases Superalgebra.eq_zero_or_eq_one k with rfl | rfl
      · obtain ⟨w, hw⟩ := ht
        rw [← hw]
        have hmem : ∀ w : TensorProduct R M N,
            gammaProdCrossLift ℳ 𝒩 (tensorEvenProj ℳ 𝒩 w) ∈
              gammaGrading (prodSuperGrading ℳ 𝒩) 0 := by
          intro w
          induction w using TensorProduct.inductionOn with
          | tmul x y =>
            simp only [tensorEvenProj_tmul, map_add, gammaProdCrossLift, TensorProduct.lift.tmul,
              LinearMap.mk₂_apply]
            have h00 :
                bGamma (prodSuperGrading ℳ 𝒩) (Superalgebra.proj ℳ 0 x, 0)
                    (0, Superalgebra.proj 𝒩 0 y) ∈
                  gammaGrading (prodSuperGrading ℳ 𝒩) 0 := by
              have hmem0 := bGamma_mem_grading (prodSuperGrading ℳ 𝒩)
                (show (Superalgebra.proj ℳ 0 x, (0 : N)) ∈ prodSuperGrading ℳ 𝒩 0 from
                  ⟨Superalgebra.proj_mem ℳ 0 x, zero_mem _⟩)
                (show ((0 : M), Superalgebra.proj 𝒩 0 y) ∈ prodSuperGrading ℳ 𝒩 0 from
                  ⟨zero_mem _, Superalgebra.proj_mem 𝒩 0 y⟩)
              rwa [add_zero] at hmem0
            have h11 :
                bGamma (prodSuperGrading ℳ 𝒩) (Superalgebra.proj ℳ 1 x, 0)
                    (0, Superalgebra.proj 𝒩 1 y) ∈
                  gammaGrading (prodSuperGrading ℳ 𝒩) 0 := by
              have hmem1 := bGamma_mem_grading (prodSuperGrading ℳ 𝒩)
                (show (Superalgebra.proj ℳ 1 x, (0 : N)) ∈ prodSuperGrading ℳ 𝒩 1 from
                  ⟨Superalgebra.proj_mem ℳ 1 x, zero_mem _⟩)
                (show ((0 : M), Superalgebra.proj 𝒩 1 y) ∈ prodSuperGrading ℳ 𝒩 1 from
                  ⟨zero_mem _, Superalgebra.proj_mem 𝒩 1 y⟩)
              rwa [show (1 : ZMod 2) + 1 = 0 by decide] at hmem1
            exact add_mem h00 h11
          | add w₁ w₂ hw₁ hw₂ =>
            rw [map_add, map_add]
            exact add_mem hw₁ hw₂
        exact hmem w
      · rw [tensorSuperGrading_one] at ht
        obtain ⟨w, hw⟩ := ht
        rw [← hw]
        have hmem : ∀ w : TensorProduct R M N,
            gammaProdCrossLift ℳ 𝒩 (tensorOddProj ℳ 𝒩 w) ∈
              gammaGrading (prodSuperGrading ℳ 𝒩) 1 := by
          intro w
          induction w using TensorProduct.inductionOn with
          | tmul x y =>
            simp only [tensorOddProj_tmul, map_add, gammaProdCrossLift, TensorProduct.lift.tmul,
              LinearMap.mk₂_apply]
            have h01 :
                bGamma (prodSuperGrading ℳ 𝒩) (Superalgebra.proj ℳ 0 x, 0)
                    (0, Superalgebra.proj 𝒩 1 y) ∈
                  gammaGrading (prodSuperGrading ℳ 𝒩) 1 := by
              have hmem01 := bGamma_mem_grading (prodSuperGrading ℳ 𝒩)
                (show (Superalgebra.proj ℳ 0 x, (0 : N)) ∈ prodSuperGrading ℳ 𝒩 0 from
                  ⟨Superalgebra.proj_mem ℳ 0 x, zero_mem _⟩)
                (show ((0 : M), Superalgebra.proj 𝒩 1 y) ∈ prodSuperGrading ℳ 𝒩 1 from
                  ⟨zero_mem _, Superalgebra.proj_mem 𝒩 1 y⟩)
              rwa [zero_add] at hmem01
            have h10 :
                bGamma (prodSuperGrading ℳ 𝒩) (Superalgebra.proj ℳ 1 x, 0)
                    (0, Superalgebra.proj 𝒩 0 y) ∈
                  gammaGrading (prodSuperGrading ℳ 𝒩) 1 := by
              have hmem10 := bGamma_mem_grading (prodSuperGrading ℳ 𝒩)
                (show (Superalgebra.proj ℳ 1 x, (0 : N)) ∈ prodSuperGrading ℳ 𝒩 1 from
                  ⟨Superalgebra.proj_mem ℳ 1 x, zero_mem _⟩)
                (show ((0 : M), Superalgebra.proj 𝒩 0 y) ∈ prodSuperGrading ℳ 𝒩 0 from
                  ⟨zero_mem _, Superalgebra.proj_mem 𝒩 0 y⟩)
              rwa [add_zero] at hmem10
            exact add_mem h01 h10
          | add w₁ w₂ hw₁ hw₂ =>
            rw [map_add, map_add]
            exact add_mem hw₁ hw₂
        exact hmem w
    have hmem := add_mem hinl (add_mem hinr hcross)
    have hinv : (gammaProdEquiv ℳ 𝒩).symm (gammaProdEquiv ℳ 𝒩 z) =
        gammaMap (isHomogeneous_inl_prod ℳ 𝒩) (gammaProdEquiv ℳ 𝒩 z).1 +
          (gammaMap (isHomogeneous_inr_prod ℳ 𝒩) (gammaProdEquiv ℳ 𝒩 z).2.1 +
            gammaProdCrossLift ℳ 𝒩 (gammaProdEquiv ℳ 𝒩 z).2.2) := rfl
    rw [← (gammaProdEquiv ℳ 𝒩).symm_apply_apply z, hinv]
    exact hmem

end GammaProd

/-! ### 5. Ordered Free Basis, Superdimension Formulas, Counterexample, and Tensor Injectivity -/

/-- Index type `I₀ ⊕ {p : (I₀ ⊕ₗ I₁) × (I₀ ⊕ₗ I₁) // p.1 < p.2}` for the ordered free basis of
`Gamma ℳ`. -/
abbrev GammaBasisIdx (I₀ I₁ : Type*) [LinearOrder I₀] [LinearOrder I₁] : Type _ :=
  I₀ ⊕ {p : (I₀ ⊕ₗ I₁) × (I₀ ⊕ₗ I₁) // p.1 < p.2}

section OrderedBasis
variable {R M I₀ I₁ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- Homogeneous basis element family indexed by `I₀ ⊕ₗ I₁`, mapping `toLex (Sum.inl i)` to
`(b₀ i : M)` and `toLex (Sum.inr j)` to `(b₁ j : M)`. -/
noncomputable def basisElem (b₀ : Module.Basis I₀ R ↥(ℳ 0)) (b₁ : Module.Basis I₁ R ↥(ℳ 1))
    (k : I₀ ⊕ₗ I₁) : M :=
  Sum.elim (fun i ↦ (b₀ i : M)) (fun j ↦ (b₁ j : M)) (ofLex k)

omit [DirectSum.Decomposition ℳ] in
/-- Definitional unfolding of `basisElem`. -/
theorem basisElem_def (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) (k : I₀ ⊕ₗ I₁) :
    basisElem ℳ b₀ b₁ k = Sum.elim (fun i ↦ (b₀ i : M)) (fun j ↦ (b₁ j : M)) (ofLex k) := rfl

omit [DirectSum.Decomposition ℳ] in
/-- Evaluation of `basisElem` on an even basis index `toLex (Sum.inl i)`. -/
@[simp, grind =]
theorem basisElem_inl (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) (i : I₀) :
    basisElem ℳ b₀ b₁ (toLex (Sum.inl i)) = (b₀ i : M) := rfl

omit [DirectSum.Decomposition ℳ] in
/-- Evaluation of `basisElem` on an odd basis index `toLex (Sum.inr j)`. -/
@[simp, grind =]
theorem basisElem_inr (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) (j : I₁) :
    basisElem ℳ b₀ b₁ (toLex (Sum.inr j)) = (b₁ j : M) := rfl

/-- Parity `0` on `Sum.inl i` and `1` on `Sum.inr j` for a lexicographic basis index in
`I₀ ⊕ₗ I₁`. -/
def lexParity (k : I₀ ⊕ₗ I₁) : ZMod 2 :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) (ofLex k)

omit [DirectSum.Decomposition ℳ] in
private lemma basisElem_mem_grading (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) (k : I₀ ⊕ₗ I₁) :
    basisElem ℳ b₀ b₁ k ∈ ℳ (lexParity k) := by
  cases h : ofLex k with
  | inl i => rw [basisElem_def, lexParity, h]; exact (b₀ i).2
  | inr j => rw [basisElem_def, lexParity, h]; exact (b₁ j).2

private lemma superspaceProdEquiv_symm_apply (p : ↥(ℳ 0) × ↥(ℳ 1)) :
    (superspaceProdEquiv ℳ).symm p = (p.1 : M) + (p.2 : M) := rfl

/-- Combined homogeneous `R`-basis of `(M, ℳ)` indexed by `I₀ ⊕ₗ I₁`. -/
noncomputable def superspaceLexBasis (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) : Module.Basis (I₀ ⊕ₗ I₁) R M :=
  ((b₀.prod b₁).map (superspaceProdEquiv ℳ).symm).reindex toLex

private lemma superspaceLexBasis_apply (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) (k : I₀ ⊕ₗ I₁) :
    superspaceLexBasis ℳ b₀ b₁ k = basisElem ℳ b₀ b₁ k := by
  simp only [superspaceLexBasis, Module.Basis.reindex_apply, toLex_symm_eq,
    Module.Basis.map_apply]
  change (superspaceProdEquiv ℳ).symm ((b₀.prod b₁) (ofLex k)) = basisElem ℳ b₀ b₁ k
  cases h : ofLex k <;> simp [superspaceProdEquiv_symm_apply, basisElem, h]

section WithOrder
variable [LinearOrder I₀] [LinearOrder I₁]

/-- Coordinate vector in `GammaBasisIdx I₀ I₁ →₀ R` assigned to a pair `(u, v)` of homogeneous
basis indices. -/
noncomputable def coordCell (u v : I₀ ⊕ₗ I₁) : GammaBasisIdx I₀ I₁ →₀ R :=
  if huv : u < v then
    Finsupp.single (Sum.inr ⟨(u, v), huv⟩) 1
  else if hvu : v < u then
    Superalgebra.koszulSign (lexParity u) (lexParity v) •
      Finsupp.single (Sum.inr ⟨(v, u), hvu⟩) 1
  else
    Sum.elim (fun i ↦ Finsupp.single (Sum.inl i) (2 : R)) (fun _ ↦ 0) (ofLex u)

lemma coordCell_comm (u v : I₀ ⊕ₗ I₁) :
    coordCell (R := R) u v =
      Superalgebra.koszulSign (lexParity u) (lexParity v) • coordCell (R := R) v u := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hnvu : ¬ v < u := asymm huv
    simp only [coordCell, huv, hnvu, ↓reduceDIte, smul_smul,
      Superalgebra.koszulSign_comm (lexParity v) (lexParity u),
      Superalgebra.koszulSign_mul_self, one_smul]
  · have hnn : ¬ u < u := irrefl u
    simp only [coordCell, hnn, ↓reduceDIte]
    cases h : ofLex u <;> simp [lexParity, h]
  · have hnuv : ¬ u < v := asymm hvu
    simp only [coordCell, hnuv, hvu, ↓reduceDIte]

/-- Koszul-symmetric `R`-bilinear coordinate map `M →ₗ[R] M →ₗ[R] (GammaBasisIdx I₀ I₁ →₀ R)`. -/
noncomputable def coordBilin (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) :
    M →ₗ[R] M →ₗ[R] (GammaBasisIdx I₀ I₁ →₀ R) :=
  (superspaceLexBasis ℳ b₀ b₁).constr R fun u ↦
    (superspaceLexBasis ℳ b₀ b₁).constr R fun v ↦ coordCell u v

lemma coordBilin_basis (b₀ : Module.Basis I₀ R ↥(ℳ 0)) (b₁ : Module.Basis I₁ R ↥(ℳ 1))
    (u v : I₀ ⊕ₗ I₁) :
    coordBilin ℳ b₀ b₁ (basisElem ℳ b₀ b₁ u) (basisElem ℳ b₀ b₁ v) = coordCell u v := by
  rw [← superspaceLexBasis_apply, ← superspaceLexBasis_apply, coordBilin,
    Module.Basis.constr_basis, Module.Basis.constr_basis]

/-- Upper-triangular `R`-bilinear form on `↥(ℳ 0)` whose diagonal `m₀ ↦ B_+(m₀, m₀)` provides the
even quadratic coordinate map for `Gamma ℳ`. -/
noncomputable def coordUpperBilin (b₀ : Module.Basis I₀ R ↥(ℳ 0)) :
    ↥(ℳ 0) →ₗ[R] ↥(ℳ 0) →ₗ[R] (GammaBasisIdx I₀ I₁ →₀ R) :=
  b₀.constr R fun i ↦ b₀.constr R fun i' ↦
    if h : i < i' then
      Finsupp.single
        (Sum.inr ⟨(toLex (Sum.inl i), toLex (Sum.inl i')), Sum.Lex.inl_lt_inl_iff.mpr h⟩) 1
    else if i = i' then
      Finsupp.single (Sum.inl i) 1
    else 0

lemma coordUpperBilin_polarize (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) (m₀ m'₀ : ↥(ℳ 0)) :
    coordUpperBilin (I₁ := I₁) ℳ b₀ m₀ m'₀ + coordUpperBilin (I₁ := I₁) ℳ b₀ m'₀ m₀ =
      coordBilin ℳ b₀ b₁ (m₀ : M) (m'₀ : M) := by
  let L : ↥(ℳ 0) →ₗ[R] ↥(ℳ 0) →ₗ[R] (GammaBasisIdx I₀ I₁ →₀ R) :=
    coordUpperBilin (I₁ := I₁) ℳ b₀ + (coordUpperBilin (I₁ := I₁) ℳ b₀).flip
  let Rhs : ↥(ℳ 0) →ₗ[R] ↥(ℳ 0) →ₗ[R] (GammaBasisIdx I₀ I₁ →₀ R) :=
    ((coordBilin ℳ b₀ b₁).comp (ℳ 0).subtype).compl₂ (ℳ 0).subtype
  change L m₀ m'₀ = Rhs m₀ m'₀
  suffices hEq : L = Rhs by rw [hEq]
  refine b₀.ext fun i ↦ b₀.ext fun i' ↦ ?_
  simp only [L, Rhs, LinearMap.add_apply, LinearMap.flip_apply, LinearMap.compl₂_apply,
    LinearMap.comp_apply, Submodule.coe_subtype, coordUpperBilin, Module.Basis.constr_basis]
  have hcb : coordBilin ℳ b₀ b₁ (b₀ i : M) (b₀ i' : M) =
      coordCell (toLex (Sum.inl i)) (toLex (Sum.inl i')) := by
    rw [← basisElem_inl ℳ b₀ b₁ i, ← basisElem_inl ℳ b₀ b₁ i', coordBilin_basis]
  rw [hcb]
  rcases lt_trichotomy i i' with hii' | rfl | hi'i
  · have hni'i : ¬ i' < i := asymm hii'
    have hne : i' ≠ i := ne_of_gt hii'
    have hlex : (toLex (Sum.inl i) : I₀ ⊕ₗ I₁) < toLex (Sum.inl i') :=
      Sum.Lex.inl_lt_inl_iff.mpr hii'
    simp [coordCell, hii', hni'i, hne, hlex]
  · have hnn : ¬ i < i := irrefl i
    have hlex : ¬ ((toLex (Sum.inl i) : I₀ ⊕ₗ I₁) < toLex (Sum.inl i)) := irrefl _
    simp only [coordCell, hnn, hlex, ↓reduceDIte, ↓reduceIte, ofLex_toLex, Sum.elim_inl,
      ← Finsupp.single_add]
    congr 1; ring
  · have hnii' : ¬ i < i' := asymm hi'i
    have hne : i ≠ i' := ne_of_gt hi'i
    have hlex' : (toLex (Sum.inl i') : I₀ ⊕ₗ I₁) < toLex (Sum.inl i) :=
      Sum.Lex.inl_lt_inl_iff.mpr hi'i
    have hnlex : ¬ ((toLex (Sum.inl i) : I₀ ⊕ₗ I₁) < toLex (Sum.inl i')) := asymm hlex'
    have hpar₁ : lexParity (toLex (Sum.inl i : I₀ ⊕ I₁)) = 0 := rfl
    have hpar₂ : lexParity (toLex (Sum.inl i' : I₀ ⊕ I₁)) = 0 := rfl
    simp [coordCell, hnii', hi'i, hne, hlex', hnlex, hpar₁, hpar₂]

lemma coordBilin_comm_of_mem (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) {d₁ d₂ : ZMod 2} {x y : M}
    (hx : x ∈ ℳ d₁) (hy : y ∈ ℳ d₂) :
    coordBilin ℳ b₀ b₁ x y = Superalgebra.koszulSign d₁ d₂ • coordBilin ℳ b₀ b₁ y x := by
  let S : ZMod 2 → Set M := fun d ↦
    {w : M | ∃ u : I₀ ⊕ₗ I₁, lexParity u = d ∧ basisElem ℳ b₀ b₁ u = w}
  have hspan : ∀ (d : ZMod 2) {z : M}, z ∈ ℳ d → z ∈ Submodule.span R (S d) := by
    intro d z hz
    rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
    · have hrepr := (b₀.linearCombination_repr ⟨z, hz⟩).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrepr
      have hcoe := congrArg (Submodule.subtype (ℳ 0)) hrepr
      rw [map_sum] at hcoe
      change z = ∑ i ∈ (b₀.repr ⟨z, hz⟩).support, (ℳ 0).subtype (b₀.repr ⟨z, hz⟩ i • b₀ i) at hcoe
      rw [hcoe]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      change (b₀.repr ⟨z, hz⟩ i) • (b₀ i : M) ∈ Submodule.span R (S 0)
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨toLex (Sum.inl i), rfl, basisElem_inl ℳ b₀ b₁ i⟩)
    · have hrepr := (b₁.linearCombination_repr ⟨z, hz⟩).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrepr
      have hcoe := congrArg (Submodule.subtype (ℳ 1)) hrepr
      rw [map_sum] at hcoe
      change z = ∑ j ∈ (b₁.repr ⟨z, hz⟩).support, (ℳ 1).subtype (b₁.repr ⟨z, hz⟩ j • b₁ j) at hcoe
      rw [hcoe]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      change (b₁.repr ⟨z, hz⟩ j) • (b₁ j : M) ∈ Submodule.span R (S 1)
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨toLex (Sum.inr j), rfl, basisElem_inr ℳ b₀ b₁ j⟩)
  have hxS := hspan d₁ hx
  have hyS := hspan d₂ hy
  clear hx hy
  induction hxS using Submodule.span_induction with
  | mem x' hx' =>
    obtain ⟨u, hdu, rfl⟩ := hx'
    induction hyS using Submodule.span_induction with
    | mem y' hy' =>
      obtain ⟨v, hdv, rfl⟩ := hy'
      rw [coordBilin_basis, coordBilin_basis, coordCell_comm, hdu, hdv]
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      rw [map_add, ih₁, ih₂, map_add, LinearMap.add_apply, smul_add]
    | smul r y' _ ih =>
      rw [map_smul, ih, map_smul, LinearMap.smul_apply, smul_comm r]
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, ih₁, ih₂, map_add, smul_add]
  | smul r x' _ ih =>
    rw [map_smul, LinearMap.smul_apply, ih, map_smul, smul_comm r]

lemma coordBilin_self_of_mem_one (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) {y : M} (hy : y ∈ ℳ 1) :
    coordBilin ℳ b₀ b₁ y y = 0 := by
  have hrepr : (⟨y, hy⟩ : ↥(ℳ 1)) = (b₁.repr ⟨y, hy⟩).sum (fun j r ↦ r • b₁ j) := by
    simpa [Finsupp.linearCombination_apply] using (b₁.linearCombination_repr ⟨y, hy⟩).symm
  have hcoe : y = (b₁.repr ⟨y, hy⟩).sum (fun j r ↦ r • (b₁ j : M)) := by
    have h := congrArg (Submodule.subtype (ℳ 1)) hrepr
    simpa [Finsupp.sum, map_sum, map_smul] using h
  rw [hcoe]
  refine Finsupp.induction (b₁.repr ⟨y, hy⟩) (by simp) ?_
  intro j r f hj hr ih
  have hsum : (Finsupp.single j r + f).sum (fun j' r' ↦ r' • (b₁ j' : M)) =
      r • (b₁ j : M) + f.sum (fun j' r' ↦ r' • (b₁ j' : M)) := by
    rw [Finsupp.sum_add_index' (fun _ ↦ zero_smul R (b₁ _ : M))
      (fun _ _ _ ↦ add_smul _ _ (b₁ _ : M)), Finsupp.sum_single_index (zero_smul R (b₁ j : M))]
  rw [hsum]
  have hv₁ : r • (b₁ j : M) ∈ ℳ 1 := (ℳ 1).smul_mem r (b₁ j).2
  have hf₁ : f.sum (fun j' r' ↦ r' • (b₁ j' : M)) ∈ ℳ 1 := by
    rw [Finsupp.sum]
    exact Submodule.sum_mem _ fun j' _ ↦ (ℳ 1).smul_mem _ (b₁ j').2
  have hdiag : coordBilin ℳ b₀ b₁ (r • (b₁ j : M)) (r • (b₁ j : M)) = 0 := by
    simp only [map_smul, LinearMap.smul_apply, ← basisElem_inr ℳ b₀ b₁ j, coordBilin_basis]
    simp [coordCell]
  have hanti :
      coordBilin ℳ b₀ b₁ (r • (b₁ j : M)) (f.sum fun j' r' ↦ r' • (b₁ j' : M)) +
        coordBilin ℳ b₀ b₁ (f.sum fun j' r' ↦ r' • (b₁ j' : M)) (r • (b₁ j : M)) = 0 := by
    rw [coordBilin_comm_of_mem ℳ b₀ b₁ hv₁ hf₁, Superalgebra.koszulSign_one_one,
      Units.neg_smul, one_smul, neg_add_cancel]
  simp only [map_add, LinearMap.add_apply, hdiag, ih, zero_add, add_zero]
  convert hanti using 1; abel

lemma isSuperQuadraticPair_gammaCoord (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) :
    IsSuperQuadraticPair ℳ
      (fun _ ↦ (⊤ : Submodule R (GammaBasisIdx I₀ I₁ →₀ R)))
      (fun m₀ ↦ coordUpperBilin (I₁ := I₁) ℳ b₀ m₀ m₀)
      (coordBilin ℳ b₀ b₁) :=
  ⟨fun _ ↦ trivial,
   fun _ _ _ _ _ _ ↦ trivial,
   fun r m₀ ↦ by
     dsimp only
     simp only [map_smul, LinearMap.smul_apply, smul_smul, sq],
   fun m₀ m'₀ ↦ by
     dsimp only
     simp only [map_add, LinearMap.add_apply]
     rw [← coordUpperBilin_polarize ℳ b₀ b₁ m₀ m'₀]
     abel,
   fun _ _ _ _ hx hy ↦ coordBilin_comm_of_mem ℳ b₀ b₁ hx hy,
   fun _ hy ↦ coordBilin_self_of_mem_one ℳ b₀ b₁ hy⟩

/-- Universal coordinate map `Gamma ℳ →ₗ[R] (GammaBasisIdx I₀ I₁ →₀ R)` with respect to ordered
bases `b₀` and `b₁`. -/
noncomputable def gammaCoordMap (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) :
    Gamma ℳ →ₗ[R] (GammaBasisIdx I₀ I₁ →₀ R) :=
  gammaLift (isSuperQuadraticPair_gammaCoord ℳ b₀ b₁)

/-- Ordered generator family `GammaBasisIdx I₀ I₁ → Gamma ℳ` sending `Sum.inl i` to `γ₀(b₀ i)` and
`Sum.inr (u < v)` to `b_γ(e_u, e_v)`. -/
noncomputable def gammaGenFun (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) : GammaBasisIdx I₀ I₁ → Gamma ℳ
  | Sum.inl i => gammaZero ℳ (b₀ i)
  | Sum.inr p => bGamma ℳ (basisElem ℳ b₀ b₁ p.1.1) (basisElem ℳ b₀ b₁ p.1.2)

/-- Linear combination map `(GammaBasisIdx I₀ I₁ →₀ R) →ₗ[R] Gamma ℳ` inverse to `gammaCoordMap`. -/
noncomputable def gammaGenMap (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) :
    (GammaBasisIdx I₀ I₁ →₀ R) →ₗ[R] Gamma ℳ :=
  Finsupp.linearCombination R (gammaGenFun ℳ b₀ b₁)

lemma gammaCoordMap_comp_gammaGenMap (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) :
    (gammaCoordMap ℳ b₀ b₁).comp (gammaGenMap ℳ b₀ b₁) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun idx ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply, gammaGenMap,
    Finsupp.linearCombination_single, one_smul, gammaGenFun, gammaCoordMap]
  rcases idx with i | ⟨⟨u, v⟩, huv⟩
  · rw [gammaLift_gammaZero]
    simp [coordUpperBilin]
  · have huv' :
        (⟨(u, v), huv⟩ : {p : (I₀ ⊕ₗ I₁) × (I₀ ⊕ₗ I₁) // p.1 < p.2}).1.1 <
          (⟨(u, v), huv⟩ : {p : (I₀ ⊕ₗ I₁) × (I₀ ⊕ₗ I₁) // p.1 < p.2}).1.2 := huv
    rw [gammaLift_bGamma, coordBilin_basis, coordCell, dite_eq_left_of_eq_true (eq_true huv')]

lemma gammaGenMap_comp_gammaCoordMap (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) :
    (gammaGenMap ℳ b₀ b₁).comp (gammaCoordMap ℳ b₀ b₁) = LinearMap.id := by
  have hb_basis : ∀ u v : I₀ ⊕ₗ I₁,
      gammaGenMap ℳ b₀ b₁ (gammaCoordMap ℳ b₀ b₁ (bGamma ℳ (basisElem ℳ b₀ b₁ u)
        (basisElem ℳ b₀ b₁ v))) = bGamma ℳ (basisElem ℳ b₀ b₁ u) (basisElem ℳ b₀ b₁ v) := by
    intro u v
    rw [gammaCoordMap, gammaLift_bGamma, coordBilin_basis]
    rcases lt_trichotomy u v with huv | rfl | hvu
    · rw [coordCell, dite_eq_left_of_eq_true (eq_true huv), gammaGenMap,
        Finsupp.linearCombination_single, one_smul, gammaGenFun]
    · have hnn : ¬ u < u := irrefl u
      rw [coordCell, dite_eq_right_of_eq_false (eq_false hnn),
        dite_eq_right_of_eq_false (eq_false hnn)]
      cases h : ofLex u with
      | inl i =>
        have hu : u = toLex (Sum.inl i) := by rw [← toLex_ofLex u, h]
        subst hu
        simp [gammaGenMap, gammaGenFun, two_smul_gammaZero]
      | inr j =>
        have hu : u = toLex (Sum.inr j) := by rw [← toLex_ofLex u, h]
        subst hu
        simp [bGamma_self_of_mem_one ℳ (b₁ j).2]
    · have hnuv : ¬ u < v := asymm hvu
      rw [coordCell, dite_eq_right_of_eq_false (eq_false hnuv),
        dite_eq_left_of_eq_true (eq_true hvu),
        map_units_smul, gammaGenMap, Finsupp.linearCombination_single, one_smul, gammaGenFun]
      exact (bGamma_comm_of_mem ℳ (basisElem_mem_grading ℳ b₀ b₁ u)
        (basisElem_mem_grading ℳ b₀ b₁ v)).symm
  have hb_all : ∀ m m' : M,
      gammaGenMap ℳ b₀ b₁ (gammaCoordMap ℳ b₀ b₁ (bGamma ℳ m m')) = bGamma ℳ m m' := by
    let F : M →ₗ[R] M →ₗ[R] Gamma ℳ :=
      LinearMap.mk₂ R (fun m m' ↦ gammaGenMap ℳ b₀ b₁ (gammaCoordMap ℳ b₀ b₁ (bGamma ℳ m m')))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    suffices hEq : F = bGamma ℳ from fun m m' ↦ DFunLike.congr_fun (DFunLike.congr_fun hEq m) m'
    refine (superspaceLexBasis ℳ b₀ b₁).ext fun u ↦ (superspaceLexBasis ℳ b₀ b₁).ext fun v ↦ ?_
    rw [superspaceLexBasis_apply, superspaceLexBasis_apply]
    exact hb_basis u v
  refine gamma_hom_ext ℳ ?_ hb_all
  intro m₀
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  have hrepr : m₀ = (b₀.repr m₀).sum (fun i r ↦ r • b₀ i) := by
    simpa [Finsupp.linearCombination_apply] using (b₀.linearCombination_repr m₀).symm
  rw [hrepr]
  refine Finsupp.induction (b₀.repr m₀) (by simp [gammaCoordMap]) ?_
  intro i r f hi hr ih
  have hsum : (Finsupp.single i r + f).sum (fun i' r' ↦ r' • b₀ i') =
      r • b₀ i + f.sum (fun i' r' ↦ r' • b₀ i') := by
    rw [Finsupp.sum_add_index' (fun _ ↦ zero_smul R (b₀ _)) (fun _ _ _ ↦ add_smul _ _ (b₀ _)),
      Finsupp.sum_single_index (zero_smul R (b₀ i))]
  rw [hsum]
  have hsingle :
      gammaGenMap ℳ b₀ b₁ (gammaCoordMap ℳ b₀ b₁ (gammaZero ℳ (r • b₀ i))) =
        gammaZero ℳ (r • b₀ i) := by
    rw [gammaZero_smul, map_smul, map_smul]
    congr 1
    rw [gammaCoordMap, gammaLift_gammaZero]
    simp [coordUpperBilin, gammaGenMap, gammaGenFun]
  rw [gammaZero_add, map_add, map_add, map_add, map_add, hsingle, ih, hb_all]

/-- Ordered free `R`-basis of Whitehead's universal quadratic superfunctor `Gamma ℳ` indexed by
`I₀ ⊕ {p : (I₀ ⊕ₗ I₁) × (I₀ ⊕ₗ I₁) // p.1 < p.2}`, given bases `b₀` of `ℳ 0` and `b₁` of `ℳ 1`
ordered so that every element of `I₀` precedes every element of `I₁`. -/
noncomputable def gammaBasis (b₀ : Module.Basis I₀ R ↥(ℳ 0)) (b₁ : Module.Basis I₁ R ↥(ℳ 1)) :
    Module.Basis (I₀ ⊕ {p : (I₀ ⊕ₗ I₁) × (I₀ ⊕ₗ I₁) // p.1 < p.2}) R (Gamma ℳ) :=
  Module.Basis.ofRepr
    (LinearEquiv.ofLinearMap (gammaCoordMap ℳ b₀ b₁) (gammaGenMap ℳ b₀ b₁)
      (gammaCoordMap_comp_gammaGenMap ℳ b₀ b₁)
      (gammaGenMap_comp_gammaCoordMap ℳ b₀ b₁))

/-- On `Sum.inl i`, `gammaBasis ℳ b₀ b₁` evaluates to `gammaZero ℳ (b₀ i)`. -/
@[simp, grind =]
theorem gammaBasis_inl (b₀ : Module.Basis I₀ R ↥(ℳ 0)) (b₁ : Module.Basis I₁ R ↥(ℳ 1))
    (i : I₀) : gammaBasis ℳ b₀ b₁ (Sum.inl i) = gammaZero ℳ (b₀ i) := by
  change gammaGenMap ℳ b₀ b₁ (Finsupp.single (Sum.inl i) 1) = _
  rw [gammaGenMap, Finsupp.linearCombination_single, one_smul, gammaGenFun]

/-- On `Sum.inr p`, `gammaBasis ℳ b₀ b₁` evaluates to
`bGamma ℳ (basisElem ℳ b₀ b₁ p.1.1) (basisElem ℳ b₀ b₁ p.1.2)`. -/
@[simp, grind =]
theorem gammaBasis_inr (b₀ : Module.Basis I₀ R ↥(ℳ 0)) (b₁ : Module.Basis I₁ R ↥(ℳ 1))
    (p : {p : (I₀ ⊕ₗ I₁) × (I₀ ⊕ₗ I₁) // p.1 < p.2}) :
    gammaBasis ℳ b₀ b₁ (Sum.inr p) =
      bGamma ℳ (basisElem ℳ b₀ b₁ p.1.1) (basisElem ℳ b₀ b₁ p.1.2) := by
  change gammaGenMap ℳ b₀ b₁ (Finsupp.single (Sum.inr p) 1) = _
  rw [gammaGenMap, Finsupp.linearCombination_single, one_smul, gammaGenFun]

/-- Index type for the even homogeneous basis of `↥(gammaGrading ℳ 0)`. -/
abbrev GammaEvenIdx (I₀ I₁ : Type*) [LT I₀] [LT I₁] : Type _ :=
  I₀ ⊕ ({p : I₀ × I₀ // p.1 < p.2} ⊕ {q : I₁ × I₁ // q.1 < q.2})

/-- Canonical partition of the full basis index set `GammaBasisIdx I₀ I₁` into its even part
`GammaEvenIdx I₀ I₁` and odd part `I₀ × I₁`. -/
def evenOrOddIdxEquiv :
    GammaEvenIdx I₀ I₁ ⊕ (I₀ × I₁) ≃
      I₀ ⊕ {p : (I₀ ⊕ₗ I₁) × (I₀ ⊕ₗ I₁) // p.1 < p.2} where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl i
    | Sum.inl (Sum.inr (Sum.inl ⟨(i, i'), h⟩)) =>
        Sum.inr ⟨(toLex (Sum.inl i), toLex (Sum.inl i')), Sum.Lex.inl_lt_inl_iff.mpr h⟩
    | Sum.inl (Sum.inr (Sum.inr ⟨(j, j'), h⟩)) =>
        Sum.inr ⟨(toLex (Sum.inr j), toLex (Sum.inr j')), Sum.Lex.inr_lt_inr_iff.mpr h⟩
    | Sum.inr (i, j) =>
        Sum.inr ⟨(toLex (Sum.inl i), toLex (Sum.inr j)), Sum.Lex.inl_lt_inr i j⟩
  invFun
    | Sum.inl i => Sum.inl (Sum.inl i)
    | Sum.inr ⟨(u, v), huv⟩ =>
        match hu : ofLex u, hv : ofLex v with
        | Sum.inl i, Sum.inl i' =>
            Sum.inl (Sum.inr (Sum.inl ⟨(i, i'), by
              have h' : (toLex (Sum.inl i) : I₀ ⊕ₗ I₁) < toLex (Sum.inl i') := by
                simpa [← hu, ← hv] using huv
              exact Sum.Lex.inl_lt_inl_iff.mp h'⟩))
        | Sum.inl i, Sum.inr j => Sum.inr (i, j)
        | Sum.inr j, Sum.inl i =>
            False.elim <| Sum.Lex.not_inr_lt_inl (a := i) (b := j) (by simpa [← hu, ← hv] using huv)
        | Sum.inr j, Sum.inr j' =>
            Sum.inl (Sum.inr (Sum.inr ⟨(j, j'), by
              have h' : (toLex (Sum.inr j) : I₀ ⊕ₗ I₁) < toLex (Sum.inr j') := by
                simpa [← hu, ← hv] using huv
              exact Sum.Lex.inr_lt_inr_iff.mp h'⟩))
  left_inv x := by
    rcases x with (i | (⟨⟨i, i'⟩, h⟩ | ⟨⟨j, j'⟩, h⟩)) | ⟨i, j⟩ <;> rfl
  right_inv y := by
    rcases y with i | ⟨⟨u, v⟩, huv⟩
    · rfl
    · obtain ⟨u', rfl⟩ := toLex.surjective u
      obtain ⟨v', rfl⟩ := toLex.surjective v
      rcases u' with i | j <;> rcases v' with i' | j'
      · rfl
      · rfl
      · exact False.elim (Sum.Lex.not_inr_lt_inl huv)
      · rfl

private lemma gammaBasis_evenIdx_mem_zero (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) (e : GammaEvenIdx I₀ I₁) :
    gammaBasis ℳ b₀ b₁ (evenOrOddIdxEquiv (Sum.inl e)) ∈ gammaGrading ℳ 0 := by
  rcases e with i | (⟨⟨i, i'⟩, h⟩ | ⟨⟨j, j'⟩, h⟩)
  · simpa [evenOrOddIdxEquiv] using gammaZero_mem_zero ℳ (b₀ i)
  · simpa [evenOrOddIdxEquiv] using bGamma_mem_grading ℳ (b₀ i).2 (b₀ i').2
  · simpa [evenOrOddIdxEquiv, show (1 : ZMod 2) + 1 = 0 by decide] using
      bGamma_mem_grading ℳ (b₁ j).2 (b₁ j').2

private lemma gammaBasis_oddIdx_mem_one (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) (q : I₀ × I₁) :
    gammaBasis ℳ b₀ b₁ (evenOrOddIdxEquiv (Sum.inr q)) ∈ gammaGrading ℳ 1 := by
  rcases q with ⟨i, j⟩
  simpa [evenOrOddIdxEquiv] using bGamma_mem_grading ℳ (b₀ i).2 (b₁ j).2

/-- Ordered free `R`-basis of the even submodule `↥(gammaGrading ℳ 0)` of `Gamma ℳ`. -/
noncomputable def gammaEvenBasis (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) :
    Module.Basis (GammaEvenIdx I₀ I₁) R ↥(gammaGrading ℳ 0) :=
  let B := (gammaBasis ℳ b₀ b₁).reindex evenOrOddIdxEquiv.symm
  let v : GammaEvenIdx I₀ I₁ → ↥(gammaGrading ℳ 0) := fun e ↦
    ⟨B (Sum.inl e), by
      simpa [B, Module.Basis.reindex_apply] using gammaBasis_evenIdx_mem_zero ℳ b₀ b₁ e⟩
  Module.Basis.mk
    (v := v)
    (by
      have hli : LinearIndependent R (fun e : GammaEvenIdx I₀ I₁ ↦ B (Sum.inl e)) :=
        B.linearIndependent.comp Sum.inl Sum.inl_injective
      exact LinearIndependent.of_comp (gammaGrading ℳ 0).subtype hli)
    (fun z _ ↦ by
      have hrepr := (B.linearCombination_repr (z : Gamma ℳ)).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrepr
      have hp := congrArg (Superalgebra.proj (gammaGrading ℳ) 0) hrepr
      rw [Superalgebra.proj_of_mem_same (gammaGrading ℳ) z.2, map_sum] at hp
      have hsub : ∀ idx,
          Superalgebra.proj (gammaGrading ℳ) 0 ((B.repr (z : Gamma ℳ) idx) • B idx) =
            match idx with
            | Sum.inl e => ((B.repr (z : Gamma ℳ) (Sum.inl e)) • v e : Gamma ℳ)
            | Sum.inr _ => 0 := fun idx ↦ by
        rw [map_smul]
        rcases idx with e | q
        · have he : B (Sum.inl e) ∈ gammaGrading ℳ 0 := by
            simpa [B, Module.Basis.reindex_apply] using gammaBasis_evenIdx_mem_zero ℳ b₀ b₁ e
          rw [Superalgebra.proj_of_mem_same (gammaGrading ℳ) he]
        · have hq : B (Sum.inr q) ∈ gammaGrading ℳ 1 := by
            simpa [B, Module.Basis.reindex_apply] using gammaBasis_oddIdx_mem_one ℳ b₀ b₁ q
          rw [Superalgebra.proj_of_mem_ne (gammaGrading ℳ) hq (by decide), smul_zero]
      have hz_sub : z =
          ∑ idx ∈ (B.repr (z : Gamma ℳ)).support,
            match idx with
            | Sum.inl e => (B.repr (z : Gamma ℳ) (Sum.inl e)) • v e
            | Sum.inr _ => 0 := Subtype.ext <| by
        rw [Submodule.coe_sum]
        refine hp.trans (Finset.sum_congr rfl fun idx _ ↦ ?_)
        rw [hsub idx]
        cases idx <;> rfl
      rw [hz_sub]
      refine Submodule.sum_mem _ fun idx _ ↦ ?_
      cases idx with
      | inl e => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
      | inr _ => exact zero_mem _)

/-- Ordered free `R`-basis of the odd submodule `↥(gammaGrading ℳ 1)` of `Gamma ℳ`, indexed by
`I₀ × I₁`. -/
noncomputable def gammaOddBasis (b₀ : Module.Basis I₀ R ↥(ℳ 0))
    (b₁ : Module.Basis I₁ R ↥(ℳ 1)) :
    Module.Basis (I₀ × I₁) R ↥(gammaGrading ℳ 1) :=
  let B := (gammaBasis ℳ b₀ b₁).reindex evenOrOddIdxEquiv.symm
  let v : I₀ × I₁ → ↥(gammaGrading ℳ 1) := fun q ↦
    ⟨B (Sum.inr q), by
      simpa [B, Module.Basis.reindex_apply] using gammaBasis_oddIdx_mem_one ℳ b₀ b₁ q⟩
  Module.Basis.mk
    (v := v)
    (by
      have hli : LinearIndependent R (fun q : I₀ × I₁ ↦ B (Sum.inr q)) :=
        B.linearIndependent.comp Sum.inr Sum.inr_injective
      exact LinearIndependent.of_comp (gammaGrading ℳ 1).subtype hli)
    (fun z _ ↦ by
      have hrepr := (B.linearCombination_repr (z : Gamma ℳ)).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrepr
      have hp := congrArg (Superalgebra.proj (gammaGrading ℳ) 1) hrepr
      rw [Superalgebra.proj_of_mem_same (gammaGrading ℳ) z.2, map_sum] at hp
      have hsub : ∀ idx,
          Superalgebra.proj (gammaGrading ℳ) 1 ((B.repr (z : Gamma ℳ) idx) • B idx) =
            match idx with
            | Sum.inl _ => 0
            | Sum.inr q => ((B.repr (z : Gamma ℳ) (Sum.inr q)) • v q : Gamma ℳ) := fun idx ↦ by
        rw [map_smul]
        rcases idx with e | q
        · have he : B (Sum.inl e) ∈ gammaGrading ℳ 0 := by
            simpa [B, Module.Basis.reindex_apply] using gammaBasis_evenIdx_mem_zero ℳ b₀ b₁ e
          rw [Superalgebra.proj_of_mem_ne (gammaGrading ℳ) he (by decide), smul_zero]
        · have hq : B (Sum.inr q) ∈ gammaGrading ℳ 1 := by
            simpa [B, Module.Basis.reindex_apply] using gammaBasis_oddIdx_mem_one ℳ b₀ b₁ q
          rw [Superalgebra.proj_of_mem_same (gammaGrading ℳ) hq]
      have hz_sub : z =
          ∑ idx ∈ (B.repr (z : Gamma ℳ)).support,
            match idx with
            | Sum.inl _ => 0
            | Sum.inr q => (B.repr (z : Gamma ℳ) (Sum.inr q)) • v q := Subtype.ext <| by
        rw [Submodule.coe_sum]
        refine hp.trans (Finset.sum_congr rfl fun idx _ ↦ ?_)
        rw [hsub idx]
        cases idx <;> rfl
      rw [hz_sub]
      refine Submodule.sum_mem _ fun idx _ ↦ ?_
      cases idx with
      | inl _ => exact zero_mem _
      | inr q => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩))

end WithOrder
end OrderedBasis

section GammaFinrank

private lemma card_strictUpperFin (k : ℕ) :
    Fintype.card {p : Fin k × Fin k // p.1 < p.2} = k * (k - 1) / 2 := by
  let S : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.1 < p.2
  let T : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.2 < p.1
  let D : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hST : S.card = T.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun p hp ↦ ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩)
    · simpa [S, T] using hp
    · exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · simpa [S, T] using hp
  have hD : D.card = k := by
    refine Eq.trans ?_ (Fintype.card_fin k)
    change D.card = (Finset.univ : Finset (Fin k)).card
    refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun i _ ↦ ⟨(i, i), by simp [D], rfl⟩)
    have h₁ : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
    have h₂ : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
    exact Prod.ext h (h₁.symm.trans (h.trans h₂))
  have hdisj_SD : Disjoint S D :=
    Finset.disjoint_filter.mpr fun p _ hlt heq ↦ (ne_of_lt hlt) heq
  have hdisj_TD : Disjoint (S ∪ D) T := by
    rw [Finset.disjoint_left]
    intro p hp hT
    have hgt : p.2 < p.1 := (Finset.mem_filter.mp hT).2
    rcases Finset.mem_union.mp hp with hS | hDeq
    · exact asymm ((Finset.mem_filter.mp hS).2) hgt
    · exact (ne_of_gt hgt) (Finset.mem_filter.mp hDeq).2
  have hunion : (S ∪ D) ∪ T = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S, T, D]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have htotal : (S.card + k) + S.card = k * k := by
    calc
      (S.card + k) + S.card = (S.card + D.card) + T.card := by rw [hD, hST]
      _ = ((S ∪ D) ∪ T).card := by
        rw [← Finset.card_union_of_disjoint hdisj_SD, ← Finset.card_union_of_disjoint hdisj_TD]
      _ = (Finset.univ : Finset (Fin k × Fin k)).card := by rw [hunion]
      _ = k * k := by simp [Fintype.card_prod]
  have hmul : 2 * S.card = k * (k - 1) := by
    cases k with
    | zero => simp [S]
    | succ k' =>
      have hk : (k' + 1) * k' + (k' + 1) = (k' + 1) * (k' + 1) := by ring
      have htotal' : S.card + (k' + 1) + S.card = (k' + 1) * k' + (k' + 1) := by
        rw [htotal, hk]
      have hsub : (k' + 1) - 1 = k' := by omega
      rw [hsub]; omega
  have hcard : Fintype.card {p : Fin k × Fin k // p.1 < p.2} = S.card :=
    Fintype.card_of_subtype S (fun _ ↦ by simp [S])
  rw [hcard, ← hmul, Nat.mul_div_right _ (by decide : 0 < 2)]

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
variable (ℳ : ZMod 2 → Submodule F M) [DirectSum.Decomposition ℳ]

/-- Even dimension `m + m * (m - 1) / 2 + n * (n - 1) / 2` of `Gamma ℳ` for a finite-dimensional
`F`-superspace `(M, ℳ)` of superdimension `(m | n)`. -/
theorem finrank_gammaGrading_zero [FiniteDimensional F M] {m n : ℕ}
    (hm : Module.finrank F ↥(ℳ 0) = m) (hn : Module.finrank F ↥(ℳ 1) = n) :
    Module.finrank F ↥(gammaGrading ℳ 0) = m + m * (m - 1) / 2 + n * (n - 1) / 2 := by
  let b₀ : Module.Basis (Fin m) F ↥(ℳ 0) :=
    (Module.finBasis F ↥(ℳ 0)).reindex (finCongr hm)
  let b₁ : Module.Basis (Fin n) F ↥(ℳ 1) :=
    (Module.finBasis F ↥(ℳ 1)).reindex (finCongr hn)
  rw [Module.finrank_eq_card_basis (gammaEvenBasis ℳ b₀ b₁)]
  simp only [GammaEvenIdx, Fintype.card_sum, Fintype.card_fin, card_strictUpperFin, add_assoc]

/-- Equivalent binomial form `m * (m + 1) / 2 + n * (n - 1) / 2` for the even dimension of
`Gamma ℳ`. -/
theorem finrank_gammaGrading_zero_eq [FiniteDimensional F M] {m n : ℕ}
    (hm : Module.finrank F ↥(ℳ 0) = m) (hn : Module.finrank F ↥(ℳ 1) = n) :
    Module.finrank F ↥(gammaGrading ℳ 0) = m * (m + 1) / 2 + n * (n - 1) / 2 := by
  rw [finrank_gammaGrading_zero ℳ hm hn]
  have hident : m + m * (m - 1) / 2 = m * (m + 1) / 2 := by
    cases m with
    | zero => rfl
    | succ k =>
      have hdvd : 2 ∣ (k + 1) * k := by
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨(t + t + 1) * t, by ring⟩
        · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
      have h1 : (k + 1) * k = 2 * ((k + 1) * k / 2) := (Nat.mul_div_cancel' hdvd).symm
      have h2 : (k + 1) * (k + 2) = 2 * (k + 1 + (k + 1) * k / 2) := by
        calc
          (k + 1) * (k + 2) = 2 * (k + 1) + (k + 1) * k := by ring
          _ = 2 * (k + 1) + 2 * ((k + 1) * k / 2) := by rw [← h1]
          _ = 2 * (k + 1 + (k + 1) * k / 2) := by ring
      simp only [Nat.add_sub_cancel]
      rw [h2, Nat.mul_div_right _ (by decide : 0 < 2)]
  rw [hident]

/-- Odd dimension `m * n` of `Gamma ℳ` for a finite-dimensional `F`-superspace `(M, ℳ)` of
superdimension `(m | n)`. -/
theorem finrank_gammaGrading_one [FiniteDimensional F M] {m n : ℕ}
    (hm : Module.finrank F ↥(ℳ 0) = m) (hn : Module.finrank F ↥(ℳ 1) = n) :
    Module.finrank F ↥(gammaGrading ℳ 1) = m * n := by
  let b₀ : Module.Basis (Fin m) F ↥(ℳ 0) :=
    (Module.finBasis F ↥(ℳ 0)).reindex (finCongr hm)
  let b₁ : Module.Basis (Fin n) F ↥(ℳ 1) :=
    (Module.finBasis F ↥(ℳ 1)).reindex (finCongr hn)
  rw [Module.finrank_eq_card_basis (gammaOddBasis ℳ b₀ b₁), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

end GammaFinrank

/-! ### Ungraded-vs-Graded Counterexample on the Purely Odd Plane `A(0 | 2)` -/

section OddPlaneCounterexample

private lemma not_exists_polarizing_map_of_ne_comm {α β : Type*} [AddCommMonoid α]
    [AddCommGroup β] {b : α → α → β} {x y : α} (hne : b x y ≠ b y x) :
    ¬ ∃ φ : α → β, ∀ u v, φ (u + v) - φ u - φ v = b u v := by
  rintro ⟨φ, hφ⟩
  apply hne
  calc
    b x y = φ (x + y) - φ x - φ y := (hφ x y).symm
    _ = φ (y + x) - φ x - φ y := by rw [add_comm x y]
    _ = φ (y + x) - φ y - φ x := sub_right_comm (φ (y + x)) (φ x) (φ y)
    _ = b y x := hφ y x

/-- The purely odd rank-`2` `R`-superspace grading on `Unit × (Fin 2 → R)`. -/
abbrev oddPlaneGrading (R : Type*) [CommRing R] :
    ZMod 2 → Submodule R (Unit × (Fin 2 → R)) :=
  Superalgebra.prodGrading R Unit (Fin 2 → R)

private def oddPlaneDetBilin (R : Type*) [CommRing R] :
    (Unit × (Fin 2 → R)) →ₗ[R] (Unit × (Fin 2 → R)) →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y ↦ x.2 0 * y.2 1 - x.2 1 * y.2 0)
    (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring)

private lemma isSuperQuadraticPair_oddPlaneDet (R : Type*) [CommRing R] :
    IsSuperQuadraticPair (oddPlaneGrading R) (Superalgebra.purelyEvenGrading R R)
      (fun _ ↦ (0 : R)) (oddPlaneDetBilin R) := by
  refine ⟨fun _ ↦ zero_mem _, fun i j x y hx hy ↦ ?_,
    fun r _ ↦ (smul_zero (r ^ 2)).symm, fun m₀ m'₀ ↦ ?_,
    fun i j x y hx hy ↦ ?_, fun y _ ↦ ?_⟩
  · rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · have hx0 : x.2 = 0 := (Superalgebra.mem_prodGrading_zero_iff R Unit (Fin 2 → R)).mp hx
      have h0 : oddPlaneDetBilin R x y = 0 := by simp [oddPlaneDetBilin, hx0]
      rw [h0]; exact zero_mem _
    · rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
      · have hy0 : y.2 = 0 := (Superalgebra.mem_prodGrading_zero_iff R Unit (Fin 2 → R)).mp hy
        have h0 : oddPlaneDetBilin R x y = 0 := by simp [oddPlaneDetBilin, hy0]
        rw [h0]; exact zero_mem _
      · rw [show (1 : ZMod 2) + 1 = 0 by decide]; exact trivial
  · have hm0 : m₀.1.2 = 0 := (Superalgebra.mem_prodGrading_zero_iff R Unit (Fin 2 → R)).mp m₀.2
    change (0 : R) - 0 - 0 = oddPlaneDetBilin R m₀.1 m'₀.1
    simp [oddPlaneDetBilin, hm0]
  · rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · have hx0 : x.2 = 0 := (Superalgebra.mem_prodGrading_zero_iff R Unit (Fin 2 → R)).mp hx
      simp [oddPlaneDetBilin, hx0]
    · rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
      · have hy0 : y.2 = 0 := (Superalgebra.mem_prodGrading_zero_iff R Unit (Fin 2 → R)).mp hy
        simp [oddPlaneDetBilin, hy0]
      · rw [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul]
        change x.2 0 * y.2 1 - x.2 1 * y.2 0 = -(y.2 0 * x.2 1 - y.2 1 * x.2 0)
        ring
  · change y.2 0 * y.2 1 - y.2 1 * y.2 0 = 0; ring

/-- When `2` is invertible in a nontrivial commutative ring `R`, `bGamma` on `oddPlaneGrading R`
is strictly skew-symmetric on the standard odd basis vectors `((), ![1, 0])` and `((), ![0, 1])`. -/
theorem bGamma_oddPlaneGrading_ne_comm {R : Type*} [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] :
    bGamma (oddPlaneGrading R) ((), ![1, 0]) ((), ![0, 1]) ≠
      bGamma (oddPlaneGrading R) ((), ![0, 1]) ((), ![1, 0]) := by
  intro heq
  have hval := congrArg (gammaLift (isSuperQuadraticPair_oddPlaneDet R)) heq
  rw [gammaLift_bGamma, gammaLift_bGamma] at hval
  have h1 : oddPlaneDetBilin R ((), ![1, 0]) ((), ![0, 1]) = 1 := by simp [oddPlaneDetBilin]
  have h2 : oddPlaneDetBilin R ((), ![0, 1]) ((), ![1, 0]) = -1 := by simp [oddPlaneDetBilin]
  rw [h1, h2] at hval
  have htwo : (2 : R) = 0 := by
    calc
      (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = (-1 : R) + 1 := by rw [← hval]
      _ = 0 := neg_add_cancel 1
  have hone : (1 : R) = 0 := by
    calc
      (1 : R) = ⅟(2 : R) * (2 : R) := (invOf_mul_self (2 : R)).symm
      _ = ⅟(2 : R) * 0 := congrArg (⅟(2 : R) * ·) htwo
      _ = 0 := mul_zero _
  exact one_ne_zero hone

/-- Consequently, when `2` is invertible in a nontrivial commutative ring `R`, no ungraded function
`φ : (Unit × (Fin 2 → R)) → Gamma (oddPlaneGrading R)` has polarization equal to `bGamma`. -/
theorem not_exists_ungraded_quadratic_bGamma_oddPlaneGrading {R : Type*} [CommRing R]
    [Nontrivial R] [Invertible (2 : R)] :
    ¬ ∃ φ : (Unit × (Fin 2 → R)) → Gamma (oddPlaneGrading R),
        ∀ x y, φ (x + y) - φ x - φ y = bGamma (oddPlaneGrading R) x y :=
  not_exists_polarizing_map_of_ne_comm bGamma_oddPlaneGrading_ne_comm

end OddPlaneCounterexample

/-! ### Symmetrized-Tensor Map and Injectivity on Free Superspaces -/

section SymTensorInjectivity
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- Koszul-symmetrized tensor bilinear map `M →ₗ[R] M →ₗ[R] M ⊗_R M` sending homogeneous pairs
`(x, y)` to `x ⊗ₜ y + (-1)^{|x||y|} y ⊗ₜ x`. -/
def symTensorBilin : M →ₗ[R] M →ₗ[R] TensorProduct R M M :=
  LinearMap.mk₂ R
    (fun x y ↦
      x ⊗ₜ[R] y + y ⊗ₜ[R] Superalgebra.proj ℳ 0 x +
        Superalgebra.parityInvolution ℳ y ⊗ₜ[R] Superalgebra.proj ℳ 1 x)
    (fun _ _ _ ↦ by simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel)
    (fun _ _ _ ↦ by
      simp only [map_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add])
    (fun _ _ _ ↦ by simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel)
    (fun _ _ _ ↦ by
      simp only [map_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add])

private lemma symTensorBilin_apply_of_mem {i j : ZMod 2} {x y : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    symTensorBilin ℳ x y = x ⊗ₜ[R] y + Superalgebra.koszulSign i j • (y ⊗ₜ[R] x) := by
  simp only [symTensorBilin, LinearMap.mk₂_apply]
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · rw [Superalgebra.proj_of_mem_same ℳ hx,
      Superalgebra.proj_of_mem_ne ℳ hx (by decide), TensorProduct.tmul_zero, add_zero,
      Superalgebra.koszulSign_zero_left, one_smul]
  · rw [Superalgebra.proj_of_mem_ne ℳ hx (by decide),
      Superalgebra.proj_of_mem_same ℳ hx, TensorProduct.tmul_zero, add_zero,
      ← Superalgebra.parityTwist_one ℳ, Superalgebra.parityTwist_apply_of_mem ℳ 1 hy,
      Superalgebra.koszulSign_comm j 1]
    rcases Int.units_eq_one_or (Superalgebra.koszulSign 1 j) with h | h
    · simp [h]
    · simp [h, TensorProduct.neg_tmul]

lemma isSuperQuadraticPair_symTensor :
    IsSuperQuadraticPair ℳ (tensorSuperGrading ℳ ℳ)
      (fun m₀ ↦ (m₀ : M) ⊗ₜ[R] (m₀ : M)) (symTensorBilin ℳ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m₀; simpa using tmul_mem_tensorSuperGrading ℳ ℳ m₀.2 m₀.2
  · intro i j x y hx hy
    rw [symTensorBilin_apply_of_mem ℳ hx hy]
    refine add_mem (tmul_mem_tensorSuperGrading ℳ ℳ hx hy) ?_
    rw [add_comm i j]
    exact units_smul_mem _ _ (tmul_mem_tensorSuperGrading ℳ ℳ hy hx)
  · intro r m₀
    change (r • (m₀ : M)) ⊗ₜ[R] (r • (m₀ : M)) = (r ^ 2) • ((m₀ : M) ⊗ₜ[R] (m₀ : M))
    rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, ← sq]
  · intro m₀ m'₀
    rw [symTensorBilin_apply_of_mem ℳ m₀.2 m'₀.2, Superalgebra.koszulSign_zero_left, one_smul]
    simp only [Submodule.coe_add, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
  · intro i j x y hx hy
    rw [symTensorBilin_apply_of_mem ℳ hx hy, symTensorBilin_apply_of_mem ℳ hy hx, smul_add,
      smul_smul, Superalgebra.koszulSign_comm j i, Superalgebra.koszulSign_mul_self, one_smul,
      add_comm]
  · intro y hy
    rw [symTensorBilin_apply_of_mem ℳ hy hy, Superalgebra.koszulSign_one_one, Units.neg_smul,
      one_smul, add_neg_cancel]

/-- Canonical even `R`-linear homomorphism `Γ(M) →ₗ[R] M ⊗_R M` sending `γ₀(m₀) ↦ m₀ ⊗ₜ m₀` and
`b_γ(x, y) ↦ x ⊗ₜ y + (-1)^{|x||y|} y ⊗ₜ x` on homogeneous elements. -/
noncomputable def gammaToSymTensor : Gamma ℳ →ₗ[R] TensorProduct R M M :=
  gammaLift (isSuperQuadraticPair_symTensor ℳ)

/-- Evaluation of `gammaToSymTensor ℳ` on `gammaZero ℳ m₀`. -/
@[simp, grind =]
theorem gammaToSymTensor_gammaZero (m₀ : ↥(ℳ 0)) :
    gammaToSymTensor ℳ (gammaZero ℳ m₀) = (m₀ : M) ⊗ₜ[R] (m₀ : M) := by
  change gammaLift (isSuperQuadraticPair_symTensor ℳ) _ = _
  rw [gammaLift_gammaZero]

/-- Evaluation of `gammaToSymTensor ℳ` on `bGamma ℳ x y` for homogeneous `x ∈ ℳ i` and `y ∈ ℳ j`. -/
theorem gammaToSymTensor_bGamma_of_mem {i j : ZMod 2} {x y : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    gammaToSymTensor ℳ (bGamma ℳ x y) =
      x ⊗ₜ[R] y + Superalgebra.koszulSign i j • (y ⊗ₜ[R] x) := by
  change gammaLift (isSuperQuadraticPair_symTensor ℳ) _ = _
  rw [gammaLift_bGamma, symTensorBilin_apply_of_mem ℳ hx hy]

/-- `gammaToSymTensor ℳ` is an even homogeneous `R`-linear map. -/
theorem isHomogeneous_gammaToSymTensor :
    TauCeti.LinearMap.IsHomogeneous (gammaToSymTensor ℳ) (gammaGrading ℳ)
      (tensorSuperGrading ℳ ℳ) 0 :=
  isHomogeneous_gammaLift (isSuperQuadraticPair_symTensor ℳ)

/-- Whenever `ℳ 0` and `ℳ 1` are free `R`-modules, the canonical symmetrized-tensor homomorphism
`gammaToSymTensor ℳ : Gamma ℳ →ₗ[R] TensorProduct R M M` is injective. -/
theorem gammaToSymTensor_injective [Module.Free R ↥(ℳ 0)] [Module.Free R ↥(ℳ 1)] :
    Function.Injective (gammaToSymTensor ℳ) := by
  classical
  let I₀ := Module.Free.ChooseBasisIndex R ↥(ℳ 0)
  let I₁ := Module.Free.ChooseBasisIndex R ↥(ℳ 1)
  let b₀ : Module.Basis I₀ R ↥(ℳ 0) := Module.Free.chooseBasis R ↥(ℳ 0)
  let b₁ : Module.Basis I₁ R ↥(ℳ 1) := Module.Free.chooseBasis R ↥(ℳ 1)
  let lo₀ : LinearOrder I₀ := linearOrderOfSTO WellOrderingRel
  let lo₁ : LinearOrder I₁ := linearOrderOfSTO WellOrderingRel
  let B := superspaceLexBasis ℳ b₀ b₁
  let TB := B.tensorProduct B
  let GB := gammaBasis ℳ b₀ b₁
  let idxMap : I₀ ⊕ {p : (I₀ ⊕ₗ I₁) × (I₀ ⊕ₗ I₁) // p.1 < p.2} →
      (I₀ ⊕ₗ I₁) × (I₀ ⊕ₗ I₁)
    | Sum.inl i => (toLex (Sum.inl i), toLex (Sum.inl i))
    | Sum.inr p => p.1
  have hdiag : ∀ s t,
      TB.repr (gammaToSymTensor ℳ (GB s)) (idxMap t) = if s = t then 1 else 0 := by
    intro s t
    rcases s with i | ⟨⟨u, v⟩, huv⟩
    · rw [gammaBasis_inl, gammaToSymTensor_gammaZero]
      have hbi : (b₀ i : M) = B (toLex (Sum.inl i)) :=
        (superspaceLexBasis_apply ℳ b₀ b₁ (toLex (Sum.inl i))).symm
      have htmul : (b₀ i : M) ⊗ₜ[R] (b₀ i : M) =
          TB (toLex (Sum.inl i), toLex (Sum.inl i)) := by
        rw [hbi, Module.Basis.tensorProduct_apply]
      rw [htmul, TB.repr_self]
      rcases t with i' | ⟨⟨u', v'⟩, huv'⟩
      · by_cases hii' : i = i'
        · subst hii'; simp [idxMap]
        · have hne : (toLex (Sum.inl i : I₀ ⊕ I₁), toLex (Sum.inl i : I₀ ⊕ I₁)) ≠
              (toLex (Sum.inl i' : I₀ ⊕ I₁), toLex (Sum.inl i' : I₀ ⊕ I₁)) := by
            intro h; exact hii' (Sum.inl.inj (ofLex.injective (Prod.mk.inj h).1))
          simp [idxMap, hii', Finsupp.single_eq_of_ne hne.symm]
      · have hne : (toLex (Sum.inl i : I₀ ⊕ I₁), toLex (Sum.inl i : I₀ ⊕ I₁)) ≠ (u', v') := by
          intro h
          exact (ne_of_lt huv') ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
        simp [idxMap, Finsupp.single_eq_of_ne hne.symm]
    · rw [gammaBasis_inr, gammaToSymTensor_bGamma_of_mem ℳ
        (basisElem_mem_grading ℳ b₀ b₁ u) (basisElem_mem_grading ℳ b₀ b₁ v)]
      have hbu : basisElem ℳ b₀ b₁ u = B u := (superspaceLexBasis_apply ℳ b₀ b₁ u).symm
      have hbv : basisElem ℳ b₀ b₁ v = B v := (superspaceLexBasis_apply ℳ b₀ b₁ v).symm
      have htmul₁ : basisElem ℳ b₀ b₁ u ⊗ₜ[R] basisElem ℳ b₀ b₁ v = TB (u, v) := by
        rw [hbu, hbv, Module.Basis.tensorProduct_apply]
      have htmul₂ : basisElem ℳ b₀ b₁ v ⊗ₜ[R] basisElem ℳ b₀ b₁ u = TB (v, u) := by
        rw [hbu, hbv, Module.Basis.tensorProduct_apply]
      rw [htmul₁, htmul₂, map_add]
      rcases Int.units_eq_one_or (Superalgebra.koszulSign (lexParity u) (lexParity v)) with
          hs | hs
      · rw [hs, one_smul, TB.repr_self, TB.repr_self]
        rcases t with i' | ⟨⟨u', v'⟩, huv'⟩
        · have hne₁ : (u, v) ≠ (toLex (Sum.inl i'), toLex (Sum.inl i')) := by
            intro h; exact (ne_of_lt huv) ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
          have hne₂ : (v, u) ≠ (toLex (Sum.inl i'), toLex (Sum.inl i')) := by
            intro h; exact (ne_of_gt huv) ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
          simp [idxMap, Finsupp.single_eq_of_ne hne₁.symm, Finsupp.single_eq_of_ne hne₂.symm]
        · have hne₂ : (v, u) ≠ (u', v') := by
            intro h
            have hv_eq : v = u' := (Prod.mk.inj h).1
            have hu_eq : u = v' := (Prod.mk.inj h).2
            exact asymm huv (by rwa [hv_eq, hu_eq])
          split_ifs with hst
          · rcases Sum.inr.inj hst with hsub
            cases hsub
            simp [idxMap, Finsupp.single_eq_of_ne hne₂.symm]
          · have hne₁ : (u, v) ≠ (u', v') := fun h ↦
              hst (congrArg Sum.inr (Subtype.ext h))
            simp only [idxMap, Finsupp.add_apply, Finsupp.single_eq_of_ne hne₁.symm,
              Finsupp.single_eq_of_ne hne₂.symm, add_zero]
      · rw [hs, Units.neg_smul, one_smul, map_neg, TB.repr_self, TB.repr_self]
        rcases t with i' | ⟨⟨u', v'⟩, huv'⟩
        · have hne₁ : (u, v) ≠ (toLex (Sum.inl i'), toLex (Sum.inl i')) := by
            intro h; exact (ne_of_lt huv) ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
          have hne₂ : (v, u) ≠ (toLex (Sum.inl i'), toLex (Sum.inl i')) := by
            intro h; exact (ne_of_gt huv) ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
          simp [idxMap, Finsupp.single_eq_of_ne hne₁.symm, Finsupp.single_eq_of_ne hne₂.symm]
        · have hne₂ : (v, u) ≠ (u', v') := by
            intro h
            have hv_eq : v = u' := (Prod.mk.inj h).1
            have hu_eq : u = v' := (Prod.mk.inj h).2
            exact asymm huv (by rwa [hv_eq, hu_eq])
          split_ifs with hst
          · rcases Sum.inr.inj hst with hsub
            cases hsub
            simp [idxMap, Finsupp.single_eq_of_ne hne₂.symm]
          · have hne₁ : (u, v) ≠ (u', v') := fun h ↦
              hst (congrArg Sum.inr (Subtype.ext h))
            simp only [idxMap, Finsupp.add_apply, Finsupp.neg_apply,
              Finsupp.single_eq_of_ne hne₁.symm, Finsupp.single_eq_of_ne hne₂.symm, neg_zero,
              add_zero]
  let projIdx (t : I₀ ⊕ {p : (I₀ ⊕ₗ I₁) × (I₀ ⊕ₗ I₁) // p.1 < p.2}) :
      TensorProduct R M M →ₗ[R] R :=
    (Finsupp.lapply (idxMap t)).comp TB.repr.toLinearMap
  have hcoord : ∀ (z : Gamma ℳ) t,
      projIdx t (gammaToSymTensor ℳ z) = GB.repr z t := fun z t ↦ by
    have hfun : (projIdx t).comp (gammaToSymTensor ℳ) =
        (Finsupp.lapply t).comp GB.repr.toLinearMap := by
      refine GB.ext fun s ↦ ?_
      simp only [LinearMap.comp_apply, projIdx, Finsupp.lapply_apply, LinearEquiv.coe_coe,
        hdiag s t, GB.repr_self]
      by_cases hst : s = t
      · subst hst; simp
      · simp [hst, Finsupp.single_eq_of_ne (Ne.symm hst)]
    exact DFunLike.congr_fun hfun z
  intro z₁ z₂ hz
  apply GB.repr.injective
  ext t
  rw [← hcoord z₁ t, ← hcoord z₂ t, hz]

end SymTensorInjectivity

end Papers.arxiv_2209_09514
