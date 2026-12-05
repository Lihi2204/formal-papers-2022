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

public import Papers.arxiv_2210_00466.Cohomology

/-!
# Isomorphism $\Phi : C^{m+1}_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) \simeq C^{m+2}(A, M)$

This module proves the injectivity and bijectivity of the natural $K$-linear map
`cochainPhi` ($\Phi$) from Section 3.2 of Zhao and Hou (*The cohomology of left-symmetric conformal
algebra and its applications*, `arXiv:2210.00466`, `main.tex:362-370`) under standard Lean axioms,
building on `Cohomology`:

- `cochainPhi_injective`: $\Phi_m$ is injective for every $K[\partial]$-module $A$ and $M$.
- `cochainPhiEquiv`: $\Phi_m : C^{m+1}_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) \simeqₗ[K]
  C^{m+2}(A, M)$ is an isomorphism whenever $A$ is a finitely generated $K[\partial]$-module.

## Main declarations

- `Papers.«arxiv-2210.00466».cochainPhi_injective`,
  `Papers.«arxiv-2210.00466».cochainPhiEquiv`
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section CochainPhiEquivSection

variable (K A M : Type*) [CommRing K]
  [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]

private def sumSplitEquiv (m : ℕ) :
    (MvPolynomial (Fin (m + 1)) K ⊗[K] M) ≃ₗ[K]
      (MvPolynomial (Fin m) K ⊗[K] PolynomialModule K M) :=
  (LinearEquiv.rTensor M (sumCoordAlgEquiv K m).symm.toLinearEquiv).trans
    (mvPolySplitLastEquiv K M m)

omit [Module K[X] M] [IsScalarTower K K[X] M] in
private lemma sumSplitEquiv_symm_tmul_single (m : ℕ) (q : MvPolynomial (Fin m) K) (d : ℕ)
    (v : M) :
    (sumSplitEquiv K M m).symm (q ⊗ₜ[K] PolynomialModule.single K d v) =
      (MvPolynomial.rename Fin.castSucc q * (∑ r : Fin (m + 1), MvPolynomial.X r) ^ d) ⊗ₜ[K]
        v := by
  have hren : sumCoordAlgEquiv K m (MvPolynomial.rename Fin.castSucc q) =
      MvPolynomial.rename Fin.castSucc q := by
    induction q using MvPolynomial.induction_on with
    | C r => rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X q j hq => simp only [map_mul, MvPolynomial.rename_X, sumCoordAlgEquiv_castSucc, hq]
  rw [sumSplitEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    mvPolySplitLastEquiv_symm_tmul, PolynomialModule.coeff_single,
    Finsupp.sum_single_index (by simp), LinearEquiv.symm_rTensor, LinearEquiv.rTensor_tmul]
  change ((sumCoordAlgEquiv K m)
      (MvPolynomial.rename Fin.castSucc q * (MvPolynomial.X (Fin.last m)) ^ d)) ⊗ₜ[K] v = _
  rw [map_mul, map_pow, hren, sumCoordAlgEquiv_last]

omit [Module K[X] M] [IsScalarTower K K[X] M] in
private lemma mvPoly_polyMod_linear_eq {N : Type*} [AddCommGroup N] [Module K N] (m : ℕ)
    (F G : (MvPolynomial (Fin m) K ⊗[K] PolynomialModule K M) →ₗ[K] N)
    (h : ∀ (q : MvPolynomial (Fin m) K) (d : ℕ) (v : M),
      F (q ⊗ₜ[K] PolynomialModule.single K d v) = G (q ⊗ₜ[K] PolynomialModule.single K d v))
    (z : MvPolynomial (Fin m) K ⊗[K] PolynomialModule K M) :
    F z = G z := by
  induction z using TensorProduct.inductionOn with
  | tmul q P =>
    induction P using PolynomialModule.induction_linear with
    | zero => simp
    | add P₁ P₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
    | single d v => exact h q d v
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma splitLast_sumCoord_cochainPhi (m : ℕ)
    (w : MvPolynomial (Fin m) K ⊗[K] ConformalLinearMap K A M) (b : A) :
    sumSplitEquiv K M m
        (evalMapAt K M (Fin (m + 1)) (∑ i : Fin (m + 1), MvPolynomial.X i)
          (chomEvalAt K M b)
          (polySubst K (ConformalLinearMap K A M)
            (fun j : Fin m ↦ (MvPolynomial.X j.castSucc : MvPolynomial (Fin (m + 1)) K[X]))
            w)) =
      TensorProduct.map LinearMap.id (chomEvalAt K M b) w := by
  apply (sumSplitEquiv K M m).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  induction w using TensorProduct.inductionOn with
  | tmul q f =>
    simp only [polySubst_tmul, TensorProduct.map_tmul, LinearMap.id_apply, chomEvalAt_apply]
    have hq_sub : MvPolynomial.aeval
          (fun j : Fin m ↦ (MvPolynomial.X j.castSucc : MvPolynomial (Fin (m + 1)) K[X])) q =
        MvPolynomial.map Polynomial.C (MvPolynomial.rename Fin.castSucc q) := by
      induction q using MvPolynomial.induction_on with
      | C r => simp [Polynomial.C_eq_algebraMap]
      | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X q j hq =>
        simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, MvPolynomial.rename_X, hq]
    have hsum : (∑ i : Fin (m + 1), (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) K[X])) =
        MvPolynomial.map (algebraMap K K[X]) (∑ i : Fin (m + 1), MvPolynomial.X i) := by simp
    rw [hq_sub, polyEndHom_map_C, smul_tmul', smul_eq_mul, mul_one, evalMapAt_tmul,
      chomEvalAt_apply]
    induction (f b) using PolynomialModule.induction_linear with
    | zero => simp
    | add P₁ P₂ h₁ h₂ => simp only [tmul_add, map_add, smul_add, h₁, h₂]
    | single d v =>
      rw [evalOnePolyAt_single, hsum, ← map_pow, polyEndHom_map_algebraMap, smul_tmul',
        smul_eq_mul, mul_one, smul_tmul', smul_eq_mul, sumSplitEquiv_symm_tmul_single]
  | add x y hx hy => simp only [map_add, hx, hy]

section
variable {K}

private def mvPolyCoeffLinear {N : Type*} [AddCommGroup N] [Module K N]
    (m : ℕ) (α : Fin m →₀ ℕ) : (MvPolynomial (Fin m) K ⊗[K] N) →ₗ[K] N :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun (q : MvPolynomial (Fin m) K) (n : N) ↦ (MvPolynomial.lcoeff K α q) • n)
    (fun q₁ q₂ n ↦ by rw [map_add, add_smul])
    (fun r q n ↦ by rw [map_smul, smul_eq_mul, mul_smul])
    (fun q n₁ n₂ ↦ by rw [smul_add])
    (fun r q n ↦ by rw [smul_comm])

private def mvPolyReconstruct {N : Type*} [AddCommGroup N] [Module K N]
    (m : ℕ) (s : Finset (Fin m →₀ ℕ)) (w : MvPolynomial (Fin m) K ⊗[K] N) :
    MvPolynomial (Fin m) K ⊗[K] N :=
  ∑ α ∈ s, (MvPolynomial.monomial α 1) ⊗ₜ[K] (mvPolyCoeffLinear m α w)

private lemma exists_mvPolyReconstruct {N : Type*} [AddCommGroup N] [Module K N]
    (m : ℕ) (w : MvPolynomial (Fin m) K ⊗[K] N) :
    ∃ s : Finset (Fin m →₀ ℕ), mvPolyReconstruct m s w = w := by
  classical
  induction w using TensorProduct.inductionOn with
  | tmul q n =>
    refine ⟨q.support, ?_⟩
    dsimp only [mvPolyReconstruct]
    have hq : q = ∑ α ∈ q.support, q.coeff α • MvPolynomial.monomial α 1 := by
      conv_lhs => rw [q.as_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    conv_rhs => rw [hq, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [mvPolyCoeffLinear, MvPolynomial.lcoeff_apply, smul_tmul']
  | add x y hx hy =>
    rcases hx with ⟨sx, hxeq⟩
    rcases hy with ⟨sy, hyeq⟩
    refine ⟨sx ∪ sy, ?_⟩
    have hzero_out : ∀ {z : MvPolynomial (Fin m) K ⊗[K] N} {sz : Finset (Fin m →₀ ℕ)},
        mvPolyReconstruct m sz z = z → ∀ α ∉ sz, mvPolyCoeffLinear m α z = 0 := by
      intro z sz hz α hnot
      rw [← hz]
      dsimp only [mvPolyReconstruct]
      rw [map_sum]
      refine Finset.sum_eq_zero fun β hβ ↦ ?_
      have hne : β ≠ α := fun h ↦ hnot (h ▸ hβ)
      simp [mvPolyCoeffLinear, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, hne]
    have hx' : mvPolyReconstruct m (sx ∪ sy) x = x := by
      conv_rhs => rw [← hxeq]
      dsimp only [mvPolyReconstruct]
      exact (Finset.sum_subset Finset.subset_union_left fun α _ hnot ↦ by
        rw [hzero_out hxeq α hnot, tmul_zero]).symm
    have hy' : mvPolyReconstruct m (sx ∪ sy) y = y := by
      conv_rhs => rw [← hyeq]
      dsimp only [mvPolyReconstruct]
      exact (Finset.sum_subset Finset.subset_union_right fun α _ hnot ↦ by
        rw [hzero_out hyeq α hnot, tmul_zero]).symm
    have hadd : mvPolyReconstruct m (sx ∪ sy) (x + y) =
        mvPolyReconstruct m (sx ∪ sy) x + mvPolyReconstruct m (sx ∪ sy) y := by
      dsimp only [mvPolyReconstruct]
      simp only [map_add, tmul_add, Finset.sum_add_distrib]
    rw [hadd, hx', hy']

private lemma eq_zero_of_mvPolyCoeffLinear_eq_zero {N : Type*} [AddCommGroup N]
    [Module K N] (m : ℕ) (w : MvPolynomial (Fin m) K ⊗[K] N)
    (h : ∀ α : Fin m →₀ ℕ, mvPolyCoeffLinear m α w = 0) : w = 0 := by
  obtain ⟨s, hs⟩ := exists_mvPolyReconstruct m w
  rw [← hs, mvPolyReconstruct]
  exact Finset.sum_eq_zero fun α _ ↦ by rw [h α, tmul_zero]

end

private lemma eq_of_map_chomEvalAt_eq (m : ℕ)
    {w₁ w₂ : MvPolynomial (Fin m) K ⊗[K] ConformalLinearMap K A M}
    (h : ∀ b : A,
      TensorProduct.map (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
        (chomEvalAt K M b) w₁ =
      TensorProduct.map (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
        (chomEvalAt K M b) w₂) : w₁ = w₂ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_mvPolyCoeffLinear_eq_zero m (w₁ - w₂) fun α ↦ ?_
  apply ConformalLinearMap.ext
  intro b
  have hb0 : mvPolyCoeffLinear m α
      (TensorProduct.map (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
        (chomEvalAt K M b) (w₁ - w₂)) = 0 := by
    rw [map_sub, sub_eq_zero.mpr (h b), map_zero]
  have hcomm : ∀ w : MvPolynomial (Fin m) K ⊗[K] ConformalLinearMap K A M,
      mvPolyCoeffLinear m α
        (TensorProduct.map (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
          (chomEvalAt K M b) w) =
        chomEvalAt K M b (mvPolyCoeffLinear m α w) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul q f => simp [mvPolyCoeffLinear, MvPolynomial.lcoeff_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [hcomm] at hb0
  exact hb0

/-- `cochainPhi m` is injective for every $K[\partial]$-module $A$ and $M$. -/
theorem cochainPhi_injective (m : ℕ) :
    Function.Injective (cochainPhi K A M m) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro γ hγ
  rw [LinearMap.mem_ker] at hγ
  apply LieConformalCochain.ext
  intro u
  refine eq_of_map_chomEvalAt_eq K A M m fun b ↦ ?_
  rw [LieConformalCochain.zero_apply, map_zero, ← splitLast_sumCoord_cochainPhi]
  have ha := congrFun (congrArg DFunLike.coe hγ)
    (Fin.snoc (α := fun _ ↦ A) (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (u r)) b)
  rw [cochainPhi_apply, cochainPhiFun_def, LeftSymmCochain.zero_apply] at ha
  have hu : (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm
      (Fin.snoc (α := fun _ ↦ A)
        (fun k : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (u k)) b r.castSucc)) = u := by
    ext r; simp
  have hb : Fin.snoc (α := fun _ ↦ A)
      (fun k : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (u k)) b (Fin.last (m + 1)) = b :=
    Fin.snoc_last _ _
  rw [hu, hb] at ha
  rw [ha, map_zero]

private def tildeEta (m : ℕ) (η : LeftSymmCochain K A M (m + 1))
    (u : Fin (m + 1) → SubAdjacentLie A) (b : A) :
    MvPolynomial (Fin m) K ⊗[K] PolynomialModule K M :=
  sumSplitEquiv K M m
    (η (Fin.snoc (α := fun _ ↦ A) (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (u r)) b))

omit [Module K A] [IsScalarTower K K[X] A] in
private lemma snoc_update_last (m : ℕ) (u : Fin (m + 1) → SubAdjacentLie A) (b₁ b₂ : A) :
    Fin.snoc (α := fun _ ↦ A) (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (u r)) b₂ =
      Function.update
        (Fin.snoc (α := fun _ ↦ A) (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (u r)) b₁)
        (Fin.last (m + 1)) b₂ := by
  ext r
  refine Fin.lastCases (by simp) (fun i ↦ ?_) r
  simp

private lemma tildeEta_zero_right (m : ℕ) (η : LeftSymmCochain K A M (m + 1))
    (u : Fin (m + 1) → SubAdjacentLie A) :
    tildeEta K A M m η u 0 = 0 := by
  dsimp only [tildeEta]
  rw [snoc_update_last K A m u 0 0, η.map_update_zero, map_zero]

private lemma tildeEta_add_right (m : ℕ) (η : LeftSymmCochain K A M (m + 1))
    (u : Fin (m + 1) → SubAdjacentLie A) (b₁ b₂ : A) :
    tildeEta K A M m η u (b₁ + b₂) =
      tildeEta K A M m η u b₁ + tildeEta K A M m η u b₂ := by
  dsimp only [tildeEta]
  rw [snoc_update_last K A m u b₁ (b₁ + b₂), η.map_update_add,
    ← snoc_update_last K A m u b₁ b₁, ← snoc_update_last K A m u b₁ b₂, map_add]

private lemma tildeEta_smul_right (m : ℕ) (η : LeftSymmCochain K A M (m + 1))
    (u : Fin (m + 1) → SubAdjacentLie A) (c : K) (b : A) :
    tildeEta K A M m η u (c • b) = c • tildeEta K A M m η u b := by
  dsimp only [tildeEta]
  rw [snoc_update_last K A m u b (c • b), η.map_update_smul,
    ← snoc_update_last K A m u b b, map_smul]

private lemma tildeEta_partial (m : ℕ) (η : LeftSymmCochain K A M (m + 1))
    (u : Fin (m + 1) → SubAdjacentLie A) (b : A) :
    tildeEta K A M m η u ((Polynomial.X : K[X]) • b) =
      TensorProduct.map (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
        (shiftMul K M) (tildeEta K A M m η u b) := by
  dsimp only [tildeEta]
  have hsnoc :
      Fin.snoc (α := fun _ ↦ A)
          (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (u r)) ((Polynomial.X : K[X]) • b) =
        Function.update
          (Fin.snoc (α := fun _ ↦ A)
            (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (u r)) b)
          (Fin.last (m + 1))
          ((Polynomial.X : K[X]) •
            Fin.snoc (α := fun _ ↦ A)
              (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (u r)) b (Fin.last (m + 1))) := by
    rw [Fin.snoc_last]; exact snoc_update_last K A m u b ((Polynomial.X : K[X]) • b)
  rw [hsnoc, η.map_partial_last]
  set S : MvPolynomial (Fin (m + 1)) K := ∑ i : Fin (m + 1), MvPolynomial.X i
  have hS : (∑ i : Fin (m + 1), (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) K[X])) =
      MvPolynomial.map Polynomial.C S := by simp [S]
  have hlin := mvPoly_polyMod_linear_eq K M m
    (((sumSplitEquiv K M m).toLinearMap.comp
      (polyEndHom K M (Fin (m + 1))
        (MvPolynomial.C Polynomial.X + MvPolynomial.map Polynomial.C S))).comp
      (sumSplitEquiv K M m).symm.toLinearMap)
    (TensorProduct.map (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
      (shiftMul K M))
    (fun q d v ↦ by
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [sumSplitEquiv_symm_tmul_single, map_add, LinearMap.add_apply, polyEndHom_C_tmul,
        polyEndHom_map_C, smul_tmul', smul_eq_mul, map_add]
      dsimp only [S]
      have hmul : (∑ i : Fin (m + 1), MvPolynomial.X i) *
            (MvPolynomial.rename Fin.castSucc q *
              (∑ i : Fin (m + 1), MvPolynomial.X i) ^ d) =
          MvPolynomial.rename Fin.castSucc q *
            (∑ i : Fin (m + 1), MvPolynomial.X i) ^ (d + 1) := by
        rw [pow_succ']; ring
      rw [← sumSplitEquiv_symm_tmul_single K M m q d ((Polynomial.X : K[X]) • v),
        LinearEquiv.apply_symm_apply, hmul, ← sumSplitEquiv_symm_tmul_single K M m q (d + 1) v,
        LinearEquiv.apply_symm_apply]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, shiftMul_apply, partialPolyMap_single,
        tmul_add, ← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_single,
        one_smul, add_comm 1 d])
  have hspec := hlin (sumSplitEquiv K M m
    (η (Fin.snoc (α := fun _ ↦ A)
      (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (u r)) b)))
  rw [hS]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    using hspec

private lemma tildeEta_update_add (m : ℕ) (η : LeftSymmCochain K A M (m + 1))
    (u : Fin (m + 1) → SubAdjacentLie A) (r : Fin (m + 1)) (x y : SubAdjacentLie A) (b : A) :
    tildeEta K A M m η (Function.update u r (x + y)) b =
      tildeEta K A M m η (Function.update u r x) b +
        tildeEta K A M m η (Function.update u r y) b := by
  have hsnoc : ∀ z : SubAdjacentLie A,
      Fin.snoc (α := fun _ ↦ A)
          (fun k : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (Function.update u r z k)) b =
        Function.update
          (Fin.snoc (α := fun _ ↦ A) (fun k : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (u k)) b)
          r.castSucc ((SubAdjacentLie.equiv K A) z) := by
    intro z; ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_lt_last r).ne.symm, Fin.snoc_last]
    · by_cases hjr : j = r
      · subst hjr; simp
      · simp [hjr, Fin.castSucc_inj.ne.mpr hjr]
  dsimp only [tildeEta]
  rw [hsnoc, hsnoc, hsnoc, map_add, η.map_update_add, map_add]

private lemma tildeEta_update_smul (m : ℕ) (η : LeftSymmCochain K A M (m + 1))
    (u : Fin (m + 1) → SubAdjacentLie A) (r : Fin (m + 1)) (c : K)
    (x : SubAdjacentLie A) (b : A) :
    tildeEta K A M m η (Function.update u r (c • x)) b =
      c • tildeEta K A M m η (Function.update u r x) b := by
  have hsnoc : ∀ z : SubAdjacentLie A,
      Fin.snoc (α := fun _ ↦ A)
          (fun k : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (Function.update u r z k)) b =
        Function.update
          (Fin.snoc (α := fun _ ↦ A) (fun k : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (u k)) b)
          r.castSucc ((SubAdjacentLie.equiv K A) z) := by
    intro z; ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_lt_last r).ne.symm, Fin.snoc_last]
    · by_cases hjr : j = r
      · subst hjr; simp
      · simp [hjr, Fin.castSucc_inj.ne.mpr hjr]
  dsimp only [tildeEta]
  rw [hsnoc, hsnoc, ← IsScalarTower.algebraMap_smul K[X] c x, map_smul,
    IsScalarTower.algebraMap_smul, η.map_update_smul, map_smul]

private lemma splitLast_mul_X_castSucc (m : ℕ) (i : Fin m)
    (w : MvPolynomial (Fin (m + 1)) K ⊗[K] M) :
    sumSplitEquiv K M m (polyEndHom K M (Fin (m + 1)) (-MvPolynomial.X i.castSucc) w) =
      TensorProduct.map (LinearMap.mulLeft K (-MvPolynomial.X i))
        (LinearMap.id : PolynomialModule K M →ₗ[K] PolynomialModule K M)
        (sumSplitEquiv K M m w) := by
  have hlin := mvPoly_polyMod_linear_eq K M m
    (((sumSplitEquiv K M m).toLinearMap.comp
      (polyEndHom K M (Fin (m + 1)) (-MvPolynomial.X i.castSucc))).comp
      (sumSplitEquiv K M m).symm.toLinearMap)
    (TensorProduct.map (LinearMap.mulLeft K (-MvPolynomial.X i))
      (LinearMap.id : PolynomialModule K M →ₗ[K] PolynomialModule K M))
    (fun q d v ↦ by
      have h1 :
          (MvPolynomial.X i.castSucc *
              (MvPolynomial.rename Fin.castSucc q *
                (∑ r : Fin (m + 1), MvPolynomial.X r) ^ d)) ⊗ₜ[K] v =
            -(sumSplitEquiv K M m).symm
              ((-MvPolynomial.X i * q) ⊗ₜ[K] PolynomialModule.single K d v) := by
        rw [sumSplitEquiv_symm_tmul_single, map_mul, map_neg, MvPolynomial.rename_X, ← neg_tmul]
        congr 1; ring
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, sumSplitEquiv_symm_tmul_single,
        map_neg, LinearMap.neg_apply, polyEndHom_X_tmul, TensorProduct.map_tmul,
        LinearMap.mulLeft_apply, LinearMap.id_apply]
      rw [h1, map_neg, LinearEquiv.apply_symm_apply, neg_neg])
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    using hlin (sumSplitEquiv K M m w)

private lemma splitLast_mul_X_last (m : ℕ) (w : MvPolynomial (Fin (m + 1)) K ⊗[K] M) :
    sumSplitEquiv K M m (polyEndHom K M (Fin (m + 1)) (-MvPolynomial.X (Fin.last m)) w) =
      TensorProduct.map (LinearMap.mulLeft K (∑ i : Fin m, MvPolynomial.X i))
          (LinearMap.id : PolynomialModule K M →ₗ[K] PolynomialModule K M)
          (sumSplitEquiv K M m w) -
        TensorProduct.map (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
          (lambdaMul K M : PolynomialModule K M →ₗ[K] PolynomialModule K M)
          (sumSplitEquiv K M m w) := by
  set S : MvPolynomial (Fin (m + 1)) K := ∑ r : Fin (m + 1), MvPolynomial.X r
  have hlast : (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) K) =
      S - ∑ i : Fin m, MvPolynomial.X i.castSucc := by
    simp only [S, Fin.sum_univ_castSucc]; abel
  have hlin := mvPoly_polyMod_linear_eq K M m
    (((sumSplitEquiv K M m).toLinearMap.comp
      (polyEndHom K M (Fin (m + 1)) (-MvPolynomial.X (Fin.last m)))).comp
      (sumSplitEquiv K M m).symm.toLinearMap)
    (TensorProduct.map (LinearMap.mulLeft K (∑ i : Fin m, MvPolynomial.X i))
        (LinearMap.id : PolynomialModule K M →ₗ[K] PolynomialModule K M) -
      TensorProduct.map (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
        (lambdaMul K M : PolynomialModule K M →ₗ[K] PolynomialModule K M))
    (fun q d v ↦ by
      have h1 :
          (MvPolynomial.X (Fin.last m) *
              (MvPolynomial.rename Fin.castSucc q *
                (∑ r : Fin (m + 1), MvPolynomial.X r) ^ d)) ⊗ₜ[K] v =
            -(sumSplitEquiv K M m).symm
              (((∑ i : Fin m, MvPolynomial.X i) * q) ⊗ₜ[K] PolynomialModule.single K d v -
                q ⊗ₜ[K] PolynomialModule.single K (d + 1) v) := by
        rw [map_sub, sumSplitEquiv_symm_tmul_single, sumSplitEquiv_symm_tmul_single, hlast,
          map_mul, map_sum]
        dsimp only [S]
        simp only [MvPolynomial.rename_X, pow_succ']
        rw [← sub_tmul, ← neg_tmul]; congr 1; ring
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, sumSplitEquiv_symm_tmul_single,
        map_neg, LinearMap.neg_apply, polyEndHom_X_tmul, LinearMap.sub_apply,
        TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply, lambdaMul_apply,
        ← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_single, one_smul,
        add_comm 1 d]
      rw [h1, map_neg, LinearEquiv.apply_symm_apply, neg_neg])
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    LinearMap.sub_apply] using hlin (sumSplitEquiv K M m w)

private def swapLastSubst (m : ℕ) (i k : Fin m) : MvPolynomial (Fin m) K[X] :=
  if k = i then MvPolynomial.C Polynomial.X - ∑ j : Fin m, MvPolynomial.X j else MvPolynomial.X k

private lemma swapLastSubst_apply (m : ℕ) (i k : Fin m) :
    swapLastSubst K m i k =
      if k = i then MvPolynomial.C Polynomial.X - ∑ j : Fin m, MvPolynomial.X j
      else MvPolynomial.X k := rfl

private lemma splitLast_swap_castSucc (m : ℕ) (i j : Fin m)
    (w : MvPolynomial (Fin (m + 1)) K ⊗[K] M) :
    sumSplitEquiv K M m
        (-polySubst K M (cochainPermSubst K (m + 1)
            (Equiv.swap i.castSucc.castSucc j.castSucc.castSucc)) w) =
      -polySubst K (PolynomialModule K M)
        (cochainPermSubst K m (Equiv.swap i.castSucc j.castSucc))
        (sumSplitEquiv K M m w) := by
  let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap i.castSucc.castSucc j.castSucc.castSucc
  let σ₁ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i.castSucc j.castSucc
  let σ₀ : Equiv.Perm (Fin m) := Equiv.swap i j
  have hτ : ∀ r : Fin (m + 1), τ r.castSucc = (σ₁ r).castSucc := fun r ↦ by
    simp only [τ, σ₁, Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.castSucc_inj]
  have hσ : ∀ k : Fin m, σ₁ k.castSucc = (σ₀ k).castSucc := fun k ↦ by
    simp only [σ₁, σ₀, Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.castSucc_inj]
  have hsub1 : ∀ (q : MvPolynomial (Fin m) K),
      MvPolynomial.aeval (cochainPermSubst K (m + 1) τ) (MvPolynomial.rename Fin.castSucc q) =
        MvPolynomial.map Polynomial.C
          (MvPolynomial.rename Fin.castSucc (MvPolynomial.rename σ₀ q)) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => simp [Polynomial.C_eq_algebraMap]
    | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X q k hq =>
      simp only [map_mul, MvPolynomial.rename_X, MvPolynomial.aeval_X, MvPolynomial.map_X,
        cochainPermSubst_apply, hτ, hσ, cochainSpectralCoord_castSucc, hq]
  have hsubS :
      MvPolynomial.aeval (cochainPermSubst K (m + 1) τ)
          (∑ r : Fin (m + 1), (MvPolynomial.X r : MvPolynomial (Fin (m + 1)) K)) =
        MvPolynomial.map Polynomial.C (∑ r : Fin (m + 1), MvPolynomial.X r) := by
    simp only [map_sum, MvPolynomial.aeval_X, cochainPermSubst_apply, hτ,
      cochainSpectralCoord_castSucc]
    rw [Equiv.sum_comp σ₁ (fun r ↦ (MvPolynomial.X r : MvPolynomial (Fin (m + 1)) K[X]))]
    simp
  have hsub0 : ∀ (q : MvPolynomial (Fin m) K),
      MvPolynomial.aeval (cochainPermSubst K m σ₁) q =
        MvPolynomial.map Polynomial.C (MvPolynomial.rename σ₀ q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => simp [Polynomial.C_eq_algebraMap]
    | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X q k hq =>
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.rename_X, MvPolynomial.map_X,
        cochainPermSubst_apply, hσ, cochainSpectralCoord_castSucc, hq]
  have hlin := mvPoly_polyMod_linear_eq K M m
    (((sumSplitEquiv K M m).toLinearMap.comp
      (polySubst K M (cochainPermSubst K (m + 1) τ))).comp
      (sumSplitEquiv K M m).symm.toLinearMap)
    (polySubst K (PolynomialModule K M) (cochainPermSubst K m σ₁))
    (fun q d v ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, sumSplitEquiv_symm_tmul_single,
        polySubst_tmul]
      rw [map_mul, map_pow, hsub1, hsubS, hsub0,
        ← map_pow (MvPolynomial.map Polynomial.C), ← map_mul (MvPolynomial.map Polynomial.C),
        polyEndHom_map_C, polyEndHom_map_C, smul_tmul', smul_eq_mul, mul_one, smul_tmul',
        smul_eq_mul, mul_one,
        ← sumSplitEquiv_symm_tmul_single K M m (MvPolynomial.rename σ₀ q) d v,
        LinearEquiv.apply_symm_apply])
  have hspec := hlin (sumSplitEquiv K M m w)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    at hspec
  rw [map_neg, hspec]

private lemma sumSplitEquiv_symm_polyEndHom_swapLast (m : ℕ) (i : Fin m)
    (p : MvPolynomial (Fin m) K) (z : MvPolynomial (Fin m) K ⊗[K] PolynomialModule K M) :
    (sumSplitEquiv K M m).symm
        (polyEndHom K (PolynomialModule K M) (Fin m)
          (MvPolynomial.aeval (swapLastSubst K m i) p) z) =
      polyEndHom K M (Fin (m + 1))
        (MvPolynomial.map Polynomial.C
          (MvPolynomial.aeval
            (fun k : Fin m ↦
              MvPolynomial.X (Equiv.swap i.castSucc (Fin.last m) k.castSucc)) p))
        ((sumSplitEquiv K M m).symm z) := by
  let σ₁ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i.castSucc (Fin.last m)
  let S : MvPolynomial (Fin (m + 1)) K := ∑ r : Fin (m + 1), MvPolynomial.X r
  have hX : ∀ (k : Fin m) (w : MvPolynomial (Fin m) K ⊗[K] PolynomialModule K M),
      (sumSplitEquiv K M m).symm
          (polyEndHom K (PolynomialModule K M) (Fin m) (swapLastSubst K m i k) w) =
        polyEndHom K M (Fin (m + 1))
          (MvPolynomial.map Polynomial.C (MvPolynomial.X (σ₁ k.castSucc)))
          ((sumSplitEquiv K M m).symm w) := fun k w ↦ by
    refine mvPoly_polyMod_linear_eq K M m
      (((sumSplitEquiv K M m).symm.toLinearMap.comp
        (polyEndHom K (PolynomialModule K M) (Fin m) (swapLastSubst K m i k))))
      ((polyEndHom K M (Fin (m + 1))
        (MvPolynomial.map Polynomial.C (MvPolynomial.X (σ₁ k.castSucc)))).comp
        (sumSplitEquiv K M m).symm.toLinearMap)
      (fun q d v ↦ ?_) w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, sumSplitEquiv_symm_tmul_single,
      polyEndHom_map_C, smul_tmul', smul_eq_mul, swapLastSubst_apply]
    by_cases hki : k = i
    · subst hki
      have hσi : σ₁ k.castSucc = Fin.last m := by simp [σ₁]
      have hlast : (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) K) =
          S - ∑ j : Fin m, MvPolynomial.X j.castSucc := by
        simp only [S, Fin.sum_univ_castSucc]; abel
      simp only [ite_true, map_sub, map_sum, LinearMap.sub_apply, polyEndHom_C_tmul,
        polyEndHom_X_tmul, LinearMap.sum_apply, ← Polynomial.monomial_one_one_eq_X,
        PolynomialModule.monomial_smul_single, one_smul, add_comm 1 d,
        sumSplitEquiv_symm_tmul_single, hσi, hlast]
      rw [← TensorProduct.sum_tmul, ← sub_tmul]
      congr 1
      dsimp only [S]
      simp only [map_mul, MvPolynomial.rename_X, pow_succ', ← Finset.sum_mul]
      ring
    · have hσk : σ₁ k.castSucc = k.castSucc :=
        Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.ne.mpr hki) (Fin.castSucc_lt_last k).ne
      simp only [hki, ite_false, polyEndHom_X_tmul, sumSplitEquiv_symm_tmul_single, hσk]
      congr 1; simp [mul_assoc]
  revert z
  induction p using MvPolynomial.induction_on with
  | C r =>
    intro z
    simp only [MvPolynomial.aeval_C, AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
    rw [MvPolynomial.algebraMap_eq, polyEndHom_map_C, ← MvPolynomial.algebraMap_eq,
      algebraMap_smul]
  | add p₁ p₂ h₁ h₂ =>
    intro z
    simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | mul_X p k hp =>
    intro z
    simp only [map_mul, MvPolynomial.aeval_X, mul_apply_eq_comp, hX, hp]
    rfl

private lemma splitLast_swap_last (m : ℕ) (i : Fin m)
    (w : MvPolynomial (Fin (m + 1)) K ⊗[K] M) :
    sumSplitEquiv K M m
        (-polySubst K M (cochainPermSubst K (m + 1)
            (Equiv.swap i.castSucc.castSucc (Fin.last m).castSucc)) w) =
      -polySubst K (PolynomialModule K M) (swapLastSubst K m i) (sumSplitEquiv K M m w) := by
  let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap i.castSucc.castSucc (Fin.last m).castSucc
  let σ₁ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i.castSucc (Fin.last m)
  have hτ : ∀ r : Fin (m + 1), τ r.castSucc = (σ₁ r).castSucc := fun r ↦ by
    simp only [τ, σ₁, Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.castSucc_inj]
  have hsub1 : ∀ (q : MvPolynomial (Fin m) K),
      MvPolynomial.aeval (cochainPermSubst K (m + 1) τ) (MvPolynomial.rename Fin.castSucc q) =
        MvPolynomial.map Polynomial.C
          (MvPolynomial.aeval (fun k : Fin m ↦ MvPolynomial.X (σ₁ k.castSucc)) q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => simp [Polynomial.C_eq_algebraMap]
    | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X q k hq =>
      simp only [map_mul, MvPolynomial.rename_X, MvPolynomial.aeval_X, MvPolynomial.map_X,
        cochainPermSubst_apply, hτ, cochainSpectralCoord_castSucc, hq]
  have hsubS :
      MvPolynomial.aeval (cochainPermSubst K (m + 1) τ)
          (∑ r : Fin (m + 1), (MvPolynomial.X r : MvPolynomial (Fin (m + 1)) K)) =
        MvPolynomial.map Polynomial.C (∑ r : Fin (m + 1), MvPolynomial.X r) := by
    simp only [map_sum, MvPolynomial.aeval_X, cochainPermSubst_apply, hτ,
      cochainSpectralCoord_castSucc]
    rw [Equiv.sum_comp σ₁ (fun r ↦ (MvPolynomial.X r : MvPolynomial (Fin (m + 1)) K[X]))]
    simp
  have hlin := mvPoly_polyMod_linear_eq K M m
    (((sumSplitEquiv K M m).toLinearMap.comp
      (polySubst K M (cochainPermSubst K (m + 1) τ))).comp
      (sumSplitEquiv K M m).symm.toLinearMap)
    (polySubst K (PolynomialModule K M) (swapLastSubst K m i))
    (fun q d v ↦ by
      apply (sumSplitEquiv K M m).symm.injective
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        sumSplitEquiv_symm_tmul_single, polySubst_tmul, polySubst_tmul,
        sumSplitEquiv_symm_polyEndHom_swapLast K M m i q, sumSplitEquiv_symm_tmul_single,
        map_one, one_mul, map_mul, map_pow, hsub1, hsubS,
        ← map_pow (MvPolynomial.map Polynomial.C), ← map_mul (MvPolynomial.map Polynomial.C),
        polyEndHom_map_C, polyEndHom_map_C, smul_tmul', smul_eq_mul, mul_one,
        smul_tmul', smul_eq_mul])
  have hspec := hlin (sumSplitEquiv K M m w)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    at hspec
  rw [map_neg, hspec]

private lemma tensorMap_chomEvalAt_polyEndHom (m : ℕ) (b : A)
    (P : MvPolynomial (Fin m) K[X]) (w : MvPolynomial (Fin m) K ⊗[K] ConformalLinearMap K A M) :
    TensorProduct.map (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
        (chomEvalAt K M b) (polyEndHom K (ConformalLinearMap K A M) (Fin m) P w) =
      polyEndHom K (PolynomialModule K M) (Fin m) (substPartial K (-MvPolynomial.C Polynomial.X) P)
        (TensorProduct.map (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
          (chomEvalAt K M b) w) := by
  induction P using MvPolynomial.induction_on generalizing w with
  | C g =>
    induction w using TensorProduct.inductionOn with
    | tmul q f =>
      have hg : substPartial K (-MvPolynomial.C Polynomial.X : MvPolynomial (Fin m) K[X])
            (MvPolynomial.C g) =
          MvPolynomial.C (g.comp (-Polynomial.X)) := by
        rw [substPartial_C]
        induction g using Polynomial.induction_on' with
        | add g₁ g₂ h₁ h₂ => simp only [map_add, Polynomial.add_comp, h₁, h₂]
        | monomial d c =>
          simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
            Polynomial.C_eq_algebraMap, AlgHom.commutes, Polynomial.aeval_X]
          simp [Polynomial.algebraMap_eq]
      simp only [polyEndHom_C_tmul, TensorProduct.map_tmul, LinearMap.id_apply, chomEvalAt_apply,
        ConformalLinearMap.poly_smul_apply, hg]
    | add x y hx hy => simp only [map_add, hx, hy]
  | add P₁ P₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | mul_X P k hP =>
    simp only [map_mul, mul_apply_eq_comp, substPartial_X, hP]
    congr 1
    induction w using TensorProduct.inductionOn with
    | tmul q f =>
      simp only [polyEndHom_X_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
    | add x y hx hy => simp only [map_add, hx, hy]

private lemma tensorMap_chomEvalAt_polySubst (m : ℕ) (b : A)
    (f : Fin m → MvPolynomial (Fin m) K[X])
    (w : MvPolynomial (Fin m) K ⊗[K] ConformalLinearMap K A M) :
    TensorProduct.map (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
        (chomEvalAt K M b) (polySubst K (ConformalLinearMap K A M) f w) =
      polySubst K (PolynomialModule K M)
        (fun s ↦ substPartial K (-MvPolynomial.C Polynomial.X) (f s))
        (TensorProduct.map (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
          (chomEvalAt K M b) w) := by
  induction w using TensorProduct.inductionOn with
  | tmul q g =>
    simp only [polySubst_tmul, TensorProduct.map_tmul, LinearMap.id_apply, chomEvalAt_apply,
      tensorMap_chomEvalAt_polyEndHom]
    congr 2
    induction q using MvPolynomial.induction_on with
    | C r => simp [Polynomial.C_eq_algebraMap]
    | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X q s hq => simp only [map_mul, MvPolynomial.aeval_X, hq]
  | add x y hx hy => simp only [map_add, hx, hy]

private def phiInvCoeff (m : ℕ) (η : LeftSymmCochain K A M (m + 1))
    (u : Fin (m + 1) → SubAdjacentLie A) (α : Fin m →₀ ℕ) : ConformalLinearMap K A M where
  toLinearMap :=
    { toFun := fun b ↦ mvPolyCoeffLinear m α (tildeEta K A M m η u b)
      map_add' := fun b₁ b₂ ↦ by rw [tildeEta_add_right, map_add]
      map_smul' := fun c b ↦ by rw [tildeEta_smul_right, map_smul, RingHom.id_apply] }
  map_partial' b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [tildeEta_partial]
    generalize tildeEta K A M m η u b = w
    induction w using TensorProduct.inductionOn with
    | tmul q P => simp [mvPolyCoeffLinear]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- Natural $K$-linear isomorphism
$\Phi_m : C^{m+1}_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) \simeqₗ[K] C^{m+2}(A, M)$
(`main.tex:363-370`) for any finite $K[\partial]$-module $A$. -/
def cochainPhiEquiv [Module.Finite K[X] A] (m : ℕ) :
    LieConformalCochain K (SubAdjacentLie A) (ConformalLinearMap K A M) m ≃ₗ[K]
      LeftSymmCochain K A M (m + 1) := by
  let hfg : ∃ s : Finset A, Submodule.span K[X] (s : Set A) = ⊤ :=
    Module.Finite.fg_top (R := K[X]) (M := A)
  let S : Finset A := Classical.choose hfg
  have hS : Submodule.span K[X] (S : Set A) = ⊤ := Classical.choose_spec hfg
  let supp (η : LeftSymmCochain K A M (m + 1)) (u : Fin (m + 1) → SubAdjacentLie A) :
      Finset (Fin m →₀ ℕ) := by
    classical
    exact S.biUnion fun s ↦ (exists_mvPolyReconstruct m (tildeEta K A M m η u s)).choose
  have hrec_all : ∀ (η : LeftSymmCochain K A M (m + 1))
      (u : Fin (m + 1) → SubAdjacentLie A) (b : A),
      mvPolyReconstruct m (supp η u) (tildeEta K A M m η u b) = tildeEta K A M m η u b := by
    classical
    intro η u b
    have hrec_add :
        ∀ w₁ w₂ : MvPolynomial (Fin m) K ⊗[K] PolynomialModule K M,
          mvPolyReconstruct m (supp η u) (w₁ + w₂) =
            mvPolyReconstruct m (supp η u) w₁ + mvPolyReconstruct m (supp η u) w₂ :=
      fun w₁ w₂ ↦ by
        dsimp only [mvPolyReconstruct]
        simp only [map_add, tmul_add, Finset.sum_add_distrib]
    have hb : b ∈ Submodule.span K[X] (S : Set A) := by rw [hS]; trivial
    induction hb using Submodule.span_induction with
    | mem s hs =>
      have hsub : (exists_mvPolyReconstruct m (tildeEta K A M m η u s)).choose ⊆ supp η u := by
        dsimp only [supp]
        exact Finset.subset_biUnion_of_mem
          (fun a : A ↦ (exists_mvPolyReconstruct m (tildeEta K A M m η u a)).choose) hs
      have hs_eq := (exists_mvPolyReconstruct m (tildeEta K A M m η u s)).choose_spec
      have hzero_out : ∀ α ∉ (exists_mvPolyReconstruct m (tildeEta K A M m η u s)).choose,
          mvPolyCoeffLinear m α (tildeEta K A M m η u s) = 0 := by
        intro α hnot
        rw [← hs_eq, mvPolyReconstruct, map_sum]
        refine Finset.sum_eq_zero fun β hβ ↦ ?_
        have hne : β ≠ α := fun h ↦ hnot (h ▸ hβ)
        simp [mvPolyCoeffLinear, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, hne]
      conv_rhs => rw [← hs_eq]
      dsimp only [mvPolyReconstruct]
      exact (Finset.sum_subset hsub fun α _ hnot ↦ by
        rw [hzero_out α hnot, tmul_zero]).symm
    | zero => simp [mvPolyReconstruct, tildeEta_zero_right]
    | add x y _ _ ihx ihy => rw [tildeEta_add_right, hrec_add, ihx, ihy]
    | smul p x _ ihx =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [add_smul, tildeEta_add_right, hrec_add, hp, hq]
      | monomial k c =>
        have hpow : ∀ (j : ℕ) (y : A),
            mvPolyReconstruct m (supp η u) (tildeEta K A M m η u y) = tildeEta K A M m η u y →
              mvPolyReconstruct m (supp η u)
                (tildeEta K A M m η u (((Polynomial.X : K[X]) ^ j) • y)) =
                tildeEta K A M m η u (((Polynomial.X : K[X]) ^ j) • y) := by
          intro j y hy
          induction j with
          | zero => simpa using hy
          | succ j ihj =>
            rw [pow_succ', mul_smul, tildeEta_partial]
            have hcomm : ∀ w : MvPolynomial (Fin m) K ⊗[K] PolynomialModule K M,
                mvPolyReconstruct m (supp η u)
                  (TensorProduct.map
                    (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
                    (shiftMul K M) w) =
                  TensorProduct.map
                    (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
                    (shiftMul K M) (mvPolyReconstruct m (supp η u) w) := fun w ↦ by
              induction w using TensorProduct.inductionOn with
              | tmul q P =>
                dsimp only [mvPolyReconstruct]
                simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, mvPolyCoeffLinear,
                  TensorProduct.lift.tmul, LinearMap.mk₂_apply, MvPolynomial.lcoeff_apply, map_smul,
                  tmul_smul]
              | add w₁ w₂ hw₁ hw₂ =>
                rw [map_add, hrec_add, hw₁, hw₂, hrec_add, map_add]
            rw [hcomm, ihj]
        have hc : Polynomial.monomial k c • x = c • (((Polynomial.X : K[X]) ^ k) • x) := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, Polynomial.C_eq_algebraMap,
            IsScalarTower.algebraMap_smul]
        have hrec_smul : ∀ w : MvPolynomial (Fin m) K ⊗[K] PolynomialModule K M,
            mvPolyReconstruct m (supp η u) (c • w) = c • mvPolyReconstruct m (supp η u) w :=
          fun w ↦ by
            dsimp only [mvPolyReconstruct]
            simp only [map_smul, tmul_smul, Finset.smul_sum]
        rw [hc, tildeEta_smul_right, hrec_smul, hpow k x ihx]
  refine LinearEquiv.ofBijective (cochainPhi K A M m) ⟨cochainPhi_injective K A M m, fun η ↦ ?_⟩
  let γ0_fun (u : Fin (m + 1) → SubAdjacentLie A) :
      MvPolynomial (Fin m) K ⊗[K] ConformalLinearMap K A M :=
    ∑ α ∈ supp η u, (MvPolynomial.monomial α 1) ⊗ₜ[K] phiInvCoeff K A M m η u α
  have hγ0_eval : ∀ (u : Fin (m + 1) → SubAdjacentLie A) (b : A),
      TensorProduct.map (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
        (chomEvalAt K M b) (γ0_fun u) = tildeEta K A M m η u b := by
    intro u b
    dsimp only [γ0_fun, phiInvCoeff]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, chomEvalAt_apply]
    exact hrec_all η u b
  let γ0 : LieConformalCochain K (SubAdjacentLie A) (ConformalLinearMap K A M) m :=
    { toMultilinearMap :=
        { toFun := γ0_fun
          map_update_add' := fun u r x y ↦ by
            refine eq_of_map_chomEvalAt_eq K A M m fun b ↦ ?_
            simp only [map_add, hγ0_eval]
            convert tildeEta_update_add K A M m η u r x y b
          map_update_smul' := fun u r c x ↦ by
            refine eq_of_map_chomEvalAt_eq K A M m fun b ↦ ?_
            simp only [map_smul, hγ0_eval]
            convert tildeEta_update_smul K A M m η u r c x b }
      map_partial_castSucc' := fun i u ↦ by
        refine eq_of_map_chomEvalAt_eq K A M m fun b ↦ ?_
        simp only [MultilinearMap.coe_mk]
        rw [hγ0_eval]
        have hcomm : TensorProduct.map
            (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
            (chomEvalAt K M b)
            (polyEndHom K (ConformalLinearMap K A M) (Fin m) (-MvPolynomial.X i) (γ0_fun u)) =
            TensorProduct.map (LinearMap.mulLeft K (-MvPolynomial.X i))
              (LinearMap.id : PolynomialModule K M →ₗ[K] PolynomialModule K M)
              (TensorProduct.map
                (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
                (chomEvalAt K M b) (γ0_fun u)) := by
          generalize γ0_fun u = w
          induction w using TensorProduct.inductionOn with
          | tmul q f =>
            rw [map_neg, LinearMap.neg_apply, polyEndHom_X_tmul]
            simp [neg_mul, neg_tmul]
          | add x y hx hy => simp only [map_add, hx, hy]
        rw [hcomm, hγ0_eval]
        have hsnoc : Fin.snoc (α := fun _ ↦ A)
              (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A)
                (Function.update u i.castSucc ((Polynomial.X : K[X]) • u i.castSucc) r)) b =
            Function.update
              (Fin.snoc (α := fun _ ↦ A)
                (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (u r)) b)
              i.castSucc.castSucc
              ((Polynomial.X : K[X]) •
                Fin.snoc (α := fun _ ↦ A)
                  (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (u r)) b
                  i.castSucc.castSucc) := by
          ext r
          refine Fin.lastCases ?_ (fun j ↦ ?_) r
          · rw [Fin.snoc_last,
              Function.update_of_ne (Fin.castSucc_lt_last i.castSucc).ne.symm, Fin.snoc_last]
          · by_cases hji : j = i.castSucc
            · subst hji; simp
            · simp [hji, Fin.castSucc_inj.ne.mpr hji]
        dsimp only [tildeEta]
        rw [hsnoc, η.map_partial_castSucc i.castSucc, splitLast_mul_X_castSucc]
      map_partial_last' := fun u ↦ by
        refine eq_of_map_chomEvalAt_eq K A M m fun b ↦ ?_
        simp only [MultilinearMap.coe_mk]
        rw [hγ0_eval]
        have hcomm : TensorProduct.map
            (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
            (chomEvalAt K M b)
            (polyEndHom K (ConformalLinearMap K A M) (Fin m)
              (MvPolynomial.C Polynomial.X + ∑ i : Fin m, MvPolynomial.X i) (γ0_fun u)) =
            TensorProduct.map (LinearMap.mulLeft K (∑ i : Fin m, MvPolynomial.X i))
                (LinearMap.id : PolynomialModule K M →ₗ[K] PolynomialModule K M)
                (TensorProduct.map
                  (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
                  (chomEvalAt K M b) (γ0_fun u)) -
              TensorProduct.map
                (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
                (lambdaMul K M : PolynomialModule K M →ₗ[K] PolynomialModule K M)
                (TensorProduct.map
                  (LinearMap.id : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
                  (chomEvalAt K M b) (γ0_fun u)) := by
          generalize γ0_fun u = w
          induction w using TensorProduct.inductionOn with
          | tmul q f =>
            simp only [map_add, LinearMap.add_apply, polyEndHom_C_tmul, map_sum,
              LinearMap.sum_apply, polyEndHom_X_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
              chomEvalAt_apply, ConformalLinearMap.partial_smul_apply, tmul_neg,
              LinearMap.mulLeft_apply, lambdaMul_apply]
            rw [Finset.sum_mul, TensorProduct.sum_tmul, sub_eq_add_neg, add_comm]
          | add x y hx hy =>
            rw [map_add (polyEndHom K (ConformalLinearMap K A M) (Fin m)
                (MvPolynomial.C Polynomial.X + ∑ i : Fin m, MvPolynomial.X i)),
              map_add, hx, hy, map_add, map_add, map_add]
            abel
        rw [hcomm, hγ0_eval]
        have hsnoc : Fin.snoc (α := fun _ ↦ A)
              (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A)
                (Function.update u (Fin.last m)
                  ((Polynomial.X : K[X]) • u (Fin.last m)) r)) b =
            Function.update
              (Fin.snoc (α := fun _ ↦ A)
                (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (u r)) b)
              (Fin.last m).castSucc
              ((Polynomial.X : K[X]) •
                Fin.snoc (α := fun _ ↦ A)
                  (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (u r)) b
                  (Fin.last m).castSucc) := by
          ext r
          refine Fin.lastCases ?_ (fun j ↦ ?_) r
          · rw [Fin.snoc_last,
              Function.update_of_ne (Fin.castSucc_lt_last (Fin.last m)).ne.symm, Fin.snoc_last]
          · by_cases hjl : j = Fin.last m
            · subst hjl; simp
            · simp [hjl, Fin.castSucc_inj.ne.mpr hjl]
        dsimp only [tildeEta]
        rw [hsnoc, η.map_partial_castSucc (Fin.last m), splitLast_mul_X_last]
      map_swap_castSucc' := fun i j hij u ↦ by
        refine eq_of_map_chomEvalAt_eq K A M m fun b ↦ ?_
        simp only [MultilinearMap.coe_mk]
        rw [hγ0_eval]
        have hsub :
            (fun s : Fin m ↦ substPartial K (-MvPolynomial.C Polynomial.X)
              (cochainPermSubst K m (Equiv.swap i.castSucc j.castSucc) s)) =
              cochainPermSubst K m (Equiv.swap i.castSucc j.castSucc) := by
          funext s
          have hne : Equiv.swap i.castSucc j.castSucc s.castSucc ≠ Fin.last m := by
            simp only [Equiv.swap_apply_def]
            split_ifs <;> exact (Fin.castSucc_lt_last _).ne
          obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hne
          rw [cochainPermSubst_apply, ← hk, cochainSpectralCoord_castSucc, substPartial_X]
        rw [map_neg, tensorMap_chomEvalAt_polySubst, hsub, hγ0_eval]
        have hsnoc : Fin.snoc (α := fun _ ↦ A)
              (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A)
                ((u ∘ Equiv.swap i.castSucc j.castSucc) r)) b =
            (Fin.snoc (α := fun _ ↦ A)
                (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (u r)) b) ∘
              Equiv.swap i.castSucc.castSucc j.castSucc.castSucc := by
          ext r
          refine Fin.lastCases ?_ ?_ r
          · simp [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne.symm
              (Fin.castSucc_lt_last _).ne.symm]
          · intro k
            simp only [Fin.snoc_castSucc, Function.comp_apply]
            by_cases hk1 : k = i.castSucc
            · subst hk1; simp
            · by_cases hk2 : k = j.castSucc
              · subst hk2; simp
              · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2,
                  Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.ne.mpr hk1)
                    (Fin.castSucc_inj.ne.mpr hk2)]
                simp
        dsimp only [tildeEta]
        rw [hsnoc, η.map_swap_castSucc i.castSucc j.castSucc (Fin.castSucc_inj.ne.mpr hij),
          splitLast_swap_castSucc K M m i j]
      map_swap_last' := fun i u ↦ by
        refine eq_of_map_chomEvalAt_eq K A M m fun b ↦ ?_
        simp only [MultilinearMap.coe_mk]
        rw [hγ0_eval]
        have hsub :
            (fun s : Fin m ↦ substPartial K (-MvPolynomial.C Polynomial.X)
              (cochainPermSubst K m (Equiv.swap i.castSucc (Fin.last m)) s)) =
              swapLastSubst K m i := by
          funext s
          rw [cochainPermSubst_apply, swapLastSubst_apply]
          by_cases hsi : s = i
          · subst hsi
            simp only [Equiv.swap_apply_left, cochainSpectralCoord_last, ite_true, map_sub,
              map_neg, map_sum, substPartial_C_X, substPartial_X, neg_neg]
          · have hne : s.castSucc ≠ i.castSucc := Fin.castSucc_inj.ne.mpr hsi
            have hne2 : s.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last s).ne
            rw [Equiv.swap_apply_of_ne_of_ne hne hne2, cochainSpectralCoord_castSucc,
              substPartial_X]
            exact (ite_eq_right_iff.mpr fun h ↦ absurd h hsi).symm
        rw [map_neg, tensorMap_chomEvalAt_polySubst, hsub, hγ0_eval]
        have hsnoc : Fin.snoc (α := fun _ ↦ A)
              (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A)
                ((u ∘ Equiv.swap i.castSucc (Fin.last m)) r)) b =
            (Fin.snoc (α := fun _ ↦ A)
                (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (u r)) b) ∘
              Equiv.swap i.castSucc.castSucc (Fin.last m).castSucc := by
          ext r
          refine Fin.lastCases ?_ ?_ r
          · simp [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne.symm
              (Fin.castSucc_lt_last _).ne.symm]
          · intro k
            simp only [Fin.snoc_castSucc, Function.comp_apply]
            by_cases hk1 : k = i.castSucc
            · subst hk1; simp
            · by_cases hk2 : k = Fin.last m
              · subst hk2; simp
              · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2,
                  Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.ne.mpr hk1)
                    (Fin.castSucc_inj.ne.mpr hk2)]
                simp
        dsimp only [tildeEta]
        rw [hsnoc, η.map_swap_castSucc i.castSucc (Fin.last m)
          (Fin.castSucc_lt_last i).ne, splitLast_swap_last] }
  refine ⟨γ0, ?_⟩
  apply LeftSymmCochain.ext
  intro v
  let u : Fin (m + 1) → SubAdjacentLie A := fun r ↦ (SubAdjacentLie.equiv K A).symm (v r.castSucc)
  let b : A := v (Fin.last (m + 1))
  have hv_snoc : Fin.snoc (α := fun _ ↦ A)
      (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A) (u r)) b = v := by
    ext r
    refine Fin.lastCases (by simp [b]) (fun k ↦ by simp [u]) r
  apply (sumSplitEquiv K M m).injective
  rw [cochainPhi_apply, cochainPhiFun_def, splitLast_sumCoord_cochainPhi]
  have hu_eq : (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm (v r.castSucc)) = u := rfl
  rw [hu_eq]
  change TensorProduct.map LinearMap.id (chomEvalAt K M b) (γ0_fun u) =
    sumSplitEquiv K M m (η v)
  rw [hγ0_eval, tildeEta, hv_snoc]

@[simp]
theorem cochainPhiEquiv_apply [Module.Finite K[X] A] (m : ℕ)
    (γ : LieConformalCochain K (SubAdjacentLie A) (ConformalLinearMap K A M) m) :
    cochainPhiEquiv K A M m γ = cochainPhi K A M m γ := by
  rfl

@[simp]
theorem cochainPhi_cochainPhiEquiv_symm [Module.Finite K[X] A] (m : ℕ)
    (η : LeftSymmCochain K A M (m + 1)) :
    cochainPhi K A M m ((cochainPhiEquiv K A M m).symm η) = η := by
  simpa only [cochainPhiEquiv_apply] using (cochainPhiEquiv K A M m).apply_symm_apply η

@[simp]
theorem cochainPhiEquiv_symm_cochainPhi [Module.Finite K[X] A] (m : ℕ)
    (γ : LieConformalCochain K (SubAdjacentLie A) (ConformalLinearMap K A M) m) :
    (cochainPhiEquiv K A M m).symm (cochainPhi K A M m γ) = γ := by
  simpa only [cochainPhiEquiv_apply] using (cochainPhiEquiv K A M m).symm_apply_apply γ

end CochainPhiEquivSection

end Papers.arxiv_2210_00466
