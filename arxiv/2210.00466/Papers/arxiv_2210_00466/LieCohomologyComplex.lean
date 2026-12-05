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

public import Papers.arxiv_2210_00466.LieCohomology

/-!
# Lie Conformal Coboundary Complex, $d^2 = 0$, and Cohomology

Formalization of Section 2 of Zhao and Hou (*The cohomology of left-symmetric conformal algebra
and its applications*, `arXiv:2210.00466`, `main.tex:206-233`), following Bakalov–Kac–Voronov:

- **Degree-$0$ cochains and $d_0$**: `LieConformalZeroCochain`, `lieCoboundaryZero`.
- **Coboundary operator $d_n : C^n_{\mathrm{Lie}}(R, M) \to C^{n+1}_{\mathrm{Lie}}(R, M)$**:
  `lieCoboundary`, `lieCoboundaryLinearMap`.
- **Complex property ($d^2 = 0$, Lemma 2.4)**: proved in `LieCohomologySq`
  (`lieCoboundary_comp_lieCoboundaryZero`, `lieCoboundary_comp_lieCoboundary`).
- **Cohomology and derivations**: `LieConformalCocycleZero`, `LieConformalCohomologyZero`,
  `LieConformalCocycle`, `LieConformalCoboundaryOne`, `LieConformalCohomologyOne`,
  `LieConformalCoboundary`, `LieConformalCohomology`, `IsConformalDerivation`, and
  `lieCocycleOne_iff_isConformalDerivation`.
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section ZeroCochain

variable (K R M : Type*) [CommRing K]
  [AddCommGroup R] [Module K R] [Module K[X] R] [IsScalarTower K K[X] R]
  [LieConformalAlgebra K R]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
  [LieConformalModule K R M]

/-- The space of degree-$0$ Lie conformal cochains
$C^0_{\mathrm{Lie}}(R, M) = M / \partial M$. -/
abbrev LieConformalZeroCochain := M ⧸ LinearMap.range (partialEnd K M)

private lemma evalPolyEnd_neg_partial_X_smul (P : PolynomialModule K M) :
    evalPolyEnd (-partialEnd K M) LinearMap.id ((Polynomial.X : K[X]) • P) =
      (-partialEnd K M) (evalPolyEnd (-partialEnd K M) LinearMap.id P) := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [smul_add, map_add, hu, hw]
  | single d m =>
    rw [← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_single,
      one_smul, add_comm, evalPolyEnd_single, evalPolyEnd_single, pow_succ', mul_apply_eq_comp]

private def zeroCoboundaryRaw (v : M) : R →ₗ[K[X]] M where
  toFun a := -evalPolyEnd (-partialEnd K M) LinearMap.id (LieConformalModule.lsmul a v)
  map_add' a b := by simp [map_add]; abel
  map_smul' p a := by
    simp only [RingHom.id_apply]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [add_smul, map_add, hp, hq]
    | monomial k c =>
      have hpow : ∀ (j : ℕ) (x : R),
          evalPolyEnd (-partialEnd K M) LinearMap.id
            (LieConformalModule.lsmul (((Polynomial.X : K[X]) ^ j) • x) v) =
            ((Polynomial.X : K[X]) ^ j) •
              evalPolyEnd (-partialEnd K M) LinearMap.id (LieConformalModule.lsmul x v) := by
        intro j x; induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', mul_smul, LieConformalModule.lsmul_partial_left, map_neg,
            evalPolyEnd_neg_partial_X_smul, ih, LinearMap.neg_apply, partialEnd_apply,
            neg_neg, ← mul_smul]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, mul_smul,
        IsScalarTower.algebraMap_smul, map_smul, LinearMap.smul_apply, map_smul, hpow,
        mul_smul, IsScalarTower.algebraMap_smul, smul_neg, smul_neg]

private lemma zeroCoboundaryRaw_partial (w : M) :
    zeroCoboundaryRaw K R M (partialEnd K M w) = 0 := by
  ext a
  simp only [zeroCoboundaryRaw, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
    partialEnd_apply, LieConformalModule.lsmul_partial_right, shiftMul_apply, map_add]
  have hpart : ∀ P : PolynomialModule K M,
      evalPolyEnd (-partialEnd K M) LinearMap.id (partialPolyMap K M P) =
        partialEnd K M (evalPolyEnd (-partialEnd K M) LinearMap.id P) := fun P ↦ by
    induction P using PolynomialModule.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | single d m =>
      rw [partialPolyMap_single, evalPolyEnd_single, evalPolyEnd_single, LinearMap.id_coe,
        id_eq, ← partialEnd_apply]
      exact LinearMap.congr_fun (((Commute.refl (partialEnd K M)).neg_left).pow_left d).eq m
  rw [hpart, evalPolyEnd_neg_partial_X_smul, LinearMap.neg_apply, add_neg_cancel, neg_zero]

/-- The degree-$0$ Lie conformal coboundary operator
$d_0 : C^0_{\mathrm{Lie}}(R, M) \to C^1_{\mathrm{Lie}}(R, M)$ sending $[v] \in M / \partial M$
to $a \mapsto -(a_\lambda v)|_{\lambda = -\partial}$. -/
def lieCoboundaryZero : LieConformalZeroCochain K M →ₗ[K] LieConformalCochain K R M 0 :=
  Submodule.liftQ (LinearMap.range (partialEnd K M))
    { toFun := fun v ↦ (lieCochainOneEquiv K R M).symm (zeroCoboundaryRaw K R M v)
      map_add' := fun v₁ v₂ ↦ by
        have h : zeroCoboundaryRaw K R M (v₁ + v₂) =
            zeroCoboundaryRaw K R M v₁ + zeroCoboundaryRaw K R M v₂ :=
          LinearMap.ext fun a ↦ by simp [zeroCoboundaryRaw, map_add]; abel
        rw [h, map_add]
      map_smul' := fun c v ↦ by
        dsimp only [RingHom.id_apply]
        have h : zeroCoboundaryRaw K R M (c • v) = c • zeroCoboundaryRaw K R M v :=
          LinearMap.ext fun a ↦ by simp [zeroCoboundaryRaw, map_smul, smul_neg]
        rw [h, ← IsScalarTower.algebraMap_smul K[X] c, LinearEquiv.map_smul,
          IsScalarTower.algebraMap_smul] }
    (by
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [zeroCoboundaryRaw_partial K R M w, map_zero])

@[simp]
theorem lieCoboundaryZero_mk (v : M) (a : Fin 1 → R) :
    lieCoboundaryZero K R M (Submodule.Quotient.mk v) a =
      1 ⊗ₜ[K] (-evalPolyEnd (-partialEnd K M) LinearMap.id
        (LieConformalModule.lsmul (a 0) v)) := by
  simp [lieCoboundaryZero, zeroCoboundaryRaw]

end ZeroCochain

section CoboundaryDefs

variable (K R M : Type*) [CommRing K]
  [AddCommGroup R] [Module K R] [Module K[X] R] [IsScalarTower K K[X] R]
  [LieConformalAlgebra K R]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
  [LieConformalModule K R M]

theorem finCons_zero_eq_update {α : Type*} {m : ℕ} (x y : α) (tail : Fin m → α) :
    (Fin.cons y tail : Fin (m + 1) → α) = Function.update (Fin.cons x tail) 0 y := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp

theorem finCons_update_self {α : Type*} {m : ℕ} (x : α) (tail : Fin m → α) :
    Function.update (Fin.cons x tail : Fin (m + 1) → α) 0 x = Fin.cons x tail := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp

theorem finCons_update_succ {α : Type*} {m : ℕ} (u : α) (b : Fin m → α)
    (k : Fin m) (z : α) :
    (Fin.cons u (Function.update b k z) : Fin (m + 1) → α) =
      Function.update (Fin.cons u b : Fin (m + 1) → α) k.succ z := by
  ext i; refine Fin.cases ?_ (fun j ↦ by simp [Function.update_apply]) i
  simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]

omit [LieConformalAlgebra K R] in
theorem evalOnePolyAt_map_C_single {σ : Type*} (c : MvPolynomial σ K) (d : ℕ) (b : R) :
    evalOnePolyAt K R σ (MvPolynomial.map Polynomial.C c) (PolynomialModule.single K d b) =
      (c ^ d) ⊗ₜ[K] b := by
  rw [evalOnePolyAt_single, ← map_pow, polyEndHom_map_C, smul_tmul', smul_eq_mul, mul_one]

/-- The $r$-th module-action term in the Bakalov–Kac–Voronov coboundary formula. -/
@[expose] def lieFaceTerm (m : ℕ) (γ : LieConformalCochain K R M m) (a : Fin (m + 2) → R)
    (r : Fin (m + 2)) : MvPolynomial (Fin (m + 1)) K ⊗[K] M :=
  (-1 : ℤ) ^ r.val •
    evalMapAt K M (Fin (m + 1)) (cochainSpectralCoord K (m + 1) r)
      (LieConformalModule.lsmul (a r))
      (polySubst K M (cochainFaceSubst K m r) (γ (a ∘ r.succAbove)))

theorem lieFaceTerm_def (m : ℕ) (γ : LieConformalCochain K R M m) (a : Fin (m + 2) → R)
    (r : Fin (m + 2)) :
    lieFaceTerm K R M m γ a r =
      (-1 : ℤ) ^ r.val •
        evalMapAt K M (Fin (m + 1)) (cochainSpectralCoord K (m + 1) r)
          (LieConformalModule.lsmul (a r))
          (polySubst K M (cochainFaceSubst K m r) (γ (a ∘ r.succAbove))) := rfl

/-- $K$-linear map placing `x : R` into slot $0$ of `γ` with the remaining arguments
`a ∘ skipTwo r s hrs` and substituting `cochainBracketSubst K m r s hrs`. -/
@[expose] def lieBracketTailMap (m : ℕ) (γ : LieConformalCochain K R M m) (a : Fin (m + 2) → R)
    (r s : Fin (m + 2)) (hrs : r < s) :
    R →ₗ[K] (MvPolynomial (Fin (m + 1)) K ⊗[K] M) where
  toFun x :=
    polySubst K M (cochainBracketSubst K m r s hrs) (γ (Fin.cons x (a ∘ skipTwo r s hrs)))
  map_add' x y := by
    rw [finCons_zero_eq_update x (x + y), γ.map_update_add, finCons_update_self,
      ← finCons_zero_eq_update x y, map_add]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [finCons_zero_eq_update x (c • x), γ.map_update_smul, finCons_update_self, map_smul]

omit [LieConformalAlgebra K R] [LieConformalModule K R M] in
@[simp]
theorem lieBracketTailMap_apply (m : ℕ) (γ : LieConformalCochain K R M m) (a : Fin (m + 2) → R)
    (r s : Fin (m + 2)) (hrs : r < s) (x : R) :
    lieBracketTailMap K R M m γ a r s hrs x =
      polySubst K M (cochainBracketSubst K m r s hrs)
        (γ (Fin.cons x (a ∘ skipTwo r s hrs))) := rfl

/-- The $(r, s)$-th bracket term ($r < s$) in the Bakalov–Kac–Voronov coboundary formula. -/
@[expose] def lieBracketTerm (m : ℕ) (γ : LieConformalCochain K R M m) (a : Fin (m + 2) → R)
    (r s : Fin (m + 2)) (hrs : r < s) : MvPolynomial (Fin (m + 1)) K ⊗[K] M :=
  (-1 : ℤ) ^ (r.val + s.val) •
    extendMvPoly K (lieBracketTailMap K R M m γ a r s hrs)
      (evalOnePolyAt K R (Fin (m + 1)) (cochainSpectralCoord K (m + 1) r)
        (LieConformalAlgebra.bracket (a r) (a s)))

omit [LieConformalModule K R M] in
theorem lieBracketTerm_def (m : ℕ) (γ : LieConformalCochain K R M m) (a : Fin (m + 2) → R)
    (r s : Fin (m + 2)) (hrs : r < s) :
    lieBracketTerm K R M m γ a r s hrs =
      (-1 : ℤ) ^ (r.val + s.val) •
        extendMvPoly K (lieBracketTailMap K R M m γ a r s hrs)
          (evalOnePolyAt K R (Fin (m + 1)) (cochainSpectralCoord K (m + 1) r)
            (LieConformalAlgebra.bracket (a r) (a s))) := rfl

/-- Raw evaluation formula for `(d γ)(a)` in degree `m + 1` (`main.tex:220-228`). -/
@[expose] def lieCoboundaryFun (m : ℕ) (γ : LieConformalCochain K R M m) (a : Fin (m + 2) → R) :
    MvPolynomial (Fin (m + 1)) K ⊗[K] M :=
  (∑ r : Fin (m + 2), lieFaceTerm K R M m γ a r) +
    ∑ p : {p : Fin (m + 2) × Fin (m + 2) // p.1 < p.2},
      lieBracketTerm K R M m γ a p.1.1 p.1.2 p.2

theorem lieCoboundaryFun_def (m : ℕ) (γ : LieConformalCochain K R M m) (a : Fin (m + 2) → R) :
    lieCoboundaryFun K R M m γ a =
      (∑ r : Fin (m + 2), lieFaceTerm K R M m γ a r) +
        ∑ p : {p : Fin (m + 2) × Fin (m + 2) // p.1 < p.2},
          lieBracketTerm K R M m γ a p.1.1 p.1.2 p.2 := rfl

omit [LieConformalAlgebra K R] [LieConformalModule K R M] in
theorem lieBracketTailMap_partial (m : ℕ) (γ : LieConformalCochain K R M m)
    (a : Fin (m + 2) → R) (r s : Fin (m + 2)) (hrs : r < s) (x : R) :
    lieBracketTailMap K R M m γ a r s hrs ((Polynomial.X : K[X]) • x) =
      polyEndHom K M (Fin (m + 1))
        (-(cochainSpectralCoord K (m + 1) r + cochainSpectralCoord K (m + 1) s))
        (lieBracketTailMap K R M m γ a r s hrs x) := by
  simp only [lieBracketTailMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [finCons_zero_eq_update x ((Polynomial.X : K[X]) • x),
    show (Polynomial.X : K[X]) • x =
      (Polynomial.X : K[X]) • (Fin.cons x (a ∘ skipTwo r s hrs) : Fin (m + 1) → R) 0 from rfl,
    γ.map_partial 0, map_neg, LinearMap.neg_apply, map_neg, polySubst_polyEndHom,
    polySubstAlg_cochainBracketSubst_zero, map_neg, LinearMap.neg_apply]

theorem substPartial_cochainSpectralCoord_of_ne_last (m : ℕ)
    (ξ : MvPolynomial (Fin (m + 1)) K[X]) (y : Fin (m + 2)) (hy : y ≠ Fin.last (m + 1)) :
    substPartial K ξ (cochainSpectralCoord K (m + 1) y) = cochainSpectralCoord K (m + 1) y := by
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hy
  rw [cochainSpectralCoord_castSucc, substPartial_X]

theorem substPartial_cochainSpectralCoord_last (m : ℕ)
    (ξ : MvPolynomial (Fin (m + 1)) K[X]) :
    substPartial K ξ (cochainSpectralCoord K (m + 1) (Fin.last (m + 1))) =
      cochainSpectralCoord K (m + 1) (Fin.last (m + 1)) + MvPolynomial.C Polynomial.X - ξ := by
  rw [cochainSpectralCoord_last, map_sub, map_neg, map_sum, substPartial_C_X]
  simp only [substPartial_X]; abel

theorem substPartial_polySubstAlg_cochainFaceSubst (m : ℕ) (r : Fin (m + 2))
    (k : Fin (m + 1)) :
    substPartial K (MvPolynomial.C Polynomial.X + cochainSpectralCoord K (m + 1) r)
      (polySubstAlg K (cochainFaceSubst K m r) (-cochainSpectralCoord K m k)) =
      -cochainSpectralCoord K (m + 1) (r.succAbove k) := by
  have hvar : ∀ j : Fin m,
      substPartial K (MvPolynomial.C Polynomial.X + cochainSpectralCoord K (m + 1) r)
        (cochainSpectralCoord K (m + 1) (r.succAbove j.castSucc)) =
        cochainSpectralCoord K (m + 1) (r.succAbove j.castSucc) := fun j ↦
    substPartial_cochainSpectralCoord_of_ne_last K m _ _
      (lt_of_lt_of_le (Fin.strictMono_succAbove r (Fin.castSucc_lt_last j)) (Fin.le_last _)).ne
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · rw [map_neg, polySubstAlg_cochainFaceSubst_spectralCoord_last]
    have hsum := (Fin.sum_univ_succAbove (cochainSpectralCoord K (m + 1)) r).symm.trans
      (sum_cochainSpectralCoord K (m + 1))
    rw [Fin.sum_univ_castSucc] at hsum
    have hzero : (cochainSpectralCoord K (m + 1) r +
        (∑ j : Fin m, cochainSpectralCoord K (m + 1) (r.succAbove j.castSucc) +
          cochainSpectralCoord K (m + 1) (r.succAbove (Fin.last m)))) +
        MvPolynomial.C Polynomial.X = 0 := by rw [hsum, neg_add_cancel]
    have hid : -(cochainSpectralCoord K (m + 1) r +
        cochainSpectralCoord K (m + 1) (r.succAbove (Fin.last m))) =
        MvPolynomial.C Polynomial.X +
          ∑ j : Fin m, cochainSpectralCoord K (m + 1) (r.succAbove j.castSucc) := by
      apply sub_eq_zero.mp; calc _ = -(cochainSpectralCoord K (m + 1) r +
        (∑ j : Fin m, cochainSpectralCoord K (m + 1) (r.succAbove j.castSucc) +
          cochainSpectralCoord K (m + 1) (r.succAbove (Fin.last m))) +
        MvPolynomial.C Polynomial.X) := by abel
        _ = 0 := by rw [hzero, neg_zero]
    rw [hid, map_add, map_sum, substPartial_C_X]
    simp only [hvar]
    apply sub_eq_zero.mp
    calc _ = (cochainSpectralCoord K (m + 1) r +
        (∑ j : Fin m, cochainSpectralCoord K (m + 1) (r.succAbove j.castSucc) +
          cochainSpectralCoord K (m + 1) (r.succAbove (Fin.last m)))) +
        MvPolynomial.C Polynomial.X := by abel
      _ = 0 := hzero
  · rw [map_neg, polySubstAlg_cochainFaceSubst_spectralCoord_castSucc, map_neg, hvar]

theorem extendMvPoly_polyEndHom_comm_var {N M' : Type*} [AddCommGroup N] [Module K N]
    [Module K[X] N] [IsScalarTower K K[X] N]
    [AddCommGroup M'] [Module K M'] [Module K[X] M'] [IsScalarTower K K[X] M'] {m : ℕ}
    (G : N →ₗ[K] (MvPolynomial (Fin (m + 1)) K ⊗[K] M'))
    (ξ : MvPolynomial (Fin (m + 1)) K[X])
    (hG : ∀ n, G ((Polynomial.X : K[X]) • n) = polyEndHom K M' (Fin (m + 1)) ξ (G n))
    (r : MvPolynomial (Fin (m + 1)) K[X]) (w : MvPolynomial (Fin (m + 1)) K ⊗[K] N) :
    extendMvPoly K G (polyEndHom K N (Fin (m + 1)) r w) =
      polyEndHom K M' (Fin (m + 1)) (substPartial K ξ r) (extendMvPoly K G w) := by
  induction w using TensorProduct.inductionOn with
  | tmul q n =>
    conv_lhs =>
      rw [← mul_one q, ← smul_eq_mul, ← smul_tmul', ← polyEndHom_map_C K N (Fin (m + 1)) q,
        ← mul_apply_eq_comp, ← map_mul (polyEndHom K N (Fin (m + 1)))]
    rw [extendMvPoly_polyEndHom_one_tmul K G ξ hG, map_mul (substPartial K ξ),
      substPartial_map_C, map_mul (polyEndHom K M' (Fin (m + 1))), mul_apply_eq_comp,
      polyEndHom_map_C, extendMvPoly_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem extendMvPoly_add_left {N M' : Type*} [AddCommGroup N] [Module K N]
    [AddCommGroup M'] [Module K M'] {τ : Type*}
    (G₁ G₂ : N →ₗ[K] (MvPolynomial τ K ⊗[K] M')) (v : MvPolynomial τ K ⊗[K] N) :
    extendMvPoly K (G₁ + G₂) v = extendMvPoly K G₁ v + extendMvPoly K G₂ v := by
  induction v using TensorProduct.inductionOn with
  | tmul q n => simp [smul_add]
  | add x y hx hy => simp only [map_add, hx, hy]; abel

theorem extendMvPoly_smul_left {N M' : Type*} [AddCommGroup N] [Module K N]
    [AddCommGroup M'] [Module K M'] {τ : Type*} (c : K)
    (G : N →ₗ[K] (MvPolynomial τ K ⊗[K] M')) (v : MvPolynomial τ K ⊗[K] N) :
    extendMvPoly K (c • G) v = c • extendMvPoly K G v := by
  induction v using TensorProduct.inductionOn with
  | tmul q n => simp [smul_comm q c]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

theorem extendMvPoly_zsmul_left {N M' : Type*} [AddCommGroup N] [Module K N]
    [AddCommGroup M'] [Module K M'] {τ : Type*} (z : ℤ)
    (G : N →ₗ[K] (MvPolynomial τ K ⊗[K] M')) (v : MvPolynomial τ K ⊗[K] N) :
    extendMvPoly K (z • G) v = z • extendMvPoly K G v := by
  induction v using TensorProduct.inductionOn with
  | tmul q n => simp [smul_comm q z]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

theorem extendMvPoly_neg_left {N M' : Type*} [AddCommGroup N] [Module K N]
    [AddCommGroup M'] [Module K M'] {τ : Type*}
    (G : N →ₗ[K] (MvPolynomial τ K ⊗[K] M')) (v : MvPolynomial τ K ⊗[K] N) :
    extendMvPoly K (-G) v = -extendMvPoly K G v := by
  rw [← neg_one_smul ℤ G, extendMvPoly_zsmul_left, neg_one_smul]

omit [LieConformalAlgebra K R] [LieConformalModule K R M] in
private lemma lieBracketTailMap_update_self_left (m : ℕ) (γ : LieConformalCochain K R M m)
    (a : Fin (m + 2) → R) (r s : Fin (m + 2)) (hrs : r < s) (z : R) :
    lieBracketTailMap K R M m γ (Function.update a r z) r s hrs =
      lieBracketTailMap K R M m γ a r s hrs := by
  ext u; have h : Function.update a r z ∘ skipTwo r s hrs = a ∘ skipTwo r s hrs := by
    funext j; simp [skipTwo_ne_left r s hrs j]
  simp [lieBracketTailMap, h]

omit [LieConformalAlgebra K R] [LieConformalModule K R M] in
private lemma lieBracketTailMap_update_self_right (m : ℕ) (γ : LieConformalCochain K R M m)
    (a : Fin (m + 2) → R) (r s : Fin (m + 2)) (hrs : r < s) (z : R) :
    lieBracketTailMap K R M m γ (Function.update a s z) r s hrs =
      lieBracketTailMap K R M m γ a r s hrs := by
  ext u; have h : Function.update a s z ∘ skipTwo r s hrs = a ∘ skipTwo r s hrs := by
    funext j; simp [skipTwo_ne_right r s hrs j]
  simp [lieBracketTailMap, h]

private lemma lieCoboundaryFun_update_linear (m : ℕ) (γ : LieConformalCochain K R M m)
    (a : Fin (m + 2) → R) (t : Fin (m + 2)) (c : K) (x y : R) :
    lieCoboundaryFun K R M m γ (Function.update a t (c • x + y)) =
      c • lieCoboundaryFun K R M m γ (Function.update a t x) +
        lieCoboundaryFun K R M m γ (Function.update a t y) := by
  have hface : ∀ r : Fin (m + 2),
      lieFaceTerm K R M m γ (Function.update a t (c • x + y)) r =
        c • lieFaceTerm K R M m γ (Function.update a t x) r +
          lieFaceTerm K R M m γ (Function.update a t y) r := by
    intro r; by_cases hrt : r = t
    · subst hrt
      have hcomp : ∀ z : R, Function.update a r z ∘ r.succAbove = a ∘ r.succAbove := fun z ↦ by
        funext j; simp [Fin.succAbove_ne r j]
      simp only [lieFaceTerm, Function.update_self, hcomp, map_add, map_smul,
        evalMapAt_add_left, evalMapAt_smul_left, smul_add, smul_comm _ c]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hrt)
      have hcomp : ∀ z : R, Function.update a (r.succAbove k) z ∘ r.succAbove =
          Function.update (a ∘ r.succAbove) k z := fun z ↦
        Function.update_comp_eq_of_injective a Fin.succAbove_right_injective k z
      simp only [lieFaceTerm, Function.update_of_ne (Fin.succAbove_ne r k).symm, hcomp,
        γ.map_update_smul, γ.map_update_add, map_add, map_smul, smul_add, smul_comm _ c]
  have hbr : ∀ (r s : Fin (m + 2)) (hrs : r < s),
      lieBracketTerm K R M m γ (Function.update a t (c • x + y)) r s hrs =
        c • lieBracketTerm K R M m γ (Function.update a t x) r s hrs +
          lieBracketTerm K R M m γ (Function.update a t y) r s hrs := by
    intro r s hrs; by_cases htr : t = r
    · subst htr
      simp only [lieBracketTerm, Function.update_self, Function.update_of_ne (ne_of_lt hrs).symm,
        lieBracketTailMap_update_self_left, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_add, smul_comm _ c]
    · by_cases hts : t = s
      · subst hts
        simp only [lieBracketTerm, Function.update_self, Function.update_of_ne (Ne.symm htr),
          lieBracketTailMap_update_self_right, map_add, map_smul, smul_add, smul_comm _ c]
      · obtain ⟨k, hk⟩ := (skipTwoEquiv r s hrs).surjective ⟨t, htr, hts⟩
        have ht_eq : skipTwo r s hrs k = t := congrArg Subtype.val hk; subst ht_eq
        have hcomp : ∀ z : R, Function.update a (skipTwo r s hrs k) z ∘ skipTwo r s hrs =
            Function.update (a ∘ skipTwo r s hrs) k z := fun z ↦
          Function.update_comp_eq_of_injective a (skipTwo_injective r s hrs) k z
        have htail :
            lieBracketTailMap K R M m γ
              (Function.update a (skipTwo r s hrs k) (c • x + y)) r s hrs =
              c • lieBracketTailMap K R M m γ (Function.update a (skipTwo r s hrs k) x) r s hrs +
                lieBracketTailMap K R M m γ
                  (Function.update a (skipTwo r s hrs k) y) r s hrs := by
          ext u; simp only [lieBracketTailMap, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.add_apply, LinearMap.smul_apply, hcomp, finCons_update_succ,
            γ.map_update_add, γ.map_update_smul, map_add, map_smul]
        simp only [lieBracketTerm, Function.update_of_ne (Ne.symm htr),
          Function.update_of_ne (Ne.symm hts), htail, extendMvPoly_add_left,
          extendMvPoly_smul_left, smul_add, smul_comm _ c]
  simp only [lieCoboundaryFun, hface, hbr _ _ _, Finset.sum_add_distrib, smul_add,
    Finset.smul_sum]; abel

theorem polyEndHom_comm_extendMvPoly {N M' : Type*} [AddCommGroup N] [Module K N]
    [AddCommGroup M'] [Module K M'] [Module K[X] M'] [IsScalarTower K K[X] M'] {τ : Type*}
    (ξ : MvPolynomial τ K[X]) (G : N →ₗ[K] (MvPolynomial τ K ⊗[K] M'))
    (w : MvPolynomial τ K ⊗[K] N) :
    extendMvPoly K ((polyEndHom K M' τ ξ).comp G) w =
      polyEndHom K M' τ ξ (extendMvPoly K G w) := by
  induction w using TensorProduct.inductionOn with
  | tmul q n =>
    simp only [extendMvPoly_tmul, LinearMap.comp_apply, ← polyEndHom_map_C K M' τ q]
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma lieCoboundaryFun_partial (m : ℕ) (γ : LieConformalCochain K R M m)
    (t : Fin (m + 2)) (a : Fin (m + 2) → R) :
    lieCoboundaryFun K R M m γ (Function.update a t ((Polynomial.X : K[X]) • a t)) =
      polyEndHom K M (Fin (m + 1)) (-cochainSpectralCoord K (m + 1) t)
        (lieCoboundaryFun K R M m γ a) := by
  have hface : ∀ r : Fin (m + 2),
      lieFaceTerm K R M m γ (Function.update a t ((Polynomial.X : K[X]) • a t)) r =
        polyEndHom K M (Fin (m + 1)) (-cochainSpectralCoord K (m + 1) t)
          (lieFaceTerm K R M m γ a r) := by
    intro r; by_cases hrt : r = t
    · subst hrt
      have hcomp : Function.update a r ((Polynomial.X : K[X]) • a r) ∘ r.succAbove =
          a ∘ r.succAbove := by funext j; simp [Fin.succAbove_ne r j]
      have hlsmul :
          LieConformalModule.lsmul (K := K) (R := R) (M := M) ((Polynomial.X : K[X]) • a r) =
            -((Polynomial.X : K[X]) •
              LieConformalModule.lsmul (K := K) (R := R) (M := M) (a r)) :=
        LinearMap.ext fun w ↦
          LieConformalModule.lsmul_partial_left (K := K) (R := R) (M := M) (a r) w
      simp only [lieFaceTerm, Function.update_self, hcomp]
      rw [hlsmul, evalMapAt_neg_left]
      have hX : ∀ v : MvPolynomial (Fin (m + 1)) K ⊗[K] M,
          evalMapAt K M (Fin (m + 1)) (cochainSpectralCoord K (m + 1) r)
            ((Polynomial.X : K[X]) • LieConformalModule.lsmul (a r)) v =
            polyEndHom K M (Fin (m + 1)) (cochainSpectralCoord K (m + 1) r)
              (evalMapAt K M (Fin (m + 1)) (cochainSpectralCoord K (m + 1) r)
                (LieConformalModule.lsmul (a r)) v) := fun v ↦ by
        induction v using TensorProduct.inductionOn with
        | tmul q n =>
          simp only [evalMapAt_tmul, LinearMap.smul_apply, evalOnePolyAt_X_smul,
            ← polyEndHom_map_C K M (Fin (m + 1)) q]
          rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]
        | add x y hx hy => simp only [map_add, hx, hy]
      rw [hX, map_neg, LinearMap.neg_apply, smul_neg, map_zsmul]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hrt)
      have hcomp : Function.update a (r.succAbove k) ((Polynomial.X : K[X]) • a (r.succAbove k)) ∘
          r.succAbove =
          Function.update (a ∘ r.succAbove) k ((Polynomial.X : K[X]) • (a ∘ r.succAbove) k) :=
        Function.update_comp_eq_of_injective a Fin.succAbove_right_injective k _
      simp only [lieFaceTerm, Function.update_of_ne (Fin.succAbove_ne r k).symm, hcomp,
        γ.map_partial k, polySubst_polyEndHom]
      rw [evalMapAt_polyEndHom_of_conformal K (cochainSpectralCoord K (m + 1) r)
        (LieConformalModule.lsmul (a r)) (LieConformalModule.lsmul_partial_right (a r)),
        substPartial_polySubstAlg_cochainFaceSubst, map_zsmul]
  have hbr : ∀ (r s : Fin (m + 2)) (hrs : r < s),
      lieBracketTerm K R M m γ (Function.update a t ((Polynomial.X : K[X]) • a t)) r s hrs =
        polyEndHom K M (Fin (m + 1)) (-cochainSpectralCoord K (m + 1) t)
          (lieBracketTerm K R M m γ a r s hrs) := by
    intro r s hrs; by_cases htr : t = r
    · subst htr
      simp only [lieBracketTerm, Function.update_self, Function.update_of_ne (ne_of_lt hrs).symm,
        lieBracketTailMap_update_self_left]
      rw [LieConformalAlgebra.bracket_partial_left, map_neg, evalOnePolyAt_X_smul, map_neg,
        map_zsmul,
        extendMvPoly_polyEndHom_comm_var K _ _ (lieBracketTailMap_partial K R M m γ a t s hrs)]
      obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hrs)
      have hc : cochainSpectralCoord K (m + 1) t = MvPolynomial.X i := by
        rw [← hi, cochainSpectralCoord_castSucc]
      rw [hc, substPartial_X, ← hc, map_neg, LinearMap.neg_apply, smul_neg]
    · by_cases hts : t = s
      · subst hts
        simp only [lieBracketTerm, Function.update_self, Function.update_of_ne (Ne.symm htr),
          lieBracketTailMap_update_self_right]
        rw [LieConformalAlgebra.bracket_partial_right, evalOnePolyAt_shiftMul, map_zsmul,
          extendMvPoly_polyEndHom_comm_var K _ _ (lieBracketTailMap_partial K R M m γ a r t hrs)]
        obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hrs)
        have hsub : substPartial K
            (-(cochainSpectralCoord K (m + 1) r + cochainSpectralCoord K (m + 1) t))
            (MvPolynomial.C Polynomial.X + cochainSpectralCoord K (m + 1) r) =
            -cochainSpectralCoord K (m + 1) t := by
          rw [map_add, substPartial_C_X, ← hi, cochainSpectralCoord_castSucc, substPartial_X]; abel
        rw [hsub]
      · obtain ⟨k, hk⟩ := (skipTwoEquiv r s hrs).surjective ⟨t, htr, hts⟩
        have ht_eq : skipTwo r s hrs k = t := congrArg Subtype.val hk; subst ht_eq
        have hcomp : Function.update a (skipTwo r s hrs k)
              ((Polynomial.X : K[X]) • a (skipTwo r s hrs k)) ∘ skipTwo r s hrs =
              Function.update (a ∘ skipTwo r s hrs) k
                ((Polynomial.X : K[X]) • (a ∘ skipTwo r s hrs) k) :=
          Function.update_comp_eq_of_injective a (skipTwo_injective r s hrs) k _
        have htail :
            lieBracketTailMap K R M m γ (Function.update a (skipTwo r s hrs k)
                ((Polynomial.X : K[X]) • a (skipTwo r s hrs k))) r s hrs =
              (polyEndHom K M (Fin (m + 1))
                (-cochainSpectralCoord K (m + 1) (skipTwo r s hrs k))).comp
                (lieBracketTailMap K R M m γ a r s hrs) := by
          ext u; simp only [lieBracketTailMap, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.comp_apply, hcomp, finCons_update_succ]
          rw [show (Polynomial.X : K[X]) • (a ∘ skipTwo r s hrs) k =
              (Polynomial.X : K[X]) • (Fin.cons u (a ∘ skipTwo r s hrs) : Fin (m + 1) → R) k.succ
              from rfl, γ.map_partial k.succ, polySubst_polyEndHom,
            map_neg, polySubstAlg_cochainBracketSubst_succ]
        simp only [lieBracketTerm, Function.update_of_ne (Ne.symm htr),
          Function.update_of_ne (Ne.symm hts), htail, polyEndHom_comm_extendMvPoly, map_zsmul]
  simp only [lieCoboundaryFun, map_add, map_sum, hface, hbr _ _ _]

private def consPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun k ↦ (σ k).succ)
  invFun := Fin.cases 0 (fun k ↦ (σ.symm k).succ)
  left_inv := Fin.cases rfl (fun k ↦ by simp)
  right_inv := Fin.cases rfl (fun k ↦ by simp)

private lemma cons_comp_consPerm {α : Type*} {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : α)
    (tail : Fin m → α) :
    (Fin.cons x tail : Fin (m + 1) → α) ∘ consPerm σ = Fin.cons x (tail ∘ σ) := by
  ext i; refine Fin.cases rfl (fun _ ↦ rfl) i

private lemma sign_consPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (consPerm σ) = Equiv.Perm.sign σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : consPerm (1 : Equiv.Perm (Fin m)) = 1 := by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [h1, map_one, map_one]
  | swap_mul f x y hxy ih =>
    have hcomp : consPerm (Equiv.swap x y * f) = Equiv.swap x.succ y.succ * consPerm f := by
      ext i; refine Fin.cases ?_ ?_ i
      · simp [consPerm, Equiv.Perm.coe_mul, Equiv.swap_apply_def, (Fin.succ_ne_zero _).symm]
      · intro k; simp only [consPerm, Equiv.coe_fn_mk, Fin.cases_succ, Equiv.Perm.coe_mul,
          Function.comp_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
    rw [hcomp, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap (fun h ↦ hxy (Fin.succ_injective m h)), Equiv.Perm.sign_swap hxy, ih]

private lemma zunits_int_smul_smul {A : Type*} [AddCommGroup A] (u : ℤˣ) (z : ℤ) (x : A) :
    u • (z • x) = ((u : ℤ) * z) • x := by rw [Units.smul_def, mul_smul]

private lemma evalMapAt_polySubst_perm_eq {N : Type*}
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    {m n : ℕ} (τ : Equiv.Perm (Fin (m + 2))) (r : Fin (m + 2))
    (F : N →ₗ[K] PolynomialModule K M)
    (hF : ∀ x, F ((Polynomial.X : K[X]) • x) = shiftMul K M (F x))
    (f₁ f₂ : Fin n → MvPolynomial (Fin (m + 1)) K[X])
    (hf : ∀ k, substPartial K (MvPolynomial.C Polynomial.X + cochainSpectralCoord K (m + 1) (τ r))
      (f₂ k) =
      polySubstAlg K (cochainPermSubst K (m + 1) τ)
        (substPartial K (MvPolynomial.C Polynomial.X + cochainSpectralCoord K (m + 1) r) (f₁ k)))
    (w : MvPolynomial (Fin n) K ⊗[K] N) :
    evalMapAt K M (Fin (m + 1)) (cochainSpectralCoord K (m + 1) (τ r)) F
        (polySubst K N f₂ w) =
      polySubst K M (cochainPermSubst K (m + 1) τ)
        (evalMapAt K M (Fin (m + 1)) (cochainSpectralCoord K (m + 1) r) F
          (polySubst K N f₁ w)) := by
  have hcoord : polySubstAlg K (cochainPermSubst K (m + 1) τ)
      (cochainSpectralCoord K (m + 1) r) = cochainSpectralCoord K (m + 1) (τ r) :=
    polySubstAlg_cochainPermSubst_spectralCoord K (m + 1) τ r
  induction w using TensorProduct.inductionOn with
  | tmul q x =>
    rw [polySubst_tmul, polySubst_tmul,
      evalMapAt_polyEndHom_of_conformal K _ F hF, evalMapAt_polyEndHom_of_conformal K _ F hF,
      evalMapAt_one_tmul, evalMapAt_one_tmul, polySubst_polyEndHom, polySubst_evalOnePolyAt,
      hcoord]
    congr 2
    induction q using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C, AlgHom.commutes]
    | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X q k h => simp only [map_mul, MvPolynomial.aeval_X, h, hf]
  | add a b ha hb => simp only [map_add, ha, hb]

private lemma lieFaceTerm_perm (m : ℕ) (γ : LieConformalCochain K R M m)
    (a : Fin (m + 2) → R) (τ : Equiv.Perm (Fin (m + 2))) (r : Fin (m + 2)) :
    lieFaceTerm K R M m γ (a ∘ τ) (τ⁻¹ r) =
      Equiv.Perm.sign τ •
        polySubst K M (cochainPermSubst K (m + 1) τ⁻¹) (lieFaceTerm K R M m γ a r) := by
  have ha : (a ∘ τ) (τ⁻¹ r) = a r := by simp
  have hcomp : (a ∘ τ) ∘ (τ⁻¹ r).succAbove = (a ∘ r.succAbove) ∘ (facePerm r τ⁻¹).symm := by
    funext k
    have h1 := succAbove_facePerm r τ⁻¹ ((facePerm r τ⁻¹).symm k)
    rw [Equiv.apply_symm_apply] at h1
    have h2 := congrArg τ h1; rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h2
    exact congrArg a h2
  have hsubst_sub : ∀ k : Fin m,
      substPartial K (MvPolynomial.C Polynomial.X + cochainSpectralCoord K (m + 1) (τ⁻¹ r))
        (polySubstAlg K (cochainFaceSubst K m (τ⁻¹ r))
          (cochainPermSubst K m (facePerm r τ⁻¹) k)) =
      polySubstAlg K (cochainPermSubst K (m + 1) τ⁻¹)
        (substPartial K (MvPolynomial.C Polynomial.X + cochainSpectralCoord K (m + 1) r)
          (cochainFaceSubst K m r k)) := by
    intro k
    rw [cochainFaceSubst_apply,
      substPartial_cochainSpectralCoord_of_ne_last K m _ _
        (lt_of_lt_of_le (Fin.strictMono_succAbove r (Fin.castSucc_lt_last k)) (Fin.le_last _)).ne]
    simp only [cochainPermSubst_apply, polySubstAlg_cochainPermSubst_spectralCoord]
    have h1 := succAbove_facePerm r τ⁻¹ k.castSucc
    cases hfp : facePerm r τ⁻¹ k.castSucc using Fin.lastCases with
    | last =>
      rw [hfp] at h1; rw [polySubstAlg_cochainFaceSubst_spectralCoord_last, map_add]
      cases hr' : τ⁻¹ r using Fin.lastCases with
      | last =>
        rw [hr'] at h1
        rw [substPartial_cochainSpectralCoord_of_ne_last K m _ _
            (Fin.succAbove_ne (Fin.last (m + 1)) (Fin.last m)),
          substPartial_cochainSpectralCoord_last, ← h1]; abel
      | cast i =>
        rw [hr'] at h1
        have hlast' : (i.castSucc : Fin (m + 2)).succAbove (Fin.last m) = Fin.last (m + 1) :=
          Fin.succAbove_of_le_castSucc i.castSucc (Fin.last m)
            (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
        rw [hlast', substPartial_cochainSpectralCoord_of_ne_last K m _ _
            (Fin.castSucc_lt_last i).ne,
          substPartial_cochainSpectralCoord_last, ← h1, hlast']; abel
    | cast j =>
      rw [hfp] at h1
      rw [polySubstAlg_cochainFaceSubst_spectralCoord_castSucc,
        substPartial_cochainSpectralCoord_of_ne_last K m _ _
          (lt_of_lt_of_le
            (Fin.strictMono_succAbove (τ⁻¹ r) (Fin.castSucc_lt_last j)) (Fin.le_last _)).ne,
        h1]
  dsimp only [lieFaceTerm]
  rw [ha, hcomp, γ.map_perm (facePerm r τ⁻¹).symm]
  change (-1 : ℤ) ^ (τ⁻¹ r).val •
      evalMapAt K M (Fin (m + 1)) (cochainSpectralCoord K (m + 1) (τ⁻¹ r))
        (LieConformalModule.lsmul (a r))
        (polySubst K M (cochainFaceSubst K m (τ⁻¹ r))
          (Equiv.Perm.sign (facePerm r τ⁻¹)⁻¹ •
            polySubst K M (cochainPermSubst K m (facePerm r τ⁻¹)⁻¹⁻¹) (γ (a ∘ r.succAbove)))) = _
  rw [inv_inv, Equiv.Perm.sign_inv, Units.smul_def,
    map_zsmul (polySubst K M (cochainFaceSubst K m (τ⁻¹ r))), map_zsmul, polySubst_comp,
    evalMapAt_polySubst_perm_eq K M τ⁻¹ r (LieConformalModule.lsmul (a r))
      (LieConformalModule.lsmul_partial_right (a r)) _ _ hsubst_sub,
    ← mul_smul, sign_facePerm, Equiv.Perm.sign_inv, map_zsmul, zunits_int_smul_smul]
  congr 1
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  have hsq : ((-1 : ℤ) ^ (τ⁻¹ r).val) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc (-1 : ℤ) ^ (τ⁻¹ r).val * ((-1 : ℤ) ^ (r.val + (τ⁻¹ r).val) * (Equiv.Perm.sign τ : ℤ))
      = (Equiv.Perm.sign τ : ℤ) *
          ((-1 : ℤ) ^ r.val * ((-1 : ℤ) ^ (τ⁻¹ r).val * (-1 : ℤ) ^ (τ⁻¹ r).val)) := by
          rw [pow_add]; ring
    _ = (Equiv.Perm.sign τ : ℤ) * (-1 : ℤ) ^ r.val := by rw [← sq, hsq, mul_one]

omit [LieConformalModule K R M] in
private lemma lieBracketTerm_perm_lt (m : ℕ) (γ : LieConformalCochain K R M m)
    (a : Fin (m + 2) → R) (τ : Equiv.Perm (Fin (m + 2)))
    (r s : Fin (m + 2)) (hrs : r < s) (hτ : τ⁻¹ r < τ⁻¹ s) :
    lieBracketTerm K R M m γ (a ∘ τ) (τ⁻¹ r) (τ⁻¹ s) hτ =
      Equiv.Perm.sign τ •
        polySubst K M (cochainPermSubst K (m + 1) τ⁻¹) (lieBracketTerm K R M m γ a r s hrs) := by
  let σ : Equiv.Perm (Fin m) := (bracketTailPerm r s hrs τ⁻¹ hτ).symm
  have hcomp : (a ∘ τ) ∘ skipTwo (τ⁻¹ r) (τ⁻¹ s) hτ = (a ∘ skipTwo r s hrs) ∘ σ := by
    funext k; have h1 := skipTwo_bracketTailPerm r s hrs τ⁻¹ hτ (σ k)
    change skipTwo (τ⁻¹ r) (τ⁻¹ s) hτ (σ.symm (σ k)) = τ⁻¹ (skipTwo r s hrs (σ k)) at h1
    rw [Equiv.symm_apply_apply] at h1
    have h2 := congrArg τ h1; conv_rhs at h2 => rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    simp only [Function.comp_apply, h2]
  have hsubst : ∀ x : R,
      polySubst K M (cochainBracketSubst K m (τ⁻¹ r) (τ⁻¹ s) hτ)
          (polySubst K M (cochainPermSubst K m (consPerm σ)⁻¹)
            (γ (Fin.cons x (a ∘ skipTwo r s hrs)))) =
        polySubst K M (cochainPermSubst K (m + 1) τ⁻¹)
          (polySubst K M (cochainBracketSubst K m r s hrs)
            (γ (Fin.cons x (a ∘ skipTwo r s hrs)))) := by
    intro x; rw [polySubst_comp, polySubst_comp]; congr 2; funext k
    rw [cochainPermSubst_apply]
    cases m with
    | zero => exact Fin.elim0 k
    | succ m' =>
      refine Fin.cases ?_ ?_ k
      · have h0 : ((consPerm σ)⁻¹ (0 : Fin (m' + 1)).castSucc : Fin (m' + 2)) = 0 :=
          (consPerm σ).injective (by simp [consPerm])
        rw [h0, polySubstAlg_cochainBracketSubst_zero]
        simp only [cochainBracketSubst_zero, map_add, polySubstAlg_cochainPermSubst_spectralCoord]
      · intro j
        have hj : ((consPerm σ)⁻¹ j.succ.castSucc : Fin (m' + 2)) = (σ⁻¹ j.castSucc).succ :=
          (consPerm σ).injective (by simp [consPerm])
        rw [hj, polySubstAlg_cochainBracketSubst_succ]
        simp only [cochainBracketSubst_succ, polySubstAlg_cochainPermSubst_spectralCoord]
        have hσinv : σ⁻¹ = bracketTailPerm r s hrs τ⁻¹ hτ := Equiv.symm_symm _
        rw [hσinv, skipTwo_bracketTailPerm]
  have htail :
      lieBracketTailMap K R M m γ (a ∘ τ) (τ⁻¹ r) (τ⁻¹ s) hτ =
        (Equiv.Perm.sign σ : ℤ) •
          (polySubst K M (cochainPermSubst K (m + 1) τ⁻¹)).comp
            (lieBracketTailMap K R M m γ a r s hrs) := by
    ext x; simp only [lieBracketTailMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      LinearMap.comp_apply]
    rw [hcomp, ← cons_comp_consPerm, γ.map_perm (consPerm σ), sign_consPerm, Units.smul_def,
      map_zsmul, hsubst]
  have hperm_ext :
      polySubst K M (cochainPermSubst K (m + 1) τ⁻¹)
          (extendMvPoly K (lieBracketTailMap K R M m γ a r s hrs)
            (evalOnePolyAt K R (Fin (m + 1)) (cochainSpectralCoord K (m + 1) r)
              (LieConformalAlgebra.bracket (a r) (a s)))) =
        extendMvPoly K
            ((polySubst K M (cochainPermSubst K (m + 1) τ⁻¹)).comp
              (lieBracketTailMap K R M m γ a r s hrs))
            (evalOnePolyAt K R (Fin (m + 1)) (cochainSpectralCoord K (m + 1) (τ⁻¹ r))
              (LieConformalAlgebra.bracket (a r) (a s))) := by
    obtain ⟨ir, hir⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hrs)
    obtain ⟨iτr, hiτr⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hτ)
    generalize LieConformalAlgebra.bracket (K := K) (a r) (a s) = P
    induction P using PolynomialModule.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single d b =>
      have hr_c : cochainSpectralCoord K (m + 1) r =
          MvPolynomial.map Polynomial.C (MvPolynomial.X ir) := by
        rw [← hir, cochainSpectralCoord_castSucc, MvPolynomial.map_X]
      have hτr_c : cochainSpectralCoord K (m + 1) (τ⁻¹ r) =
          MvPolynomial.map Polynomial.C (MvPolynomial.X iτr) := by
        rw [← hiτr, cochainSpectralCoord_castSucc, MvPolynomial.map_X]
      rw [hr_c, hτr_c, evalOnePolyAt_map_C_single, evalOnePolyAt_map_C_single,
        polySubst_extendMvPoly, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        extendMvPoly_tmul, LinearMap.comp_apply, map_pow, MvPolynomial.aeval_X,
        cochainPermSubst_apply, hir, ← hiτr, cochainSpectralCoord_castSucc,
        ← MvPolynomial.map_X (Polynomial.C (R := K)) iτr, ← _root_.map_pow, polyEndHom_map_C]
  have ha_r : (a ∘ τ) (τ⁻¹ r) = a r := by simp
  have ha_s : (a ∘ τ) (τ⁻¹ s) = a s := by simp
  dsimp only [lieBracketTerm]
  rw [ha_r, ha_s, htail, extendMvPoly_zsmul_left, smul_comm ((-1 : ℤ) ^ _), ← hperm_ext,
    ← mul_smul, map_zsmul, zunits_int_smul_smul]
  have hsignσ : Equiv.Perm.sign σ =
      (-1 : ℤˣ) ^ (r.val + s.val + (τ⁻¹ r).val + (τ⁻¹ s).val) * Equiv.Perm.sign τ := by
    change Equiv.Perm.sign (bracketTailPerm r s hrs τ⁻¹ hτ)⁻¹ = _
    rw [Equiv.Perm.sign_inv, sign_bracketTailPerm, Equiv.Perm.sign_inv]
  rw [hsignσ]; congr 1; push_cast
  have hsq : ((-1 : ℤ) ^ (2 : ℕ)) ^ ((τ⁻¹ r).val + (τ⁻¹ s).val) = 1 := by norm_num
  have hexp : r.val + s.val + (τ⁻¹ r).val + (τ⁻¹ s).val + ((τ⁻¹ r).val + (τ⁻¹ s).val) =
      r.val + s.val + 2 * ((τ⁻¹ r).val + (τ⁻¹ s).val) := by ring
  rw [mul_right_comm, ← pow_add, hexp, pow_add, pow_mul, hsq, mul_one, mul_comm]

omit [LieConformalModule K R M] in
private lemma lieBracketTerm_swap (m : ℕ) (γ : LieConformalCochain K R M m)
    (a : Fin (m + 2) → R) (r s : Fin (m + 2)) (hrs : r < s) :
    lieBracketTerm K R M m γ (a ∘ Equiv.swap r s) r s hrs =
      -polySubst K M (cochainPermSubst K (m + 1) (Equiv.swap r s))
        (lieBracketTerm K R M m γ a r s hrs) := by
  have hcomp_skip : (a ∘ Equiv.swap r s) ∘ skipTwo r s hrs = a ∘ skipTwo r s hrs := by
    funext k; exact congrArg a (Equiv.swap_apply_of_ne_of_ne
      (skipTwo_ne_left r s hrs k) (skipTwo_ne_right r s hrs k))
  have htail_eq :
      lieBracketTailMap K R M m γ (a ∘ Equiv.swap r s) r s hrs =
        lieBracketTailMap K R M m γ a r s hrs := by ext x; simp [lieBracketTailMap, hcomp_skip]
  have htail_perm : ∀ x : R,
      polySubst K M (cochainPermSubst K (m + 1) (Equiv.swap r s))
          (lieBracketTailMap K R M m γ a r s hrs x) =
        lieBracketTailMap K R M m γ a r s hrs x := fun x ↦ by
    simp only [lieBracketTailMap, LinearMap.coe_mk, AddHom.coe_mk, polySubst_comp]
    congr 2; funext k; cases m with
    | zero => exact Fin.elim0 k
    | succ m' =>
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp only [cochainBracketSubst_zero, map_add, polySubstAlg_cochainPermSubst_spectralCoord,
          Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
      · simp only [cochainBracketSubst_succ, polySubstAlg_cochainPermSubst_spectralCoord,
          Equiv.swap_apply_of_ne_of_ne (skipTwo_ne_left r s hrs j.castSucc)
            (skipTwo_ne_right r s hrs j.castSucc)]
  have ha_r : (a ∘ Equiv.swap r s) r = a s := by simp
  have ha_s : (a ∘ Equiv.swap r s) s = a r := by simp
  dsimp only [lieBracketTerm]
  rw [ha_r, ha_s, htail_eq, LieConformalAlgebra.bracket_skew (a s) (a r), map_neg,
    evalOnePolyAt_substNegShift, map_neg, smul_neg, map_zsmul, ← neg_eq_iff_eq_neg, neg_neg]
  congr 1
  obtain ⟨ir, hir⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hrs)
  have hr_c : cochainSpectralCoord K (m + 1) r =
      MvPolynomial.map Polynomial.C (MvPolynomial.X ir) := by
    rw [← hir, cochainSpectralCoord_castSucc, MvPolynomial.map_X]
  generalize LieConformalAlgebra.bracket (K := K) (a r) (a s) = P
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single d b =>
    have hsub : substPartial K
        (-(cochainSpectralCoord K (m + 1) r + cochainSpectralCoord K (m + 1) s))
        (-MvPolynomial.C Polynomial.X - cochainSpectralCoord K (m + 1) r) =
        cochainSpectralCoord K (m + 1) s := by
      rw [map_sub, map_neg, substPartial_C_X, ← hir, cochainSpectralCoord_castSucc, substPartial_X]
      abel
    rw [evalOnePolyAt_single,
      extendMvPoly_polyEndHom_comm_var K _ _ (lieBracketTailMap_partial K R M m γ a r s hrs),
      extendMvPoly_tmul, one_smul, map_pow, hsub]
    conv_rhs =>
      rw [hr_c, evalOnePolyAt_map_C_single, polySubst_extendMvPoly, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, map_pow, MvPolynomial.aeval_X, cochainPermSubst_apply, hir,
        Equiv.swap_apply_left, htail_perm b]

omit [LieConformalModule K R M] in
private lemma lieBracketTerm_perm_gt (m : ℕ) (γ : LieConformalCochain K R M m)
    (a : Fin (m + 2) → R) (τ : Equiv.Perm (Fin (m + 2)))
    (r s : Fin (m + 2)) (hrs : r < s) (hτ : τ⁻¹ s < τ⁻¹ r) :
    lieBracketTerm K R M m γ (a ∘ τ) (τ⁻¹ s) (τ⁻¹ r) hτ =
      Equiv.Perm.sign τ •
        polySubst K M (cochainPermSubst K (m + 1) τ⁻¹) (lieBracketTerm K R M m γ a r s hrs) := by
  let τ' : Equiv.Perm (Fin (m + 2)) := Equiv.swap r s * τ
  have hτ'_r : τ'⁻¹ r = τ⁻¹ s := by simp [τ', mul_inv_rev]
  have hτ'_s : τ'⁻¹ s = τ⁻¹ r := by simp [τ', mul_inv_rev]
  have hlt := lieBracketTerm_perm_lt K R M m γ (a ∘ Equiv.swap r s) τ' r s hrs
    (by rw [hτ'_r, hτ'_s]; exact hτ)
  have hcomp_a : (a ∘ Equiv.swap r s) ∘ τ' = a ∘ τ := by
    funext k; simp [τ', Equiv.Perm.coe_mul]
  rw [hcomp_a] at hlt; simp only [hτ'_r, hτ'_s] at hlt
  rw [hlt, lieBracketTerm_swap K R M m γ a r s hrs, map_neg, smul_neg, Units.smul_def,
    polySubst_cochainPermSubst_mul]
  have hmul : τ'⁻¹ * Equiv.swap r s = τ⁻¹ := by simp [τ', mul_inv_rev, mul_assoc]
  rw [hmul, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (ne_of_lt hrs), Units.val_mul,
    Units.val_neg, Units.val_one, neg_mul, one_mul, neg_smul, neg_neg, ← Units.smul_def]

private lemma lieCoboundaryFun_perm (m : ℕ) (γ : LieConformalCochain K R M m)
    (τ : Equiv.Perm (Fin (m + 2))) (a : Fin (m + 2) → R) :
    lieCoboundaryFun K R M m γ (a ∘ τ) =
      Equiv.Perm.sign τ •
        polySubst K M (cochainPermSubst K (m + 1) τ⁻¹) (lieCoboundaryFun K R M m γ a) := by
  let S := {p : Fin (m + 2) × Fin (m + 2) // p.1 < p.2}
  let e : S ≃ S :=
    { toFun := fun ⟨⟨r, s⟩, hrs⟩ ↦
        if h : τ⁻¹ r < τ⁻¹ s then ⟨(τ⁻¹ r, τ⁻¹ s), h⟩
        else ⟨(τ⁻¹ s, τ⁻¹ r), lt_of_le_of_ne (not_lt.mp h) (fun h' ↦
          (ne_of_lt hrs).symm (τ⁻¹.injective h'))⟩
      invFun := fun ⟨⟨u, v⟩, huv⟩ ↦
        if h : τ u < τ v then ⟨(τ u, τ v), h⟩
        else ⟨(τ v, τ u), lt_of_le_of_ne (not_lt.mp h) (fun h' ↦
          (ne_of_lt huv).symm (τ.injective h'))⟩
      left_inv := fun ⟨⟨r, s⟩, hrs⟩ ↦ by dsimp only; split_ifs <;> simp [hrs, not_lt_of_gt hrs]
      right_inv := fun ⟨⟨u, v⟩, huv⟩ ↦ by dsimp only; split_ifs <;> simp [huv, not_lt_of_gt huv] }
  have hface_sum :
      (∑ r : Fin (m + 2), lieFaceTerm K R M m γ (a ∘ τ) r) =
        Equiv.Perm.sign τ • polySubst K M (cochainPermSubst K (m + 1) τ⁻¹)
          (∑ r : Fin (m + 2), lieFaceTerm K R M m γ a r) := by
    rw [← Equiv.sum_comp τ⁻¹ (fun r ↦ lieFaceTerm K R M m γ (a ∘ τ) r)]
    simp only [lieFaceTerm_perm, map_sum, Finset.smul_sum]
  have hbr_sum :
      (∑ p : S, lieBracketTerm K R M m γ (a ∘ τ) p.1.1 p.1.2 p.2) =
        Equiv.Perm.sign τ • polySubst K M (cochainPermSubst K (m + 1) τ⁻¹)
          (∑ p : S, lieBracketTerm K R M m γ a p.1.1 p.1.2 p.2) := by
    rw [← Equiv.sum_comp e (fun p : S ↦ lieBracketTerm K R M m γ (a ∘ τ) p.1.1 p.1.2 p.2),
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ⟨⟨r, s⟩, hrs⟩ _ ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]; split_ifs with hτ
    · exact lieBracketTerm_perm_lt K R M m γ a τ r s hrs hτ
    · exact lieBracketTerm_perm_gt K R M m γ a τ r s hrs
        (lt_of_le_of_ne (not_lt.mp hτ) (fun h ↦ (ne_of_lt hrs).symm (τ⁻¹.injective h)))
  rw [lieCoboundaryFun, hface_sum, hbr_sum, lieCoboundaryFun, map_add, smul_add]

/-- The Lie conformal coboundary operator
$d_n : C^n_{\mathrm{Lie}}(R, M) \to C^{n+1}_{\mathrm{Lie}}(R, M)$ (`main.tex:220-228`). -/
@[expose] def lieCoboundary (m : ℕ) (γ : LieConformalCochain K R M m) :
    LieConformalCochain K R M (m + 1) where
  toMultilinearMap :=
    { toFun := lieCoboundaryFun K R M m γ
      map_update_add' := fun {instDec} a t x y ↦ by
        obtain rfl : instDec = instDecidableEqFin (m + 2) := Subsingleton.elim _ _
        have h := lieCoboundaryFun_update_linear K R M m γ a t 1 x y
        simp only [one_smul] at h; exact h
      map_update_smul' := fun {instDec} a t c x ↦ by
        obtain rfl : instDec = instDecidableEqFin (m + 2) := Subsingleton.elim _ _
        have h := lieCoboundaryFun_update_linear K R M m γ a t c x 0
        have h0 : lieCoboundaryFun K R M m γ (Function.update a t 0) = 0 := by
          have h0' := lieCoboundaryFun_update_linear K R M m γ a t (-1) x x
          simp only [neg_one_smul, neg_add_cancel] at h0'; exact h0'
        rw [add_zero, h0, add_zero] at h; exact h }
  map_partial_castSucc' i a := by
    dsimp only [MultilinearMap.coe_mk]
    rw [lieCoboundaryFun_partial, cochainSpectralCoord_castSucc]
  map_partial_last' a := by
    dsimp only [MultilinearMap.coe_mk]
    rw [lieCoboundaryFun_partial, cochainSpectralCoord_last]; congr 2; abel
  map_swap_castSucc' i j hij a := by
    dsimp only [MultilinearMap.coe_mk]
    rw [lieCoboundaryFun_perm, Equiv.swap_inv,
      Equiv.Perm.sign_swap (fun h ↦ hij (Fin.castSucc_injective (m + 1) h)),
      Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]
  map_swap_last' i a := by
    dsimp only [MultilinearMap.coe_mk]
    rw [lieCoboundaryFun_perm, Equiv.swap_inv,
      Equiv.Perm.sign_swap (Fin.castSucc_lt_last i).ne,
      Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]

@[simp]
theorem lieCoboundary_apply (m : ℕ) (γ : LieConformalCochain K R M m) (a : Fin (m + 2) → R) :
    lieCoboundary K R M m γ a = lieCoboundaryFun K R M m γ a := rfl

private lemma lieCoboundaryFun_cochain_linear (m : ℕ) (c : K)
    (γ₁ γ₂ : LieConformalCochain K R M m) (a : Fin (m + 2) → R) :
    lieCoboundaryFun K R M m (c • γ₁ + γ₂) a =
      c • lieCoboundaryFun K R M m γ₁ a + lieCoboundaryFun K R M m γ₂ a := by
  have hface : ∀ r : Fin (m + 2),
      lieFaceTerm K R M m (c • γ₁ + γ₂) a r =
        c • lieFaceTerm K R M m γ₁ a r + lieFaceTerm K R M m γ₂ a r := fun r ↦ by
    simp only [lieFaceTerm, LieConformalCochain.add_apply, LieConformalCochain.smul_apply,
      map_add, map_smul, smul_add, smul_comm _ c]
  have hbr : ∀ p : {p : Fin (m + 2) × Fin (m + 2) // p.1 < p.2},
      lieBracketTerm K R M m (c • γ₁ + γ₂) a p.1.1 p.1.2 p.2 =
        c • lieBracketTerm K R M m γ₁ a p.1.1 p.1.2 p.2 +
          lieBracketTerm K R M m γ₂ a p.1.1 p.1.2 p.2 := fun ⟨⟨r, s⟩, hrs⟩ ↦ by
    have htail :
        lieBracketTailMap K R M m (c • γ₁ + γ₂) a r s hrs =
          c • lieBracketTailMap K R M m γ₁ a r s hrs +
            lieBracketTailMap K R M m γ₂ a r s hrs := LinearMap.ext fun x ↦ by
      simp only [lieBracketTailMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        LinearMap.smul_apply, LieConformalCochain.add_apply, LieConformalCochain.smul_apply,
        map_add, map_smul]
    simp only [lieBracketTerm, htail, extendMvPoly_add_left, extendMvPoly_smul_left,
      smul_add, smul_comm _ c]
  simp only [lieCoboundaryFun, hface, hbr, Finset.sum_add_distrib, smul_add,
    Finset.smul_sum]; abel

/-- The coboundary operator $d_{m+1} : C^{m+1}_{\mathrm{Lie}}(R, M) \to
C^{m+2}_{\mathrm{Lie}}(R, M)$ as a $K$-linear map. -/
@[expose] def lieCoboundaryLinearMap (m : ℕ) :
    LieConformalCochain K R M m →ₗ[K] LieConformalCochain K R M (m + 1) where
  toFun := lieCoboundary K R M m
  map_add' γ₁ γ₂ := LieConformalCochain.ext fun a ↦ by
    simp only [lieCoboundary_apply, LieConformalCochain.add_apply]
    have h := lieCoboundaryFun_cochain_linear K R M m 1 γ₁ γ₂ a
    simp only [one_smul] at h; exact h
  map_smul' c γ := LieConformalCochain.ext fun a ↦ by
    simp only [RingHom.id_apply, lieCoboundary_apply, LieConformalCochain.smul_apply]
    have h := lieCoboundaryFun_cochain_linear K R M m c γ 0 a
    have h0 : lieCoboundaryFun K R M m 0 a = 0 := by
      have h0' := lieCoboundaryFun_cochain_linear K R M m (-1) γ γ a
      simp only [neg_one_smul, neg_add_cancel] at h0'; exact h0'
    rw [add_zero, h0, add_zero] at h; exact h

@[simp]
theorem lieCoboundaryLinearMap_apply (m : ℕ) (γ : LieConformalCochain K R M m)
    (a : Fin (m + 2) → R) :
    lieCoboundaryLinearMap K R M m γ a = lieCoboundary K R M m γ a := rfl

end CoboundaryDefs

theorem sum_fin2_lt {A : Type*} [AddCommMonoid A]
    (f : {p : Fin 2 × Fin 2 // p.1 < p.2} → A) :
    (∑ p : {p : Fin 2 × Fin 2 // p.1 < p.2}, f p) = f ⟨(0, 1), by decide⟩ := by
  let p0 : {p : Fin 2 × Fin 2 // p.1 < p.2} := ⟨(0, 1), by decide⟩
  have huniv : (Finset.univ : Finset {p : Fin 2 × Fin 2 // p.1 < p.2}) = {p0} := by
    ext ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;> simp [p0] at hij ⊢
  rw [huniv, Finset.sum_singleton]

section Cohomology

variable (K R M : Type*) [CommRing K]
  [AddCommGroup R] [Module K R] [Module K[X] R] [IsScalarTower K K[X] R]
  [LieConformalAlgebra K R]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
  [LieConformalModule K R M]

/-- The $K$-submodule $Z^0_{\mathrm{Lie}}(R, M) = \ker(d_0) \subseteq C^0_{\mathrm{Lie}}(R, M)$
of invariant degree-$0$ cochains (`main.tex:232`). -/
def LieConformalCocycleZero : Submodule K (LieConformalZeroCochain K M) :=
  LinearMap.ker (lieCoboundaryZero K R M)

@[simp]
theorem mem_lieConformalCocycleZero_iff (q : LieConformalZeroCochain K M) :
    q ∈ LieConformalCocycleZero K R M ↔ lieCoboundaryZero K R M q = 0 :=
  Iff.rfl

/-- The degree-$0$ Lie conformal cohomology $H^0_{\mathrm{Lie}}(R, M) = Z^0_{\mathrm{Lie}}(R, M)$.
-/
abbrev LieConformalCohomologyZero := LieConformalCocycleZero K R M

/-- The $K$-submodule $Z^{m+1}_{\mathrm{Lie}}(R, M) = \ker(d_{m+1}) \subseteq
C^{m+1}_{\mathrm{Lie}}(R, M)$ of Lie conformal $(m + 1)$-cocycles (`main.tex:232`). -/
def LieConformalCocycle (m : ℕ) : Submodule K (LieConformalCochain K R M m) :=
  LinearMap.ker (lieCoboundaryLinearMap K R M m)

@[simp]
theorem mem_lieConformalCocycle_iff (m : ℕ) (γ : LieConformalCochain K R M m) :
    γ ∈ LieConformalCocycle K R M m ↔ lieCoboundary K R M m γ = 0 :=
  Iff.rfl

/-- The $K$-submodule $B^1_{\mathrm{Lie}}(R, M) = \mathrm{im}(d_0) \subseteq
C^1_{\mathrm{Lie}}(R, M)$ of degree-$1$ Lie conformal coboundaries (`main.tex:232`). -/
def LieConformalCoboundaryOne : Submodule K (LieConformalCochain K R M 0) :=
  LinearMap.range (lieCoboundaryZero K R M)

@[simp]
theorem mem_lieConformalCoboundaryOne_iff (γ : LieConformalCochain K R M 0) :
    γ ∈ LieConformalCoboundaryOne K R M ↔
      ∃ q : LieConformalZeroCochain K M, lieCoboundaryZero K R M q = γ :=
  Iff.rfl

/-- The first Lie conformal cohomology $H^1_{\mathrm{Lie}}(R, M) =
Z^1_{\mathrm{Lie}}(R, M) / B^1_{\mathrm{Lie}}(R, M)$ (`main.tex:232`). -/
abbrev LieConformalCohomologyOne :=
  (LieConformalCocycle K R M 0) ⧸
    (LieConformalCoboundaryOne K R M).comap (LieConformalCocycle K R M 0).subtype

/-- The $K$-submodule $B^{m+2}_{\mathrm{Lie}}(R, M) = \mathrm{im}(d_{m+1}) \subseteq
C^{m+2}_{\mathrm{Lie}}(R, M)$ of Lie conformal $(m + 2)$-coboundaries (`main.tex:232`). -/
def LieConformalCoboundary (m : ℕ) : Submodule K (LieConformalCochain K R M (m + 1)) :=
  LinearMap.range (lieCoboundaryLinearMap K R M m)

@[simp]
theorem mem_lieConformalCoboundary_iff (m : ℕ) (γ : LieConformalCochain K R M (m + 1)) :
    γ ∈ LieConformalCoboundary K R M m ↔
      ∃ γ₀ : LieConformalCochain K R M m, lieCoboundaryLinearMap K R M m γ₀ = γ :=
  Iff.rfl

/-- The $(m + 2)$-nd Lie conformal cohomology $H^{m+2}_{\mathrm{Lie}}(R, M) =
Z^{m+2}_{\mathrm{Lie}}(R, M) / B^{m+2}_{\mathrm{Lie}}(R, M)$ (`main.tex:232`). -/
abbrev LieConformalCohomology (m : ℕ) :=
  (LieConformalCocycle K R M (m + 1)) ⧸
    (LieConformalCoboundary K R M m).comap (LieConformalCocycle K R M (m + 1)).subtype

/-- A $K[\partial]$-linear map $d : R \to M$ is a conformal derivation if
$d([a_\lambda b]) = a_\lambda(d b) - b_{-\partial-\lambda}(d a)$ (`main.tex:232`). -/
def IsConformalDerivation (d : R →ₗ[K[X]] M) : Prop :=
  ∀ a b : R,
    PolynomialModule.map K (d.restrictScalars K) (LieConformalAlgebra.bracket a b) =
      LieConformalModule.lsmul a (d b) - substNegShift K M (LieConformalModule.lsmul b (d a))

theorem isConformalDerivation_iff (d : R →ₗ[K[X]] M) :
    IsConformalDerivation K R M d ↔
      ∀ a b : R,
        PolynomialModule.map K (d.restrictScalars K) (LieConformalAlgebra.bracket a b) =
          LieConformalModule.lsmul a (d b) -
            substNegShift K M (LieConformalModule.lsmul b (d a)) :=
  Iff.rfl

/-- A degree-$1$ cochain $\gamma \in C^1_{\mathrm{Lie}}(R, M)$ is a $1$-cocycle if and only if
the corresponding $K[\partial]$-linear map is a conformal derivation (`main.tex:232`). -/
theorem lieCocycleOne_iff_isConformalDerivation (γ : LieConformalCochain K R M 0) :
    γ ∈ LieConformalCocycle K R M 0 ↔
      IsConformalDerivation K R M (lieCochainOneEquiv K R M γ) := by
  let d := lieCochainOneEquiv K R M γ
  have hγ : ∀ r : Fin 1 → R, γ r = 1 ⊗ₜ[K] d (r 0) := fun r ↦ by
    have h := congrFun (congrArg DFunLike.coe ((lieCochainOneEquiv K R M).symm_apply_apply γ)) r
    rw [lieCochainOneEquiv_symm_apply] at h; exact h.symm
  have hval : ∀ a b : R,
      lieCoboundary K R M 0 γ ![a, b] =
        evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0)
          (LieConformalModule.lsmul a (d b) -
            substNegShift K M (LieConformalModule.lsmul b (d a)) -
            PolynomialModule.map K (d.restrictScalars K) (LieConformalAlgebra.bracket a b)) := by
    intro a b
    rw [lieCoboundary_apply, lieCoboundaryFun, Fin.sum_univ_two]
    have hc0 : cochainSpectralCoord K (0 + 1) 0 = MvPolynomial.X 0 :=
      cochainSpectralCoord_castSucc K 1 (0 : Fin 1)
    have hc1 : cochainSpectralCoord K (0 + 1) 1 =
        -MvPolynomial.C Polynomial.X - MvPolynomial.X 0 := by
      change cochainSpectralCoord K 1 (Fin.last 1) = _
      rw [cochainSpectralCoord_last, Fin.sum_univ_one]
    have hf0 : lieFaceTerm K R M 0 γ ![a, b] 0 =
        evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0) (LieConformalModule.lsmul a (d b)) := by
      have hs0 : (![a, b] ∘ (0 : Fin 2).succAbove) 0 = b := rfl
      rw [lieFaceTerm, Fin.val_zero, pow_zero, one_smul, hc0, hγ, hs0, polySubst_tmul, map_one,
        map_one, one_apply_eq_self, evalMapAt_one_tmul, Matrix.cons_val_zero]
    have hf1 : lieFaceTerm K R M 0 γ ![a, b] 1 =
        -evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0)
          (substNegShift K M (LieConformalModule.lsmul b (d a))) := by
      have hs1 : (![a, b] ∘ (1 : Fin 2).succAbove) 0 = a := rfl
      rw [lieFaceTerm, Fin.val_one, pow_one, neg_smul, one_smul, hc1, hγ, hs1, polySubst_tmul,
        map_one, map_one, one_apply_eq_self, evalMapAt_one_tmul, evalOnePolyAt_substNegShift,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hbr :
        (∑ p : {p : Fin 2 × Fin 2 // p.1 < p.2},
            lieBracketTerm K R M 0 γ ![a, b] p.1.1 p.1.2 p.2) =
          -evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0)
            (PolynomialModule.map K (d.restrictScalars K)
              (LieConformalAlgebra.bracket a b)) := by
      rw [sum_fin2_lt]; dsimp only [lieBracketTerm]
      simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one, neg_smul, one_smul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hc0]
      congr 1
      have hxt : ∀ x : R,
          lieBracketTailMap K R M 0 γ ![a, b] 0 1 (by decide) x = 1 ⊗ₜ[K] d x := fun x ↦ by
        simp only [lieBracketTailMap, LinearMap.coe_mk, AddHom.coe_mk, hγ, Fin.cons_zero]
        rw [polySubst_tmul, map_one, map_one, one_apply_eq_self]
      have hlt : ∀ w : MvPolynomial (Fin 1) K ⊗[K] R,
          extendMvPoly K (lieBracketTailMap K R M 0 γ ![a, b] 0 1 (by decide)) w =
            LinearMap.lTensor (MvPolynomial (Fin 1) K) (d.restrictScalars K) w := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul q x =>
          simp only [extendMvPoly_tmul, hxt, LinearMap.lTensor_tmul, LinearMap.coe_restrictScalars,
            smul_tmul', smul_eq_mul, mul_one]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      rw [hlt, evalOnePolyAt_map]
    rw [hf0, hf1, hbr, map_sub, map_sub]; abel
  constructor
  · intro h a b
    have h0 := congrFun (congrArg DFunLike.coe (mem_lieConformalCocycle_iff K R M 0 γ |>.mp h))
      ![a, b]
    rw [LieConformalCochain.zero_apply, hval] at h0
    rw [← (evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0)).map_zero] at h0
    exact (sub_eq_zero.mp (evalOnePolyAt_X_injective K M (Fin 1) (0 : Fin 1) h0)).symm
  · intro hd
    rw [mem_lieConformalCocycle_iff]
    apply LieConformalCochain.ext; intro r
    have hr : r = ![r 0, r 1] := by ext i; fin_cases i <;> rfl
    rw [hr, LieConformalCochain.zero_apply, hval, hd (r 0) (r 1), sub_self, map_zero]

end Cohomology

end Papers.arxiv_2210_00466
