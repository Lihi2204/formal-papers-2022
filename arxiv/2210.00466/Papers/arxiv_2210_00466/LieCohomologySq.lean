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

public import Papers.arxiv_2210_00466.LieCohomologyComplex

/-!
# The Lie Conformal Complex Property $d^2 = 0$ (Part 1)

This module proves the degree-$0$ case and the face-face and face-bracket/bracket-face
cancellation lemmas for Lemma 2.4 of Zhao and Hou (*The cohomology of left-symmetric conformal
algebra and its applications*, `arXiv:2210.00466`, `main.tex:229-231`):

- `lieCoboundary_comp_lieCoboundaryZero`: $d_1 \circ d_0 = 0$.
- `coboundary_sq_part1`: cancellation of face-face terms with slot-$0$ bracket-face terms.
- `coboundary_sq_part2`: cancellation of face-bracket terms with higher bracket-face terms.

The bracket-bracket cancellation (`coboundary_sq_part3`) and full degree-$(m+1)$ complex
property (`lieCoboundary_comp_lieCoboundary`) are completed in `LieCohomologySqPart2`.
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section ComplexLemma

variable (K R M : Type*) [CommRing K]
  [AddCommGroup R] [Module K R] [Module K[X] R] [IsScalarTower K K[X] R]
  [LieConformalAlgebra K R]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
  [LieConformalModule K R M]

private lemma lsmul_bracket_at {σ : Type*} (p q q' : MvPolynomial σ K[X])
    (hp1 : substPartial K (MvPolynomial.C Polynomial.X + q) p = p)
    (hp2 : substPartial K (-(p + q)) p = p)
    (hq : substPartial K (MvPolynomial.C Polynomial.X + p) q' = q)
    (a b : R) (v : M) :
    evalMapAt K M σ p (LieConformalModule.lsmul a)
        (evalOnePolyAt K M σ q' (LieConformalModule.lsmul b v)) -
      evalMapAt K M σ q (LieConformalModule.lsmul b)
        (evalOnePolyAt K M σ p (LieConformalModule.lsmul a v)) =
      evalMapAt K M σ (p + q) (LieConformalModule.lsmul.flip v)
        (evalOnePolyAt K R σ p (LieConformalAlgebra.bracket a b)) := by
  let g : Fin 2 → MvPolynomial σ K[X] := ![p, q]
  have h0 : polySubstAlg K g (MvPolynomial.X 0) = p := by simp [g]
  have h1 : polySubstAlg K g (MvPolynomial.X 1) = q := by simp [g]
  have h01 : polySubstAlg K g (MvPolynomial.X 0 + MvPolynomial.X 1) = p + q := by
    rw [map_add, h0, h1]
  have hid := congrArg (polySubst K M g) (LieConformalModule.lsmul_bracket (K := K) a b v)
  rw [map_sub] at hid
  rw [polySubst_evalMapAt_evalOnePolyAt_conformal_eq K g (MvPolynomial.X 0) (MvPolynomial.X 1) p q'
      _ (LieConformalModule.lsmul_partial_right a) h0 (by simpa [h0, h1] using hq.symm)] at hid
  rw [polySubst_evalMapAt_evalOnePolyAt_conformal_eq K g (MvPolynomial.X 1) (MvPolynomial.X 0) q p
      _ (LieConformalModule.lsmul_partial_right b) h1 (by simpa [h0, h1] using hp1.symm)] at hid
  have hflip : ∀ u : R,
      (LieConformalModule.lsmul (K := K) (R := R) (M := M)).flip v ((Polynomial.X : K[X]) • u) =
        -((Polynomial.X : K[X]) •
          (LieConformalModule.lsmul (K := K) (R := R) (M := M)).flip v u) :=
    fun u ↦ by simp [LieConformalModule.lsmul_partial_left]
  rw [polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K g (MvPolynomial.X 0 + MvPolynomial.X 1)
      (MvPolynomial.X 0) (p + q) p _ hflip h01
      (by simpa [h0] using hp2.symm)] at hid
  exact hid

private lemma one_tmul_evalPolyEnd_neg_partial {σ : Type*} (P : PolynomialModule K M) :
    (1 : MvPolynomial σ K) ⊗ₜ[K] evalPolyEnd (-partialEnd K M) LinearMap.id P =
      evalOnePolyAt K M σ (-MvPolynomial.C Polynomial.X) P := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  | single d m =>
    rw [evalPolyEnd_single, LinearMap.id_coe, id_eq, evalOnePolyAt_single]
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.neg_apply, partialEnd_apply, tmul_neg,
        ← polyEndHom_C_tmul K M σ Polynomial.X 1, ih,
        ← mul_apply_eq_comp, ← map_mul, ← LinearMap.neg_apply, ← map_neg, pow_succ', neg_mul]

private def evalMapAtLeft {N M' M'' : Type*} [AddCommGroup N] [Module K N]
    [AddCommGroup M'] [Module K M']
    [AddCommGroup M''] [Module K M''] [Module K[X] M''] [IsScalarTower K K[X] M'']
    {σ : Type*} (ξ : MvPolynomial σ K[X])
    (B : N →ₗ[K] M' →ₗ[K] PolynomialModule K M'')
    (w : MvPolynomial σ K ⊗[K] M') : N →ₗ[K] (MvPolynomial σ K ⊗[K] M'') where
  toFun x := evalMapAt K M'' σ ξ (B x) w
  map_add' x y := by rw [map_add, evalMapAt_add_left]
  map_smul' c x := by rw [map_smul, evalMapAt_smul_left, RingHom.id_apply]

omit [LieConformalAlgebra K R] [LieConformalModule K R M] in
private lemma extendMvPoly_evalMapAt_flip {σ : Type*} (ξ η : MvPolynomial σ K[X])
    (hη : substPartial K (-ξ) η = η)
    (B : R →ₗ[K] M →ₗ[K] PolynomialModule K M)
    (hB : ∀ (u : R) (v : M),
      B.flip v ((Polynomial.X : K[X]) • u) = -((Polynomial.X : K[X]) • B.flip v u))
    (w : MvPolynomial σ K ⊗[K] M) (P : PolynomialModule K R) :
    extendMvPoly K (evalMapAtLeft K ξ B w) (evalOnePolyAt K R σ η P) =
      extendMvPoly K (evalMapAtLeft K ξ B.flip (evalOnePolyAt K R σ η P)) w := by
  induction w using TensorProduct.inductionOn with
  | tmul q v =>
    let G : R →ₗ[K] (MvPolynomial σ K ⊗[K] M) :=
      { toFun := fun x ↦ q • evalOnePolyAt K M σ ξ (B x v)
        map_add' := fun x y ↦ by simp only [LinearMap.add_apply, map_add, smul_add]
        map_smul' := fun c x ↦ by
          simp only [LinearMap.smul_apply, map_smul, smul_comm q c, RingHom.id_apply] }
    have hG : ∀ x, G ((Polynomial.X : K[X]) • x) = polyEndHom K M σ (-ξ) (G x) := fun x ↦ by
      have h1 : B ((Polynomial.X : K[X]) • x) v = B.flip v ((Polynomial.X : K[X]) • x) := rfl
      change q • evalOnePolyAt K M σ ξ (B ((Polynomial.X : K[X]) • x) v) =
        polyEndHom K M σ (-ξ) (q • evalOnePolyAt K M σ ξ (B x v))
      rw [h1, hB x v, map_neg, evalOnePolyAt_X_smul, map_neg, smul_neg]
      conv_lhs =>
        rw [← polyEndHom_map_C K M σ q, ← mul_apply_eq_comp, ← map_mul, mul_comm,
          map_mul, mul_apply_eq_comp, polyEndHom_map_C]
      rfl
    have hG_eq : evalMapAtLeft K ξ B (q ⊗ₜ[K] v) = G :=
      LinearMap.ext fun x ↦ evalMapAt_tmul K M σ ξ (B x) q v
    rw [hG_eq, extendMvPoly_tmul]
    dsimp only [evalMapAtLeft, LinearMap.coe_mk, AddHom.coe_mk]
    induction P using PolynomialModule.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | single d u =>
      rw [evalOnePolyAt_single, extendMvPoly_polyEndHom_one_tmul K G (-ξ) hG,
        evalMapAt_polyEndHom_of_anticonformal K ξ (B.flip v) (fun z ↦ hB z v),
        evalMapAt_one_tmul, map_pow (substPartial K (-ξ)), hη]
      change polyEndHom K M σ (η ^ d) (q • evalOnePolyAt K M σ ξ (B u v)) =
        q • polyEndHom K M σ (η ^ d) (evalOnePolyAt K M σ ξ (B.flip v u))
      rw [← polyEndHom_map_C K M σ q, ← mul_apply_eq_comp, ← map_mul, mul_comm,
        map_mul, mul_apply_eq_comp, polyEndHom_map_C]
      rfl
  | add u v hu hv =>
    have heq : evalMapAtLeft K ξ B (u + v) =
        evalMapAtLeft K ξ B u + evalMapAtLeft K ξ B v :=
      LinearMap.ext fun x ↦ map_add (evalMapAt K M σ ξ (B x)) u v
    rw [heq, extendMvPoly_add_left, map_add, hu, hv]

private lemma evalMapAt_extendMvPoly_X_comm {N : Type*} [AddCommGroup N] [Module K N]
    [Module K[X] N] [IsScalarTower K K[X] N]
    {σ : Type*} (ξ : MvPolynomial σ K[X]) (i : σ)
    (F : M →ₗ[K] PolynomialModule K M)
    (hF : ∀ v, F ((Polynomial.X : K[X]) • v) = shiftMul K M (F v))
    (G : N →ₗ[K] (MvPolynomial σ K ⊗[K] M)) (P : PolynomialModule K N) :
    evalMapAt K M σ ξ F (extendMvPoly K G (evalOnePolyAt K N σ (MvPolynomial.X i) P)) =
      extendMvPoly K ((evalMapAt K M σ ξ F).comp G)
        (evalOnePolyAt K N σ (MvPolynomial.X i) P) := by
  have hX : (MvPolynomial.X i : MvPolynomial σ K[X]) =
      MvPolynomial.map Polynomial.C (MvPolynomial.X i) := by simp
  rw [hX]
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single d u =>
    rw [evalOnePolyAt_map_C_single, extendMvPoly_tmul,
      ← polyEndHom_map_C K M σ (MvPolynomial.X i ^ d),
      evalMapAt_polyEndHom_of_conformal K ξ F hF,
      substPartial_map_C, polyEndHom_map_C, extendMvPoly_tmul]
    rfl

omit [LieConformalModule K R M] in
/-- Conformal Jacobi identity transported along an evaluation map `H` satisfying
`H (∂ x) = ξ • H x` for `ξ = -(X i₀ + X i₁ + μ₂)`. -/
theorem conformal_jacobi_at {σ : Type*} (H : R →ₗ[K] (MvPolynomial σ K ⊗[K] M))
    (ξ : MvPolynomial σ K[X])
    (hH : ∀ x, H ((Polynomial.X : K[X]) • x) = polyEndHom K M σ ξ (H x))
    (i₀ i₁ : σ) (μ₂ : MvPolynomial σ K[X])
    (hξ : ξ = -(MvPolynomial.X i₀ + MvPolynomial.X i₁ + μ₂))
    (a₀ a₁ a₂ : R) :
    let μ₀ : MvPolynomial σ K[X] := MvPolynomial.X i₀
    let μ₁ : MvPolynomial σ K[X] := MvPolynomial.X i₁
    let brTerm (ν μ : MvPolynomial σ K[X]) (x y z : R) : MvPolynomial σ K ⊗[K] M :=
      extendMvPoly K
        ((evalPolyEnd (polyEndHom K M σ ν) H).comp (LieConformalAlgebra.bracket.flip z))
        (evalOnePolyAt K R σ μ (LieConformalAlgebra.bracket x y))
    brTerm (μ₀ + μ₁) μ₀ a₀ a₁ a₂ - brTerm (μ₀ + μ₂) μ₀ a₀ a₂ a₁ +
      brTerm (μ₁ + μ₂) μ₁ a₁ a₂ a₀ = 0 := by
  intro μ₀ μ₁ brTerm
  have hskew : ∀ (i : σ) (ν' : MvPolynomial σ K[X])
      (hν' : -ξ - MvPolynomial.X i = ν') (b : R) (W : MvPolynomial σ K ⊗[K] R),
      extendMvPoly K H (evalMapAt K R σ (MvPolynomial.X i) (LieConformalAlgebra.bracket b) W) =
        -extendMvPoly K
          ((evalPolyEnd (polyEndHom K M σ ν') H).comp (LieConformalAlgebra.bracket.flip b)) W := by
    intro i ν' hν' b W
    induction W using TensorProduct.inductionOn with
    | tmul q c =>
      rw [evalMapAt_tmul, extendMvPoly_smul, extendMvPoly_tmul, LinearMap.comp_apply,
        LinearMap.flip_apply, LieConformalAlgebra.bracket_skew b c, map_neg,
        evalOnePolyAt_substNegShift, map_neg, smul_neg]
      congr 2
      rw [extendMvPoly_evalOnePolyAt K H ξ hH, map_sub, map_neg, substPartial_C_X, substPartial_X,
        hν']
    | add x y hx hy => simp only [map_add, hx, hy, neg_add]
  have hp1 : substPartial K (MvPolynomial.C Polynomial.X + μ₁) μ₀ = μ₀ := substPartial_X K _ i₀
  have hp2 : substPartial K (-(μ₀ + μ₁)) μ₀ = μ₀ := substPartial_X K _ i₀
  have hq : substPartial K (MvPolynomial.C Polynomial.X + μ₀) μ₁ = μ₁ := substPartial_X K _ i₁
  have hjac := congrArg (extendMvPoly K H)
    (lsmul_bracket_at K R R μ₀ μ₁ μ₁ hp1 hp2 hq a₀ a₁ a₂)
  rw [map_sub] at hjac
  change extendMvPoly K H
      (evalMapAt K R σ μ₀ (LieConformalAlgebra.bracket a₀)
        (evalOnePolyAt K R σ μ₁ (LieConformalAlgebra.bracket a₁ a₂))) -
    extendMvPoly K H
      (evalMapAt K R σ μ₁ (LieConformalAlgebra.bracket a₁)
        (evalOnePolyAt K R σ μ₀ (LieConformalAlgebra.bracket a₀ a₂))) =
    extendMvPoly K H
      (evalMapAt K R σ (μ₀ + μ₁) (LieConformalAlgebra.bracket.flip a₂)
        (evalOnePolyAt K R σ μ₀ (LieConformalAlgebra.bracket a₀ a₁))) at hjac
  have hsub0 : -ξ - MvPolynomial.X i₀ = μ₁ + μ₂ := by rw [hξ]; dsimp only [μ₁]; abel
  have hsub1 : -ξ - MvPolynomial.X i₁ = μ₀ + μ₂ := by rw [hξ]; dsimp only [μ₀]; abel
  rw [hskew i₀ (μ₁ + μ₂) hsub0, hskew i₁ (μ₀ + μ₂) hsub1] at hjac
  have hrhs_gen : ∀ W : MvPolynomial σ K ⊗[K] R,
      extendMvPoly K H (evalMapAt K R σ (μ₀ + μ₁) (LieConformalAlgebra.bracket.flip a₂) W) =
        extendMvPoly K
          ((evalPolyEnd (polyEndHom K M σ (μ₀ + μ₁)) H).comp
            (LieConformalAlgebra.bracket.flip a₂)) W := by
    have hsub : substPartial K ξ (μ₀ + μ₁) = μ₀ + μ₁ := by
      dsimp only [μ₀, μ₁]; rw [map_add, substPartial_X, substPartial_X]
    intro W
    induction W using TensorProduct.inductionOn with
    | tmul q c =>
      rw [evalMapAt_tmul, extendMvPoly_smul, extendMvPoly_tmul, LinearMap.comp_apply,
        LinearMap.flip_apply, extendMvPoly_evalOnePolyAt K H ξ hH, hsub]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [hrhs_gen] at hjac
  apply sub_eq_zero.mp
  calc _ = -(-brTerm (μ₁ + μ₂) μ₁ a₁ a₂ a₀ - -brTerm (μ₀ + μ₂) μ₀ a₀ a₂ a₁ -
          brTerm (μ₀ + μ₁) μ₀ a₀ a₁ a₂) := by abel
    _ = 0 := by rw [hjac, sub_self, neg_zero]

/-- Lemma 2.4 (degree 0): $d_1 \circ d_0 = 0$ (`main.tex:229-231`). -/
theorem lieCoboundary_comp_lieCoboundaryZero :
    (lieCoboundaryLinearMap K R M 0).comp (lieCoboundaryZero K R M) = 0 := by
  apply LinearMap.ext; intro q
  refine Submodule.Quotient.induction_on _ q fun v ↦ ?_
  apply LieConformalCochain.ext; intro a
  rw [LinearMap.comp_apply, lieCoboundaryLinearMap_apply, lieCoboundary_apply,
    LinearMap.zero_apply, LieConformalCochain.zero_apply, lieCoboundaryFun_def]
  have hjac := lsmul_bracket_at K R M (σ := Fin 1) (MvPolynomial.X 0)
    (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0) (-MvPolynomial.C Polynomial.X)
    (by simp) (by simp) (by simp; abel) (a 0) (a 1) v
  have hsum : (MvPolynomial.X 0 : MvPolynomial (Fin 1) K[X]) +
      (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0) = -MvPolynomial.C Polynomial.X := by abel
  rw [hsum] at hjac
  have hflip : ∀ (u : R) (w : M),
      (LieConformalModule.lsmul (K := K) (R := R) (M := M)).flip w ((Polynomial.X : K[X]) • u) =
        -((Polynomial.X : K[X]) •
          (LieConformalModule.lsmul (K := K) (R := R) (M := M)).flip w u) :=
    fun u w ↦ by simp [LieConformalModule.lsmul_partial_left]
  have hc0 : cochainSpectralCoord K (0 + 1) 0 = MvPolynomial.X 0 :=
    cochainSpectralCoord_castSucc K 1 (0 : Fin 1)
  have hc1 : cochainSpectralCoord K (0 + 1) 1 =
      -MvPolynomial.C Polynomial.X - MvPolynomial.X 0 := by
    change cochainSpectralCoord K 1 (Fin.last 1) = _
    rw [cochainSpectralCoord_last, Fin.sum_univ_one]
  have hface0 : lieFaceTerm K R M 0 (lieCoboundaryZero K R M (Submodule.Quotient.mk v)) a 0 =
      -evalMapAt K M (Fin 1) (MvPolynomial.X 0) (LieConformalModule.lsmul (a 0))
        (evalOnePolyAt K M (Fin 1) (-MvPolynomial.C Polynomial.X)
          (LieConformalModule.lsmul (a 1) v)) := by
    have hsucc : (a ∘ (0 : Fin 2).succAbove) 0 = a 1 := rfl
    rw [lieFaceTerm_def, Fin.val_zero, pow_zero, one_smul, hc0, lieCoboundaryZero_mk, hsucc,
      polySubst_tmul, map_one, map_one, one_apply_eq_self, tmul_neg, map_neg,
      one_tmul_evalPolyEnd_neg_partial K]
  have hface1 : lieFaceTerm K R M 0 (lieCoboundaryZero K R M (Submodule.Quotient.mk v)) a 1 =
      evalMapAt K M (Fin 1) (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0)
        (LieConformalModule.lsmul (a 1))
        (evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0) (LieConformalModule.lsmul (a 0) v)) := by
    have hsucc : (a ∘ (1 : Fin 2).succAbove) 0 = a 0 := rfl
    rw [lieFaceTerm_def, Fin.val_one, pow_one, neg_smul, one_smul, hc1, lieCoboundaryZero_mk, hsucc,
      polySubst_tmul, map_one, map_one, one_apply_eq_self, tmul_neg, map_neg, neg_neg,
      one_tmul_evalPolyEnd_neg_partial K]
    generalize LieConformalModule.lsmul (K := K) (a 0) v = Q
    induction Q using PolynomialModule.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single d m =>
      rw [evalOnePolyAt_single, evalOnePolyAt_single,
        evalMapAt_polyEndHom_of_conformal K _ _ (LieConformalModule.lsmul_partial_right (a 1)),
        evalMapAt_polyEndHom_of_conformal K _ _ (LieConformalModule.lsmul_partial_right (a 1))]
      simp only [map_pow, map_neg, substPartial_C_X, substPartial_X]
      have hmin :
          -(MvPolynomial.C Polynomial.X + (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0)) =
            (MvPolynomial.X 0 : MvPolynomial (Fin (0 + 1)) K[X]) := by abel
      rw [← map_neg (polyEndHom K M (Fin (0 + 1))), hmin]
  have hbr :
      (∑ p : {p : Fin 2 × Fin 2 // p.1 < p.2},
          lieBracketTerm K R M 0 (lieCoboundaryZero K R M (Submodule.Quotient.mk v)) a
            p.1.1 p.1.2 p.2) =
        evalMapAt K M (Fin 1) (-MvPolynomial.C Polynomial.X) (LieConformalModule.lsmul.flip v)
          (evalOnePolyAt K R (Fin 1) (MvPolynomial.X 0)
            (LieConformalAlgebra.bracket (a 0) (a 1))) := by
    rw [sum_fin2_lt, lieBracketTerm_def]
    simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one, neg_smul, one_smul, hc0]
    have hlt : lieBracketTailMap K R M 0 (lieCoboundaryZero K R M (Submodule.Quotient.mk v)) a 0 1
        (by decide) =
        -evalMapAtLeft K (-MvPolynomial.C Polynomial.X) LieConformalModule.lsmul (1 ⊗ₜ[K] v) :=
      LinearMap.ext fun x ↦ by
        simp only [lieBracketTailMap_apply, lieCoboundaryZero_mk, Fin.cons_zero,
          LinearMap.neg_apply, evalMapAtLeft, LinearMap.coe_mk, AddHom.coe_mk]
        rw [polySubst_tmul, map_one, map_one, one_apply_eq_self, tmul_neg,
          one_tmul_evalPolyEnd_neg_partial, evalMapAt_one_tmul]
    rw [hlt, extendMvPoly_neg_left, neg_neg,
      extendMvPoly_evalMapAt_flip K R M (-MvPolynomial.C Polynomial.X) (MvPolynomial.X 0)
        (by simp) LieConformalModule.lsmul hflip (1 ⊗ₜ[K] v)
        (LieConformalAlgebra.bracket (a 0) (a 1)), extendMvPoly_one_tmul]; rfl
  rw [Fin.sum_univ_two, hface0, hface1, hbr, ← hjac]; abel

private lemma substPartial_cochainFaceSubst (m : ℕ) (r : Fin (m + 2)) (k : Fin (m + 1)) :
    substPartial K (MvPolynomial.C Polynomial.X + cochainSpectralCoord K (m + 1) r)
      (polySubstAlg K (cochainFaceSubst K m r) (cochainSpectralCoord K m k)) =
      cochainSpectralCoord K (m + 1) (r.succAbove k) := by
  have h := substPartial_polySubstAlg_cochainFaceSubst K m r k
  rw [map_neg, map_neg, neg_inj] at h; exact h

/-- Numerical formula for `Fin.succAbove r x`. -/
theorem val_succAbove_eq {n : ℕ} (r : Fin (n + 1)) (x : Fin n) :
    (r.succAbove x).val = if x.val < r.val then x.val else x.val + 1 := by
  by_cases h : x.castSucc < r
  · have hlt : x.val < r.val := h; simp [Fin.succAbove_of_castSucc_lt r x h, hlt]
  · have hge : ¬ x.val < r.val := h; simp [Fin.succAbove_of_le_castSucc r x (not_lt.mp h), hge]

private lemma evalMapAt_polySubst_evalMapAt_face {m : ℕ} (r : Fin (m + 3)) (u : Fin (m + 2))
    (F G : M →ₗ[K] PolynomialModule K M)
    (hF : ∀ v, F ((Polynomial.X : K[X]) • v) = shiftMul K M (F v))
    (hG : ∀ v, G ((Polynomial.X : K[X]) • v) = shiftMul K M (G v))
    (w : MvPolynomial (Fin m) K ⊗[K] M) :
    evalMapAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) r) F
        (polySubst K M (cochainFaceSubst K (m + 1) r)
          (evalMapAt K M (Fin (m + 1)) (cochainSpectralCoord K (m + 1) u) G
            (polySubst K M (cochainFaceSubst K m u) w))) =
      extendMvPoly K
        ((evalMapAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) r) F).comp
          ((evalOnePolyAt K M (Fin (m + 2))
            (polySubstAlg K (cochainFaceSubst K (m + 1) r) (cochainSpectralCoord K (m + 1) u))).comp
              G))
        (polySubst K M (fun k : Fin m ↦
          cochainSpectralCoord K (m + 2) (r.succAbove (u.succAbove k.castSucc))) w) := by
  let Φ : M →ₗ[K] (MvPolynomial (Fin (m + 2)) K ⊗[K] M) :=
    (evalMapAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) r) F).comp
      ((evalOnePolyAt K M (Fin (m + 2))
        (polySubstAlg K (cochainFaceSubst K (m + 1) r) (cochainSpectralCoord K (m + 1) u))).comp G)
  suffices hLR :
      (evalMapAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) r) F).comp
        ((polySubst K M (cochainFaceSubst K (m + 1) r)).comp
          ((evalMapAt K M (Fin (m + 1)) (cochainSpectralCoord K (m + 1) u) G).comp
            (polySubst K M (cochainFaceSubst K m u)))) =
      (extendMvPoly K Φ).comp (polySubst K M (fun k : Fin m ↦
        cochainSpectralCoord K (m + 2) (r.succAbove (u.succAbove k.castSucc)))) from
    LinearMap.congr_fun hLR w
  let t (k : Fin m) : Fin (m + 2) :=
    ⟨(r.succAbove (u.succAbove k.castSucc)).val,
      lt_of_lt_of_le (Fin.strictMono_succAbove r
        (lt_of_lt_of_le (Fin.strictMono_succAbove u (Fin.castSucc_lt_last k)) (Fin.le_last _)))
        (Fin.le_last _)⟩
  have ht_cast (k : Fin m) : (t k).castSucc = r.succAbove (u.succAbove k.castSucc) := rfl
  apply TensorProduct.ext'; intro q v
  change evalMapAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) r) F
      (polySubst K M (cochainFaceSubst K (m + 1) r)
        (evalMapAt K M (Fin (m + 1)) (cochainSpectralCoord K (m + 1) u) G
          (polySubst K M (cochainFaceSubst K m u) (q ⊗ₜ[K] v)))) =
    extendMvPoly K Φ (polySubst K M (fun k : Fin m ↦
      cochainSpectralCoord K (m + 2) (r.succAbove (u.succAbove k.castSucc))) (q ⊗ₜ[K] v))
  rw [polySubst_tmul, polySubst_tmul, evalMapAt_polyEndHom_of_conformal K _ G hG,
    evalMapAt_one_tmul, polySubst_polyEndHom, evalMapAt_polyEndHom_of_conformal K _ F hF,
    polySubst_evalOnePolyAt]
  have hlhs_poly :
      substPartial K (MvPolynomial.C Polynomial.X + cochainSpectralCoord K (m + 2) r)
        (polySubstAlg K (cochainFaceSubst K (m + 1) r)
          (substPartial K (MvPolynomial.C Polynomial.X + cochainSpectralCoord K (m + 1) u)
            (MvPolynomial.aeval (cochainFaceSubst K m u) q))) =
        MvPolynomial.map Polynomial.C (MvPolynomial.aeval (fun k ↦ MvPolynomial.X (t k)) q) := by
    induction q using MvPolynomial.induction_on with
    | C c => simp [Polynomial.C_eq_algebraMap]
    | add q₁ q₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | mul_X q k h =>
      simp only [map_mul, MvPolynomial.aeval_X] at h ⊢
      rw [h, cochainFaceSubst_apply,
        substPartial_cochainSpectralCoord_of_ne_last K m _ _
          (lt_of_lt_of_le
            (Fin.strictMono_succAbove u (Fin.castSucc_lt_last k)) (Fin.le_last _)).ne,
        substPartial_cochainFaceSubst, ← ht_cast k, cochainSpectralCoord_castSucc,
        MvPolynomial.map_X]
  have hrhs_poly :
      MvPolynomial.aeval (fun k : Fin m ↦
        cochainSpectralCoord K (m + 2) (r.succAbove (u.succAbove k.castSucc))) q =
        MvPolynomial.map Polynomial.C (MvPolynomial.aeval (fun k ↦ MvPolynomial.X (t k)) q) := by
    clear hlhs_poly
    induction q using MvPolynomial.induction_on with
    | C c => simp [Polynomial.C_eq_algebraMap]
    | add q₁ q₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | mul_X q k h =>
      simp only [map_mul, MvPolynomial.aeval_X] at h ⊢
      rw [h, ← ht_cast k, cochainSpectralCoord_castSucc, MvPolynomial.map_X]
  rw [hlhs_poly, hrhs_poly, polyEndHom_map_C, polyEndHom_map_C,
    extendMvPoly_smul, extendMvPoly_one_tmul]; rfl

private lemma polySubst_evalMapAt_polySubst_conformal_eq {m n τ : ℕ}
    (g : Fin n → MvPolynomial (Fin τ) K[X])
    (h : Fin m → MvPolynomial (Fin n) K[X])
    (f : Fin m → MvPolynomial (Fin τ) K[X])
    (p₀ : MvPolynomial (Fin n) K[X]) (p : MvPolynomial (Fin τ) K[X])
    (F : M →ₗ[K] PolynomialModule K M)
    (hF : ∀ v, F ((Polynomial.X : K[X]) • v) = shiftMul K M (F v))
    (hp : polySubstAlg K g p₀ = p)
    (hf : ∀ k, polySubstAlg K g (substPartial K (MvPolynomial.C Polynomial.X + p₀) (h k)) =
      substPartial K (MvPolynomial.C Polynomial.X + p) (f k))
    (w : MvPolynomial (Fin m) K ⊗[K] M) :
    polySubst K M g (evalMapAt K M (Fin n) p₀ F (polySubst K M h w)) =
      evalMapAt K M (Fin τ) p F (polySubst K M f w) := by
  induction w using TensorProduct.inductionOn with
  | tmul q v =>
    rw [polySubst_tmul, polySubst_tmul, evalMapAt_polyEndHom_of_conformal K _ F hF,
      evalMapAt_one_tmul, polySubst_polyEndHom, polySubst_evalOnePolyAt, hp,
      evalMapAt_polyEndHom_of_conformal K _ F hF, evalMapAt_one_tmul]
    congr 2
    induction q using MvPolynomial.induction_on with
    | C c => simp [Polynomial.C_eq_algebraMap]
    | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X q k ih => simp only [map_mul, MvPolynomial.aeval_X, ih, hf]
  | add x y hx hy => simp only [map_add, hx, hy]

private def pairSplitEquiv (n : ℕ) :
    {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} ⊕
      {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} ≃
    Fin (n + 1) × Fin n where
  toFun
    | Sum.inl ⟨(i, j), hij⟩ => (i, j.pred (Fin.ne_zero_of_lt hij))
    | Sum.inr ⟨(i, j), hij⟩ => (j, i.castPred (Fin.ne_last_of_lt hij))
  invFun x :=
    if h : x.1 ≤ x.2.castSucc then
      Sum.inl ⟨(x.1, x.1.succAbove x.2), by
        rw [Fin.succAbove_of_le_castSucc x.1 x.2 h]
        exact lt_of_le_of_lt h Fin.castSucc_lt_succ⟩
    else
      Sum.inr ⟨(x.1.succAbove x.2, x.1), by
        rw [Fin.succAbove_of_castSucc_lt x.1 x.2 (not_le.mp h)]
        exact not_le.mp h⟩
  left_inv := by
    rintro (⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩)
    · have hle : i ≤ (j.pred (Fin.ne_zero_of_lt hij)).castSucc := by
        rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_pred]; exact Nat.le_pred_of_lt hij
      simp [hle, Fin.succAbove_of_le_castSucc i _ hle]
    · have hlt : (i.castPred (Fin.ne_last_of_lt hij)).castSucc < j := by
        rw [Fin.castSucc_castPred]; exact hij
      simp [not_le.mpr hij, Fin.succAbove_of_castSucc_lt j _ hlt]
  right_inv := by
    rintro ⟨r, u⟩; dsimp only; split_ifs with h
    · ext <;> simp [Fin.succAbove_of_le_castSucc r u h]
    · ext <;> simp [Fin.succAbove_of_castSucc_lt r u (not_le.mp h)]

/-- Ordered pair `(i, j)` in `Fin n × Fin n` with `i < j`. -/
abbrev OrdPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private lemma pairSplitEquiv_inl_succAbove {m : ℕ} (p : OrdPair (m + 2)) (k : Fin m) :
    p.1.1.succAbove ((p.1.2.pred (Fin.ne_zero_of_lt p.2)).succAbove k) =
      skipTwo p.1.1 p.1.2 p.2 k := by
  let u := p.1.2.pred (Fin.ne_zero_of_lt p.2)
  have hle : p.1.1 ≤ u.castSucc := by
    rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_pred]; exact Nat.le_pred_of_lt p.2
  have hu : p.1.1.succAbove u = p.1.2 := by
    rw [Fin.succAbove_of_le_castSucc p.1.1 u hle]
    exact Fin.ext (by simp [u])
  have hp : u.predAbove p.1.1 = p.1.1.castPred (Fin.ne_last_of_lt p.2) := by
    rw [Fin.predAbove_of_le_castSucc u p.1.1 hle]
  have h := Fin.succAbove_succAbove_succAbove_predAbove p.1.1 u k
  rw [hu, hp] at h; exact h.symm

/-- $K$-linearity of `lieFaceTerm` in slot $0$ when the tail is fixed. -/
theorem lieFaceTerm_cons_linear (m : ℕ) (γ : LieConformalCochain K R M m)
    (b : Fin (m + 1) → R) (r : Fin (m + 2)) (c : K) (x y : R) :
    lieFaceTerm K R M m γ (Fin.cons (c • x + y) b) r =
      c • lieFaceTerm K R M m γ (Fin.cons x b) r +
        lieFaceTerm K R M m γ (Fin.cons y b) r := by
  refine Fin.cases ?_ (fun j ↦ ?_) r
  · have hcomp : ∀ z : R, (Fin.cons z b : Fin (m + 2) → R) ∘ (0 : Fin (m + 2)).succAbove = b :=
      fun _ ↦ by ext i; rfl
    simp only [lieFaceTerm_def, Fin.cons_zero, hcomp, map_add, map_smul, evalMapAt_add_left,
      evalMapAt_smul_left, smul_add, smul_comm _ c]
  · have hcomp : ∀ z : R, (Fin.cons z b : Fin (m + 2) → R) ∘ j.succ.succAbove =
        Fin.cons z (b ∘ j.succAbove) := fun z ↦ by
      ext i; refine Fin.cases rfl (fun k ↦ ?_) i
      have hsucc : j.succ.succAbove k.succ = (j.succAbove k).succ := by
        ext; simp [val_succAbove_eq]
      simp only [Function.comp_apply, hsucc, Fin.cons_succ]
    simp only [lieFaceTerm_def, Fin.cons_succ, hcomp]
    rw [finCons_zero_eq_update x (c • x + y), finCons_zero_eq_update x y]
    simp only [γ.map_update_add, γ.map_update_smul, finCons_update_self, map_add, map_smul,
      smul_add, smul_comm _ c]

omit [LieConformalModule K R M] in
/-- $K$-linearity of `lieBracketTerm` in slot $0$ when the tail is fixed. -/
theorem lieBracketTerm_cons_linear (m : ℕ) (γ : LieConformalCochain K R M m)
    (b : Fin (m + 1) → R) (p : OrdPair (m + 2)) (c : K) (x y : R) :
    lieBracketTerm K R M m γ (Fin.cons (c • x + y) b) p.1.1 p.1.2 p.2 =
      c • lieBracketTerm K R M m γ (Fin.cons x b) p.1.1 p.1.2 p.2 +
        lieBracketTerm K R M m γ (Fin.cons y b) p.1.1 p.1.2 p.2 := by
  rcases p with ⟨⟨c₁, c₂⟩, hc⟩
  refine Fin.cases ?_ (fun p₁ ↦ ?_) c₁ hc
  · intro hc0
    have hc₂ : ∀ z : R, (Fin.cons z b : Fin (m + 2) → R) c₂ =
        b (c₂.pred (Fin.ne_zero_of_lt hc0)) := fun z ↦ by
      cases c₂ using Fin.cases with
      | zero => exact absurd hc0 (lt_irrefl 0)
      | succ j => rfl
    have hcomp : ∀ z : R,
        (Fin.cons z b : Fin (m + 2) → R) ∘ skipTwo 0 c₂ hc0 =
          b ∘ (c₂.pred (Fin.ne_zero_of_lt hc0)).succAbove := fun z ↦ by
      ext k; cases c₂ using Fin.cases with
      | zero => exact absurd hc0 (lt_irrefl 0)
      | succ j =>
        have hsk : skipTwo 0 j.succ hc0 k = (j.succAbove k).succ := by
          ext; simp [skipTwo_apply, val_succAbove_eq]
        simp only [Function.comp_apply, hsk, Fin.cons_succ, Fin.pred_succ]
    have htail1 :
        lieBracketTailMap K R M m γ (Fin.cons (c • x + y) b) 0 c₂ hc0 =
          lieBracketTailMap K R M m γ (Fin.cons x b) 0 c₂ hc0 := by
      ext u; simp [lieBracketTailMap_apply, hcomp]
    have htail2 :
        lieBracketTailMap K R M m γ (Fin.cons y b) 0 c₂ hc0 =
          lieBracketTailMap K R M m γ (Fin.cons x b) 0 c₂ hc0 := by
      ext u; simp [lieBracketTailMap_apply, hcomp]
    simp only [lieBracketTerm_def, Fin.cons_zero, htail1, htail2]
    rw [hc₂ (c • x + y), hc₂ x, hc₂ y]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_add, smul_comm _ c]
  · intro hcp
    cases m with
    | zero =>
      exfalso; have hp1 : p₁.val = 0 := by omega
      have hc2 : c₂.val < 2 := c₂.isLt
      have hlt : p₁.val + 1 < c₂.val := hcp
      omega
    | succ m' =>
      have hne0_2 : c₂ ≠ 0 := Fin.ne_zero_of_lt hcp
      have hlt' : p₁ < c₂.pred hne0_2 := by
        have h1 : p₁.val + 1 < c₂.val := hcp
        rw [Fin.lt_def, Fin.val_pred]; omega
      have hc₂ : ∀ z : R, (Fin.cons z b : Fin (m' + 3) → R) c₂ = b (c₂.pred hne0_2) := fun z ↦ by
        cases c₂ using Fin.cases with
        | zero => exact absurd rfl hne0_2
        | succ j => rfl
      have hcomp : ∀ z : R,
          (Fin.cons z b : Fin (m' + 3) → R) ∘ skipTwo p₁.succ c₂ hcp =
            Fin.cons z (b ∘ skipTwo p₁ (c₂.pred hne0_2) hlt') := fun z ↦ by
        ext k; refine Fin.cases ?_ (fun j ↦ ?_) k
        · have hsk0 : skipTwo p₁.succ c₂ hcp 0 = 0 := by
            simp only [skipTwo_apply]
            have h1 : (0 : Fin (m' + 1)).castSucc < p₁.succ.castPred (Fin.ne_last_of_lt hcp) := by
              rw [Fin.lt_def, Fin.coe_castPred]; exact Nat.succ_pos _
            have h2 : ((0 : Fin (m' + 1)).castSucc : Fin (m' + 2)).castSucc < c₂ :=
              Fin.pos_of_ne_zero hne0_2
            rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]; rfl
          simp only [Function.comp_apply, hsk0, Fin.cons_zero]
        · have hsk : skipTwo p₁.succ c₂ hcp j.succ =
              (skipTwo p₁ (c₂.pred hne0_2) hlt' j).succ := by
            have hc2_pos : 0 < c₂.val := Fin.pos_of_ne_zero hne0_2
            have h1 : (p₁.succ.castPred (Fin.ne_last_of_lt hcp)).succAbove j.succ =
                ((p₁.castPred (Fin.ne_last_of_lt hlt')).succAbove j).succ := by
              by_cases hj : j.castSucc < p₁.castPred (Fin.ne_last_of_lt hlt')
              · have hj' : j.succ.castSucc < p₁.succ.castPred (Fin.ne_last_of_lt hcp) := by
                  rw [Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred, Fin.val_succ, Fin.val_succ]
                  have hjv : j.castSucc.val < (p₁.castPred (Fin.ne_last_of_lt hlt')).val := hj
                  rw [Fin.val_castSucc, Fin.coe_castPred] at hjv; omega
                rw [Fin.succAbove_of_castSucc_lt _ _ hj',
                  Fin.succAbove_of_castSucc_lt _ _ hj]; rfl
              · have hj_le : p₁.castPred (Fin.ne_last_of_lt hlt') ≤ j.castSucc := not_lt.mp hj
                have hj'_le : p₁.succ.castPred (Fin.ne_last_of_lt hcp) ≤ j.succ.castSucc := by
                  rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.coe_castPred,
                    Fin.val_succ, Fin.val_succ]
                  have hjv : (p₁.castPred (Fin.ne_last_of_lt hlt')).val ≤ j.castSucc.val := hj_le
                  rw [Fin.val_castSucc, Fin.coe_castPred] at hjv; omega
                rw [Fin.succAbove_of_le_castSucc _ _ hj'_le,
                  Fin.succAbove_of_le_castSucc _ _ hj_le]
            let x := (p₁.castPred (Fin.ne_last_of_lt hlt')).succAbove j
            rw [skipTwo_apply, skipTwo_apply, h1]
            change c₂.succAbove x.succ = ((c₂.pred hne0_2).succAbove x).succ
            by_cases hx : x.castSucc < c₂.pred hne0_2
            · have hx' : x.succ.castSucc < c₂ := by
                have hxv : x.castSucc.val < (c₂.pred hne0_2).val := hx
                rw [Fin.val_castSucc, Fin.val_pred] at hxv
                change x.val + 1 < c₂.val; omega
              rw [Fin.succAbove_of_castSucc_lt _ _ hx',
                Fin.succAbove_of_castSucc_lt _ _ hx]; rfl
            · have hx_le : c₂.pred hne0_2 ≤ x.castSucc := not_lt.mp hx
              have hx'_le : c₂ ≤ x.succ.castSucc := by
                have hxv : (c₂.pred hne0_2).val ≤ x.castSucc.val := hx_le
                rw [Fin.val_castSucc, Fin.val_pred] at hxv
                change c₂.val ≤ x.val + 1; omega
              rw [Fin.succAbove_of_le_castSucc _ _ hx'_le,
                Fin.succAbove_of_le_castSucc _ _ hx_le]
          simp only [Function.comp_apply, hsk, Fin.cons_succ]
      have htail :
          lieBracketTailMap K R M (m' + 1) γ (Fin.cons (c • x + y) b) p₁.succ c₂ hcp =
            c • lieBracketTailMap K R M (m' + 1) γ (Fin.cons x b) p₁.succ c₂ hcp +
              lieBracketTailMap K R M (m' + 1) γ (Fin.cons y b) p₁.succ c₂ hcp := by
        ext u
        simp only [lieBracketTailMap_apply, LinearMap.add_apply, LinearMap.smul_apply, hcomp]
        rw [finCons_zero_eq_update x (c • x + y), finCons_zero_eq_update x y,
          finCons_update_succ, finCons_update_succ, γ.map_update_add, γ.map_update_smul,
          ← finCons_update_succ, finCons_update_self, map_add, map_smul]
      simp only [lieBracketTerm_def, Fin.cons_succ, htail, extendMvPoly_add_left,
        extendMvPoly_smul_left, smul_add, smul_comm _ c]
      rw [hc₂ (c • x + y), hc₂ x, hc₂ y]

/-- Face-face summand in `(d_{m+2} (d_{m+1} γ)) a`. -/
@[expose] def termFF (m : ℕ) (γ : LieConformalCochain K R M m) (a : Fin (m + 3) → R)
    (r : Fin (m + 3)) (u : Fin (m + 2)) : MvPolynomial (Fin (m + 2)) K ⊗[K] M :=
  (-1 : ℤ) ^ r.val •
    evalMapAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) r)
      (LieConformalModule.lsmul (a r))
      (polySubst K M (cochainFaceSubst K (m + 1) r) (lieFaceTerm K R M m γ (a ∘ r.succAbove) u))

/-- Defining equation for `termFF`. -/
theorem termFF_def (m : ℕ) (γ : LieConformalCochain K R M m) (a : Fin (m + 3) → R)
    (r : Fin (m + 3)) (u : Fin (m + 2)) :
    termFF K R M m γ a r u =
      (-1 : ℤ) ^ r.val •
        evalMapAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) r)
          (LieConformalModule.lsmul (a r))
          (polySubst K M (cochainFaceSubst K (m + 1) r)
            (lieFaceTerm K R M m γ (a ∘ r.succAbove) u)) := rfl

/-- Face-bracket summand in `(d_{m+2} (d_{m+1} γ)) a`. -/
@[expose] def termFB (m : ℕ) (γ : LieConformalCochain K R M m) (a : Fin (m + 3) → R)
    (r : Fin (m + 3)) (q : OrdPair (m + 2)) : MvPolynomial (Fin (m + 2)) K ⊗[K] M :=
  (-1 : ℤ) ^ r.val •
    evalMapAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) r)
      (LieConformalModule.lsmul (a r))
      (polySubst K M (cochainFaceSubst K (m + 1) r)
        (lieBracketTerm K R M m γ (a ∘ r.succAbove) q.1.1 q.1.2 q.2))

/-- Defining equation for `termFB`. -/
theorem termFB_def (m : ℕ) (γ : LieConformalCochain K R M m) (a : Fin (m + 3) → R)
    (r : Fin (m + 3)) (q : OrdPair (m + 2)) :
    termFB K R M m γ a r q =
      (-1 : ℤ) ^ r.val •
        evalMapAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) r)
          (LieConformalModule.lsmul (a r))
          (polySubst K M (cochainFaceSubst K (m + 1) r)
            (lieBracketTerm K R M m γ (a ∘ r.succAbove) q.1.1 q.1.2 q.2)) := rfl

omit [Module K[X] R] [IsScalarTower K K[X] R] [LieConformalAlgebra K R]
  [LieConformalModule K R M] in
/-- Linear map in slot $0$ obtained by substituting `cochainBracketSubst` after `G`. -/
@[expose] def tailOfSlotZero (m : ℕ) (a : Fin (m + 3) → R) (p : OrdPair (m + 3))
    (G : (Fin (m + 2) → R) → MvPolynomial (Fin (m + 1)) K ⊗[K] M)
    (hlin : ∀ (c : K) (x y : R),
      G (Fin.cons (c • x + y) (a ∘ skipTwo p.1.1 p.1.2 p.2)) =
        c • G (Fin.cons x (a ∘ skipTwo p.1.1 p.1.2 p.2)) +
          G (Fin.cons y (a ∘ skipTwo p.1.1 p.1.2 p.2))) :
    R →ₗ[K] (MvPolynomial (Fin (m + 2)) K ⊗[K] M) where
  toFun x := polySubst K M (cochainBracketSubst K (m + 1) p.1.1 p.1.2 p.2)
    (G (Fin.cons x (a ∘ skipTwo p.1.1 p.1.2 p.2)))
  map_add' x y := by
    have h := hlin 1 x y; simp only [one_smul] at h; rw [h, map_add]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    have h0 : G (Fin.cons 0 (a ∘ skipTwo p.1.1 p.1.2 p.2)) = 0 := by
      have h' := hlin (-1) x x; simpa [neg_one_smul] using h'
    have h := hlin c x 0; rw [add_zero, h0, add_zero] at h; rw [h, map_smul]

omit [Module K[X] R] [IsScalarTower K K[X] R] [LieConformalAlgebra K R]
  [LieConformalModule K R M] in
/-- Evaluation formula for `tailOfSlotZero`. -/
@[simp]
theorem tailOfSlotZero_apply (m : ℕ) (a : Fin (m + 3) → R) (p : OrdPair (m + 3))
    (G : (Fin (m + 2) → R) → MvPolynomial (Fin (m + 1)) K ⊗[K] M)
    (hlin : ∀ (c : K) (x y : R),
      G (Fin.cons (c • x + y) (a ∘ skipTwo p.1.1 p.1.2 p.2)) =
        c • G (Fin.cons x (a ∘ skipTwo p.1.1 p.1.2 p.2)) +
          G (Fin.cons y (a ∘ skipTwo p.1.1 p.1.2 p.2)))
    (x : R) :
    tailOfSlotZero K R M m a p G hlin x =
      polySubst K M (cochainBracketSubst K (m + 1) p.1.1 p.1.2 p.2)
        (G (Fin.cons x (a ∘ skipTwo p.1.1 p.1.2 p.2))) := rfl

/-- Bracket-face summand in `(d_{m+2} (d_{m+1} γ)) a`. -/
@[expose] def termBF (m : ℕ) (γ : LieConformalCochain K R M m) (a : Fin (m + 3) → R)
    (p : OrdPair (m + 3)) (r : Fin (m + 2)) : MvPolynomial (Fin (m + 2)) K ⊗[K] M :=
  (-1 : ℤ) ^ (p.1.1.val + p.1.2.val) •
    extendMvPoly K
      (tailOfSlotZero K R M m a p (fun b ↦ lieFaceTerm K R M m γ b r)
        (fun c x y ↦ lieFaceTerm_cons_linear K R M m γ _ r c x y))
      (evalOnePolyAt K R (Fin (m + 2)) (cochainSpectralCoord K (m + 2) p.1.1)
        (LieConformalAlgebra.bracket (a p.1.1) (a p.1.2)))

/-- Defining equation for `termBF`. -/
theorem termBF_def (m : ℕ) (γ : LieConformalCochain K R M m) (a : Fin (m + 3) → R)
    (p : OrdPair (m + 3)) (r : Fin (m + 2)) :
    termBF K R M m γ a p r =
      (-1 : ℤ) ^ (p.1.1.val + p.1.2.val) •
        extendMvPoly K
          (tailOfSlotZero K R M m a p (fun b ↦ lieFaceTerm K R M m γ b r)
            (fun c x y ↦ lieFaceTerm_cons_linear K R M m γ _ r c x y))
          (evalOnePolyAt K R (Fin (m + 2)) (cochainSpectralCoord K (m + 2) p.1.1)
            (LieConformalAlgebra.bracket (a p.1.1) (a p.1.2))) := rfl

omit [LieConformalModule K R M] in
/-- Bracket-bracket summand in `(d_{m+2} (d_{m+1} γ)) a`. -/
@[expose] def termBB (m : ℕ) (γ : LieConformalCochain K R M m) (a : Fin (m + 3) → R)
    (p : OrdPair (m + 3)) (q : OrdPair (m + 2)) : MvPolynomial (Fin (m + 2)) K ⊗[K] M :=
  (-1 : ℤ) ^ (p.1.1.val + p.1.2.val) •
    extendMvPoly K
      (tailOfSlotZero K R M m a p (fun b ↦ lieBracketTerm K R M m γ b q.1.1 q.1.2 q.2)
        (fun c x y ↦ lieBracketTerm_cons_linear K R M m γ _ q c x y))
      (evalOnePolyAt K R (Fin (m + 2)) (cochainSpectralCoord K (m + 2) p.1.1)
        (LieConformalAlgebra.bracket (a p.1.1) (a p.1.2)))

omit [LieConformalModule K R M] in
/-- Defining equation for `termBB`. -/
theorem termBB_def (m : ℕ) (γ : LieConformalCochain K R M m) (a : Fin (m + 3) → R)
    (p : OrdPair (m + 3)) (q : OrdPair (m + 2)) :
    termBB K R M m γ a p q =
      (-1 : ℤ) ^ (p.1.1.val + p.1.2.val) •
        extendMvPoly K
          (tailOfSlotZero K R M m a p (fun b ↦ lieBracketTerm K R M m γ b q.1.1 q.1.2 q.2)
            (fun c x y ↦ lieBracketTerm_cons_linear K R M m γ _ q c x y))
          (evalOnePolyAt K R (Fin (m + 2)) (cochainSpectralCoord K (m + 2) p.1.1)
            (LieConformalAlgebra.bracket (a p.1.1) (a p.1.2))) := rfl

/-- Cancellation of all face-face terms with slot-$0$ bracket-face terms. -/
theorem coboundary_sq_part1 (m : ℕ) (γ : LieConformalCochain K R M m)
    (a : Fin (m + 3) → R) :
    (∑ r : Fin (m + 3), ∑ u : Fin (m + 2), termFF K R M m γ a r u) +
      ∑ p : OrdPair (m + 3), termBF K R M m γ a p 0 = 0 := by
  rw [← Fintype.sum_prod_type (f := fun x : Fin (m + 3) × Fin (m + 2) ↦
        termFF K R M m γ a x.1 x.2),
    ← Equiv.sum_comp (pairSplitEquiv (m + 2)), Fintype.sum_sum_type,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ⟨⟨i, j⟩, hij⟩ _ ↦ ?_
  let p : OrdPair (m + 3) := ⟨(i, j), hij⟩
  let w : MvPolynomial (Fin (m + 2)) K ⊗[K] M :=
    polySubst K M (fun k : Fin m ↦ cochainSpectralCoord K (m + 2) (skipTwo i j hij k.castSucc))
      (γ (a ∘ skipTwo i j hij))
  let q' : MvPolynomial (Fin (m + 2)) K[X] :=
    polySubstAlg K (cochainFaceSubst K (m + 1) i)
      (cochainSpectralCoord K (m + 1) (j.pred (Fin.ne_zero_of_lt hij)))
  have hpi : cochainSpectralCoord K (m + 2) i =
      MvPolynomial.X ⟨i.val, lt_of_lt_of_le hij (Fin.le_last _)⟩ :=
    cochainSpectralCoord_castSucc K (m + 2) ⟨i.val, lt_of_lt_of_le hij (Fin.le_last _)⟩
  have hpred : i.succAbove (j.pred (Fin.ne_zero_of_lt hij)) = j := by
    have hle : i ≤ (j.pred (Fin.ne_zero_of_lt hij)).castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_pred]; exact Nat.le_pred_of_lt hij
    rw [Fin.succAbove_of_le_castSucc i _ hle]
    exact Fin.ext (by simp)
  have hq'_sub :
      substPartial K (MvPolynomial.C Polynomial.X + cochainSpectralCoord K (m + 2) i) q' =
        cochainSpectralCoord K (m + 2) j := by
    have h := substPartial_cochainFaceSubst K (m + 1) i (j.pred (Fin.ne_zero_of_lt hij))
    rw [hpred] at h; exact h
  have hqi_eval :
      (evalMapAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) j)
          (LieConformalModule.lsmul (a j))).comp
        ((evalOnePolyAt K M (Fin (m + 2))
          (polySubstAlg K (cochainFaceSubst K (m + 1) j)
            (cochainSpectralCoord K (m + 1) (i.castPred (Fin.ne_last_of_lt hij))))).comp
          (LieConformalModule.lsmul (a i))) =
        (evalMapAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) j)
          (LieConformalModule.lsmul (a j))).comp
          ((evalOnePolyAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) i)).comp
            (LieConformalModule.lsmul (a i))) := by
    ext v
    simp only [LinearMap.comp_apply]
    have hsub_i :
        substPartial K (MvPolynomial.C Polynomial.X + cochainSpectralCoord K (m + 2) j)
          (polySubstAlg K (cochainFaceSubst K (m + 1) j)
            (cochainSpectralCoord K (m + 1) (i.castPred (Fin.ne_last_of_lt hij)))) =
          substPartial K (MvPolynomial.C Polynomial.X + cochainSpectralCoord K (m + 2) j)
            (cochainSpectralCoord K (m + 2) i) := by
      have hji : j.succAbove (i.castPred (Fin.ne_last_of_lt hij)) = i :=
        (Fin.succAbove_of_castSucc_lt j (i.castPred (Fin.ne_last_of_lt hij))
          (by rw [Fin.castSucc_castPred]; exact hij)).trans
          (Fin.castSucc_castPred i (Fin.ne_last_of_lt hij))
      rw [substPartial_cochainFaceSubst, hji, hpi, substPartial_X]
    generalize LieConformalModule.lsmul (K := K) (a i) v = P
    induction P using PolynomialModule.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single k m' =>
      rw [evalMapAt_evalOnePolyAt_single_of_conformal K _ _ _
          (LieConformalModule.lsmul_partial_right (a j)),
        evalMapAt_evalOnePolyAt_single_of_conformal K _ _ _
          (LieConformalModule.lsmul_partial_right (a j)),
        hsub_i]
  have hinl : termFF K R M m γ a (pairSplitEquiv (m + 2) (Sum.inl p)).1
      (pairSplitEquiv (m + 2) (Sum.inl p)).2 =
      -((-1 : ℤ) ^ (i.val + j.val) •
        extendMvPoly K
          ((evalMapAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) i)
              (LieConformalModule.lsmul (a i))).comp
            ((evalOnePolyAt K M (Fin (m + 2)) q').comp (LieConformalModule.lsmul (a j)))) w) := by
    dsimp only [pairSplitEquiv, Equiv.coe_fn_mk, termFF]
    rw [lieFaceTerm_def]
    have hsucc_j : (a ∘ i.succAbove) (j.pred (Fin.ne_zero_of_lt hij)) = a j :=
      congrArg a hpred
    have hcomp_a : (a ∘ i.succAbove) ∘ (j.pred (Fin.ne_zero_of_lt hij)).succAbove =
        a ∘ skipTwo i j hij := funext fun k ↦ congrArg a (pairSplitEquiv_inl_succAbove p k)
    have hcomp_c : (fun k : Fin m ↦ cochainSpectralCoord K (m + 2)
        (i.succAbove ((j.pred (Fin.ne_zero_of_lt hij)).succAbove k.castSucc))) =
        (fun k : Fin m ↦ cochainSpectralCoord K (m + 2) (skipTwo i j hij k.castSucc)) :=
      funext fun k ↦ congrArg (cochainSpectralCoord K (m + 2))
        (pairSplitEquiv_inl_succAbove p k.castSucc)
    rw [map_zsmul, map_zsmul, evalMapAt_polySubst_evalMapAt_face K M i
      (j.pred (Fin.ne_zero_of_lt hij)) (LieConformalModule.lsmul (a i))
      (LieConformalModule.lsmul _) (LieConformalModule.lsmul_partial_right (a i))
      (LieConformalModule.lsmul_partial_right _) (γ _), hsucc_j, hcomp_a, hcomp_c, ← mul_smul,
      ← neg_smul]
    congr 1
    have hij' : i.val < j.val := hij
    have hexp : i.val + (j.pred (Fin.ne_zero_of_lt hij)).val + 1 = i.val + j.val := by
      rw [Fin.val_pred]; omega
    change (-1 : ℤ) ^ i.val * (-1 : ℤ) ^ (j.pred (Fin.ne_zero_of_lt hij)).val =
      -((-1 : ℤ) ^ (i.val + j.val))
    rw [← pow_add, ← hexp, pow_succ, mul_neg_one, neg_neg]
  have hinr : termFF K R M m γ a (pairSplitEquiv (m + 2) (Sum.inr p)).1
      (pairSplitEquiv (m + 2) (Sum.inr p)).2 =
      (-1 : ℤ) ^ (i.val + j.val) •
        extendMvPoly K
          ((evalMapAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) j)
              (LieConformalModule.lsmul (a j))).comp
            ((evalOnePolyAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) i)).comp
              (LieConformalModule.lsmul (a i)))) w := by
    dsimp only [pairSplitEquiv, Equiv.coe_fn_mk, termFF]
    rw [lieFaceTerm_def]
    have hsucc_i : (a ∘ j.succAbove) (i.castPred (Fin.ne_last_of_lt hij)) = a i := by
      simp only [Function.comp_apply]
      have hlt : (i.castPred (Fin.ne_last_of_lt hij)).castSucc < j := by
        rw [Fin.castSucc_castPred]; exact hij
      rw [Fin.succAbove_of_castSucc_lt j _ hlt, Fin.castSucc_castPred]
    have hcomp_a : (a ∘ j.succAbove) ∘ (i.castPred (Fin.ne_last_of_lt hij)).succAbove =
        a ∘ skipTwo i j hij := rfl
    have hcomp_c : (fun k : Fin m ↦ cochainSpectralCoord K (m + 2)
        (j.succAbove ((i.castPred (Fin.ne_last_of_lt hij)).succAbove k.castSucc))) =
        (fun k : Fin m ↦ cochainSpectralCoord K (m + 2) (skipTwo i j hij k.castSucc)) := rfl
    rw [map_zsmul, map_zsmul, evalMapAt_polySubst_evalMapAt_face K M j
      (i.castPred (Fin.ne_last_of_lt hij)) (LieConformalModule.lsmul (a j))
      (LieConformalModule.lsmul _) (LieConformalModule.lsmul_partial_right (a j))
      (LieConformalModule.lsmul_partial_right _) (γ _),
      hsucc_i, hcomp_a, hcomp_c, hqi_eval, ← mul_smul]
    congr 1
    change (-1 : ℤ) ^ j.val * (-1 : ℤ) ^ (i.castPred (Fin.ne_last_of_lt hij)).val =
      (-1 : ℤ) ^ (i.val + j.val)
    rw [← pow_add, Fin.coe_castPred, add_comm j.val i.val]
  have hbf0 : termBF K R M m γ a p 0 =
      (-1 : ℤ) ^ (i.val + j.val) •
        extendMvPoly K
          (evalMapAtLeft K (cochainSpectralCoord K (m + 2) i + cochainSpectralCoord K (m + 2) j)
            LieConformalModule.lsmul.flip
            (evalOnePolyAt K R (Fin (m + 2)) (cochainSpectralCoord K (m + 2) i)
              (LieConformalAlgebra.bracket (a i) (a j)))) w := by
    dsimp only [termBF]; congr 1
    have htail :
        tailOfSlotZero K R M m a p (fun b ↦ lieFaceTerm K R M m γ b 0)
            (fun c x y ↦ lieFaceTerm_cons_linear K R M m γ _ 0 c x y) =
          evalMapAtLeft K (cochainSpectralCoord K (m + 2) i + cochainSpectralCoord K (m + 2) j)
            LieConformalModule.lsmul w := by
      ext x
      simp only [tailOfSlotZero, LinearMap.coe_mk, AddHom.coe_mk, lieFaceTerm_def, Fin.val_zero,
        pow_zero, one_smul, Fin.cons_zero, evalMapAtLeft]
      have hcomp0 : (Fin.cons x (a ∘ skipTwo i j hij) : Fin (m + 2) → R) ∘
          (0 : Fin (m + 2)).succAbove = a ∘ skipTwo i j hij := by ext k; rfl
      rw [hcomp0]
      refine polySubst_evalMapAt_polySubst_conformal_eq K M _ _ _ _ _
        (LieConformalModule.lsmul x) (LieConformalModule.lsmul_partial_right x)
        (polySubstAlg_cochainBracketSubst_zero K i j hij)
        (fun k ↦ by
          have hk0 : (0 : Fin (m + 2)).succAbove k.castSucc = k.succ.castSucc := rfl
          have hsk_ne : skipTwo i j hij k.castSucc ≠ Fin.last (m + 2) :=
            (lt_of_lt_of_le (skipTwo_strictMono i j hij (Fin.castSucc_lt_last k))
              (Fin.le_last _)).ne
          rw [cochainFaceSubst_apply, hk0, cochainSpectralCoord_castSucc,
            substPartial_X, polySubstAlg_X, cochainBracketSubst_succ,
            substPartial_cochainSpectralCoord_of_ne_last K (m + 1) _ _ hsk_ne])
        _
    rw [htail]
    have hflip : ∀ (u : R) (v : M),
        (LieConformalModule.lsmul (K := K) (R := R) (M := M)).flip v ((Polynomial.X : K[X]) • u) =
          -((Polynomial.X : K[X]) •
            (LieConformalModule.lsmul (K := K) (R := R) (M := M)).flip v u) :=
      fun u v ↦ by simp [LieConformalModule.lsmul_partial_left]
    have hinv : substPartial K
        (-(cochainSpectralCoord K (m + 2) i + cochainSpectralCoord K (m + 2) j))
        (cochainSpectralCoord K (m + 2) i) = cochainSpectralCoord K (m + 2) i := by
      rw [hpi, substPartial_X]
    exact extendMvPoly_evalMapAt_flip K R M
      (cochainSpectralCoord K (m + 2) i + cochainSpectralCoord K (m + 2) j)
      (cochainSpectralCoord K (m + 2) i) hinv LieConformalModule.lsmul hflip w
      (LieConformalAlgebra.bracket (a i) (a j))
  rw [hinl, hinr, hbf0, ← smul_neg, ← smul_add, ← smul_add]
  have hjac_fn :
      -((evalMapAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) i)
          (LieConformalModule.lsmul (a i))).comp
        ((evalOnePolyAt K M (Fin (m + 2)) q').comp (LieConformalModule.lsmul (a j)))) +
      ((evalMapAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) j)
          (LieConformalModule.lsmul (a j))).comp
        ((evalOnePolyAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) i)).comp
          (LieConformalModule.lsmul (a i)))) +
      evalMapAtLeft K (cochainSpectralCoord K (m + 2) i + cochainSpectralCoord K (m + 2) j)
        LieConformalModule.lsmul.flip
        (evalOnePolyAt K R (Fin (m + 2)) (cochainSpectralCoord K (m + 2) i)
          (LieConformalAlgebra.bracket (a i) (a j))) = 0 := by
    ext v
    have h1 := lsmul_bracket_at K R M (cochainSpectralCoord K (m + 2) i)
      (cochainSpectralCoord K (m + 2) j) q'
      (by rw [hpi, substPartial_X]) (by rw [hpi, substPartial_X]) hq'_sub (a i) (a j) v
    have h2 := congrArg Neg.neg (sub_eq_zero.mpr h1)
    rw [neg_zero] at h2
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      evalMapAtLeft, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
    rw [← h2]; abel
  rw [← extendMvPoly_neg_left, ← extendMvPoly_add_left, ← extendMvPoly_add_left, hjac_fn]
  have hzero : extendMvPoly K (0 : M →ₗ[K] (MvPolynomial (Fin (m + 2)) K ⊗[K] M)) w = 0 := by
    induction w using TensorProduct.inductionOn with
    | tmul q v => simp
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
  rw [hzero, smul_zero]

/-- Two strictly monotone functions `Fin k → α` with the same image are equal. -/
theorem eq_of_strictMono_of_subset_range {α : Type*} [LinearOrder α] {k : ℕ}
    {f g : Fin k → α} (hf : StrictMono f) (hg : StrictMono g)
    (hsub : ∀ x, ∃ y, f y = g x) : f = g := by
  let s : Finset α := Finset.univ.image f
  have hs : s.card = k := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  have hf_mem : ∀ x, f x ∈ s := fun x ↦ Finset.mem_image_of_mem f (Finset.mem_univ x)
  have hg_mem : ∀ x, g x ∈ s := fun x ↦ by
    obtain ⟨y, hy⟩ := hsub x; rw [← hy]; exact hf_mem y
  exact (Finset.orderEmbOfFin_unique hs hf_mem hf).trans
    (Finset.orderEmbOfFin_unique hs hg_mem hg).symm

/-- Transport `polySubst` across `extendMvPoly` when `g s = MvPolynomial.X s'`. -/
theorem polySubst_extendMvPoly_evalOnePolyAt_X {N : Type*}
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N] {σ τ : Type*}
    (g : σ → MvPolynomial τ K[X]) (s : σ) (s' : τ)
    (hs : g s = MvPolynomial.X s')
    (G : N →ₗ[K] (MvPolynomial σ K ⊗[K] M)) (P : PolynomialModule K N) :
    polySubst K M g (extendMvPoly K G (evalOnePolyAt K N σ (MvPolynomial.X s) P)) =
      extendMvPoly K ((polySubst K M g).comp G)
        (evalOnePolyAt K N τ (MvPolynomial.X s') P) := by
  have hXσ : (MvPolynomial.X s : MvPolynomial σ K[X]) =
      MvPolynomial.map Polynomial.C (MvPolynomial.X s) := by simp
  have hXτ : (MvPolynomial.X s' : MvPolynomial τ K[X]) =
      MvPolynomial.map Polynomial.C (MvPolynomial.X s') := by simp
  rw [hXσ, hXτ]
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single d b =>
    have hpowσ : MvPolynomial.map (Polynomial.C : K →+* K[X]) (MvPolynomial.X s ^ d) =
        MvPolynomial.X s ^ d := by simp
    have hpowτ : MvPolynomial.map (Polynomial.C : K →+* K[X]) (MvPolynomial.X s' ^ d) =
        MvPolynomial.X s' ^ d := by simp
    rw [evalOnePolyAt_map_C_single, evalOnePolyAt_map_C_single, extendMvPoly_tmul,
      extendMvPoly_tmul, LinearMap.comp_apply,
      ← polyEndHom_map_C K M σ (MvPolynomial.X s ^ d), polySubst_polyEndHom,
      hpowσ, map_pow, polySubstAlg_X, hs, ← hpowτ, polyEndHom_map_C]

private def fbToBfEquiv (m : ℕ) :
    Fin (m + 3) × OrdPair (m + 2) ≃ OrdPair (m + 3) × Fin (m + 1) where
  toFun := fun ⟨r, ⟨(q₁, q₂), hq⟩⟩ ↦
    let i := r.succAbove q₁
    let j := r.succAbove q₂
    have hij : i < j := Fin.strictMono_succAbove r hq
    (⟨(i, j), hij⟩,
      (skipTwoEquiv i j hij).symm ⟨r, (Fin.succAbove_ne r q₁).symm, (Fin.succAbove_ne r q₂).symm⟩)
  invFun := fun ⟨⟨(i, j), hij⟩, k⟩ ↦
    let r := skipTwo i j hij k
    let q₁ := (faceEquiv r).symm ⟨i, (skipTwo_ne_left i j hij k).symm⟩
    let q₂ := (faceEquiv r).symm ⟨j, (skipTwo_ne_right i j hij k).symm⟩
    have hq : q₁ < q₂ := by
      have h1 : r.succAbove q₁ = i := Subtype.ext_iff.mp ((faceEquiv r).apply_symm_apply _)
      have h2 : r.succAbove q₂ = j := Subtype.ext_iff.mp ((faceEquiv r).apply_symm_apply _)
      exact (Fin.strictMono_succAbove r).lt_iff_lt.mp (by rw [h1, h2]; exact hij)
    (r, ⟨(q₁, q₂), hq⟩)
  left_inv := by
    rintro ⟨r, ⟨⟨q₁, q₂⟩, hq⟩⟩
    dsimp only
    let i := r.succAbove q₁
    let j := r.succAbove q₂
    have hij : i < j := Fin.strictMono_succAbove r hq
    let r' := skipTwo i j hij ((skipTwoEquiv i j hij).symm
      ⟨r, (Fin.succAbove_ne r q₁).symm, (Fin.succAbove_ne r q₂).symm⟩)
    have hr : r' = r := Subtype.ext_iff.mp ((skipTwoEquiv i j hij).apply_symm_apply _)
    have hface : ∀ {r'' : Fin (m + 3)} (hr'' : r'' = r) {q : Fin (m + 2)}
        (hne : r.succAbove q ≠ r''),
        (faceEquiv r'').symm ⟨r.succAbove q, hne⟩ = q := by
      rintro r'' rfl q hne
      exact (Fin.strictMono_succAbove r'').injective
        (Subtype.ext_iff.mp ((faceEquiv r'').apply_symm_apply _))
    exact Prod.ext hr (Subtype.ext (Prod.ext (hface hr _) (hface hr _)))
  right_inv := by
    rintro ⟨⟨⟨i, j⟩, hij⟩, k⟩
    dsimp only
    let r := skipTwo i j hij k
    let q₁ := (faceEquiv r).symm ⟨i, (skipTwo_ne_left i j hij k).symm⟩
    let q₂ := (faceEquiv r).symm ⟨j, (skipTwo_ne_right i j hij k).symm⟩
    have h1 : r.succAbove q₁ = i := Subtype.ext_iff.mp ((faceEquiv r).apply_symm_apply _)
    have h2 : r.succAbove q₂ = j := Subtype.ext_iff.mp ((faceEquiv r).apply_symm_apply _)
    have hinv : ∀ {i' j' : Fin (m + 3)} (hij' : i' < j') (hi' : i' = i) (hj' : j' = j)
        (hne₁ : r ≠ i') (hne₂ : r ≠ j'),
        (skipTwoEquiv i' j' hij').symm ⟨r, hne₁, hne₂⟩ = k := by
      rintro i' j' hij' rfl rfl hne₁ hne₂
      exact skipTwo_injective i' j' hij'
        (Subtype.ext_iff.mp ((skipTwoEquiv i' j' hij').apply_symm_apply _))
    exact Prod.ext (Subtype.ext (Prod.ext h1 h2))
      (hinv _ h1 h2 (Fin.succAbove_ne r q₁).symm (Fin.succAbove_ne r q₂).symm)

/-- Cancellation of all face-bracket terms with higher-slot bracket-face terms. -/
theorem coboundary_sq_part2 (m : ℕ) (γ : LieConformalCochain K R M m)
    (a : Fin (m + 3) → R) :
    (∑ r : Fin (m + 3), ∑ q : OrdPair (m + 2), termFB K R M m γ a r q) +
      ∑ p : OrdPair (m + 3), ∑ k : Fin (m + 1), termBF K R M m γ a p k.succ = 0 := by
  rw [← Fintype.sum_prod_type (f := fun x : Fin (m + 3) × OrdPair (m + 2) ↦
        termFB K R M m γ a x.1 x.2),
    ← Equiv.sum_comp (fbToBfEquiv m).symm, Fintype.sum_prod_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ⟨⟨i, j⟩, hij⟩ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  let p : OrdPair (m + 3) := ⟨(i, j), hij⟩
  let r : Fin (m + 3) := skipTwo i j hij k
  let q₁ : Fin (m + 2) := (faceEquiv r).symm ⟨i, (skipTwo_ne_left i j hij k).symm⟩
  let q₂ : Fin (m + 2) := (faceEquiv r).symm ⟨j, (skipTwo_ne_right i j hij k).symm⟩
  have h1 : r.succAbove q₁ = i := Subtype.ext_iff.mp ((faceEquiv r).apply_symm_apply _)
  have h2 : r.succAbove q₂ = j := Subtype.ext_iff.mp ((faceEquiv r).apply_symm_apply _)
  have hq : q₁ < q₂ := (Fin.strictMono_succAbove r).lt_iff_lt.mp (by rw [h1, h2]; exact hij)
  let q : OrdPair (m + 2) := ⟨(q₁, q₂), hq⟩
  have hsymm : (fbToBfEquiv m).symm (p, k) = (r, q) := rfl
  rw [hsymm]
  let i' : Fin (m + 2) := ⟨i.val, lt_of_lt_of_le hij (Fin.le_last _)⟩
  let q₁' : Fin (m + 1) := ⟨q₁.val, lt_of_lt_of_le hq (Fin.le_last _)⟩
  have hi'_cast : i'.castSucc = i := rfl
  have hq₁'_cast : q₁'.castSucc = q₁ := rfl
  have hpi : cochainSpectralCoord K (m + 2) i = MvPolynomial.X i' := by
    rw [← hi'_cast, cochainSpectralCoord_castSucc]
  have hpq₁ : cochainSpectralCoord K (m + 1) q₁ = MvPolynomial.X q₁' := by
    rw [← hq₁'_cast, cochainSpectralCoord_castSucc]
  have hskip_eq : r.succAbove ∘ skipTwo q₁ q₂ hq = skipTwo i j hij ∘ k.succAbove := by
    refine eq_of_strictMono_of_subset_range
      ((Fin.strictMono_succAbove r).comp (skipTwo_strictMono q₁ q₂ hq))
      ((skipTwo_strictMono i j hij).comp (Fin.strictMono_succAbove k)) fun t ↦ ?_
    let z := skipTwo i j hij (k.succAbove t)
    have hzr : z ≠ r := fun h ↦ Fin.succAbove_ne k t (skipTwo_injective i j hij h)
    obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hzr
    have hy1 : y ≠ q₁ := fun h ↦ by
      rw [h, h1] at hy; exact skipTwo_ne_left i j hij (k.succAbove t) hy.symm
    have hy2 : y ≠ q₂ := fun h ↦ by
      rw [h, h2] at hy; exact skipTwo_ne_right i j hij (k.succAbove t) hy.symm
    obtain ⟨u, hu⟩ := (skipTwoEquiv q₁ q₂ hq).surjective ⟨y, hy1, hy2⟩
    refine ⟨u, ?_⟩
    have hu_eq : skipTwo q₁ q₂ hq u = y := Subtype.ext_iff.mp hu
    exact (congrArg r.succAbove hu_eq).trans hy
  have hfb_term : termFB K R M m γ a r q =
      (-1 : ℤ) ^ (r.val + q₁.val + q₂.val) •
        extendMvPoly K
          ((evalMapAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) r)
              (LieConformalModule.lsmul (a r))).comp
            ((polySubst K M (cochainFaceSubst K (m + 1) r)).comp
              (lieBracketTailMap K R M m γ (a ∘ r.succAbove) q₁ q₂ hq)))
          (evalOnePolyAt K R (Fin (m + 2)) (cochainSpectralCoord K (m + 2) i)
            (LieConformalAlgebra.bracket (a i) (a j))) := by
    dsimp only [termFB]
    rw [lieBracketTerm_def, map_zsmul, map_zsmul, ← mul_smul]
    have ha_q1 : (a ∘ r.succAbove) q₁ = a i := congrArg a h1
    have ha_q2 : (a ∘ r.succAbove) q₂ = a j := congrArg a h2
    rw [ha_q1, ha_q2, hpq₁, hpi,
      polySubst_extendMvPoly_evalOnePolyAt_X K M (cochainFaceSubst K (m + 1) r) q₁' i'
        (by rw [cochainFaceSubst_apply, hq₁'_cast, h1, hpi]),
      evalMapAt_extendMvPoly_X_comm K M _ i' _ (LieConformalModule.lsmul_partial_right (a r))]
    congr 1; rw [← pow_add, add_assoc]
  have hbf_term : termBF K R M m γ a p k.succ =
      (-1 : ℤ) ^ (i.val + j.val) •
        extendMvPoly K
          (tailOfSlotZero K R M m a p (fun b ↦ lieFaceTerm K R M m γ b k.succ)
            (fun c x y ↦ lieFaceTerm_cons_linear K R M m γ _ k.succ c x y))
          (evalOnePolyAt K R (Fin (m + 2)) (cochainSpectralCoord K (m + 2) i)
            (LieConformalAlgebra.bracket (a i) (a j))) := by
    dsimp only [termBF]
  have htail_eq :
      tailOfSlotZero K R M m a p (fun b ↦ lieFaceTerm K R M m γ b k.succ)
          (fun c x y ↦ lieFaceTerm_cons_linear K R M m γ _ k.succ c x y) =
        (-1 : ℤ) ^ k.succ.val •
          ((evalMapAt K M (Fin (m + 2)) (cochainSpectralCoord K (m + 2) r)
              (LieConformalModule.lsmul (a r))).comp
            ((polySubst K M (cochainFaceSubst K (m + 1) r)).comp
              (lieBracketTailMap K R M m γ (a ∘ r.succAbove) q₁ q₂ hq))) := by
    ext x
    simp only [tailOfSlotZero, LinearMap.coe_mk, AddHom.coe_mk, lieFaceTerm_def,
      LinearMap.smul_apply, LinearMap.comp_apply, map_zsmul, lieBracketTailMap_apply]
    congr 1
    have hk_a : (Fin.cons x (a ∘ skipTwo i j hij) : Fin (m + 2) → R) k.succ = a r := by
      simp [r]
    have hk_comp : Fin.cons x (a ∘ skipTwo i j hij) ∘ k.succ.succAbove =
        Fin.cons x ((a ∘ r.succAbove) ∘ skipTwo q₁ q₂ hq) := by
      ext t; refine Fin.cases rfl (fun s ↦ ?_) t
      have hsucc : k.succ.succAbove s.succ = (k.succAbove s).succ := by
        ext; simp [val_succAbove_eq]
      simp only [Function.comp_apply, hsucc, Fin.cons_succ]
      exact congrArg a (congrFun hskip_eq s).symm
    rw [hk_a, hk_comp]
    symm
    have hcomp_subst :
        polySubst K M (cochainFaceSubst K (m + 1) r)
            (polySubst K M (cochainBracketSubst K m q₁ q₂ hq)
              (γ (Fin.cons x ((a ∘ r.succAbove) ∘ skipTwo q₁ q₂ hq)))) =
          polySubst K M (fun s : Fin m ↦
            polySubstAlg K (cochainFaceSubst K (m + 1) r)
              (cochainBracketSubst K m q₁ q₂ hq s))
            (γ (Fin.cons x ((a ∘ r.succAbove) ∘ skipTwo q₁ q₂ hq))) :=
      polySubst_comp K M _ _ _
    rw [hcomp_subst]
    refine (polySubst_evalMapAt_polySubst_conformal_eq K M _ _ _ _ _
      (LieConformalModule.lsmul (a r)) (LieConformalModule.lsmul_partial_right (a r))
      (polySubstAlg_cochainBracketSubst_succ K i j hij k) (fun s ↦ ?_) _).symm
    cases m with
    | zero => exact Fin.elim0 s
    | succ m' =>
      refine Fin.cases ?_ (fun t ↦ ?_) s
      · have hk0 : k.succ.succAbove (0 : Fin (m' + 1)).castSucc = 0 := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos k)]; rfl
        rw [cochainFaceSubst_apply, hk0,
          show (0 : Fin (m' + 3)) = (0 : Fin (m' + 2)).castSucc from rfl,
          cochainSpectralCoord_castSucc, substPartial_X, polySubstAlg_X,
          cochainBracketSubst_zero, cochainBracketSubst_zero, map_add, map_add,
          substPartial_cochainFaceSubst, substPartial_cochainFaceSubst, h1, h2]
      · have hk_succ : k.succ.succAbove t.succ.castSucc = (k.succAbove t.castSucc).succ := by
          ext; simp [val_succAbove_eq]
        have hlt_m' : t.castSucc < Fin.last m' := Fin.castSucc_lt_last t
        have hrsk_eq : r.succAbove (skipTwo q₁ q₂ hq t.castSucc) =
            skipTwo i j hij (k.succAbove t.castSucc) := congrFun hskip_eq t.castSucc
        have hne_last : (k.succAbove t.castSucc).succ ≠ Fin.last (m' + 2) := by
          intro heq
          have h1' : (k.succAbove t.castSucc).val + 1 = m' + 2 := congrArg Fin.val heq
          have h2' : (k.succAbove t.castSucc).val < m' + 1 :=
            lt_of_lt_of_le (Fin.strictMono_succAbove k hlt_m') (Fin.le_last _)
          omega
        rw [cochainFaceSubst_apply, hk_succ,
          substPartial_cochainSpectralCoord_of_ne_last K (m' + 1) _ _ hne_last,
          polySubstAlg_cochainBracketSubst_succ, cochainBracketSubst_succ,
          substPartial_cochainFaceSubst, hrsk_eq]
  have hpar :
      r.val + q₁.val + q₂.val = i.val + j.val + k.val ∨
        r.val + q₁.val + q₂.val + 2 = i.val + j.val + k.val ∨
        r.val + q₁.val + q₂.val = i.val + j.val + k.val + 2 := by
    have hr_val : r.val =
        if (if k.val < i.val then k.val else k.val + 1) < j.val then
          (if k.val < i.val then k.val else k.val + 1)
        else (if k.val < i.val then k.val else k.val + 1) + 1 := by
      dsimp only [r]
      rw [skipTwo_apply, val_succAbove_eq, val_succAbove_eq, Fin.coe_castPred]
    have hi_val : i.val = if q₁.val < r.val then q₁.val else q₁.val + 1 := by
      conv_lhs => rw [← h1, val_succAbove_eq]
    have hj_val : j.val = if q₂.val < r.val then q₂.val else q₂.val + 1 := by
      conv_lhs => rw [← h2, val_succAbove_eq]
    have hij' : i.val < j.val := hij
    have hq' : q₁.val < q₂.val := hq
    split_ifs at hr_val hi_val hj_val <;> omega
  have hsign : (-1 : ℤ) ^ (r.val + q₁.val + q₂.val) = (-1 : ℤ) ^ (i.val + j.val + k.val) := by
    have h2 : (-1 : ℤ) ^ 2 = 1 := by norm_num
    rcases hpar with h | h | h
    · rw [h]
    · conv_rhs => rw [← h, pow_add, h2, mul_one]
    · conv_lhs => rw [h, pow_add, h2, mul_one]
  rw [hfb_term, hbf_term, htail_eq, extendMvPoly_zsmul_left, ← mul_smul]
  have hneg : (-1 : ℤ) ^ (i.val + j.val) * (-1 : ℤ) ^ k.succ.val =
      -((-1 : ℤ) ^ (r.val + q₁.val + q₂.val)) := by
    rw [← pow_add, Fin.val_succ, ← add_assoc, pow_succ, mul_neg_one, hsign]
  rw [hneg, neg_smul, add_neg_cancel]

end ComplexLemma

end Papers.arxiv_2210_00466
