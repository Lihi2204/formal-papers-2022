module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Brauer's Group
   Equivariant Neural Networks", arXiv:2212.08630 (v2), https://arxiv.org/abs/2212.08630.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08630.BrauerArgument
public import PaperLib.RepresentationTheory.InvariantTheory.SymplecticPairing
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Spanning Set and Basis for Symplectic Group Equivariant Linear Maps

Formalization of all symplectic-group ($Sp(2m)$) results from Section 6 (Theorem 6.7), Appendix
B.2 (Theorem B.2), and Appendix C.2 (Theorem C.2) of Edward Pearce-Crump, *"Brauer's Group
Equivariant Neural Networks"* (`arXiv:2212.08630v2`), unconditionally under standard Lean axioms.

## Main declarations

* `exists_mvPolynomial_symplecticMixed_lt_iff`,
  `exists_mvPolynomial_symplecticCogredient_lt_iff`,
  `not_symplecticCogredient_invariant_dotProduct`, `symplecticSelfDualEquiv`: mixed and pure
  cogredient First Fundamental Theorems for $Sp(2m)$, $Sp(2)$ counterexample, and self-duality.
* `symplecticMixedBracket`, `mixedSymplecticDiagramInvariant`,
  `span_mixedSymplecticDiagramInvariant_eq`, `span_symplecticCogredientLinearInvariant_eq`: mixed
  bracket, $(k, l)$-Brauer diagram invariants, mixed/pure spanning sets, and odd vanishing.
* `symplecticEdgeFactor`, `symplecticDiagramMatrix`, `symplecticDiagramHom`,
  `symplecticSpanningMap`, `symplecticSpanningMap_surjective`: edge factors $\gamma$, diagram
  matrices $F_\beta$, orientation sign-flip counterexample, and surjectivity of $X_{k,2m}^l$.
* `symplecticDiagramMatrix_injective`, `card_range_symplecticDiagramMatrix_of_even`,
  `symplecticSpanningMap_bijective`, `symplecticBasisEquiv`, `symplecticDiagramBasisHom`:
  matrix injectivity and $(l + k - 1)!!$ cardinality for $m \ge 1$, plus Lehrer–Zhang basis
  for $l + k \le 2m$.

## Source correspondence

* Appendix B.2 (Theorem B.2): `skewProduct_eq_neg_dotProduct_J_mulVec`,
  `exists_mvPolynomial_symplecticMixed_lt_iff`, `exists_mvPolynomial_symplecticCogredient_lt_iff`,
  `not_symplecticCogredient_invariant_dotProduct`, `symplecticSelfDualEquiv`.
* Appendix C.2 (Theorem C.2): `symplecticMixedBracket`,
  `mixedSymplecticPermInvariant`, `span_mixedSymplecticPermInvariant_eq`,
  `mixedSymplecticDiagramInvariant`, `span_mixedSymplecticDiagramInvariant_eq`,
  `span_symplecticCogredientLinearInvariant_eq`.
* Section 6, Theorem 6.7 (Eqs. (26)–(30)): `symplecticEdgeFactor`,
  `symplecticDiagramMatrix`, `symplecticDiagramMatrix_reversed_eq_neg`,
  `exists_symplectic_sameRow_swap_neg`, `symplecticDiagramHom`, `symplecticSpanningMap`,
  `symplecticSpanningMap_surjective`, `intertwiningMap_symplectic_subsingleton_of_odd`,
  `range_symplecticDiagramMatrix_eq_empty_of_odd`, `symplecticDiagramMatrix_injective`,
  `card_range_symplecticDiagramMatrix_of_even`, `symplecticSpanningMap_bijective`,
  `symplecticBasisEquiv`, `symplecticDiagramBasisHom`,
  `finrank_intertwiningMap_symplectic_of_even`.

## Formalization notes

* Appendix B.2 / C.2 (Theorems B.2 and C.2): mixed generators describe invariants of the mixed
  contragredient–cogredient action $((\rho_1^{-1})^{\mathsf{T}})^{\otimes l} \otimes
  \rho_1^{\otimes k}$ rather than the pure cogredient action $\rho_1^{\otimes (l+k)}$
  (`not_symplecticCogredient_invariant_dotProduct`); both mixed and pure cogredient versions are
  formalized.
* Section 6, Theorem 6.7 (Eqs. (27)–(28)): swapping $(r_p, u_p) \leftrightarrow (u_p, r_p)$ in a
  same-row block negates $F_\beta$ (`symplecticDiagramMatrix_reversed_eq_neg`); fixing canonical
  left-to-right vertex ordering makes $F_\beta$ single-valued while preserving the linear span
  (`span_symplecticDiagramMatrix_orientation_eq`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_08630

open Matrix Module
open scoped TensorProduct

/-! ### Appendix B.2: First Fundamental Theorem for $Sp(2m)$ and Symplectic Self-Duality -/

/-- Sign identity relating `skewProduct m x y` to `x ⬝ᵥ (Matrix.J (Fin m) ℝ *ᵥ y)`. -/
theorem skewProduct_eq_neg_dotProduct_J_mulVec (m : ℕ) (x y : (Fin m ⊕ Fin m) → ℝ) :
    skewProduct m x y = -(x ⬝ᵥ (Matrix.J (Fin m) ℝ *ᵥ y)) := by
  rw [skewProduct_eq_neg_stdSymplecticBilinForm, TauCeti.stdSymplecticBilinForm_apply]

/-- Identification of `contragredientRep (TauCeti.symplecticGroupToGL ℝ m)` with
`TauCeti.stdSymplecticDualRep ℝ m`. -/
theorem contragredientRep_symplecticGroupToGL (m : ℕ) :
    contragredientRep (TauCeti.symplecticGroupToGL ℝ m) = TauCeti.stdSymplecticDualRep ℝ m := by
  ext g : 1; apply LinearMap.ext; intro u; apply LinearMap.ext; intro v
  rw [contragredientRep_apply_apply, TauCeti.stdSymplecticDualRep_apply,
    Module.Dual.transpose_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply,
    TauCeti.symplecticGroupToGL_coe]

/-- Equivariant self-duality isomorphism `(TauCeti.stdSymplecticRep ℝ m).Equiv
(contragredientRep (TauCeti.symplecticGroupToGL ℝ m))` induced by `stdSymplecticRepToDual`. -/
noncomputable def symplecticSelfDualEquiv (m : ℕ) :
    (TauCeti.stdSymplecticRep ℝ m).Equiv
      (contragredientRep (TauCeti.symplecticGroupToGL ℝ m)) :=
  Representation.Equiv.mk (TauCeti.stdSymplecticRepToDual ℝ m) fun g ↦ by
    rw [contragredientRep_symplecticGroupToGL]
    exact TauCeti.stdSymplecticRepToDual_equivariant ℝ m g

@[simp] theorem symplecticSelfDualEquiv_apply (m : ℕ) (v w : (Fin m ⊕ Fin m) → ℝ) :
    symplecticSelfDualEquiv m v w = -skewProduct m v w := by
  change TauCeti.stdSymplecticRepToDual ℝ m v w = _
  rw [TauCeti.stdSymplecticRepToDual_apply, skewProduct_eq_neg_stdSymplecticBilinForm, neg_neg]

private noncomputable def invSignAlgEquiv {ι : Type*} (φ : ι → MvPolynomial ι ℝ)
    (hφ : ∀ i, MvPolynomial.aeval φ (φ i) = MvPolynomial.X i) :
    MvPolynomial ι ℝ ≃ₐ[ℝ] MvPolynomial ι ℝ :=
  have hcomp : (MvPolynomial.aeval φ).comp (MvPolynomial.aeval φ) = AlgHom.id ℝ _ := by
    apply MvPolynomial.algHom_ext; intro i; simp [hφ i]
  AlgEquiv.ofAlgHom (MvPolynomial.aeval φ) (MvPolynomial.aeval φ) hcomp hcomp

/-- **Mixed contragredient–cogredient First Fundamental Theorem for `Sp(2m)`**:
a real-valued function `f` on `(u_1, …, u_l, v_1, …, v_k)` is a polynomial invariant under
`(u, v) ↦ (fun i ↦ ((g⁻¹ : _) : Matrix _ _ ℝ)ᵀ *ᵥ u i, fun j ↦ (g : Matrix _ _ ℝ) *ᵥ v j)` iff
`f` is a polynomial in `u i ⬝ᵥ v j`, `skewProduct m (u i₁) (u i₂)` (`i₁ < i₂`), and
`skewProduct m (v j₁) (v j₂)` (`j₁ < j₂`). -/
theorem exists_mvPolynomial_symplecticMixed_lt_iff (m l k : ℕ)
    (f : (Fin l → (Fin m ⊕ Fin m) → ℝ) × (Fin k → (Fin m ⊕ Fin m) → ℝ) → ℝ) :
    (∃ Q : MvPolynomial
        ((Fin l × Fin k) ⊕ { p : Fin l × Fin l // p.1 < p.2 } ⊕
          { q : Fin k × Fin k // q.1 < q.2 }) ℝ,
      ∀ (u : Fin l → (Fin m ⊕ Fin m) → ℝ) (v : Fin k → (Fin m ⊕ Fin m) → ℝ),
        f (u, v) = MvPolynomial.eval
          (Sum.elim (fun p : Fin l × Fin k ↦ u p.1 ⬝ᵥ v p.2)
            (Sum.elim
              (fun p : { p : Fin l × Fin l // p.1 < p.2 } ↦ skewProduct m (u p.1.1) (u p.1.2))
              (fun q : { q : Fin k × Fin k // q.1 < q.2 } ↦ skewProduct m (v q.1.1) (v q.1.2))))
          Q) ↔
    (∃ P : MvPolynomial ((Fin m ⊕ Fin m) × (Fin l ⊕ Fin k)) ℝ,
      ∀ (u : Fin l → (Fin m ⊕ Fin m) → ℝ) (v : Fin k → (Fin m ⊕ Fin m) → ℝ),
        f (u, v) = MvPolynomial.eval (fun p ↦ Sum.elim u v p.2 p.1) P) ∧
    (∀ (g : Matrix.symplecticGroup (Fin m) ℝ)
        (u : Fin l → (Fin m ⊕ Fin m) → ℝ) (v : Fin k → (Fin m ⊕ Fin m) → ℝ),
      f (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
          Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ u i,
        fun j ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ v j) = f (u, v)) := by
  let F : Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) ℝ → ℝ :=
    fun Z ↦ f (fun i a ↦ Z a (Sum.inl i), fun j a ↦ Z a (Sum.inr j))
  let toMat (u : Fin l → (Fin m ⊕ Fin m) → ℝ) (v : Fin k → (Fin m ⊕ Fin m) → ℝ) :
      Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) ℝ := Matrix.of fun a c ↦ Sum.elim u v c a
  let evalZ (Z : Matrix (Fin m ⊕ Fin m) (Fin l ⊕ Fin k) ℝ) :=
    Sum.elim (fun p : Fin l × Fin k ↦ (fun a ↦ Z a (Sum.inl p.1)) ⬝ᵥ fun a ↦ Z a (Sum.inr p.2))
      (Sum.elim (fun p : { p : Fin l × Fin l // p.1 < p.2 } ↦
          (fun a ↦ Z a (Sum.inl p.1.1)) ⬝ᵥ Matrix.J (Fin m) ℝ *ᵥ fun a ↦ Z a (Sum.inl p.1.2))
        (fun q : { q : Fin k × Fin k // q.1 < q.2 } ↦
          (fun a ↦ Z a (Sum.inr q.1.1)) ⬝ᵥ Matrix.J (Fin m) ℝ *ᵥ fun a ↦ Z a (Sum.inr q.1.2)))
  let evalUV (u : Fin l → (Fin m ⊕ Fin m) → ℝ) (v : Fin k → (Fin m ⊕ Fin m) → ℝ) :=
    Sum.elim (fun p : Fin l × Fin k ↦ u p.1 ⬝ᵥ v p.2)
      (Sum.elim (fun p : { p : Fin l × Fin l // p.1 < p.2 } ↦ skewProduct m (u p.1.1) (u p.1.2))
        (fun q : { q : Fin k × Fin k // q.1 < q.2 } ↦ skewProduct m (v q.1.1) (v q.1.2)))
  let flip := invSignAlgEquiv
    (Sum.elim (fun p : Fin l × Fin k ↦ (MvPolynomial.X (Sum.inl p) : MvPolynomial _ ℝ))
      (fun s : { p : Fin l × Fin l // p.1 < p.2 } ⊕ { q : Fin k × Fin k // q.1 < q.2 } ↦
        -MvPolynomial.X (Sum.inr s)))
    (by rintro (p | s) <;> simp)
  have hF_toMat (u v) : F (toMat u v) = f (u, v) := by dsimp only [F, toMat]; congr 1
  have hiff := Matrix.exists_mvPolynomial_mixedSymplectic_lt_iff m l k F
  have heval_flip (u v Q) : MvPolynomial.eval (evalUV u v) (flip Q) =
      MvPolynomial.eval (evalZ (toMat u v)) Q := by
    have hcomp : (MvPolynomial.aeval (evalUV u v)).comp flip.toAlgHom =
        MvPolynomial.aeval (evalZ (toMat u v)) := by
      apply MvPolynomial.algHom_ext; rintro (p | p | q) <;>
        simp [evalUV, evalZ, flip, invSignAlgEquiv, toMat, skewProduct_eq_neg_dotProduct_J_mulVec]
    simpa [MvPolynomial.aeval_eq_eval] using AlgHom.congr_fun hcomp Q
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, hQ⟩
    obtain ⟨⟨P, hP⟩, hFinv⟩ := hiff.mp ⟨flip.symm Q, fun Z ↦ by
      let u := fun i a ↦ Z a (Sum.inl i); let v := fun j a ↦ Z a (Sum.inr j)
      have hZ : toMat u v = Z := by ext a (i | j) <;> rfl
      have hfl := heval_flip u v (flip.symm Q)
      rw [AlgEquiv.apply_symm_apply] at hfl; rw [← hZ, hF_toMat, hQ u v]; exact hfl⟩
    exact ⟨⟨P, fun u v ↦ by simpa [toMat, hF_toMat] using hP (toMat u v)⟩,
      fun g u v ↦ by simpa [F, toMat] using hFinv g (toMat u v)⟩
  · rintro ⟨⟨P, hP⟩, hfinv⟩
    obtain ⟨Q₀, hQ₀⟩ := hiff.mpr
      ⟨⟨P, fun Z ↦ by
        simpa [F] using (hP (fun i a ↦ Z a (Sum.inl i)) (fun j a ↦ Z a (Sum.inr j))).trans
          (congrArg (fun x ↦ MvPolynomial.eval x P) (funext fun ⟨a, c⟩ ↦ by cases c <;> rfl))⟩,
       fun g Z ↦ hfinv g (fun i b ↦ Z b (Sum.inl i)) (fun j b ↦ Z b (Sum.inr j))⟩
    exact ⟨flip Q₀, fun u v ↦ by
      rw [← hF_toMat u v, hQ₀ (toMat u v)]; exact (heval_flip u v Q₀).symm⟩

/-- **Pure cogredient First Fundamental Theorem for `Sp(2m)`**:
a function `f` on `d`-tuples `z : Fin d → (Fin m ⊕ Fin m) → ℝ` is a polynomial invariant under
`z ↦ fun a ↦ (g : Matrix _ _ ℝ) *ᵥ z a` iff `f` is a polynomial in `skewProduct m (z a) (z b)`
(`a < b`). -/
theorem exists_mvPolynomial_symplecticCogredient_lt_iff (m d : ℕ)
    (f : (Fin d → (Fin m ⊕ Fin m) → ℝ) → ℝ) :
    (∃ Q : MvPolynomial { p : Fin d × Fin d // p.1 < p.2 } ℝ,
      ∀ z : Fin d → (Fin m ⊕ Fin m) → ℝ,
        f z = MvPolynomial.eval
          (fun p : { p : Fin d × Fin d // p.1 < p.2 } ↦
            skewProduct m (z p.1.1) (z p.1.2)) Q) ↔
    (∃ P : MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ,
      ∀ z : Fin d → (Fin m ⊕ Fin m) → ℝ,
        f z = MvPolynomial.eval (fun p ↦ z p.2 p.1) P) ∧
    (∀ (g : Matrix.symplecticGroup (Fin m) ℝ) (z : Fin d → (Fin m ⊕ Fin m) → ℝ),
      f (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ z i) = f z) := by
  let F : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ → ℝ := fun X ↦ f (fun i a ↦ X a i)
  let toMat (z : Fin d → (Fin m ⊕ Fin m) → ℝ) : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ :=
    Matrix.of fun a i ↦ z i a
  have hiff := Matrix.exists_mvPolynomial_symplecticGram_lt_iff m d F
  have hgram (z : Fin d → (Fin m ⊕ Fin m) → ℝ) (p : { p : Fin d × Fin d // p.1 < p.2 }) :
      ((toMat z)ᵀ * Matrix.J (Fin m) ℝ * toMat z) p.1.1 p.1.2 =
        -skewProduct m (z p.1.1) (z p.1.2) := by
    rw [skewProduct_eq_neg_dotProduct_J_mulVec, neg_neg]
    simp only [toMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  let evalZ (z : Fin d → (Fin m ⊕ Fin m) → ℝ) (p : { p : Fin d × Fin d // p.1 < p.2 }) : ℝ :=
    skewProduct m (z p.1.1) (z p.1.2)
  let evalG (X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ) (p : { p : Fin d × Fin d // p.1 < p.2 }) : ℝ :=
    (Xᵀ * Matrix.J (Fin m) ℝ * X) p.1.1 p.1.2
  let negFlip := invSignAlgEquiv
    (fun p : { p : Fin d × Fin d // p.1 < p.2 } ↦ -MvPolynomial.X p) (by intro p; simp)
  have heval_flip (z Q) : MvPolynomial.eval (evalZ z) (negFlip Q) =
      MvPolynomial.eval (evalG (toMat z)) Q := by
    have hcomp : (MvPolynomial.aeval (evalZ z)).comp negFlip.toAlgHom =
        MvPolynomial.aeval (evalG (toMat z)) := by
      apply MvPolynomial.algHom_ext; intro p
      simp [evalZ, evalG, negFlip, invSignAlgEquiv, hgram z p]
    simpa [MvPolynomial.aeval_eq_eval] using AlgHom.congr_fun hcomp Q
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, hQ⟩
    obtain ⟨⟨P, hP⟩, hFinv⟩ := hiff.mp ⟨negFlip.symm Q, fun X ↦ by
      let z := fun i a ↦ X a i; have hX : toMat z = X := by ext a i; rfl
      have hfl := heval_flip z (negFlip.symm Q)
      rw [AlgEquiv.apply_symm_apply] at hfl; rw [← hX]; change f z = _; rw [hQ z]; exact hfl⟩
    refine ⟨⟨P, fun z ↦ hP (toMat z)⟩, fun g z ↦ ?_⟩
    have hmul : (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * toMat z =
        toMat (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ z i) := by
      ext a i; simp [toMat, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    simpa [F, toMat, hmul] using hFinv g (toMat z)
  · rintro ⟨⟨P, hP⟩, hfinv⟩
    obtain ⟨Q₀, hQ₀⟩ := hiff.mpr ⟨⟨P, fun X ↦ hP _⟩, fun g X ↦ by
      have hmul : (fun i a ↦ ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * X) a i) =
          fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ fun a ↦ X a i := by
        ext i a; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      change f _ = f _; rw [hmul]; exact hfinv g _⟩
    exact ⟨negFlip Q₀, fun z ↦ by
      change F (toMat z) = _; rw [hQ₀ (toMat z)]; exact (heval_flip z Q₀).symm⟩

private def euclideanPairMultilinear (m : ℕ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 ↦ (Fin m ⊕ Fin m) → ℝ) ℝ :=
  (Matrix.mixedSymplecticPairingMultilinear m 1 1 1 rfl 1).domDomCongr finSumFinEquiv

/-- Linear functional on `⨂[ℝ]^2 ((Fin m ⊕ Fin m) → ℝ)` induced by `v_0 ⬝ᵥ v_1`. -/
noncomputable def symplecticEuclideanTensorFunctional (m : ℕ) :
    (⨂[ℝ]^2 ((Fin m ⊕ Fin m) → ℝ)) →ₗ[ℝ] ℝ :=
  PiTensorProduct.lift (euclideanPairMultilinear m)

@[simp]
theorem symplecticEuclideanTensorFunctional_tprod (m : ℕ) (v : Fin 2 → (Fin m ⊕ Fin m) → ℝ) :
    symplecticEuclideanTensorFunctional m (PiTensorProduct.tprod ℝ v) = v 0 ⬝ᵥ v 1 := by
  simp only [symplecticEuclideanTensorFunctional, PiTensorProduct.lift.tprod,
    euclideanPairMultilinear, MultilinearMap.domDomCongr_apply,
    Matrix.mixedSymplecticPairingMultilinear_apply, Fin.prod_univ_one, Fin.val_zero, mul_zero,
    zero_add, Equiv.Perm.coe_one, id_eq, Function.comp_apply, finCongr_apply]
  have h0 : (finSumFinEquiv (m := 1) (n := 1)).symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
  have h1 : (finSumFinEquiv (m := 1) (n := 1)).symm (1 : Fin (1 + 1)) = Sum.inr 0 := by decide
  change Matrix.mixedSymplecticBracket m ((finSumFinEquiv (m := 1) (n := 1)).symm 0)
      (v (finSumFinEquiv ((finSumFinEquiv (m := 1) (n := 1)).symm 0)))
      ((finSumFinEquiv (m := 1) (n := 1)).symm 1)
      (v (finSumFinEquiv ((finSumFinEquiv (m := 1) (n := 1)).symm 1))) = _
  rw [h0, h1, Matrix.mixedSymplecticBracket_inl_inr]; rfl

/-- **Counterexample (mixed vs. pure cogredient `Sp(2)` action)**: at `m = 1` (`n = 2`), `l = 1`,
`k = 1`, `u ⊗ v ↦ u ⬝ᵥ v` on `(ℝ^2)^{⊗ 2}` is NOT invariant under `symplecticTensorRep 1 2`
(`diag(2, 1/2) ∈ Sp(2)` maps `e_1 ⊗ e_1` from `1` to `4 ≠ 1`). -/
theorem not_symplecticCogredient_invariant_dotProduct :
    ¬ IsInvariantMap (symplecticTensorRep 1 2) (symplecticEuclideanTensorFunctional 1) ∧
    ∃ (g : Matrix.symplecticGroup (Fin 1) ℝ) (u v : Fin 1 → (Fin 1 ⊕ Fin 1) → ℝ),
      (((g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *ᵥ u 0) ⬝ᵥ
        ((g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *ᵥ v 0) = 4) ∧ (u 0 ⬝ᵥ v 0 = 1) := by
  let g : Matrix.symplecticGroup (Fin 1) ℝ :=
    ⟨Matrix.fromBlocks ((2 : ℝ) • 1) 0 0 ((2⁻¹ : ℝ) • 1), by
      rw [SymplecticGroup.fromBlocks_mem_iff]; simp⟩
  let e₁ : (Fin 1 ⊕ Fin 1) → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0)
  have he₁ : e₁ ⬝ᵥ e₁ = 1 := by simp [e₁, dotProduct, Fintype.sum_sum_type]
  have hge₁ : ((g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *ᵥ e₁) ⬝ᵥ
      ((g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *ᵥ e₁) = 4 := by
    simp [g, e₁, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]; norm_num
  refine ⟨fun hinv ↦ ?_, ⟨g, fun _ ↦ e₁, fun _ ↦ e₁, hge₁, he₁⟩⟩
  have h := isInvariantMap_iff.mp hinv g (PiTensorProduct.tprod ℝ (fun _ : Fin 2 ↦ e₁))
  rw [symplecticTensorRep_tprod, symplecticEuclideanTensorFunctional_tprod,
    symplecticEuclideanTensorFunctional_tprod, hge₁, he₁] at h
  norm_num at h

/-! ### Appendix C.2: Mixed Symplectic Bracket and Spanning Set of Invariants for $Sp(2m)$ -/

/-- Mixed contragredient–cogredient bracket `[z_1, z_2]` on `(Fin m ⊕ Fin m) → ℝ`: `x ⬝ᵥ y`
across different rows and `skewProduct m x y` within the same row. -/
def symplecticMixedBracket (m : ℕ) {k l : ℕ} (s₁ : Fin l ⊕ Fin k)
    (x : (Fin m ⊕ Fin m) → ℝ) (s₂ : Fin l ⊕ Fin k) (y : (Fin m ⊕ Fin m) → ℝ) : ℝ :=
  match s₁, s₂ with
  | Sum.inl _, Sum.inr _ => x ⬝ᵥ y | Sum.inr _, Sum.inl _ => x ⬝ᵥ y
  | Sum.inl _, Sum.inl _ => skewProduct m x y | Sum.inr _, Sum.inr _ => skewProduct m x y

theorem symplecticMixedBracket_def (m : ℕ) {k l : ℕ} (s₁ : Fin l ⊕ Fin k)
    (x : (Fin m ⊕ Fin m) → ℝ) (s₂ : Fin l ⊕ Fin k) (y : (Fin m ⊕ Fin m) → ℝ) :
    symplecticMixedBracket m s₁ x s₂ y =
      match s₁, s₂ with
      | Sum.inl _, Sum.inr _ => x ⬝ᵥ y | Sum.inr _, Sum.inl _ => x ⬝ᵥ y
      | Sum.inl _, Sum.inl _ => skewProduct m x y
      | Sum.inr _, Sum.inr _ => skewProduct m x y := by rfl

@[simp, grind =] theorem symplecticMixedBracket_inl_inr (m : ℕ) {k l : ℕ} (i : Fin l)
    (x : (Fin m ⊕ Fin m) → ℝ) (j : Fin k) (y : (Fin m ⊕ Fin m) → ℝ) :
    symplecticMixedBracket m (Sum.inl i : Fin l ⊕ Fin k) x (Sum.inr j : Fin l ⊕ Fin k) y =
      x ⬝ᵥ y := by rfl

@[simp, grind =] theorem symplecticMixedBracket_inr_inl (m : ℕ) {k l : ℕ} (j : Fin k)
    (x : (Fin m ⊕ Fin m) → ℝ) (i : Fin l) (y : (Fin m ⊕ Fin m) → ℝ) :
    symplecticMixedBracket m (Sum.inr j : Fin l ⊕ Fin k) x (Sum.inl i : Fin l ⊕ Fin k) y =
      x ⬝ᵥ y := by rfl

@[simp, grind =] theorem symplecticMixedBracket_inl_inl (m : ℕ) {k l : ℕ} (i₁ : Fin l)
    (x : (Fin m ⊕ Fin m) → ℝ) (i₂ : Fin l) (y : (Fin m ⊕ Fin m) → ℝ) :
    symplecticMixedBracket m (Sum.inl i₁ : Fin l ⊕ Fin k) x (Sum.inl i₂ : Fin l ⊕ Fin k) y =
      skewProduct m x y := by rfl

@[simp, grind =] theorem symplecticMixedBracket_inr_inr (m : ℕ) {k l : ℕ} (j₁ : Fin k)
    (x : (Fin m ⊕ Fin m) → ℝ) (j₂ : Fin k) (y : (Fin m ⊕ Fin m) → ℝ) :
    symplecticMixedBracket m (Sum.inr j₁ : Fin l ⊕ Fin k) x (Sum.inr j₂ : Fin l ⊕ Fin k) y =
      skewProduct m x y := by rfl

private def bracketRowSign {k l : ℕ} : Fin l ⊕ Fin k → Fin l ⊕ Fin k → ℝ
  | Sum.inl _, Sum.inr _ | Sum.inr _, Sum.inl _ => 1
  | Sum.inl _, Sum.inl _ | Sum.inr _, Sum.inr _ => -1

private theorem bracketRowSign_mul_self {k l : ℕ} (u v : Fin l ⊕ Fin k) :
    bracketRowSign u v * bracketRowSign u v = 1 := by
  rcases u with _ | _ <;> rcases v with _ | _ <;> simp [bracketRowSign]

private theorem bracketRowSign_pm {k l : ℕ} (u v : Fin l ⊕ Fin k) :
    bracketRowSign u v = 1 ∨ bracketRowSign u v = -1 := by
  rcases u with _ | _ <;> rcases v with _ | _ <;> simp [bracketRowSign]

private theorem symplecticMixedBracket_eq_sign_mul_mixedSymplecticBracket (m : ℕ) {k l : ℕ}
    (s₁ s₂ : Fin l ⊕ Fin k) (x y : (Fin m ⊕ Fin m) → ℝ) :
    symplecticMixedBracket m s₁ x s₂ y =
      bracketRowSign s₁ s₂ * Matrix.mixedSymplecticBracket m s₁ x s₂ y := by
  rcases s₁ with _ | _ <;> rcases s₂ with _ | _ <;>
    simp [bracketRowSign, skewProduct_eq_neg_dotProduct_J_mulVec]

/-- Invariance of `symplecticMixedBracket` under the mixed contragredient–cogredient action of
`Matrix.symplecticGroup (Fin m) ℝ`. -/
theorem symplecticMixedBracket_mixed_invariant (m : ℕ) {k l : ℕ}
    (g : Matrix.symplecticGroup (Fin m) ℝ) (s₁ s₂ : Fin l ⊕ Fin k)
    (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ) :
    symplecticMixedBracket m s₁
        (Sum.elim
          (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ z (Sum.inl i))
          (fun j ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ z (Sum.inr j)) s₁)
        s₂
        (Sum.elim
          (fun i ↦ ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
            Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ z (Sum.inl i))
          (fun j ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ z (Sum.inr j)) s₂) =
      symplecticMixedBracket m s₁ (z s₁) s₂ (z s₂) := by
  rw [symplecticMixedBracket_eq_sign_mul_mixedSymplecticBracket,
    symplecticMixedBracket_eq_sign_mul_mixedSymplecticBracket,
    Matrix.mixedSymplecticBracket_mixedSymplectic_invariant]

private theorem symplecticMixedBracket_add_left (m : ℕ) {k l : ℕ} (s₁ s₂ : Fin l ⊕ Fin k)
    (x₁ x₂ y : (Fin m ⊕ Fin m) → ℝ) :
    symplecticMixedBracket m s₁ (x₁ + x₂) s₂ y =
      symplecticMixedBracket m s₁ x₁ s₂ y + symplecticMixedBracket m s₁ x₂ s₂ y := by
  rcases s₁ with _ | _ <;> rcases s₂ with _ | _ <;>
    simp [add_dotProduct, skewProduct_eq_neg_dotProduct_J_mulVec] <;> ring

private theorem symplecticMixedBracket_add_right (m : ℕ) {k l : ℕ} (s₁ s₂ : Fin l ⊕ Fin k)
    (x y₁ y₂ : (Fin m ⊕ Fin m) → ℝ) :
    symplecticMixedBracket m s₁ x s₂ (y₁ + y₂) =
      symplecticMixedBracket m s₁ x s₂ y₁ + symplecticMixedBracket m s₁ x s₂ y₂ := by
  rcases s₁ with _ | _ <;> rcases s₂ with _ | _ <;>
    simp [Matrix.mulVec_add, dotProduct_add, skewProduct_eq_neg_dotProduct_J_mulVec] <;> ring

private theorem symplecticMixedBracket_smul_left (m : ℕ) {k l : ℕ} (s₁ s₂ : Fin l ⊕ Fin k)
    (c : ℝ) (x y : (Fin m ⊕ Fin m) → ℝ) :
    symplecticMixedBracket m s₁ (c • x) s₂ y = c * symplecticMixedBracket m s₁ x s₂ y := by
  rcases s₁ with _ | _ <;> rcases s₂ with _ | _ <;>
    simp [smul_dotProduct, smul_eq_mul, skewProduct_eq_neg_dotProduct_J_mulVec]

private theorem symplecticMixedBracket_smul_right (m : ℕ) {k l : ℕ} (s₁ s₂ : Fin l ⊕ Fin k)
    (c : ℝ) (x y : (Fin m ⊕ Fin m) → ℝ) :
    symplecticMixedBracket m s₁ x s₂ (c • y) = c * symplecticMixedBracket m s₁ x s₂ y := by
  rcases s₁ with _ | _ <;> rcases s₂ with _ | _ <;>
    simp [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      skewProduct_eq_neg_dotProduct_J_mulVec]

/-- Canonical left-endpoint vertex set `{ a : Fin l ⊕ Fin k | finSumFinEquiv a <
finSumFinEquiv (β.val a) }` of a `$(k, l)$-Brauer diagram` `β`. -/
def brauerUpperVertices {k l : ℕ} (β : BrauerDiagramKL k l) : Finset (Fin l ⊕ Fin k) :=
  Finset.univ.filter fun a ↦ finSumFinEquiv a < finSumFinEquiv (β.val a)

theorem brauerUpperVertices_def {k l : ℕ} (β : BrauerDiagramKL k l) :
    brauerUpperVertices β =
      Finset.univ.filter fun a ↦ finSumFinEquiv a < finSumFinEquiv (β.val a) := by rfl

@[simp] theorem mem_brauerUpperVertices {k l : ℕ} (β : BrauerDiagramKL k l) {a : Fin l ⊕ Fin k} :
    a ∈ brauerUpperVertices β ↔ finSumFinEquiv a < finSumFinEquiv (β.val a) := by
  simp [brauerUpperVertices]

private theorem apply_not_mem_brauerUpperVertices {k l : ℕ} (β : BrauerDiagramKL k l)
    {a : Fin l ⊕ Fin k} (ha : a ∈ brauerUpperVertices β) : β.val a ∉ brauerUpperVertices β := by
  rw [mem_brauerUpperVertices] at ha ⊢; rw [β.apply_apply]; exact lt_asymm ha

private theorem apply_mem_brauerUpperVertices_of_not_mem {k l : ℕ} (β : BrauerDiagramKL k l)
    {a : Fin l ⊕ Fin k} (ha : a ∉ brauerUpperVertices β) : β.val a ∈ brauerUpperVertices β := by
  rw [mem_brauerUpperVertices] at ha ⊢; rw [β.apply_apply]
  exact lt_of_le_of_ne (le_of_not_gt ha) fun h ↦ β.apply_ne a (finSumFinEquiv.injective h)

private theorem brauerUpperVertices_disjoint_map {k l : ℕ} (β : BrauerDiagramKL k l) :
    Disjoint (brauerUpperVertices β) ((brauerUpperVertices β).map ⟨β.val, β.val.injective⟩) := by
  rw [Finset.disjoint_left]; rintro x hx hxl; rcases Finset.mem_map.mp hxl with ⟨a, ha, rfl⟩
  exact apply_not_mem_brauerUpperVertices β ha hx

private theorem brauerUpperVertices_union_map {k l : ℕ} (β : BrauerDiagramKL k l) :
    brauerUpperVertices β ∪ (brauerUpperVertices β).map ⟨β.val, β.val.injective⟩ =
      Finset.univ := by
  ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  by_cases hx : x ∈ brauerUpperVertices β
  · exact Or.inl hx
  · exact Or.inr (Finset.mem_map.mpr
      ⟨β.val x, apply_mem_brauerUpperVertices_of_not_mem β hx, β.apply_apply x⟩)

/-- Twice the number of blocks `(brauerUpperVertices β).card` equals `l + k`. -/
theorem two_mul_card_brauerUpperVertices {k l : ℕ} (β : BrauerDiagramKL k l) :
    2 * (brauerUpperVertices β).card = l + k := by
  have hcard := congrArg Finset.card (brauerUpperVertices_union_map β)
  rw [Finset.card_union_of_disjoint (brauerUpperVertices_disjoint_map β), Finset.card_map,
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard; omega

private theorem prod_univ_eq_prod_brauerUpperVertices {k l : ℕ} {M : Type*} [CommMonoid M]
    (β : BrauerDiagramKL k l) (f : Fin l ⊕ Fin k → M) :
    (∏ s : Fin l ⊕ Fin k, f s) = ∏ a ∈ brauerUpperVertices β, (f a * f (β.val a)) := by
  rw [← brauerUpperVertices_union_map β,
    Finset.prod_union (brauerUpperVertices_disjoint_map β), Finset.prod_map,
    ← Finset.prod_mul_distrib]; rfl

private theorem prod_brauerUpperVertices_update {k l : ℕ} {α : Type*}
    [DecidableEq (Fin l ⊕ Fin k)] (β : BrauerDiagramKL k l) (B : Fin l ⊕ Fin k → α → α → ℝ)
    (z : Fin l ⊕ Fin k → α) (i : Fin l ⊕ Fin k) (w : α) :
    (∏ a ∈ brauerUpperVertices β,
        B a (Function.update z i w a) (Function.update z i w (β.val a))) =
      if i ∈ brauerUpperVertices β then
        B i w (z (β.val i)) * ∏ a ∈ (brauerUpperVertices β).erase i, B a (z a) (z (β.val a))
      else B (β.val i) (z (β.val i)) w *
        ∏ a ∈ (brauerUpperVertices β).erase (β.val i), B a (z a) (z (β.val a)) := by
  by_cases hi : i ∈ brauerUpperVertices β
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), ← Finset.mul_prod_erase _ _ hi]; congr 1
    · rw [Function.update_self, Function.update_of_ne (β.apply_ne i)]
    · refine Finset.prod_congr rfl fun a ha ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ha), Function.update_of_ne (fun h ↦
        apply_not_mem_brauerUpperVertices β (Finset.mem_of_mem_erase ha) (by rw [h]; exact hi))]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    have hbi := apply_mem_brauerUpperVertices_of_not_mem β hi
    rw [← Finset.mul_prod_erase _ _ hbi]; congr 1
    · rw [Function.update_of_ne (β.apply_ne i), β.apply_apply, Function.update_self]
    · refine Finset.prod_congr rfl fun a ha ↦ ?_
      rw [Function.update_of_ne (fun h ↦ hi (by rw [← h]; exact Finset.mem_of_mem_erase ha)),
        Function.update_of_ne (fun h ↦ Finset.ne_of_mem_erase ha (by rw [← h, β.apply_apply]))]

/-- Mixed `Sp(2m)`-invariant multilinear form associated with a `$(k, l)$-Brauer diagram` `β`. -/
def mixedSymplecticDiagramInvariant (m k l : ℕ) (β : BrauerDiagramKL k l) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → ℝ) ℝ where
  toFun z := ∏ a ∈ brauerUpperVertices β, symplecticMixedBracket m a (z a) (β.val a) (z (β.val a))
  map_update_add' := fun {d} z i x y ↦ by
    let B (a : Fin l ⊕ Fin k) u w := symplecticMixedBracket m a u (β.val a) w
    rw [@prod_brauerUpperVertices_update k l _ d β B z i (x + y),
      @prod_brauerUpperVertices_update k l _ d β B z i x,
      @prod_brauerUpperVertices_update k l _ d β B z i y]
    split_ifs <;>
      simp only [B, symplecticMixedBracket_add_left, symplecticMixedBracket_add_right] <;> ring
  map_update_smul' := fun {d} z i c x ↦ by
    let B (a : Fin l ⊕ Fin k) u w := symplecticMixedBracket m a u (β.val a) w
    rw [@prod_brauerUpperVertices_update k l _ d β B z i (c • x),
      @prod_brauerUpperVertices_update k l _ d β B z i x]
    split_ifs <;> simp only [B, symplecticMixedBracket_smul_left,
      symplecticMixedBracket_smul_right, RingHom.id_apply, smul_eq_mul] <;> ring

theorem mixedSymplecticDiagramInvariant_def (m k l : ℕ) (β : BrauerDiagramKL k l)
    (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticDiagramInvariant m k l β z =
      ∏ a ∈ brauerUpperVertices β,
        symplecticMixedBracket m a (z a) (β.val a) (z (β.val a)) := by rfl

@[simp] theorem mixedSymplecticDiagramInvariant_apply (m k l : ℕ) (β : BrauerDiagramKL k l)
    (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticDiagramInvariant m k l β z =
      ∏ a ∈ brauerUpperVertices β,
        symplecticMixedBracket m a (z a) (β.val a) (z (β.val a)) := by rfl

/-- Every `mixedSymplecticDiagramInvariant m k l β` belongs to
`symplecticMixedMultilinearInvariants m k l`. -/
theorem mixedSymplecticDiagramInvariant_mem_invariants (m k l : ℕ) (β : BrauerDiagramKL k l) :
    mixedSymplecticDiagramInvariant m k l β ∈ symplecticMixedMultilinearInvariants m k l := by
  rw [mem_symplecticMixedMultilinearInvariants_iff]; intro g z
  simp only [mixedSymplecticDiagramInvariant_apply]
  exact Finset.prod_congr rfl fun a _ ↦ symplecticMixedBracket_mixed_invariant m g a (β.val a) z

/-- Permutation-indexed mixed `Sp(2m)`-invariant form `[z(1), z(2)] ⋯ [z(2p-1), z(2p)]`
constructed using `symplecticMixedBracket`. -/
def mixedSymplecticPermInvariant (m k l p : ℕ) (h : 2 * p = l + k)
    (σ : Equiv.Perm (Fin (2 * p))) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → ℝ) ℝ :=
  (∏ r : Fin p,
    bracketRowSign ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1, by omega⟩))
      ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1 + 1, by omega⟩))) •
    Matrix.mixedSymplecticPairingMultilinear m l k p h σ

@[simp] theorem mixedSymplecticPermInvariant_apply (m k l p : ℕ) (h : 2 * p = l + k)
    (σ : Equiv.Perm (Fin (2 * p))) (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ) :
    mixedSymplecticPermInvariant m k l p h σ z =
      ∏ r : Fin p,
        symplecticMixedBracket m
          ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1, by omega⟩))
          (z ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1, by omega⟩)))
          ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1 + 1, by omega⟩))
          (z ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1 + 1, by omega⟩))) := by
  simp only [mixedSymplecticPermInvariant, smul_apply, smul_eq_mul,
    Matrix.mixedSymplecticPairingMultilinear_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r _ ↦
    (symplecticMixedBracket_eq_sign_mul_mixedSymplecticBracket m _ _ _ _).symm

private def stdPairFun (p : ℕ) (t : Fin (2 * p)) : Fin (2 * p) :=
  if h : t.1 % 2 = 0 then ⟨t.1 + 1, by have := t.isLt; omega⟩
  else ⟨t.1 - 1, by have := t.isLt; omega⟩

private theorem stdPairFun_involutive (p : ℕ) : Function.Involutive (stdPairFun p) := fun t ↦ by
  have ht := t.isLt; by_cases h0 : t.1 % 2 = 0
  · have h1 : (t.1 + 1) % 2 ≠ 0 := by omega
    simp only [stdPairFun, h0, ↓reduceDIte, h1]; exact Fin.ext (by simp)
  · have hpos : 1 ≤ t.1 := Nat.pos_of_ne_zero fun hz ↦ h0 (by simp [hz])
    have h1 : (t.1 - 1) % 2 = 0 := by omega
    simp only [stdPairFun, h0, ↓reduceDIte, h1]; exact Fin.ext (by simp; omega)

private theorem stdPairFun_ne (p : ℕ) (t : Fin (2 * p)) : stdPairFun p t ≠ t := fun heq ↦ by
  have hv := congrArg Fin.val heq; by_cases h : t.1 % 2 = 0
  · simp only [stdPairFun, h, ↓reduceDIte] at hv; omega
  · have hpos : 1 ≤ t.1 := Nat.pos_of_ne_zero fun hz ↦ h (by simp [hz])
    simp only [stdPairFun, h, ↓reduceDIte] at hv; omega

private def stdPairMatching (p : ℕ) : TauCeti.PerfectMatching (Fin (2 * p)) :=
  TauCeti.PerfectMatching.ofInvolutive (stdPairFun_involutive p) (stdPairFun_ne p)

private theorem stdPairMatching_even {p : ℕ} (r : Fin p) :
    (stdPairMatching p).val ⟨2 * r.1, by omega⟩ = ⟨2 * r.1 + 1, by omega⟩ := by
  have h0 : (2 * r.1) % 2 = 0 := by omega
  simp only [stdPairMatching, TauCeti.PerfectMatching.ofInvolutive_apply, stdPairFun, h0,
    ↓reduceDIte]

private theorem exists_brauerUpperEquiv_of_perm (k l p : ℕ) (h : 2 * p = l + k)
    (σ : Equiv.Perm (Fin (2 * p))) :
    ∃ (β : BrauerDiagramKL k l) (eTop : Fin p ≃ brauerUpperVertices β),
      ∀ r : Fin p,
        ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1, by omega⟩) = (eTop r).1 ∧
          (finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1 + 1, by omega⟩) = β.val (eTop r).1) ∨
        ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1, by omega⟩) = β.val (eTop r).1 ∧
          (finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1 + 1, by omega⟩) = (eTop r).1) := by
  let ψ : Fin (2 * p) ≃ Fin l ⊕ Fin k := σ.trans ((finCongr h).trans finSumFinEquiv.symm)
  let β : BrauerDiagramKL k l := TauCeti.PerfectMatching.congr ψ (stdPairMatching p)
  have hpair (r : Fin p) : β.val (ψ ⟨2 * r.1, by omega⟩) = ψ ⟨2 * r.1 + 1, by omega⟩ := by
    rw [TauCeti.PerfectMatching.congr_val_apply_apply, stdPairMatching_even]
  let topOf : Fin p → brauerUpperVertices β := fun r ↦
    let u := ψ ⟨2 * r.1, by omega⟩; let v := ψ ⟨2 * r.1 + 1, by omega⟩
    if huv : finSumFinEquiv u < finSumFinEquiv v then
      ⟨u, (mem_brauerUpperVertices β).mpr (by rw [hpair r]; exact huv)⟩
    else ⟨v, by
      have hba : β.val u = v := hpair r
      exact hba ▸ apply_mem_brauerUpperVertices_of_not_mem β
        (fun hmem ↦ huv (hba ▸ (mem_brauerUpperVertices β).mp hmem))⟩
  have htop_inj : Function.Injective topOf := fun r₁ r₂ heq ↦ by
    have hval := congrArg Subtype.val heq; dsimp only [topOf] at hval
    split_ifs at hval <;>
      · have hv := congrArg Fin.val (ψ.injective hval); exact Fin.ext (by simp at hv; omega)
  have hcard : Fintype.card (Fin p) = Fintype.card (brauerUpperVertices β) := by
    rw [Fintype.card_fin, Fintype.card_coe]; have h2 := two_mul_card_brauerUpperVertices β; omega
  refine ⟨β, Equiv.ofBijective topOf
    ((Fintype.bijective_iff_injective_and_card topOf).mpr ⟨htop_inj, hcard⟩), fun r ↦ ?_⟩
  change (ψ ⟨2 * r.1, by omega⟩ = (topOf r).1 ∧ ψ ⟨2 * r.1 + 1, by omega⟩ = β.val (topOf r).1) ∨
    (ψ ⟨2 * r.1, by omega⟩ = β.val (topOf r).1 ∧ ψ ⟨2 * r.1 + 1, by omega⟩ = (topOf r).1)
  dsimp only [topOf]; split_ifs
  · exact Or.inl ⟨rfl, (hpair r).symm⟩
  · exact Or.inr ⟨(β.apply_eq_of_apply_eq (hpair r)).symm, rfl⟩

private theorem prod_sign_eq_one_or_neg_one {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) : (∏ i : ι, f i) = 1 ∨ (∏ i : ι, f i) = -1 := by
  classical
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact Or.inl Finset.prod_empty
  | cons a s ha ih =>
    rw [Finset.prod_cons]; rcases hf a with h | h <;> rcases ih with g | g <;> simp [h, g]

private theorem mixedSymplecticBracket_swap_eq (m : ℕ) {k l : ℕ} (a b : Fin l ⊕ Fin k)
    (x y : (Fin m ⊕ Fin m) → ℝ) :
    Matrix.mixedSymplecticBracket m b y a x = symplecticMixedBracket m a x b y := by
  cases a <;> cases b <;> simp only [Matrix.mixedSymplecticBracket_inl_inr,
    Matrix.mixedSymplecticBracket_inr_inl, Matrix.mixedSymplecticBracket_inl_inl,
    Matrix.mixedSymplecticBracket_inr_inr, symplecticMixedBracket_inl_inr,
    symplecticMixedBracket_inr_inl, symplecticMixedBracket_inl_inl,
    symplecticMixedBracket_inr_inr]
  · have h := skewProduct_swap m y x
    simp only [skewProduct_eq_neg_dotProduct_J_mulVec] at h ⊢; linarith
  · exact dotProduct_comm y x
  · exact dotProduct_comm y x
  · have h := skewProduct_swap m y x
    simp only [skewProduct_eq_neg_dotProduct_J_mulVec] at h ⊢; linarith

private theorem exists_brauerDiagram_of_mixedSymplecticPairing (m k l p : ℕ)
    (h : 2 * p = l + k) (σ : Equiv.Perm (Fin (2 * p))) :
    ∃ (β : BrauerDiagramKL k l) (s : ℝ), (s = 1 ∨ s = -1) ∧
      Matrix.mixedSymplecticPairingMultilinear m l k p h σ =
        s • mixedSymplecticDiagramInvariant m k l β := by
  obtain ⟨β, eTop, heTop⟩ := exists_brauerUpperEquiv_of_perm k l p h σ
  let sgnOf (r : Fin p) : ℝ :=
    if (finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1, by omega⟩) = (eTop r).1 then
      bracketRowSign ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1, by omega⟩))
        ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1 + 1, by omega⟩))
    else 1
  have hsgn_pm : ∀ r, sgnOf r = 1 ∨ sgnOf r = -1 := fun r ↦ by
    dsimp only [sgnOf]; split_ifs; exacts [bracketRowSign_pm _ _, Or.inl rfl]
  refine ⟨β, ∏ r : Fin p, sgnOf r, prod_sign_eq_one_or_neg_one sgnOf hsgn_pm, ?_⟩; ext z
  rw [Matrix.mixedSymplecticPairingMultilinear_apply, smul_apply, smul_eq_mul,
    mixedSymplecticDiagramInvariant_apply, ← Finset.prod_coe_sort (brauerUpperVertices β),
    ← Fintype.prod_equiv eTop _ _ (fun _ ↦ rfl), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rcases heTop r with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hsgn : sgnOf r = bracketRowSign (eTop r).1 (β.val (eTop r).1) := by
      dsimp only [sgnOf]; rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hu hne), hu, hv]
    rw [hsgn, hu, hv, symplecticMixedBracket_eq_sign_mul_mixedSymplecticBracket,
      ← mul_assoc, bracketRowSign_mul_self, one_mul]
  · have hsgn : sgnOf r = 1 :=
      ite_eq_right_iff.mpr (fun heq ↦ absurd (hu ▸ heq) (β.apply_ne _))
    rw [hsgn, one_mul, hu, hv]
    exact mixedSymplecticBracket_swap_eq m (eTop r).1 (β.val (eTop r).1) _ _

/-- **Spanning set of mixed `Sp(2m)`-invariants (Brauer-diagram form)**:
the `(k, l)`-Brauer diagram multilinear invariants `mixedSymplecticDiagramInvariant m k l β` span
`symplecticMixedMultilinearInvariants m k l`. -/
theorem span_mixedSymplecticDiagramInvariant_eq (m k l : ℕ) :
    Submodule.span ℝ (Set.range (mixedSymplecticDiagramInvariant m k l)) =
      symplecticMixedMultilinearInvariants m k l := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨β, rfl⟩
    exact mixedSymplecticDiagramInvariant_mem_invariants m k l β
  · intro M hM
    rw [mem_symplecticMixedMultilinearInvariants_iff,
      ← Matrix.multilinearMap_mem_span_mixedSymplecticPairingSet_iff] at hM
    refine (Submodule.span_le.mpr fun T hT ↦ ?_) hM
    rw [Matrix.mixedSymplecticPairingSet_def] at hT; rcases hT with ⟨p, h, σ, rfl⟩
    obtain ⟨β, s, -, hs⟩ := exists_brauerDiagram_of_mixedSymplecticPairing m k l p h σ
    rw [hs]; exact Submodule.smul_mem _ s (Submodule.subset_span ⟨β, rfl⟩)

/-- **Spanning set of mixed `Sp(2m)`-invariants (permutation form)**:
the permutation-indexed bracket products `mixedSymplecticPermInvariant m k l p h σ` span
`symplecticMixedMultilinearInvariants m k l`. -/
theorem span_mixedSymplecticPermInvariant_eq (m k l : ℕ) :
    Submodule.span ℝ
        { M | ∃ (p : ℕ) (h : 2 * p = l + k) (σ : Equiv.Perm (Fin (2 * p))),
            M = mixedSymplecticPermInvariant m k l p h σ } =
      symplecticMixedMultilinearInvariants m k l := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨p, h, σ, rfl⟩
    change mixedSymplecticPermInvariant m k l p h σ ∈ symplecticMixedMultilinearInvariants m k l
    rw [mem_symplecticMixedMultilinearInvariants_iff]; intro g z
    simp only [mixedSymplecticPermInvariant_apply]
    exact Finset.prod_congr rfl fun r _ ↦ symplecticMixedBracket_mixed_invariant m g _ _ z
  · intro M hM
    rw [mem_symplecticMixedMultilinearInvariants_iff,
      ← Matrix.multilinearMap_mem_span_mixedSymplecticPairingSet_iff] at hM
    refine (Submodule.span_le.mpr fun T hT ↦ ?_) hM
    rw [Matrix.mixedSymplecticPairingSet_def] at hT; rcases hT with ⟨p, h, σ, rfl⟩
    let sgn : ℝ := ∏ r : Fin p,
      bracketRowSign ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1, by omega⟩))
        ((finSumFinEquiv.symm ∘ finCongr h) (σ ⟨2 * r.1 + 1, by omega⟩))
    have hsgn_sq : sgn * sgn = 1 := by
      dsimp only [sgn]; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun r _ ↦ bracketRowSign_mul_self _ _
    have heq : Matrix.mixedSymplecticPairingMultilinear m l k p h σ =
        sgn • mixedSymplecticPermInvariant m k l p h σ := by
      change _ = sgn • (sgn • Matrix.mixedSymplecticPairingMultilinear m l k p h σ)
      rw [smul_smul, hsgn_sq, one_smul]
    rw [heq]; exact Submodule.smul_mem _ sgn (Submodule.subset_span ⟨p, h, σ, rfl⟩)

/-- When `l + k` is odd, no `(k, l)`-Brauer diagram invariants exist (`Set.range = ∅`). -/
theorem range_mixedSymplecticDiagramInvariant_eq_empty_of_odd {k l : ℕ} (m : ℕ)
    (hodd : Odd (l + k)) : Set.range (mixedSymplecticDiagramInvariant m k l) = ∅ := by
  have := isEmpty_brauerDiagramKL_of_odd hodd; exact Set.range_eq_empty _

/-- When `l + k` is odd, every mixed `Sp(2m)`-invariant multilinear form vanishes. -/
theorem symplecticMixedMultilinearInvariants_eq_bot_of_odd {k l : ℕ} (m : ℕ)
    (hodd : Odd (l + k)) : symplecticMixedMultilinearInvariants m k l = ⊥ := by
  rw [← span_mixedSymplecticDiagramInvariant_eq,
    range_mixedSymplecticDiagramInvariant_eq_empty_of_odd m hodd, Submodule.span_empty]

/-- Pure cogredient `Sp(2m)`-invariant `(l + k)`-multilinear form indexed by a `(k, l)`-Brauer
diagram `β`, evaluating `v : Fin (l + k) → (Fin m ⊕ Fin m) → ℝ` via pure `skewProduct m` pairings.
-/
def symplecticCogredientDiagramMultilinear (m k l : ℕ) (β : BrauerDiagramKL k l) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (l + k) ↦ (Fin m ⊕ Fin m) → ℝ) ℝ :=
  (mixedSymplecticDiagramInvariant m 0 (l + k)
      (TauCeti.PerfectMatching.congr
        (finSumFinEquiv.trans (Equiv.sumEmpty (Fin (l + k)) (Fin 0)).symm) β)).domDomCongr
    (Equiv.sumEmpty (Fin (l + k)) (Fin 0))

@[simp] theorem symplecticCogredientDiagramMultilinear_apply (m k l : ℕ) (β : BrauerDiagramKL k l)
    (v : Fin (l + k) → (Fin m ⊕ Fin m) → ℝ) :
    symplecticCogredientDiagramMultilinear m k l β v =
      ∏ a ∈ brauerUpperVertices β,
        skewProduct m (v (finSumFinEquiv a)) (v (finSumFinEquiv (β.val a))) := by
  let ψ : Fin l ⊕ Fin k ≃ Fin (l + k) ⊕ Fin 0 :=
    finSumFinEquiv.trans (Equiv.sumEmpty (Fin (l + k)) (Fin 0)).symm
  let β' : BrauerDiagramKL 0 (l + k) := TauCeti.PerfectMatching.congr ψ β
  have hψ (x : Fin l ⊕ Fin k) : finSumFinEquiv (ψ x) = finSumFinEquiv x := by
    change finSumFinEquiv (Sum.inl (finSumFinEquiv x) : Fin (l + k) ⊕ Fin 0) = _
    rw [finSumFinEquiv_apply_left]; exact Fin.ext rfl
  have hupper : brauerUpperVertices β' = (brauerUpperVertices β).map ψ.toEmbedding := by
    ext y; rw [Finset.mem_map]; refine ⟨fun hy ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := ψ.surjective y; rw [mem_brauerUpperVertices] at hy
      have hcon := TauCeti.PerfectMatching.congr_val_apply_apply ψ β x
      change finSumFinEquiv (ψ x) < finSumFinEquiv (β'.val (ψ x)) at hy
      rw [hcon, hψ, hψ] at hy; exact ⟨x, (mem_brauerUpperVertices β).mpr hy, rfl⟩
    · subst hxy; rw [mem_brauerUpperVertices] at hx ⊢
      have hcon := TauCeti.PerfectMatching.congr_val_apply_apply ψ β x
      change finSumFinEquiv (ψ x) < finSumFinEquiv (β'.val (ψ x))
      rw [hcon, hψ, hψ]; exact hx
  change mixedSymplecticDiagramInvariant m 0 (l + k) β'
    (fun s ↦ v (Equiv.sumEmpty (Fin (l + k)) (Fin 0) s)) = _
  rw [mixedSymplecticDiagramInvariant_apply, hupper, Finset.prod_map]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  change symplecticMixedBracket m (ψ a) (v (Equiv.sumEmpty _ _ (ψ a))) (β'.val (ψ a))
    (v (Equiv.sumEmpty _ _ (β'.val (ψ a)))) = _
  rw [TauCeti.PerfectMatching.congr_val_apply_apply ψ β a]
  exact symplecticMixedBracket_inl_inl m _ _ _ _

/-- Pure cogredient `Sp(2m)`-invariant linear functional `⨂[ℝ]^(l + k) ((Fin m ⊕ Fin m) → ℝ) →ₗ[ℝ]
ℝ` induced by `symplecticCogredientDiagramMultilinear m k l β`. -/
noncomputable def symplecticCogredientDiagramLinear (m k l : ℕ) (β : BrauerDiagramKL k l) :
    (⨂[ℝ]^(l + k) ((Fin m ⊕ Fin m) → ℝ)) →ₗ[ℝ] ℝ :=
  PiTensorProduct.lift (symplecticCogredientDiagramMultilinear m k l β)

@[simp] theorem symplecticCogredientDiagramLinear_tprod (m k l : ℕ) (β : BrauerDiagramKL k l)
    (v : Fin (l + k) → (Fin m ⊕ Fin m) → ℝ) :
    symplecticCogredientDiagramLinear m k l β (PiTensorProduct.tprod ℝ v) =
      ∏ a ∈ brauerUpperVertices β,
        skewProduct m (v (finSumFinEquiv a)) (v (finSumFinEquiv (β.val a))) := by
  rw [symplecticCogredientDiagramLinear, PiTensorProduct.lift.tprod,
    symplecticCogredientDiagramMultilinear_apply]

/-- **Pure cogredient linear-invariant spanning theorem for `Sp(2m)`**:
the linear functionals `symplecticCogredientDiagramLinear m k l β` span `Sp(2m)`-invariant
linear functionals on `⨂[ℝ]^(l + k) ((Fin m ⊕ Fin m) → ℝ)`. -/
theorem span_symplecticCogredientLinearInvariant_eq (m k l : ℕ) :
    Submodule.span ℝ (Set.range (symplecticCogredientDiagramLinear m k l)) =
      homLinearSubmodule (symplecticTensorRep m (l + k))
        (Representation.trivial ℝ (Matrix.symplecticGroup (Fin m) ℝ) ℝ) := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨β, rfl⟩
    change symplecticCogredientDiagramLinear m k l β ∈ homLinearSubmodule _ _
    rw [mem_homLinearSubmodule_iff, isEquivariantMap_iff]; intro g x
    have heq : symplecticCogredientDiagramLinear m k l β ∘ₗ symplecticTensorRep m (l + k) g =
        symplecticCogredientDiagramLinear m k l β := by
      apply PiTensorProduct.ext; ext v
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        symplecticTensorRep_tprod, symplecticCogredientDiagramLinear_tprod]
      exact Finset.prod_congr rfl fun a _ ↦ (mem_symplecticGroup_iff_skewProduct.mp g.2) _ _
    simpa [Representation.trivial_apply] using LinearMap.congr_fun heq x
  · intro L hL
    rw [mem_homLinearSubmodule_iff, isEquivariantMap_iff] at hL
    let T := PiTensorProduct.lift.symm L
    have hT_inv (g : Matrix.symplecticGroup (Fin m) ℝ) (v : Fin (l + k) → (Fin m ⊕ Fin m) → ℝ) :
        T (fun i ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ v i) = T v := by
      have hg := hL g (PiTensorProduct.tprod ℝ v)
      rw [symplecticTensorRep_tprod, Representation.trivial_apply] at hg
      simpa [T, PiTensorProduct.lift_symm] using hg
    have hT_span :=
      (Matrix.multilinearMap_mem_span_evenSymplecticPairingSet_iff m (l + k) T).mpr hT_inv
    rw [← PiTensorProduct.lift.apply_symm_apply L]
    change PiTensorProduct.lift T ∈
      Submodule.span ℝ (Set.range (symplecticCogredientDiagramLinear m k l))
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hT_span
    intro x hx; rw [Matrix.evenSymplecticPairingSet_def] at hx; rcases hx with ⟨p, hp, σ, rfl⟩
    obtain ⟨β, eTop, heTop⟩ := exists_brauerUpperEquiv_of_perm k l p hp σ
    let sgnOf (r : Fin p) : ℝ :=
      if (finSumFinEquiv.symm ∘ finCongr hp) (σ ⟨2 * r.1, by omega⟩) = (eTop r).1
      then -1 else 1
    have hlift : PiTensorProduct.lift
        ((Matrix.symplecticPairingMultilinear m p σ).domDomCongr (finCongr hp)) =
        (∏ r : Fin p, sgnOf r) • symplecticCogredientDiagramLinear m k l β := by
      apply PiTensorProduct.ext; ext v
      simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.lift.tprod,
        MultilinearMap.domDomCongr_apply, Matrix.symplecticPairingMultilinear_apply,
        LinearMap.smul_apply, smul_eq_mul, symplecticCogredientDiagramLinear_tprod,
        ← Finset.prod_coe_sort (brauerUpperVertices β),
        ← Fintype.prod_equiv eTop _ _ (fun _ ↦ rfl), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hfu : finCongr hp (σ ⟨2 * r.1, by omega⟩) =
          finSumFinEquiv ((finSumFinEquiv.symm ∘ finCongr hp) (σ ⟨2 * r.1, by omega⟩)) := by
        simp
      have hfv : finCongr hp (σ ⟨2 * r.1 + 1, by omega⟩) =
          finSumFinEquiv ((finSumFinEquiv.symm ∘ finCongr hp) (σ ⟨2 * r.1 + 1, by omega⟩)) := by
        simp
      rw [hfu, hfv, ← neg_neg (v _ ⬝ᵥ _), ← skewProduct_eq_neg_dotProduct_J_mulVec]
      rcases heTop r with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hsgn : sgnOf r = -1 := ite_eq_left_iff.mpr (fun hne ↦ absurd hu hne)
        rw [hsgn, hu, hv, neg_mul, one_mul]
      · have hsgn : sgnOf r = 1 :=
          ite_eq_right_iff.mpr (fun heq ↦ absurd (hu ▸ heq) (β.apply_ne _))
        rw [hsgn, hu, hv, one_mul, skewProduct_swap, neg_neg]
    rw [hlift]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)

/-- When `l + k` is odd, every pure cogredient `Sp(2m)`-invariant linear functional on
`⨂[ℝ]^(l + k) ((Fin m ⊕ Fin m) → ℝ)` vanishes. -/
theorem symplecticCogredientLinearInvariants_eq_bot_of_odd {k l : ℕ} (m : ℕ)
    (hodd : Odd (l + k)) :
    homLinearSubmodule (symplecticTensorRep m (l + k))
        (Representation.trivial ℝ (Matrix.symplecticGroup (Fin m) ℝ) ℝ) = ⊥ := by
  have := isEmpty_brauerDiagramKL_of_odd hodd
  rw [← span_symplecticCogredientLinearInvariant_eq, Set.range_eq_empty, Submodule.span_empty]

/-! ### Section 6, Theorem 6.7: Symplectic Diagram Matrices, Surjectivity, Injectivity, Basis -/

/-- Edge factor `γ` on `Fin l ⊕ Fin k`: Kronecker delta `δ_{ia, ib}` across different rows and
`symplecticEpsilon m ia ib` within the same row. -/
def symplecticEdgeFactor (m : ℕ) {k l : ℕ} (a b : Fin l ⊕ Fin k)
    (ia ib : Fin m ⊕ Fin m) : ℝ :=
  match a, b with
  | Sum.inl _, Sum.inr _ | Sum.inr _, Sum.inl _ => if ia = ib then 1 else 0
  | Sum.inl _, Sum.inl _ | Sum.inr _, Sum.inr _ => symplecticEpsilon m ia ib

theorem symplecticEdgeFactor_def (m : ℕ) {k l : ℕ} (a b : Fin l ⊕ Fin k)
    (ia ib : Fin m ⊕ Fin m) :
    symplecticEdgeFactor m a b ia ib =
      match a, b with
      | Sum.inl _, Sum.inr _ | Sum.inr _, Sum.inl _ => if ia = ib then 1 else 0
      | Sum.inl _, Sum.inl _ | Sum.inr _, Sum.inr _ => symplecticEpsilon m ia ib := by rfl

@[simp, grind =] theorem symplecticEdgeFactor_inl_inr (m : ℕ) {k l : ℕ} (i : Fin l) (j : Fin k)
    (ia ib : Fin m ⊕ Fin m) :
    symplecticEdgeFactor m (Sum.inl i : Fin l ⊕ Fin k) (Sum.inr j : Fin l ⊕ Fin k) ia ib =
      if ia = ib then 1 else 0 := by rfl

@[simp, grind =] theorem symplecticEdgeFactor_inr_inl (m : ℕ) {k l : ℕ} (j : Fin k) (i : Fin l)
    (ia ib : Fin m ⊕ Fin m) :
    symplecticEdgeFactor m (Sum.inr j : Fin l ⊕ Fin k) (Sum.inl i : Fin l ⊕ Fin k) ia ib =
      if ia = ib then 1 else 0 := by rfl

@[simp, grind =] theorem symplecticEdgeFactor_inl_inl (m : ℕ) {k l : ℕ} (i₁ i₂ : Fin l)
    (ia ib : Fin m ⊕ Fin m) :
    symplecticEdgeFactor m (Sum.inl i₁ : Fin l ⊕ Fin k) (Sum.inl i₂ : Fin l ⊕ Fin k) ia ib =
      symplecticEpsilon m ia ib := by rfl

@[simp, grind =] theorem symplecticEdgeFactor_inr_inr (m : ℕ) {k l : ℕ} (j₁ j₂ : Fin k)
    (ia ib : Fin m ⊕ Fin m) :
    symplecticEdgeFactor m (Sum.inr j₁ : Fin l ⊕ Fin k) (Sum.inr j₂ : Fin l ⊕ Fin k) ia ib =
      symplecticEpsilon m ia ib := by rfl

private theorem symplecticEdgeFactor_swap (m : ℕ) {k l : ℕ} (a b : Fin l ⊕ Fin k)
    (ia ib : Fin m ⊕ Fin m) :
    symplecticEdgeFactor m b a ib ia =
      bracketRowSign a b * symplecticEdgeFactor m a b ia ib := by
  rcases a with _ | _ <;> rcases b with _ | _ <;>
    simp [bracketRowSign, symplecticEpsilon_swap m ib ia, eq_comm]

private theorem symplecticMixedBracket_eq_sum_symplecticEdgeFactor (m : ℕ) {k l : ℕ}
    (a b : Fin l ⊕ Fin k) (x y : (Fin m ⊕ Fin m) → ℝ) :
    symplecticMixedBracket m a x b y =
      ∑ ia : Fin m ⊕ Fin m, ∑ ib : Fin m ⊕ Fin m,
        symplecticEdgeFactor m a b ia ib * x ia * y ib := by
  rcases a with _ | _ <;> rcases b with _ | _
  · rw [symplecticMixedBracket_inl_inl, skewProduct_eq_sum_symplecticEpsilon]; rfl
  · simp [dotProduct]
  · simp [dotProduct]
  · rw [symplecticMixedBracket_inr_inr, skewProduct_eq_sum_symplecticEpsilon]; rfl

/-- Diagram matrix `F_β` of a `$(k, l)$-Brauer diagram` `β` in the symplectic basis of
`(ℝ^{2m})^{⊗ k} → (ℝ^{2m})^{⊗ l}`, using canonical left-to-right vertex orientation. -/
def symplecticDiagramMatrix (m k l : ℕ) (β : BrauerDiagramKL k l) :
    Matrix (Fin l → Fin m ⊕ Fin m) (Fin k → Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun I J ↦
    ∏ a ∈ brauerUpperVertices β,
      symplecticEdgeFactor m a (β.val a) (Sum.elim I J a) (Sum.elim I J (β.val a))

theorem symplecticDiagramMatrix_def (m k l : ℕ) (β : BrauerDiagramKL k l) :
    symplecticDiagramMatrix m k l β =
      Matrix.of fun I J ↦
        ∏ a ∈ brauerUpperVertices β,
          symplecticEdgeFactor m a (β.val a) (Sum.elim I J a) (Sum.elim I J (β.val a)) := by rfl

@[simp] theorem symplecticDiagramMatrix_apply (m k l : ℕ) (β : BrauerDiagramKL k l)
    (I : Fin l → Fin m ⊕ Fin m) (J : Fin k → Fin m ⊕ Fin m) :
    symplecticDiagramMatrix m k l β I J =
      ∏ a ∈ brauerUpperVertices β,
        symplecticEdgeFactor m a (β.val a) (Sum.elim I J a) (Sum.elim I J (β.val a)) := by rfl

/-- Expansion of `symplecticDiagramMatrix m k l β` in the standard matrix-unit basis
`matrixUnit`. -/
theorem symplecticDiagramMatrix_eq_sum_matrixUnit (m k l : ℕ) (β : BrauerDiagramKL k l) :
    symplecticDiagramMatrix m k l β =
      ∑ I : Fin l → Fin m ⊕ Fin m, ∑ J : Fin k → Fin m ⊕ Fin m,
        (∏ a ∈ brauerUpperVertices β,
          symplecticEdgeFactor m a (β.val a) (Sum.elim I J a) (Sum.elim I J (β.val a))) •
          matrixUnit I J := by
  ext I₀ J₀
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixUnit_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_and, symplecticDiagramMatrix_apply]
  simp [eq_comm]

/-- For `k = l = 0`, `symplecticDiagramMatrix m 0 0 default` is the `1 × 1` matrix `1`. -/
theorem symplecticDiagramMatrix_zero_zero (m : ℕ) :
    symplecticDiagramMatrix m 0 0 default = 1 := by
  ext I J; obtain rfl := Subsingleton.elim I J
  have hemp : brauerUpperVertices (default : BrauerDiagramKL 0 0) = ∅ := by
    ext x; exact x.elim Fin.elim0 Fin.elim0
  simp [hemp]

/-- Right-to-left oriented diagram matrix obtained by reversing every block `(a, β.val a)` to
`(β.val a, a)` (`finSumFinEquiv (β.val a) < finSumFinEquiv a`). -/
def symplecticDiagramMatrixReversed (m k l : ℕ) (β : BrauerDiagramKL k l) :
    Matrix (Fin l → Fin m ⊕ Fin m) (Fin k → Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun I J ↦
    ∏ a ∈ Finset.univ.filter
        (fun a : Fin l ⊕ Fin k ↦ finSumFinEquiv (β.val a) < finSumFinEquiv a),
      symplecticEdgeFactor m a (β.val a) (Sum.elim I J a) (Sum.elim I J (β.val a))

@[simp] theorem symplecticDiagramMatrixReversed_apply (m k l : ℕ) (β : BrauerDiagramKL k l)
    (I : Fin l → Fin m ⊕ Fin m) (J : Fin k → Fin m ⊕ Fin m) :
    symplecticDiagramMatrixReversed m k l β I J =
      ∏ a ∈ Finset.univ.filter
          (fun a : Fin l ⊕ Fin k ↦ finSumFinEquiv (β.val a) < finSumFinEquiv a),
        symplecticEdgeFactor m a (β.val a) (Sum.elim I J a) (Sum.elim I J (β.val a)) := by rfl

/-- Any choice of orientation `orient : brauerUpperVertices β → Bool` on the blocks of `β`
changes `symplecticDiagramMatrix m k l β` only by an overall sign `s ∈ {1, -1}`. -/
theorem exists_sign_symplecticDiagramMatrix_of_orientation (m k l : ℕ)
    (β : BrauerDiagramKL k l) (orient : brauerUpperVertices β → Bool) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (Matrix.of fun (I : Fin l → Fin m ⊕ Fin m) (J : Fin k → Fin m ⊕ Fin m) ↦
        ∏ a : brauerUpperVertices β,
          if orient a then
            symplecticEdgeFactor m (β.val a.1) a.1
              (Sum.elim I J (β.val a.1)) (Sum.elim I J a.1)
          else
            symplecticEdgeFactor m a.1 (β.val a.1)
              (Sum.elim I J a.1) (Sum.elim I J (β.val a.1))) =
        s • symplecticDiagramMatrix m k l β := by
  let sgnOf (a : brauerUpperVertices β) : ℝ :=
    if orient a then bracketRowSign a.1 (β.val a.1) else 1
  have hsgn_pm : ∀ a, sgnOf a = 1 ∨ sgnOf a = -1 := fun a ↦ by
    dsimp only [sgnOf]; split_ifs; exacts [bracketRowSign_pm _ _, Or.inl rfl]
  refine ⟨∏ a : brauerUpperVertices β, sgnOf a, prod_sign_eq_one_or_neg_one sgnOf hsgn_pm, ?_⟩
  ext I J
  rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, symplecticDiagramMatrix_apply,
    ← Finset.prod_coe_sort (brauerUpperVertices β), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_; dsimp only [sgnOf]; split_ifs
  · exact symplecticEdgeFactor_swap m a.1 (β.val a.1) _ _
  · rw [one_mul]

/-- Any per-diagram choice of block orientations preserves the `ℝ`-linear span of
`{ symplecticDiagramMatrix m k l β | β }`. -/
theorem span_symplecticDiagramMatrix_orientation_eq (m k l : ℕ)
    (orient : ∀ β : BrauerDiagramKL k l, brauerUpperVertices β → Bool) :
    Submodule.span ℝ
      (Set.range fun β : BrauerDiagramKL k l ↦
        Matrix.of fun (I : Fin l → Fin m ⊕ Fin m) (J : Fin k → Fin m ⊕ Fin m) ↦
          ∏ a : brauerUpperVertices β,
            if orient β a then
              symplecticEdgeFactor m (β.val a.1) a.1
                (Sum.elim I J (β.val a.1)) (Sum.elim I J a.1)
            else
              symplecticEdgeFactor m a.1 (β.val a.1)
                (Sum.elim I J a.1) (Sum.elim I J (β.val a.1))) =
      Submodule.span ℝ (Set.range (symplecticDiagramMatrix m k l)) := by
  let F : BrauerDiagramKL k l → Matrix (Fin l → Fin m ⊕ Fin m) (Fin k → Fin m ⊕ Fin m) ℝ :=
    fun β ↦ Matrix.of fun I J ↦ ∏ a : brauerUpperVertices β,
      if orient β a then
        symplecticEdgeFactor m (β.val a.1) a.1 (Sum.elim I J (β.val a.1)) (Sum.elim I J a.1)
      else
        symplecticEdgeFactor m a.1 (β.val a.1) (Sum.elim I J a.1) (Sum.elim I J (β.val a.1))
  change Submodule.span ℝ (Set.range F) = _
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨β, rfl⟩
  · obtain ⟨s, -, hs⟩ := exists_sign_symplecticDiagramMatrix_of_orientation m k l β (orient β)
    rw [show F β = s • symplecticDiagramMatrix m k l β from hs]
    exact Submodule.smul_mem _ s (Submodule.subset_span ⟨β, rfl⟩)
  · obtain ⟨s, hs_pm, hs⟩ := exists_sign_symplecticDiagramMatrix_of_orientation m k l β (orient β)
    have hss : s * s = 1 := by rcases hs_pm with rfl | rfl <;> norm_num
    rw [show symplecticDiagramMatrix m k l β = s • F β by
      rw [show F β = s • symplecticDiagramMatrix m k l β from hs, smul_smul, hss, one_smul]]
    exact Submodule.smul_mem _ s (Submodule.subset_span ⟨β, rfl⟩)

private def twoZeroSwapFun : Fin 0 ⊕ Fin 2 → Fin 0 ⊕ Fin 2
  | Sum.inl i => Fin.elim0 i | Sum.inr 0 => Sum.inr 1 | Sum.inr 1 => Sum.inr 0

private theorem twoZeroSwapFun_involutive : Function.Involutive twoZeroSwapFun := fun x ↦ by
  revert x; decide

private theorem twoZeroSwapFun_ne (x : Fin 0 ⊕ Fin 2) : twoZeroSwapFun x ≠ x := by
  revert x; decide

/-- Unique `(2, 0)`-Brauer diagram pairing `Sum.inr 0` and `Sum.inr 1`. -/
def brauerDiagramTwoZero : BrauerDiagramKL 2 0 :=
  TauCeti.PerfectMatching.ofInvolutive twoZeroSwapFun_involutive twoZeroSwapFun_ne

/-- **Sign-flip counterexample (`n = 2, k = 2, l = 0`)**: reversing `(j_1, j_2)` in
`brauerDiagramTwoZero` negates `symplecticDiagramMatrix 1 2 0 brauerDiagramTwoZero`. -/
theorem symplecticDiagramMatrix_reversed_eq_neg :
    symplecticDiagramMatrix 1 2 0 brauerDiagramTwoZero ≠ 0 ∧
      symplecticDiagramMatrixReversed 1 2 0 brauerDiagramTwoZero =
        -symplecticDiagramMatrix 1 2 0 brauerDiagramTwoZero ∧
      symplecticDiagramMatrixReversed 1 2 0 brauerDiagramTwoZero ≠
        symplecticDiagramMatrix 1 2 0 brauerDiagramTwoZero := by
  have hval0 : brauerDiagramTwoZero.val (Sum.inr 0) = Sum.inr 1 := by
    rw [brauerDiagramTwoZero, TauCeti.PerfectMatching.ofInvolutive_apply]; rfl
  have hval1 : brauerDiagramTwoZero.val (Sum.inr 1) = Sum.inr 0 := by
    rw [brauerDiagramTwoZero, TauCeti.PerfectMatching.ofInvolutive_apply]; rfl
  have hlt01 : finSumFinEquiv (Sum.inr 0 : Fin 0 ⊕ Fin 2) <
      finSumFinEquiv (Sum.inr 1 : Fin 0 ⊕ Fin 2) := by
    rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right]; exact Fin.mk_lt_mk.mpr (by omega)
  have hupper : brauerUpperVertices brauerDiagramTwoZero = {Sum.inr 0} := by
    ext x; rw [mem_brauerUpperVertices, Finset.mem_singleton]
    rcases x with i | j; · exact Fin.elim0 i
    · fin_cases j <;> simp [hval0, hval1, hlt01, lt_asymm hlt01]
  have hlower : (Finset.univ.filter fun a : Fin 0 ⊕ Fin 2 ↦
      finSumFinEquiv (brauerDiagramTwoZero.val a) < finSumFinEquiv a) = {Sum.inr 1} := by
    ext x; rw [Finset.mem_filter, Finset.mem_singleton]
    rcases x with i | j; · exact Fin.elim0 i
    · fin_cases j <;> simp [hval0, hval1, hlt01, lt_asymm hlt01]
  have hrev : symplecticDiagramMatrixReversed 1 2 0 brauerDiagramTwoZero =
      -symplecticDiagramMatrix 1 2 0 brauerDiagramTwoZero := by
    ext I J; rw [symplecticDiagramMatrixReversed_apply, Matrix.neg_apply,
      symplecticDiagramMatrix_apply, hlower, hupper, Finset.prod_singleton, Finset.prod_singleton,
      hval0, hval1]
    simp [symplecticEpsilon_swap 1 (J 1) (J 0)]
  have hne0 : symplecticDiagramMatrix 1 2 0 brauerDiagramTwoZero ≠ 0 := by
    intro h0; have hev : symplecticDiagramMatrix 1 2 0 brauerDiagramTwoZero Fin.elim0
        ![Sum.inl 0, Sum.inr 0] = 0 := by rw [h0]; rfl
    rw [symplecticDiagramMatrix_apply, hupper, Finset.prod_singleton, hval0] at hev; simp at hev
  refine ⟨hne0, hrev, fun heq ↦ hne0 ?_⟩; rw [hrev] at heq; ext I J
  have hij := congr_fun₂ heq I J; simp only [Matrix.neg_apply] at hij; rw [Matrix.zero_apply]
  linarith

/-- Existential packaging of the `n = 2, k = 2, l = 0` same-row orientation sign-flip witness. -/
theorem exists_symplectic_sameRow_swap_neg :
    ∃ β : BrauerDiagramKL 2 0,
      symplecticDiagramMatrix 1 2 0 β ≠ 0 ∧
        symplecticDiagramMatrixReversed 1 2 0 β = -symplecticDiagramMatrix 1 2 0 β ∧
        symplecticDiagramMatrixReversed 1 2 0 β ≠ symplecticDiagramMatrix 1 2 0 β :=
  ⟨brauerDiagramTwoZero, symplecticDiagramMatrix_reversed_eq_neg⟩

private def edgeCoordEquiv {k l : ℕ} (β : BrauerDiagramKL k l) (α : Type*) :
    (brauerUpperVertices β → α × α) ≃ (Fin l ⊕ Fin k → α) where
  toFun P s := if hs : s ∈ brauerUpperVertices β then (P ⟨s, hs⟩).1
    else (P ⟨β.val s, apply_mem_brauerUpperVertices_of_not_mem β hs⟩).2
  invFun K a := (K a.1, K (β.val a.1))
  left_inv P := by
    ext a; · simp only [a.2, ↓reduceDIte]
    · have hnot := apply_not_mem_brauerUpperVertices β a.2; simp only [hnot, ↓reduceDIte]
      rw [show (⟨β.val (β.val a.1), apply_mem_brauerUpperVertices_of_not_mem β hnot⟩ :
        brauerUpperVertices β) = a from Subtype.ext (β.apply_apply a.1)]
  right_inv K := by ext s; by_cases hs : s ∈ brauerUpperVertices β <;> simp [hs, β.apply_apply]

/-- **Diagram-matrix to multilinear-invariant bridge**: under `matrixToMixedMultilinear`,
`symplecticDiagramMatrix m k l β` equals `mixedSymplecticDiagramInvariant m k l β`. -/
theorem matrixToMixedMultilinear_symplecticDiagramMatrix (m k l : ℕ) (β : BrauerDiagramKL k l) :
    matrixToMixedMultilinear (Fin m ⊕ Fin m) k l (symplecticDiagramMatrix m k l β) =
      mixedSymplecticDiagramInvariant m k l β := by
  ext z
  rw [mixedSymplecticDiagramInvariant_apply, ← Finset.prod_coe_sort (brauerUpperVertices β)]
  simp_rw [symplecticMixedBracket_eq_sum_symplecticEdgeFactor, ← Fintype.sum_prod_type']
  rw [Fintype.prod_sum]
  have hequiv : (∑ P : brauerUpperVertices β → (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m),
      ∏ a : brauerUpperVertices β, symplecticEdgeFactor m a.1 (β.val a.1) (P a).1 (P a).2 *
        z a.1 (P a).1 * z (β.val a.1) (P a).2) =
      ∑ K : Fin l ⊕ Fin k → Fin m ⊕ Fin m, ∏ a : brauerUpperVertices β,
        symplecticEdgeFactor m a.1 (β.val a.1) (K a.1) (K (β.val a.1)) *
          z a.1 (K a.1) * z (β.val a.1) (K (β.val a.1)) := by
    refine Fintype.sum_equiv (edgeCoordEquiv β (Fin m ⊕ Fin m)) _ _ fun P ↦
      Finset.prod_congr rfl fun a _ ↦ ?_
    have hnot := apply_not_mem_brauerUpperVertices β a.2
    have hsub : (⟨β.val (β.val a.1), apply_mem_brauerUpperVertices_of_not_mem β hnot⟩ :
        brauerUpperVertices β) = a := Subtype.ext (β.apply_apply a.1)
    simp only [edgeCoordEquiv, Equiv.coe_fn_mk, a.2, ↓reduceDIte, hnot, hsub]
  rw [hequiv, matrixToMixedMultilinear_apply]
  have hsum_eq : (∑ K : Fin l ⊕ Fin k → Fin m ⊕ Fin m, ∏ a : brauerUpperVertices β,
        symplecticEdgeFactor m a.1 (β.val a.1) (K a.1) (K (β.val a.1)) *
          z a.1 (K a.1) * z (β.val a.1) (K (β.val a.1))) =
      ∑ K : Fin l ⊕ Fin k → Fin m ⊕ Fin m,
        symplecticDiagramMatrix m k l β (fun t ↦ K (Sum.inl t)) (fun r ↦ K (Sum.inr r)) *
          (∏ t : Fin l, z (Sum.inl t) (K (Sum.inl t))) *
          (∏ r : Fin k, z (Sum.inr r) (K (Sum.inr r))) := by
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    have hsplit : (∏ t : Fin l, z (Sum.inl t) (K (Sum.inl t))) *
        (∏ r : Fin k, z (Sum.inr r) (K (Sum.inr r))) =
        ∏ a ∈ brauerUpperVertices β, (z a (K a) * z (β.val a) (K (β.val a))) := by
      rw [← Fintype.prod_sum_type (f := fun s ↦ z s (K s))]
      exact prod_univ_eq_prod_brauerUpperVertices β (fun s ↦ z s (K s))
    rw [symplecticDiagramMatrix_apply,
      show Sum.elim (fun t ↦ K (Sum.inl t)) (fun r ↦ K (Sum.inr r)) = K from
        funext fun s ↦ by rcases s with t | r <;> rfl,
      mul_assoc, hsplit, ← Finset.prod_mul_distrib,
      ← Finset.prod_coe_sort (brauerUpperVertices β)]
    exact Finset.prod_congr rfl fun a _ ↦ by ring
  rw [hsum_eq]
  trans ∑ p : (Fin l → Fin m ⊕ Fin m) × (Fin k → Fin m ⊕ Fin m),
      (symplecticDiagramMatrix m k l β p.1 p.2 * ∏ t : Fin l, z (Sum.inl t) (p.1 t)) *
        ∏ r : Fin k, z (Sum.inr r) (p.2 r)
  · rw [Fintype.sum_prod_type]
  · exact Fintype.sum_equiv
      (Equiv.sumArrowEquivProdArrow (Fin l) (Fin k) (Fin m ⊕ Fin m)).symm _ _ fun _ ↦ rfl

/-- Every diagram matrix `symplecticDiagramMatrix m k l β` defines an `Sp(2m)`-equivariant
linear map `(ℝ^{2m})^{⊗ k} →ₗ[ℝ] (ℝ^{2m})^{⊗ l}` in the symplectic product basis. -/
theorem isEquivariantMap_symplecticDiagramMatrix (m k l : ℕ) (β : BrauerDiagramKL k l) :
    IsEquivariantMap (symplecticTensorRep m k) (symplecticTensorRep m l)
      ((toTensorMatrix (Fin m ⊕ Fin m) k l).symm (symplecticDiagramMatrix m k l β)) := by
  rw [isEquivariantMap_symplectic_iff_mixedMultilinear_invariant, LinearEquiv.apply_symm_apply,
    matrixToMixedMultilinear_symplecticDiagramMatrix]
  exact mixedSymplecticDiagramInvariant_mem_invariants m k l β

/-- `Sp(2m)`-intertwining linear map `(ℝ^{2m})^{⊗ k} → (ℝ^{2m})^{⊗ l}` represented by
`symplecticDiagramMatrix m k l β`. -/
noncomputable def symplecticDiagramHom (m k l : ℕ) (β : BrauerDiagramKL k l) :
    Representation.IntertwiningMap (symplecticTensorRep m k) (symplecticTensorRep m l) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap
    (symplecticTensorRep m k) (symplecticTensorRep m l)
    ((toTensorMatrix (Fin m ⊕ Fin m) k l).symm (symplecticDiagramMatrix m k l β))
    (isEquivariantMap_iff.mp (isEquivariantMap_symplecticDiagramMatrix m k l β))

@[simp] theorem toLinearMap_symplecticDiagramHom (m k l : ℕ) (β : BrauerDiagramKL k l) :
    (symplecticDiagramHom m k l β).toLinearMap =
      (toTensorMatrix (Fin m ⊕ Fin m) k l).symm (symplecticDiagramMatrix m k l β) := by
  apply LinearMap.ext; intro x; exact LinearMap.toIntertwiningMap _ _ _ _ x

theorem toTensorMatrix_symplecticDiagramHom (m k l : ℕ) (β : BrauerDiagramKL k l) :
    toTensorMatrix (Fin m ⊕ Fin m) k l (symplecticDiagramHom m k l β).toLinearMap =
      symplecticDiagramMatrix m k l β := by
  rw [toLinearMap_symplecticDiagramHom, LinearEquiv.apply_symm_apply]

theorem coe_symplecticIntertwiningEquiv_symplecticDiagramHom (m k l : ℕ)
    (β : BrauerDiagramKL k l) :
    (symplecticIntertwiningEquivMixedMultilinearInvariants m k l
        (symplecticDiagramHom m k l β) :
      MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → ℝ) ℝ) =
      mixedSymplecticDiagramInvariant m k l β := by
  rw [coe_symplecticIntertwiningEquivMixedMultilinearInvariants_apply,
    toTensorMatrix_symplecticDiagramHom, matrixToMixedMultilinear_symplecticDiagramMatrix]

/-- Spanning map `X_{k,2m}^l : B_k^l(2m) →ₗ[ℝ] Hom_{Sp(2m)}((ℝ^{2m})^{⊗ k}, (ℝ^{2m})^{⊗ l})`
sending `brauerDiagramBasis k l (2 * m) β` to `symplecticDiagramHom m k l β`. -/
noncomputable def symplecticSpanningMap (m k l : ℕ) :
    BrauerSpace k l (2 * m) →ₗ[ℝ]
      Representation.IntertwiningMap (symplecticTensorRep m k) (symplecticTensorRep m l) where
  toFun x := ∑ β : BrauerDiagramKL k l, x β • symplecticDiagramHom m k l β
  map_add' x y := by simp only [← Finset.sum_add_distrib, ← add_smul]; rfl
  map_smul' c x := by simp only [RingHom.id_apply, Finset.smul_sum, smul_smul]; rfl

theorem symplecticSpanningMap_def (m k l : ℕ) (x : BrauerSpace k l (2 * m)) :
    symplecticSpanningMap m k l x =
      ∑ β : BrauerDiagramKL k l, x β • symplecticDiagramHom m k l β := by rfl

@[simp] theorem symplecticSpanningMap_apply (m k l : ℕ) (x : BrauerSpace k l (2 * m)) :
    symplecticSpanningMap m k l x =
      ∑ β : BrauerDiagramKL k l, x β • symplecticDiagramHom m k l β := by rfl

theorem symplecticSpanningMap_basis (m k l : ℕ) (β : BrauerDiagramKL k l) :
    symplecticSpanningMap m k l (brauerDiagramBasis k l (2 * m) β) =
      symplecticDiagramHom m k l β := by
  simp [symplecticSpanningMap_apply, brauerDiagramBasis_apply]

/-- **Main spanning surjectivity theorem for `Sp(2m)`**:
for all `m k l : ℕ`, `symplecticSpanningMap m k l` is surjective onto
`Representation.IntertwiningMap (symplecticTensorRep m k) (symplecticTensorRep m l)`. -/
theorem symplecticSpanningMap_surjective (m k l : ℕ) :
    Function.Surjective (symplecticSpanningMap m k l) := by
  intro f; let M := symplecticIntertwiningEquivMixedMultilinearInvariants m k l f
  have hM : M.1 ∈ Submodule.span ℝ (Set.range (mixedSymplecticDiagramInvariant m k l)) := by
    rw [span_mixedSymplecticDiagramInvariant_eq]; exact M.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hM; obtain ⟨c, hc⟩ := hM
  refine ⟨c, (symplecticIntertwiningEquivMixedMultilinearInvariants m k l).injective
    (Subtype.ext ?_)⟩
  change ((symplecticIntertwiningEquivMixedMultilinearInvariants m k l)
    (∑ β : BrauerDiagramKL k l, c β • symplecticDiagramHom m k l β)).1 = M.1
  rw [map_sum, Submodule.coe_sum]
  simpa only [map_smul, Submodule.coe_smul_of_tower,
    coe_symplecticIntertwiningEquiv_symplecticDiagramHom] using hc

/-- `{ symplecticDiagramHom m k l β | β }` spans the full space of `Sp(2m)`-intertwining maps. -/
theorem span_range_symplecticDiagramHom (m k l : ℕ) :
    Submodule.span ℝ (Set.range (symplecticDiagramHom m k l)) = ⊤ := by
  rw [eq_top_iff]; intro f _
  obtain ⟨c, rfl⟩ := symplecticSpanningMap_surjective m k l f; rw [symplecticSpanningMap_apply]
  exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ (c β) (Submodule.subset_span ⟨β, rfl⟩)

/-- When `l + k` is odd, `Set.range (symplecticDiagramMatrix m k l) = ∅`. -/
theorem range_symplecticDiagramMatrix_eq_empty_of_odd {k l : ℕ} (m : ℕ) (h : Odd (l + k)) :
    Set.range (symplecticDiagramMatrix m k l) = ∅ := by
  have := isEmpty_brauerDiagramKL_of_odd h; exact Set.range_eq_empty _

/-- When `l + k` is odd, `Hom_{Sp(2m)}((ℝ^{2m})^{⊗ k}, (ℝ^{2m})^{⊗ l})` is trivial. -/
theorem intertwiningMap_symplectic_subsingleton_of_odd {k l : ℕ} (m : ℕ) (h : Odd (l + k)) :
    Subsingleton (Representation.IntertwiningMap (symplecticTensorRep m k)
      (symplecticTensorRep m l)) := by
  have := isEmpty_brauerDiagramKL_of_odd h; refine ⟨fun f₁ f₂ ↦ ?_⟩
  obtain ⟨c₁, rfl⟩ := symplecticSpanningMap_surjective m k l f₁
  obtain ⟨c₂, rfl⟩ := symplecticSpanningMap_surjective m k l f₂
  congr 1; exact BrauerSpace.ext fun β ↦ IsEmpty.elim ‹_› β

/-- When `l + k` is odd, `finrank ℝ Hom_{Sp(2m)}((ℝ^{2m})^{⊗ k}, (ℝ^{2m})^{⊗ l}) = 0`. -/
theorem finrank_intertwiningMap_symplectic_of_odd {k l : ℕ} (m : ℕ) (h : Odd (l + k)) :
    Module.finrank ℝ (Representation.IntertwiningMap
      (symplecticTensorRep m k) (symplecticTensorRep m l)) = 0 := by
  have := intertwiningMap_symplectic_subsingleton_of_odd m h
  exact Module.finrank_zero_of_subsingleton

private def flipIdx {m k l : ℕ} (hm : 1 ≤ m) (v : Fin l ⊕ Fin k) (b : Bool) : Fin m ⊕ Fin m :=
  match v with
  | Sum.inl _ => if b then Sum.inr ⟨0, hm⟩ else Sum.inl ⟨0, hm⟩
  | Sum.inr _ => if b then Sum.inl ⟨0, hm⟩ else Sum.inr ⟨0, hm⟩

private theorem symplecticEdgeFactor_flipIdx_ne_zero_iff {m k l : ℕ} (hm : 1 ≤ m)
    (a a' : Fin l ⊕ Fin k) (b₁ b₂ : Bool) :
    symplecticEdgeFactor m a a' (flipIdx hm a b₁) (flipIdx hm a' b₂) ≠ 0 ↔ b₁ ≠ b₂ := by
  cases a <;> cases a' <;> cases b₁ <;> cases b₂ <;> simp [flipIdx]

/-- **Unconditional diagram-to-matrix injectivity for all `1 ≤ m` (`n = 2m ≥ 2`)**:
distinct `(k, l)`-Brauer diagrams have distinct symplectic diagram matrices for all `m ≥ 1`. -/
theorem symplecticDiagramMatrix_injective {m k l : ℕ} (hm : 1 ≤ m) :
    Function.Injective (symplecticDiagramMatrix m k l) := by
  intro β₁ β₂ hmat; by_contra hne
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : Fin l ⊕ Fin k, β₁.val v₁ ≠ β₂.val v₁ := by
    by_contra hall; push Not at hall; exact hne (Subtype.ext (Equiv.ext hall))
  let v₀ := β₁.val v₁; let v₂ := β₂.val v₁; let v₃ := β₁.val v₂
  have hv01 : v₀ ≠ v₁ := β₁.apply_ne v₁; have hv21 : v₂ ≠ v₁ := β₂.apply_ne v₁
  have hv32 : v₃ ≠ v₂ := β₁.apply_ne v₂
  have hv31 : v₃ ≠ v₁ := fun h ↦ hv₁ ((congrArg β₁.val h).symm.trans (β₁.apply_apply v₂))
  have hv30 : v₃ ≠ v₀ := fun h ↦ hv21 (β₁.val.injective h)
  let b : Fin l ⊕ Fin k → Bool := fun v ↦
    if v = v₀ then false else if v = v₁ then true else if v = v₂ then true
    else if v = v₃ then false else decide (finSumFinEquiv (β₁.val v) < finSumFinEquiv v)
  have hb_v0 : b v₀ = false := by simp [b]
  have hb_v1 : b v₁ = true := by simp [b, hv01.symm]
  have hb_v2 : b v₂ = true := by have hv02 : v₂ ≠ v₀ := hv₁.symm; simp [b, hv02, hv21]
  have hb_v3 : b v₃ = false := by simp [b, hv30, hv31, hv32]
  have hb_β₁ (a : Fin l ⊕ Fin k) : b a ≠ b (β₁.val a) := by
    by_cases ha0 : a = v₀
    · rw [ha0, hb_v0, show β₁.val v₀ = v₁ from β₁.apply_apply v₁, hb_v1]; decide
    by_cases ha1 : a = v₁
    · rw [ha1, hb_v1, show β₁.val v₁ = v₀ from rfl, hb_v0]; decide
    by_cases ha2 : a = v₂
    · rw [ha2, hb_v2, show β₁.val v₂ = v₃ from rfl, hb_v3]; decide
    by_cases ha3 : a = v₃
    · rw [ha3, hb_v3, show β₁.val v₃ = v₂ from β₁.apply_apply v₂, hb_v2]; decide
    have hba0 : β₁.val a ≠ v₀ := fun h ↦ ha1 (β₁.val.injective h)
    have hba1 : β₁.val a ≠ v₁ := fun h ↦ ha0 (by
      rw [show v₀ = β₁.val v₁ from rfl, ← h, β₁.apply_apply])
    have hba2 : β₁.val a ≠ v₂ := fun h ↦ ha3 (by
      rw [show v₃ = β₁.val v₂ from rfl, ← h, β₁.apply_apply])
    have hba3 : β₁.val a ≠ v₃ := fun h ↦ ha2 (β₁.val.injective h)
    rw [show b a = decide (finSumFinEquiv (β₁.val a) < finSumFinEquiv a) by
        simp [b, ha0, ha1, ha2, ha3],
      show b (β₁.val a) = decide (finSumFinEquiv a < finSumFinEquiv (β₁.val a)) by
        simp [b, hba0, hba1, hba2, hba3, β₁.apply_apply]]
    rcases lt_or_gt_of_ne (fun h ↦ β₁.apply_ne a (finSumFinEquiv.injective h)) with h | h <;>
      simp [h, lt_asymm h]
  let I : Fin l → Fin m ⊕ Fin m := fun t ↦ flipIdx hm (Sum.inl t : Fin l ⊕ Fin k) (b (Sum.inl t))
  let J : Fin k → Fin m ⊕ Fin m := fun r ↦ flipIdx hm (Sum.inr r : Fin l ⊕ Fin k) (b (Sum.inr r))
  have hIJ (v : Fin l ⊕ Fin k) : Sum.elim I J v = flipIdx hm v (b v) := by
    rcases v with t | r <;> rfl
  have hβ₁_ne : symplecticDiagramMatrix m k l β₁ I J ≠ 0 := by
    rw [symplecticDiagramMatrix_apply, Finset.prod_ne_zero_iff]; intro a _
    rw [hIJ, hIJ, symplecticEdgeFactor_flipIdx_ne_zero_iff]; exact hb_β₁ a
  have hβ₂_zero : symplecticDiagramMatrix m k l β₂ I J = 0 := by
    rw [symplecticDiagramMatrix_apply]
    by_cases hv1_mem : v₁ ∈ brauerUpperVertices β₂
    · refine Finset.prod_eq_zero hv1_mem ?_
      rw [hIJ, hIJ, show β₂.val v₁ = v₂ from rfl, hb_v1, hb_v2]
      exact not_ne_iff.mp ((symplecticEdgeFactor_flipIdx_ne_zero_iff hm v₁ v₂ true true).not.mpr
        (by decide))
    · refine Finset.prod_eq_zero (apply_mem_brauerUpperVertices_of_not_mem β₂ hv1_mem) ?_
      rw [hIJ, hIJ, β₂.apply_apply v₁, show β₂.val v₁ = v₂ from rfl, hb_v2, hb_v1]
      exact not_ne_iff.mp ((symplecticEdgeFactor_flipIdx_ne_zero_iff hm v₂ v₁ true true).not.mpr
        (by decide))
  exact hβ₁_ne (by rw [hmat, hβ₂_zero])

/-- Diagram-to-intertwining-map injectivity for all `1 ≤ m`. -/
theorem symplecticDiagramHom_injective {m k l : ℕ} (hm : 1 ≤ m) :
    Function.Injective (symplecticDiagramHom m k l) := fun β₁ β₂ h ↦
  symplecticDiagramMatrix_injective hm
    (by rw [← toTensorMatrix_symplecticDiagramHom, ← toTensorMatrix_symplecticDiagramHom, h])

/-- **Exact spanning-set cardinality for `Sp(2m)` (`1 ≤ m`, `Even (l + k)`)**:
`{ F_β | d_β is a (k, l)-Brauer diagram }` has cardinality `(l + k - 1).doubleFactorial`. -/
theorem card_range_symplecticDiagramMatrix_of_even {m k l : ℕ} (hm : 1 ≤ m)
    (heven : Even (l + k)) :
    (Set.range (symplecticDiagramMatrix m k l)).ncard = (l + k - 1).doubleFactorial := by
  rw [Set.ncard_range_of_injective (symplecticDiagramMatrix_injective hm),
    Nat.card_eq_fintype_card, card_brauerDiagramKL_of_even heven]

/-- Cardinality of `{ symplecticDiagramHom m k l β | β }` when `1 ≤ m` and `Even (l + k)`. -/
theorem card_range_symplecticDiagramHom_of_even {m k l : ℕ} (hm : 1 ≤ m)
    (heven : Even (l + k)) :
    (Set.range (symplecticDiagramHom m k l)).ncard = (l + k - 1).doubleFactorial := by
  rw [Set.ncard_range_of_injective (symplecticDiagramHom_injective hm), Nat.card_eq_fintype_card,
    card_brauerDiagramKL_of_even heven]

private def upperRep {k l : ℕ} (β₀ : BrauerDiagramKL k l) (v : Fin l ⊕ Fin k) :
    brauerUpperVertices β₀ :=
  if hv : v ∈ brauerUpperVertices β₀ then ⟨v, hv⟩
  else ⟨β₀.val v, apply_mem_brauerUpperVertices_of_not_mem β₀ hv⟩

private theorem upperRep_eq_iff {k l : ℕ} (β₀ : BrauerDiagramKL k l) (a b : Fin l ⊕ Fin k) :
    upperRep β₀ a = upperRep β₀ b ↔ a = b ∨ β₀.val a = b := by
  constructor
  · intro h; have hval := congrArg Subtype.val h; dsimp only [upperRep] at hval
    split_ifs at hval with ha hb hb
    · exact Or.inl hval
    · exact Or.inr (β₀.apply_eq_of_apply_eq hval.symm)
    · exact Or.inr hval
    · exact Or.inl (β₀.val.injective hval)
  · rintro (rfl | hab); · rfl
    apply Subtype.ext; dsimp only [upperRep]
    by_cases ha : a ∈ brauerUpperVertices β₀
    · simp only [ha, ↓reduceDIte]; rw [← hab]
      simp only [apply_not_mem_brauerUpperVertices β₀ ha, ↓reduceDIte, β₀.apply_apply]
    · have hb := hab ▸ apply_mem_brauerUpperVertices_of_not_mem β₀ ha
      simp only [ha, ↓reduceDIte, hb, hab]

private theorem baseIdx_eq_of_symplecticEdgeFactor_ne_zero {m k l : ℕ}
    {a b : Fin l ⊕ Fin k} {ia ib : Fin m ⊕ Fin m}
    (hne : symplecticEdgeFactor m a b ia ib ≠ 0) : Sum.elim id id ia = Sum.elim id id ib := by
  rcases a with _ | _ <;> rcases b with _ | _ <;> rcases ia with _ | _ <;>
    rcases ib with _ | _ <;> simp at hne <;> simp_all

private theorem exists_dual_index_symplecticDiagramMatrix {m k l : ℕ} (h : l + k ≤ 2 * m)
    (β₀ : BrauerDiagramKL k l) :
    ∃ (I₀ : Fin l → Fin m ⊕ Fin m) (J₀ : Fin k → Fin m ⊕ Fin m),
      ∀ β : BrauerDiagramKL k l,
        symplecticDiagramMatrix m k l β I₀ J₀ = if β = β₀ then 1 else 0 := by
  have hp_le : (brauerUpperVertices β₀).card ≤ m := by
    have h2 := two_mul_card_brauerUpperVertices β₀; omega
  let enum₀ := (brauerUpperVertices β₀).equivFin
  let idxOf (u : brauerUpperVertices β₀) : Fin m := ⟨(enum₀ u).1, by omega⟩
  have hidx_inj : Function.Injective idxOf := fun u₁ u₂ heq ↦
    enum₀.injective (Fin.ext (congrArg (Fin.val (n := m)) heq))
  let dualFlip : Fin l ⊕ Fin k → Fin l ⊕ Fin k → Fin m → Fin m ⊕ Fin m
    | Sum.inl _, Sum.inr _, s | Sum.inr _, Sum.inl _, s => Sum.inl s
    | Sum.inl _, Sum.inl _, s | Sum.inr _, Sum.inr _, s => Sum.inr s
  let K₀ : Fin l ⊕ Fin k → Fin m ⊕ Fin m := fun v ↦
    if v ∈ brauerUpperVertices β₀ then Sum.inl (idxOf (upperRep β₀ v))
    else dualFlip (upperRep β₀ v).1 v (idxOf (upperRep β₀ v))
  have hbase (v : Fin l ⊕ Fin k) : Sum.elim id id (K₀ v) = idxOf (upperRep β₀ v) := by
    dsimp only [K₀]; split_ifs
    · rfl
    · rcases (upperRep β₀ v).1 with _ | _ <;> rcases v with _ | _ <;> rfl
  refine ⟨fun t ↦ K₀ (Sum.inl t), fun r ↦ K₀ (Sum.inr r), fun β ↦ ?_⟩
  have hIJ (v : Fin l ⊕ Fin k) :
      Sum.elim (fun t ↦ K₀ (Sum.inl t)) (fun r ↦ K₀ (Sum.inr r)) v = K₀ v := by
    rcases v with t | r <;> rfl
  by_cases hβ : β = β₀
  · subst hβ; rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), symplecticDiagramMatrix_apply]
    refine Finset.prod_eq_one fun a ha ↦ ?_; rw [hIJ, hIJ]
    have hba_not := apply_not_mem_brauerUpperVertices β ha
    have hrep_a : upperRep β a = ⟨a, ha⟩ := by simp only [upperRep, ha, ↓reduceDIte]
    have hrep_ba : upperRep β (β.val a) = ⟨a, ha⟩ :=
      ((upperRep_eq_iff β (β.val a) a).mpr (Or.inr (β.apply_apply a))).trans hrep_a
    have hKa : K₀ a = Sum.inl (idxOf ⟨a, ha⟩) := by
      dsimp only [K₀]; rw [ite_eq_left_iff.mpr (fun hne ↦ absurd ha hne), hrep_a]
    have hKba : K₀ (β.val a) = dualFlip a (β.val a) (idxOf ⟨a, ha⟩) := by
      dsimp only [K₀]; rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hba_not), hrep_ba]
    rw [hKa, hKba]; rcases a with _ | _ <;> rcases β.val _ with _ | _ <;> simp [dualFlip]
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hβ), symplecticDiagramMatrix_apply]
    by_contra hprod_ne; have hprod := Finset.prod_ne_zero_iff.mp hprod_ne
    apply hβ; apply Subtype.ext; ext v
    by_cases hv : v ∈ brauerUpperVertices β
    · have hfac := hprod v hv; rw [hIJ, hIJ] at hfac
      have hrep_eq := hidx_inj ((hbase v).symm.trans
        ((baseIdx_eq_of_symplecticEdgeFactor_ne_zero hfac).trans (hbase (β.val v))))
      rcases (upperRep_eq_iff β₀ v (β.val v)).mp hrep_eq with heq | heq
      · exact False.elim (β.apply_ne v heq.symm)
      · exact heq.symm
    · have hfac := hprod (β.val v) (apply_mem_brauerUpperVertices_of_not_mem β hv)
      rw [hIJ, hIJ, β.apply_apply] at hfac
      have hrep_eq := hidx_inj ((hbase (β.val v)).symm.trans
        ((baseIdx_eq_of_symplecticEdgeFactor_ne_zero hfac).trans (hbase v)))
      rcases (upperRep_eq_iff β₀ (β.val v) v).mp hrep_eq with heq | heq
      · exact False.elim (β.apply_ne v heq)
      · exact (β₀.apply_eq_of_apply_eq heq).symm

/-- **Lehrer–Zhang injectivity for `Sp(2m)` (`l + k ≤ 2m`)**:
when `l + k ≤ 2 * m`, `symplecticSpanningMap m k l` is injective. -/
theorem symplecticSpanningMap_injective {m k l : ℕ} (h : l + k ≤ 2 * m) :
    Function.Injective (symplecticSpanningMap m k l) := by
  rw [injective_iff_map_eq_zero]; intro x hx; ext β₀
  obtain ⟨I₀, J₀, hIJ₀⟩ := exists_dual_index_symplecticDiagramMatrix h β₀
  have hmat :
      toTensorMatrix (Fin m ⊕ Fin m) k l (symplecticSpanningMap m k l x).toLinearMap = 0 := by
    rw [hx]; simp
  rw [symplecticSpanningMap_apply,
    Representation.IntertwiningMap.toLinearMap_sum, map_sum] at hmat
  have hentry := congr_fun₂ hmat I₀ J₀
  simp only [Matrix.sum_apply, Matrix.zero_apply, Representation.IntertwiningMap.toLinearMap_smul,
    map_smul, Matrix.smul_apply, smul_eq_mul, toTensorMatrix_symplecticDiagramHom, hIJ₀,
    mul_ite, mul_one, mul_zero] at hentry
  rw [Finset.sum_eq_single β₀ (fun β _ hne ↦ by simp [hne])
    (fun hmem ↦ absurd (Finset.mem_univ β₀) hmem)] at hentry
  simp only [↓reduceIte] at hentry; exact hentry.trans rfl

/-- **Lehrer–Zhang bijectivity theorem for `Sp(2m)` (`l + k ≤ 2m`)**:
when `l + k ≤ 2 * m`, `symplecticSpanningMap m k l` is a linear bijection between `B_k^l(2m)` and
`Hom_{Sp(2m)}((ℝ^{2m})^{⊗ k}, (ℝ^{2m})^{⊗ l})`. -/
theorem symplecticSpanningMap_bijective {m k l : ℕ} (h : l + k ≤ 2 * m) :
    Function.Bijective (symplecticSpanningMap m k l) :=
  ⟨symplecticSpanningMap_injective h, symplecticSpanningMap_surjective m k l⟩

/-- Linear isomorphism `B_k^l(2m) ≃ₗ[ℝ] Hom_{Sp(2m)}((ℝ^{2m})^{⊗ k}, (ℝ^{2m})^{⊗ l})` when
`l + k ≤ 2 * m`. -/
noncomputable def symplecticBasisEquiv {m k l : ℕ} (h : l + k ≤ 2 * m) :
    BrauerSpace k l (2 * m) ≃ₗ[ℝ]
      Representation.IntertwiningMap (symplecticTensorRep m k) (symplecticTensorRep m l) :=
  LinearEquiv.ofBijective (symplecticSpanningMap m k l) (symplecticSpanningMap_bijective h)

@[simp] theorem symplecticBasisEquiv_apply {m k l : ℕ} (h : l + k ≤ 2 * m)
    (x : BrauerSpace k l (2 * m)) :
    symplecticBasisEquiv h x = symplecticSpanningMap m k l x := by rfl

theorem symplecticBasisEquiv_basis {m k l : ℕ} (h : l + k ≤ 2 * m)
    (β : BrauerDiagramKL k l) :
    symplecticBasisEquiv h (brauerDiagramBasis k l (2 * m) β) =
      symplecticDiagramHom m k l β := symplecticSpanningMap_basis m k l β

/-- Basis `{ symplecticDiagramHom m k l β | β : BrauerDiagramKL k l }` of
`Hom_{Sp(2m)}((ℝ^{2m})^{⊗ k}, (ℝ^{2m})^{⊗ l})` when `l + k ≤ 2 * m`. -/
noncomputable def symplecticDiagramBasisHom {m k l : ℕ} (h : l + k ≤ 2 * m) :
    Module.Basis (BrauerDiagramKL k l) ℝ
      (Representation.IntertwiningMap (symplecticTensorRep m k) (symplecticTensorRep m l)) :=
  (brauerDiagramBasis k l (2 * m)).map (symplecticBasisEquiv h)

theorem symplecticDiagramBasisHom_def {m k l : ℕ} (h : l + k ≤ 2 * m) :
    symplecticDiagramBasisHom h =
      (brauerDiagramBasis k l (2 * m)).map (symplecticBasisEquiv h) := by rfl

@[simp] theorem symplecticDiagramBasisHom_apply {m k l : ℕ} (h : l + k ≤ 2 * m)
    (β : BrauerDiagramKL k l) :
    symplecticDiagramBasisHom h β = symplecticDiagramHom m k l β := by
  rw [symplecticDiagramBasisHom_def, Module.Basis.map_apply, symplecticBasisEquiv_basis]

/-- Dimension formula `finrank ℝ Hom_{Sp(2m)}(V^{⊗ k}, V^{⊗ l}) = Fintype.card (BrauerDiagramKL k
l)` when `l + k ≤ 2 * m`. -/
theorem finrank_intertwiningMap_symplectic_of_le {m k l : ℕ} (h : l + k ≤ 2 * m) :
    Module.finrank ℝ
      (Representation.IntertwiningMap (symplecticTensorRep m k) (symplecticTensorRep m l)) =
      Fintype.card (BrauerDiagramKL k l) :=
  Module.finrank_eq_card_basis (symplecticDiagramBasisHom h)

/-- Dimension formula `finrank ℝ Hom_{Sp(2m)}(V^{⊗ k}, V^{⊗ l}) = (l + k - 1).doubleFactorial`
when `l + k ≤ 2 * m` and `Even (l + k)`. -/
theorem finrank_intertwiningMap_symplectic_of_even {m k l : ℕ} (h : l + k ≤ 2 * m)
    (heven : Even (l + k)) :
    Module.finrank ℝ
      (Representation.IntertwiningMap (symplecticTensorRep m k) (symplecticTensorRep m l)) =
      (l + k - 1).doubleFactorial := by
  rw [finrank_intertwiningMap_symplectic_of_le h, card_brauerDiagramKL_of_even heven]

end Papers.arxiv_2212_08630
