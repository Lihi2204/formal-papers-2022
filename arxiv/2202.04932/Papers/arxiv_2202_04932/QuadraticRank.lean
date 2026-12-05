module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shir Peleg, Amir Shpilka, "Robust
   Sylvester-Gallai type theorem for quadratic polynomials", arXiv:2202.04932,
   https://arxiv.org/abs/2202.04932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2202_04932.LinearForms
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Symmetric Matrix, Quadratic Rank, and Minimal Linear Spaces

This module formalizes the core definitions and characterizations of Section 2.2 of Peleg–Shpilka
(arXiv:2202.04932): the symmetric matrix `quadMatrix Q`, quadratic rank `sRank Q` (`rank_s(Q)`),
minimal space `minSpace Q` (`Lin(Q)`), uniqueness of the minimal space (Claim 2.4), containment in
any representation (Fact 2.6), and irreducibility iff `2 ≤ sRank Q`.
-/

public section

namespace Papers.arxiv_2202_04932

open Finset MvPolynomial Matrix

/-! ### Symmetric matrix, quadratic rank `sRank`, and minimal space `minSpace` -/

/-- The symmetric `n × n` matrix associated to a polynomial via second partial derivatives:
`(quadMatrix Q) i j = (1 / 2) * (∂²Q / ∂xᵢ∂xⱼ)(0)`. For `Q ∈ QuadForms n`, `Q =
  xᵀ (quadMatrix Q) x`. -/
noncomputable def quadMatrix {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (1 / 2 : ℂ) * (pderiv i (pderiv j Q)).coeff 0

lemma quadMatrix_isSymm {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) : (quadMatrix Q).IsSymm := by
  ext i j
  simp only [transpose_apply, quadMatrix, Matrix.of_apply, pderiv_comm i j Q]

lemma quadMatrix_add {n : ℕ} (P Q : MvPolynomial (Fin n) ℂ) :
    quadMatrix (P + Q) = quadMatrix P + quadMatrix Q := by
  ext i j
  simp [quadMatrix, mul_add]

lemma quadMatrix_smul {n : ℕ} (c : ℂ) (Q : MvPolynomial (Fin n) ℂ) :
    quadMatrix (c • Q) = c • quadMatrix Q := by
  ext i j
  simp only [quadMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Derivation.map_smul, Derivation.map_smul, coeff_smul, smul_eq_mul]
  ring

lemma quadMatrix_zero {n : ℕ} : quadMatrix (0 : MvPolynomial (Fin n) ℂ) = 0 := by
  ext i j; simp [quadMatrix]

lemma pderiv_eq_two_mul_quadMatrix {n : ℕ} {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2)
    (i : Fin n) :
    pderiv i Q = ∑ j : Fin n, C (2 * quadMatrix Q i j) * X j := by
  have h1 : (pderiv i Q).IsHomogeneous 1 := hQ.pderiv
  conv_lhs => rw [← mkLinearForm_linearVec h1, mkLinearForm_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  have hpd := pderiv_linearForm h1 j
  have hcoeff := congrArg (fun p : MvPolynomial (Fin n) ℂ => p.coeff 0) hpd
  simp only [coeff_C, ↓reduceIte] at hcoeff
  rw [quadMatrix, Matrix.of_apply, pderiv_comm i j Q, ← hcoeff]
  ring

lemma quad_eq_sum_quadMatrix {n : ℕ} {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2) :
    Q = ∑ i : Fin n, ∑ j : Fin n, C (quadMatrix Q i j) * X i * X j := by
  have heuler : ∑ i : Fin n, X i * pderiv i Q = (2 : ℂ) • Q := by
    calc ∑ i : Fin n, X i * pderiv i Q
        = 2 * Q := by simpa [nsmul_eq_mul] using hQ.sum_X_mul_pderiv
      _ = (2 : ℂ) • Q := by rw [← C_mul', map_ofNat]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  calc Q = (2 : ℂ)⁻¹ • ((2 : ℂ) • Q) := (inv_smul_smul₀ h2 Q).symm
    _ = C (2 : ℂ)⁻¹ * ∑ i : Fin n, X i * pderiv i Q := by rw [← heuler, C_mul']
    _ = ∑ i : Fin n, ∑ j : Fin n, C (quadMatrix Q i j) * X i * X j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pderiv_eq_two_mul_quadMatrix hQ i, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, ← mul_assoc, mul_right_comm (C (2 : ℂ)⁻¹) (X i), ← map_mul]
        have : (2 : ℂ)⁻¹ * (2 * quadMatrix Q i j) = quadMatrix Q i j := by ring
        rw [this]

lemma quadMatrix_mul_linear {n : ℕ} {a b : MvPolynomial (Fin n) ℂ}
    (ha : a ∈ LinearForms n) (hb : b ∈ LinearForms n) (i j : Fin n) :
    quadMatrix (a * b) i j =
      (1 / 2 : ℂ) * (linearVec a i * linearVec b j + linearVec a j * linearVec b i) := by
  simp only [quadMatrix, Matrix.of_apply, pderiv_mul, map_add,
    pderiv_linearForm ha, pderiv_linearForm hb, pderiv_C, zero_mul, mul_zero, zero_add, add_zero,
    ← map_mul]
  rw [← map_add (C : ℂ →+* MvPolynomial (Fin n) ℂ), coeff_C]
  simp only [↓reduceIte]
  ring

lemma eval_quad_eq_dotProduct {n : ℕ} {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2)
    (x : Fin n → ℂ) :
    eval x Q = x ⬝ᵥ (quadMatrix Q *ᵥ x) := by
  conv_lhs => rw [quad_eq_sum_quadMatrix hQ]
  simp only [map_sum, map_mul, eval_C, eval_X, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma quad_eq_of_eval_eq {n : ℕ} {P Q : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous 2) (hQ : Q.IsHomogeneous 2)
    (heval : ∀ x : Fin n → ℂ, eval x P = eval x Q) : P = Q := by
  have hsub : (P - Q).IsHomogeneous 2 := hP.sub hQ
  have h0 : P - Q = 0 := hsub.eq_zero_of_forall_eval_eq_zero fun x => by
    rw [map_sub, heval x, sub_self]
  exact sub_eq_zero.mp h0

lemma quadMatrix_eq_of_eval_eq {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsSymm) (hN : N.IsSymm)
    (h : ∀ x : Fin n → ℂ, x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (N *ᵥ x)) : M = N := by
  ext i j
  have hpol : ∀ x y : Fin n → ℂ,
      (x + y) ⬝ᵥ (M *ᵥ (x + y)) - x ⬝ᵥ (M *ᵥ x) - y ⬝ᵥ (M *ᵥ y) =
        2 * (x ⬝ᵥ (M *ᵥ y)) := by
    intro x y
    have hsym : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
      rw [dotProduct_mulVec, ← dotProduct_comm, ← mulVec_transpose, hM.eq]
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym]
    ring
  have hpolN : ∀ x y : Fin n → ℂ,
      (x + y) ⬝ᵥ (N *ᵥ (x + y)) - x ⬝ᵥ (N *ᵥ x) - y ⬝ᵥ (N *ᵥ y) =
        2 * (x ⬝ᵥ (N *ᵥ y)) := by
    intro x y
    have hsym : y ⬝ᵥ (N *ᵥ x) = x ⬝ᵥ (N *ᵥ y) := by
      rw [dotProduct_mulVec, ← dotProduct_comm, ← mulVec_transpose, hN.eq]
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym]
    ring
  have h2 := hpol (Pi.single i 1) (Pi.single j 1)
  have h2N := hpolN (Pi.single i 1) (Pi.single j 1)
  have heq : 2 * (Pi.single i (1 : ℂ) ⬝ᵥ (M *ᵥ Pi.single j 1)) =
      2 * (Pi.single i (1 : ℂ) ⬝ᵥ (N *ᵥ Pi.single j 1)) := by
    rw [← h2, ← h2N, h, h, h]
  have hdot := mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) heq
  simpa [dotProduct, mulVec, Pi.single_apply] using hdot

/-- Predicate that `Q` admits a representation `Q = ∑ k : Fin r, a k * b k` as a sum of `r`
products of homogeneous linear forms. -/
@[expose] def HasQuadRep {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) (r : ℕ) : Prop :=
  ∃ a b : Fin r → MvPolynomial (Fin n) ℂ,
    (∀ k, a k ∈ LinearForms n) ∧ (∀ k, b k ∈ LinearForms n) ∧
      Q = ∑ k : Fin r, a k * b k

/-- The quadratic rank `rank_s(Q)` (Definition 2.3): the minimal `r` such that `Q` is a sum of `r`
products of homogeneous linear forms. -/
noncomputable def sRank {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) : ℕ :=
  sInf {r : ℕ | HasQuadRep Q r}

/-- The minimal linear space `Lin(Q)` (Definition 2.5), defined canonically as the span of the
first partial derivatives `{∂Q/∂xᵢ}` and shown in `minimal_rep_span_eq_minSpace` to equal the span
of the linear forms in every minimal representation of `Q`. -/
@[expose] noncomputable def minSpace {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) :
    Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
  Submodule.span ℂ (Set.range fun i : Fin n => pderiv i Q)

/-- The minimal linear space `Lin(S) = ∑_{Q ∈ S} Lin(Q)` of a set of quadratic polynomials
(Definition 2.5). -/
@[expose] noncomputable def minSpaceSet {n : ℕ} (S : Set (MvPolynomial (Fin n) ℂ)) :
    Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
  ⨆ Q ∈ S, minSpace Q

/-- `minSpace Q ≤ W` holds iff every first partial derivative `pderiv i Q` lies in `W`. -/
lemma minSpace_le_iff {n : ℕ} {Q : MvPolynomial (Fin n) ℂ}
    {W : Submodule ℂ (MvPolynomial (Fin n) ℂ)} :
    minSpace Q ≤ W ↔ ∀ i : Fin n, pderiv i Q ∈ W := by
  rw [minSpace, Submodule.span_le]
  exact ⟨fun h i => h ⟨i, rfl⟩, fun h _ ⟨i, hi⟩ => hi ▸ h i⟩

/-- If a linear map `f` satisfies `minSpace (f Q) = (minSpace Q).map f` on `S`, then
`minSpaceSet (f '' S) = (minSpaceSet S).map f`. -/
lemma minSpaceSet_image_eq_map {n m : ℕ}
    (f : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin m) ℂ)
    (S : Set (MvPolynomial (Fin n) ℂ))
    (hf : ∀ Q ∈ S, minSpace (f Q) = (minSpace Q).map f) :
    minSpaceSet (f '' S) = (minSpaceSet S).map f := by
  simp only [minSpaceSet, Submodule.map_iSup, iSup_image]
  exact iSup_congr fun Q => iSup_congr fun hQ => hf Q hQ

lemma minSpace_le_linearForms {n : ℕ} {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2) :
    minSpace Q ≤ LinearForms n := by
  rw [minSpace, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact hQ.pderiv

lemma minSpaceSet_le_linearForms {n : ℕ} {S : Set (MvPolynomial (Fin n) ℂ)}
    (hS : ∀ Q ∈ S, Q.IsHomogeneous 2) : minSpaceSet S ≤ LinearForms n :=
  iSup₂_le fun Q hQ => minSpace_le_linearForms (hS Q hQ)

lemma minSpace_zero {n : ℕ} : minSpace (0 : MvPolynomial (Fin n) ℂ) = ⊥ := by
  simp [minSpace]

lemma minSpace_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (Q : MvPolynomial (Fin n) ℂ) :
    minSpace (c • Q) = minSpace Q := by
  refine le_antisymm ?_ ?_
  · rw [minSpace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [Derivation.map_smul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)
  · rw [minSpace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    have h1 : pderiv i Q = c⁻¹ • pderiv i (c • Q) := by
      rw [Derivation.map_smul, inv_smul_smul₀ hc]
    rw [h1]
    exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span ⟨i, rfl⟩)

lemma minSpace_add_le {n : ℕ} (P Q : MvPolynomial (Fin n) ℂ) :
    minSpace (P + Q) ≤ minSpace P ⊔ minSpace Q := by
  rw [minSpace, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  dsimp only
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))
    (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))

lemma minSpace_neg {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) : minSpace (-Q) = minSpace Q := by
  simpa using minSpace_smul (show (-1 : ℂ) ≠ 0 by norm_num) Q

lemma minSpace_sub_le {n : ℕ} (P Q : MvPolynomial (Fin n) ℂ) :
    minSpace (P - Q) ≤ minSpace P ⊔ minSpace Q := by
  rw [sub_eq_add_neg, ← minSpace_neg Q]
  exact minSpace_add_le P (-Q)

lemma minSpace_eq_bot_iff {n : ℕ} {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2) :
    minSpace Q = ⊥ ↔ Q = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, minSpace_zero]⟩
  have hpd : ∀ i : Fin n, pderiv i Q = 0 := fun i =>
    (Submodule.mem_bot ℂ).mp (h ▸ Submodule.subset_span ⟨i, rfl⟩)
  have heuler := hQ.sum_X_mul_pderiv
  simp only [hpd, mul_zero, Finset.sum_const_zero] at heuler
  have h2 : (2 : ℂ) • Q = 0 := by simpa [nsmul_eq_mul, Algebra.smul_def] using heuler.symm
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Fact 2.6 (`cor:containMS`): for any representation `Q = ∑_{k=1}^m a_k b_k` of a quadratic
polynomial, `Lin(Q) ⊆ span {a_k, b_k}`. -/
theorem minSpace_le_span_of_rep {n m : ℕ} {Q : MvPolynomial (Fin n) ℂ}
    {a b : Fin m → MvPolynomial (Fin n) ℂ}
    (ha : ∀ k, a k ∈ LinearForms n) (hb : ∀ k, b k ∈ LinearForms n)
    (hQ : Q = ∑ k : Fin m, a k * b k) :
    minSpace Q ≤ Submodule.span ℂ (Set.range a ∪ Set.range b) := by
  rw [minSpace, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  dsimp only
  rw [hQ, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [pderiv_mul, pderiv_linearForm (ha k) i, pderiv_linearForm (hb k) i, C_mul',
    mul_comm (a k), C_mul']
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨k, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨k, rfl⟩)))

lemma minSpace_mul_le {n : ℕ} {a b : MvPolynomial (Fin n) ℂ}
    (ha : a ∈ LinearForms n) (hb : b ∈ LinearForms n) :
    minSpace (a * b) ≤ Submodule.span ℂ ({a, b} : Set (MvPolynomial (Fin n) ℂ)) := by
  have h := minSpace_le_span_of_rep (m := 1) (Q := a * b) (a := fun _ => a) (b := fun _ => b)
    (fun _ => ha) (fun _ => hb) (by simp)
  refine h.trans (Submodule.span_mono ?_)
  rintro x (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> simp

lemma finrank_minSpace_eq_rank {n : ℕ} {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2) :
    Module.finrank ℂ (minSpace Q) = (quadMatrix Q).rank := by
  have hmap : Submodule.map linearVec (minSpace Q) = LinearMap.range (quadMatrix Q).mulVecLin := by
    rw [minSpace, Submodule.map_span, Matrix.range_mulVecLin]
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      dsimp only
      have hrow : linearVec (pderiv i Q) = (2 : ℂ) • (quadMatrix Q) i := by
        rw [pderiv_eq_two_mul_quadMatrix hQ i, ← mkLinearForm_apply, linearVec_mkLinearForm]
        ext j; simp
      rw [hrow]
      refine Submodule.smul_mem _ 2 (Submodule.subset_span ⟨i, ?_⟩)
      ext j
      simp [Matrix.col, (quadMatrix_isSymm Q).apply i j]
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hcol : (quadMatrix Q).col i = (2 : ℂ)⁻¹ • linearVec (pderiv i Q) := by
        rw [pderiv_eq_two_mul_quadMatrix hQ i, ← mkLinearForm_apply, linearVec_mkLinearForm]
        ext j
        simp [Matrix.col, (quadMatrix_isSymm Q).apply i j]
      rw [hcol]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨pderiv i Q, ⟨i, rfl⟩, rfl⟩)
  have hinj : Set.InjOn linearVec (minSpace Q : Set (MvPolynomial (Fin n) ℂ)) := by
    intro a ha b hb hab
    rw [← mkLinearForm_linearVec (minSpace_le_linearForms hQ ha),
      ← mkLinearForm_linearVec (minSpace_le_linearForms hQ hb), hab]
  have heq : Module.finrank ℂ (minSpace Q) =
    Module.finrank ℂ (Submodule.map linearVec (minSpace Q)) := by
    refine (LinearEquiv.ofInjective (linearVec.domRestrict (minSpace Q)) fun x y h =>
      Subtype.ext (hinj x.2 y.2 h)).finrank_eq.trans ?_
    refine congrArg (fun S : Submodule ℂ (Fin n → ℂ) => Module.finrank ℂ S) ?_
    ext v
    simp [Submodule.mem_map]
  rw [heq, hmap]
  rfl

lemma exists_sum_squares_of_quad {n : ℕ} {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2) :
    ∃ (r : ℕ) (y : Fin r → MvPolynomial (Fin n) ℂ),
      r = (quadMatrix Q).rank ∧
      (∀ k, y k ∈ LinearForms n) ∧
      LinearIndependent ℂ y ∧
      Q = ∑ k : Fin r, y k ^ 2 := by
  classical
  let qf : QuadraticForm ℂ (Fin n → ℂ) := (Matrix.toBilin' (quadMatrix Q)).toQuadraticMap
  have hqf_eval : ∀ x : Fin n → ℂ, qf x = eval x Q := fun x => by
    rw [eval_quad_eq_dotProduct hQ x]
    exact Matrix.toBilin'_apply' (quadMatrix Q) x x
  obtain ⟨w, ⟨iso1⟩⟩ := qf.equivalent_weightedSumSquares
  let iso2 := QuadraticForm.isometryEquivSumSquares w
  let iso := iso1.trans iso2
  let S : Finset (Fin (Module.finrank ℂ (Fin n → ℂ))) := univ.filter fun i => w i ≠ 0
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin (Module.finrank ℂ (Fin n → ℂ)) → ℂ) := iso.toLinearEquiv
  let y : Fin S.card → MvPolynomial (Fin n) ℂ := fun k =>
    mkLinearForm fun j => L (Pi.single j 1) (eS k).1
  have hy_lin : ∀ k, y k ∈ LinearForms n := fun k => mkLinearForm_mem _
  have hy_eval : ∀ (k : Fin S.card) (x : Fin n → ℂ), eval x (y k) = L x (eS k).1 := by
    intro k x
    rw [eval_linearForm (hy_lin k), linearVec_mkLinearForm]
    have hx : x = ∑ j : Fin n, x j • Pi.single j 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hQ_eq : Q = ∑ k : Fin S.card, y k ^ 2 := by
    refine quad_eq_of_eval_eq hQ (IsHomogeneous.sum _ _ _ fun k _ => by
      simpa [pow_two] using (hy_lin k).mul (hy_lin k)) fun x => ?_
    rw [← hqf_eval x, ← iso.map_app x]
    change QuadraticMap.weightedSumSquares ℂ
        (fun i => if w i = 0 then (0 : ℂ) else 1) (L x) = eval x (∑ k : Fin S.card, y k ^ 2)
    rw [QuadraticMap.weightedSumSquares_apply, map_sum]
    have hfilt : ∑ i : Fin (Module.finrank ℂ (Fin n → ℂ)),
        (if w i = 0 then (0 : ℂ) else (1 : ℂ)) • (L x i * L x i) =
        ∑ i ∈ S, L x i ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => w i ≠ 0)]
      have h0 : ∑ i ∈ univ.filter (fun i => ¬ w i ≠ 0),
          (if w i = 0 then (0 : ℂ) else (1 : ℂ)) • (L x i * L x i) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have : w i = 0 := not_not.mp (mem_filter.mp hi).2
          simp [this]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : w i ≠ 0 := (mem_filter.mp hi).2
      simp [hne, pow_two]
    rw [hfilt, ← Finset.sum_coe_sort S]
    refine (Fintype.sum_equiv eS _ _ fun k => ?_).symm
    rw [map_pow, hy_eval k x]
  have hy_li : LinearIndependent ℂ y := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    let v : Fin (Module.finrank ℂ (Fin n → ℂ)) → ℂ := Pi.single (eS k).1 1
    let x := L.symm v
    have hev := congrArg (eval x) hc
    rw [map_zero, map_sum] at hev
    simp only [Algebra.smul_def, map_mul, hy_eval, x, LinearEquiv.apply_symm_apply, v,
      Pi.single_apply] at hev
    rw [Finset.sum_eq_single k] at hev
    · simpa using hev
    · intro l _ hlk
      have hne : (eS l).1 ≠ (eS k).1 := fun h => hlk (eS.injective (Subtype.ext h))
      simp [hne]
    · intro hk; exact absurd (mem_univ k) hk
  have hr_eq : S.card = (quadMatrix Q).rank := by
    rw [← finrank_minSpace_eq_rank hQ]
    have hsp : minSpace Q = Submodule.span ℂ (Set.range y) := by
      refine le_antisymm ?_ ?_
      · have h1 := minSpace_le_span_of_rep (a := y) (b := y) hy_lin hy_lin
          (by simpa [pow_two] using hQ_eq)
        simpa [Set.union_self] using h1
      · rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        let v : Fin (Module.finrank ℂ (Fin n → ℂ)) → ℂ := Pi.single (eS k).1 1
        let x := L.symm v
        have hcomb : ∑ i : Fin n, x i • pderiv i Q = (2 : ℂ) • y k := by
          rw [hQ_eq]
          simp only [map_sum, pderiv_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one,
            Finset.smul_sum]
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single k]
          · have hx_y : ∑ i : Fin n, x i • (2 * y k * pderiv i (y k)) =
                (2 * eval x (y k)) • y k := by
              have h1 : ∀ i, x i • (2 * y k * pderiv i (y k)) =
                  (2 * (linearVec (y k) i * x i)) • y k := fun i => by
                rw [pderiv_linearForm (hy_lin k) i, ← C_mul', ← C_mul']
                simp only [map_mul, map_ofNat]; ring
              simp_rw [h1, ← Finset.sum_smul, ← Finset.mul_sum]
              rw [eval_linearForm (hy_lin k) x, dotProduct]
            rw [hx_y, hy_eval k x]
            simp [x, v]
          · intro l _ hlk
            have h1 : ∀ i, x i • (2 * y l * pderiv i (y l)) =
                (2 * (linearVec (y l) i * x i)) • y l := fun i => by
              rw [pderiv_linearForm (hy_lin l) i, ← C_mul', ← C_mul']
              simp only [map_mul, map_ofNat]; ring
            simp_rw [h1, ← Finset.sum_smul, ← Finset.mul_sum]
            rw [← dotProduct, ← eval_linearForm (hy_lin l) x, hy_eval l x]
            have hne : (eS l).1 ≠ (eS k).1 := fun h => hlk (eS.injective (Subtype.ext h))
            simp [x, v, hne]
          · intro hk; exact absurd (mem_univ k) hk
        have hmem : (2 : ℂ) • y k ∈ minSpace Q := by
          rw [← hcomb]
          exact Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have : y k = (2 : ℂ)⁻¹ • ((2 : ℂ) • y k) := (inv_smul_smul₀ two_ne_zero _).symm
        rw [this]
        exact Submodule.smul_mem _ _ hmem
    rw [hsp, finrank_span_eq_card hy_li, Fintype.card_fin]
  exact ⟨S.card, y, hr_eq, hy_lin, hy_li, hQ_eq⟩

lemma hasQuadRep_of_rank {n : ℕ} {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2) :
    HasQuadRep Q (((quadMatrix Q).rank + 1) / 2) := by
  obtain ⟨r, y, hr, hy_lin, _, hQ_eq⟩ := exists_sum_squares_of_quad hQ
  rw [← hr]
  set m := (r + 1) / 2
  let a : Fin m → MvPolynomial (Fin n) ℂ := fun k =>
    if h2 : 2 * k.val + 1 < r then
      y ⟨2 * k.val, by omega⟩ + Complex.I • y ⟨2 * k.val + 1, h2⟩
    else y ⟨2 * k.val, by omega⟩
  let b : Fin m → MvPolynomial (Fin n) ℂ := fun k =>
    if h2 : 2 * k.val + 1 < r then
      y ⟨2 * k.val, by omega⟩ - Complex.I • y ⟨2 * k.val + 1, h2⟩
    else y ⟨2 * k.val, by omega⟩
  refine ⟨a, b, fun k => ?_, fun k => ?_, ?_⟩
  · dsimp [a]; split_ifs
    · exact add_mem (hy_lin _) (Submodule.smul_mem _ _ (hy_lin _))
    · exact hy_lin _
  · dsimp [b]; split_ifs
    · exact sub_mem (hy_lin _) (Submodule.smul_mem _ _ (hy_lin _))
    · exact hy_lin _
  · rw [hQ_eq]
    have hpair : ∀ k : Fin m, a k * b k =
        if h2 : 2 * k.val + 1 < r then
          y ⟨2 * k.val, by omega⟩ ^ 2 + y ⟨2 * k.val + 1, h2⟩ ^ 2
        else y ⟨2 * k.val, by omega⟩ ^ 2 := by
      intro k
      dsimp [a, b]
      split_ifs with h2
      · rw [Algebra.smul_def]
        have hI : (C Complex.I : MvPolynomial (Fin n) ℂ) ^ 2 = -1 := by
          rw [← map_pow, Complex.I_sq, map_neg, map_one]
        calc (y ⟨2 * k.val, by omega⟩ + C Complex.I * y ⟨2 * k.val + 1, h2⟩) *
              (y ⟨2 * k.val, by omega⟩ - C Complex.I * y ⟨2 * k.val + 1, h2⟩)
            = y ⟨2 * k.val, by omega⟩ ^ 2 -
                (C Complex.I : MvPolynomial (Fin n) ℂ) ^ 2 * y ⟨2 * k.val + 1, h2⟩ ^ 2 := by ring
          _ = y ⟨2 * k.val, by omega⟩ ^ 2 + y ⟨2 * k.val + 1, h2⟩ ^ 2 := by rw [hI]; ring
      · rw [pow_two]
    simp_rw [hpair]
    rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hm : m = t := by omega
      have hterm : ∀ k : Fin m, 2 * k.val + 1 < r := fun k => by omega
      simp only [hterm, ↓reduceDIte]
      rw [Finset.sum_add_distrib]
      have hpart : (univ : Finset (Fin r)) =
          (univ.image fun k : Fin m => (⟨2 * k.val, by omega⟩ : Fin r)) ∪
          (univ.image fun k : Fin m => (⟨2 * k.val + 1, by omega⟩ : Fin r)) := by
        ext ⟨j, hj⟩
        simp only [mem_univ, mem_union, mem_image, true_and, Fin.mk.injEq, true_iff]
        rcases Nat.even_or_odd j with ⟨u, hu⟩ | ⟨u, hu⟩
        · exact Or.inl ⟨⟨u, by omega⟩, by dsimp; omega⟩
        · exact Or.inr ⟨⟨u, by omega⟩, by dsimp; omega⟩
      have hdisj : Disjoint
          (univ.image fun k : Fin m => (⟨2 * k.val, by omega⟩ : Fin r))
          (univ.image fun k : Fin m => (⟨2 * k.val + 1, by omega⟩ : Fin r)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases mem_image.mp hx1 with ⟨k1, _, rfl⟩
        rcases mem_image.mp hx2 with ⟨k2, _, h⟩
        have := congrArg Fin.val h; dsimp at this; omega
      conv_lhs => rw [hpart, Finset.sum_union hdisj,
        Finset.sum_image (fun i _ j _ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)),
        Finset.sum_image (fun i _ j _ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega))]
    · have hm : m = t + 1 := by omega
      have hlast : (⟨t, by omega⟩ : Fin m) ∈ (univ : Finset (Fin m)) := mem_univ _
      conv_rhs => rw [← Finset.add_sum_erase _ _ hlast]
      have hnot : ¬ (2 * t + 1 < r) := by omega
      simp only [hnot, ↓reduceDIte]
      let ft : Fin t → Fin m := fun k => ⟨k.val, by omega⟩
      have her : (univ : Finset (Fin m)).erase ⟨t, by omega⟩ = univ.image ft := by
        ext ⟨j, hj⟩
        simp only [mem_erase, ne_eq, Fin.ext_iff, mem_univ, and_true, mem_image, ft, true_and]
        constructor
        · intro hne; exact ⟨⟨j, by omega⟩, rfl⟩
        · rintro ⟨k, hk⟩; have := k.isLt; omega
      have hft_inj : Function.Injective ft := fun a b h =>
        Fin.ext (by simpa [ft] using congrArg Fin.val h)
      have hsum_er :
          (∑ k : Fin t,
            if h2 : 2 * (ft k).val + 1 < r then
              y ⟨2 * (ft k).val, by omega⟩ ^ 2 + y ⟨2 * (ft k).val + 1, h2⟩ ^ 2
            else y ⟨2 * (ft k).val, by omega⟩ ^ 2) =
          ∑ k : Fin t,
            (y ⟨2 * k.val, by omega⟩ ^ 2 + y ⟨2 * k.val + 1, by omega⟩ ^ 2) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hlt : 2 * (ft k).val + 1 < r := by dsimp [ft]; omega
        simp only [hlt, ↓reduceDIte, ft]
      conv_rhs =>
        rw [her, Finset.sum_image (fun i _ j _ h => hft_inj h), hsum_er]
      rw [Finset.sum_add_distrib]
      have hpart : (univ : Finset (Fin r)) =
          insert (⟨2 * t, by omega⟩ : Fin r)
            ((univ.image fun k : Fin t => (⟨2 * k.val, by omega⟩ : Fin r)) ∪
             (univ.image fun k : Fin t => (⟨2 * k.val + 1, by omega⟩ : Fin r))) := by
        ext ⟨j, hj⟩
        simp only [mem_univ, mem_insert, mem_union, mem_image, true_and, true_iff, Fin.ext_iff]
        by_cases hj2t : j = 2 * t
        · exact Or.inl hj2t
        · right
          rcases Nat.even_or_odd j with ⟨u, hu⟩ | ⟨u, hu⟩
          · exact Or.inl ⟨⟨u, by omega⟩, by dsimp; omega⟩
          · exact Or.inr ⟨⟨u, by omega⟩, by dsimp; omega⟩
      have hdisj : Disjoint
          (univ.image fun k : Fin t => (⟨2 * k.val, by omega⟩ : Fin r))
          (univ.image fun k : Fin t => (⟨2 * k.val + 1, by omega⟩ : Fin r)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases mem_image.mp hx1 with ⟨k1, _, rfl⟩
        rcases mem_image.mp hx2 with ⟨k2, _, h⟩
        have := congrArg Fin.val h; dsimp at this; omega
      have hnot_ins : (⟨2 * t, by omega⟩ : Fin r) ∉
          (univ.image fun k : Fin t => (⟨2 * k.val, by omega⟩ : Fin r)) ∪
          (univ.image fun k : Fin t => (⟨2 * k.val + 1, by omega⟩ : Fin r)) := by
        simp only [mem_union, mem_image, mem_univ, true_and, Fin.ext_iff]
        rintro (⟨k, h⟩ | ⟨k, h⟩) <;> have := k.isLt <;> omega
      conv_lhs => rw [hpart, Finset.sum_insert hnot_ins, Finset.sum_union hdisj,
        Finset.sum_image (fun i _ j _ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)),
        Finset.sum_image (fun i _ j _ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega))]

/-- Exact formula `rank_s(Q) = ⌈rank(M_Q) / 2⌉` for every homogeneous quadratic polynomial `Q`. -/
theorem sRank_eq_rank_quadMatrix {n : ℕ} {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2) :
    sRank Q = ((quadMatrix Q).rank + 1) / 2 := by
  have hex : {r : ℕ | HasQuadRep Q r}.Nonempty := ⟨_, hasQuadRep_of_rank hQ⟩
  refine le_antisymm (Nat.sInf_le (hasQuadRep_of_rank hQ)) ?_
  have hmem : HasQuadRep Q (sRank Q) := Nat.sInf_mem hex
  rcases hmem with ⟨a, b, ha, hb, hrep⟩
  have hle := minSpace_le_span_of_rep ha hb hrep
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range a ∪ Set.range b)) :=
    Module.Finite.span_of_finite ℂ ((Set.finite_range a).union (Set.finite_range b))
  have hdim : Module.finrank ℂ (minSpace Q) ≤ 2 * sRank Q := by
    calc Module.finrank ℂ (minSpace Q)
        ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range a ∪ Set.range b)) :=
          Submodule.finrank_mono hle
      _ ≤ (univ.image a ∪ univ.image b).card := by
          have hcoe : ((univ.image a ∪ univ.image b : Finset _) : Set (MvPolynomial (Fin n) ℂ)) =
              Set.range a ∪ Set.range b := by
            ext x; simp
          rw [← hcoe]
          exact finrank_span_finset_le_card _
      _ ≤ (univ.image a).card + (univ.image b).card := Finset.card_union_le _ _
      _ ≤ sRank Q + sRank Q := Nat.add_le_add
            ((Finset.card_image_le).trans (by simp)) ((Finset.card_image_le).trans (by simp))
      _ = 2 * sRank Q := by omega
  rw [finrank_minSpace_eq_rank hQ] at hdim
  omega

lemma hasQuadRep_sRank {n : ℕ} {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2) :
    HasQuadRep Q (sRank Q) :=
  Nat.sInf_mem (s := {r : ℕ | HasQuadRep Q r}) ⟨_, hasQuadRep_of_rank hQ⟩

lemma sRank_le_of_hasQuadRep {n r : ℕ} {Q : MvPolynomial (Fin n) ℂ} (h : HasQuadRep Q r) :
    sRank Q ≤ r :=
  Nat.sInf_le h

lemma finrank_minSpace_le_two_mul_sRank {n : ℕ} {Q : MvPolynomial (Fin n) ℂ}
    (hQ : Q.IsHomogeneous 2) : Module.finrank ℂ (minSpace Q) ≤ 2 * sRank Q := by
  rw [finrank_minSpace_eq_rank hQ, sRank_eq_rank_quadMatrix hQ]
  omega

lemma sRank_eq_zero_iff {n : ℕ} {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2) :
    sRank Q = 0 ↔ Q = 0 := by
  rw [sRank_eq_rank_quadMatrix hQ, ← finrank_minSpace_eq_rank hQ, ← minSpace_eq_bot_iff hQ]
  have := finiteDimensional_of_le_linearForms (minSpace_le_linearForms hQ)
  rw [Submodule.finrank_eq_zero.symm]
  omega

lemma sRank_add_le {n : ℕ} {P Q : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous 2) (hQ : Q.IsHomogeneous 2) :
    sRank (P + Q) ≤ sRank P + sRank Q := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hrep₁⟩ := hasQuadRep_sRank hP
  obtain ⟨a₂, b₂, ha₂, hb₂, hrep₂⟩ := hasQuadRep_sRank hQ
  refine sRank_le_of_hasQuadRep ⟨Fin.append a₁ a₂, Fin.append b₁ b₂, ?_, ?_, ?_⟩
  · intro k; cases k using Fin.addCases <;> simp [ha₁, ha₂]
  · intro k; cases k using Fin.addCases <;> simp [hb₁, hb₂]
  · rw [Fin.sum_univ_add]
    conv_lhs => rw [hrep₁, hrep₂]
    simp

lemma sRank_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) {Q : MvPolynomial (Fin n) ℂ}
    (hQ : Q.IsHomogeneous 2) : sRank (c • Q) = sRank Q := by
  rw [sRank_eq_rank_quadMatrix (Submodule.smul_mem (QuadForms n) c hQ),
    sRank_eq_rank_quadMatrix hQ, ← finrank_minSpace_eq_rank (Submodule.smul_mem (QuadForms n) c hQ),
    ← finrank_minSpace_eq_rank hQ, minSpace_smul hc Q]

lemma sRank_neg {n : ℕ} {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2) :
    sRank (-Q) = sRank Q := by
  simpa using sRank_smul (show (-1 : ℂ) ≠ 0 by norm_num) hQ

lemma sRank_mul_le_one {n : ℕ} {a b : MvPolynomial (Fin n) ℂ}
    (ha : a ∈ LinearForms n) (hb : b ∈ LinearForms n) : sRank (a * b) ≤ 1 :=
  sRank_le_of_hasQuadRep ⟨fun _ => a, fun _ => b, fun _ => ha, fun _ => hb, by simp⟩

/-- Claim 2.4 (`cla:irr-quad-span`): in every minimal representation `Q = ∑_{k=1}^r a_k b_k` of a
homogeneous quadratic polynomial `Q`, the span of the linear forms `{a_k, b_k}` equals `minSpace Q`
(and hence is independent of the chosen minimal representation). -/
theorem minimal_rep_span_eq_minSpace {n : ℕ} {Q : MvPolynomial (Fin n) ℂ}
    (hQ : Q.IsHomogeneous 2) {a b : Fin (sRank Q) → MvPolynomial (Fin n) ℂ}
    (ha : ∀ k, a k ∈ LinearForms n) (hb : ∀ k, b k ∈ LinearForms n)
    (hrep : Q = ∑ k : Fin (sRank Q), a k * b k) :
    Submodule.span ℂ (Set.range a ∪ Set.range b) = minSpace Q := by
  refine le_antisymm ?_ (minSpace_le_span_of_rep ha hb hrep)
  have hkill : ∀ k : Fin (sRank Q),
      ∀ (f g : Fin (sRank Q) → MvPolynomial (Fin n) ℂ),
        (∀ j, f j ∈ LinearForms n) → (∀ j, g j ∈ LinearForms n) →
        Q = ∑ j : Fin (sRank Q), f j * g j → f k ∈ minSpace Q := by
    intro k f g hf hg hfg
    by_contra hnot
    have := finiteDimensional_linearForms n
    have := finiteDimensional_of_le_linearForms (minSpace_le_linearForms hQ)
    let fk : LinearForms n := ⟨f k, hf k⟩
    let M : Submodule ℂ (LinearForms n) := (minSpace Q).comap (LinearForms n).subtype
    have hfk_not : fk ∉ M := hnot
    obtain ⟨ψ, hψfk, hψM⟩ := Submodule.exists_le_ker_of_notMem hfk_not
    have hψ1 : ψ fk ≠ 0 := hψfk
    let φ : LinearForms n →ₗ[ℂ] ℂ := (ψ fk)⁻¹ • ψ
    have hφM : ∀ u ∈ minSpace Q, ∀ hu : u ∈ LinearForms n, φ ⟨u, hu⟩ = 0 := by
      intro u hu _
      have : ψ ⟨u, minSpace_le_linearForms hQ hu⟩ = 0 := LinearMap.mem_ker.mp (hψM hu)
      simp [φ, this]
    have hφfk : φ fk = 1 := by simp [φ, inv_mul_cancel₀ hψ1]
    let v : Fin n → ℂ := fun i => φ ⟨X i, isHomogeneous_X ℂ i⟩
    have hv_apply : ∀ (u : MvPolynomial (Fin n) ℂ) (hu : u ∈ LinearForms n),
        eval v u = φ ⟨u, hu⟩ := by
      intro u hu
      have hu_eq : (⟨u, hu⟩ : LinearForms n) =
          ∑ i : Fin n, linearVec u i • (⟨X i, isHomogeneous_X ℂ i⟩ : LinearForms n) := by
        apply Subtype.ext
        have h1 := (mkLinearForm_linearVec hu).symm
        rw [mkLinearForm_apply] at h1
        simpa [Submodule.coe_sum, SetLike.val_smul, C_mul'] using h1
      rw [eval_linearForm hu v]
      conv_rhs => rw [hu_eq, map_sum]
      simp only [dotProduct, map_smul, smul_eq_mul, v]
    have hv_ker : quadMatrix Q *ᵥ v = 0 := by
      ext i
      have hpd_mem : pderiv i Q ∈ minSpace Q := Submodule.subset_span ⟨i, rfl⟩
      have h0 : eval v (pderiv i Q) = 0 := by
        rw [hv_apply _ (minSpace_le_linearForms hQ hpd_mem)]
        exact hφM _ hpd_mem _
      rw [pderiv_eq_two_mul_quadMatrix hQ i] at h0
      simp only [map_sum, map_mul, eval_C, eval_X, mul_assoc, ← Finset.mul_sum] at h0
      have h2 := (mul_eq_zero.mp h0).resolve_left two_ne_zero
      simpa [mulVec, dotProduct] using h2
    let Tlin : LinearForms n →ₗ[ℂ] LinearForms n :=
      LinearMap.id - φ.smulRight fk
    let T := algHomOfLinearMap Tlin
    have hT_eval : ∀ (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ),
        eval x (T p) = eval (x - eval x (f k) • v) p := by
      intro p x
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hTc : T (C c) = C c := T.commutes c
        rw [hTc, eval_C, eval_C]
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, map_mul, hp, algHomOfLinearMap_X]
        congr 1
        simp only [Tlin, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
          Submodule.coe_sub, Submodule.coe_smul, map_sub, eval_X, ← C_mul', map_mul, eval_C,
          fk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v]
        ring
    have hTQ : T Q = Q := by
      refine quad_eq_of_eval_eq (algHomOfLinearMap_isHomogeneous Tlin hQ) hQ fun x => ?_
      rw [hT_eval Q x, eval_quad_eq_dotProduct hQ, eval_quad_eq_dotProduct hQ]
      have hsym : v ⬝ᵥ (quadMatrix Q *ᵥ x) = 0 := by
        rw [dotProduct_mulVec, ← dotProduct_comm, ← mulVec_transpose, (quadMatrix_isSymm Q).eq,
          hv_ker, dotProduct_zero]
      rw [mulVec_sub, mulVec_smul, hv_ker, smul_zero, sub_zero, sub_dotProduct, smul_dotProduct,
        hsym, smul_zero, sub_zero]
    have hTfk : T (f k) = 0 := by
      rw [algHomOfLinearMap_apply_linear Tlin (hf k)]
      simp [Tlin, fk, hφfk]
    have hQ_short : Q = ∑ j ∈ univ.erase k, T (f j) * T (g j) := by
      conv_lhs => rw [← hTQ, hfg]
      rw [map_sum, ← Finset.add_sum_erase _ _ (mem_univ k), map_mul, hTfk, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j _ => map_mul T (f j) (g j)
    have hcard : (univ.erase k : Finset (Fin (sRank Q))).card = sRank Q - 1 := by
      rw [Finset.card_erase_of_mem (mem_univ k), Finset.card_univ, Fintype.card_fin]
    let eEr : Fin (sRank Q - 1) ≃ (univ.erase k : Finset (Fin (sRank Q))) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    have hrep_short : HasQuadRep Q (sRank Q - 1) := by
      refine ⟨fun j => T (f (eEr j).1), fun j => T (g (eEr j).1),
        fun j => algHomOfLinearMap_isHomogeneous Tlin (hf _),
        fun j => algHomOfLinearMap_isHomogeneous Tlin (hg _), ?_⟩
      conv_lhs => rw [hQ_short]
      rw [← Finset.sum_coe_sort (univ.erase k)]
      exact (Fintype.sum_equiv eEr _ _ fun _ => rfl).symm
    have hle := sRank_le_of_hasQuadRep hrep_short
    have hpos : 0 < sRank Q := Nat.pos_of_ne_zero (fun h0 => by
      have : IsEmpty (Fin (sRank Q)) := by rw [h0]; infer_instance
      exact this.elim k)
    omega
  rw [Submodule.span_le]
  rintro x (⟨k, rfl⟩ | ⟨k, rfl⟩)
  · exact hkill k a b ha hb hrep
  · exact hkill k b a hb ha (by
      conv_lhs => rw [hrep]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _)

lemma mem_quadInSubspace_iff_minSpace_le {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2) :
    Q ∈ quadInSubspace V ↔ minSpace Q ≤ V := by
  constructor
  · intro hQV
    have hsub : Q ∈ polySubalg V := hQV.1
    have := finiteDimensional_linearForms n
    have := finiteDimensional_of_le_linearForms hV
    obtain ⟨e, heV, _⟩ := exists_algEquiv_subspace_prefix hV
    set Δ := Module.finrank ℂ V
    let E := algEquivOfLinearEquiv e
    have hE_vars : ∀ q ∈ polySubalg V, ∀ i : Fin n, Δ ≤ i.val → pderiv i (E q) = 0 := by
      intro q hq
      induction hq using Algebra.adjoin_induction with
      | mem v hv =>
        intro i hi
        have hev : E v = (e ⟨v, hV hv⟩).1 := algEquivOfLinearEquiv_apply_linear e (hV hv)
        rw [hev, pderiv_linearForm (e ⟨v, hV hv⟩).2 i, (heV ⟨v, hV hv⟩).mp hv i hi, map_zero]
      | algebraMap r =>
        intro i _
        rw [AlgEquiv.commutes]
        exact pderiv_C
      | add x y _ _ hx hy =>
        intro i hi; rw [map_add, map_add, hx i hi, hy i hi, add_zero]
      | mul x y _ _ hx hy =>
        intro i hi; rw [map_mul, pderiv_mul, hx i hi, hy i hi, zero_mul, mul_zero, add_zero]
    have hEQ : E Q = ∑ i : Fin n, ∑ j : Fin n,
        if i.val < Δ ∧ j.val < Δ then C (quadMatrix (E Q) i j) * X i * X j else 0 := by
      have hEQ2 : (E Q).IsHomogeneous 2 := algEquivOfLinearEquiv_isHomogeneous e hQ
      conv_lhs => rw [quad_eq_sum_quadMatrix hEQ2]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · rfl
      · have hzero : quadMatrix (E Q) i j = 0 := by
          rw [quadMatrix, Matrix.of_apply]
          by_cases hi : Δ ≤ i.val
          · rw [pderiv_comm i j, hE_vars Q hsub i hi]; simp
          · have hj : Δ ≤ j.val := by omega
            rw [hE_vars Q hsub j hj]; simp
        simp [hzero]
    have hQ_rep : Q = ∑ i : Fin n, ∑ j : Fin n,
        if i.val < Δ ∧ j.val < Δ then
          C (quadMatrix (E Q) i j) * E.symm (X i) * E.symm (X j) else 0 := by
      have h1 := congrArg E.symm hEQ
      rw [AlgEquiv.symm_apply_apply, map_sum] at h1
      conv_lhs => rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · rw [map_mul, map_mul, show E.symm (C (quadMatrix (E Q) i j)) = C (quadMatrix (E Q) i j)
          from E.symm.commutes _]
      · simp
    have hsym_mem : ∀ i : Fin n, i.val < Δ → E.symm (X i) ∈ V := by
      intro i hi
      have h1 : E.symm (X i) = (e.symm ⟨X i, isHomogeneous_X ℂ i⟩).1 := by
        rw [show E.symm = algEquivOfLinearEquiv e.symm from algEquivOfLinearEquiv_symm e]
        exact algEquivOfLinearEquiv_apply_linear e.symm (isHomogeneous_X ℂ i)
      rw [h1, heV]
      intro j hj
      simp only [LinearEquiv.apply_symm_apply, linearVec_X, Pi.single_apply]
      have hne : j ≠ i := fun h => by subst h; omega
      simp [hne]
    rw [minSpace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [hQ_rep, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    split_ifs with hkl
    · have hkV := hsym_mem k hkl.1
      have hlV := hsym_mem l hkl.2
      rw [mul_assoc, pderiv_C_mul, pderiv_mul, pderiv_linearForm (hV hkV) i,
        pderiv_linearForm (hV hlV) i, mul_add, ← mul_assoc, ← map_mul, C_mul',
        mul_comm (E.symm (X k)), ← mul_assoc, ← map_mul, C_mul']
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hlV) (Submodule.smul_mem _ _ hkV)
    · rw [map_zero]; exact zero_mem V
  · intro hmin
    refine ⟨?_, hQ⟩
    obtain ⟨a, b, ha, hb, hrep⟩ := hasQuadRep_sRank hQ
    have hsp := minimal_rep_span_eq_minSpace hQ ha hb hrep
    rw [hrep]
    refine Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ ?_ ?_
    · exact Algebra.subset_adjoin (hmin (hsp ▸ Submodule.subset_span (Or.inl ⟨k, rfl⟩)))
    · exact Algebra.subset_adjoin (hmin (hsp ▸ Submodule.subset_span (Or.inr ⟨k, rfl⟩)))

lemma finrank_quadInSubspace_le {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) :
    Module.finrank ℂ (quadInSubspace V) ≤ (Module.finrank ℂ V) ^ 2 := by
  have := finiteDimensional_of_le_linearForms hV
  have := finiteDimensional_quadForms n
  set d := Module.finrank ℂ V
  let b : Module.Basis (Fin d) ℂ V := Module.finBasisOfFinrankEq ℂ V rfl
  let S : Finset (MvPolynomial (Fin n) ℂ) :=
    (univ ×ˢ univ).image fun p : Fin d × Fin d => (b p.1).1 * (b p.2).1
  have hle : quadInSubspace V ≤ Submodule.span ℂ (S : Set (MvPolynomial (Fin n) ℂ)) := by
    intro Q hQ
    have hmin : minSpace Q ≤ V := (mem_quadInSubspace_iff_minSpace_le hV hQ.2).mp hQ
    obtain ⟨a, c, ha, hc, hrep⟩ := hasQuadRep_sRank hQ.2
    have hsp := minimal_rep_span_eq_minSpace hQ.2 ha hc hrep
    rw [hrep]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hak : a k ∈ V := hmin (hsp ▸ Submodule.subset_span (Or.inl ⟨k, rfl⟩))
    have hck : c k ∈ V := hmin (hsp ▸ Submodule.subset_span (Or.inr ⟨k, rfl⟩))
    have ha_eq : a k = ∑ i : Fin d, b.repr ⟨a k, hak⟩ i • (b i).1 := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr ⟨a k, hak⟩).symm
    have hc_eq : c k = ∑ j : Fin d, b.repr ⟨c k, hck⟩ j • (b j).1 := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr ⟨c k, hck⟩).symm
    rw [ha_eq, hc_eq, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩)))
  calc Module.finrank ℂ (quadInSubspace V)
      ≤ Module.finrank ℂ (Submodule.span ℂ (S : Set (MvPolynomial (Fin n) ℂ))) :=
        Submodule.finrank_mono hle
    _ ≤ S.card := finrank_span_finset_le_card S
    _ ≤ (univ ×ˢ univ : Finset (Fin d × Fin d)).card := Finset.card_image_le
    _ = d ^ 2 := by simp [sq]

/-- A homogeneous quadratic polynomial over `ℂ` is irreducible iff `rank_s(Q) ≥ 2` (equivalently
`dim(Lin(Q)) ≥ 3`). -/
theorem irreducible_iff_two_le_sRank {n : ℕ} {Q : MvPolynomial (Fin n) ℂ}
    (hQ : Q.IsHomogeneous 2) : Irreducible Q ↔ 2 ≤ sRank Q := by
  constructor
  · intro hIrr
    by_contra hlt
    have hle1 : sRank Q ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos (sRank Q) with h0 | h1
    · exact hIrr.ne_zero ((sRank_eq_zero_iff hQ).mp h0)
    · have hs1 : sRank Q = 1 := by omega
      obtain ⟨a, b, ha, hb, hrep⟩ := hs1 ▸ hasQuadRep_sRank hQ
      simp only [Fin.sum_univ_one] at hrep
      rcases hIrr.isUnit_or_isUnit hrep with hu | hu
      · obtain ⟨c, hc, hac⟩ := isUnit_mvPoly_iff.mp hu
        have ha0 : a 0 ≠ 0 := fun h => hc (C_eq_zero.mp (by rw [← hac, h]))
        have hdeg : (a 0).totalDegree = 1 := (ha 0).totalDegree ha0
        simp [hac] at hdeg
      · obtain ⟨c, hc, hbc⟩ := isUnit_mvPoly_iff.mp hu
        have hb0 : b 0 ≠ 0 := fun h => hc (C_eq_zero.mp (by rw [← hbc, h]))
        have hdeg : (b 0).totalDegree = 1 := (hb 0).totalDegree hb0
        simp [hbc] at hdeg
  · intro hge
    obtain ⟨r, y, hr, hy_lin, hy_li, hQ_eq⟩ := exists_sum_squares_of_quad hQ
    rw [sRank_eq_rank_quadMatrix hQ, ← hr] at hge
    have hr3 : 3 ≤ r := by omega
    have := finiteDimensional_linearForms n
    let U : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ (Set.range y)
    have hU_le : U ≤ LinearForms n := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hy_lin k
    have := finiteDimensional_of_le_linearForms hU_le
    have hU_dim : Module.finrank ℂ U = r := by
      rw [finrank_span_eq_card hy_li, Fintype.card_fin]
    have hr_le_n : r ≤ n :=
      hU_dim ▸ (Submodule.finrank_mono hU_le).trans_eq (linearForms_finrank n)
    let bU' : Module.Basis (Fin r) ℂ U := Module.Basis.span hy_li
    have := finiteDimensional_of_le_linearForms (perpSpace_le_linearForms U)
    have hsum : r + Module.finrank ℂ (perpSpace U) = n := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (perpSpace U)
      rw [sup_perpSpace_eq_linearForms U hU_le, inf_perpSpace_eq_bot U hU_le, finrank_bot,
        add_zero, linearForms_finrank, hU_dim] at h1
      exact h1.symm
    let bP : Module.Basis (Fin (Module.finrank ℂ (perpSpace U))) ℂ (perpSpace U) :=
      Module.finBasisOfFinrankEq ℂ (perpSpace U) rfl
    let eSplit : LinearForms n ≃ₗ[ℂ] (U × perpSpace U) :=
      { toFun := fun a =>
          (⟨a.1 - (projPerp U hU_le a).1, sub_projPerp_mem hU_le a⟩,
            ⟨(projPerp U hU_le a).1, projPerp_mem_perpSpace hU_le a⟩)
        map_add' := fun _ _ => by ext <;> simp [sub_add_sub_comm]
        map_smul' := fun _ _ => by ext <;> simp [smul_sub]
        invFun := fun p => ⟨p.1.1 + p.2.1, add_mem (hU_le p.1.2) (perpSpace_le_linearForms U p.2.2)⟩
        left_inv := fun a => by ext; simp
        right_inv := fun p => by
          have hp1 : projPerp U hU_le ⟨p.1.1, hU_le p.1.2⟩ = 0 :=
            projPerp_eq_zero_of_mem hU_le p.1.2
          have hp2 : projPerp U hU_le ⟨p.2.1, perpSpace_le_linearForms U p.2.2⟩ =
              ⟨p.2.1, perpSpace_le_linearForms U p.2.2⟩ :=
            projPerp_eq_self_of_mem_perp hU_le p.2.2
          have hadd : projPerp U hU_le
              ⟨p.1.1 + p.2.1, add_mem (hU_le p.1.2) (perpSpace_le_linearForms U p.2.2)⟩ =
              ⟨p.2.1, perpSpace_le_linearForms U p.2.2⟩ := by
            have : (⟨p.1.1 + p.2.1, add_mem (hU_le p.1.2) (perpSpace_le_linearForms U p.2.2)⟩ :
                LinearForms n) = ⟨p.1.1, hU_le p.1.2⟩ + ⟨p.2.1, perpSpace_le_linearForms U p.2.2⟩ :=
              rfl
            rw [this, map_add, hp1, hp2, zero_add]
          ext <;> simp [hadd] }
    let eCoord : (U × perpSpace U) ≃ₗ[ℂ] (Fin n → ℂ) :=
      { toFun := fun p i =>
          if hi : i.val < r then bU'.repr p.1 ⟨i.val, hi⟩ else bP.repr p.2 ⟨i.val - r, by omega⟩
        map_add' := fun p q => by ext i; by_cases hi : i.val < r <;> simp [hi]
        map_smul' := fun c p => by ext i; by_cases hi : i.val < r <;> simp [hi]
        invFun := fun f =>
          (bU'.repr.symm (Finsupp.equivFunOnFinite.symm fun k => f ⟨k.val, by omega⟩),
            bP.repr.symm (Finsupp.equivFunOnFinite.symm fun k => f ⟨r + k.val, by omega⟩))
        left_inv := fun p => by
          apply Prod.ext
          · apply bU'.repr.injective; ext k; simp
          · apply bP.repr.injective; ext k; simp
        right_inv := fun f => by
          ext i; dsimp only
          split_ifs with hi
          · simp
          · simp only [LinearEquiv.apply_symm_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
            congr 1; apply Fin.ext; dsimp; omega }
    let eLin : LinearForms n ≃ₗ[ℂ] LinearForms n :=
      (eSplit.trans eCoord).trans (linearFormsEquiv n).symm
    let E1 := algEquivOfLinearEquiv eLin
    have hEy : ∀ k : Fin r, E1 (y k) = X ⟨k.val, by omega⟩ := by
      intro k
      rw [algEquivOfLinearEquiv_apply_linear eLin (hy_lin k)]
      have hproj : projPerp U hU_le ⟨y k, hy_lin k⟩ = 0 :=
        projPerp_eq_zero_of_mem hU_le (Submodule.subset_span ⟨k, rfl⟩)
      have hbU_k : (⟨y k, Submodule.subset_span ⟨k, rfl⟩⟩ : U) = bU' k :=
        (Module.Basis.span_apply hy_li k).symm
      have h1 : (⟨y k - (projPerp U hU_le ⟨y k, hy_lin k⟩).1,
          sub_projPerp_mem hU_le ⟨y k, hy_lin k⟩⟩ : U) = bU' k :=
        Subtype.ext (by
          simp only [hproj, ZeroMemClass.coe_zero, sub_zero]
          exact congrArg Subtype.val hbU_k)
      have hperp0 : (⟨(projPerp U hU_le ⟨y k, hy_lin k⟩).1,
          projPerp_mem_perpSpace hU_le ⟨y k, hy_lin k⟩⟩ : perpSpace U) = 0 :=
        Subtype.ext (by simp [hproj])
      have hsub : eLin ⟨y k, hy_lin k⟩ =
          ⟨X ⟨k.val, by omega⟩, isHomogeneous_X ℂ _⟩ := by
        apply (linearFormsEquiv n).injective
        ext j
        have hX : (linearFormsEquiv n) ⟨X ⟨k.val, by omega⟩, isHomogeneous_X ℂ _⟩ j =
            Pi.single (M := fun _ => ℂ) (⟨k.val, by omega⟩ : Fin n) (1 : ℂ) j := by
          rw [linearFormsEquiv_apply]
          exact congrFun (linearVec_X (⟨k.val, by omega⟩ : Fin n)) j
        rw [hX]
        simp only [eLin, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, eCoord, eSplit,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, h1, hperp0,
          Module.Basis.repr_self, map_zero]
        split_ifs with hj
        · simp [Finsupp.single_apply, Pi.single_apply, Fin.ext_iff, eq_comm]
        · have hne : j ≠ ⟨k.val, by omega⟩ := fun h => hj (by rw [h]; exact k.isLt)
          simp [hne]
      exact congrArg Subtype.val hsub
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let φ2 : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
      MvPolynomial.aeval fun j =>
        if j.val = 0 then C (1 / 2 : ℂ) * (X i0 + X i1)
        else if j.val = 1 then C (1 / (2 * Complex.I)) * (X i0 - X i1)
        else X j
    let ψ2 : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
      MvPolynomial.aeval fun j =>
        if j.val = 0 then X i0 + C Complex.I * X i1
        else if j.val = 1 then X i0 - C Complex.I * X i1
        else X j
    have hφψ : φ2.comp ψ2 = AlgHom.id ℂ (MvPolynomial (Fin n) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, AlgHom.id_apply, ψ2, aeval_X]
      split_ifs with h0 h1
      · have : j = i0 := Fin.ext h0; subst this
        simp only [map_add, map_mul, aeval_C, φ2, aeval_X, ↓reduceIte,
          show i0.val = 0 from rfl, show i1.val = 1 from rfl, one_ne_zero]
        have hI : (C Complex.I : MvPolynomial (Fin n) ℂ) * C (1 / (2 * Complex.I)) =
            C (1 / 2 : ℂ) := by
          rw [← map_mul]; congr 1; field_simp
        have hhalf : (C (1 / 2 : ℂ) : MvPolynomial (Fin n) ℂ) + C (1 / 2 : ℂ) = 1 := by
          rw [← map_add]; norm_num
        calc C (1 / 2 : ℂ) * (X i0 + X i1) +
              C Complex.I * (C (1 / (2 * Complex.I)) * (X i0 - X i1))
            = C (1 / 2 : ℂ) * (X i0 + X i1) +
              (C Complex.I * C (1 / (2 * Complex.I))) * (X i0 - X i1) := by ring
          _ = C (1 / 2 : ℂ) * (X i0 + X i1) + C (1 / 2 : ℂ) * (X i0 - X i1) := by rw [hI]
          _ = (C (1 / 2 : ℂ) + C (1 / 2 : ℂ)) * X i0 := by ring
          _ = X i0 := by rw [hhalf, one_mul]
      · have : j = i1 := Fin.ext h1; subst this
        simp only [map_sub, map_mul, aeval_C, φ2, aeval_X, ↓reduceIte,
          show i0.val = 0 from rfl, show i1.val = 1 from rfl, one_ne_zero]
        have hI : (C Complex.I : MvPolynomial (Fin n) ℂ) * C (1 / (2 * Complex.I)) =
            C (1 / 2 : ℂ) := by
          rw [← map_mul]; congr 1; field_simp
        have hhalf : (C (1 / 2 : ℂ) : MvPolynomial (Fin n) ℂ) + C (1 / 2 : ℂ) = 1 := by
          rw [← map_add]; norm_num
        calc C (1 / 2 : ℂ) * (X i0 + X i1) -
              C Complex.I * (C (1 / (2 * Complex.I)) * (X i0 - X i1))
            = C (1 / 2 : ℂ) * (X i0 + X i1) -
              (C Complex.I * C (1 / (2 * Complex.I))) * (X i0 - X i1) := by ring
          _ = C (1 / 2 : ℂ) * (X i0 + X i1) - C (1 / 2 : ℂ) * (X i0 - X i1) := by rw [hI]
          _ = (C (1 / 2 : ℂ) + C (1 / 2 : ℂ)) * X i1 := by ring
          _ = X i1 := by rw [hhalf, one_mul]
      · simp [φ2, h0, h1]
    have hψφ : ψ2.comp φ2 = AlgHom.id ℂ (MvPolynomial (Fin n) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, AlgHom.id_apply, φ2, aeval_X]
      split_ifs with h0 h1
      · have : j = i0 := Fin.ext h0; subst this
        simp only [map_add, map_mul, aeval_C, ψ2, aeval_X, ↓reduceIte,
          show i0.val = 0 from rfl, show i1.val = 1 from rfl, one_ne_zero]
        have h2 : (C (1 / 2 : ℂ) : MvPolynomial (Fin n) ℂ) * (2 : MvPolynomial (Fin n) ℂ) = 1 := by
          rw [show (2 : MvPolynomial (Fin n) ℂ) = C 2 from rfl, ← map_mul]; norm_num
        calc C (1 / 2 : ℂ) * ((X i0 + C Complex.I * X i1) + (X i0 - C Complex.I * X i1))
            = (C (1 / 2 : ℂ) * 2) * X i0 := by ring
          _ = X i0 := by rw [h2, one_mul]
      · have : j = i1 := Fin.ext h1; subst this
        simp only [map_sub, map_mul, aeval_C, ψ2, aeval_X, ↓reduceIte,
          show i0.val = 0 from rfl, show i1.val = 1 from rfl, one_ne_zero]
        have h2I : (C (1 / (2 * Complex.I)) : MvPolynomial (Fin n) ℂ) * (2 * C Complex.I) = 1 := by
          rw [show (2 : MvPolynomial (Fin n) ℂ) = C 2 from rfl, ← map_mul, ← map_mul]
          have : (1 / (2 * Complex.I)) * (2 * Complex.I) = 1 := by field_simp
          rw [this, map_one]
        calc C (1 / (2 * Complex.I)) *
              ((X i0 + C Complex.I * X i1) - (X i0 - C Complex.I * X i1))
            = (C (1 / (2 * Complex.I)) * (2 * C Complex.I)) * X i1 := by ring
          _ = X i1 := by rw [h2I, one_mul]
      · simp [ψ2, h0, h1]
    let E2 : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
      AlgEquiv.ofAlgHom φ2 ψ2 hφψ hψφ
    let E := E1.trans E2
    let g : MvPolynomial (Fin n) ℂ :=
      ∑ k ∈ univ.filter (fun k : Fin r => 2 ≤
        k.val), (X ⟨k.val, by omega⟩ : MvPolynomial (Fin n) ℂ) ^ 2
    have hEQ : E Q = X i1 * X i0 + g := by
      have h1 : E1 Q = ∑ k : Fin r, (X ⟨k.val, by omega⟩ : MvPolynomial (Fin n) ℂ) ^ 2 := by
        conv_lhs => rw [hQ_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [map_pow, hEy k]
      change E2 (E1 Q) = X i1 * X i0 + g
      rw [h1, map_sum]
      have hsplit : (univ : Finset (Fin r)) =
          insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩
            (univ.filter fun k : Fin r => 2 ≤ k.val)) := by
        ext ⟨k, hk⟩
        simp only [mem_univ, mem_insert, mem_filter, Fin.mk.injEq, true_and, true_iff]
        omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have h01 : E2 (X i0 ^ 2) + E2 (X i1 ^ 2) = X i1 * X i0 := by
        have hI2 : (C (1 / (2 * Complex.I)) : MvPolynomial (Fin n) ℂ) ^ 2 = - C (1 / 4 : ℂ) := by
          rw [← map_pow, ← map_neg]; congr 1
          have : (2 * Complex.I) ^ 2 = -4 := by
            rw [mul_pow, Complex.I_sq]; norm_num
          rw [div_pow, one_pow, this]; ring
        have h14 : (C (1 / 2 : ℂ) : MvPolynomial (Fin n) ℂ) ^ 2 = C (1 / 4 : ℂ) := by
          rw [← map_pow]; congr 1; norm_num
        have h4 : (C (1 / 4 : ℂ) : MvPolynomial (Fin n) ℂ) * (4 : MvPolynomial (Fin n) ℂ) = 1 := by
          rw [show (4 : MvPolynomial (Fin n) ℂ) = C 4 from rfl, ← map_mul]; norm_num
        simp only [E2, AlgEquiv.ofAlgHom_apply, map_pow, φ2, aeval_X, show i0.val = 0 from rfl,
          show i1.val = 1 from rfl, ↓reduceIte, one_ne_zero]
        calc (C (1 / 2 : ℂ) * (X i0 + X i1)) ^ 2 +
              (C (1 / (2 * Complex.I)) * (X i0 - X i1)) ^ 2
            = C (1 / 2 : ℂ) ^ 2 * (X i0 + X i1) ^ 2 +
              C (1 / (2 * Complex.I)) ^ 2 * (X i0 - X i1) ^ 2 := by ring
          _ = C (1 / 4 : ℂ) * (X i0 + X i1) ^ 2 +
              (-C (1 / 4 : ℂ)) * (X i0 - X i1) ^ 2 := by rw [h14, hI2]
          _ = (C (1 / 4 : ℂ) * 4) * (X i1 * X i0) := by ring
          _ = X i1 * X i0 := by rw [h4, one_mul]
      have hrest : ∑ k ∈ univ.filter (fun k : Fin r => 2 ≤ k.val),
          E2 ((X ⟨k.val, by omega⟩ : MvPolynomial (Fin n) ℂ) ^ 2) = g := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk2 : 2 ≤ k.val := (mem_filter.mp hk).2
        simp [E2, φ2, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]
      rw [← add_assoc, h01, hrest]
    have hIrrE : Irreducible (E Q) := by
      rw [hEQ]
      refine MvPolynomial.irreducible_mul_X_add (X i1) g i0 (X_ne_zero i1) ?_ ?_ ?_
      · rw [MvPolynomial.vars_X]
        simp [i0, i1, Fin.ext_iff]
      · intro hi0g
        have hsub : g.vars ⊆ (univ.filter fun k : Fin r => 2 ≤ k.val).biUnion
            fun k => ((X ⟨k.val, by omega⟩ : MvPolynomial (Fin n) ℂ) ^ 2).vars :=
          MvPolynomial.vars_sum_subset _ _
        rcases mem_biUnion.mp (hsub hi0g) with ⟨k, hk, hik⟩
        have hk2 : 2 ≤ k.val := (mem_filter.mp hk).2
        have hsub2 : ((X ⟨k.val, by omega⟩ : MvPolynomial (Fin n) ℂ) ^ 2).vars ⊆
            (X ⟨k.val, by omega⟩ : MvPolynomial (Fin n) ℂ).vars := MvPolynomial.vars_pow _ _
        have heq := mem_singleton.mp (MvPolynomial.vars_X (R := ℂ) ▸ hsub2 hik)
        have := congrArg Fin.val heq; simp [i0] at this; omega
      · have hX1_irr : Irreducible (X i1 : MvPolynomial (Fin n) ℂ) :=
          irreducible_of_mem_linearForms (isHomogeneous_X ℂ i1) (X_ne_zero i1)
        have hX1_not_dvd : ¬ (X i1 ∣ g) := by
          rintro ⟨q, hq⟩
          have hev := congrArg (eval (Pi.single i2 (1 : ℂ))) hq
          have hlhs : eval (Pi.single i2 (1 : ℂ)) g = 1 := by
            simp only [g, map_sum, map_pow, eval_X, Pi.single_apply]
            rw [Finset.sum_eq_single (⟨2, by omega⟩ : Fin r)]
            · simp [i2]
            · intro k _ hk2
              have hne : (⟨k.val, by omega⟩ : Fin n) ≠ i2 := fun h =>
                hk2 (Fin.ext (by simpa [i2] using congrArg Fin.val h))
              simp [hne]
            · intro hmem; simp at hmem
          have hrhs : eval (Pi.single i2 (1 : ℂ)) (X i1 * q) = 0 := by
            rw [map_mul, eval_X, Pi.single_eq_of_ne (by simp [i1, i2, Fin.ext_iff]), zero_mul]
          rw [hlhs, hrhs] at hev
          exact one_ne_zero hev
        intro d hd1 hdg
        rcases hd1 with ⟨q, hq⟩
        rcases hX1_irr.isUnit_or_isUnit hq with hd_u | hq_u
        · exact hd_u
        · exfalso
          obtain ⟨u, rfl⟩ := hq_u
          have hX_dvd_d : X i1 ∣ d := ⟨((u⁻¹ : (MvPolynomial (Fin n) ℂ)ˣ) : _), by
            rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩
          exact hX1_not_dvd (hX_dvd_d.trans hdg)
    exact hIrrE.of_map


end Papers.arxiv_2202_04932

end
