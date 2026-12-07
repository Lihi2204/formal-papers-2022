module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Schwertner, F. N. C. Sobral, "On
   complexity constants of linear and quadratic models for derivative-free trust-region
   algorithms", arXiv:2205.11358, https://arxiv.org/abs/2205.11358. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11358.NaturalBasis

import PaperLib.Analysis.Matrix.CompactSVD
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Determined Poisedness, Unit-Ball Monomial Bounds, and Step-Matrix Inverse Bounds

This module formalizes determined polynomial poisedness, Lagrange interpolation polynomials,
$\Lambda$-poisedness, shift/scale and basis invariance, unit-ball supremum lower bounds for
general and natural polynomial bases, and the inverse operator-norm bounds for the scaled
determined linear and quadratic step matrices in Schwertner and Sobral (`arXiv:2205.11358v2`):

1. Determined poisedness `IsDetPoised`, Lagrange polynomials `detLagrangePoly`, the Kronecker
   interpolation identity `detLagrangePoly_apply_sample`, basis invariance
   `detLagrangePoly_basis_invariant`, $\Lambda$-poisedness `IsDetLambdaPoised`, and shift/scale
   invariance on closed Euclidean balls `isDetLambdaPoised_scaled_iff`.
2. Compactness lower bound `exists_sigma_inf_of_basis` for arbitrary polynomial bases, explicit
   unit-ball lower bounds `exists_mem_closedBall_abs_natLinearVec_ge` ($1$) and
   `exists_mem_closedBall_abs_natFullVec_ge` ($1/4$) for the linear and quadratic natural bases,
   and Euclidean-to-supremum rescaling `exists_scale_inf_norm_eq_one` and
   `exists_mem_closedBall_abs_linear_unit_ge` ($1/\sqrt{n+1}$).
3. Inverse bounds `norm_inv_scaledLinearStepMatrix_le` ($\Lambda \sqrt{n}$) and
   `norm_inv_scaledQuadStepMatrix_le` ($4 \Lambda \sqrt{(q + 1)^3}$) under determined
   $\Lambda$-poisedness.

## Main declarations

- `finSuccSumEquiv`, `fullIdxEquiv`, `natLinearFinBasis`, `natFullFinBasis`
- `IsDetPoised`, `detLagrangePoly`, `detLagrangePoly_apply_sample`
- `isDetPoised_basis_iff`, `detLagrangePoly_basis_invariant`, `IsDetLambdaPoised`
- `isDetLambdaPoised_basis_invariant`, `isDetLambdaPoised_scaled_iff`
- `exists_sigma_inf_of_basis`, `exists_mem_closedBall_abs_natLinearVec_ge`,
  `exists_mem_closedBall_abs_natFullVec_ge`
- `exists_scale_inf_norm_eq_one`, `exists_mem_closedBall_abs_linear_unit_ge`,
  `scale_inf_norm_eq_sqrt_of_const_unit`
- `norm_inv_scaledLinearStepMatrix_le`, `norm_inv_scaledQuadStepMatrix_le`

## Source correspondence

- `arxiv_paper.tex` (`arXiv:2205.11358v2`):
  - Section 2 (`\label{sec:determined}`, L198–207): determined poisedness, $\Lambda$-poisedness,
    and Lemma `\label{lema_08}` (`norm_inv_scaledLinearStepMatrix_le`,
    `norm_inv_scaledQuadStepMatrix_le`).
  - Section 3 (`\label{sec:underdetermined}`, L342–361): Lemma `\label{lema_aux_01}`
    (`exists_sigma_inf_of_basis`, `exists_mem_closedBall_abs_natFullVec_ge`,
    `exists_mem_closedBall_abs_natLinearVec_ge`) and Remark `\label{obs_01}`
    (`exists_scale_inf_norm_eq_one`, `exists_mem_closedBall_abs_linear_unit_ge`).

## Formalization Notes

- In Remark `\label{obs_01}` (`arxiv_paper.tex` L357, `arXiv:2205.11358v2`), the scaling factor
  for $\overline{v} \in \mathbb{R}^{n+1}$ with $\|\overline{v}\|_2 = 1$ and $v = \beta \overline{v}$
  satisfying $\|v\|_\infty = 1$ is written with open upper endpoint $\beta \in (0, \sqrt{n+1})$.
  When all $n + 1$ coordinates of $\overline{v}$ equal $(n + 1)^{-1/2}$, one has
  $\beta = \sqrt{n+1}$ (`scale_inf_norm_eq_sqrt_of_const_unit`), so the sharp interval is
  $1 \le \beta \le \sqrt{n+1}$ (`exists_scale_inf_norm_eq_one`). The concluding lower bound
  $\max_{x \in \overline{B}(0,1)} |\overline{v}^T \overline{\phi}(x)| \ge 1 / \sqrt{n+1}$
  (`exists_mem_closedBall_abs_linear_unit_ge`) holds unchanged for every unit vector.
-/

@[expose] public section

noncomputable section

open Filter Finset MvPolynomial TauCeti
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2205_11358

section BasisReindexing

/-- Canonical equivalence splitting `Fin (n + 1)` into `0` (`Fin 1`) and `Fin.succ i` (`Fin n`). -/
def finSuccSumEquiv (n : ℕ) : Fin (n + 1) ≃ Fin 1 ⊕ Fin n where
  toFun := Fin.cases (Sum.inl 0) (fun i ↦ Sum.inr i)
  invFun := fun k ↦ match k with
    | Sum.inl _ => 0
    | Sum.inr i => Fin.succ i
  left_inv := fun k ↦ by
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩ <;> simp
  right_inv := fun k ↦ by
    rcases k with a | i
    · rw [Subsingleton.elim a 0]; simp
    · simp

@[simp]
lemma finSuccSumEquiv_zero (n : ℕ) : finSuccSumEquiv n 0 = Sum.inl 0 := rfl

@[simp]
lemma finSuccSumEquiv_succ (n : ℕ) (i : Fin n) :
    finSuccSumEquiv n (Fin.succ i) = Sum.inr i := rfl

/-- Canonical equivalence splitting `Fin (quadDim n + 1)` into the constant index `0` and the
`quadDim n` non-constant monomial indices via `quadEquiv n`. -/
def fullIdxEquiv (n : ℕ) : Fin (quadDim n + 1) ≃ (Fin 1 ⊕ Fin n) ⊕ QuadIdx n where
  toFun := Fin.cases (Sum.inl (Sum.inl 0)) fun k ↦
    match quadEquiv n k with
    | Sum.inl i => Sum.inl (Sum.inr i)
    | Sum.inr p => Sum.inr p
  invFun := fun u ↦ match u with
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr i) => Fin.succ ((quadEquiv n).symm (Sum.inl i))
    | Sum.inr p => Fin.succ ((quadEquiv n).symm (Sum.inr p))
  left_inv := fun k ↦ by
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨m, rfl⟩
    · simp
    · dsimp only [Fin.cases_succ]
      cases hq : quadEquiv n m with
      | inl i =>
        have hm : (quadEquiv n).symm (Sum.inl i) = m := (quadEquiv n).symm_apply_eq.mpr hq.symm
        simp [hm]
      | inr p =>
        have hm : (quadEquiv n).symm (Sum.inr p) = m := (quadEquiv n).symm_apply_eq.mpr hq.symm
        simp [hm]
  right_inv := fun u ↦ by
    rcases u with (a | i) | p
    · rw [Subsingleton.elim a 0]; simp
    · simp
    · simp

@[simp]
lemma fullIdxEquiv_zero (n : ℕ) : fullIdxEquiv n 0 = Sum.inl (Sum.inl 0) := rfl

lemma natFullVec_fullIdxEquiv_succ (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (k : Fin (quadDim n)) :
    natFullVec n x (fullIdxEquiv n (Fin.succ k)) = natShiftedQuadVec n x k := by
  simp only [fullIdxEquiv, Equiv.coe_fn_mk, Fin.cases_succ, natShiftedQuadVec_def]
  cases quadEquiv n k <;> rfl

/-- Natural basis of `polynomialsDegLE (Fin n) 1` indexed by `Fin (n + 1)`. -/
def natLinearFinBasis (n : ℕ) : Module.Basis (Fin (n + 1)) ℝ (polynomialsDegLE (Fin n) 1) :=
  (natLinearBasis n).reindex (finSuccSumEquiv n).symm

@[simp]
lemma coe_natLinearFinBasis_apply (n : ℕ) (k : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin n)) :
    ((natLinearFinBasis n k : polynomialsDegLE (Fin n) 1) : EuclideanSpace ℝ (Fin n) → ℝ) x =
      natLinearVec n x (finSuccSumEquiv n k) := by
  simp [natLinearFinBasis]

/-- Natural basis of `polynomialsDegLE (Fin n) 2` indexed by `Fin (quadDim n + 1)`. -/
def natFullFinBasis (n : ℕ) :
    Module.Basis (Fin (quadDim n + 1)) ℝ (polynomialsDegLE (Fin n) 2) :=
  (natFullBasis n).reindex (fullIdxEquiv n).symm

@[simp]
lemma coe_natFullFinBasis_apply (n : ℕ) (k : Fin (quadDim n + 1))
    (x : EuclideanSpace ℝ (Fin n)) :
    ((natFullFinBasis n k : polynomialsDegLE (Fin n) 2) : EuclideanSpace ℝ (Fin n) → ℝ) x =
      natFullVec n x (fullIdxEquiv n k) := by
  simp [natFullFinBasis]

end BasisReindexing

section AffinePolynomialInvariance

private lemma totalDegree_finset_sum_le {ι α : Type*} {s : Finset α}
    {f : α → MvPolynomial ι ℝ} {d : ℕ} (h : ∀ a ∈ s, (f a).totalDegree ≤ d) :
    (∑ a ∈ s, f a).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)))

private lemma totalDegree_finset_prod_le {ι α : Type*} {s : Finset α}
    {f : α → MvPolynomial ι ℝ} {b : α → ℕ} (h : ∀ a ∈ s, (f a).totalDegree ≤ b a) :
    (∏ a ∈ s, f a).totalDegree ≤ ∑ a ∈ s, b a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans
      (add_le_add (h a (Finset.mem_insert_self a s))
        (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)))

private lemma totalDegree_pow_le {ι : Type*} (p : MvPolynomial ι ℝ) (e : ℕ)
    (hp : p.totalDegree ≤ 1) : (p ^ e).totalDegree ≤ e := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc (p ^ k * p).totalDegree ≤ (p ^ k).totalDegree + p.totalDegree := totalDegree_mul _ _
      _ ≤ k + 1 := add_le_add ih hp

/-- Closure of `polynomialsDegLE (Fin n) d` under affine precomposition `z ↦ a + c • z`. -/
theorem comp_affine_mem_polynomialsDegLE {n d : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : f ∈ polynomialsDegLE (Fin n) d) (a : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    (fun z ↦ f (a + c • z)) ∈ polynomialsDegLE (Fin n) d := by
  obtain ⟨P, hdeg, hP⟩ := (mem_polynomialsDegLE_iff (Fin n)).mp hf
  let g : Fin n → MvPolynomial (Fin n) ℝ := fun m ↦ C (a m) + C c * X m
  have hg_deg : ∀ m : Fin n, (g m).totalDegree ≤ 1 := by
    intro m
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    calc (C c * (X m : MvPolynomial (Fin n) ℝ)).totalDegree
        ≤ (C c : MvPolynomial (Fin n) ℝ).totalDegree +
            (X m : MvPolynomial (Fin n) ℝ).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + 1 := by simp [totalDegree_X]
      _ = 1 := by omega
  let Q : MvPolynomial (Fin n) ℝ := eval₂ C g P
  refine (mem_polynomialsDegLE_iff (Fin n)).mpr ⟨Q, ?_, ?_⟩
  · have hQ_sum : Q = ∑ s ∈ P.support, C (P.coeff s) * (s.prod fun m e ↦ g m ^ e) := by
      change eval₂Hom C g P = _
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [eval₂Hom, eval₂_monomial]
    rw [hQ_sum]
    refine totalDegree_finset_sum_le fun s hs ↦ ?_
    calc (C (P.coeff s) * (s.prod fun m e ↦ g m ^ e)).totalDegree
        ≤ (C (P.coeff s) : MvPolynomial (Fin n) ℝ).totalDegree +
            (s.prod fun m e ↦ g m ^ e).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + ∑ m ∈ s.support, s m := by
          refine add_le_add (by simp) ?_
          change (∏ m ∈ s.support, g m ^ s m).totalDegree ≤ ∑ m ∈ s.support, s m
          exact totalDegree_finset_prod_le fun m _ ↦ totalDegree_pow_le (g m) (s m) (hg_deg m)
      _ = (s.sum fun _ e ↦ e) := by simp [Finsupp.sum]
      _ ≤ P.totalDegree := le_totalDegree hs
      _ ≤ d := hdeg
  · ext z
    rw [← hP, polynomialEvalₗ_apply, polynomialEvalₗ_apply]
    have heval : ∀ R : MvPolynomial (Fin n) ℝ,
        eval (fun m ↦ z m) (eval₂ C g R) = eval (fun m ↦ (a + c • z) m) R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C r => simp
      | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X p₁ m ih => simp [ih, g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact heval P

/-- Linear automorphism of `polynomialsDegLE (Fin n) d` induced by `z ↦ a + c • z` (`c ≠ 0`). -/
def affineCompLinearEquiv {n : ℕ} (d : ℕ) (a : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : c ≠ 0) :
    polynomialsDegLE (Fin n) d ≃ₗ[ℝ] polynomialsDegLE (Fin n) d where
  toFun f := ⟨fun z ↦ f.1 (a + c • z), comp_affine_mem_polynomialsDegLE f.2 a c⟩
  map_add' _ _ := by ext z; rfl
  map_smul' _ _ := by ext z; rfl
  invFun f := ⟨fun x ↦ f.1 (-(c⁻¹ • a) + c⁻¹ • x),
    comp_affine_mem_polynomialsDegLE f.2 (-(c⁻¹ • a)) c⁻¹⟩
  left_inv f := by
    ext x
    change f.1 (a + c • (-(c⁻¹ • a) + c⁻¹ • x)) = f.1 x
    rw [smul_add, smul_neg, smul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, one_smul,
      add_neg_cancel_left]
  right_inv f := by
    ext z
    simp [smul_add, smul_smul, hc]

end AffinePolynomialInvariance

section DeterminedPoisedness

/-- Determined poisedness of a sample set `y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)` with respect
to a tuple of functions `φ`: nonsingularity of the square sample matrix `sampleMatrix φ y`. -/
def IsDetPoised {n p : ℕ} (φ : Fin (p + 1) → EuclideanSpace ℝ (Fin n) → ℝ)
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsUnit (sampleMatrix φ y)

lemma isDetPoised_def {n p : ℕ} (φ : Fin (p + 1) → EuclideanSpace ℝ (Fin n) → ℝ)
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    IsDetPoised φ y = IsUnit (sampleMatrix φ y) := rfl

lemma isDetPoised_iff {n p : ℕ} (φ : Fin (p + 1) → EuclideanSpace ℝ (Fin n) → ℝ)
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    IsDetPoised φ y ↔ IsUnit (sampleMatrix φ y) := Iff.rfl

/-- Determined Lagrange polynomial $\ell_j(x) = \sum_k [M(\phi, \mathcal{Y})^{-1}]_{k, j} \phi_k(x)$
associated with a basis tuple `φ` and sample points `y`. -/
def detLagrangePoly {n p : ℕ} (φ : Fin (p + 1) → EuclideanSpace ℝ (Fin n) → ℝ)
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (j : Fin (p + 1))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin (p + 1), (sampleMatrix φ y)⁻¹ k j * φ k x

lemma detLagrangePoly_def {n p : ℕ} (φ : Fin (p + 1) → EuclideanSpace ℝ (Fin n) → ℝ)
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (j : Fin (p + 1))
    (x : EuclideanSpace ℝ (Fin n)) :
    detLagrangePoly φ y j x = ∑ k : Fin (p + 1), (sampleMatrix φ y)⁻¹ k j * φ k x := rfl

/-- Kronecker interpolation property $\ell_j(y^i) = \delta_{i, j}$ for a determined poised set. -/
theorem detLagrangePoly_apply_sample {n p : ℕ}
    {φ : Fin (p + 1) → EuclideanSpace ℝ (Fin n) → ℝ}
    {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} (h : IsDetPoised φ y)
    (j i : Fin (p + 1)) :
    detLagrangePoly φ y j (y i) = if i = j then 1 else 0 := by
  have hdet : IsUnit (sampleMatrix φ y).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp h
  have hmul : (sampleMatrix φ y * (sampleMatrix φ y)⁻¹) i j =
      (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) i j := by
    rw [Matrix.mul_nonsing_inv _ hdet]
  rw [Matrix.mul_apply, Matrix.one_apply] at hmul
  rw [detLagrangePoly_def]
  convert hmul using 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sampleMatrix_apply, mul_comm]

/-- Membership of `detLagrangePoly` in `polynomialsDegLE (Fin n) d` for any basis `φ`. -/
theorem detLagrangePoly_mem_polynomialsDegLE {n p d : ℕ}
    (φ : Module.Basis (Fin (p + 1)) ℝ (polynomialsDegLE (Fin n) d))
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (j : Fin (p + 1)) :
    detLagrangePoly (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y j ∈
      polynomialsDegLE (Fin n) d := by
  let M := sampleMatrix (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y
  have hmem : ((∑ k : Fin (p + 1), M⁻¹ k j • φ k : polynomialsDegLE (Fin n) d) :
      EuclideanSpace ℝ (Fin n) → ℝ) ∈ polynomialsDegLE (Fin n) d := Submodule.coe_mem _
  convert hmem using 1
  ext x
  simp [detLagrangePoly_def, M]

/-- Uniqueness of the determined Lagrange polynomial in `polynomialsDegLE (Fin n) d`. -/
theorem eq_detLagrangePoly_of_mem_of_eval_eq {n p d : ℕ}
    (φ : Module.Basis (Fin (p + 1)) ℝ (polynomialsDegLE (Fin n) d))
    {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)}
    (h : IsDetPoised (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y)
    {j : Fin (p + 1)} {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : q ∈ polynomialsDegLE (Fin n) d)
    (heval : ∀ i : Fin (p + 1), q (y i) = if i = j then 1 else 0) :
    q = detLagrangePoly (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y j := by
  let φf : Fin (p + 1) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x
  let M := sampleMatrix φf y
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp h
  let c : Fin (p + 1) → ℝ := φ.repr ⟨q, hq⟩
  have hq_exp : ∀ x : EuclideanSpace ℝ (Fin n), q x = ∑ k : Fin (p + 1), c k * φf k x := by
    intro x
    have hsum := congrArg
      (fun f : polynomialsDegLE (Fin n) d ↦ (f : EuclideanSpace ℝ (Fin n) → ℝ) x)
      (φ.sum_repr ⟨q, hq⟩).symm
    simpa only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, φf] using hsum
  have hMc : M *ᵥ c = fun i ↦ if i = j then 1 else 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    calc ∑ k : Fin (p + 1), M i k * c k
        = ∑ k : Fin (p + 1), c k * φf k (y i) :=
          Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ = q (y i) := (hq_exp (y i)).symm
      _ = if i = j then 1 else 0 := heval i
  have hc : c = fun k ↦ M⁻¹ k j := by
    have hinv : M⁻¹ *ᵥ (M *ᵥ c) = c := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    rw [← hinv, hMc]
    ext k
    simp [Matrix.mulVec, dotProduct]
  ext x
  rw [hq_exp x, hc, detLagrangePoly_def]

private lemma sampleMatrix_basis_eq_mul_toMatrix {n p d : ℕ}
    (φ ψ : Module.Basis (Fin (p + 1)) ℝ (polynomialsDegLE (Fin n) d))
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    sampleMatrix (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y =
      sampleMatrix (fun k x ↦ (ψ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y * ψ.toMatrix φ := by
  ext i k
  rw [sampleMatrix_apply, Matrix.mul_apply]
  have hsum := congrArg
    (fun f : polynomialsDegLE (Fin n) d ↦ (f : EuclideanSpace ℝ (Fin n) → ℝ) (y i))
    (ψ.sum_repr (φ k)).symm
  simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
    smul_eq_mul] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sampleMatrix_apply, Module.Basis.toMatrix_apply, mul_comm]

/-- Basis invariance of `IsDetPoised` across any two bases of `polynomialsDegLE (Fin n) d`. -/
theorem isDetPoised_basis_iff {n p d : ℕ}
    (φ ψ : Module.Basis (Fin (p + 1)) ℝ (polynomialsDegLE (Fin n) d))
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    IsDetPoised (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y ↔
      IsDetPoised (fun k x ↦ (ψ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y := by
  have hC : IsUnit (ψ.toMatrix φ) :=
    ⟨⟨ψ.toMatrix φ, φ.toMatrix ψ, ψ.toMatrix_mul_toMatrix_flip φ,
      φ.toMatrix_mul_toMatrix_flip ψ⟩, rfl⟩
  have hCinv : IsUnit (φ.toMatrix ψ) :=
    ⟨⟨φ.toMatrix ψ, ψ.toMatrix φ, φ.toMatrix_mul_toMatrix_flip ψ,
      ψ.toMatrix_mul_toMatrix_flip φ⟩, rfl⟩
  constructor
  · intro hφ
    rw [isDetPoised_iff, sampleMatrix_basis_eq_mul_toMatrix ψ φ y]
    exact hφ.mul hCinv
  · intro hψ
    rw [isDetPoised_iff, sampleMatrix_basis_eq_mul_toMatrix φ ψ y]
    exact hψ.mul hC

/-- Basis invariance of determined poisedness and Lagrange polynomials `detLagrangePoly` across
any two bases of `polynomialsDegLE (Fin n) d`. -/
theorem detLagrangePoly_basis_invariant {n p d : ℕ}
    (φ ψ : Module.Basis (Fin (p + 1)) ℝ (polynomialsDegLE (Fin n) d))
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    (IsDetPoised (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y ↔
      IsDetPoised (fun k x ↦ (ψ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y) ∧
    (IsDetPoised (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y →
      ∀ j : Fin (p + 1),
        detLagrangePoly (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y j =
          detLagrangePoly (fun k x ↦ (ψ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y j) := by
  refine ⟨isDetPoised_basis_iff φ ψ y, fun hφ j ↦ ?_⟩
  have hψ : IsDetPoised (fun k x ↦ (ψ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y :=
    (isDetPoised_basis_iff φ ψ y).mp hφ
  exact (eq_detLagrangePoly_of_mem_of_eval_eq ψ hψ
    (detLagrangePoly_mem_polynomialsDegLE φ y j)
    (detLagrangePoly_apply_sample hφ j))

/-- Determined $\Lambda$-poisedness of `y` on a set `B` with respect to `φ`: `y` is poised and
every Lagrange polynomial satisfies $|\ell_j(x)| \le \Lambda$ on `B`. -/
def IsDetLambdaPoised {n p : ℕ} (φ : Fin (p + 1) → EuclideanSpace ℝ (Fin n) → ℝ)
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (B : Set (EuclideanSpace ℝ (Fin n)))
    (Λ : ℝ) : Prop :=
  IsDetPoised φ y ∧ ∀ j : Fin (p + 1), ∀ x ∈ B, |detLagrangePoly φ y j x| ≤ Λ

lemma isDetLambdaPoised_def {n p : ℕ} (φ : Fin (p + 1) → EuclideanSpace ℝ (Fin n) → ℝ)
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (B : Set (EuclideanSpace ℝ (Fin n)))
    (Λ : ℝ) :
    IsDetLambdaPoised φ y B Λ =
      (IsDetPoised φ y ∧ ∀ j : Fin (p + 1), ∀ x ∈ B, |detLagrangePoly φ y j x| ≤ Λ) := rfl

lemma isDetLambdaPoised_iff {n p : ℕ} (φ : Fin (p + 1) → EuclideanSpace ℝ (Fin n) → ℝ)
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (B : Set (EuclideanSpace ℝ (Fin n)))
    (Λ : ℝ) :
    IsDetLambdaPoised φ y B Λ ↔
      IsDetPoised φ y ∧ ∀ j : Fin (p + 1), ∀ x ∈ B, |detLagrangePoly φ y j x| ≤ Λ := Iff.rfl

/-- Basis invariance of `IsDetLambdaPoised` across any two bases of `polynomialsDegLE (Fin n) d`.
-/
theorem isDetLambdaPoised_basis_invariant {n p d : ℕ}
    (φ ψ : Module.Basis (Fin (p + 1)) ℝ (polynomialsDegLE (Fin n) d))
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (B : Set (EuclideanSpace ℝ (Fin n))) (Λ : ℝ) :
    IsDetLambdaPoised (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y B Λ ↔
      IsDetLambdaPoised (fun k x ↦ (ψ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y B Λ := by
  obtain ⟨hiff, heq⟩ := detLagrangePoly_basis_invariant φ ψ y
  constructor
  · rintro ⟨hp, hb⟩
    refine ⟨hiff.mp hp, fun j x hx ↦ ?_⟩
    rw [← heq hp j]
    exact hb j x hx
  · rintro ⟨hp, hb⟩
    have hpφ := hiff.mpr hp
    refine ⟨hpφ, fun j x hx ↦ ?_⟩
    rw [heq hpφ j]
    exact hb j x hx

/-- Shift and scale invariance of `IsDetPoised` and `detLagrangePoly` under
`ŷ i = δ⁻¹ • (y i - y 0)` (`δ ≠ 0`). -/
theorem detLagrangePoly_scaled_eq {n p d : ℕ}
    (φ : Module.Basis (Fin (p + 1)) ℝ (polynomialsDegLE (Fin n) d))
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : δ ≠ 0) :
    let yHat : Fin (p + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ δ⁻¹ • (y i - y 0)
    (IsDetPoised (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y ↔
      IsDetPoised (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) yHat) ∧
    (IsDetPoised (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y →
      ∀ (j : Fin (p + 1)) (z : EuclideanSpace ℝ (Fin n)),
        detLagrangePoly (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) yHat j z =
          detLagrangePoly (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y j
            (y 0 + δ • z)) := by
  intro yHat
  let ψ : Module.Basis (Fin (p + 1)) ℝ (polynomialsDegLE (Fin n) d) :=
    φ.map (affineCompLinearEquiv d (y 0) hδ)
  have hM : sampleMatrix (fun k x ↦ (ψ k : EuclideanSpace ℝ (Fin n) → ℝ) x) yHat =
      sampleMatrix (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y := by
    ext i k
    simp only [sampleMatrix_apply, ψ, Module.Basis.map_apply, affineCompLinearEquiv,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, yHat]
    have hy : y 0 + δ • (δ⁻¹ • (y i - y 0)) = y i := by
      rw [smul_smul, mul_inv_cancel₀ hδ, one_smul, add_sub_cancel]
    rw [hy]
  have hpoised_iff :
      IsDetPoised (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y ↔
        IsDetPoised (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) yHat := by
    calc IsDetPoised (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y
        ↔ IsDetPoised (fun k x ↦ (ψ k : EuclideanSpace ℝ (Fin n) → ℝ) x) yHat := by
          rw [isDetPoised_iff, isDetPoised_iff, hM]
      _ ↔ IsDetPoised (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) yHat :=
          isDetPoised_basis_iff ψ φ yHat
  refine ⟨hpoised_iff, fun hy j z ↦ ?_⟩
  have hψ_poised : IsDetPoised (fun k x ↦ (ψ k : EuclideanSpace ℝ (Fin n) → ℝ) x) yHat := by
    rw [isDetPoised_iff, hM]
    exact hy
  have hinv := congrFun ((detLagrangePoly_basis_invariant ψ φ yHat).2 hψ_poised j) z
  rw [← hinv, detLagrangePoly_def, hM, detLagrangePoly_def]
  simp [ψ, affineCompLinearEquiv]

/-- Shift and scale invariance of `IsDetLambdaPoised` between `Metric.closedBall (y 0) δ` (`0 < δ`)
and `Metric.closedBall 0 1` under `ŷ i = δ⁻¹ • (y i - y 0)`. -/
theorem isDetLambdaPoised_scaled_iff {n p d : ℕ}
    (φ : Module.Basis (Fin (p + 1)) ℝ (polynomialsDegLE (Fin n) d))
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) (Λ : ℝ) :
    IsDetLambdaPoised (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y
        (Metric.closedBall (y 0) δ) Λ ↔
      IsDetLambdaPoised (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x)
        (fun i ↦ δ⁻¹ • (y i - y 0)) (Metric.closedBall 0 1) Λ := by
  obtain ⟨hp_iff, hpoly⟩ := detLagrangePoly_scaled_eq φ y hδ.ne'
  constructor
  · rintro ⟨hp, hb⟩
    refine ⟨hp_iff.mp hp, fun j z hz ↦ ?_⟩
    rw [hpoly hp j z]
    apply hb j
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδ.le]
    have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hz
    nlinarith
  · rintro ⟨hpHat, hbHat⟩
    have hp := hp_iff.mpr hpHat
    refine ⟨hp, fun j x hx ↦ ?_⟩
    let z : EuclideanSpace ℝ (Fin n) := δ⁻¹ • (x - y 0)
    have hx_eq : x = y 0 + δ • z := by
      simp [z, smul_smul, mul_inv_cancel₀ hδ.ne']
    have hz : z ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hxδ : ‖x - y 0‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      exact (inv_mul_le_iff₀ hδ).mpr (by linarith)
    rw [hx_eq, ← hpoly hp j z]
    exact hbHat j z hz

/-- Shift and scale invariance of `IsDetLambdaPoised` for the linear natural basis reindexed by any
equivalence `e : Fin (n + 1) ≃ Fin 1 ⊕ Fin n`. -/
theorem isDetLambdaPoised_natLinearBasis_scaled_iff {n : ℕ}
    (e : Fin (n + 1) ≃ Fin 1 ⊕ Fin n)
    (y : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) (Λ : ℝ) :
    IsDetLambdaPoised
        (fun k x ↦ ((natLinearBasis n (e k) : polynomialsDegLE (Fin n) 1) :
          EuclideanSpace ℝ (Fin n) → ℝ) x)
        y (Metric.closedBall (y 0) δ) Λ ↔
      IsDetLambdaPoised
        (fun k x ↦ ((natLinearBasis n (e k) : polynomialsDegLE (Fin n) 1) :
          EuclideanSpace ℝ (Fin n) → ℝ) x)
        (fun i ↦ δ⁻¹ • (y i - y 0)) (Metric.closedBall 0 1) Λ := by
  simpa using isDetLambdaPoised_scaled_iff ((natLinearBasis n).reindex e.symm) y hδ Λ

/-- Shift and scale invariance of `IsDetLambdaPoised` for the quadratic natural basis reindexed by
any equivalence `e : Fin (quadDim n + 1) ≃ (Fin 1 ⊕ Fin n) ⊕ QuadIdx n`. -/
theorem isDetLambdaPoised_natFullBasis_scaled_iff {n : ℕ}
    (e : Fin (quadDim n + 1) ≃ (Fin 1 ⊕ Fin n) ⊕ QuadIdx n)
    (y : Fin (quadDim n + 1) → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) (Λ : ℝ) :
    IsDetLambdaPoised
        (fun k x ↦ ((natFullBasis n (e k) : polynomialsDegLE (Fin n) 2) :
          EuclideanSpace ℝ (Fin n) → ℝ) x)
        y (Metric.closedBall (y 0) δ) Λ ↔
      IsDetLambdaPoised
        (fun k x ↦ ((natFullBasis n (e k) : polynomialsDegLE (Fin n) 2) :
          EuclideanSpace ℝ (Fin n) → ℝ) x)
        (fun i ↦ δ⁻¹ • (y i - y 0)) (Metric.closedBall 0 1) Λ := by
  simpa using isDetLambdaPoised_scaled_iff ((natFullBasis n).reindex e.symm) y hδ Λ

end DeterminedPoisedness

section UnitBallMonomialBounds

/-- Coordinate characterization of the $\ell^\infty$-unit sphere `‖WithLp.toLp ⊤ v‖ = 1` on a
nonempty finite index type. -/
theorem norm_toLp_top_eq_one_iff {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    ‖WithLp.toLp ⊤ v‖ = 1 ↔ (∃ k : ι, |v k| = 1) ∧ ∀ k : ι, |v k| ≤ 1 := by
  have hlp : ‖WithLp.toLp ⊤ v‖ = ‖v‖ := (PiLp.norm_ofLp (WithLp.toLp ⊤ v)).symm
  rw [hlp]
  constructor
  · intro hv
    have hle : ∀ k : ι, |v k| ≤ 1 := by
      intro k
      calc |v k| = ‖v k‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖v‖ := norm_le_pi_norm v k
        _ = 1 := hv
    refine ⟨?_, hle⟩
    by_contra hno
    push Not at hno
    let M : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty (fun k : ι ↦ |v k|)
    obtain ⟨kMax, _, hkMax⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : ι ↦ |v k|)
    have hkMax_eq : |v kMax| = M := hkMax.symm
    have hM_nonneg : 0 ≤ M := (abs_nonneg (v kMax)).trans hkMax_eq.le
    have hM_lt : M < 1 := by
      rw [← hkMax_eq]
      exact lt_of_le_of_ne (hle kMax) (hno kMax)
    have hv_le_M : ‖v‖ ≤ M := by
      refine (pi_norm_le_iff_of_nonneg hM_nonneg).mpr fun k ↦ ?_
      rw [Real.norm_eq_abs]
      exact Finset.le_sup' (fun r : ι ↦ |v r|) (Finset.mem_univ k)
    linarith
  · rintro ⟨⟨k₀, hk₀⟩, hle⟩
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
      rw [Real.norm_eq_abs]
      exact hle k
    · calc (1 : ℝ) = |v k₀| := hk₀.symm
        _ = ‖v k₀‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖v‖ := norm_le_pi_norm v k₀

private lemma norm_single_one {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))]

private lemma single_mem_closedBall_one {n : ℕ} (i : Fin n) :
    (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
    -(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  have h1 := norm_single_one i
  exact ⟨by simp [Metric.mem_closedBall, h1], by simp [Metric.mem_closedBall, h1]⟩

private lemma continuous_polynomialEvalₗ {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    Continuous (polynomialEvalₗ (Fin n) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [polynomialEvalₗ_C]; exact continuous_const
  | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact ih₁.add ih₂
  | mul_X p₁ i ih =>
    have hmul : polynomialEvalₗ (Fin n) (p₁ * X i) =
        fun x ↦ polynomialEvalₗ (Fin n) p₁ x * x i := by
      ext x; simp [polynomialEvalₗ_apply]
    rw [hmul]
    exact ih.mul (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)

private lemma continuous_of_mem_polynomialsDegLE {n d : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : f ∈ polynomialsDegLE (Fin n) d) : Continuous f := by
  obtain ⟨P, -, rfl⟩ := (mem_polynomialsDegLE_iff (Fin n)).mp hf
  exact continuous_polynomialEvalₗ P

private lemma eq_zero_of_mem_polynomialsDegLE_of_closedBall_zero {n d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f ∈ polynomialsDegLE (Fin n) d)
    (hzero : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f z = 0) :
    f = 0 := by
  obtain ⟨P, _, hP⟩ := (mem_polynomialsDegLE_iff (Fin n)).mp hf
  ext x
  simp only [Pi.zero_apply]
  by_cases hx : ‖x‖ ≤ 1
  · exact hzero x (by simpa [Metric.mem_closedBall] using hx)
  · push Not at hx
    have hx_pos : 0 < ‖x‖ := by linarith
    let q : Polynomial ℝ :=
      MvPolynomial.eval₂ Polynomial.C (fun i ↦ Polynomial.C (x i) * Polynomial.X) P
    have hq_eval : ∀ (R : MvPolynomial (Fin n) ℝ) (t : ℝ),
        Polynomial.eval t
            (MvPolynomial.eval₂ Polynomial.C
              (fun i ↦ Polynomial.C (x i) * Polynomial.X) R) =
          MvPolynomial.eval (fun i ↦ t * x i) R := by
      intro R t
      induction R using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X p₁ i ih => simp [ih, mul_comm t (x i)]
    have hq_zero : q = 0 := by
      by_contra hq_ne
      let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹ * ‖x‖⁻¹
      have ht_inj : Function.Injective t := by
        intro k₁ k₂ hk
        have h1 : (((k₁ : ℝ) + 1)⁻¹) = (((k₂ : ℝ) + 1)⁻¹) :=
          mul_right_cancel₀ (inv_ne_zero hx_pos.ne') hk
        have h2 : (k₁ : ℝ) + 1 = (k₂ : ℝ) + 1 := inv_inj.mp h1
        exact Nat.cast_injective (add_right_cancel h2)
      have ht_root : ∀ k : ℕ, Polynomial.eval (t k) q = 0 := by
        intro k
        change Polynomial.eval (t k)
          (MvPolynomial.eval₂ Polynomial.C (fun i ↦ Polynomial.C (x i) * Polynomial.X) P) = 0
        rw [hq_eval P (t k)]
        have htx_mem : (t k) • x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (by positivity : 0 ≤ t k)]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
          have hprod : t k * ‖x‖ = ((k : ℝ) + 1)⁻¹ := by
            simp [t, mul_assoc, inv_mul_cancel₀ hx_pos.ne']
          rw [hprod]
          exact inv_le_one_of_one_le₀ hk1
        have hval := hzero ((t k) • x) htx_mem
        simpa [← hP, polynomialEvalₗ_apply, PiLp.smul_apply, smul_eq_mul] using hval
      let S : Finset ℝ := (Finset.range (q.natDegree + 1)).image t
      have hcard_S : S.card = q.natDegree + 1 := by
        rw [Finset.card_image_of_injective _ ht_inj, Finset.card_range]
      have hsub : S ⊆ q.roots.toFinset := by
        intro r hr
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
        exact ht_root k
      have hle1 : S.card ≤ q.roots.toFinset.card := Finset.card_le_card hsub
      have hle2 : q.roots.toFinset.card ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
      have hle3 : Multiset.card q.roots ≤ q.natDegree := Polynomial.card_roots' q
      omega
    have heval1 : Polynomial.eval 1 q = MvPolynomial.eval (fun i ↦ 1 * x i) P := hq_eval P 1
    rw [hq_zero, Polynomial.eval_zero] at heval1
    rw [← hP, polynomialEvalₗ_apply]
    simpa [one_mul] using heval1.symm

/-- Uniform positivity on the closed unit ball for $\ell^\infty$-unit combinations of any basis of
`polynomialsDegLE (Fin n) d`. -/
theorem exists_sigma_inf_of_basis {n d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (φ : Module.Basis ι ℝ (polynomialsDegLE (Fin n) d)) :
    ∃ σ_inf : ℝ, 0 < σ_inf ∧ ∀ v : ι → ℝ, ‖WithLp.toLp ⊤ v‖ = 1 →
      ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        σ_inf ≤ |∑ i : ι, v i * (φ i : EuclideanSpace ℝ (Fin n) → ℝ) z| := by
  classical
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
  have hB_compact : IsCompact B := isCompact_closedBall 0 1
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let φf : ι → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i z ↦ (φ i : EuclideanSpace ℝ (Fin n) → ℝ) z
  have hφ_cont : ∀ i : ι, Continuous (φf i) := fun i ↦
    continuous_of_mem_polynomialsDegLE (φ i).2
  have hbound : ∀ i : ι, ∃ C : ℝ, ∀ z ∈ B, |φf i z| ≤ C := by
    intro i
    obtain ⟨C, hC⟩ := hB_compact.exists_bound_of_continuousOn (hφ_cont i).continuousOn
    exact ⟨C, fun z hz ↦ by simpa [Real.norm_eq_abs] using hC z hz⟩
  let C_i : ι → ℝ := fun i ↦ max (Classical.choose (hbound i)) 0
  let K : ℝ := ∑ i : ι, C_i i
  have hK_nonneg : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
  have hsum_le : ∀ z ∈ B, ∑ i : ι, |φf i z| ≤ K := by
    intro z hz
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (Classical.choose_spec (hbound i) z hz).trans (le_max_left _ _)
  let F : (ι → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun v z ↦ |∑ i : ι, v i * φf i z|
  have hmax : ∀ v : ι → ℝ, ∃ z ∈ B, ∀ w ∈ B, F v w ≤ F v z := by
    intro v
    have hcont_sum : ∀ s : Finset ι, Continuous fun z ↦ ∑ i ∈ s, v i * φf i z := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have hfun : (fun z ↦ ∑ i ∈ insert a s, v i * φf i z) =
            fun z ↦ v a * φf a z + ∑ i ∈ s, v i * φf i z := by
          ext z
          exact Finset.sum_insert ha
        rw [hfun]
        exact (continuous_const.mul (hφ_cont a)).add ih
    have hcont : Continuous (F v) := continuous_abs.comp (hcont_sum Finset.univ)
    obtain ⟨z, hz, hz_max⟩ := hB_compact.exists_isMaxOn hB_ne hcont.continuousOn
    exact ⟨z, hz, fun w hw ↦ hz_max hw⟩
  let zMax : (ι → ℝ) → EuclideanSpace ℝ (Fin n) := fun v ↦ Classical.choose (hmax v)
  have hzMax_mem : ∀ v : ι → ℝ, zMax v ∈ B := fun v ↦ (Classical.choose_spec (hmax v)).1
  have hzMax_ge : ∀ (v : ι → ℝ) {w : EuclideanSpace ℝ (Fin n)}, w ∈ B → F v w ≤ F v (zMax v) :=
    fun v _ hw ↦ (Classical.choose_spec (hmax v)).2 _ hw
  let g : (ι → ℝ) → ℝ := fun v ↦ F v (zMax v)
  have hg_lip : ∀ u v : ι → ℝ, |g u - g v| ≤ K * ‖u - v‖ := by
    have hstep : ∀ u v : ι → ℝ, g u ≤ g v + K * ‖u - v‖ := by
      intro u v
      have hpt : ∀ z ∈ B, F u z ≤ F v z + K * ‖u - v‖ := by
        intro z hz
        have hdiff : F u z - F v z ≤ |∑ i : ι, (u i - v i) * φf i z| := by
          have h1 := abs_sub_abs_le_abs_sub (∑ i : ι, u i * φf i z) (∑ i : ι, v i * φf i z)
          have h2 : (∑ i : ι, u i * φf i z) - ∑ i : ι, v i * φf i z =
              ∑ i : ι, (u i - v i) * φf i z := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [← h2]
          exact h1
        have hsum_bound : |∑ i : ι, (u i - v i) * φf i z| ≤ K * ‖u - v‖ := by
          calc |∑ i : ι, (u i - v i) * φf i z|
              ≤ ∑ i : ι, |(u i - v i) * φf i z| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ i : ι, |u i - v i| * |φf i z| :=
                Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
            _ ≤ ∑ i : ι, ‖u - v‖ * |φf i z| := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (u - v) i) (abs_nonneg _)
            _ = ‖u - v‖ * ∑ i : ι, |φf i z| := by rw [← Finset.mul_sum]
            _ ≤ ‖u - v‖ * K := mul_le_mul_of_nonneg_left (hsum_le z hz) (norm_nonneg _)
            _ = K * ‖u - v‖ := mul_comm _ _
        linarith
      have hle_u := hpt (zMax u) (hzMax_mem u)
      have hge_v := hzMax_ge v (hzMax_mem u)
      dsimp only [g]
      linarith
    intro u v
    rw [abs_sub_le_iff]
    refine ⟨by linarith [hstep u v], ?_⟩
    have hv := hstep v u
    rw [norm_sub_rev] at hv
    linarith
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε / (K + 1), div_pos hε (by linarith), fun v huv ↦ ?_⟩
    rw [Real.dist_eq]
    have hdist : ‖v - u‖ < ε / (K + 1) := by simpa [dist_eq_norm] using huv
    calc |g v - g u| ≤ K * ‖v - u‖ := hg_lip v u
      _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hdist.le hK_nonneg
      _ < (K + 1) * (ε / (K + 1)) := by
          exact mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
      _ = ε := mul_div_cancel₀ ε (by linarith)
  let S : Set (ι → ℝ) := Metric.sphere 0 1
  have hS_compact : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨Pi.single i₀ 1, ?_⟩
    simp [S, Pi.norm_single]
  obtain ⟨vMin, hvMin_S, hvMin_le⟩ := hS_compact.exists_isMinOn hS_ne hg_cont.continuousOn
  have hvMin_pos : 0 < g vMin := by
    have hnonneg : 0 ≤ g vMin := abs_nonneg _
    rcases eq_or_lt_of_le hnonneg with hzero | hpos
    · exfalso
      have hall_zero : ∀ z ∈ B, (∑ i : ι, vMin i • φ i : polynomialsDegLE (Fin n) d).1 z = 0 := by
        intro z hz
        have hle : F vMin z ≤ 0 := (hzMax_ge vMin hz).trans hzero.symm.le
        have habs : |∑ i : ι, vMin i * φf i z| = 0 := le_antisymm hle (abs_nonneg _)
        have hval : ∑ i : ι, vMin i * φf i z = 0 := abs_eq_zero.mp habs
        simpa [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
          smul_eq_mul, φf] using hval
      have hfn_zero := eq_zero_of_mem_polynomialsDegLE_of_closedBall_zero
        (∑ i : ι, vMin i • φ i).2 hall_zero
      have hsub_zero : (∑ i : ι, vMin i • φ i : polynomialsDegLE (Fin n) d) = 0 :=
        Subtype.ext hfn_zero
      have hv_zero : ∀ i : ι, vMin i = 0 :=
        Fintype.linearIndependent_iff.mp φ.linearIndependent vMin hsub_zero
      have hvMin_eq_zero : vMin = 0 := funext hv_zero
      have hnorm1 : ‖vMin‖ = 1 := by simpa [S] using hvMin_S
      rw [hvMin_eq_zero, norm_zero] at hnorm1
      norm_num at hnorm1
    · exact hpos
  refine ⟨g vMin, hvMin_pos, fun v hv ↦ ?_⟩
  have hv_norm : ‖v‖ = 1 := by
    have hlp : ‖v‖ = ‖WithLp.toLp ⊤ v‖ := PiLp.norm_ofLp (WithLp.toLp ⊤ v)
    rw [hlp, hv]
  have hv_S : v ∈ S := by simp [S, hv_norm]
  exact ⟨zMax v, hzMax_mem v, hvMin_le hv_S⟩

/-- Explicit unit-ball lower bound $\max_{\|z\| \le 1} |v^T \overline{\phi}_L(z)| \ge 1$ for any
coefficient vector `v : Fin 1 ⊕ Fin n → ℝ` with $\|v\|_\infty = 1$. -/
theorem exists_mem_closedBall_abs_natLinearVec_ge {n : ℕ} {v : Fin 1 ⊕ Fin n → ℝ}
    (hv : ‖WithLp.toLp ⊤ v‖ = 1) :
    ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      1 ≤ |∑ k : Fin 1 ⊕ Fin n, v k * natLinearVec n z k| := by
  obtain ⟨⟨k, hk⟩, _⟩ := (norm_toLp_top_eq_one_iff v).mp hv
  rcases k with a | i
  · rw [Subsingleton.elim a 0] at hk
    refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
    rw [Fintype.sum_sum_type, Fin.sum_univ_one]
    simp [hk]
  · let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    obtain ⟨hei_mem, hnei_mem⟩ := single_mem_closedBall_one i
    let m : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ∑ r : Fin 1 ⊕ Fin n, v r * natLinearVec n z r
    have hpos : m ei = v (Sum.inl 0) + v (Sum.inr i) := by simp [m, Fintype.sum_sum_type, ei]
    have hneg : m (-ei) = v (Sum.inl 0) - v (Sum.inr i) := by
      simp [m, Fintype.sum_sum_type, ei, PiLp.neg_apply, sub_eq_add_neg]
    have hdiff : 2 ≤ |m ei| + |m (-ei)| := by
      have hsub : m ei - m (-ei) = 2 * v (Sum.inr i) := by linarith
      calc (2 : ℝ) = |2 * v (Sum.inr i)| := by rw [abs_mul, abs_of_pos (by norm_num), hk, mul_one]
        _ = |m ei - m (-ei)| := by rw [hsub]
        _ ≤ |m ei| + |m (-ei)| := abs_sub _ _
    by_cases hge : 1 ≤ |m ei|
    · exact ⟨ei, hei_mem, hge⟩
    · exact ⟨-ei, hnei_mem, by linarith⟩

/-- Explicit unit-ball lower bound $\max_{\|z\| \le 1} |v^T \overline{\phi}(z)| \ge 1 / 4$ for any
coefficient vector `v : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n → ℝ` with $\|v\|_\infty = 1$. -/
theorem exists_mem_closedBall_abs_natFullVec_ge {n : ℕ}
    {v : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n → ℝ}
    (hv : ‖WithLp.toLp ⊤ v‖ = 1) :
    ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      1 / 4 ≤ |∑ k : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n, v k * natFullVec n z k| := by
  obtain ⟨⟨k, hk⟩, _⟩ := (norm_toLp_top_eq_one_iff v).mp hv
  let m : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ ∑ r : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n, v r * natFullVec n z r
  by_cases hv0 : 1 / 4 ≤ |v (Sum.inl (Sum.inl 0))|
  · refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
    have hm0 : m 0 = v (Sum.inl (Sum.inl 0)) := by
      dsimp only [m]
      rw [Finset.sum_eq_single (Sum.inl (Sum.inl 0))]
      · simp
      · intro r _ hne
        rcases r with (a | i) | p
        · exact absurd (congrArg (fun x ↦ Sum.inl (Sum.inl x)) (Subsingleton.elim a 0)) hne
        · simp
        · simp [natQuadVec_def]
      · simp
    simpa [m, hm0] using hv0
  · push Not at hv0
    rcases k with (a | i) | p
    · rw [Subsingleton.elim a 0] at hk; linarith
    · let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
      obtain ⟨hei_mem, hnei_mem⟩ := single_mem_closedBall_one i
      have hsub : m ei - m (-ei) = 2 * v (Sum.inl (Sum.inr i)) := by
        dsimp only [m]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (Sum.inl (Sum.inr i))]
        · simp [ei, PiLp.neg_apply]; ring
        · intro r _ hne
          rcases r with (a | j) | q
          · simp
          · have hij : j ≠ i := fun h ↦ hne (congrArg (fun idx ↦ Sum.inl (Sum.inr idx)) h)
            simp [ei, PiLp.neg_apply, hij]
          · simp [natQuadVec_def]
        · simp
      have hsum_abs : 2 ≤ |m ei| + |m (-ei)| := by
        calc (2 : ℝ) = |2 * v (Sum.inl (Sum.inr i))| := by
              rw [abs_mul, abs_of_pos (by norm_num), hk, mul_one]
          _ = |m ei - m (-ei)| := by rw [hsub]
          _ ≤ |m ei| + |m (-ei)| := abs_sub _ _
      by_cases hge : 1 / 4 ≤ |m ei|
      · exact ⟨ei, hei_mem, hge⟩
      · exact ⟨-ei, hnei_mem, by linarith⟩
    · by_cases hdiag : p.1.1 = p.1.2
      · let i : Fin n := p.1.1
        have hp_eq : p = ⟨(i, i), le_rfl⟩ := Subtype.ext (Prod.ext rfl hdiag.symm)
        let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
        obtain ⟨hei_mem, hnei_mem⟩ := single_mem_closedBall_one i
        have hadd : m ei + m (-ei) = 2 * v (Sum.inl (Sum.inl 0)) + v (Sum.inr p) := by
          dsimp only [m]
          rw [← Finset.sum_add_distrib, Fintype.sum_sum_type, Fintype.sum_sum_type,
            Fin.sum_univ_one]
          have hlin0 : (∑ j : Fin n,
              (v (Sum.inl (Sum.inr j)) * natFullVec n ei (Sum.inl (Sum.inr j)) +
                v (Sum.inl (Sum.inr j)) * natFullVec n (-ei) (Sum.inl (Sum.inr j)))) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by simp [PiLp.neg_apply]
          have hquad_p : (∑ q : QuadIdx n,
              (v (Sum.inr q) * natFullVec n ei (Sum.inr q) +
                v (Sum.inr q) * natFullVec n (-ei) (Sum.inr q))) = v (Sum.inr p) := by
            rw [Finset.sum_eq_single p]
            · rw [hp_eq]; simp [ei, natQuadVec_def]; ring
            · intro q _ hqp
              simp only [natFullVec_inr, natQuadVec_def, PiLp.neg_apply]
              split_ifs with hqd
              · have hqi : q.1.1 ≠ i := fun h1 ↦
                  hqp (Subtype.ext (Prod.ext h1 ((hqd.symm.trans h1).trans hdiag)))
                simp [ei, hqi]
              · have hz : ei q.1.1 * ei q.1.2 = 0 := by
                  by_cases h1 : q.1.1 = i
                  · simp [ei, show q.1.2 ≠ i from fun h2 ↦ hqd (h1.trans h2.symm)]
                  · simp [ei, h1]
                rw [neg_mul_neg, hz]; ring
            · simp
          rw [hlin0, hquad_p]; simp; ring
        have hsum_abs : 1 / 2 ≤ |m ei| + |m (-ei)| := by
          have h1' : |v (Sum.inr p)| - |2 * v (Sum.inl (Sum.inl 0))| ≤
              |2 * v (Sum.inl (Sum.inl 0)) + v (Sum.inr p)| := by
            have htri := abs_sub_abs_le_abs_sub (v (Sum.inr p)) (-2 * v (Sum.inl (Sum.inl 0)))
            simpa [sub_neg_eq_add, abs_neg, add_comm] using htri
          have h2' : |2 * v (Sum.inl (Sum.inl 0))| ≤ 1 / 2 := by
            rw [abs_mul, abs_of_pos (by norm_num)]; linarith
          have h3' : |2 * v (Sum.inl (Sum.inl 0)) + v (Sum.inr p)| ≤ |m ei| + |m (-ei)| := by
            rw [← hadd]; exact abs_add_le _ _
          linarith
        by_cases hge : 1 / 4 ≤ |m ei|
        · exact ⟨ei, hei_mem, hge⟩
        · exact ⟨-ei, hnei_mem, by linarith⟩
      · have hij : p.1.1 ≠ p.1.2 := hdiag
        have hlt : p.1.1 < p.1.2 := lt_of_le_of_ne p.2 hij
        let c : ℝ := (Real.sqrt 2)⁻¹
        have hc_sq : c ^ 2 = 1 / 2 := by
          dsimp only [c]; rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
        let zPt : ℝ → ℝ → EuclideanSpace ℝ (Fin n) := fun s t ↦
          (s * c) • EuclideanSpace.single p.1.1 1 + (t * c) • EuclideanSpace.single p.1.2 1
        have hzi : ∀ s t : ℝ, zPt s t p.1.1 = s * c := fun s t ↦ by
          simp [zPt, PiLp.add_apply, PiLp.smul_apply, hij]
        have hzj : ∀ s t : ℝ, zPt s t p.1.2 = t * c := fun s t ↦ by
          simp [zPt, PiLp.add_apply, PiLp.smul_apply, hij.symm]
        have hz_mem : ∀ s t : ℝ, s ^ 2 = 1 → t ^ 2 = 1 →
            zPt s t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          intro s t hs ht
          rw [Metric.mem_closedBall, dist_zero_right]
          have hsq : ‖zPt s t‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp only [Real.norm_eq_abs, sq_abs]
            have hpair : ∑ r ∈ ({p.1.1, p.1.2} : Finset (Fin n)), zPt s t r ^ 2 =
                zPt s t p.1.1 ^ 2 + zPt s t p.1.2 ^ 2 := Finset.sum_pair hij
            have hadd_ij : ∑ r : Fin n, zPt s t r ^ 2 =
                zPt s t p.1.1 ^ 2 + zPt s t p.1.2 ^ 2 := by
              rw [← hpair]
              refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
              simp [zPt, PiLp.add_apply, PiLp.smul_apply, hr.1, hr.2]
            rw [hadd_ij, hzi s t, hzj s t, mul_pow, mul_pow, hs, ht, hc_sq]; ring
          nlinarith [norm_nonneg (zPt s t)]
        have halt : m (zPt 1 1) - m (zPt 1 (-1)) - m (zPt (-1) 1) + m (zPt (-1) (-1)) =
            2 * v (Sum.inr p) := by
          dsimp only [m]
          have hcomb : (∑ r, v r * natFullVec n (zPt 1 1) r) -
              (∑ r, v r * natFullVec n (zPt 1 (-1)) r) -
              (∑ r, v r * natFullVec n (zPt (-1) 1) r) +
              (∑ r, v r * natFullVec n (zPt (-1) (-1)) r) =
              ∑ r, v r * (natFullVec n (zPt 1 1) r - natFullVec n (zPt 1 (-1)) r -
                natFullVec n (zPt (-1) 1) r + natFullVec n (zPt (-1) (-1)) r) := by
            simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [hcomb, Finset.sum_eq_single (Sum.inr p)]
          · simp only [natFullVec_inr, natQuadVec_def, hdiag, ↓reduceIte, hzi, hzj]
            calc v (Sum.inr p) * (1 * c * (1 * c) - 1 * c * (-1 * c) -
                  -1 * c * (1 * c) + -1 * c * (-1 * c))
                = v (Sum.inr p) * (4 * c ^ 2) := by ring
              _ = 2 * v (Sum.inr p) := by rw [hc_sq]; ring
          · intro r _ hrp
            rcases r with (a | mIdx) | q
            · simp only [natFullVec_inl, natLinearVec_inl]; ring
            · simp only [natFullVec_inl, natLinearVec_inr, zPt, PiLp.add_apply, PiLp.smul_apply,
                smul_eq_mul]; ring
            · simp only [natFullVec_inr, natQuadVec_def]
              split_ifs with hqd
              · have hsq_eq : ∀ s t : ℝ, s ^ 2 = 1 → t ^ 2 = 1 →
                    zPt s t q.1.1 * zPt s t q.1.2 = zPt 1 1 q.1.1 * zPt 1 1 q.1.2 := by
                  intro s t hs ht
                  rw [← hqd]
                  by_cases hqi : q.1.1 = p.1.1
                  · rw [hqi, hzi s t, hzi 1 1]
                    calc s * c * (s * c) = s ^ 2 * (c * c) := by ring
                      _ = 1 * c * (1 * c) := by rw [hs]; ring
                  · by_cases hqj : q.1.1 = p.1.2
                    · rw [hqj, hzj s t, hzj 1 1]
                      calc t * c * (t * c) = t ^ 2 * (c * c) := by ring
                        _ = 1 * c * (1 * c) := by rw [ht]; ring
                    · simp [zPt, PiLp.add_apply, PiLp.smul_apply, hqi, hqj]
                simp only [mul_assoc]
                rw [hsq_eq 1 (-1) (by norm_num) (by norm_num),
                  hsq_eq (-1) 1 (by norm_num) (by norm_num),
                  hsq_eq (-1) (-1) (by norm_num) (by norm_num)]; ring
              · have hq_lt : q.1.1 < q.1.2 := lt_of_le_of_ne q.2 hqd
                have hq_ne : q.1 ≠ p.1 := fun h ↦ hrp (congrArg Sum.inr (Subtype.ext h))
                have hprod_zero : ∀ s t : ℝ, zPt s t q.1.1 * zPt s t q.1.2 = 0 := by
                  intro s t
                  by_cases ha : q.1.1 = p.1.1 ∨ q.1.1 = p.1.2
                  · by_cases hb : q.1.2 = p.1.1 ∨ q.1.2 = p.1.2
                    · exfalso
                      rcases ha with ha | ha <;> rcases hb with hb | hb
                      · exact hqd (ha.trans hb.symm)
                      · exact hq_ne (Prod.ext ha hb)
                      · exact lt_asymm hq_lt (ha ▸ hb ▸ hlt)
                      · exact hqd (ha.trans hb.symm)
                    · simp only [not_or] at hb
                      simp [zPt, PiLp.add_apply, PiLp.smul_apply, hb.1, hb.2]
                  · simp only [not_or] at ha
                    simp [zPt, PiLp.add_apply, PiLp.smul_apply, ha.1, ha.2]
                simp [hprod_zero]
          · simp
        have h4sum : 2 ≤ |m (zPt 1 1)| + |m (zPt 1 (-1))| +
            |m (zPt (-1) 1)| + |m (zPt (-1) (-1))| := by
          have htri1 := abs_add_le
            (m (zPt 1 1) - m (zPt 1 (-1)) - m (zPt (-1) 1)) (m (zPt (-1) (-1)))
          have htri2 := abs_sub
            (m (zPt 1 1) - m (zPt 1 (-1))) (m (zPt (-1) 1))
          have htri3 := abs_sub (m (zPt 1 1)) (m (zPt 1 (-1)))
          have habs_alt :
              |m (zPt 1 1) - m (zPt 1 (-1)) - m (zPt (-1) 1) + m (zPt (-1) (-1))| = 2 := by
            rw [halt, abs_mul, abs_of_pos (by norm_num), hk, mul_one]
          linarith
        by_cases h11 : 1 / 4 ≤ |m (zPt 1 1)|
        · exact ⟨zPt 1 1, hz_mem 1 1 (by norm_num) (by norm_num), h11⟩
        · by_cases h1n : 1 / 4 ≤ |m (zPt 1 (-1))|
          · exact ⟨zPt 1 (-1), hz_mem 1 (-1) (by norm_num) (by norm_num), h1n⟩
          · by_cases hn1 : 1 / 4 ≤ |m (zPt (-1) 1)|
            · exact ⟨zPt (-1) 1, hz_mem (-1) 1 (by norm_num) (by norm_num), hn1⟩
            · exact ⟨zPt (-1) (-1), hz_mem (-1) (-1) (by norm_num) (by norm_num), by linarith⟩

/-- Rescaling of an $\ell^2$-unit vector `vBar : Fin 1 ⊕ Fin n → ℝ` to an $\ell^\infty$-unit vector
`v = β • vBar` with $1 \le \beta \le \sqrt{n + 1}$. -/
theorem exists_scale_inf_norm_eq_one {n : ℕ} {vBar : Fin 1 ⊕ Fin n → ℝ}
    (hv : ‖WithLp.toLp 2 vBar‖ = 1) :
    ∃ (β : ℝ) (v : Fin 1 ⊕ Fin n → ℝ),
      1 ≤ β ∧ β ≤ Real.sqrt (n + 1) ∧ v = β • vBar ∧ ‖WithLp.toLp ⊤ v‖ = 1 := by
  have hsum_sq : ∑ k : Fin 1 ⊕ Fin n, vBar k ^ 2 = 1 := by
    have hsq : ‖WithLp.toLp 2 vBar‖ ^ 2 = 1 := by rw [hv]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  let M : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty (fun k : Fin 1 ⊕ Fin n ↦ |vBar k|)
  obtain ⟨kMax, _, hkMax⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : Fin 1 ⊕ Fin n ↦ |vBar k|)
  have hkMax_eq : |vBar kMax| = M := hkMax.symm
  have hM_ge : ∀ k : Fin 1 ⊕ Fin n, |vBar k| ≤ M := fun k ↦
    Finset.le_sup' (fun r : Fin 1 ⊕ Fin n ↦ |vBar r|) (Finset.mem_univ k)
  have hM_nonneg : 0 ≤ M := (abs_nonneg (vBar kMax)).trans hkMax_eq.le
  have hcard_sum : (∑ _ : Fin 1 ⊕ Fin n, M ^ 2) = ((n : ℝ) + 1) * M ^ 2 := by
    simp [add_comm]
  have h1_le : 1 ≤ ((n : ℝ) + 1) * M ^ 2 := by
    rw [← hcard_sum, ← hsum_sq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (vBar k), hM_nonneg]) (hM_ge k)
  have hM_pos : 0 < M := by
    rcases eq_or_lt_of_le hM_nonneg with h0 | hpos
    · exfalso; rw [← h0] at h1_le; norm_num at h1_le
    · exact hpos
  have hM_le_one : M ≤ 1 := by
    have hsingle : vBar kMax ^ 2 ≤ ∑ k : Fin 1 ⊕ Fin n, vBar k ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (vBar k)) (Finset.mem_univ kMax)
    have hM_sq : M ^ 2 ≤ 1 := by
      calc M ^ 2 = |vBar kMax| ^ 2 := by rw [hkMax_eq]
        _ = vBar kMax ^ 2 := sq_abs _
        _ ≤ 1 := hsingle.trans hsum_sq.le
    nlinarith
  let β : ℝ := M⁻¹
  have hβ_pos : 0 < β := inv_pos.mpr hM_pos
  have h1_β : 1 ≤ β := (one_le_inv₀ hM_pos).mpr hM_le_one
  have hβ_sqrt : β ≤ Real.sqrt (n + 1) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hmul : β ^ 2 * M ^ 2 = 1 := by
      dsimp only [β]
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hM_pos.ne')]
    have hle_mul : β ^ 2 * 1 ≤ β ^ 2 * (((n : ℝ) + 1) * M ^ 2) :=
      mul_le_mul_of_nonneg_left h1_le (sq_nonneg β)
    calc β ^ 2 = β ^ 2 * 1 := (mul_one _).symm
      _ ≤ β ^ 2 * (((n : ℝ) + 1) * M ^ 2) := hle_mul
      _ = ((n : ℝ) + 1) * (β ^ 2 * M ^ 2) := by ring
      _ = (n : ℝ) + 1 := by rw [hmul, mul_one]
  refine ⟨β, β • vBar, h1_β, hβ_sqrt, rfl, ?_⟩
  rw [norm_toLp_top_eq_one_iff]
  refine ⟨⟨kMax, ?_⟩, fun k ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hβ_pos, hkMax_eq]
    exact inv_mul_cancel₀ hM_pos.ne'
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hβ_pos]
    calc β * |vBar k| ≤ β * M := mul_le_mul_of_nonneg_left (hM_ge k) hβ_pos.le
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'

/-- Unit-ball lower bound $\max_{\|z\| \le 1} |\overline{v}^T \overline{\phi}_L(z)| \ge
1 / \sqrt{n + 1}$ for every $\ell^2$-unit vector `vBar : Fin 1 ⊕ Fin n → ℝ`. -/
theorem exists_mem_closedBall_abs_linear_unit_ge {n : ℕ} {vBar : Fin 1 ⊕ Fin n → ℝ}
    (hv : ‖WithLp.toLp 2 vBar‖ = 1) :
    ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      1 / Real.sqrt (n + 1) ≤ |∑ k : Fin 1 ⊕ Fin n, vBar k * natLinearVec n z k| := by
  obtain ⟨β, v, h1β, hβ_sqrt, rfl, hv_top⟩ := exists_scale_inf_norm_eq_one hv
  obtain ⟨z, hz, hz_ge⟩ := exists_mem_closedBall_abs_natLinearVec_ge hv_top
  have hβ_pos : 0 < β := by linarith
  have hsqrt_pos : 0 < Real.sqrt (n + 1) := by positivity
  have hsum_scale : (∑ k : Fin 1 ⊕ Fin n, (β • vBar) k * natLinearVec n z k) =
      β * ∑ k : Fin 1 ⊕ Fin n, vBar k * natLinearVec n z k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Pi.smul_apply, mul_assoc]
  rw [hsum_scale, abs_mul, abs_of_pos hβ_pos] at hz_ge
  refine ⟨z, hz, ?_⟩
  rw [div_le_iff₀ hsqrt_pos]
  calc (1 : ℝ) ≤ β * |∑ k : Fin 1 ⊕ Fin n, vBar k * natLinearVec n z k| := hz_ge
    _ ≤ Real.sqrt (n + 1) * |∑ k : Fin 1 ⊕ Fin n, vBar k * natLinearVec n z k| :=
        mul_le_mul_of_nonneg_right hβ_sqrt (abs_nonneg _)
    _ = |∑ k : Fin 1 ⊕ Fin n, vBar k * natLinearVec n z k| * Real.sqrt (n + 1) := mul_comm _ _

/-- Sharpness witness for `exists_scale_inf_norm_eq_one`: the equal-coordinate $\ell^2$-unit vector
`vBar k = 1 / √(n + 1)` requires the exact upper endpoint `β = √(n + 1)` to attain
$\|\beta \overline{v}\|_\infty = 1$. -/
theorem scale_inf_norm_eq_sqrt_of_const_unit (n : ℕ) :
    let vBar : Fin 1 ⊕ Fin n → ℝ := fun _ ↦ 1 / Real.sqrt (n + 1)
    ‖WithLp.toLp 2 vBar‖ = 1 ∧
      ∀ β : ℝ, 0 < β → ‖WithLp.toLp ⊤ (β • vBar)‖ = 1 → β = Real.sqrt (n + 1) := by
  intro vBar
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.mpr hpos
  refine ⟨?_, fun β hβ htop ↦ ?_⟩
  · have hsq : ‖WithLp.toLp 2 vBar‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [vBar, Real.norm_eq_abs, sq_abs, one_div, inv_pow, Real.sq_sqrt hpos.le,
        Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      calc (1 + (n : ℝ)) * ((n : ℝ) + 1)⁻¹
          = ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    nlinarith [norm_nonneg (WithLp.toLp 2 vBar)]
  · obtain ⟨⟨k, hk⟩, _⟩ := (norm_toLp_top_eq_one_iff (β • vBar)).mp htop
    simp only [vBar, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hβ,
      abs_of_pos (one_div_pos.mpr hsqrt_pos)] at hk
    calc β = β * (1 / Real.sqrt (n + 1)) * Real.sqrt (n + 1) := by
          rw [mul_assoc, one_div, inv_mul_cancel₀ hsqrt_pos.ne', mul_one]
      _ = 1 * Real.sqrt (n + 1) := by rw [hk]
      _ = Real.sqrt (n + 1) := one_mul _

end UnitBallMonomialBounds

section StepMatrixInverseBounds

private lemma blockLowerSample_det_eq {p : ℕ} {M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    {L : Matrix (Fin p) (Fin p) ℝ}
    (h00 : M 0 0 = 1) (h0s : ∀ k : Fin p, M 0 (Fin.succ k) = 0)
    (hss : ∀ i k : Fin p, M (Fin.succ i) (Fin.succ k) = L i k) :
    M.det = L.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have htail : (∑ x : Fin p, (-1 : ℝ) ^ (x.succ : ℕ) * M 0 x.succ *
      (M.submatrix Fin.succ x.succ.succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [h0s x, mul_zero, zero_mul]
  rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, h00, one_mul]
  congr 1
  ext i k
  simp [Fin.succAbove_zero, hss]

private lemma blockLowerSample_inv_succ_col {p : ℕ} {M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    {L : Matrix (Fin p) (Fin p) ℝ}
    (hM : IsUnit M)
    (h00 : M 0 0 = 1) (h0s : ∀ k : Fin p, M 0 (Fin.succ k) = 0)
    (hs0 : ∀ i : Fin p, M (Fin.succ i) 0 = 1)
    (hss : ∀ i k : Fin p, M (Fin.succ i) (Fin.succ k) = L i k) :
    IsUnit L ∧ (∀ j : Fin p, M⁻¹ 0 (Fin.succ j) = 0) ∧
      (∀ k j : Fin p, M⁻¹ (Fin.succ k) (Fin.succ j) = L⁻¹ k j) := by
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hdetL : IsUnit L.det := by rwa [← blockLowerSample_det_eq h00 h0s hss]
  have hL : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).mpr hdetL
  let N : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    Matrix.of fun r c ↦
      Fin.cases
        (Fin.cases 1 (fun _ ↦ 0) c)
        (fun k ↦ Fin.cases (-∑ m : Fin p, L⁻¹ k m) (fun j ↦ L⁻¹ k j) c)
        r
  have hMN : M * N = 1 := by
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩
    · simp [N, h00, h0s]
    · simp [N, h00, h0s, (Fin.succ_ne_zero j).symm]
    · simp only [N, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hs0 i, hss i, mul_one,
        Fin.succ_ne_zero, ↓reduceIte]
      have hsum : (∑ x : Fin p, L i x * -∑ m : Fin p, L⁻¹ x m) = -1 := by
        have h1 : (∑ x : Fin p, L i x * -∑ m : Fin p, L⁻¹ x m) =
            -∑ m : Fin p, ∑ x : Fin p, L i x * L⁻¹ x m := by
          simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [h1]
        have h2 : (∑ m : Fin p, ∑ x : Fin p, L i x * L⁻¹ x m) =
            ∑ m : Fin p, (L * L⁻¹) i m := rfl
        rw [h2, Matrix.mul_nonsing_inv L hdetL]
        simp [Matrix.one_apply]
      linarith
    · simp only [N, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hs0 i, hss i, mul_zero,
        zero_add, Fin.succ_inj]
      have hmul : (∑ x : Fin p, L i x * L⁻¹ x j) = (L * L⁻¹) i j := rfl
      rw [hmul, Matrix.mul_nonsing_inv L hdetL, Matrix.one_apply]
  have hinv_eq : M⁻¹ = N := by
    calc M⁻¹ = M⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = M⁻¹ * (M * N) := by rw [hMN]
      _ = (M⁻¹ * M) * N := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * N := by rw [Matrix.nonsing_inv_mul M hdetM]
      _ = N := Matrix.one_mul N
  refine ⟨hL, fun j ↦ ?_, fun k j ↦ ?_⟩
  · simp [hinv_eq, N]
  · simp [hinv_eq, N]

/-- Equivalence of nonsingularity between `linearStepMatrix y` and `scaledLinearStepMatrix y δ`
for `δ ≠ 0`. -/
theorem isUnit_linearStepMatrix_iff_scaled {n : ℕ}
    (y : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : δ ≠ 0) :
    IsUnit (linearStepMatrix y) ↔ IsUnit (scaledLinearStepMatrix y δ) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    scaledLinearStepMatrix_def, linearStepMatrix_def, scaledSubdetStepMatrix_def,
    Matrix.det_smul, IsUnit.mul_iff]
  have hpow : IsUnit (δ⁻¹ ^ Fintype.card (Fin n)) :=
    IsUnit.pow _ (isUnit_iff_ne_zero.mpr (inv_ne_zero hδ))
  exact ⟨fun h ↦ ⟨hpow, h⟩, fun h ↦ h.2⟩

/-- Operator-norm bound $\|\hat{\mathbf{L}}_L^{-1}\| \le \Lambda \sqrt{n}$ for a determined
linear $\Lambda$-poised sample set on $\overline{B}(y^0, \delta)$. -/
theorem norm_inv_scaledLinearStepMatrix_le {n : ℕ} {Λ δ : ℝ} (hΛ : 0 < Λ) (hδ : 0 < δ)
    {y : Fin (n + 1) → EuclideanSpace ℝ (Fin n)}
    (φ : Module.Basis (Fin (n + 1)) ℝ (polynomialsDegLE (Fin n) 1))
    (hpoised : IsDetLambdaPoised
      (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y
      (Metric.closedBall (y 0) δ) Λ) :
    IsUnit (scaledLinearStepMatrix y δ) ∧
      ‖(scaledLinearStepMatrix y δ)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤
        Λ * Real.sqrt n := by
  have hnat_y : IsDetLambdaPoised
      (fun k x ↦ (natLinearFinBasis n k : EuclideanSpace ℝ (Fin n) → ℝ) x) y
      (Metric.closedBall (y 0) δ) Λ :=
    (isDetLambdaPoised_basis_invariant φ (natLinearFinBasis n) y _ Λ).mp hpoised
  let yHat : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ δ⁻¹ • (y i - y 0)
  have hnat_hat : IsDetLambdaPoised
      (fun k x ↦ (natLinearFinBasis n k : EuclideanSpace ℝ (Fin n) → ℝ) x) yHat
      (Metric.closedBall 0 1) Λ :=
    (isDetLambdaPoised_scaled_iff (natLinearFinBasis n) y hδ Λ).mp hnat_y
  obtain ⟨hM_unit, hbound_hat⟩ := hnat_hat
  let φNat : Fin (n + 1) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k x ↦ (natLinearFinBasis n k : EuclideanSpace ℝ (Fin n) → ℝ) x
  let M := sampleMatrix φNat yHat
  let L := scaledLinearStepMatrix y δ
  have hL_eq : L = linearStepMatrix yHat := scaledLinearStepMatrix_eq_linearStepMatrix_scaled y δ
  have hyHat0 : yHat 0 = 0 := by simp [yHat]
  have h00 : M 0 0 = 1 := by simp [M, φNat]
  have h0s : ∀ k : Fin n, M 0 (Fin.succ k) = 0 := by
    intro k
    simp [M, φNat, hyHat0]
  have hs0 : ∀ i : Fin n, M (Fin.succ i) 0 = 1 := by
    intro i
    simp [M, φNat]
  have hss : ∀ i k : Fin n, M (Fin.succ i) (Fin.succ k) = L i k := by
    intro i k
    rw [hL_eq]
    simp [M, φNat, linearStepMatrix_def, subdetStepMatrix_apply, hyHat0]
  obtain ⟨hL_unit, hM_inv0, hM_invs⟩ :=
    blockLowerSample_inv_succ_col hM_unit h00 h0s hs0 hss
  have hlag_succ : ∀ (k : Fin n) (z : EuclideanSpace ℝ (Fin n)),
      detLagrangePoly φNat yHat (Fin.succ k) z = ∑ j : Fin n, L⁻¹ j k * z j := by
    intro k z
    rw [detLagrangePoly_def, Fin.sum_univ_succ, hM_inv0 k, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hM_invs j k]
    simp [φNat]
  refine ⟨hL_unit, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  let w : EuclideanSpace ℝ (Fin n) := L⁻¹.toEuclideanLin u
  change ‖w‖ ≤ Λ * Real.sqrt n * ‖u‖
  by_cases hw : w = 0
  · rw [hw, norm_zero]
    positivity
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let z : EuclideanSpace ℝ (Fin n) := (‖w‖)⁻¹ • w
    have hz_norm : ‖z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simp [Metric.mem_closedBall, hz_norm]
    have hinner_w : ⟪w, z⟫_ℝ = ‖w‖ := by
      simp only [z, inner_smul_right, real_inner_self_eq_norm_sq]
      calc (‖w‖)⁻¹ * ‖w‖ ^ 2 = ((‖w‖)⁻¹ * ‖w‖) * ‖w‖ := by ring
        _ = ‖w‖ := by rw [inv_mul_cancel₀ hw_pos.ne', one_mul]
    have hinner_u : ⟪w, z⟫_ℝ =
        ⟪u, WithLp.toLp 2 (fun k : Fin n ↦ detLagrangePoly φNat yHat (Fin.succ k) z)⟫_ℝ := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      have hlhs : (∑ j : Fin n, z j * w j) =
          ∑ j : Fin n, z j * ∑ k : Fin n, L⁻¹ j k * u k := rfl
      rw [hlhs]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hlag_succ k z, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    let ellVec : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun k : Fin n ↦ detLagrangePoly φNat yHat (Fin.succ k) z)
    have hell_norm : ‖ellVec‖ ≤ Λ * Real.sqrt n := by
      have hsq : ‖ellVec‖ ^ 2 ≤ (Λ * Real.sqrt n) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        simp only [ellVec, Real.norm_eq_abs]
        calc ∑ k : Fin n, |detLagrangePoly φNat yHat (Fin.succ k) z| ^ 2
            ≤ ∑ _ : Fin n, Λ ^ 2 := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hk := hbound_hat (Fin.succ k) z hz_ball
              exact sq_le_sq' (by linarith [abs_nonneg (detLagrangePoly φNat yHat (Fin.succ k) z)])
                hk
          _ = (n : ℝ) * Λ ^ 2 := by simp
          _ = Λ ^ 2 * (n : ℝ) := mul_comm _ _
      nlinarith [norm_nonneg ellVec, (by positivity : 0 ≤ Λ * Real.sqrt n)]
    calc ‖w‖ = ⟪w, z⟫_ℝ := hinner_w.symm
      _ = ⟪u, ellVec⟫_ℝ := hinner_u
      _ ≤ ‖u‖ * ‖ellVec‖ := real_inner_le_norm u ellVec
      _ ≤ ‖u‖ * (Λ * Real.sqrt n) := mul_le_mul_of_nonneg_left hell_norm (norm_nonneg u)
      _ = Λ * Real.sqrt n * ‖u‖ := mul_comm _ _

/-- Operator-norm bound $\|\hat{\mathbf{L}}_Q^{-1}\| \le 4 \Lambda \sqrt{(q + 1)^3}$ for a
determined quadratic $\Lambda$-poised sample set on $\overline{B}(y^0, \delta)$. -/
theorem norm_inv_scaledQuadStepMatrix_le {n : ℕ} {Λ δ : ℝ} (hΛ : 0 < Λ) (hδ : 0 < δ)
    {y : Fin (quadDim n + 1) → EuclideanSpace ℝ (Fin n)}
    (φ : Module.Basis (Fin (quadDim n + 1)) ℝ (polynomialsDegLE (Fin n) 2))
    (hpoised : IsDetLambdaPoised
      (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y
      (Metric.closedBall (y 0) δ) Λ) :
    IsUnit (scaledQuadStepMatrix y δ) ∧
      ‖(scaledQuadStepMatrix y δ)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤
        4 * Λ * Real.sqrt ((quadDim n + 1) ^ 3) := by
  have hnat_y : IsDetLambdaPoised
      (fun k x ↦ (natFullFinBasis n k : EuclideanSpace ℝ (Fin n) → ℝ) x) y
      (Metric.closedBall (y 0) δ) Λ :=
    (isDetLambdaPoised_basis_invariant φ (natFullFinBasis n) y _ Λ).mp hpoised
  let yHat : Fin (quadDim n + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ δ⁻¹ • (y i - y 0)
  have hnat_hat : IsDetLambdaPoised
      (fun k x ↦ (natFullFinBasis n k : EuclideanSpace ℝ (Fin n) → ℝ) x) yHat
      (Metric.closedBall 0 1) Λ :=
    (isDetLambdaPoised_scaled_iff (natFullFinBasis n) y hδ Λ).mp hnat_y
  obtain ⟨hM_unit, hbound_hat⟩ := hnat_hat
  let φNat : Fin (quadDim n + 1) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k x ↦ (natFullFinBasis n k : EuclideanSpace ℝ (Fin n) → ℝ) x
  let M := sampleMatrix φNat yHat
  let L := scaledQuadStepMatrix y δ
  have hL_eq : L = quadStepMatrix yHat := scaledQuadStepMatrix_eq_quadStepMatrix_scaled y δ
  have hyHat0 : yHat 0 = 0 := by simp [yHat]
  have h00 : M 0 0 = 1 := by simp [M, φNat]
  have h0s : ∀ k : Fin (quadDim n), M 0 (Fin.succ k) = 0 := by
    intro k
    simp only [M, sampleMatrix_apply, φNat, coe_natFullFinBasis_apply,
      natFullVec_fullIdxEquiv_succ, hyHat0, natShiftedQuadVec_def]
    cases quadEquiv n k with
    | inl i => simp
    | inr p => simp [natQuadVec_def]
  have hs0 : ∀ i : Fin (quadDim n), M (Fin.succ i) 0 = 1 := by
    intro i
    simp [M, φNat]
  have hss : ∀ i k : Fin (quadDim n), M (Fin.succ i) (Fin.succ k) = L i k := by
    intro i k
    rw [hL_eq]
    simp [M, φNat, natFullVec_fullIdxEquiv_succ, quadStepMatrix_apply, hyHat0]
  obtain ⟨hL_unit, hM_inv0, hM_invs⟩ :=
    blockLowerSample_inv_succ_col hM_unit h00 h0s hs0 hss
  have hentry_bound : ∀ k j : Fin (quadDim n), |L⁻¹ k j| ≤ 4 * Λ := by
    intro k j
    let α : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n → ℝ :=
      fun u ↦ Fin.cases 0 (fun r ↦ L⁻¹ r j) ((fullIdxEquiv n).symm u)
    have hα_succ : ∀ r : Fin (quadDim n), α (fullIdxEquiv n (Fin.succ r)) = L⁻¹ r j := fun r ↦ by
      dsimp only [α]; rw [(fullIdxEquiv n).symm_apply_apply]; rfl
    have hα_zero : α (fullIdxEquiv n 0) = 0 := by
      dsimp only [α]; rw [(fullIdxEquiv n).symm_apply_apply]; rfl
    have hlag_eq : ∀ z : EuclideanSpace ℝ (Fin n),
        (∑ u : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n, α u * natFullVec n z u) =
          detLagrangePoly φNat yHat (Fin.succ j) z := by
      intro z
      have hbij : (∑ r : Fin (quadDim n + 1),
          α (fullIdxEquiv n r) * natFullVec n z (fullIdxEquiv n r)) =
          ∑ u : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n, α u * natFullVec n z u :=
        Fintype.sum_equiv (fullIdxEquiv n) _ _ fun _ ↦ rfl
      rw [← hbij, Fin.sum_univ_succ, hα_zero, zero_mul, zero_add,
        detLagrangePoly_def, Fin.sum_univ_succ, hM_inv0 j, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hα_succ r, hM_invs r j]; simp [φNat]
    let S : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty (fun u ↦ |α u|)
    obtain ⟨uMax, _, huMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun u ↦ |α u|)
    have huMax_eq : |α uMax| = S := huMax.symm
    have hS_ge : ∀ u, |α u| ≤ S := fun u ↦
      Finset.le_sup' (fun w ↦ |α w|) (Finset.mem_univ u)
    have hS_nonneg : 0 ≤ S := (abs_nonneg (α uMax)).trans huMax_eq.le
    have hk_le_S : |L⁻¹ k j| ≤ S := (hα_succ k) ▸ hS_ge _
    rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
    · linarith
    · let v : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n → ℝ := fun u ↦ S⁻¹ * α u
      have hv_norm : ‖WithLp.toLp ⊤ v‖ = 1 := by
        rw [norm_toLp_top_eq_one_iff]
        refine ⟨⟨uMax, ?_⟩, fun u ↦ ?_⟩
        · dsimp only [v]
          rw [abs_mul, abs_of_pos (inv_pos.mpr hS_pos), huMax_eq, inv_mul_cancel₀ hS_pos.ne']
        · dsimp only [v]
          rw [abs_mul, abs_of_pos (inv_pos.mpr hS_pos)]
          exact (mul_le_mul_of_nonneg_left (hS_ge u) (inv_nonneg.mpr hS_pos.le)).trans_eq
            (inv_mul_cancel₀ hS_pos.ne')
      obtain ⟨z, hz, hz_ge⟩ := exists_mem_closedBall_abs_natFullVec_ge hv_norm
      have hv_sum : (∑ u, v u * natFullVec n z u) =
          S⁻¹ * detLagrangePoly φNat yHat (Fin.succ j) z := by
        rw [← hlag_eq z, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by simp [v, mul_assoc]
      rw [hv_sum, abs_mul, abs_of_pos (inv_pos.mpr hS_pos)] at hz_ge
      have hS_inv_le : 1 / 4 ≤ S⁻¹ * Λ :=
        hz_ge.trans (mul_le_mul_of_nonneg_left (hbound_hat (Fin.succ j) z hz)
          (inv_nonneg.mpr hS_pos.le))
      have hmul := mul_le_mul_of_nonneg_left hS_inv_le (by positivity : 0 ≤ 4 * S)
      have hsimp : 4 * S * (S⁻¹ * Λ) = 4 * Λ := by
        calc 4 * S * (S⁻¹ * Λ) = 4 * (S * S⁻¹) * Λ := by ring
          _ = 4 * Λ := by rw [mul_inv_cancel₀ hS_pos.ne', mul_one]
      exact hk_le_S.trans (by linarith)
  refine ⟨hL_unit, ?_⟩
  refine (Matrix.l2_opNorm_le_sqrt_sum_sq_entries L⁻¹).trans ?_
  have hsum_le : (∑ k : Fin (quadDim n), ∑ j : Fin (quadDim n), L⁻¹ k j ^ 2) ≤
      (4 * Λ) ^ 2 * ((quadDim n : ℝ) + 1) ^ 3 := by
    calc ∑ k : Fin (quadDim n), ∑ j : Fin (quadDim n), L⁻¹ k j ^ 2
        ≤ ∑ _ : Fin (quadDim n), ∑ _ : Fin (quadDim n), (4 * Λ) ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (L⁻¹ k j)]) (hentry_bound k j)
      _ = (4 * Λ) ^ 2 * (quadDim n : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (4 * Λ) ^ 2 * ((quadDim n : ℝ) + 1) ^ 3 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hq : (0 : ℝ) ≤ quadDim n := Nat.cast_nonneg _
          nlinarith
  calc Real.sqrt (∑ k : Fin (quadDim n), ∑ j : Fin (quadDim n), L⁻¹ k j ^ 2)
      ≤ Real.sqrt ((4 * Λ) ^ 2 * ((quadDim n : ℝ) + 1) ^ 3) := Real.sqrt_le_sqrt hsum_le
    _ = Real.sqrt ((4 * Λ) ^ 2) * Real.sqrt (((quadDim n : ℝ) + 1) ^ 3) :=
        Real.sqrt_mul (sq_nonneg _) _
    _ = 4 * Λ * Real.sqrt (((quadDim n : ℝ) + 1) ^ 3) := by
        rw [Real.sqrt_sq (by positivity : 0 ≤ 4 * Λ)]

end StepMatrixInverseBounds

end Papers.arxiv_2205_11358
