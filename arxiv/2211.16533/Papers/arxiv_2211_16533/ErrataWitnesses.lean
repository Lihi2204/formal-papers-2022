module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Frembs, Eric G. Cavalcanti,
   "Variations on the Choi-Jamiolkowski isomorphism", arXiv:2211.16533 (v1),
   https://arxiv.org/abs/2211.16533, DOI: https://doi.org/10.1088/1751-8121/ad5394. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16533.JamiolkowskiChoi

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Matrix.Block
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Compiled-Source Discrepancy Counterexamples (`arXiv:2211.16533v1`)

This module formalizes concrete finite-dimensional matrix counterexamples (under standard Lean
axioms) to compiled-source discrepancies in `main.tex`:

* Equation `(5)` (`main.tex:265`): the printed identity `ab = ½{a, b} - ½[a, b]` evaluates to
  `ba` rather than `ab` even for self-adjoint `2 × 2` matrices
  (`erratum_eq5_operator_product_counterexample`).
* Equation `(7)` (`main.tex:282`): omitting `i` in the second exponent, `e^{ita} b e^{-ta}`, fails
  self-adjointness preservation and the infinitesimal generator `(d/dt)|_{t=0} = i[a, b]`
  (`erratum_eq7_timeEvolution_counterexample`).
* Section 2.2 prose (`main.tex:417`): a Jordan `⋆`-homomorphism `M_2(ℂ) → M_4(ℂ)` need be neither
  a `⋆`-homomorphism nor a `⋆`-anti-homomorphism (`erratum_kadison_prose_counterexample`).
* Theorem 6 proof (`main.tex:464-478`): the Kronecker sum `∑_k e_k^* ⊗ φ(e_k^*)` depends on the
  Hilbert–Schmidt orthonormal basis `{e_k}` and can fail positivity even when `φ` and `φ ∘ *`
  are completely positive (`erratum_thm6_basis_dependence_counterexample`).
* Equation `(14)` and positivity claim (`main.tex:501-518`): sesquilinear incompatibility of
  `(ρ, a^* ⊗ b) = (φ(conjOp a), b)` and non-positivity of `ρ` satisfying
  `(ρ, a ⊗ b) = (φ(a^*), b)` for `φ = id` (`erratum_eq14_sesquilinear_impossible`,
  `erratum_eq14_positivity_counterexample`).
* Equations `(15)`–`(16)` and line 533 (`main.tex:530, 533, 556, 559`): failure of the
  `L(H_A) ⊗ L(H_B)` and `L(H_A)^* ⊗ L(H_B)` inner-product formulas for `JC` and of
  `ρ^{JC}_φ = (ρ^{CJ}_φ)^{*_A}` (`hsInnerConjOpLeft`, `partialStarLeft`,
  `erratum_eq15_eq16_jcMatrix_counterexample`, `erratum_eq15_partialStar_counterexample`).

## Main declarations

* `hsInnerConjOpLeft`, `hsInnerConjOpLeft_def`, `hsInnerConjOpLeft_apply`,
  `hsInnerConjOpLeft_stdBasis_kronecker`, `hsInnerConjOpLeft_jcMatrix`.
* `partialStarLeft`, `partialStarLeft_def`, `partialStarLeft_apply`,
  `partialStarLeft_kronecker_stdBasis`.
* `erratum_eq5_operator_product_counterexample`
* `erratum_eq7_timeEvolution_counterexample`
* `erratum_kadison_prose_counterexample`
* `erratum_thm6_basis_dependence_counterexample`
* `erratum_eq14_sesquilinear_impossible`
* `erratum_eq14_positivity_counterexample`
* `erratum_eq15_eq16_jcMatrix_counterexample`
* `erratum_eq15_partialStar_counterexample`
-/

public section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix
open CStarMatrix StarAlgCat StarAlgCat.ConjOp

namespace Papers.arxiv_2211_16533

/-! ### Public inner-product and partial-adjoint helpers for Eqs. `(15)`–`(16)` -/

section DualHelpers

/-- Standard-basis inner product on `M_n(ℂ)^{op} ⊗ M_m(ℂ)` paired against `a ⊗ b`, matching
`hsInnerConjOp (conjOp E_{ij}) (conjOp a) * hsInner E_{αβ} b` on basis tensors:
`tr(ρ (aᵀ ⊗ b*))`. -/
noncomputable def hsInnerConjOpLeft {n m : Type*} [Fintype n] [Fintype m]
    (ρ : CStarMatrix (n × m) (n × m) ℂ)
    (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ) : ℂ :=
  Matrix.trace (ofMatrix.symm ρ * (ofMatrix.symm a.transpose ⊗ₖ ofMatrix.symm (star b)))

/-- Definitional trace formula for `hsInnerConjOpLeft`. -/
theorem hsInnerConjOpLeft_def {n m : Type*} [Fintype n] [Fintype m]
    (ρ : CStarMatrix (n × m) (n × m) ℂ)
    (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ) :
    hsInnerConjOpLeft ρ a b =
      Matrix.trace (ofMatrix.symm ρ * (ofMatrix.symm a.transpose ⊗ₖ ofMatrix.symm (star b))) := by
  rfl

/-- Entrywise expansion of `hsInnerConjOpLeft ρ a b`. -/
theorem hsInnerConjOpLeft_apply {n m : Type*} [Fintype n] [Fintype m]
    (ρ : CStarMatrix (n × m) (n × m) ℂ)
    (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ) :
    hsInnerConjOpLeft ρ a b =
      ∑ i : n, ∑ α : m, ∑ j : n, ∑ β : m, ρ (i, α) (j, β) * (a i j * star (b α β)) := by
  rw [hsInnerConjOpLeft_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, ofMatrix_symm_apply, transpose_apply, CStarMatrix.star_apply]

/-- Complex linearity of `hsInnerConjOpLeft` in its middle argument `a`. -/
@[simp]
theorem hsInnerConjOpLeft_smul_mid {n m : Type*} [Fintype n] [Fintype m]
    (ρ : CStarMatrix (n × m) (n × m) ℂ) (c : ℂ)
    (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ) :
    hsInnerConjOpLeft ρ (c • a) b = c * hsInnerConjOpLeft ρ a b := by
  simp only [hsInnerConjOpLeft_apply, CStarMatrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

private lemma hsInner_apply_stdBasis {n : Type*} [Fintype n] [DecidableEq n]
    (a : CStarMatrix n n ℂ) (i j : n) :
    hsInner a (stdBasis i j) = a i j := by
  rw [hsInner_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [stdBasis_apply]
    · intro r _ hr; simp [stdBasis_apply, Ne.symm hr]
  · intro s _ hs; exact Finset.sum_eq_zero fun r _ ↦ by simp [stdBasis_apply, Ne.symm hs]

/-- On standard basis tensors `stdBasis i j ⊗ₖ stdBasis α β`, `hsInnerConjOpLeft` agrees with
the product of `hsInnerConjOp` on the first factor and `hsInner` on the second factor. -/
theorem hsInnerConjOpLeft_stdBasis_kronecker {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (i j : n) (α β : m)
    (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ) :
    hsInnerConjOpLeft
        (ofMatrix (ofMatrix.symm (stdBasis i j) ⊗ₖ ofMatrix.symm (stdBasis α β))) a b =
      hsInnerConjOp (conjOp (stdBasis i j)) (conjOp a) * hsInner (stdBasis α β) b := by
  rw [hsInnerConjOpLeft_apply]
  have hlhs :
      (∑ i' : n, ∑ α' : m, ∑ j' : n, ∑ β' : m,
        (ofMatrix (ofMatrix.symm (stdBasis i j) ⊗ₖ ofMatrix.symm (stdBasis α β)))
          (i', α') (j', β') * (a i' j' * star (b α' β'))) =
        a i j * star (b α β) := by
    simp only [ofMatrix_apply, Matrix.kroneckerMap_apply, ofMatrix_symm_apply, stdBasis_apply]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun _ _ hr ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hr]]
    rw [Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun _ _ hr ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hr]]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun _ _ hr ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hr]]
    rw [Finset.sum_eq_single_of_mem β (Finset.mem_univ β) fun _ _ hr ↦ by simp [Ne.symm hr]]
    simp
  rw [hlhs, hsInnerConjOp_conjOp, hsInner_conj_symm a (stdBasis i j), star_star,
    hsInner_apply_stdBasis, hsInner_conj_symm b (stdBasis α β), hsInner_apply_stdBasis]

/-- Exact inner-product characterization of `jcMatrix φ` (with `a`, not `star a`):
`hsInnerConjOpLeft (jcMatrix φ) a b = hsInner (φ a) b`. -/
theorem hsInnerConjOpLeft_jcMatrix {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ) :
    hsInnerConjOpLeft (jcMatrix φ) a b = hsInner (φ a) b := by
  classical
  have hkr : (ofMatrix.symm a.transpose ⊗ₖ ofMatrix.symm (star b)) =
      (ofMatrix.symm a.transpose ⊗ₖ (1 : Matrix m m ℂ)) *
        ((1 : Matrix n n ℂ) ⊗ₖ ofMatrix.symm (star b)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hsInnerConjOpLeft_def, hkr, ← Matrix.mul_assoc, ← Matrix.trace_partialTraceLeft,
    Matrix.partialTraceLeft_mul_one_kronecker]
  have hinv := congrArg ofMatrix.symm (DFunLike.congr_fun (invJC_jcMatrix φ) a)
  rw [invJC_apply, Equiv.symm_apply_apply] at hinv
  rw [hinv, hsInner_def, ofMatrix_symm_mul, Matrix.trace_mul_comm]

/-- Partial Hermitian adjoint on the first tensor factor in the standard product basis of
`CStarMatrix (n × m) (n × m) ℂ`, sending `(i, α), (j, β)` to `star (ρ (j, α) (i, β))`. -/
def partialStarLeft {n m : Type*} (ρ : CStarMatrix (n × m) (n × m) ℂ) :
    CStarMatrix (n × m) (n × m) ℂ :=
  ofMatrix fun p q ↦ star (ρ (q.1, p.2) (p.1, q.2))

/-- Definitional formula for `partialStarLeft`. -/
theorem partialStarLeft_def {n m : Type*} (ρ : CStarMatrix (n × m) (n × m) ℂ) :
    partialStarLeft ρ = ofMatrix fun p q ↦ star (ρ (q.1, p.2) (p.1, q.2)) := by
  rfl

/-- Entrywise evaluation of `partialStarLeft ρ` at `((i, α), (j, β))`. -/
@[simp, grind =]
theorem partialStarLeft_apply {n m : Type*} (ρ : CStarMatrix (n × m) (n × m) ℂ)
    (i j : n) (α β : m) :
    partialStarLeft ρ (i, α) (j, β) = star (ρ (j, α) (i, β)) := by
  rfl

/-- On `a ⊗ stdBasis α β`, `partialStarLeft` acts as `(star a) ⊗ stdBasis α β`. -/
theorem partialStarLeft_kronecker_stdBasis {n m : Type*} [DecidableEq m]
    (a : CStarMatrix n n ℂ) (α β : m) :
    partialStarLeft (ofMatrix (ofMatrix.symm a ⊗ₖ ofMatrix.symm (stdBasis α β))) =
      ofMatrix (ofMatrix.symm (star a) ⊗ₖ ofMatrix.symm (stdBasis α β)) := by
  ext ⟨i, γ⟩ ⟨j, δ⟩
  simp only [partialStarLeft_apply, ofMatrix_apply, Matrix.kroneckerMap_apply,
    ofMatrix_symm_apply, stdBasis_apply, CStarMatrix.star_apply, star_mul']
  by_cases h : α = γ ∧ β = δ <;> simp [h]

end DualHelpers

/-! ### Private matrix and Pauli ONB helpers -/

section PrivateHelpers

private abbrev e4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv

private noncomputable def blockDiagTransposeMap :
    CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 4) (Fin 4) ℂ where
  toFun X :=
    ofMatrix (Matrix.reindex e4 e4 (Matrix.fromBlocks (ofMatrix.symm X) 0 0 (ofMatrix.symm X)ᵀ))
  map_add' X Y := by
    ext i j
    obtain ⟨s, rfl⟩ := e4.surjective i
    obtain ⟨t, rfl⟩ := e4.surjective j
    rcases s with s | s <;> rcases t with t | t <;> simp [Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  map_smul' c X := by
    ext i j
    obtain ⟨s, rfl⟩ := e4.surjective i
    obtain ⟨t, rfl⟩ := e4.surjective j
    rcases s with s | s <;> rcases t with t | t <;> simp [Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

private noncomputable def pauliBasis (k : Fin 4) : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  match k with
  | 0 => c • (stdBasis 0 0 + stdBasis 1 1)
  | 1 => c • (stdBasis 0 1 + stdBasis 1 0)
  | 2 => c • ((-Complex.I) • stdBasis 0 1 + Complex.I • stdBasis 1 0)
  | 3 => c • (stdBasis 0 0 - stdBasis 1 1)

private lemma csqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num)

private lemma isSelfAdjoint_pauliBasis (k : Fin 4) : IsSelfAdjoint (pauliBasis k) := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliBasis, CStarMatrix.star_apply, stdBasis_apply]

private lemma isHSOrthonormalBasis_pauliBasis : IsHSOrthonormalBasis pauliBasis := by
  rw [isHSOrthonormalBasis_iff_ite]
  refine ⟨fun k l ↦ ?_, fun a ↦ ?_⟩
  · fin_cases k <;> fin_cases l <;>
      simp only [pauliBasis, hsInner_apply, Fin.sum_univ_two, CStarMatrix.smul_apply,
        CStarMatrix.add_apply, CStarMatrix.sub_apply, stdBasis_apply, smul_eq_mul,
        Fin.isValue, ↓reduceIte, And.comm, one_ne_zero, zero_ne_one, false_and, and_self,
        mul_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub, star_mul',
        Complex.star_def, map_inv₀, map_neg, map_one, map_zero, Complex.conj_ofReal,
        Complex.conj_I, Fin.mk.injEq]
    all_goals ring_nf
    all_goals
      first
      | (norm_num; done)
      | (simp only [inv_pow, csqrt2_sq]; norm_num)
  · ext i j
    revert i j
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩ <;>
      · simp only [Fin.sum_univ_four, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
          pauliBasis, hsInner_apply, Fin.sum_univ_two, CStarMatrix.add_apply,
          CStarMatrix.sub_apply, stdBasis_apply, Fin.isValue, one_ne_zero, zero_ne_one,
          and_false, false_and, and_self, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
          sub_zero, zero_sub, Complex.star_def, map_inv₀, map_zero, Complex.conj_ofReal]
        generalize a 0 0 = x00
        generalize a 0 1 = x01
        generalize a 1 0 = x10
        generalize a 1 1 = x11
        simp only [map_neg, map_mul, map_one, map_inv₀, Complex.conj_ofReal, Complex.conj_I]
        ring_nf
        simp only [inv_pow, csqrt2_sq, Complex.I_sq]
        ring

private lemma isCompletelyPositive_of_starAlgEquiv {A B : Type*}
    [CStarAlgebra A] [CStarAlgebra B] [PartialOrder A] [PartialOrder B]
    [StarOrderedRing A] [StarOrderedRing B] (e : A ≃⋆ₐ[ℂ] B) :
    IsCompletelyPositive e.toStarAlgHom.toAlgHom.toLinearMap := by
  rw [isCompletelyPositive_iff_forall_map_nonneg]
  intro k M hM
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  have hmap : (star R * R).map e.toStarAlgHom.toAlgHom.toLinearMap =
      star (R.map e.toStarAlgHom.toAlgHom.toLinearMap) *
        R.map e.toStarAlgHom.toAlgHom.toLinearMap := by
    ext i j
    simp only [map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
      AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [map_mul, map_star]
  rw [hmap]
  exact star_mul_self_nonneg _

private lemma isCompletelyPositive_id_comp_starConjOp :
    IsCompletelyPositive
      ((LinearMap.id : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) ∘ₗ
        (StarAlgCat.ConjOp.starStarAlgEquiv
          (A := CStarMatrix (Fin 2) (Fin 2) ℂ)).toStarAlgHom.toAlgHom.toLinearMap) := by
  convert isCompletelyPositive_of_starAlgEquiv
    (StarAlgCat.ConjOp.starStarAlgEquiv (A := CStarMatrix (Fin 2) (Fin 2) ℂ))

end PrivateHelpers

/-! ### Compiled-source discrepancy counterexamples -/

/-- Counterexample showing that the signed product `½{a, b} - ½[a, b]` evaluates to `ba` rather
than `ab`, failing already on self-adjoint matrices `a = E_{00}` and `b = E_{01} + E_{10}` in
`M_2(ℂ)`. -/
theorem erratum_eq5_operator_product_counterexample :
    ∃ a b : CStarMatrix (Fin 2) (Fin 2) ℂ,
      IsSelfAdjoint a ∧ IsSelfAdjoint b ∧
        a * b ≠ jordanMul a b - (1 / 2 : ℂ) • lieBracket a b := by
  let a : CStarMatrix (Fin 2) (Fin 2) ℂ := stdBasis 0 0
  let b : CStarMatrix (Fin 2) (Fin 2) ℂ := stdBasis 0 1 + stdBasis 1 0
  refine ⟨a, b, ?_, ?_, fun h ↦ ?_⟩
  · simp [IsSelfAdjoint, a, star_stdBasis]
  · simp [IsSelfAdjoint, b, star_add, star_stdBasis, add_comm]
  · rw [← assocNegMul_def, assocNegMul_eq_mul_rev] at h
    have h01 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    simp [a, b, CStarMatrix.mul_add, CStarMatrix.add_mul, stdBasis_mul, stdBasis_apply] at h01

/-- Counterexample showing that omitting `i` in the second exponent of unitary time evolution gives
`e^{ita} b e^{-ta}`, which for `t = 1` and self-adjoint `a = b = 1` in `M_2(ℂ)` fails
self-adjointness and fails to have derivative `i[a, b]` at `t = 0`. -/
theorem erratum_eq7_timeEvolution_counterexample :
    ∃ (t : ℝ) (a b : CStarMatrix (Fin 2) (Fin 2) ℂ),
      IsSelfAdjoint a ∧ IsSelfAdjoint b ∧
        ¬ IsSelfAdjoint
          (NormedSpace.exp (t • (Complex.I • a)) * b * NormedSpace.exp (t • (-a))) ∧
        ¬ HasDerivAt
          (fun s : ℝ ↦
            NormedSpace.exp (s • (Complex.I • a)) * b * NormedSpace.exp (s • (-a)))
          (Complex.I • lieBracket a b) 0 := by
  refine ⟨1, 1, 1, IsSelfAdjoint.one _, IsSelfAdjoint.one _, ?_, ?_⟩
  · have hI : (1 : ℝ) • (Complex.I • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) =
        algebraMap ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) Complex.I := by
      rw [one_smul, Algebra.algebraMap_eq_smul_one]
    have hm : (1 : ℝ) • (-(1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) =
        algebraMap ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) (-1) := by
      rw [one_smul, Algebra.algebraMap_eq_smul_one, neg_one_smul]
    rw [hI, hm, ← NormedSpace.algebraMap_exp_comm, ← NormedSpace.algebraMap_exp_comm,
      mul_one, ← map_mul, ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add,
      Algebra.algebraMap_eq_smul_one]
    intro hsa
    have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hsa.star_eq
    simp only [CStarMatrix.star_apply, CStarMatrix.smul_apply, one_apply_eq, smul_eq_mul,
      mul_one, Complex.star_def] at h00
    have him : (Complex.exp (Complex.I + (-1))).im = 0 := by
      have h00im := congrArg Complex.im h00
      simpa only [Complex.conj_im] using eq_zero_of_neg_eq h00im
    have hpos : 0 < (Complex.exp (Complex.I + (-1))).im := by
      rw [Complex.exp_im]
      simp only [Complex.add_re, Complex.I_re, Complex.neg_re, Complex.one_re, zero_add,
        Complex.add_im, Complex.I_im, Complex.neg_im, Complex.one_im, neg_zero, add_zero]
      exact mul_pos (Real.exp_pos _)
        (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three]))
    linarith
  · intro hderiv
    have h1 : HasDerivAt
        (fun s : ℝ ↦
          NormedSpace.exp (s • (Complex.I • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))) * 1)
        (Complex.I • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) 0 := by
      have h := (hasDerivAt_exp_smul_const
        (𝕂 := ℝ) (Complex.I • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) 0).mul_const 1
      refine h.congr_deriv ?_
      change NormedSpace.exp ((0 : ℝ) • (Complex.I • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))) *
          (Complex.I • 1) * 1 = Complex.I • 1
      rw [zero_smul, NormedSpace.exp_zero, one_mul, mul_one]
    have h2 : HasDerivAt
        (fun s : ℝ ↦ NormedSpace.exp (s • (-(1 : CStarMatrix (Fin 2) (Fin 2) ℂ))))
        (-1 : CStarMatrix (Fin 2) (Fin 2) ℂ) 0 := by
      have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-1 : CStarMatrix (Fin 2) (Fin 2) ℂ) 0
      refine h.congr_deriv ?_
      change NormedSpace.exp ((0 : ℝ) • (-1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) * (-1) = -1
      rw [zero_smul, NormedSpace.exp_zero, one_mul]
    have hmul := h1.mul h2
    have heq := hmul.unique hderiv
    have hlie : lieBracket (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) 1 = 0 := by
      rw [lieBracket_def, one_mul, sub_self]
    rw [hlie, smul_zero] at heq
    have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
    simp only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul,
      CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.neg_apply, one_apply_eq,
      smul_eq_mul, CStarMatrix.zero_apply] at h00
    exact absurd (congrArg Complex.im h00) (by norm_num)


/-- Counterexample to the global Kadison dichotomy prose claim: the block-diagonal map
`X ↦ diag(X, Xᵀ)` from `M_2(ℂ)` into `M_4(ℂ)` is a unital Jordan `⋆`-homomorphism that is
neither a `⋆`-homomorphism nor a `⋆`-anti-homomorphism. -/
theorem erratum_kadison_prose_counterexample :
    ∃ Φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 4) (Fin 4) ℂ,
      Φ 1 = 1 ∧ VonNeumannAlgebra.IsJordanStarHom Φ ∧
        ¬ VonNeumannAlgebra.IsNonUnitalStarHom Φ ∧
        ¬ VonNeumannAlgebra.IsNonUnitalStarAntiHom Φ := by
  refine ⟨blockDiagTransposeMap, ?_, ?_, ?_, ?_⟩
  · ext i j
    obtain ⟨s, rfl⟩ := e4.surjective i
    obtain ⟨t, rfl⟩ := e4.surjective j
    rcases s with s | s <;> rcases t with t | t <;>
      simp [blockDiagTransposeMap, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, CStarMatrix.one_apply, eq_comm]
  · refine ⟨fun X ↦ ?_, fun X _ ↦ ?_⟩
    · ext i j
      obtain ⟨s, rfl⟩ := e4.surjective i
      obtain ⟨t, rfl⟩ := e4.surjective j
      rcases s with s | s <;> rcases t with t | t <;>
        simp [blockDiagTransposeMap, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, CStarMatrix.star_apply]
    · apply ofMatrix.symm.injective
      rw [ofMatrix_symm_mul]
      have hdef : ∀ Y : CStarMatrix (Fin 2) (Fin 2) ℂ,
          ofMatrix.symm (blockDiagTransposeMap Y) = Matrix.reindex e4 e4
            (Matrix.fromBlocks (ofMatrix.symm Y) 0 0 (ofMatrix.symm Y)ᵀ) := fun _ ↦ rfl
      rw [hdef, hdef]
      have hmul :
          Matrix.fromBlocks (ofMatrix.symm (X * X)) 0 0 (ofMatrix.symm (X * X))ᵀ =
            Matrix.fromBlocks (ofMatrix.symm X) 0 0 (ofMatrix.symm X)ᵀ *
              Matrix.fromBlocks (ofMatrix.symm X) 0 0 (ofMatrix.symm X)ᵀ := by
        rw [Matrix.fromBlocks_multiply, ofMatrix_symm_mul, Matrix.transpose_mul]; simp
      rw [hmul]
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  · intro hhom
    have h := congrArg (fun M : CStarMatrix (Fin 4) (Fin 4) ℂ ↦
        M (e4 (Sum.inr 1)) (e4 (Sum.inr 0))) (hhom.2 (stdBasis 0 1) (stdBasis 1 1))
    rw [show stdBasis (0 : Fin 2) 1 * stdBasis 1 1 = stdBasis 0 1 by simp [stdBasis_mul]] at h
    have hprod : (blockDiagTransposeMap (stdBasis (0 : Fin 2) 1) *
        blockDiagTransposeMap (stdBasis 1 1)) (e4 (Sum.inr 1)) (e4 (Sum.inr 0)) = 0 := by
      rw [CStarMatrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      obtain ⟨s, rfl⟩ := e4.surjective x
      rcases s with s | s
      · simp [blockDiagTransposeMap, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁]
      · fin_cases s <;> simp [blockDiagTransposeMap, Matrix.fromBlocks_apply₂₂, stdBasis_apply]
    rw [hprod] at h
    simp [blockDiagTransposeMap, Matrix.fromBlocks_apply₂₂, stdBasis_apply] at h
  · intro hanti
    have h := congrArg (fun M : CStarMatrix (Fin 4) (Fin 4) ℂ ↦
        M (e4 (Sum.inl 0)) (e4 (Sum.inl 1))) (hanti.2 (stdBasis 0 1) (stdBasis 1 1))
    rw [show stdBasis (0 : Fin 2) 1 * stdBasis 1 1 = stdBasis 0 1 by simp [stdBasis_mul]] at h
    have hprod : (blockDiagTransposeMap (stdBasis (1 : Fin 2) 1) *
        blockDiagTransposeMap (stdBasis 0 1)) (e4 (Sum.inl 0)) (e4 (Sum.inl 1)) = 0 := by
      rw [CStarMatrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      obtain ⟨s, rfl⟩ := e4.surjective x
      rcases s with s | s
      · fin_cases s <;> simp [blockDiagTransposeMap, Matrix.fromBlocks_apply₁₁, stdBasis_apply]
      · simp [blockDiagTransposeMap, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁]
    rw [hprod] at h
    simp [blockDiagTransposeMap, Matrix.fromBlocks_apply₁₁, stdBasis_apply] at h

/-- Counterexample to Hilbert–Schmidt ONB-independence for `φ ∘ *`: for `φ = id` on `M_2(ℂ)` (`φ`
and `φ ∘ *` both CP), the Kronecker sum `∑_k e_k^* ⊗ φ(e_k^*)` depends on the choice of HS-ONB and
fails positivity both for `i E_{ij}` (where it equals `-choiFlatMatrix φ`) and for the Pauli ONB
(where it equals `jamiolkowskiMatrix φ`). -/
theorem erratum_thm6_basis_dependence_counterexample :
    ∃ φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ,
      φ = LinearMap.id ∧
      IsCompletelyPositive φ ∧
      IsCompletelyPositive
        (φ ∘ₗ (StarAlgCat.ConjOp.starStarAlgEquiv
          (A := CStarMatrix (Fin 2) (Fin 2) ℂ)).toStarAlgHom.toAlgHom.toLinearMap) ∧
      (∃ e₁ : Fin 2 × Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ,
        IsHSOrthonormalBasis e₁ ∧
          ofMatrix (∑ k, ofMatrix.symm (star (e₁ k)) ⊗ₖ ofMatrix.symm (φ (star (e₁ k)))) =
            -choiFlatMatrix φ ∧
          ¬ 0 ≤ ofMatrix
            (∑ k, ofMatrix.symm (star (e₁ k)) ⊗ₖ ofMatrix.symm (φ (star (e₁ k))))) ∧
      (∃ e₂ : Fin 4 → CStarMatrix (Fin 2) (Fin 2) ℂ,
        IsHSOrthonormalBasis e₂ ∧ (∀ k, IsSelfAdjoint (e₂ k)) ∧
          ofMatrix (∑ k, ofMatrix.symm (star (e₂ k)) ⊗ₖ ofMatrix.symm (φ (star (e₂ k)))) =
            jamiolkowskiMatrix φ ∧
          ¬ 0 ≤ ofMatrix
            (∑ k, ofMatrix.symm (star (e₂ k)) ⊗ₖ ofMatrix.symm (φ (star (e₂ k))))) := by
  let φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ := LinearMap.id
  have hφ_cp : IsCompletelyPositive φ := (not_jamiolkowskiMatrix_id_nonneg (n := Fin 2)).1
  let e₁ : Fin 2 × Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ := fun p ↦ Complex.I • stdBasis p.1 p.2
  have he₁ : IsHSOrthonormalBasis e₁ := by
    rw [isHSOrthonormalBasis_iff_ite]
    refine ⟨fun ⟨i, j⟩ ⟨k, l⟩ ↦ ?_, fun a ↦ ?_⟩
    · simp only [e₁, hsInner_smul_left, hsInner_smul_right, hsInner_stdBasis,
        Complex.star_def, Complex.conj_I, Prod.mk.injEq]
      by_cases h : i = k ∧ j = l <;> simp [h, Complex.I_mul_I]
    · conv_lhs => rw [isHSOrthonormalBasis_stdBasis.eq_sum a]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [e₁, hsInner_smul_right, Complex.star_def, Complex.conj_I, smul_smul]
      congr 1; rw [neg_mul]; ring_nf; rw [Complex.I_sq]; ring
  have hsum₁ :
      ofMatrix (∑ k, ofMatrix.symm (star (e₁ k)) ⊗ₖ ofMatrix.symm (φ (star (e₁ k)))) =
        -choiFlatMatrix φ := by
    ext ⟨i, α⟩ ⟨j, β⟩
    simp only [e₁, φ, LinearMap.id_apply, star_smul, star_stdBasis, Complex.star_def,
      Complex.conj_I, ofMatrix_apply, Matrix.sum_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, ofMatrix_symm_apply, CStarMatrix.smul_apply, smul_eq_mul,
      CStarMatrix.neg_apply, choiFlatMatrix_apply, stdBasis_apply]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun s _ hs ↦
        Finset.sum_eq_zero fun r _ ↦ by simp [hs]),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun r _ hr ↦ by simp [hr])]
    by_cases hα : i = α <;> by_cases hβ : j = β <;> simp [hα, hβ, Complex.I_mul_I]
  have hnot₁ :
      ¬ 0 ≤ ofMatrix (∑ k, ofMatrix.symm (star (e₁ k)) ⊗ₖ ofMatrix.symm (φ (star (e₁ k)))) := by
    rw [hsum₁]
    intro hneg
    have h0 := congrArg (fun M : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦
      M (0, 0) (0, 0)) (le_antisymm (neg_nonneg.mp hneg) ((choi_theorem φ).mp hφ_cp))
    simp [choiFlatMatrix_apply, φ, stdBasis_apply] at h0
  have hsum₂ :
      ofMatrix (∑ k, ofMatrix.symm (star (pauliBasis k)) ⊗ₖ
          ofMatrix.symm (φ (star (pauliBasis k)))) = jamiolkowskiMatrix φ := by
    simp only [(isSelfAdjoint_pauliBasis _).star_eq]
    rw [← sum_kronecker_star_eq_jamiolkowskiMatrix φ isHSOrthonormalBasis_pauliBasis]
    simp only [(isSelfAdjoint_pauliBasis _).star_eq]
  have hnot₂ :
      ¬ 0 ≤ ofMatrix (∑ k, ofMatrix.symm (star (pauliBasis k)) ⊗ₖ
          ofMatrix.symm (φ (star (pauliBasis k)))) := by
    rw [hsum₂]; exact (not_jamiolkowskiMatrix_id_nonneg (n := Fin 2)).2
  exact ⟨φ, rfl, hφ_cp, isCompletelyPositive_id_comp_starConjOp, ⟨e₁, he₁, hsum₁, hnot₁⟩,
    ⟨pauliBasis, isHSOrthonormalBasis_pauliBasis, isSelfAdjoint_pauliBasis, hsum₂, hnot₂⟩⟩

/-- Sesquilinear incompatibility witness for `starStarAlgEquiv : ConjOp ℂ M_2(ℂ) → M_2(ℂ)`:
no `ρ` satisfies `(ρ, a* ⊗ b) = (starStarAlgEquiv (conjOp a), b)` for all `a, b`, because the
left-hand side is complex-linear in `a` while the right-hand side is conjugate-linear in `a`. -/
theorem erratum_eq14_sesquilinear_impossible :
    IsCompletelyPositive
        (StarAlgCat.ConjOp.starStarAlgEquiv
          (A := CStarMatrix (Fin 2) (Fin 2) ℂ)).toStarAlgHom.toAlgHom.toLinearMap ∧
      ¬ ∃ ρ : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        ∀ a b : CStarMatrix (Fin 2) (Fin 2) ℂ,
          hsInner ρ (ofMatrix (ofMatrix.symm (star a) ⊗ₖ ofMatrix.symm b)) =
            hsInner (StarAlgCat.ConjOp.starStarAlgEquiv (StarAlgCat.conjOp a)) b := by
  refine ⟨isCompletelyPositive_of_starAlgEquiv _, ?_⟩
  rintro ⟨ρ, hρ⟩
  have h1 := hρ 1 1
  have hI := hρ (Complex.I • 1) 1
  have hkr : ofMatrix (ofMatrix.symm (star (Complex.I • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))) ⊗ₖ
        ofMatrix.symm (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) =
      (-Complex.I) • ofMatrix (ofMatrix.symm (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        ofMatrix.symm (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) := by
    ext ⟨i, α⟩ ⟨j, β⟩; simp [mul_assoc]
  rw [hkr, hsInner_smul_right] at hI
  rw [star_one, show hsInner (StarAlgCat.ConjOp.starStarAlgEquiv
      (StarAlgCat.conjOp (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))) 1 = 2 by
    simp [hsInner_apply]; norm_num] at h1
  rw [show star (-Complex.I) = Complex.I by simp, h1, show hsInner
      (StarAlgCat.ConjOp.starStarAlgEquiv
        (StarAlgCat.conjOp (Complex.I • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)))) 1 =
      (-Complex.I) * 2 by simp [star_smul, hsInner_apply]; ring] at hI
  exact absurd (congrArg Complex.im hI) (by norm_num)

/-- Witness for `φ = id` on `M_2(ℂ)` (with `φ` and `φ ∘ *` both completely positive) showing
that `(ρ, a ⊗ b) = (φ(a*), b)` has unique solution `ρ = jamiolkowskiMatrix φ`, which is not
positive. -/
theorem erratum_eq14_positivity_counterexample :
    ∃ φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ,
      φ = LinearMap.id ∧
      IsCompletelyPositive φ ∧
      IsCompletelyPositive
        (φ ∘ₗ (StarAlgCat.ConjOp.starStarAlgEquiv
          (A := CStarMatrix (Fin 2) (Fin 2) ℂ)).toStarAlgHom.toAlgHom.toLinearMap) ∧
      (∃ ρ : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        ∀ a b : CStarMatrix (Fin 2) (Fin 2) ℂ,
          hsInner ρ (ofMatrix (ofMatrix.symm a ⊗ₖ ofMatrix.symm b)) = hsInner (φ (star a)) b) ∧
      ∀ ρ : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        (∀ a b : CStarMatrix (Fin 2) (Fin 2) ℂ,
          hsInner ρ (ofMatrix (ofMatrix.symm a ⊗ₖ ofMatrix.symm b)) = hsInner (φ (star a)) b) →
        ρ = jamiolkowskiMatrix φ ∧ ¬ 0 ≤ ρ := by
  let φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ := LinearMap.id
  refine ⟨φ, rfl, (not_jamiolkowskiMatrix_id_nonneg (n := Fin 2)).1,
    isCompletelyPositive_id_comp_starConjOp, ⟨jamiolkowskiMatrix φ, fun a b ↦ ?_⟩,
    fun ρ hρ ↦ ?_⟩
  · simpa using hsInner_jamiolkowskiMatrix_kronecker φ (star a) b
  · have hJ : ρ = jamiolkowskiMatrix φ :=
      eq_jamiolkowskiMatrix_of_forall_hsInner φ ρ fun a b ↦ by
        simpa only [star_star] using hρ (star a) b
    exact ⟨hJ, hJ ▸ (not_jamiolkowskiMatrix_id_nonneg (n := Fin 2)).2⟩

/-- Witness for `φ = id` on `M_2(ℂ)` showing `(jcMatrix φ, E_{01}* ⊗ E_{01}) ≠ (φ(E_{01}), E_{01})`
under `hsInner` and that no matrix `ρ` satisfies `hsInnerConjOpLeft ρ (star a) b = hsInner (φ a) b`
for all `a, b`. -/
theorem erratum_eq15_eq16_jcMatrix_counterexample :
    ∃ φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ,
      φ = LinearMap.id ∧
      IsCompletelyPositive φ ∧
      hsInner (jcMatrix φ)
          (ofMatrix (ofMatrix.symm (star (stdBasis 0 1)) ⊗ₖ ofMatrix.symm (stdBasis 0 1))) ≠
        hsInner (φ (stdBasis 0 1)) (stdBasis 0 1) ∧
      (¬ ∃ ρ : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        ∀ a b : CStarMatrix (Fin 2) (Fin 2) ℂ,
          hsInnerConjOpLeft ρ (star a) b = hsInner (φ a) b) ∧
      hsInnerConjOpLeft (jcMatrix φ) (star (Complex.I • 1)) 1 ≠
        hsInner (φ (Complex.I • 1)) 1 := by
  let φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ := LinearMap.id
  refine ⟨φ, rfl, (not_jamiolkowskiMatrix_id_nonneg (n := Fin 2)).1, ?_, ?_, ?_⟩
  · have hunit : ofMatrix (ofMatrix.symm (star (stdBasis (0 : Fin 2) 1)) ⊗ₖ
        ofMatrix.symm (stdBasis (0 : Fin 2) 1)) =
        stdBasis ((1 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (1 : Fin 2)) := by
      ext ⟨i, α⟩ ⟨j, β⟩
      fin_cases i <;> fin_cases α <;> fin_cases j <;> fin_cases β <;> simp [stdBasis_apply]
    rw [hunit, hsInner_apply_stdBasis, jcMatrix_apply,
      show φ (stdBasis (1 : Fin 2) 0) 0 1 = 0 by simp [φ, stdBasis_apply],
      show hsInner (φ (stdBasis (0 : Fin 2) 1)) (stdBasis (0 : Fin 2) 1) = 1 by
        simp [φ, hsInner_stdBasis]]
    norm_num
  · rintro ⟨ρ, hρ⟩
    have h1 := hρ 1 1
    have hI := hρ (Complex.I • 1) 1
    simp only [φ, LinearMap.id_apply, star_one, star_smul, Complex.star_def, Complex.conj_I,
      hsInnerConjOpLeft_smul_mid, hsInner_smul_left] at h1 hI
    rw [h1, show hsInner (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) 1 = 2 by
      simp [hsInner_apply]; norm_num] at hI
    exact absurd (congrArg Complex.im hI) (by norm_num)
  · rw [hsInnerConjOpLeft_jcMatrix,
      show hsInner (φ (star (Complex.I • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)))) 1 =
        (-Complex.I) * 2 by simp [φ, star_smul, hsInner_apply]; ring,
      show hsInner (φ (Complex.I • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))) 1 =
        Complex.I * 2 by simp [φ, hsInner_apply]; ring]
    exact fun heq ↦ absurd (congrArg Complex.im heq) (by norm_num)

/-- Witness showing both that no operator on `M_{2 × 2}(ℂ)` sends `a ⊗ b ↦ a* ⊗ b` for all `a, b`,
and that for the unitary channel `φ(X) = U X U*` with `U = diag(1, i)`, `jcMatrix φ` differs
from both `partialStarLeft (jamiolkowskiMatrix φ)` and `partialStarLeft (choiFlatMatrix φ)`. -/
theorem erratum_eq15_partialStar_counterexample :
    (¬ ∃ F : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →
        CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        ∀ a b : CStarMatrix (Fin 2) (Fin 2) ℂ,
          F (ofMatrix (ofMatrix.symm a ⊗ₖ ofMatrix.symm b)) =
            ofMatrix (ofMatrix.symm (star a) ⊗ₖ ofMatrix.symm b)) ∧
      ∃ (U : CStarMatrix (Fin 2) (Fin 2) ℂ)
        (φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ),
        star U * U = 1 ∧ U * star U = 1 ∧
          (∀ X, φ X = U * X * star U) ∧
          IsCompletelyPositive φ ∧ IsHermiticityPreserving φ ∧
          jcMatrix φ ≠ partialStarLeft (jamiolkowskiMatrix φ) ∧
          jcMatrix φ ≠ partialStarLeft (choiFlatMatrix φ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨F, hF⟩
    have heq : ofMatrix (ofMatrix.symm (Complex.I • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
          ofMatrix.symm (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) =
        ofMatrix (ofMatrix.symm (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          ofMatrix.symm (Complex.I • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))) := by
      ext ⟨i, α⟩ ⟨j, β⟩; simp; ring
    have h1 := hF (Complex.I • 1) 1
    rw [heq, hF 1 (Complex.I • 1)] at h1
    have h00 := congrArg (fun M : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦
      M (0, 0) (0, 0)) h1
    simp only [star_one, Fin.isValue, ofMatrix_apply, Matrix.kroneckerMap_apply,
      ofMatrix_symm_apply, one_apply_eq, CStarMatrix.smul_apply, smul_eq_mul, mul_one,
      one_mul, star_smul, RCLike.star_def, Complex.conj_I, neg_smul,
      CStarMatrix.neg_apply] at h00
    have him := congrArg Complex.im h00
    norm_num at him
  · let U : CStarMatrix (Fin 2) (Fin 2) ℂ := stdBasis 0 0 + Complex.I • stdBasis 1 1
    let φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
      (krausMap (fun _ : Unit ↦ star U)).toLinearMap
    have hstarU : star U = stdBasis 0 0 + (-Complex.I) • stdBasis 1 1 := by
      simp [U, star_add, star_smul]
    have hU₁ : star U * U = 1 := by
      rw [hstarU]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, CStarMatrix.add_mul, CStarMatrix.mul_add, stdBasis_mul, stdBasis_apply]
    have hU₂ : U * star U = 1 := by
      rw [hstarU]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, CStarMatrix.add_mul, CStarMatrix.mul_add, stdBasis_mul, stdBasis_apply]
    have hφ_apply : ∀ X, φ X = U * X * star U := fun X ↦ by
      rw [show φ X = (krausMap (fun _ : Unit ↦ star U)) X from rfl, krausMap_apply]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
      rw [show (star U).conjTranspose = U by
        ext i j; simp [CStarMatrix.conjTranspose_apply, CStarMatrix.star_apply]]
    have hφ_cp : IsCompletelyPositive φ := by
      rw [isCompletelyPositive_def]; exact ⟨krausMap (fun _ : Unit ↦ star U), rfl⟩
    have hφ_hp : IsHermiticityPreserving φ := by
      rw [isHermiticityPreserving_iff]; intro a
      rw [hφ_apply, hφ_apply, star_mul, star_mul, star_star, mul_assoc]
    have hφ10 : φ (stdBasis 1 0) = Complex.I • stdBasis 1 0 := by
      rw [hφ_apply, hstarU]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, CStarMatrix.add_mul, CStarMatrix.mul_add, stdBasis_mul, stdBasis_apply]
    have hφ01 : φ (stdBasis 0 1) = (-Complex.I) • stdBasis 0 1 := by
      rw [hφ_apply, hstarU]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, CStarMatrix.add_mul, CStarMatrix.mul_add, stdBasis_mul, stdBasis_apply]
    refine ⟨U, φ, hU₁, hU₂, hφ_apply, hφ_cp, hφ_hp, fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have h11 := congrArg (fun M : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦
        M (1, 1) (0, 0)) heq
      simp only [jcMatrix_apply, partialStarLeft_apply, jamiolkowskiMatrix_apply, hφ10,
        CStarMatrix.smul_apply, stdBasis_apply, Fin.isValue, and_self, ↓reduceIte,
        smul_eq_mul, mul_one, Complex.star_def, Complex.conj_I] at h11
      exact absurd (congrArg Complex.im h11) (by norm_num)
    · have h11 := congrArg (fun M : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦
        M (1, 1) (0, 0)) heq
      simp only [jcMatrix_apply, partialStarLeft_apply, choiFlatMatrix_apply, hφ10, hφ01,
        CStarMatrix.smul_apply, stdBasis_apply, Fin.isValue, and_self, ↓reduceIte,
        smul_eq_mul, mul_one] at h11
      exact absurd (congrArg Complex.im h11) (by norm_num)

end Papers.arxiv_2211_16533
