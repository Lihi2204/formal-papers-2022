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

public import PaperLib.Analysis.CStarAlgebra.ConjOpposite
public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.Analysis.VonNeumannAlgebra.JordanStarHom
public import PaperLib.InformationTheory.QuantumChannel.Channel
public import Mathlib.Algebra.Symmetrized
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Definitions and Algebraic Background for Variations on the Choi–Jamiołkowski Isomorphism

This module formalizes the foundational definitions and algebraic identities from Sections 1 and 2.1
of Frembs and Cavalcanti (`arXiv:2211.16533v1`), on finite-dimensional complex matrix algebras
`CStarMatrix n n ℂ`:
- the Hilbert–Schmidt inner product `(a, b) = tr(b* a)` and its Jordan and conjugate-opposite
  identities (`hsInner`, `hsInner_eq_half_trace_anticomm`, `hsInnerConjOp_conjOp`);
- the Jordan product `a ∘ b = ½{a, b}`, skew product `a ⋆ b = (i/2)[a, b]`, opposite associative
  products `·₊` and `·₋`, order derivations, and unitary time evolution (`jordanMul`, `skewMul`,
  `assocPosMul`, `assocNegMul`, `orderDeriv`, `timeEvolution`);
- the Jamiołkowski isomorphism `J` and Choi isomorphism `C`, together with Hermiticity-preserving,
  positive, positive-on-pure-tensors (POPT), completely positive, and decomposable map predicates
  (reusing canonical `QuantumInformation.IsTracePreserving`).

## Main declarations

* `hsInner`, `hsInner_stdBasis`, `eq_sum_hsInner_stdBasis`, `hsInner_eq_half_trace_anticomm`,
  `hsInnerConjOp_conjOp`: Hilbert–Schmidt inner product on `CStarMatrix n n ℂ` and
  `StarAlgCat.ConjOp`.
* `jordanMul`, `lieBracket`, `skewMul`, `assocPosMul`, `assocNegMul`, `orderDeriv`,
  `timeEvolution`, `hasDerivAt_timeEvolution_zero`: Jordan vs associative product decomposition,
  complex structure / order derivation, and unitary time orientation.
* `jamiolkowskiMatrix`, `invJamiolkowski`, `jamiolkowskiEquiv`, `choiFlatMatrix`, `invChoiFlat`,
  `choiFlatEquiv`: the Jamiołkowski and Choi linear equivalences.
* `IsHermiticityPreserving`, `IsPositiveMap`, `IsPositiveOnPureTensors`,
  `IsCompletelyPositive`, `IsDecomposable`: operator-map properties (alongside
  `QuantumInformation.IsTracePreserving`).

## Source correspondence

* `main.tex`:
  * : `jamiolkowskiMatrix`, `invJamiolkowski`, `jamiolkowskiEquiv`.
  * : `choiFlatMatrix`, `invChoiFlat`, `choiFlatEquiv`.
  * , :
    `jordanMul`, `lieBracket`, `assocPosMul`, `assocNegMul`.
  * , ,
    : `timeEvolution`, `hasDerivAt_timeEvolution_zero`,
    `skewMul`, `orderDeriv`.
  * , ,
    : `hsInner`, `hsInner_eq_half_trace_anticomm`,
    `hsInnerConjOp`, `hsInnerConjOp_conjOp`.

## Formalization Notes

* Equation `(5)` (, `main.tex:265`) prints
  `ab = ½{a, b} - ½[a, b]`, which equals `ba` rather than `ab` (whereas Equation `(6)` at
  `main.tex:273` gives the correct signs `a ·₊ b = ½{a, b} + ½[a, b] = ab` and
  `a ·₋ b = ½{a, b} - ½[a, b] = ba`).
* Equation `(7)` (, `main.tex:282`) prints
  `Ψ(t, a)(b) = e^{ita} b e^{-ta}`, omitting the imaginary unit `i` in the second exponent.
-/

public section

open scoped CStarAlgebra ComplexOrder Kronecker
open CStarMatrix StarAlgCat StarAlgCat.ConjOp

namespace Papers.arxiv_2211_16533

/-! ### Hilbert–Schmidt inner product and Jordan / conjugate-opposite restrictions -/

section HilbertSchmidt

variable {n : Type*} [Fintype n]

/-- The Hilbert–Schmidt inner product `(a, b) = tr(b* a)` on `CStarMatrix n n ℂ`, linear in `a`
and conjugate-linear in `b`. -/
noncomputable def hsInner (a b : CStarMatrix n n ℂ) : ℂ :=
  Matrix.trace (ofMatrix.symm (star b * a))

/-- Definitional formula for `hsInner`. -/
theorem hsInner_def (a b : CStarMatrix n n ℂ) :
    hsInner a b = Matrix.trace (ofMatrix.symm (star b * a)) := by
  rfl

/-- Entrywise expansion of the Hilbert–Schmidt inner product `hsInner a b`. -/
theorem hsInner_apply (a b : CStarMatrix n n ℂ) :
    hsInner a b = ∑ i : n, ∑ j : n, star (b j i) * a j i := by
  rw [hsInner_def, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (star b * a) i i = ∑ j : n, star (b j i) * a j i
  rw [CStarMatrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [CStarMatrix.star_apply]

/-- Additivity of `hsInner` in the first argument. -/
@[simp]
theorem hsInner_add_left (a₁ a₂ b : CStarMatrix n n ℂ) :
    hsInner (a₁ + a₂) b = hsInner a₁ b + hsInner a₂ b := by
  simp only [hsInner_apply, CStarMatrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Additivity of `hsInner` in the second argument. -/
@[simp]
theorem hsInner_add_right (a b₁ b₂ : CStarMatrix n n ℂ) :
    hsInner a (b₁ + b₂) = hsInner a b₁ + hsInner a b₂ := by
  simp only [hsInner_apply, CStarMatrix.add_apply, star_add, add_mul, Finset.sum_add_distrib]

/-- Complex linearity of `hsInner` in the first argument. -/
@[simp]
theorem hsInner_smul_left (c : ℂ) (a b : CStarMatrix n n ℂ) :
    hsInner (c • a) b = c * hsInner a b := by
  simp only [hsInner_apply, CStarMatrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Conjugate linearity of `hsInner` in the second argument. -/
@[simp]
theorem hsInner_smul_right (c : ℂ) (a b : CStarMatrix n n ℂ) :
    hsInner a (c • b) = star c * hsInner a b := by
  simp only [hsInner_apply, CStarMatrix.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Conjugate symmetry `(b, a) = conj (a, b)` of the Hilbert–Schmidt inner product. -/
theorem hsInner_conj_symm (a b : CStarMatrix n n ℂ) :
    hsInner b a = star (hsInner a b) := by
  simp only [hsInner_apply, star_sum, star_mul, star_star]

/-- Diagonal evaluation `(a, a) = ∑_{i, j} normSq(a j i)`. -/
theorem hsInner_self_eq_sum_normSq (a : CStarMatrix n n ℂ) :
    hsInner a a = ∑ i : n, ∑ j : n, (Complex.normSq (a j i) : ℂ) := by
  rw [hsInner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Real part of `(a, a)` equals `∑_{i, j} normSq(a j i)`. -/
theorem hsInner_self_re (a : CStarMatrix n n ℂ) :
    (hsInner a a).re = ∑ i : n, ∑ j : n, Complex.normSq (a j i) := by
  rw [hsInner_self_eq_sum_normSq]
  simp only [Complex.re_sum, Complex.ofReal_re]

/-- Positivity of the real part of `(a, a)`. -/
theorem hsInner_self_re_nonneg (a : CStarMatrix n n ℂ) : 0 ≤ (hsInner a a).re := by
  rw [hsInner_self_re]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _

/-- Zero imaginary part of `(a, a)`. -/
@[simp]
theorem hsInner_self_im_eq_zero (a : CStarMatrix n n ℂ) : (hsInner a a).im = 0 := by
  rw [hsInner_self_eq_sum_normSq]
  simp only [Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]

/-- Non-degeneracy of the Hilbert–Schmidt inner product: `(a, a) = 0 ↔ a = 0`. -/
@[simp]
theorem hsInner_self_eq_zero_iff (a : CStarMatrix n n ℂ) : hsInner a a = 0 ↔ a = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ha ↦ ?_⟩
  · have hre : (hsInner a a).re = 0 := by rw [h0, Complex.zero_re]
    rw [hsInner_self_re] at hre
    have hrow : ∀ i ∈ (Finset.univ : Finset n), ∑ j : n, Complex.normSq (a j i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _).mp hre
    ext j i
    have hentry : Complex.normSq (a j i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Complex.normSq_nonneg _).mp
        (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hentry
  · subst ha
    simp [hsInner_apply]

/-- Orthonormality of the standard matrix units `stdBasis i j` under `hsInner`. -/
@[simp]
theorem hsInner_stdBasis [DecidableEq n] (i j k l : n) :
    hsInner (stdBasis i j) (stdBasis k l) = if i = k ∧ j = l then 1 else 0 := by
  rw [hsInner_apply]
  by_cases hik : i = k
  · subst hik
    by_cases hjl : j = l
    · subst hjl
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · simp [stdBasis_apply]
        · intro r _ hr; simp [stdBasis_apply, Ne.symm hr]
      · intro s _ hs
        exact Finset.sum_eq_zero fun r _ ↦ by simp [stdBasis_apply, Ne.symm hs]
    · simp only [true_and, hjl, ↓reduceIte]
      exact Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun r _ ↦ by
        by_cases hs : j = s
        · subst hs; simp [stdBasis_apply, Ne.symm hjl]
        · simp [stdBasis_apply, hs]
  · simp only [hik, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun r _ ↦ by
      by_cases hr : i = r
      · subst hr; simp [stdBasis_apply, Ne.symm hik]
      · simp [stdBasis_apply, hr]

/-- Expansion of any matrix `a` in the Hilbert–Schmidt orthonormal basis `stdBasis i j`. -/
theorem eq_sum_hsInner_stdBasis [DecidableEq n] (a : CStarMatrix n n ℂ) :
    a = ∑ i : n, ∑ j : n, hsInner a (stdBasis i j) • stdBasis i j := by
  conv_lhs => rw [matrix_eq_sum_stdBasis a]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [hsInner_apply]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [stdBasis_apply]
    · intro r _ hr; simp [stdBasis_apply, Ne.symm hr]
  · intro s _ hs
    exact Finset.sum_eq_zero fun r _ ↦ by simp [stdBasis_apply, Ne.symm hs]

/-- Jordan-algebra identity `(a, b) = ½ tr({b*, a})`. -/
theorem hsInner_eq_half_trace_anticomm (a b : CStarMatrix n n ℂ) :
    hsInner a b = (1 / 2 : ℂ) * Matrix.trace (ofMatrix.symm (star b * a + a * star b)) := by
  have hadd : ofMatrix.symm (star b * a + a * star b) =
      ofMatrix.symm (star b * a) + ofMatrix.symm (a * star b) := rfl
  have hmul₁ : ofMatrix.symm (star b * a) = ofMatrix.symm (star b) * ofMatrix.symm a := rfl
  have hmul₂ : ofMatrix.symm (a * star b) = ofMatrix.symm a * ofMatrix.symm (star b) := rfl
  rw [hsInner_def, hadd, Matrix.trace_add, hmul₁, hmul₂,
    Matrix.trace_mul_comm (ofMatrix.symm a) (ofMatrix.symm (star b))]
  ring

/-- Induced Hilbert–Schmidt inner product on the conjugate-opposite algebra
`StarAlgCat.ConjOp ℂ (CStarMatrix n n ℂ)`. -/
noncomputable def hsInnerConjOp (x y : ConjOp ℂ (CStarMatrix n n ℂ)) : ℂ :=
  Matrix.trace (ofMatrix.symm (y.unconjOp * star x.unconjOp))

/-- Definitional formula for `hsInnerConjOp`. -/
theorem hsInnerConjOp_def (x y : ConjOp ℂ (CStarMatrix n n ℂ)) :
    hsInnerConjOp x y = Matrix.trace (ofMatrix.symm (y.unconjOp * star x.unconjOp)) := by
  rfl

/-- Evaluating `hsInnerConjOp` on `conjOp a` and `conjOp b` yields `star (hsInner a b)`. -/
@[simp]
theorem hsInnerConjOp_conjOp (a b : CStarMatrix n n ℂ) :
    hsInnerConjOp (conjOp a) (conjOp b) = star (hsInner a b) := by
  have htr : Matrix.trace (ofMatrix.symm (b * star a)) =
      Matrix.trace (ofMatrix.symm (star a * b)) :=
    Matrix.trace_mul_comm (ofMatrix.symm b) (ofMatrix.symm (star a))
  rw [hsInnerConjOp, unconjOp_conjOp, unconjOp_conjOp, htr, ← hsInner_def, hsInner_conj_symm]

end HilbertSchmidt

/-! ### Jordan algebra, complex structure, and unitary time orientation -/

section JordanAndTime

variable {n : Type*} [Fintype n]

/-- Jordan product `a ∘ b = ½(ab + ba)` on `CStarMatrix n n ℂ`. -/
noncomputable def jordanMul (a b : CStarMatrix n n ℂ) : CStarMatrix n n ℂ :=
  (1 / 2 : ℂ) • (a * b + b * a)

/-- Definitional formula for `jordanMul`. -/
theorem jordanMul_def (a b : CStarMatrix n n ℂ) :
    jordanMul a b = (1 / 2 : ℂ) • (a * b + b * a) := by
  rfl

/-- Commutator `[a, b] = ab - ba` on `CStarMatrix n n ℂ`. -/
noncomputable def lieBracket (a b : CStarMatrix n n ℂ) : CStarMatrix n n ℂ :=
  a * b - b * a

/-- Definitional formula for `lieBracket`. -/
theorem lieBracket_def (a b : CStarMatrix n n ℂ) :
    lieBracket a b = a * b - b * a := by
  rfl

/-- Skew product `a ⋆ b = (i/2)[a, b]` on `CStarMatrix n n ℂ`. -/
noncomputable def skewMul (a b : CStarMatrix n n ℂ) : CStarMatrix n n ℂ :=
  (Complex.I / 2) • (a * b - b * a)

/-- Definitional formula for `skewMul`. -/
theorem skewMul_def (a b : CStarMatrix n n ℂ) :
    skewMul a b = (Complex.I / 2) • (a * b - b * a) := by
  rfl

/-- Forward associative product `a ·₊ b = a ∘ b + ½[a, b]`. -/
noncomputable def assocPosMul (a b : CStarMatrix n n ℂ) : CStarMatrix n n ℂ :=
  jordanMul a b + (1 / 2 : ℂ) • lieBracket a b

/-- Definitional formula for `assocPosMul`. -/
theorem assocPosMul_def (a b : CStarMatrix n n ℂ) :
    assocPosMul a b = jordanMul a b + (1 / 2 : ℂ) • lieBracket a b := by
  rfl

/-- Opposite associative product `a ·₋ b = a ∘ b - ½[a, b]`. -/
noncomputable def assocNegMul (a b : CStarMatrix n n ℂ) : CStarMatrix n n ℂ :=
  jordanMul a b - (1 / 2 : ℂ) • lieBracket a b

/-- Definitional formula for `assocNegMul`. -/
theorem assocNegMul_def (a b : CStarMatrix n n ℂ) :
    assocNegMul a b = jordanMul a b - (1 / 2 : ℂ) • lieBracket a b := by
  rfl

/-- Forward associative product identity `a ·₊ b = a * b`. -/
@[simp]
theorem assocPosMul_eq_mul (a b : CStarMatrix n n ℂ) : assocPosMul a b = a * b := by
  ext i j
  change (1 / 2 : ℂ) * ((a * b) i j + (b * a) i j) +
      (1 / 2 : ℂ) * ((a * b) i j - (b * a) i j) = (a * b) i j
  ring

/-- Opposite associative product identity `a ·₋ b = b * a`. -/
@[simp]
theorem assocNegMul_eq_mul_rev (a b : CStarMatrix n n ℂ) : assocNegMul a b = b * a := by
  ext i j
  change (1 / 2 : ℂ) * ((a * b) i j + (b * a) i j) -
      (1 / 2 : ℂ) * ((a * b) i j - (b * a) i j) = (b * a) i j
  ring

/-- Local `Invertible (2 : CStarMatrix n n ℂ)` instance for `SymAlg` Jordan multiplication. -/
noncomputable local instance instInvertibleTwoCStarMatrix [DecidableEq n] :
    Invertible (2 : CStarMatrix n n ℂ) where
  invOf := (1 / 2 : ℂ) • (1 : CStarMatrix n n ℂ)
  invOf_mul_self := by
    have h2 : (2 : CStarMatrix n n ℂ) = (2 : ℂ) • (1 : CStarMatrix n n ℂ) := by
      rw [show (2 : CStarMatrix n n ℂ) = 1 + 1 from one_add_one_eq_two.symm,
        show (2 : ℂ) = 1 + 1 from one_add_one_eq_two.symm, add_smul, one_smul]
    rw [h2, CStarMatrix.smul_mul, CStarMatrix.mul_smul, one_mul, smul_smul]
    norm_num
  mul_invOf_self := by
    have h2 : (2 : CStarMatrix n n ℂ) = (2 : ℂ) • (1 : CStarMatrix n n ℂ) := by
      rw [show (2 : CStarMatrix n n ℂ) = 1 + 1 from one_add_one_eq_two.symm,
        show (2 : ℂ) = 1 + 1 from one_add_one_eq_two.symm, add_smul, one_smul]
    rw [h2, CStarMatrix.smul_mul, CStarMatrix.mul_smul, one_mul, smul_smul]
    norm_num

/-- The Jordan product `jordanMul` coincides with multiplication in Mathlib's `SymAlg`. -/
theorem symAlg_unsym_mul_eq_jordanMul [DecidableEq n] (a b : CStarMatrix n n ℂ) :
    SymAlg.unsym (SymAlg.sym a * SymAlg.sym b) = jordanMul a b := by
  rw [SymAlg.unsym_mul, SymAlg.unsym_sym, SymAlg.unsym_sym, jordanMul]
  change ((1 / 2 : ℂ) • (1 : CStarMatrix n n ℂ)) * (a * b + b * a) =
    (1 / 2 : ℂ) • (a * b + b * a)
  rw [CStarMatrix.smul_mul, one_mul]

/-- Self-adjoint elements are closed under the Jordan product `jordanMul`. -/
theorem isSelfAdjoint_jordanMul {a b : CStarMatrix n n ℂ}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) : IsSelfAdjoint (jordanMul a b) := by
  rw [IsSelfAdjoint, jordanMul, star_smul, star_add, star_mul, star_mul, ha.star_eq, hb.star_eq,
    add_comm (b * a)]
  congr 1
  norm_num

/-- Self-adjoint elements are closed under the skew product `skewMul`. -/
theorem isSelfAdjoint_skewMul {a b : CStarMatrix n n ℂ}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) : IsSelfAdjoint (skewMul a b) := by
  rw [IsSelfAdjoint, skewMul, star_smul, star_sub, star_mul, star_mul, ha.star_eq, hb.star_eq]
  have hstarI : star (Complex.I / 2) = -(Complex.I / 2) := by
    simp [div_eq_mul_inv]
  rw [hstarI, neg_smul, ← smul_neg, neg_sub]

/-- Order-derivation complex structure `δ_a(b) = a ∘ b - i (a ⋆ b)`. -/
noncomputable def orderDeriv (a b : CStarMatrix n n ℂ) : CStarMatrix n n ℂ :=
  jordanMul a b - Complex.I • skewMul a b

/-- Definitional formula for `orderDeriv`. -/
theorem orderDeriv_def (a b : CStarMatrix n n ℂ) :
    orderDeriv a b = jordanMul a b - Complex.I • skewMul a b := by
  rfl

/-- The complex-structure order derivation `orderDeriv a b` agrees with `a * b`. -/
@[simp]
theorem orderDeriv_eq_mul (a b : CStarMatrix n n ℂ) : orderDeriv a b = a * b := by
  ext i j
  change (1 / 2 : ℂ) * ((a * b) i j + (b * a) i j) -
      Complex.I * ((Complex.I / 2) * ((a * b) i j - (b * a) i j)) = (a * b) i j
  have hI : Complex.I * (Complex.I / 2) = -(1 / 2 : ℂ) := by
    calc
      Complex.I * (Complex.I / 2) = (Complex.I * Complex.I) / 2 := by ring
      _ = (-1) / 2 := by rw [Complex.I_mul_I]
      _ = -(1 / 2 : ℂ) := by ring
  rw [← mul_assoc Complex.I (Complex.I / 2), hI]
  ring

/-- Unitary time evolution `Ψ(t, a)(b) = exp(i t a) * b * exp(-i t a)`. -/
noncomputable def timeEvolution [DecidableEq n] (t : ℝ) (a b : CStarMatrix n n ℂ) :
    CStarMatrix n n ℂ :=
  NormedSpace.exp (t • (Complex.I • a)) * b * NormedSpace.exp (t • -(Complex.I • a))

/-- Definitional formula for `timeEvolution`. -/
theorem timeEvolution_def [DecidableEq n] (t : ℝ) (a b : CStarMatrix n n ℂ) :
    timeEvolution t a b =
      NormedSpace.exp (t • (Complex.I • a)) * b * NormedSpace.exp (t • -(Complex.I • a)) := by
  rfl

/-- Infinitesimal generator of unitary time evolution at `t = 0`:
`(d/dt)|_{t=0} Ψ(t, a)(b) = i [a, b]`. -/
theorem hasDerivAt_timeEvolution_zero [DecidableEq n] (a b : CStarMatrix n n ℂ) :
    HasDerivAt (fun t : ℝ ↦ timeEvolution t a b) (Complex.I • lieBracket a b) 0 := by
  have h := TauCeti.hasDerivAt_exp_mul_const_mul_exp_neg (Complex.I • a) b
  have hval : (Complex.I • a) * b - b * (Complex.I • a) = Complex.I • lieBracket a b := by
    rw [lieBracket, smul_sub, CStarMatrix.smul_mul, CStarMatrix.mul_smul]
  rw [hval] at h
  exact h

end JordanAndTime

/-! ### Jamiołkowski and Choi linear equivalences -/

section JamiolkowskiAndChoi

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Jamiołkowski operator `J(φ) = ∑_{i,j} E_{ji} ⊗ φ(E_{ij})` in `CStarMatrix (n × m) (n × m) ℂ`. -/
noncomputable def jamiolkowskiMatrix (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    CStarMatrix (n × m) (n × m) ℂ :=
  blockNonUnitalStarAlgEquiv (ofMatrix fun i j ↦ φ (stdBasis j i))

/-- Entrywise evaluation of `jamiolkowskiMatrix φ` at `((i, α), (j, β))`. -/
@[simp, grind =]
theorem jamiolkowskiMatrix_apply (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (i j : n) (α β : m) :
    jamiolkowskiMatrix φ (i, α) (j, β) = φ (stdBasis j i) α β := by
  rfl

/-- Linearity of `jamiolkowskiMatrix` under addition. -/
@[simp]
theorem jamiolkowskiMatrix_add (φ ψ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    jamiolkowskiMatrix (φ + ψ) = jamiolkowskiMatrix φ + jamiolkowskiMatrix ψ := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp

/-- Linearity of `jamiolkowskiMatrix` under scalar multiplication. -/
@[simp]
theorem jamiolkowskiMatrix_smul (c : ℂ) (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    jamiolkowskiMatrix (c • φ) = c • jamiolkowskiMatrix φ := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp

/-- Flattened Choi matrix `C(φ) = ∑_{i,j} E_{ij} ⊗ φ(E_{ij})` in `CStarMatrix (n × m) (n × m) ℂ`. -/
noncomputable def choiFlatMatrix (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    CStarMatrix (n × m) (n × m) ℂ :=
  blockNonUnitalStarAlgEquiv (choiMatrix φ)

/-- Entrywise evaluation of `choiFlatMatrix φ` at `((i, α), (j, β))`. -/
@[simp, grind =]
theorem choiFlatMatrix_apply (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (i j : n) (α β : m) :
    choiFlatMatrix φ (i, α) (j, β) = φ (stdBasis i j) α β := by
  rfl

/-- Relation `C(φ) = J(φ ∘ T)` between the Choi and Jamiołkowski matrices. -/
theorem choiFlatMatrix_eq_jamiolkowskiMatrix_comp_transpose
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    choiFlatMatrix φ = jamiolkowskiMatrix (φ ∘ₗ transposeLinearMap n) := by
  ext ⟨i, α⟩ ⟨j, β⟩
  have htr : (stdBasis j i).transpose = stdBasis i j := by
    ext k l; simp [stdBasis_apply, and_comm]
  simp [choiFlatMatrix_apply, jamiolkowskiMatrix_apply, htr]

end JamiolkowskiAndChoi

section InverseEquivs

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Inverse Jamiołkowski map `J⁻¹(ρ)(a) = tr_A[ρ (a ⊗ 1_B)]`. -/
noncomputable def invJamiolkowski (ρ : CStarMatrix (n × m) (n × m) ℂ) :
    CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ where
  toFun a := ofMatrix (Matrix.partialTraceLeft (ofMatrix.symm ρ * (ofMatrix.symm a ⊗ₖ 1)))
  map_add' a b := by
    apply ofMatrix.symm.injective
    simp only [Equiv.symm_apply_apply]
    have hkr : (ofMatrix.symm (a + b) ⊗ₖ (1 : Matrix m m ℂ)) =
        (ofMatrix.symm a ⊗ₖ 1) + (ofMatrix.symm b ⊗ₖ 1) := by
      ext ⟨i, α⟩ ⟨j, β⟩
      change (a i j + b i j) * (1 : Matrix m m ℂ) α β =
        a i j * (1 : Matrix m m ℂ) α β + b i j * (1 : Matrix m m ℂ) α β
      ring
    rw [hkr, mul_add, Matrix.partialTraceLeft_add]
    rfl
  map_smul' c a := by
    apply ofMatrix.symm.injective
    simp only [Equiv.symm_apply_apply, RingHom.id_apply]
    have hkr : (ofMatrix.symm (c • a) ⊗ₖ (1 : Matrix m m ℂ)) =
        c • (ofMatrix.symm a ⊗ₖ (1 : Matrix m m ℂ)) := by
      ext ⟨i, α⟩ ⟨j, β⟩
      change (c * a i j) * (1 : Matrix m m ℂ) α β = c * (a i j * (1 : Matrix m m ℂ) α β)
      ring
    rw [hkr, Matrix.mul_smul, Matrix.partialTraceLeft_smul]
    rfl

/-- Evaluation of `invJamiolkowski ρ a`. -/
@[simp, grind =]
theorem invJamiolkowski_apply (ρ : CStarMatrix (n × m) (n × m) ℂ) (a : CStarMatrix n n ℂ) :
    invJamiolkowski ρ a =
      ofMatrix (Matrix.partialTraceLeft (ofMatrix.symm ρ * (ofMatrix.symm a ⊗ₖ 1))) := by
  rfl

/-- Left inverse cancellation `invJamiolkowski (jamiolkowskiMatrix φ) = φ`. -/
@[simp]
theorem invJamiolkowski_jamiolkowskiMatrix [DecidableEq n]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    invJamiolkowski (jamiolkowskiMatrix φ) = φ := by
  ext a α β
  simp only [invJamiolkowski_apply, ofMatrix_apply, Matrix.partialTraceLeft_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, ofMatrix_symm_apply, jamiolkowskiMatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  have hsum : (∑ k : n, ∑ j : n, ∑ δ : m,
      (if δ = β then φ (stdBasis j k) α δ * a j k else 0)) =
      ∑ j : n, ∑ k : n, a j k * φ (stdBasis j k) α β := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single β]
    · simp [mul_comm]
    · intro δ _ hδ; simp [hδ]
    · intro hβ; exact False.elim (hβ (Finset.mem_univ β))
  rw [hsum]
  conv_rhs => rw [matrix_eq_sum_stdBasis a]
  simp [map_sum, map_smul, CStarMatrix.sum_apply]

/-- Right inverse cancellation `jamiolkowskiMatrix (invJamiolkowski ρ) = ρ`. -/
@[simp]
theorem jamiolkowskiMatrix_invJamiolkowski [DecidableEq n]
    (ρ : CStarMatrix (n × m) (n × m) ℂ) :
    jamiolkowskiMatrix (invJamiolkowski ρ) = ρ := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [jamiolkowskiMatrix_apply, invJamiolkowski_apply, ofMatrix_apply,
    Matrix.partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type, ofMatrix_symm_apply,
    Matrix.kroneckerMap_apply, stdBasis_def, Matrix.single_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single β]
      · simp
      · intro δ _ hδ; simp [hδ]
      · intro hβ; exact False.elim (hβ (Finset.mem_univ β))
    · intro r _ hr
      exact Finset.sum_eq_zero fun δ _ ↦ by simp [Ne.symm hr]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro k _ hk
    exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun δ _ ↦ by simp [Ne.symm hk]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- The Jamiołkowski linear isomorphism
`J : (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) ≃ₗ[ℂ] CStarMatrix (n × m) (n × m) ℂ`. -/
noncomputable def jamiolkowskiEquiv [DecidableEq n] :
    (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) ≃ₗ[ℂ] CStarMatrix (n × m) (n × m) ℂ where
  toFun := jamiolkowskiMatrix
  invFun := invJamiolkowski
  left_inv := invJamiolkowski_jamiolkowskiMatrix
  right_inv := jamiolkowskiMatrix_invJamiolkowski
  map_add' := jamiolkowskiMatrix_add
  map_smul' := jamiolkowskiMatrix_smul

/-- Forward evaluation of `jamiolkowskiEquiv`. -/
@[simp, grind =]
theorem jamiolkowskiEquiv_apply [DecidableEq n]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    jamiolkowskiEquiv φ = jamiolkowskiMatrix φ := by
  rfl

/-- Inverse evaluation of `jamiolkowskiEquiv`. -/
@[simp, grind =]
theorem jamiolkowskiEquiv_symm_apply [DecidableEq n]
    (ρ : CStarMatrix (n × m) (n × m) ℂ) :
    jamiolkowskiEquiv.symm ρ = invJamiolkowski ρ := by
  rfl

/-- Inverse Choi map `C⁻¹(ρ)(a) = tr_A[ρ (aᵀ ⊗ 1_B)]`. -/
noncomputable def invChoiFlat (ρ : CStarMatrix (n × m) (n × m) ℂ) :
    CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ :=
  invJamiolkowski ρ ∘ₗ transposeLinearMap n

/-- Evaluation of `invChoiFlat ρ a`. -/
@[simp, grind =]
theorem invChoiFlat_apply (ρ : CStarMatrix (n × m) (n × m) ℂ) (a : CStarMatrix n n ℂ) :
    invChoiFlat ρ a =
      ofMatrix (Matrix.partialTraceLeft (ofMatrix.symm ρ * (ofMatrix.symm a.transpose ⊗ₖ 1))) := by
  rfl

/-- Left inverse cancellation `invChoiFlat (choiFlatMatrix φ) = φ`. -/
@[simp]
theorem invChoiFlat_choiFlatMatrix [DecidableEq n]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    invChoiFlat (choiFlatMatrix φ) = φ := by
  rw [choiFlatMatrix_eq_jamiolkowskiMatrix_comp_transpose, invChoiFlat,
    invJamiolkowski_jamiolkowskiMatrix]
  ext a α β
  simp

/-- Right inverse cancellation `choiFlatMatrix (invChoiFlat ρ) = ρ`. -/
@[simp]
theorem choiFlatMatrix_invChoiFlat [DecidableEq n] (ρ : CStarMatrix (n × m) (n × m) ℂ) :
    choiFlatMatrix (invChoiFlat ρ) = ρ := by
  rw [choiFlatMatrix_eq_jamiolkowskiMatrix_comp_transpose, invChoiFlat]
  have hcomp : (invJamiolkowski ρ ∘ₗ transposeLinearMap n) ∘ₗ transposeLinearMap n =
      invJamiolkowski ρ := by
    ext a α β; simp
  rw [hcomp, jamiolkowskiMatrix_invJamiolkowski]

/-- The Choi linear isomorphism
`C : (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) ≃ₗ[ℂ] CStarMatrix (n × m) (n × m) ℂ`. -/
noncomputable def choiFlatEquiv [DecidableEq n] :
    (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) ≃ₗ[ℂ] CStarMatrix (n × m) (n × m) ℂ where
  toFun := choiFlatMatrix
  invFun := invChoiFlat
  left_inv := invChoiFlat_choiFlatMatrix
  right_inv := choiFlatMatrix_invChoiFlat
  map_add' φ ψ := by ext ⟨i, α⟩ ⟨j, β⟩; simp
  map_smul' c φ := by ext ⟨i, α⟩ ⟨j, β⟩; simp

/-- Forward evaluation of `choiFlatEquiv`. -/
@[simp, grind =]
theorem choiFlatEquiv_apply [DecidableEq n]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    choiFlatEquiv φ = choiFlatMatrix φ := by
  rfl

/-- Inverse evaluation of `choiFlatEquiv`. -/
@[simp, grind =]
theorem choiFlatEquiv_symm_apply [DecidableEq n]
    (ρ : CStarMatrix (n × m) (n × m) ℂ) :
    choiFlatEquiv.symm ρ = invChoiFlat ρ := by
  rfl

end InverseEquivs

/-! ### Map properties: Hermiticity, positivity, POPT, complete positivity, decomposability -/

section MapPredicates

/-- A linear map `φ : M_n(ℂ) → M_m(ℂ)` is Hermiticity-preserving (`* ∘ φ = φ ∘ *`). -/
def IsHermiticityPreserving {n m : Type*}
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) : Prop :=
  ∀ a : CStarMatrix n n ℂ, φ (star a) = star (φ a)

/-- Definitional unfolding of `IsHermiticityPreserving`. -/
theorem isHermiticityPreserving_def {n m : Type*}
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsHermiticityPreserving φ = (∀ a : CStarMatrix n n ℂ, φ (star a) = star (φ a)) := by
  rfl

/-- Equivalence characterization of `IsHermiticityPreserving`. -/
@[simp, grind =]
theorem isHermiticityPreserving_iff {n m : Type*}
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsHermiticityPreserving φ ↔ ∀ a : CStarMatrix n n ℂ, φ (star a) = star (φ a) := Iff.rfl

/-- A linear map `φ : M_n(ℂ) → M_m(ℂ)` is positive if it maps positive elements to positive
elements. -/
def IsPositiveMap {n m : Type*} [Fintype n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) : Prop :=
  ∀ a : CStarMatrix n n ℂ, 0 ≤ a → 0 ≤ φ a

/-- Definitional unfolding of `IsPositiveMap`. -/
theorem isPositiveMap_def {n m : Type*} [Fintype n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsPositiveMap φ = (∀ a : CStarMatrix n n ℂ, 0 ≤ a → 0 ≤ φ a) := by
  rfl

/-- Equivalence characterization of `IsPositiveMap`. -/
@[simp, grind =]
theorem isPositiveMap_iff {n m : Type*} [Fintype n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsPositiveMap φ ↔ ∀ a : CStarMatrix n n ℂ, 0 ≤ a → 0 ≤ φ a := Iff.rfl

/-- An operator `ρ ∈ M_{n × m}(ℂ)` is positive on pure tensors (POPT / block positive) if
`tr(ρ (a ⊗ b)) ≥ 0` for all `a ≥ 0` and `b ≥ 0`. -/
def IsPositiveOnPureTensors {n m : Type*} [Fintype n] [Fintype m]
    (ρ : CStarMatrix (n × m) (n × m) ℂ) : Prop :=
  ∀ (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ),
    0 ≤ a → 0 ≤ b →
      0 ≤ Matrix.trace (ofMatrix.symm ρ * (ofMatrix.symm a ⊗ₖ ofMatrix.symm b))

/-- Definitional unfolding of `IsPositiveOnPureTensors`. -/
theorem isPositiveOnPureTensors_def {n m : Type*} [Fintype n] [Fintype m]
    (ρ : CStarMatrix (n × m) (n × m) ℂ) :
    IsPositiveOnPureTensors ρ =
      (∀ (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ),
        0 ≤ a → 0 ≤ b →
          0 ≤ Matrix.trace (ofMatrix.symm ρ * (ofMatrix.symm a ⊗ₖ ofMatrix.symm b))) := by
  rfl

/-- Equivalence characterization of `IsPositiveOnPureTensors`. -/
@[simp, grind =]
theorem isPositiveOnPureTensors_iff {n m : Type*} [Fintype n] [Fintype m]
    (ρ : CStarMatrix (n × m) (n × m) ℂ) :
    IsPositiveOnPureTensors ρ ↔
      ∀ (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ),
        0 ≤ a → 0 ≤ b →
          0 ≤ Matrix.trace (ofMatrix.symm ρ * (ofMatrix.symm a ⊗ₖ ofMatrix.symm b)) := Iff.rfl

/-- A complex-linear map between $C^*$-algebras is completely positive if it lifts to a bundled
`CompletelyPositiveMap`. -/
def IsCompletelyPositive {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B]
    (φ : A →ₗ[ℂ] B) : Prop :=
  ∃ ψ : A →CP B, ψ.toLinearMap = φ

/-- Definitional unfolding of `IsCompletelyPositive`. -/
theorem isCompletelyPositive_def {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B]
    (φ : A →ₗ[ℂ] B) :
    IsCompletelyPositive φ = (∃ ψ : A →CP B, ψ.toLinearMap = φ) := by
  rfl

/-- Characterization of `IsCompletelyPositive` in terms of positivity on all matrix
amplifications `Fin k`. -/
theorem isCompletelyPositive_iff_forall_map_nonneg {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder A] [PartialOrder B] [StarOrderedRing A]
    [StarOrderedRing B] (φ : A →ₗ[ℂ] B) :
    IsCompletelyPositive φ ↔
      ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A), 0 ≤ M → 0 ≤ M.map φ :=
  ⟨fun ⟨ψ, hψ⟩ _ M hM ↦ hψ ▸ ψ.map_cstarMatrix_nonneg M hM,
    fun h ↦ ⟨{ toLinearMap := φ, map_cstarMatrix_nonneg' := h }, rfl⟩⟩

/-- A linear map `φ : M_n(ℂ) → M_m(ℂ)` is decomposable (Størmer 1982) if `φ(a) = V* Φ(a) V` for a
finite-dimensional space `ℂ^k`, a linear map `V : ℂ^m → ℂ^k`, and a Jordan `*`-homomorphism
`Φ : M_n(ℂ) → M_k(ℂ)`. -/
def IsDecomposable {n m : Type*} [Fintype n] [DecidableEq n]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) : Prop :=
  ∃ (k : ℕ) (V : CStarMatrix (Fin k) m ℂ)
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ),
    VonNeumannAlgebra.IsJordanStarHom Φ ∧
      ∀ a : CStarMatrix n n ℂ, φ a = V.conjTranspose * Φ a * V

/-- Definitional unfolding of `IsDecomposable`. -/
theorem isDecomposable_def {n m : Type*} [Fintype n] [DecidableEq n]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsDecomposable φ =
      (∃ (k : ℕ) (V : CStarMatrix (Fin k) m ℂ)
        (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ),
        VonNeumannAlgebra.IsJordanStarHom Φ ∧
          ∀ a : CStarMatrix n n ℂ, φ a = V.conjTranspose * Φ a * V) := by
  rfl

/-- Equivalence characterization of `IsDecomposable`. -/
@[simp, grind =]
theorem isDecomposable_iff {n m : Type*} [Fintype n] [DecidableEq n]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsDecomposable φ ↔
      ∃ (k : ℕ) (V : CStarMatrix (Fin k) m ℂ)
        (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ),
        VonNeumannAlgebra.IsJordanStarHom Φ ∧
          ∀ a : CStarMatrix n n ℂ, φ a = V.conjTranspose * Φ a * V := Iff.rfl

end MapPredicates

end Papers.arxiv_2211_16533
