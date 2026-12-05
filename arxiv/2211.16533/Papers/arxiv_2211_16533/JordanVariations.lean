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

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Jordan Algebras, Order Derivations, Decomposability, and Conjugate-Opposite Symmetries

This module formalizes Section 2 (`§2.1–2.3`) of Frembs and Cavalcanti (`arXiv:2211.16533v1`) on
`CStarMatrix n n ℂ` and general $C^*$-algebras under standard Lean axioms:
- `§2.1`: Jordan/Lie identities (`jordanMul_comm`, `jordanMul_jordanIdentity`,
  `lieBracket_antisymm`, `lieBracket_jacobi`), transpose/conjugate-opposite equivalences
  (`transposeMulOpEquiv`, `conjOpStarAlgEquivMulOp`), order derivations (`realOrderDeriv`,
  `realOrderDerivCLM`, `realOrderDeriv_decomp`), and unitary time evolution
  (`timeEvolutionStarAlgEquiv`, `timeEvolution_eq_exp_skewOrderDeriv`,
  `realOrderDeriv_exp_nonneg`).
- `§2.2`: complexification (`complexifySelfAdjoint`), Jordan de Pillis and Jamiołkowski theorems
  (`dePillis_jordan`, `jamiolkowski_jordan_pos`, `jamiolkowski_jordan_trace`), Størmer central
  splitting (`isDecomposable_iff_exists_cp_add_ccp`, `strict_inclusion_cp_ssubset_decomposable`),
  complete positivity under `star` (`completePositivity_under_star`), and Choi revisited
  (`choi_revisited_stdBasis`, `choi_revisited_unitaryBasis`, `choi_revisited_jcMatrix`).
- `§2.3`: left partial transpose (`partialTransposeLeft`), repaired `CJ` and `JC` pairings
  (`hsInner_jamiolkowskiMatrix_kronecker_noStar`, `hsInnerConjOp_jamiolkowskiMatrix`,
  `hsInnerDualLeft`, `hsInnerDualLeft_jcMatrix`, `eq_jcMatrix_of_forall_hsInnerDualLeft`), and
  four-fold `ConjOp` symmetry (`conjOpMap`, `starMap`, `isCompletelyPositive_conjOpMap_iff`,
  `isCompletelyPositive_starStarAlgEquiv_comp_iff`,
  `isCompletelyPositive_comp_starStarAlgEquiv_iff_symm_comp`,
  `isCompletelyPositive_conjOpMap_comp_symm_iff`).

## Source correspondence & errata
* `main.tex:263-562` (`thm: dePillis for Jordan algebras`,
  `thm: Jamiolkowski for Jordan algebras`, `lm: complete positivity under *`,
  `thm: Choi revisited`, `eq: CJI*`, `eq: CJ vs JC`, `eq: variations on the CJI*`).
* Errata (`main.tex:301, 506, 509, 533`): `δ_a` splits along `a = h₁ + i h₂` with self-adjoint
  `h₁, h₂`; Eq. `(14)` pairs `(J(φ), a ⊗ b) = (φ(a*), b)`; and the `ℂ`-linear transformation
  `J(φ) ↦ JC(φ)` in Eq. `(15)` is `partialTransposeLeft`.
-/

public section

open scoped CStarAlgebra ComplexOrder Kronecker
open CStarMatrix StarAlgCat StarAlgCat.ConjOp

namespace Papers.arxiv_2211_16533

/-! ### Private unfolding bridges and CP conjugation helpers -/

private lemma jordanMul_eq {n : Type*} [Fintype n] (a b : CStarMatrix n n ℂ) :
    jordanMul a b = (1 / 2 : ℂ) • (a * b + b * a) :=
  jordanMul_def a b

private lemma lieBracket_eq {n : Type*} [Fintype n] (a b : CStarMatrix n n ℂ) :
    lieBracket a b = a * b - b * a :=
  lieBracket_def a b

private lemma skewMul_eq {n : Type*} [Fintype n] (a b : CStarMatrix n n ℂ) :
    skewMul a b = (Complex.I / 2) • (a * b - b * a) :=
  skewMul_def a b

private lemma timeEvolution_eq {n : Type*} [Fintype n] [DecidableEq n] (t : ℝ)
    (a b : CStarMatrix n n ℂ) :
    timeEvolution t a b =
      NormedSpace.exp (t • (Complex.I • a)) * b * NormedSpace.exp (t • -(Complex.I • a)) :=
  timeEvolution_def t a b

private lemma ofMatrix_of_apply {m n A : Type*} (f : m → n → A) (i : m) (j : n) :
    ofMatrix (Matrix.of f) i j = f i j := rfl

private lemma reindexₐ_entry {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (M : CStarMatrix m m ℂ) (i j : n) : reindexₐ ℂ ℂ e M i j = M (e.symm i) (e.symm j) := rfl

private lemma real_smul_eq_coe_smul {n : Type*} (r : ℝ) (x : CStarMatrix n n ℂ) :
    r • x = (r : ℂ) • x := by ext i j; simp [Complex.real_smul]

private lemma hsInner_apply_stdBasis {n : Type*} [Fintype n] [DecidableEq n]
    (a : CStarMatrix n n ℂ) (i j : n) : hsInner a (stdBasis i j) = a i j := by
  rw [hsInner_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [stdBasis_apply]
    · intro r _ hr; simp [stdBasis_apply, Ne.symm hr]
  · intro s _ hs; exact Finset.sum_eq_zero fun r _ ↦ by simp [stdBasis_apply, Ne.symm hs]

private lemma cstarMatrix_map_nonneg_of_nonUnitalStarAlgHom {A B : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder A] [PartialOrder B]
    [StarOrderedRing A] [StarOrderedRing B] (σ : A →⋆ₙₐ[ℂ] B) {k : ℕ}
    {M : CStarMatrix (Fin k) (Fin k) A} (hM : 0 ≤ M) : 0 ≤ M.map σ := by
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  have hmap : (star X * X).map σ = star (X.map σ) * (X.map σ) := by
    ext i j
    simp only [CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum,
      map_mul, map_star]
  rw [hmap]; exact star_mul_self_nonneg _

private lemma isCompletelyPositive_of_isNonUnitalStarHom {A B : Type*}
    [CStarAlgebra A] [CStarAlgebra B] [PartialOrder A] [PartialOrder B]
    [StarOrderedRing A] [StarOrderedRing B] {σ : A →ₗ[ℂ] B}
    (hσ : VonNeumannAlgebra.IsNonUnitalStarHom σ) : IsCompletelyPositive σ :=
  (isCompletelyPositive_iff_forall_map_nonneg σ).mpr fun _ _ hM ↦
    cstarMatrix_map_nonneg_of_nonUnitalStarAlgHom hσ.toNonUnitalStarAlgHom hM

private def conjLinearMap {m k : Type*} [Fintype k] (V : CStarMatrix k m ℂ) :
    CStarMatrix k k ℂ →ₗ[ℂ] CStarMatrix m m ℂ where
  toFun b := V.conjTranspose * b * V
  map_add' a b := by rw [CStarMatrix.mul_add, CStarMatrix.add_mul]
  map_smul' c a := by simp only [CStarMatrix.mul_smul, CStarMatrix.smul_mul, RingHom.id_apply]

private lemma isCompletelyPositive_conj_of_isCompletelyPositive {n m k : Type*}
    [Fintype n] [Fintype m] [Fintype k] (V : CStarMatrix k m ℂ)
    {ψ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ} (hψ : IsCompletelyPositive ψ) :
    IsCompletelyPositive (conjLinearMap V ∘ₗ ψ) := by
  classical
  rw [isCompletelyPositive_iff_forall_map_nonneg]; intro r M hM
  have hblk : 0 ≤ blockNonUnitalStarAlgEquiv (M.map ψ) :=
    (blockNonUnitalStarAlgEquiv_nonneg_iff (M.map ψ)).mpr
      ((isCompletelyPositive_iff_forall_map_nonneg ψ).mp hψ r M hM)
  let W : Matrix (Fin r × k) (Fin r × m) ℂ := fun (i, a) (j, b) ↦ if i = j then V a b else 0
  have hWpsd := (nonneg_iff_posSemidef.mp hblk).conjTranspose_mul_mul_same W
  have hW_eq : ofMatrix (W.conjTranspose *
        ofMatrix.symm (blockNonUnitalStarAlgEquiv (M.map ψ)) * W) =
      blockNonUnitalStarAlgEquiv (M.map (conjLinearMap V ∘ₗ ψ)) := by
    ext ⟨i, α⟩ ⟨j, β⟩
    simp only [ofMatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, ofMatrix_symm_apply,
      blockNonUnitalStarAlgEquiv_apply, CStarMatrix.map_apply, LinearMap.comp_apply,
      conjLinearMap, LinearMap.coe_mk, AddHom.coe_mk, CStarMatrix.mul_apply,
      CStarMatrix.conjTranspose_apply, Fintype.sum_prod_type]
    simp only [W]
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro q _ hq; simp [hq]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · intro p _ hp; exact Finset.sum_eq_zero fun k₁ _ ↦ by simp [hp]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [← blockNonUnitalStarAlgEquiv_nonneg_iff, ← hW_eq]; exact nonneg_iff_posSemidef.mpr hWpsd

/-! ### Section 2.1: Jordan algebras, opposite algebras, order derivations, and time evolution -/

section Section2_1

section JordanLie

variable {n : Type*} [Fintype n]

/-- Commutativity of the Jordan product `a ∘ b = b ∘ a`. -/
theorem jordanMul_comm (a b : CStarMatrix n n ℂ) : jordanMul a b = jordanMul b a := by
  rw [jordanMul_eq, jordanMul_eq, add_comm]

/-- Jordan identity `(a ∘ b) ∘ (a ∘ a) = a ∘ (b ∘ (a ∘ a))` on `CStarMatrix n n ℂ`. -/
theorem jordanMul_jordanIdentity (a b : CStarMatrix n n ℂ) :
    jordanMul (jordanMul a b) (jordanMul a a) = jordanMul a (jordanMul b (jordanMul a a)) := by
  have haa : jordanMul a a = a * a := by
    rw [jordanMul_eq, ← two_smul ℂ (a * a), smul_smul]; norm_num
  rw [haa]; simp only [jordanMul_eq, CStarMatrix.smul_mul, CStarMatrix.mul_smul, smul_add,
    smul_smul, add_mul, mul_add, mul_assoc]; abel

/-- Antisymmetry of the matrix commutator `[a, b] = -[b, a]`. -/
theorem lieBracket_antisymm (a b : CStarMatrix n n ℂ) : lieBracket a b = -lieBracket b a := by
  rw [lieBracket_eq, lieBracket_eq, neg_sub]

/-- Jacobi identity `[a, [b, c]] + [b, [c, a]] + [c, [a, b]] = 0` for `lieBracket`. -/
theorem lieBracket_jacobi (a b c : CStarMatrix n n ℂ) :
    lieBracket a (lieBracket b c) + lieBracket b (lieBracket c a) +
      lieBracket c (lieBracket a b) = 0 := by
  simp only [lieBracket_eq, mul_sub, sub_mul, mul_assoc]; abel

end JordanLie

/-- Transposition as `CStarMatrix n n ℂ ≃⋆ₐ[ℂ] (CStarMatrix n n ℂ)ᵐᵒᵖ` (`a ↦ op aᵀ`). -/
def transposeMulOpEquiv (n : Type*) [Fintype n] :
    CStarMatrix n n ℂ ≃⋆ₐ[ℂ] (CStarMatrix n n ℂ)ᵐᵒᵖ where
  toFun a := MulOpposite.op a.transpose
  invFun x := x.unop.transpose
  left_inv a := CStarMatrix.transpose_transpose a
  right_inv x := by simp [CStarMatrix.transpose_transpose]
  map_mul' a b := by
    apply MulOpposite.unop_injective; ext i j
    simp [CStarMatrix.transpose_apply, CStarMatrix.mul_apply, mul_comm]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' a := by
    apply MulOpposite.unop_injective; ext i j
    simp [CStarMatrix.star_apply, CStarMatrix.transpose_apply]

/-- Definitional formula for `transposeMulOpEquiv`. -/
theorem transposeMulOpEquiv_def (n : Type*) [Fintype n] :
    (transposeMulOpEquiv n : CStarMatrix n n ℂ → (CStarMatrix n n ℂ)ᵐᵒᵖ) =
      fun a ↦ MulOpposite.op a.transpose := by rfl

/-- Evaluation of `transposeMulOpEquiv` at `a`. -/
@[simp, grind =] theorem transposeMulOpEquiv_apply (n : Type*) [Fintype n]
    (a : CStarMatrix n n ℂ) :
    transposeMulOpEquiv n a = MulOpposite.op a.transpose := by rfl

/-- Evaluation of `(transposeMulOpEquiv n).symm` at `x`. -/
@[simp, grind =] theorem transposeMulOpEquiv_symm_apply (n : Type*) [Fintype n]
    (x : (CStarMatrix n n ℂ)ᵐᵒᵖ) : (transposeMulOpEquiv n).symm x = x.unop.transpose := by rfl

/-- Equivalence `ConjOp ℂ (CStarMatrix n n ℂ) ≃⋆ₐ[ℂ] (CStarMatrix n n ℂ)ᵐᵒᵖ` (`L^* ≃ L^{op}`). -/
def conjOpStarAlgEquivMulOp (n : Type*) [Fintype n] [DecidableEq n] :
    ConjOp ℂ (CStarMatrix n n ℂ) ≃⋆ₐ[ℂ] (CStarMatrix n n ℂ)ᵐᵒᵖ :=
  (starStarAlgEquiv (A := CStarMatrix n n ℂ)).trans (transposeMulOpEquiv n)

/-- Definitional formula for `conjOpStarAlgEquivMulOp`. -/
theorem conjOpStarAlgEquivMulOp_def (n : Type*) [Fintype n] [DecidableEq n] :
    conjOpStarAlgEquivMulOp n =
      (starStarAlgEquiv (A := CStarMatrix n n ℂ)).trans (transposeMulOpEquiv n) := by rfl

/-- Evaluation of `conjOpStarAlgEquivMulOp` at `x`. -/
@[simp, grind =] theorem conjOpStarAlgEquivMulOp_apply (n : Type*) [Fintype n] [DecidableEq n]
    (x : ConjOp ℂ (CStarMatrix n n ℂ)) :
    conjOpStarAlgEquivMulOp n x = MulOpposite.op (star x.unconjOp).transpose := by rfl

/-- Evaluation of `(conjOpStarAlgEquivMulOp n).symm` at `x`. -/
@[simp, grind =] theorem conjOpStarAlgEquivMulOp_symm_apply (n : Type*) [Fintype n]
    [DecidableEq n] (x : (CStarMatrix n n ℂ)ᵐᵒᵖ) :
    (conjOpStarAlgEquivMulOp n).symm x = conjOp (star x.unop.transpose) := by rfl

section OrderDerivAndTime

variable {n : Type*} [Fintype n]

/-- Real order derivation `δ_a(x) = ½ (a x + x a*)` on `CStarMatrix n n ℂ`. -/
noncomputable def realOrderDeriv (a x : CStarMatrix n n ℂ) : CStarMatrix n n ℂ :=
  (1 / 2 : ℂ) • (a * x + x * star a)

/-- Definitional formula for `realOrderDeriv`. -/
theorem realOrderDeriv_def (a x : CStarMatrix n n ℂ) :
    realOrderDeriv a x = (1 / 2 : ℂ) • (a * x + x * star a) := by rfl

/-- Evaluation of `realOrderDeriv`. -/
@[simp, grind =] theorem realOrderDeriv_apply (a x : CStarMatrix n n ℂ) :
    realOrderDeriv a x = (1 / 2 : ℂ) • (a * x + x * star a) := by rfl

/-- Real order derivation `x ↦ realOrderDeriv a x` as a continuous `ℂ`-linear operator. -/
noncomputable def realOrderDerivCLM (a : CStarMatrix n n ℂ) :
    CStarMatrix n n ℂ →L[ℂ] CStarMatrix n n ℂ :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.mul ℂ (CStarMatrix n n ℂ) a +
    (ContinuousLinearMap.mul ℂ (CStarMatrix n n ℂ)).flip (star a))

/-- Definitional formula for `realOrderDerivCLM`. -/
theorem realOrderDerivCLM_def (a : CStarMatrix n n ℂ) :
    realOrderDerivCLM a = (1 / 2 : ℂ) • (ContinuousLinearMap.mul ℂ (CStarMatrix n n ℂ) a +
      (ContinuousLinearMap.mul ℂ (CStarMatrix n n ℂ)).flip (star a)) := by rfl

/-- Applying `realOrderDerivCLM a` to `x` equals `realOrderDeriv a x`. -/
@[simp, grind =] theorem realOrderDerivCLM_apply (a x : CStarMatrix n n ℂ) :
    realOrderDerivCLM a x = realOrderDeriv a x := by rfl

/-- For self-adjoint `a`, `realOrderDeriv a x = jordanMul a x`. -/
theorem realOrderDeriv_selfAdjoint_eq_jordanMul {a : CStarMatrix n n ℂ}
    (ha : IsSelfAdjoint a) (x : CStarMatrix n n ℂ) : realOrderDeriv a x = jordanMul a x := by
  rw [realOrderDeriv_apply, jordanMul_eq, ha.star_eq]

/-- For self-adjoint `a`, `realOrderDeriv (Complex.I • a) x = skewMul a x`. -/
theorem realOrderDeriv_I_smul_selfAdjoint_eq_skewMul {a : CStarMatrix n n ℂ}
    (ha : IsSelfAdjoint a) (x : CStarMatrix n n ℂ) :
    realOrderDeriv (Complex.I • a) x = skewMul a x := by
  rw [realOrderDeriv_apply, skewMul_eq, star_smul, ha.star_eq, Complex.star_def, Complex.conj_I,
    neg_smul, mul_neg, CStarMatrix.smul_mul, CStarMatrix.mul_smul, ← smul_neg, ← smul_add,
    ← sub_eq_add_neg, smul_smul]
  congr 1; ring

/-- Additivity of `realOrderDeriv` in its generator argument. -/
theorem realOrderDeriv_add_left (a b x : CStarMatrix n n ℂ) :
    realOrderDeriv (a + b) x = realOrderDeriv a x + realOrderDeriv b x := by
  simp only [realOrderDeriv_apply, star_add, add_mul, mul_add, smul_add]; abel

/-- Additive splitting of the real order derivation along `a = h₁ + i h₂`. -/
theorem realOrderDeriv_decomp (h₁ h₂ x : CStarMatrix n n ℂ) :
    realOrderDeriv (h₁ + Complex.I • h₂) x =
      realOrderDeriv h₁ x + realOrderDeriv (Complex.I • h₂) x :=
  realOrderDeriv_add_left h₁ (Complex.I • h₂) x

/-- Cartesian decomposition `a = h₁ + i h₂` of any matrix `a` into self-adjoint parts. -/
theorem exists_isSelfAdjoint_decomp {n : Type*} (a : CStarMatrix n n ℂ) :
    ∃ h₁ h₂ : CStarMatrix n n ℂ,
      IsSelfAdjoint h₁ ∧ IsSelfAdjoint h₂ ∧ a = h₁ + Complex.I • h₂ := by
  refine ⟨(1 / 2 : ℂ) • (a + star a), (-(Complex.I / 2)) • (a - star a), ?_, ?_, ?_⟩
  · rw [isSelfAdjoint_iff, star_smul, star_add, star_star, add_comm (star a) a]; congr 1; simp
  · rw [isSelfAdjoint_iff, star_smul, star_sub, star_star, Complex.star_def, map_neg, map_div₀,
      Complex.conj_I, map_ofNat, neg_div, neg_neg, neg_smul, ← smul_neg, neg_sub]
  · ext i j; simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul,
      CStarMatrix.sub_apply]; ring_nf; rw [Complex.I_sq]; ring

/-- For `a = h₁ + i h₂` with `h₁, h₂` self-adjoint, `δ_a x = jordanMul h₁ x + skewMul h₂ x`. -/
theorem realOrderDeriv_eq_jordanMul_add_skewMul {a h₁ h₂ : CStarMatrix n n ℂ}
    (h₁sa : IsSelfAdjoint h₁) (h₂sa : IsSelfAdjoint h₂) (ha : a = h₁ + Complex.I • h₂)
    (x : CStarMatrix n n ℂ) : realOrderDeriv a x = jordanMul h₁ x + skewMul h₂ x := by
  rw [ha, realOrderDeriv_decomp, realOrderDeriv_selfAdjoint_eq_jordanMul h₁sa,
    realOrderDeriv_I_smul_selfAdjoint_eq_skewMul h₂sa]

private lemma star_exp_real_smul_I_smul [DecidableEq n] {a : CStarMatrix n n ℂ}
    (ha : IsSelfAdjoint a) (t : ℝ) :
    star (NormedSpace.exp (t • (Complex.I • a))) = NormedSpace.exp (t • -(Complex.I • a)) := by
  rw [NormedSpace.star_exp, star_smul, star_smul, ha.star_eq, star_trivial, Complex.star_def,
    Complex.conj_I, neg_smul]

private lemma exp_real_smul_I_smul_unitary [DecidableEq n] {a : CStarMatrix n n ℂ}
    (ha : IsSelfAdjoint a) (t : ℝ) :
    NormedSpace.exp (t • (Complex.I • a)) * star (NormedSpace.exp (t • (Complex.I • a))) = 1 ∧
      star (NormedSpace.exp (t • (Complex.I • a))) *
        NormedSpace.exp (t • (Complex.I • a)) = 1 := by
  let : NormedAlgebra ℚ (CStarMatrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [star_exp_real_smul_I_smul ha t, smul_neg]
  have hc : Commute (t • (Complex.I • a)) (-(t • (Complex.I • a))) := Commute.neg_right rfl
  exact ⟨by rw [← NormedSpace.exp_add_of_commute hc, add_neg_cancel, NormedSpace.exp_zero],
    by rw [← NormedSpace.exp_add_of_commute hc.symm, neg_add_cancel, NormedSpace.exp_zero]⟩

/-- Unitary time evolution `b ↦ timeEvolution t a b` as a `ℂ`-linear map. -/
noncomputable def timeEvolutionLinearMap [DecidableEq n] (t : ℝ) (a : CStarMatrix n n ℂ) :
    CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ where
  toFun := timeEvolution t a
  map_add' x y := by simp only [timeEvolution_eq, mul_add, add_mul]
  map_smul' c x := by
    simp only [timeEvolution_eq, CStarMatrix.mul_smul, CStarMatrix.smul_mul, RingHom.id_apply]

/-- Definitional formula for `timeEvolutionLinearMap`. -/
theorem timeEvolutionLinearMap_def [DecidableEq n] (t : ℝ) (a : CStarMatrix n n ℂ) :
    (timeEvolutionLinearMap t a : CStarMatrix n n ℂ → CStarMatrix n n ℂ) =
      timeEvolution t a := by rfl

/-- Evaluation of `timeEvolutionLinearMap`. -/
@[simp, grind =] theorem timeEvolutionLinearMap_apply [DecidableEq n] (t : ℝ)
    (a b : CStarMatrix n n ℂ) : timeEvolutionLinearMap t a b = timeEvolution t a b := by rfl

/-- For self-adjoint `a`, `timeEvolution t a` is a unital `ℂ`-linear `⋆`-automorphism. -/
noncomputable def timeEvolutionStarAlgEquiv [DecidableEq n] (t : ℝ) {a : CStarMatrix n n ℂ}
    (ha : IsSelfAdjoint a) : CStarMatrix n n ℂ ≃⋆ₐ[ℂ] CStarMatrix n n ℂ where
  toFun := timeEvolution t a
  invFun := timeEvolution (-t) a
  left_inv b := by
    have hunit := exp_real_smul_I_smul_unitary ha t
    rw [star_exp_real_smul_I_smul ha t, smul_neg] at hunit
    simp only [timeEvolution_eq, neg_smul, smul_neg, neg_neg, mul_assoc]
    rw [hunit.2, mul_one, ← mul_assoc, hunit.2, one_mul]
  right_inv b := by
    have hunit := exp_real_smul_I_smul_unitary ha t
    rw [star_exp_real_smul_I_smul ha t, smul_neg] at hunit
    simp only [timeEvolution_eq, neg_smul, smul_neg, neg_neg, mul_assoc]
    rw [hunit.1, mul_one, ← mul_assoc, hunit.1, one_mul]
  map_mul' x y := by
    have hunit := exp_real_smul_I_smul_unitary ha t
    rw [star_exp_real_smul_I_smul ha t] at hunit
    simp only [timeEvolution_eq, mul_assoc]
    conv_rhs => rw [← mul_assoc (NormedSpace.exp (t • -(Complex.I • a))), hunit.2, one_mul]
  map_add' x y := by simp only [timeEvolution_eq, mul_add, add_mul]
  map_smul' c x := by simp only [timeEvolution_eq, CStarMatrix.mul_smul, CStarMatrix.smul_mul]
  map_star' x := by
    have hs := star_exp_real_smul_I_smul ha t
    rw [timeEvolution_eq, timeEvolution_eq, star_mul, star_mul, hs, ← hs, star_star, mul_assoc]

/-- Definitional formula for `timeEvolutionStarAlgEquiv`. -/
theorem timeEvolutionStarAlgEquiv_def [DecidableEq n] (t : ℝ) {a : CStarMatrix n n ℂ}
    (ha : IsSelfAdjoint a) :
    (timeEvolutionStarAlgEquiv t ha : CStarMatrix n n ℂ → CStarMatrix n n ℂ) =
      timeEvolution t a := by rfl

/-- Evaluation of `timeEvolutionStarAlgEquiv`. -/
@[simp, grind =] theorem timeEvolutionStarAlgEquiv_apply [DecidableEq n] (t : ℝ)
    {a : CStarMatrix n n ℂ} (ha : IsSelfAdjoint a) (b : CStarMatrix n n ℂ) :
    timeEvolutionStarAlgEquiv t ha b = timeEvolution t a b := by rfl

/-- Inverse evaluation of `timeEvolutionStarAlgEquiv`. -/
@[simp, grind =] theorem timeEvolutionStarAlgEquiv_symm_apply [DecidableEq n] (t : ℝ)
    {a : CStarMatrix n n ℂ} (ha : IsSelfAdjoint a) (b : CStarMatrix n n ℂ) :
    (timeEvolutionStarAlgEquiv t ha).symm b = timeEvolution (-t) a b := by rfl

/-- Unitary time evolution preserves and reflects positivity when `IsSelfAdjoint a`. -/
theorem timeEvolution_nonneg_iff [DecidableEq n] (t : ℝ) {a : CStarMatrix n n ℂ}
    (ha : IsSelfAdjoint a) (b : CStarMatrix n n ℂ) : 0 ≤ timeEvolution t a b ↔ 0 ≤ b := by
  let u := NormedSpace.exp (t • (Complex.I • a))
  have hunit := exp_real_smul_I_smul_unitary ha t
  have hu : IsUnit u := ⟨⟨u, star u, hunit.1, hunit.2⟩, rfl⟩
  rw [timeEvolution_eq, ← star_exp_real_smul_I_smul ha t]
  exact hu.star_right_conjugate_nonneg_iff

/-- Unitary time evolution preserves self-adjointness. -/
theorem timeEvolution_isSelfAdjoint [DecidableEq n] (t : ℝ) {a b : CStarMatrix n n ℂ}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) : IsSelfAdjoint (timeEvolution t a b) := by
  rw [← timeEvolutionStarAlgEquiv_apply t ha b]; exact hb.map (timeEvolutionStarAlgEquiv t ha)

/-- At `t = 0`, unitary time evolution is the identity. -/
@[simp] theorem timeEvolution_zero [DecidableEq n] (a b : CStarMatrix n n ℂ) :
    timeEvolution 0 a b = b := by simp [timeEvolution_eq]

/-- Group law `timeEvolution (s + t) a b = timeEvolution s a (timeEvolution t a b)`. -/
theorem timeEvolution_add [DecidableEq n] (s t : ℝ) (a b : CStarMatrix n n ℂ) :
    timeEvolution (s + t) a b = timeEvolution s a (timeEvolution t a b) := by
  let : NormedAlgebra ℚ (CStarMatrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h1 : Commute (s • (Complex.I • a)) (t • (Complex.I • a)) :=
    (Commute.refl _).smul_left _ |>.smul_right _
  have h2 : Commute (t • -(Complex.I • a)) (s • -(Complex.I • a)) :=
    (Commute.refl _).smul_left _ |>.smul_right _
  simp only [timeEvolution_eq]
  rw [add_smul, NormedSpace.exp_add_of_commute h1, add_comm s t, add_smul,
    NormedSpace.exp_add_of_commute h2]; simp only [mul_assoc]

private noncomputable def mulLeftAlgHom [DecidableEq n] :
    CStarMatrix n n ℂ →ₐ[ℂ] (CStarMatrix n n ℂ →L[ℂ] CStarMatrix n n ℂ) where
  toFun := ContinuousLinearMap.mul ℂ (CStarMatrix n n ℂ)
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_assoc]
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp
  commutes' c := by ext x; simp [Algebra.algebraMap_eq_smul_one]

private noncomputable def mulRightAlgHom [DecidableEq n] :
    (CStarMatrix n n ℂ)ᵐᵒᵖ →ₐ[ℂ] (CStarMatrix n n ℂ →L[ℂ] CStarMatrix n n ℂ) where
  toFun x := (ContinuousLinearMap.mul ℂ (CStarMatrix n n ℂ)).flip x.unop
  map_one' := by ext x; simp
  map_mul' x y := by ext z; simp [mul_assoc]
  map_zero' := by ext x; simp
  map_add' x y := by ext z; simp
  commutes' c := by ext x; simp [Algebra.algebraMap_eq_smul_one]

private lemma mulLeftAlgHom_apply [DecidableEq n] (u x : CStarMatrix n n ℂ) :
    mulLeftAlgHom u x = u * x := rfl

private lemma mulRightAlgHom_apply [DecidableEq n] (u : (CStarMatrix n n ℂ)ᵐᵒᵖ)
    (x : CStarMatrix n n ℂ) : mulRightAlgHom u x = x * u.unop := rfl

private lemma exp_mulLeft_add_mulRight [DecidableEq n] (u v b : CStarMatrix n n ℂ) :
    NormedSpace.exp (mulLeftAlgHom u + mulRightAlgHom (MulOpposite.op v)) b =
      NormedSpace.exp u * b * NormedSpace.exp v := by
  let : NormedAlgebra ℚ (CStarMatrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (CStarMatrix n n ℂ)ᵐᵒᵖ := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (CStarMatrix n n ℂ →L[ℂ] CStarMatrix n n ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hcomm : Commute (mulLeftAlgHom u) (mulRightAlgHom (MulOpposite.op v)) := by
    ext x; simp [mulLeftAlgHom_apply, mulRightAlgHom_apply, mul_assoc]
  have hc1 : Continuous (mulLeftAlgHom (n := n)) :=
    (ContinuousLinearMap.mul ℂ (CStarMatrix n n ℂ)).continuous
  have hc2 : Continuous (mulRightAlgHom (n := n)) :=
    (ContinuousLinearMap.mul ℂ (CStarMatrix n n ℂ)).flip.continuous.comp
      MulOpposite.continuous_unop
  rw [NormedSpace.exp_add_of_commute hcomm, ← NormedSpace.map_exp mulLeftAlgHom hc1 u,
    ← NormedSpace.map_exp mulRightAlgHom hc2 (MulOpposite.op v), NormedSpace.exp_op]
  simp [mulLeftAlgHom_apply, mulRightAlgHom_apply, mul_assoc]

/-- Exponential representation of unitary time evolution via skew order derivations. -/
theorem timeEvolution_eq_exp_skewOrderDeriv [DecidableEq n] (t : ℝ) {a : CStarMatrix n n ℂ}
    (ha : IsSelfAdjoint a) (b : CStarMatrix n n ℂ) :
    NormedSpace.exp (t • (2 : ℝ) • realOrderDerivCLM (Complex.I • a)) b =
      timeEvolution t a b := by
  have hgen : t • (2 : ℝ) • realOrderDerivCLM (Complex.I • a) =
      mulLeftAlgHom (t • (Complex.I • a)) +
        mulRightAlgHom (MulOpposite.op (t • -(Complex.I • a))) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [_root_.smul_apply, _root_.add_apply, realOrderDerivCLM_apply, realOrderDeriv_apply,
      mulLeftAlgHom_apply, mulRightAlgHom_apply, MulOpposite.unop_op, star_smul, ha.star_eq,
      Complex.star_def, Complex.conj_I, neg_smul, real_smul_eq_coe_smul, smul_add, smul_smul,
      CStarMatrix.smul_mul, CStarMatrix.mul_smul, mul_neg, smul_neg]
    rw [show (↑(t * 2) : ℂ) * ((1 / 2 : ℂ) * Complex.I) = (t : ℂ) * Complex.I by
      push_cast; ring]
  rw [hgen, exp_mulLeft_add_mulRight, timeEvolution_eq]

/-- Order derivations preserve positivity under exponentiation for self-adjoint generators. -/
theorem realOrderDeriv_exp_nonneg (t : ℝ) {a b : CStarMatrix n n ℂ}
    (ha : IsSelfAdjoint a) (hb : 0 ≤ b) : 0 ≤ NormedSpace.exp (t • realOrderDerivCLM a) b := by
  classical
  have hgen : t • realOrderDerivCLM a =
      mulLeftAlgHom ((t / 2 : ℝ) • a) + mulRightAlgHom (MulOpposite.op ((t / 2 : ℝ) • a)) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [_root_.smul_apply, _root_.add_apply, realOrderDerivCLM_apply, realOrderDeriv_apply,
      mulLeftAlgHom_apply, mulRightAlgHom_apply, MulOpposite.unop_op, ha.star_eq,
      real_smul_eq_coe_smul, smul_add, smul_smul, CStarMatrix.smul_mul, CStarMatrix.mul_smul]
    rw [show (t : ℂ) * (1 / 2 : ℂ) = ((t / 2 : ℝ) : ℂ) by push_cast; ring]
  rw [hgen, exp_mulLeft_add_mulRight]
  have hsa : IsSelfAdjoint (NormedSpace.exp ((t / 2 : ℝ) • a)) :=
    ((IsSelfAdjoint.all (t / 2 : ℝ)).smul ha).exp
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb
  have heq : NormedSpace.exp ((t / 2 : ℝ) • a) * (star X * X) *
      NormedSpace.exp ((t / 2 : ℝ) • a) =
      star (X * NormedSpace.exp ((t / 2 : ℝ) • a)) *
        (X * NormedSpace.exp ((t / 2 : ℝ) • a)) := by simp [hsa.star_eq, star_mul, mul_assoc]
  rw [heq]; exact star_mul_self_nonneg _

end OrderDerivAndTime

end Section2_1

/-! ### Section 2.2: Jordan reformulations of de Pillis and Jamiołkowski -/

section ComplexifySelfAdjoint

variable {n m : Type*}

private noncomputable def saRePart (a : CStarMatrix n n ℂ) : selfAdjoint (CStarMatrix n n ℂ) :=
  ⟨(1 / 2 : ℂ) • (a + star a), selfAdjoint.mem_iff.mpr (by
    rw [star_smul, star_add, star_star, add_comm (star a) a]; congr 1; simp)⟩

private noncomputable def saImPart (a : CStarMatrix n n ℂ) : selfAdjoint (CStarMatrix n n ℂ) :=
  ⟨(-(Complex.I / 2)) • (a - star a), selfAdjoint.mem_iff.mpr (by
    rw [star_smul, star_sub, star_star, Complex.star_def, map_neg, map_div₀, Complex.conj_I,
      map_ofNat, neg_div, neg_neg, neg_smul, ← smul_neg, neg_sub])⟩

private lemma saRePart_add (a b : CStarMatrix n n ℂ) :
    saRePart (a + b) = saRePart a + saRePart b := by
  ext i j; simp [saRePart, CStarMatrix.star_apply, star_add]; ring

private lemma saImPart_add (a b : CStarMatrix n n ℂ) :
    saImPart (a + b) = saImPart a + saImPart b := by
  ext i j; simp [saImPart, CStarMatrix.star_apply, star_add]; ring

private lemma saRePart_smul (c : ℂ) (a : CStarMatrix n n ℂ) :
    saRePart (c • a) = c.re • saRePart a - c.im • saImPart a := by
  apply Subtype.ext; rw [AddSubgroup.coe_sub, selfAdjoint.val_smul, selfAdjoint.val_smul,
    real_smul_eq_coe_smul, real_smul_eq_coe_smul]
  ext i j; simp only [saRePart, saImPart, CStarMatrix.sub_apply, CStarMatrix.smul_apply,
    CStarMatrix.add_apply, CStarMatrix.star_apply, smul_eq_mul, star_smul, Complex.star_def]
  conv_lhs => rw [← Complex.re_add_im c]
  simp only [Complex.conj_ofReal, Complex.conj_I, map_add, map_mul]; ring

private lemma saImPart_smul (c : ℂ) (a : CStarMatrix n n ℂ) :
    saImPart (c • a) = c.re • saImPart a + c.im • saRePart a := by
  apply Subtype.ext; rw [AddSubgroup.coe_add, selfAdjoint.val_smul, selfAdjoint.val_smul,
    real_smul_eq_coe_smul, real_smul_eq_coe_smul]
  ext i j; simp only [saRePart, saImPart, CStarMatrix.add_apply, CStarMatrix.smul_apply,
    CStarMatrix.sub_apply, CStarMatrix.star_apply, smul_eq_mul, star_smul, Complex.star_def]
  conv_lhs => rw [← Complex.re_add_im c]
  simp only [Complex.conj_ofReal, Complex.conj_I, map_add, map_mul]
  ring_nf; rw [Complex.I_sq]; ring

private lemma eq_saRePart_add_I_smul_saImPart (a : CStarMatrix n n ℂ) :
    a = (saRePart a : CStarMatrix n n ℂ) + Complex.I • (saImPart a : CStarMatrix n n ℂ) := by
  ext i j; simp [saRePart, saImPart]; ring_nf; rw [Complex.I_sq]; ring

/-- `φ : M_n(ℂ) → M_m(ℂ)` is Hermiticity-preserving iff it maps self-adjoints to self-adjoints. -/
theorem isHermiticityPreserving_iff_maps_selfAdjoint
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsHermiticityPreserving φ ↔
      ∀ a : CStarMatrix n n ℂ, IsSelfAdjoint a → IsSelfAdjoint (φ a) := by
  rw [isHermiticityPreserving_iff]
  refine ⟨fun h a ha ↦ by rw [isSelfAdjoint_iff, ← h a, ha.star_eq], fun h a ↦ ?_⟩
  have hstar : star a =
      (saRePart a : CStarMatrix n n ℂ) - Complex.I • (saImPart a : CStarMatrix n n ℂ) := by
    conv_lhs => rw [eq_saRePart_add_I_smul_saImPart a]
    rw [star_add, star_smul, (saRePart a).prop.star_eq, (saImPart a).prop.star_eq,
      Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg]
  conv_lhs => rw [hstar]
  conv_rhs => rw [eq_saRePart_add_I_smul_saImPart a]
  rw [map_sub, map_smul, map_add, map_smul, star_add, star_smul,
    (h _ (saRePart a).prop).star_eq, (h _ (saImPart a).prop).star_eq,
    Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg]

/-- Canonical `ℂ`-linear extension of `ψ : selfAdjoint M_n →ₗ[ℝ] selfAdjoint M_m`. -/
noncomputable def complexifySelfAdjoint
    (ψ : selfAdjoint (CStarMatrix n n ℂ) →ₗ[ℝ] selfAdjoint (CStarMatrix m m ℂ)) :
    CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ where
  toFun a :=
    (ψ (saRePart a) : CStarMatrix m m ℂ) + Complex.I • (ψ (saImPart a) : CStarMatrix m m ℂ)
  map_add' a b := by
    simp only [saRePart_add, saImPart_add, map_add, AddSubgroup.coe_add, smul_add]; abel
  map_smul' c a := by
    simp only [saRePart_smul, saImPart_smul, map_sub, map_add, ψ.map_smul,
      AddSubgroup.coe_sub, AddSubgroup.coe_add, selfAdjoint.val_smul, real_smul_eq_coe_smul,
      RingHom.id_apply]
    ext i j
    simp only [CStarMatrix.add_apply, CStarMatrix.sub_apply, CStarMatrix.smul_apply, smul_eq_mul]
    conv_rhs => rw [← Complex.re_add_im c]
    ring_nf; rw [Complex.I_sq]; ring

/-- Definitional formula for `complexifySelfAdjoint`. -/
theorem complexifySelfAdjoint_def
    (ψ : selfAdjoint (CStarMatrix n n ℂ) →ₗ[ℝ] selfAdjoint (CStarMatrix m m ℂ))
    (a : CStarMatrix n n ℂ) :
    complexifySelfAdjoint ψ a =
      (ψ ⟨(1 / 2 : ℂ) • (a + star a), selfAdjoint.mem_iff.mpr (by
          rw [star_smul, star_add, star_star, add_comm (star a) a]; congr 1; simp)⟩ :
        CStarMatrix m m ℂ) +
      Complex.I • (ψ ⟨(-(Complex.I / 2)) • (a - star a), selfAdjoint.mem_iff.mpr (by
          rw [star_smul, star_sub, star_star, Complex.star_def, map_neg, map_div₀,
            Complex.conj_I, map_ofNat, neg_div, neg_neg, neg_smul, ← smul_neg, neg_sub])⟩ :
        CStarMatrix m m ℂ) := by rfl

/-- Evaluating `complexifySelfAdjoint ψ` on a self-adjoint element `x`. -/
@[simp, grind =] theorem complexifySelfAdjoint_apply_coe
    (ψ : selfAdjoint (CStarMatrix n n ℂ) →ₗ[ℝ] selfAdjoint (CStarMatrix m m ℂ))
    (x : selfAdjoint (CStarMatrix n n ℂ)) :
    complexifySelfAdjoint ψ (x : CStarMatrix n n ℂ) = (ψ x : CStarMatrix m m ℂ) := by
  have hre : saRePart (x : CStarMatrix n n ℂ) = x := by
    ext i j; simp [saRePart, x.prop.star_eq]; ring
  have him : saImPart (x : CStarMatrix n n ℂ) = 0 := by ext i j; simp [saImPart, x.prop.star_eq]
  change (ψ (saRePart (x : CStarMatrix n n ℂ)) : CStarMatrix m m ℂ) +
      Complex.I • (ψ (saImPart (x : CStarMatrix n n ℂ)) : CStarMatrix m m ℂ) = _
  rw [hre, him, map_zero, ZeroMemClass.coe_zero, smul_zero, add_zero]

/-- Evaluating `complexifySelfAdjoint ψ` on a matrix satisfying `IsSelfAdjoint a`. -/
theorem complexifySelfAdjoint_apply_selfAdjoint
    (ψ : selfAdjoint (CStarMatrix n n ℂ) →ₗ[ℝ] selfAdjoint (CStarMatrix m m ℂ))
    {a : CStarMatrix n n ℂ} (ha : IsSelfAdjoint a) :
    complexifySelfAdjoint ψ a = (ψ ⟨a, ha⟩ : CStarMatrix m m ℂ) :=
  complexifySelfAdjoint_apply_coe ψ ⟨a, ha⟩

/-- Every `complexifySelfAdjoint ψ` is Hermiticity-preserving. -/
theorem complexifySelfAdjoint_isHermiticityPreserving
    (ψ : selfAdjoint (CStarMatrix n n ℂ) →ₗ[ℝ] selfAdjoint (CStarMatrix m m ℂ)) :
    IsHermiticityPreserving (complexifySelfAdjoint ψ) := by
  rw [isHermiticityPreserving_iff_maps_selfAdjoint]
  intro a ha; rw [complexifySelfAdjoint_apply_selfAdjoint ψ ha]; exact (ψ ⟨a, ha⟩).prop

/-- Uniqueness of the `ℂ`-linear extension `complexifySelfAdjoint ψ`. -/
theorem complexifySelfAdjoint_unique
    (ψ : selfAdjoint (CStarMatrix n n ℂ) →ₗ[ℝ] selfAdjoint (CStarMatrix m m ℂ))
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (hφ : ∀ x : selfAdjoint (CStarMatrix n n ℂ),
      φ (x : CStarMatrix n n ℂ) = (ψ x : CStarMatrix m m ℂ)) :
    φ = complexifySelfAdjoint ψ := by
  ext a α β
  conv_lhs => rw [eq_saRePart_add_I_smul_saImPart a]
  conv_rhs => rw [eq_saRePart_add_I_smul_saImPart a]
  rw [map_add, map_add, map_smul, map_smul, hφ, hφ, complexifySelfAdjoint_apply_coe,
    complexifySelfAdjoint_apply_coe]

end ComplexifySelfAdjoint

section JordanTheorems

variable {n m : Type*} [Fintype n] [Fintype m]

/-- `φ : M_n(ℂ) → M_m(ℂ)` is trace-preserving iff it preserves trace on self-adjoints. -/
theorem isTracePreserving_iff_forall_selfAdjoint
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    QuantumInformation.IsTracePreserving φ ↔ ∀ x : selfAdjoint (CStarMatrix n n ℂ),
      Matrix.trace (ofMatrix.symm (φ (x : CStarMatrix n n ℂ))) =
        Matrix.trace (ofMatrix.symm (x : CStarMatrix n n ℂ)) := by
  rw [QuantumInformation.isTracePreserving_iff]
  simp_rw [CStarMatrix.trace_def]
  refine ⟨fun h x ↦ h (x : CStarMatrix n n ℂ), fun h a ↦ ?_⟩
  conv_lhs => rw [eq_saRePart_add_I_smul_saImPart a]
  conv_rhs => rw [eq_saRePart_add_I_smul_saImPart a]
  have h1 : ofMatrix.symm (φ ((saRePart a : CStarMatrix n n ℂ) +
      Complex.I • (saImPart a : CStarMatrix n n ℂ))) =
      ofMatrix.symm (φ (saRePart a : CStarMatrix n n ℂ)) +
        Complex.I • ofMatrix.symm (φ (saImPart a : CStarMatrix n n ℂ)) := by
    rw [map_add, map_smul]; rfl
  have h2 : ofMatrix.symm ((saRePart a : CStarMatrix n n ℂ) +
      Complex.I • (saImPart a : CStarMatrix n n ℂ)) =
      ofMatrix.symm (saRePart a : CStarMatrix n n ℂ) +
        Complex.I • ofMatrix.symm (saImPart a : CStarMatrix n n ℂ) := rfl
  rw [h1, h2, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    h (saRePart a), h (saImPart a)]

variable [DecidableEq n]

/-- De Pillis's theorem for Jordan algebras: `φ` preserves self-adjoints iff `J(φ)` does. -/
theorem dePillis_jordan (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    (∀ a : CStarMatrix n n ℂ, IsSelfAdjoint a → IsSelfAdjoint (φ a)) ↔
      IsSelfAdjoint (jamiolkowskiMatrix φ) :=
  (isHermiticityPreserving_iff_maps_selfAdjoint φ).symm.trans (dePillis_theorem φ)

/-- Real Jordan-algebra version of de Pillis's theorem via `complexifySelfAdjoint`. -/
theorem dePillis_jordan_real
    (ψ : selfAdjoint (CStarMatrix n n ℂ) →ₗ[ℝ] selfAdjoint (CStarMatrix m m ℂ)) :
    IsSelfAdjoint (jamiolkowskiMatrix (complexifySelfAdjoint ψ)) :=
  (dePillis_theorem (complexifySelfAdjoint ψ)).mp
    (complexifySelfAdjoint_isHermiticityPreserving ψ)

/-- Jamiołkowski positivity characterization for Jordan algebras via `complexifySelfAdjoint`. -/
theorem jamiolkowski_jordan_pos
    (ψ : selfAdjoint (CStarMatrix n n ℂ) →ₗ[ℝ] selfAdjoint (CStarMatrix m m ℂ)) :
    (∀ a : CStarMatrix n n ℂ, 0 ≤ a → 0 ≤ complexifySelfAdjoint ψ a) ↔
      IsPositiveOnPureTensors (jamiolkowskiMatrix (complexifySelfAdjoint ψ)) :=
  (isPositiveMap_iff (complexifySelfAdjoint ψ)).symm.trans
    (jamiolkowski_theorem_pos (complexifySelfAdjoint ψ))

/-- Jamiołkowski positivity characterization directly on `selfAdjoint (CStarMatrix n n ℂ)`. -/
theorem jamiolkowski_jordan_pos_selfAdjoint
    (ψ : selfAdjoint (CStarMatrix n n ℂ) →ₗ[ℝ] selfAdjoint (CStarMatrix m m ℂ)) :
    (∀ a : selfAdjoint (CStarMatrix n n ℂ),
        0 ≤ (a : CStarMatrix n n ℂ) → 0 ≤ (ψ a : CStarMatrix m m ℂ)) ↔
      IsPositiveOnPureTensors (jamiolkowskiMatrix (complexifySelfAdjoint ψ)) := by
  rw [← jamiolkowski_jordan_pos ψ]
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · have hsa : IsSelfAdjoint a :=
      show star (ofMatrix.symm a) = ofMatrix.symm a from
        (nonneg_iff_posSemidef.mp ha).isHermitian.eq
    rw [complexifySelfAdjoint_apply_selfAdjoint ψ hsa]; exact h ⟨a, hsa⟩ ha
  · rw [← complexifySelfAdjoint_apply_coe ψ a]; exact h (a : CStarMatrix n n ℂ) ha

/-- Jamiołkowski trace-preservation characterization for real linear maps `ψ` on self-adjoints. -/
theorem jamiolkowski_jordan_trace
    (ψ : selfAdjoint (CStarMatrix n n ℂ) →ₗ[ℝ] selfAdjoint (CStarMatrix m m ℂ)) :
    (∀ x : selfAdjoint (CStarMatrix n n ℂ),
        Matrix.trace (ofMatrix.symm (ψ x : CStarMatrix m m ℂ)) =
          Matrix.trace (ofMatrix.symm (x : CStarMatrix n n ℂ))) ↔
      Matrix.partialTraceRight (ofMatrix.symm (jamiolkowskiMatrix (complexifySelfAdjoint ψ))) =
        1 := by
  have h := (isTracePreserving_iff_forall_selfAdjoint (complexifySelfAdjoint ψ)).symm.trans
    (jamiolkowski_theorem_trace_iff (complexifySelfAdjoint ψ))
  simp only [complexifySelfAdjoint_apply_coe] at h; exact h

/-- Jordan trace-preservation characterization for a Hermiticity-preserving map `φ`. -/
theorem jamiolkowski_jordan_trace_of_isHermiticityPreserving
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) (hsa : IsHermiticityPreserving φ) :
    (∀ x : selfAdjoint (CStarMatrix n n ℂ),
        Matrix.trace (ofMatrix.symm (φ (x : CStarMatrix n n ℂ))) =
          Matrix.trace (ofMatrix.symm (x : CStarMatrix n n ℂ))) ↔
      Matrix.partialTraceRight (ofMatrix.symm (jamiolkowskiMatrix φ)) = 1 :=
  (isTracePreserving_iff_forall_selfAdjoint φ).symm.trans (jamiolkowski_theorem_trace φ hsa)

end JordanTheorems

/-! ### Section 2.2 (cont.): Decomposability, Størmer splitting, Lemma 1, and Choi revisited -/

section DecomposableAndChoiRevisited

/-- Precomposition with a unital `⋆`-algebra equivalence preserves complete positivity. -/
theorem isCompletelyPositive_comp_starAlgEquiv_iff {A₁ A₂ B : Type*}
    [CStarAlgebra A₁] [CStarAlgebra A₂] [NonUnitalCStarAlgebra B] [PartialOrder A₁]
    [PartialOrder A₂] [PartialOrder B] [StarOrderedRing A₁] [StarOrderedRing A₂]
    [StarOrderedRing B] (e : A₁ ≃⋆ₐ[ℂ] A₂) (φ : A₂ →ₗ[ℂ] B) :
    IsCompletelyPositive (φ ∘ₗ e.toAlgEquiv.toLinearMap) ↔ IsCompletelyPositive φ := by
  rw [isCompletelyPositive_iff_forall_map_nonneg, isCompletelyPositive_iff_forall_map_nonneg]
  refine ⟨fun h k M hM ↦ ?_, fun h k M hM ↦ ?_⟩
  · have hmap := h k (M.map e.symm.toNonUnitalStarAlgHom)
      (cstarMatrix_map_nonneg_of_nonUnitalStarAlgHom e.symm.toNonUnitalStarAlgHom hM)
    rwa [show (M.map e.symm.toNonUnitalStarAlgHom).map (φ ∘ₗ e.toAlgEquiv.toLinearMap) =
      M.map φ by ext i j; simp] at hmap
  · have hmap := h k (M.map e.toNonUnitalStarAlgHom)
      (cstarMatrix_map_nonneg_of_nonUnitalStarAlgHom e.toNonUnitalStarAlgHom hM)
    rwa [show (M.map e.toNonUnitalStarAlgHom).map φ =
      M.map (φ ∘ₗ e.toAlgEquiv.toLinearMap) by ext i j; simp] at hmap

/-- Postcomposition with a unital `⋆`-algebra equivalence preserves complete positivity. -/
theorem isCompletelyPositive_starAlgEquiv_comp_iff {A B₁ B₂ : Type*}
    [NonUnitalCStarAlgebra A] [CStarAlgebra B₁] [CStarAlgebra B₂] [PartialOrder A]
    [PartialOrder B₁] [PartialOrder B₂] [StarOrderedRing A] [StarOrderedRing B₁]
    [StarOrderedRing B₂] (e : B₁ ≃⋆ₐ[ℂ] B₂) (φ : A →ₗ[ℂ] B₁) :
    IsCompletelyPositive (e.toAlgEquiv.toLinearMap ∘ₗ φ) ↔ IsCompletelyPositive φ := by
  rw [isCompletelyPositive_iff_forall_map_nonneg, isCompletelyPositive_iff_forall_map_nonneg]
  refine ⟨fun h k M hM ↦ ?_, fun h k M hM ↦ ?_⟩
  · have hN := cstarMatrix_map_nonneg_of_nonUnitalStarAlgHom
      e.symm.toNonUnitalStarAlgHom (h k M hM)
    rwa [show (M.map (e.toAlgEquiv.toLinearMap ∘ₗ φ)).map e.symm.toNonUnitalStarAlgHom =
      M.map φ by ext i j; simp] at hN
  · have hN := cstarMatrix_map_nonneg_of_nonUnitalStarAlgHom e.toNonUnitalStarAlgHom (h k M hM)
    rwa [show (M.map φ).map e.toNonUnitalStarAlgHom =
      M.map (e.toAlgEquiv.toLinearMap ∘ₗ φ) by ext i j; simp] at hN

section Decomposable

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Every completely positive map is decomposable. -/
theorem isDecomposable_of_isCompletelyPositive [Fintype m]
    {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ} (hφ : IsCompletelyPositive φ) :
    IsDecomposable φ := by
  classical
  obtain ⟨V, hV⟩ := (forall_map_cstarMatrix_nonneg_iff_exists_stinespringDilation φ).mp
    ((isCompletelyPositive_iff_forall_map_nonneg φ).mp hφ)
  let k := Fintype.card (n × (n × m))
  let e : n × (n × m) ≃ Fin k := Fintype.equivFin (n × (n × m))
  let V' : CStarMatrix (Fin k) m ℂ := ofMatrix (Matrix.of fun r β ↦ V (e.symm r) β)
  let Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ :=
    (reindexₐ ℂ ℂ e).toAlgEquiv.toLinearMap ∘ₗ
      (stinespringAmplify (n := n) (m := m)).toAlgHom.toLinearMap
  have hΦ_hom : VonNeumannAlgebra.IsNonUnitalStarHom Φ := by
    rw [VonNeumannAlgebra.isNonUnitalStarHom_iff]
    exact ⟨fun a ↦ by simp [Φ, map_star], fun a b ↦ by simp [Φ, map_mul]⟩
  refine (isDecomposable_iff φ).mpr ⟨k, V', Φ, hΦ_hom.isJordanStarHom, fun a ↦ ?_⟩
  rw [hV a]; ext α β
  simp only [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, V', Φ, LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv, AlgHom.toLinearMap_apply,
    StarAlgHom.coe_toAlgHom, reindexₐ_entry, ofMatrix_of_apply]
  rw [Fintype.sum_equiv e.symm _ (fun q ↦
    (∑ p : Fin k, star (V (e.symm p) α) * stinespringAmplify a (e.symm p) q) * V q β)
    (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun q _ ↦ congrArg (· * V q β) ?_
  exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm

private lemma isJordanStarHom_comp {A B C : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [Ring C] [StarRing C] [Algebra ℂ C]
    {Φ : B →ₗ[ℂ] C} {Ψ : A →ₗ[ℂ] B}
    (hΦ : VonNeumannAlgebra.IsJordanStarHom Φ) (hΨ : VonNeumannAlgebra.IsJordanStarHom Ψ) :
    VonNeumannAlgebra.IsJordanStarHom (Φ ∘ₗ Ψ) := by
  rw [VonNeumannAlgebra.isJordanStarHom_iff] at hΦ hΨ ⊢
  refine ⟨fun a ↦ by simp [hΦ.1, hΨ.1], fun a ha ↦ ?_⟩
  have hΨa : IsSelfAdjoint (Ψ a) := by rw [isSelfAdjoint_iff, ← hΨ.1 a, ha.star_eq]
  simp only [LinearMap.comp_apply]; rw [hΨ.2 a ha, hΦ.2 (Ψ a) hΨa]

private lemma isJordanStarHom_transposeLinearMap :
    VonNeumannAlgebra.IsJordanStarHom (transposeLinearMap n) := by
  have hanti : VonNeumannAlgebra.IsNonUnitalStarAntiHom (transposeLinearMap n) := by
    rw [VonNeumannAlgebra.isNonUnitalStarAntiHom_iff]
    exact ⟨fun a ↦ by ext i j; simp [transposeLinearMap_apply, CStarMatrix.star_apply,
      CStarMatrix.transpose_apply], fun a b ↦ by
      ext i j; simp [transposeLinearMap_apply, CStarMatrix.mul_apply, mul_comm]⟩
  exact hanti.isJordanStarHom

/-- Every completely co-positive map (`φ ∘ T` completely positive) is decomposable. -/
theorem isDecomposable_of_isCompletelyPositive_comp_transpose [Fintype m]
    {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ}
    (hφ : IsCompletelyPositive (φ ∘ₗ transposeLinearMap n)) : IsDecomposable φ := by
  obtain ⟨k, V, Φ, hΦ, hrepr⟩ :=
    (isDecomposable_iff _).mp (isDecomposable_of_isCompletelyPositive hφ)
  refine (isDecomposable_iff φ).mpr
    ⟨k, V, Φ ∘ₗ transposeLinearMap n, isJordanStarHom_comp hΦ isJordanStarHom_transposeLinearMap,
      fun a ↦ ?_⟩
  simpa only [LinearMap.comp_apply, transposeLinearMap_apply,
    CStarMatrix.transpose_transpose] using hrepr a.transpose

/-- Every decomposable map is positive. -/
theorem IsDecomposable.isPositiveMap [Fintype m]
    {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ} (hφ : IsDecomposable φ) :
    IsPositiveMap φ := by
  obtain ⟨k, V, Φ, hΦ, hrepr⟩ := (isDecomposable_iff φ).mp hφ
  rw [isPositiveMap_iff]; intro a ha; rw [hrepr a]
  exact nonneg_iff_posSemidef.mpr
    ((nonneg_iff_posSemidef.mp (hΦ.map_nonneg ha)).conjTranspose_mul_mul_same (ofMatrix.symm V))

private lemma isDecomposable_add {φ₁ φ₂ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ}
    (h₁ : IsDecomposable φ₁) (h₂ : IsDecomposable φ₂) : IsDecomposable (φ₁ + φ₂) := by
  obtain ⟨k₁, V₁, Φ₁, hΦ₁, hr₁⟩ := (isDecomposable_iff φ₁).mp h₁
  obtain ⟨k₂, V₂, Φ₂, hΦ₂, hr₂⟩ := (isDecomposable_iff φ₂).mp h₂
  let e : Fin k₁ ⊕ Fin k₂ ≃ Fin (k₁ + k₂) := finSumFinEquiv
  let block : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℂ :=
    { toFun := fun a ↦ ofMatrix (Matrix.of fun i j ↦ match i, j with
        | .inl i₁, .inl j₁ => Φ₁ a i₁ j₁ | .inr i₂, .inr j₂ => Φ₂ a i₂ j₂ | _, _ => 0)
      map_add' := fun a b ↦ by
        ext i j; cases i <;> cases j <;> simp [ofMatrix_of_apply, CStarMatrix.add_apply, map_add]
      map_smul' := fun c a ↦ by
        ext i j; cases i <;> cases j <;>
          simp [ofMatrix_of_apply, CStarMatrix.smul_apply, map_smul] }
  have hblk : ∀ a i j, block a i j = match i, j with
      | .inl i₁, .inl j₁ => Φ₁ a i₁ j₁ | .inr i₂, .inr j₂ => Φ₂ a i₂ j₂ | _, _ => 0 :=
    fun _ _ _ ↦ rfl
  have hblock : VonNeumannAlgebra.IsJordanStarHom block := by
    rw [VonNeumannAlgebra.isJordanStarHom_iff] at hΦ₁ hΦ₂ ⊢
    refine ⟨fun a ↦ ?_, fun a ha ↦ ?_⟩
    · ext i j; cases i <;> cases j <;> simp [CStarMatrix.star_apply, hblk, hΦ₁.1 a, hΦ₂.1 a]
    · ext i j; cases i <;> cases j <;>
        simp [CStarMatrix.mul_apply, Fintype.sum_sum_type, hblk, hΦ₁.2 a ha, hΦ₂.2 a ha]
  let Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) ℂ :=
    (reindexₐ ℂ ℂ e).toAlgEquiv.toLinearMap ∘ₗ block
  have hreind : VonNeumannAlgebra.IsJordanStarHom ((reindexₐ ℂ ℂ e :
      CStarMatrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℂ ≃⋆ₐ[ℂ]
        CStarMatrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) ℂ).toAlgEquiv.toLinearMap) := by
    rw [VonNeumannAlgebra.isJordanStarHom_iff]
    exact ⟨fun x ↦ by simp [map_star], fun x _ ↦ by simp [map_mul]⟩
  let V : CStarMatrix (Fin (k₁ + k₂)) m ℂ := ofMatrix (Matrix.of fun r β ↦ match e.symm r with
    | .inl r₁ => V₁ r₁ β | .inr r₂ => V₂ r₂ β)
  have hV : ∀ r γ, V r γ = match e.symm r with | .inl r₁ => V₁ r₁ γ | .inr r₂ => V₂ r₂ γ :=
    fun _ _ ↦ rfl
  refine (isDecomposable_iff (φ₁ + φ₂)).mpr
    ⟨k₁ + k₂, V, Φ, isJordanStarHom_comp hreind hblock, fun a ↦ ?_⟩
  rw [LinearMap.add_apply, hr₁ a, hr₂ a]; ext α β
  simp only [CStarMatrix.add_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, Φ,
    LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv, reindexₐ_entry]
  rw [Fintype.sum_equiv e.symm _ (fun q ↦
    (∑ p : Fin (k₁ + k₂), star (V p α) * block a (e.symm p) q) *
      (match q with | .inl r₁ => V₁ r₁ β | .inr r₂ => V₂ r₂ β)) (fun q ↦ by simp only [hV])]
  have hsum_p : ∀ q : Fin k₁ ⊕ Fin k₂,
      (∑ p : Fin (k₁ + k₂), star (V p α) * block a (e.symm p) q) =
      ∑ p : Fin k₁ ⊕ Fin k₂,
        star (match p with | .inl r₁ => V₁ r₁ α | .inr r₂ => V₂ r₂ α) * block a p q := fun q ↦
    Fintype.sum_equiv e.symm _ _ fun p ↦ by simp only [hV]
  simp_rw [hsum_p]; simp [Fintype.sum_sum_type, hblk]

/-- **Størmer central splitting**: `φ` is decomposable iff `φ = φ₁ + φ₂`
(`φ₁` CP, `φ₂ ∘ T` CP). -/
theorem isDecomposable_iff_exists_cp_add_ccp [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsDecomposable φ ↔ ∃ φ₁ φ₂ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ,
      IsCompletelyPositive φ₁ ∧ IsCompletelyPositive (φ₂ ∘ₗ transposeLinearMap n) ∧
        φ = φ₁ + φ₂ := by
  constructor
  · intro hφ
    obtain ⟨k, V, Φ, hΦ, hrepr⟩ := (isDecomposable_iff φ).mp hφ
    have hsplit : ∃ (σ₁ σ₂ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ),
        VonNeumannAlgebra.IsNonUnitalStarHom σ₁ ∧
          VonNeumannAlgebra.IsNonUnitalStarAntiHom σ₂ ∧ ∀ a, Φ a = σ₁ a + σ₂ a := by
      by_cases hcard : 2 ≤ Fintype.card n
      · let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
        let E : Fin (Fintype.card n) → Fin (Fintype.card n) → CStarMatrix n n ℂ :=
          fun i j ↦ stdBasis (e.symm i) (e.symm j)
        have hE : VonNeumannAlgebra.IsMatrixUnitSystem E := by
          rw [VonNeumannAlgebra.isMatrixUnitSystem_iff]
          refine ⟨fun i j ↦ star_stdBasis (e.symm i) (e.symm j),
            fun i j p q ↦ by simp [E, stdBasis_mul, e.symm.injective.eq_iff], ?_⟩
          simp only [E]; rw [Fintype.sum_equiv e.symm _ (fun r ↦ stdBasis r r) (fun _ ↦ rfl),
            ← one_eq_sum_stdBasis]
        obtain ⟨_, _, σ₁, σ₂, _, _, _, _, _, _, _, _, _, hσ₁, hσ₂, _, _, hsum⟩ :=
          hΦ.exists_central_splitting_of_matrixUnits hcard hE
        exact ⟨σ₁, σ₂, hσ₁, hσ₂, hsum⟩
      · have : Subsingleton n :=
          Fintype.card_le_one_iff_subsingleton.mp (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hcard))
        have hcomm : ∀ a b : CStarMatrix n n ℂ, a * b = b * a := fun a b ↦ by
          ext i j; simp only [CStarMatrix.mul_apply]
          exact Finset.sum_congr rfl fun r _ ↦ by
            rw [Subsingleton.elim i j, Subsingleton.elim r j, mul_comm]
        obtain ⟨_, _, σ₁, σ₂, _, _, _, _, _, _, _, _, _, hσ₁, hσ₂, _, _, hsum⟩ :=
          hΦ.exists_central_splitting_of_commute hcomm
        exact ⟨σ₁, σ₂, hσ₁, hσ₂, hsum⟩
    obtain ⟨σ₁, σ₂, hσ₁, hσ₂, hsum⟩ := hsplit
    refine ⟨conjLinearMap V ∘ₗ σ₁, conjLinearMap V ∘ₗ σ₂,
      isCompletelyPositive_conj_of_isCompletelyPositive V
        (isCompletelyPositive_of_isNonUnitalStarHom hσ₁), ?_, ?_⟩
    · have hanti_hom : VonNeumannAlgebra.IsNonUnitalStarHom (σ₂ ∘ₗ transposeLinearMap n) := by
        rw [VonNeumannAlgebra.isNonUnitalStarHom_iff]
        rw [VonNeumannAlgebra.isNonUnitalStarAntiHom_iff] at hσ₂
        refine ⟨fun a ↦ ?_, fun a b ↦ ?_⟩
        · have hst : (star a).transpose = star a.transpose := by
            ext i j; simp [CStarMatrix.star_apply, CStarMatrix.transpose_apply]
          simp [hst, hσ₂.1]
        · have hmul : (a * b).transpose = b.transpose * a.transpose := by
            ext i j; simp [CStarMatrix.transpose_apply, CStarMatrix.mul_apply, mul_comm]
          simp [hmul, hσ₂.2]
      have hcomp : (conjLinearMap V ∘ₗ σ₂) ∘ₗ transposeLinearMap n =
          conjLinearMap V ∘ₗ (σ₂ ∘ₗ transposeLinearMap n) := by ext a α β; rfl
      rw [hcomp]; exact isCompletelyPositive_conj_of_isCompletelyPositive V
        (isCompletelyPositive_of_isNonUnitalStarHom hanti_hom)
    · ext a; rw [LinearMap.add_apply, hrepr a, hsum a]
      simp [conjLinearMap, CStarMatrix.mul_add, CStarMatrix.add_mul]
  · rintro ⟨φ₁, φ₂, h₁, h₂, rfl⟩
    exact isDecomposable_add (isDecomposable_of_isCompletelyPositive h₁)
      (isDecomposable_of_isCompletelyPositive_comp_transpose h₂)

/-- The transpose map `transposeLinearMap n` is decomposable. -/
theorem isDecomposable_transposeLinearMap : IsDecomposable (transposeLinearMap n) := by
  apply isDecomposable_of_isCompletelyPositive_comp_transpose
  have hid : transposeLinearMap n ∘ₗ transposeLinearMap n = LinearMap.id := by ext a i j; simp
  rw [hid, isCompletelyPositive_iff_forall_map_nonneg]
  intro k M hM
  have hmap : M.map (LinearMap.id : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) = M := by
    ext r s i j; simp
  rwa [hmap]

/-- Strict inclusion `CP ⊊ D` of completely positive in decomposable maps when `Nontrivial n`. -/
theorem strict_inclusion_cp_ssubset_decomposable [Nontrivial n] :
    (∀ φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ,
        IsCompletelyPositive φ → IsDecomposable φ) ∧
      ∃ φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ,
        IsDecomposable φ ∧ ¬ IsCompletelyPositive φ := by
  refine ⟨fun _ h ↦ isDecomposable_of_isCompletelyPositive h,
    transposeLinearMap n, isDecomposable_transposeLinearMap, fun hcp ↦ ?_⟩
  have h := (isCompletelyPositive_iff_forall_map_nonneg (transposeLinearMap n)).mp hcp
  exact not_forall_map_transposeLinearMap_cstarMatrix_nonneg fun k M hM ↦ h k M hM

end Decomposable

/-- Complete positivity invariance under `*`: `φ : A → B` is CP iff `φ ∘ * : ConjOp ℂ A → B` is. -/
theorem completePositivity_under_star {A B : Type*}
    [CStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder A] [PartialOrder B]
    [StarOrderedRing A] [StarOrderedRing B] (φ : A →ₗ[ℂ] B) :
    IsCompletelyPositive φ ↔
      IsCompletelyPositive (φ ∘ₗ (starStarAlgEquiv (A := A)).toAlgEquiv.toLinearMap) :=
  (isCompletelyPositive_comp_starAlgEquiv_iff (starStarAlgEquiv (A := A)) φ).symm

/-- Complete positivity is preserved under precomposition with `transposeMulOpEquiv.symm`. -/
theorem completePositivity_under_transposeMulOp {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsCompletelyPositive φ ↔
      IsCompletelyPositive (φ ∘ₗ (transposeMulOpEquiv n).symm.toAlgEquiv.toLinearMap) :=
  (isCompletelyPositive_comp_starAlgEquiv_iff (transposeMulOpEquiv n).symm φ).symm

section ChoiRevisited

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Choi sum for `φ ∘ *` on standard matrix units `stdBasis j i` equals `choiFlatMatrix φ`. -/
theorem sum_kronecker_stdBasis_comp_starStarAlgEquiv_eq_choiFlatMatrix
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    ofMatrix (∑ i : n, ∑ j : n, ofMatrix.symm (star (stdBasis j i)) ⊗ₖ
      ofMatrix.symm ((φ ∘ₗ (starStarAlgEquiv (A := CStarMatrix n n ℂ)).toAlgEquiv.toLinearMap)
        (conjOp (stdBasis j i)))) = choiFlatMatrix φ := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [ofMatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, ofMatrix_symm_apply,
    star_stdBasis, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv,
    starStarAlgEquiv_apply, unconjOp_conjOp, stdBasis_apply, choiFlatMatrix_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro s _ hs; simp [hs]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro r _ hr; exact Finset.sum_eq_zero fun s _ ↦ by simp [hr]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Standard-basis characterization of complete positivity for `φ ∘ *`. -/
theorem choi_revisited_stdBasis (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsCompletelyPositive
        (φ ∘ₗ (starStarAlgEquiv (A := CStarMatrix n n ℂ)).toAlgEquiv.toLinearMap) ↔
      0 ≤ ofMatrix (∑ i : n, ∑ j : n, ofMatrix.symm (star (stdBasis j i)) ⊗ₖ
        ofMatrix.symm ((φ ∘ₗ (starStarAlgEquiv (A := CStarMatrix n n ℂ)).toAlgEquiv.toLinearMap)
          (conjOp (stdBasis j i)))) := by
  rw [sum_kronecker_stdBasis_comp_starStarAlgEquiv_eq_choiFlatMatrix,
    ← completePositivity_under_star, choi_theorem]

/-- Unitary basis-orbit characterization of complete positivity for `φ ∘ *`. -/
theorem choi_revisited_unitaryBasis (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    {U : CStarMatrix n n ℂ} (hU₁ : star U * U = 1) (hU₂ : U * star U = 1) :
    IsCompletelyPositive
        (φ ∘ₗ (starStarAlgEquiv (A := CStarMatrix n n ℂ)).toAlgEquiv.toLinearMap) ↔
      0 ≤ ofMatrix (∑ i : n, ∑ j : n, ofMatrix.symm (star (U * stdBasis j i * star U)) ⊗ₖ
        ofMatrix.symm ((φ ∘ₗ (starStarAlgEquiv (A := CStarMatrix n n ℂ)).toAlgEquiv.toLinearMap)
          (conjOp (U * stdBasis j i * star U)))) := by
  classical
  let conjU : CStarMatrix n n ℂ ≃⋆ₐ[ℂ] CStarMatrix n n ℂ :=
    { toFun := fun a ↦ U * a * star U
      invFun := fun a ↦ star U * a * U
      left_inv := fun a ↦ by
        calc star U * (U * a * star U) * U
            = (star U * U) * a * (star U * U) := by simp [mul_assoc]
          _ = a := by rw [hU₁, one_mul, mul_one]
      right_inv := fun a ↦ by
        calc U * (star U * a * U) * star U
            = (U * star U) * a * (U * star U) := by simp [mul_assoc]
          _ = a := by rw [hU₂, one_mul, mul_one]
      map_mul' := fun a b ↦ by
        calc U * (a * b) * star U
            = U * a * (star U * U) * b * star U := by rw [hU₁, mul_one]; simp [mul_assoc]
          _ = (U * a * star U) * (U * b * star U) := by simp [mul_assoc]
      map_add' := fun a b ↦ by simp [mul_add, add_mul]
      map_smul' := fun c a ↦ by simp
      map_star' := fun a ↦ by simp [star_mul, mul_assoc] }
  have hconjU : ∀ x, conjU x = U * x * star U := fun _ ↦ rfl
  let W : CStarMatrix (n × m) (n × m) ℂ := ofMatrix (ofMatrix.symm U ⊗ₖ (1 : Matrix m m ℂ))
  have hstarW : star W = ofMatrix (ofMatrix.symm (star U) ⊗ₖ (1 : Matrix m m ℂ)) := by
    ext ⟨i, α⟩ ⟨j, β⟩
    by_cases hαβ : α = β <;>
      simp [W, CStarMatrix.star_apply, Matrix.kroneckerMap_apply, eq_comm, hαβ]
  have hone : (ofMatrix.symm (1 : CStarMatrix n n ℂ) ⊗ₖ (1 : Matrix m m ℂ)) =
      ofMatrix.symm (1 : CStarMatrix (n × m) (n × m) ℂ) := by
    ext ⟨i, α⟩ ⟨j, β⟩; by_cases hi : i = j <;> by_cases hα : α = β <;>
      simp [Matrix.kroneckerMap_apply, Prod.mk.injEq, hi, hα]
  have hW₁ : W * star W = 1 := by
    apply ofMatrix.symm.injective
    rw [ofMatrix_symm_mul, hstarW, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      ← Matrix.mul_kronecker_mul, ← ofMatrix_symm_mul, hU₂, Matrix.mul_one, hone]
  have hW₂ : star W * W = 1 := by
    apply ofMatrix.symm.injective
    rw [ofMatrix_symm_mul, hstarW, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      ← Matrix.mul_kronecker_mul, ← ofMatrix_symm_mul, hU₁, Matrix.mul_one, hone]
  have hsum : ofMatrix (∑ i : n, ∑ j : n, ofMatrix.symm (star (U * stdBasis j i * star U)) ⊗ₖ
        ofMatrix.symm ((φ ∘ₗ (starStarAlgEquiv (A := CStarMatrix n n ℂ)).toAlgEquiv.toLinearMap)
          (conjOp (U * stdBasis j i * star U)))) =
      W * choiFlatMatrix (φ ∘ₗ conjU.toAlgEquiv.toLinearMap) * star W := by
    ext ⟨r, α⟩ ⟨s, β⟩
    have hst : ∀ i j : n, star (U * stdBasis j i * star U) = U * stdBasis i j * star U :=
      fun i j ↦ by simp [star_mul, mul_assoc]
    have hlhs : ∀ i j : n, (U * stdBasis i j * star U) r s = U r i * star U j s := fun i j ↦ by
      simp only [CStarMatrix.mul_apply, stdBasis_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · intro y _ hy; simp [Ne.symm hy]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    simp only [ofMatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, ofMatrix_symm_apply,
      hst, hlhs, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv,
      starStarAlgEquiv_apply, unconjOp_conjOp, CStarMatrix.mul_apply, Fintype.sum_prod_type,
      hstarW, Matrix.one_apply, choiFlatMatrix_apply, hconjU, W]
    rw [Finset.sum_comm (s := Finset.univ)]
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hW : IsUnit W := ⟨⟨W, star W, hW₁, hW₂⟩, rfl⟩
  rw [hsum, hW.star_right_conjugate_nonneg_iff, ← choi_theorem,
    isCompletelyPositive_comp_starAlgEquiv_iff conjU φ]
  exact (completePositivity_under_star φ).symm

/-- Basis-independent dual-space Choi characterization: `φ ∘ *` is CP iff `0 ≤ jcMatrix φ`. -/
theorem choi_revisited_jcMatrix (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsCompletelyPositive
        (φ ∘ₗ (starStarAlgEquiv (A := CStarMatrix n n ℂ)).toAlgEquiv.toLinearMap) ↔
      0 ≤ jcMatrix φ :=
  (completePositivity_under_star φ).symm.trans (isCompletelyPositive_iff_jcMatrix_nonneg φ)

end ChoiRevisited

end DecomposableAndChoiRevisited

/-! ### Section 2.3: Variations `CJ` vs `JC` and four-fold conjugate symmetry -/

section VariationsAndSymmetry

section PartialTranspose

variable {n m : Type*}

/-- Partial transpose on the first tensor factor `((i, α), (j, β)) ↦ ρ (j, α) (i, β)`. -/
def partialTransposeLeft (ρ : CStarMatrix (n × m) (n × m) ℂ) : CStarMatrix (n × m) (n × m) ℂ :=
  ofMatrix (Matrix.of fun (i, α) (j, β) ↦ ρ (j, α) (i, β))

/-- Definitional formula for `partialTransposeLeft`. -/
theorem partialTransposeLeft_def (ρ : CStarMatrix (n × m) (n × m) ℂ) :
    partialTransposeLeft ρ = ofMatrix (Matrix.of fun (i, α) (j, β) ↦ ρ (j, α) (i, β)) := by rfl

/-- Entrywise evaluation of `partialTransposeLeft ρ` at `((i, α), (j, β))`. -/
@[simp, grind =] theorem partialTransposeLeft_apply (ρ : CStarMatrix (n × m) (n × m) ℂ)
    (i j : n) (α β : m) : partialTransposeLeft ρ (i, α) (j, β) = ρ (j, α) (i, β) := by rfl

/-- Involution property `partialTransposeLeft (partialTransposeLeft ρ) = ρ`. -/
@[simp] theorem partialTransposeLeft_partialTransposeLeft (ρ : CStarMatrix (n × m) (n × m) ℂ) :
    partialTransposeLeft (partialTransposeLeft ρ) = ρ := by ext ⟨i, α⟩ ⟨j, β⟩; simp

/-- Partial transposition on the first factor sends `jamiolkowskiMatrix φ` to `jcMatrix φ`. -/
theorem partialTransposeLeft_jamiolkowskiMatrix [Fintype n] [DecidableEq n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    partialTransposeLeft (jamiolkowskiMatrix φ) = jcMatrix φ := by ext ⟨i, α⟩ ⟨j, β⟩; simp

/-- Partial transposition on the first factor sends `jcMatrix φ` to `jamiolkowskiMatrix φ`. -/
theorem partialTransposeLeft_jcMatrix [Fintype n] [DecidableEq n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    partialTransposeLeft (jcMatrix φ) = jamiolkowskiMatrix φ := by
  rw [← partialTransposeLeft_jamiolkowskiMatrix φ, partialTransposeLeft_partialTransposeLeft]

end PartialTranspose

section Eq14AndEq15

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Dual-space Hilbert–Schmidt pairing `(ρ, (a*)ᵀ ⊗ b) = tr[ρ (aᵀ ⊗ b*)]`. -/
noncomputable def hsInnerDualLeft (ρ : CStarMatrix (n × m) (n × m) ℂ)
    (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ) : ℂ :=
  hsInner ρ (ofMatrix (ofMatrix.symm (star a).transpose ⊗ₖ ofMatrix.symm b))

/-- Definitional formula for `hsInnerDualLeft`. -/
theorem hsInnerDualLeft_def (ρ : CStarMatrix (n × m) (n × m) ℂ)
    (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ) :
    hsInnerDualLeft ρ a b =
      hsInner ρ (ofMatrix (ofMatrix.symm (star a).transpose ⊗ₖ ofMatrix.symm b)) := by rfl

/-- Evaluation of `hsInnerDualLeft`. -/
@[simp, grind =] theorem hsInnerDualLeft_apply (ρ : CStarMatrix (n × m) (n × m) ℂ)
    (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ) :
    hsInnerDualLeft ρ a b =
      hsInner ρ (ofMatrix (ofMatrix.symm (star a).transpose ⊗ₖ ofMatrix.symm b)) := by rfl

variable [DecidableEq n]

/-- Hilbert–Schmidt pairing of `jamiolkowskiMatrix φ` with an unstarred tensor `a ⊗ b`:
`(J(φ), a ⊗ b) = (φ(a*), b)`. -/
theorem hsInner_jamiolkowskiMatrix_kronecker_noStar
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ) :
    hsInner (jamiolkowskiMatrix φ) (ofMatrix (ofMatrix.symm a ⊗ₖ ofMatrix.symm b)) =
      hsInner (φ (star a)) b := by
  simpa only [star_star] using hsInner_jamiolkowskiMatrix_kronecker φ (star a) b

/-- Conjugate-opposite Hilbert–Schmidt pairing of `jamiolkowskiMatrix φ` with `conjOp (a ⊗ b)`. -/
theorem hsInnerConjOp_jamiolkowskiMatrix
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ) :
    hsInnerConjOp (conjOp (jamiolkowskiMatrix φ))
        (conjOp (ofMatrix (ofMatrix.symm a ⊗ₖ ofMatrix.symm b))) =
      hsInnerConjOp (conjOp (φ (star a))) (conjOp b) := by
  rw [hsInnerConjOp_conjOp, hsInnerConjOp_conjOp, hsInner_jamiolkowskiMatrix_kronecker_noStar]

/-- Positivity of `jamiolkowskiMatrix φ` characterizes complete co-positivity `φ ∘ T`. -/
theorem jamiolkowskiMatrix_nonneg_iff_isCompletelyPositive_comp_transpose
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    0 ≤ jamiolkowskiMatrix φ ↔ IsCompletelyPositive (φ ∘ₗ transposeLinearMap n) := by
  rw [choi_theorem (φ ∘ₗ transposeLinearMap n),
    choiFlatMatrix_eq_jamiolkowskiMatrix_comp_transpose]
  have hcomp : (φ ∘ₗ transposeLinearMap n) ∘ₗ transposeLinearMap n = φ := by ext a α β; simp
  rw [hcomp]

/-- Evaluating `hsInnerDualLeft` on `jcMatrix φ` recovers the Hilbert–Schmidt pairing
`hsInner (φ a) b`. -/
theorem hsInnerDualLeft_jcMatrix (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ) :
    hsInnerDualLeft (jcMatrix φ) a b = hsInner (φ a) b := by
  rw [hsInnerDualLeft_apply, hsInner_apply, hsInner_apply]
  simp only [Fintype.sum_prod_type, ofMatrix_apply, Matrix.kroneckerMap_apply,
    ofMatrix_symm_apply, CStarMatrix.transpose_apply, CStarMatrix.star_apply, star_mul,
    star_star, jcMatrix_apply]
  have h1 : ∀ α β : m, (∑ i : n, ∑ j : n, a j i * φ (stdBasis j i) β α) = φ a β α := fun α β ↦ by
    conv_rhs => rw [matrix_eq_sum_stdBasis a]
    rw [Finset.sum_comm]; simp [map_sum, map_smul, CStarMatrix.sum_apply, CStarMatrix.smul_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  calc ∑ i : n, ∑ j : n, ∑ β : m, (star (b β α) * a j i) * φ (stdBasis j i) β α
      = ∑ i : n, ∑ β : m, ∑ j : n, star (b β α) * (a j i * φ (stdBasis j i) β α) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    _ = ∑ β : m, ∑ i : n, ∑ j : n,
          star (b β α) * (a j i * φ (stdBasis j i) β α) := Finset.sum_comm
    _ = ∑ β : m, star (b β α) * φ a β α :=
        Finset.sum_congr rfl fun β _ ↦ by simp_rw [← Finset.mul_sum, h1]

/-- Uniqueness of `jcMatrix φ` with respect to the pairing `hsInnerDualLeft`. -/
theorem eq_jcMatrix_of_forall_hsInnerDualLeft (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (ρ : CStarMatrix (n × m) (n × m) ℂ)
    (h : ∀ (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ),
      hsInnerDualLeft ρ a b = hsInner (φ a) b) : ρ = jcMatrix φ := by
  classical
  ext ⟨i, α⟩ ⟨j, β⟩
  have hunit : ofMatrix (ofMatrix.symm (star (stdBasis i j)).transpose ⊗ₖ
      ofMatrix.symm (stdBasis α β)) = stdBasis (i, α) (j, β) := by
    ext ⟨k, γ⟩ ⟨l, δ⟩
    simp only [ofMatrix_apply, Matrix.kroneckerMap_apply, ofMatrix_symm_apply,
      CStarMatrix.transpose_apply, star_stdBasis, stdBasis_apply]
    by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]
  have hρ := h (stdBasis i j) (stdBasis α β)
  rw [hsInnerDualLeft_apply, hunit, hsInner_apply_stdBasis, hsInner_apply_stdBasis] at hρ
  exact hρ.trans (jcMatrix_apply φ i j α β).symm

/-- Conjugate-opposite Hilbert–Schmidt identity for `hsInnerDualLeft (jcMatrix φ) a b`. -/
theorem hsInnerConjOp_hsInnerDualLeft_jcMatrix (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ) :
    star (hsInnerDualLeft (jcMatrix φ) a b) = hsInnerConjOp (conjOp (φ a)) (conjOp b) := by
  rw [hsInnerDualLeft_jcMatrix, hsInnerConjOp_conjOp]

/-- Starred-input evaluation of `hsInnerDualLeft (jcMatrix φ)`. -/
theorem hsInnerDualLeft_jcMatrix_star (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ) :
    hsInnerDualLeft (jcMatrix φ) (star a) b = hsInner (φ (star a)) b :=
  hsInnerDualLeft_jcMatrix φ (star a) b

end Eq14AndEq15

section FourFoldSymmetry

/-- Functorial lift `conjOpMap φ : ConjOp ℂ A →ₗ[ℂ] ConjOp ℂ B` (`x ↦ conjOp (φ x.unconjOp)`). -/
def conjOpMap {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (φ : A →ₗ[ℂ] B) : ConjOp ℂ A →ₗ[ℂ] ConjOp ℂ B where
  toFun x := conjOp (φ x.unconjOp)
  map_add' x y := by simp [map_add, conjOp_add]
  map_smul' c x := by
    apply ConjOp.ext; simp only [unconjOp_conjOp, unconjOp_smul, map_smul, RingHom.id_apply]

/-- Definitional formula for `conjOpMap`. -/
theorem conjOpMap_def {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (φ : A →ₗ[ℂ] B) :
    (conjOpMap φ : ConjOp ℂ A → ConjOp ℂ B) = fun x ↦ conjOp (φ x.unconjOp) := by rfl

/-- Evaluation of `conjOpMap φ` at `x`. -/
@[simp, grind =] theorem conjOpMap_apply {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B]
    [Algebra ℂ B] (φ : A →ₗ[ℂ] B) (x : ConjOp ℂ A) :
    conjOpMap φ x = conjOp (φ x.unconjOp) := by rfl

/-- Evaluation of `conjOpMap φ` at `conjOp a`. -/
theorem conjOpMap_conjOp {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (φ : A →ₗ[ℂ] B) (a : A) : conjOpMap φ (conjOp a) = conjOp (φ a) := by rfl

/-- Star-conjugated `ℂ`-linear map `starMap φ : a ↦ star (φ (star a))`. -/
def starMap {A B : Type*} [AddCommMonoid A] [AddCommMonoid B] [StarAddMonoid A]
    [StarAddMonoid B] [Module ℂ A] [Module ℂ B] [StarModule ℂ A] [StarModule ℂ B]
    (φ : A →ₗ[ℂ] B) : A →ₗ[ℂ] B where
  toFun a := star (φ (star a))
  map_add' a b := by simp [star_add, map_add]
  map_smul' c a := by simp [star_smul, map_smul]

/-- Definitional formula for `starMap`. -/
theorem starMap_def {A B : Type*} [AddCommMonoid A] [AddCommMonoid B] [StarAddMonoid A]
    [StarAddMonoid B] [Module ℂ A] [Module ℂ B] [StarModule ℂ A] [StarModule ℂ B]
    (φ : A →ₗ[ℂ] B) : (starMap φ : A → B) = fun a ↦ star (φ (star a)) := by rfl

/-- Evaluation of `starMap φ` at `a`. -/
@[simp, grind =] theorem starMap_apply {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [StarAddMonoid A] [StarAddMonoid B] [Module ℂ A] [Module ℂ B] [StarModule ℂ A]
    [StarModule ℂ B] (φ : A →ₗ[ℂ] B) (a : A) : starMap φ a = star (φ (star a)) := by rfl

/-- Involution property `starMap (starMap φ) = φ`. -/
@[simp] theorem starMap_starMap {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [StarAddMonoid A] [StarAddMonoid B] [Module ℂ A] [Module ℂ B] [StarModule ℂ A]
    [StarModule ℂ B] (φ : A →ₗ[ℂ] B) : starMap (starMap φ) = φ := by ext a; simp

/-- The flattened Choi matrix of `starMap φ` equals `star (choiFlatMatrix φ)`. -/
theorem choiFlatMatrix_starMap {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    choiFlatMatrix (starMap φ) = star (choiFlatMatrix φ) := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp [choiFlatMatrix_apply, CStarMatrix.star_apply, starMap_apply, star_stdBasis]

/-- Star-conjugation preserves and reflects complete positivity. -/
theorem isCompletelyPositive_starMap_iff {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder A] [PartialOrder B] [StarOrderedRing A]
    [StarOrderedRing B] (φ : A →ₗ[ℂ] B) :
    IsCompletelyPositive (starMap φ) ↔ IsCompletelyPositive φ := by
  have himpl : ∀ (ψ : A →ₗ[ℂ] B), IsCompletelyPositive ψ → IsCompletelyPositive (starMap ψ) := by
    intro ψ hψ; rw [isCompletelyPositive_iff_forall_map_nonneg] at hψ ⊢; intro k M hM
    obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    have hself : star (star X * X) = star X * X := by simp [star_mul]
    obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      (hψ k (star X * X) (star_mul_self_nonneg X))
    have hYself : star ((star X * X).map ψ) = (star X * X).map ψ := by
      rw [hY, star_mul, star_star]
    have hmap : (star X * X).map (starMap ψ) = star ((star X * X).map ψ) := by
      ext i j; have hconj := congrArg (fun Z ↦ Z j i) hself
      rw [CStarMatrix.star_apply] at hconj
      simp only [CStarMatrix.map_apply, starMap_apply, CStarMatrix.star_apply, hconj]
    rw [hmap, hYself, hY]; exact star_mul_self_nonneg _
  exact ⟨fun h ↦ by have h' := himpl (starMap φ) h; rwa [starMap_starMap] at h', himpl φ⟩

private lemma conjOpMap_eq_comp_starMap {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →ₗ[ℂ] B) :
    conjOpMap φ = (starStarAlgEquiv (A := B)).symm.toAlgEquiv.toLinearMap ∘ₗ
      (starMap φ ∘ₗ (starStarAlgEquiv (A := A)).toAlgEquiv.toLinearMap) := by
  ext x; simp [conjOpMap_apply, starMap_apply]

/-- Conjugate-opposite functoriality of complete positivity: `conjOpMap φ` is completely positive
if and only if `φ` is completely positive. -/
theorem isCompletelyPositive_conjOpMap_iff {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B] (φ : A →ₗ[ℂ] B) :
    IsCompletelyPositive (conjOpMap φ) ↔ IsCompletelyPositive φ := by
  rw [conjOpMap_eq_comp_starMap,
    isCompletelyPositive_starAlgEquiv_comp_iff (starStarAlgEquiv (A := B)).symm,
    isCompletelyPositive_comp_starAlgEquiv_iff (starStarAlgEquiv (A := A)),
    isCompletelyPositive_starMap_iff]

/-- Postcomposition with `starStarAlgEquiv.symm` preserves and reflects complete positivity. -/
theorem isCompletelyPositive_starStarAlgEquiv_comp_iff {A B : Type*} [CStarAlgebra A]
    [CStarAlgebra B] [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B]
    (φ : A →ₗ[ℂ] B) :
    IsCompletelyPositive ((starStarAlgEquiv (A := B)).symm.toAlgEquiv.toLinearMap ∘ₗ φ) ↔
      IsCompletelyPositive φ :=
  isCompletelyPositive_starAlgEquiv_comp_iff (starStarAlgEquiv (A := B)).symm φ

/-- Complete positivity of `φ ∘ₗ starStarAlgEquiv` is equivalent to complete positivity of
`starStarAlgEquiv.symm ∘ₗ φ`. -/
theorem isCompletelyPositive_comp_starStarAlgEquiv_iff_symm_comp {A B : Type*} [CStarAlgebra A]
    [CStarAlgebra B] [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B]
    (φ : A →ₗ[ℂ] B) :
    IsCompletelyPositive (φ ∘ₗ (starStarAlgEquiv (A := A)).toAlgEquiv.toLinearMap) ↔
      IsCompletelyPositive ((starStarAlgEquiv (A := B)).symm.toAlgEquiv.toLinearMap ∘ₗ φ) :=
  (completePositivity_under_star φ).symm.trans
    (isCompletelyPositive_starStarAlgEquiv_comp_iff φ).symm

/-- Complete positivity of `conjOpMap φ ∘ₗ starStarAlgEquiv.symm` is equivalent to complete
positivity of `φ ∘ₗ starStarAlgEquiv`. -/
theorem isCompletelyPositive_conjOpMap_comp_symm_iff {A B : Type*} [CStarAlgebra A]
    [CStarAlgebra B] [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B]
    (φ : A →ₗ[ℂ] B) :
    IsCompletelyPositive
        (conjOpMap φ ∘ₗ (starStarAlgEquiv (A := A)).symm.toAlgEquiv.toLinearMap) ↔
      IsCompletelyPositive (φ ∘ₗ (starStarAlgEquiv (A := A)).toAlgEquiv.toLinearMap) := by
  have hcomp : conjOpMap φ ∘ₗ (starStarAlgEquiv (A := A)).symm.toAlgEquiv.toLinearMap =
      (starStarAlgEquiv (A := B)).symm.toAlgEquiv.toLinearMap ∘ₗ starMap φ := by
    ext a; simp [conjOpMap_apply, starMap_apply]
  rw [hcomp, isCompletelyPositive_starStarAlgEquiv_comp_iff,
    isCompletelyPositive_starMap_iff, completePositivity_under_star]

end FourFoldSymmetry

end VariationsAndSymmetry

end Papers.arxiv_2211_16533
