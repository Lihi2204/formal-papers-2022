module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hader A. Elgendy, "On the irreducible
   representations of the Jordan triple system of $p \times q$ matrices", arXiv:2202.02517,
   https://arxiv.org/abs/2202.02517, DOI: https://doi.org/10.24330/ieja.1226320. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Papers.arxiv_2202_02517.MatrixUnits

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Matrix Algebra Isomorphism and Semisimplicity of the Universal Envelope

Standard block-matrix embedding
$\Theta : M_{p \times q}(F) \hookrightarrow M_{(p+q) \times (p+q)}(F)$ proving specialty of
$\mathcal{J}_{\mathbb{F}}$, proof of the algebra isomorphism
$\mathcal{U}(\mathcal{J}_{\mathbb{F}}) \cong M_{(p+q) \times (p+q)}(\mathbb{F})$ for $p, q > 1$
over any commutative ring with $2$ invertible, canonical unital structure with identity
$e = \sum_a A_{a,a}$, and semisimplicity of $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$ over fields in
which $2$ is invertible (in particular, fields of characteristic $0$).

## Main declarations

- `Papers.arxiv_2202_02517.stdMatrixHom`: the block-matrix Jordan triple homomorphism
  $X \mapsto \begin{pmatrix} 0 & X \\ X^t & 0 \end{pmatrix}$ from $M_{p \times q}(F)$ into
  $M_{(p+q) \times (p+q)}(F)$, together with `isJordanTripleHom_stdMatrixHom`,
  `stdMatrixHom_rectBasisUnit`, `stdMatrixHom_injective`, and `isSpecialJordanTriple_rectMatrix`.
- `Papers.arxiv_2202_02517.toMatrixHom`, `Papers.arxiv_2202_02517.fromMatrixHom`,
  `Papers.arxiv_2202_02517.universalEnvelopeEquivMatrix`: mutually inverse non-unital
  $F$-algebra homomorphisms and isomorphism
  $\mathcal{U}(\mathcal{J}_{\mathbb{F}}) \simeq_{\mathrm{nu},F} M_{(p+q) \times (p+q)}(F)$.
- `Papers.arxiv_2202_02517.envelopeOne`, `Papers.arxiv_2202_02517.envelopeRing`,
  `Papers.arxiv_2202_02517.envelopeAlgebra`,
  `Papers.arxiv_2202_02517.universalEnvelopeAlgEquivMatrix`: the multiplicative identity
  $e = \sum_a A_{a,a}$, the resulting unital $F$-algebra structure on
  $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$, and the unital $F$-algebra isomorphism
  $\mathcal{U}(\mathcal{J}_{\mathbb{F}}) \simeq_F M_{(p+q) \times (p+q)}(F)$.
- `Papers.arxiv_2202_02517.isSemisimpleRing_universalEnvelope`: semisimplicity of
  $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$ over any field with $2$ invertible and $p, q > 1$.

## Source correspondence

- `Jpqxx2New.tex` (`arXiv:2202.02517`):
  - Section 1 (specialty of $M_{p \times q}(\mathbb{F})$) — `stdMatrixHom`,
    `isJordanTripleHom_stdMatrixHom`, `stdMatrixHom_injective`,
    `isSpecialJordanTriple_rectMatrix`.
  - Theorem 3.1 — `toMatrixHom`, `fromMatrixHom`,
    `universalEnvelopeEquivMatrix`, `universalEnvelopeAlgEquivMatrix`.
  - Corollary 3.2 (semisimplicity of $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$) —
    `isSemisimpleRing_universalEnvelope`.

## Formalization Notes

None.
-/

open scoped NonUnitalAlgEquiv

public section

namespace Papers.arxiv_2202_02517

open Matrix

section StandardEmbedding

variable (F : Type*) [CommRing F] (p q : ℕ)

private def stdMatrixHomSum :
    Matrix (Fin p) (Fin q) F →ₗ[F] Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) F where
  toFun X := Matrix.fromBlocks 0 X Xᵀ 0
  map_add' X Y := by ext (i | j) (k | l) <;> simp
  map_smul' c X := by ext (i | j) (k | l) <;> simp

private theorem isJordanTripleHom_stdMatrixHomSum :
    IsJordanTripleHom (stdMatrixHomSum F p q) := by
  rw [isJordanTripleHom_iff]
  intro X Y Z
  rw [assocTriple_def]
  change Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) F) (rectTriple X Y Z) (rectTriple X Y Z)ᵀ 0 =
    Matrix.fromBlocks 0 X Xᵀ 0 * Matrix.fromBlocks 0 Y Yᵀ 0 * Matrix.fromBlocks 0 Z Zᵀ 0 +
      Matrix.fromBlocks 0 Z Zᵀ 0 * Matrix.fromBlocks 0 Y Yᵀ 0 * Matrix.fromBlocks 0 X Xᵀ 0
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, rectTriple_def,
    transpose_add, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  congr 1; exact add_comm _ _

private theorem stdMatrixHomSum_rectBasisUnit (i : Fin p) (j : Fin q) :
    stdMatrixHomSum F p q (rectBasisUnit F p q i j) =
      Matrix.single (Sum.inl i) (Sum.inr j) 1 + Matrix.single (Sum.inr j) (Sum.inl i) 1 := by
  ext (a | b) (c | d)
  · simp [stdMatrixHomSum]
  · simp [stdMatrixHomSum, Matrix.single_apply]
  · simp [stdMatrixHomSum, Matrix.single_apply, and_comm]
  · simp [stdMatrixHomSum]

/-- The canonical block-matrix Jordan triple homomorphism
$\Theta : M_{p \times q}(F) \to M_{(p+q) \times (p+q)}(F)$ sending
$X \mapsto \begin{pmatrix} O_{p \times p} & X \\ X^t & O_{q \times q} \end{pmatrix}$. -/
def stdMatrixHom :
    Matrix (Fin p) (Fin q) F →ₗ[F] Matrix (Fin (p + q)) (Fin (p + q)) F :=
  (Matrix.reindexAlgEquiv F F finSumFinEquiv).toLinearMap.comp (stdMatrixHomSum F p q)

/-- Evaluation of `stdMatrixHom` on a matrix $X$ as a reindexed block matrix. -/
theorem stdMatrixHom_apply (X : Matrix (Fin p) (Fin q) F) :
    stdMatrixHom F p q X =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 X Xᵀ 0) := by rfl

/-- Entry evaluation of `stdMatrixHom` on the upper-right $p \times q$ block. -/
@[simp]
theorem stdMatrixHom_apply_castAdd_natAdd (X : Matrix (Fin p) (Fin q) F) (i : Fin p) (j : Fin q) :
    stdMatrixHom F p q X (Fin.castAdd q i) (Fin.natAdd p j) = X i j := by
  rw [stdMatrixHom_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp

/-- Entry evaluation of `stdMatrixHom` on the lower-left $q \times p$ block. -/
@[simp]
theorem stdMatrixHom_apply_natAdd_castAdd (X : Matrix (Fin p) (Fin q) F) (j : Fin q) (i : Fin p) :
    stdMatrixHom F p q X (Fin.natAdd p j) (Fin.castAdd q i) = X i j := by
  rw [stdMatrixHom_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp

/-- Entry evaluation of `stdMatrixHom` on the upper-left $p \times p$ block. -/
@[simp]
theorem stdMatrixHom_apply_castAdd_castAdd (X : Matrix (Fin p) (Fin q) F) (i k : Fin p) :
    stdMatrixHom F p q X (Fin.castAdd q i) (Fin.castAdd q k) = 0 := by
  rw [stdMatrixHom_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp

/-- Entry evaluation of `stdMatrixHom` on the lower-right $q \times q$ block. -/
@[simp]
theorem stdMatrixHom_apply_natAdd_natAdd (X : Matrix (Fin p) (Fin q) F) (j l : Fin q) :
    stdMatrixHom F p q X (Fin.natAdd p j) (Fin.natAdd p l) = 0 := by
  rw [stdMatrixHom_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp

/-- Action of `stdMatrixHom` on a basis unit:
$\Theta(E_{i,j}) = \mathbb{E}_{i, p+j} + \mathbb{E}_{p+j, i}$. -/
theorem stdMatrixHom_rectBasisUnit (i : Fin p) (j : Fin q) :
    stdMatrixHom F p q (rectBasisUnit F p q i j) =
      Matrix.single (Fin.castAdd q i) (Fin.natAdd p j) 1 +
        Matrix.single (Fin.natAdd p j) (Fin.castAdd q i) 1 := by
  ext a b
  rw [stdMatrixHom_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hsum := congrFun (congrFun (stdMatrixHomSum_rectBasisUnit F p q i j)
    (finSumFinEquiv.symm a)) (finSumFinEquiv.symm b)
  change (stdMatrixHomSum F p q (rectBasisUnit F p q i j)) _ _ = _
  rw [hsum]
  simp only [Matrix.add_apply, Matrix.single_apply, finSumFinEquiv.eq_symm_apply,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- `stdMatrixHom` is a Jordan triple homomorphism into $(M_{(p+q) \times (p+q)}(F))_-$. -/
theorem isJordanTripleHom_stdMatrixHom : IsJordanTripleHom (stdMatrixHom F p q) := by
  rw [isJordanTripleHom_iff]
  intro X Y Z
  have h := congrArg (Matrix.reindexAlgEquiv F F finSumFinEquiv)
    ((isJordanTripleHom_iff _).mp (isJordanTripleHom_stdMatrixHomSum F p q) X Y Z)
  simpa only [stdMatrixHom, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, assocTriple_def,
    map_add, map_mul] using h

/-- `stdMatrixHom` is injective. -/
theorem stdMatrixHom_injective : Function.Injective (stdMatrixHom F p q) := by
  intro X Y hXY
  ext i j
  have h := congrFun (congrFun hXY (Fin.castAdd q i)) (Fin.natAdd p j)
  simpa only [stdMatrixHom_apply_castAdd_natAdd] using h

/-- The rectangular matrix Jordan triple system $M_{p \times q}(F)$ is special. -/
theorem isSpecialJordanTriple_rectMatrix : IsSpecialJordanTriple F p q := by
  rw [isSpecialJordanTriple_iff]
  exact ⟨Matrix (Fin (p + q)) (Fin (p + q)) F, inferInstance, inferInstance, stdMatrixHom F p q,
    isJordanTripleHom_stdMatrixHom F p q, stdMatrixHom_injective F p q⟩

/-- The lifted non-unital $F$-algebra homomorphism
$\mathcal{U}(\mathcal{J}_{\mathbb{F}}) \to_{\mathrm{nu},F} M_{(p+q) \times (p+q)}(F)$ induced by
`stdMatrixHom`. -/
noncomputable def toMatrixHom :
    UniversalEnvelope F p q →ₙₐ[F] Matrix (Fin (p + q)) (Fin (p + q)) F :=
  liftNonUnitalAlgHom F p q (stdMatrixHom F p q) (isJordanTripleHom_stdMatrixHom F p q)

/-- Evaluating `toMatrixHom` on a generator `gen i j`. -/
@[simp]
theorem toMatrixHom_gen (i : Fin p) (j : Fin q) :
    toMatrixHom F p q (gen F p q i j) =
      Matrix.single (Fin.castAdd q i) (Fin.natAdd p j) 1 +
        Matrix.single (Fin.natAdd p j) (Fin.castAdd q i) 1 := by
  rw [toMatrixHom, liftNonUnitalAlgHom_gen, stdMatrixHom_rectBasisUnit]

/-- Evaluating `toMatrixHom` on `iota M`. -/
@[simp]
theorem toMatrixHom_iota (M : Matrix (Fin p) (Fin q) F) :
    toMatrixHom F p q (iota F p q M) = stdMatrixHom F p q M := by
  rw [toMatrixHom, liftNonUnitalAlgHom_iota]

end StandardEmbedding

section EnvelopeOneDef

variable (F : Type*) [CommRing F] {p q : ℕ}

/-- The multiplicative identity element $e = \sum_{a} A_{a,a} \in
\mathcal{U}(\mathcal{J}_{\mathbb{F}})$ for $p, q > 1$. -/
noncomputable def envelopeOne (hp : 1 < p) (hq : 1 < q) : UniversalEnvelope F p q :=
  ∑ a : Fin (p + q), matUnit F hp hq a a

/-- Definitional formula for `envelopeOne`. -/
theorem envelopeOne_def (hp : 1 < p) (hq : 1 < q) :
    envelopeOne F hp hq = ∑ a : Fin (p + q), matUnit F hp hq a a := by rfl

private theorem single_mul_single_eq {n : Type*} [Fintype n] [DecidableEq n] (a b c d : n) :
    (Matrix.single a b (1 : F)) * (Matrix.single c d (1 : F)) =
      if b = c then Matrix.single a d 1 else 0 := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.single_apply]
  split_ifs with hbc
  · subst hbc
    rw [Finset.sum_eq_single b]
    · by_cases hra : a = r <;> by_cases hds : d = s <;> simp [hra, hds]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · apply Finset.sum_eq_zero
    intro k _
    by_cases hbk : b = k
    · subst hbk; simp [Ne.symm hbc]
    · simp [hbk]

private theorem castAdd_ne_natAdd (i : Fin p) (j : Fin q) :
    Fin.castAdd q i ≠ Fin.natAdd p j := by
  intro h
  have hval := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

private theorem toMatrixHom_gen_sq (i : Fin p) (j : Fin q) :
    toMatrixHom F p q (gen F p q i j * gen F p q i j) =
      Matrix.single (Fin.castAdd q i) (Fin.castAdd q i) 1 +
        Matrix.single (Fin.natAdd p j) (Fin.natAdd p j) 1 := by
  have hne := castAdd_ne_natAdd i j
  rw [map_mul, toMatrixHom_gen, mul_add, add_mul, add_mul,
    single_mul_single_eq, single_mul_single_eq, single_mul_single_eq, single_mul_single_eq]
  simp [hne, Ne.symm hne, add_comm]

end EnvelopeOneDef

section Isomorphism

variable (F : Type*) [CommRing F] [Invertible (2 : F)] {p q : ℕ}

private theorem toMatrixHom_matUnit_zero [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q)
    (b : Fin (p + q)) :
    toMatrixHom F p q (matUnit F hp hq (Fin.castAdd q 0) b) =
      Matrix.single (Fin.castAdd q 0) b 1 := by
  let j1 : Fin q := ⟨1, hq⟩
  have hj1 : j1 ≠ 0 := by intro h; exact absurd (congrArg Fin.val h) (by simp [j1])
  have hne01 : Fin.natAdd p (0 : Fin q) ≠ Fin.natAdd p j1 := by
    intro h
    apply hj1
    exact Fin.ext (by have hv := congrArg Fin.val h; simp only [Fin.val_natAdd] at hv; omega)
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) b
  · by_cases hi : i = 0
    · subst hi
      rw [matUnit_zero_zero hp hq hj1, mul_assoc (gen F p q 0 0 * gen F p q 0 0), map_mul,
        toMatrixHom_gen_sq, toMatrixHom_gen_sq, mul_add, add_mul, add_mul,
        single_mul_single_eq, single_mul_single_eq, single_mul_single_eq, single_mul_single_eq]
      simp [castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm, hne01]
    · have hne0i : Fin.castAdd q (0 : Fin p) ≠ Fin.castAdd q i := by
        intro h; exact hi (Fin.castAdd_inj.mp h).symm
      rw [matUnit_castAdd_castAdd_of_ne hp hq (Ne.symm hi), map_mul, toMatrixHom_gen,
        toMatrixHom_gen, mul_add, add_mul, add_mul,
        single_mul_single_eq, single_mul_single_eq, single_mul_single_eq, single_mul_single_eq]
      simp [castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm, hne0i]
  · by_cases hj : j = 0
    · subst hj
      rw [matUnit_zero_natAdd_zero hp hq hj1, map_mul, toMatrixHom_gen_sq, toMatrixHom_gen,
        mul_add, add_mul, add_mul,
        single_mul_single_eq, single_mul_single_eq, single_mul_single_eq, single_mul_single_eq]
      simp [castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm, hne01.symm]
    · have hne0j : Fin.natAdd p (0 : Fin q) ≠ Fin.natAdd p j := by
        intro h
        apply hj
        exact Fin.ext (by have hv := congrArg Fin.val h; simp only [Fin.val_natAdd] at hv; omega)
      rw [matUnit_castAdd_natAdd_of_ne hp hq (by simp [hj]), map_mul, toMatrixHom_gen_sq,
        toMatrixHom_gen, mul_add, add_mul, add_mul,
        single_mul_single_eq, single_mul_single_eq, single_mul_single_eq, single_mul_single_eq]
      simp [castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm, hne0j]

private theorem toMatrixHom_matUnit_to_zero [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q)
    (a : Fin (p + q)) :
    toMatrixHom F p q (matUnit F hp hq a (Fin.castAdd q 0)) =
      Matrix.single a (Fin.castAdd q 0) 1 := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
  · by_cases hi : i = 0
    · subst hi; exact toMatrixHom_matUnit_zero F hp hq (Fin.castAdd q 0)
    · have hnei0 : Fin.castAdd q i ≠ Fin.castAdd q (0 : Fin p) := by
        intro h; exact hi (Fin.castAdd_inj.mp h)
      rw [matUnit_castAdd_castAdd_of_ne hp hq hi, map_mul, toMatrixHom_gen, toMatrixHom_gen,
        mul_add, add_mul, add_mul,
        single_mul_single_eq, single_mul_single_eq, single_mul_single_eq, single_mul_single_eq]
      simp [castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm, hnei0]
  · rw [matUnit_natAdd_castAdd, map_add, map_neg, toMatrixHom_matUnit_zero F hp hq (Fin.natAdd p j),
      toMatrixHom_gen, neg_add_cancel_left]

/-- `toMatrixHom` maps every matrix unit $A_{a,b}$ to the standard matrix unit
$\mathbb{E}_{a,b} \in M_{(p+q) \times (p+q)}(F)$. -/
theorem toMatrixHom_matUnit (hp : 1 < p) (hq : 1 < q) (a b : Fin (p + q)) :
    toMatrixHom F p q (matUnit F hp hq a b) = Matrix.single a b 1 := by
  have : NeZero p := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  have hprod : matUnit F hp hq a b =
      matUnit F hp hq a (Fin.castAdd q 0) * matUnit F hp hq (Fin.castAdd q 0) b := by
    rw [matUnit_mul]; simp
  rw [hprod, map_mul, toMatrixHom_matUnit_to_zero, toMatrixHom_matUnit_zero, single_mul_single_eq]
  simp

/-- The inverse non-unital $F$-algebra homomorphism
$M_{(p+q) \times (p+q)}(F) \to_{\mathrm{nu},F} \mathcal{U}(\mathcal{J}_{\mathbb{F}})$ sending
$M \mapsto \sum_{a,b} M_{a,b} A_{a,b}$. -/
noncomputable def fromMatrixHom (hp : 1 < p) (hq : 1 < q) :
    Matrix (Fin (p + q)) (Fin (p + q)) F →ₙₐ[F] UniversalEnvelope F p q where
  toFun M := ∑ a : Fin (p + q), ∑ b : Fin (p + q), M a b • matUnit F hp hq a b
  map_zero' := by simp
  map_add' M N := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, MonoidHom.id_apply]
  map_mul' M N := by
    symm
    calc
      (∑ a, ∑ b, M a b • matUnit F hp hq a b) * (∑ c, ∑ d, N c d • matUnit F hp hq c d)
        = ∑ a, ∑ b, ∑ c, ∑ d,
            (M a b * N c d) • (matUnit F hp hq a b * matUnit F hp hq c d) := by
          simp_rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          simp_rw [smul_mul_assoc, mul_smul_comm, ← mul_smul]
      _ = ∑ a, ∑ b, ∑ c, ∑ d,
            if b = c then (M a b * N c d) • matUnit F hp hq a d else 0 := by
          simp only [matUnit_mul hp hq, smul_ite, smul_zero]
      _ = ∑ a, ∑ d, ∑ b, (M a b * N b d) • matUnit F hp hq a d := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          trans ∑ b, ∑ d, ∑ c, if b = c then (M a b * N c d) • matUnit F hp hq a d else 0
          · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            exact Finset.sum_comm
      _ = ∑ a, ∑ d, (M * N) a d • matUnit F hp hq a d := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Matrix.mul_apply, Finset.sum_smul]

/-- Evaluation of `fromMatrixHom` on a matrix $M$. -/
theorem fromMatrixHom_apply (hp : 1 < p) (hq : 1 < q) (M : Matrix (Fin (p + q)) (Fin (p + q)) F) :
    fromMatrixHom F hp hq M = ∑ a : Fin (p + q), ∑ b : Fin (p + q), M a b • matUnit F hp hq a b :=
  by rfl

/-- Evaluating `fromMatrixHom` on a standard matrix unit $\mathbb{E}_{a,b}$. -/
@[simp]
theorem fromMatrixHom_single (hp : 1 < p) (hq : 1 < q) (a b : Fin (p + q)) :
    fromMatrixHom F hp hq (Matrix.single a b 1) = matUnit F hp hq a b := by
  rw [fromMatrixHom_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [Ne.symm hb']
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro a' _ ha'
    apply Finset.sum_eq_zero; intro b' _; simp [Ne.symm ha']
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- The composition `fromMatrixHom ∘ toMatrixHom` is the identity on
$\mathcal{U}(\mathcal{J}_{\mathbb{F}})$. -/
theorem fromMatrixHom_toMatrixHom (hp : 1 < p) (hq : 1 < q) (u : UniversalEnvelope F p q) :
    fromMatrixHom F hp hq (toMatrixHom F p q u) = u := by
  have hcomp : (fromMatrixHom F hp hq).comp (toMatrixHom F p q) =
      NonUnitalAlgHom.id F (UniversalEnvelope F p q) := by
    apply nonUnitalAlgHom_ext
    intro i j
    rw [NonUnitalAlgHom.comp_apply, toMatrixHom_gen, map_add,
      fromMatrixHom_single, fromMatrixHom_single, ← gen_eq_matUnit_add hp hq i j]
    rfl
  exact DFunLike.congr_fun hcomp u

/-- The composition `toMatrixHom ∘ fromMatrixHom` is the identity on
$M_{(p+q) \times (p+q)}(F)$. -/
theorem toMatrixHom_fromMatrixHom (hp : 1 < p) (hq : 1 < q)
    (M : Matrix (Fin (p + q)) (Fin (p + q)) F) :
    toMatrixHom F p q (fromMatrixHom F hp hq M) = M := by
  rw [fromMatrixHom_apply, map_sum]
  ext r s
  simp only [map_sum, map_smul, toMatrixHom_matUnit F hp hq, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hb; simp [hb]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [ha]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- **Main Isomorphism**: for $p, q > 1$ over any commutative ring $F$ in which $2$ is invertible,
the universal associative envelope $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$ is isomorphic as a
non-unital $F$-algebra to $M_{(p+q) \times (p+q)}(F)$. -/
noncomputable def universalEnvelopeEquivMatrix (hp : 1 < p) (hq : 1 < q) :
    UniversalEnvelope F p q ≃ₙₐ[F] Matrix (Fin (p + q)) (Fin (p + q)) F where
  toFun := toMatrixHom F p q
  invFun := fromMatrixHom F hp hq
  left_inv := fromMatrixHom_toMatrixHom F hp hq
  right_inv := toMatrixHom_fromMatrixHom F hp hq
  map_mul' := map_mul (toMatrixHom F p q)
  map_add' := map_add (toMatrixHom F p q)
  map_smul' := map_smul (toMatrixHom F p q)

/-- Forward evaluation of `universalEnvelopeEquivMatrix`. -/
@[simp]
theorem universalEnvelopeEquivMatrix_apply (hp : 1 < p) (hq : 1 < q)
    (u : UniversalEnvelope F p q) :
    universalEnvelopeEquivMatrix F hp hq u = toMatrixHom F p q u := by rfl

/-- Inverse evaluation of `universalEnvelopeEquivMatrix`. -/
@[simp]
theorem universalEnvelopeEquivMatrix_symm_apply (hp : 1 < p) (hq : 1 < q)
    (M : Matrix (Fin (p + q)) (Fin (p + q)) F) :
    (universalEnvelopeEquivMatrix F hp hq).symm M = fromMatrixHom F hp hq M := by rfl

/-- `fromMatrixHom` maps the identity matrix $1$ to `envelopeOne`. -/
theorem fromMatrixHom_one (hp : 1 < p) (hq : 1 < q) :
    fromMatrixHom F hp hq 1 = envelopeOne F hp hq := by
  rw [fromMatrixHom_apply, envelopeOne_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- `toMatrixHom` maps `envelopeOne` to the identity matrix $1$. -/
@[simp]
theorem toMatrixHom_envelopeOne (hp : 1 < p) (hq : 1 < q) :
    toMatrixHom F p q (envelopeOne F hp hq) = 1 := by
  rw [← fromMatrixHom_one F hp hq, toMatrixHom_fromMatrixHom]

/-- `envelopeOne` is a left multiplicative identity in $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$. -/
theorem envelopeOne_mul (hp : 1 < p) (hq : 1 < q) (u : UniversalEnvelope F p q) :
    envelopeOne F hp hq * u = u := by
  apply (universalEnvelopeEquivMatrix F hp hq).injective
  simp [toMatrixHom_envelopeOne]

/-- `envelopeOne` is a right multiplicative identity in $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$. -/
theorem mul_envelopeOne (hp : 1 < p) (hq : 1 < q) (u : UniversalEnvelope F p q) :
    u * envelopeOne F hp hq = u := by
  apply (universalEnvelopeEquivMatrix F hp hq).injective
  simp [toMatrixHom_envelopeOne]

/-- The canonical unital `Ring` structure on $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$ for
$p, q > 1$, with multiplicative identity `envelopeOne` and the same addition and multiplication. -/
@[instance_reducible] noncomputable def envelopeRing (hp : 1 < p) (hq : 1 < q) :
    Ring (UniversalEnvelope F p q) where
  __ := (inferInstance : NonUnitalRing (UniversalEnvelope F p q))
  one := envelopeOne F hp hq
  one_mul := envelopeOne_mul F hp hq
  mul_one := mul_envelopeOne F hp hq

/-- The canonical unital `Algebra F` structure on $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$ for
$p, q > 1$, extending `envelopeRing` with the same $F$-scalar multiplication. -/
@[instance_reducible] noncomputable def envelopeAlgebra (hp : 1 < p) (hq : 1 < q) :
    @Algebra F (UniversalEnvelope F p q) _ (envelopeRing F hp hq).toSemiring :=
  have hmul : ∀ c d : F, (c * d) • envelopeOne F hp hq =
      (c • envelopeOne F hp hq) * (d • envelopeOne F hp hq) := fun c d ↦ by
    rw [smul_mul_assoc, mul_smul_comm, mul_envelopeOne, ← mul_smul]
  have hcomm : ∀ (c : F) (u : UniversalEnvelope F p q),
      (c • envelopeOne F hp hq) * u = u * (c • envelopeOne F hp hq) := fun c u ↦ by
    rw [smul_mul_assoc, mul_smul_comm, envelopeOne_mul, mul_envelopeOne]
  have hsmul : ∀ (c : F) (u : UniversalEnvelope F p q),
      c • u = (c • envelopeOne F hp hq) * u := fun c u ↦ by
    rw [smul_mul_assoc, envelopeOne_mul]
  let _ : Ring (UniversalEnvelope F p q) := envelopeRing F hp hq
  { smul := (· • ·)
    algebraMap :=
      { toFun := fun c ↦ c • envelopeOne F hp hq
        map_one' := one_smul F (envelopeOne F hp hq)
        map_mul' := hmul
        map_zero' := zero_smul F (envelopeOne F hp hq)
        map_add' := fun c d ↦ add_smul c d (envelopeOne F hp hq) }
    commutes' := hcomm
    smul_def' := hsmul }

/-- The unital $F$-algebra isomorphism
$\mathcal{U}(\mathcal{J}_{\mathbb{F}}) \simeq_F M_{(p+q) \times (p+q)}(F)$ with respect to
`envelopeRing` and `envelopeAlgebra`. -/
noncomputable def universalEnvelopeAlgEquivMatrix (hp : 1 < p) (hq : 1 < q) :
    @AlgEquiv F (UniversalEnvelope F p q) (Matrix (Fin (p + q)) (Fin (p + q)) F) _
      (envelopeRing F hp hq).toSemiring _ (envelopeAlgebra F hp hq) _ :=
  have hcomm : ∀ c : F, toMatrixHom F p q (c • envelopeOne F hp hq) =
      algebraMap F (Matrix (Fin (p + q)) (Fin (p + q)) F) c := fun c ↦ by
    rw [map_smul, toMatrixHom_envelopeOne, Algebra.algebraMap_eq_smul_one]
  let _ : Ring (UniversalEnvelope F p q) := envelopeRing F hp hq
  let _ : Algebra F (UniversalEnvelope F p q) := envelopeAlgebra F hp hq
  { toFun := toMatrixHom F p q
    invFun := fromMatrixHom F hp hq
    left_inv := fromMatrixHom_toMatrixHom F hp hq
    right_inv := toMatrixHom_fromMatrixHom F hp hq
    map_mul' := map_mul (toMatrixHom F p q)
    map_add' := map_add (toMatrixHom F p q)
    commutes' := hcomm }

end Isomorphism

section Semisimplicity

/-- The universal associative envelope $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$ of the rectangular
matrix Jordan triple system $M_{p \times q}(F)$ ($p, q > 1$) is a semisimple ring whenever $F$ is
a field in which $2$ is invertible (in particular, any field of characteristic $0$). -/
theorem isSemisimpleRing_universalEnvelope (F : Type*) [Field F] [Invertible (2 : F)]
    {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    @IsSemisimpleRing (UniversalEnvelope F p q) (envelopeRing F hp hq) := by
  let _ : Ring (UniversalEnvelope F p q) := envelopeRing F hp hq
  let _ : Algebra F (UniversalEnvelope F p q) := envelopeAlgebra F hp hq
  exact (universalEnvelopeAlgEquivMatrix F hp hq).symm.toRingEquiv.isSemisimpleRing

end Semisimplicity

end Papers.arxiv_2202_02517
