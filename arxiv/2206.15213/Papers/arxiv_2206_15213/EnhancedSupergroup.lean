module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Wang, "Levi-type Schur-Sergeev duality
   for general linear super groups", arXiv:2206.15213, https://arxiv.org/abs/2206.15213, DOI:
   https://doi.org/10.1142/s0219498823502328. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Superalgebra.CategoricalSupergeometry.FunctorOfPoints
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Enhanced General Linear Supergroup and Enhanced Tensor Space Decomposition

Formalization of the supergroup functors `GL(m|n)` and `G̃ = GL(m|n) × G_m`, the natural
block-matrix monomorphisms of `G̃` into `GL(m+1|n)` and `GL(m|n+1)`, the enhanced natural
representation on `V ⊕ R v`, and the direct sum decomposition of the `r`-th tensor power of the
enhanced vector space into support and weight subspaces, under standard Lean axioms.

## Main declarations

- `StdIdx`, `stdIsOdd`, `EnhIdx`, `enhVecIdx`, `inclStdIdx`, `enhIsOdd`, `enhIdxEquivEven`,
  `enhIdxEquivOdd`: standard and enhanced index sets, parities, order-preserving inclusion, and
  block-ordered equivalences.
- `glSupergroupFunctor`, `tildeGFunctor`, `tildeGEmbedEvenNatTrans`, `tildeGEmbedOddNatTrans`,
  `tildeGAction`, `tildeGMulAction`: functor-of-points realizations of `GL(m|n)` and
  `G̃ = GL(m|n) × G_m`, injective natural transformations into `GL(m+1|n)` and `GL(m|n+1)`, and
  the left action on enhanced column vectors.
- `stdTensorBasis`, `enhTensorBasis`, `enhSupport`, `enhRestrict`, `enhIndexOf`, `enhBasisVec`,
  `enhParityTuple`, `prefixFinset`, `enhSubspaceI`, `enhSubspaceL`,
  `enhSubspaceL_eq_iSup_enhSubspaceI`, `isInternal_enhSubspaceI`, `isInternal_enhSubspaceL`,
  `enhSubspaceIEquiv`, `enhSubspacePrefixEquiv`, `enhSubspaceIProj`, `enhSubspaceLProj`:
  bases, index encodings, internal direct sum decompositions, canonical equivalences, and
  projections on enhanced tensor space.
-/

namespace Papers.arxiv_2206_15213

open CategoryTheory PaperLib PaperLib.Superalgebra

public section

/-! ### Index sets and parities -/

section Indices

/-- Standard index set `{0, ..., m + n - 1}` for the `(m | n)`-dimensional superspace. -/
abbrev StdIdx (m n : ℕ) : Type := Fin (m + n)

/-- Parity predicate on `StdIdx m n`: even (`false`) for `< m`, odd (`true`) for `≥ m`. -/
def stdIsOdd (m n : ℕ) (i : StdIdx m n) : Bool := decide (m ≤ i.val)

/-- Definitional equation for `stdIsOdd`. -/
theorem stdIsOdd_def (m n : ℕ) (i : StdIdx m n) : stdIsOdd m n i = decide (m ≤ i.val) := by
  rfl

/-- `stdIsOdd m n i = true` iff `m ≤ i.val`. -/
@[simp, grind =] theorem stdIsOdd_eq_true_iff (m n : ℕ) (i : StdIdx m n) :
    stdIsOdd m n i = true ↔ m ≤ i.val := by
  simp [stdIsOdd]

/-- `stdIsOdd m n i = false` iff `i.val < m`. -/
@[simp, grind =] theorem stdIsOdd_eq_false_iff (m n : ℕ) (i : StdIdx m n) :
    stdIsOdd m n i = false ↔ i.val < m := by
  simp [stdIsOdd]

/-- Enhanced index set `{0, ..., m + n}` placing the enhanced basis index between even and odd
standard indices. -/
abbrev EnhIdx (m n : ℕ) : Type := Fin (m + 1 + n)

/-- The distinguished index `m` in `EnhIdx m n` corresponding to the enhanced basis vector `v`. -/
def enhVecIdx (m n : ℕ) : EnhIdx m n := ⟨m, by omega⟩

/-- Value of `enhVecIdx m n` as a natural number. -/
@[simp, grind =] theorem enhVecIdx_val (m n : ℕ) : (enhVecIdx m n).val = m := by
  rfl

/-- Strictly order-preserving inclusion of `StdIdx m n` into `EnhIdx m n` skipping `enhVecIdx m n`.
-/
def inclStdIdx (m n : ℕ) : StdIdx m n ↪o EnhIdx m n :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ if h : i.val < m then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)
    (fun i j hij ↦ by
      have hlt : i.val < j.val := hij
      dsimp only
      split_ifs <;> exact Fin.mk_lt_mk.mpr (by omega))

/-- Underlying natural number value of `inclStdIdx m n i`. -/
theorem inclStdIdx_val (m n : ℕ) (i : StdIdx m n) :
    (inclStdIdx m n i).val = if i.val < m then i.val else i.val + 1 := by
  change (if h : i.val < m then (⟨i.val, _⟩ : EnhIdx m n) else ⟨i.val + 1, _⟩).val = _
  split_ifs <;> rfl

/-- `inclStdIdx` leaves indices `< m` unchanged. -/
@[simp, grind =] theorem inclStdIdx_val_of_lt {m n : ℕ} {i : StdIdx m n} (h : i.val < m) :
    (inclStdIdx m n i).val = i.val := by
  rw [inclStdIdx_val, ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]

/-- `inclStdIdx` shifts indices `≥ m` up by `1`. -/
@[simp, grind =] theorem inclStdIdx_val_of_ge {m n : ℕ} {i : StdIdx m n} (h : m ≤ i.val) :
    (inclStdIdx m n i).val = i.val + 1 := by
  rw [inclStdIdx_val, ite_eq_right_iff.mpr (fun hlt ↦ by omega)]

/-- The image of `inclStdIdx m n` avoids `enhVecIdx m n`. -/
@[simp] theorem inclStdIdx_ne_enhVecIdx (m n : ℕ) (i : StdIdx m n) :
    inclStdIdx m n i ≠ enhVecIdx m n := by
  intro h
  have hv := congr_arg Fin.val h
  rw [inclStdIdx_val, enhVecIdx_val] at hv
  split_ifs at hv <;> omega

/-- `enhVecIdx m n` is not in the image of `inclStdIdx m n`. -/
@[simp] theorem enhVecIdx_ne_inclStdIdx (m n : ℕ) (i : StdIdx m n) :
    enhVecIdx m n ≠ inclStdIdx m n i :=
  (inclStdIdx_ne_enhVecIdx m n i).symm

/-- Partial inverse to `inclStdIdx m n` defined on indices `j ≠ enhVecIdx m n`. -/
def projStdIdx {m n : ℕ} (j : EnhIdx m n) (hj : j ≠ enhVecIdx m n) : StdIdx m n :=
  if h : j.val < m then ⟨j.val, by omega⟩
  else ⟨j.val - 1, by
    have hne : j.val ≠ m := fun heq ↦ hj (Fin.ext heq)
    omega⟩

/-- Underlying natural number value of `projStdIdx j hj`. -/
theorem projStdIdx_val {m n : ℕ} (j : EnhIdx m n) (hj : j ≠ enhVecIdx m n) :
    (projStdIdx j hj).val = if j.val < m then j.val else j.val - 1 := by
  change (if h : j.val < m then (⟨j.val, _⟩ : StdIdx m n) else ⟨j.val - 1, _⟩).val = _
  split_ifs <;> rfl

/-- `inclStdIdx` followed by `projStdIdx` is the identity on `StdIdx m n`. -/
@[simp, grind =] theorem projStdIdx_inclStdIdx (m n : ℕ) (i : StdIdx m n) :
    projStdIdx (inclStdIdx m n i) (inclStdIdx_ne_enhVecIdx m n i) = i := by
  apply Fin.ext
  rw [projStdIdx_val, inclStdIdx_val]
  split_ifs <;> omega

/-- `projStdIdx` followed by `inclStdIdx` recovers any `j ≠ enhVecIdx m n`. -/
@[simp, grind =] theorem inclStdIdx_projStdIdx {m n : ℕ} (j : EnhIdx m n)
    (hj : j ≠ enhVecIdx m n) : inclStdIdx m n (projStdIdx j hj) = j := by
  apply Fin.ext
  have hne : j.val ≠ m := fun heq ↦ hj (Fin.ext heq)
  rw [inclStdIdx_val, projStdIdx_val]
  split_ifs <;> omega

/-- Parity predicate on `EnhIdx m n` parameterized by the parity `vOdd` of the enhanced vector. -/
def enhIsOdd (m n : ℕ) (vOdd : Bool) (j : EnhIdx m n) : Bool :=
  if j.val < m then false else if j.val = m then vOdd else true

/-- Definitional equation for `enhIsOdd`. -/
theorem enhIsOdd_def (m n : ℕ) (vOdd : Bool) (j : EnhIdx m n) :
    enhIsOdd m n vOdd j = if j.val < m then false else if j.val = m then vOdd else true := by
  rfl

/-- The parity of `enhVecIdx m n` is `vOdd`. -/
@[simp, grind =] theorem enhIsOdd_enhVecIdx (m n : ℕ) (vOdd : Bool) :
    enhIsOdd m n vOdd (enhVecIdx m n) = vOdd := by
  simp [enhIsOdd]

/-- `enhIsOdd` restricts along `inclStdIdx` to `stdIsOdd`. -/
@[simp, grind =] theorem enhIsOdd_inclStdIdx (m n : ℕ) (vOdd : Bool) (i : StdIdx m n) :
    enhIsOdd m n vOdd (inclStdIdx m n i) = stdIsOdd m n i := by
  rw [enhIsOdd_def, inclStdIdx_val, stdIsOdd_def]
  split_ifs <;> simp_all <;> omega

/-- Block-ordered equivalence `EnhIdx m n ≃ (Fin m ⊕ Unit) ⊕ Fin n` for an even enhanced vector,
matching the ordering `(0..m-1, v, m..m+n-1)`. -/
def enhIdxEquivEven (m n : ℕ) : EnhIdx m n ≃ (Fin m ⊕ Unit) ⊕ Fin n where
  toFun j :=
    if h1 : j.val < m then Sum.inl (Sum.inl ⟨j.val, h1⟩)
    else if h2 : j.val = m then Sum.inl (Sum.inr ())
    else Sum.inr ⟨j.val - (m + 1), by omega⟩
  invFun
    | Sum.inl (Sum.inl i) => ⟨i.val, by omega⟩
    | Sum.inl (Sum.inr ()) => enhVecIdx m n
    | Sum.inr k => ⟨m + 1 + k.val, by omega⟩
  left_inv j := by
    apply Fin.ext
    dsimp only
    split_ifs <;> simp [enhVecIdx] <;> omega
  right_inv
    | Sum.inl (Sum.inl i) => by simp [i.isLt]
    | Sum.inl (Sum.inr ()) => by simp [enhVecIdx]
    | Sum.inr k => by
        dsimp only
        split_ifs
        · omega
        · omega
        · congr 1; apply Fin.ext; dsimp only; omega

/-- `enhIdxEquivEven` sends `enhVecIdx m n` to `Sum.inl (Sum.inr ())`. -/
@[simp, grind =] theorem enhIdxEquivEven_enhVecIdx (m n : ℕ) :
    enhIdxEquivEven m n (enhVecIdx m n) = Sum.inl (Sum.inr ()) := by
  simp [enhIdxEquivEven, enhVecIdx]

/-- Inverse of `enhIdxEquivEven` on `Sum.inl (Sum.inr ())`. -/
@[simp, grind =] theorem enhIdxEquivEven_symm_inl_inr (m n : ℕ) :
    (enhIdxEquivEven m n).symm (Sum.inl (Sum.inr ())) = enhVecIdx m n := by
  rfl

/-- Inverse of `enhIdxEquivEven` on `Sum.inl (Sum.inl i)`. -/
@[simp, grind =] theorem enhIdxEquivEven_symm_inl_inl (m n : ℕ) (i : Fin m) :
    (enhIdxEquivEven m n).symm (Sum.inl (Sum.inl i)) = inclStdIdx m n (Fin.castAdd n i) := by
  apply Fin.ext
  change i.val = (inclStdIdx m n (Fin.castAdd n i)).val
  rw [inclStdIdx_val_of_lt i.isLt]
  rfl

/-- Inverse of `enhIdxEquivEven` on `Sum.inr k`. -/
@[simp, grind =] theorem enhIdxEquivEven_symm_inr (m n : ℕ) (k : Fin n) :
    (enhIdxEquivEven m n).symm (Sum.inr k) = inclStdIdx m n (Fin.natAdd m k) := by
  apply Fin.ext
  change m + 1 + k.val = (inclStdIdx m n (Fin.natAdd m k)).val
  rw [inclStdIdx_val_of_ge (by simp)]
  simp only [Fin.val_natAdd]; omega

/-- `enhIdxEquivEven` sends `inclStdIdx m n (Fin.castAdd n i)` to `Sum.inl (Sum.inl i)`. -/
@[simp, grind =] theorem enhIdxEquivEven_inclStdIdx_castAdd (m n : ℕ) (i : Fin m) :
    enhIdxEquivEven m n (inclStdIdx m n (Fin.castAdd n i)) = Sum.inl (Sum.inl i) := by
  rw [← enhIdxEquivEven_symm_inl_inl, Equiv.apply_symm_apply]

/-- `enhIdxEquivEven` sends `inclStdIdx m n (Fin.natAdd m k)` to `Sum.inr k`. -/
@[simp, grind =] theorem enhIdxEquivEven_inclStdIdx_natAdd (m n : ℕ) (k : Fin n) :
    enhIdxEquivEven m n (inclStdIdx m n (Fin.natAdd m k)) = Sum.inr k := by
  rw [← enhIdxEquivEven_symm_inr, Equiv.apply_symm_apply]

/-- Parity compatibility of `enhIdxEquivEven` when the enhanced vector is even. -/
theorem enhIsOdd_false_eq_isRight_enhIdxEquivEven (m n : ℕ) (j : EnhIdx m n) :
    enhIsOdd m n false j = (enhIdxEquivEven m n j).isRight := by
  rw [enhIsOdd_def]
  change _ = (if h1 : j.val < m then (Sum.inl (Sum.inl ⟨j.val, h1⟩) : (Fin m ⊕ Unit) ⊕ Fin n)
    else if h2 : j.val = m then Sum.inl (Sum.inr ())
    else Sum.inr ⟨j.val - (m + 1), by omega⟩).isRight
  split_ifs <;> rfl

/-- Block-ordered equivalence `EnhIdx m n ≃ Fin m ⊕ (Unit ⊕ Fin n)` for an odd enhanced vector,
matching the ordering `(0..m-1, v, m..m+n-1)`. -/
def enhIdxEquivOdd (m n : ℕ) : EnhIdx m n ≃ Fin m ⊕ (Unit ⊕ Fin n) where
  toFun j :=
    if h1 : j.val < m then Sum.inl ⟨j.val, h1⟩
    else if h2 : j.val = m then Sum.inr (Sum.inl ())
    else Sum.inr (Sum.inr ⟨j.val - (m + 1), by omega⟩)
  invFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr (Sum.inl ()) => enhVecIdx m n
    | Sum.inr (Sum.inr k) => ⟨m + 1 + k.val, by omega⟩
  left_inv j := by
    apply Fin.ext
    dsimp only
    split_ifs <;> simp [enhVecIdx] <;> omega
  right_inv
    | Sum.inl i => by simp [i.isLt]
    | Sum.inr (Sum.inl ()) => by simp [enhVecIdx]
    | Sum.inr (Sum.inr k) => by
        dsimp only
        split_ifs
        · omega
        · omega
        · congr 2; apply Fin.ext; dsimp only; omega

/-- `enhIdxEquivOdd` sends `enhVecIdx m n` to `Sum.inr (Sum.inl ())`. -/
@[simp, grind =] theorem enhIdxEquivOdd_enhVecIdx (m n : ℕ) :
    enhIdxEquivOdd m n (enhVecIdx m n) = Sum.inr (Sum.inl ()) := by
  simp [enhIdxEquivOdd, enhVecIdx]

/-- Inverse of `enhIdxEquivOdd` on `Sum.inr (Sum.inl ())`. -/
@[simp, grind =] theorem enhIdxEquivOdd_symm_inr_inl (m n : ℕ) :
    (enhIdxEquivOdd m n).symm (Sum.inr (Sum.inl ())) = enhVecIdx m n := by
  rfl

/-- Inverse of `enhIdxEquivOdd` on `Sum.inl i`. -/
@[simp, grind =] theorem enhIdxEquivOdd_symm_inl (m n : ℕ) (i : Fin m) :
    (enhIdxEquivOdd m n).symm (Sum.inl i) = inclStdIdx m n (Fin.castAdd n i) := by
  apply Fin.ext
  change i.val = (inclStdIdx m n (Fin.castAdd n i)).val
  rw [inclStdIdx_val_of_lt i.isLt]
  rfl

/-- Inverse of `enhIdxEquivOdd` on `Sum.inr (Sum.inr k)`. -/
@[simp, grind =] theorem enhIdxEquivOdd_symm_inr_inr (m n : ℕ) (k : Fin n) :
    (enhIdxEquivOdd m n).symm (Sum.inr (Sum.inr k)) = inclStdIdx m n (Fin.natAdd m k) := by
  apply Fin.ext
  change m + 1 + k.val = (inclStdIdx m n (Fin.natAdd m k)).val
  rw [inclStdIdx_val_of_ge (by simp)]
  simp only [Fin.val_natAdd]; omega

/-- `enhIdxEquivOdd` sends `inclStdIdx m n (Fin.castAdd n i)` to `Sum.inl i`. -/
@[simp, grind =] theorem enhIdxEquivOdd_inclStdIdx_castAdd (m n : ℕ) (i : Fin m) :
    enhIdxEquivOdd m n (inclStdIdx m n (Fin.castAdd n i)) = Sum.inl i := by
  rw [← enhIdxEquivOdd_symm_inl, Equiv.apply_symm_apply]

/-- `enhIdxEquivOdd` sends `inclStdIdx m n (Fin.natAdd m k)` to `Sum.inr (Sum.inr k)`. -/
@[simp, grind =] theorem enhIdxEquivOdd_inclStdIdx_natAdd (m n : ℕ) (k : Fin n) :
    enhIdxEquivOdd m n (inclStdIdx m n (Fin.natAdd m k)) = Sum.inr (Sum.inr k) := by
  rw [← enhIdxEquivOdd_symm_inr_inr, Equiv.apply_symm_apply]

/-- Parity compatibility of `enhIdxEquivOdd` when the enhanced vector is odd. -/
theorem enhIsOdd_true_eq_isRight_enhIdxEquivOdd (m n : ℕ) (j : EnhIdx m n) :
    enhIsOdd m n true j = (enhIdxEquivOdd m n j).isRight := by
  rw [enhIsOdd_def]
  change _ = (if h1 : j.val < m then (Sum.inl ⟨j.val, h1⟩ : Fin m ⊕ (Unit ⊕ Fin n))
    else if h2 : j.val = m then Sum.inr (Sum.inl ())
    else Sum.inr (Sum.inr ⟨j.val - (m + 1), by omega⟩)).isRight
  split_ifs <;> rfl

end Indices

/-! ### Supergroups `GL(m|n)` and `G̃ = GL(m|n) × G_m` -/

section Supergroups

universe u

variable (R : Type u) [CommRing R]

/-- The general linear supergroup functor `GL(m|n)` over `R`. -/
abbrev glSupergroupFunctor (m n : ℕ) : CommSuperAlgCat.{u} R ⥤ GrpCat.{u} :=
  CommSuperAlgCat.generalLinearSupergroupFunctor.{0, u} R (Fin m) (Fin n)

/-- Underlying group of `T`-points of the enhanced supergroup `G̃ = GL(m|n) × G_m`. -/
abbrev TildeGGroup (m n : ℕ) (T : CommSuperAlgCat.{u} R) : Type u :=
  (Superalgebra.EvenSupermatrix T.grading (Fin m) (Fin n))ˣ × (↥(T.grading 0))ˣ

/-- The enhanced supergroup functor `G̃ = GL(m|n) × G_m` sending a supercommutative
`R`-superalgebra `T` to `(EvenSupermatrix T.grading (Fin m) (Fin n))ˣ × (↥(T.grading 0))ˣ`. -/
@[expose] def tildeGFunctor (m n : ℕ) : CommSuperAlgCat.{u} R ⥤ GrpCat.{u} where
  obj T := GrpCat.of (TildeGGroup R m n T)
  map f := GrpCat.ofHom <|
    MonoidHom.prodMap
      (Units.map (Superalgebra.EvenSupermatrix.mapGradedAlgHom f.hom).toMonoidHom)
      (Units.map f.hom.gradeZeroAlgHom.toMonoidHom)
  map_id T := by
    apply GrpCat.hom_ext
    rw [GrpCat.hom_ofHom, GrpCat.hom_id, CommSuperAlgCat.hom_id,
      Superalgebra.EvenSupermatrix.mapGradedAlgHom_id]
    ext ⟨u, a⟩ : 1
    exact Prod.ext (Units.ext rfl) (Units.ext rfl)
  map_comp f g := by
    apply GrpCat.hom_ext
    rw [GrpCat.hom_ofHom, GrpCat.hom_comp, GrpCat.hom_ofHom, GrpCat.hom_ofHom,
      CommSuperAlgCat.hom_comp, Superalgebra.EvenSupermatrix.mapGradedAlgHom_comp]
    ext ⟨u, a⟩ : 1
    exact Prod.ext (Units.ext rfl) (Units.ext rfl)

/-- Object evaluation of `tildeGFunctor R m n`. -/
@[grind =] theorem tildeGFunctor_obj (m n : ℕ) (T : CommSuperAlgCat.{u} R) :
    (tildeGFunctor R m n).obj T = GrpCat.of (TildeGGroup R m n T) := rfl

/-- Morphism action of `tildeGFunctor R m n`. -/
@[simp, grind =] theorem tildeGFunctor_map_hom (m n : ℕ) {A B : CommSuperAlgCat.{u} R}
    (f : A ⟶ B) :
    ((tildeGFunctor R m n).map f).hom =
      MonoidHom.prodMap
        (Units.map (Superalgebra.EvenSupermatrix.mapGradedAlgHom f.hom).toMonoidHom)
        (Units.map f.hom.gradeZeroAlgHom.toMonoidHom) := rfl

/-- Multiplicative block embedding of `EvenSupermatrix T.grading (Fin m) (Fin n) × ↥(T.grading 0)`
into `EvenSupermatrix T.grading (Fin m ⊕ Unit) (Fin n)`, inserting the scalar in the
`(Sum.inr (), Sum.inr ())` corner of the `P` block. -/
def tildeGEmbedEvenMonoidHom (m n : ℕ) (T : CommSuperAlgCat.{u} R) :
    Superalgebra.EvenSupermatrix T.grading (Fin m) (Fin n) × ↥(T.grading 0) →*
      Superalgebra.EvenSupermatrix T.grading (Fin m ⊕ Unit) (Fin n) where
  toFun p :=
    { P := Matrix.fromBlocks p.1.P 0 0 (Matrix.of fun _ _ ↦ p.2)
      Q := Matrix.of fun i j ↦ match i with | Sum.inl i => p.1.Q i j | Sum.inr () => 0
      R := Matrix.of fun i j ↦ match j with | Sum.inl j => p.1.R i j | Sum.inr () => 0
      S := p.1.S }
  map_one' := by
    apply Superalgebra.EvenSupermatrix.toMatrix_injective
    ext ((i | ⟨⟩) | k) ((j | ⟨⟩) | l) : 1 <;>
      simp [Superalgebra.EvenSupermatrix.toMatrix_def, Matrix.one_apply]
  map_mul' p₁ p₂ := by
    apply Superalgebra.EvenSupermatrix.toMatrix_injective
    ext ((i | ⟨⟩) | k) ((j | ⟨⟩) | l) : 1 <;>
      simp [Superalgebra.EvenSupermatrix.toMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Underlying matrix blocks of `tildeGEmbedEvenMonoidHom`. -/
theorem tildeGEmbedEvenMonoidHom_apply (m n : ℕ) (T : CommSuperAlgCat.{u} R)
    (p : Superalgebra.EvenSupermatrix T.grading (Fin m) (Fin n) × ↥(T.grading 0)) :
    tildeGEmbedEvenMonoidHom R m n T p =
      { P := Matrix.fromBlocks p.1.P 0 0 (Matrix.of fun _ _ ↦ p.2)
        Q := Matrix.of fun i j ↦ match i with | Sum.inl i => p.1.Q i j | Sum.inr () => 0
        R := Matrix.of fun i j ↦ match j with | Sum.inl j => p.1.R i j | Sum.inr () => 0
        S := p.1.S } := by
  rfl

/-- Group homomorphism embedding `G̃(T)` into `GL(m+1|n)(T)`. -/
def tildeGEmbedEvenHom (m n : ℕ) (T : CommSuperAlgCat.{u} R) :
    TildeGGroup R m n T →*
      (Superalgebra.EvenSupermatrix T.grading (Fin m ⊕ Unit) (Fin n))ˣ :=
  (Units.map (tildeGEmbedEvenMonoidHom R m n T)).comp MulEquiv.prodUnits.symm.toMonoidHom

/-- Underlying even supermatrix of `tildeGEmbedEvenHom`. -/
@[simp, grind =] theorem coe_tildeGEmbedEvenHom (m n : ℕ) (T : CommSuperAlgCat.{u} R)
    (ga : TildeGGroup R m n T) :
    (tildeGEmbedEvenHom R m n T ga :
      Superalgebra.EvenSupermatrix T.grading (Fin m ⊕ Unit) (Fin n)) =
      tildeGEmbedEvenMonoidHom R m n T (ga.1, ga.2) := by
  rfl

/-- `tildeGEmbedEvenHom` is injective. -/
theorem tildeGEmbedEvenHom_injective (m n : ℕ) (T : CommSuperAlgCat.{u} R) :
    Function.Injective (tildeGEmbedEvenHom R m n T) := by
  intro ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ h
  have hval := congr_arg Units.val h
  simp only [coe_tildeGEmbedEvenHom, tildeGEmbedEvenMonoidHom_apply] at hval
  have hP := congr_arg Superalgebra.EvenSupermatrix.P hval
  have hQ := congr_arg Superalgebra.EvenSupermatrix.Q hval
  have hR := congr_arg Superalgebra.EvenSupermatrix.R hval
  have hS := congr_arg Superalgebra.EvenSupermatrix.S hval
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · apply Superalgebra.EvenSupermatrix.toMatrix_injective
    ext (i | k) (j | l) : 1
    · simpa [Superalgebra.EvenSupermatrix.toMatrix_def] using
        congr_arg Subtype.val (congr_fun (congr_fun hP (Sum.inl i)) (Sum.inl j))
    · simpa [Superalgebra.EvenSupermatrix.toMatrix_def] using
        congr_arg Subtype.val (congr_fun (congr_fun hQ (Sum.inl i)) l)
    · simpa [Superalgebra.EvenSupermatrix.toMatrix_def] using
        congr_arg Subtype.val (congr_fun (congr_fun hR k) (Sum.inl j))
    · simpa [Superalgebra.EvenSupermatrix.toMatrix_def] using
        congr_arg Subtype.val (congr_fun (congr_fun hS k) l)
  · simpa using congr_fun (congr_fun hP (Sum.inr ())) (Sum.inr ())

/-- Natural block-matrix monomorphism `G̃ ⟶ GL(m+1|n)` for an even enhanced vector. -/
def tildeGEmbedEvenNatTrans (m n : ℕ) :
    tildeGFunctor R m n ⟶
      CommSuperAlgCat.generalLinearSupergroupFunctor.{0, u} R (Fin m ⊕ Unit) (Fin n) where
  app T := GrpCat.ofHom (tildeGEmbedEvenHom R m n T)
  naturality {A B} f := by
    apply GrpCat.hom_ext
    ext ⟨u, a⟩ : 1
    apply Units.ext
    apply Superalgebra.EvenSupermatrix.toMatrix_injective
    change (tildeGEmbedEvenMonoidHom R m n B
        (Superalgebra.EvenSupermatrix.mapGradedAlgHom f.hom u.val, f.hom.gradeZeroAlgHom a.val) :
        Superalgebra.EvenSupermatrix B.grading (Fin m ⊕ Unit) (Fin n)).toMatrix =
      (Superalgebra.EvenSupermatrix.mapGradedAlgHom f.hom
        (tildeGEmbedEvenMonoidHom R m n A (u.val, a.val))).toMatrix
    rw [Superalgebra.EvenSupermatrix.toMatrix_mapGradedAlgHom]
    ext ((i | ⟨⟩) | k) ((j | ⟨⟩) | l) : 1 <;>
      simp [tildeGEmbedEvenMonoidHom_apply, Superalgebra.EvenSupermatrix.toMatrix_def,
        Superalgebra.EvenSupermatrix.mapGradedAlgHom_P,
        Superalgebra.EvenSupermatrix.mapGradedAlgHom_Q,
        Superalgebra.EvenSupermatrix.mapGradedAlgHom_R,
        Superalgebra.EvenSupermatrix.mapGradedAlgHom_S]

/-- Component of `tildeGEmbedEvenNatTrans` at `T`. -/
@[simp, grind =] theorem tildeGEmbedEvenNatTrans_app (m n : ℕ) (T : CommSuperAlgCat.{u} R) :
    (tildeGEmbedEvenNatTrans R m n).app T = GrpCat.ofHom (tildeGEmbedEvenHom R m n T) := by
  rfl

/-- Every component of `tildeGEmbedEvenNatTrans` is injective. -/
theorem tildeGEmbedEvenNatTrans_app_injective (m n : ℕ) (T : CommSuperAlgCat.{u} R) :
    Function.Injective ((tildeGEmbedEvenNatTrans R m n).app T) :=
  tildeGEmbedEvenHom_injective R m n T

/-- Multiplicative block embedding of `EvenSupermatrix T.grading (Fin m) (Fin n) × ↥(T.grading 0)`
into `EvenSupermatrix T.grading (Fin m) (Unit ⊕ Fin n)`, inserting the scalar in the
`(Sum.inl (), Sum.inl ())` corner of the `S` block. -/
def tildeGEmbedOddMonoidHom (m n : ℕ) (T : CommSuperAlgCat.{u} R) :
    Superalgebra.EvenSupermatrix T.grading (Fin m) (Fin n) × ↥(T.grading 0) →*
      Superalgebra.EvenSupermatrix T.grading (Fin m) (Unit ⊕ Fin n) where
  toFun p :=
    { P := p.1.P
      Q := Matrix.of fun i j ↦ match j with | Sum.inl () => 0 | Sum.inr j => p.1.Q i j
      R := Matrix.of fun i j ↦ match i with | Sum.inl () => 0 | Sum.inr i => p.1.R i j
      S := Matrix.fromBlocks (Matrix.of fun _ _ ↦ p.2) 0 0 p.1.S }
  map_one' := by
    apply Superalgebra.EvenSupermatrix.toMatrix_injective
    ext (i | (⟨⟩ | k)) (j | (⟨⟩ | l)) : 1 <;>
      simp [Superalgebra.EvenSupermatrix.toMatrix_def, Matrix.one_apply]
  map_mul' p₁ p₂ := by
    apply Superalgebra.EvenSupermatrix.toMatrix_injective
    ext (i | (⟨⟩ | k)) (j | (⟨⟩ | l)) : 1 <;>
      simp [Superalgebra.EvenSupermatrix.toMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Underlying matrix blocks of `tildeGEmbedOddMonoidHom`. -/
theorem tildeGEmbedOddMonoidHom_apply (m n : ℕ) (T : CommSuperAlgCat.{u} R)
    (p : Superalgebra.EvenSupermatrix T.grading (Fin m) (Fin n) × ↥(T.grading 0)) :
    tildeGEmbedOddMonoidHom R m n T p =
      { P := p.1.P
        Q := Matrix.of fun i j ↦ match j with | Sum.inl () => 0 | Sum.inr j => p.1.Q i j
        R := Matrix.of fun i j ↦ match i with | Sum.inl () => 0 | Sum.inr i => p.1.R i j
        S := Matrix.fromBlocks (Matrix.of fun _ _ ↦ p.2) 0 0 p.1.S } := by
  rfl

/-- Group homomorphism embedding `G̃(T)` into `GL(m|n+1)(T)`. -/
def tildeGEmbedOddHom (m n : ℕ) (T : CommSuperAlgCat.{u} R) :
    TildeGGroup R m n T →*
      (Superalgebra.EvenSupermatrix T.grading (Fin m) (Unit ⊕ Fin n))ˣ :=
  (Units.map (tildeGEmbedOddMonoidHom R m n T)).comp MulEquiv.prodUnits.symm.toMonoidHom

/-- Underlying even supermatrix of `tildeGEmbedOddHom`. -/
@[simp, grind =] theorem coe_tildeGEmbedOddHom (m n : ℕ) (T : CommSuperAlgCat.{u} R)
    (ga : TildeGGroup R m n T) :
    (tildeGEmbedOddHom R m n T ga :
      Superalgebra.EvenSupermatrix T.grading (Fin m) (Unit ⊕ Fin n)) =
      tildeGEmbedOddMonoidHom R m n T (ga.1, ga.2) := by
  rfl

/-- `tildeGEmbedOddHom` is injective. -/
theorem tildeGEmbedOddHom_injective (m n : ℕ) (T : CommSuperAlgCat.{u} R) :
    Function.Injective (tildeGEmbedOddHom R m n T) := by
  intro ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ h
  have hval := congr_arg Units.val h
  simp only [coe_tildeGEmbedOddHom, tildeGEmbedOddMonoidHom_apply] at hval
  have hP := congr_arg Superalgebra.EvenSupermatrix.P hval
  have hQ := congr_arg Superalgebra.EvenSupermatrix.Q hval
  have hR := congr_arg Superalgebra.EvenSupermatrix.R hval
  have hS := congr_arg Superalgebra.EvenSupermatrix.S hval
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · apply Superalgebra.EvenSupermatrix.toMatrix_injective
    ext (i | k) (j | l) : 1
    · simpa [Superalgebra.EvenSupermatrix.toMatrix_def] using
        congr_arg Subtype.val (congr_fun (congr_fun hP i) j)
    · simpa [Superalgebra.EvenSupermatrix.toMatrix_def] using
        congr_arg Subtype.val (congr_fun (congr_fun hQ i) (Sum.inr l))
    · simpa [Superalgebra.EvenSupermatrix.toMatrix_def] using
        congr_arg Subtype.val (congr_fun (congr_fun hR (Sum.inr k)) j)
    · simpa [Superalgebra.EvenSupermatrix.toMatrix_def] using
        congr_arg Subtype.val (congr_fun (congr_fun hS (Sum.inr k)) (Sum.inr l))
  · simpa using congr_fun (congr_fun hS (Sum.inl ())) (Sum.inl ())

/-- Natural block-matrix monomorphism `G̃ ⟶ GL(m|n+1)` for an odd enhanced vector. -/
def tildeGEmbedOddNatTrans (m n : ℕ) :
    tildeGFunctor R m n ⟶
      CommSuperAlgCat.generalLinearSupergroupFunctor.{0, u} R (Fin m) (Unit ⊕ Fin n) where
  app T := GrpCat.ofHom (tildeGEmbedOddHom R m n T)
  naturality {A B} f := by
    apply GrpCat.hom_ext
    ext ⟨u, a⟩ : 1
    apply Units.ext
    apply Superalgebra.EvenSupermatrix.toMatrix_injective
    change (tildeGEmbedOddMonoidHom R m n B
        (Superalgebra.EvenSupermatrix.mapGradedAlgHom f.hom u.val, f.hom.gradeZeroAlgHom a.val) :
        Superalgebra.EvenSupermatrix B.grading (Fin m) (Unit ⊕ Fin n)).toMatrix =
      (Superalgebra.EvenSupermatrix.mapGradedAlgHom f.hom
        (tildeGEmbedOddMonoidHom R m n A (u.val, a.val))).toMatrix
    rw [Superalgebra.EvenSupermatrix.toMatrix_mapGradedAlgHom]
    ext (i | (⟨⟩ | k)) (j | (⟨⟩ | l)) : 1 <;>
      simp [tildeGEmbedOddMonoidHom_apply, Superalgebra.EvenSupermatrix.toMatrix_def,
        Superalgebra.EvenSupermatrix.mapGradedAlgHom_P,
        Superalgebra.EvenSupermatrix.mapGradedAlgHom_Q,
        Superalgebra.EvenSupermatrix.mapGradedAlgHom_R,
        Superalgebra.EvenSupermatrix.mapGradedAlgHom_S]

/-- Component of `tildeGEmbedOddNatTrans` at `T`. -/
@[simp, grind =] theorem tildeGEmbedOddNatTrans_app (m n : ℕ) (T : CommSuperAlgCat.{u} R) :
    (tildeGEmbedOddNatTrans R m n).app T = GrpCat.ofHom (tildeGEmbedOddHom R m n T) := by
  rfl

/-- Every component of `tildeGEmbedOddNatTrans` is injective. -/
theorem tildeGEmbedOddNatTrans_app_injective (m n : ℕ) (T : CommSuperAlgCat.{u} R) :
    Function.Injective ((tildeGEmbedOddNatTrans R m n).app T) :=
  tildeGEmbedOddHom_injective R m n T

/-- Matrix representation of `G̃(T)` as `(m + 1 + n) × (m + 1 + n)` block matrices indexed by
`EnhIdx m n`. -/
def tildeGEnhMatrix (m n : ℕ) (T : CommSuperAlgCat.{u} R) :
    TildeGGroup R m n T →* Matrix (EnhIdx m n) (EnhIdx m n) T where
  toFun ga :=
    Matrix.submatrix (tildeGEmbedEvenHom R m n T ga :
      Superalgebra.EvenSupermatrix T.grading (Fin m ⊕ Unit) (Fin n)).toMatrix
      (enhIdxEquivEven m n) (enhIdxEquivEven m n)
  map_one' := by
    rw [map_one, Units.val_one, Superalgebra.EvenSupermatrix.toMatrix_one]
    ext i j
    simp [Matrix.one_apply]
  map_mul' ga₁ ga₂ := by
    rw [map_mul, Units.val_mul, Superalgebra.EvenSupermatrix.toMatrix_mul]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp (enhIdxEquivEven m n) _).symm

/-- `tildeGEnhMatrix` agrees with the reindexed odd-embedding block matrix. -/
theorem tildeGEnhMatrix_eq_submatrix_odd (m n : ℕ) (T : CommSuperAlgCat.{u} R)
    (ga : TildeGGroup R m n T) :
    tildeGEnhMatrix R m n T ga =
      Matrix.submatrix (tildeGEmbedOddHom R m n T ga :
        Superalgebra.EvenSupermatrix T.grading (Fin m) (Unit ⊕ Fin n)).toMatrix
        (enhIdxEquivOdd m n) (enhIdxEquivOdd m n) := by
  ext i j
  change (tildeGEmbedEvenMonoidHom R m n T (ga.1, ga.2)).toMatrix
      (enhIdxEquivEven m n i) (enhIdxEquivEven m n j) =
    (tildeGEmbedOddMonoidHom R m n T (ga.1, ga.2)).toMatrix
      (enhIdxEquivOdd m n i) (enhIdxEquivOdd m n j)
  obtain ⟨r, hr⟩ : ∃ x, (enhIdxEquivEven m n).symm x = i :=
    ⟨enhIdxEquivEven m n i, Equiv.symm_apply_apply _ _⟩
  obtain ⟨s, hs⟩ : ∃ y, (enhIdxEquivEven m n).symm y = j :=
    ⟨enhIdxEquivEven m n j, Equiv.symm_apply_apply _ _⟩
  subst hr; subst hs
  rcases r with (r | u) | r <;> rcases s with (s | v) | s
  all_goals try cases u
  all_goals try cases v
  all_goals
    simp [tildeGEmbedEvenMonoidHom_apply, tildeGEmbedOddMonoidHom_apply,
      Superalgebra.EvenSupermatrix.toMatrix_def]

/-- Left action of `G̃(T)` on enhanced column vectors `EnhIdx m n → T`. -/
def tildeGAction (m n : ℕ) (T : CommSuperAlgCat.{u} R) (ga : TildeGGroup R m n T)
    (x : EnhIdx m n → T) : EnhIdx m n → T :=
  Matrix.mulVec (tildeGEnhMatrix R m n T ga) x

/-- Definitional equation for `tildeGAction`. -/
theorem tildeGAction_def (m n : ℕ) (T : CommSuperAlgCat.{u} R) (ga : TildeGGroup R m n T)
    (x : EnhIdx m n → T) :
    tildeGAction R m n T ga x = Matrix.mulVec (tildeGEnhMatrix R m n T ga) x := by
  rfl

/-- The identity element of `G̃(T)` acts trivially on `EnhIdx m n → T`. -/
@[simp] theorem tildeGAction_one (m n : ℕ) (T : CommSuperAlgCat.{u} R) (x : EnhIdx m n → T) :
    tildeGAction R m n T 1 x = x := by
  rw [tildeGAction_def, map_one, Matrix.one_mulVec]

/-- Associativity of the `G̃(T)`-action on `EnhIdx m n → T`. -/
theorem tildeGAction_mul (m n : ℕ) (T : CommSuperAlgCat.{u} R)
    (ga₁ ga₂ : TildeGGroup R m n T) (x : EnhIdx m n → T) :
    tildeGAction R m n T (ga₁ * ga₂) x =
      tildeGAction R m n T ga₁ (tildeGAction R m n T ga₂ x) := by
  rw [tildeGAction_def, tildeGAction_def, tildeGAction_def, map_mul, Matrix.mulVec_mulVec]

/-- Additivity of the `G̃(T)`-action on `EnhIdx m n → T`. -/
theorem tildeGAction_add (m n : ℕ) (T : CommSuperAlgCat.{u} R) (ga : TildeGGroup R m n T)
    (x y : EnhIdx m n → T) :
    tildeGAction R m n T ga (x + y) =
      tildeGAction R m n T ga x + tildeGAction R m n T ga y := by
  rw [tildeGAction_def, tildeGAction_def, tildeGAction_def, Matrix.mulVec_add]

/-- Right `T`-linearity of the `G̃(T)`-action on `EnhIdx m n → T`. -/
theorem tildeGAction_mul_right (m n : ℕ) (T : CommSuperAlgCat.{u} R)
    (ga : TildeGGroup R m n T) (x : EnhIdx m n → T) (c : T) (j : EnhIdx m n) :
    tildeGAction R m n T ga (fun k ↦ x k * c) j = tildeGAction R m n T ga x j * c := by
  simp only [tildeGAction_def, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- `MulAction` structure for the enhanced natural representation of `G̃(T)` on `EnhIdx m n → T`.
-/
@[instance_reducible] def tildeGMulAction (m n : ℕ) (T : CommSuperAlgCat.{u} R) :
    MulAction (TildeGGroup R m n T) (EnhIdx m n → T) where
  smul := tildeGAction R m n T
  one_smul := tildeGAction_one R m n T
  mul_smul := tildeGAction_mul R m n T

/-- On the enhanced coordinate `enhVecIdx m n`, `(g, a)` acts by left multiplication by `a`. -/
@[simp] theorem tildeGAction_apply_enhVecIdx (m n : ℕ) (T : CommSuperAlgCat.{u} R)
    (ga : TildeGGroup R m n T) (x : EnhIdx m n → T) :
    tildeGAction R m n T ga x (enhVecIdx m n) = (ga.2.val : T) * x (enhVecIdx m n) := by
  rw [tildeGAction_def, Matrix.mulVec, dotProduct]
  change ∑ k : EnhIdx m n, (tildeGEmbedEvenMonoidHom R m n T (ga.1, ga.2)).toMatrix
      (enhIdxEquivEven m n (enhVecIdx m n)) (enhIdxEquivEven m n k) * x k = _
  rw [← Equiv.sum_comp (enhIdxEquivEven m n).symm]
  simp [tildeGEmbedEvenMonoidHom_apply, Superalgebra.EvenSupermatrix.toMatrix_def,
    Fintype.sum_sum_type]

/-- On standard coordinates `inclStdIdx m n i`, `(g, a)` acts by left multiplication by
`g.val.toMatrix`. -/
@[simp] theorem tildeGAction_apply_inclStdIdx (m n : ℕ) (T : CommSuperAlgCat.{u} R)
    (ga : TildeGGroup R m n T) (x : EnhIdx m n → T) (i : StdIdx m n) :
    tildeGAction R m n T ga x (inclStdIdx m n i) =
      Matrix.mulVec ga.1.val.toMatrix (fun k ↦ x (inclStdIdx m n (finSumFinEquiv k)))
        (finSumFinEquiv.symm i) := by
  rw [tildeGAction_def, Matrix.mulVec, dotProduct]
  change ∑ k : EnhIdx m n, (tildeGEmbedEvenMonoidHom R m n T (ga.1, ga.2)).toMatrix
      (enhIdxEquivEven m n (inclStdIdx m n i)) (enhIdxEquivEven m n k) * x k = _
  rw [← Equiv.sum_comp (enhIdxEquivEven m n).symm]
  obtain ⟨r | r, hr⟩ : ∃ s, finSumFinEquiv s = i :=
    ⟨finSumFinEquiv.symm i, Equiv.apply_symm_apply _ _⟩
  · subst hr
    simp [Matrix.mulVec, dotProduct, tildeGEmbedEvenMonoidHom_apply,
      Superalgebra.EvenSupermatrix.toMatrix_def, Fintype.sum_sum_type]
  · subst hr
    simp [Matrix.mulVec, dotProduct, tildeGEmbedEvenMonoidHom_apply,
      Superalgebra.EvenSupermatrix.toMatrix_def, Fintype.sum_sum_type]

end Supergroups

/-! ### Enhanced tensor space and decompositions -/

section TensorSpace

variable (R : Type*) [CommSemiring R]

/-- Standard tensor product basis on `V^{\otimes r} = TensorPower R r (StdIdx m n → R)`. -/
noncomputable def stdTensorBasis (m n r : ℕ) :
    Module.Basis (Fin r → StdIdx m n) R (TensorPower R r (StdIdx m n → R)) :=
  Basis.piTensorProduct fun _ ↦ Pi.basisFun R (StdIdx m n)

/-- Definitional equation for `stdTensorBasis`. -/
theorem stdTensorBasis_def (m n r : ℕ) :
    stdTensorBasis R m n r = Basis.piTensorProduct fun _ ↦ Pi.basisFun R (StdIdx m n) := by
  rfl

/-- Evaluation of `stdTensorBasis` as a pure tensor of standard basis vectors. -/
theorem stdTensorBasis_apply (m n r : ℕ) (i : Fin r → StdIdx m n) :
    stdTensorBasis R m n r i = PiTensorProduct.tprod R (fun p ↦ Pi.single (i p) (1 : R)) := by
  rw [stdTensorBasis_def, Basis.piTensorProduct_apply]
  congr 1; funext p; exact Pi.basisFun_apply R (StdIdx m n) (i p)

/-- Enhanced tensor product basis on `\underline{V}^{\otimes r} = TensorPower R r (EnhIdx m n → R)`.
-/
noncomputable def enhTensorBasis (m n r : ℕ) :
    Module.Basis (Fin r → EnhIdx m n) R (TensorPower R r (EnhIdx m n → R)) :=
  Basis.piTensorProduct fun _ ↦ Pi.basisFun R (EnhIdx m n)

/-- Definitional equation for `enhTensorBasis`. -/
theorem enhTensorBasis_def (m n r : ℕ) :
    enhTensorBasis R m n r = Basis.piTensorProduct fun _ ↦ Pi.basisFun R (EnhIdx m n) := by
  rfl

/-- Evaluation of `enhTensorBasis` as a pure tensor of enhanced basis vectors. -/
theorem enhTensorBasis_apply (m n r : ℕ) (j : Fin r → EnhIdx m n) :
    enhTensorBasis R m n r j = PiTensorProduct.tprod R (fun p ↦ Pi.single (j p) (1 : R)) := by
  rw [enhTensorBasis_def, Basis.piTensorProduct_apply]
  congr 1; funext p; exact Pi.basisFun_apply R (EnhIdx m n) (j p)

/-- Support subset `I ⊆ Fin r` of tensor positions where a tuple `j : Fin r → EnhIdx m n` takes a
standard (non-enhanced) basis index. -/
def enhSupport (m n : ℕ) {r : ℕ} (j : Fin r → EnhIdx m n) : Finset (Fin r) :=
  Finset.univ.filter fun p ↦ j p ≠ enhVecIdx m n

/-- Membership characterization of `enhSupport`. -/
@[simp, grind =] theorem mem_enhSupport_iff (m n : ℕ) {r : ℕ} (j : Fin r → EnhIdx m n)
    (p : Fin r) : p ∈ enhSupport m n j ↔ j p ≠ enhVecIdx m n := by
  simp [enhSupport]

/-- Cardinality of `enhSupport` is bounded by `r`. -/
theorem card_enhSupport_le (m n : ℕ) {r : ℕ} (j : Fin r → EnhIdx m n) :
    (enhSupport m n j).card ≤ r := by
  simpa using (enhSupport m n j).card_le_univ

/-- Restriction of a tuple `j : Fin r → EnhIdx m n` to its ordered support positions as a tuple
in `Fin (enhSupport m n j).card → StdIdx m n`. -/
def enhRestrict (m n : ℕ) {r : ℕ} (j : Fin r → EnhIdx m n) :
    Fin (enhSupport m n j).card → StdIdx m n :=
  fun k ↦
    let q := (enhSupport m n j).orderIsoOfFin rfl k
    projStdIdx (j q.1) ((mem_enhSupport_iff m n j q.1).mp q.2)

/-- Enhanced multi-index associated with a subset `I : Finset (Fin r)` of cardinality `l` and a
standard `l`-tuple `i : Fin l → StdIdx m n`, placing `i` in increasing order on `I` and
`enhVecIdx m n` outside `I`. -/
def enhIndexOf (m n : ℕ) {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (i : Fin l → StdIdx m n) : Fin r → EnhIdx m n :=
  fun p ↦ if hp : p ∈ I then inclStdIdx m n (i ((I.orderIsoOfFin hI).symm ⟨p, hp⟩))
    else enhVecIdx m n

/-- Evaluation of `enhIndexOf` at a position `p ∈ I`. -/
@[simp, grind =] theorem enhIndexOf_apply_of_mem (m n : ℕ) {r l : ℕ} (I : Finset (Fin r))
    (hI : I.card = l) (i : Fin l → StdIdx m n) {p : Fin r} (hp : p ∈ I) :
    enhIndexOf m n I hI i p = inclStdIdx m n (i ((I.orderIsoOfFin hI).symm ⟨p, hp⟩)) := by
  simp [enhIndexOf, hp]

/-- Evaluation of `enhIndexOf` at a position `p ∉ I`. -/
@[simp, grind =] theorem enhIndexOf_apply_of_notMem (m n : ℕ) {r l : ℕ} (I : Finset (Fin r))
    (hI : I.card = l) (i : Fin l → StdIdx m n) {p : Fin r} (hp : p ∉ I) :
    enhIndexOf m n I hI i p = enhVecIdx m n := by
  simp [enhIndexOf, hp]

/-- The support of `enhIndexOf m n I hI i` is exactly `I`. -/
@[simp, grind =] theorem enhSupport_enhIndexOf (m n : ℕ) {r l : ℕ} (I : Finset (Fin r))
    (hI : I.card = l) (i : Fin l → StdIdx m n) :
    enhSupport m n (enhIndexOf m n I hI i) = I := by
  ext p
  by_cases hp : p ∈ I <;> simp [hp]

/-- Filter form of the support identity for `enhIndexOf`. -/
theorem enhIndexOf_mem_support (m n : ℕ) {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (i : Fin l → StdIdx m n) :
    Finset.univ.filter (fun p ↦ enhIndexOf m n I hI i p ≠ enhVecIdx m n) = I :=
  enhSupport_enhIndexOf m n I hI i

/-- Every enhanced tuple `j : Fin r → EnhIdx m n` is recovered from its support and restriction. -/
@[simp, grind =] theorem enhIndexOf_enhSupport_enhRestrict (m n : ℕ) {r : ℕ}
    (j : Fin r → EnhIdx m n) :
    enhIndexOf m n (enhSupport m n j) rfl (enhRestrict m n j) = j := by
  funext p
  by_cases hp : p ∈ enhSupport m n j
  · simp [enhRestrict, hp]
  · rw [enhIndexOf_apply_of_notMem m n _ rfl _ hp]
    by_contra hne
    exact hp ((mem_enhSupport_iff m n j p).mpr (Ne.symm hne))

/-- Proof irrelevance of the cardinality witness `hI : I.card = l` in `enhIndexOf`. -/
theorem enhIndexOf_eq_of_eq (m n : ℕ) {r l : ℕ} {I J : Finset (Fin r)} (hIJ : I = J)
    (hI : I.card = l) (hJ : J.card = l) (i : Fin l → StdIdx m n) :
    enhIndexOf m n I hI i = enhIndexOf m n J hJ i := by
  subst hIJ; rfl

/-- Recovering `i` from `enhRestrict` of `enhIndexOf m n I hI i` up to the index cast. -/
@[simp] theorem enhRestrict_enhIndexOf (m n : ℕ) {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (i : Fin l → StdIdx m n) (k : Fin (enhSupport m n (enhIndexOf m n I hI i)).card) :
    enhRestrict m n (enhIndexOf m n I hI i) k =
      i (Fin.cast ((enhSupport_enhIndexOf m n I hI i).symm ▸ hI) k) := by
  have hgen : ∀ (J : Finset (Fin r)) (hJ : J = I) (k' : Fin J.card),
      let q := J.orderIsoOfFin rfl k'
      projStdIdx (enhIndexOf m n I hI i q.1)
        ((mem_enhSupport_iff m n (enhIndexOf m n I hI i) q.1).mp
          (by rw [enhSupport_enhIndexOf, ← hJ]; exact q.2)) =
      i (Fin.cast (hJ.symm ▸ hI) k') := by
    intro J hJ k'
    subst hJ
    subst hI
    dsimp only
    have hmem := (J.orderIsoOfFin rfl k').2
    apply (inclStdIdx m n).injective
    rw [inclStdIdx_projStdIdx, enhIndexOf_apply_of_mem m n J rfl i hmem]
    have hsub : (⟨(J.orderIsoOfFin rfl k').1, hmem⟩ : J) = J.orderIsoOfFin rfl k' :=
      Subtype.ext rfl
    rw [hsub, OrderIso.symm_apply_apply]
    rfl
  exact hgen (enhSupport m n (enhIndexOf m n I hI i)) (enhSupport_enhIndexOf m n I hI i) k

/-- For fixed `I`, `enhIndexOf m n I hI` is injective in `i`. -/
theorem enhIndexOf_injective (m n : ℕ) {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l) :
    Function.Injective (enhIndexOf m n I hI) := by
  intro i₁ i₂ h
  funext k
  have hp := congr_fun h (I.orderIsoOfFin hI k).1
  have hmem := (I.orderIsoOfFin hI k).2
  rw [enhIndexOf_apply_of_mem m n I hI i₁ hmem, enhIndexOf_apply_of_mem m n I hI i₂ hmem,
    OrderIso.symm_apply_apply] at hp
  exact (inclStdIdx m n).injective hp

/-- Joint injectivity of `enhIndexOf` in the pair `(I, i)`. -/
theorem enhIndexOf_pair_injective (m n r : ℕ) :
    Function.Injective (fun p : (I : Finset (Fin r)) × (Fin I.card → StdIdx m n) ↦
      enhIndexOf m n p.1 rfl p.2) := by
  rintro ⟨I₁, i₁⟩ ⟨I₂, i₂⟩ h
  have hI : I₁ = I₂ := by
    simpa [enhSupport_enhIndexOf] using congr_arg (enhSupport m n) h
  subst hI
  exact Sigma.ext rfl (heq_of_eq (enhIndexOf_injective m n I₁ rfl h))

/-- Enhanced basis vector `v_{i, I}` in `TensorPower R r (EnhIdx m n → R)`. -/
noncomputable def enhBasisVec (m n : ℕ) {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (i : Fin l → StdIdx m n) : TensorPower R r (EnhIdx m n → R) :=
  enhTensorBasis R m n r (enhIndexOf m n I hI i)

/-- Definitional equation for `enhBasisVec`. -/
theorem enhBasisVec_def (m n : ℕ) {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (i : Fin l → StdIdx m n) :
    enhBasisVec R m n I hI i = enhTensorBasis R m n r (enhIndexOf m n I hI i) := by
  rfl

/-- Parity tuple `ε_{i, I} : Fin r → Bool` associated with `v_{i, I}`. -/
def enhParityTuple (m n : ℕ) (vOdd : Bool) {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (i : Fin l → StdIdx m n) : Fin r → Bool :=
  fun p ↦ enhIsOdd m n vOdd (enhIndexOf m n I hI i p)

/-- Definitional equation for `enhParityTuple`. -/
theorem enhParityTuple_def (m n : ℕ) (vOdd : Bool) {r l : ℕ} (I : Finset (Fin r))
    (hI : I.card = l) (i : Fin l → StdIdx m n) :
    enhParityTuple m n vOdd I hI i = fun p ↦ enhIsOdd m n vOdd (enhIndexOf m n I hI i p) := by
  rfl

/-- Pointwise evaluation of `enhParityTuple`. -/
@[simp, grind =] theorem enhParityTuple_apply (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (I : Finset (Fin r)) (hI : I.card = l) (i : Fin l → StdIdx m n) (p : Fin r) :
    enhParityTuple m n vOdd I hI i p = enhIsOdd m n vOdd (enhIndexOf m n I hI i p) := by
  rfl

/-- Parity of `enhParityTuple` at `p ∈ I` is the corresponding standard parity. -/
theorem enhParityTuple_apply_of_mem (m n : ℕ) (vOdd : Bool) {r l : ℕ} (I : Finset (Fin r))
    (hI : I.card = l) (i : Fin l → StdIdx m n) {p : Fin r} (hp : p ∈ I) :
    enhParityTuple m n vOdd I hI i p = stdIsOdd m n (i ((I.orderIsoOfFin hI).symm ⟨p, hp⟩)) := by
  simp [hp]

/-- Parity of `enhParityTuple` at `p ∉ I` is `vOdd`. -/
theorem enhParityTuple_apply_of_notMem (m n : ℕ) (vOdd : Bool) {r l : ℕ} (I : Finset (Fin r))
    (hI : I.card = l) (i : Fin l → StdIdx m n) {p : Fin r} (hp : p ∉ I) :
    enhParityTuple m n vOdd I hI i p = vOdd := by
  simp [hp]

/-- Initial segment `{0, ..., l - 1}` inside `Fin r`. -/
def prefixFinset (r l : ℕ) : Finset (Fin r) :=
  Finset.univ.filter fun p : Fin r ↦ p.val < l

/-- Membership characterization of `prefixFinset`. -/
@[simp, grind =] theorem mem_prefixFinset_iff (r l : ℕ) (p : Fin r) :
    p ∈ prefixFinset r l ↔ p.val < l := by
  simp [prefixFinset]

/-- Cardinality of `prefixFinset r l` is `l` when `l ≤ r`. -/
@[simp, grind =] theorem card_prefixFinset {r l : ℕ} (hl : l ≤ r) :
    (prefixFinset r l).card = l := by
  have hbij : (prefixFinset r l).card = (Finset.univ : Finset (Fin l)).card := by
    refine Finset.card_bij (fun (p : Fin r) (hp : p ∈ prefixFinset r l) ↦
      (⟨p.val, (mem_prefixFinset_iff r l p).mp hp⟩ : Fin l)) ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h
      exact Fin.ext (congr_arg (fun x : Fin l ↦ x.val) h)
    · intro k _
      exact ⟨⟨k.val, lt_of_lt_of_le k.isLt hl⟩, by simp [k.isLt], rfl⟩
  simpa using hbij

/-- The `k`-th element of `prefixFinset r l` in increasing order has value `k.val`. -/
@[grind =] theorem orderIsoOfFin_prefixFinset_val {r l : ℕ} (hl : l ≤ r) (k : Fin l) :
    (((prefixFinset r l).orderIsoOfFin (card_prefixFinset hl) k : Fin r) : ℕ) = k.val := by
  have hmem : ∀ i : Fin l, (⟨i.val, lt_of_lt_of_le i.isLt hl⟩ : Fin r) ∈ prefixFinset r l :=
    fun i ↦ (mem_prefixFinset_iff r l _).mpr i.isLt
  have hmono : StrictMono (fun i : Fin l ↦ (⟨i.val, lt_of_lt_of_le i.isLt hl⟩ : Fin r)) :=
    fun _ _ hab ↦ hab
  have heq := congr_fun (Finset.orderEmbOfFin_unique (card_prefixFinset hl) hmem hmono) k
  rw [Finset.coe_orderIsoOfFin_apply, ← heq]

/-- Inverse order isomorphism of `prefixFinset r l` preserves values. -/
@[simp, grind =] theorem orderIsoOfFin_symm_prefixFinset_val {r l : ℕ} (hl : l ≤ r) (p : Fin r)
    (hp : p ∈ prefixFinset r l) :
    ((((prefixFinset r l).orderIsoOfFin (card_prefixFinset hl)).symm ⟨p, hp⟩ : Fin l) : ℕ) =
      p.val := by
  have h := orderIsoOfFin_prefixFinset_val hl
    (((prefixFinset r l).orderIsoOfFin (card_prefixFinset hl)).symm ⟨p, hp⟩)
  simpa using h.symm

/-- Subspace `\underline{V}_I^{\otimes r}` spanned by basis tensors with support equal to `I`. -/
noncomputable def enhSubspaceI (m n r : ℕ) (I : Finset (Fin r)) :
    Submodule R (TensorPower R r (EnhIdx m n → R)) :=
  Submodule.span R (enhTensorBasis R m n r '' {j | enhSupport m n j = I})

/-- Definitional equation for `enhSubspaceI`. -/
theorem enhSubspaceI_def (m n r : ℕ) (I : Finset (Fin r)) :
    enhSubspaceI R m n r I =
      Submodule.span R (enhTensorBasis R m n r '' {j | enhSupport m n j = I}) := by
  rfl

/-- A basis tensor with support `I` belongs to `enhSubspaceI R m n r I`. -/
theorem enhTensorBasis_mem_enhSubspaceI (m n r : ℕ) {I : Finset (Fin r)}
    {j : Fin r → EnhIdx m n} (hj : enhSupport m n j = I) :
    enhTensorBasis R m n r j ∈ enhSubspaceI R m n r I :=
  Submodule.subset_span ⟨j, hj, rfl⟩

/-- Every `enhBasisVec R m n I hI i` lies in `enhSubspaceI R m n r I`. -/
theorem enhBasisVec_mem_enhSubspaceI (m n : ℕ) {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (i : Fin l → StdIdx m n) :
    enhBasisVec R m n I hI i ∈ enhSubspaceI R m n r I :=
  enhTensorBasis_mem_enhSubspaceI R m n r (enhSupport_enhIndexOf m n I hI i)

/-- Coordinate characterization of membership in `enhSubspaceI`. -/
theorem mem_enhSubspaceI_iff_repr (m n r : ℕ) (I : Finset (Fin r))
    (x : TensorPower R r (EnhIdx m n → R)) :
    x ∈ enhSubspaceI R m n r I ↔
      ∀ j : Fin r → EnhIdx m n, enhSupport m n j ≠ I →
        (enhTensorBasis R m n r).repr x j = 0 := by
  constructor
  · intro hx
    let S : Submodule R (TensorPower R r (EnhIdx m n → R)) :=
      { carrier := {y | ∀ j, enhSupport m n j ≠ I → (enhTensorBasis R m n r).repr y j = 0}
        add_mem' := fun {y₁ y₂} h₁ h₂ j hj ↦ by simp [h₁ j hj, h₂ j hj]
        zero_mem' := fun j _ ↦ by simp
        smul_mem' := fun c {y} hy j hj ↦ by simp [hy j hj] }
    have hle : enhSubspaceI R m n r I ≤ S := by
      rw [enhSubspaceI_def, Submodule.span_le]
      rintro _ ⟨j₀, hj₀, rfl⟩ j hj
      rw [(enhTensorBasis R m n r).repr_self, Finsupp.single_apply, ite_eq_right_iff]
      intro heq; exact (hj (heq ▸ hj₀)).elim
    exact hle hx
  · intro hx
    rw [← (enhTensorBasis R m n r).sum_repr x]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : enhSupport m n j = I
    · exact Submodule.smul_mem _ _ (enhTensorBasis_mem_enhSubspaceI R m n r hj)
    · rw [hx j hj, zero_smul]
      exact Submodule.zero_mem _

/-- Subspace `\underline{V}_l^{\otimes r}` spanned by basis tensors whose support has size `l`. -/
noncomputable def enhSubspaceL (m n r l : ℕ) : Submodule R (TensorPower R r (EnhIdx m n → R)) :=
  Submodule.span R (enhTensorBasis R m n r '' {j | (enhSupport m n j).card = l})

/-- Definitional equation for `enhSubspaceL`. -/
theorem enhSubspaceL_def (m n r l : ℕ) :
    enhSubspaceL R m n r l =
      Submodule.span R (enhTensorBasis R m n r '' {j | (enhSupport m n j).card = l}) := by
  rfl

/-- A basis tensor whose support has cardinality `l` belongs to `enhSubspaceL R m n r l`. -/
theorem enhTensorBasis_mem_enhSubspaceL (m n r l : ℕ) {j : Fin r → EnhIdx m n}
    (hj : (enhSupport m n j).card = l) :
    enhTensorBasis R m n r j ∈ enhSubspaceL R m n r l :=
  Submodule.subset_span ⟨j, hj, rfl⟩

/-- Every `enhBasisVec R m n I hI i` lies in `enhSubspaceL R m n r l`. -/
theorem enhBasisVec_mem_enhSubspaceL (m n : ℕ) {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (i : Fin l → StdIdx m n) :
    enhBasisVec R m n I hI i ∈ enhSubspaceL R m n r l :=
  enhTensorBasis_mem_enhSubspaceL R m n r l (by rw [enhSupport_enhIndexOf, hI])

/-- Coordinate characterization of membership in `enhSubspaceL`. -/
theorem mem_enhSubspaceL_iff_repr (m n r l : ℕ) (x : TensorPower R r (EnhIdx m n → R)) :
    x ∈ enhSubspaceL R m n r l ↔
      ∀ j : Fin r → EnhIdx m n, (enhSupport m n j).card ≠ l →
        (enhTensorBasis R m n r).repr x j = 0 := by
  constructor
  · intro hx
    let S : Submodule R (TensorPower R r (EnhIdx m n → R)) :=
      { carrier := {y | ∀ j, (enhSupport m n j).card ≠ l → (enhTensorBasis R m n r).repr y j = 0}
        add_mem' := fun {y₁ y₂} h₁ h₂ j hj ↦ by simp [h₁ j hj, h₂ j hj]
        zero_mem' := fun j _ ↦ by simp
        smul_mem' := fun c {y} hy j hj ↦ by simp [hy j hj] }
    have hle : enhSubspaceL R m n r l ≤ S := by
      rw [enhSubspaceL_def, Submodule.span_le]
      rintro _ ⟨j₀, hj₀, rfl⟩ j hj
      rw [(enhTensorBasis R m n r).repr_self, Finsupp.single_apply, ite_eq_right_iff]
      intro heq; exact (hj (heq ▸ hj₀)).elim
    exact hle hx
  · intro hx
    rw [← (enhTensorBasis R m n r).sum_repr x]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : (enhSupport m n j).card = l
    · exact Submodule.smul_mem _ _ (enhTensorBasis_mem_enhSubspaceL R m n r l hj)
    · rw [hx j hj, zero_smul]
      exact Submodule.zero_mem _

/-- `\underline{V}_l^{\otimes r}` is the supremum of `\underline{V}_I^{\otimes r}` over all
subsets `I` of cardinality `l`. -/
theorem enhSubspaceL_eq_iSup_enhSubspaceI (m n r l : ℕ) :
    enhSubspaceL R m n r l =
      ⨆ (I : {I : Finset (Fin r) // I.card = l}), enhSubspaceI R m n r I.1 := by
  apply le_antisymm
  · rw [enhSubspaceL_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact le_iSup (fun I : {I : Finset (Fin r) // I.card = l} ↦ enhSubspaceI R m n r I.1)
      ⟨enhSupport m n j, hj⟩ (enhTensorBasis_mem_enhSubspaceI R m n r rfl)
  · refine iSup_le fun ⟨I, hI⟩ ↦ ?_
    rw [enhSubspaceI_def, enhSubspaceL_def]
    refine Submodule.span_mono (Set.image_mono fun j hj ↦ ?_)
    change (enhSupport m n j).card = l
    rw [show enhSupport m n j = I from hj, hI]

/-- Linear projection onto `enhSubspaceI R m n r I` along the direct sum decomposition. -/
noncomputable def enhSubspaceIProj (m n r : ℕ) (I : Finset (Fin r)) :
    Module.End R (TensorPower R r (EnhIdx m n → R)) :=
  (enhTensorBasis R m n r).constr R fun j ↦
    if enhSupport m n j = I then enhTensorBasis R m n r j else 0

/-- Action of `enhSubspaceIProj` on an enhanced tensor basis vector. -/
@[simp] theorem enhSubspaceIProj_enhTensorBasis (m n r : ℕ) (I : Finset (Fin r))
    (j : Fin r → EnhIdx m n) :
    enhSubspaceIProj R m n r I (enhTensorBasis R m n r j) =
      if enhSupport m n j = I then enhTensorBasis R m n r j else 0 :=
  (enhTensorBasis R m n r).constr_basis R _ j

/-- Action of `enhSubspaceIProj` on `enhBasisVec R m n J hJ i`. -/
@[simp] theorem enhSubspaceIProj_enhBasisVec (m n : ℕ) {r l : ℕ} (I J : Finset (Fin r))
    (hJ : J.card = l) (i : Fin l → StdIdx m n) :
    enhSubspaceIProj R m n r I (enhBasisVec R m n J hJ i) =
      if J = I then enhBasisVec R m n J hJ i else 0 := by
  rw [enhBasisVec_def, enhSubspaceIProj_enhTensorBasis, enhSupport_enhIndexOf]

/-- Coordinates of `enhSubspaceIProj R m n r I x` in `enhTensorBasis`. -/
theorem enhTensorBasis_repr_enhSubspaceIProj (m n r : ℕ) (I : Finset (Fin r))
    (x : TensorPower R r (EnhIdx m n → R)) (j : Fin r → EnhIdx m n) :
    (enhTensorBasis R m n r).repr (enhSubspaceIProj R m n r I x) j =
      if enhSupport m n j = I then (enhTensorBasis R m n r).repr x j else 0 := by
  let b := enhTensorBasis R m n r
  have hx := (b.sum_repr x).symm
  have hmap : b.repr (enhSubspaceIProj R m n r I x) =
      ∑ k : Fin r → EnhIdx m n,
        b.repr x k • b.repr (enhSubspaceIProj R m n r I (b k)) := by
    conv_lhs => rw [hx, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_smul]
  change Finsupp.applyAddHom j (b.repr (enhSubspaceIProj R m n r I x)) = _
  rw [hmap, map_sum]
  rw [Finset.sum_eq_single j]
  · change (b.repr x j • b.repr (enhSubspaceIProj R m n r I (b j))) j = _
    rw [Finsupp.smul_apply, smul_eq_mul, enhSubspaceIProj_enhTensorBasis]
    split_ifs
    · rw [b.repr_self, Finsupp.single_eq_same, mul_one]
    · simp
  · intro k _ hkj
    change (b.repr x k • b.repr (enhSubspaceIProj R m n r I (b k))) j = 0
    rw [Finsupp.smul_apply, smul_eq_mul, enhSubspaceIProj_enhTensorBasis]
    split_ifs
    · rw [b.repr_self, Finsupp.single_eq_of_ne hkj.symm, mul_zero]
    · simp
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The image of `enhSubspaceIProj R m n r I` lies in `enhSubspaceI R m n r I`. -/
theorem enhSubspaceIProj_mem (m n r : ℕ) (I : Finset (Fin r))
    (x : TensorPower R r (EnhIdx m n → R)) :
    enhSubspaceIProj R m n r I x ∈ enhSubspaceI R m n r I := by
  rw [mem_enhSubspaceI_iff_repr]
  intro j hj
  rw [enhTensorBasis_repr_enhSubspaceIProj, ite_eq_right_iff.mpr fun h ↦ (hj h).elim]

/-- `enhSubspaceIProj R m n r I` acts as the identity on `enhSubspaceI R m n r I`. -/
theorem enhSubspaceIProj_eq_self_of_mem (m n r : ℕ) {I : Finset (Fin r)}
    {x : TensorPower R r (EnhIdx m n → R)} (hx : x ∈ enhSubspaceI R m n r I) :
    enhSubspaceIProj R m n r I x = x := by
  apply (enhTensorBasis R m n r).repr.injective
  ext j
  rw [enhTensorBasis_repr_enhSubspaceIProj]
  split_ifs with hj
  · rfl
  · exact ((mem_enhSubspaceI_iff_repr R m n r I x).mp hx j hj).symm

/-- `enhSubspaceIProj R m n r I` annihilates `enhSubspaceI R m n r J` for `J ≠ I`. -/
theorem enhSubspaceIProj_eq_zero_of_mem_ne (m n r : ℕ) {I J : Finset (Fin r)} (hJI : J ≠ I)
    {x : TensorPower R r (EnhIdx m n → R)} (hx : x ∈ enhSubspaceI R m n r J) :
    enhSubspaceIProj R m n r I x = 0 := by
  apply (enhTensorBasis R m n r).repr.injective
  ext j
  rw [enhTensorBasis_repr_enhSubspaceIProj, map_zero, Finsupp.zero_apply]
  split_ifs with hj
  · exact (mem_enhSubspaceI_iff_repr R m n r J x).mp hx j (hj.symm ▸ hJI.symm)
  · rfl

/-- `enhSubspaceIProj R m n r I` is idempotent. -/
theorem enhSubspaceIProj_comp_self (m n r : ℕ) (I : Finset (Fin r)) :
    (enhSubspaceIProj R m n r I).comp (enhSubspaceIProj R m n r I) =
      enhSubspaceIProj R m n r I := by
  apply (enhTensorBasis R m n r).ext
  intro j
  rw [LinearMap.comp_apply, enhSubspaceIProj_enhTensorBasis]
  split_ifs with hj
  · rw [enhSubspaceIProj_enhTensorBasis, ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
  · exact map_zero _

/-- Distinct support projections are orthogonal. -/
theorem enhSubspaceIProj_comp_of_ne (m n r : ℕ) {I J : Finset (Fin r)} (hIJ : I ≠ J) :
    (enhSubspaceIProj R m n r I).comp (enhSubspaceIProj R m n r J) = 0 := by
  apply (enhTensorBasis R m n r).ext
  intro j
  rw [LinearMap.comp_apply, LinearMap.zero_apply, enhSubspaceIProj_enhTensorBasis]
  split_ifs with hj
  · rw [enhSubspaceIProj_enhTensorBasis,
      ite_eq_right_iff.mpr fun h ↦ (hIJ (h.symm.trans hj)).elim]
  · exact map_zero _

/-- The support projections sum to the identity endomorphism. -/
theorem sum_enhSubspaceIProj (m n r : ℕ) :
    ∑ I : Finset (Fin r), enhSubspaceIProj R m n r I = 1 := by
  apply (enhTensorBasis R m n r).ext
  intro j
  rw [LinearMap.sum_apply, one_apply_eq_self]
  rw [Finset.sum_eq_single (enhSupport m n j)]
  · rw [enhSubspaceIProj_enhTensorBasis]
    exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  · intro I _ hI
    rw [enhSubspaceIProj_enhTensorBasis]
    exact ite_eq_right_iff.mpr fun h ↦ (hI h.symm).elim
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- Linear projection onto `enhSubspaceL R m n r l` along the direct sum decomposition. -/
noncomputable def enhSubspaceLProj (m n r l : ℕ) :
    Module.End R (TensorPower R r (EnhIdx m n → R)) :=
  (enhTensorBasis R m n r).constr R fun j ↦
    if (enhSupport m n j).card = l then enhTensorBasis R m n r j else 0

/-- Action of `enhSubspaceLProj` on an enhanced tensor basis vector. -/
@[simp] theorem enhSubspaceLProj_enhTensorBasis (m n r l : ℕ) (j : Fin r → EnhIdx m n) :
    enhSubspaceLProj R m n r l (enhTensorBasis R m n r j) =
      if (enhSupport m n j).card = l then enhTensorBasis R m n r j else 0 :=
  (enhTensorBasis R m n r).constr_basis R _ j

/-- Action of `enhSubspaceLProj` on `enhBasisVec R m n I hI i`. -/
@[simp] theorem enhSubspaceLProj_enhBasisVec (m n : ℕ) {r l : ℕ} (k : ℕ) (I : Finset (Fin r))
    (hI : I.card = l) (i : Fin l → StdIdx m n) :
    enhSubspaceLProj R m n r k (enhBasisVec R m n I hI i) =
      if l = k then enhBasisVec R m n I hI i else 0 := by
  rw [enhBasisVec_def, enhSubspaceLProj_enhTensorBasis, enhSupport_enhIndexOf, hI]

/-- Coordinates of `enhSubspaceLProj R m n r l x` in `enhTensorBasis`. -/
theorem enhTensorBasis_repr_enhSubspaceLProj (m n r l : ℕ)
    (x : TensorPower R r (EnhIdx m n → R)) (j : Fin r → EnhIdx m n) :
    (enhTensorBasis R m n r).repr (enhSubspaceLProj R m n r l x) j =
      if (enhSupport m n j).card = l then (enhTensorBasis R m n r).repr x j else 0 := by
  let b := enhTensorBasis R m n r
  have hx := (b.sum_repr x).symm
  have hmap : b.repr (enhSubspaceLProj R m n r l x) =
      ∑ k : Fin r → EnhIdx m n,
        b.repr x k • b.repr (enhSubspaceLProj R m n r l (b k)) := by
    conv_lhs => rw [hx, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_smul]
  change Finsupp.applyAddHom j (b.repr (enhSubspaceLProj R m n r l x)) = _
  rw [hmap, map_sum]
  rw [Finset.sum_eq_single j]
  · change (b.repr x j • b.repr (enhSubspaceLProj R m n r l (b j))) j = _
    rw [Finsupp.smul_apply, smul_eq_mul, enhSubspaceLProj_enhTensorBasis]
    split_ifs
    · rw [b.repr_self, Finsupp.single_eq_same, mul_one]
    · simp
  · intro k _ hkj
    change (b.repr x k • b.repr (enhSubspaceLProj R m n r l (b k))) j = 0
    rw [Finsupp.smul_apply, smul_eq_mul, enhSubspaceLProj_enhTensorBasis]
    split_ifs
    · rw [b.repr_self, Finsupp.single_eq_of_ne hkj.symm, mul_zero]
    · simp
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The image of `enhSubspaceLProj R m n r l` lies in `enhSubspaceL R m n r l`. -/
theorem enhSubspaceLProj_mem (m n r l : ℕ) (x : TensorPower R r (EnhIdx m n → R)) :
    enhSubspaceLProj R m n r l x ∈ enhSubspaceL R m n r l := by
  rw [mem_enhSubspaceL_iff_repr]
  intro j hj
  rw [enhTensorBasis_repr_enhSubspaceLProj, ite_eq_right_iff.mpr fun h ↦ (hj h).elim]

/-- `enhSubspaceLProj R m n r l` acts as the identity on `enhSubspaceL R m n r l`. -/
theorem enhSubspaceLProj_eq_self_of_mem (m n r l : ℕ) {x : TensorPower R r (EnhIdx m n → R)}
    (hx : x ∈ enhSubspaceL R m n r l) :
    enhSubspaceLProj R m n r l x = x := by
  apply (enhTensorBasis R m n r).repr.injective
  ext j
  rw [enhTensorBasis_repr_enhSubspaceLProj]
  split_ifs with hj
  · rfl
  · exact ((mem_enhSubspaceL_iff_repr R m n r l x).mp hx j hj).symm

/-- `enhSubspaceLProj R m n r l` annihilates `enhSubspaceL R m n r k` for `k ≠ l`. -/
theorem enhSubspaceLProj_eq_zero_of_mem_ne (m n r : ℕ) {l k : ℕ} (hkl : k ≠ l)
    {x : TensorPower R r (EnhIdx m n → R)} (hx : x ∈ enhSubspaceL R m n r k) :
    enhSubspaceLProj R m n r l x = 0 := by
  apply (enhTensorBasis R m n r).repr.injective
  ext j
  rw [enhTensorBasis_repr_enhSubspaceLProj, map_zero, Finsupp.zero_apply]
  split_ifs with hj
  · exact (mem_enhSubspaceL_iff_repr R m n r k x).mp hx j (hj.symm ▸ hkl.symm)
  · rfl

/-- `enhSubspaceLProj R m n r l` is idempotent. -/
theorem enhSubspaceLProj_comp_self (m n r l : ℕ) :
    (enhSubspaceLProj R m n r l).comp (enhSubspaceLProj R m n r l) =
      enhSubspaceLProj R m n r l := by
  apply (enhTensorBasis R m n r).ext
  intro j
  rw [LinearMap.comp_apply, enhSubspaceLProj_enhTensorBasis]
  split_ifs with hj
  · rw [enhSubspaceLProj_enhTensorBasis, ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
  · exact map_zero _

/-- Distinct cardinality projections are orthogonal. -/
theorem enhSubspaceLProj_comp_of_ne (m n r : ℕ) {l k : ℕ} (hlk : l ≠ k) :
    (enhSubspaceLProj R m n r l).comp (enhSubspaceLProj R m n r k) = 0 := by
  apply (enhTensorBasis R m n r).ext
  intro j
  rw [LinearMap.comp_apply, LinearMap.zero_apply, enhSubspaceLProj_enhTensorBasis]
  split_ifs with hj
  · rw [enhSubspaceLProj_enhTensorBasis,
      ite_eq_right_iff.mpr fun h ↦ (hlk (h.symm.trans hj)).elim]
  · exact map_zero _

/-- `enhSubspaceLProj R m n r l` is the sum of `enhSubspaceIProj R m n r I` over `I` of size `l`.
-/
theorem enhSubspaceLProj_eq_sum_enhSubspaceIProj (m n r l : ℕ) :
    enhSubspaceLProj R m n r l =
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin r) ↦ I.card = l),
        enhSubspaceIProj R m n r I := by
  apply (enhTensorBasis R m n r).ext
  intro j
  rw [enhSubspaceLProj_enhTensorBasis, LinearMap.sum_apply]
  by_cases hj : (enhSupport m n j).card = l
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hj).elim), Finset.sum_eq_single (enhSupport m n j)]
    · rw [enhSubspaceIProj_enhTensorBasis]
      exact (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim).symm
    · intro I _ hI
      rw [enhSubspaceIProj_enhTensorBasis]
      exact ite_eq_right_iff.mpr (fun h ↦ (hI h.symm).elim)
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (enhSupport m n j), hj⟩) hnot
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]
    symm
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    rw [enhSubspaceIProj_enhTensorBasis]
    exact ite_eq_right_iff.mpr fun heq ↦ (hj (heq ▸ (Finset.mem_filter.mp hI).2)).elim

/-- The cardinality projections for `l = 0, ..., r` sum to the identity endomorphism. -/
theorem sum_enhSubspaceLProj (m n r : ℕ) :
    ∑ l : Fin (r + 1), enhSubspaceLProj R m n r l.1 = 1 := by
  apply (enhTensorBasis R m n r).ext
  intro j
  rw [LinearMap.sum_apply, one_apply_eq_self]
  rw [Finset.sum_eq_single ⟨(enhSupport m n j).card, Nat.lt_succ_of_le (card_enhSupport_le m n j)⟩]
  · rw [enhSubspaceLProj_enhTensorBasis]
    exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  · intro l _ hl
    rw [enhSubspaceLProj_enhTensorBasis]
    exact ite_eq_right_iff.mpr fun h ↦ (hl (Fin.ext h.symm)).elim
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- Internal direct sum decomposition `\underline{V}^{\otimes r} = ⨁_I \underline{V}_I^{\otimes r}`.
-/
theorem isInternal_enhSubspaceI (m n r : ℕ) :
    DirectSum.IsInternal (fun I : Finset (Fin r) ↦ enhSubspaceI R m n r I) := by
  let inv : TensorPower R r (EnhIdx m n → R) →ₗ[R]
      DirectSum (Finset (Fin r)) (fun I ↦ ↥(enhSubspaceI R m n r I)) :=
    ∑ I : Finset (Fin r),
      (DirectSum.lof R (Finset (Fin r)) (fun J ↦ ↥(enhSubspaceI R m n r J)) I).comp
        ((enhSubspaceIProj R m n r I).codRestrict (enhSubspaceI R m n r I)
          (enhSubspaceIProj_mem R m n r I))
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro y
    have hcomp : inv.toAddMonoidHom.comp
        (DirectSum.coeAddMonoidHom (fun I ↦ enhSubspaceI R m n r I)) = AddMonoidHom.id _ := by
      apply DirectSum.addHom_ext
      intro J v
      change inv ((DirectSum.coeAddMonoidHom (fun I ↦ enhSubspaceI R m n r I))
        (DirectSum.of (fun I ↦ ↥(enhSubspaceI R m n r I)) J v)) =
        DirectSum.of (fun I ↦ ↥(enhSubspaceI R m n r I)) J v
      rw [DirectSum.coeAddMonoidHom_of]
      simp only [inv, LinearMap.sum_apply, LinearMap.comp_apply, DirectSum.lof_eq_of]
      rw [Finset.sum_eq_single J]
      · congr 1
        exact Subtype.ext (enhSubspaceIProj_eq_self_of_mem R m n r v.2)
      · intro I _ hIJ
        have hsub : ((enhSubspaceIProj R m n r I).codRestrict (enhSubspaceI R m n r I)
            (enhSubspaceIProj_mem R m n r I)) v.1 = 0 :=
          Subtype.ext (enhSubspaceIProj_eq_zero_of_mem_ne R m n r hIJ.symm v.2)
        rw [hsub, map_zero]
      · intro hnot
        exact absurd (Finset.mem_univ J) hnot
    exact DFunLike.congr_fun hcomp y
  · intro x
    simp only [inv, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.codRestrict_apply,
      DirectSum.lof_eq_of, map_sum, DirectSum.coeAddMonoidHom_of]
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun (sum_enhSubspaceIProj R m n r) x

/-- Internal direct sum decomposition
`\underline{V}^{\otimes r} = ⨁_{l=0}^r \underline{V}_l^{\otimes r}`. -/
theorem isInternal_enhSubspaceL (m n r : ℕ) :
    DirectSum.IsInternal (fun l : Fin (r + 1) ↦ enhSubspaceL R m n r l.1) := by
  let inv : TensorPower R r (EnhIdx m n → R) →ₗ[R]
      DirectSum (Fin (r + 1)) (fun l ↦ ↥(enhSubspaceL R m n r l.1)) :=
    ∑ l : Fin (r + 1),
      (DirectSum.lof R (Fin (r + 1)) (fun k : Fin (r + 1) ↦ ↥(enhSubspaceL R m n r k.1)) l).comp
        ((enhSubspaceLProj R m n r l.1).codRestrict (enhSubspaceL R m n r l.1)
          (enhSubspaceLProj_mem R m n r l.1))
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro y
    have hcomp : inv.toAddMonoidHom.comp
        (DirectSum.coeAddMonoidHom (fun l : Fin (r + 1) ↦ enhSubspaceL R m n r l.1)) =
        AddMonoidHom.id _ := by
      apply DirectSum.addHom_ext
      intro k v
      change inv ((DirectSum.coeAddMonoidHom (fun l : Fin (r + 1) ↦ enhSubspaceL R m n r l.1))
        (DirectSum.of (fun l : Fin (r + 1) ↦ ↥(enhSubspaceL R m n r l.1)) k v)) =
        DirectSum.of (fun l : Fin (r + 1) ↦ ↥(enhSubspaceL R m n r l.1)) k v
      rw [DirectSum.coeAddMonoidHom_of]
      simp only [inv, LinearMap.sum_apply, LinearMap.comp_apply, DirectSum.lof_eq_of]
      rw [Finset.sum_eq_single k]
      · congr 1
        exact Subtype.ext (enhSubspaceLProj_eq_self_of_mem R m n r k.1 v.2)
      · intro l _ hlk
        have hval : k.1 ≠ l.1 := fun h ↦ hlk (Fin.ext h.symm)
        have hsub : ((enhSubspaceLProj R m n r l.1).codRestrict (enhSubspaceL R m n r l.1)
            (enhSubspaceLProj_mem R m n r l.1)) v.1 = 0 :=
          Subtype.ext (enhSubspaceLProj_eq_zero_of_mem_ne R m n r hval v.2)
        rw [hsub, map_zero]
      · intro hnot
        exact absurd (Finset.mem_univ k) hnot
    exact DFunLike.congr_fun hcomp y
  · intro x
    simp only [inv, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.codRestrict_apply,
      DirectSum.lof_eq_of, map_sum, DirectSum.coeAddMonoidHom_of]
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun (sum_enhSubspaceLProj R m n r) x

/-- Forward linear map `V^{\otimes l} →ₗ[R] \underline{V}_I^{\otimes r}` sending
`stdTensorBasis R m n l i` to `enhBasisVec R m n I hI i`. -/
noncomputable def enhSubspaceIToFun (m n : ℕ) {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l) :
    TensorPower R l (StdIdx m n → R) →ₗ[R] enhSubspaceI R m n r I :=
  (stdTensorBasis R m n l).constr R fun i ↦
    ⟨enhBasisVec R m n I hI i, enhBasisVec_mem_enhSubspaceI R m n I hI i⟩

/-- Canonical linear equivalence `V^{\otimes l} ≃ₗ[R] \underline{V}_I^{\otimes r}` sending
`stdTensorBasis R m n l i` to `enhBasisVec R m n I hI i`. -/
noncomputable def enhSubspaceIEquiv (m n : ℕ) {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l) :
    TensorPower R l (StdIdx m n → R) ≃ₗ[R] enhSubspaceI R m n r I :=
  let invFull : TensorPower R r (EnhIdx m n → R) →ₗ[R] TensorPower R l (StdIdx m n → R) :=
    (enhTensorBasis R m n r).constr R fun j ↦
      if h : enhSupport m n j = I then
        stdTensorBasis R m n l
          (fun k ↦ enhRestrict m n j (Fin.cast ((congr_arg Finset.card h).trans hI).symm k))
      else 0
  let invF : enhSubspaceI R m n r I →ₗ[R] TensorPower R l (StdIdx m n → R) :=
    invFull.comp (enhSubspaceI R m n r I).subtype
  LinearEquiv.ofLinearMap (enhSubspaceIToFun R m n I hI) invF
    (by
      apply LinearMap.ext
      rintro ⟨x, hx⟩
      apply Subtype.ext
      change ((enhSubspaceI R m n r I).subtype.comp
        ((enhSubspaceIToFun R m n I hI).comp invFull)) x = x
      have hcomp : (enhSubspaceI R m n r I).subtype.comp
          ((enhSubspaceIToFun R m n I hI).comp invFull) = enhSubspaceIProj R m n r I := by
        apply (enhTensorBasis R m n r).ext
        intro j
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, invFull, enhSubspaceIToFun,
          Module.Basis.constr_basis, enhSubspaceIProj_enhTensorBasis]
        split_ifs with hj
        · simp only [Module.Basis.constr_basis, enhBasisVec_def]
          congr 1
          subst hj
          subst hI
          simp
        · simp
      rw [hcomp]
      exact enhSubspaceIProj_eq_self_of_mem R m n r hx)
    (by
      apply (stdTensorBasis R m n l).ext
      intro i
      simp only [LinearMap.comp_apply, LinearMap.id_apply, enhSubspaceIToFun, invF, invFull,
        Submodule.subtype_apply, Module.Basis.constr_basis, enhBasisVec_def,
        enhSupport_enhIndexOf, dite_true]
      congr 1
      funext k
      rw [enhRestrict_enhIndexOf]
      rfl)

/-- `enhSubspaceIEquiv` maps `stdTensorBasis R m n l i` to `enhBasisVec R m n I hI i`. -/
@[simp] theorem enhSubspaceIEquiv_stdTensorBasis (m n : ℕ) {r l : ℕ} (I : Finset (Fin r))
    (hI : I.card = l) (i : Fin l → StdIdx m n) :
    (enhSubspaceIEquiv R m n I hI (stdTensorBasis R m n l i) :
      TensorPower R r (EnhIdx m n → R)) = enhBasisVec R m n I hI i := by
  change (enhSubspaceIToFun R m n I hI (stdTensorBasis R m n l i) :
    TensorPower R r (EnhIdx m n → R)) = _
  rw [enhSubspaceIToFun, Module.Basis.constr_basis]

/-- Inverse of `enhSubspaceIEquiv` maps `enhBasisVec R m n I hI i` to `stdTensorBasis R m n l i`.
-/
@[simp] theorem enhSubspaceIEquiv_symm_enhBasisVec (m n : ℕ) {r l : ℕ} (I : Finset (Fin r))
    (hI : I.card = l) (i : Fin l → StdIdx m n) :
    (enhSubspaceIEquiv R m n I hI).symm
      ⟨enhBasisVec R m n I hI i, enhBasisVec_mem_enhSubspaceI R m n I hI i⟩ =
      stdTensorBasis R m n l i := by
  apply (enhSubspaceIEquiv R m n I hI).injective
  apply Subtype.ext
  rw [LinearEquiv.apply_symm_apply, enhSubspaceIEquiv_stdTensorBasis]

/-- Canonical linear equivalence
`V^{\otimes l} ≃ₗ[R] \underline{V}_{\underline{l}}^{\otimes r}` for the prefix subset
`prefixFinset r l`. -/
noncomputable def enhSubspacePrefixEquiv (m n : ℕ) {r l : ℕ} (hl : l ≤ r) :
    TensorPower R l (StdIdx m n → R) ≃ₗ[R] enhSubspaceI R m n r (prefixFinset r l) :=
  enhSubspaceIEquiv R m n (prefixFinset r l) (card_prefixFinset hl)

/-- `enhSubspacePrefixEquiv` maps `stdTensorBasis R m n l i` to the prefix enhanced basis vector.
-/
@[simp] theorem enhSubspacePrefixEquiv_stdTensorBasis (m n : ℕ) {r l : ℕ} (hl : l ≤ r)
    (i : Fin l → StdIdx m n) :
    (enhSubspacePrefixEquiv R m n hl (stdTensorBasis R m n l i) :
      TensorPower R r (EnhIdx m n → R)) =
      enhBasisVec R m n (prefixFinset r l) (card_prefixFinset hl) i :=
  enhSubspaceIEquiv_stdTensorBasis R m n (prefixFinset r l) (card_prefixFinset hl) i

/-- Inverse of `enhSubspacePrefixEquiv` on a prefix enhanced basis vector. -/
@[simp] theorem enhSubspacePrefixEquiv_symm_enhBasisVec (m n : ℕ) {r l : ℕ} (hl : l ≤ r)
    (i : Fin l → StdIdx m n) :
    (enhSubspacePrefixEquiv R m n hl).symm
      ⟨enhBasisVec R m n (prefixFinset r l) (card_prefixFinset hl) i,
        enhBasisVec_mem_enhSubspaceI R m n (prefixFinset r l) (card_prefixFinset hl) i⟩ =
      stdTensorBasis R m n l i :=
  enhSubspaceIEquiv_symm_enhBasisVec R m n (prefixFinset r l) (card_prefixFinset hl) i

end TensorSpace

end

end Papers.arxiv_2206_15213
