module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ChunJun Cao, Brad Lackey, "Quantum Weight
   Enumerators and Tensor Networks", arXiv:2211.02756, https://arxiv.org/abs/2211.02756, DOI:
   https://doi.org/10.1109/tit.2023.3340503. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02756.Defs

/-!
# Scalar–Vector–Tensor Bridges and Weighted Traces

Formalizes the empty/singleton leg bridges and weighted trace operations
(`\label{lemma:vector-to-scalar}` and Proposition 5.2) from Sections 4 (`\label{section:vector}`)
and 5 (`\label{section:tensor}`) of ChunJun Cao and Brad Lackey, *Quantum weight enumerators and
tensor networks* (`arXiv:2211.02756`, `enumerators_journal.tex`)
under standard Lean axioms:

* **Bridges**: `tensorEnumA`/`B` on `∅` recovers `scalarEnumA`/`B`, and on `{j}` recovers
  `vectorEnumA`/`B` via `singletonLegEquiv` (likewise for homogeneous enumerators).
* **Weighted traces**: `vectorWeightedTrace` (`\label{lemma:vector-to-scalar}`) and
  `tensorWeightedTrace` via `spliceKJ` (Proposition 5.2).

## Main declarations

* `Papers.«arxiv-2211.02756».singletonLegEquiv`, `Papers.«arxiv-2211.02756».tensorEnumA_empty`,
  `Papers.«arxiv-2211.02756».tensorEnumB_empty`, `Papers.«arxiv-2211.02756».tensorEnumA_singleton`,
  `Papers.«arxiv-2211.02756».tensorEnumB_singleton`.
* `Papers.«arxiv-2211.02756».vectorWeightedTrace`,
  `Papers.«arxiv-2211.02756».vectorWeightedTrace_vectorEnumA`,
  `Papers.«arxiv-2211.02756».vectorWeightedTrace_vectorEnumB`.
* `Papers.«arxiv-2211.02756».spliceKJ`, `Papers.«arxiv-2211.02756».spliceKJEquiv`,
  `Papers.«arxiv-2211.02756».tensorWeightedTrace`,
  `Papers.«arxiv-2211.02756».tensorWeightedTrace_tensorEnumA`,
  `Papers.«arxiv-2211.02756».tensorWeightedTrace_tensorEnumB`.

## Source correspondence

* `enumerators_journal.tex`:
  * Section 4 (`\label{section:vector}`): Lemma 4.2 (`\label{lemma:vector-to-scalar}`,
    lines 348–352).
  * Section 5 (`\label{section:tensor}`): Proposition 5.2 (lines 542–548).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation

/-! ### 1. Bridges between scalar, vector, and tensor enumerators -/

section Bridges

private def emptyOffEquiv (σ : Type*) : {s : σ // s ∉ (∅ : Finset σ)} ≃ σ where
  toFun s := s.1; invFun s := ⟨s, Finset.notMem_empty s⟩; left_inv _ := rfl; right_inv _ := rfl

private lemma legsInsert_empty {σ ι : Type*} [DecidableEq σ] (e : (∅ : Finset σ) → ι)
    (f : {s : σ // s ∉ (∅ : Finset σ)} → ι) :
    legsInsert (∅ : Finset σ) e f = f ∘ (emptyOffEquiv σ).symm := by
  ext s; simp [emptyOffEquiv]

private def singletonOffEquiv {σ : Type*} (j : σ) :
    {s : σ // s ≠ j} ≃ {s : σ // s ∉ ({j} : Finset σ)} where
  toFun s := ⟨s.1, by simpa using s.2⟩; invFun s := ⟨s.1, by simpa using s.2⟩
  left_inv _ := rfl; right_inv _ := rfl

/-- Canonical equivalence `ι ≃ (({j} : Finset σ) → ι)` identifying single-leg indices with
functions on `{j}`. -/
def singletonLegEquiv {σ : Type*} (j : σ) (ι : Type*) : ι ≃ (↥({j} : Finset σ) → ι) where
  toFun e _ := e; invFun f := f ⟨j, Finset.mem_singleton_self j⟩; left_inv _ := rfl
  right_inv f := funext fun ⟨_, hx⟩ ↦ by rw [Finset.mem_singleton] at hx; subst hx; rfl

@[simp] theorem singletonLegEquiv_apply {σ : Type*} (j : σ) {ι : Type*} (e : ι)
    (s : ({j} : Finset σ)) : singletonLegEquiv j ι e s = e := by rfl

@[simp] theorem singletonLegEquiv_symm_apply {σ : Type*} (j : σ) {ι : Type*}
    (f : ↥({j} : Finset σ) → ι) :
    (singletonLegEquiv j ι).symm f = f ⟨j, Finset.mem_singleton_self j⟩ := by rfl

private lemma sum_empty_off_eq {σ ι R : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] [AddCommMonoid R] (idIdx : ι) (e e' : (∅ : Finset σ) → ι)
    (F : (σ → ι) → (σ → ι) → ℕ → R) :
    ∑ f : {s : σ // s ∉ (∅ : Finset σ)} → ι,
      F (legsInsert ∅ e f) (legsInsert ∅ e' f) (opWeight idIdx f) =
    ∑ v : σ → ι, F v v (opWeight idIdx v) := by
  refine Fintype.sum_equiv (Equiv.arrowCongr (emptyOffEquiv σ) (Equiv.refl ι)) _ _ fun f ↦ ?_
  change F (legsInsert ∅ e f) (legsInsert ∅ e' f) (opWeight idIdx f) =
    F (f ∘ (emptyOffEquiv σ).symm) (f ∘ (emptyOffEquiv σ).symm)
      (opWeight idIdx (f ∘ (emptyOffEquiv σ).symm))
  rw [opWeight_comp_equiv idIdx (emptyOffEquiv σ).symm f, legsInsert_empty e f,
    legsInsert_empty e' f]

private lemma sum_singleton_off_eq {σ ι R : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] [AddCommMonoid R] (idIdx : ι) (j : σ) (e e' : ι)
    (F : (σ → ι) → (σ → ι) → ℕ → R) :
    ∑ f : {s : σ // s ∉ ({j} : Finset σ)} → ι,
      F (legsInsert {j} (singletonLegEquiv j ι e) f)
        (legsInsert {j} (singletonLegEquiv j ι e') f) (opWeight idIdx f) =
    ∑ f : {s : σ // s ≠ j} → ι, F (legInsert j e f) (legInsert j e' f) (opWeight idIdx f) := by
  refine (Fintype.sum_equiv (Equiv.arrowCongr (singletonOffEquiv j) (Equiv.refl ι)) _ _
    fun f ↦ ?_).symm
  change F (legInsert j e f) (legInsert j e' f) (opWeight idIdx f) =
    F (legsInsert {j} (singletonLegEquiv j ι e) (f ∘ (singletonOffEquiv j).symm))
      (legsInsert {j} (singletonLegEquiv j ι e') (f ∘ (singletonOffEquiv j).symm))
      (opWeight idIdx (f ∘ (singletonOffEquiv j).symm))
  rw [opWeight_comp_equiv idIdx (singletonOffEquiv j).symm f,
    legInsert_eq_legsInsert_singleton j e f, legInsert_eq_legsInsert_singleton j e' f]; rfl

section EmptyAndSingleton
variable {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype ι] [DecidableEq ι]

/-- Tensor `A`-enumerator on `∅` recovers `scalarEnumA`. -/
theorem tensorEnumA_empty (op : ι → Matrix α α ℂ) (idIdx : ι)
    (e e' : (∅ : Finset σ) → ι) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    tensorEnumA op idIdx ∅ M₁ M₂ e e' = scalarEnumA op idIdx M₁ M₂ := by
  rw [tensorEnumA_apply, scalarEnumA_def]; exact sum_empty_off_eq idIdx e e' fun u v d ↦
    Polynomial.C (((multiOp op u)ᴴ * M₁).trace * (multiOp op v * M₂).trace) * Polynomial.X ^ d

/-- Tensor `B`-enumerator on `∅` recovers `scalarEnumB`. -/
theorem tensorEnumB_empty (op : ι → Matrix α α ℂ) (idIdx : ι)
    (e e' : (∅ : Finset σ) → ι) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    tensorEnumB op idIdx ∅ M₁ M₂ e e' = scalarEnumB op idIdx M₁ M₂ := by
  rw [tensorEnumB_apply, scalarEnumB_def]; exact sum_empty_off_eq idIdx e e' fun u v d ↦
    Polynomial.C (((multiOp op u)ᴴ * M₁ * multiOp op v * M₂).trace) * Polynomial.X ^ d

/-- Homogeneous tensor `A`-enumerator on `∅` recovers `homScalarEnumA`. -/
theorem homTensorEnumA_empty (op : ι → Matrix α α ℂ) (idIdx : ι)
    (e e' : (∅ : Finset σ) → ι) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homTensorEnumA op idIdx ∅ M₁ M₂ e e' = homScalarEnumA op idIdx M₁ M₂ := by
  rw [homTensorEnumA_apply, homScalarEnumA_def, Fintype.card_congr (emptyOffEquiv σ)]
  exact sum_empty_off_eq idIdx e e' fun u v d ↦
    MvPolynomial.C (((multiOp op u)ᴴ * M₁).trace * (multiOp op v * M₂).trace) *
      MvPolynomial.X 0 ^ (Fintype.card σ - d) * MvPolynomial.X 1 ^ d

/-- Homogeneous tensor `B`-enumerator on `∅` recovers `homScalarEnumB`. -/
theorem homTensorEnumB_empty (op : ι → Matrix α α ℂ) (idIdx : ι)
    (e e' : (∅ : Finset σ) → ι) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homTensorEnumB op idIdx ∅ M₁ M₂ e e' = homScalarEnumB op idIdx M₁ M₂ := by
  rw [homTensorEnumB_apply, homScalarEnumB_def, Fintype.card_congr (emptyOffEquiv σ)]
  exact sum_empty_off_eq idIdx e e' fun u v d ↦
    MvPolynomial.C (((multiOp op u)ᴴ * M₁ * multiOp op v * M₂).trace) *
      MvPolynomial.X 0 ^ (Fintype.card σ - d) * MvPolynomial.X 1 ^ d

/-- Tensor `A`-enumerator on `{j}` matches `vectorEnumA` entrywise via `singletonLegEquiv`. -/
theorem tensorEnumA_singleton_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : ι) :
    tensorEnumA op idIdx {j} M₁ M₂ (singletonLegEquiv j ι e) (singletonLegEquiv j ι e') =
      vectorEnumA op idIdx j M₁ M₂ e e' := by
  rw [tensorEnumA_apply, vectorEnumA_apply]; exact sum_singleton_off_eq idIdx j e e' fun u v d ↦
    Polynomial.C (((multiOp op u)ᴴ * M₁).trace * (multiOp op v * M₂).trace) * Polynomial.X ^ d

/-- Tensor `A`-enumerator on `{j}` is `vectorEnumA` reindexed by `singletonLegEquiv j ι`. -/
theorem tensorEnumA_singleton (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    tensorEnumA op idIdx {j} M₁ M₂ =
      (vectorEnumA op idIdx j M₁ M₂).reindex (singletonLegEquiv j ι) (singletonLegEquiv j ι) := by
  refine Matrix.ext fun e e' ↦ ?_
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, ← tensorEnumA_singleton_apply op idIdx j]
  exact congr_arg₂ (tensorEnumA op idIdx {j} M₁ M₂)
    ((singletonLegEquiv j ι).apply_symm_apply e).symm
    ((singletonLegEquiv j ι).apply_symm_apply e').symm

/-- Tensor `B`-enumerator on `{j}` matches `vectorEnumB` entrywise via `singletonLegEquiv`. -/
theorem tensorEnumB_singleton_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : ι) :
    tensorEnumB op idIdx {j} M₁ M₂ (singletonLegEquiv j ι e) (singletonLegEquiv j ι e') =
      vectorEnumB op idIdx j M₁ M₂ e e' := by
  rw [tensorEnumB_apply, vectorEnumB_apply]; exact sum_singleton_off_eq idIdx j e e' fun u v d ↦
    Polynomial.C (((multiOp op u)ᴴ * M₁ * multiOp op v * M₂).trace) * Polynomial.X ^ d

/-- Tensor `B`-enumerator on `{j}` is `vectorEnumB` reindexed by `singletonLegEquiv j ι`. -/
theorem tensorEnumB_singleton (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    tensorEnumB op idIdx {j} M₁ M₂ =
      (vectorEnumB op idIdx j M₁ M₂).reindex (singletonLegEquiv j ι) (singletonLegEquiv j ι) := by
  refine Matrix.ext fun e e' ↦ ?_
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, ← tensorEnumB_singleton_apply op idIdx j]
  exact congr_arg₂ (tensorEnumB op idIdx {j} M₁ M₂)
    ((singletonLegEquiv j ι).apply_symm_apply e).symm
    ((singletonLegEquiv j ι).apply_symm_apply e').symm

/-- Homogeneous tensor `A`-enumerator on `{j}` matches `homVectorEnumA` entrywise. -/
theorem homTensorEnumA_singleton_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : ι) :
    homTensorEnumA op idIdx {j} M₁ M₂ (singletonLegEquiv j ι e) (singletonLegEquiv j ι e') =
      homVectorEnumA op idIdx j M₁ M₂ e e' := by
  rw [homTensorEnumA_apply, homVectorEnumA_apply, ← Fintype.card_congr (singletonOffEquiv j)]
  exact sum_singleton_off_eq idIdx j e e' fun u v d ↦
    MvPolynomial.C (((multiOp op u)ᴴ * M₁).trace * (multiOp op v * M₂).trace) *
      MvPolynomial.X 0 ^ (Fintype.card {s : σ // s ≠ j} - d) * MvPolynomial.X 1 ^ d

/-- Homogeneous tensor `B`-enumerator on `{j}` matches `homVectorEnumB` entrywise. -/
theorem homTensorEnumB_singleton_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : ι) :
    homTensorEnumB op idIdx {j} M₁ M₂ (singletonLegEquiv j ι e) (singletonLegEquiv j ι e') =
      homVectorEnumB op idIdx j M₁ M₂ e e' := by
  rw [homTensorEnumB_apply, homVectorEnumB_apply, ← Fintype.card_congr (singletonOffEquiv j)]
  exact sum_singleton_off_eq idIdx j e e' fun u v d ↦
    MvPolynomial.C (((multiOp op u)ᴴ * M₁ * multiOp op v * M₂).trace) *
      MvPolynomial.X 0 ^ (Fintype.card {s : σ // s ≠ j} - d) * MvPolynomial.X 1 ^ d

end EmptyAndSingleton

end Bridges

/-! ### 2. Single-leg and multi-leg weighted traces -/

section WeightedTraces

section SingleLeg

private lemma opWeight_legInsert {σ ι : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (idIdx : ι) (j : σ) (e : ι) (f : {s : σ // s ≠ j} → ι) :
    opWeight idIdx (legInsert j e f) = opWeight idIdx f + (if e = idIdx then 0 else 1) := by
  let eSite : σ ≃ (Unit ⊕ {s : σ // s ≠ j}) :=
    { toFun := fun s ↦ if h : s = j then Sum.inl () else Sum.inr ⟨s, h⟩
      invFun := Sum.elim (fun _ ↦ j) (fun s ↦ s.1)
      left_inv := fun s ↦ by by_cases h : s = j <;> simp [h]
      right_inv := fun s ↦ by cases s with | inl _ => simp | inr x => simp [x.2] }
  rw [← opWeight_comp_equiv idIdx eSite.symm (legInsert j e f), opWeight_sum,
    show (legInsert j e f ∘ eSite.symm) ∘ Sum.inr = f from
      by ext s; simp [eSite, legInsert_of_ne s.2],
    show opWeight idIdx ((legInsert j e f ∘ eSite.symm) ∘ Sum.inl) =
      if e = idIdx then 0 else 1 from by
      rw [opWeight_def, opSupport_def]; split_ifs with he <;> simp [eSite, he],
    add_comm]

variable {σ α ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-leg weighted trace `tr~ : Matrix ι ι (Polynomial ℂ) →ₗ[Polynomial ℂ] Polynomial ℂ`,
sending `T ↦ ∑ e, (if e = idIdx then 1 else X) * T e e`. -/
def vectorWeightedTrace (idIdx : ι) :
    Matrix ι ι (Polynomial ℂ) →ₗ[Polynomial ℂ] Polynomial ℂ where
  toFun T := ∑ e : ι, (if e = idIdx then 1 else Polynomial.X) * T e e
  map_add' _ _ := by simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem vectorWeightedTrace_apply (idIdx : ι) (T : Matrix ι ι (Polynomial ℂ)) :
    vectorWeightedTrace idIdx T = ∑ e : ι, (if e = idIdx then 1 else Polynomial.X) * T e e := by
  rfl

/-- Evaluation of `vectorWeightedTrace` on a matrix unit `Matrix.single e e' p`. -/
theorem vectorWeightedTrace_single (idIdx e e' : ι) (p : Polynomial ℂ) :
    vectorWeightedTrace idIdx (Matrix.single e e' p) =
      if e = e' then (if e = idIdx then 1 else Polynomial.X) * p else 0 := by
  rw [vectorWeightedTrace_apply]
  split_ifs with hee' he
  · subst hee' he; rw [Finset.sum_eq_single e] <;> simp +contextual [eq_comm]
  · subst hee'; rw [Finset.sum_eq_single e] <;> simp +contextual [he, eq_comm]
  · exact Finset.sum_eq_zero fun g _ ↦ by
      simp [show ¬(e = g ∧ e' = g) from fun ⟨h1, h2⟩ ↦ hee' (h1.trans h2.symm)]

private lemma vectorWeightedTrace_enum_aux [Fintype σ] [DecidableEq σ] (op : ι → Matrix α α ℂ)
    (idIdx : ι) (j : σ) (Φ : Matrix (σ → α) (σ → α) ℂ → Matrix (σ → α) (σ → α) ℂ → ℂ) :
    (∑ e : ι, (if e = idIdx then 1 else Polynomial.X) *
      ∑ f : {s : σ // s ≠ j} → ι,
        Polynomial.C (Φ (multiOp op (legInsert j e f))ᴴ (multiOp op (legInsert j e f))) *
          Polynomial.X ^ opWeight idIdx f) =
    ∑ v : σ → ι, Polynomial.C (Φ (multiOp op v)ᴴ (multiOp op v)) *
      Polynomial.X ^ opWeight idIdx v := by
  simp only [Finset.mul_sum]; rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (legInsertEquiv j) _ _ fun ⟨e, f⟩ ↦ ?_
  simp only [legInsertEquiv_apply, opWeight_legInsert]
  split_ifs <;> simp only [pow_add, pow_one] <;> ring

/-- **Lemma 4.2** (`\label{lemma:vector-to-scalar}`): weighted trace of `vectorEnumA` recovers
`scalarEnumA`. -/
theorem vectorWeightedTrace_vectorEnumA [Fintype σ] [DecidableEq σ] [Fintype α]
    (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    vectorWeightedTrace idIdx (vectorEnumA op idIdx j M₁ M₂) = scalarEnumA op idIdx M₁ M₂ := by
  rw [vectorWeightedTrace_apply, scalarEnumA_def]; simp_rw [vectorEnumA_apply]
  exact vectorWeightedTrace_enum_aux op idIdx j fun X Y ↦ (X * M₁).trace * (Y * M₂).trace

/-- **Lemma 4.2** (`\label{lemma:vector-to-scalar}`): weighted trace of `vectorEnumB` recovers
`scalarEnumB`. -/
theorem vectorWeightedTrace_vectorEnumB [Fintype σ] [DecidableEq σ] [Fintype α]
    (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    vectorWeightedTrace idIdx (vectorEnumB op idIdx j M₁ M₂) = scalarEnumB op idIdx M₁ M₂ := by
  rw [vectorWeightedTrace_apply, scalarEnumB_def]; simp_rw [vectorEnumB_apply]
  exact vectorWeightedTrace_enum_aux op idIdx j fun X Y ↦ (X * M₁ * Y * M₂).trace

end SingleLeg

section MultiLeg
variable {σ α ι : Type*} [DecidableEq σ]

/-- Splice `f : K → ι` and `e : {s : J // s.1 ∉ K} → ι` into a `J → ι` operator tuple for
`K ⊆ J`. -/
def spliceKJ {K J : Finset σ} (_hKJ : K ⊆ J) (f : K → ι) (e : {s : J // s.1 ∉ K} → ι) :
    J → ι :=
  fun s ↦ if hs : s.1 ∈ K then f ⟨s.1, hs⟩ else e ⟨s, hs⟩

/-- Definitional expansion of `spliceKJ`. -/
theorem spliceKJ_def {K J : Finset σ} (hKJ : K ⊆ J) (f : K → ι) (e : {s : J // s.1 ∉ K} → ι) :
    spliceKJ hKJ f e = fun s ↦ if hs : s.1 ∈ K then f ⟨s.1, hs⟩ else e ⟨s, hs⟩ := by rfl

@[simp, grind =] theorem spliceKJ_of_mem {K J : Finset σ} (hKJ : K ⊆ J) {s : J} (hs : s.1 ∈ K)
    (f : K → ι) (e : {s : J // s.1 ∉ K} → ι) : spliceKJ hKJ f e s = f ⟨s.1, hs⟩ := by
  simp [spliceKJ_def, hs]

@[simp, grind =] theorem spliceKJ_of_notMem {K J : Finset σ} (hKJ : K ⊆ J) {s : J} (hs : s.1 ∉ K)
    (f : K → ι) (e : {s : J // s.1 ∉ K} → ι) : spliceKJ hKJ f e s = e ⟨s, hs⟩ := by
  simp [spliceKJ_def, hs]

/-- Canonical bijection `((K → ι) × ({s : J // s.1 ∉ K} → ι)) ≃ (J → ι)` via `spliceKJ`. -/
def spliceKJEquiv {K J : Finset σ} (hKJ : K ⊆ J) :
    ((K → ι) × ({s : J // s.1 ∉ K} → ι)) ≃ (J → ι) where
  toFun p := spliceKJ hKJ p.1 p.2
  invFun g := (fun k ↦ g ⟨k.1, hKJ k.2⟩, fun s ↦ g s.1)
  left_inv p := Prod.ext (funext fun s ↦ spliceKJ_of_mem hKJ s.2 p.1 p.2)
    (funext fun s ↦ spliceKJ_of_notMem hKJ s.2 p.1 p.2)
  right_inv _ := by ext s; by_cases hs : s.1 ∈ K <;> simp [hs]

@[simp] theorem spliceKJEquiv_apply {K J : Finset σ} (hKJ : K ⊆ J)
    (p : (K → ι) × ({s : J // s.1 ∉ K} → ι)) :
    spliceKJEquiv hKJ p = spliceKJ hKJ p.1 p.2 := by rfl

@[simp] theorem spliceKJEquiv_symm_apply {K J : Finset σ} (hKJ : K ⊆ J) (g : J → ι) :
    (spliceKJEquiv hKJ).symm g = (fun k ↦ g ⟨k.1, hKJ k.2⟩, fun s ↦ g s.1) := by rfl

private def notMemSiteEquiv {K J : Finset σ} (hKJ : K ⊆ J) :
    {s : σ // s ∉ K} ≃ ({s : J // s.1 ∉ K} ⊕ {s : σ // s ∉ J}) where
  toFun s := if hs : s.1 ∈ J then Sum.inl ⟨⟨s.1, hs⟩, s.2⟩ else Sum.inr ⟨s.1, hs⟩
  invFun := Sum.elim (fun s ↦ ⟨s.1.1, s.2⟩) (fun s ↦ ⟨s.1, fun hsK ↦ s.2 (hKJ hsK)⟩)
  left_inv s := by by_cases hs : s.1 ∈ J <;> simp [hs]
  right_inv s := by rcases s with ⟨⟨_, hxJ⟩, _⟩ | ⟨_, hxJ⟩ <;> simp [hxJ]

private def notMemSubEquiv {K J : Finset σ} (hKJ : K ⊆ J) :
    (({s : J // s.1 ∉ K} → ι) × ({s : σ // s ∉ J} → ι)) ≃ ({s : σ // s ∉ K} → ι) where
  toFun p s := if hs : s.1 ∈ J then p.1 ⟨⟨s.1, hs⟩, s.2⟩ else p.2 ⟨s.1, hs⟩
  invFun h := (fun s ↦ h ⟨s.1.1, s.2⟩, fun s ↦ h ⟨s.1, fun hsK ↦ s.2 (hKJ hsK)⟩)
  left_inv _ := Prod.ext (funext fun s ↦ by simp [s.1.2]) (funext fun s ↦ by simp [s.2])
  right_inv _ := by ext s; by_cases hs : s.1 ∈ J <;> simp [hs]

private lemma legsInsert_spliceKJ {K J : Finset σ} (hKJ : K ⊆ J)
    (f : K → ι) (e : {s : J // s.1 ∉ K} → ι) (g : {s : σ // s ∉ J} → ι) :
    legsInsert J (spliceKJ hKJ f e) g = legsInsert K f (notMemSubEquiv hKJ (e, g)) := by
  ext s; by_cases hsK : s ∈ K
  · simp [hsK, hKJ hsK]
  · by_cases hsJ : s ∈ J <;> simp [hsK, hsJ, notMemSubEquiv]

private lemma opWeight_notMemSubEquiv [Fintype σ] [DecidableEq ι] {K J : Finset σ} (hKJ : K ⊆ J)
    (idIdx : ι) (e : {s : J // s.1 ∉ K} → ι) (g : {s : σ // s ∉ J} → ι) :
    opWeight idIdx (notMemSubEquiv hKJ (e, g)) = opWeight idIdx e + opWeight idIdx g := by
  rw [← opWeight_comp_equiv idIdx (notMemSiteEquiv hKJ).symm (notMemSubEquiv hKJ (e, g)),
    opWeight_sum,
    show (notMemSubEquiv hKJ (e, g) ∘ (notMemSiteEquiv hKJ).symm) ∘ Sum.inl = e from
      by ext s; simp [notMemSiteEquiv, notMemSubEquiv, s.1.2],
    show (notMemSubEquiv hKJ (e, g) ∘ (notMemSiteEquiv hKJ).symm) ∘ Sum.inr = g from
      by ext s; simp [notMemSiteEquiv, notMemSubEquiv, s.2]]

variable [Fintype ι] [DecidableEq ι]

/-- Multi-leg weighted trace `tr~^J_K` from `Matrix (J → ι) (J → ι) (Polynomial ℂ)` to
`Matrix (K → ι) (K → ι) (Polynomial ℂ)` for `K ⊆ J`. -/
def tensorWeightedTrace (idIdx : ι) {K J : Finset σ} (hKJ : K ⊆ J) :
    Matrix (J → ι) (J → ι) (Polynomial ℂ) →ₗ[Polynomial ℂ]
      Matrix (K → ι) (K → ι) (Polynomial ℂ) where
  toFun T := Matrix.of fun f f' ↦
    ∑ e : {s : J // s.1 ∉ K} → ι,
      Polynomial.X ^ opWeight idIdx e * T (spliceKJ hKJ f e) (spliceKJ hKJ f' e)
  map_add' _ _ := Matrix.ext fun _ _ ↦ by
    simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := Matrix.ext fun _ _ ↦ by
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem tensorWeightedTrace_apply (idIdx : ι) {K J : Finset σ} (hKJ : K ⊆ J)
    (T : Matrix (J → ι) (J → ι) (Polynomial ℂ)) (f f' : K → ι) :
    tensorWeightedTrace idIdx hKJ T f f' =
      ∑ e : {s : J // s.1 ∉ K} → ι,
        Polynomial.X ^ opWeight idIdx e * T (spliceKJ hKJ f e) (spliceKJ hKJ f' e) := by rfl

/-- Evaluation of `tensorWeightedTrace` on a spliced matrix unit `Matrix.single`. -/
theorem tensorWeightedTrace_single (idIdx : ι) {K J : Finset σ} (hKJ : K ⊆ J)
    (f f' : K → ι) (e e' : {s : J // s.1 ∉ K} → ι) (p : Polynomial ℂ) :
    tensorWeightedTrace idIdx hKJ
        (Matrix.single (spliceKJ hKJ f e) (spliceKJ hKJ f' e') p) =
      if e = e' then
        (Polynomial.X ^ opWeight idIdx e * p) • Matrix.single f f' (1 : Polynomial ℂ)
      else 0 := by
  have hinj : ∀ (a b : K → ι) (c d : {s : J // s.1 ∉ K} → ι),
      spliceKJ hKJ a c = spliceKJ hKJ b d ↔ a = b ∧ c = d := fun a b c d ↦
    ⟨fun h ↦ Prod.ext_iff.mp ((spliceKJEquiv hKJ).injective (a₁ := (a, c)) (a₂ := (b, d)) h),
      by rintro ⟨rfl, rfl⟩; rfl⟩
  refine Matrix.ext fun g g' ↦ ?_; rw [tensorWeightedTrace_apply]
  split_ifs with he
  · subst he
    by_cases hfg : f = g ∧ f' = g'
    · rcases hfg with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single e]; · simp
      · intro h _ hne; simp [hinj, hne.symm]
      · intro hm; exact absurd (Finset.mem_univ e) hm
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hfg, mul_zero]
      exact Finset.sum_eq_zero fun h _ ↦ by
        rw [ite_eq_right_iff.mpr ?_, mul_zero]
        rintro ⟨h1, h2⟩
        exact absurd ⟨((hinj _ _ _ _).mp h1).1, ((hinj _ _ _ _).mp h2).1⟩ hfg
  · simp only [Matrix.zero_apply]
    exact Finset.sum_eq_zero fun h _ ↦ by
      rw [Matrix.single_apply, ite_eq_right_iff.mpr ?_, mul_zero]
      rintro ⟨h1, h2⟩
      exact absurd (((hinj _ _ _ _).mp h1).2.trans ((hinj _ _ _ _).mp h2).2.symm) he

private lemma tensorWeightedTrace_tensorEnum_aux [Fintype σ]
    (op : ι → Matrix α α ℂ) (idIdx : ι) {K J : Finset σ} (hKJ : K ⊆ J)
    (Φ : Matrix (σ → α) (σ → α) ℂ → Matrix (σ → α) (σ → α) ℂ → ℂ) (f f' : K → ι) :
    (∑ e : {s : J // s.1 ∉ K} → ι, Polynomial.X ^ opWeight idIdx e *
      ∑ g : {s : σ // s ∉ J} → ι,
        Polynomial.C (Φ (multiOp op (legsInsert J (spliceKJ hKJ f e) g))ᴴ
          (multiOp op (legsInsert J (spliceKJ hKJ f' e) g))) * Polynomial.X ^ opWeight idIdx g) =
    ∑ h : {s : σ // s ∉ K} → ι,
      Polynomial.C (Φ (multiOp op (legsInsert K f h))ᴴ
        (multiOp op (legsInsert K f' h))) * Polynomial.X ^ opWeight idIdx h := by
  simp_rw [Finset.mul_sum]; rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (notMemSubEquiv hKJ) _ _ fun ⟨e, g⟩ ↦ ?_
  rw [opWeight_notMemSubEquiv, ← legsInsert_spliceKJ hKJ f e g,
    ← legsInsert_spliceKJ hKJ f' e g, pow_add]; ring

/-- **Proposition 5.2**: weighted trace of `tensorEnumA` along `K ⊆ J` recovers `tensorEnumA`
on `K`. -/
theorem tensorWeightedTrace_tensorEnumA [Fintype σ] [Fintype α]
    (op : ι → Matrix α α ℂ) (idIdx : ι) {K J : Finset σ} (hKJ : K ⊆ J)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    tensorWeightedTrace idIdx hKJ (tensorEnumA op idIdx J M₁ M₂) =
      tensorEnumA op idIdx K M₁ M₂ := by
  refine Matrix.ext fun f f' ↦ ?_; simp only [tensorWeightedTrace_apply, tensorEnumA_apply]
  exact tensorWeightedTrace_tensorEnum_aux op idIdx hKJ
    (fun X Y ↦ (X * M₁).trace * (Y * M₂).trace) f f'

/-- **Proposition 5.2**: weighted trace of `tensorEnumB` along `K ⊆ J` recovers `tensorEnumB`
on `K`. -/
theorem tensorWeightedTrace_tensorEnumB [Fintype σ] [Fintype α]
    (op : ι → Matrix α α ℂ) (idIdx : ι) {K J : Finset σ} (hKJ : K ⊆ J)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    tensorWeightedTrace idIdx hKJ (tensorEnumB op idIdx J M₁ M₂) =
      tensorEnumB op idIdx K M₁ M₂ := by
  refine Matrix.ext fun f f' ↦ ?_; simp only [tensorWeightedTrace_apply, tensorEnumB_apply]
  exact tensorWeightedTrace_tensorEnum_aux op idIdx hKJ (fun X Y ↦ (X * M₁ * Y * M₂).trace) f f'

end MultiLeg

end WeightedTraces

end Papers.arxiv_2211_02756
