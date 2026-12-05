module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ying Zhao, "Skew constacyclic codes over a class of finite commutative semisimple rings",
arXiv:2205.08964 (v1, 2022), https://arxiv.org/abs/2205.08964.
Original paper copyright (c) 2022 Ying Zhao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Lattice.Nat
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import TauCeti.InformationTheory.Hamming

/-!
# Decomposition of Linear Codes over Product Rings

This module formalizes the Gray-weight isomorphism, componentwise code decomposition,
generator-matrix decomposition, minimum-distance formula, and Euclidean-dual decomposition for
linear codes of length $n$ over the product ring $R = \prod_{j=1}^t F$, modeled as `Fin t → F`
with canonical basis idempotents `Pi.single j (1 : F)`.

## Main declarations

- `Papers.arxiv_2205_08964.phiEquiv`, `Papers.arxiv_2205_08964.phiEquiv_def`,
  `Papers.arxiv_2205_08964.phiEquiv_apply`,
  `Papers.arxiv_2205_08964.phiEquiv_symm_apply`: the `F`-linear isomorphism
  `(Fin n → (Fin t → F)) ≃ₗ[F] (Fin (t * n) → F)` stacking the `t` coordinate columns.
- `Papers.arxiv_2205_08964.grayWeight`, `Papers.arxiv_2205_08964.grayWeight_def`,
  `Papers.arxiv_2205_08964.grayWeight_eq_sum_hammingNorm`,
  `Papers.arxiv_2205_08964.grayDist`, `Papers.arxiv_2205_08964.grayDist_def`,
  `Papers.arxiv_2205_08964.grayDist_eq_hammingDist_phiEquiv`,
  `Papers.arxiv_2205_08964.grayDist_eq_sum_hammingDist`,
  `Papers.arxiv_2205_08964.grayMinDist`, `Papers.arxiv_2205_08964.grayMinDist_def`,
  `Papers.arxiv_2205_08964.grayMinDist_eq_sInf`, `Papers.arxiv_2205_08964.phiCode`,
  `Papers.arxiv_2205_08964.phiCode_def`, `Papers.arxiv_2205_08964.mem_phiCode_iff`,
  `Papers.arxiv_2205_08964.hammingMinDist_phiCode`: Gray weight, Gray distance, minimum Gray
  distance, and distance preservation of `phiEquiv`.
- `Papers.arxiv_2205_08964.componentCode`,
  `Papers.arxiv_2205_08964.mem_componentCode_iff`,
  `Papers.arxiv_2205_08964.mem_componentCode_iff_exists`,
  `Papers.arxiv_2205_08964.assembleCode`,
  `Papers.arxiv_2205_08964.mem_assembleCode_iff`,
  `Papers.arxiv_2205_08964.assembleCode_eq_iSup`,
  `Papers.arxiv_2205_08964.code_eq_iSup_componentCode`,
  `Papers.arxiv_2205_08964.assembleCode_componentCode`,
  `Papers.arxiv_2205_08964.componentCode_assembleCode`,
  `Papers.arxiv_2205_08964.codeDecompOrderIso`,
  `Papers.arxiv_2205_08964.codeDecompOrderIso_apply`,
  `Papers.arxiv_2205_08964.codeDecompOrderIso_symm_apply`: order isomorphism between linear
  codes over `Fin t → F` and `t`-tuples of linear codes over `F`.
- `Papers.arxiv_2205_08964.ringBlockGenMatrix`,
  `Papers.arxiv_2205_08964.ringBlockGenMatrix_apply`,
  `Papers.arxiv_2205_08964.span_ringBlockGenMatrix_eq`,
  `Papers.arxiv_2205_08964.fieldBlockDiagGenMatrix`,
  `Papers.arxiv_2205_08964.fieldBlockDiagGenMatrix_apply`,
  `Papers.arxiv_2205_08964.isGeneratorMatrix_fieldBlockDiagGenMatrix`: block generator matrices
  for an assembled ring-linear code and its `F`-linear Gray image.
- `Papers.arxiv_2205_08964.grayMinDist_assembleCode_of_ne_bot`,
  `Papers.arxiv_2205_08964.grayMinDist_assembleCode_filter`,
  `Papers.arxiv_2205_08964.grayMinDist_assembleCode_of_forall_eq_bot`: minimum Gray distance of
  an assembled code as the minimum of the Hamming minimum distances of its nonzero component codes.
- `Papers.arxiv_2205_08964.euclideanDual_assembleCode`,
  `Papers.arxiv_2205_08964.componentCode_euclideanDual`,
  `Papers.arxiv_2205_08964.isSelfOrthogonal_assembleCode_iff`,
  `Papers.arxiv_2205_08964.euclideanDual_le_assembleCode_iff`,
  `Papers.arxiv_2205_08964.isSelfDual_assembleCode_iff`,
  `Papers.arxiv_2205_08964.isSelfOrthogonal_iff_forall_componentCode`,
  `Papers.arxiv_2205_08964.isSelfDual_iff_forall_componentCode`: Euclidean dual,
  self-orthogonality, and self-duality decompositions across the `t` components.

## Source correspondence

- `CodeoverR.tex` (`arXiv:2205.08964v1`, Section 3.2, lines
  159–305):
  - Gray map `φ`, Gray weight `wt_G`, Gray distance `d_G`, Definitions 3.10–3.12, Remark 3.3,
    Proposition 3.13 (lines 209–212), and Corollary 3.14 (lines 230–233): `phiEquiv`,
    `grayWeight`, `grayDist_eq_hammingDist_phiEquiv`, `phiCode`, `hammingMinDist_phiCode`.
  - Component codes `C_j`, Definitions 3.15–3.16, and Theorem 3.17 (`\label{decomposingcodes}`,
    lines 235–273): `componentCode`, `assembleCode`, `assembleCode_eq_iSup`, `codeDecompOrderIso`,
    `ringBlockGenMatrix`, `span_ringBlockGenMatrix_eq`, `fieldBlockDiagGenMatrix`,
    `isGeneratorMatrix_fieldBlockDiagGenMatrix`, `grayMinDist_assembleCode_of_ne_bot`,
    `grayMinDist_assembleCode_filter`.
  - Theorem 3.18 (`\label{dualcodesoverR}`, lines 279–285): `euclideanDual_assembleCode`,
    `componentCode_euclideanDual`, `isSelfOrthogonal_assembleCode_iff`,
    `euclideanDual_le_assembleCode_iff`, `isSelfDual_assembleCode_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_08964

section GrayMap

/-- The `F`-linear isomorphism identifying `(Fin t → F)^n` with `F^(t * n)` by stacking the `t`
coordinate columns `(x_{0j}, ..., x_{n-1,j})` in order. -/
def phiEquiv (F : Type*) [CommSemiring F] (t n : ℕ) :
    (Fin n → (Fin t → F)) ≃ₗ[F] (Fin (t * n) → F) where
  toFun x idx :=
    let p := finProdFinEquiv.symm idx
    x p.2 p.1
  invFun y i j := y (finProdFinEquiv (j, i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext i j
    simp
  right_inv y := by
    ext idx
    exact congrArg y (finProdFinEquiv.apply_symm_apply idx)

/-- Definitional unfolding of `phiEquiv`. -/
theorem phiEquiv_def (F : Type*) [CommSemiring F] (t n : ℕ) (x : Fin n → (Fin t → F)) :
    phiEquiv F t n x = fun idx ↦
      let p := finProdFinEquiv.symm idx
      x p.2 p.1 :=
  rfl

/-- Evaluation of `phiEquiv` at a flattened coordinate index. -/
@[simp, grind =]
theorem phiEquiv_apply (F : Type*) [CommSemiring F] (t n : ℕ) (x : Fin n → (Fin t → F))
    (idx : Fin (t * n)) :
    phiEquiv F t n x idx =
      let p := finProdFinEquiv.symm idx
      x p.2 p.1 :=
  rfl

/-- Evaluation of `(phiEquiv F t n).symm` at a ring-coordinate index `i` and component `j`. -/
@[simp, grind =]
theorem phiEquiv_symm_apply (F : Type*) [CommSemiring F] (t n : ℕ) (y : Fin (t * n) → F)
    (i : Fin n) (j : Fin t) :
    (phiEquiv F t n).symm y i j = y (finProdFinEquiv (j, i)) :=
  rfl

/-- The Gray weight of a word over `Fin t → F`, defined as the Hamming weight of its image under
`phiEquiv`. -/
def grayWeight (F : Type*) [CommSemiring F] [DecidableEq F] {t n : ℕ}
    (x : Fin n → (Fin t → F)) : ℕ :=
  hammingNorm (phiEquiv F t n x)

/-- Definitional unfolding of `grayWeight`. -/
theorem grayWeight_def (F : Type*) [CommSemiring F] [DecidableEq F] {t n : ℕ}
    (x : Fin n → (Fin t → F)) :
    grayWeight F x = hammingNorm (phiEquiv F t n x) :=
  rfl

private lemma grayWeight_eq_sum_prod (F : Type*) [CommSemiring F] [DecidableEq F] {t n : ℕ}
    (x : Fin n → (Fin t → F)) :
    grayWeight F x = ∑ p : Fin t × Fin n, if x p.2 p.1 ≠ 0 then 1 else 0 := by
  rw [grayWeight_def, ← Equiv.hammingNorm_comp finProdFinEquiv]
  simp only [hammingNorm, Finset.card_filter, Function.comp_apply, phiEquiv_def,
    Equiv.symm_apply_apply]

/-- The Gray weight of a word `x : Fin n → (Fin t → F)` equals the sum of the Hamming weights of
its `n` ring entries `x i : Fin t → F`. -/
theorem grayWeight_eq_sum_hammingNorm (F : Type*) [CommSemiring F] [DecidableEq F] {t n : ℕ}
    (x : Fin n → (Fin t → F)) :
    grayWeight F x = ∑ i : Fin n, hammingNorm (x i) := by
  rw [grayWeight_eq_sum_prod, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [hammingNorm, Finset.card_filter]

private lemma grayWeight_eq_sum_hammingNorm_col (F : Type*) [CommSemiring F] [DecidableEq F]
    {t n : ℕ} (x : Fin n → (Fin t → F)) :
    grayWeight F x = ∑ j : Fin t, hammingNorm (fun i ↦ x i j) := by
  rw [grayWeight_eq_sum_prod, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [hammingNorm, Finset.card_filter]

/-- The Gray distance between two words over `Fin t → F`, defined as the Gray weight of their
difference. -/
def grayDist (F : Type*) [CommRing F] [DecidableEq F] {t n : ℕ}
    (x y : Fin n → (Fin t → F)) : ℕ :=
  grayWeight F (x - y)

/-- Definitional unfolding of `grayDist`. -/
theorem grayDist_def (F : Type*) [CommRing F] [DecidableEq F] {t n : ℕ}
    (x y : Fin n → (Fin t → F)) :
    grayDist F x y = grayWeight F (x - y) :=
  rfl

/-- The isomorphism `phiEquiv` is distance-preserving from Gray distance to Hamming distance. -/
theorem grayDist_eq_hammingDist_phiEquiv (F : Type*) [CommRing F] [DecidableEq F] {t n : ℕ}
    (x y : Fin n → (Fin t → F)) :
    grayDist F x y = hammingDist (phiEquiv F t n x) (phiEquiv F t n y) := by
  rw [grayDist_def, grayWeight_def, map_sub, TauCeti.hammingDist_eq_hammingNorm_sub]

/-- The Gray distance between `x` and `y` equals the sum of the Hamming distances between their
ring entries `x i` and `y i`. -/
theorem grayDist_eq_sum_hammingDist (F : Type*) [CommRing F] [DecidableEq F] {t n : ℕ}
    (x y : Fin n → (Fin t → F)) :
    grayDist F x y = ∑ i : Fin n, hammingDist (x i) (y i) := by
  rw [grayDist_def, grayWeight_eq_sum_hammingNorm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.sub_apply, TauCeti.hammingDist_eq_hammingNorm_sub]

/-- The minimum Gray distance of a set of codewords over `Fin t → F`, defined as the minimum
Hamming distance of its image under `phiEquiv`. -/
noncomputable def grayMinDist (F : Type*) [CommRing F] [DecidableEq F] {t n : ℕ}
    (C : Set (Fin n → (Fin t → F))) : ℕ :=
  Set.hammingMinDist (phiEquiv F t n '' C)

/-- Definitional unfolding of `grayMinDist`. -/
theorem grayMinDist_def (F : Type*) [CommRing F] [DecidableEq F] {t n : ℕ}
    (C : Set (Fin n → (Fin t → F))) :
    grayMinDist F C = Set.hammingMinDist (phiEquiv F t n '' C) :=
  rfl

/-- The minimum Gray distance of `C` is the infimum of `grayDist F x y` over distinct codewords
`x, y ∈ C` (and `0` if `C` contains at most one codeword). -/
theorem grayMinDist_eq_sInf (F : Type*) [CommRing F] [DecidableEq F] {t n : ℕ}
    (C : Set (Fin n → (Fin t → F))) :
    grayMinDist F C = sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ grayDist F x y = d} := by
  rw [grayMinDist_def, Set.hammingMinDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy, rfl⟩
    exact ⟨x, hx, y, hy, fun h ↦ hxy (congrArg _ h), grayDist_eq_hammingDist_phiEquiv F x y⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨phiEquiv F t n x, Set.mem_image_of_mem _ hx,
      phiEquiv F t n y, Set.mem_image_of_mem _ hy,
      (phiEquiv F t n).injective.ne hxy, (grayDist_eq_hammingDist_phiEquiv F x y).symm⟩

/-- The `F`-linear code of length `t * n` obtained as the image of a linear code `C` of length `n`
over `Fin t → F` under `phiEquiv`. -/
def phiCode (F : Type*) [CommRing F] {t n : ℕ}
    (C : TauCeti.LinearCode (Fin t → F) (Fin n)) : TauCeti.LinearCode F (Fin (t * n)) :=
  (C.restrictScalars F).map (phiEquiv F t n).toLinearMap

/-- Definitional unfolding of `phiCode`. -/
theorem phiCode_def (F : Type*) [CommRing F] {t n : ℕ}
    (C : TauCeti.LinearCode (Fin t → F) (Fin n)) :
    phiCode F C = (C.restrictScalars F).map (phiEquiv F t n).toLinearMap :=
  rfl

/-- Membership in `phiCode F C` corresponds to membership of the preimage under `phiEquiv` in
`C`. -/
@[simp, grind =]
theorem mem_phiCode_iff (F : Type*) [CommRing F] {t n : ℕ}
    (C : TauCeti.LinearCode (Fin t → F) (Fin n)) (y : Fin (t * n) → F) :
    y ∈ phiCode F C ↔ (phiEquiv F t n).symm y ∈ C := by
  rw [phiCode_def, Submodule.mem_map_equiv]
  rfl

/-- The minimum Hamming distance of the `F`-linear image `phiCode F C` equals the minimum Gray
distance of `C`. -/
theorem hammingMinDist_phiCode (F : Type*) [CommRing F] [DecidableEq F] {t n : ℕ}
    (C : TauCeti.LinearCode (Fin t → F) (Fin n)) :
    Set.hammingMinDist (phiCode F C : Set (Fin (t * n) → F)) =
      grayMinDist F (C : Set (Fin n → (Fin t → F))) := by
  rw [grayMinDist_def]
  refine congrArg Set.hammingMinDist ?_
  ext y
  rw [SetLike.mem_coe, mem_phiCode_iff, Set.mem_image]
  constructor
  · intro hy
    exact ⟨(phiEquiv F t n).symm y, hy, LinearEquiv.apply_symm_apply _ y⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx

end GrayMap

section ComponentDecomposition

private lemma sum_single_smul_eq {F : Type*} [CommSemiring F] {t n : ℕ}
    (x : Fin n → (Fin t → F)) :
    (∑ j : Fin t, fun i ↦ x i j • Pi.single j (1 : F)) = x := by
  ext i k
  simp [Finset.sum_apply, Pi.single_apply]

/-- The `j`-th component code over `F` of a linear code `C` over `Fin t → F`, consisting of all
`v : Fin n → F` whose embedding `fun i ↦ v i • Pi.single j (1 : F)` lies in `C`. -/
def componentCode {F : Type*} [CommRing F] {t n : ℕ}
    (C : TauCeti.LinearCode (Fin t → F) (Fin n)) (j : Fin t) :
    TauCeti.LinearCode F (Fin n) where
  carrier := {v : Fin n → F | (fun i ↦ v i • Pi.single j (1 : F)) ∈ C}
  zero_mem' := by
    change (fun _ : Fin n ↦ (0 : F) • Pi.single j (1 : F)) ∈ C
    have h0 : (fun _ : Fin n ↦ (0 : F) • Pi.single j (1 : F)) = 0 := by
      ext i k
      simp
    rw [h0]
    exact C.zero_mem
  add_mem' {u v} hu hv := by
    change (fun i ↦ (u i + v i) • Pi.single j (1 : F)) ∈ C
    have h : (fun i ↦ (u i + v i) • Pi.single j (1 : F)) =
        (fun i ↦ u i • Pi.single j (1 : F)) + (fun i ↦ v i • Pi.single j (1 : F)) := by
      ext i k
      simp [add_mul]
    rw [h]
    exact C.add_mem hu hv
  smul_mem' c {v} hv := by
    change (fun i ↦ (c • v i) • Pi.single j (1 : F)) ∈ C
    have h : (fun i ↦ (c • v i) • Pi.single j (1 : F)) =
        (fun _ : Fin t ↦ c) • (fun i ↦ v i • Pi.single j (1 : F)) := by
      ext i k
      simp [mul_assoc]
    rw [h]
    exact C.smul_mem (fun _ ↦ c) hv

/-- Membership in `componentCode C j` in terms of the canonical idempotent embedding. -/
@[simp, grind =]
theorem mem_componentCode_iff {F : Type*} [CommRing F] {t n : ℕ}
    (C : TauCeti.LinearCode (Fin t → F) (Fin n)) (j : Fin t) (v : Fin n → F) :
    v ∈ componentCode C j ↔ (fun i ↦ v i • Pi.single j (1 : F)) ∈ C :=
  Iff.rfl

/-- A word `v : Fin n → F` belongs to `componentCode C j` if and only if it is the `j`-th
coordinate projection of some codeword `x ∈ C`. -/
theorem mem_componentCode_iff_exists {F : Type*} [CommRing F] {t n : ℕ}
    (C : TauCeti.LinearCode (Fin t → F) (Fin n)) (j : Fin t) (v : Fin n → F) :
    v ∈ componentCode C j ↔ ∃ x ∈ C, ∀ i, x i j = v i := by
  rw [mem_componentCode_iff]
  constructor
  · intro hv
    let x : Fin n → (Fin t → F) := fun i ↦ v i • Pi.single j (1 : F)
    refine ⟨x, hv, fun i ↦ by simp [x]⟩
  · rintro ⟨x, hx, hxj⟩
    have h : (fun i ↦ v i • Pi.single j (1 : F)) =
        (Pi.single j (1 : F) : Fin t → F) • x := by
      ext i k
      by_cases hk : k = j
      · subst hk
        simp [hxj i]
      · simp [hk]
    rw [h]
    exact C.smul_mem (Pi.single j (1 : F)) hx

/-- The linear code over `Fin t → F` assembled from a family `Ccomp` of `t` linear codes over `F`
by requiring the `j`-th coordinate column of each codeword to lie in `Ccomp j`. -/
def assembleCode {F : Type*} [CommRing F] {t n : ℕ}
    (Ccomp : Fin t → TauCeti.LinearCode F (Fin n)) :
    TauCeti.LinearCode (Fin t → F) (Fin n) where
  carrier := {x : Fin n → (Fin t → F) | ∀ j : Fin t, (fun i ↦ x i j) ∈ Ccomp j}
  zero_mem' j := (Ccomp j).zero_mem
  add_mem' hx hy j := (Ccomp j).add_mem (hx j) (hy j)
  smul_mem' a {x} hx j := by
    change (fun i ↦ (a • x) i j) ∈ Ccomp j
    have h : (fun i ↦ (a • x) i j) = a j • (fun i ↦ x i j) := rfl
    rw [h]
    exact (Ccomp j).smul_mem (a j) (hx j)

/-- Membership in `assembleCode Ccomp` holds if and only if each coordinate column lies in the
corresponding component code. -/
@[simp, grind =]
theorem mem_assembleCode_iff {F : Type*} [CommRing F] {t n : ℕ}
    (Ccomp : Fin t → TauCeti.LinearCode F (Fin n)) (x : Fin n → (Fin t → F)) :
    x ∈ assembleCode Ccomp ↔ ∀ j : Fin t, (fun i ↦ x i j) ∈ Ccomp j :=
  Iff.rfl

private lemma single_smul_mem_assembleCode {F : Type*} [CommRing F] {t n : ℕ}
    (Ccomp : Fin t → TauCeti.LinearCode F (Fin n)) {j : Fin t} {v : Fin n → F}
    (hv : v ∈ Ccomp j) :
    (fun i ↦ v i • Pi.single j (1 : F)) ∈ assembleCode Ccomp := by
  rw [mem_assembleCode_iff]
  intro j'
  by_cases hj : j' = j
  · subst hj
    simpa using hv
  · have h0 : (fun i ↦ (v i • Pi.single j (1 : F)) j') = 0 := by
      ext i
      simp [hj]
    rw [h0]
    exact (Ccomp j').zero_mem

/-- Every assembled code equals the internal sum `⨆ j, Ccomp j * e_j` of the submodules generated
by its component codes along the canonical basis idempotents. -/
theorem assembleCode_eq_iSup {F : Type*} [CommRing F] {t n : ℕ}
    (Ccomp : Fin t → TauCeti.LinearCode F (Fin n)) :
    assembleCode Ccomp =
      ⨆ j : Fin t, Submodule.span (Fin t → F)
        ((fun v : Fin n → F ↦ fun i ↦ v i • Pi.single j (1 : F)) ''
          (Ccomp j : Set (Fin n → F))) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [mem_assembleCode_iff] at hx
    rw [← sum_single_smul_eq x]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    refine le_iSup (fun j : Fin t ↦ Submodule.span (Fin t → F)
      ((fun v : Fin n → F ↦ fun i ↦ v i • Pi.single j (1 : F)) ''
        (Ccomp j : Set (Fin n → F)))) j ?_
    exact Submodule.subset_span ⟨fun i ↦ x i j, hx j, rfl⟩
  · refine iSup_le fun j ↦ Submodule.span_le.mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    exact single_smul_mem_assembleCode Ccomp hv

/-- Reassembling the component codes of `C` recovers `C`. -/
@[simp]
theorem assembleCode_componentCode {F : Type*} [CommRing F] {t n : ℕ}
    (C : TauCeti.LinearCode (Fin t → F) (Fin n)) :
    assembleCode (componentCode C) = C := by
  ext x
  rw [mem_assembleCode_iff]
  constructor
  · intro hx
    rw [← sum_single_smul_eq x]
    exact C.sum_mem fun j _ ↦ (mem_componentCode_iff C j _).mp (hx j)
  · intro hx j
    exact (mem_componentCode_iff_exists C j _).mpr ⟨x, hx, fun _ ↦ rfl⟩

/-- Any linear code `C` over `Fin t → F` decomposes as `⨆ j, (componentCode C j) * e_j`. -/
theorem code_eq_iSup_componentCode {F : Type*} [CommRing F] {t n : ℕ}
    (C : TauCeti.LinearCode (Fin t → F) (Fin n)) :
    C = ⨆ j : Fin t, Submodule.span (Fin t → F)
      ((fun v : Fin n → F ↦ fun i ↦ v i • Pi.single j (1 : F)) ''
        (componentCode C j : Set (Fin n → F))) := by
  conv_lhs => rw [← assembleCode_componentCode C]
  exact assembleCode_eq_iSup (componentCode C)

/-- Extracting the component codes of `assembleCode Ccomp` recovers `Ccomp`. -/
@[simp]
theorem componentCode_assembleCode {F : Type*} [CommRing F] {t n : ℕ}
    (Ccomp : Fin t → TauCeti.LinearCode F (Fin n)) :
    componentCode (assembleCode Ccomp) = Ccomp := by
  ext j v
  rw [mem_componentCode_iff, mem_assembleCode_iff]
  constructor
  · intro hv
    simpa using hv j
  · intro hv
    exact (mem_assembleCode_iff Ccomp _).mp (single_smul_mem_assembleCode Ccomp hv)

/-- The order isomorphism between linear codes of length `n` over `Fin t → F` and `t`-tuples of
linear codes of length `n` over `F`. -/
def codeDecompOrderIso (F : Type*) [CommRing F] (t n : ℕ) :
    TauCeti.LinearCode (Fin t → F) (Fin n) ≃o (Fin t → TauCeti.LinearCode F (Fin n)) where
  toFun := componentCode
  invFun := assembleCode
  left_inv := assembleCode_componentCode
  right_inv := componentCode_assembleCode
  map_rel_iff' {C D} := by
    constructor
    · intro hCD
      rw [← assembleCode_componentCode C, ← assembleCode_componentCode D]
      intro x hx
      rw [mem_assembleCode_iff] at hx ⊢
      exact fun j ↦ hCD j (hx j)
    · intro hCD j v hv
      exact hCD hv

/-- Forward evaluation of `codeDecompOrderIso`. -/
@[simp]
theorem codeDecompOrderIso_apply (F : Type*) [CommRing F] (t n : ℕ)
    (C : TauCeti.LinearCode (Fin t → F) (Fin n)) :
    codeDecompOrderIso F t n C = componentCode C :=
  rfl

/-- Inverse evaluation of `codeDecompOrderIso`. -/
@[simp]
theorem codeDecompOrderIso_symm_apply (F : Type*) [CommRing F] (t n : ℕ)
    (Ccomp : Fin t → TauCeti.LinearCode F (Fin n)) :
    (codeDecompOrderIso F t n).symm Ccomp = assembleCode Ccomp :=
  rfl

end ComponentDecomposition

section GeneratorMatrices

/-- The block generator matrix over `Fin t → F` formed by stacking `G j • e_j` for `j : Fin t`. -/
def ringBlockGenMatrix {F : Type*} [CommSemiring F] {t n : ℕ} {k : Fin t → ℕ}
    (G : ∀ j : Fin t, Matrix (Fin (k j)) (Fin n) F) :
    Matrix ((j : Fin t) × Fin (k j)) (Fin n) (Fin t → F) :=
  Matrix.of fun p i ↦ G p.1 p.2 i • Pi.single p.1 (1 : F)

/-- Entry evaluation of `ringBlockGenMatrix`. -/
@[simp, grind =]
theorem ringBlockGenMatrix_apply {F : Type*} [CommSemiring F] {t n : ℕ} {k : Fin t → ℕ}
    (G : ∀ j : Fin t, Matrix (Fin (k j)) (Fin n) F) (p : (j : Fin t) × Fin (k j))
    (i : Fin n) :
    ringBlockGenMatrix G p i = G p.1 p.2 i • Pi.single p.1 (1 : F) :=
  rfl

/-- The block-diagonal generator matrix over `F` with diagonal blocks `G j` for `j : Fin t`. -/
def fieldBlockDiagGenMatrix {F : Type*} [CommSemiring F] {t n : ℕ} {k : Fin t → ℕ}
    (G : ∀ j : Fin t, Matrix (Fin (k j)) (Fin n) F) :
    Matrix ((j : Fin t) × Fin (k j)) (Fin (t * n)) F :=
  Matrix.of fun p idx ↦
    let q := finProdFinEquiv.symm idx
    if q.1 = p.1 then G p.1 p.2 q.2 else 0

/-- Entry evaluation of `fieldBlockDiagGenMatrix`. -/
@[simp, grind =]
theorem fieldBlockDiagGenMatrix_apply {F : Type*} [CommSemiring F] {t n : ℕ} {k : Fin t → ℕ}
    (G : ∀ j : Fin t, Matrix (Fin (k j)) (Fin n) F) (p : (j : Fin t) × Fin (k j))
    (idx : Fin (t * n)) :
    fieldBlockDiagGenMatrix G p idx =
      let q := finProdFinEquiv.symm idx
      if q.1 = p.1 then G p.1 p.2 q.2 else 0 :=
  rfl

private lemma fieldBlockDiagGenMatrix_row_eq {F : Type*} [CommSemiring F] {t n : ℕ}
    {k : Fin t → ℕ} (G : ∀ j : Fin t, Matrix (Fin (k j)) (Fin n) F)
    (p : (j : Fin t) × Fin (k j)) :
    (fieldBlockDiagGenMatrix G).row p = phiEquiv F t n ((ringBlockGenMatrix G).row p) := by
  ext idx
  obtain ⟨⟨j', i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rcases p with ⟨j, r⟩
  rw [Matrix.row_apply, fieldBlockDiagGenMatrix_apply, phiEquiv_apply]
  dsimp only
  rw [Equiv.symm_apply_apply]
  by_cases h : j' = j <;> simp [h]

private lemma ringBlockGenMatrix_row_mem_assembleCode {F : Type*} [Field F] {t n : ℕ}
    {k : Fin t → ℕ} (Ccomp : Fin t → TauCeti.LinearCode F (Fin n))
    (G : ∀ j : Fin t, Matrix (Fin (k j)) (Fin n) F)
    (hG : ∀ j : Fin t, (Ccomp j).IsGeneratorMatrix (G j))
    (p : (j : Fin t) × Fin (k j)) :
    (ringBlockGenMatrix G).row p ∈ assembleCode Ccomp := by
  rcases p with ⟨j, r⟩
  refine single_smul_mem_assembleCode Ccomp ?_
  rw [← (TauCeti.LinearCode.isGeneratorMatrix_def (Ccomp j) (G j)).mp (hG j)]
  exact Matrix.row_mem_generatedBy (G j) r

private lemma span_field_ringBlockGenMatrix_eq {F : Type*} [Field F] {t n : ℕ}
    {k : Fin t → ℕ} (Ccomp : Fin t → TauCeti.LinearCode F (Fin n))
    (G : ∀ j : Fin t, Matrix (Fin (k j)) (Fin n) F)
    (hG : ∀ j : Fin t, (Ccomp j).IsGeneratorMatrix (G j)) :
    Submodule.span F (Set.range (ringBlockGenMatrix G).row) =
      (assembleCode Ccomp).restrictScalars F := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact ringBlockGenMatrix_row_mem_assembleCode Ccomp G hG p
  · intro x hx
    change x ∈ assembleCode Ccomp at hx
    rw [mem_assembleCode_iff] at hx
    have ha : ∀ j : Fin t, ∃ a : Fin (k j) → F, Matrix.vecMul a (G j) = fun i ↦ x i j := by
      intro j
      rw [← Matrix.mem_generatedBy_iff,
        (TauCeti.LinearCode.isGeneratorMatrix_def (Ccomp j) (G j)).mp (hG j)]
      exact hx j
    let a : ∀ j : Fin t, Fin (k j) → F := fun j ↦ (ha j).choose
    have ha_spec : ∀ j : Fin t, Matrix.vecMul (a j) (G j) = fun i ↦ x i j :=
      fun j ↦ (ha j).choose_spec
    have hsum : (∑ p : (j : Fin t) × Fin (k j), a p.1 p.2 • (ringBlockGenMatrix G).row p) = x := by
      ext i j'
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, ringBlockGenMatrix_apply,
        smul_eq_mul]
      have hterm : ∀ j : Fin t,
          (∑ r : Fin (k j), a j r * (G j r i * (Pi.single j (1 : F) : Fin t → F) j')) =
            if j' = j then x i j' else 0 := by
        intro j
        by_cases hj : j' = j
        · subst hj
          simp only [Pi.single_eq_same, mul_one, ↓reduceIte]
          have hmul := congrFun (ha_spec j') i
          simpa [Matrix.vecMul, dotProduct] using hmul
        · simp [hj]
      simp [hterm]
    rw [← hsum]
    exact Submodule.sum_mem _ fun p _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self p))

/-- If `G j` is a generator matrix of `Ccomp j` for each `j : Fin t`, then `ringBlockGenMatrix G`
generates `assembleCode Ccomp` over `Fin t → F`. -/
theorem span_ringBlockGenMatrix_eq {F : Type*} [Field F] {t n : ℕ} {k : Fin t → ℕ}
    (Ccomp : Fin t → TauCeti.LinearCode F (Fin n))
    (G : ∀ j : Fin t, Matrix (Fin (k j)) (Fin n) F)
    (hG : ∀ j : Fin t, (Ccomp j).IsGeneratorMatrix (G j)) :
    Submodule.span (Fin t → F) (Set.range (ringBlockGenMatrix G).row) = assembleCode Ccomp := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact ringBlockGenMatrix_row_mem_assembleCode Ccomp G hG p
  · intro x hx
    have hx' : x ∈ Submodule.span F (Set.range (ringBlockGenMatrix G).row) := by
      rw [span_field_ringBlockGenMatrix_eq Ccomp G hG]
      exact hx
    have hle : Submodule.span F (Set.range (ringBlockGenMatrix G).row) ≤
        (Submodule.span (Fin t → F) (Set.range (ringBlockGenMatrix G).row)).restrictScalars F :=
      Submodule.span_le.mpr fun y hy ↦ Submodule.subset_span hy
    exact hle hx'

/-- If `G j` is a generator matrix of `Ccomp j` for each `j : Fin t`, then
`fieldBlockDiagGenMatrix G` is a generator matrix of `phiCode F (assembleCode Ccomp)`. -/
theorem isGeneratorMatrix_fieldBlockDiagGenMatrix {F : Type*} [Field F] {t n : ℕ}
    {k : Fin t → ℕ} (Ccomp : Fin t → TauCeti.LinearCode F (Fin n))
    (G : ∀ j : Fin t, Matrix (Fin (k j)) (Fin n) F)
    (hG : ∀ j : Fin t, (Ccomp j).IsGeneratorMatrix (G j)) :
    (phiCode F (assembleCode Ccomp)).IsGeneratorMatrix (fieldBlockDiagGenMatrix G) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows,
    phiCode_def, ← span_field_ringBlockGenMatrix_eq Ccomp G hG, Submodule.map_span]
  congr 1
  ext y
  simp [fieldBlockDiagGenMatrix_row_eq]

end GeneratorMatrices

section MinimumDistance

private lemma ne_bot_iff_exists_ne_zero {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (S : Submodule R M) : S ≠ ⊥ ↔ ∃ x ∈ S, x ≠ 0 := by
  rw [ne_eq, Submodule.eq_bot_iff]
  push Not
  rfl

private lemma grayMinDist_eq_sInf_grayWeight {F : Type*} [CommRing F] [DecidableEq F] {t n : ℕ}
    (C : TauCeti.LinearCode (Fin t → F) (Fin n)) :
    grayMinDist F (C : Set (Fin n → (Fin t → F))) =
      sInf {d | ∃ x ∈ C, x ≠ 0 ∧ grayWeight F x = d} := by
  rw [← hammingMinDist_phiCode F C, ← Submodule.coe_toAddSubgroup (phiCode F C),
    Set.hammingMinDist_eq_sInf_hammingNorm (E := (phiCode F C).toAddSubgroup)]
  congr 1
  ext d
  constructor
  · rintro ⟨y, hy, hy0, rfl⟩
    refine ⟨(phiEquiv F t n).symm y, (mem_phiCode_iff F C y).mp hy, ?_, ?_⟩
    · intro h0
      apply hy0
      simpa using congrArg (phiEquiv F t n) h0
    · rw [grayWeight_def, LinearEquiv.apply_symm_apply]
  · rintro ⟨x, hx, hx0, rfl⟩
    refine ⟨phiEquiv F t n x, (mem_phiCode_iff F C _).mpr (by simpa using hx), ?_, rfl⟩
    intro h0
    apply hx0
    simpa using congrArg (phiEquiv F t n).symm h0

private lemma grayMinDist_assembleCode_le_of_ne_bot {F : Type*} [CommRing F] [DecidableEq F]
    {t n : ℕ} (Ccomp : Fin t → TauCeti.LinearCode F (Fin n)) (j : Fin t)
    (hj : Ccomp j ≠ ⊥) :
    grayMinDist F (assembleCode Ccomp : Set (Fin n → (Fin t → F))) ≤
      Set.hammingMinDist (Ccomp j : Set (Fin n → F)) := by
  have hj' : (Ccomp j).toAddSubgroup ≠ ⊥ := by
    intro h
    apply hj
    ext v
    exact AddSubgroup.ext_iff.mp h v
  obtain ⟨v, hv, hv0, hmin⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist (E := (Ccomp j).toAddSubgroup) hj'
  let x : Fin n → (Fin t → F) := fun i ↦ v i • Pi.single j (1 : F)
  have hx : x ∈ assembleCode Ccomp := single_smul_mem_assembleCode Ccomp hv
  have hx0 : x ≠ 0 := by
    intro h0
    apply hv0
    ext i
    have hi := congrFun (congrFun h0 i) j
    simpa [x] using hi
  have hwt : grayWeight F x = hammingNorm v := by
    rw [grayWeight_eq_sum_hammingNorm_col]
    have hterm : ∀ j' : Fin t,
        hammingNorm (fun i ↦ x i j') = if j' = j then hammingNorm v else 0 := by
      intro j'
      by_cases hj'eq : j' = j
      · subst hj'eq
        simp [x]
      · have hzero : (fun i ↦ x i j') = 0 := by
          ext i
          simp [x, hj'eq]
        simp [hzero, hj'eq]
    simp [hterm]
  rw [← Submodule.coe_toAddSubgroup (Ccomp j), ← hmin, ← hwt, grayMinDist_eq_sInf_grayWeight]
  exact Nat.sInf_le ⟨x, hx, hx0, rfl⟩

/-- The minimum Gray distance of `assembleCode Ccomp` equals the infimum of the minimum Hamming
distances over all nonzero component codes `Ccomp j`, whenever at least one component code is
nonzero. -/
theorem grayMinDist_assembleCode_filter (F : Type*) [CommRing F] [DecidableEq F] {t n : ℕ}
    (Ccomp : Fin t → TauCeti.LinearCode F (Fin n))
    [DecidablePred fun j : Fin t ↦ Ccomp j ≠ ⊥]
    (hne : ∃ j : Fin t, Ccomp j ≠ ⊥) :
    grayMinDist F (assembleCode Ccomp : Set (Fin n → (Fin t → F))) =
      (Finset.univ.filter fun j ↦ Ccomp j ≠ ⊥).inf'
        ⟨hne.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.choose_spec⟩⟩
        fun j ↦ Set.hammingMinDist (Ccomp j : Set (Fin n → F)) := by
  set S : Finset (Fin t) := Finset.univ.filter fun j ↦ Ccomp j ≠ ⊥
  have hS : S.Nonempty :=
    ⟨hne.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.choose_spec⟩⟩
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' (f := fun j ↦ Set.hammingMinDist (Ccomp j : Set (Fin n → F)))
      hS fun j hj ↦ ?_
    exact grayMinDist_assembleCode_le_of_ne_bot Ccomp j (Finset.mem_filter.mp hj).2
  · obtain ⟨j₀, hj₀⟩ := hne
    obtain ⟨v₀, hv₀, hv₀0⟩ := (ne_bot_iff_exists_ne_zero (Ccomp j₀)).mp hj₀
    have hasm_ne : assembleCode Ccomp ≠ ⊥ := by
      rw [ne_bot_iff_exists_ne_zero]
      refine ⟨fun i ↦ v₀ i • Pi.single j₀ (1 : F),
        single_smul_mem_assembleCode Ccomp hv₀, ?_⟩
      intro h0
      apply hv₀0
      ext i
      simpa using congrFun (congrFun h0 i) j₀
    have hex_min : ∃ x ∈ assembleCode Ccomp, x ≠ 0 ∧
        grayWeight F x = grayMinDist F (assembleCode Ccomp : Set (Fin n → (Fin t → F))) := by
      have hphi_ne : (phiCode F (assembleCode Ccomp)).toAddSubgroup ≠ ⊥ := by
        intro h
        apply hasm_ne
        ext z
        have hz := AddSubgroup.ext_iff.mp h (phiEquiv F t n z)
        simpa using hz
      obtain ⟨y, hy, hy0, hymin⟩ :=
        Set.exists_hammingNorm_eq_hammingMinDist
          (E := (phiCode F (assembleCode Ccomp)).toAddSubgroup) hphi_ne
      refine ⟨(phiEquiv F t n).symm y, (mem_phiCode_iff F _ y).mp hy, ?_, ?_⟩
      · intro h0
        apply hy0
        simpa using congrArg (phiEquiv F t n) h0
      · rw [grayWeight_def, LinearEquiv.apply_symm_apply, hymin, Submodule.coe_toAddSubgroup,
          hammingMinDist_phiCode]
    obtain ⟨x, hx, hx0, hmin⟩ := hex_min
    have hex : ∃ j : Fin t, (fun i ↦ x i j) ≠ 0 := by
      by_contra h
      push Not at h
      apply hx0
      ext i j
      exact congrFun (h j) i
    obtain ⟨j, hj⟩ := hex
    have hj_mem : (fun i ↦ x i j) ∈ Ccomp j := (mem_assembleCode_iff Ccomp x).mp hx j
    have hj_ne : Ccomp j ≠ ⊥ := (ne_bot_iff_exists_ne_zero (Ccomp j)).mpr ⟨_, hj_mem, hj⟩
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩
    calc
      S.inf' hS (fun k ↦ Set.hammingMinDist (Ccomp k : Set (Fin n → F)))
          ≤ Set.hammingMinDist (Ccomp j : Set (Fin n → F)) := Finset.inf'_le _ hjS
      _ ≤ hammingNorm (fun i ↦ x i j) :=
          Set.hammingMinDist_le_hammingNorm (Ccomp j).zero_mem hj_mem hj
      _ ≤ ∑ k : Fin t, hammingNorm (fun i ↦ x i k) :=
          Finset.single_le_sum (f := fun k : Fin t ↦ hammingNorm (fun i ↦ x i k))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      _ = grayWeight F x := (grayWeight_eq_sum_hammingNorm_col F x).symm
      _ = grayMinDist F (assembleCode Ccomp : Set (Fin n → (Fin t → F))) := hmin

/-- When `t` is positive and every component code `Ccomp j` is nonzero, the minimum Gray distance
of `assembleCode Ccomp` equals the minimum of `Set.hammingMinDist (Ccomp j)` over `j : Fin t`. -/
theorem grayMinDist_assembleCode_of_ne_bot (F : Type*) [CommRing F] [DecidableEq F] {t n : ℕ}
    [NeZero t] (Ccomp : Fin t → TauCeti.LinearCode F (Fin n))
    (hne : ∀ j : Fin t, Ccomp j ≠ ⊥) :
    grayMinDist F (assembleCode Ccomp : Set (Fin n → (Fin t → F))) =
      Finset.univ.inf' Finset.univ_nonempty
        fun j ↦ Set.hammingMinDist (Ccomp j : Set (Fin n → F)) := by
  classical
  have hex : ∃ j : Fin t, Ccomp j ≠ ⊥ := ⟨0, hne 0⟩
  rw [grayMinDist_assembleCode_filter F Ccomp hex]
  have hfilt : (Finset.univ.filter fun j : Fin t ↦ Ccomp j ≠ ⊥) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ ↦ hne j
  exact Finset.inf'_congr _ hfilt fun _ _ ↦ rfl

/-- When every component code `Ccomp j` is trivial, the minimum Gray distance of
`assembleCode Ccomp` is `0`. -/
theorem grayMinDist_assembleCode_of_forall_eq_bot (F : Type*) [CommRing F] [DecidableEq F]
    {t n : ℕ} (Ccomp : Fin t → TauCeti.LinearCode F (Fin n))
    (hbot : ∀ j : Fin t, Ccomp j = ⊥) :
    grayMinDist F (assembleCode Ccomp : Set (Fin n → (Fin t → F))) = 0 := by
  rw [grayMinDist_def, Set.hammingMinDist_eq_zero_iff]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  congr 1
  ext i j
  have hx0 : (fun i' ↦ x i' j) = 0 := by
    rw [← Submodule.mem_bot (R := F), ← hbot j]
    exact (mem_assembleCode_iff Ccomp x).mp hx j
  have hy0 : (fun i' ↦ y i' j) = 0 := by
    rw [← Submodule.mem_bot (R := F), ← hbot j]
    exact (mem_assembleCode_iff Ccomp y).mp hy j
  exact (congrFun hx0 i).trans (congrFun hy0 i).symm

end MinimumDistance

section DualDecomposition

private lemma dotProduct_apply_eq {F : Type*} [CommSemiring F] {t n : ℕ}
    (x y : Fin n → (Fin t → F)) (j : Fin t) :
    (x ⬝ᵥ y) j = (fun i ↦ x i j) ⬝ᵥ (fun i ↦ y i j) := by
  simp [dotProduct, Finset.sum_apply]

/-- The Euclidean dual of an assembled code `assembleCode Ccomp` is the assembly of the
Euclidean duals of its component codes. -/
theorem euclideanDual_assembleCode {F : Type*} [CommRing F] {t n : ℕ}
    (Ccomp : Fin t → TauCeti.LinearCode F (Fin n)) :
    Submodule.euclideanDual (assembleCode Ccomp) =
      assembleCode fun j ↦ Submodule.euclideanDual (Ccomp j) := by
  ext y
  rw [Submodule.mem_euclideanDual, mem_assembleCode_iff]
  constructor
  · intro hy j
    rw [Submodule.mem_euclideanDual]
    intro v hv
    have hx := hy (fun i ↦ v i • Pi.single j (1 : F)) (single_smul_mem_assembleCode Ccomp hv)
    have hcomp := congrFun hx j
    rw [dotProduct_apply_eq] at hcomp
    simpa using hcomp
  · intro hy x hx
    rw [mem_assembleCode_iff] at hx
    ext j
    rw [dotProduct_apply_eq, Pi.zero_apply]
    exact (Submodule.mem_euclideanDual.mp (hy j)) _ (hx j)

/-- Taking the Euclidean dual commutes with extracting the `j`-th component code. -/
theorem componentCode_euclideanDual {F : Type*} [CommRing F] {t n : ℕ}
    (C : TauCeti.LinearCode (Fin t → F) (Fin n)) (j : Fin t) :
    componentCode (Submodule.euclideanDual C) j = Submodule.euclideanDual (componentCode C j) := by
  conv_lhs => rw [← assembleCode_componentCode C]
  rw [euclideanDual_assembleCode, componentCode_assembleCode]

/-- An assembled code is self-orthogonal if and only if each of its component codes is
self-orthogonal. -/
theorem isSelfOrthogonal_assembleCode_iff {F : Type*} [CommRing F] {t n : ℕ}
    (Ccomp : Fin t → TauCeti.LinearCode F (Fin n)) :
    (assembleCode Ccomp).IsSelfOrthogonal ↔ ∀ j : Fin t, (Ccomp j).IsSelfOrthogonal := by
  simp only [Submodule.isSelfOrthogonal_iff_le, euclideanDual_assembleCode]
  change (codeDecompOrderIso F t n).symm Ccomp ≤
    (codeDecompOrderIso F t n).symm (fun j ↦ Submodule.euclideanDual (Ccomp j)) ↔ _
  rw [(codeDecompOrderIso F t n).symm.le_iff_le]
  exact ⟨fun h j ↦ h j, fun h j ↦ h j⟩

/-- The Euclidean dual of `assembleCode Ccomp` is contained in `assembleCode Ccomp` if and only
if the Euclidean dual of each component code `Ccomp j` is contained in `Ccomp j`. -/
theorem euclideanDual_le_assembleCode_iff {F : Type*} [CommRing F] {t n : ℕ}
    (Ccomp : Fin t → TauCeti.LinearCode F (Fin n)) :
    Submodule.euclideanDual (assembleCode Ccomp) ≤ assembleCode Ccomp ↔
      ∀ j : Fin t, Submodule.euclideanDual (Ccomp j) ≤ Ccomp j := by
  rw [euclideanDual_assembleCode]
  change (codeDecompOrderIso F t n).symm (fun j ↦ Submodule.euclideanDual (Ccomp j)) ≤
    (codeDecompOrderIso F t n).symm Ccomp ↔ _
  rw [(codeDecompOrderIso F t n).symm.le_iff_le]
  exact ⟨fun h j ↦ h j, fun h j ↦ h j⟩

/-- An assembled code is self-dual if and only if each of its component codes is self-dual. -/
theorem isSelfDual_assembleCode_iff {F : Type*} [CommRing F] {t n : ℕ}
    (Ccomp : Fin t → TauCeti.LinearCode F (Fin n)) :
    (assembleCode Ccomp).IsSelfDual ↔ ∀ j : Fin t, (Ccomp j).IsSelfDual := by
  simp only [Submodule.isSelfDual_iff, euclideanDual_assembleCode]
  change (codeDecompOrderIso F t n).symm Ccomp =
    (codeDecompOrderIso F t n).symm (fun j ↦ Submodule.euclideanDual (Ccomp j)) ↔ _
  rw [(codeDecompOrderIso F t n).symm.injective.eq_iff, funext_iff]

/-- A linear code `C` over `Fin t → F` is self-orthogonal if and only if every component code
`componentCode C j` is self-orthogonal. -/
theorem isSelfOrthogonal_iff_forall_componentCode {F : Type*} [CommRing F] {t n : ℕ}
    (C : TauCeti.LinearCode (Fin t → F) (Fin n)) :
    C.IsSelfOrthogonal ↔ ∀ j : Fin t, (componentCode C j).IsSelfOrthogonal := by
  conv_lhs => rw [← assembleCode_componentCode C]
  exact isSelfOrthogonal_assembleCode_iff (componentCode C)

/-- A linear code `C` over `Fin t → F` is self-dual if and only if every component code
`componentCode C j` is self-dual. -/
theorem isSelfDual_iff_forall_componentCode {F : Type*} [CommRing F] {t n : ℕ}
    (C : TauCeti.LinearCode (Fin t → F) (Fin n)) :
    C.IsSelfDual ↔ ∀ j : Fin t, (componentCode C j).IsSelfDual := by
  conv_lhs => rw [← assembleCode_componentCode C]
  exact isSelfDual_assembleCode_iff (componentCode C)

end DualDecomposition

end Papers.arxiv_2205_08964
