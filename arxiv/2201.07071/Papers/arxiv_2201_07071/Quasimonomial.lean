module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maria Loukaki, "Counting characters of small degree in upper unitriangular groups",
arXiv:2201.07071 (v1), https://arxiv.org/abs/2201.07071 (also J. Pure Appl. Algebra 215, no. 2,
154-160, 2011). Original paper copyright (c) 2011 Maria Loukaki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.GroupTheory.Index
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

/-!
# Quasimonomial Matrices and Orbits of Upper-Unitriangular Actions

This file formalizes quasimonomial matrices, their standard form and length, and the orbit
classification for the right action `(A, B) ↦ A⁻¹ * X * B` of `U_s(F) × U_t(F)` on `s × t`
matrices over a ring `F`. Over any field `F`, the quasimonomial matrices form a complete set of
distinct orbit representatives for this action.

## Main declarations

- `Papers.arxiv_2201_07071.IsQuasimonomial`: predicate asserting that a matrix has at most one
  nonzero entry in
  every row and in every column.
- `Papers.arxiv_2201_07071.quasimonomialLength`: number of nonzero entries of a matrix.
- `Papers.arxiv_2201_07071.exists_standardForm_of_isQuasimonomial`: standard form decomposition of
  a quasimonomial
  matrix into a sum of single-entry matrices with strictly increasing column indices and pairwise
  distinct row indices.
- `Papers.arxiv_2201_07071.unitriangularAct`: the right action
  `(A, B) ↦ A⁻¹ * X * B` of `U_s(F) × U_t(F)` on `Matrix (Fin s) (Fin t) F`.
- `Papers.arxiv_2201_07071.unitriangularOrbit`,
  `Papers.arxiv_2201_07071.unitriangularStabilizer`,
  `Papers.arxiv_2201_07071.unitriangularOrbitEquivQuotient`,
  `Papers.arxiv_2201_07071.card_unitriangularOrbit_eq_index`: orbit, stabilizer subgroup,
  orbit-coset bijection, and orbit-stabilizer cardinality identity.
- `Papers.arxiv_2201_07071.exists_isQuasimonomial_mem_unitriangularOrbit`,
  `Papers.arxiv_2201_07071.eq_of_isQuasimonomial_of_mem_unitriangularOrbit`,
  `Papers.arxiv_2201_07071.existsUnique_isQuasimonomial_mem_unitriangularOrbit`: existence
  and uniqueness of a quasimonomial representative in every `U_s(F) × U_t(F)`-orbit.

## Source correspondence

- `main.tex` (`arXiv:2201.07071v1`, Section 2):
  - Definition 1: `Papers.arxiv_2201_07071.IsQuasimonomial`,
    `Papers.arxiv_2201_07071.isQuasimonomial_def`,
    `Papers.arxiv_2201_07071.isQuasimonomial_zero`,
    `Papers.arxiv_2201_07071.isQuasimonomial_single`,
    `Papers.arxiv_2201_07071.IsQuasimonomial.submatrix`.
  - Eq. (2.1): `Papers.arxiv_2201_07071.quasimonomialLength`,
    `Papers.arxiv_2201_07071.exists_standardForm_of_isQuasimonomial`.
  - Theorem 1: `Papers.arxiv_2201_07071.unitriangularAct`,
    `Papers.arxiv_2201_07071.unitriangularOrbit`,
    `Papers.arxiv_2201_07071.unitriangularStabilizer`,
    `Papers.arxiv_2201_07071.card_unitriangularOrbit_eq_index`,
    `Papers.arxiv_2201_07071.exists_isQuasimonomial_mem_unitriangularOrbit`,
    `Papers.arxiv_2201_07071.eq_of_isQuasimonomial_of_mem_unitriangularOrbit`,
    `Papers.arxiv_2201_07071.existsUnique_isQuasimonomial_mem_unitriangularOrbit`.
-/

public section

namespace Papers.arxiv_2201_07071

open Matrix TauCeti TauCeti.UpperUnitriangularGroup

section Quasimonomial

variable {m n F : Type*} [Zero F]

/-- A matrix is *quasimonomial* if it has at most one nonzero entry in every row and at most one
nonzero entry in every column. -/
def IsQuasimonomial (T : Matrix m n F) : Prop :=
  (∀ i j₁ j₂, T i j₁ ≠ 0 → T i j₂ ≠ 0 → j₁ = j₂) ∧
    (∀ i₁ i₂ j, T i₁ j ≠ 0 → T i₂ j ≠ 0 → i₁ = i₂)

/-- Unfolding characterization of `IsQuasimonomial`. -/
theorem isQuasimonomial_def (T : Matrix m n F) :
    IsQuasimonomial T ↔
      (∀ i j₁ j₂, T i j₁ ≠ 0 → T i j₂ ≠ 0 → j₁ = j₂) ∧
        (∀ i₁ i₂ j, T i₁ j ≠ 0 → T i₂ j ≠ 0 → i₁ = i₂) :=
  Iff.rfl

/-- Two nonzero entries in the same row of a quasimonomial matrix lie in the same column. -/
theorem IsQuasimonomial.col_eq_of_ne_zero {T : Matrix m n F} (hT : IsQuasimonomial T)
    {i : m} {j₁ j₂ : n} (h₁ : T i j₁ ≠ 0) (h₂ : T i j₂ ≠ 0) : j₁ = j₂ :=
  hT.1 i j₁ j₂ h₁ h₂

/-- Two nonzero entries in the same column of a quasimonomial matrix lie in the same row. -/
theorem IsQuasimonomial.row_eq_of_ne_zero {T : Matrix m n F} (hT : IsQuasimonomial T)
    {i₁ i₂ : m} {j : n} (h₁ : T i₁ j ≠ 0) (h₂ : T i₂ j ≠ 0) : i₁ = i₂ :=
  hT.2 i₁ i₂ j h₁ h₂

/-- If a quasimonomial matrix has a nonzero entry at `(i, j₁)`, then every other entry in row `i`
vanishes. -/
theorem IsQuasimonomial.eq_zero_of_ne_col {T : Matrix m n F} (hT : IsQuasimonomial T)
    {i : m} {j₁ j₂ : n} (h₁ : T i j₁ ≠ 0) (hne : j₂ ≠ j₁) : T i j₂ = 0 := by
  by_contra h₂
  exact hne (hT.1 i j₂ j₁ h₂ h₁)

/-- If a quasimonomial matrix has a nonzero entry at `(i₁, j)`, then every other entry in column `j`
vanishes. -/
theorem IsQuasimonomial.eq_zero_of_ne_row {T : Matrix m n F} (hT : IsQuasimonomial T)
    {i₁ i₂ : m} {j : n} (h₁ : T i₁ j ≠ 0) (hne : i₂ ≠ i₁) : T i₂ j = 0 := by
  by_contra h₂
  exact hne (hT.2 i₂ i₁ j h₂ h₁)

/-- The zero matrix is quasimonomial. -/
@[simp]
theorem isQuasimonomial_zero : IsQuasimonomial (0 : Matrix m n F) :=
  ⟨fun _ _ _ h ↦ absurd rfl h, fun _ _ _ h ↦ absurd rfl h⟩

/-- Every single-entry matrix `Matrix.single i j a` is quasimonomial. -/
@[simp]
theorem isQuasimonomial_single [DecidableEq m] [DecidableEq n] (i : m) (j : n) (a : F) :
    IsQuasimonomial (Matrix.single i j a) := by
  constructor
  · intro r c₁ c₂ h₁ h₂
    have hc₁ : j = c₁ := by
      by_contra hne
      exact h₁ (Matrix.single_apply_of_col_ne _ _ hne _)
    have hc₂ : j = c₂ := by
      by_contra hne
      exact h₂ (Matrix.single_apply_of_col_ne _ _ hne _)
    exact hc₁.symm.trans hc₂
  · intro r₁ r₂ c h₁ h₂
    have hr₁ : i = r₁ := by
      by_contra hne
      exact h₁ (Matrix.single_apply_of_row_ne hne _ _ _)
    have hr₂ : i = r₂ := by
      by_contra hne
      exact h₂ (Matrix.single_apply_of_row_ne hne _ _ _)
    exact hr₁.symm.trans hr₂

/-- Extracting a submatrix along injective row and column index maps preserves the quasimonomial
property. -/
theorem IsQuasimonomial.submatrix {m' n' : Type*} {T : Matrix m n F} (hT : IsQuasimonomial T)
    {f : m' → m} {g : n' → n} (hf : Function.Injective f) (hg : Function.Injective g) :
    IsQuasimonomial (T.submatrix f g) :=
  ⟨fun i _ _ h₁ h₂ ↦ hg (hT.1 (f i) _ _ h₁ h₂),
    fun _ _ j h₁ h₂ ↦ hf (hT.2 _ _ (g j) h₁ h₂)⟩

end Quasimonomial

section QuasimonomialLength

variable {m n F : Type*} [Fintype m] [Fintype n] [Zero F]

/-- The length of a matrix on a finite index grid, defined as the number of its nonzero entries. -/
noncomputable def quasimonomialLength (T : Matrix m n F) : ℕ :=
  @Finset.card (m × n) (@Finset.filter (m × n) (fun p ↦ T p.1 p.2 ≠ 0)
    (Classical.decPred _) Finset.univ)

/-- Unfolding identity for `quasimonomialLength`. -/
theorem quasimonomialLength_def (T : Matrix m n F) :
    quasimonomialLength T =
      @Finset.card (m × n) (@Finset.filter (m × n) (fun p ↦ T p.1 p.2 ≠ 0)
        (Classical.decPred _) Finset.univ) := by
  rfl

/-- Characterization of `quasimonomialLength` as `Set.ncard` of the set of nonzero entry
positions. -/
theorem quasimonomialLength_eq_ncard (T : Matrix m n F) :
    quasimonomialLength T = Set.ncard {p : m × n | T p.1 p.2 ≠ 0} := by
  let S : Finset (m × n) :=
    @Finset.filter (m × n) (fun p ↦ T p.1 p.2 ≠ 0) (Classical.decPred _) Finset.univ
  have hS : (S : Set (m × n)) = {p : m × n | T p.1 p.2 ≠ 0} := by
    ext p
    simp [S]
  rw [quasimonomialLength_def, ← hS, Set.ncard_coe_finset]

/-- Characterization of `quasimonomialLength` as the cardinality of the `Finset` of nonzero
entry positions. -/
theorem quasimonomialLength_eq_card_filter [DecidableEq F] (T : Matrix m n F) :
    quasimonomialLength T = (Finset.univ.filter fun p : m × n ↦ T p.1 p.2 ≠ 0).card := by
  rw [quasimonomialLength_eq_ncard, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp

/-- The zero matrix on a finite index grid has quasimonomial length `0`. -/
@[simp, grind =]
theorem quasimonomialLength_zero : quasimonomialLength (0 : Matrix m n F) = 0 := by
  simp [quasimonomialLength_eq_ncard]

/-- A matrix on a finite index grid has quasimonomial length `0` if and only if it is the zero
matrix. -/
@[simp, grind =]
theorem quasimonomialLength_eq_zero_iff (T : Matrix m n F) :
    quasimonomialLength T = 0 ↔ T = 0 := by
  rw [quasimonomialLength_eq_ncard, Set.ncard_eq_zero (Set.toFinite _)]
  constructor
  · intro h
    ext i j
    by_contra hne
    have hmem : (i, j) ∈ {p : m × n | T p.1 p.2 ≠ 0} := hne
    rw [h] at hmem
    exact hmem
  · rintro rfl
    ext p
    simp

/-- A nonzero single-entry matrix on a finite index grid has quasimonomial length `1`. -/
theorem quasimonomialLength_single [DecidableEq m] [DecidableEq n] (i : m) (j : n) {a : F}
    (ha : a ≠ 0) : quasimonomialLength (Matrix.single i j a) = 1 := by
  rw [quasimonomialLength_eq_ncard]
  have hset : {p : m × n | Matrix.single i j a p.1 p.2 ≠ 0} = {(i, j)} := by
    ext ⟨r, c⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro hne
      by_cases hr : i = r
      · subst hr
        by_cases hc : j = c
        · subst hc
          exact ⟨rfl, rfl⟩
        · exact absurd (Matrix.single_apply_of_col_ne _ _ hc _) hne
      · exact absurd (Matrix.single_apply_of_row_ne hr _ _ _) hne
    · rintro ⟨rfl, rfl⟩
      simpa using ha
  rw [hset, Set.ncard_singleton]

end QuasimonomialLength

section StandardForm

/-- **Standard form of a quasimonomial matrix**: every quasimonomial `s × t` matrix `T` over an
additive commutative monoid decomposes as a sum of `k = quasimonomialLength T` nonzero
single-entry matrices with strictly increasing column indices and pairwise distinct row indices. -/
theorem exists_standardForm_of_isQuasimonomial {s t : ℕ} {F : Type*} [AddCommMonoid F]
    {T : Matrix (Fin s) (Fin t) F} (hT : IsQuasimonomial T) :
    ∃ (rowIdx : Fin (quasimonomialLength T) → Fin s)
      (colIdx : Fin (quasimonomialLength T) → Fin t)
      (val : Fin (quasimonomialLength T) → F),
      StrictMono colIdx ∧
      Function.Injective rowIdx ∧
      (∀ r, val r ≠ 0) ∧
      T = ∑ r : Fin (quasimonomialLength T), Matrix.single (rowIdx r) (colIdx r) (val r) := by
  classical
  let S : Finset (Fin s × Fin t) := Finset.univ.filter fun p ↦ T p.1 p.2 ≠ 0
  let C : Finset (Fin t) := S.image Prod.snd
  have hS_card : S.card = quasimonomialLength T :=
    (quasimonomialLength_eq_card_filter T).symm
  have hinj_snd : Set.InjOn Prod.snd (S : Set (Fin s × Fin t)) := by
    intro p hp q hq hpq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact Prod.ext (hT.2 p.1 q.1 p.2 hp (hpq ▸ hq)) hpq
  have hC_card : C.card = quasimonomialLength T := by
    rw [Finset.card_image_of_injOn hinj_snd, hS_card]
  let e : Fin (quasimonomialLength T) ≃o C := C.orderIsoOfFin hC_card
  let colIdx : Fin (quasimonomialLength T) → Fin t := fun r ↦ (e r).1
  have hcol_strict : StrictMono colIdx := fun r₁ r₂ hr ↦ e.strictMono hr
  have hrow_exists : ∀ r : Fin (quasimonomialLength T), ∃ i : Fin s, T i (colIdx r) ≠ 0 := by
    intro r
    have hmem : colIdx r ∈ C := (e r).2
    rw [Finset.mem_image] at hmem
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := hmem
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨i, hp⟩
  let rowIdx : Fin (quasimonomialLength T) → Fin s := fun r ↦ (hrow_exists r).choose
  let val : Fin (quasimonomialLength T) → F := fun r ↦ T (rowIdx r) (colIdx r)
  have hval_ne : ∀ r, val r ≠ 0 := fun r ↦ (hrow_exists r).choose_spec
  have hrow_inj : Function.Injective rowIdx := by
    intro r₁ r₂ hrr
    have h1 : T (rowIdx r₁) (colIdx r₁) ≠ 0 := hval_ne r₁
    have h2 : T (rowIdx r₁) (colIdx r₂) ≠ 0 := hrr ▸ hval_ne r₂
    exact hcol_strict.injective (hT.1 (rowIdx r₁) (colIdx r₁) (colIdx r₂) h1 h2)
  refine ⟨rowIdx, colIdx, val, hcol_strict, hrow_inj, hval_ne, ?_⟩
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : T i j = 0
  · rw [hij]
    symm
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : rowIdx r = i
    · by_cases hc : colIdx r = j
      · have h0 : val r = 0 := by simp [val, hr, hc, hij]
        exact absurd h0 (hval_ne r)
      · exact Matrix.single_apply_of_col_ne _ _ hc _
    · exact Matrix.single_apply_of_row_ne hr _ _ _
  · have hjC : j ∈ C := by
      refine Finset.mem_image.mpr ⟨(i, j), ?_, rfl⟩
      simp [S, hij]
    let r₀ : Fin (quasimonomialLength T) := e.symm ⟨j, hjC⟩
    have hc₀ : colIdx r₀ = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hjC⟩)
    have hr₀ : rowIdx r₀ = i :=
      hT.2 (rowIdx r₀) i j (hc₀ ▸ hval_ne r₀) hij
    symm
    rw [Finset.sum_eq_single r₀]
    · simp [val, hr₀, hc₀]
    · intro r _ hne
      have hcol_ne : colIdx r ≠ j := by
        rw [← hc₀]
        exact fun h ↦ hne (hcol_strict.injective h)
      exact Matrix.single_apply_of_col_ne _ _ hcol_ne _
    · intro hmem
      exact absurd (Finset.mem_univ r₀) hmem

end StandardForm



open Matrix

section Ring

variable {s t : ℕ} {F : Type*} [Ring F]

/-- The right action of `U_s(F) × U_t(F)` on `s × t` matrices over a ring `F`, sending
`((A, B), X)` to `A⁻¹ * X * B`. -/
def unitriangularAct
    (g : upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin t) F)
    (X : Matrix (Fin s) (Fin t) F) : Matrix (Fin s) (Fin t) F :=
  (((g.1⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *
    X * ((g.2 : GL (Fin t) F) : Matrix (Fin t) (Fin t) F)

/-- Unfolding identity for `unitriangularAct`. -/
theorem unitriangularAct_def
    (g : upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin t) F)
    (X : Matrix (Fin s) (Fin t) F) :
    unitriangularAct g X =
      (((g.1⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *
        X * ((g.2 : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) := by
  rfl

/-- The identity element of `U_s(F) × U_t(F)` acts trivially. -/
@[simp, grind =]
theorem unitriangularAct_one (X : Matrix (Fin s) (Fin t) F) :
    unitriangularAct (1 : upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin t) F)
      X = X := by
  simp [unitriangularAct_def]

/-- `unitriangularAct` is a right action of `U_s(F) × U_t(F)`. -/
theorem unitriangularAct_mul
    (g₁ g₂ : upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin t) F)
    (X : Matrix (Fin s) (Fin t) F) :
    unitriangularAct (g₁ * g₂) X = unitriangularAct g₂ (unitriangularAct g₁ X) := by
  simp only [unitriangularAct_def, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev,
    Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]

/-- The zero matrix is fixed by every element of `U_s(F) × U_t(F)`. -/
@[simp, grind =]
theorem unitriangularAct_zero
    (g : upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin t) F) :
    unitriangularAct g (0 : Matrix (Fin s) (Fin t) F) = 0 := by
  simp [unitriangularAct_def]

/-- The action `unitriangularAct` is additive in the matrix argument. -/
theorem unitriangularAct_add
    (g : upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin t) F)
    (X Y : Matrix (Fin s) (Fin t) F) :
    unitriangularAct g (X + Y) = unitriangularAct g X + unitriangularAct g Y := by
  simp only [unitriangularAct_def, Matrix.mul_add, Matrix.add_mul]

/-- Characterization of `unitriangularAct (A, B) X = Y` as the matrix equation `X * B = A * Y`. -/
theorem unitriangularAct_eq_iff
    (A : upperUnitriangularGroup (Fin s) F) (B : upperUnitriangularGroup (Fin t) F)
    (X Y : Matrix (Fin s) (Fin t) F) :
    unitriangularAct (A, B) X = Y ↔
      X * ((B : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) =
        ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) * Y := by
  have hmul :
      ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *
        (((A⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) =
      1 := by
    change ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *
      (((A : GL (Fin s) F)⁻¹ : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hinv :
      (((A⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *
        ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) = 1 := by
    change (((A : GL (Fin s) F)⁻¹ : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *
      ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  constructor
  · intro h
    rw [unitriangularAct_def] at h
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
  · intro h
    rw [unitriangularAct_def, Matrix.mul_assoc, h, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

/-- The orbit of an `s × t` matrix `X` under `unitriangularAct`. -/
def unitriangularOrbit (X : Matrix (Fin s) (Fin t) F) : Set (Matrix (Fin s) (Fin t) F) :=
  {Y | ∃ g, unitriangularAct g X = Y}

/-- Membership in `unitriangularOrbit X`. -/
@[simp, grind =]
theorem mem_unitriangularOrbit_iff {X Y : Matrix (Fin s) (Fin t) F} :
    Y ∈ unitriangularOrbit X ↔ ∃ g, unitriangularAct g X = Y :=
  Iff.rfl

/-- Every matrix belongs to its own `U_s(F) × U_t(F)`-orbit. -/
theorem self_mem_unitriangularOrbit (X : Matrix (Fin s) (Fin t) F) :
    X ∈ unitriangularOrbit X :=
  ⟨1, unitriangularAct_one X⟩

/-- Applying any element of `U_s(F) × U_t(F)` lands in the orbit of `X`. -/
theorem unitriangularAct_mem_unitriangularOrbit
    (g : upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin t) F)
    (X : Matrix (Fin s) (Fin t) F) :
    unitriangularAct g X ∈ unitriangularOrbit X :=
  ⟨g, rfl⟩

/-- Orbit membership under `unitriangularAct` is symmetric. -/
theorem mem_unitriangularOrbit_symm {X Y : Matrix (Fin s) (Fin t) F}
    (h : Y ∈ unitriangularOrbit X) : X ∈ unitriangularOrbit Y := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨g⁻¹, ?_⟩
  rw [← unitriangularAct_mul, mul_inv_cancel, unitriangularAct_one]

/-- Orbit membership under `unitriangularAct` is transitive. -/
theorem mem_unitriangularOrbit_trans {X Y Z : Matrix (Fin s) (Fin t) F}
    (h₁ : Y ∈ unitriangularOrbit X) (h₂ : Z ∈ unitriangularOrbit Y) :
    Z ∈ unitriangularOrbit X := by
  obtain ⟨g₁, rfl⟩ := h₁
  obtain ⟨g₂, rfl⟩ := h₂
  exact ⟨g₁ * g₂, unitriangularAct_mul g₁ g₂ X⟩

/-- Two matrices in the same `U_s(F) × U_t(F)`-orbit have the same orbit. -/
theorem unitriangularOrbit_eq_of_mem {X Y : Matrix (Fin s) (Fin t) F}
    (h : Y ∈ unitriangularOrbit X) : unitriangularOrbit Y = unitriangularOrbit X := by
  ext Z
  exact ⟨fun hZ ↦ mem_unitriangularOrbit_trans h hZ,
    fun hZ ↦ mem_unitriangularOrbit_trans (mem_unitriangularOrbit_symm h) hZ⟩

/-- The stabilizer subgroup in `U_s(F) × U_t(F)` of an `s × t` matrix `X` under
`unitriangularAct`. -/
def unitriangularStabilizer (X : Matrix (Fin s) (Fin t) F) :
    Subgroup (upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin t) F) where
  carrier := {g | unitriangularAct g X = X}
  one_mem' := unitriangularAct_one X
  mul_mem' := by
    intro g₁ g₂ h₁ h₂
    change unitriangularAct (g₁ * g₂) X = X
    rw [unitriangularAct_mul, h₁, h₂]
  inv_mem' := by
    intro g hg
    change unitriangularAct g⁻¹ X = X
    calc
      unitriangularAct g⁻¹ X = unitriangularAct g⁻¹ (unitriangularAct g X) := by rw [hg]
      _ = unitriangularAct (g * g⁻¹) X := (unitriangularAct_mul g g⁻¹ X).symm
      _ = X := by rw [mul_inv_cancel, unitriangularAct_one]

/-- Membership in `unitriangularStabilizer X`. -/
@[simp, grind =]
theorem mem_unitriangularStabilizer_iff
    {g : upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin t) F}
    {X : Matrix (Fin s) (Fin t) F} :
    g ∈ unitriangularStabilizer X ↔ unitriangularAct g X = X :=
  Iff.rfl

/-- Canonical bijection between the `U_s(F) × U_t(F)`-orbit of `X` and the left coset space of
`unitriangularStabilizer X`. -/
noncomputable def unitriangularOrbitEquivQuotient (X : Matrix (Fin s) (Fin t) F) :
    unitriangularOrbit X ≃
      (upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin t) F) ⧸
        unitriangularStabilizer X := by
  let H := unitriangularStabilizer X
  let φ :
      (upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin t) F) ⧸ H →
        unitriangularOrbit X := fun q ↦
    Quotient.liftOn' q
      (fun g ↦ (⟨unitriangularAct g⁻¹ X, g⁻¹, rfl⟩ : unitriangularOrbit X)) <| by
      intro a b hab
      have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
      apply Subtype.ext
      change unitriangularAct a⁻¹ X = unitriangularAct b⁻¹ X
      calc
        unitriangularAct a⁻¹ X = unitriangularAct ((a⁻¹ * b) * b⁻¹) X := by
          rw [mul_inv_cancel_right]
        _ = unitriangularAct b⁻¹ (unitriangularAct (a⁻¹ * b) X) := unitriangularAct_mul _ _ _
        _ = unitriangularAct b⁻¹ X := by rw [mem_unitriangularStabilizer_iff.mp hmem]
  have hbij : Function.Bijective φ := by
    constructor
    · refine Quotient.ind' fun a ↦ Quotient.ind' fun b h ↦ ?_
      have hact : unitriangularAct a⁻¹ X = unitriangularAct b⁻¹ X := congrArg Subtype.val h
      refine Quotient.sound' ?_
      rw [QuotientGroup.leftRel_apply]
      change unitriangularAct (a⁻¹ * b) X = X
      calc
        unitriangularAct (a⁻¹ * b) X = unitriangularAct b (unitriangularAct a⁻¹ X) :=
          unitriangularAct_mul _ _ _
        _ = unitriangularAct b (unitriangularAct b⁻¹ X) := by rw [hact]
        _ = unitriangularAct (b⁻¹ * b) X := (unitriangularAct_mul _ _ _).symm
        _ = X := by rw [inv_mul_cancel, unitriangularAct_one]
    · rintro ⟨Y, g, rfl⟩
      refine ⟨QuotientGroup.mk g⁻¹, Subtype.ext ?_⟩
      change unitriangularAct (g⁻¹)⁻¹ X = unitriangularAct g X
      rw [inv_inv]
  exact (Equiv.ofBijective φ hbij).symm

/-- Evaluation of the inverse of `unitriangularOrbitEquivQuotient` on a left coset. -/
@[simp, grind =]
theorem unitriangularOrbitEquivQuotient_symm_apply (X : Matrix (Fin s) (Fin t) F)
    (g : upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin t) F) :
    ((unitriangularOrbitEquivQuotient X).symm (QuotientGroup.mk g) : Matrix (Fin s) (Fin t) F) =
      unitriangularAct g⁻¹ X := by
  rfl

/-- Evaluation of `unitriangularOrbitEquivQuotient` on an orbit element `unitriangularAct g X`. -/
@[simp, grind =]
theorem unitriangularOrbitEquivQuotient_apply_act (X : Matrix (Fin s) (Fin t) F)
    (g : upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin t) F) :
    unitriangularOrbitEquivQuotient X
        ⟨unitriangularAct g X, unitriangularAct_mem_unitriangularOrbit g X⟩ =
      QuotientGroup.mk g⁻¹ := by
  apply (unitriangularOrbitEquivQuotient X).symm.injective
  apply Subtype.ext
  rw [Equiv.symm_apply_apply, unitriangularOrbitEquivQuotient_symm_apply, inv_inv]

/-- Orbit-stabilizer cardinality formula for `unitriangularAct`: the cardinality of the orbit of `X`
equals the index of its stabilizer subgroup in `U_s(F) × U_t(F)`. -/
theorem card_unitriangularOrbit_eq_index (X : Matrix (Fin s) (Fin t) F) :
    Nat.card (unitriangularOrbit X) = (unitriangularStabilizer X).index := by
  rw [Subgroup.index]
  exact Nat.card_congr (unitriangularOrbitEquivQuotient X)

/-- Helper: restrict an upper-unitriangular matrix along a strictly monotone map `Fin k → Fin m`
as an element of `upperUnitriangularGroup`. -/
private noncomputable def restrictUpperUnitriangular {k m : ℕ}
    (f : Fin k → Fin m) (hf : StrictMono f) (A : upperUnitriangularGroup (Fin m) F) :
    upperUnitriangularGroup (Fin k) F :=
  let hsub : (((A : GL (Fin m) F) : Matrix (Fin m) (Fin m) F).submatrix f f).IsUpperUnitriangular :=
    (isUpperUnitriangular A).submatrix hf
  ⟨hsub.toGL, toGL_mem_upperUnitriangularGroup hsub⟩

private theorem coe_restrictUpperUnitriangular {k m : ℕ}
    (f : Fin k → Fin m) (hf : StrictMono f) (A : upperUnitriangularGroup (Fin m) F) :
    ((restrictUpperUnitriangular f hf A : GL (Fin k) F) : Matrix (Fin k) (Fin k) F) =
      ((A : GL (Fin m) F) : Matrix (Fin m) (Fin m) F).submatrix f f :=
  ((isUpperUnitriangular A).submatrix hf).coe_toGL

/-- **Uniqueness of quasimonomial orbit representatives**: over any ring `F`, if two quasimonomial
`s × t` matrices lie in the same `U_s(F) × U_t(F)`-orbit, then they are equal. -/
theorem eq_of_isQuasimonomial_of_mem_unitriangularOrbit :
    ∀ {s t : ℕ} {X Y : Matrix (Fin s) (Fin t) F},
      IsQuasimonomial X → IsQuasimonomial Y → Y ∈ unitriangularOrbit X → X = Y
  | 0, _, _, _, _, _, _ => Matrix.ext fun i ↦ Fin.elim0 i
  | _, 0, _, _, _, _, _ => Matrix.ext fun _ j ↦ Fin.elim0 j
  | s + 1, t + 1, X, Y, hX, hY, h => by
    obtain ⟨⟨A, B⟩, hAB⟩ := h
    have hXB :
        X * ((B : GL (Fin (t + 1)) F) : Matrix (Fin (t + 1)) (Fin (t + 1)) F) =
          ((A : GL (Fin (s + 1)) F) : Matrix (Fin (s + 1)) (Fin (s + 1)) F) * Y :=
      (unitriangularAct_eq_iff A B X Y).mp hAB
    have hbot : X.submatrix Fin.succ id = Y.submatrix Fin.succ id := by
      let A' := restrictUpperUnitriangular Fin.succ Fin.strictMono_succ A
      have hA' : ((A' : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) =
          ((A : GL (Fin (s + 1)) F) : Matrix (Fin (s + 1)) (Fin (s + 1)) F).submatrix
            Fin.succ Fin.succ :=
        coe_restrictUpperUnitriangular Fin.succ Fin.strictMono_succ A
      have horb : Y.submatrix Fin.succ id ∈ unitriangularOrbit (X.submatrix Fin.succ id) := by
        refine ⟨(A', B), (unitriangularAct_eq_iff A' B _ _).mpr ?_⟩
        ext i j
        have hij := congrFun (congrFun hXB i.succ) j
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, hA'] at hij ⊢
        rw [hij, Fin.sum_univ_succ]
        have hzero :
            ((A : GL (Fin (s + 1)) F) : Matrix (Fin (s + 1)) (Fin (s + 1)) F) i.succ 0 = 0 :=
          isUpperTriangular A (Fin.succ_pos i)
        rw [hzero, zero_mul, zero_add]
      exact eq_of_isQuasimonomial_of_mem_unitriangularOrbit
        (hX.submatrix (Fin.succ_injective s) Function.injective_id)
        (hY.submatrix (Fin.succ_injective s) Function.injective_id) horb
    have hleft : X.submatrix id Fin.castSucc = Y.submatrix id Fin.castSucc := by
      let B' := restrictUpperUnitriangular Fin.castSucc Fin.strictMono_castSucc B
      have hB' : ((B' : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) =
          ((B : GL (Fin (t + 1)) F) : Matrix (Fin (t + 1)) (Fin (t + 1)) F).submatrix
            Fin.castSucc Fin.castSucc :=
        coe_restrictUpperUnitriangular Fin.castSucc Fin.strictMono_castSucc B
      have horb :
          Y.submatrix id Fin.castSucc ∈ unitriangularOrbit (X.submatrix id Fin.castSucc) := by
        refine ⟨(A, B'), (unitriangularAct_eq_iff A B' _ _).mpr ?_⟩
        ext i j
        have hij := congrFun (congrFun hXB i) j.castSucc
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, hB'] at hij ⊢
        rw [← hij, Fin.sum_univ_castSucc]
        have hzero :
            ((B : GL (Fin (t + 1)) F) : Matrix (Fin (t + 1)) (Fin (t + 1)) F)
              (Fin.last t) j.castSucc = 0 :=
          isUpperTriangular B (Fin.castSucc_lt_last j)
        rw [hzero, mul_zero, add_zero]
      exact eq_of_isQuasimonomial_of_mem_unitriangularOrbit
        (hX.submatrix Function.injective_id (Fin.castSucc_injective t))
        (hY.submatrix Function.injective_id (Fin.castSucc_injective t)) horb
    have hbot_apply : ∀ (i' : Fin s) (j : Fin (t + 1)), X i'.succ j = Y i'.succ j :=
      fun i' j ↦ congrFun (congrFun hbot i') j
    have hleft_apply : ∀ (i : Fin (s + 1)) (j' : Fin t), X i j'.castSucc = Y i j'.castSucc :=
      fun i j' ↦ congrFun (congrFun hleft i) j'
    ext i j
    refine Fin.cases ?_ (fun i' ↦ hbot_apply i' j) i
    refine Fin.lastCases ?_ (fun j' ↦ hleft_apply 0 j') j
    by_cases hrow : ∃ j' : Fin t, X 0 j'.castSucc ≠ 0
    · obtain ⟨j', hj'⟩ := hrow
      have hj'Y : Y 0 j'.castSucc ≠ 0 := by
        rw [← hleft_apply 0 j']
        exact hj'
      have hne : Fin.last t ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
      rw [hX.eq_zero_of_ne_col hj' hne, hY.eq_zero_of_ne_col hj'Y hne]
    · push Not at hrow
      by_cases hcol : ∃ i' : Fin s, X i'.succ (Fin.last t) ≠ 0
      · obtain ⟨i', hi'⟩ := hcol
        have hi'Y : Y i'.succ (Fin.last t) ≠ 0 := by
          rw [← hbot_apply i' (Fin.last t)]
          exact hi'
        have hne : (0 : Fin (s + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
        rw [hX.eq_zero_of_ne_row hi' hne, hY.eq_zero_of_ne_row hi'Y hne]
      · push Not at hcol
        have hcolY : ∀ i' : Fin s, Y i'.succ (Fin.last t) = 0 := fun i' ↦ by
          rw [← hbot_apply i' (Fin.last t)]
          exact hcol i'
        have hcorner := congrFun (congrFun hXB 0) (Fin.last t)
        simp only [Matrix.mul_apply] at hcorner
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ] at hcorner
        have hsumL :
            ∑ k : Fin t,
              X 0 k.castSucc *
                ((B : GL (Fin (t + 1)) F) : Matrix (Fin (t + 1)) (Fin (t + 1)) F)
                  k.castSucc (Fin.last t) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [hrow k, zero_mul]
        have hsumR :
            ∑ k : Fin s,
              ((A : GL (Fin (s + 1)) F) : Matrix (Fin (s + 1)) (Fin (s + 1)) F) 0 k.succ *
                Y k.succ (Fin.last t) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [hcolY k, mul_zero]
        rw [hsumL, zero_add, apply_diag B (Fin.last t), mul_one,
          hsumR, add_zero, apply_diag A 0, one_mul] at hcorner
        exact hcorner

/-- Helper: embed `U_s(F)` into `U_{s+1}(F)` as the lower-right block `diag(1, A)`. -/
private noncomputable def liftSuccMatrix {s : ℕ} (M : Matrix (Fin s) (Fin s) F) :
    Matrix (Fin (s + 1)) (Fin (s + 1)) F :=
  Matrix.of fun i j ↦
    Fin.cases (if j = 0 then 1 else 0) (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i

private theorem isUpperUnitriangular_liftSuccMatrix {s : ℕ} {M : Matrix (Fin s) (Fin s) F}
    (hM : M.IsUpperUnitriangular) : (liftSuccMatrix M).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  constructor
  · intro i j hij
    refine Fin.cases ?_ (fun i' ↦ ?_) i hij
    · intro h
      exact absurd h (Fin.not_lt_zero j)
    · refine Fin.cases ?_ (fun j' h ↦ ?_) j
      · simp [liftSuccMatrix]
      · simp only [liftSuccMatrix, Matrix.of_apply, Fin.cases_succ]
        exact hM.isUpperTriangular (Fin.succ_lt_succ_iff.mp h)
  · intro i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp [liftSuccMatrix]
    · simp [liftSuccMatrix, hM.apply_diag i']

private noncomputable def liftSuccUpperUnitriangular {s : ℕ}
    (A : upperUnitriangularGroup (Fin s) F) : upperUnitriangularGroup (Fin (s + 1)) F :=
  let hM := isUpperUnitriangular_liftSuccMatrix (isUpperUnitriangular A)
  ⟨hM.toGL, toGL_mem_upperUnitriangularGroup hM⟩

private theorem coe_liftSuccUpperUnitriangular {s : ℕ}
    (A : upperUnitriangularGroup (Fin s) F) :
    ((liftSuccUpperUnitriangular A : GL (Fin (s + 1)) F) :
      Matrix (Fin (s + 1)) (Fin (s + 1)) F) =
      liftSuccMatrix ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) :=
  (isUpperUnitriangular_liftSuccMatrix (isUpperUnitriangular A)).coe_toGL

private theorem coe_liftSuccUpperUnitriangular_inv {s : ℕ}
    (A : upperUnitriangularGroup (Fin s) F) :
    ((((liftSuccUpperUnitriangular A)⁻¹ : upperUnitriangularGroup (Fin (s + 1)) F) :
        GL (Fin (s + 1)) F) : Matrix (Fin (s + 1)) (Fin (s + 1)) F) =
      liftSuccMatrix
        (((A⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) :
          Matrix (Fin s) (Fin s) F) := by
  have hmul : liftSuccUpperUnitriangular A * liftSuccUpperUnitriangular A⁻¹ = 1 := by
    apply Subtype.ext
    apply Units.ext
    change ((liftSuccUpperUnitriangular A : GL (Fin (s + 1)) F) :
        Matrix (Fin (s + 1)) (Fin (s + 1)) F) *
      ((liftSuccUpperUnitriangular A⁻¹ : GL (Fin (s + 1)) F) :
        Matrix (Fin (s + 1)) (Fin (s + 1)) F) = 1
    rw [coe_liftSuccUpperUnitriangular, coe_liftSuccUpperUnitriangular]
    have hA :
        ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *
          (((A⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) :
            Matrix (Fin s) (Fin s) F) = 1 := by
      change ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *
        (((A : GL (Fin s) F)⁻¹ : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [liftSuccMatrix]
      · simp [liftSuccMatrix, (Fin.succ_ne_zero j').symm]
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [liftSuccMatrix, Fin.succ_ne_zero i']
      · have hij := congrFun (congrFun hA i') j'
        simpa [liftSuccMatrix, Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using hij
  have hinv : (liftSuccUpperUnitriangular A)⁻¹ = liftSuccUpperUnitriangular A⁻¹ :=
    inv_eq_of_mul_eq_one_right hmul
  rw [hinv, coe_liftSuccUpperUnitriangular]

private theorem submatrix_succ_unitriangularAct_liftSucc {s t : ℕ}
    (A : upperUnitriangularGroup (Fin s) F) (B : upperUnitriangularGroup (Fin t) F)
    (X : Matrix (Fin (s + 1)) (Fin t) F) :
    (unitriangularAct (liftSuccUpperUnitriangular A, B) X).submatrix Fin.succ id =
      unitriangularAct (A, B) (X.submatrix Fin.succ id) := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, unitriangularAct_def,
    coe_liftSuccUpperUnitriangular_inv, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_succ]
  simp [liftSuccMatrix]

end Ring

section Field

variable {s t : ℕ} {F : Type*} [Field F]

/-- Helper: given a matrix `X` whose lower submatrix `X.submatrix Fin.succ id` is quasimonomial,
clear every entry in row `0` lying above a nonzero entry of the lower submatrix without altering
the lower submatrix. -/
private theorem exists_clearFirstRow_mem_unitriangularOrbit
    {X : Matrix (Fin (s + 1)) (Fin t) F}
    (hbot : IsQuasimonomial (X.submatrix Fin.succ id)) :
    ∃ Y : Matrix (Fin (s + 1)) (Fin t) F,
      Y ∈ unitriangularOrbit X ∧
      Y.submatrix Fin.succ id = X.submatrix Fin.succ id ∧
      ∀ (i' : Fin s) (j : Fin t), Y i'.succ j ≠ 0 → Y 0 j = 0 := by
  classical
  let coeff : Fin s → F := fun i' ↦
    if h : ∃ j : Fin t, X i'.succ j ≠ 0 then
      -X 0 h.choose * (X i'.succ h.choose)⁻¹
    else 0
  let L : Matrix (Fin (s + 1)) (Fin (s + 1)) F :=
    Matrix.of fun i k ↦
      Fin.cases (Fin.cases 1 coeff k) (fun i' ↦ if i'.succ = k then 1 else 0) i
  have hL : L.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    constructor
    · intro i k hik
      refine Fin.cases ?_ (fun i' h ↦ ?_) i hik
      · intro h
        exact absurd h (Fin.not_lt_zero k)
      · have hne : i'.succ ≠ k := ne_of_gt h
        simp [L, hne]
    · intro i
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp [L]
  let gL : upperUnitriangularGroup (Fin (s + 1)) F :=
    ⟨hL.toGL, toGL_mem_upperUnitriangularGroup hL⟩
  have hgL_coe : ((gL : GL (Fin (s + 1)) F) : Matrix (Fin (s + 1)) (Fin (s + 1)) F) = L :=
    hL.coe_toGL
  let Y : Matrix (Fin (s + 1)) (Fin t) F := unitriangularAct (gL⁻¹, 1) X
  have hY_eq : Y = L * X := by
    simp only [Y, unitriangularAct_def, inv_inv, hgL_coe, OneMemClass.coe_one, Units.val_one,
      Matrix.mul_one]
  have hY_bot : Y.submatrix Fin.succ id = X.submatrix Fin.succ id := by
    ext i' j
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, hY_eq, Matrix.mul_apply,
      Finset.sum_eq_single i'.succ]
    · simp [L]
    · intro k _ hne
      simp [L, hne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ i'.succ) hmem
  have hY_bot_apply : ∀ (i' : Fin s) (j : Fin t), Y i'.succ j = X i'.succ j :=
    fun i' j ↦ congrFun (congrFun hY_bot i') j
  refine ⟨Y, unitriangularAct_mem_unitriangularOrbit _ X, hY_bot, ?_⟩
  intro i' j hne
  have hXne : X i'.succ j ≠ 0 := by
    rw [← hY_bot_apply i' j]
    exact hne
  rw [hY_eq, Matrix.mul_apply, Fin.sum_univ_succ]
  have h0 : L 0 0 * X 0 j = X 0 j := by simp [L]
  rw [h0, Finset.sum_eq_single i']
  · have hex : ∃ j' : Fin t, X i'.succ j' ≠ 0 := ⟨j, hXne⟩
    have hchoose : hex.choose = j :=
      hbot.col_eq_of_ne_zero hex.choose_spec hXne
    have hcoeff : coeff i' = -X 0 j * (X i'.succ j)⁻¹ := by
      simp only [coeff, hex, ↓reduceDIte, hchoose]
    have hL0 : L 0 i'.succ = coeff i' := by simp [L]
    rw [hL0, hcoeff, mul_assoc, inv_mul_cancel₀ hXne, mul_one, add_neg_cancel]
  · intro k _ hk
    have hXk0 : X k.succ j = 0 := hbot.eq_zero_of_ne_row hXne hk
    rw [hXk0, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ i') hmem

/-- **Existence of a quasimonomial orbit representative**: over any field `F`, every `s × t`
matrix lies in the `U_s(F) × U_t(F)`-orbit of a quasimonomial matrix. -/
theorem exists_isQuasimonomial_mem_unitriangularOrbit :
    ∀ {s t : ℕ} (X : Matrix (Fin s) (Fin t) F),
      ∃ T : Matrix (Fin s) (Fin t) F, IsQuasimonomial T ∧ T ∈ unitriangularOrbit X
  | 0, _, X =>
    ⟨X, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩, self_mem_unitriangularOrbit X⟩
  | s + 1, t, X => by
    classical
    obtain ⟨Tbot, hTbot, ⟨A', B'⟩, hAB'⟩ :=
      exists_isQuasimonomial_mem_unitriangularOrbit (X.submatrix Fin.succ id)
    let X₁ : Matrix (Fin (s + 1)) (Fin t) F :=
      unitriangularAct (liftSuccUpperUnitriangular A', B') X
    have hX₁_orb : X₁ ∈ unitriangularOrbit X := unitriangularAct_mem_unitriangularOrbit _ X
    have hX₁_bot : IsQuasimonomial (X₁.submatrix Fin.succ id) := by
      rw [submatrix_succ_unitriangularAct_liftSucc, hAB']
      exact hTbot
    obtain ⟨Y, hY_orb, hY_bot, hY_clear⟩ :=
      exists_clearFirstRow_mem_unitriangularOrbit hX₁_bot
    have hY_bot_qm : IsQuasimonomial (Y.submatrix Fin.succ id) := hY_bot ▸ hX₁_bot
    have hY_X : Y ∈ unitriangularOrbit X := mem_unitriangularOrbit_trans hX₁_orb hY_orb
    by_cases hrow0 : ∀ j : Fin t, Y 0 j = 0
    · refine ⟨Y, ⟨?_, ?_⟩, hY_X⟩
      · intro i j₁ j₂ h₁ h₂
        refine Fin.cases (fun h₁ _ ↦ absurd (hrow0 j₁) h₁)
          (fun i' h₁ h₂ ↦ hY_bot_qm.col_eq_of_ne_zero h₁ h₂) i h₁ h₂
      · intro i₁ i₂ j h₁ h₂
        refine Fin.cases (fun h₁ ↦ absurd (hrow0 j) h₁) (fun i₁' h₁ ↦ ?_) i₁ h₁
        refine Fin.cases (fun h₂ ↦ absurd (hrow0 j) h₂) (fun i₂' h₂ ↦ ?_) i₂ h₂
        exact congrArg Fin.succ (hY_bot_qm.row_eq_of_ne_zero h₁ h₂)
    · push Not at hrow0
      let S : Finset (Fin t) := Finset.univ.filter fun j ↦ Y 0 j ≠ 0
      have hS_nonempty : S.Nonempty := by
        obtain ⟨j, hj⟩ := hrow0
        exact ⟨j, by simp [S, hj]⟩
      let j₀ : Fin t := S.min' hS_nonempty
      have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hS_nonempty
      have hj₀_ne : Y 0 j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
      have hj₀_min : ∀ j : Fin t, j < j₀ → Y 0 j = 0 := by
        intro j hj
        by_contra hne
        exact not_le_of_gt hj (Finset.min'_le S j (by simp [S, hne]))
      have hcol_j₀ : ∀ i' : Fin s, Y i'.succ j₀ = 0 := by
        intro i'
        by_contra hne
        exact hj₀_ne (hY_clear i' j₀ hne)
      let R : Matrix (Fin t) (Fin t) F :=
        Matrix.of fun k j ↦
          if k = j then 1
          else if k = j₀ ∧ j₀ < j then -(Y 0 j₀)⁻¹ * Y 0 j
          else 0
      have hR : R.IsUpperUnitriangular := by
        rw [Matrix.isUpperUnitriangular_def]
        constructor
        · intro k j hjk
          have hne : k ≠ j := hjk.ne'
          have hnot : ¬ (k = j₀ ∧ j₀ < j) := by
            rintro ⟨rfl, hlt⟩
            exact hjk.asymm hlt
          simp [R, hne, hnot]
        · intro k
          simp [R]
      let gR : upperUnitriangularGroup (Fin t) F :=
        ⟨hR.toGL, toGL_mem_upperUnitriangularGroup hR⟩
      have hgR_coe : ((gR : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) = R := hR.coe_toGL
      let Z : Matrix (Fin (s + 1)) (Fin t) F := unitriangularAct (1, gR) Y
      have hZ_eq : Z = Y * R := by
        simp only [Z, unitriangularAct_def, inv_one, OneMemClass.coe_one, Units.val_one,
          Matrix.one_mul, hgR_coe]
      have hZ_bot : Z.submatrix Fin.succ id = Y.submatrix Fin.succ id := by
        ext i' j
        rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, hZ_eq, Matrix.mul_apply,
          Finset.sum_eq_single j]
        · simp [R]
        · intro k _ hkj
          by_cases hk : k = j₀
          · subst hk
            rw [hcol_j₀ i', zero_mul]
          · simp [R, hkj, hk]
        · intro hmem
          exact absurd (Finset.mem_univ j) hmem
      have hZ_bot_apply : ∀ (i' : Fin s) (j : Fin t), Z i'.succ j = Y i'.succ j :=
        fun i' j ↦ congrFun (congrFun hZ_bot i') j
      have hZ_row0 : ∀ j : Fin t, j ≠ j₀ → Z 0 j = 0 := by
        intro j hne
        rw [hZ_eq, Matrix.mul_apply]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Finset.sum_eq_single j]
          · simp [R, hj₀_min j hlt]
          · intro k _ hkj
            have hnot : ¬ (k = j₀ ∧ j₀ < j) := fun ⟨_, h⟩ ↦ hlt.asymm h
            simp [R, hkj, hnot]
          · intro hmem
            exact absurd (Finset.mem_univ j) hmem
        · have hpair :
              ∑ k : Fin t, Y 0 k * R k j =
                ∑ k ∈ ({j₀, j} : Finset (Fin t)), Y 0 k * R k j := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [R, hk.2, hk.1]
          rw [hpair, Finset.sum_pair hgt.ne]
          have hRj₀ : R j₀ j = -(Y 0 j₀)⁻¹ * Y 0 j := by simp [R, hgt.ne, hgt]
          have hRj : R j j = 1 := by simp [R]
          rw [hRj₀, hRj, mul_one, neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hj₀_ne, one_mul,
            neg_add_cancel]
      have hZ_col_j₀ : ∀ i' : Fin s, Z i'.succ j₀ = 0 := fun i' ↦ by
        rw [hZ_bot_apply i' j₀]
        exact hcol_j₀ i'
      have hZ_bot_qm : IsQuasimonomial (Z.submatrix Fin.succ id) := hZ_bot ▸ hY_bot_qm
      refine ⟨Z, ⟨?_, ?_⟩, mem_unitriangularOrbit_trans hY_X
        (unitriangularAct_mem_unitriangularOrbit _ Y)⟩
      · intro i j₁ j₂ h₁ h₂
        refine Fin.cases (fun h₁ h₂ ↦ ?_)
          (fun i' h₁ h₂ ↦ hZ_bot_qm.col_eq_of_ne_zero h₁ h₂) i h₁ h₂
        have hj₁ : j₁ = j₀ := by_contra fun hne ↦ h₁ (hZ_row0 j₁ hne)
        have hj₂ : j₂ = j₀ := by_contra fun hne ↦ h₂ (hZ_row0 j₂ hne)
        exact hj₁.trans hj₂.symm
      · intro i₁ i₂ j h₁ h₂
        refine Fin.cases (fun h₁ ↦ ?_) (fun i₁' h₁ ↦ ?_) i₁ h₁
        · have hj : j = j₀ := by_contra fun hne ↦ h₁ (hZ_row0 j hne)
          subst hj
          refine Fin.cases (fun _ ↦ rfl) (fun i₂' h₂ ↦ absurd (hZ_col_j₀ i₂') h₂) i₂ h₂
        · refine Fin.cases (fun h₂ ↦ ?_) (fun i₂' h₂ ↦ ?_) i₂ h₂
          · have hj : j = j₀ := by_contra fun hne ↦ h₂ (hZ_row0 j hne)
            subst hj
            exact absurd (hZ_col_j₀ i₁') h₁
          · exact congrArg Fin.succ (hZ_bot_qm.row_eq_of_ne_zero h₁ h₂)

/-- **Orbit classification for the upper-unitriangular action**: over any field `F`, every `s × t`
matrix lies in the `U_s(F) × U_t(F)`-orbit of a unique quasimonomial matrix. -/
theorem existsUnique_isQuasimonomial_mem_unitriangularOrbit (X : Matrix (Fin s) (Fin t) F) :
    ∃! T : Matrix (Fin s) (Fin t) F, IsQuasimonomial T ∧ T ∈ unitriangularOrbit X := by
  obtain ⟨T, hT, hTorb⟩ := exists_isQuasimonomial_mem_unitriangularOrbit X
  refine ⟨T, ⟨hT, hTorb⟩, fun T' ⟨hT', hT'orb⟩ ↦ ?_⟩
  exact eq_of_isQuasimonomial_of_mem_unitriangularOrbit hT' hT
    (mem_unitriangularOrbit_trans (mem_unitriangularOrbit_symm hT'orb) hTorb)

end Field

end Papers.arxiv_2201_07071
