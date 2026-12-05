module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Burnham, "Structure of singular and
   nonsingular tournament matrices", arXiv:2210.12371 (v1), https://arxiv.org/abs/2210.12371.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12371.FastDet
public import Papers.arxiv_2210_12371.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Explicit Small Tournament Matrices, Total Unimodularity, and Digraph Bridges

Explicit tournament matrices from Matt Burnham, *Structure of singular and nonsingular tournament
matrices* (`arXiv:2210.12371v1`, `main.tex`):
- Upset matrices `upsetOrder3Mat`, `upsetOrder4Mat`, `upsetOrder5MatA`, `upsetOrder5MatB`
  ($F_1, F_2, F_3, F_4$, lines 353–385) with row sums, determinants, and total unimodularity.
- `threeCycleChain9Mat` ($F_1 \to F_1 \to F_1$, line 397), determinant `1`, `4 × 4` minor `2`.
- Order-`7` matrices `paper7Mat1`–`3`, `alt7Mat1`, and `order7ScoreVec` (lines 209–233).
- Digraph bridges relating matrix isomorphism, `3`-cycle counts, and induced determinants.
-/

public section

namespace Papers.arxiv_2210_12371

open Matrix

/-! ### 1. Upset Tournament Matrices `F₁, F₂, F₃, F₄` and Total Unimodularity -/

/-- The unique order-3 upset tournament matrix `F₁` with score vector `(1, 1, 1)`. -/
def upsetOrder3Mat : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦
  (([[0, 1, 0], [0, 0, 1], [1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0
/-- Definitional unfolding of `upsetOrder3Mat`. -/
theorem upsetOrder3Mat_def : upsetOrder3Mat = Matrix.of fun i j ↦
    (([[0, 1, 0], [0, 0, 1], [1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0 := by rfl
/-- Entrywise evaluation of `upsetOrder3Mat`. -/
@[simp, grind =] theorem upsetOrder3Mat_apply (i j : Fin 3) : upsetOrder3Mat i j =
    (([[0, 1, 0], [0, 0, 1], [1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0 := by rfl

/-- The unique order-4 upset tournament matrix `F₂` with score vector `(1, 1, 2, 2)`. -/
def upsetOrder4Mat : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦
  (([[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 1],
     [1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0
/-- Definitional unfolding of `upsetOrder4Mat`. -/
theorem upsetOrder4Mat_def : upsetOrder4Mat = Matrix.of fun i j ↦
    (([[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 1],
       [1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0 := by rfl
/-- Entrywise evaluation of `upsetOrder4Mat`. -/
@[simp, grind =] theorem upsetOrder4Mat_apply (i j : Fin 4) : upsetOrder4Mat i j =
    (([[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 1],
       [1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0 := by rfl

/-- The first order-5 upset tournament matrix `F₃` with score vector `(1, 1, 2, 3, 3)`. -/
def upsetOrder5MatA : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j ↦
  (([[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [1, 0, 0, 1, 0],
     [1, 1, 0, 0, 1], [1, 1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0
/-- Definitional unfolding of `upsetOrder5MatA`. -/
theorem upsetOrder5MatA_def : upsetOrder5MatA = Matrix.of fun i j ↦
    (([[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [1, 0, 0, 1, 0],
       [1, 1, 0, 0, 1], [1, 1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0 := by rfl
/-- Entrywise evaluation of `upsetOrder5MatA`. -/
@[simp, grind =] theorem upsetOrder5MatA_apply (i j : Fin 5) : upsetOrder5MatA i j =
    (([[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [1, 0, 0, 1, 0],
       [1, 1, 0, 0, 1], [1, 1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0 := by rfl

/-- The second order-5 upset tournament matrix `F₄` with score vector `(1, 1, 2, 3, 3)`. -/
def upsetOrder5MatB : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j ↦
  (([[0, 1, 0, 0, 0], [0, 0, 0, 1, 0], [1, 1, 0, 0, 0],
     [1, 0, 1, 0, 1], [1, 1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0
/-- Definitional unfolding of `upsetOrder5MatB`. -/
theorem upsetOrder5MatB_def : upsetOrder5MatB = Matrix.of fun i j ↦
    (([[0, 1, 0, 0, 0], [0, 0, 0, 1, 0], [1, 1, 0, 0, 0],
       [1, 0, 1, 0, 1], [1, 1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0 := by rfl
/-- Entrywise evaluation of `upsetOrder5MatB`. -/
@[simp, grind =] theorem upsetOrder5MatB_apply (i j : Fin 5) : upsetOrder5MatB i j =
    (([[0, 1, 0, 0, 0], [0, 0, 0, 1, 0], [1, 1, 0, 0, 0],
       [1, 0, 1, 0, 1], [1, 1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0 := by rfl

private lemma tmat_props {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (h01 : ∀ p : Fin n × Fin n, M p.1 p.2 = 0 ∨ M p.1 p.2 = 1)
    (htour : ∀ p : Fin n × Fin n,
      (M + Mᵀ) p.1 p.2 = (Matrix.of fun a b : Fin n ↦ if a = b then (0 : ℤ) else 1) p.1 p.2) :
    (∀ i j : Fin n, M i j = 0 ∨ M i j = 1) ∧
      M + Mᵀ = Matrix.of (fun i j ↦ if i = j then 0 else 1) :=
  ⟨fun i j ↦ h01 (i, j), by ext i j; exact htour (i, j)⟩

private lemma isTMat_of_pair {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : (∀ i j : Fin n, M i j = 0 ∨ M i j = 1) ∧
      M + Mᵀ = Matrix.of (fun i j ↦ if i = j then 0 else 1)) : IsTournamentMatrix M := by
  refine Matrix.isTournamentMatrix_iff.mpr ⟨h.1, h.2.trans ?_⟩
  ext i j; simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply]; split_ifs <;> norm_num

/-- `upsetOrder3Mat` is a `(0, 1)`-tournament matrix. -/
theorem upsetOrder3Mat_tournament :
    (∀ i j : Fin 3, upsetOrder3Mat i j = 0 ∨ upsetOrder3Mat i j = 1) ∧
      upsetOrder3Mat + upsetOrder3Matᵀ = Matrix.of (fun i j ↦ if i = j then 0 else 1) :=
  tmat_props upsetOrder3Mat (by decide) (by decide)
/-- `upsetOrder4Mat` is a `(0, 1)`-tournament matrix. -/
theorem upsetOrder4Mat_tournament :
    (∀ i j : Fin 4, upsetOrder4Mat i j = 0 ∨ upsetOrder4Mat i j = 1) ∧
      upsetOrder4Mat + upsetOrder4Matᵀ = Matrix.of (fun i j ↦ if i = j then 0 else 1) :=
  tmat_props upsetOrder4Mat (by decide) (by decide)
/-- `upsetOrder5MatA` is a `(0, 1)`-tournament matrix. -/
theorem upsetOrder5MatA_tournament :
    (∀ i j : Fin 5, upsetOrder5MatA i j = 0 ∨ upsetOrder5MatA i j = 1) ∧
      upsetOrder5MatA + upsetOrder5MatAᵀ = Matrix.of (fun i j ↦ if i = j then 0 else 1) :=
  tmat_props upsetOrder5MatA (by decide) (by decide)
/-- `upsetOrder5MatB` is a `(0, 1)`-tournament matrix. -/
theorem upsetOrder5MatB_tournament :
    (∀ i j : Fin 5, upsetOrder5MatB i j = 0 ∨ upsetOrder5MatB i j = 1) ∧
      upsetOrder5MatB + upsetOrder5MatBᵀ = Matrix.of (fun i j ↦ if i = j then 0 else 1) :=
  tmat_props upsetOrder5MatB (by decide) (by decide)

/-- `upsetOrder3Mat` satisfies `IsTournamentMatrix`. -/
theorem isTournamentMatrix_upsetOrder3Mat : IsTournamentMatrix upsetOrder3Mat :=
  isTMat_of_pair upsetOrder3Mat_tournament
/-- `upsetOrder4Mat` satisfies `IsTournamentMatrix`. -/
theorem isTournamentMatrix_upsetOrder4Mat : IsTournamentMatrix upsetOrder4Mat :=
  isTMat_of_pair upsetOrder4Mat_tournament
/-- `upsetOrder5MatA` satisfies `IsTournamentMatrix`. -/
theorem isTournamentMatrix_upsetOrder5MatA : IsTournamentMatrix upsetOrder5MatA :=
  isTMat_of_pair upsetOrder5MatA_tournament
/-- `upsetOrder5MatB` satisfies `IsTournamentMatrix`. -/
theorem isTournamentMatrix_upsetOrder5MatB : IsTournamentMatrix upsetOrder5MatB :=
  isTMat_of_pair upsetOrder5MatB_tournament

/-- Row sums of `F₁, F₂, F₃, F₄` are `(1, 1, 1)`, `(1, 1, 2, 2)`, and `(1, 1, 2, 3, 3)`. -/
theorem upsetOrder_rowSums :
    (∀ i : Fin 3, ∑ j : Fin 3, upsetOrder3Mat i j = 1) ∧
      (∀ i : Fin 4, ∑ j : Fin 4, upsetOrder4Mat i j = ![1, 1, 2, 2] i) ∧
      (∀ i : Fin 5, ∑ j : Fin 5, upsetOrder5MatA i j = ![1, 1, 2, 3, 3] i) ∧
      (∀ i : Fin 5, ∑ j : Fin 5, upsetOrder5MatB i j = ![1, 1, 2, 3, 3] i) :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- The determinant of `upsetOrder3Mat` over `ℤ` is `1`. -/
theorem det_upsetOrder3Mat : upsetOrder3Mat.det = 1 := det_int_eq_of_pairListDet _ 1 (by decide)
/-- The determinant of `upsetOrder4Mat` over `ℤ` is `-1`. -/
theorem det_upsetOrder4Mat : upsetOrder4Mat.det = -1 := det_int_eq_of_pairListDet _ (-1) (by decide)
/-- The determinant of `upsetOrder5MatA` over `ℤ` is `1`. -/
theorem det_upsetOrder5MatA : upsetOrder5MatA.det = 1 := det_int_eq_of_pairListDet _ 1 (by decide)
/-- The determinant of `upsetOrder5MatB` over `ℤ` is `1`. -/
theorem det_upsetOrder5MatB : upsetOrder5MatB.det = 1 := det_int_eq_of_pairListDet _ 1 (by decide)

/-- Over any commutative ring `R`, `upsetOrder3Mat` has determinant `1`. -/
theorem det_map_upsetOrder3Mat (R : Type*) [CommRing R] :
    (upsetOrder3Mat.map (Int.castRingHom R)).det = 1 := by
  simpa using det_map_intCast_of_det_eq det_upsetOrder3Mat R
/-- Over any commutative ring `R`, `upsetOrder4Mat` has determinant `-1`. -/
theorem det_map_upsetOrder4Mat (R : Type*) [CommRing R] :
    (upsetOrder4Mat.map (Int.castRingHom R)).det = -1 := by
  simpa using det_map_intCast_of_det_eq det_upsetOrder4Mat R
/-- Over any commutative ring `R`, `upsetOrder5MatA` has determinant `1`. -/
theorem det_map_upsetOrder5MatA (R : Type*) [CommRing R] :
    (upsetOrder5MatA.map (Int.castRingHom R)).det = 1 := by
  simpa using det_map_intCast_of_det_eq det_upsetOrder5MatA R
/-- Over any commutative ring `R`, `upsetOrder5MatB` has determinant `1`. -/
theorem det_map_upsetOrder5MatB (R : Type*) [CommRing R] :
    (upsetOrder5MatB.map (Int.castRingHom R)).det = 1 := by
  simpa using det_map_intCast_of_det_eq det_upsetOrder5MatB R

private lemma mem_signRange {z : ℤ} (hz : z = 0 ∨ z = 1 ∨ z = -1) :
    z ∈ Set.range (SignType.cast : SignType → ℤ) := by
  rcases hz with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨-1, rfl⟩]

private lemma signRange_mul_unit {z : ℤ} (u : ℤˣ)
    (hz : z ∈ Set.range (SignType.cast : SignType → ℤ)) :
    (u : ℤ) * z ∈ Set.range (SignType.cast : SignType → ℤ) := by
  obtain ⟨t, rfl⟩ := hz
  rcases Int.units_eq_one_or u with rfl | rfl <;> [exact ⟨t, by simp⟩; exact ⟨-t, by simp⟩]

private lemma tu_fin3 (A : Matrix (Fin 3) (Fin 3) ℤ)
    (h1 : ∀ p : Fin 3 × Fin 3, A p.1 p.2 = 0 ∨ A p.1 p.2 = 1 ∨ A p.1 p.2 = -1)
    (h2 : ∀ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
      let d := A p.1.1 p.2.1 * A p.1.2 p.2.2 - A p.1.1 p.2.2 * A p.1.2 p.2.1
      d = 0 ∨ d = 1 ∨ d = -1)
    (h3 : A.det = 0 ∨ A.det = 1 ∨ A.det = -1) : A.IsTotallyUnimodular := by
  intro k f g hf hg
  have hk : k ≤ 3 := by simpa using Fintype.card_le_of_injective f hf
  interval_cases k
  · exact ⟨1, by simp⟩
  · simpa [det_fin_one] using mem_signRange (h1 (f 0, g 0))
  · rw [det_fin_two]; exact mem_signRange (h2 ((f 0, f 1), (g 0, g 1)))
  · let ef : Fin 3 ≃ Fin 3 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    let eg : Fin 3 ≃ Fin 3 := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
    have hsub : A.submatrix f g = (A.submatrix ef id).submatrix id eg := by ext i j; rfl
    rw [hsub, det_permute' eg, det_permute ef]
    exact signRange_mul_unit (Equiv.Perm.sign eg)
      (signRange_mul_unit (Equiv.Perm.sign ef) (mem_signRange h3))

private lemma tu_cons_row {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℤ)
    (hrow : Nonempty (Fin n) → ∃ j : Fin n, ∃ s : SignType, A 0 = Pi.single j s.cast)
    (hdel : (A.submatrix Fin.succ id).IsTotallyUnimodular) : A.IsTotallyUnimodular := by
  let B : Matrix (Fin 1) (Fin n) ℤ := Matrix.of fun _ j ↦ A 0 j
  have hAB := hdel.fromRows_unitlike (B := B) (fun hn _ ↦ hrow hn)
  have hsub : (fromRows (A.submatrix Fin.succ id) B).submatrix
      (Fin.cases (Sum.inr 0) Sum.inl) id = A := by ext i j; refine Fin.cases ?_ ?_ i <;> simp [B]
  rw [← hsub]; exact hAB.submatrix _ _

private lemma tu_snoc_col {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℤ)
    (hcol : Nonempty (Fin m) →
      ∃ i : Fin m, ∃ s : SignType, (fun r ↦ A r (Fin.last n)) = Pi.single i s.cast)
    (hdel : (A.submatrix id Fin.castSucc).IsTotallyUnimodular) : A.IsTotallyUnimodular := by
  rw [← transpose_isTotallyUnimodular_iff]
  let B : Matrix (Fin 1) (Fin m) ℤ := Matrix.of fun _ i ↦ A i (Fin.last n)
  have hdelT : (Aᵀ.submatrix Fin.castSucc id).IsTotallyUnimodular := by
    rw [← transpose_submatrix, transpose_isTotallyUnimodular_iff]; exact hdel
  have hAB := hdelT.fromRows_unitlike (B := B) (fun hn _ ↦ hcol hn)
  have hsub : (fromRows (Aᵀ.submatrix Fin.castSucc id) B).submatrix
      (Fin.lastCases (Sum.inr 0) Sum.inl) id = Aᵀ := by
    ext i j; refine Fin.lastCases ?_ ?_ i <;> simp [B]
  rw [← hsub]; exact hAB.submatrix _ _

/-- The order-3 upset tournament matrix `upsetOrder3Mat` is totally unimodular over `ℤ`. -/
theorem isTotallyUnimodular_upsetOrder3Mat : upsetOrder3Mat.IsTotallyUnimodular :=
  tu_fin3 upsetOrder3Mat (by decide) (by decide) (by rw [det_upsetOrder3Mat]; exact .inr (.inl rfl))
/-- The order-4 upset tournament matrix `upsetOrder4Mat` is totally unimodular over `ℤ`. -/
theorem isTotallyUnimodular_upsetOrder4Mat : upsetOrder4Mat.IsTotallyUnimodular :=
  tu_cons_row upsetOrder4Mat (fun _ ↦ ⟨1, 1, by ext j; fin_cases j <;> rfl⟩)
    (tu_snoc_col _ (fun _ ↦ ⟨1, 1, by ext i; fin_cases i <;> rfl⟩)
      (tu_fin3 _ (by decide) (by decide) (by rw [det_fin_three]; decide)))
/-- The first order-5 upset tournament matrix `upsetOrder5MatA` is totally unimodular over `ℤ`. -/
theorem isTotallyUnimodular_upsetOrder5MatA : upsetOrder5MatA.IsTotallyUnimodular :=
  tu_cons_row upsetOrder5MatA (fun _ ↦ ⟨1, 1, by ext j; fin_cases j <;> rfl⟩)
    (tu_cons_row _ (fun _ ↦ ⟨2, 1, by ext j; fin_cases j <;> rfl⟩)
      (tu_snoc_col _ (fun _ ↦ ⟨1, 1, by ext i; fin_cases i <;> rfl⟩)
        (tu_snoc_col _ (fun _ ↦ ⟨0, 1, by ext i; fin_cases i <;> rfl⟩)
          (tu_fin3 _ (by decide) (by decide) (by rw [det_fin_three]; decide)))))
/-- The second order-5 upset matrix `upsetOrder5MatB` is totally unimodular over `ℤ`. -/
theorem isTotallyUnimodular_upsetOrder5MatB : upsetOrder5MatB.IsTotallyUnimodular :=
  tu_cons_row upsetOrder5MatB (fun _ ↦ ⟨1, 1, by ext j; fin_cases j <;> rfl⟩)
    (tu_cons_row _ (fun _ ↦ ⟨3, 1, by ext j; fin_cases j <;> rfl⟩)
      (tu_snoc_col _ (fun _ ↦ ⟨1, 1, by ext i; fin_cases i <;> rfl⟩)
        (tu_snoc_col _ (fun _ ↦ ⟨0, 0, by ext i; fin_cases i <;> rfl⟩)
          (tu_fin3 _ (by decide) (by decide) (by rw [det_fin_three]; decide)))))

/-- Over any commutative ring `R`, `upsetOrder3Mat` is totally unimodular. -/
theorem isTotallyUnimodular_map_upsetOrder3Mat (R : Type*) [CommRing R] :
    (upsetOrder3Mat.map (Int.castRingHom R)).IsTotallyUnimodular :=
  isTotallyUnimodular_map_ringHom isTotallyUnimodular_upsetOrder3Mat (Int.castRingHom R)
/-- Over any commutative ring `R`, `upsetOrder4Mat` is totally unimodular. -/
theorem isTotallyUnimodular_map_upsetOrder4Mat (R : Type*) [CommRing R] :
    (upsetOrder4Mat.map (Int.castRingHom R)).IsTotallyUnimodular :=
  isTotallyUnimodular_map_ringHom isTotallyUnimodular_upsetOrder4Mat (Int.castRingHom R)
/-- Over any commutative ring `R`, `upsetOrder5MatA` is totally unimodular. -/
theorem isTotallyUnimodular_map_upsetOrder5MatA (R : Type*) [CommRing R] :
    (upsetOrder5MatA.map (Int.castRingHom R)).IsTotallyUnimodular :=
  isTotallyUnimodular_map_ringHom isTotallyUnimodular_upsetOrder5MatA (Int.castRingHom R)
/-- Over any commutative ring `R`, `upsetOrder5MatB` is totally unimodular. -/
theorem isTotallyUnimodular_map_upsetOrder5MatB (R : Type*) [CommRing R] :
    (upsetOrder5MatB.map (Int.castRingHom R)).IsTotallyUnimodular :=
  isTotallyUnimodular_map_ringHom isTotallyUnimodular_upsetOrder5MatB (Int.castRingHom R)

/-! ### 2. The 9 × 9 Block Upper-Triangular Non-Totally-Unimodular Matrix `F₁ → F₁ → F₁` -/

/-- The 9 × 9 block upper-triangular tournament matrix `F₁ → F₁ → F₁` built from three copies of
`upsetOrder3Mat` on the diagonal blocks and all `1`s above the diagonal blocks. -/
def threeCycleChain9Mat : Matrix (Fin 9) (Fin 9) ℤ := Matrix.of fun i j ↦
  if i.1 / 3 < j.1 / 3 then 1 else if j.1 / 3 < i.1 / 3 then 0
  else if (i.1 + 1) % 3 = j.1 % 3 then 1 else 0
/-- Definitional unfolding of `threeCycleChain9Mat`. -/
theorem threeCycleChain9Mat_def : threeCycleChain9Mat = Matrix.of fun i j ↦
    if i.1 / 3 < j.1 / 3 then 1 else if j.1 / 3 < i.1 / 3 then 0
    else if (i.1 + 1) % 3 = j.1 % 3 then 1 else 0 := by rfl
/-- Entrywise evaluation of `threeCycleChain9Mat`. -/
@[simp, grind =] theorem threeCycleChain9Mat_apply (i j : Fin 9) : threeCycleChain9Mat i j =
    if i.1 / 3 < j.1 / 3 then 1 else if j.1 / 3 < i.1 / 3 then 0
    else if (i.1 + 1) % 3 = j.1 % 3 then 1 else 0 := by rfl

/-- Each 3 × 3 diagonal block of `threeCycleChain9Mat` coincides with `upsetOrder3Mat`. -/
theorem threeCycleChain9Mat_diag_block (b r c : Fin 3) :
    threeCycleChain9Mat ⟨3 * b.1 + r.1, by omega⟩ ⟨3 * b.1 + c.1, by omega⟩ =
      upsetOrder3Mat r c :=
  (by decide : ∀ p : Fin 3 × Fin 3 × Fin 3,
    threeCycleChain9Mat ⟨3 * p.1.1 + p.2.1.1, by omega⟩ ⟨3 * p.1.1 + p.2.2.1, by omega⟩ =
      upsetOrder3Mat p.2.1 p.2.2) (b, r, c)

/-- `threeCycleChain9Mat` is a `(0, 1)`-tournament matrix. -/
theorem threeCycleChain9Mat_tournament :
    (∀ i j : Fin 9, threeCycleChain9Mat i j = 0 ∨ threeCycleChain9Mat i j = 1) ∧
      threeCycleChain9Mat + threeCycleChain9Matᵀ =
        Matrix.of (fun i j ↦ if i = j then 0 else 1) :=
  tmat_props threeCycleChain9Mat (by decide) (by decide)
/-- `threeCycleChain9Mat` satisfies `IsTournamentMatrix`. -/
theorem isTournamentMatrix_threeCycleChain9Mat : IsTournamentMatrix threeCycleChain9Mat :=
  isTMat_of_pair threeCycleChain9Mat_tournament
/-- The determinant of `threeCycleChain9Mat` over `ℤ` is `1`. -/
theorem det_threeCycleChain9Mat : threeCycleChain9Mat.det = 1 :=
  det_int_eq_of_pairListDet _ 1 (by decide)
/-- Over any commutative ring `R`, `threeCycleChain9Mat` has determinant `1`. -/
theorem det_map_threeCycleChain9Mat (R : Type*) [CommRing R] :
    (threeCycleChain9Mat.map (Int.castRingHom R)).det = 1 := by
  simpa using det_map_intCast_of_det_eq det_threeCycleChain9Mat R

/-- The 4 × 4 submatrix of `threeCycleChain9Mat` on rows `(0, 3, 4, 5)` and columns `(3, 4, 5, 6)`
has determinant `2`. -/
theorem det_submatrix_threeCycleChain9Mat :
    (threeCycleChain9Mat.submatrix ![0, 3, 4, 5] ![3, 4, 5, 6]).det = 2 :=
  det_int_eq_of_pairListDet _ 2 (by decide)

/-- `threeCycleChain9Mat` is not totally unimodular over `ℤ`, witnessed by the 4 × 4 minor on
rows `(0, 3, 4, 5)` and columns `(3, 4, 5, 6)` having determinant `2`. -/
theorem not_isTotallyUnimodular_threeCycleChain9Mat :
    ¬ threeCycleChain9Mat.IsTotallyUnimodular := by
  intro htu
  have hmem := htu 4 ![0, 3, 4, 5] ![3, 4, 5, 6] (by decide) (by decide)
  rw [det_submatrix_threeCycleChain9Mat] at hmem
  obtain ⟨s, hs⟩ := hmem
  cases s <;> norm_num at hs

/-! ### 3. Order-7 Matrices and the Third Singular Extremizer Class -/

/-- The first printed order-7 tournament matrix `M₁`. Its row sums are `(1, 2, 2, 3, 4, 4, 5)`,
giving 8 directed 3-cycles, while its determinant is `1`. -/
def paper7Mat1 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun i j ↦
  (([[0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 1, 0], [1, 0, 0, 1, 0, 0, 0],
     [1, 1, 0, 0, 1, 0, 0], [1, 1, 1, 0, 0, 1, 0], [1, 0, 1, 1, 0, 0, 1],
     [1, 1, 1, 1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0
/-- Definitional unfolding of `paper7Mat1`. -/
theorem paper7Mat1_def : paper7Mat1 = Matrix.of fun i j ↦
    (([[0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 1, 0], [1, 0, 0, 1, 0, 0, 0],
       [1, 1, 0, 0, 1, 0, 0], [1, 1, 1, 0, 0, 1, 0], [1, 0, 1, 1, 0, 0, 1],
       [1, 1, 1, 1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0 := by rfl
/-- Entrywise evaluation of `paper7Mat1`. -/
@[simp, grind =] theorem paper7Mat1_apply (i j : Fin 7) : paper7Mat1 i j =
    (([[0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 1, 0], [1, 0, 0, 1, 0, 0, 0],
       [1, 1, 0, 0, 1, 0, 0], [1, 1, 1, 0, 0, 1, 0], [1, 0, 1, 1, 0, 0, 1],
       [1, 1, 1, 1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0 := by rfl

/-- The second printed order-7 tournament matrix `M₂`. -/
def paper7Mat2 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun i j ↦
  (([[0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0], [0, 1, 0, 1, 0, 0, 0],
     [1, 1, 0, 0, 1, 0, 0], [1, 1, 1, 0, 0, 1, 0], [1, 0, 1, 1, 0, 0, 1],
     [1, 1, 1, 1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0
/-- Definitional unfolding of `paper7Mat2`. -/
theorem paper7Mat2_def : paper7Mat2 = Matrix.of fun i j ↦
    (([[0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0], [0, 1, 0, 1, 0, 0, 0],
       [1, 1, 0, 0, 1, 0, 0], [1, 1, 1, 0, 0, 1, 0], [1, 0, 1, 1, 0, 0, 1],
       [1, 1, 1, 1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0 := by rfl
/-- Entrywise evaluation of `paper7Mat2`. -/
@[simp, grind =] theorem paper7Mat2_apply (i j : Fin 7) : paper7Mat2 i j =
    (([[0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0], [0, 1, 0, 1, 0, 0, 0],
       [1, 1, 0, 0, 1, 0, 0], [1, 1, 1, 0, 0, 1, 0], [1, 0, 1, 1, 0, 0, 1],
       [1, 1, 1, 1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0 := by rfl

/-- The third printed order-7 tournament matrix `M₃`. -/
def paper7Mat3 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun i j ↦
  (([[0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0],
     [1, 0, 1, 0, 1, 0, 0], [1, 1, 1, 0, 0, 0, 1], [1, 1, 0, 1, 1, 0, 0],
     [1, 1, 1, 1, 0, 1, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0
/-- Definitional unfolding of `paper7Mat3`. -/
theorem paper7Mat3_def : paper7Mat3 = Matrix.of fun i j ↦
    (([[0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0],
       [1, 0, 1, 0, 1, 0, 0], [1, 1, 1, 0, 0, 0, 1], [1, 1, 0, 1, 1, 0, 0],
       [1, 1, 1, 1, 0, 1, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0 := by rfl
/-- Entrywise evaluation of `paper7Mat3`. -/
@[simp, grind =] theorem paper7Mat3_apply (i j : Fin 7) : paper7Mat3 i j =
    (([[0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0],
       [1, 0, 1, 0, 1, 0, 0], [1, 1, 1, 0, 0, 0, 1], [1, 1, 0, 1, 1, 0, 0],
       [1, 1, 1, 1, 0, 1, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0 := by rfl

/-- The omitted singular order-7 tournament matrix of score vector `(1, 2, 2, 3, 4, 4, 5)`
completing the three nonisomorphic singular maximizers of `C₃` over `S₇`. -/
def alt7Mat1 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun i j ↦
  (([[0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0],
     [1, 0, 1, 0, 0, 1, 0], [1, 1, 0, 1, 0, 1, 0], [1, 1, 1, 0, 0, 0, 1],
     [1, 1, 1, 1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0
/-- Definitional unfolding of `alt7Mat1`. -/
theorem alt7Mat1_def : alt7Mat1 = Matrix.of fun i j ↦
    (([[0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0],
       [1, 0, 1, 0, 0, 1, 0], [1, 1, 0, 1, 0, 1, 0], [1, 1, 1, 0, 0, 0, 1],
       [1, 1, 1, 1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0 := by rfl
/-- Entrywise evaluation of `alt7Mat1`. -/
@[simp, grind =] theorem alt7Mat1_apply (i j : Fin 7) : alt7Mat1 i j =
    (([[0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0],
       [1, 0, 1, 0, 0, 1, 0], [1, 1, 0, 1, 0, 1, 0], [1, 1, 1, 0, 0, 0, 1],
       [1, 1, 1, 1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0 := by rfl

/-- The common score vector `(1, 2, 2, 3, 4, 4, 5)` of the four explicit order-7 matrices. -/
def order7ScoreVec (i : Fin 7) : ℕ := ([1, 2, 2, 3, 4, 4, 5] : List ℕ).getD i.1 0
/-- Definitional unfolding of `order7ScoreVec`. -/
theorem order7ScoreVec_def :
    order7ScoreVec = fun i : Fin 7 ↦ ([1, 2, 2, 3, 4, 4, 5] : List ℕ).getD i.1 0 := by rfl
/-- Entrywise evaluation of `order7ScoreVec`. -/
@[simp, grind =] theorem order7ScoreVec_apply (i : Fin 7) :
    order7ScoreVec i = ([1, 2, 2, 3, 4, 4, 5] : List ℕ).getD i.1 0 := by rfl
/-- The score-vector formula for 3-cycles on `order7ScoreVec` equals `8`. -/
theorem order7ScoreVec_threeCycleCount :
    (7 : ℕ).choose 3 - ∑ i : Fin 7, (order7ScoreVec i).choose 2 = 8 := by decide

private lemma tmat_scores7 (M : Matrix (Fin 7) (Fin 7) ℤ)
    (h01 : ∀ p : Fin 7 × Fin 7, M p.1 p.2 = 0 ∨ M p.1 p.2 = 1)
    (htour : ∀ p : Fin 7 × Fin 7,
      (M + Mᵀ) p.1 p.2 = (Matrix.of fun a b : Fin 7 ↦ if a = b then (0 : ℤ) else 1) p.1 p.2)
    (hsum : ∀ i : Fin 7, ∑ j : Fin 7, M i j = (order7ScoreVec i : ℤ)) :
    (∀ i j : Fin 7, M i j = 0 ∨ M i j = 1) ∧
      M + Mᵀ = Matrix.of (fun i j ↦ if i = j then 0 else 1) ∧
      (∀ i : Fin 7, ∑ j : Fin 7, M i j = (order7ScoreVec i : ℤ)) :=
  ⟨(tmat_props M h01 htour).1, (tmat_props M h01 htour).2, hsum⟩

/-- `paper7Mat1` is a `(0, 1)`-tournament matrix with score vector `(1, 2, 2, 3, 4, 4, 5)`. -/
theorem paper7Mat1_tournament_and_scores :
    (∀ i j : Fin 7, paper7Mat1 i j = 0 ∨ paper7Mat1 i j = 1) ∧
      paper7Mat1 + paper7Mat1ᵀ = Matrix.of (fun i j ↦ if i = j then 0 else 1) ∧
      (∀ i : Fin 7, ∑ j : Fin 7, paper7Mat1 i j = (order7ScoreVec i : ℤ)) :=
  tmat_scores7 paper7Mat1 (by decide) (by decide) (by decide)
/-- `paper7Mat2` is a `(0, 1)`-tournament matrix with score vector `(1, 2, 2, 3, 4, 4, 5)`. -/
theorem paper7Mat2_tournament_and_scores :
    (∀ i j : Fin 7, paper7Mat2 i j = 0 ∨ paper7Mat2 i j = 1) ∧
      paper7Mat2 + paper7Mat2ᵀ = Matrix.of (fun i j ↦ if i = j then 0 else 1) ∧
      (∀ i : Fin 7, ∑ j : Fin 7, paper7Mat2 i j = (order7ScoreVec i : ℤ)) :=
  tmat_scores7 paper7Mat2 (by decide) (by decide) (by decide)
/-- `paper7Mat3` is a `(0, 1)`-tournament matrix with score vector `(1, 2, 2, 3, 4, 4, 5)`. -/
theorem paper7Mat3_tournament_and_scores :
    (∀ i j : Fin 7, paper7Mat3 i j = 0 ∨ paper7Mat3 i j = 1) ∧
      paper7Mat3 + paper7Mat3ᵀ = Matrix.of (fun i j ↦ if i = j then 0 else 1) ∧
      (∀ i : Fin 7, ∑ j : Fin 7, paper7Mat3 i j = (order7ScoreVec i : ℤ)) :=
  tmat_scores7 paper7Mat3 (by decide) (by decide) (by decide)
/-- `alt7Mat1` is a `(0, 1)`-tournament matrix with score vector `(1, 2, 2, 3, 4, 4, 5)`. -/
theorem alt7Mat1_tournament_and_scores :
    (∀ i j : Fin 7, alt7Mat1 i j = 0 ∨ alt7Mat1 i j = 1) ∧
      alt7Mat1 + alt7Mat1ᵀ = Matrix.of (fun i j ↦ if i = j then 0 else 1) ∧
      (∀ i : Fin 7, ∑ j : Fin 7, alt7Mat1 i j = (order7ScoreVec i : ℤ)) :=
  tmat_scores7 alt7Mat1 (by decide) (by decide) (by decide)

/-- `paper7Mat1` satisfies `IsTournamentMatrix`. -/
theorem isTournamentMatrix_paper7Mat1 : IsTournamentMatrix paper7Mat1 :=
  isTMat_of_pair ⟨paper7Mat1_tournament_and_scores.1, paper7Mat1_tournament_and_scores.2.1⟩
/-- `paper7Mat2` satisfies `IsTournamentMatrix`. -/
theorem isTournamentMatrix_paper7Mat2 : IsTournamentMatrix paper7Mat2 :=
  isTMat_of_pair ⟨paper7Mat2_tournament_and_scores.1, paper7Mat2_tournament_and_scores.2.1⟩
/-- `paper7Mat3` satisfies `IsTournamentMatrix`. -/
theorem isTournamentMatrix_paper7Mat3 : IsTournamentMatrix paper7Mat3 :=
  isTMat_of_pair ⟨paper7Mat3_tournament_and_scores.1, paper7Mat3_tournament_and_scores.2.1⟩
/-- `alt7Mat1` satisfies `IsTournamentMatrix`. -/
theorem isTournamentMatrix_alt7Mat1 : IsTournamentMatrix alt7Mat1 :=
  isTMat_of_pair ⟨alt7Mat1_tournament_and_scores.1, alt7Mat1_tournament_and_scores.2.1⟩

/-- Over `ℤ`, `paper7Mat1` has determinant `1`. -/
theorem det_paper7Mat1 : paper7Mat1.det = 1 := det_int_eq_of_pairListDet _ 1 (by decide)
/-- Over any commutative ring `R`, `paper7Mat1` has determinant `1`. -/
theorem det_map_paper7Mat1 (R : Type*) [CommRing R] :
    (paper7Mat1.map (Int.castRingHom R)).det = 1 := by
  simpa using det_map_intCast_of_det_eq det_paper7Mat1 R
/-- Over any nontrivial commutative ring `R`, `paper7Mat1` is nonsingular (`det ≠ 0`). -/
theorem det_map_paper7Mat1_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    (paper7Mat1.map (Int.castRingHom R)).det ≠ 0 := by
  rw [det_map_paper7Mat1]; exact one_ne_zero
/-- Over `ℤ`, `paper7Mat2` has determinant `0`. -/
theorem det_paper7Mat2 : paper7Mat2.det = 0 := det_int_eq_of_pairListDet _ 0 (by decide)
/-- Over any commutative ring `R`, `paper7Mat2` has determinant `0`. -/
theorem det_map_paper7Mat2 (R : Type*) [CommRing R] :
    (paper7Mat2.map (Int.castRingHom R)).det = 0 := by
  simpa using det_map_intCast_of_det_eq det_paper7Mat2 R
/-- Over `ℤ`, `paper7Mat3` has determinant `0`. -/
theorem det_paper7Mat3 : paper7Mat3.det = 0 := det_int_eq_of_pairListDet _ 0 (by decide)
/-- Over any commutative ring `R`, `paper7Mat3` has determinant `0`. -/
theorem det_map_paper7Mat3 (R : Type*) [CommRing R] :
    (paper7Mat3.map (Int.castRingHom R)).det = 0 := by
  simpa using det_map_intCast_of_det_eq det_paper7Mat3 R
/-- Over `ℤ`, `alt7Mat1` has determinant `0`. -/
theorem det_alt7Mat1 : alt7Mat1.det = 0 := det_int_eq_of_pairListDet _ 0 (by decide)
/-- Over any commutative ring `R`, `alt7Mat1` has determinant `0`. -/
theorem det_map_alt7Mat1 (R : Type*) [CommRing R] :
    (alt7Mat1.map (Int.castRingHom R)).det = 0 := by
  simpa using det_map_intCast_of_det_eq det_alt7Mat1 R

/-! ### 4. Digraph Bridges: 3-Cycle Counts, Induced Adjacency Determinants, and Isomorphisms -/

/-- Computes `threeCycleCount (matrixToDigraph M)` from integer row sums of `M`. -/
theorem threeCycleCount_matrixToDigraph_eq_of_rowSums {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsTournamentMatrix M) {s : Fin n → ℕ}
    (hs : ∀ i : Fin n, ∑ j : Fin n, M i j = (s i : ℤ)) :
    threeCycleCount (matrixToDigraph M) = n.choose 3 - ∑ i : Fin n, (s i).choose 2 := by
  have hD := hM.isTournament_toDigraph (by norm_num : (2 : ℤ) ≠ 0)
  refine hD.cyclicTriangleCount_eq.trans ?_
  rw [Fintype.card_fin]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_injective ((hM.outDegree_toDigraph_eq (R := ℤ) i).trans (hs i))]

/-- All four explicit order-7 tournament matrices have `3`-cycle count `8`. -/
theorem threeCycleCount_matrixToDigraph_order7 :
    threeCycleCount (matrixToDigraph paper7Mat1) = 8 ∧
      threeCycleCount (matrixToDigraph paper7Mat2) = 8 ∧
      threeCycleCount (matrixToDigraph paper7Mat3) = 8 ∧
      threeCycleCount (matrixToDigraph alt7Mat1) = 8 :=
  ⟨(threeCycleCount_matrixToDigraph_eq_of_rowSums isTournamentMatrix_paper7Mat1
      paper7Mat1_tournament_and_scores.2.2).trans order7ScoreVec_threeCycleCount,
    (threeCycleCount_matrixToDigraph_eq_of_rowSums isTournamentMatrix_paper7Mat2
      paper7Mat2_tournament_and_scores.2.2).trans order7ScoreVec_threeCycleCount,
    (threeCycleCount_matrixToDigraph_eq_of_rowSums isTournamentMatrix_paper7Mat3
      paper7Mat3_tournament_and_scores.2.2).trans order7ScoreVec_threeCycleCount,
    (threeCycleCount_matrixToDigraph_eq_of_rowSums isTournamentMatrix_alt7Mat1
      alt7Mat1_tournament_and_scores.2.2).trans order7ScoreVec_threeCycleCount⟩

/-- Under `φ : D.Iso (matrixToDigraph A)`, `D.adjMatrix R` is `(A.map _).submatrix φ φ`. -/
theorem adjMatrix_map_of_iso_matrixToDigraph {V : Type*} {n : ℕ} {D : Digraph V}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsTournamentMatrix A)
    (φ : D.Iso (matrixToDigraph A)) (R : Type*) [Ring R] :
    D.adjMatrix R = (A.map (Int.castRingHom R)).submatrix φ φ := by
  classical
  ext u v
  rw [Digraph.adjMatrix_apply, Matrix.submatrix_apply, Matrix.map_apply]
  have hadj : D.Adj u v ↔ A (φ u) (φ v) = 1 :=
    φ.map_rel_iff.symm.trans (Matrix.toDigraph_adj A (φ u) (φ v))
  split_ifs with h
  · rw [hadj.mp h, map_one]
  · rw [(hA.entry_eq_zero_or_one (φ u) (φ v)).resolve_right (fun h1 ↦ h (hadj.mpr h1)), map_zero]

/-- Specialization of `adjMatrix_map_of_iso_matrixToDigraph` over `ℤ`. -/
theorem adjMatrix_of_iso_matrixToDigraph {V : Type*} {n : ℕ} {D : Digraph V}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsTournamentMatrix A)
    (φ : D.Iso (matrixToDigraph A)) : D.adjMatrix ℤ = A.submatrix φ φ := by
  ext u v; simpa using congrFun (congrFun (adjMatrix_map_of_iso_matrixToDigraph hA φ ℤ) u) v

/-- Under `φ : D.Iso (matrixToDigraph A)`, `(D.adjMatrix R).det = (A.map _).det`. -/
theorem det_adjMatrix_of_iso_matrixToDigraph {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} {D : Digraph V} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsTournamentMatrix A)
    (φ : D.Iso (matrixToDigraph A)) (R : Type*) [CommRing R] :
    (D.adjMatrix R).det = (A.map (Int.castRingHom R)).det := by
  rw [adjMatrix_map_of_iso_matrixToDigraph hA φ R]
  exact Matrix.det_submatrix_equiv_self φ.toEquiv (A.map (Int.castRingHom R))

/-- For any `S : Set V`, `(D.induce S).adjMatrix ℤ` is `A.submatrix (φ ∘ Subtype.val) _`. -/
theorem induce_adjMatrix_of_iso_matrixToDigraph {V : Type*} {n : ℕ} {D : Digraph V}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsTournamentMatrix A)
    (φ : D.Iso (matrixToDigraph A)) (S : Set V) :
    (D.induce S).adjMatrix ℤ = A.submatrix (φ ∘ Subtype.val) (φ ∘ Subtype.val) := by
  classical
  ext u v
  simpa [Digraph.adjMatrix_apply, Digraph.induce_adj, Matrix.submatrix_apply] using
    congrFun (congrFun (adjMatrix_of_iso_matrixToDigraph hA φ) u.1) v.1

/-- If `D ≃ matrixToDigraph A` and `A` is totally unimodular over `ℤ`, then every induced
subtournament of `D` has integer adjacency determinant in `{-1, 0, 1}`. -/
theorem det_induce_adjMatrix_mem_range_signType_of_iso {V : Type*} {n : ℕ} {D : Digraph V}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsTournamentMatrix A)
    (hTU : A.IsTotallyUnimodular) (φ : D.Iso (matrixToDigraph A))
    (S : Set V) [Fintype S] [DecidableEq S] :
    ((D.induce S).adjMatrix ℤ).det ∈ Set.range (SignType.cast : SignType → ℤ) := by
  rw [induce_adjMatrix_of_iso_matrixToDigraph hA φ S]
  exact (Matrix.isTotallyUnimodular_iff_fintype A).mp hTU S (φ ∘ Subtype.val) (φ ∘ Subtype.val)

/-- Ring-homomorphism form of `det_induce_adjMatrix_mem_range_signType_of_iso` over any `R`. -/
theorem det_induce_adjMatrix_map_mem_range_signType_of_iso {V : Type*} {n : ℕ} {D : Digraph V}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsTournamentMatrix A)
    (hTU : A.IsTotallyUnimodular) (φ : D.Iso (matrixToDigraph A))
    (S : Set V) [Fintype S] [DecidableEq S] (R : Type*) [CommRing R] :
    ((D.induce S).adjMatrix R).det ∈ Set.range (SignType.cast : SignType → R) := by
  have hmap : (D.induce S).adjMatrix R =
      (A.map (Int.castRingHom R)).submatrix (φ ∘ Subtype.val) (φ ∘ Subtype.val) := by
    classical
    ext u v
    simpa [Digraph.adjMatrix_apply, Digraph.induce_adj, Matrix.submatrix_apply] using
      congrFun (congrFun (adjMatrix_map_of_iso_matrixToDigraph hA φ R) u.1) v.1
  rw [hmap]
  exact (Matrix.isTotallyUnimodular_iff_fintype _).mp
    (isTotallyUnimodular_map_ringHom hTU (Int.castRingHom R)) S _ _

/-- Non-similarity under permutation conjugation implies emptiness of digraph isomorphisms. -/
theorem isEmpty_iso_matrixToDigraph_of_not_submatrix_perm {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℤ} (hA : IsTournamentMatrix A) (hB : IsTournamentMatrix B)
    (h : ∀ σ : Equiv.Perm (Fin n), A.submatrix σ σ ≠ B) :
    IsEmpty ((matrixToDigraph A).Iso (matrixToDigraph B)) :=
  ⟨fun φ ↦ h φ.symm.toEquiv
    ((adjMatrix_of_iso_matrixToDigraph hA φ.symm).symm.trans hB.adjMatrix_toDigraph)⟩

end Papers.arxiv_2210_12371
