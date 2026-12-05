module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Polytopes, polyhedra,
   and the Farkas lemma", arXiv:2212.00221, https://arxiv.org/abs/2212.00221. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00221.ConvexCones

/-!
# Cone–Polyhedron Duality and Minkowski's Theorem

Formalizes Section 5 (*A duality*) of Melvyn B. Nathanson, *"Polytopes, polyhedra, and the Farkas
lemma"* (`arXiv:2212.00221`), including the worked planar cone–polyhedron duality example, the
transpose duality theorem between $P(A) = C(B)$ and $P(B^t) = C(A^t)$ proved via the Farkas lemma,
and Minkowski's theorem that every polyhedral cone is a finitely generated convex cone.

## Main declarations

- `Papers.arxiv_2212_00221.dualityExampleA₁`,
  `Papers.arxiv_2212_00221.dualityExampleB₁`,
  `Papers.arxiv_2212_00221.conicalPolyhedron_dualityExampleB₁_eq_matrixCone_transpose_A₁`,
  `Papers.arxiv_2212_00221.conicalPolyhedron_dualityExampleA₁_eq_matrixCone_transpose_B₁`:
  worked $3 \times 2$ / $2 \times 2$ duality example in $\mathbb{R}^2$ (`\label{Farkas:WAx}`,
  and Figure 1).
- `Papers.arxiv_2212_00221.conicalPolyhedron_transpose_eq_matrixCone_transpose`,
  `Papers.arxiv_2212_00221.conicalPolyhedron_eq_matrixCone_iff_transpose`: if $P(A) = C(B)$,
  then $P(B^t) = C(A^t)$.
- `Papers.arxiv_2212_00221.minkowski_isFinitelyGeneratedCone_of_isPolyhedralCone`,
  `Papers.arxiv_2212_00221.isPolyhedralCone_iff_isFinitelyGeneratedCone`: Minkowski's theorem
  that every polyhedral cone is a finitely generated convex cone and the combined Weyl–Minkowski
  equivalence.

## Source correspondence

- Worked planar cone–polyhedron duality example (`\label{Farkas:WAx}`,
  Figure 1): `main.tex`, lines 704–788.
- Theorem 6:
  `main.tex`, lines 790–850.
- Theorem 7: `main.tex`,
  lines 855–877.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_00221

open Function Matrix Set BigOperators

/-! ### Worked Planar Cone–Polyhedron Duality Example -/

/-- The $3 \times 2$ matrix $A_1 = \begin{pmatrix} -1 & 0 \\ 0 & -1 \\ -1 & 1 \end{pmatrix}$ in
the planar cone–polyhedron duality example. -/
def dualityExampleA₁ : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![-1, 0], ![0, -1], ![-1, 1]]

/-- Definitional unfolding of `dualityExampleA₁`. -/
lemma dualityExampleA₁_def :
    dualityExampleA₁ = Matrix.of ![![-1, 0], ![0, -1], ![-1, 1]] :=
  id rfl

@[simp, grind =]
lemma dualityExampleA₁_apply (i : Fin 3) (j : Fin 2) :
    dualityExampleA₁ i j = (![![-1, 0], ![0, -1], ![-1, 1]] : Fin 3 → Fin 2 → ℝ) i j :=
  id rfl

/-- The $2 \times 2$ matrix $B_1 = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ dual to
`dualityExampleA₁`. -/
def dualityExampleB₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![1, 1]]

/-- Definitional unfolding of `dualityExampleB₁`. -/
lemma dualityExampleB₁_def :
    dualityExampleB₁ = Matrix.of ![![1, 0], ![1, 1]] :=
  id rfl

@[simp, grind =]
lemma dualityExampleB₁_apply (i j : Fin 2) :
    dualityExampleB₁ i j = (![![1, 0], ![1, 1]] : Fin 2 → Fin 2 → ℝ) i j :=
  id rfl

/-- Explicit coordinate description of the polyhedral cone
$P(A_1) = \{\mathbf{x} \in \mathbb{R}^2 : 0 \le x_2 \le x_1\}$. -/
theorem conicalPolyhedron_dualityExampleA₁ :
    conicalPolyhedron dualityExampleA₁ = {x : Fin 2 → ℝ | 0 ≤ x 1 ∧ x 1 ≤ x 0} := by
  ext x
  rw [mem_conicalPolyhedron_iff, Pi.le_def, mem_ofPred_eq]
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    simp only [Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_two, dualityExampleA₁,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h₀ h₁ h₂
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx₁, hx₁₀⟩ i
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, dualityExampleA₁] <;>
      linarith

/-- Explicit coordinate description of the finitely generated convex cone
$C(A_1^t) = \{\mathbf{x} \in \mathbb{R}^2 : x_1 \le 0 \text{ and } x_2 \le -x_1\}$. -/
theorem matrixCone_transpose_dualityExampleA₁ :
    matrixCone dualityExampleA₁ᵀ = {x : Fin 2 → ℝ | x 0 ≤ 0 ∧ x 1 ≤ -x 0} := by
  ext x
  rw [mem_matrixCone_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy₀ : 0 ≤ y 0 := hy 0
    have hy₁ : 0 ≤ y 1 := hy 1
    have hy₂ : 0 ≤ y 2 := hy 2
    simp only [mem_ofPred_eq, mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, transpose_apply,
      dualityExampleA₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx₀, hx₁⟩
    refine ⟨![0, -x 0 - x 1, -x 0], ?_, ?_⟩
    · intro j
      fin_cases j <;> simp <;> linarith
    · ext i
      fin_cases i <;>
        simp [mulVec, dotProduct, Fin.sum_univ_three, dualityExampleA₁]

/-- Explicit coordinate description of the polyhedral cone
$P(B_1) = \{\mathbf{x} \in \mathbb{R}^2 : x_1 \le 0 \text{ and } x_1 + x_2 \le 0\}$. -/
theorem conicalPolyhedron_dualityExampleB₁ :
    conicalPolyhedron dualityExampleB₁ = {x : Fin 2 → ℝ | x 0 ≤ 0 ∧ x 0 + x 1 ≤ 0} := by
  ext x
  rw [mem_conicalPolyhedron_iff, Pi.le_def, mem_ofPred_eq]
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    simp only [Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_two, dualityExampleB₁,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h₀ h₁
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₀, h₁⟩ i
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, dualityExampleB₁] <;>
      linarith

/-- Worked duality identity $P(B_1) = C(A_1^t)$ in $\mathbb{R}^2$. -/
theorem conicalPolyhedron_dualityExampleB₁_eq_matrixCone_transpose_A₁ :
    conicalPolyhedron dualityExampleB₁ = matrixCone dualityExampleA₁ᵀ := by
  rw [conicalPolyhedron_dualityExampleB₁, matrixCone_transpose_dualityExampleA₁]
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨h₀, h₁⟩
    exact ⟨h₀, by linarith⟩
  · rintro ⟨h₀, h₁⟩
    exact ⟨h₀, by linarith⟩

/-- Explicit coordinate description of the finitely generated convex cone
$C(B_1^t) = \{\mathbf{x} \in \mathbb{R}^2 : 0 \le x_2 \le x_1\}$. -/
theorem matrixCone_transpose_dualityExampleB₁ :
    matrixCone dualityExampleB₁ᵀ = {x : Fin 2 → ℝ | 0 ≤ x 1 ∧ x 1 ≤ x 0} := by
  ext x
  rw [mem_matrixCone_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy₀ : 0 ≤ y 0 := hy 0
    have hy₁ : 0 ≤ y 1 := hy 1
    simp only [mem_ofPred_eq, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, transpose_apply,
      dualityExampleB₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx₁, hx₁₀⟩
    refine ⟨![x 0 - x 1, x 1], ?_, ?_⟩
    · intro j
      fin_cases j <;> simp <;> linarith
    · ext i
      fin_cases i <;>
        simp [mulVec, dotProduct, Fin.sum_univ_two, dualityExampleB₁]

/-- Worked duality identity $P(A_1) = C(B_1^t)$ in $\mathbb{R}^2$ (providing a concrete
non-degenerate witness for the hypothesis of transpose cone–polyhedron duality). -/
theorem conicalPolyhedron_dualityExampleA₁_eq_matrixCone_transpose_B₁ :
    conicalPolyhedron dualityExampleA₁ = matrixCone dualityExampleB₁ᵀ := by
  rw [conicalPolyhedron_dualityExampleA₁, matrixCone_transpose_dualityExampleB₁]

/-! ### Theorem 6: Transpose Cone–Polyhedron Duality -/

private lemma isNonposMatrix_mul_of_conicalPolyhedron_eq_matrixCone {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    (hAB : conicalPolyhedron A = matrixCone B) :
    IsNonposMatrix (A * B) := by
  rw [isNonposMatrix_iff]
  intro i j
  have hcol_mem : B *ᵥ Pi.single j (1 : ℝ) ∈ matrixCone B :=
    mem_matrixCone_iff.mpr ⟨Pi.single j 1, fun k ↦ by by_cases hkj : k = j <;> simp [hkj], rfl⟩
  rw [← hAB, mem_conicalPolyhedron_iff] at hcol_mem
  have hij : (A *ᵥ (B *ᵥ Pi.single j (1 : ℝ))) i ≤ 0 := hcol_mem i
  have hmul : (A *ᵥ (B *ᵥ Pi.single j (1 : ℝ))) i = (A * B) i j := by
    rw [mulVec_mulVec]
    simp [mulVec, dotProduct, Pi.single_apply]
  rwa [← hmul]

/-- **Cone–polyhedron transpose duality**: for an $m \times n$ matrix $A$ and an $n \times p$
matrix $B$, if $P(A) = C(B)$, then $P(B^t) = C(A^t)$. -/
theorem conicalPolyhedron_transpose_eq_matrixCone_transpose {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    (hAB : conicalPolyhedron A = matrixCone B) :
    conicalPolyhedron Bᵀ = matrixCone Aᵀ := by
  apply Subset.antisymm
  · intro x hx
    rw [mem_conicalPolyhedron_iff] at hx
    rw [mem_matrixCone_iff]
    by_contra hnot
    have hsep : ∃ v : Fin n → ℝ, v ᵥ* Aᵀ ≤ 0 ∧ 0 < v ⬝ᵥ x := by
      rcases farkas_lemma Aᵀ x with ⟨ha, _⟩ | ⟨hb, _⟩
      · exact (hnot ha).elim
      · exact hb
    obtain ⟨v, hvA, hvx⟩ := hsep
    have hv_in : v ∈ conicalPolyhedron A := by
      rw [mem_conicalPolyhedron_iff]
      intro i
      have hi : (v ᵥ* Aᵀ) i ≤ 0 := hvA i
      simpa [vecMul, mulVec, dotProduct, mul_comm] using hi
    rw [hAB, mem_matrixCone_iff] at hv_in
    obtain ⟨y, hy, rfl⟩ := hv_in
    have hdot_eq : (B *ᵥ y) ⬝ᵥ x = (Bᵀ *ᵥ x) ⬝ᵥ y := by
      rw [dotProduct_comm (B *ᵥ y) x, dotProduct_mulVec, ← mulVec_transpose]
    have hle : (Bᵀ *ᵥ x) ⬝ᵥ y ≤ 0 := dotProduct_nonpos_of_nonpos_of_nonneg hx hy
    linarith
  · intro x hx
    rcases mem_matrixCone_iff.mp hx with ⟨y, hy, rfl⟩
    rw [mem_conicalPolyhedron_iff, mulVec_mulVec]
    have hnonpos : IsNonposMatrix (Bᵀ * Aᵀ) := by
      rw [← transpose_mul]
      exact (isNonposMatrix_mul_of_conicalPolyhedron_eq_matrixCone hAB).transpose
    exact mulVec_nonpos_of_isNonposMatrix_of_nonneg hnonpos hy

/-- Symmetric equivalence form of transpose cone–polyhedron duality: $P(A) = C(B)$ holds if and
only if $P(B^t) = C(A^t)$. -/
theorem conicalPolyhedron_eq_matrixCone_iff_transpose {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    conicalPolyhedron A = matrixCone B ↔ conicalPolyhedron Bᵀ = matrixCone Aᵀ :=
  ⟨conicalPolyhedron_transpose_eq_matrixCone_transpose, fun h ↦ by
    simpa [transpose_transpose] using conicalPolyhedron_transpose_eq_matrixCone_transpose h⟩

/-! ### Theorem 7: Minkowski's Theorem -/

/-- **Minkowski's theorem**: every polyhedral cone in $\mathbb{R}^n$ is a finitely generated
convex cone. -/
theorem minkowski_isFinitelyGeneratedCone_of_isPolyhedralCone {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsPolyhedralCone P) : IsConvexCone P ∧ IsFinitelyGeneratedCone P := by
  refine ⟨hP.isConvexCone, ?_⟩
  obtain ⟨m, _, A, rfl⟩ := exists_pos_conicalPolyhedron_of_isPolyhedralCone hP
  have hpolyAt : IsPolyhedralCone (matrixCone Aᵀ) :=
    weyl_isPolyhedralCone_of_isFinitelyGeneratedCone (isFinitelyGeneratedCone_matrixCone Aᵀ)
  obtain ⟨p, _, M, hAt⟩ := exists_pos_conicalPolyhedron_of_isPolyhedralCone hpolyAt
  let B : Matrix (Fin n) (Fin p) ℝ := Mᵀ
  have hBt : conicalPolyhedron Bᵀ = matrixCone Aᵀ := by
    simpa [B, transpose_transpose] using hAt.symm
  have hPA : conicalPolyhedron A = matrixCone B := by
    simpa [transpose_transpose] using conicalPolyhedron_transpose_eq_matrixCone_transpose hBt
  rw [hPA]
  exact isFinitelyGeneratedCone_matrixCone B

/-- Direct projection of Minkowski's theorem: every polyhedral cone in $\mathbb{R}^n$ is finitely
generated. -/
theorem IsPolyhedralCone.isFinitelyGeneratedCone {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsPolyhedralCone P) : IsFinitelyGeneratedCone P :=
  (minkowski_isFinitelyGeneratedCone_of_isPolyhedralCone hP).2

/-- **Weyl–Minkowski equivalence for cones**: a subset $C \subseteq \mathbb{R}^n$ is a polyhedral
cone if and only if it is a finitely generated cone. -/
theorem isPolyhedralCone_iff_isFinitelyGeneratedCone {n : ℕ} {C : Set (Fin n → ℝ)} :
    IsPolyhedralCone C ↔ IsFinitelyGeneratedCone C :=
  ⟨IsPolyhedralCone.isFinitelyGeneratedCone, weyl_isPolyhedralCone_of_isFinitelyGeneratedCone⟩

end Papers.arxiv_2212_00221
