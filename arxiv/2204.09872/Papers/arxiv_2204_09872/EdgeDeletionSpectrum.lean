module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakshith B. R., B. J. Manjunatha,
   "Reciprocal distance energy of complete multipartite graphs", arXiv:2204.09872 (v1),
   https://arxiv.org/abs/2204.09872v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedSpectrum.Equitable
public import Papers.arxiv_2204_09872.PartitionedEnergy

/-!
# Edge-Deletion Spectrum of Complete Bipartite Graphs and Nonnegative Monotonicity

Formalization under standard Lean axioms of the spectral radius monotonicity lemma, the
four-block characteristic polynomial factorization, and the edge-deleted bipartite reciprocal
distance spectrum from Section 4 of Rakshith B. R. and B. J. Manjunatha, *Reciprocal distance
energy of complete multipartite graphs*, `arXiv:2204.09872v1`.

## Main declarations

- **Spectral radius monotonicity for entrywise nonnegative symmetric matrices**:
  `maxEigenvalue_mono_of_nonneg`, `eigenvalues₀_zero_mono_of_nonneg`.
- **Four-block matrix $E$ and its characteristic polynomial and spectrum**:
  `edgeDeletedBlockMatrix`, `edgeDeletedBlockMatrix_def`, `isSymm_edgeDeletedBlockMatrix`,
  `isHermitian_edgeDeletedBlockMatrix`, `edgeDeletedBlockPoly`, `edgeDeletedBlockPoly_def`,
  `charpoly_edgeDeletedBlockMatrix`, `roots_charpoly_edgeDeletedBlockMatrix`.
- **Reciprocal distance spectrum of $K_{m,n} \setminus \{e\}$ and discrepancy counterexample**:
  `bipartiteMinusEdgePoly`, `bipartiteMinusEdgePoly_def`,
  `connected_completeBipartiteGraph_deleteEdge`,
  `not_connected_completeBipartiteGraph_deleteEdge_one_two`,
  `charpoly_reciprocalDistanceMatrix_completeBipartite_deleteEdge`,
  `roots_charpoly_reciprocalDistanceMatrix_completeBipartite_deleteEdge`,
  `bipartiteMinusEdgePrintedPoly`, `bipartiteMinusEdgePrintedPoly_def`,
  `bipartiteMinusEdgePrintedPoly_counterexample_two_two`.

## Source correspondence

- Lemma 4.1 (lines 350–352): `maxEigenvalue_mono_of_nonneg`, `eigenvalues₀_zero_mono_of_nonneg`.
- Lemma 4.2 (lines 360–373): `edgeDeletedBlockMatrix`, `edgeDeletedBlockPoly`,
  `charpoly_edgeDeletedBlockMatrix`, `roots_charpoly_edgeDeletedBlockMatrix`.
- Lemma 4.3 (lines 374–388): `bipartiteMinusEdgePoly`,
  `connected_completeBipartiteGraph_deleteEdge`,
  `charpoly_reciprocalDistanceMatrix_completeBipartite_deleteEdge`,
  `roots_charpoly_reciprocalDistanceMatrix_completeBipartite_deleteEdge`.

## Formalization Notes

In the bipartite edge-deleted spectrum lemma (Lemma 4.3, `arXiv:2204.09872v1`, p. 8, line 377),
the quadratic coefficient of the quartic factor for $K_{m,n} \setminus \{e\}$ is printed as
$((-108 n - 108) m - 108 q + 344)$, where the proof on line 388 sets $p = m - 1$ and $q = n - 1$.
Substituting $a = 1 / 3$, $b = 1 / 2$, $c = 1$, $p = m - 1$, and $q = n - 1$ into Lemma 4.2
and multiplying by $144$ yields
$144 (-\frac{3}{4} p q - \frac{3}{2} p - \frac{3}{2} q + \frac{5}{36}) =
(-108 n - 108) m - 108 n + 344$. Under the printed formula with $q = n - 1$,
`bipartiteMinusEdgePrintedPoly_counterexample_two_two` exhibits the connected graph
$G = K_{2,2} \setminus \{e\}$ ($m = n = 2$, $p = q = 1$) for which the printed polynomial does not
match the characteristic roots of $RD(G)$, while `bipartiteMinusEdgePoly` records the repaired
quartic with $-108 n + 344$.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2204_09872

/-! ### 1. Spectral Radius Monotonicity for Entrywise Nonnegative Symmetric Matrices -/

section NonnegMonotonicity

/-- For real symmetric matrices $A, B$ on a finite index type satisfying $0 \le A_{ij} \le B_{ij}$
for all $i, j$, their largest eigenvalues satisfy $\lambda_{\max}(A) \le \lambda_{\max}(B)$. -/
theorem maxEigenvalue_mono_of_nonneg {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hA0 : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    hA.maxEigenvalue ≤ hB.maxEigenvalue := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Matrix.IsSymm.maxEigenvalue_def, Matrix.IsSymm.maxEigenvalue_def,
      Set.range_eq_empty, Set.range_eq_empty]
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
    let w : ι → ℝ := fun i ↦ |v i|
    have hw1 : dotProduct w w = 1 := by
      calc dotProduct w w = ∑ i : ι, |v i| * |v i| := rfl
        _ = ∑ i : ι, v i * v i := Finset.sum_congr rfl fun i _ ↦ abs_mul_abs_self (v i)
        _ = 1 := hv1
    have hAv : hA.maxEigenvalue = dotProduct v (A *ᵥ v) := by
      rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hquad_le : dotProduct v (A *ᵥ v) ≤ dotProduct w (B *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : v i * (A i j * v j) ≤ A i j * (|v i| * |v j|) := by
        calc v i * (A i j * v j) = A i j * (v i * v j) := by ring
          _ ≤ A i j * |v i * v j| := mul_le_mul_of_nonneg_left (le_abs_self _) (hA0 i j)
          _ = A i j * (|v i| * |v j|) := by rw [abs_mul]
      have h2 : A i j * (|v i| * |v j|) ≤ w i * (B i j * w j) := by
        calc A i j * (|v i| * |v j|) ≤ B i j * (|v i| * |v j|) :=
              mul_le_mul_of_nonneg_right (hAB i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = w i * (B i j * w j) := by dsimp [w]; ring
      exact h1.trans h2
    have hBw : dotProduct w (B *ᵥ w) ≤ hB.maxEigenvalue := by
      simpa [hw1] using hB.dotProduct_mulVec_le_maxEigenvalue_mul w
    exact hAv.trans_le (hquad_le.trans hBw)

/-- Sorted-eigenvalue form of entrywise nonnegative spectral monotonicity on `Fin n` ($1 \le n$):
if $0 \le A_{ij} \le B_{ij}$ for all $i, j$, then $\lambda_0(A) \le \lambda_0(B)$. -/
theorem eigenvalues₀_zero_mono_of_nonneg {n : ℕ} (hn : 1 ≤ n)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hA0 : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤
      (Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← hA.maxEigenvalue_eq_eigenvalues₀_zero, ← hB.maxEigenvalue_eq_eigenvalues₀_zero]
  exact maxEigenvalue_mono_of_nonneg hA hB hA0 hAB

end NonnegMonotonicity

/-! ### 2. The Four-Block Matrix $E$ and Its Characteristic Polynomial and Spectrum -/

section FourBlockMatrix

/-- The symmetric four-block real matrix $E$ of order $2 + p + q$ indexed by
$(\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,p) \oplus \mathrm{Fin}\,q$, with top-left $2 \times 2$
off-diagonal entry $a$, intra-block off-diagonal entry $b$ on $\mathrm{Fin}\,p$ and
$\mathrm{Fin}\,q$, cross-block entry $c$ between $\mathrm{Fin}\,p$ and $\mathrm{Fin}\,q$, and
mixed endpoint couplings $(b, c)$ and $(c, b)$ from the two vertices in $\mathrm{Fin}\,2$. -/
@[nolint defsWithUnderscore]
def edgeDeletedBlockMatrix (a b c : ℝ) (p q : ℕ) :
    Matrix ((Fin 2 ⊕ Fin p) ⊕ Fin q) ((Fin 2 ⊕ Fin p) ⊕ Fin q) ℝ :=
  Matrix.of fun u v ↦
    match u, v with
    | Sum.inl (Sum.inl i), Sum.inl (Sum.inl j) => if i = j then 0 else a
    | Sum.inl (Sum.inl i), Sum.inl (Sum.inr _) => if i = 0 then b else c
    | Sum.inl (Sum.inl i), Sum.inr _ => if i = 0 then c else b
    | Sum.inl (Sum.inr _), Sum.inl (Sum.inl j) => if j = 0 then b else c
    | Sum.inl (Sum.inr i), Sum.inl (Sum.inr j) => if i = j then 0 else b
    | Sum.inl (Sum.inr _), Sum.inr _ => c
    | Sum.inr _, Sum.inl (Sum.inl j) => if j = 0 then c else b
    | Sum.inr _, Sum.inl (Sum.inr _) => c
    | Sum.inr i, Sum.inr j => if i = j then 0 else b

/-- Definitional expansion of `edgeDeletedBlockMatrix`. -/
theorem edgeDeletedBlockMatrix_def (a b c : ℝ) (p q : ℕ) :
    edgeDeletedBlockMatrix a b c p q =
      Matrix.of fun u v ↦
        match u, v with
        | Sum.inl (Sum.inl i), Sum.inl (Sum.inl j) => if i = j then 0 else a
        | Sum.inl (Sum.inl i), Sum.inl (Sum.inr _) => if i = 0 then b else c
        | Sum.inl (Sum.inl i), Sum.inr _ => if i = 0 then c else b
        | Sum.inl (Sum.inr _), Sum.inl (Sum.inl j) => if j = 0 then b else c
        | Sum.inl (Sum.inr i), Sum.inl (Sum.inr j) => if i = j then 0 else b
        | Sum.inl (Sum.inr _), Sum.inr _ => c
        | Sum.inr _, Sum.inl (Sum.inl j) => if j = 0 then c else b
        | Sum.inr _, Sum.inl (Sum.inr _) => c
        | Sum.inr i, Sum.inr j => if i = j then 0 else b :=
  by rfl

@[simp, grind =]
theorem edgeDeletedBlockMatrix_apply_inl_inl (a b c : ℝ) (p q : ℕ) (i j : Fin 2) :
    edgeDeletedBlockMatrix a b c p q (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) =
      if i = j then 0 else a :=
  by rfl

@[simp, grind =]
theorem edgeDeletedBlockMatrix_apply_inl_inr (a b c : ℝ) (p q : ℕ) (i : Fin 2) (j : Fin p) :
    edgeDeletedBlockMatrix a b c p q (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) =
      if i = 0 then b else c :=
  by rfl

@[simp, grind =]
theorem edgeDeletedBlockMatrix_apply_inl_right (a b c : ℝ) (p q : ℕ) (i : Fin 2) (j : Fin q) :
    edgeDeletedBlockMatrix a b c p q (Sum.inl (Sum.inl i)) (Sum.inr j) =
      if i = 0 then c else b :=
  by rfl

@[simp, grind =]
theorem edgeDeletedBlockMatrix_apply_mid_inl (a b c : ℝ) (p q : ℕ) (i : Fin p) (j : Fin 2) :
    edgeDeletedBlockMatrix a b c p q (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j)) =
      if j = 0 then b else c :=
  by rfl

@[simp, grind =]
theorem edgeDeletedBlockMatrix_apply_mid_mid (a b c : ℝ) (p q : ℕ) (i j : Fin p) :
    edgeDeletedBlockMatrix a b c p q (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) =
      if i = j then 0 else b :=
  by rfl

@[simp, grind =]
theorem edgeDeletedBlockMatrix_apply_mid_right (a b c : ℝ) (p q : ℕ) (i : Fin p) (j : Fin q) :
    edgeDeletedBlockMatrix a b c p q (Sum.inl (Sum.inr i)) (Sum.inr j) = c :=
  by rfl

@[simp, grind =]
theorem edgeDeletedBlockMatrix_apply_right_inl (a b c : ℝ) (p q : ℕ) (i : Fin q) (j : Fin 2) :
    edgeDeletedBlockMatrix a b c p q (Sum.inr i) (Sum.inl (Sum.inl j)) =
      if j = 0 then c else b :=
  by rfl

@[simp, grind =]
theorem edgeDeletedBlockMatrix_apply_right_mid (a b c : ℝ) (p q : ℕ) (i : Fin q) (j : Fin p) :
    edgeDeletedBlockMatrix a b c p q (Sum.inr i) (Sum.inl (Sum.inr j)) = c :=
  by rfl

@[simp, grind =]
theorem edgeDeletedBlockMatrix_apply_right_right (a b c : ℝ) (p q : ℕ) (i j : Fin q) :
    edgeDeletedBlockMatrix a b c p q (Sum.inr i) (Sum.inr j) = if i = j then 0 else b :=
  by rfl

/-- `edgeDeletedBlockMatrix a b c p q` is symmetric for all real parameters $a, b, c$. -/
theorem isSymm_edgeDeletedBlockMatrix (a b c : ℝ) (p q : ℕ) :
    (edgeDeletedBlockMatrix a b c p q).IsSymm := by
  ext u v
  rcases u with (i | i) | i <;> rcases v with (j | j) | j <;>
    simp [Matrix.transpose_apply, eq_comm]

/-- `edgeDeletedBlockMatrix a b c p q` is Hermitian for all real parameters $a, b, c$. -/
theorem isHermitian_edgeDeletedBlockMatrix (a b c : ℝ) (p q : ℕ) :
    (edgeDeletedBlockMatrix a b c p q).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_edgeDeletedBlockMatrix a b c p q)

/-- The monic quartic factor of the characteristic polynomial of `edgeDeletedBlockMatrix a b c p q`
corresponding to the $4 \times 4$ equitable quotient matrix. -/
@[nolint defsWithUnderscore]
noncomputable def edgeDeletedBlockPoly (a b c : ℝ) (p q : ℕ) : ℝ[X] :=
  Polynomial.X ^ 4 +
    Polynomial.C (-b * (p : ℝ) - b * (q : ℝ) + 2 * b) * Polynomial.X ^ 3 +
    Polynomial.C (b ^ 2 * (p : ℝ) * (q : ℝ) - c ^ 2 * (p : ℝ) * (q : ℝ) -
      2 * b ^ 2 * (p : ℝ) - 2 * b ^ 2 * (q : ℝ) - c ^ 2 * (p : ℝ) - c ^ 2 * (q : ℝ) -
      a ^ 2 + b ^ 2) * Polynomial.X ^ 2 +
    Polynomial.C (2 * b ^ 3 * (p : ℝ) * (q : ℝ) - 2 * b * c ^ 2 * (p : ℝ) * (q : ℝ) +
      a ^ 2 * b * (p : ℝ) + a ^ 2 * b * (q : ℝ) - 2 * a * b * c * (p : ℝ) -
      2 * a * b * c * (q : ℝ) - b ^ 3 * (p : ℝ) - b ^ 3 * (q : ℝ) -
      b * c ^ 2 * (p : ℝ) - b * c ^ 2 * (q : ℝ) - 2 * a ^ 2 * b) * Polynomial.X +
    Polynomial.C (-a ^ 2 * b ^ 2 * (p : ℝ) * (q : ℝ) +
      a ^ 2 * c ^ 2 * (p : ℝ) * (q : ℝ) + 2 * (p : ℝ) * (q : ℝ) * a * b ^ 2 * c -
      2 * (p : ℝ) * (q : ℝ) * a * c ^ 3 + b ^ 4 * (p : ℝ) * (q : ℝ) -
      2 * (p : ℝ) * (q : ℝ) * b ^ 2 * c ^ 2 + c ^ 4 * (p : ℝ) * (q : ℝ) +
      a ^ 2 * b ^ 2 * (p : ℝ) + (q : ℝ) * a ^ 2 * b ^ 2 -
      2 * a * b ^ 2 * c * (p : ℝ) - 2 * a * b ^ 2 * c * (q : ℝ) - a ^ 2 * b ^ 2)

/-- Definitional expansion of `edgeDeletedBlockPoly`. -/
theorem edgeDeletedBlockPoly_def (a b c : ℝ) (p q : ℕ) :
    edgeDeletedBlockPoly a b c p q =
      Polynomial.X ^ 4 +
        Polynomial.C (-b * (p : ℝ) - b * (q : ℝ) + 2 * b) * Polynomial.X ^ 3 +
        Polynomial.C (b ^ 2 * (p : ℝ) * (q : ℝ) - c ^ 2 * (p : ℝ) * (q : ℝ) -
          2 * b ^ 2 * (p : ℝ) - 2 * b ^ 2 * (q : ℝ) - c ^ 2 * (p : ℝ) - c ^ 2 * (q : ℝ) -
          a ^ 2 + b ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (2 * b ^ 3 * (p : ℝ) * (q : ℝ) - 2 * b * c ^ 2 * (p : ℝ) * (q : ℝ) +
          a ^ 2 * b * (p : ℝ) + a ^ 2 * b * (q : ℝ) - 2 * a * b * c * (p : ℝ) -
          2 * a * b * c * (q : ℝ) - b ^ 3 * (p : ℝ) - b ^ 3 * (q : ℝ) -
          b * c ^ 2 * (p : ℝ) - b * c ^ 2 * (q : ℝ) - 2 * a ^ 2 * b) * Polynomial.X +
        Polynomial.C (-a ^ 2 * b ^ 2 * (p : ℝ) * (q : ℝ) +
          a ^ 2 * c ^ 2 * (p : ℝ) * (q : ℝ) + 2 * (p : ℝ) * (q : ℝ) * a * b ^ 2 * c -
          2 * (p : ℝ) * (q : ℝ) * a * c ^ 3 + b ^ 4 * (p : ℝ) * (q : ℝ) -
          2 * (p : ℝ) * (q : ℝ) * b ^ 2 * c ^ 2 + c ^ 4 * (p : ℝ) * (q : ℝ) +
          a ^ 2 * b ^ 2 * (p : ℝ) + (q : ℝ) * a ^ 2 * b ^ 2 -
          2 * a * b ^ 2 * c * (p : ℝ) - 2 * a * b ^ 2 * c * (q : ℝ) - a ^ 2 * b ^ 2) :=
  by rfl

private def fourBlockSizes (p q : ℕ) : Fin 4 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => p
  | 3 => q

private def edgeDeletedInterWeights (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => a
    | 0, 2 => b
    | 0, 3 => c
    | 1, 0 => a
    | 1, 2 => c
    | 1, 3 => b
    | 2, 0 => b
    | 2, 1 => c
    | 2, 3 => c
    | 3, 0 => c
    | 3, 1 => b
    | 3, 2 => c
    | _, _ => 0

private def edgeDeletedEquivSigma (p q : ℕ) :
    ((Fin 2 ⊕ Fin p) ⊕ Fin q) ≃ Σ i : Fin 4, Fin (fourBlockSizes p q i) where
  toFun
    | Sum.inl (Sum.inl i) => if i = 0 then ⟨0, (0 : Fin 1)⟩ else ⟨1, (0 : Fin 1)⟩
    | Sum.inl (Sum.inr j) => ⟨2, j⟩
    | Sum.inr k => ⟨3, k⟩
  invFun u :=
    match u with
    | ⟨0, _⟩ => Sum.inl (Sum.inl 0)
    | ⟨1, _⟩ => Sum.inl (Sum.inl 1)
    | ⟨2, j⟩ => Sum.inl (Sum.inr j)
    | ⟨3, k⟩ => Sum.inr k
  left_inv u := by
    rcases u with (i | j) | k
    · fin_cases i <;> rfl
    · rfl
    · rfl
  right_inv u := by
    rcases u with ⟨i, x⟩
    fin_cases i
    · fin_cases x; rfl
    · fin_cases x; rfl
    · rfl
    · rfl

private lemma reindex_edgeDeletedBlockMatrix (a b c : ℝ) (p q : ℕ) :
    Matrix.reindex (edgeDeletedEquivSigma p q) (edgeDeletedEquivSigma p q)
        (edgeDeletedBlockMatrix a b c p q) =
      Matrix.blockEquitableMatrix (fourBlockSizes p q) (fun _ ↦ b)
        (edgeDeletedInterWeights a b c) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j
  · fin_cases x; fin_cases y; rfl
  · fin_cases x; fin_cases y; rfl
  · fin_cases x; rfl
  · fin_cases x; rfl
  · fin_cases x; fin_cases y; rfl
  · fin_cases x; fin_cases y; rfl
  · fin_cases x; rfl
  · fin_cases x; rfl
  · fin_cases y; rfl
  · fin_cases y; rfl
  · by_cases hxy : x = y
    · subst hxy
      simp only [Fin.reduceFinMk, Fin.isValue, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.blockEquitableMatrix_apply, ↓reduceIte]
      change (if x = x then 0 else b) = 0
      simp
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.blockEquitableMatrix_apply, Sigma.mk.injEq, heq_eq_eq, true_and, ↓reduceIte]
      change (if x = y then 0 else b) = if x = y then 0 else b
      rfl
  · rfl
  · fin_cases y; rfl
  · fin_cases y; rfl
  · rfl
  · by_cases hxy : x = y
    · subst hxy
      simp only [Fin.reduceFinMk, Fin.isValue, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.blockEquitableMatrix_apply, ↓reduceIte]
      change (if x = x then 0 else b) = 0
      simp
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.blockEquitableMatrix_apply, Sigma.mk.injEq, heq_eq_eq, true_and, ↓reduceIte]
      change (if x = y then 0 else b) = if x = y then 0 else b
      rfl

private lemma charpoly_edgeDeletedQuotient (a b c : ℝ) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (Matrix.blockEquitableQuotient (fourBlockSizes p q) (fun _ ↦ b)
        (edgeDeletedInterWeights a b c)).charpoly =
      edgeDeletedBlockPoly a b c p q := by
  let Q := Matrix.blockEquitableQuotient (fourBlockSizes p q) (fun _ ↦ b)
    (edgeDeletedInterWeights a b c)
  have hQ00 : Q 0 0 = 0 := by simp [Q, fourBlockSizes]
  have hQ01 : Q 0 1 = a := by simp [Q, fourBlockSizes, edgeDeletedInterWeights]
  have hQ02 : Q 0 2 = (p : ℝ) * b := by simp [Q, fourBlockSizes, edgeDeletedInterWeights]
  have hQ03 : Q 0 3 = (q : ℝ) * c := by simp [Q, fourBlockSizes, edgeDeletedInterWeights]
  have hQ10 : Q 1 0 = a := by simp [Q, fourBlockSizes, edgeDeletedInterWeights]
  have hQ11 : Q 1 1 = 0 := by simp [Q, fourBlockSizes]
  have hQ12 : Q 1 2 = (p : ℝ) * c := by simp [Q, fourBlockSizes, edgeDeletedInterWeights]
  have hQ13 : Q 1 3 = (q : ℝ) * b := by simp [Q, fourBlockSizes, edgeDeletedInterWeights]
  have hQ20 : Q 2 0 = b := by simp [Q, fourBlockSizes, edgeDeletedInterWeights]
  have hQ21 : Q 2 1 = c := by simp [Q, fourBlockSizes, edgeDeletedInterWeights]
  have hQ22 : Q 2 2 = ((p : ℝ) - 1) * b := by
    simp [Q, fourBlockSizes, Nat.cast_sub hp]
  have hQ23 : Q 2 3 = (q : ℝ) * c := by simp [Q, fourBlockSizes, edgeDeletedInterWeights]
  have hQ30 : Q 3 0 = c := by simp [Q, fourBlockSizes, edgeDeletedInterWeights]
  have hQ31 : Q 3 1 = b := by simp [Q, fourBlockSizes, edgeDeletedInterWeights]
  have hQ32 : Q 3 2 = (p : ℝ) * c := by simp [Q, fourBlockSizes, edgeDeletedInterWeights]
  have hQ33 : Q 3 3 = ((q : ℝ) - 1) * b := by
    simp [Q, fourBlockSizes, Nat.cast_sub hq]
  change Q.charpoly = edgeDeletedBlockPoly a b c p q
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl,
    Fin.succAbove_zero,
    show (1 : Fin 4).succAbove 0 = 0 from rfl,
    show (1 : Fin 4).succAbove 1 = 2 from rfl,
    show (1 : Fin 4).succAbove 2 = 3 from rfl,
    show (2 : Fin 4).succAbove 0 = 0 from rfl,
    show (2 : Fin 4).succAbove 1 = 1 from rfl,
    show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 0 = 0 from rfl,
    show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl,
    Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 4) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 4) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 4) ≠ 3),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 4) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 4) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 4) ≠ 3),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 4) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 4) ≠ 3),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (3 : Fin 4) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (3 : Fin 4) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (3 : Fin 4) ≠ 2),
    hQ00, hQ01, hQ02, hQ03, hQ10, hQ11, hQ12, hQ13,
    hQ20, hQ21, hQ22, hQ23, hQ30, hQ31, hQ32, hQ33,
    edgeDeletedBlockPoly_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl,
    map_zero, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one]
  ring

/-- **Characteristic polynomial of the four-block matrix $E$**: for $1 \le p$ and $1 \le q$,
`edgeDeletedBlockMatrix a b c p q` has characteristic polynomial
$(X + C b)^{p + q - 2} \cdot \mathrm{edgeDeletedBlockPoly}(a, b, c, p, q)$. -/
theorem charpoly_edgeDeletedBlockMatrix (a b c : ℝ) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (edgeDeletedBlockMatrix a b c p q).charpoly =
      (Polynomial.X + Polynomial.C b) ^ (p + q - 2) * edgeDeletedBlockPoly a b c p q := by
  have hsz : ∀ i : Fin 4, 1 ≤ fourBlockSizes p q i := fun i ↦ by
    fin_cases i <;> simp [fourBlockSizes, hp, hq]
  rw [← Matrix.charpoly_reindex (edgeDeletedEquivSigma p q), reindex_edgeDeletedBlockMatrix,
    Matrix.charpoly_blockEquitableMatrix _ hsz, charpoly_edgeDeletedQuotient a b c hp hq,
    Fin.prod_univ_four]
  simp only [fourBlockSizes, Nat.sub_self, pow_zero, one_mul, ← pow_add,
    show p - 1 + (q - 1) = p + q - 2 by omega]
  ring

/-- **Spectrum of the four-block matrix $E$**: for $1 \le p$ and $1 \le q$, the root multiset of
`(edgeDeletedBlockMatrix a b c p q).charpoly` consists of $-b$ with multiplicity $p + q - 2$
together with the four real roots of `edgeDeletedBlockPoly a b c p q`. -/
theorem roots_charpoly_edgeDeletedBlockMatrix (a b c : ℝ) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (edgeDeletedBlockMatrix a b c p q).charpoly.roots =
        Multiset.replicate (p + q - 2) (-b) + (edgeDeletedBlockPoly a b c p q).roots ∧
      (edgeDeletedBlockPoly a b c p q).roots.card = 4 := by
  let E := edgeDeletedBlockMatrix a b c p q
  let hH := isHermitian_edgeDeletedBlockMatrix a b c p q
  have hQ_eq := charpoly_edgeDeletedQuotient a b c hp hq
  have hpoly_ne : edgeDeletedBlockPoly a b c p q ≠ 0 := by
    rw [← hQ_eq]
    exact (Matrix.charpoly_monic _).ne_zero
  have hpow_ne : (Polynomial.X + Polynomial.C b) ^ (p + q - 2) ≠ 0 :=
    ((Polynomial.monic_X_add_C b).pow _).ne_zero
  have hroots : E.charpoly.roots =
      Multiset.replicate (p + q - 2) (-b) + (edgeDeletedBlockPoly a b c p q).roots := by
    rw [charpoly_edgeDeletedBlockMatrix a b c hp hq,
      Polynomial.roots_mul (mul_ne_zero hpow_ne hpoly_ne), Polynomial.roots_pow,
      show Polynomial.X + Polynomial.C b = Polynomial.X - Polynomial.C (-b) by simp,
      Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
  have hcard_E : E.charpoly.roots.card = 2 + p + q := by
    rw [hH.roots_charpoly_eq_eigenvalues, Multiset.card_map, Finset.card_val, Finset.card_univ,
      Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  have hcard_eq := congrArg Multiset.card hroots
  rw [hcard_E, Multiset.card_add, Multiset.card_replicate] at hcard_eq
  exact ⟨hroots, by omega⟩

end FourBlockMatrix

/-! ### 3. Reciprocal Distance Spectrum of $K_{m,n} \setminus \{e\}$ and Source Discrepancy -/

section BipartiteMinusEdgeSpectrum

/-- The quartic polynomial whose four real roots give the nontrivial reciprocal distance
eigenvalues of $K_{m,n} \setminus \{e\}$ ($m, n \ge 2$). -/
@[nolint defsWithUnderscore]
noncomputable def bipartiteMinusEdgePoly (m n : ℕ) : ℝ[X] :=
  Polynomial.C 144 * Polynomial.X ^ 4 +
    Polynomial.C (-72 * (m : ℝ) - 72 * (n : ℝ) + 288) * Polynomial.X ^ 3 +
    Polynomial.C ((-108 * (n : ℝ) - 108) * (m : ℝ) - 108 * (n : ℝ) + 344) * Polynomial.X ^ 2 +
    Polynomial.C ((-108 * (n : ℝ) - 22) * (m : ℝ) - 22 * (n : ℝ) + 136) * Polynomial.X +
    Polynomial.C ((21 * (n : ℝ) - 41) * (m : ℝ) - 41 * (n : ℝ) + 57)

/-- Definitional expansion of `bipartiteMinusEdgePoly`. -/
theorem bipartiteMinusEdgePoly_def (m n : ℕ) :
    bipartiteMinusEdgePoly m n =
      Polynomial.C 144 * Polynomial.X ^ 4 +
        Polynomial.C (-72 * (m : ℝ) - 72 * (n : ℝ) + 288) * Polynomial.X ^ 3 +
        Polynomial.C ((-108 * (n : ℝ) - 108) * (m : ℝ) - 108 * (n : ℝ) + 344) *
          Polynomial.X ^ 2 +
        Polynomial.C ((-108 * (n : ℝ) - 22) * (m : ℝ) - 22 * (n : ℝ) + 136) * Polynomial.X +
        Polynomial.C ((21 * (n : ℝ) - 41) * (m : ℝ) - 41 * (n : ℝ) + 57) :=
  by rfl

private lemma quartic_eq_of_coeffs {a₄ a₃ a₂ a₁ a₀ b₄ b₃ b₂ b₁ b₀ : ℝ}
    (h₄ : a₄ = b₄) (h₃ : a₃ = b₃) (h₂ : a₂ = b₂) (h₁ : a₁ = b₁) (h₀ : a₀ = b₀) :
    Polynomial.C a₄ * Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 +
        Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀ =
      Polynomial.C b₄ * Polynomial.X ^ 4 + Polynomial.C b₃ * Polynomial.X ^ 3 +
        Polynomial.C b₂ * Polynomial.X ^ 2 + Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := by
  rw [h₄, h₃, h₂, h₁, h₀]

private lemma edgeDeletedBlockPoly_bipartite_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    edgeDeletedBlockPoly (1 / 3) (1 / 2) 1 (m - 1) (n - 1) =
      Polynomial.C (1 / 144 : ℝ) * bipartiteMinusEdgePoly m n := by
  have hm' : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have hn' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [edgeDeletedBlockPoly_def, bipartiteMinusEdgePoly_def, hm', hn']
  have hlhs :
      Polynomial.X ^ 4 = Polynomial.C (1 : ℝ) * Polynomial.X ^ 4 := by simp
  have hrhs :
      Polynomial.C (1 / 144 : ℝ) *
        (Polynomial.C 144 * Polynomial.X ^ 4 +
          Polynomial.C (-72 * (m : ℝ) - 72 * (n : ℝ) + 288) * Polynomial.X ^ 3 +
          Polynomial.C ((-108 * (n : ℝ) - 108) * (m : ℝ) - 108 * (n : ℝ) + 344) *
            Polynomial.X ^ 2 +
          Polynomial.C ((-108 * (n : ℝ) - 22) * (m : ℝ) - 22 * (n : ℝ) + 136) * Polynomial.X +
          Polynomial.C ((21 * (n : ℝ) - 41) * (m : ℝ) - 41 * (n : ℝ) + 57)) =
      Polynomial.C ((1 / 144 : ℝ) * 144) * Polynomial.X ^ 4 +
        Polynomial.C ((1 / 144 : ℝ) * (-72 * (m : ℝ) - 72 * (n : ℝ) + 288)) * Polynomial.X ^ 3 +
        Polynomial.C ((1 / 144 : ℝ) *
          ((-108 * (n : ℝ) - 108) * (m : ℝ) - 108 * (n : ℝ) + 344)) * Polynomial.X ^ 2 +
        Polynomial.C ((1 / 144 : ℝ) *
          ((-108 * (n : ℝ) - 22) * (m : ℝ) - 22 * (n : ℝ) + 136)) * Polynomial.X +
        Polynomial.C ((1 / 144 : ℝ) *
          ((21 * (n : ℝ) - 41) * (m : ℝ) - 41 * (n : ℝ) + 57)) := by
    simp only [mul_add, ← mul_assoc, ← Polynomial.C_mul]
  rw [hrhs]
  conv_lhs => rw [hlhs]
  exact quartic_eq_of_coeffs (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma exists_endpoints_of_mem_completeBipartite_edgeSet {m n : ℕ}
    {e : Sym2 (Fin m ⊕ Fin n)}
    (he : e ∈ (completeBipartiteGraph (Fin m) (Fin n)).edgeSet) :
    ∃ (i₀ : Fin m) (j₀ : Fin n), e = s(Sum.inl i₀, Sum.inr j₀) := by
  induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.mem_edgeSet] at he
  rcases u with i₀ | j₀ <;> rcases v with i₁ | j₁
  · simp at he
  · exact ⟨i₀, j₁, rfl⟩
  · exact ⟨i₁, j₀, Sym2.eq_swap⟩
  · simp at he

/-- Graph isomorphism moving an arbitrary deleted edge `s(Sum.inl i₀, Sum.inr j₀)` of
$K_{m,n}$ to the canonical edge `s(Sum.inl ⟨0, hm⟩, Sum.inr ⟨0, hn⟩)`. -/
private def completeBipartiteDeleteEdgeIsoZero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (i₀ : Fin m) (j₀ : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).deleteEdges
        {s(Sum.inl i₀, Sum.inr j₀)} ≃g
      (completeBipartiteGraph (Fin m) (Fin n)).deleteEdges
        {s(Sum.inl ⟨0, hm⟩, Sum.inr ⟨0, hn⟩)} where
  toEquiv := Equiv.sumCongr (Equiv.swap ⟨0, hm⟩ i₀) (Equiv.swap ⟨0, hn⟩ j₀)
  map_rel_iff' {u v} := by
    simp only [Equiv.sumCongr_apply, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    rcases u with i | j <;> rcases v with i' | j'
    · simp
    · simp only [Sum.map_inl, Sum.map_inr, completeBipartiteGraph_adj, Sum.isLeft_inl,
        Sum.isRight_inr, and_self, true_or, true_and, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq]
      have h1 : (Equiv.swap ⟨0, hm⟩ i₀ i = ⟨0, hm⟩) ↔ i = i₀ := by
        rw [Equiv.swap_apply_eq_iff]; rfl
      have h2 : (Equiv.swap ⟨0, hn⟩ j₀ j' = ⟨0, hn⟩) ↔ j' = j₀ := by
        rw [Equiv.swap_apply_eq_iff]; rfl
      simp only [h1, h2, or_false]
    · simp only [Sum.map_inr, Sum.map_inl, completeBipartiteGraph_adj, Sum.isRight_inr,
        Sum.isLeft_inl, and_self, or_true, true_and, Sym2.eq_iff, Sum.inr.injEq, Sum.inl.injEq,
        reduceCtorEq]
      have h1 : (Equiv.swap ⟨0, hn⟩ j₀ j = ⟨0, hn⟩) ↔ j = j₀ := by
        rw [Equiv.swap_apply_eq_iff]; rfl
      have h2 : (Equiv.swap ⟨0, hm⟩ i₀ i' = ⟨0, hm⟩) ↔ i' = i₀ := by
        rw [Equiv.swap_apply_eq_iff]; rfl
      simp only [h1, h2, false_or]
    · simp

private lemma connected_and_dist_completeBipartite_deleteEdge_zero {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    let G := (completeBipartiteGraph (Fin m) (Fin n)).deleteEdges
      {s(Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩)}
    G.Connected ∧
      (∀ i i' : Fin m, i ≠ i' → G.dist (Sum.inl i) (Sum.inl i') = 2) ∧
      (∀ j j' : Fin n, j ≠ j' → G.dist (Sum.inr j) (Sum.inr j') = 2) ∧
      (∀ (i : Fin m) (j : Fin n),
        G.dist (Sum.inl i) (Sum.inr j) = if i.1 = 0 ∧ j.1 = 0 then 3 else 1) := by
  intro G
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, hm⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, hn⟩
  have hadj_iff : ∀ (i : Fin m) (j : Fin n),
      G.Adj (Sum.inl i) (Sum.inr j) ↔ ¬(i.1 = 0 ∧ j.1 = 0) := fun i j ↦ by
    simp [G, Fin.ext_iff]
  have hwalk_ii : ∀ i i' : Fin m, G.Reachable (Sum.inl i) (Sum.inl i') ∧
      (i ≠ i' → G.dist (Sum.inl i) (Sum.inl i') = 2) := fun i i' ↦ by
    have h1 : G.Adj (Sum.inl i) (Sum.inr j₁) := (hadj_iff i j₁).mpr (by simp [j₁])
    have h2 : G.Adj (Sum.inr j₁) (Sum.inl i') := ((hadj_iff i' j₁).mpr (by simp [j₁])).symm
    refine ⟨h1.reachable.trans h2.reachable, fun hne ↦ ?_⟩
    have hnadj : ¬G.Adj (Sum.inl i) (Sum.inl i') := by simp [G]
    have hpos : 0 < G.dist (Sum.inl i) (Sum.inl i') :=
      (h1.reachable.trans h2.reachable).pos_dist_of_ne (Sum.inl_injective.ne hne)
    have hne1 : G.dist (Sum.inl i) (Sum.inl i') ≠ 1 :=
      fun h ↦ hnadj (SimpleGraph.dist_eq_one_iff_adj.mp h)
    have hle2 : G.dist (Sum.inl i) (Sum.inl i') ≤ 2 :=
      SimpleGraph.dist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))
    omega
  have hwalk_jj : ∀ j j' : Fin n, G.Reachable (Sum.inr j) (Sum.inr j') ∧
      (j ≠ j' → G.dist (Sum.inr j) (Sum.inr j') = 2) := fun j j' ↦ by
    have h1 : G.Adj (Sum.inr j) (Sum.inl i₁) := ((hadj_iff i₁ j).mpr (by simp [i₁])).symm
    have h2 : G.Adj (Sum.inl i₁) (Sum.inr j') := (hadj_iff i₁ j').mpr (by simp [i₁])
    refine ⟨h1.reachable.trans h2.reachable, fun hne ↦ ?_⟩
    have hnadj : ¬G.Adj (Sum.inr j) (Sum.inr j') := by simp [G]
    have hpos : 0 < G.dist (Sum.inr j) (Sum.inr j') :=
      (h1.reachable.trans h2.reachable).pos_dist_of_ne (Sum.inr_injective.ne hne)
    have hne1 : G.dist (Sum.inr j) (Sum.inr j') ≠ 1 :=
      fun h ↦ hnadj (SimpleGraph.dist_eq_one_iff_adj.mp h)
    have hle2 : G.dist (Sum.inr j) (Sum.inr j') ≤ 2 :=
      SimpleGraph.dist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))
    omega
  have hwalk_00 : G.Reachable (Sum.inl i₀) (Sum.inr j₀) ∧
      G.dist (Sum.inl i₀) (Sum.inr j₀) = 3 := by
    have h1 : G.Adj (Sum.inl i₀) (Sum.inr j₁) := (hadj_iff i₀ j₁).mpr (by simp [j₁])
    have h2 : G.Adj (Sum.inr j₁) (Sum.inl i₁) := ((hadj_iff i₁ j₁).mpr (by simp [i₁])).symm
    have h3 : G.Adj (Sum.inl i₁) (Sum.inr j₀) := (hadj_iff i₁ j₀).mpr (by simp [i₁])
    have hr : G.Reachable (Sum.inl i₀) (Sum.inr j₀) :=
      h1.reachable.trans (h2.reachable.trans h3.reachable)
    refine ⟨hr, ?_⟩
    have hle3 : G.dist (Sum.inl i₀) (Sum.inr j₀) ≤ 3 :=
      SimpleGraph.dist_le
        (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 .nil)))
    have hpos : 0 < G.dist (Sum.inl i₀) (Sum.inr j₀) := hr.pos_dist_of_ne (by simp)
    have hne1 : G.dist (Sum.inl i₀) (Sum.inr j₀) ≠ 1 := fun hd1 ↦
      ((hadj_iff i₀ j₀).mp (SimpleGraph.dist_eq_one_iff_adj.mp hd1)) ⟨rfl, rfl⟩
    have hne2 : G.dist (Sum.inl i₀) (Sum.inr j₀) ≠ 2 := by
      intro hd2
      obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      rw [hd2] at hp
      cases p with
      | cons ha p₁ =>
        cases p₁ with
        | nil => simp at hp
        | cons hb p₂ =>
          cases p₂ with
          | nil =>
            rename_i w
            rcases w with iw | jw
            · simp [G] at ha
            · simp [G] at hb
          | cons _ _ => simp at hp
    omega
  have hconn : G.Connected := by
    have : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl i₀⟩
    refine ⟨fun u v ↦ ?_⟩
    rcases u with i | j <;> rcases v with i' | j'
    · exact (hwalk_ii i i').1
    · by_cases h0 : i.1 = 0 ∧ j'.1 = 0
      · have hi : i = i₀ := Fin.ext h0.1
        have hj : j' = j₀ := Fin.ext h0.2
        subst hi; subst hj; exact hwalk_00.1
      · exact ((hadj_iff i j').mpr h0).reachable
    · by_cases h0 : i'.1 = 0 ∧ j.1 = 0
      · have hi : i' = i₀ := Fin.ext h0.1
        have hj : j = j₀ := Fin.ext h0.2
        subst hi; subst hj; exact hwalk_00.1.symm
      · exact ((hadj_iff i' j).mpr h0).symm.reachable
    · exact (hwalk_jj j j').1
  refine ⟨hconn, fun i i' hne ↦ (hwalk_ii i i').2 hne, fun j j' hne ↦ (hwalk_jj j j').2 hne,
    fun i j ↦ ?_⟩
  split_ifs with h0
  · have hi : i = i₀ := Fin.ext h0.1
    have hj : j = j₀ := Fin.ext h0.2
    subst hi; subst hj; exact hwalk_00.2
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr ((hadj_iff i j).mpr h0)

/-- Deleting any edge from $K_{m,n}$ with $m \ge 2$ and $n \ge 2$ yields a connected graph. -/
theorem connected_completeBipartiteGraph_deleteEdge {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e : Sym2 (Fin m ⊕ Fin n)}
    (he : e ∈ (completeBipartiteGraph (Fin m) (Fin n)).edgeSet) :
    ((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges {e}).Connected := by
  obtain ⟨i₀, j₀, rfl⟩ := exists_endpoints_of_mem_completeBipartite_edgeSet he
  exact (connected_and_dist_completeBipartite_deleteEdge_zero hm hn).1.map
    (completeBipartiteDeleteEdgeIsoZero (by omega) (by omega) i₀ j₀).symm.toHom
    (completeBipartiteDeleteEdgeIsoZero (by omega) (by omega) i₀ j₀).symm.surjective

/-- Sharpness of the hypothesis $m, n \ge 2$: deleting an edge from $K_{1,2}$ disconnects the
graph by isolating the endpoint in $\mathrm{Fin}\,2$. -/
theorem not_connected_completeBipartiteGraph_deleteEdge_one_two :
    ¬ ((completeBipartiteGraph (Fin 1) (Fin 2)).deleteEdges
      {s(Sum.inl 0, Sum.inr 0)}).Connected := by
  intro hconn
  obtain ⟨p⟩ := hconn (Sum.inr 0) (Sum.inl 0)
  cases p with
  | cons ha _ =>
    rename_i w _
    rcases w with i | j
    · fin_cases i
      simp at ha
    · simp at ha

private def bipartiteDeleteEquivFourBlock {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((Fin 2 ⊕ Fin (m - 1)) ⊕ Fin (n - 1)) ≃ (Fin m ⊕ Fin n) where
  toFun
    | Sum.inl (Sum.inl i) => if i = 0 then Sum.inl ⟨0, hm⟩ else Sum.inr ⟨0, hn⟩
    | Sum.inl (Sum.inr k) => Sum.inl ⟨k.1 + 1, by omega⟩
    | Sum.inr l => Sum.inr ⟨l.1 + 1, by omega⟩
  invFun
    | Sum.inl i =>
        if hi : i.1 = 0 then Sum.inl (Sum.inl 0)
        else Sum.inl (Sum.inr ⟨i.1 - 1, by omega⟩)
    | Sum.inr j =>
        if hj : j.1 = 0 then Sum.inl (Sum.inl 1)
        else Sum.inr ⟨j.1 - 1, by omega⟩
  left_inv u := by
    rcases u with (i | k) | l
    · fin_cases i <;> simp
    · simp
    · simp
  right_inv v := by
    rcases v with i | j
    · by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceDIte, ↓reduceIte]
        exact congrArg Sum.inl (Fin.ext hi.symm)
      · simp only [hi, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)))
    · by_cases hj : j.1 = 0
      · simp only [hj, ↓reduceDIte, one_ne_zero, ↓reduceIte]
        exact congrArg Sum.inr (Fin.ext hj.symm)
      · simp only [hj, ↓reduceDIte]
        exact congrArg Sum.inr (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)))

private lemma reindex_reciprocalDistanceMatrix_completeBipartite_deleteEdge_zero
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Matrix.reindex (bipartiteDeleteEquivFourBlock (by omega) (by omega)).symm
        (bipartiteDeleteEquivFourBlock (by omega) (by omega)).symm
        (reciprocalDistanceMatrix
          ((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges
            {s(Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩)})) =
      edgeDeletedBlockMatrix (1 / 3) (1 / 2) 1 (m - 1) (n - 1) := by
  obtain ⟨_, hd_ii, hd_jj, hd_ij⟩ := connected_and_dist_completeBipartite_deleteEdge_zero hm hn
  let G := (completeBipartiteGraph (Fin m) (Fin n)).deleteEdges
    {s(Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩)}
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    reciprocalDistanceMatrix_apply]
  rcases u with (i | k) | l <;> rcases v with (j | k') | l'
  · fin_cases i <;> fin_cases j
    · simp
    · have hd : G.dist (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩) = 3 := by
        simpa using hd_ij ⟨0, by omega⟩ ⟨0, by omega⟩
      change ((G.dist (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩) : ℝ))⁻¹ = 1 / 3
      rw [hd]; norm_num
    · have hd : G.dist (Sum.inr ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩) = 3 := by
        rw [G.dist_comm]
        simpa using hd_ij ⟨0, by omega⟩ ⟨0, by omega⟩
      change ((G.dist (Sum.inr ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩) : ℝ))⁻¹ = 1 / 3
      rw [hd]; norm_num
    · simp
  · fin_cases i
    · have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨k'.1 + 1, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; simp at this
      have hd := hd_ii ⟨0, by omega⟩ ⟨k'.1 + 1, by omega⟩ hne
      change ((G.dist (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨k'.1 + 1, by omega⟩) : ℝ))⁻¹ = 1 / 2
      rw [hd]; norm_num
    · have hd : G.dist (Sum.inr ⟨0, by omega⟩) (Sum.inl ⟨k'.1 + 1, by omega⟩) = 1 := by
        rw [G.dist_comm, hd_ij]; simp
      change ((G.dist (Sum.inr ⟨0, by omega⟩) (Sum.inl ⟨k'.1 + 1, by omega⟩) : ℝ))⁻¹ = 1
      rw [hd]; norm_num
  · fin_cases i
    · have hd : G.dist (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨l'.1 + 1, by omega⟩) = 1 := by
        rw [hd_ij]; simp
      change ((G.dist (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨l'.1 + 1, by omega⟩) : ℝ))⁻¹ = 1
      rw [hd]; norm_num
    · have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨l'.1 + 1, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; simp at this
      have hd := hd_jj ⟨0, by omega⟩ ⟨l'.1 + 1, by omega⟩ hne
      change ((G.dist (Sum.inr ⟨0, by omega⟩) (Sum.inr ⟨l'.1 + 1, by omega⟩) : ℝ))⁻¹ = 1 / 2
      rw [hd]; norm_num
  · fin_cases j
    · have hne : (⟨k.1 + 1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; simp at this
      have hd := hd_ii ⟨k.1 + 1, by omega⟩ ⟨0, by omega⟩ hne
      change ((G.dist (Sum.inl ⟨k.1 + 1, by omega⟩) (Sum.inl ⟨0, by omega⟩) : ℝ))⁻¹ = 1 / 2
      rw [hd]; norm_num
    · have hd : G.dist (Sum.inl ⟨k.1 + 1, by omega⟩) (Sum.inr ⟨0, by omega⟩) = 1 := by
        rw [hd_ij]; simp
      change ((G.dist (Sum.inl ⟨k.1 + 1, by omega⟩) (Sum.inr ⟨0, by omega⟩) : ℝ))⁻¹ = 1
      rw [hd]; norm_num
  · by_cases hkk : k = k'
    · subst hkk; simp
    · have hne : (⟨k.1 + 1, by omega⟩ : Fin m) ≠ ⟨k'.1 + 1, by omega⟩ :=
        fun h ↦ hkk (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      have hd := hd_ii ⟨k.1 + 1, by omega⟩ ⟨k'.1 + 1, by omega⟩ hne
      have hne_sum : (Sum.inl ⟨k.1 + 1, by omega⟩ : Fin m ⊕ Fin n) ≠
          Sum.inl ⟨k'.1 + 1, by omega⟩ := Sum.inl_injective.ne hne
      change (if (Sum.inl ⟨k.1 + 1, by omega⟩ : Fin m ⊕ Fin n) = Sum.inl ⟨k'.1 + 1, by omega⟩
          then 0 else ((G.dist (Sum.inl ⟨k.1 + 1, by omega⟩)
            (Sum.inl ⟨k'.1 + 1, by omega⟩) : ℝ))⁻¹) =
        if k = k' then 0 else 1 / 2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_sum),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hkk), hd]
      norm_num
  · have hd : G.dist (Sum.inl ⟨k.1 + 1, by omega⟩) (Sum.inr ⟨l'.1 + 1, by omega⟩) = 1 := by
      rw [hd_ij]; simp
    change ((G.dist (Sum.inl ⟨k.1 + 1, by omega⟩) (Sum.inr ⟨l'.1 + 1, by omega⟩) : ℝ))⁻¹ = 1
    rw [hd]; norm_num
  · fin_cases j
    · have hd : G.dist (Sum.inr ⟨l.1 + 1, by omega⟩) (Sum.inl ⟨0, by omega⟩) = 1 := by
        rw [G.dist_comm, hd_ij]; simp
      change ((G.dist (Sum.inr ⟨l.1 + 1, by omega⟩) (Sum.inl ⟨0, by omega⟩) : ℝ))⁻¹ = 1
      rw [hd]; norm_num
    · have hne : (⟨l.1 + 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; simp at this
      have hd := hd_jj ⟨l.1 + 1, by omega⟩ ⟨0, by omega⟩ hne
      change ((G.dist (Sum.inr ⟨l.1 + 1, by omega⟩) (Sum.inr ⟨0, by omega⟩) : ℝ))⁻¹ = 1 / 2
      rw [hd]; norm_num
  · have hd : G.dist (Sum.inr ⟨l.1 + 1, by omega⟩) (Sum.inl ⟨k'.1 + 1, by omega⟩) = 1 := by
      rw [G.dist_comm, hd_ij]; simp
    change ((G.dist (Sum.inr ⟨l.1 + 1, by omega⟩) (Sum.inl ⟨k'.1 + 1, by omega⟩) : ℝ))⁻¹ = 1
    rw [hd]; norm_num
  · by_cases hll : l = l'
    · subst hll; simp
    · have hne : (⟨l.1 + 1, by omega⟩ : Fin n) ≠ ⟨l'.1 + 1, by omega⟩ :=
        fun h ↦ hll (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      have hd := hd_jj ⟨l.1 + 1, by omega⟩ ⟨l'.1 + 1, by omega⟩ hne
      have hne_sum : (Sum.inr ⟨l.1 + 1, by omega⟩ : Fin m ⊕ Fin n) ≠
          Sum.inr ⟨l'.1 + 1, by omega⟩ := Sum.inr_injective.ne hne
      change (if (Sum.inr ⟨l.1 + 1, by omega⟩ : Fin m ⊕ Fin n) = Sum.inr ⟨l'.1 + 1, by omega⟩
          then 0 else ((G.dist (Sum.inr ⟨l.1 + 1, by omega⟩)
            (Sum.inr ⟨l'.1 + 1, by omega⟩) : ℝ))⁻¹) =
        if l = l' then 0 else 1 / 2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_sum),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hll), hd]
      norm_num

/-- **Characteristic polynomial of $K_{m,n} \setminus \{e\}$**: for $m, n \ge 2$ and any edge
$e$ of $K_{m,n}$,
$$\det(\lambda I - RD(K_{m,n} \setminus \{e\})) =
  \frac{1}{144} (\lambda + 1 / 2)^{m + n - 4} \, \mathrm{bipartiteMinusEdgePoly}(m, n)(\lambda).$$
-/
theorem charpoly_reciprocalDistanceMatrix_completeBipartite_deleteEdge {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) {e : Sym2 (Fin m ⊕ Fin n)}
    (he : e ∈ (completeBipartiteGraph (Fin m) (Fin n)).edgeSet) :
    (reciprocalDistanceMatrix
        ((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges {e})).charpoly =
      Polynomial.C (1 / 144 : ℝ) * (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ (m + n - 4) *
        bipartiteMinusEdgePoly m n := by
  obtain ⟨i₀, j₀, rfl⟩ := exists_endpoints_of_mem_completeBipartite_edgeSet he
  let iso := completeBipartiteDeleteEdgeIsoZero (by omega : 1 ≤ m) (by omega : 1 ≤ n) i₀ j₀
  have h1 :
      (reciprocalDistanceMatrix
          ((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges
            {s(Sum.inl i₀, Sum.inr j₀)})).charpoly =
        (reciprocalDistanceMatrix
          ((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges
            {s(Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩)})).charpoly := by
    have hre := congrArg Matrix.charpoly (Iso.reindex_reciprocalDistanceMatrix iso)
    rw [Matrix.charpoly_reindex] at hre
    exact hre
  have hiso :
      (reciprocalDistanceMatrix
          ((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges
            {s(Sum.inl i₀, Sum.inr j₀)})).charpoly =
        (edgeDeletedBlockMatrix (1 / 3) (1 / 2) 1 (m - 1) (n - 1)).charpoly := by
    rw [h1, ← Matrix.charpoly_reindex (bipartiteDeleteEquivFourBlock (by omega) (by omega)).symm,
      reindex_reciprocalDistanceMatrix_completeBipartite_deleteEdge_zero hm hn]
  rw [hiso, charpoly_edgeDeletedBlockMatrix (1 / 3) (1 / 2) 1 (by omega) (by omega),
    edgeDeletedBlockPoly_bipartite_eq (by omega) (by omega),
    show m - 1 + (n - 1) - 2 = m + n - 4 by omega]
  ring

/-- **Reciprocal distance spectrum of $K_{m,n} \setminus \{e\}$**: for $m, n \ge 2$ and any edge
$e$ of $K_{m,n}$, the eigenvalue multiset of $RD(K_{m,n} \setminus \{e\})$ consists of $-1 / 2$
with multiplicity $m + n - 4$ together with the four real roots of `bipartiteMinusEdgePoly m n`.
-/
theorem roots_charpoly_reciprocalDistanceMatrix_completeBipartite_deleteEdge {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) {e : Sym2 (Fin m ⊕ Fin n)}
    (he : e ∈ (completeBipartiteGraph (Fin m) (Fin n)).edgeSet) :
    (reciprocalDistanceMatrix
          ((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges {e})).charpoly.roots =
        Multiset.replicate (m + n - 4) (-1 / 2) + (bipartiteMinusEdgePoly m n).roots ∧
      (bipartiteMinusEdgePoly m n).roots.card = 4 := by
  obtain ⟨i₀, j₀, rfl⟩ := exists_endpoints_of_mem_completeBipartite_edgeSet he
  let iso := completeBipartiteDeleteEdgeIsoZero (by omega : 1 ≤ m) (by omega : 1 ≤ n) i₀ j₀
  have hchar_iso :
      (reciprocalDistanceMatrix
          ((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges
            {s(Sum.inl i₀, Sum.inr j₀)})).charpoly =
        (edgeDeletedBlockMatrix (1 / 3) (1 / 2) 1 (m - 1) (n - 1)).charpoly := by
    have h1 :
        (reciprocalDistanceMatrix
            ((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges
              {s(Sum.inl i₀, Sum.inr j₀)})).charpoly =
          (reciprocalDistanceMatrix
            ((completeBipartiteGraph (Fin m) (Fin n)).deleteEdges
              {s(Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩)})).charpoly := by
      have hiso := Iso.reindex_reciprocalDistanceMatrix iso
      have hre := congrArg Matrix.charpoly hiso
      rw [Matrix.charpoly_reindex] at hre
      exact hre
    rw [h1, ← Matrix.charpoly_reindex (bipartiteDeleteEquivFourBlock (by omega) (by omega)).symm,
      reindex_reciprocalDistanceMatrix_completeBipartite_deleteEdge_zero hm hn]
  obtain ⟨hroots_E, hcard_E⟩ := roots_charpoly_edgeDeletedBlockMatrix (1 / 3) (1 / 2) 1
    (p := m - 1) (q := n - 1) (by omega) (by omega)
  have hscale_roots :
      (edgeDeletedBlockPoly (1 / 3) (1 / 2) 1 (m - 1) (n - 1)).roots =
        (bipartiteMinusEdgePoly m n).roots := by
    rw [edgeDeletedBlockPoly_bipartite_eq (by omega) (by omega),
      Polynomial.roots_C_mul _ (by norm_num : (1 / 144 : ℝ) ≠ 0)]
  rw [hchar_iso, hroots_E, hscale_roots, show m - 1 + (n - 1) - 2 = m + n - 4 by omega,
    show -(1 / 2 : ℝ) = -1 / 2 by ring]
  rw [hscale_roots] at hcard_E
  exact ⟨rfl, hcard_E⟩

/-- The literal printed quartic polynomial for $K_{m,n} \setminus \{e\}$ carrying $-108 q + 344$
in place of $-108 n + 344$ in its quadratic coefficient. -/
@[nolint defsWithUnderscore]
noncomputable def bipartiteMinusEdgePrintedPoly (m n q : ℕ) : ℝ[X] :=
  Polynomial.C 144 * Polynomial.X ^ 4 +
    Polynomial.C (-72 * (m : ℝ) - 72 * (n : ℝ) + 288) * Polynomial.X ^ 3 +
    Polynomial.C ((-108 * (n : ℝ) - 108) * (m : ℝ) - 108 * (q : ℝ) + 344) * Polynomial.X ^ 2 +
    Polynomial.C ((-108 * (n : ℝ) - 22) * (m : ℝ) - 22 * (n : ℝ) + 136) * Polynomial.X +
    Polynomial.C ((21 * (n : ℝ) - 41) * (m : ℝ) - 41 * (n : ℝ) + 57)

/-- Definitional expansion of `bipartiteMinusEdgePrintedPoly`. -/
theorem bipartiteMinusEdgePrintedPoly_def (m n q : ℕ) :
    bipartiteMinusEdgePrintedPoly m n q =
      Polynomial.C 144 * Polynomial.X ^ 4 +
        Polynomial.C (-72 * (m : ℝ) - 72 * (n : ℝ) + 288) * Polynomial.X ^ 3 +
        Polynomial.C ((-108 * (n : ℝ) - 108) * (m : ℝ) - 108 * (q : ℝ) + 344) *
          Polynomial.X ^ 2 +
        Polynomial.C ((-108 * (n : ℝ) - 22) * (m : ℝ) - 22 * (n : ℝ) + 136) * Polynomial.X +
        Polynomial.C ((21 * (n : ℝ) - 41) * (m : ℝ) - 41 * (n : ℝ) + 57) :=
  by rfl

/-- Concrete connected counterexample on $G = K_{2,2} \setminus \{e\}$ ($m = n = 2$, $q = n - 1 =
1$): `G` is connected and `s(Sum.inl 0, Sum.inr 0)` is an edge of $K_{2,2}$, yet replacing $-108 n$
by $-108 q$ in the quadratic coefficient changes the root multiset and disagrees with the
spectrum of $RD(G)$. -/
theorem bipartiteMinusEdgePrintedPoly_counterexample_two_two :
    let G := (completeBipartiteGraph (Fin 2) (Fin 2)).deleteEdges
      {s(Sum.inl 0, Sum.inr 0)}
    s(Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 2)) ∈
        (completeBipartiteGraph (Fin 2) (Fin 2)).edgeSet ∧
      G.Connected ∧
      (reciprocalDistanceMatrix G).charpoly.roots ≠
        Multiset.replicate (2 + 2 - 4) (-1 / 2) +
          (bipartiteMinusEdgePrintedPoly 2 2 (2 - 1)).roots := by
  intro G
  have he : s(Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 2)) ∈
      (completeBipartiteGraph (Fin 2) (Fin 2)).edgeSet := by
    simp
  refine ⟨he, connected_completeBipartiteGraph_deleteEdge (by omega) (by omega) he, ?_⟩
  rw [(roots_charpoly_reciprocalDistanceMatrix_completeBipartite_deleteEdge
    (by omega) (by omega) he).1]
  rw [show (2 + 2 - 4 : ℕ) = 0 by decide, Multiset.replicate_zero, zero_add]
  intro h_eq
  let r : ℝ := (-4 + Real.sqrt 13) / 6
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hquad : 12 * r ^ 2 + 16 * r + 1 = 0 := by
    dsimp [r]
    nlinarith [hsq]
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0] at hquad
    norm_num at hquad
  have heval_true : Polynomial.eval r (bipartiteMinusEdgePoly 2 2) = 0 := by
    rw [bipartiteMinusEdgePoly_def]
    simp only [Nat.cast_ofNat, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    have hfac : (144 : ℝ) * r ^ 4 + (-72 * 2 - 72 * 2 + 288) * r ^ 3 +
        ((-108 * 2 - 108) * 2 - 108 * 2 + 344) * r ^ 2 +
        ((-108 * 2 - 22) * 2 - 22 * 2 + 136) * r + ((21 * 2 - 41) * 2 - 41 * 2 + 57) =
        (12 * r ^ 2 - 16 * r - 23) * (12 * r ^ 2 + 16 * r + 1) := by ring
    rw [hfac, hquad, mul_zero]
  have htrue_ne_zero : bipartiteMinusEdgePoly 2 2 ≠ 0 := by
    intro h0
    have heval0 := congrArg (Polynomial.eval 0) h0
    simp only [bipartiteMinusEdgePoly_def, Nat.cast_ofNat, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      Polynomial.eval_zero] at heval0
    norm_num at heval0
  have hmem_true : r ∈ (bipartiteMinusEdgePoly 2 2).roots :=
    (Polynomial.mem_roots htrue_ne_zero).mpr heval_true
  have hmem_printed : r ∈ (bipartiteMinusEdgePrintedPoly 2 2 (2 - 1)).roots := by
    rw [zero_add] at h_eq
    rw [← h_eq]
    exact hmem_true
  have heval_printed : Polynomial.eval r (bipartiteMinusEdgePrintedPoly 2 2 1) = 0 := by
    rw [show (2 - 1 : ℕ) = 1 by decide] at hmem_printed
    exact (Polynomial.mem_roots'.mp hmem_printed).2
  have hdiff : Polynomial.eval r (bipartiteMinusEdgePrintedPoly 2 2 1) -
      Polynomial.eval r (bipartiteMinusEdgePoly 2 2) = 108 * r ^ 2 := by
    rw [bipartiteMinusEdgePrintedPoly_def, bipartiteMinusEdgePoly_def]
    simp only [Nat.cast_ofNat, Nat.cast_one, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hr2_pos : 0 < 108 * r ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hr_ne)
  linarith

end BipartiteMinusEdgeSpectrum

end Papers.arxiv_2204_09872
