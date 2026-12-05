module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Böttcher, Mason A. Porter, "Complex
   networks with complex weights", arXiv:2212.06257 (v1), https://arxiv.org/abs/2212.06257, DOI:
   https://doi.org/10.1103/PhysRevE.109.024314. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
public import Papers.arxiv_2212_06257.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Perron–Frobenius Properties and Eigenvector Centrality

Formalization of Section VI (, lines 515–550, Eqs. (25)–(26)) and
Appendix D (, lines 772–802, Eqs. (D1)–(D3)) of Böttcher and
Porter, *Complex networks with complex weights* (`arXiv:2212.06257v1`).

## Main declarations

- `HasStrongPerronFrobenius.toWeak`: implication from the strong to the weak Perron–Frobenius
  property.
- `defectiveJordanTwoByTwo_charpoly`, `defectiveJordanTwoByTwo_not_hasWeakPerronFrobenius`,
  `defectiveJordanTwoByTwo_not_hasStrongPerronFrobenius`: regression witnesses showing that the
  defective Jordan-equivalent matrix `!![(2 : ℂ), -1; 1, 0]` (with algebraic multiplicity `2` at
  `1`) fails both weak and strong Perron–Frobenius properties.
- `isIrreducible_real_perronFrobenius_weak`, `isPrimitive_real_hasStrongPerronFrobenius`,
  `simpleGraph_adjMatrix_isIrreducible_of_connected`,
  `simpleGraph_adjMatrix_hasWeakPerronFrobenius_of_connected`: Section VI opening Perron–Frobenius
  bridges from irreducible and primitive nonnegative real matrices and connected simple graphs to
  `HasWeakPerronFrobenius`, `HasStrongPerronFrobenius`, `Matrix.IsDominantEigenvalue`, and
  `Matrix.IsSimpleEigenvalue`.
- `binaryK2AdjMatrix`, `binaryK2AdjMatrix_entries_zero_or_one`,
  `binaryK2AdjMatrix_isIrreducible`, `binaryK2AdjMatrix_perronRoot`,
  `binaryK2AdjMatrix_weak_perronFrobenius`, `binaryK2AdjMatrix_not_hasStrongPerronFrobenius`,
  `directedC3AdjMatrix`, `directedC3AdjMatrix_entries_zero_or_one`,
  `directedC3AdjMatrix_isIrreducible`, `directedC3AdjMatrix_perronRoot`,
  `directedC3AdjMatrix_weak_perronFrobenius`, `directedC3AdjMatrix_not_hasStrongPerronFrobenius`:
  periodic strongly connected `{0, 1}` counterexamples ($K_2$ and directed $C_3$) clarifying
  `cplx-weights.tex:519-520`: both satisfy `HasWeakPerronFrobenius` and strict real-part
  dominance (`μ.re < λ₁`), yet fail strict modulus dominance (`HasStrongPerronFrobenius`) due to
  eigenvalues `-1` and `exp(2πi/3)` of modulus `1 = λ₁`.
- `pfThreeByThreeParamMatrix`, `pfThreeByThreeMatrix`, `pfThreeByThreeParamMatrix_spec_eq`:
  parametric and specialized $3 \times 3$ complex weight matrices (Eqs. (25)–(26)).
- `pfThreeByThreeEigval`, `pfThreeByThreeEigvec`, `pfThreeByThreeMatrix_mulVec_eigvec`,
  `pfThreeByThreeMatrix_re_mulVec_eigvec`, `pfThreeByThreeMatrix_eigenvalue_cases`,
  `pfThreeByThreeMatrix_charpoly`, `pfThreeByThreeMatrix_rootMultiplicity_eigval`,
  `pfThreeByThreeMatrix_hasWeakPerronFrobenius`,
  `pfThreeByThreeMatrix_not_hasStrongPerronFrobenius`,
  `pfThreeByThreeMatrix_add_one_hasStrongPerronFrobenius`: spectral analysis of the $3 \times 3$
  example (algebraic simplicity via characteristic polynomial, weak PF holds, `Re(W)` shares the
  same right eigenvector, strong PF fails due to $-\lambda_1$, and $W + I_3$ satisfies strong PF).
- `hermitianTwoByTwoParam`, `hermitianTwoByTwoParam_isHermitian`,
  `hermitianTwoByTwoMaxEigval`, `hermitianTwoByTwoParam_eigenvalues_le_maxEigval`,
  `erratum_eqD2_counterexample`, `hermitianTwoByTwoMaxEigvec`,
  `hermitianTwoByTwoParam_mulVec_maxEigvec`, `hermitianTwoByTwoParam_pos_eigvec_at_zero`,
  `not_hasWeakPerronFrobenius_two_by_two_of_isHermitian`,
  `not_hasStrongPerronFrobenius_two_by_two_of_isHermitian`: general $2 \times 2$ Hermitian
  network analysis, repair of the compiled Eq. (D2) typo, spectral maximality and real-phase
  positivity, and impossibility of weak or strong Perron–Frobenius properties when
  $\mathrm{Im}(W_{01}) \neq 0$.

## Source correspondence

- `cplx-weights.tex`, Section VI (,
  Eqs. (25)–(26), lines 515–550) and Appendix D (,
  Eqs. (D1)–(D3), lines 772–802).

## Formalization Notes

- Appendix D, Eq. (D2) (`cplx-weights.tex`, line 791): the compiled leading-eigenvalue expression
  $\frac{1}{2}(a + c\sqrt{(a-c)^2 + 4b^2})$ omits the `$+$`' sign between `$c$` and the radical;
  the exact largest eigenvalue is $\frac{1}{2}(a + c + \sqrt{(a-c)^2 + 4b^2})$. See
  `erratum_eqD2_counterexample` and `hermitianTwoByTwoParam_mulVec_maxEigvec`.
-/

namespace Papers.arxiv_2212_06257

open scoped BigOperators ComplexConjugate Matrix

public section

section WeakAndStrongPF

variable {V : Type*}

/-- Every complex matrix with the strong Perron–Frobenius property also satisfies the weak
Perron–Frobenius property (`‖μ‖ ≤ λ₁` for all eigenvalues `μ`). -/
theorem HasStrongPerronFrobenius.toWeak [Fintype V] [DecidableEq V] {W : Matrix V V ℂ}
    (h : HasStrongPerronFrobenius W) : HasWeakPerronFrobenius W := by
  rw [hasStrongPerronFrobenius_def] at h
  rw [hasWeakPerronFrobenius_def]
  rcases h with ⟨lam₁, v₁, hpos, hvpos, heig, hmult, hstrict, hsimple⟩
  refine ⟨lam₁, v₁, hpos, hvpos, heig, hmult, ?_, hsimple⟩
  intro μ z hz heigz
  by_cases hμ : μ = (lam₁ : ℂ)
  · rw [hμ, Complex.norm_of_nonneg hpos.le]
  · exact (hstrict μ z hz heigz hμ).le

/-- Characteristic polynomial of the defective $2 \times 2$ matrix `!![(2 : ℂ), -1; 1, 0]` is
`(X - 1) ^ 2`. -/
theorem defectiveJordanTwoByTwo_charpoly :
    (!![(2 : ℂ), -1; 1, 0]).charpoly = (Polynomial.X - 1) ^ 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat, map_zero, map_one,
    map_neg]
  ring

/-- The defective $2 \times 2$ matrix `!![(2 : ℂ), -1; 1, 0]` fails `HasWeakPerronFrobenius`
because its sole eigenvalue `1` has algebraic multiplicity `2 ≠ 1` (despite having a positive
eigenvector `(1, 1)^T` and one-dimensional geometric eigenspace). -/
theorem defectiveJordanTwoByTwo_not_hasWeakPerronFrobenius :
    ¬ HasWeakPerronFrobenius !![(2 : ℂ), -1; 1, 0] := by
  intro h
  rw [hasWeakPerronFrobenius_def] at h
  rcases h with ⟨lam₁, v₁, _, hvpos, heig, hmult, _, _⟩
  have hvne : (fun i ↦ (v₁ i : ℂ)) ≠ 0 := by
    intro hv0
    exact (hvpos 0).ne' (Complex.ofReal_eq_zero.mp (congrFun hv0 0))
  have hmem : (lam₁ : ℂ) ∈ spectrum ℂ !![(2 : ℂ), -1; 1, 0] :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, hvne, heig⟩
  have hroot : (!![(2 : ℂ), -1; 1, 0]).charpoly.IsRoot (lam₁ : ℂ) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mp hmem
  rw [defectiveJordanTwoByTwo_charpoly, Polynomial.IsRoot.def, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sq, mul_self_eq_zero] at hroot
  have hlam : (lam₁ : ℂ) = 1 := sub_eq_zero.mp hroot
  rw [defectiveJordanTwoByTwo_charpoly, hlam, ← Polynomial.C_1,
    Polynomial.rootMultiplicity_X_sub_C_pow] at hmult
  omega

/-- The defective $2 \times 2$ matrix `!![(2 : ℂ), -1; 1, 0]` fails
`HasStrongPerronFrobenius`. -/
theorem defectiveJordanTwoByTwo_not_hasStrongPerronFrobenius :
    ¬ HasStrongPerronFrobenius !![(2 : ℂ), -1; 1, 0] :=
  fun h ↦ defectiveJordanTwoByTwo_not_hasWeakPerronFrobenius h.toWeak

end WeakAndStrongPF

section IrreducibleAndConnectedPF

variable {V : Type*}

private lemma isIrreducible_complex_eigenspace_eq_smul [Fintype V]
    {A : Matrix V V ℝ} (hA : A.IsIrreducible) {r : ℝ} {v : V → ℝ}
    (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v)
    {z : V → ℂ} (hAz : A.map Complex.ofReal *ᵥ z = (r : ℂ) • z) :
    ∃ c : ℂ, z = c • (fun i ↦ (v i : ℂ)) := by
  have hre : A *ᵥ (fun i ↦ (z i).re) = r • (fun i ↦ (z i).re) := by
    ext i
    have hi := congrArg Complex.re (congrFun hAz i)
    simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using hi
  have him : A *ᵥ (fun i ↦ (z i).im) = r • (fun i ↦ (z i).im) := by
    ext i
    have hi := congrArg Complex.im (congrFun hAz i)
    simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using hi
  obtain ⟨a, ha⟩ := hA.exists_eq_smul_of_mulVec_eq_smul hv hAv hre
  obtain ⟨b, hb⟩ := hA.exists_eq_smul_of_mulVec_eq_smul hv hAv him
  refine ⟨⟨a, b⟩, funext fun i ↦ Complex.ext ?_ ?_⟩
  · simpa [Pi.smul_apply] using congrFun ha i
  · simpa [Pi.smul_apply] using congrFun hb i

/-- Every irreducible nonnegative real matrix on a nonempty finite index type satisfies the weak
Perron–Frobenius property, with strictly positive, algebraically simple, and strictly dominant
Perron root `A.perronRoot`. -/
theorem isIrreducible_real_perronFrobenius_weak [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A.IsIrreducible) :
    HasWeakPerronFrobenius (A.map Complex.ofReal) ∧
      0 < A.perronRoot ∧
      A.IsDominantEigenvalue A.perronRoot ∧
      A.IsSimpleEigenvalue (A.perronRoot : ℂ) := by
  obtain ⟨hpos, hdom, hsimp, v, hvpos, hAv⟩ := hA.perronFrobenius_real
  refine ⟨?_, hpos, hdom, hsimp⟩
  rw [hasWeakPerronFrobenius_def]
  refine ⟨A.perronRoot, v, hpos, hvpos, ?_, Matrix.isSimpleEigenvalue_iff.mp hsimp, ?_, ?_⟩
  · ext i
    have hi := congrArg Complex.ofReal (congrFun hAv i)
    simpa [Matrix.mulVec, dotProduct] using hi
  · intro μ z hz heig
    have hmem : μ ∈ spectrum ℂ (A.map Complex.ofReal) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, heig⟩
    have hle : (‖μ‖₊ : ENNReal) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂_of_le μ hmem le_rfl
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot A,
      ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg A)] at hle
    exact hle
  · intro z heig
    exact isIrreducible_complex_eigenspace_eq_smul hA hvpos hAv heig

/-- Every primitive nonnegative real matrix on a nonempty finite index type satisfies the strong
Perron–Frobenius property. -/
theorem isPrimitive_real_hasStrongPerronFrobenius [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A.IsPrimitive) :
    HasStrongPerronFrobenius (A.map Complex.ofReal) := by
  have hirr : A.IsIrreducible := hA.isIrreducible
  obtain ⟨hpos, _, hsimp, v, hvpos, hAv⟩ := hirr.perronFrobenius_real
  rw [hasStrongPerronFrobenius_def]
  refine ⟨A.perronRoot, v, hpos, hvpos, ?_, Matrix.isSimpleEigenvalue_iff.mp hsimp, ?_, ?_⟩
  · ext i
    have hi := congrArg Complex.ofReal (congrFun hAv i)
    simpa [Matrix.mulVec, dotProduct] using hi
  · intro μ z hz heig hne
    exact hA.norm_lt_of_mulVec_eq_smul hvpos hAv hz heig hne
  · intro z heig
    exact isIrreducible_complex_eigenspace_eq_smul hirr hvpos hAv heig

/-- The real adjacency matrix of a finite connected simple graph on at least two vertices is
irreducible. -/
theorem simpleGraph_adjMatrix_isIrreducible_of_connected [Finite V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    (G.adjMatrix ℝ).IsIrreducible := by
  let _ := Fintype.ofFinite V
  classical
  have hnn : ∀ i j : V, 0 ≤ (G.adjMatrix ℝ) i j := by
    intro i j
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  intro i j
  by_cases hij : i = j
  · subst hij
    refine ⟨2, by norm_num, ?_⟩
    rw [sq, SimpleGraph.adjMatrix_mul_self_apply_self]
    exact Nat.cast_pos.mpr (hG.preconnected.degree_pos_of_nontrivial i)
  · obtain ⟨p⟩ := hG.preconnected i j
    have hp : 0 < p.length := by
      cases p with
      | nil => exact False.elim (hij rfl)
      | cons _ q => simp
    refine ⟨p.length, hp, ?_⟩
    rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
    have : Nonempty {q : G.Walk i j | q.length = p.length} := ⟨⟨p, rfl⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos

/-- Every finite connected simple graph on at least two vertices has an adjacency matrix satisfying
the weak Perron–Frobenius property, with strictly positive, algebraically simple, and strictly
dominant Perron root `λ₁ > 0`. -/
theorem simpleGraph_adjMatrix_hasWeakPerronFrobenius_of_connected
    [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    HasWeakPerronFrobenius ((G.adjMatrix ℝ).map Complex.ofReal) ∧
      0 < (G.adjMatrix ℝ).perronRoot ∧
      (G.adjMatrix ℝ).IsDominantEigenvalue (G.adjMatrix ℝ).perronRoot ∧
      (G.adjMatrix ℝ).IsSimpleEigenvalue ((G.adjMatrix ℝ).perronRoot : ℂ) :=
  isIrreducible_real_perronFrobenius_weak (simpleGraph_adjMatrix_isIrreducible_of_connected G hG)

/-- Adjacency matrix of the undirected binary $2$-vertex complete graph $K_2$. -/
def binaryK2AdjMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(0 : ℝ), 1; 1, 0]

theorem binaryK2AdjMatrix_def :
    binaryK2AdjMatrix = !![(0 : ℝ), 1; 1, 0] := by
  unfold binaryK2AdjMatrix; rfl

@[simp]
theorem binaryK2AdjMatrix_apply (i j : Fin 2) :
    binaryK2AdjMatrix i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [binaryK2AdjMatrix_def]

/-- `binaryK2AdjMatrix` is a `{0, 1}` matrix. -/
theorem binaryK2AdjMatrix_entries_zero_or_one (i j : Fin 2) :
    binaryK2AdjMatrix i j = 0 ∨ binaryK2AdjMatrix i j = 1 := by
  fin_cases i <;> fin_cases j <;> simp

/-- `binaryK2AdjMatrix` is irreducible. -/
theorem binaryK2AdjMatrix_isIrreducible : binaryK2AdjMatrix.IsIrreducible := by
  have hnn : ∀ i j : Fin 2, 0 ≤ binaryK2AdjMatrix i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨2, by norm_num, by norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The Perron root of `binaryK2AdjMatrix` is `1`. -/
theorem binaryK2AdjMatrix_perronRoot : binaryK2AdjMatrix.perronRoot = 1 := by
  refine Matrix.perronRoot_eq_of_isIrreducible_mulVec binaryK2AdjMatrix_isIrreducible
    zero_le_one (u := fun _ ↦ 1) (fun _ ↦ zero_lt_one) ?_
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `binaryK2AdjMatrix` satisfies the weak Perron–Frobenius property, with simple and strictly
real-part dominant eigenvalue `1`. -/
theorem binaryK2AdjMatrix_weak_perronFrobenius :
    HasWeakPerronFrobenius (binaryK2AdjMatrix.map Complex.ofReal) ∧
      binaryK2AdjMatrix.IsDominantEigenvalue 1 ∧
      binaryK2AdjMatrix.IsSimpleEigenvalue 1 := by
  obtain ⟨hweak, _, hdom, hsimp⟩ :=
    isIrreducible_real_perronFrobenius_weak binaryK2AdjMatrix_isIrreducible
  rw [binaryK2AdjMatrix_perronRoot] at hdom hsimp
  exact ⟨hweak, hdom, by simpa using hsimp⟩

/-- `binaryK2AdjMatrix` does NOT satisfy the strong Perron–Frobenius property because `-1` is an
eigenvalue with modulus `1 = λ₁`. -/
theorem binaryK2AdjMatrix_not_hasStrongPerronFrobenius :
    ¬ HasStrongPerronFrobenius (binaryK2AdjMatrix.map Complex.ofReal) := by
  intro h
  rw [hasStrongPerronFrobenius_def] at h
  rcases h with ⟨lam₁, v₁, hpos, hvpos, heig, _, hstrict, _⟩
  have hAv : binaryK2AdjMatrix *ᵥ v₁ = lam₁ • v₁ := by
    ext i
    have hi := congrArg Complex.re (congrFun heig i)
    simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using hi
  have hlam : lam₁ = 1 :=
    (Matrix.perronRoot_eq_of_isIrreducible_mulVec binaryK2AdjMatrix_isIrreducible
      hpos.le hvpos hAv).symm.trans binaryK2AdjMatrix_perronRoot
  let z : Fin 2 → ℂ := ![1, -1]
  have hz : z ≠ 0 := by
    intro hz0
    have h0 := congrFun hz0 0
    simp [z] at h0
  have heigz : (binaryK2AdjMatrix.map Complex.ofReal) *ᵥ z = (-1 : ℂ) • z := by
    ext i
    fin_cases i <;> simp [z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hne : (-1 : ℂ) ≠ (lam₁ : ℂ) := by
    rw [hlam]
    norm_num
  have hlt := hstrict (-1 : ℂ) z hz heigz hne
  rw [norm_neg, norm_one, hlam] at hlt
  exact lt_irrefl 1 hlt

/-- Adjacency matrix of the strongly connected directed $3$-cycle `0 → 1 → 2 → 0`. -/
def directedC3AdjMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(0 : ℝ), 1, 0; 0, 0, 1; 1, 0, 0]

theorem directedC3AdjMatrix_def :
    directedC3AdjMatrix = !![(0 : ℝ), 1, 0; 0, 0, 1; 1, 0, 0] := by
  unfold directedC3AdjMatrix; rfl

@[simp]
theorem directedC3AdjMatrix_apply (i j : Fin 3) :
    directedC3AdjMatrix i j =
      match i.1, j.1 with
      | 0, 1 => 1
      | 1, 2 => 1
      | 2, 0 => 1
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp [directedC3AdjMatrix_def]

/-- `directedC3AdjMatrix` is a `{0, 1}` matrix. -/
theorem directedC3AdjMatrix_entries_zero_or_one (i j : Fin 3) :
    directedC3AdjMatrix i j = 0 ∨ directedC3AdjMatrix i j = 1 := by
  fin_cases i <;> fin_cases j <;> simp

/-- `directedC3AdjMatrix` is irreducible. -/
theorem directedC3AdjMatrix_isIrreducible : directedC3AdjMatrix.IsIrreducible := by
  have hnn : ∀ i j : Fin 3, 0 ≤ directedC3AdjMatrix i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  have hsq : directedC3AdjMatrix ^ 2 = !![(0 : ℝ), 0, 1; 1, 0, 0; 0, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_three]
  have hcube : directedC3AdjMatrix ^ 3 = 1 := by
    rw [pow_succ, hsq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨3, by norm_num, by simp [hcube]⟩
  · exact ⟨1, by norm_num, by simp⟩
  · exact ⟨2, by norm_num, by simp [hsq]⟩
  · exact ⟨2, by norm_num, by simp [hsq]⟩
  · exact ⟨3, by norm_num, by simp [hcube]⟩
  · exact ⟨1, by norm_num, by simp⟩
  · exact ⟨1, by norm_num, by simp⟩
  · exact ⟨2, by norm_num, by simp [hsq]⟩
  · exact ⟨3, by norm_num, by simp [hcube]⟩

/-- The Perron root of `directedC3AdjMatrix` is `1`. -/
theorem directedC3AdjMatrix_perronRoot : directedC3AdjMatrix.perronRoot = 1 := by
  refine Matrix.perronRoot_eq_of_isIrreducible_mulVec directedC3AdjMatrix_isIrreducible
    zero_le_one (u := fun _ ↦ 1) (fun _ ↦ zero_lt_one) ?_
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `directedC3AdjMatrix` satisfies the weak Perron–Frobenius property, with simple and strictly
real-part dominant eigenvalue `1`. -/
theorem directedC3AdjMatrix_weak_perronFrobenius :
    HasWeakPerronFrobenius (directedC3AdjMatrix.map Complex.ofReal) ∧
      directedC3AdjMatrix.IsDominantEigenvalue 1 ∧
      directedC3AdjMatrix.IsSimpleEigenvalue 1 := by
  obtain ⟨hweak, _, hdom, hsimp⟩ :=
    isIrreducible_real_perronFrobenius_weak directedC3AdjMatrix_isIrreducible
  rw [directedC3AdjMatrix_perronRoot] at hdom hsimp
  exact ⟨hweak, hdom, by simpa using hsimp⟩

/-- `directedC3AdjMatrix` does NOT satisfy the strong Perron–Frobenius property because
`exp(2πi/3)` is an eigenvalue with modulus `1 = λ₁`. -/
theorem directedC3AdjMatrix_not_hasStrongPerronFrobenius :
    ¬ HasStrongPerronFrobenius (directedC3AdjMatrix.map Complex.ofReal) := by
  intro h
  rw [hasStrongPerronFrobenius_def] at h
  rcases h with ⟨lam₁, v₁, hpos, hvpos, heig, _, hstrict, _⟩
  have hAv : directedC3AdjMatrix *ᵥ v₁ = lam₁ • v₁ := by
    ext i
    have hi := congrArg Complex.re (congrFun heig i)
    simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using hi
  have hlam : lam₁ = 1 :=
    (Matrix.perronRoot_eq_of_isIrreducible_mulVec directedC3AdjMatrix_isIrreducible
      hpos.le hvpos hAv).symm.trans directedC3AdjMatrix_perronRoot
  let ω : ℂ := Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)
  have hω3 : ω ^ 3 = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have harg : (3 : ℕ) * (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  let z : Fin 3 → ℂ := ![1, ω, ω ^ 2]
  have hz : z ≠ 0 := by
    intro hz0
    have h0 := congrFun hz0 0
    simp [z] at h0
  have heigz : (directedC3AdjMatrix.map Complex.ofReal) *ᵥ z = ω • z := by
    ext i
    fin_cases i
    · simp [z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [z, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sq]
    · dsimp [z]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
        directedC3AdjMatrix_apply, Fin.val_two, Fin.val_zero, Fin.val_one, Complex.ofReal_one,
        one_mul, Complex.ofReal_zero, zero_mul, add_zero, Matrix.cons_val_zero,
        Matrix.cons_val_two]
      rw [← pow_succ', hω3]
  have hne : ω ≠ (lam₁ : ℂ) := by
    intro heq
    have him := congrArg Complex.im heq
    dsimp [ω] at him
    rw [Complex.exp_ofReal_mul_I_im] at him
    have hsin : 0 < Real.sin (2 * Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    exact hsin.ne' (by simpa using him)
  have hnorm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I (2 * Real.pi / 3)
  have hlt := hstrict ω z hz heigz hne
  rw [hnorm, hlam] at hlt
  exact lt_irrefl 1 hlt

end IrreducibleAndConnectedPF

section ThreeByThreeExample

/-- Parametric $3 \times 3$ complex weight matrix with polar edge weights (Eq. (25)). -/
noncomputable def pfThreeByThreeParamMatrix (a b c d φa φb φc φd : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i.1, j.1 with
    | 0, 1 => (a : ℂ) * Complex.exp (Complex.I * (φa : ℂ))
    | 1, 0 => (b : ℂ) * Complex.exp (Complex.I * (φb : ℂ))
    | 1, 2 => (c : ℂ) * Complex.exp (Complex.I * (φc : ℂ))
    | 2, 1 => (d : ℂ) * Complex.exp (Complex.I * (φd : ℂ))
    | _, _ => 0

theorem pfThreeByThreeParamMatrix_def (a b c d φa φb φc φd : ℝ) :
    pfThreeByThreeParamMatrix a b c d φa φb φc φd =
      Matrix.of fun i j : Fin 3 ↦
        match i.1, j.1 with
        | 0, 1 => (a : ℂ) * Complex.exp (Complex.I * (φa : ℂ))
        | 1, 0 => (b : ℂ) * Complex.exp (Complex.I * (φb : ℂ))
        | 1, 2 => (c : ℂ) * Complex.exp (Complex.I * (φc : ℂ))
        | 2, 1 => (d : ℂ) * Complex.exp (Complex.I * (φd : ℂ))
        | _, _ => 0 := by
  unfold pfThreeByThreeParamMatrix; rfl

@[simp]
theorem pfThreeByThreeParamMatrix_apply (a b c d φa φb φc φd : ℝ) (i j : Fin 3) :
    pfThreeByThreeParamMatrix a b c d φa φb φc φd i j =
      match i.1, j.1 with
      | 0, 1 => (a : ℂ) * Complex.exp (Complex.I * (φa : ℂ))
      | 1, 0 => (b : ℂ) * Complex.exp (Complex.I * (φb : ℂ))
      | 1, 2 => (c : ℂ) * Complex.exp (Complex.I * (φc : ℂ))
      | 2, 1 => (d : ℂ) * Complex.exp (Complex.I * (φd : ℂ))
      | _, _ => 0 := by
  unfold pfThreeByThreeParamMatrix; rfl

/-- Specialized $3 \times 3$ complex weight matrix (Eq. (26)). -/
noncomputable def pfThreeByThreeMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i.1, j.1 with
    | 0, 1 => 1
    | 1, 0 => Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))
    | 1, 2 => -Complex.I
    | 2, 1 => 1 / 2
    | _, _ => 0

theorem pfThreeByThreeMatrix_def :
    pfThreeByThreeMatrix =
      Matrix.of fun i j : Fin 3 ↦
        match i.1, j.1 with
        | 0, 1 => 1
        | 1, 0 => Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))
        | 1, 2 => -Complex.I
        | 2, 1 => 1 / 2
        | _, _ => 0 := by
  unfold pfThreeByThreeMatrix; rfl

@[simp]
theorem pfThreeByThreeMatrix_apply (i j : Fin 3) :
    pfThreeByThreeMatrix i j =
      match i.1, j.1 with
      | 0, 1 => 1
      | 1, 0 => Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))
      | 1, 2 => -Complex.I
      | 2, 1 => 1 / 2
      | _, _ => 0 := by
  unfold pfThreeByThreeMatrix; rfl

private lemma exp_I_mul_three_pi_div_two :
    Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
  have h : Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ) =
      (Real.pi : ℂ) / 2 * Complex.I + (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_add_pi_mul_I, Complex.exp_pi_div_two_mul_I]

private lemma exp_I_mul_pi :
    Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [mul_comm, Complex.exp_pi_mul_I]

private lemma exp_I_mul_pi_div_six :
    Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast; rfl

private lemma re_exp_I_mul_pi_div_six :
    (Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))).re = Real.sqrt 3 / 2 := by
  rw [exp_I_mul_pi_div_six]
  simp

/-- Specializing `pfThreeByThreeParamMatrix` at `a = b = c = 1`, `d = -1/2`, `φa = 0`,
`φb = π/6`, `φc = 3π/2`, and `φd = π` yields `pfThreeByThreeMatrix` (Eq. (26)). -/
theorem pfThreeByThreeParamMatrix_spec_eq :
    pfThreeByThreeParamMatrix 1 1 1 (-1 / 2) 0 (Real.pi / 6) (3 * Real.pi / 2) Real.pi =
      pfThreeByThreeMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pfThreeByThreeParamMatrix_apply, pfThreeByThreeMatrix_apply,
      exp_I_mul_three_pi_div_two, exp_I_mul_pi] <;>
    simp; norm_num

/-- Leading positive eigenvalue `λ₁ = (3 / 4)^(1 / 4)` of `pfThreeByThreeMatrix`. -/
noncomputable def pfThreeByThreeEigval : ℝ :=
  (3 / 4 : ℝ) ^ ((1 : ℝ) / 4)

theorem pfThreeByThreeEigval_def :
    pfThreeByThreeEigval = (3 / 4 : ℝ) ^ ((1 : ℝ) / 4) := by
  unfold pfThreeByThreeEigval; rfl

/-- Right Perron–Frobenius eigenvector `v₁ = (2, 12^(1 / 4), 1)^T` of `pfThreeByThreeMatrix`. -/
noncomputable def pfThreeByThreeEigvec : Fin 3 → ℝ :=
  ![2, (12 : ℝ) ^ ((1 : ℝ) / 4), 1]

theorem pfThreeByThreeEigvec_def :
    pfThreeByThreeEigvec = ![2, (12 : ℝ) ^ ((1 : ℝ) / 4), 1] := by
  unfold pfThreeByThreeEigvec; rfl

/-- Positivity of `pfThreeByThreeEigval`. -/
theorem pfThreeByThreeEigval_pos : 0 < pfThreeByThreeEigval := by
  rw [pfThreeByThreeEigval_def]
  exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4) _

/-- Entrywise positivity of `pfThreeByThreeEigvec`. -/
theorem pfThreeByThreeEigvec_pos (i : Fin 3) : 0 < pfThreeByThreeEigvec i := by
  rw [pfThreeByThreeEigvec_def]
  fin_cases i
  · norm_num
  · exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 12) _
  · norm_num

private lemma two_mul_eigval_eq :
    2 * pfThreeByThreeEigval = (12 : ℝ) ^ ((1 : ℝ) / 4) := by
  rw [pfThreeByThreeEigval_def]
  have h2 : (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  calc
    2 * (3 / 4 : ℝ) ^ ((1 : ℝ) / 4)
      = (16 : ℝ) ^ ((1 : ℝ) / 4) * (3 / 4 : ℝ) ^ ((1 : ℝ) / 4) := by rw [h2]
    _ = (16 * (3 / 4 : ℝ)) ^ ((1 : ℝ) / 4) :=
      (Real.mul_rpow (by norm_num) (by norm_num)).symm
    _ = (12 : ℝ) ^ ((1 : ℝ) / 4) := by norm_num

private lemma twelve_rpow_mul_eigval_eq_sqrt_three :
    (12 : ℝ) ^ ((1 : ℝ) / 4) * pfThreeByThreeEigval = Real.sqrt 3 := by
  rw [pfThreeByThreeEigval_def]
  calc
    (12 : ℝ) ^ ((1 : ℝ) / 4) * (3 / 4 : ℝ) ^ ((1 : ℝ) / 4)
      = (12 * (3 / 4 : ℝ)) ^ ((1 : ℝ) / 4) :=
        (Real.mul_rpow (by norm_num) (by norm_num)).symm
    _ = (9 : ℝ) ^ ((1 : ℝ) / 4) := by norm_num
    _ = ((3 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 4) := by norm_num
    _ = (3 : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
    _ = Real.sqrt 3 := (Real.sqrt_eq_rpow 3).symm

private lemma eigval_sq_eq_sqrt_three_div_two :
    pfThreeByThreeEigval ^ 2 = Real.sqrt 3 / 2 := by
  rw [pfThreeByThreeEigval_def]
  calc
    ((3 / 4 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2
      = ((3 / 4 : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) := rfl
    _ = (3 / 4 : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
        norm_num
    _ = Real.sqrt (3 / 4) := (Real.sqrt_eq_rpow (3 / 4)).symm
    _ = Real.sqrt 3 / 2 := by
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma eigval_lt_one : pfThreeByThreeEigval < 1 := by
  rw [pfThreeByThreeEigval_def]
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

private lemma fin3_eq {α : Type*} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma pfThreeByThreeEigvec_zero : pfThreeByThreeEigvec 0 = 2 := rfl
private lemma pfThreeByThreeEigvec_one : pfThreeByThreeEigvec 1 = (12 : ℝ) ^ ((1 : ℝ) / 4) := rfl
private lemma pfThreeByThreeEigvec_two : pfThreeByThreeEigvec 2 = 1 := rfl

private lemma pfThreeByThreeMatrix_mulVec_zero (z : Fin 3 → ℂ) :
    (pfThreeByThreeMatrix *ᵥ z) 0 = z 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma pfThreeByThreeMatrix_mulVec_one (z : Fin 3 → ℂ) :
    (pfThreeByThreeMatrix *ᵥ z) 1 =
      Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) * z 0 - Complex.I * z 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

private lemma pfThreeByThreeMatrix_mulVec_two (z : Fin 3 → ℂ) :
    (pfThreeByThreeMatrix *ᵥ z) 2 = (1 / 2 : ℂ) * z 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma pfThreeByThreeMatrix_re_mulVec_zero (v : Fin 3 → ℝ) :
    ((pfThreeByThreeMatrix.map Complex.re) *ᵥ v) 0 = v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma pfThreeByThreeMatrix_re_mulVec_one (v : Fin 3 → ℝ) :
    ((pfThreeByThreeMatrix.map Complex.re) *ᵥ v) 1 = (Real.sqrt 3 / 2) * v 0 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
    pfThreeByThreeMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    Complex.zero_re, zero_mul, Complex.neg_re, Complex.I_re, neg_zero, add_zero,
    re_exp_I_mul_pi_div_six]

private lemma pfThreeByThreeMatrix_re_mulVec_two (v : Fin 3 → ℝ) :
    ((pfThreeByThreeMatrix.map Complex.re) *ᵥ v) 2 = (1 / 2 : ℝ) * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma pf_mid_re :
    (((Real.sqrt 3 : ℝ) : ℂ) / 2 + 1 / 2 * Complex.I) * 2 - Complex.I * 1 =
      ((Real.sqrt 3 : ℝ) : ℂ) := by
  ring

/-- `pfThreeByThreeEigvec` is a right eigenvector of `pfThreeByThreeMatrix` with eigenvalue
`pfThreeByThreeEigval = (3 / 4)^(1 / 4)` (Section VI, Eq. (26)). -/
theorem pfThreeByThreeMatrix_mulVec_eigvec :
    pfThreeByThreeMatrix *ᵥ (fun i ↦ (pfThreeByThreeEigvec i : ℂ)) =
      (pfThreeByThreeEigval : ℂ) • (fun i ↦ (pfThreeByThreeEigvec i : ℂ)) := by
  apply fin3_eq
  · rw [pfThreeByThreeMatrix_mulVec_zero, Pi.smul_apply, smul_eq_mul,
      pfThreeByThreeEigvec_one, pfThreeByThreeEigvec_zero]
    exact_mod_cast (by linarith [two_mul_eigval_eq] :
      (12 : ℝ) ^ ((1 : ℝ) / 4) = pfThreeByThreeEigval * 2)
  · rw [pfThreeByThreeMatrix_mulVec_one, Pi.smul_apply, smul_eq_mul,
      pfThreeByThreeEigvec_zero, pfThreeByThreeEigvec_one, pfThreeByThreeEigvec_two,
      exp_I_mul_pi_div_six]
    push_cast
    rw [pf_mid_re]
    exact_mod_cast (by linarith [twelve_rpow_mul_eigval_eq_sqrt_three] :
      Real.sqrt 3 = pfThreeByThreeEigval * (12 : ℝ) ^ ((1 : ℝ) / 4))
  · rw [pfThreeByThreeMatrix_mulVec_two, Pi.smul_apply, smul_eq_mul,
      pfThreeByThreeEigvec_one, pfThreeByThreeEigvec_two]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact_mod_cast (by linarith [two_mul_eigval_eq] :
      (1 / 2 : ℝ) * (12 : ℝ) ^ ((1 : ℝ) / 4) = pfThreeByThreeEigval * 1)

/-- The real part `Re(pfThreeByThreeMatrix)` shares the exact same right eigenvector
`pfThreeByThreeEigvec` and eigenvalue `pfThreeByThreeEigval` (Section VI, line 547). -/
theorem pfThreeByThreeMatrix_re_mulVec_eigvec :
    (pfThreeByThreeMatrix.map Complex.re) *ᵥ pfThreeByThreeEigvec =
      pfThreeByThreeEigval • pfThreeByThreeEigvec := by
  apply fin3_eq
  · rw [pfThreeByThreeMatrix_re_mulVec_zero, Pi.smul_apply, smul_eq_mul,
      pfThreeByThreeEigvec_one, pfThreeByThreeEigvec_zero]
    linarith [two_mul_eigval_eq]
  · rw [pfThreeByThreeMatrix_re_mulVec_one, Pi.smul_apply, smul_eq_mul,
      pfThreeByThreeEigvec_zero, pfThreeByThreeEigvec_one]
    linarith [twelve_rpow_mul_eigval_eq_sqrt_three]
  · rw [pfThreeByThreeMatrix_re_mulVec_two, Pi.smul_apply, smul_eq_mul,
      pfThreeByThreeEigvec_one, pfThreeByThreeEigvec_two]
    linarith [two_mul_eigval_eq]

/-- Complete eigenvalue and leading-eigenspace classification for `pfThreeByThreeMatrix`:
its eigenvalues are `0`, `λ₁`, and `-λ₁`, and the `λ₁`-eigenspace is spanned by
`pfThreeByThreeEigvec`. -/
theorem pfThreeByThreeMatrix_eigenvalue_cases {μ : ℂ} {z : Fin 3 → ℂ}
    (hz : z ≠ 0) (heig : pfThreeByThreeMatrix *ᵥ z = μ • z) :
    (μ = 0 ∨ μ = (pfThreeByThreeEigval : ℂ) ∨ μ = -(pfThreeByThreeEigval : ℂ)) ∧
      (μ = (pfThreeByThreeEigval : ℂ) →
        ∃ c : ℂ, z = c • (fun i ↦ (pfThreeByThreeEigvec i : ℂ))) := by
  have hr0 : z 1 = μ * z 0 := by
    have h := congrFun heig 0
    simpa [pfThreeByThreeMatrix_mulVec_zero] using h
  have hr1 : Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) * z 0 - Complex.I * z 2 =
      μ * z 1 := by
    have h := congrFun heig 1
    simpa [pfThreeByThreeMatrix_mulVec_one] using h
  have hr2 : (1 / 2 : ℂ) * z 1 = μ * z 2 := by
    have h := congrFun heig 2
    simpa [pfThreeByThreeMatrix_mulVec_two] using h
  have hlam2 : (pfThreeByThreeEigval : ℂ) ^ 2 = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    exact_mod_cast eigval_sq_eq_sqrt_three_div_two
  by_cases hμ0 : μ = 0
  · refine ⟨Or.inl hμ0, fun hμeq ↦ ?_⟩
    exfalso
    have hne : (pfThreeByThreeEigval : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr pfThreeByThreeEigval_pos.ne'
    exact hne (hμeq.symm.trans hμ0)
  · have hz2 : z 2 = (1 / 2 : ℂ) * z 0 := by
      apply mul_left_cancel₀ hμ0
      calc
        μ * z 2 = (1 / 2 : ℂ) * z 1 := hr2.symm
        _ = (1 / 2 : ℂ) * (μ * z 0) := by rw [hr0]
        _ = μ * ((1 / 2 : ℂ) * z 0) := by ring
    have hz0 : z 0 ≠ 0 := by
      intro hz0'
      apply hz
      ext i
      fin_cases i
      · exact hz0'
      · simp [hr0, hz0']
      · simp [hz2, hz0']
    have hquad : μ ^ 2 * z 0 = (pfThreeByThreeEigval : ℂ) ^ 2 * z 0 := by
      have hsub :
          (Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) - Complex.I * (1 / 2 : ℂ)) * z 0 =
            μ ^ 2 * z 0 := by
        calc
          (Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) - Complex.I * (1 / 2 : ℂ)) * z 0
            = Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) * z 0 -
                Complex.I * ((1 / 2 : ℂ) * z 0) := by ring
          _ = Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) * z 0 - Complex.I * z 2 := by
              rw [← hz2]
          _ = μ * z 1 := hr1
          _ = μ * (μ * z 0) := by rw [hr0]
          _ = μ ^ 2 * z 0 := by ring
      have hcoeff :
          Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) - Complex.I * (1 / 2 : ℂ) =
            (pfThreeByThreeEigval : ℂ) ^ 2 := by
        rw [exp_I_mul_pi_div_six, hlam2]
        ring
      rw [hcoeff] at hsub
      exact hsub.symm
    have hμsq : μ ^ 2 = (pfThreeByThreeEigval : ℂ) ^ 2 := mul_right_cancel₀ hz0 hquad
    have hcases : μ = (pfThreeByThreeEigval : ℂ) ∨ μ = -(pfThreeByThreeEigval : ℂ) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp hμsq
    refine ⟨Or.inr hcases, fun hμeq ↦ ?_⟩
    refine ⟨z 0 / 2, ?_⟩
    apply fin3_eq
    · simp only [Pi.smul_apply, smul_eq_mul, pfThreeByThreeEigvec_zero]
      push_cast; ring
    · simp only [Pi.smul_apply, smul_eq_mul, pfThreeByThreeEigvec_one]
      have h2l : (((12 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) = 2 * (pfThreeByThreeEigval : ℂ) := by
        exact_mod_cast two_mul_eigval_eq.symm
      rw [hr0, hμeq, h2l]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul, pfThreeByThreeEigvec_two]
      rw [hz2]
      push_cast; ring

/-- Characteristic polynomial of `pfThreeByThreeMatrix`: `X * (X - λ₁) * (X + λ₁)`. -/
theorem pfThreeByThreeMatrix_charpoly :
    pfThreeByThreeMatrix.charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (pfThreeByThreeEigval : ℂ)) *
        (Polynomial.X + Polynomial.C (pfThreeByThreeEigval : ℂ)) := by
  have hlam2 : (pfThreeByThreeEigval : ℂ) ^ 2 = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    exact_mod_cast eigval_sq_eq_sqrt_three_div_two
  have hcoeff :
      Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) - Complex.I * (1 / 2 : ℂ) =
        (pfThreeByThreeEigval : ℂ) ^ 2 := by
    rw [exp_I_mul_pi_div_six, hlam2]
    ring
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, pfThreeByThreeMatrix_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceEq, ↓reduceIte,
    map_zero, map_one, map_neg, sub_zero, zero_sub, zero_mul, mul_zero, add_zero, neg_neg]
  calc
    Polynomial.X * Polynomial.X * Polynomial.X -
        Polynomial.X * Polynomial.C Complex.I * -Polynomial.C (1 / 2) -
        -1 * -Polynomial.C (Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) * Polynomial.X
      = Polynomial.X ^ 3 -
          Polynomial.X * (Polynomial.C (Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) -
            Polynomial.C Complex.I * Polynomial.C (1 / 2)) := by ring
    _ = Polynomial.X ^ 3 -
          Polynomial.X *
            Polynomial.C (Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) -
              Complex.I * (1 / 2 : ℂ)) := by rw [← map_mul, ← map_sub]
    _ = _ := by rw [hcoeff, map_pow]; ring

/-- `pfThreeByThreeEigval` is an algebraically simple root of the characteristic polynomial of
`pfThreeByThreeMatrix`. -/
theorem pfThreeByThreeMatrix_rootMultiplicity_eigval :
    pfThreeByThreeMatrix.charpoly.rootMultiplicity (pfThreeByThreeEigval : ℂ) = 1 := by
  set r : ℂ := (pfThreeByThreeEigval : ℂ)
  have hr0 : r ≠ 0 := Complex.ofReal_ne_zero.mpr pfThreeByThreeEigval_pos.ne'
  have hp1 : Polynomial.X * (Polynomial.X - Polynomial.C r) ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero r)
  have hp2 : Polynomial.X + Polynomial.C r ≠ 0 := by
    simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-r)
  have hzeroX : Polynomial.X.rootMultiplicity r = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simp [hr0])
  have hzeroAdd : (Polynomial.X + Polynomial.C r).rootMultiplicity r = 0 := by
    apply Polynomial.rootMultiplicity_eq_zero
    rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, ← two_mul]
    exact mul_ne_zero two_ne_zero hr0
  rw [pfThreeByThreeMatrix_charpoly, Polynomial.rootMultiplicity_mul (mul_ne_zero hp1 hp2),
    Polynomial.rootMultiplicity_mul hp1, hzeroX, Polynomial.rootMultiplicity_X_sub_C,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hzeroAdd]

/-- `pfThreeByThreeMatrix` satisfies the weak Perron–Frobenius property: `λ₁ = (3 / 4)^(1 / 4)`
is a simple positive eigenvalue with strictly positive right eigenvector `pfThreeByThreeEigvec`
and every eigenvalue `μ` satisfies `‖μ‖ ≤ λ₁`. -/
theorem pfThreeByThreeMatrix_hasWeakPerronFrobenius :
    HasWeakPerronFrobenius pfThreeByThreeMatrix := by
  rw [hasWeakPerronFrobenius_def]
  refine ⟨pfThreeByThreeEigval, pfThreeByThreeEigvec, pfThreeByThreeEigval_pos,
    pfThreeByThreeEigvec_pos, pfThreeByThreeMatrix_mulVec_eigvec,
    pfThreeByThreeMatrix_rootMultiplicity_eigval, ?_, ?_⟩
  · intro μ z hz heig
    rcases (pfThreeByThreeMatrix_eigenvalue_cases hz heig).1 with rfl | rfl | rfl
    · simp [pfThreeByThreeEigval_pos.le]
    · simp [abs_of_pos pfThreeByThreeEigval_pos]
    · simp [abs_of_pos pfThreeByThreeEigval_pos]
  · intro z heig
    by_cases hz : z = 0
    · exact ⟨0, by simp [hz]⟩
    · exact (pfThreeByThreeMatrix_eigenvalue_cases hz heig).2 rfl

/-- `pfThreeByThreeMatrix` does NOT satisfy the strong Perron–Frobenius property because
`-(3 / 4)^(1 / 4)` is also an eigenvalue of equal modulus `λ₁` (with eigenvector
`(2, -12^(1 / 4), 1)^T`). -/
theorem pfThreeByThreeMatrix_not_hasStrongPerronFrobenius :
    ¬ HasStrongPerronFrobenius pfThreeByThreeMatrix := by
  intro h
  rw [hasStrongPerronFrobenius_def] at h
  rcases h with ⟨lam₁, v₁, hpos, hvpos, heig, _, hstrict, _⟩
  have hvne : (fun i ↦ (v₁ i : ℂ)) ≠ 0 := by
    intro hv0
    have h0 : v₁ 0 = 0 := Complex.ofReal_eq_zero.mp (congrFun hv0 0)
    exact (hvpos 0).ne' h0
  have hlam : lam₁ = pfThreeByThreeEigval := by
    rcases (pfThreeByThreeMatrix_eigenvalue_cases hvne heig).1 with h0 | h1 | h2
    · exfalso
      have h0' : lam₁ = 0 := by exact_mod_cast h0
      linarith
    · exact_mod_cast h1
    · exfalso
      have h2' : lam₁ = -pfThreeByThreeEigval := by exact_mod_cast h2
      linarith [pfThreeByThreeEigval_pos]
  let zNeg : Fin 3 → ℂ := fun i ↦ ((![2, -(12 : ℝ) ^ ((1 : ℝ) / 4), 1] i : ℝ) : ℂ)
  have hzNeg0 : zNeg 0 = 2 := by simp [zNeg]
  have hzNeg1 : zNeg 1 = -(((12 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) := by
    dsimp [zNeg]; push_cast; rfl
  have hzNeg2 : zNeg 2 = 1 := by simp [zNeg]
  have hzne : zNeg ≠ 0 := by
    intro hz0
    have h0 := congrFun hz0 0
    rw [hzNeg0] at h0
    norm_num at h0
  have heigNeg : pfThreeByThreeMatrix *ᵥ zNeg = (-(pfThreeByThreeEigval : ℂ)) • zNeg := by
    apply fin3_eq
    · rw [pfThreeByThreeMatrix_mulVec_zero, Pi.smul_apply, smul_eq_mul, hzNeg1, hzNeg0]
      exact_mod_cast (by linarith [two_mul_eigval_eq] :
        -((12 : ℝ) ^ ((1 : ℝ) / 4)) = -pfThreeByThreeEigval * 2)
    · rw [pfThreeByThreeMatrix_mulVec_one, Pi.smul_apply, smul_eq_mul,
        hzNeg0, hzNeg1, hzNeg2, exp_I_mul_pi_div_six]
      push_cast
      rw [pf_mid_re]
      exact_mod_cast (by linarith [twelve_rpow_mul_eigval_eq_sqrt_three] :
        Real.sqrt 3 = -pfThreeByThreeEigval * -((12 : ℝ) ^ ((1 : ℝ) / 4)))
    · rw [pfThreeByThreeMatrix_mulVec_two, Pi.smul_apply, smul_eq_mul, hzNeg1, hzNeg2]
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
      exact_mod_cast (by linarith [two_mul_eigval_eq] :
        (1 / 2 : ℝ) * -((12 : ℝ) ^ ((1 : ℝ) / 4)) = -pfThreeByThreeEigval * 1)
  have hneLam : -(pfThreeByThreeEigval : ℂ) ≠ (lam₁ : ℂ) := by
    intro heq
    have heq' : -pfThreeByThreeEigval = lam₁ := by exact_mod_cast heq
    linarith [pfThreeByThreeEigval_pos]
  have hlt := hstrict (-(pfThreeByThreeEigval : ℂ)) zNeg hzne heigNeg hneLam
  rw [norm_neg, Complex.norm_of_nonneg pfThreeByThreeEigval_pos.le, hlam] at hlt
  exact lt_irrefl _ hlt

private lemma pf_shift_mulVec {μ : ℂ} {z : Fin 3 → ℂ}
    (heig : (pfThreeByThreeMatrix + 1) *ᵥ z = μ • z) :
    pfThreeByThreeMatrix *ᵥ z = (μ - 1) • z := by
  have h1 : pfThreeByThreeMatrix *ᵥ z + z = μ • z := by
    simpa [Matrix.add_mulVec, Matrix.one_mulVec] using heig
  ext i
  have hi := congrFun h1 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linear_combination hi

/-- Shifting `pfThreeByThreeMatrix` by `I₃` yields `pfThreeByThreeMatrix + 1`, which satisfies
the strong Perron–Frobenius property with leading eigenvalue `1 + (3 / 4)^(1 / 4)` and right
eigenvector `pfThreeByThreeEigvec`. -/
theorem pfThreeByThreeMatrix_add_one_hasStrongPerronFrobenius :
    HasStrongPerronFrobenius (pfThreeByThreeMatrix + 1) := by
  rw [hasStrongPerronFrobenius_def]
  refine ⟨1 + pfThreeByThreeEigval, pfThreeByThreeEigvec,
    by linarith [pfThreeByThreeEigval_pos], pfThreeByThreeEigvec_pos, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.add_mulVec, Matrix.one_mulVec, pfThreeByThreeMatrix_mulVec_eigvec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_one]
    ring
  · have hmult := Matrix.rootMultiplicity_charpoly_add_smul_one
      pfThreeByThreeMatrix (1 : ℂ) (pfThreeByThreeEigval : ℂ)
    simpa [one_smul, add_comm, Complex.ofReal_add, Complex.ofReal_one] using
      hmult.trans pfThreeByThreeMatrix_rootMultiplicity_eigval
  · intro μ z hz heig hne
    rcases (pfThreeByThreeMatrix_eigenvalue_cases hz (pf_shift_mulVec heig)).1 with h0 | h1 | h2
    · have hμ1 : μ = 1 := sub_eq_zero.mp h0
      rw [hμ1, norm_one]
      linarith [pfThreeByThreeEigval_pos]
    · exfalso
      apply hne
      have hμ1 : μ = 1 + (pfThreeByThreeEigval : ℂ) := sub_eq_iff_eq_add'.mp h1
      simpa [Complex.ofReal_add, Complex.ofReal_one] using hμ1
    · have hμ1 : μ = ((1 - pfThreeByThreeEigval : ℝ) : ℂ) := by
        have h' : μ = 1 - (pfThreeByThreeEigval : ℂ) := sub_eq_iff_eq_add'.mp h2
        simpa [Complex.ofReal_sub, Complex.ofReal_one] using h'
      rw [hμ1, Complex.norm_of_nonneg (by linarith [eigval_lt_one])]
      linarith [pfThreeByThreeEigval_pos]
  · intro z heig
    have hshift : pfThreeByThreeMatrix *ᵥ z = (pfThreeByThreeEigval : ℂ) • z := by
      simpa [Complex.ofReal_add, Complex.ofReal_one] using pf_shift_mulVec heig
    by_cases hz : z = 0
    · exact ⟨0, by simp [hz]⟩
    · exact (pfThreeByThreeMatrix_eigenvalue_cases hz hshift).2 rfl

end ThreeByThreeExample

section HermitianTwoByTwo

/-- General $2 \times 2$ Hermitian complex weight matrix (Appendix D, Eq. (D1)). -/
noncomputable def hermitianTwoByTwoParam (a b c φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    match i.1, j.1 with
    | 0, 0 => (a : ℂ)
    | 0, 1 => (b : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    | 1, 0 => (b : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))
    | 1, 1 => (c : ℂ)
    | _, _ => 0

theorem hermitianTwoByTwoParam_def (a b c φ : ℝ) :
    hermitianTwoByTwoParam a b c φ =
      Matrix.of fun i j : Fin 2 ↦
        match i.1, j.1 with
        | 0, 0 => (a : ℂ)
        | 0, 1 => (b : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
        | 1, 0 => (b : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))
        | 1, 1 => (c : ℂ)
        | _, _ => 0 := by
  unfold hermitianTwoByTwoParam; rfl

@[simp]
theorem hermitianTwoByTwoParam_apply (a b c φ : ℝ) (i j : Fin 2) :
    hermitianTwoByTwoParam a b c φ i j =
      match i.1, j.1 with
      | 0, 0 => (a : ℂ)
      | 0, 1 => (b : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
      | 1, 0 => (b : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))
      | 1, 1 => (c : ℂ)
      | _, _ => 0 := by
  unfold hermitianTwoByTwoParam; rfl

/-- `hermitianTwoByTwoParam a b c φ` is Hermitian for all real `a, b, c, φ`. -/
theorem hermitianTwoByTwoParam_isHermitian (a b c φ : ℝ) :
    (hermitianTwoByTwoParam a b c φ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, ← Complex.exp_conj]

/-- Exact largest eigenvalue `(1 / 2) * (a + c + √((a - c)^2 + 4 * b^2))` of
`hermitianTwoByTwoParam a b c φ` (repaired Appendix D, Eq. (D2)). -/
noncomputable def hermitianTwoByTwoMaxEigval (a b c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (a + c + Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2))

theorem hermitianTwoByTwoMaxEigval_def (a b c : ℝ) :
    hermitianTwoByTwoMaxEigval a b c =
      (1 / 2 : ℝ) * (a + c + Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2)) := by
  unfold hermitianTwoByTwoMaxEigval; rfl

/-- Counterexample at `a = 1, b = 1, c = 2` showing that the compiled Eq. (D2) formula
`(1 / 2) * (a + c * √((a - c)^2 + 4 * b^2))` differs from the exact largest eigenvalue
`(1 / 2) * (a + c + √((a - c)^2 + 4 * b^2))`. -/
theorem erratum_eqD2_counterexample :
    hermitianTwoByTwoMaxEigval 1 1 2 = (3 + Real.sqrt 5) / 2 ∧
      (1 / 2 : ℝ) * (1 + 2 * Real.sqrt ((1 - 2) ^ 2 + 4 * 1 ^ 2)) = (1 + 2 * Real.sqrt 5) / 2 ∧
      hermitianTwoByTwoMaxEigval 1 1 2 ≠
        (1 / 2 : ℝ) * (1 + 2 * Real.sqrt ((1 - 2) ^ 2 + 4 * 1 ^ 2)) := by
  have h1 : hermitianTwoByTwoMaxEigval 1 1 2 = (3 + Real.sqrt 5) / 2 := by
    rw [hermitianTwoByTwoMaxEigval_def]
    norm_num
    ring
  have h2 : (1 / 2 : ℝ) * (1 + 2 * Real.sqrt ((1 - 2) ^ 2 + 4 * 1 ^ 2)) =
      (1 + 2 * Real.sqrt 5) / 2 := by
    norm_num
    ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have hsqrt : 2 < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num : (2 : ℝ) ^ 2 < 5)
  linarith

private lemma exp_I_mul_neg_I (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  have hzero : Complex.I * (φ : ℂ) + -Complex.I * (φ : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero]

/-- Every real eigenvalue `μ` of `hermitianTwoByTwoParam a b c φ` satisfies
`μ ≤ hermitianTwoByTwoMaxEigval a b c`, confirming that `hermitianTwoByTwoMaxEigval` is indeed
the largest eigenvalue (Appendix D, repaired Eq. (D2)). -/
theorem hermitianTwoByTwoParam_eigenvalues_le_maxEigval (a b c φ μ : ℝ) {v : Fin 2 → ℂ}
    (hv : v ≠ 0) (heig : hermitianTwoByTwoParam a b c φ *ᵥ v = (μ : ℂ) • v) :
    μ ≤ hermitianTwoByTwoMaxEigval a b c := by
  have hr0 : ((μ : ℂ) - (a : ℂ)) * v 0 =
      (b : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) * v 1 := by
    have h := congrFun heig 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      hermitianTwoByTwoParam_apply, Fin.val_zero, Fin.val_one] at h
    linear_combination -h
  have hr1 : ((μ : ℂ) - (c : ℂ)) * v 1 =
      (b : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) * v 0 := by
    have h := congrFun heig 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      hermitianTwoByTwoParam_apply, Fin.val_zero, Fin.val_one] at h
    linear_combination -h
  have hcharC : ((μ : ℂ) - (a : ℂ)) * ((μ : ℂ) - (c : ℂ)) = (b : ℂ) ^ 2 := by
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> simp [hv0, h1])
      rw [hv0, mul_zero] at hr0 hr1
      have hμc : (μ : ℂ) - (c : ℂ) = 0 := (mul_eq_zero.mp hr1).resolve_right hv1
      have hb0 : (b : ℂ) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hr0.symm).resolve_right hv1)).resolve_right
          (Complex.exp_ne_zero _)
      simp [hμc, hb0]
    · by_cases hv1 : v 1 = 0
      · rw [hv1, mul_zero] at hr0 hr1
        have hμa : (μ : ℂ) - (a : ℂ) = 0 := (mul_eq_zero.mp hr0).resolve_right hv0
        have hb0 : (b : ℂ) = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp hr1.symm).resolve_right hv0)).resolve_right
            (Complex.exp_ne_zero _)
        simp [hμa, hb0]
      · apply mul_right_cancel₀ (mul_ne_zero hv0 hv1)
        calc
          ((μ : ℂ) - (a : ℂ)) * ((μ : ℂ) - (c : ℂ)) * (v 0 * v 1)
            = (((μ : ℂ) - (a : ℂ)) * v 0) * (((μ : ℂ) - (c : ℂ)) * v 1) := by ring
          _ = ((b : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) * v 1) *
                ((b : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) * v 0) := by rw [hr0, hr1]
          _ = (b : ℂ) ^ 2 *
                (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) *
                (v 0 * v 1) := by ring
          _ = (b : ℂ) ^ 2 * (v 0 * v 1) := by rw [exp_I_mul_neg_I, mul_one]
  have hchar : (μ - a) * (μ - c) = b ^ 2 := by exact_mod_cast hcharC
  have hsq : (2 * μ - (a + c)) ^ 2 = (a - c) ^ 2 + 4 * b ^ 2 := by
    linear_combination 4 * hchar
  have hle : 2 * μ - (a + c) ≤ Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2) :=
    Real.le_sqrt_of_sq_le hsq.le
  rw [hermitianTwoByTwoMaxEigval_def]
  linarith

/-- Right eigenvector corresponding to `hermitianTwoByTwoMaxEigval a b c` for `b ≠ 0`
(Appendix D, Eq. (D3)). -/
noncomputable def hermitianTwoByTwoMaxEigvec (a b c φ : ℝ) : Fin 2 → ℂ :=
  ![(Complex.exp (Complex.I * (φ : ℂ)) *
      ((a - c + Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2) : ℝ) : ℂ)) / (2 * (b : ℂ)), 1]

theorem hermitianTwoByTwoMaxEigvec_def (a b c φ : ℝ) :
    hermitianTwoByTwoMaxEigvec a b c φ =
      ![(Complex.exp (Complex.I * (φ : ℂ)) *
          ((a - c + Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2) : ℝ) : ℂ)) / (2 * (b : ℂ)), 1] := by
  unfold hermitianTwoByTwoMaxEigvec; rfl

/-- For `b ≠ 0`, `hermitianTwoByTwoMaxEigvec a b c φ` is a right eigenvector of
`hermitianTwoByTwoParam a b c φ` with eigenvalue `hermitianTwoByTwoMaxEigval a b c` (Eq. (D3)). -/
theorem hermitianTwoByTwoParam_mulVec_maxEigvec {a b c φ : ℝ} (hb : b ≠ 0) :
    hermitianTwoByTwoParam a b c φ *ᵥ hermitianTwoByTwoMaxEigvec a b c φ =
      (hermitianTwoByTwoMaxEigval a b c : ℂ) • hermitianTwoByTwoMaxEigvec a b c φ := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have h2bC : (2 : ℂ) * (b : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hbC
  set D : ℝ := Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2)
  have hDsq : D ^ 2 = (a - c) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  ext i
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      hermitianTwoByTwoParam_apply, hermitianTwoByTwoMaxEigvec_def, hermitianTwoByTwoMaxEigval_def,
      Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    apply mul_left_cancel₀ h2bC
    have hpoly :
        (a : ℂ) * ((a - c + D : ℝ) : ℂ) + (2 : ℂ) * (b : ℂ) * (b : ℂ) =
          ((1 / 2 : ℝ) * (a + c + D) : ℝ) * ((a - c + D : ℝ) : ℂ) := by
      have hpolyR :
          a * (a - c + D) + 2 * b * b = (1 / 2 : ℝ) * (a + c + D) * (a - c + D) := by
        linear_combination -(1 / 2 : ℝ) * hDsq
      exact_mod_cast hpolyR
    calc
      (2 : ℂ) * (b : ℂ) *
          ((a : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * ((a - c + D : ℝ) : ℂ) /
            ((2 : ℂ) * (b : ℂ))) +
            (b : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
        = Complex.exp (Complex.I * (φ : ℂ)) *
            ((a : ℂ) * ((a - c + D : ℝ) : ℂ) + (2 : ℂ) * (b : ℂ) * (b : ℂ)) := by
          field_simp [h2bC]
      _ = Complex.exp (Complex.I * (φ : ℂ)) *
            (((1 / 2 : ℝ) * (a + c + D) : ℝ) * ((a - c + D : ℝ) : ℂ)) := by
          rw [hpoly]
      _ = (2 : ℂ) * (b : ℂ) *
            (((1 / 2 : ℝ) * (a + c + D) : ℝ) *
              (Complex.exp (Complex.I * (φ : ℂ)) * ((a - c + D : ℝ) : ℂ) /
                ((2 : ℂ) * (b : ℂ)))) := by
          field_simp [h2bC]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      hermitianTwoByTwoParam_apply, hermitianTwoByTwoMaxEigvec_def, hermitianTwoByTwoMaxEigval_def,
      Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    calc
      (b : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
          (Complex.exp (Complex.I * (φ : ℂ)) * ((a - c + D : ℝ) : ℂ) / ((2 : ℂ) * (b : ℂ))) +
          (c : ℂ)
        = (b : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) *
            ((a - c + D : ℝ) : ℂ) / ((2 : ℂ) * (b : ℂ)) + (c : ℂ) := by ring
      _ = (((1 / 2 : ℝ) * (a + c + D) : ℝ) : ℂ) := by
          rw [exp_I_mul_neg_I, mul_one]
          field_simp [hbC]
          push_cast; ring

/-- For `0 < b` and phase `φ = 0`, every entry of `hermitianTwoByTwoMaxEigvec a b c 0` is real
and strictly positive (Appendix D, line 801). -/
theorem hermitianTwoByTwoParam_pos_eigvec_at_zero {a b c : ℝ} (hb : 0 < b) (i : Fin 2) :
    (hermitianTwoByTwoMaxEigvec a b c 0 i).im = 0 ∧
      0 < (hermitianTwoByTwoMaxEigvec a b c 0 i).re := by
  rw [hermitianTwoByTwoMaxEigvec_def]
  have hnum : 0 < a - c + Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2) := by
    have hsq : (-(a - c)) ^ 2 < (a - c) ^ 2 + 4 * b ^ 2 := by
      have hb2 : 0 < 4 * b ^ 2 := by positivity
      linarith [show (-(a - c)) ^ 2 = (a - c) ^ 2 by ring]
    linarith [Real.lt_sqrt_of_sq_lt hsq]
  have h0 :
      (Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) *
          ((a - c + Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2) : ℝ) : ℂ)) / (2 * (b : ℂ)) =
        (((a - c + Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2)) / (2 * b) : ℝ) : ℂ) := by
    simp [Complex.ofReal_div]
  revert i
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · simp only [Matrix.cons_val_zero, h0, Complex.ofReal_im, Complex.ofReal_re, true_and]
    exact div_pos hnum (by positivity)
  · simp

/-- No $2 \times 2$ Hermitian matrix with `(W 0 1).im ≠ 0` can satisfy the weak
Perron–Frobenius property (Appendix D). -/
theorem not_hasWeakPerronFrobenius_two_by_two_of_isHermitian
    {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.IsHermitian) (hIm : (W 0 1).im ≠ 0) :
    ¬ HasWeakPerronFrobenius W := by
  intro hWeak
  rw [hasWeakPerronFrobenius_def] at hWeak
  rcases hWeak with ⟨lam₁, v₁, _, hvpos, heig, _, _⟩
  have hdiag : (W 0 0).im = 0 := by
    have h00 : star (W 0 0) = W 0 0 := hW.apply 0 0
    have him := congrArg Complex.im h00
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hr0 := congrFun heig 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hr0
  have hrowIm := congrArg Complex.im hr0
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    add_zero, hdiag, zero_mul, zero_add] at hrowIm
  exact mul_ne_zero hIm (hvpos 1).ne' hrowIm

/-- No $2 \times 2$ Hermitian matrix with `(W 0 1).im ≠ 0` can satisfy the strong
Perron–Frobenius property (Appendix D). -/
theorem not_hasStrongPerronFrobenius_two_by_two_of_isHermitian
    {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.IsHermitian) (hIm : (W 0 1).im ≠ 0) :
    ¬ HasStrongPerronFrobenius W :=
  fun hStrong ↦ not_hasWeakPerronFrobenius_two_by_two_of_isHermitian hW hIm hStrong.toWeak

end HermitianTwoByTwo

end

end Papers.arxiv_2212_06257
