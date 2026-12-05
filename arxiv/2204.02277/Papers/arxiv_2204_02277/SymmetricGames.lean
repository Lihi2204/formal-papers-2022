module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dimou, "An Introduction to Complex
   Game Theory", arXiv:2204.02277 (v1), https://arxiv.org/abs/2204.02277, DOI:
   https://doi.org/10.48550/arXiv.2204.02277. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02277.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2204_02277.EqualizingStrategies
import Papers.arxiv_2204_02277.MinimaxTheorem
import Papers.arxiv_2204_02277.SecurityLevels
import Papers.arxiv_2204_02277.StrategyPolytope

/-!
# Section 9: Games of Common Argument and Symmetric Games (`arXiv:2204.02277v1`)

This module formalizes Section 9 (*Games of common argument and Symmetric games*) of Nick Dimou,
*An Introduction to Complex Game Theory* (`arXiv:2204.02277v1`), under standard Lean axioms,
together with concrete non-degenerate joint witnesses on canonical `Matrix` and `Complex`
carriers:

1. **Common-argument bridge and skew-Hermitian payoff antisymmetry**:
   `matrixComplexNormalFormGame` has common argument whenever $\alpha = \beta$, every symmetric
   complex game is square and of common argument, and skew-Hermiticity $A = -A^*$ implies
   $\mathrm{Re}(z^* A w) = -\mathrm{Re}(w^* A z)$ and $\mathrm{Re}(z^* A z) = 0$.
2. **Domination symmetry (Proposition 9.6)**: in a symmetric complex game $G_{\mathcal{C}}(A)$,
   row $k$ is weakly (resp. strictly) dominated by row $l$ (or by a pair of rows / mixed strategy)
   if and only if column $k$ is weakly (resp. strictly) dominated by column $l$ (or by the same
   pair of columns / mixed strategy).
3. **Optimal strategies, Nash equilibrium symmetry, and fairness (Theorem 9.7)**: in a symmetric
   complex game $G_{\mathcal{C}}(A)$, players $I$ and $II$ share the same optimal strategies, any
   complex Nash equilibrium $(z_0, w_0)$ yields equilibria $(w_0, z_0)$, $(z_0, z_0)$, and
   $(w_0, w_0)$, and the game is fair ($v_A = 0$).
4. **Concrete non-degenerate witnesses**: a non-zero, non-real $3 \times 3$ skew-Hermitian
   symmetric game (`symmetricExampleMatrix`) exhibiting genuine weak (non-strict) row/column
   domination and fairness, and a non-real $2 \times 2$ complex game
   (`smallestEqualizingExampleMatrix`) achieving `IsSmallestEqualizingArgument` at
   $\gamma_0 = \arctan(1/2)$ with strict pure duality gap $\underline{h} < \overline{h}$ and
   equalizing complex Nash equilibrium value $v_A = 3/5$.

## Main declarations

- `Papers.arxiv_2204_02277.hasCommonArgument_matrixComplexNormalFormGame_of_eq`
- `Papers.arxiv_2204_02277.IsSymmetricComplexGame.isSquareComplexGame`
- `Papers.arxiv_2204_02277.IsSymmetricComplexGame.hasCommonArgument`
- `Papers.arxiv_2204_02277.complexPayoff_swap_of_skewHermitian`
- `Papers.arxiv_2204_02277.complexPayoff_self_eq_zero_of_skewHermitian`
- `rowWeaklyDominatedByRow_iff_colWeaklyDominatedByCol_of_isSymmetricComplexGame`
- `rowStrictlyDominatedByRow_iff_colStrictlyDominatedByCol_of_isSymmetricComplexGame`
- `rowWeaklyDominatedByPair_iff_colWeaklyDominatedByPair_of_isSymmetricComplexGame`
- `rowStrictlyDominatedByPair_iff_colStrictlyDominatedByPair_of_isSymmetricComplexGame`
- `rowWeaklyDominatedByMixed_iff_colWeaklyDominatedByMixed_of_isSymmetricComplexGame`
- `rowStrictlyDominatedByMixed_iff_colStrictlyDominatedByMixed_of_isSymmetricComplexGame`
- `Papers.arxiv_2204_02277.isComplexNashEquilibrium_comm_of_isSymmetricComplexGame`
- `Papers.arxiv_2204_02277.isComplexNashEquilibrium_symm_and_diag_of_isSymmetricComplexGame`
- `Papers.arxiv_2204_02277.isFairComplexGame_of_isSymmetricComplexGame`
- `Papers.arxiv_2204_02277.isOptimalStrategyI_iff_isOptimalStrategyII_of_isSymmetricComplexGame`
- `Papers.arxiv_2204_02277.symmetricExampleMatrix`
- `Papers.arxiv_2204_02277.exists_nontrivial_symmetricComplexGame_with_domination`
- `Papers.arxiv_2204_02277.smallestEqualizingExampleMatrix`
- `Papers.arxiv_2204_02277.exists_nontrivial_isSmallestEqualizingArgument`

## Source correspondence

- `main.tex` lines 1264–1279: Section 9 definitions (common
  argument, fair, square, skew-Hermitian, and symmetric complex games ).
- `main.tex` lines 1281–1302: Proposition 9.6 (equivalence of weak
  and strict row/column domination in symmetric complex games).
- `main.tex` lines 1303–1333: Theorem 9.7 (optimal-strategy
  symmetry, equilibrium symmetry and diagonalization, and fairness $v_A = 0$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_02277

open scoped ComplexConjugate Matrix

/-! ### Common-argument bridge and skew-Hermitian payoff antisymmetry (`main.tex` 1264–1279) -/

/-- A two-player zero-sum complex matrix game with equal strategy arguments $\alpha_1 = \alpha_2 =
\alpha$ is a finite complex game of common argument $\alpha$. -/
theorem hasCommonArgument_matrixComplexNormalFormGame_of_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (α : ℝ) :
    HasCommonArgument (matrixComplexNormalFormGame A α α) ![α, α] α := by
  rw [hasCommonArgument_iff]
  exact ⟨Fin.forall_fin_two.mpr ⟨rfl, rfl⟩, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩

/-- Every symmetric complex game is a square complex game ($n \ge 2$). -/
theorem IsSymmetricComplexGame.isSquareComplexGame {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {α β : ℝ} (h : IsSymmetricComplexGame A α β) : IsSquareComplexGame A :=
  isSquareComplexGame_iff.mpr ⟨rfl,
    (isSkewHermitianComplexGame_iff.mp (isSymmetricComplexGame_iff.mp h).1).1⟩

/-- Every symmetric complex game $G_{\mathcal{C}}(A)$ with arguments $(\alpha, \beta)$ has common
argument $\alpha$ as a `ComplexNormalFormGame 2`. -/
theorem IsSymmetricComplexGame.hasCommonArgument {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {α β : ℝ} (h : IsSymmetricComplexGame A α β) :
    HasCommonArgument (matrixComplexNormalFormGame A α β) ![α, β] α := by
  obtain ⟨-, hαβ, -, -⟩ := isSymmetricComplexGame_iff.mp h
  subst hαβ
  exact hasCommonArgument_matrixComplexNormalFormGame_of_eq A α

/-- For a skew-Hermitian matrix $A = -A^*$, swapping the two players negates the complex payoff:
$\mathrm{Re}(z^* A w) = -\mathrm{Re}(w^* A z)$. -/
theorem complexPayoff_swap_of_skewHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A = -Aᴴ) (z w : Fin n → ℂ) :
    complexPayoff A z w = -complexPayoff A w z := by
  calc
    complexPayoff A z w = realInner z (A *ᵥ w) := complexPayoff_eq_realInner A z w
    _ = realInner z ((-Aᴴ) *ᵥ w) := by rw [← hA]
    _ = -realInner z (Aᴴ *ᵥ w) := by rw [Matrix.neg_mulVec, realInner_neg_right]
    _ = -realInner (Aᴴ *ᵥ w) z := by rw [realInner_comm]
    _ = -complexPayoff A w z := by rw [← complexPayoff_eq_realInner_conjTranspose]

/-- For a skew-Hermitian matrix $A = -A^*$, every diagonal payoff vanishes:
$\mathrm{Re}(z^* A z) = 0$. -/
theorem complexPayoff_self_eq_zero_of_skewHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A = -Aᴴ) (z : Fin n → ℂ) :
    complexPayoff A z z = 0 := by
  linarith [complexPayoff_swap_of_skewHermitian hA z z]

/-! ### Proposition 9.6: Row and column domination symmetry (`main.tex` lines 1281–1302) -/

/-- **Proposition 9.6 (weak domination)**: in a symmetric complex game $G_{\mathcal{C}}(A)$, row
$k$ is weakly dominated by row $l$ if and only if column $k$ is weakly dominated by column $l$. -/
theorem rowWeaklyDominatedByRow_iff_colWeaklyDominatedByCol_of_isSymmetricComplexGame {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {α β : ℝ} (hsym : IsSymmetricComplexGame A α β)
    (k l : Fin n) :
    RowWeaklyDominatedByRow A β k l ↔ ColWeaklyDominatedByCol A α k l := by
  obtain ⟨hskew, hαβ, -, -⟩ := isSymmetricComplexGame_iff.mp hsym
  obtain ⟨-, hA⟩ := isSkewHermitianComplexGame_iff.mp hskew
  subst hαβ
  simp only [rowWeaklyDominatedByRow_iff, colWeaklyDominatedByCol_iff,
    complexPayoff_swap_of_skewHermitian hA (Pi.single k 1),
    complexPayoff_swap_of_skewHermitian hA (Pi.single l 1),
    neg_le_neg_iff, neg_lt_neg_iff]

/-- **Proposition 9.6 (strict domination)**: in a symmetric complex game $G_{\mathcal{C}}(A)$, row
$k$ is strictly dominated by row $l$ if and only if column $k$ is strictly dominated by column
$l$. -/
theorem rowStrictlyDominatedByRow_iff_colStrictlyDominatedByCol_of_isSymmetricComplexGame {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {α β : ℝ} (hsym : IsSymmetricComplexGame A α β)
    (k l : Fin n) :
    RowStrictlyDominatedByRow A β k l ↔ ColStrictlyDominatedByCol A α k l := by
  obtain ⟨hskew, hαβ, -, -⟩ := isSymmetricComplexGame_iff.mp hsym
  obtain ⟨-, hA⟩ := isSkewHermitianComplexGame_iff.mp hskew
  subst hαβ
  simp only [rowStrictlyDominatedByRow_iff, colStrictlyDominatedByCol_iff,
    complexPayoff_swap_of_skewHermitian hA (Pi.single k 1),
    complexPayoff_swap_of_skewHermitian hA (Pi.single l 1), neg_lt_neg_iff]

/-- Pair-domination companion to Proposition 9.6 (weak): in a symmetric complex game, row $k$ is
weakly dominated by the convex combination of rows $l_1, l_2$ with weight $t$ if and only if
column $k$ is weakly dominated by columns $l_1, l_2$ with the same weight $t$. -/
theorem rowWeaklyDominatedByPair_iff_colWeaklyDominatedByPair_of_isSymmetricComplexGame {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {α β : ℝ} (hsym : IsSymmetricComplexGame A α β)
    (k l₁ l₂ : Fin n) (t : ℝ) :
    RowWeaklyDominatedByPair A β k l₁ l₂ t ↔ ColWeaklyDominatedByPair A α k l₁ l₂ t := by
  obtain ⟨hskew, hαβ, -, -⟩ := isSymmetricComplexGame_iff.mp hsym
  obtain ⟨-, hA⟩ := isSkewHermitianComplexGame_iff.mp hskew
  subst hαβ
  simp only [rowWeaklyDominatedByPair_iff, colWeaklyDominatedByPair_iff,
    complexPayoff_swap_of_skewHermitian hA (Pi.single k 1),
    complexPayoff_swap_of_skewHermitian hA
      (t • (Pi.single l₁ 1 : Fin n → ℂ) + (1 - t) • (Pi.single l₂ 1 : Fin n → ℂ)),
    neg_le_neg_iff, neg_lt_neg_iff]

/-- Pair-domination companion to Proposition 9.6 (strict): in a symmetric complex game, row $k$ is
strictly dominated by rows $l_1, l_2$ with weight $t$ if and only if column $k$ is strictly
dominated by columns $l_1, l_2$ with weight $t$. -/
theorem rowStrictlyDominatedByPair_iff_colStrictlyDominatedByPair_of_isSymmetricComplexGame
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {α β : ℝ} (hsym : IsSymmetricComplexGame A α β)
    (k l₁ l₂ : Fin n) (t : ℝ) :
    RowStrictlyDominatedByPair A β k l₁ l₂ t ↔ ColStrictlyDominatedByPair A α k l₁ l₂ t := by
  obtain ⟨hskew, hαβ, -, -⟩ := isSymmetricComplexGame_iff.mp hsym
  obtain ⟨-, hA⟩ := isSkewHermitianComplexGame_iff.mp hskew
  subst hαβ
  simp only [rowStrictlyDominatedByPair_iff, colStrictlyDominatedByPair_iff,
    complexPayoff_swap_of_skewHermitian hA (Pi.single k 1),
    complexPayoff_swap_of_skewHermitian hA
      (t • (Pi.single l₁ 1 : Fin n → ℂ) + (1 - t) • (Pi.single l₂ 1 : Fin n → ℂ)),
    neg_lt_neg_iff]

/-- Mixed-domination companion to Proposition 9.6 (weak): in a symmetric complex game, row $k$ is
weakly dominated by mixed strategy $z$ if and only if column $k$ is weakly dominated by $z$. -/
theorem rowWeaklyDominatedByMixed_iff_colWeaklyDominatedByMixed_of_isSymmetricComplexGame
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {α β : ℝ} (hsym : IsSymmetricComplexGame A α β)
    (k : Fin n) (z : Fin n → ℂ) :
    RowWeaklyDominatedByMixed A α β k z ↔ ColWeaklyDominatedByMixed A α β k z := by
  obtain ⟨hskew, hαβ, -, -⟩ := isSymmetricComplexGame_iff.mp hsym
  obtain ⟨-, hA⟩ := isSkewHermitianComplexGame_iff.mp hskew
  subst hαβ
  simp only [rowWeaklyDominatedByMixed_iff, colWeaklyDominatedByMixed_iff,
    complexPayoff_swap_of_skewHermitian hA (Pi.single k 1),
    complexPayoff_swap_of_skewHermitian hA z, neg_le_neg_iff, neg_lt_neg_iff]

/-- Mixed-domination companion to Proposition 9.6 (strict): in a symmetric complex game, row $k$
is strictly dominated by mixed strategy $z$ if and only if column $k$ is strictly dominated by
$z$. -/
theorem rowStrictlyDominatedByMixed_iff_colStrictlyDominatedByMixed_of_isSymmetricComplexGame
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {α β : ℝ} (hsym : IsSymmetricComplexGame A α β)
    (k : Fin n) (z : Fin n → ℂ) :
    RowStrictlyDominatedByMixed A α β k z ↔ ColStrictlyDominatedByMixed A α β k z := by
  obtain ⟨hskew, hαβ, -, -⟩ := isSymmetricComplexGame_iff.mp hsym
  obtain ⟨-, hA⟩ := isSkewHermitianComplexGame_iff.mp hskew
  subst hαβ
  simp only [rowStrictlyDominatedByMixed_iff, colStrictlyDominatedByMixed_iff,
    complexPayoff_swap_of_skewHermitian hA (Pi.single k 1),
    complexPayoff_swap_of_skewHermitian hA z, neg_lt_neg_iff]

/-! ### Theorem 9.7: Optimal strategies, equilibrium symmetry, and fairness (`main.tex` 1303–1333)
-/

/-- In a symmetric complex game $G_{\mathcal{C}}(A)$, $(z_0, w_0)$ is a mixed complex Nash
equilibrium if and only if $(w_0, z_0)$ is a mixed complex Nash equilibrium. -/
theorem isComplexNashEquilibrium_comm_of_isSymmetricComplexGame {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {α β : ℝ} (hsym : IsSymmetricComplexGame A α β)
    (z₀ w₀ : Fin n → ℂ) :
    IsComplexNashEquilibrium A α β z₀ w₀ ↔ IsComplexNashEquilibrium A α β w₀ z₀ := by
  obtain ⟨hskew, hαβ, -, -⟩ := isSymmetricComplexGame_iff.mp hsym
  obtain ⟨-, hA⟩ := isSkewHermitianComplexGame_iff.mp hskew
  subst hαβ
  rw [isComplexNashEquilibrium_iff, isComplexNashEquilibrium_iff]
  constructor
  · rintro ⟨hz₀, hw₀, h⟩
    refine ⟨hw₀, hz₀, fun w hw z hz ↦ ?_⟩
    obtain ⟨h1, h2⟩ := h z hz w hw
    rw [complexPayoff_swap_of_skewHermitian hA z w₀,
      complexPayoff_swap_of_skewHermitian hA z₀ w₀, neg_le_neg_iff] at h1
    rw [complexPayoff_swap_of_skewHermitian hA z₀ w₀,
      complexPayoff_swap_of_skewHermitian hA z₀ w, neg_le_neg_iff] at h2
    exact ⟨h2, h1⟩
  · rintro ⟨hw₀, hz₀, h⟩
    refine ⟨hz₀, hw₀, fun z hz w hw ↦ ?_⟩
    obtain ⟨h1, h2⟩ := h w hw z hz
    rw [complexPayoff_swap_of_skewHermitian hA w z₀,
      complexPayoff_swap_of_skewHermitian hA w₀ z₀, neg_le_neg_iff] at h1
    rw [complexPayoff_swap_of_skewHermitian hA w₀ z₀,
      complexPayoff_swap_of_skewHermitian hA w₀ z, neg_le_neg_iff] at h2
    exact ⟨h2, h1⟩

/-- **Theorem 9.7, part 2**: in a symmetric complex game $G_{\mathcal{C}}(A)$, if $(z_0, w_0)$ is
a complex Nash equilibrium then $(w_0, z_0)$, $(z_0, z_0)$, and $(w_0, w_0)$ are also complex
Nash equilibria. -/
theorem isComplexNashEquilibrium_symm_and_diag_of_isSymmetricComplexGame {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {α β : ℝ} (hsym : IsSymmetricComplexGame A α β)
    {z₀ w₀ : Fin n → ℂ} (heq : IsComplexNashEquilibrium A α β z₀ w₀) :
    IsComplexNashEquilibrium A α β w₀ z₀ ∧
      IsComplexNashEquilibrium A α β z₀ z₀ ∧
      IsComplexNashEquilibrium A α β w₀ w₀ := by
  have hswap : IsComplexNashEquilibrium A α β w₀ z₀ :=
    (isComplexNashEquilibrium_comm_of_isSymmetricComplexGame hsym z₀ w₀).mp heq
  have hcross := isComplexNashEquilibrium_of_cross heq hswap
  exact ⟨hswap, hcross.1, hcross.2.1⟩

/-- **Theorem 9.7, part 3**: every two-player zero-sum symmetric complex game $G_{\mathcal{C}}(A)$
is fair, i.e., its game value satisfies $v_A = 0$. -/
theorem isFairComplexGame_of_isSymmetricComplexGame {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {α β : ℝ} (hsym : IsSymmetricComplexGame A α β) :
    IsFairComplexGame A α β := by
  obtain ⟨hskew, hαβ, hα₀, hα₁⟩ := isSymmetricComplexGame_iff.mp hsym
  obtain ⟨hn, hA⟩ := isSkewHermitianComplexGame_iff.mp hskew
  have : NeZero n := ⟨by omega⟩
  subst hαβ
  obtain ⟨z₀, w₀, heq⟩ := exists_isComplexNashEquilibrium A hα₀ hα₁ hα₀ hα₁
  have hdiag : IsComplexNashEquilibrium A α α z₀ z₀ :=
    (isComplexNashEquilibrium_symm_and_diag_of_isSymmetricComplexGame hsym heq).2.1
  rw [isFairComplexGame_iff,
    gameValue_eq_complexPayoff_of_isComplexNashEquilibrium hα₀ hα₁ hα₀ hα₁ hdiag,
    complexPayoff_self_eq_zero_of_skewHermitian hA]

/-- **Theorem 9.7, part 1**: in a symmetric complex game $G_{\mathcal{C}}(A)$, a strategy $z_0$ is
optimal for player $I$ if and only if it is optimal for player $II$. -/
theorem isOptimalStrategyI_iff_isOptimalStrategyII_of_isSymmetricComplexGame {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {α β : ℝ} (hsym : IsSymmetricComplexGame A α β)
    (z₀ : Fin n → ℂ) :
    IsOptimalStrategyI A α β z₀ ↔ IsOptimalStrategyII A α β z₀ := by
  obtain ⟨hskew, hαβ, hα₀, hα₁⟩ := isSymmetricComplexGame_iff.mp hsym
  obtain ⟨hn, -⟩ := isSkewHermitianComplexGame_iff.mp hskew
  have : NeZero n := ⟨by omega⟩
  subst hαβ
  have hmm := mixedLowerValue_eq_mixedUpperValue A hα₀ hα₁ hα₀ hα₁
  obtain ⟨z₁, w₁, heq₁⟩ := exists_isComplexNashEquilibrium A hα₀ hα₁ hα₀ hα₁
  obtain ⟨hz₁, hw₁⟩ :=
    (isComplexNashEquilibrium_iff_isOptimalStrategy hα₀ hα₁ hα₀ hα₁ hmm).mp heq₁
  constructor
  · intro hI
    have heq :=
      (isComplexNashEquilibrium_iff_isOptimalStrategy hα₀ hα₁ hα₀ hα₁ hmm).mpr ⟨hI, hw₁⟩
    have hswap := (isComplexNashEquilibrium_comm_of_isSymmetricComplexGame hsym z₀ w₁).mp heq
    exact ((isComplexNashEquilibrium_iff_isOptimalStrategy hα₀ hα₁ hα₀ hα₁ hmm).mp hswap).2
  · intro hII
    have heq :=
      (isComplexNashEquilibrium_iff_isOptimalStrategy hα₀ hα₁ hα₀ hα₁ hmm).mpr ⟨hz₁, hII⟩
    have hswap := (isComplexNashEquilibrium_comm_of_isSymmetricComplexGame hsym z₁ z₀).mp heq
    exact ((isComplexNashEquilibrium_iff_isOptimalStrategy hα₀ hα₁ hα₀ hα₁ hmm).mp hswap).1

/-! ### Concrete non-degenerate witnesses -/

/-- Non-zero, non-real $3 \times 3$ skew-Hermitian complex payoff matrix:
$$\begin{pmatrix} i & -1 & -1 + i \\ 1 & i & 1 + i \\ 1 + i & -1 + i & i \end{pmatrix}.$$ -/
def symmetricExampleMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of
    ![![Complex.I, -1, -1 + Complex.I],
      ![1, Complex.I, 1 + Complex.I],
      ![1 + Complex.I, -1 + Complex.I, Complex.I]]

private theorem symmetricExampleMatrix_skewHermitian :
    symmetricExampleMatrix = -symmetricExampleMatrixᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmetricExampleMatrix, Matrix.conjTranspose_apply] <;> ring

private theorem symmetricExampleMatrix_isSymmetric :
    IsSymmetricComplexGame symmetricExampleMatrix (Real.pi / 4) (Real.pi / 4) := by
  rw [isSymmetricComplexGame_iff, isSkewHermitianComplexGame_iff]
  refine ⟨⟨by omega, symmetricExampleMatrix_skewHermitian⟩, rfl, ?_, ?_⟩ <;>
    linarith [Real.pi_pos]

private theorem complexPayoff_single_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) (w : Fin n → ℂ) :
    complexPayoff A (Pi.single i 1) w = (∑ j : Fin n, A i j * w j).re := by
  rw [complexPayoff_def, dotProduct]
  have hterm : (∑ k : Fin m, (star (Pi.single i (1 : ℂ) : Fin m → ℂ) k) * (A *ᵥ w) k) =
      (A *ᵥ w) i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rw [hterm, Matrix.mulVec, dotProduct]

private theorem symmetricExampleMatrix_row0_le_row1 {w : Fin 3 → ℂ}
    (hw : w ∈ mixedStrategySet 3 (Real.pi / 4)) :
    complexPayoff symmetricExampleMatrix (Pi.single 0 1) w ≤
      complexPayoff symmetricExampleMatrix (Pi.single 1 1) w := by
  have hα₀ : (0 : ℝ) < Real.pi / 4 := by linarith [Real.pi_pos]
  have hα₁ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have harg := (mem_mixedStrategySet_iff.mp hw).1
  have h0 : |(w 0).im| ≤ (w 0).re := by
    simpa [Real.tan_pi_div_four] using
      (abs_arg_le_iff_abs_im_le_re_mul_tan hα₀ hα₁).mp (harg 0)
  have h1 : |(w 1).im| ≤ (w 1).re := by
    simpa [Real.tan_pi_div_four] using
      (abs_arg_le_iff_abs_im_le_re_mul_tan hα₀ hα₁).mp (harg 1)
  have h2 : |(w 2).im| ≤ (w 2).re := by
    simpa [Real.tan_pi_div_four] using
      (abs_arg_le_iff_abs_im_le_re_mul_tan hα₀ hα₁).mp (harg 2)
  rw [abs_le] at h0 h1 h2
  rw [complexPayoff_single_left, complexPayoff_single_left, Fin.sum_univ_three,
    Fin.sum_univ_three]
  have ha00 : symmetricExampleMatrix 0 0 = Complex.I := rfl
  have ha01 : symmetricExampleMatrix 0 1 = -1 := rfl
  have ha02 : symmetricExampleMatrix 0 2 = -1 + Complex.I := rfl
  have ha10 : symmetricExampleMatrix 1 0 = 1 := rfl
  have ha11 : symmetricExampleMatrix 1 1 = Complex.I := rfl
  have ha12 : symmetricExampleMatrix 1 2 = 1 + Complex.I := rfl
  rw [ha00, ha01, ha02, ha10, ha11, ha12]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.add_im]
  linarith

/-- Joint non-vacuity witness for Section 9: `symmetricExampleMatrix` is a non-zero, non-real
$3 \times 3$ symmetric complex game at $\alpha = \beta = \frac{\pi}{4}$ in which row $0$ is
weakly (and not strictly) dominated by row $1$, column $0$ is weakly dominated by column $1$
(Proposition 9.6), the game is fair ($v_A = 0$, Theorem 9.7), and its normal-form game has common
argument $\frac{\pi}{4}$. -/
theorem exists_nontrivial_symmetricComplexGame_with_domination :
    symmetricExampleMatrix ≠ 0 ∧
      (symmetricExampleMatrix 0 2).im ≠ 0 ∧
      IsSymmetricComplexGame symmetricExampleMatrix (Real.pi / 4) (Real.pi / 4) ∧
      HasCommonArgument
        (matrixComplexNormalFormGame symmetricExampleMatrix (Real.pi / 4) (Real.pi / 4))
        ![Real.pi / 4, Real.pi / 4] (Real.pi / 4) ∧
      RowWeaklyDominatedByRow symmetricExampleMatrix (Real.pi / 4) 0 1 ∧
      ColWeaklyDominatedByCol symmetricExampleMatrix (Real.pi / 4) 0 1 ∧
      ¬RowStrictlyDominatedByRow symmetricExampleMatrix (Real.pi / 4) 0 1 ∧
      IsFairComplexGame symmetricExampleMatrix (Real.pi / 4) (Real.pi / 4) := by
  have hα₀ : (0 : ℝ) < Real.pi / 4 := by linarith [Real.pi_pos]
  have hα₁ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hsym := symmetricExampleMatrix_isSymmetric
  have hne : symmetricExampleMatrix ≠ 0 := by
    intro h0
    have := congr_fun (congr_fun h0 1) 0
    simp [symmetricExampleMatrix] at this
  have him : (symmetricExampleMatrix 0 2).im ≠ 0 := by
    simp [symmetricExampleMatrix]
  have hrow : RowWeaklyDominatedByRow symmetricExampleMatrix (Real.pi / 4) 0 1 := by
    rw [rowWeaklyDominatedByRow_iff]
    refine ⟨fun j ↦ symmetricExampleMatrix_row0_le_row1
      (pureStrategyVec_mem_mixedStrategySet hα₀ hα₁ j), ⟨⟨0, by decide⟩, ?_⟩⟩
    rw [pureStrategyVec_of_lt (Real.pi / 4) (by decide : (0 : ℕ) < 3),
      complexPayoff_single_left, complexPayoff_single_left, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp [symmetricExampleMatrix]
  have hcol : ColWeaklyDominatedByCol symmetricExampleMatrix (Real.pi / 4) 0 1 :=
    (rowWeaklyDominatedByRow_iff_colWeaklyDominatedByCol_of_isSymmetricComplexGame hsym 0 1).mp
      hrow
  have hnotstrict : ¬RowStrictlyDominatedByRow symmetricExampleMatrix (Real.pi / 4) 0 1 := by
    rw [rowStrictlyDominatedByRow_iff]
    push Not
    obtain ⟨j₀, hj₀⟩ := exists_pureStrategyVec_eq_purePairStrategy (Real.pi / 4) (1 : Fin 3) 0
    refine ⟨j₀, ?_⟩
    rw [hj₀, complexPayoff_single_left, complexPayoff_single_left, Fin.sum_univ_three,
      Fin.sum_univ_three]
    have hb : argParam (Real.pi / 4) = 1 / 2 := by rw [argParam_def, Real.tan_pi_div_four]
    simp only [symmetricExampleMatrix, purePairStrategy_apply, hb, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Pi.single_apply,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, Complex.add_re,
      Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    norm_num
  exact ⟨hne, him, hsym, hsym.hasCommonArgument, hrow, hcol, hnotstrict,
    isFairComplexGame_of_isSymmetricComplexGame hsym⟩

/-- Non-real $2 \times 2$ complex payoff matrix
$\begin{pmatrix} 0 & 1 + i \\ 1 & 0 \end{pmatrix}$ admitting $\gamma_0 = \arctan(1/2)$ as its
smallest equalizing argument. -/
def smallestEqualizingExampleMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 1 + Complex.I], ![1, 0]]

private theorem complexPayoff_smallestEqualizing (z w : Fin 2 → ℂ) :
    complexPayoff smallestEqualizingExampleMatrix z w =
      (conj (z 0) * ((1 + Complex.I) * w 1) + conj (z 1) * w 0).re := by
  rw [complexPayoff_def, dotProduct, Fin.sum_univ_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
    smallestEqualizingExampleMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, zero_add, one_mul, add_zero]

private theorem smallestEqualizing_pureGap :
    pureLowerValue smallestEqualizingExampleMatrix (Real.arctan (1 / 2)) (Real.arctan (1 / 2)) <
      pureUpperValue smallestEqualizingExampleMatrix (Real.arctan (1 / 2))
        (Real.arctan (1 / 2)) := by
  let γ₀ : ℝ := Real.arctan (1 / 2)
  have hb : argParam γ₀ = 1 / 4 := by
    rw [argParam_def, Real.tan_arctan]; norm_num
  have hlow : pureLowerValue smallestEqualizingExampleMatrix γ₀ γ₀ ≤ 1 / 2 := by
    rw [pureLowerValue_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · refine (Finset.inf'_le _ (Finset.mem_univ (⟨0, by decide⟩ : Fin (2 ^ 2)))).trans ?_
      rw [pureStrategyVec_fin2_zero, complexPayoff_smallestEqualizing]
      simp
    · refine (Finset.inf'_le _ (Finset.mem_univ (⟨1, by decide⟩ : Fin (2 ^ 2)))).trans ?_
      rw [pureStrategyVec_fin2_one, complexPayoff_smallestEqualizing]
      simp
    · refine (Finset.inf'_le _ (Finset.mem_univ (⟨0, by decide⟩ : Fin (2 ^ 2)))).trans ?_
      rw [pureStrategyVec_fin2_two, pureStrategyVec_fin2_zero, complexPayoff_smallestEqualizing]
      simp [purePairStrategy_apply, hb]
    · refine (Finset.inf'_le _ (Finset.mem_univ (⟨0, by decide⟩ : Fin (2 ^ 2)))).trans ?_
      rw [pureStrategyVec_fin2_three, pureStrategyVec_fin2_zero, complexPayoff_smallestEqualizing]
      simp [purePairStrategy_apply, hb]
  have hhigh : (5 / 8 : ℝ) ≤ pureUpperValue smallestEqualizingExampleMatrix γ₀ γ₀ := by
    rw [pureUpperValue_def]
    refine Finset.le_inf' _ _ fun j _ ↦ ?_
    fin_cases j
    · refine le_trans ?_
        (Finset.le_sup' (fun i : Fin (2 ^ 2) ↦
          complexPayoff smallestEqualizingExampleMatrix (pureStrategyVec γ₀ i)
            (pureStrategyVec γ₀ ⟨0, by decide⟩)) (Finset.mem_univ ⟨1, by decide⟩))
      rw [pureStrategyVec_fin2_one, pureStrategyVec_fin2_zero, complexPayoff_smallestEqualizing]
      simp; norm_num
    · refine le_trans ?_
        (Finset.le_sup' (fun i : Fin (2 ^ 2) ↦
          complexPayoff smallestEqualizingExampleMatrix (pureStrategyVec γ₀ i)
            (pureStrategyVec γ₀ ⟨1, by decide⟩)) (Finset.mem_univ ⟨0, by decide⟩))
      rw [pureStrategyVec_fin2_zero, pureStrategyVec_fin2_one, complexPayoff_smallestEqualizing]
      simp; norm_num
    · refine le_trans ?_
        (Finset.le_sup' (fun i : Fin (2 ^ 2) ↦
          complexPayoff smallestEqualizingExampleMatrix (pureStrategyVec γ₀ i)
            (pureStrategyVec γ₀ ⟨2, by decide⟩)) (Finset.mem_univ ⟨0, by decide⟩))
      rw [pureStrategyVec_fin2_zero, pureStrategyVec_fin2_two, complexPayoff_smallestEqualizing]
      simp only [purePairStrategy_apply, hb, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
        mul_one, mul_zero, add_zero, zero_add, map_one, map_zero, one_mul, Complex.add_re,
        Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_im, Complex.I_re,
        Complex.I_im, Complex.one_re, Complex.one_im, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
      norm_num
    · refine le_trans ?_
        (Finset.le_sup' (fun i : Fin (2 ^ 2) ↦
          complexPayoff smallestEqualizingExampleMatrix (pureStrategyVec γ₀ i)
            (pureStrategyVec γ₀ ⟨3, by decide⟩)) (Finset.mem_univ ⟨2, by decide⟩))
      rw [pureStrategyVec_fin2_two, pureStrategyVec_fin2_three, complexPayoff_smallestEqualizing]
      simp only [purePairStrategy_apply, hb, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
        mul_one, mul_zero, add_zero, zero_add, Complex.add_re, Complex.mul_re, Complex.sub_re,
        Complex.sub_im, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
        Complex.I_im, Complex.one_re, Complex.one_im, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
      norm_num
  linarith

/-- Non-degenerate witness for `IsSmallestEqualizingArgument`: the $2 \times 2$ complex matrix
`smallestEqualizingExampleMatrix` has $\gamma_0 = \arctan(1/2) \in (0, \frac{\pi}{2})$ as its
smallest equalizing argument, with strict pure duality gap $\underline{h} < \overline{h}$ and
equalizing mixed complex Nash equilibrium value $v_A = \frac{3}{5}$. -/
theorem exists_nontrivial_isSmallestEqualizingArgument :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (γ₀ : ℝ),
      IsSmallestEqualizingArgument A γ₀ ∧
      gameValue A γ₀ γ₀ = 3 / 5 := by
  let A := smallestEqualizingExampleMatrix
  let γ₀ : ℝ := Real.arctan (1 / 2)
  have hγ₀_pos : 0 < γ₀ := Real.arctan_pos.mpr (by norm_num)
  have hγ₀_lt : γ₀ < Real.pi / 2 := Real.arctan_lt_pi_div_two (1 / 2)
  have htan₀ : Real.tan γ₀ = 1 / 2 := Real.tan_arctan (1 / 2)
  let z₀ : Fin 2 → ℂ := ![(2 + Complex.I) / 5, (3 - Complex.I) / 5]
  let w₀ : Fin 2 → ℂ := ![(3 + Complex.I) / 5, (2 - Complex.I) / 5]
  let η₀ : ℂ := (3 + Complex.I) / 5
  have hz₀_0 : conj (z₀ 0) = (2 - Complex.I) / 5 := by
    change starRingEnd ℂ ((2 + Complex.I) / 5) = (2 - Complex.I) / 5
    rw [map_div₀, map_add, Complex.conj_I]
    simp only [map_ofNat, sub_eq_add_neg]
  have hz₀_1 : conj (z₀ 1) = (3 + Complex.I) / 5 := by
    change starRingEnd ℂ ((3 - Complex.I) / 5) = (3 + Complex.I) / 5
    rw [map_div₀, map_sub, Complex.conj_I]
    simp only [map_ofNat, sub_neg_eq_add]
  have hsysI : SolvesComplexSystemI A γ₀ z₀ η₀ := by
    rw [solvesComplexSystemI_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [Fin.sum_univ_two, hz₀_0, hz₀_1]
      have ha00 : A 0 0 = 0 := rfl
      have ha10 : A 1 0 = 1 := rfl
      rw [ha00, ha10]
      simp [η₀]
    · rw [Fin.sum_univ_two, hz₀_0, hz₀_1]
      have ha01 : A 0 1 = 1 + Complex.I := rfl
      have ha11 : A 1 1 = 0 := rfl
      rw [ha01, ha11]
      apply Complex.ext <;> simp [η₀] <;> norm_num
    · rw [Fin.sum_univ_two, hz₀_0, hz₀_1]
      apply Complex.ext <;> simp <;> norm_num
    · rw [abs_arg_le_iff_abs_im_le_re_mul_tan hγ₀_pos hγ₀_lt, htan₀, hz₀_0]
      simp only [Complex.div_ofNat_im, Complex.sub_im, Complex.I_im,
        Complex.div_ofNat_re, Complex.sub_re, Complex.I_re]
      norm_num
    · rw [abs_arg_le_iff_abs_im_le_re_mul_tan hγ₀_pos hγ₀_lt, htan₀, hz₀_1]
      simp only [Complex.div_ofNat_im, Complex.add_im, Complex.I_im,
        Complex.div_ofNat_re, Complex.add_re, Complex.I_re]
      norm_num
  have hsysII : SolvesComplexSystemII A γ₀ w₀ η₀ := by
    rw [solvesComplexSystemII_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [Fin.sum_univ_two]
      have ha00 : A 0 0 = 0 := rfl
      have ha01 : A 0 1 = 1 + Complex.I := rfl
      rw [ha00, ha01]
      apply Complex.ext <;> simp [w₀, η₀] <;> norm_num
    · rw [Fin.sum_univ_two]
      have ha10 : A 1 0 = 1 := rfl
      have ha11 : A 1 1 = 0 := rfl
      rw [ha10, ha11]
      simp [w₀, η₀]
    · apply Complex.ext <;> simp [w₀, Fin.sum_univ_two] <;> norm_num
    · rw [abs_arg_le_iff_abs_im_le_re_mul_tan hγ₀_pos hγ₀_lt, htan₀]
      simp only [w₀, Matrix.cons_val_zero, Complex.div_ofNat_im, Complex.add_im, Complex.I_im,
        Complex.div_ofNat_re, Complex.add_re, Complex.I_re]
      norm_num
    · rw [abs_arg_le_iff_abs_im_le_re_mul_tan hγ₀_pos hγ₀_lt, htan₀]
      simp [w₀]
      norm_num
  have hleast : IsSmallestEqualizingArgument A γ₀ := by
    rw [isSmallestEqualizingArgument_def]
    refine ⟨⟨hγ₀_pos, hγ₀_lt, smallestEqualizing_pureGap, ⟨z₀, η₀, hsysI⟩, ⟨w₀, η₀, hsysII⟩⟩,
      fun γ' hγ' ↦ ?_⟩
    obtain ⟨hγ'₀, hγ'₁, -, -, w, θ, hw⟩ := hγ'
    obtain ⟨heq, hsum, harg⟩ := solvesComplexSystemII_iff.mp hw
    have heq0 : (1 + Complex.I) * w 1 = θ := by
      simpa [A, smallestEqualizingExampleMatrix, Fin.sum_univ_two] using heq 0
    have heq1 : w 0 = θ := by
      simpa [A, smallestEqualizingExampleMatrix, Fin.sum_univ_two] using heq 1
    have hsum' : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hsum
    have hw1 : w 1 = (2 - Complex.I) / 5 := by
      have h5 : (2 + Complex.I) * w 1 = 1 := by
        calc
          (2 + Complex.I) * w 1 = (1 + Complex.I) * w 1 + w 1 := by ring
          _ = w 0 + w 1 := by rw [heq0, ← heq1]
          _ = 1 := hsum'
      have hmul : (2 - Complex.I) * ((2 + Complex.I) * w 1) = 2 - Complex.I := by
        rw [h5, mul_one]
      have h5w : (5 : ℂ) * w 1 = 2 - Complex.I := by
        calc
          (5 : ℂ) * w 1 = (2 - Complex.I) * ((2 + Complex.I) * w 1) := by
            have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
            linear_combination w 1 * hi2
          _ = 2 - Complex.I := hmul
      exact (eq_div_iff (by norm_num : (5 : ℂ) ≠ 0)).mpr (by rw [mul_comm, h5w])
    have hle := (abs_arg_le_iff_abs_im_le_re_mul_tan hγ'₀ hγ'₁).mp (harg 1)
    rw [hw1] at hle
    have hre : ((2 - Complex.I) / 5 : ℂ).re = 2 / 5 := by simp
    have him : ((2 - Complex.I) / 5 : ℂ).im = -1 / 5 := by simp
    rw [hre, him] at hle
    have htan_le : Real.tan γ₀ ≤ Real.tan γ' := by
      rw [htan₀]
      have habs : |(-1 / 5 : ℝ)| = 1 / 5 := by norm_num
      linarith
    exact (Real.strictMonoOn_tan.le_iff_le ⟨by linarith [Real.pi_pos], hγ₀_lt⟩
      ⟨by linarith [Real.pi_pos], hγ'₁⟩).mp htan_le
  have hval : gameValue A γ₀ γ₀ = 3 / 5 := by
    have hre := re_eq_gameValue_of_solvesComplexSystems hγ₀_pos hγ₀_lt hγ₀_pos hγ₀_lt
      hsysI hsysII
    have hη : η₀.re = 3 / 5 := by simp [η₀]
    linarith [hre.2.2]
  exact ⟨A, γ₀, hleast, hval⟩

end Papers.arxiv_2204_02277
