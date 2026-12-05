module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Alomari, Mohammad Abudayah, Manal
   Ghanem, "The $\gamma$-Signless Laplacian Adjacency Matrix of Mixed Graphs", arXiv:2205.12359,
   https://arxiv.org/abs/2205.12359. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Omar Alomari, Mohammad Abudayah, and Manal
Ghanem, "The $\gamma$-Signless Laplacian Adjacency Matrix of Mixed Graphs", arXiv:2205.12359 (v1),
https://arxiv.org/abs/2205.12359. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Bipartite
public import PaperLib.Combinatorics.MixedGraph.DegreeBound
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import Papers.arxiv_2205_12359.AlgebraicLineGraph
public import Papers.arxiv_2205_12359.SpectralProjectors

/-!
# The $\gamma$-Signless Laplacian Matrix and Its Spectral Properties

This module formalizes Section 1 (Theorem 1 specialized to $\gamma = e^{2\pi i / 3}$), Section 2
(Observation 1(2)–(3), Equation (1), and the definition $Q_\gamma(X) = D(X) + H_\gamma(X)$), and
Section 3 (lines 179–235: sorted $Q$-eigenvalues, the characteristic polynomial relation with the
algebraic line mixed graph $AL_X$, trace and second-moment identities, the singularity
characterization of $Q_\gamma(X)$, and degree bounds on $\lambda_1(X)$) of `arXiv:2205.12359v1`.

## Main declarations

- **$\gamma$-monostore cospectrality**:
  `isMonostore_alphaSpectrum_thirdRootGamma_eq_ofSimpleGraph`,
  `isMonostore_hermitianEigenvalues₀_thirdRootGamma_eq`.
- **The $\gamma$-signless Laplacian matrix and Gram identities**:
  `gammaSignlessLapMatrix`, `gammaSignlessLapMatrix_def`, `gammaSignlessLapMatrix_diag`,
  `gammaSignlessLapMatrix_offDiag`, `gammaSignlessLapMatrix_of_digon`,
  `gammaSignlessLapMatrix_of_arc`, `gammaSignlessLapMatrix_of_arc_symm`,
  `gammaSignlessLapMatrix_of_not_adj`, `norm_gammaSignlessLapMatrix_offDiag_of_adj`,
  `gammaSignlessLapMatrix_bot`, `gammaSignlessLapMatrix_ofSimpleGraph`,
  `gammaIncMatrix_mul_conjTranspose_eq_degMatrix_add`, `gammaIncMatrix_mul_conjTranspose`,
  `conjTranspose_gammaIncMatrix_mul`, `isHermitian_gammaSignlessLapMatrix`,
  `posSemidef_gammaSignlessLapMatrix`, `gammaSignlessLapMatrix_mulVec_eq_zero_iff`.
- **Sorted $Q$-eigenvalues, characteristic polynomial relation, and trace moments**:
  `signlessLapEigenvalues₀`, `signlessLapEigenvalues₀_def`, `signlessLapEigenvalues₀_antitone`,
  `signlessLapEigenvalues₀_nonneg`, `maxSignlessLapEigenvalue`, `minSignlessLapEigenvalue`,
  `maxSignlessLapEigenvalue_def`, `minSignlessLapEigenvalue_def`,
  `maxSignlessLapEigenvalue_nonneg`, `minSignlessLapEigenvalue_nonneg`,
  `minSignlessLapEigenvalue_le`, `le_maxSignlessLapEigenvalue`,
  `minSignlessLapEigenvalue_le_maxSignlessLapEigenvalue`,
  `charpoly_algebraicLineGraph_mul_pow`, `charpoly_algebraicLineGraph_of_card_le`,
  `eval_charpoly_algebraicLineGraph`, `trace_gammaSignlessLapMatrix`,
  `sum_signlessLapEigenvalues₀`, `trace_sq_gammaSignlessLapMatrix`,
  `sum_sq_signlessLapEigenvalues₀`.
- **Singularity characterization of $Q_\gamma(X)$**:
  `walkWeight_thirdRootGamma_pow_three`, `det_gammaSignlessLapMatrix_eq_zero_iff_of_connected`,
  `not_isUnit_gammaSignlessLapMatrix_iff_of_connected`,
  `minSignlessLapEigenvalue_eq_zero_iff_det_eq_zero`,
  `minSignlessLapEigenvalue_eq_zero_iff_of_connected`, `det_gammaSignlessLapMatrix_eq_zero_iff`,
  `not_isUnit_gammaSignlessLapMatrix_iff`, `minSignlessLapEigenvalue_eq_zero_iff`,
  `minSignlessLapEigenvalue_pos_of_det_ne_zero`,
  `three_le_edgeCount_of_det_gammaSignlessLapMatrix_ne_zero`.
- **Degree bounds on $\mu_i$ and $\lambda_1(X)$**:
  `abs_hermitianEigenvalues₀_thirdRootGamma_le_maxDegree`,
  `maxDegree_le_maxSignlessLapEigenvalue`,
  `maxSignlessLapEigenvalue_pos_of_edgeFinset_nonempty`,
  `maxSignlessLapEigenvalue_eq_maxHermitianEigenvalue_algebraicLineGraph_add_two`,
  `maxSignlessLapEigenvalue_le_max_edgeDegreeSum`,
  `maxDegree_le_and_maxSignlessLapEigenvalue_le`, `maxSignlessLapEigenvalue_le_two_mul_maxDegree`.

## Source correspondence

`signless10.tex` (`arXiv:2205.12359v1`, Sections 1–3):
- Theorem 1 (Section 1, lines 106–109):
  `isMonostore_alphaSpectrum_thirdRootGamma_eq_ofSimpleGraph`,
  `isMonostore_hermitianEigenvalues₀_thirdRootGamma_eq`.
- `\label{ob1}` (Observation 1(2)–(3), lines 127–135), `\label{5}` (Equation 1, lines 151–153),
  and $Q_\gamma = B_\gamma B_\gamma^* = D + H_\gamma$ (line 177): `gammaSignlessLapMatrix`,
  `gammaIncMatrix_mul_conjTranspose_eq_degMatrix_add`, `gammaIncMatrix_mul_conjTranspose`,
  `conjTranspose_gammaIncMatrix_mul`, `isHermitian_gammaSignlessLapMatrix`,
  `posSemidef_gammaSignlessLapMatrix`, `gammaSignlessLapMatrix_mulVec_eq_zero_iff`.
- $Q$-eigenvalues, Equation (3), and trace sum $\sum \lambda_i = 2m$ (Section 3, lines 181–187):
  `signlessLapEigenvalues₀`, `signlessLapEigenvalues₀_nonneg`, `maxSignlessLapEigenvalue`,
  `minSignlessLapEigenvalue`, `charpoly_algebraicLineGraph_mul_pow`,
  `charpoly_algebraicLineGraph_of_card_le`, `eval_charpoly_algebraicLineGraph`,
  `trace_gammaSignlessLapMatrix`, `sum_signlessLapEigenvalues₀`.
- `\label{lambda2}` (Theorem 2, lines 188–203): `trace_sq_gammaSignlessLapMatrix`,
  `sum_sq_signlessLapEigenvalues₀`.
- Theorem 3 (singularity characterization of $Q_\gamma$, lines 205–216):
  `det_gammaSignlessLapMatrix_eq_zero_iff_of_connected`,
  `not_isUnit_gammaSignlessLapMatrix_iff_of_connected`,
  `minSignlessLapEigenvalue_eq_zero_iff_of_connected`, `det_gammaSignlessLapMatrix_eq_zero_iff`,
  `not_isUnit_gammaSignlessLapMatrix_iff`, `minSignlessLapEigenvalue_eq_zero_iff`,
  `minSignlessLapEigenvalue_pos_of_det_ne_zero`,
  `three_le_edgeCount_of_det_gammaSignlessLapMatrix_ne_zero`.
- `\label{spec}` (Equation 5, lines 218–221) and Theorem 4 (lines 222–235):
  `abs_hermitianEigenvalues₀_thirdRootGamma_le_maxDegree`,
  `maxDegree_le_maxSignlessLapEigenvalue`,
  `maxSignlessLapEigenvalue_eq_maxHermitianEigenvalue_algebraicLineGraph_add_two`,
  `maxSignlessLapEigenvalue_le_max_edgeDegreeSum`,
  `maxDegree_le_and_maxSignlessLapEigenvalue_le`, `maxSignlessLapEigenvalue_le_two_mul_maxDegree`.

## Formalization notes

- Equation (3) (line 184) writes $\chi_H(AL_X, \lambda) = (\lambda + 2)^{m - n}
  \chi_Q(X, \lambda + 2)$, which is formalized as a polynomial identity in $\mathbb{C}[X]$ for
  $m \ge n$ (`charpoly_algebraicLineGraph_of_card_le`), in cleared polynomial form
  $(X + 2)^n \chi_H(AL_X, X) = (X + 2)^m \chi_Q(X, X + 2)$ for all $n, m$
  (`charpoly_algebraicLineGraph_mul_pow`), and pointwise via integer powers for all
  $z \ne -2$ (`eval_charpoly_algebraicLineGraph`).
- In Theorem 3 (lines 205–216), weak connectivity (`X.underlyingGraph.Connected`), used explicitly
  at line 214 of the proof and inherited from the preceding connected-graph discussion (line 204),
  is stated explicitly in `det_gammaSignlessLapMatrix_eq_zero_iff_of_connected`, alongside the
  componentwise characterization `det_gammaSignlessLapMatrix_eq_zero_iff` for arbitrary finite
  mixed graphs.
- In Theorem 4 (lines 222–225), nonemptiness of the vertex set (`[Nonempty V]`) and of the edge set
  (`X.underlyingGraph.edgeFinset.Nonempty`) make the vertex-degree and edge-degree maxima
  well-defined.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_12359

open MixedGraph
open scoped ComplexOrder Matrix Polynomial

/-- Scoped decidability of digon adjacency on an induced mixed subgraph `X.induce s`. -/
scoped instance instDecidableRelInduceDigonAdj {V : Type*} (X : MixedGraph V) (s : Set V)
    [DecidableRel X.digon.Adj] : DecidableRel (X.induce s).digon.Adj :=
  fun u v ↦ ‹DecidableRel X.digon.Adj› u.1 v.1

/-! ### 1. Section 1 Theorem 1 Specialized to $\gamma = e^{2\pi i / 3}$ -/

section MonostoreThirdRootGamma

variable {V : Type*} [Fintype V] [DecidableEq V] {X : MixedGraph V}
  [DecidableRel X.digon.Adj] [DecidableRel X.arc]

/-- Every finite $\gamma$-monostore mixed graph ($\gamma = e^{2\pi i / 3}$) has the same
$\gamma$-spectrum as its underlying simple graph. -/
theorem isMonostore_alphaSpectrum_thirdRootGamma_eq_ofSimpleGraph
    (hm : X.IsMonostore thirdRootGamma) :
    X.alphaSpectrum thirdRootGamma =
      (ofSimpleGraph X.underlyingGraph).alphaSpectrum thirdRootGamma :=
  hm.alphaSpectrum_eq_ofSimpleGraph norm_thirdRootGamma

/-- Every finite $\gamma$-monostore mixed graph ($\gamma = e^{2\pi i / 3}$) shares the sorted
$H_\gamma$-eigenvalues of its underlying simple graph. -/
theorem isMonostore_hermitianEigenvalues₀_thirdRootGamma_eq
    (hm : X.IsMonostore thirdRootGamma) :
    X.hermitianEigenvalues₀ thirdRootGamma =
      (ofSimpleGraph X.underlyingGraph).hermitianEigenvalues₀ thirdRootGamma :=
  hm.hermitianEigenvalues₀_eq norm_thirdRootGamma

end MonostoreThirdRootGamma

/-! ### 2. The $\gamma$-Signless Laplacian Matrix $Q_\gamma(X)$ and Gram Identities -/

section GammaSignlessLapMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

section ExplicitX

variable (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]

/-- The $\gamma$-signless Laplacian adjacency matrix $Q_\gamma(X) = D(X) + H_\gamma(X)$ of a finite
mixed graph `X`. -/
noncomputable def gammaSignlessLapMatrix : Matrix V V ℂ :=
  X.underlyingGraph.degMatrix ℂ + X.hermitianAdjMatrix thirdRootGamma

/-- Definitional unfolding of `gammaSignlessLapMatrix`. -/
theorem gammaSignlessLapMatrix_def :
    gammaSignlessLapMatrix X =
      X.underlyingGraph.degMatrix ℂ + X.hermitianAdjMatrix thirdRootGamma := by
  unfold gammaSignlessLapMatrix; rfl

/-- Diagonal entries of `gammaSignlessLapMatrix X` equal the vertex degrees `X.degree u`. -/
@[simp]
theorem gammaSignlessLapMatrix_diag (u : V) :
    gammaSignlessLapMatrix X u u = (X.degree u : ℂ) := by
  simp [gammaSignlessLapMatrix_def, SimpleGraph.degMatrix, degree_def]

/-- Off-diagonal entries (`u ≠ v`) of `gammaSignlessLapMatrix X` coincide with those of
`X.hermitianAdjMatrix thirdRootGamma`. -/
theorem gammaSignlessLapMatrix_offDiag {u v : V} (huv : u ≠ v) :
    gammaSignlessLapMatrix X u v = X.hermitianAdjMatrix thirdRootGamma u v := by
  simp [gammaSignlessLapMatrix_def, SimpleGraph.degMatrix, huv]

/-- For any finite mixed graph `X`, the row Gram matrix $B_\gamma B_\gamma^*$ equals
$D(X) + H_\gamma(X)$. -/
theorem gammaIncMatrix_mul_conjTranspose_eq_degMatrix_add :
    gammaIncMatrix X * (gammaIncMatrix X)ᴴ =
      X.underlyingGraph.degMatrix ℂ + X.hermitianAdjMatrix thirdRootGamma := by
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [gammaIncMatrix_mul_conjTranspose_diag, Matrix.add_apply, hermitianAdjMatrix_diag,
      add_zero]
    simp [SimpleGraph.degMatrix, degree_def]
  · rw [gammaIncMatrix_mul_conjTranspose_offDiag X huv, Matrix.add_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply_ne _ huv, zero_add, hermitianAdjMatrix_apply]

/-- Row Gram factorization $B_\gamma B_\gamma^* = Q_\gamma(X)$ for a finite mixed graph `X`. -/
theorem gammaIncMatrix_mul_conjTranspose :
    gammaIncMatrix X * (gammaIncMatrix X)ᴴ = gammaSignlessLapMatrix X :=
  gammaIncMatrix_mul_conjTranspose_eq_degMatrix_add X

/-- Column Gram identity $B_\gamma^* B_\gamma = 2 I + H_\gamma(AL_X)$ relating the
$\gamma$-incidence matrix of a finite mixed graph `X` to the $\gamma$-Hermitian adjacency matrix of
its algebraic line mixed graph $AL_X$. -/
theorem conjTranspose_gammaIncMatrix_mul :
    (gammaIncMatrix X)ᴴ * gammaIncMatrix X =
      (2 : ℂ) • (1 : Matrix X.underlyingGraph.edgeSet X.underlyingGraph.edgeSet ℂ) +
        (algebraicLineGraph X).hermitianAdjMatrix thirdRootGamma := by
  ext e₁ e₂
  by_cases hne : e₁ = e₂
  · subst hne
    simp [conjTranspose_gammaIncMatrix_mul_diag]
  · rw [conjTranspose_gammaIncMatrix_mul_offDiag X hne]
    simp [hne, hermitianAdjMatrix_apply]

/-- The $\gamma$-signless Laplacian matrix $Q_\gamma(X)$ is Hermitian. -/
theorem isHermitian_gammaSignlessLapMatrix : (gammaSignlessLapMatrix X).IsHermitian := by
  rw [← gammaIncMatrix_mul_conjTranspose]
  exact Matrix.isHermitian_mul_conjTranspose_self (gammaIncMatrix X)

/-- The $\gamma$-signless Laplacian matrix $Q_\gamma(X) = B_\gamma B_\gamma^*$ is positive
semidefinite. -/
theorem posSemidef_gammaSignlessLapMatrix : (gammaSignlessLapMatrix X).PosSemidef := by
  rw [← gammaIncMatrix_mul_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose (gammaIncMatrix X)

/-- Kernel equivalence for $Q_\gamma = B_\gamma B_\gamma^*$: $Q_\gamma x = 0$ if and only if
$B_\gamma^* x = 0$. -/
theorem gammaSignlessLapMatrix_mulVec_eq_zero_iff (x : V → ℂ) :
    gammaSignlessLapMatrix X *ᵥ x = 0 ↔ (gammaIncMatrix X)ᴴ *ᵥ x = 0 := by
  rw [← gammaIncMatrix_mul_conjTranspose, Matrix.self_mul_conjTranspose_mulVec_eq_zero]

end ExplicitX

section ImplicitX

variable {X : MixedGraph V} [DecidableRel X.digon.Adj] [DecidableRel X.arc]

/-- On an unoriented digon `u -- v`, the `(u, v)`-entry of `gammaSignlessLapMatrix X` is `1`. -/
theorem gammaSignlessLapMatrix_of_digon {u v : V} (h : X.digon.Adj u v) :
    gammaSignlessLapMatrix X u v = 1 := by
  rw [gammaSignlessLapMatrix_offDiag X h.ne, X.hermitianAdjMatrix_of_digon thirdRootGamma h]

/-- On a forward arc `u → v`, the `(u, v)`-entry of `gammaSignlessLapMatrix X` is
`thirdRootGamma`. -/
theorem gammaSignlessLapMatrix_of_arc {u v : V} (h : X.arc u v) :
    gammaSignlessLapMatrix X u v = thirdRootGamma := by
  rw [gammaSignlessLapMatrix_offDiag X (X.ne_of_arc h),
    X.hermitianAdjMatrix_of_arc thirdRootGamma h]

/-- On a reverse arc `v → u`, the `(u, v)`-entry of `gammaSignlessLapMatrix X` is
`star thirdRootGamma`. -/
theorem gammaSignlessLapMatrix_of_arc_symm {u v : V} (h : X.arc v u) :
    gammaSignlessLapMatrix X u v = star thirdRootGamma := by
  rw [gammaSignlessLapMatrix_offDiag X (X.ne_of_arc h).symm,
    X.hermitianAdjMatrix_of_arc_symm thirdRootGamma h]

/-- For distinct non-adjacent vertices `u ≠ v`, `gammaSignlessLapMatrix X u v = 0`. -/
theorem gammaSignlessLapMatrix_of_not_adj {u v : V} (huv : u ≠ v)
    (h : ¬ X.underlyingGraph.Adj u v) :
    gammaSignlessLapMatrix X u v = 0 := by
  rw [gammaSignlessLapMatrix_offDiag X huv, X.hermitianAdjMatrix_of_not_adj thirdRootGamma h]

/-- Every off-diagonal entry of `gammaSignlessLapMatrix X` on an underlying edge has modulus `1`. -/
theorem norm_gammaSignlessLapMatrix_offDiag_of_adj {u v : V} (h : X.underlyingGraph.Adj u v) :
    ‖gammaSignlessLapMatrix X u v‖ = 1 := by
  rw [gammaSignlessLapMatrix_offDiag X h.ne]
  exact X.norm_hermitianAdjMatrix_apply_of_adj norm_thirdRootGamma h

end ImplicitX

/-- The $\gamma$-signless Laplacian matrix of the empty mixed graph `⊥` is `0`. -/
@[simp]
theorem gammaSignlessLapMatrix_bot : gammaSignlessLapMatrix (⊥ : MixedGraph V) = 0 := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · rw [gammaSignlessLapMatrix_offDiag _ huv, hermitianAdjMatrix_bot, Matrix.zero_apply]

/-- On an unoriented simple graph `G` viewed as `ofSimpleGraph G`, `gammaSignlessLapMatrix` agrees
with the complex signless Laplacian `G.signlessLapMatrix ℂ`. -/
@[simp]
theorem gammaSignlessLapMatrix_ofSimpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    gammaSignlessLapMatrix (ofSimpleGraph G) = G.signlessLapMatrix ℂ := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · rw [gammaSignlessLapMatrix_offDiag _ huv, hermitianAdjMatrix_ofSimpleGraph,
      SimpleGraph.adjMatrix_apply, SimpleGraph.signlessLapMatrix_apply_ne G ℂ huv]

end GammaSignlessLapMatrix

/-! ### 3. Sorted $Q$-Eigenvalues, Characteristic Polynomial Relation, and Trace Moments -/

section EigenvaluesAndCharpoly

variable {V : Type*} [Fintype V] [DecidableEq V]

section General

variable (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]

/-- The nonincreasing sequence of real $Q$-eigenvalues $\lambda_1 \ge \dots \ge \lambda_n$ of
`gammaSignlessLapMatrix X`, indexed by `Fin (Fintype.card V)`. -/
noncomputable def signlessLapEigenvalues₀ : Fin (Fintype.card V) → ℝ :=
  (isHermitian_gammaSignlessLapMatrix X).eigenvalues₀

/-- Definitional unfolding of `signlessLapEigenvalues₀`. -/
theorem signlessLapEigenvalues₀_def :
    signlessLapEigenvalues₀ X = (isHermitian_gammaSignlessLapMatrix X).eigenvalues₀ := by
  unfold signlessLapEigenvalues₀; rfl

/-- The sorted $Q$-eigenvalues `signlessLapEigenvalues₀ X` are antitone. -/
theorem signlessLapEigenvalues₀_antitone : Antitone (signlessLapEigenvalues₀ X) :=
  (isHermitian_gammaSignlessLapMatrix X).eigenvalues₀_antitone

/-- Every $Q$-eigenvalue of a finite mixed graph is nonnegative. -/
theorem signlessLapEigenvalues₀_nonneg (i : Fin (Fintype.card V)) :
    0 ≤ signlessLapEigenvalues₀ X i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have heq : signlessLapEigenvalues₀ X i =
      (posSemidef_gammaSignlessLapMatrix X).1.eigenvalues (e i) := by
    simp [signlessLapEigenvalues₀_def, Matrix.IsHermitian.eigenvalues, e]
  rw [heq]
  exact (posSemidef_gammaSignlessLapMatrix X).eigenvalues_nonneg (e i)

/-- Characteristic polynomial identity in cleared polynomial form over $\mathbb{C}[X]$: for a
finite mixed graph `X` with $n = |V|$ vertices and $m$ underlying edges,
$(X + 2)^n \chi_H(AL_X, X) = (X + 2)^m \chi_Q(X, X + 2)$. -/
theorem charpoly_algebraicLineGraph_mul_pow :
    (Polynomial.X + Polynomial.C (2 : ℂ)) ^ Fintype.card V *
        ((algebraicLineGraph X).hermitianAdjMatrix thirdRootGamma).charpoly =
      (Polynomial.X + Polynomial.C (2 : ℂ)) ^ X.edgeCount *
        (gammaSignlessLapMatrix X).charpoly.comp (Polynomial.X + Polynomial.C (2 : ℂ)) := by
  have hsub : (algebraicLineGraph X).hermitianAdjMatrix thirdRootGamma =
      (gammaIncMatrix X)ᴴ * gammaIncMatrix X -
        Matrix.scalar X.underlyingGraph.edgeSet (2 : ℂ) := by
    rw [conjTranspose_gammaIncMatrix_mul]
    have hsc : Matrix.scalar X.underlyingGraph.edgeSet (2 : ℂ) =
        (2 : ℂ) • (1 : Matrix X.underlyingGraph.edgeSet X.underlyingGraph.edgeSet ℂ) := by
      ext e₁ e₂; by_cases h : e₁ = e₂ <;> simp [h]
    rw [hsc, add_sub_cancel_left]
  have hchar : ((algebraicLineGraph X).hermitianAdjMatrix thirdRootGamma).charpoly =
      ((gammaIncMatrix X)ᴴ * gammaIncMatrix X).charpoly.comp
        (Polynomial.X + Polynomial.C (2 : ℂ)) := by
    rw [hsub, Matrix.charpoly_sub_scalar]
  have hcomm := congrArg (·.comp (Polynomial.X + Polynomial.C (2 : ℂ)))
    (Matrix.charpoly_mul_comm' (gammaIncMatrix X)ᴴ (gammaIncMatrix X))
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hcomm
  rw [gammaIncMatrix_mul_conjTranspose, ← hchar, SimpleGraph.edgeFinset_card.symm,
    ← edgeCount_def] at hcomm
  exact hcomm

/-- Pointwise characteristic polynomial relation between $H_\gamma(AL_X)$ and $Q_\gamma(X)$: for a
finite mixed graph `X` and every $z \in \mathbb{C}$ with $z + 2 \ne 0$,
$\chi_H(AL_X, z) = (z + 2)^{m - n} \chi_Q(X, z + 2)$. -/
theorem eval_charpoly_algebraicLineGraph {z : ℂ} (hz : z + 2 ≠ 0) :
    Polynomial.eval z ((algebraicLineGraph X).hermitianAdjMatrix thirdRootGamma).charpoly =
      (z + 2) ^ ((X.edgeCount : ℤ) - (Fintype.card V : ℤ)) *
        Polynomial.eval (z + 2) (gammaSignlessLapMatrix X).charpoly := by
  have hev := congrArg (Polynomial.eval z) (charpoly_algebraicLineGraph_mul_pow X)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_comp] at hev
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card V) hz)
  rw [hev, ← mul_assoc, zpow_sub₀ hz, zpow_natCast, zpow_natCast,
    mul_div_cancel₀ _ (pow_ne_zero (Fintype.card V) hz)]

/-- The trace of $Q_\gamma(X)$ equals $2m = 2 |E(\Gamma(X))|$. -/
theorem trace_gammaSignlessLapMatrix :
    (gammaSignlessLapMatrix X).trace = 2 * (X.edgeCount : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, gammaSignlessLapMatrix_diag]
  exact_mod_cast X.sum_degree_eq_two_mul_edgeCount

/-- The sum of all sorted $Q$-eigenvalues of a finite mixed graph `X` equals $2m$. -/
theorem sum_signlessLapEigenvalues₀ :
    ∑ i, signlessLapEigenvalues₀ X i = 2 * (X.edgeCount : ℝ) := by
  have htr := trace_eq_sum_eigenvalues₀ (isHermitian_gammaSignlessLapMatrix X)
  rw [trace_gammaSignlessLapMatrix, ← signlessLapEigenvalues₀_def] at htr
  exact_mod_cast htr.symm

/-- Second trace moment of $Q_\gamma(X)$ for a finite mixed graph `X`:
$\mathrm{tr}(Q_\gamma(X)^2) = 2m + \sum_{uv \in E(\Gamma(X))} (\deg(u) + \deg(v))$. -/
theorem trace_sq_gammaSignlessLapMatrix :
    (gammaSignlessLapMatrix X ^ 2).trace =
      2 * (X.edgeCount : ℂ) +
        ∑ e ∈ X.underlyingGraph.edgeFinset, (X.edgeDegreeSum e : ℂ) := by
  have hsq : gammaSignlessLapMatrix X ^ 2 =
      X.underlyingGraph.degMatrix ℂ ^ 2 +
        X.underlyingGraph.degMatrix ℂ * X.hermitianAdjMatrix thirdRootGamma +
        X.hermitianAdjMatrix thirdRootGamma * X.underlyingGraph.degMatrix ℂ +
        X.hermitianAdjMatrix thirdRootGamma ^ 2 := by
    rw [gammaSignlessLapMatrix_def, sq, sq, sq]
    noncomm_ring
  have hdeg2 : (X.underlyingGraph.degMatrix ℂ ^ 2).trace =
      ∑ e ∈ X.underlyingGraph.edgeFinset, (X.edgeDegreeSum e : ℂ) := by
    simp only [SimpleGraph.degMatrix, Matrix.diagonal_pow, Matrix.trace_diagonal, Pi.pow_apply,
      ← degree_def]
    exact_mod_cast X.sum_edgeDegreeSum_eq_sum_degree_sq.symm
  have hdh : (X.underlyingGraph.degMatrix ℂ * X.hermitianAdjMatrix thirdRootGamma).trace = 0 := by
    simp [SimpleGraph.degMatrix, Matrix.trace, Matrix.diagonal_mul]
  have hhd : (X.hermitianAdjMatrix thirdRootGamma * X.underlyingGraph.degMatrix ℂ).trace = 0 := by
    simp [SimpleGraph.degMatrix, Matrix.trace, Matrix.mul_diagonal]
  have hh2 : (X.hermitianAdjMatrix thirdRootGamma ^ 2).trace = 2 * (X.edgeCount : ℂ) := by
    rw [X.trace_sq_hermitianAdjMatrix thirdRootGamma, norm_thirdRootGamma, one_pow, mul_one,
      ← mul_add]
    exact_mod_cast congrArg (2 * ·) X.digonCount_add_arcCount_eq_edgeCount
  rw [hsq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hdeg2, hdh, hhd, hh2,
    add_zero, add_zero, add_comm]

/-- Second spectral moment of the sorted $Q$-eigenvalues of a finite mixed graph `X`:
$\sum_{i=1}^n \lambda_i^2 = 2m + \sum_{uv \in E(\Gamma(X))} (\deg(u) + \deg(v))$. -/
theorem sum_sq_signlessLapEigenvalues₀ :
    ∑ i, signlessLapEigenvalues₀ X i ^ 2 =
      2 * (X.edgeCount : ℝ) +
        ∑ e ∈ X.underlyingGraph.edgeFinset, (X.edgeDegreeSum e : ℝ) := by
  have htr := trace_sq_eq_sum_eigenvalues₀_sq (isHermitian_gammaSignlessLapMatrix X)
  rw [trace_sq_gammaSignlessLapMatrix, ← signlessLapEigenvalues₀_def] at htr
  exact_mod_cast htr.symm

end General

/-- Characteristic polynomial of $H_\gamma(AL_X)$ when $|V(X)| \le |E(\Gamma(X))|$:
$\chi_H(AL_X, X) = (X + 2)^{m - n} \chi_Q(X, X + 2)$ in $\mathbb{C}[X]$. -/
theorem charpoly_algebraicLineGraph_of_card_le {X : MixedGraph V} [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] (hmn : Fintype.card V ≤ X.edgeCount) :
    ((algebraicLineGraph X).hermitianAdjMatrix thirdRootGamma).charpoly =
      (Polynomial.X + Polynomial.C (2 : ℂ)) ^ (X.edgeCount - Fintype.card V) *
        (gammaSignlessLapMatrix X).charpoly.comp (Polynomial.X + Polynomial.C (2 : ℂ)) := by
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card V) (Polynomial.X_add_C_ne_zero (2 : ℂ)))
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn, charpoly_algebraicLineGraph_mul_pow]

section ExtremalEigenvalues

variable (X : MixedGraph V) [Nonempty V] [DecidableRel X.digon.Adj] [DecidableRel X.arc]

/-- The largest $Q$-eigenvalue $\lambda_1(X)$ of a finite mixed graph on a nonempty vertex type. -/
noncomputable def maxSignlessLapEigenvalue : ℝ :=
  signlessLapEigenvalues₀ X ⟨0, Fintype.card_pos⟩

/-- The smallest $Q$-eigenvalue $\lambda_n(X)$ of a finite mixed graph on a nonempty vertex
type. -/
noncomputable def minSignlessLapEigenvalue : ℝ :=
  signlessLapEigenvalues₀ X ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Definitional unfolding of `maxSignlessLapEigenvalue`. -/
theorem maxSignlessLapEigenvalue_def :
    maxSignlessLapEigenvalue X = signlessLapEigenvalues₀ X ⟨0, Fintype.card_pos⟩ := by
  unfold maxSignlessLapEigenvalue; rfl

/-- Definitional unfolding of `minSignlessLapEigenvalue`. -/
theorem minSignlessLapEigenvalue_def :
    minSignlessLapEigenvalue X =
      signlessLapEigenvalues₀ X ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  unfold minSignlessLapEigenvalue; rfl

/-- The largest $Q$-eigenvalue $\lambda_1(X)$ is nonnegative. -/
theorem maxSignlessLapEigenvalue_nonneg : 0 ≤ maxSignlessLapEigenvalue X :=
  signlessLapEigenvalues₀_nonneg X _

/-- The smallest $Q$-eigenvalue $\lambda_n(X)$ is nonnegative. -/
theorem minSignlessLapEigenvalue_nonneg : 0 ≤ minSignlessLapEigenvalue X :=
  signlessLapEigenvalues₀_nonneg X _

/-- Every sorted $Q$-eigenvalue is at least $\lambda_n(X)$. -/
theorem minSignlessLapEigenvalue_le (i : Fin (Fintype.card V)) :
    minSignlessLapEigenvalue X ≤ signlessLapEigenvalues₀ X i :=
  signlessLapEigenvalues₀_antitone X (by rw [Fin.le_def]; have := i.2; dsimp; omega)

/-- Every sorted $Q$-eigenvalue is at most $\lambda_1(X)$. -/
theorem le_maxSignlessLapEigenvalue (i : Fin (Fintype.card V)) :
    signlessLapEigenvalues₀ X i ≤ maxSignlessLapEigenvalue X :=
  signlessLapEigenvalues₀_antitone X (Fin.zero_le i)

/-- The smallest $Q$-eigenvalue does not exceed the largest: $\lambda_n(X) \le \lambda_1(X)$. -/
theorem minSignlessLapEigenvalue_le_maxSignlessLapEigenvalue :
    minSignlessLapEigenvalue X ≤ maxSignlessLapEigenvalue X :=
  minSignlessLapEigenvalue_le X ⟨0, Fintype.card_pos⟩

end ExtremalEigenvalues

end EigenvaluesAndCharpoly

/-! ### 4. Theorem 3 — Singularity Characterization of $Q_\gamma(X)$ -/

section Singularity

variable {V : Type*}

/-- Every walk in `X.underlyingGraph` has $\gamma$-weight satisfying $h_\gamma(W)^3 = 1$. -/
theorem walkWeight_thirdRootGamma_pow_three (X : MixedGraph V) [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] {u v : V} (W : X.underlyingGraph.Walk u v) :
    X.walkWeight thirdRootGamma W ^ 3 = 1 := by
  induction W with
  | nil => simp
  | @cons a b _ h _ ih =>
    rw [walkWeight_cons, mul_pow, ih, mul_one]
    rcases h with hd | ha | ha
    · rw [X.hermitianAdjMatrix_of_digon thirdRootGamma hd, one_pow]
    · rw [X.hermitianAdjMatrix_of_arc thirdRootGamma ha, thirdRootGamma_pow_three]
    · rw [X.hermitianAdjMatrix_of_arc_symm thirdRootGamma ha, star_thirdRootGamma]
      calc
        (thirdRootGamma ^ 2) ^ 3 = (thirdRootGamma ^ 3) ^ 2 := by ring
        _ = 1 := by rw [thirdRootGamma_pow_three, one_pow]

section SingularityHelpers

variable (X : MixedGraph V) [Fintype V] [DecidableEq V] [DecidableRel X.digon.Adj]
  [DecidableRel X.arc]

private lemma conjTranspose_gammaIncMatrix_mulVec_eq_zero_iff_adj (x : V → ℂ) :
    (gammaIncMatrix X)ᴴ *ᵥ x = 0 ↔
      ∀ ⦃u v : V⦄, X.underlyingGraph.Adj u v →
        x u = -X.hermitianAdjMatrix thirdRootGamma u v * x v := by
  rw [conjTranspose_gammaIncMatrix_mulVec_eq_zero_iff]
  refine ⟨fun ⟨hdig, harc⟩ u v hadj ↦ ?_, fun hall ↦ ⟨?_, ?_⟩⟩
  · rcases hadj with hd | ha | ha
    · rw [X.hermitianAdjMatrix_of_digon thirdRootGamma hd, hdig hd]; ring
    · rw [X.hermitianAdjMatrix_of_arc thirdRootGamma ha, harc ha]
    · rw [X.hermitianAdjMatrix_of_arc_symm thirdRootGamma ha, star_thirdRootGamma, harc ha]
      calc
        x u = 1 * x u := (one_mul _).symm
        _ = (thirdRootGamma ^ 2 * thirdRootGamma) * x u := by rw [sq_mul_thirdRootGamma]
        _ = -thirdRootGamma ^ 2 * (-thirdRootGamma * x u) := by ring
  · intro u v hd
    have h := hall (X.adj_underlyingGraph_of_digon hd)
    rw [X.hermitianAdjMatrix_of_digon thirdRootGamma hd] at h
    linear_combination h
  · intro u v ha
    have h := hall (X.adj_underlyingGraph_of_arc ha)
    rwa [X.hermitianAdjMatrix_of_arc thirdRootGamma ha] at h

private lemma det_gammaSignlessLapMatrix_eq_zero_iff_exists_adj :
    (gammaSignlessLapMatrix X).det = 0 ↔
      ∃ x : V → ℂ, x ≠ 0 ∧ ∀ ⦃u v : V⦄, X.underlyingGraph.Adj u v →
        x u = -X.hermitianAdjMatrix thirdRootGamma u v * x v := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [gammaSignlessLapMatrix_mulVec_eq_zero_iff,
    conjTranspose_gammaIncMatrix_mulVec_eq_zero_iff_adj]

end SingularityHelpers

private lemma eq_neg_one_pow_mul_walkWeight_of_walk {X : MixedGraph V} [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] {x : V → ℂ}
    (hx : ∀ ⦃u v : V⦄, X.underlyingGraph.Adj u v →
      x u = -X.hermitianAdjMatrix thirdRootGamma u v * x v)
    {u v : V} (W : X.underlyingGraph.Walk u v) :
    x u = (-1 : ℂ) ^ W.length * X.walkWeight thirdRootGamma W * x v := by
  induction W with
  | nil => simp
  | @cons a b c h W' ih =>
    rw [hx h, ih, SimpleGraph.Walk.length_cons, walkWeight_cons, pow_succ]
    ring

private lemma walkProd_neg_symm_eq {X : MixedGraph V} [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] {u v : V} (W : X.underlyingGraph.Walk u v) :
    X.underlyingGraph.walkProd (fun a b ↦ -X.hermitianAdjMatrix thirdRootGamma b a) W =
      (-1 : ℂ) ^ W.length * star (X.walkWeight thirdRootGamma W) := by
  induction W with
  | nil => simp
  | @cons a b c h W' ih =>
    have hsym : X.hermitianAdjMatrix thirdRootGamma b a =
        star (X.hermitianAdjMatrix thirdRootGamma a b) :=
      ((X.isHermitian_hermitianAdjMatrix thirdRootGamma).apply b a).symm
    rw [SimpleGraph.walkProd_cons, ih, hsym, SimpleGraph.Walk.length_cons, walkWeight_cons,
      star_mul, pow_succ]
    ring

section FiniteSingularity

variable [Fintype V] [DecidableEq V]

/-- **Singularity characterization of $Q_\gamma(X)$ (connected case)**: for a weakly connected
finite mixed graph `X`, `gammaSignlessLapMatrix X` has determinant `0` if and only if `X` is
$\gamma$-monostore and `X.underlyingGraph` is bipartite. -/
theorem det_gammaSignlessLapMatrix_eq_zero_iff_of_connected {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (hconn : X.underlyingGraph.Connected) :
    (gammaSignlessLapMatrix X).det = 0 ↔
      X.IsMonostore thirdRootGamma ∧ X.underlyingGraph.IsBipartite := by
  rw [det_gammaSignlessLapMatrix_eq_zero_iff_exists_adj]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx_ne, hx_adj⟩
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hx_ne
    have hnz : ∀ u : V, x u ≠ 0 := fun u ↦ by
      obtain ⟨W⟩ := hconn.preconnected u u₀
      have hW := eq_neg_one_pow_mul_walkWeight_of_walk hx_adj W
      have hnorm : ‖x u‖ = ‖x u₀‖ := by
        rw [hW, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          X.norm_walkWeight_eq_one norm_thirdRootGamma W, one_mul]
      exact fun h0 ↦ hu₀ (norm_eq_zero.mp (by rw [← hnorm, h0, norm_zero]))
    have hcyc : ∀ ⦃u : V⦄ (C : X.underlyingGraph.Walk u u), C.IsCycle →
        X.walkWeight thirdRootGamma C = 1 ∧ Even C.length := fun u C _ ↦ by
      have hW := eq_neg_one_pow_mul_walkWeight_of_walk hx_adj C
      have hprod : (-1 : ℂ) ^ C.length * X.walkWeight thirdRootGamma C = 1 :=
        mul_right_cancel₀ (hnz u) (by rw [← hW, one_mul])
      exact (neg_one_pow_mul_eq_one_iff_of_pow_three_eq_one
        (walkWeight_thirdRootGamma_pow_three X C) C.length).mp hprod
    exact ⟨fun _ C hC ↦ (hcyc C hC).1,
      SimpleGraph.isBipartite_iff_forall_isCycle_even.mpr fun _ C hC ↦ (hcyc C hC).2⟩
  · rintro ⟨hmono, hbip⟩
    let w : V → V → ℂ := fun a b ↦ -X.hermitianAdjMatrix thirdRootGamma b a
    have hw : ∀ ⦃a b : V⦄, X.underlyingGraph.Adj a b → w a b * w b a = 1 := fun a b hab ↦ by
      dsimp [w]
      rw [neg_mul_neg, mul_comm]
      exact X.hermitianAdjMatrix_mul_symm_of_adj norm_thirdRootGamma hab
    have hcyc : ∀ ⦃u : V⦄ (C : X.underlyingGraph.Walk u u), C.IsCycle →
        X.underlyingGraph.walkProd w C = 1 := fun u C hC ↦ by
      rw [walkProd_neg_symm_eq, hmono C hC, star_one, mul_one,
        (SimpleGraph.isBipartite_iff_forall_isCycle_even.mp hbip C hC).neg_one_pow]
    obtain ⟨s, hsr, -, hcob⟩ := hconn.exists_walkProd_potential hw hcyc hconn.nonempty.some
    refine ⟨s, fun hs0 ↦ one_ne_zero (hsr.symm.trans (congrFun hs0 _)), fun u v huv ↦ ?_⟩
    have hstep := hcob huv
    dsimp [w] at hstep
    rw [hstep]
    calc
      s u = 1 * s u := (one_mul _).symm
      _ = (X.hermitianAdjMatrix thirdRootGamma u v * X.hermitianAdjMatrix thirdRootGamma v u) *
            s u := by
        rw [X.hermitianAdjMatrix_mul_symm_of_adj norm_thirdRootGamma huv]
      _ = -X.hermitianAdjMatrix thirdRootGamma u v *
            (s u * -X.hermitianAdjMatrix thirdRootGamma v u) := by ring

/-- For a weakly connected finite mixed graph `X`, `gammaSignlessLapMatrix X` is non-invertible if
and only if `X` is $\gamma$-monostore and `X.underlyingGraph` is bipartite. -/
theorem not_isUnit_gammaSignlessLapMatrix_iff_of_connected {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (hconn : X.underlyingGraph.Connected) :
    ¬ IsUnit (gammaSignlessLapMatrix X) ↔
      X.IsMonostore thirdRootGamma ∧ X.underlyingGraph.IsBipartite := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    det_gammaSignlessLapMatrix_eq_zero_iff_of_connected hconn]

/-- On a nonempty finite vertex type, $\lambda_n(X) = 0$ if and only if
$\det Q_\gamma(X) = 0$. -/
theorem minSignlessLapEigenvalue_eq_zero_iff_det_eq_zero (X : MixedGraph V) [Nonempty V]
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    minSignlessLapEigenvalue X = 0 ↔ (gammaSignlessLapMatrix X).det = 0 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hdet : (gammaSignlessLapMatrix X).det =
      ∏ i : Fin (Fintype.card V), (signlessLapEigenvalues₀ X i : ℂ) := by
    rw [(isHermitian_gammaSignlessLapMatrix X).det_eq_prod_eigenvalues]
    refine (Fintype.prod_equiv e _ _ fun i ↦ ?_).symm
    simp [signlessLapEigenvalues₀_def, Matrix.IsHermitian.eigenvalues, e]
  rw [hdet, Finset.prod_eq_zero_iff]
  refine ⟨fun h0 ↦ ⟨⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩,
    Finset.mem_univ _, by exact_mod_cast h0⟩, ?_⟩
  rintro ⟨i, -, hi⟩
  have hi0 : signlessLapEigenvalues₀ X i = 0 := by exact_mod_cast hi
  exact le_antisymm ((minSignlessLapEigenvalue_le X i).trans_eq hi0)
    (minSignlessLapEigenvalue_nonneg X)

/-- For a weakly connected finite mixed graph `X` on a nonempty vertex type, $\lambda_n(X) = 0$ if
and only if `X` is $\gamma$-monostore and `X.underlyingGraph` is bipartite. -/
theorem minSignlessLapEigenvalue_eq_zero_iff_of_connected {X : MixedGraph V} [Nonempty V]
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (hconn : X.underlyingGraph.Connected) :
    minSignlessLapEigenvalue X = 0 ↔
      X.IsMonostore thirdRootGamma ∧ X.underlyingGraph.IsBipartite := by
  rw [minSignlessLapEigenvalue_eq_zero_iff_det_eq_zero,
    det_gammaSignlessLapMatrix_eq_zero_iff_of_connected hconn]

/-- **Singularity characterization of $Q_\gamma(X)$**: for an arbitrary finite mixed graph `X`,
`gammaSignlessLapMatrix X` has determinant `0` if and only if some connected component of
`X.underlyingGraph` induces a $\gamma$-monostore bipartite mixed graph. -/
theorem det_gammaSignlessLapMatrix_eq_zero_iff (X : MixedGraph V) [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] :
    (gammaSignlessLapMatrix X).det = 0 ↔
      ∃ C : X.underlyingGraph.ConnectedComponent,
        (X.induce C.supp).IsMonostore thirdRootGamma ∧
          (X.underlyingGraph.induce C.supp).IsBipartite := by
  classical
  have hind_H : ∀ (C : X.underlyingGraph.ConnectedComponent) (u v : C.supp),
      (X.induce C.supp).hermitianAdjMatrix thirdRootGamma u v =
        X.hermitianAdjMatrix thirdRootGamma u.1 v.1 := fun C u v ↦ by
    simp [hermitianAdjMatrix_apply]
  rw [det_gammaSignlessLapMatrix_eq_zero_iff_exists_adj]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx_ne, hx_adj⟩
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hx_ne
    let C : X.underlyingGraph.ConnectedComponent := X.underlyingGraph.connectedComponentMk u₀
    have hconnC : (X.induce C.supp).underlyingGraph.Connected := by
      rw [underlyingGraph_induce]
      exact C.connected_toSimpleGraph
    refine ⟨C, ?_⟩
    rw [← underlyingGraph_induce]
    refine (det_gammaSignlessLapMatrix_eq_zero_iff_of_connected hconnC).mp ?_
    rw [det_gammaSignlessLapMatrix_eq_zero_iff_exists_adj (X.induce C.supp)]
    refine ⟨fun u ↦ x u.1, ?_, fun u v huv ↦ ?_⟩
    · intro h0
      have hmem : u₀ ∈ C.supp := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
      exact hu₀ (congrFun h0 ⟨u₀, hmem⟩)
    · rw [hind_H C u v]
      rw [underlyingGraph_induce] at huv
      exact hx_adj huv
  · rintro ⟨C, hmono, hbip⟩
    have hconnC : (X.induce C.supp).underlyingGraph.Connected := by
      rw [underlyingGraph_induce]
      exact C.connected_toSimpleGraph
    have hdetC : (gammaSignlessLapMatrix (X.induce C.supp)).det = 0 :=
      (det_gammaSignlessLapMatrix_eq_zero_iff_of_connected hconnC).mpr
        ⟨hmono, by rwa [underlyingGraph_induce]⟩
    obtain ⟨y, hy_ne, hy_adj⟩ :=
      (det_gammaSignlessLapMatrix_eq_zero_iff_exists_adj (X.induce C.supp)).mp hdetC
    let x : V → ℂ := fun v ↦ if hv : v ∈ C.supp then y ⟨v, hv⟩ else 0
    refine ⟨x, ?_, fun u v huv ↦ ?_⟩
    · intro hx0
      obtain ⟨⟨u₀, hu₀⟩, hy₀⟩ := Function.ne_iff.mp hy_ne
      have hx_u₀ := congrFun hx0 u₀
      simp only [x, hu₀, ↓reduceDIte, Pi.zero_apply] at hx_u₀
      exact hy₀ hx_u₀
    · by_cases hu : u ∈ C.supp
      · have hv : v ∈ C.supp := (C.mem_supp_congr_adj huv).mp hu
        have huvC : (X.induce C.supp).underlyingGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
          rw [underlyingGraph_induce]; exact huv
        have hstep := hy_adj huvC
        rw [hind_H C ⟨u, hu⟩ ⟨v, hv⟩] at hstep
        simpa only [x, hu, hv, ↓reduceDIte] using hstep
      · have hv : v ∉ C.supp := fun hv ↦ hu ((C.mem_supp_congr_adj huv).mpr hv)
        simp only [x, hu, hv, ↓reduceDIte, mul_zero]

/-- For an arbitrary finite mixed graph `X`, `gammaSignlessLapMatrix X` is non-invertible if and
only if some connected component of `X.underlyingGraph` induces a $\gamma$-monostore bipartite
mixed graph. -/
theorem not_isUnit_gammaSignlessLapMatrix_iff (X : MixedGraph V) [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] :
    ¬ IsUnit (gammaSignlessLapMatrix X) ↔
      ∃ C : X.underlyingGraph.ConnectedComponent,
        (X.induce C.supp).IsMonostore thirdRootGamma ∧
          (X.underlyingGraph.induce C.supp).IsBipartite := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    det_gammaSignlessLapMatrix_eq_zero_iff]

/-- For a finite mixed graph `X` on a nonempty vertex type, $\lambda_n(X) = 0$ if and only if some
connected component of `X.underlyingGraph` induces a $\gamma$-monostore bipartite mixed graph. -/
theorem minSignlessLapEigenvalue_eq_zero_iff (X : MixedGraph V) [Nonempty V]
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    minSignlessLapEigenvalue X = 0 ↔
      ∃ C : X.underlyingGraph.ConnectedComponent,
        (X.induce C.supp).IsMonostore thirdRootGamma ∧
          (X.underlyingGraph.induce C.supp).IsBipartite := by
  rw [minSignlessLapEigenvalue_eq_zero_iff_det_eq_zero, det_gammaSignlessLapMatrix_eq_zero_iff]

/-- If $Q_\gamma(X)$ is non-singular on a nonempty finite vertex type, then $\lambda_n(X) > 0$. -/
theorem minSignlessLapEigenvalue_pos_of_det_ne_zero {X : MixedGraph V} [Nonempty V]
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (hdet : (gammaSignlessLapMatrix X).det ≠ 0) :
    0 < minSignlessLapEigenvalue X :=
  lt_of_le_of_ne (minSignlessLapEigenvalue_nonneg X) fun h ↦
    hdet ((minSignlessLapEigenvalue_eq_zero_iff_det_eq_zero X).mp h.symm)

/-- If $Q_\gamma(X)$ is non-singular on a nonempty finite vertex type, then `X` has at least `3`
underlying edges (since every graph with at most `2` edges is acyclic, hence bipartite and
$\gamma$-monostore on every connected component). -/
theorem three_le_edgeCount_of_det_gammaSignlessLapMatrix_ne_zero {X : MixedGraph V} [Nonempty V]
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (hdet : (gammaSignlessLapMatrix X).det ≠ 0) :
    3 ≤ X.edgeCount := by
  by_contra hnot
  have hlt : X.edgeCount < 3 := Nat.lt_of_not_ge hnot
  let C : X.underlyingGraph.ConnectedComponent :=
    X.underlyingGraph.connectedComponentMk (Classical.arbitrary V)
  have hacyc : (X.underlyingGraph.induce C.supp).IsAcyclic := fun _ p hp ↦ by
    have hmap : (p.map C.toSimpleGraph_hom).IsCycle := hp.map Subtype.val_injective
    have hle : 3 ≤ X.edgeCount :=
      hmap.three_le_length.trans hmap.isTrail.length_le_card_edgeFinset
    exact hlt.not_ge hle
  have hmono : (X.induce C.supp).IsMonostore thirdRootGamma :=
    (X.induce C.supp).isMonostore_of_isAcyclic thirdRootGamma (by rwa [underlyingGraph_induce])
  have hbip : (X.underlyingGraph.induce C.supp).IsBipartite :=
    SimpleGraph.isBipartite_iff_forall_isCycle_even.mpr fun _ p hp ↦ (hacyc p hp).elim
  exact hdet ((det_gammaSignlessLapMatrix_eq_zero_iff X).mpr ⟨C, hmono, hbip⟩)

end FiniteSingularity

end Singularity

/-! ### 5. Equation (5) and Theorem 4 — Degree Bounds on $\lambda_1(X)$ -/

section DegreeBounds

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Every $H_\gamma$-eigenvalue $\mu_i$ of a finite mixed graph `X` on a nonempty vertex type
satisfies $|\mu_i| \le \max_{u \in V(X)} \deg(u)$. -/
theorem abs_hermitianEigenvalues₀_thirdRootGamma_le_maxDegree (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (i : Fin (Fintype.card V)) :
    |X.hermitianEigenvalues₀ thirdRootGamma i| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun u ↦ (X.degree u : ℝ)) :=
  X.abs_hermitianEigenvalues₀_le_maxDegree norm_thirdRootGamma i

/-- Maximum-degree lower bound on the largest $Q$-eigenvalue of a finite mixed graph `X` on a
nonempty vertex type: $\max_{u \in V(X)} \deg(u) \le \lambda_1(X)$. -/
theorem maxDegree_le_maxSignlessLapEigenvalue (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    Finset.univ.sup' Finset.univ_nonempty (fun u ↦ (X.degree u : ℝ)) ≤
      maxSignlessLapEigenvalue X := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_
  have hdiag := re_diag_le_maxEigenvalue (isHermitian_gammaSignlessLapMatrix X) u
  rw [gammaSignlessLapMatrix_diag, Complex.natCast_re] at hdiag
  exact hdiag

/-- If a finite mixed graph has at least one underlying edge, then $\lambda_1(X) > 0$. -/
theorem maxSignlessLapEigenvalue_pos_of_edgeFinset_nonempty {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (he : X.underlyingGraph.edgeFinset.Nonempty) :
    0 < maxSignlessLapEigenvalue X := by
  have hm : (0 : ℝ) < (X.edgeCount : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr he
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := V)
  have hsum : 2 * (X.edgeCount : ℝ) ≤ (Fintype.card V : ℝ) * maxSignlessLapEigenvalue X := by
    calc
      2 * (X.edgeCount : ℝ) = ∑ i : Fin (Fintype.card V), signlessLapEigenvalues₀ X i :=
        (sum_signlessLapEigenvalues₀ X).symm
      _ ≤ ∑ _i : Fin (Fintype.card V), maxSignlessLapEigenvalue X :=
        Finset.sum_le_sum fun i _ ↦ le_maxSignlessLapEigenvalue X i
      _ = (Fintype.card V : ℝ) * maxSignlessLapEigenvalue X := by
        simp [Finset.sum_const, nsmul_eq_mul]
  nlinarith

/-- Largest-eigenvalue shift identity between $Q_\gamma(X)$ and $H_\gamma(AL_X)$ for any finite
mixed graph `X` with at least one underlying edge: $\lambda_1(X) = \mu_1(AL_X) + 2$. -/
theorem maxSignlessLapEigenvalue_eq_maxHermitianEigenvalue_algebraicLineGraph_add_two
    {X : MixedGraph V} [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (he : X.underlyingGraph.edgeFinset.Nonempty) :
    have : Nonempty X.underlyingGraph.edgeSet :=
      let ⟨e₀, he₀⟩ := he; ⟨⟨e₀, SimpleGraph.mem_edgeFinset.mp he₀⟩⟩
    maxSignlessLapEigenvalue X =
      (algebraicLineGraph X).hermitianEigenvalues₀ thirdRootGamma ⟨0, Fintype.card_pos⟩ + 2 := by
  have hneE : Nonempty X.underlyingGraph.edgeSet := by
    obtain ⟨e₀, he₀⟩ := he
    exact ⟨⟨e₀, SimpleGraph.mem_edgeFinset.mp he₀⟩⟩
  have hlam_pos : 0 < maxSignlessLapEigenvalue X :=
    maxSignlessLapEigenvalue_pos_of_edgeFinset_nonempty he
  have hrootQ : Polynomial.eval (maxSignlessLapEigenvalue X : ℂ)
      (gammaSignlessLapMatrix X).charpoly = 0 := by
    have hmemQ : (maxSignlessLapEigenvalue X : ℂ) ∈
        (gammaSignlessLapMatrix X).charpoly.roots := by
      rw [(isHermitian_gammaSignlessLapMatrix X).roots_charpoly_eq_eigenvalues₀]
      exact Multiset.mem_map.mpr
        ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    exact (Polynomial.isRoot_of_mem_roots hmemQ).eq_zero
  have hz : ((maxSignlessLapEigenvalue X : ℂ) - 2) + 2 ≠ 0 := by
    rw [sub_add_cancel]
    exact Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  have hrootAL : Polynomial.eval ((maxSignlessLapEigenvalue X : ℂ) - 2)
      ((algebraicLineGraph X).hermitianAdjMatrix thirdRootGamma).charpoly = 0 := by
    rw [eval_charpoly_algebraicLineGraph X hz, sub_add_cancel, hrootQ, mul_zero]
  have hmemAL : ((maxSignlessLapEigenvalue X - 2 : ℝ) : ℂ) ∈
      ((algebraicLineGraph X).hermitianAdjMatrix thirdRootGamma).charpoly.roots := by
    rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def]
    simpa [Complex.ofReal_sub] using hrootAL
  rw [((algebraicLineGraph X).isHermitian_hermitianAdjMatrix
      thirdRootGamma).roots_charpoly_eq_eigenvalues₀] at hmemAL
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmemAL
  have hle_mu : maxSignlessLapEigenvalue X - 2 ≤
      (algebraicLineGraph X).hermitianEigenvalues₀ thirdRootGamma ⟨0, Fintype.card_pos⟩ := by
    have h1 : maxSignlessLapEigenvalue X - 2 =
        (algebraicLineGraph X).hermitianEigenvalues₀ thirdRootGamma j :=
      Complex.ofReal_injective hj.symm
    rw [h1]
    exact (algebraicLineGraph X).hermitianEigenvalues₀_antitone thirdRootGamma (Fin.zero_le j)
  set μ₁ := (algebraicLineGraph X).hermitianEigenvalues₀ thirdRootGamma ⟨0, Fintype.card_pos⟩
  have hB_psd : ((gammaIncMatrix X)ᴴ * gammaIncMatrix X).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self (gammaIncMatrix X)
  have hmu_trace : 0 < ∑ i : Fin (Fintype.card X.underlyingGraph.edgeSet),
      (((algebraicLineGraph X).hermitianEigenvalues₀ thirdRootGamma i) + 2) := by
    have htr : ∑ i : Fin (Fintype.card X.underlyingGraph.edgeSet),
        (algebraicLineGraph X).hermitianEigenvalues₀ thirdRootGamma i = 0 :=
      (algebraicLineGraph X).sum_hermitianEigenvalues₀ thirdRootGamma
    have hm : (0 : ℝ) < (Fintype.card X.underlyingGraph.edgeSet : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := X.underlyingGraph.edgeSet)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, htr,
      zero_add]
    positivity
  have hmu_pos : 0 < μ₁ + 2 := by
    have hsum_le : ∑ i : Fin (Fintype.card X.underlyingGraph.edgeSet),
        (((algebraicLineGraph X).hermitianEigenvalues₀ thirdRootGamma i) + 2) ≤
        (Fintype.card X.underlyingGraph.edgeSet : ℝ) * (μ₁ + 2) := by
      calc ∑ i : Fin (Fintype.card X.underlyingGraph.edgeSet),
              (((algebraicLineGraph X).hermitianEigenvalues₀ thirdRootGamma i) + 2)
          ≤ ∑ _i : Fin (Fintype.card X.underlyingGraph.edgeSet), (μ₁ + 2) :=
            Finset.sum_le_sum fun i _ ↦
              add_le_add
                ((algebraicLineGraph X).hermitianEigenvalues₀_antitone thirdRootGamma
                  (Fin.zero_le i))
                le_rfl
        _ = (Fintype.card X.underlyingGraph.edgeSet : ℝ) * (μ₁ + 2) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_add]
    have hm : (0 : ℝ) < (Fintype.card X.underlyingGraph.edgeSet : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := X.underlyingGraph.edgeSet)
    nlinarith
  have hrootAL_mu : Polynomial.eval (μ₁ : ℂ)
      ((algebraicLineGraph X).hermitianAdjMatrix thirdRootGamma).charpoly = 0 := by
    have hmem : (μ₁ : ℂ) ∈
        ((algebraicLineGraph X).hermitianAdjMatrix thirdRootGamma).charpoly.roots := by
      rw [((algebraicLineGraph X).isHermitian_hermitianAdjMatrix
          thirdRootGamma).roots_charpoly_eq_eigenvalues₀]
      exact Multiset.mem_map.mpr
        ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    exact (Polynomial.isRoot_of_mem_roots hmem).eq_zero
  have hmu_nz : (μ₁ : ℂ) + 2 ≠ 0 := by exact_mod_cast hmu_pos.ne'
  have hev := eval_charpoly_algebraicLineGraph X hmu_nz
  rw [hrootAL_mu] at hev
  have hpow_nz : ((μ₁ : ℂ) + 2) ^ ((X.edgeCount : ℤ) - (Fintype.card V : ℤ)) ≠ 0 :=
    zpow_ne_zero _ hmu_nz
  have hrootQ_mu : Polynomial.eval ((μ₁ + 2 : ℝ) : ℂ) (gammaSignlessLapMatrix X).charpoly = 0 := by
    simpa [Complex.ofReal_add] using (mul_eq_zero.mp hev.symm).resolve_left hpow_nz
  have hmemQ_mu : ((μ₁ + 2 : ℝ) : ℂ) ∈ (gammaSignlessLapMatrix X).charpoly.roots := by
    rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def]
    exact hrootQ_mu
  rw [(isHermitian_gammaSignlessLapMatrix X).roots_charpoly_eq_eigenvalues₀] at hmemQ_mu
  obtain ⟨k, -, hk⟩ := Multiset.mem_map.mp hmemQ_mu
  have hmu_le : μ₁ + 2 ≤ maxSignlessLapEigenvalue X := by
    have hk_eq : μ₁ + 2 = signlessLapEigenvalues₀ X k := Complex.ofReal_injective hk.symm
    rw [hk_eq]
    exact le_maxSignlessLapEigenvalue X k
  linarith

/-- Maximum edge-degree-sum upper bound on the largest $Q$-eigenvalue: if a finite mixed graph `X`
on a nonempty vertex type has at least one underlying edge, then
$\lambda_1(X) \le \max_{uv \in E(\Gamma(X))} (\deg(u) + \deg(v))$. -/
theorem maxSignlessLapEigenvalue_le_max_edgeDegreeSum {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (he : X.underlyingGraph.edgeFinset.Nonempty) :
    maxSignlessLapEigenvalue X ≤
      X.underlyingGraph.edgeFinset.sup' he (fun e ↦ (X.edgeDegreeSum e : ℝ)) := by
  have hneE : Nonempty X.underlyingGraph.edgeSet := by
    obtain ⟨e₀, he₀⟩ := he
    exact ⟨⟨e₀, SimpleGraph.mem_edgeFinset.mp he₀⟩⟩
  have heq := maxSignlessLapEigenvalue_eq_maxHermitianEigenvalue_algebraicLineGraph_add_two he
  have hspec := abs_hermitianEigenvalues₀_thirdRootGamma_le_maxDegree (algebraicLineGraph X)
    ⟨0, Fintype.card_pos⟩
  have hdeg_le :
      Finset.univ.sup' Finset.univ_nonempty
          (fun e : X.underlyingGraph.edgeSet ↦ ((algebraicLineGraph X).degree e : ℝ)) ≤
        X.underlyingGraph.edgeFinset.sup' he (fun e ↦ (X.edgeDegreeSum e : ℝ)) - 2 := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun e _ ↦ ?_
    have hadd : ((algebraicLineGraph X).degree e : ℝ) + 2 = (X.edgeDegreeSum e.1 : ℝ) := by
      exact_mod_cast degree_algebraicLineGraph_add_two X e
    have hsup : (X.edgeDegreeSum e.1 : ℝ) ≤
        X.underlyingGraph.edgeFinset.sup' he (fun e' ↦ (X.edgeDegreeSum e' : ℝ)) :=
      Finset.le_sup' (fun e' ↦ (X.edgeDegreeSum e' : ℝ)) (SimpleGraph.mem_edgeFinset.mpr e.2)
    linarith
  have habs : (algebraicLineGraph X).hermitianEigenvalues₀ thirdRootGamma ⟨0, Fintype.card_pos⟩ ≤
      |(algebraicLineGraph X).hermitianEigenvalues₀ thirdRootGamma ⟨0, Fintype.card_pos⟩| :=
    le_abs_self _
  linarith [heq, habs.trans (hspec.trans hdeg_le)]

/-- Two-sided degree bounds on the largest $Q$-eigenvalue: for a finite mixed graph `X` on a
nonempty vertex type with at least one underlying edge,
$\max_{u \in V(X)} \deg(u) \le \lambda_1(X) \le \max_{uv \in E(\Gamma(X))} (\deg(u) + \deg(v))$. -/
theorem maxDegree_le_and_maxSignlessLapEigenvalue_le {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (he : X.underlyingGraph.edgeFinset.Nonempty) :
    Finset.univ.sup' Finset.univ_nonempty (fun u ↦ (X.degree u : ℝ)) ≤
        maxSignlessLapEigenvalue X ∧
      maxSignlessLapEigenvalue X ≤
        X.underlyingGraph.edgeFinset.sup' he (fun e ↦ (X.edgeDegreeSum e : ℝ)) :=
  ⟨maxDegree_le_maxSignlessLapEigenvalue X, maxSignlessLapEigenvalue_le_max_edgeDegreeSum he⟩

/-- For any finite mixed graph `X` on a nonempty vertex type,
$\lambda_1(X) \le 2 \max_{u \in V(X)} \deg(u)$. -/
theorem maxSignlessLapEigenvalue_le_two_mul_maxDegree (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    maxSignlessLapEigenvalue X ≤
      2 * Finset.univ.sup' Finset.univ_nonempty (fun u ↦ (X.degree u : ℝ)) := by
  by_cases he : X.underlyingGraph.edgeFinset.Nonempty
  · refine (maxSignlessLapEigenvalue_le_max_edgeDegreeSum he).trans ?_
    refine Finset.sup'_le he _ fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      rw [edgeDegreeSum_mk, Nat.cast_add]
      have hu : (X.degree u : ℝ) ≤
          Finset.univ.sup' Finset.univ_nonempty (fun w ↦ (X.degree w : ℝ)) :=
        Finset.le_sup' (fun w ↦ (X.degree w : ℝ)) (Finset.mem_univ u)
      have hv : (X.degree v : ℝ) ≤
          Finset.univ.sup' Finset.univ_nonempty (fun w ↦ (X.degree w : ℝ)) :=
        Finset.le_sup' (fun w ↦ (X.degree w : ℝ)) (Finset.mem_univ v)
      linarith
  · have hm : X.edgeCount = 0 := by
      rw [edgeCount_def, Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty]
    have hsum : ∑ i : Fin (Fintype.card V), signlessLapEigenvalues₀ X i = 0 := by
      rw [sum_signlessLapEigenvalues₀, hm, Nat.cast_zero, mul_zero]
    have h0 : maxSignlessLapEigenvalue X = 0 := by
      rw [maxSignlessLapEigenvalue_def]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        signlessLapEigenvalues₀_nonneg X i).mp hsum ⟨0, Fintype.card_pos⟩ (Finset.mem_univ _)
    rw [h0]
    have hnn : (0 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun w ↦ (X.degree w : ℝ)) := by
      have h0' : (0 : ℝ) ≤ (X.degree (Classical.arbitrary V) : ℝ) := Nat.cast_nonneg _
      exact h0'.trans (Finset.le_sup' (fun w ↦ (X.degree w : ℝ)) (Finset.mem_univ _))
    linarith

end DegreeBounds

end Papers.arxiv_2205_12359
