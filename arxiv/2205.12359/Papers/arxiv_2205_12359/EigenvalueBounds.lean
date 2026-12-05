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

public import Papers.arxiv_2205_12359.SignlessSpectrum

/-!
# Extreme Eigenvalue Bounds, Spread, and $\gamma$-Switching Cospectrality

This module formalizes Section 3 (lines 257–398, excluding the concrete figure witnesses in
`FigureWitnesses.lean`) of `arXiv:2205.12359v1`: phase-twisted spectral projector convex weights
along edges and arcs, edge-count bounds for the extreme $Q$-eigenvalues $\lambda_1(X)$ and
$\lambda_n(X)$ (Theorem 6), the spread lower bounds $\lambda_1(X) - \lambda_n(X) \ge 4 / n$
(Corollary 1) and $\lambda_1(X) - \lambda_n(X) \ge 2$ (Theorem 7), the digon-arc average lower
bound $\lambda_1(X) \ge (4 l + k) / n$ with sharpness on regular unoriented graphs (Theorem 8),
and unitary diagonal $\gamma$-switching similarity and cospectrality.

## Main declarations

- **Edge/arc spectral-projector convex weights**:
  `sum_re_star_gammaSignlessLapMatrix_mul_rankOneProj`,
  `abs_re_star_gammaSignlessLapMatrix_mul_rankOneProj_le_half`,
  `sum_signlessLapEigenvalues₀_mul_re_star_mul_rankOneProj`,
  `sum_sq_signlessLapEigenvalues₀_mul_re_star_mul_rankOneProj`,
  `edgeProjWeightAdd`, `edgeProjWeightAdd_def`,
  `edgeProjWeightSub`, `edgeProjWeightSub_def`,
  `edgeProjWeightAdd_nonneg`, `edgeProjWeightSub_nonneg`,
  `edgeProjWeightAdd_le_two_div_card`, `edgeProjWeightSub_le_two_div_card`,
  `sum_edgeProjWeightAdd`, `sum_edgeProjWeightSub`,
  `sum_edgeProjWeightAdd_mul_signlessLapEigenvalues₀`,
  `sum_edgeProjWeightSub_mul_signlessLapEigenvalues₀`,
  `sum_edgeProjWeightAdd_mul_sq_signlessLapEigenvalues₀`,
  `sum_edgeProjWeightSub_mul_sq_signlessLapEigenvalues₀`.
- **Extreme eigenvalue and spread bounds**:
  `card_div_two_mul_minSignlessLapEigenvalue_add_one_le_edgeCount`,
  `edgeCount_le_card_div_two_mul_maxSignlessLapEigenvalue_sub_one`,
  `minSignlessLapEigenvalue_and_maxSignlessLapEigenvalue_edgeCount_bounds`,
  `four_div_card_le_signlessLapSpread`, `two_le_signlessLapSpread`.
- **Digon-arc entry sum, lower bound on $\lambda_1(X)$, and regular sharpness**:
  `sum_hermitianAdjMatrix_thirdRootGamma_entries`,
  `sum_gammaSignlessLapMatrix_entries`,
  `four_mul_digonCount_add_arcCount_div_card_le`,
  `maxSignlessLapEigenvalue_ofSimpleGraph_isRegularOfDegree`,
  `maxSignlessLapEigenvalue_ofSimpleGraph_eq_of_isRegularOfDegree`.
- **$\gamma$-switching similarity and cospectrality**:
  `gammaSwitchVec`, `gammaSwitchVec_def`, `norm_gammaSwitchVec`, `gammaSwitch`,
  `gammaSwitch_digon_adj`, `gammaSwitch_arc`,
  `instDecidableRelGammaSwitchDigonAdj`, `instDecidableRelGammaSwitchArc`,
  `underlyingGraph_gammaSwitch`, `hermitianAdjMatrix_gammaSwitch_apply`,
  `gammaSwitch_digon_adj_iff_star_mul_eq_one`,
  `gammaSwitch_arc_iff_star_mul_eq_thirdRootGamma`,
  `gammaSwitch_zero`, `gammaSwitch_gammaSwitch`, `edgeCount_gammaSwitch`,
  `degree_gammaSwitch`, `hermitianAdjMatrix_gammaSwitch`, `gammaSignlessLapMatrix_gammaSwitch`,
  `charpoly_gammaSignlessLapMatrix_gammaSwitch`, `signlessLapEigenvalues₀_gammaSwitch`,
  `maxSignlessLapEigenvalue_gammaSwitch`, `minSignlessLapEigenvalue_gammaSwitch`,
  `four_mul_digonCount_add_arcCount_gammaSwitch_div_card_le`.

## Source correspondence

`signless10.tex` (`arXiv:2205.12359v1`, Section 3):
- `\label{ineq1}`, and `\label{tr}` (Theorem 6 and Equations 11–12, lines 257–299):
  `edgeProjWeightAdd`, `edgeProjWeightSub`,
  `sum_edgeProjWeightAdd_mul_signlessLapEigenvalues₀`,
  `sum_edgeProjWeightSub_mul_signlessLapEigenvalues₀`,
  `card_div_two_mul_minSignlessLapEigenvalue_add_one_le_edgeCount`,
  `edgeCount_le_card_div_two_mul_maxSignlessLapEigenvalue_sub_one`,
  `minSignlessLapEigenvalue_and_maxSignlessLapEigenvalue_edgeCount_bounds`.
- `\label{cor1}` (Corollary 1, lines 301–306): `four_div_card_le_signlessLapSpread`.
- Theorem 7 (refined spread lower bound, lines 309–336): `two_le_signlessLapSpread`.
- `\label{digon}` (Theorem 8 and regular unoriented sharpness remark, lines 338–365):
  `sum_gammaSignlessLapMatrix_entries`,
  `four_mul_digonCount_add_arcCount_div_card_le`,
  `maxSignlessLapEigenvalue_ofSimpleGraph_isRegularOfDegree`,
  `maxSignlessLapEigenvalue_ofSimpleGraph_eq_of_isRegularOfDegree`.
- Example 1 ($\gamma$-switching similarity, lines 385–398; concrete 7-vertex witness in
  `FigureWitnesses.lean`):
  `gammaSwitch`, `gammaSignlessLapMatrix_gammaSwitch`,
  `charpoly_gammaSignlessLapMatrix_gammaSwitch`,
  `four_mul_digonCount_add_arcCount_gammaSwitch_div_card_le`.

## Formalization notes

- Theorem 6 (`\label{ineq1}`, lines 257–262), Corollary 1 (`\label{cor1}`, lines 301–306), and
  Theorem 7 (lines 309–314) assume a non-edgeless mixed graph
  (`X.underlyingGraph.edgeFinset.Nonempty`), matching lines 267 and 316 of their proofs where an
  underlying edge or arc $uv$ of $X$ is chosen; using phase-aligned projector weights
  $\overline{(Q_\gamma)_{uv}}\,(P_i)_{uv}$ avoids needing a digon directly in $X$.
- In Theorem 8 (`\label{digon}`, lines 338–364), the upper bound $\sum_{u,v} (Q_\gamma)_{uv} \le
  n \lambda_1$ follows directly from nonnegativity $\sum_{u,v} (P_i)_{uv} = |\sum_u (x_i)_u|^2
  \ge 0$ together with $\sum_{i=1}^n P_i = I$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_12359

open MixedGraph
open scoped Matrix Polynomial

/-! ### 1. Projector Convex Weights Along Underlying Edges and Arcs -/

section EdgeProjectorWeights
variable {V : Type*} [Fintype V] [DecidableEq V]

section ExplicitX
variable (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]

/-- Upper phase-aligned eigenprojector convex weight
$c_i^+ = \frac{1 + 2\,\mathrm{Re}(\overline{(Q_\gamma)_{uv}}\,(P_i)_{uv})}{|V|}$ for an ordered
vertex pair `(u, v)` of a finite mixed graph `X`. -/
noncomputable def edgeProjWeightAdd (u v : V) (i : Fin (Fintype.card V)) : ℝ :=
  (1 + 2 * (star (gammaSignlessLapMatrix X u v) *
    rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v).re) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `edgeProjWeightAdd`. -/
theorem edgeProjWeightAdd_def (u v : V) (i : Fin (Fintype.card V)) :
    edgeProjWeightAdd X u v i =
      (1 + 2 * (star (gammaSignlessLapMatrix X u v) *
        rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v).re) / (Fintype.card V : ℝ) := by
  unfold edgeProjWeightAdd; rfl

/-- Lower phase-aligned eigenprojector convex weight
$c_i^- = \frac{1 - 2\,\mathrm{Re}(\overline{(Q_\gamma)_{uv}}\,(P_i)_{uv})}{|V|}$ for an ordered
vertex pair `(u, v)` of a finite mixed graph `X`. -/
noncomputable def edgeProjWeightSub (u v : V) (i : Fin (Fintype.card V)) : ℝ :=
  (1 - 2 * (star (gammaSignlessLapMatrix X u v) *
    rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v).re) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `edgeProjWeightSub`. -/
theorem edgeProjWeightSub_def (u v : V) (i : Fin (Fintype.card V)) :
    edgeProjWeightSub X u v i =
      (1 - 2 * (star (gammaSignlessLapMatrix X u v) *
        rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v).re) / (Fintype.card V : ℝ) := by
  unfold edgeProjWeightSub; rfl

/-- Quadratic spectral-projector moment for any vertex pair `(u, v)`:
$\sum_{i=1}^n \lambda_i^2 \,\mathrm{Re}(\overline{(Q_\gamma)_{uv}}\,(P_i)_{uv}) =
\mathrm{Re}(\overline{(Q_\gamma)_{uv}}\,(Q_\gamma^2)_{uv})$. -/
theorem sum_sq_signlessLapEigenvalues₀_mul_re_star_mul_rankOneProj (u v : V) :
    ∑ i : Fin (Fintype.card V), signlessLapEigenvalues₀ X i ^ 2 *
        (star (gammaSignlessLapMatrix X u v) *
          rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v).re =
      (star (gammaSignlessLapMatrix X u v) * (gammaSignlessLapMatrix X ^ 2) u v).re := by
  have hsq : (gammaSignlessLapMatrix X ^ 2) u v =
      ∑ i : Fin (Fintype.card V), ((signlessLapEigenvalues₀ X i ^ 2 : ℝ) : ℂ) *
        rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v := by
    conv_lhs =>
      rw [sq_eq_sum_eigenvalues₀_sq_smul_rankOneProj (isHermitian_gammaSignlessLapMatrix X)]
    simp [Matrix.sum_apply, signlessLapEigenvalues₀_def]
  rw [hsq, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomm : star (gammaSignlessLapMatrix X u v) *
      (((signlessLapEigenvalues₀ X i ^ 2 : ℝ) : ℂ) *
        rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v) =
      ((signlessLapEigenvalues₀ X i ^ 2 : ℝ) : ℂ) *
        (star (gammaSignlessLapMatrix X u v) *
          rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v) := by ring
  rw [hcomm, Complex.re_ofReal_mul]

/-- Quadratic eigenvalue moment under `edgeProjWeightAdd X u v`. -/
theorem sum_edgeProjWeightAdd_mul_sq_signlessLapEigenvalues₀ (u v : V) :
    ∑ i : Fin (Fintype.card V), edgeProjWeightAdd X u v i * signlessLapEigenvalues₀ X i ^ 2 =
      ((∑ i : Fin (Fintype.card V), signlessLapEigenvalues₀ X i ^ 2) +
        2 * (star (gammaSignlessLapMatrix X u v) * (gammaSignlessLapMatrix X ^ 2) u v).re) /
        (Fintype.card V : ℝ) := by
  simp_rw [edgeProjWeightAdd_def, div_mul_eq_mul_div]
  rw [← Finset.sum_div, ← sum_sq_signlessLapEigenvalues₀_mul_re_star_mul_rankOneProj X u v,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact congrArg (· / (Fintype.card V : ℝ)) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Quadratic eigenvalue moment under `edgeProjWeightSub X u v`. -/
theorem sum_edgeProjWeightSub_mul_sq_signlessLapEigenvalues₀ (u v : V) :
    ∑ i : Fin (Fintype.card V), edgeProjWeightSub X u v i * signlessLapEigenvalues₀ X i ^ 2 =
      ((∑ i : Fin (Fintype.card V), signlessLapEigenvalues₀ X i ^ 2) -
        2 * (star (gammaSignlessLapMatrix X u v) * (gammaSignlessLapMatrix X ^ 2) u v).re) /
        (Fintype.card V : ℝ) := by
  simp_rw [edgeProjWeightSub_def, div_mul_eq_mul_div]
  rw [← Finset.sum_div, ← sum_sq_signlessLapEigenvalues₀_mul_re_star_mul_rankOneProj X u v,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact congrArg (· / (Fintype.card V : ℝ)) (Finset.sum_congr rfl fun _ _ ↦ by ring)

end ExplicitX

section ImplicitX
variable {X : MixedGraph V} [DecidableRel X.digon.Adj] [DecidableRel X.arc]

/-- For distinct vertices `u ≠ v`, the phase-twisted eigenprojector real parts sum to `0`. -/
theorem sum_re_star_gammaSignlessLapMatrix_mul_rankOneProj {u v : V} (huv : u ≠ v) :
    ∑ i : Fin (Fintype.card V),
      (star (gammaSignlessLapMatrix X u v) *
        rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v).re = 0 := by
  rw [← Complex.re_sum, ← Finset.mul_sum,
    sum_rankOneProj_apply_of_ne (isHermitian_gammaSignlessLapMatrix X) huv, mul_zero,
    Complex.zero_re]

/-- Along any underlying edge or arc of a finite mixed graph `X`, each phase-twisted eigenprojector
real part has absolute value at most `1 / 2`. -/
theorem abs_re_star_gammaSignlessLapMatrix_mul_rankOneProj_le_half {u v : V}
    (huv : X.underlyingGraph.Adj u v) (i : Fin (Fintype.card V)) :
    |(star (gammaSignlessLapMatrix X u v) *
      rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v).re| ≤ 1 / 2 :=
  abs_re_mul_rankOneProj_apply_le_half (isHermitian_gammaSignlessLapMatrix X) huv.ne
    (by rw [norm_star, norm_gammaSignlessLapMatrix_offDiag_of_adj huv]) i

/-- Along any underlying edge or arc `huv : X.underlyingGraph.Adj u v` of a finite mixed graph `X`,
$\sum_{i=1}^n \lambda_i\,\mathrm{Re}(\overline{(Q_\gamma)_{uv}}\,(P_i)_{uv}) = 1$. -/
theorem sum_signlessLapEigenvalues₀_mul_re_star_mul_rankOneProj {u v : V}
    (huv : X.underlyingGraph.Adj u v) :
    ∑ i : Fin (Fintype.card V), signlessLapEigenvalues₀ X i *
      (star (gammaSignlessLapMatrix X u v) *
        rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v).re = 1 := by
  have hunit : star (gammaSignlessLapMatrix X u v) * gammaSignlessLapMatrix X u v = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj',
      norm_gammaSignlessLapMatrix_offDiag_of_adj huv, Complex.ofReal_one, one_pow]
  have hexpand : star (gammaSignlessLapMatrix X u v) * gammaSignlessLapMatrix X u v =
      ∑ i : Fin (Fintype.card V), (signlessLapEigenvalues₀ X i : ℂ) *
        (star (gammaSignlessLapMatrix X u v) *
          rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v) := by
    conv_lhs =>
      rhs
      rw [apply_eq_sum_eigenvalues₀_mul_rankOneProj (isHermitian_gammaSignlessLapMatrix X) u v]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← signlessLapEigenvalues₀_def]; ring
  have hre := congrArg Complex.re (hunit.symm.trans hexpand)
  rw [Complex.one_re, Complex.re_sum] at hre
  exact (Finset.sum_congr rfl fun i _ ↦
    (Complex.re_ofReal_mul (signlessLapEigenvalues₀ X i) _).symm).trans hre.symm

/-- Along any underlying edge or arc, `0 ≤ edgeProjWeightAdd X u v i`. -/
theorem edgeProjWeightAdd_nonneg {u v : V} (huv : X.underlyingGraph.Adj u v)
    (i : Fin (Fintype.card V)) : 0 ≤ edgeProjWeightAdd X u v i := by
  rw [edgeProjWeightAdd_def]
  have hb := (abs_le.mp (abs_re_star_gammaSignlessLapMatrix_mul_rankOneProj_le_half huv i)).1
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

/-- Along any underlying edge or arc, `0 ≤ edgeProjWeightSub X u v i`. -/
theorem edgeProjWeightSub_nonneg {u v : V} (huv : X.underlyingGraph.Adj u v)
    (i : Fin (Fintype.card V)) : 0 ≤ edgeProjWeightSub X u v i := by
  rw [edgeProjWeightSub_def]
  have hb := (abs_le.mp (abs_re_star_gammaSignlessLapMatrix_mul_rankOneProj_le_half huv i)).2
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

/-- Along any underlying edge or arc, `edgeProjWeightAdd X u v i ≤ 2 / |V|`. -/
theorem edgeProjWeightAdd_le_two_div_card {u v : V} (huv : X.underlyingGraph.Adj u v)
    (i : Fin (Fintype.card V)) : edgeProjWeightAdd X u v i ≤ 2 / (Fintype.card V : ℝ) := by
  rw [edgeProjWeightAdd_def]
  have hb := (abs_le.mp (abs_re_star_gammaSignlessLapMatrix_mul_rankOneProj_le_half huv i)).2
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- Along any underlying edge or arc, `edgeProjWeightSub X u v i ≤ 2 / |V|`. -/
theorem edgeProjWeightSub_le_two_div_card {u v : V} (huv : X.underlyingGraph.Adj u v)
    (i : Fin (Fintype.card V)) : edgeProjWeightSub X u v i ≤ 2 / (Fintype.card V : ℝ) := by
  rw [edgeProjWeightSub_def]
  have hb := (abs_le.mp (abs_re_star_gammaSignlessLapMatrix_mul_rankOneProj_le_half huv i)).1
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- Along any underlying edge or arc, the weights `edgeProjWeightAdd X u v` sum to `1`. -/
theorem sum_edgeProjWeightAdd {u v : V} (huv : X.underlyingGraph.Adj u v) :
    ∑ i : Fin (Fintype.card V), edgeProjWeightAdd X u v i = 1 := by
  have hne : Nonempty V := ⟨u⟩
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [edgeProjWeightAdd_def]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_re_star_gammaSignlessLapMatrix_mul_rankOneProj (X := X) huv.ne, mul_zero, add_zero]
  simp [Finset.sum_const]

/-- Along any underlying edge or arc, the weights `edgeProjWeightSub X u v` sum to `1`. -/
theorem sum_edgeProjWeightSub {u v : V} (huv : X.underlyingGraph.Adj u v) :
    ∑ i : Fin (Fintype.card V), edgeProjWeightSub X u v i = 1 := by
  have hne : Nonempty V := ⟨u⟩
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [edgeProjWeightSub_def]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_re_star_gammaSignlessLapMatrix_mul_rankOneProj (X := X) huv.ne, mul_zero, sub_zero]
  simp [Finset.sum_const]

/-- First eigenvalue moment under `edgeProjWeightAdd X u v`: along any underlying edge or arc,
$\sum_{i=1}^n c_i^+ \lambda_i = \frac{2 m + 2}{|V|}$. -/
theorem sum_edgeProjWeightAdd_mul_signlessLapEigenvalues₀ {u v : V}
    (huv : X.underlyingGraph.Adj u v) :
    ∑ i : Fin (Fintype.card V), edgeProjWeightAdd X u v i * signlessLapEigenvalues₀ X i =
      (2 * (X.edgeCount : ℝ) + 2) / (Fintype.card V : ℝ) := by
  simp_rw [edgeProjWeightAdd_def, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  have hnum : ∑ i : Fin (Fintype.card V),
      (1 + 2 * (star (gammaSignlessLapMatrix X u v) *
        rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v).re) *
        signlessLapEigenvalues₀ X i =
      (∑ i : Fin (Fintype.card V), signlessLapEigenvalues₀ X i) +
        2 * ∑ i : Fin (Fintype.card V), signlessLapEigenvalues₀ X i *
          (star (gammaSignlessLapMatrix X u v) *
            rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v).re := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hnum, sum_signlessLapEigenvalues₀ X,
    sum_signlessLapEigenvalues₀_mul_re_star_mul_rankOneProj huv, mul_one]

/-- First eigenvalue moment under `edgeProjWeightSub X u v`: along any underlying edge or arc,
$\sum_{i=1}^n c_i^- \lambda_i = \frac{2 m - 2}{|V|}$. -/
theorem sum_edgeProjWeightSub_mul_signlessLapEigenvalues₀ {u v : V}
    (huv : X.underlyingGraph.Adj u v) :
    ∑ i : Fin (Fintype.card V), edgeProjWeightSub X u v i * signlessLapEigenvalues₀ X i =
      (2 * (X.edgeCount : ℝ) - 2) / (Fintype.card V : ℝ) := by
  simp_rw [edgeProjWeightSub_def, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  have hnum : ∑ i : Fin (Fintype.card V),
      (1 - 2 * (star (gammaSignlessLapMatrix X u v) *
        rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v).re) *
        signlessLapEigenvalues₀ X i =
      (∑ i : Fin (Fintype.card V), signlessLapEigenvalues₀ X i) -
        2 * ∑ i : Fin (Fintype.card V), signlessLapEigenvalues₀ X i *
          (star (gammaSignlessLapMatrix X u v) *
            rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v).re := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hnum, sum_signlessLapEigenvalues₀ X,
    sum_signlessLapEigenvalues₀_mul_re_star_mul_rankOneProj huv, mul_one]

end ImplicitX
end EdgeProjectorWeights

/-! ### 2. Theorem 6, Corollary 1, and Theorem 7 — Extreme Eigenvalue and Spread Bounds -/

section ExtremeAndSpreadBounds
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {X : MixedGraph V}
  [DecidableRel X.digon.Adj] [DecidableRel X.arc]

/-- Edge-count upper bound on the smallest $Q$-eigenvalue: for any finite mixed graph `X` on a
nonempty vertex type with at least one underlying edge,
$\frac{|V|}{2}\,\lambda_n(X) + 1 \le |E(\Gamma(X))|$. -/
theorem card_div_two_mul_minSignlessLapEigenvalue_add_one_le_edgeCount
    (he : X.underlyingGraph.edgeFinset.Nonempty) :
    ((Fintype.card V : ℝ) / 2) * minSignlessLapEigenvalue X + 1 ≤ (X.edgeCount : ℝ) := by
  obtain ⟨e, he_mem⟩ := he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : X.underlyingGraph.Adj u v := SimpleGraph.mem_edgeFinset.mp he_mem
    have hmin : minSignlessLapEigenvalue X ≤
        ∑ i : Fin (Fintype.card V), edgeProjWeightSub X u v i * signlessLapEigenvalues₀ X i := by
      rw [minSignlessLapEigenvalue_def]
      simpa only [signlessLapEigenvalues₀_def] using
        minEigenvalue_le_sum_mul_eigenvalues₀ (isHermitian_gammaSignlessLapMatrix X)
          (edgeProjWeightSub_nonneg huv) (sum_edgeProjWeightSub huv)
    rw [sum_edgeProjWeightSub_mul_signlessLapEigenvalues₀ huv] at hmin
    have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    linarith [(le_div_iff₀ hn).mp hmin]

/-- Edge-count lower bound on the largest $Q$-eigenvalue: for any finite mixed graph `X` on a
nonempty vertex type with at least one underlying edge,
$|E(\Gamma(X))| \le \frac{|V|}{2}\,\lambda_1(X) - 1$. -/
theorem edgeCount_le_card_div_two_mul_maxSignlessLapEigenvalue_sub_one
    (he : X.underlyingGraph.edgeFinset.Nonempty) :
    (X.edgeCount : ℝ) ≤ ((Fintype.card V : ℝ) / 2) * maxSignlessLapEigenvalue X - 1 := by
  obtain ⟨e, he_mem⟩ := he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : X.underlyingGraph.Adj u v := SimpleGraph.mem_edgeFinset.mp he_mem
    have hmax : ∑ i : Fin (Fintype.card V),
        edgeProjWeightAdd X u v i * signlessLapEigenvalues₀ X i ≤
        maxSignlessLapEigenvalue X := by
      rw [maxSignlessLapEigenvalue_def]
      simpa only [signlessLapEigenvalues₀_def] using
        sum_mul_eigenvalues₀_le_maxEigenvalue (isHermitian_gammaSignlessLapMatrix X)
          (edgeProjWeightAdd_nonneg huv) (sum_edgeProjWeightAdd huv)
    rw [sum_edgeProjWeightAdd_mul_signlessLapEigenvalues₀ huv] at hmax
    have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    linarith [(div_le_iff₀ hn).mp hmax]

/-- Two-sided edge-count bounds relating $\lambda_n(X)$ and $\lambda_1(X)$: for any finite mixed
graph `X` on a nonempty vertex type with at least one underlying edge,
$\frac{|V|}{2}\,\lambda_n(X) + 1 \le |E(\Gamma(X))| \le \frac{|V|}{2}\,\lambda_1(X) - 1$. -/
theorem minSignlessLapEigenvalue_and_maxSignlessLapEigenvalue_edgeCount_bounds
    (he : X.underlyingGraph.edgeFinset.Nonempty) :
    ((Fintype.card V : ℝ) / 2) * minSignlessLapEigenvalue X + 1 ≤ (X.edgeCount : ℝ) ∧
      (X.edgeCount : ℝ) ≤ ((Fintype.card V : ℝ) / 2) * maxSignlessLapEigenvalue X - 1 :=
  ⟨card_div_two_mul_minSignlessLapEigenvalue_add_one_le_edgeCount he,
    edgeCount_le_card_div_two_mul_maxSignlessLapEigenvalue_sub_one he⟩

/-- Order-dependent lower bound on the $Q$-eigenvalue spread: for any finite mixed graph `X` on a
nonempty vertex type with at least one underlying edge,
$\frac{4}{|V|} \le \lambda_1(X) - \lambda_n(X)$. -/
theorem four_div_card_le_signlessLapSpread (he : X.underlyingGraph.edgeFinset.Nonempty) :
    4 / (Fintype.card V : ℝ) ≤ maxSignlessLapEigenvalue X - minSignlessLapEigenvalue X := by
  have hlo := card_div_two_mul_minSignlessLapEigenvalue_add_one_le_edgeCount he
  have hhi := edgeCount_le_card_div_two_mul_maxSignlessLapEigenvalue_sub_one he
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  linarith

/-- Order-independent lower bound on the $Q$-eigenvalue spread: for any finite mixed graph `X` on a
nonempty vertex type with at least one underlying edge, $2 \le \lambda_1(X) - \lambda_n(X)$. -/
theorem two_le_signlessLapSpread (he : X.underlyingGraph.edgeFinset.Nonempty) :
    2 ≤ maxSignlessLapEigenvalue X - minSignlessLapEigenvalue X := by
  obtain ⟨e, he_mem⟩ := he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : X.underlyingGraph.Adj u v := SimpleGraph.mem_edgeFinset.mp he_mem
    let μ : ℝ := (maxSignlessLapEigenvalue X + minSignlessLapEigenvalue X) / 2
    let δ : ℝ := (maxSignlessLapEigenvalue X - minSignlessLapEigenvalue X) / 2
    have hshift : gammaSignlessLapMatrix X u v =
        ∑ i : Fin (Fintype.card V), ((signlessLapEigenvalues₀ X i - μ : ℝ) : ℂ) *
          rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v := by
      have hsum0 : ∑ i : Fin (Fintype.card V), (μ : ℂ) *
          rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v = 0 := by
        rw [← Finset.mul_sum,
          sum_rankOneProj_apply_of_ne (isHermitian_gammaSignlessLapMatrix X) huv.ne, mul_zero]
      have hspec : gammaSignlessLapMatrix X u v =
          ∑ i : Fin (Fintype.card V), (signlessLapEigenvalues₀ X i : ℂ) *
            rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v := by
        simpa only [signlessLapEigenvalues₀_def] using
          apply_eq_sum_eigenvalues₀_mul_rankOneProj (isHermitian_gammaSignlessLapMatrix X) u v
      rw [hspec, ← sub_zero (∑ i, _), ← hsum0, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    have habs : ∀ i : Fin (Fintype.card V), |signlessLapEigenvalues₀ X i - μ| ≤ δ := fun i ↦ by
      have h1 := minSignlessLapEigenvalue_le X i
      have h2 := le_maxSignlessLapEigenvalue X i
      exact abs_le.mpr ⟨by dsimp [μ, δ]; linarith, by dsimp [μ, δ]; linarith⟩
    have hδ_nonneg : 0 ≤ δ := by
      have := minSignlessLapEigenvalue_le_maxSignlessLapEigenvalue X; dsimp [δ]; linarith
    have h1 : (1 : ℝ) ≤ δ := by
      calc (1 : ℝ) = ‖gammaSignlessLapMatrix X u v‖ :=
            (norm_gammaSignlessLapMatrix_offDiag_of_adj huv).symm
        _ = ‖∑ i : Fin (Fintype.card V), ((signlessLapEigenvalues₀ X i - μ : ℝ) : ℂ) *
              rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v‖ := by rw [hshift]
        _ ≤ ∑ i : Fin (Fintype.card V), ‖((signlessLapEigenvalues₀ X i - μ : ℝ) : ℂ) *
              rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v‖ := norm_sum_le _ _
        _ = ∑ i : Fin (Fintype.card V), |signlessLapEigenvalues₀ X i - μ| *
              ‖rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v‖ :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin (Fintype.card V),
              δ * ‖rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v‖ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (habs i) (norm_nonneg _)
        _ = δ * ∑ i : Fin (Fintype.card V),
              ‖rankOneProj (isHermitian_gammaSignlessLapMatrix X) i u v‖ :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left
              (sum_norm_rankOneProj_apply_le_one (isHermitian_gammaSignlessLapMatrix X) u v)
              hδ_nonneg
        _ = δ := mul_one δ
    dsimp [δ] at h1; linarith

end ExtremeAndSpreadBounds

/-! ### 3. Theorem 8 — Digon-Arc Entry Sum, Lower Bound on $\lambda_1$, and Regular Sharpness -/

section DigonArcBound
variable {V : Type*} [Fintype V]

/-- The sum of all entries of `X.hermitianAdjMatrix thirdRootGamma` equals
$2 |E(X)| - |\vec{E}(X)|$. -/
theorem sum_hermitianAdjMatrix_thirdRootGamma_entries (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    ∑ u : V, ∑ v : V, X.hermitianAdjMatrix thirdRootGamma u v =
      ((2 * (X.digonCount : ℝ) - (X.arcCount : ℝ) : ℝ) : ℂ) := by
  have hsplit : ∀ u v : V, X.hermitianAdjMatrix thirdRootGamma u v =
      (if X.digon.Adj u v then (1 : ℂ) else 0) + (if X.arc u v then thirdRootGamma else 0) +
        (if X.arc v u then star thirdRootGamma else 0) := fun u v ↦ by
    by_cases hd : X.digon.Adj u v
    · simp [hd, X.disjoint_digon_arc hd, X.disjoint_digon_arc_symm hd]
    · by_cases ha : X.arc u v
      · simp [hd, ha, X.arc_asymm ha]
      · by_cases ha' : X.arc v u <;> simp [hd, ha, ha']
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hdig : ∑ u : V, ∑ v : V, (if X.digon.Adj u v then (1 : ℂ) else 0) =
      2 * (X.digonCount : ℂ) := by
    have hdeg : ∀ u : V, ∑ v : V, (if X.digon.Adj u v then (1 : ℂ) else 0) =
        (X.digon.degree u : ℂ) := fun u ↦ by
      simp only [Finset.sum_boole]
      have hflt : Finset.univ.filter (X.digon.Adj u) = X.digon.neighborFinset u := by
        ext v; simp [SimpleGraph.mem_neighborFinset]
      rw [hflt, X.digon.card_neighborFinset_eq_degree]
    simp_rw [hdeg]; norm_cast
    rw [X.digon.sum_degrees_eq_twice_card_edges, digonCount_def, digonFinset_def]
  have harc₁ : ∑ u : V, ∑ v : V, (if X.arc u v then thirdRootGamma else 0) =
      (X.arcCount : ℂ) * thirdRootGamma := by
    rw [← Fintype.sum_prod_type' (fun u v ↦ if X.arc u v then thirdRootGamma else 0),
      ← Finset.sum_filter, ← arcFinset_def, Finset.sum_const, nsmul_eq_mul, arcCount_def]
  have harc₂ : ∑ u : V, ∑ v : V, (if X.arc v u then star thirdRootGamma else 0) =
      (X.arcCount : ℂ) * star thirdRootGamma := by
    rw [Finset.sum_comm,
      ← Fintype.sum_prod_type' (fun u v ↦ if X.arc u v then star thirdRootGamma else 0),
      ← Finset.sum_filter, ← arcFinset_def, Finset.sum_const, nsmul_eq_mul, arcCount_def]
  have hsum_arc : (X.arcCount : ℂ) * thirdRootGamma + (X.arcCount : ℂ) * star thirdRootGamma =
      -(X.arcCount : ℂ) := by rw [← mul_add, thirdRootGamma_add_star, mul_neg, mul_one]
  rw [hdig, harc₁, harc₂, add_assoc, hsum_arc]; push_cast; ring

private lemma digonArcAvg_ofSimpleGraph_of_isRegularOfDegree {G : SimpleGraph V} [Nonempty V]
    [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) :
    (4 * ((ofSimpleGraph G).digonCount : ℝ) + ((ofSimpleGraph G).arcCount : ℝ)) /
      (Fintype.card V : ℝ) = 2 * (d : ℝ) := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hhs : 2 * G.edgeFinset.card = Fintype.card V * d := by
    rw [← G.sum_degrees_eq_twice_card_edges]; simp [hd.degree_eq]
  have hhsR : 2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
    exact_mod_cast hhs
  rw [digonCount_ofSimpleGraph, arcCount_ofSimpleGraph, Nat.cast_zero, add_zero]
  have h4 : 4 * (G.edgeFinset.card : ℝ) = 2 * (d : ℝ) * (Fintype.card V : ℝ) := by linarith
  rw [h4, mul_div_cancel_right₀ _ hn.ne']

section DecidableFinite
variable [DecidableEq V]

/-- **Entry-sum identity for $Q_\gamma(X)$**: for any finite mixed graph `X`,
$\sum_{u,v \in V(X)} (Q_\gamma(X))_{uv} = 4 |E(X)| + |\vec{E}(X)|$. -/
theorem sum_gammaSignlessLapMatrix_entries (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    ∑ u : V, ∑ v : V, gammaSignlessLapMatrix X u v =
      ((4 * (X.digonCount : ℝ) + (X.arcCount : ℝ) : ℝ) : ℂ) := by
  simp_rw [gammaSignlessLapMatrix_def, Matrix.add_apply, Finset.sum_add_distrib]
  have hdiag : ∑ u : V, ∑ v : V, X.underlyingGraph.degMatrix ℂ u v =
      2 * (X.digonCount : ℂ) + 2 * (X.arcCount : ℂ) := by
    have hrow : ∀ u : V, ∑ v : V, X.underlyingGraph.degMatrix ℂ u v = (X.degree u : ℂ) := fun u ↦ by
      simp [SimpleGraph.degMatrix, Matrix.diagonal_apply, degree_def]
    simp_rw [hrow]
    have hhs : ∑ u : V, (X.degree u : ℂ) = 2 * (X.edgeCount : ℂ) := by
      exact_mod_cast X.sum_degree_eq_two_mul_edgeCount
    rw [hhs, ← X.digonCount_add_arcCount_eq_edgeCount]; push_cast; ring
  rw [hdiag, sum_hermitianAdjMatrix_thirdRootGamma_entries X]; push_cast; ring

/-- Digon-arc average lower bound on $\lambda_1(X)$: for any finite mixed graph `X` on a nonempty
vertex type, $\frac{4 |E(X)| + |\vec{E}(X)|}{|V|} \le \lambda_1(X)$. -/
theorem four_mul_digonCount_add_arcCount_div_card_le (X : MixedGraph V) [Nonempty V]
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    (4 * (X.digonCount : ℝ) + (X.arcCount : ℝ)) / (Fintype.card V : ℝ) ≤
      maxSignlessLapEigenvalue X := by
  have hle := re_sum_entries_le_card_mul_maxEigenvalue (isHermitian_gammaSignlessLapMatrix X)
  rw [sum_gammaSignlessLapMatrix_entries X, Complex.ofReal_re, ← signlessLapEigenvalues₀_def,
    ← maxSignlessLapEigenvalue_def] at hle
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  linarith

/-- On a `d`-regular finite simple graph `G` on a nonempty vertex type, the largest $Q$-eigenvalue
of `ofSimpleGraph G` equals `2 * d`. -/
theorem maxSignlessLapEigenvalue_ofSimpleGraph_isRegularOfDegree {G : SimpleGraph V} [Nonempty V]
    [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) :
    maxSignlessLapEigenvalue (ofSimpleGraph G) = 2 * (d : ℝ) := by
  have hlo : 2 * (d : ℝ) ≤ maxSignlessLapEigenvalue (ofSimpleGraph G) := by
    rw [← digonArcAvg_ofSimpleGraph_of_isRegularOfDegree hd]
    exact four_mul_digonCount_add_arcCount_div_card_le (ofSimpleGraph G)
  have hhi : maxSignlessLapEigenvalue (ofSimpleGraph G) ≤ 2 * (d : ℝ) := by
    refine (maxSignlessLapEigenvalue_le_two_mul_maxDegree (ofSimpleGraph G)).trans ?_
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun u : V ↦ ((ofSimpleGraph G).degree u : ℝ)) ≤ (d : ℝ) :=
      Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ by rw [degree_ofSimpleGraph, hd.degree_eq u]
    linarith
  exact le_antisymm hhi hlo

/-- Sharpness of the digon-arc average lower bound on regular unoriented graphs: for every
`d`-regular finite simple graph `G` on a nonempty vertex type, `ofSimpleGraph G` satisfies
$\lambda_1 = \frac{4 |E| + |\vec{E}|}{|V|}$. -/
theorem maxSignlessLapEigenvalue_ofSimpleGraph_eq_of_isRegularOfDegree {G : SimpleGraph V}
    [Nonempty V] [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) :
    maxSignlessLapEigenvalue (ofSimpleGraph G) =
      (4 * ((ofSimpleGraph G).digonCount : ℝ) + ((ofSimpleGraph G).arcCount : ℝ)) /
        (Fintype.card V : ℝ) := by
  rw [maxSignlessLapEigenvalue_ofSimpleGraph_isRegularOfDegree hd,
    digonArcAvg_ofSimpleGraph_of_isRegularOfDegree hd]

end DecidableFinite
end DigonArcBound

/-! ### 4. $\gamma$-Switching Similarity and Cospectrality -/

section GammaSwitching

private lemma thirdRootGamma_sq_ne_one : thirdRootGamma ^ 2 ≠ 1 := fun h ↦
  thirdRootGamma_ne_one <| by
    calc thirdRootGamma = thirdRootGamma * 1 := (mul_one _).symm
      _ = thirdRootGamma * thirdRootGamma ^ 2 := by rw [h]
      _ = 1 := thirdRootGamma_mul_sq

private lemma thirdRootGamma_sq_ne_self : thirdRootGamma ^ 2 ≠ thirdRootGamma := fun h ↦
  thirdRootGamma_ne_one <| mul_left_cancel₀ thirdRootGamma_ne_zero <| by rw [← sq, h, mul_one]

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide

private lemma thirdRootGamma_pow_mod_three (n : ℕ) :
    thirdRootGamma ^ (n % 3) = thirdRootGamma ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, thirdRootGamma_pow_three, one_pow, one_mul]

private lemma thirdRootGamma_pow_add_val (a b : Fin 3) :
    thirdRootGamma ^ (a + b).val = thirdRootGamma ^ a.val * thirdRootGamma ^ b.val := by
  rw [Fin.val_add, thirdRootGamma_pow_mod_three, pow_add]

private lemma star_thirdRootGamma_pow_val (a : Fin 3) :
    star (thirdRootGamma ^ a.val) = thirdRootGamma ^ (-a).val := by
  have h0 : a + -a = 0 := by revert a; decide
  have h1 : thirdRootGamma ^ a.val * star (thirdRootGamma ^ a.val) = 1 := by
    rw [star_pow, ← mul_pow, thirdRootGamma_mul_star, one_pow]
  have h2 : thirdRootGamma ^ a.val * thirdRootGamma ^ (-a).val = 1 := by
    rw [← thirdRootGamma_pow_add_val, h0]; rfl
  exact mul_left_cancel₀ (pow_ne_zero _ thirdRootGamma_ne_zero) (h1.trans h2.symm)

/-- Unitary diagonal $\gamma$-switching phase vector `v ↦ thirdRootGamma ^ (σ v).val` determined by
`σ : V → Fin 3`. -/
noncomputable def gammaSwitchVec {V : Type*} (σ : V → Fin 3) (v : V) : ℂ :=
  thirdRootGamma ^ (σ v).val

/-- Definitional unfolding of `gammaSwitchVec`. -/
theorem gammaSwitchVec_def {V : Type*} (σ : V → Fin 3) (v : V) :
    gammaSwitchVec σ v = thirdRootGamma ^ (σ v).val := by
  unfold gammaSwitchVec; rfl

/-- Every coordinate of `gammaSwitchVec σ` has complex modulus `1`. -/
@[simp] theorem norm_gammaSwitchVec {V : Type*} (σ : V → Fin 3) (v : V) :
    ‖gammaSwitchVec σ v‖ = 1 := by
  rw [gammaSwitchVec_def, norm_pow, norm_thirdRootGamma, one_pow]

private abbrev switchedPhase {V : Type*} (X : MixedGraph V) (σ : V → Fin 3) (k : Fin 3)
    (u v : V) : Prop :=
  (X.digon.Adj u v ∧ σ v - σ u = k) ∨
    (X.arc u v ∧ 1 + (σ v - σ u) = k) ∨
    (X.arc v u ∧ 2 + (σ v - σ u) = k)

private lemma switchedPhase_comm {V : Type*} {X : MixedGraph V} {σ : V → Fin 3} (k : Fin 3)
    (u v : V) : switchedPhase X σ k v u ↔ switchedPhase X σ (-k) u v := by
  have h0 : ∀ a b k : Fin 3, (a - b = k) ↔ (b - a = -k) := by decide
  have h1 : ∀ a b k : Fin 3, (1 + (a - b) = k) ↔ (2 + (b - a) = -k) := by decide
  have h2 : ∀ a b k : Fin 3, (2 + (a - b) = k) ↔ (1 + (b - a) = -k) := by decide
  simp only [switchedPhase, X.digon.adj_comm v u, h0 (σ u) (σ v) k, h1 (σ u) (σ v) k,
    h2 (σ u) (σ v) k, or_comm (a := X.arc v u ∧ _)]

private lemma switchedPhase_unique {V : Type*} {X : MixedGraph V} {σ : V → Fin 3} {k₁ k₂ : Fin 3}
    {u v : V} (h₁ : switchedPhase X σ k₁ u v) (h₂ : switchedPhase X σ k₂ u v) : k₁ = k₂ := by
  rcases h₁ with ⟨hd, hk₁⟩ | ⟨ha, hk₁⟩ | ⟨ha, hk₁⟩ <;>
    rcases h₂ with ⟨hd', hk₂⟩ | ⟨ha', hk₂⟩ | ⟨ha', hk₂⟩
  · exact hk₁.symm.trans hk₂
  · exact (X.disjoint_digon_arc hd ha').elim
  · exact (X.disjoint_digon_arc_symm hd ha').elim
  · exact (X.disjoint_digon_arc hd' ha).elim
  · exact hk₁.symm.trans hk₂
  · exact (X.arc_asymm ha ha').elim
  · exact (X.disjoint_digon_arc_symm hd' ha).elim
  · exact (X.arc_asymm ha' ha).elim
  · exact hk₁.symm.trans hk₂

/-- Unitary diagonal $\gamma$-switching of a mixed graph `X` by a vertex phase map `σ : V → Fin 3`,
preserving `X.underlyingGraph` while conjugating $H_\gamma(X)$ and $Q_\gamma(X)$ by
`Matrix.diagonal (gammaSwitchVec σ)`. -/
@[expose]
def gammaSwitch {V : Type*} (X : MixedGraph V) (σ : V → Fin 3) : MixedGraph V where
  digon :=
    { Adj u v :=
        (X.digon.Adj u v ∧ σ v - σ u = 0) ∨
          (X.arc u v ∧ 1 + (σ v - σ u) = 0) ∨
          (X.arc v u ∧ 2 + (σ v - σ u) = 0)
      symm := ⟨fun u v h ↦ by simpa using (switchedPhase_comm 0 v u).mp h⟩
      loopless := ⟨fun v h ↦ by
        rcases h with ⟨hd, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩
        · exact X.digon.loopless.irrefl v hd
        · exact X.arc_irrefl v ha
        · exact X.arc_irrefl v ha⟩ }
  arc u v :=
    (X.digon.Adj u v ∧ σ v - σ u = 1) ∨
      (X.arc u v ∧ 1 + (σ v - σ u) = 1) ∨
      (X.arc v u ∧ 2 + (σ v - σ u) = 1)
  arc_asymm u v h₁ h₂ := by
    have heq : (1 : Fin 3) = -(1 : Fin 3) :=
      switchedPhase_unique h₁ ((switchedPhase_comm 1 u v).mp h₂)
    exact absurd heq (by decide)
  disjoint_digon_arc _ _ hd ha := by
    exact absurd (switchedPhase_unique hd ha) (by decide)

/-- Digon adjacency characterization for `gammaSwitch X σ`. -/
@[simp] theorem gammaSwitch_digon_adj {V : Type*} (X : MixedGraph V) (σ : V → Fin 3) (u v : V) :
    (gammaSwitch X σ).digon.Adj u v ↔
      (X.digon.Adj u v ∧ σ v - σ u = 0) ∨
        (X.arc u v ∧ 1 + (σ v - σ u) = 0) ∨
        (X.arc v u ∧ 2 + (σ v - σ u) = 0) := .rfl

/-- Oriented arc characterization for `gammaSwitch X σ`. -/
@[simp] theorem gammaSwitch_arc {V : Type*} (X : MixedGraph V) (σ : V → Fin 3) (u v : V) :
    (gammaSwitch X σ).arc u v ↔
      (X.digon.Adj u v ∧ σ v - σ u = 1) ∨
        (X.arc u v ∧ 1 + (σ v - σ u) = 1) ∨
        (X.arc v u ∧ 2 + (σ v - σ u) = 1) := .rfl

/-- Computable decidability of digon adjacency on `gammaSwitch X σ`. -/
instance instDecidableRelGammaSwitchDigonAdj {V : Type*} (X : MixedGraph V) (σ : V → Fin 3)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    DecidableRel (gammaSwitch X σ).digon.Adj :=
  fun u v ↦ inferInstanceAs <| Decidable <|
    (X.digon.Adj u v ∧ σ v - σ u = 0) ∨
      (X.arc u v ∧ 1 + (σ v - σ u) = 0) ∨
      (X.arc v u ∧ 2 + (σ v - σ u) = 0)

/-- Computable decidability of the arc relation on `gammaSwitch X σ`. -/
instance instDecidableRelGammaSwitchArc {V : Type*} (X : MixedGraph V) (σ : V → Fin 3)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    DecidableRel (gammaSwitch X σ).arc :=
  fun u v ↦ inferInstanceAs <| Decidable <|
    (X.digon.Adj u v ∧ σ v - σ u = 1) ∨
      (X.arc u v ∧ 1 + (σ v - σ u) = 1) ∨
      (X.arc v u ∧ 2 + (σ v - σ u) = 1)

/-- Unitary $\gamma$-switching preserves the underlying simple graph of `X`. -/
@[simp] theorem underlyingGraph_gammaSwitch {V : Type*} (X : MixedGraph V) (σ : V → Fin 3) :
    (gammaSwitch X σ).underlyingGraph = X.underlyingGraph := by
  ext u v
  change (switchedPhase X σ 0 u v ∨ switchedPhase X σ 1 u v ∨ switchedPhase X σ 1 v u) ↔ _
  rw [switchedPhase_comm 1 u v, show -(1 : Fin 3) = 2 by decide]
  refine ⟨?_, ?_⟩
  · rintro ((⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) | (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) |
      (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩))
    all_goals simp [underlyingGraph_adj, h]
  · have hex : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fin3_cases
    rintro (hd | ha | ha)
    · rcases hex (σ v - σ u) with h | h | h
      · exact .inl (.inl ⟨hd, h⟩)
      · exact .inr (.inl (.inl ⟨hd, h⟩))
      · exact .inr (.inr (.inl ⟨hd, h⟩))
    · rcases hex (1 + (σ v - σ u)) with h | h | h
      · exact .inl (.inr (.inl ⟨ha, h⟩))
      · exact .inr (.inl (.inr (.inl ⟨ha, h⟩)))
      · exact .inr (.inr (.inr (.inl ⟨ha, h⟩)))
    · rcases hex (2 + (σ v - σ u)) with h | h | h
      · exact .inl (.inr (.inr ⟨ha, h⟩))
      · exact .inr (.inl (.inr (.inr ⟨ha, h⟩)))
      · exact .inr (.inr (.inr (.inr ⟨ha, h⟩)))

private lemma star_mul_hermitianAdjMatrix_eq_pow_of_switchedPhase {V : Type*} (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (σ : V → Fin 3) {k : Fin 3} {u v : V}
    (hk : switchedPhase X σ k u v) :
    star (gammaSwitchVec σ u) * X.hermitianAdjMatrix thirdRootGamma u v * gammaSwitchVec σ v =
      thirdRootGamma ^ k.val := by
  have hid0 : ∀ a b : Fin 3, -a + b = b - a := by decide
  have hid1 : ∀ a b : Fin 3, (-a + 1) + b = 1 + (b - a) := by decide
  have hid2 : ∀ a b : Fin 3, (-a + 2) + b = 2 + (b - a) := by decide
  rw [gammaSwitchVec_def, gammaSwitchVec_def, star_thirdRootGamma_pow_val]
  rcases hk with ⟨hd, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩
  · rw [X.hermitianAdjMatrix_of_digon thirdRootGamma hd, mul_one, ← thirdRootGamma_pow_add_val,
      hid0]
  · rw [X.hermitianAdjMatrix_of_arc thirdRootGamma ha]
    calc thirdRootGamma ^ (-σ u).val * thirdRootGamma * thirdRootGamma ^ (σ v).val
        = thirdRootGamma ^ (-σ u).val * thirdRootGamma ^ (1 : Fin 3).val *
            thirdRootGamma ^ (σ v).val := by rw [Fin.val_one, pow_one]
      _ = thirdRootGamma ^ (1 + (σ v - σ u)).val := by
            rw [← thirdRootGamma_pow_add_val, ← thirdRootGamma_pow_add_val, hid1]
  · rw [X.hermitianAdjMatrix_of_arc_symm thirdRootGamma ha]
    calc thirdRootGamma ^ (-σ u).val * star thirdRootGamma * thirdRootGamma ^ (σ v).val
        = thirdRootGamma ^ (-σ u).val * thirdRootGamma ^ (2 : Fin 3).val *
            thirdRootGamma ^ (σ v).val := by rw [star_thirdRootGamma]; rfl
      _ = thirdRootGamma ^ (2 + (σ v - σ u)).val := by
            rw [← thirdRootGamma_pow_add_val, ← thirdRootGamma_pow_add_val, hid2]

/-- Entrywise conjugation formula for the $\gamma$-Hermitian adjacency matrix of
`gammaSwitch X σ`. -/
theorem hermitianAdjMatrix_gammaSwitch_apply {V : Type*} (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (σ : V → Fin 3) (u v : V) :
    (gammaSwitch X σ).hermitianAdjMatrix thirdRootGamma u v =
      star (gammaSwitchVec σ u) * X.hermitianAdjMatrix thirdRootGamma u v *
        gammaSwitchVec σ v := by
  by_cases hadj : (gammaSwitch X σ).underlyingGraph.Adj u v
  · rcases hadj with hd | ha | ha
    · rw [(gammaSwitch X σ).hermitianAdjMatrix_of_digon thirdRootGamma hd,
        star_mul_hermitianAdjMatrix_eq_pow_of_switchedPhase X σ hd]; rfl
    · rw [(gammaSwitch X σ).hermitianAdjMatrix_of_arc thirdRootGamma ha,
        star_mul_hermitianAdjMatrix_eq_pow_of_switchedPhase X σ ha]; simp
    · have hk2 : switchedPhase X σ 2 u v := by
        simpa [show -(1 : Fin 3) = 2 by decide] using (switchedPhase_comm 1 u v).mp ha
      rw [(gammaSwitch X σ).hermitianAdjMatrix_of_arc_symm thirdRootGamma ha, star_thirdRootGamma,
        star_mul_hermitianAdjMatrix_eq_pow_of_switchedPhase X σ hk2]; rfl
  · have hadjX : ¬ X.underlyingGraph.Adj u v := by rwa [← underlyingGraph_gammaSwitch X σ]
    rw [(gammaSwitch X σ).hermitianAdjMatrix_of_not_adj thirdRootGamma hadj,
      X.hermitianAdjMatrix_of_not_adj thirdRootGamma hadjX, mul_zero, zero_mul]

/-- Phase characterization of digons in `gammaSwitch X σ` via conjugated entries of
`X.hermitianAdjMatrix thirdRootGamma`. -/
theorem gammaSwitch_digon_adj_iff_star_mul_eq_one {V : Type*} (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (σ : V → Fin 3) (u v : V) :
    (gammaSwitch X σ).digon.Adj u v ↔
      X.underlyingGraph.Adj u v ∧
        star (gammaSwitchVec σ u) * X.hermitianAdjMatrix thirdRootGamma u v *
          gammaSwitchVec σ v = 1 := by
  rw [← hermitianAdjMatrix_gammaSwitch_apply X σ u v, ← underlyingGraph_gammaSwitch X σ]
  refine ⟨fun hd ↦ ⟨(gammaSwitch X σ).adj_underlyingGraph_of_digon hd,
    (gammaSwitch X σ).hermitianAdjMatrix_of_digon thirdRootGamma hd⟩, ?_⟩
  rintro ⟨hadj | ha | ha, h1⟩
  · exact hadj
  · exact (thirdRootGamma_ne_one <| by
      rwa [(gammaSwitch X σ).hermitianAdjMatrix_of_arc thirdRootGamma ha] at h1).elim
  · exact (thirdRootGamma_sq_ne_one <| by
      rwa [(gammaSwitch X σ).hermitianAdjMatrix_of_arc_symm thirdRootGamma ha,
        star_thirdRootGamma] at h1).elim

/-- Phase characterization of oriented arcs in `gammaSwitch X σ` via conjugated entries of
`X.hermitianAdjMatrix thirdRootGamma`. -/
theorem gammaSwitch_arc_iff_star_mul_eq_thirdRootGamma {V : Type*} (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (σ : V → Fin 3) (u v : V) :
    (gammaSwitch X σ).arc u v ↔
      X.underlyingGraph.Adj u v ∧
        star (gammaSwitchVec σ u) * X.hermitianAdjMatrix thirdRootGamma u v *
          gammaSwitchVec σ v = thirdRootGamma := by
  rw [← hermitianAdjMatrix_gammaSwitch_apply X σ u v, ← underlyingGraph_gammaSwitch X σ]
  refine ⟨fun ha ↦ ⟨(gammaSwitch X σ).adj_underlyingGraph_of_arc ha,
    (gammaSwitch X σ).hermitianAdjMatrix_of_arc thirdRootGamma ha⟩, ?_⟩
  rintro ⟨hd | ha | ha, hγ⟩
  · exact (thirdRootGamma_ne_one <| by
      rw [(gammaSwitch X σ).hermitianAdjMatrix_of_digon thirdRootGamma hd] at hγ
      exact hγ.symm).elim
  · exact ha
  · exact (thirdRootGamma_sq_ne_self <| by
      rwa [(gammaSwitch X σ).hermitianAdjMatrix_of_arc_symm thirdRootGamma ha,
        star_thirdRootGamma] at hγ).elim

/-- Switching by the zero phase map leaves `X` unchanged. -/
@[simp] theorem gammaSwitch_zero {V : Type*} (X : MixedGraph V) : gammaSwitch X 0 = X := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  ext u v
  · simp [gammaSwitch_digon_adj, h10, h20]
  · simp [gammaSwitch_arc, h01, h21]

/-- Sequential $\gamma$-switching composes additively:
`gammaSwitch (gammaSwitch X σ) τ = gammaSwitch X (σ + τ)`. -/
@[simp] theorem gammaSwitch_gammaSwitch {V : Type*} (X : MixedGraph V) (σ τ : V → Fin 3) :
    gammaSwitch (gammaSwitch X σ) τ = gammaSwitch X (σ + τ) := by
  classical
  have hmul : ∀ u v : V,
      star (gammaSwitchVec τ u) * (gammaSwitch X σ).hermitianAdjMatrix thirdRootGamma u v *
        gammaSwitchVec τ v =
      star (gammaSwitchVec (σ + τ) u) * X.hermitianAdjMatrix thirdRootGamma u v *
        gammaSwitchVec (σ + τ) v := fun u v ↦ by
    rw [hermitianAdjMatrix_gammaSwitch_apply X σ u v]
    have hv : ∀ w : V, gammaSwitchVec (σ + τ) w = gammaSwitchVec σ w * gammaSwitchVec τ w :=
      fun w ↦ thirdRootGamma_pow_add_val (σ w) (τ w)
    rw [hv u, hv v, star_mul]
    ring
  ext u v
  · rw [gammaSwitch_digon_adj_iff_star_mul_eq_one (gammaSwitch X σ) τ u v,
      gammaSwitch_digon_adj_iff_star_mul_eq_one X (σ + τ) u v, underlyingGraph_gammaSwitch, hmul]
  · rw [gammaSwitch_arc_iff_star_mul_eq_thirdRootGamma (gammaSwitch X σ) τ u v,
      gammaSwitch_arc_iff_star_mul_eq_thirdRootGamma X (σ + τ) u v, underlyingGraph_gammaSwitch,
      hmul]

section FiniteGammaSwitch
variable {V : Type*} [Fintype V] (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]

/-- Unitary $\gamma$-switching preserves the underlying edge count. -/
@[simp] theorem edgeCount_gammaSwitch (σ : V → Fin 3) :
    (gammaSwitch X σ).edgeCount = X.edgeCount := by
  rw [edgeCount_def, edgeCount_def]
  congr 1
  ext e
  simp only [SimpleGraph.mem_edgeFinset, underlyingGraph_gammaSwitch]

/-- Unitary $\gamma$-switching preserves vertex degrees. -/
@[simp] theorem degree_gammaSwitch (σ : V → Fin 3) (v : V) :
    (gammaSwitch X σ).degree v = X.degree v := by
  rw [degree_def, degree_def, ← SimpleGraph.ncard_neighborSet, underlyingGraph_gammaSwitch,
    SimpleGraph.ncard_neighborSet]

end FiniteGammaSwitch

section FiniteMatrixGammaSwitch
variable {V : Type*} [Fintype V] [DecidableEq V] (X : MixedGraph V)
  [DecidableRel X.digon.Adj] [DecidableRel X.arc]

/-- Unitary diagonal similarity of $H_\gamma$ under $\gamma$-switching. -/
theorem hermitianAdjMatrix_gammaSwitch (σ : V → Fin 3) :
    (gammaSwitch X σ).hermitianAdjMatrix thirdRootGamma =
      (Matrix.diagonal (gammaSwitchVec σ))ᴴ * X.hermitianAdjMatrix thirdRootGamma *
        Matrix.diagonal (gammaSwitchVec σ) := by
  ext u v
  rw [hermitianAdjMatrix_gammaSwitch_apply X σ u v,
    Matrix.conjTranspose_diagonal_mul_mul_diagonal_apply]

/-- Unitary diagonal similarity of $Q_\gamma$ under $\gamma$-switching: writing $X^\sigma$ for
`gammaSwitch X σ` and `S = Matrix.diagonal (gammaSwitchVec σ)`,
$Q_\gamma(X^\sigma) = S^* Q_\gamma(X) S$. -/
theorem gammaSignlessLapMatrix_gammaSwitch (σ : V → Fin 3) :
    gammaSignlessLapMatrix (gammaSwitch X σ) =
      (Matrix.diagonal (gammaSwitchVec σ))ᴴ * gammaSignlessLapMatrix X *
        Matrix.diagonal (gammaSwitchVec σ) := by
  ext u v
  rw [Matrix.conjTranspose_diagonal_mul_mul_diagonal_apply]
  by_cases huv : u = v
  · subst huv
    have hunit : star (gammaSwitchVec σ u) * gammaSwitchVec σ u = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', norm_gammaSwitchVec, Complex.ofReal_one,
        one_pow]
    rw [gammaSignlessLapMatrix_diag, gammaSignlessLapMatrix_diag, degree_gammaSwitch X σ u]
    calc ((X.degree u : ℕ) : ℂ)
        = (star (gammaSwitchVec σ u) * gammaSwitchVec σ u) * (X.degree u : ℂ) := by
          rw [hunit, one_mul]
      _ = star (gammaSwitchVec σ u) * (X.degree u : ℂ) * gammaSwitchVec σ u := by ring
  · rw [gammaSignlessLapMatrix_offDiag (gammaSwitch X σ) huv,
      gammaSignlessLapMatrix_offDiag X huv, hermitianAdjMatrix_gammaSwitch_apply X σ u v]

/-- Unitary $\gamma$-switching preserves the characteristic polynomial of $Q_\gamma(X)$. -/
theorem charpoly_gammaSignlessLapMatrix_gammaSwitch (σ : V → Fin 3) :
    (gammaSignlessLapMatrix (gammaSwitch X σ)).charpoly = (gammaSignlessLapMatrix X).charpoly := by
  rw [gammaSignlessLapMatrix_gammaSwitch X σ,
    Matrix.charpoly_conjTranspose_diagonal_mul_mul_diagonal (norm_gammaSwitchVec σ)]

/-- Unitary $\gamma$-switching preserves all sorted $Q$-eigenvalues. -/
@[simp] theorem signlessLapEigenvalues₀_gammaSwitch (σ : V → Fin 3) :
    signlessLapEigenvalues₀ (gammaSwitch X σ) = signlessLapEigenvalues₀ X := by
  rw [signlessLapEigenvalues₀_def, signlessLapEigenvalues₀_def, ← List.ofFn_inj,
    ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
    ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
    charpoly_gammaSignlessLapMatrix_gammaSwitch X σ]

/-- Unitary $\gamma$-switching preserves the largest $Q$-eigenvalue $\lambda_1(X)$. -/
@[simp] theorem maxSignlessLapEigenvalue_gammaSwitch [Nonempty V] (σ : V → Fin 3) :
    maxSignlessLapEigenvalue (gammaSwitch X σ) = maxSignlessLapEigenvalue X := by
  rw [maxSignlessLapEigenvalue_def, maxSignlessLapEigenvalue_def,
    signlessLapEigenvalues₀_gammaSwitch X σ]

/-- Unitary $\gamma$-switching preserves the smallest $Q$-eigenvalue $\lambda_n(X)$. -/
@[simp] theorem minSignlessLapEigenvalue_gammaSwitch [Nonempty V] (σ : V → Fin 3) :
    minSignlessLapEigenvalue (gammaSwitch X σ) = minSignlessLapEigenvalue X := by
  rw [minSignlessLapEigenvalue_def, minSignlessLapEigenvalue_def,
    signlessLapEigenvalues₀_gammaSwitch X σ]

/-- **$\gamma$-switched digon-arc lower bound**: for any finite mixed graph `X` on a nonempty
vertex type and any phase assignment `σ : V → Fin 3` (writing $X^\sigma$ for `gammaSwitch X σ`),
$\frac{4 |E(X^\sigma)| + |\vec{E}(X^\sigma)|}{|V|} \le \lambda_1(X)$. -/
theorem four_mul_digonCount_add_arcCount_gammaSwitch_div_card_le [Nonempty V] (σ : V → Fin 3) :
    (4 * ((gammaSwitch X σ).digonCount : ℝ) + ((gammaSwitch X σ).arcCount : ℝ)) /
        (Fintype.card V : ℝ) ≤
      maxSignlessLapEigenvalue X := by
  rw [← maxSignlessLapEigenvalue_gammaSwitch X σ]
  exact four_mul_digonCount_add_arcCount_div_card_le (gammaSwitch X σ)

end FiniteMatrixGammaSwitch
end GammaSwitching

end Papers.arxiv_2205_12359
