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
# Cassels-Type Signless Laplacian Eigenvalue Bounds and Non-Vacuity Witnesses

This module formalizes the Cassels-type eigenvalue analysis at the end of Section 3 (lines 412–426)
of `arXiv:2205.12359v1` for finite mixed graphs $X$ with non-singular $\gamma$-signless Laplacian
matrix $Q_\gamma(X)$ ($\gamma = e^{2\pi i / 3}$), together with the universal Case-2 refutation
(`not_published_cassels_bound` and `not_published_cassels_bound_unrestricted`), concrete
$3$-vertex counterexamples to the literal displayed inequality of Theorem 10, repaired Cassels-type
bounds, and joint intended-domain $4$-vertex non-vacuity witnesses in both the non-singular and
singular bipartite $\gamma$-monostore regimes.

## Main declarations

- **$\gamma$-monostore $Q_\gamma$-cospectrality**:
  `isMonostore_exists_unitary_diagonal_conj_gammaSignlessLapMatrix`,
  `isMonostore_charpoly_gammaSignlessLapMatrix_eq`,
  `isMonostore_det_gammaSignlessLapMatrix_eq`,
  `isMonostore_signlessLapEigenvalues₀_eq`,
  `isMonostore_maxSignlessLapEigenvalue_eq`,
  `isMonostore_minSignlessLapEigenvalue_eq`.
- **Case-2 refutations and $3$-vertex counterexamples to published Theorem 10**:
  `monostoreMixedTriangle`, `instDecidableRelMonostoreMixedTriangleDigonAdj`,
  `instDecidableRelMonostoreMixedTriangleArc`, `digonCount_monostoreMixedTriangle`,
  `arcCount_monostoreMixedTriangle`, `edgeCount_monostoreMixedTriangle`,
  `underlyingGraph_monostoreMixedTriangle`, `isMonostore_monostoreMixedTriangle`,
  `signlessLapEigenvalues₀_ofSimpleGraph_top_fin_three`,
  `maxSignlessLapEigenvalue_ofSimpleGraph_top_fin_three`,
  `minSignlessLapEigenvalue_ofSimpleGraph_top_fin_three`,
  `det_gammaSignlessLapMatrix_ofSimpleGraph_top_fin_three_ne_zero`,
  `signlessLapEigenvalues₀_directedTriangle`, `maxSignlessLapEigenvalue_directedTriangle`,
  `minSignlessLapEigenvalue_directedTriangle`,
  `det_gammaSignlessLapMatrix_directedTriangle_ne_zero`,
  `signlessLapEigenvalues₀_monostoreMixedTriangle`,
  `maxSignlessLapEigenvalue_monostoreMixedTriangle`,
  `minSignlessLapEigenvalue_monostoreMixedTriangle`,
  `det_gammaSignlessLapMatrix_monostoreMixedTriangle_ne_zero`,
  `not_published_cassels_bound_ofSimpleGraph_top_fin_three`,
  `not_published_cassels_bound_directedTriangle`,
  `not_published_cassels_bound_monostoreMixedTriangle`,
  `not_published_cassels_bound`,
  `not_published_cassels_bound_unrestricted`.
- **Repaired Cassels-type bounds for non-singular $Q_\gamma(X)$**:
  `cassels_signlessLap_bound_of_adj`, `cassels_signlessLap_bound_of_digon`,
  `exists_adj_cassels_signlessLap_bound`, `cassels_signlessLap_bound_add_of_adj`,
  `cassels_signlessLap_bound_uniform`.
- **Joint intended-domain non-vacuity witnesses on `Fin 4`**:
  `intendedNonSingularMixedFour`, `instDecidableRelIntendedNonSingularMixedFourDigonAdj`,
  `instDecidableRelIntendedNonSingularMixedFourArc`,
  `intendedNonSingularMixedFour_nonvacuity`, `intendedSingularMixedFour`,
  `instDecidableRelIntendedSingularMixedFourDigonAdj`,
  `instDecidableRelIntendedSingularMixedFourArc`, `intendedSingularMixedFour_nonvacuity`.

## Source correspondence

`signless10.tex` (`arXiv:2205.12359v1`, Section 3, lines 412–426):
- `\label{cass}` (Equation 13) and Theorem 10 (lines 412–426):
  - Universal Case-2 refutations under all standing and local hypotheses:
    `not_published_cassels_bound`, `not_published_cassels_bound_unrestricted`.
  - Concrete $3$-vertex counterexamples:
    `not_published_cassels_bound_ofSimpleGraph_top_fin_three`,
    `not_published_cassels_bound_directedTriangle`,
    `not_published_cassels_bound_monostoreMixedTriangle`.
  - Sharp repaired bounds:
    `cassels_signlessLap_bound_of_adj`, `cassels_signlessLap_bound_of_digon`,
    `exists_adj_cassels_signlessLap_bound`, `cassels_signlessLap_bound_add_of_adj`,
    `cassels_signlessLap_bound_uniform`.
- Joint non-vacuity of the paper's standing and spectral hypotheses on connected mixed graphs
  containing both unoriented digons and oriented arcs:
  `intendedNonSingularMixedFour_nonvacuity`, `intendedSingularMixedFour_nonvacuity`.

## Formalization Notes

Case-2 refutation of the final displayed theorem of Section 3 (`arXiv:2205.12359v1`,
`signless10.tex:416-426`, Theorem 10):
1. In lines 412–425, substituting $a_i = \lambda_i$, $b_i = 1$, and phase-aligned projector weights
   $c_i^{\mp} = \frac{1 \mp 2\,\mathrm{Re}(\overline{(Q_\gamma)_{uv}}\,(P_i)_{uv})}{n}$ across an
   adjacent pair $u \sim v$ into Cassels' inequality gives
   $\sum_{i=1}^n c_i^- \lambda_i = \frac{2m - 2}{n}$, whereas $Q_\gamma^2 = \sum_{i=1}^n
   \lambda_i^2 P_i$ evaluates the numerator $\sum_{i=1}^n c_i^- \lambda_i^2$ to
   $\frac{\mathrm{tr}(Q_\gamma^2) - 2\,\mathrm{Re}(\overline{(Q_\gamma)_{uv}}\,(Q_\gamma^2)_{uv})}
   {n}$ rather than $\frac{\mathrm{tr}(Q_\gamma^2) + 2}{n}$.
2. On every $\gamma$-monostore $3$-cycle ($n = m = 3$, $\lambda_1 = 4$, $\lambda_3 = 1$,
   $\sum_e (\deg(u) + \deg(v)) = 12$) — including $K_3$
   (`not_published_cassels_bound_ofSimpleGraph_top_fin_three`), $\vec{C}_3$
   (`not_published_cassels_bound_directedTriangle`), and the genuinely mixed triangle
   `monostoreMixedTriangle` (`not_published_cassels_bound_monostoreMixedTriangle`) — $Q_\gamma$ is
   non-singular ($\det Q_\gamma = 4$), the literal displayed left-hand side equals
   $\frac{2(3) + 2 + 12}{2^2} = 5$, and the right-hand side equals
   $\frac{(4 + 1)^2}{3 \cdot 4 \cdot 1} = \frac{25}{12} < 5$. Lifting `monostoreMixedTriangle`
   to an arbitrary universe yields `not_published_cassels_bound` (with all standing connectivity,
   mixedness, and non-emptiness hypotheses) and `not_published_cassels_bound_unrestricted`.
3. Retaining the exact squared-matrix off-diagonal term yields the sharp $c_i^-$ bound
   (`cassels_signlessLap_bound_of_adj`), its digon specialization
   (`cassels_signlessLap_bound_of_digon`), its edge-free existential corollary
   (`exists_adj_cassels_signlessLap_bound`), the companion $c_i^+$ bound
   (`cassels_signlessLap_bound_add_of_adj`), and the edge-independent uniform-weight bound
   (`cassels_signlessLap_bound_uniform`).
-/

public section

namespace Papers.arxiv_2205_12359

open MixedGraph
open scoped Matrix

/-! ### 1. Monostore $Q_\gamma$-Cospectrality via Unitary Diagonal Conjugation -/

section MonostoreSignlessLap

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma star_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', hz, Complex.ofReal_one, one_pow]

private lemma conjTranspose_diagonal_mul_degMatrix_mul_diagonal {s : V → ℂ}
    (hs : ∀ v, ‖s v‖ = 1) (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Matrix.diagonal s)ᴴ * G.degMatrix ℂ * Matrix.diagonal s = G.degMatrix ℂ := by
  ext u v
  rw [Matrix.conjTranspose_diagonal_mul_mul_diagonal_apply]
  by_cases huv : u = v
  · subst huv
    calc
      star (s u) * G.degMatrix ℂ u u * s u = (star (s u) * s u) * G.degMatrix ℂ u u := by ring
      _ = G.degMatrix ℂ u u := by rw [star_mul_self_of_norm_eq_one (hs u), one_mul]
  · have hd : G.degMatrix ℂ u v = 0 := by simp [SimpleGraph.degMatrix, huv]
    rw [hd, mul_zero, zero_mul]

section ImplicitX

variable {X : MixedGraph V} [DecidableRel X.digon.Adj] [DecidableRel X.arc]

/-- For any finite $\gamma$-monostore mixed graph `X`, `gammaSignlessLapMatrix X` is unitarily
diagonally conjugate to `gammaSignlessLapMatrix (ofSimpleGraph X.underlyingGraph)`. -/
theorem isMonostore_exists_unitary_diagonal_conj_gammaSignlessLapMatrix
    (hm : X.IsMonostore thirdRootGamma) :
    ∃ s : V → ℂ, (∀ v, ‖s v‖ = 1) ∧
      gammaSignlessLapMatrix X =
        (Matrix.diagonal s)ᴴ *
          gammaSignlessLapMatrix (ofSimpleGraph X.underlyingGraph) *
          Matrix.diagonal s := by
  obtain ⟨s, hs, hH⟩ := hm.exists_unitary_diagonal_conj_adjMatrix norm_thirdRootGamma
  refine ⟨s, hs, ?_⟩
  rw [gammaSignlessLapMatrix_def, gammaSignlessLapMatrix_ofSimpleGraph,
    SimpleGraph.signlessLapMatrix_def, Matrix.mul_add, Matrix.add_mul,
    conjTranspose_diagonal_mul_degMatrix_mul_diagonal hs, hH]

/-- Every finite $\gamma$-monostore mixed graph has the same $Q_\gamma$-characteristic polynomial
as its underlying simple graph. -/
theorem isMonostore_charpoly_gammaSignlessLapMatrix_eq (hm : X.IsMonostore thirdRootGamma) :
    (gammaSignlessLapMatrix X).charpoly =
      (gammaSignlessLapMatrix (ofSimpleGraph X.underlyingGraph)).charpoly := by
  obtain ⟨s, hs, hQ⟩ := isMonostore_exists_unitary_diagonal_conj_gammaSignlessLapMatrix hm
  rw [hQ, Matrix.charpoly_conjTranspose_diagonal_mul_mul_diagonal hs]

/-- Every finite $\gamma$-monostore mixed graph has the same $Q_\gamma$-determinant as its
underlying simple graph. -/
theorem isMonostore_det_gammaSignlessLapMatrix_eq (hm : X.IsMonostore thirdRootGamma) :
    (gammaSignlessLapMatrix X).det =
      (gammaSignlessLapMatrix (ofSimpleGraph X.underlyingGraph)).det := by
  obtain ⟨s, hs, hQ⟩ := isMonostore_exists_unitary_diagonal_conj_gammaSignlessLapMatrix hm
  rw [hQ, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    Matrix.conjTranspose_diagonal_mul_diagonal hs, Matrix.det_one, one_mul]

/-- Every finite $\gamma$-monostore mixed graph shares the sorted $Q_\gamma$-eigenvalues of its
underlying simple graph. -/
theorem isMonostore_signlessLapEigenvalues₀_eq (hm : X.IsMonostore thirdRootGamma) :
    signlessLapEigenvalues₀ X =
      signlessLapEigenvalues₀ (ofSimpleGraph X.underlyingGraph) := by
  rw [signlessLapEigenvalues₀_def, signlessLapEigenvalues₀_def, ← List.ofFn_inj,
    ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
    ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
    isMonostore_charpoly_gammaSignlessLapMatrix_eq hm]

/-- Every finite $\gamma$-monostore mixed graph on a nonempty vertex type has the same largest
$Q_\gamma$-eigenvalue $\lambda_1$ as its underlying simple graph. -/
theorem isMonostore_maxSignlessLapEigenvalue_eq [Nonempty V] (hm : X.IsMonostore thirdRootGamma) :
    maxSignlessLapEigenvalue X =
      maxSignlessLapEigenvalue (ofSimpleGraph X.underlyingGraph) := by
  rw [maxSignlessLapEigenvalue_def, maxSignlessLapEigenvalue_def,
    isMonostore_signlessLapEigenvalues₀_eq hm]

/-- Every finite $\gamma$-monostore mixed graph on a nonempty vertex type has the same smallest
$Q_\gamma$-eigenvalue $\lambda_n$ as its underlying simple graph. -/
theorem isMonostore_minSignlessLapEigenvalue_eq [Nonempty V] (hm : X.IsMonostore thirdRootGamma) :
    minSignlessLapEigenvalue X =
      minSignlessLapEigenvalue (ofSimpleGraph X.underlyingGraph) := by
  rw [minSignlessLapEigenvalue_def, minSignlessLapEigenvalue_def,
    isMonostore_signlessLapEigenvalues₀_eq hm]

end ImplicitX

end MonostoreSignlessLap

/-! ### 2. $3$-Vertex Counterexamples and Case-2 Refutation of Published Theorem 10 -/

section ThreeVertexCounterexamples

/-- The connected $\gamma$-monostore mixed triangle on `Fin 3` with unoriented digon `{1, 2}` and
oriented arcs `1 → 0` and `2 → 0`. -/
@[expose]
def monostoreMixedTriangle : MixedGraph (Fin 3) where
  digon :=
    { Adj u v := (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  arc u v := (u = 1 ∨ u = 2) ∧ v = 0
  arc_asymm := by decide
  disjoint_digon_arc := by decide

/-- Decidability of digon adjacency on `monostoreMixedTriangle`. -/
instance instDecidableRelMonostoreMixedTriangleDigonAdj :
    DecidableRel monostoreMixedTriangle.digon.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

/-- Decidability of the arc relation on `monostoreMixedTriangle`. -/
instance instDecidableRelMonostoreMixedTriangleArc :
    DecidableRel monostoreMixedTriangle.arc :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 1 ∨ u = 2) ∧ v = 0))

/-- `monostoreMixedTriangle` has `1` unoriented digon (`{1, 2}`). -/
@[simp] theorem digonCount_monostoreMixedTriangle : monostoreMixedTriangle.digonCount = 1 := by
  decide

/-- `monostoreMixedTriangle` has `2` oriented arcs (`1 → 0` and `2 → 0`). -/
@[simp] theorem arcCount_monostoreMixedTriangle : monostoreMixedTriangle.arcCount = 2 := by
  decide

/-- `monostoreMixedTriangle` has `3` underlying edges. -/
@[simp] theorem edgeCount_monostoreMixedTriangle : monostoreMixedTriangle.edgeCount = 3 := by
  decide

/-- The underlying simple graph of `monostoreMixedTriangle` is the complete graph `⊤` on `Fin 3`. -/
@[simp] theorem underlyingGraph_monostoreMixedTriangle :
    monostoreMixedTriangle.underlyingGraph = (⊤ : SimpleGraph (Fin 3)) := by
  ext u v
  simp only [underlyingGraph_adj, SimpleGraph.top_adj]
  change (((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) ∨
    ((u = 1 ∨ u = 2) ∧ v = 0) ∨
    ((v = 1 ∨ v = 2) ∧ u = 0)) ↔ u ≠ v
  revert u v; decide

private lemma isMonostore_thirdRootGamma_of_potential {V : Type*} {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {s : V → ℂ} (hs : ∀ v, ‖s v‖ = 1)
    (hd : ∀ u v, X.digon.Adj u v → s v = s u)
    (ha : ∀ u v, X.arc u v → s v = s u * thirdRootGamma) :
    X.IsMonostore thirdRootGamma := by
  have hstep : ∀ {a b : V}, X.underlyingGraph.Adj a b →
      X.hermitianAdjMatrix thirdRootGamma a b = star (s a) * s b := fun {a b} hab ↦ by
    rcases hab with hdig | harc | harc
    · rw [X.hermitianAdjMatrix_of_digon thirdRootGamma hdig, hd a b hdig,
        star_mul_self_of_norm_eq_one (hs a)]
    · rw [X.hermitianAdjMatrix_of_arc thirdRootGamma harc, ha a b harc, ← mul_assoc,
        star_mul_self_of_norm_eq_one (hs a), one_mul]
    · rw [X.hermitianAdjMatrix_of_arc_symm thirdRootGamma harc, ha b a harc, star_mul]
      calc
        star thirdRootGamma = star thirdRootGamma * (star (s b) * s b) := by
          rw [star_mul_self_of_norm_eq_one (hs b), mul_one]
        _ = star thirdRootGamma * star (s b) * s b := by ring
  have hwalk : ∀ {a b : V} (W : X.underlyingGraph.Walk a b),
      X.walkWeight thirdRootGamma W = star (s a) * s b := by
    intro a b W
    induction W with
    | @nil u => exact (star_mul_self_of_norm_eq_one (hs u)).symm
    | @cons a b c hab W' ih =>
      rw [walkWeight_cons, hstep hab, ih]
      calc
        (star (s a) * s b) * (star (s b) * s c)
            = star (s a) * (star (s b) * s b) * s c := by ring
        _ = star (s a) * s c := by rw [star_mul_self_of_norm_eq_one (hs b), mul_one]
  intro u C _
  rw [hwalk C, star_mul_self_of_norm_eq_one (hs u)]

/-- `monostoreMixedTriangle` is $\gamma$-monostore at `thirdRootGamma`: around `0 - 1 - 2 - 0` the
edge weights multiply to $\bar{\gamma} \cdot 1 \cdot \gamma = 1$. -/
theorem isMonostore_monostoreMixedTriangle :
    monostoreMixedTriangle.IsMonostore thirdRootGamma := by
  refine isMonostore_thirdRootGamma_of_potential
    (s := fun i : Fin 3 ↦ if i = 0 then thirdRootGamma else 1)
    (fun i ↦ by split_ifs <;> simp) ?_ ?_
  · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro u v ⟨rfl | rfl, rfl⟩ <;> simp

private lemma signlessLapEigenvalues₀_ofSimpleGraph_congr {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) :
    signlessLapEigenvalues₀ (ofSimpleGraph G₁) = signlessLapEigenvalues₀ (ofSimpleGraph G₂) := by
  subst h
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

/-- The sorted $Q_\gamma$-eigenvalues of the complete simple graph `⊤ : SimpleGraph (Fin 3)` (`K₃`)
are `(4, 1, 1)`. -/
theorem signlessLapEigenvalues₀_ofSimpleGraph_top_fin_three :
    signlessLapEigenvalues₀ (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) = ![4, 1, 1] := by
  set K₃ : MixedGraph (Fin 3) := ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
  set lam : Fin 3 → ℝ := signlessLapEigenvalues₀ K₃
  have hdeg : ∀ u : Fin 3, K₃.degree u = 2 := by decide
  have hentry_sum : (∑ u : Fin 3, ∑ v : Fin 3, gammaSignlessLapMatrix K₃ u v).re = 12 := by
    simp only [Fin.sum_univ_three, gammaSignlessLapMatrix_ofSimpleGraph, K₃]
    have hdeg_top : ∀ u : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree u = 2 := by decide
    simp only [SimpleGraph.signlessLapMatrix_apply_eq, hdeg_top,
      SimpleGraph.signlessLapMatrix_apply_ne _ ℂ (by decide : (0 : Fin 3) ≠ 1),
      SimpleGraph.signlessLapMatrix_apply_ne _ ℂ (by decide : (0 : Fin 3) ≠ 2),
      SimpleGraph.signlessLapMatrix_apply_ne _ ℂ (by decide : (1 : Fin 3) ≠ 0),
      SimpleGraph.signlessLapMatrix_apply_ne _ ℂ (by decide : (1 : Fin 3) ≠ 2),
      SimpleGraph.signlessLapMatrix_apply_ne _ ℂ (by decide : (2 : Fin 3) ≠ 0),
      SimpleGraph.signlessLapMatrix_apply_ne _ ℂ (by decide : (2 : Fin 3) ≠ 1),
      SimpleGraph.top_adj, ne_eq, Fin.reduceEq, not_false_eq_true, ↓reduceIte]
    norm_num
  have h4_le : 4 ≤ lam 0 := by
    have hle := re_sum_entries_le_card_mul_maxEigenvalue (isHermitian_gammaSignlessLapMatrix K₃)
    have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
    rw [hentry_sum, hcard, ← signlessLapEigenvalues₀_def] at hle
    change (12 : ℝ) ≤ 3 * lam 0 at hle
    linarith
  have hle_4 : lam 0 ≤ 4 := by
    have hup := maxSignlessLapEigenvalue_le_two_mul_maxDegree K₃
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun u : Fin 3 ↦ (K₃.degree u : ℝ)) ≤ 2 := by
      refine Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_
      rw [hdeg u]; norm_num
    rw [maxSignlessLapEigenvalue_def] at hup
    change lam 0 ≤ _ at hup
    linarith
  have hlam0 : lam 0 = 4 := le_antisymm hle_4 h4_le
  have hedge : K₃.edgeCount = 3 := by decide
  have hsum : lam 0 + lam 1 + lam 2 = 6 := by
    have hs : ∑ i : Fin 3, lam i = 2 * (K₃.edgeCount : ℝ) := sum_signlessLapEigenvalues₀ K₃
    rw [Fin.sum_univ_three, hedge] at hs
    norm_num at hs
    linarith
  have hsum_deg_sq : ∑ e ∈ K₃.underlyingGraph.edgeFinset, (K₃.edgeDegreeSum e : ℝ) = 12 := by
    have hnat : ∑ e ∈ K₃.underlyingGraph.edgeFinset, K₃.edgeDegreeSum e = 12 := by
      rw [K₃.sum_edgeDegreeSum_eq_sum_degree_sq, Fin.sum_univ_three, hdeg 0, hdeg 1, hdeg 2]
      norm_num
    exact_mod_cast hnat
  have hsq : lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2 = 18 := by
    have hs2 : ∑ i : Fin 3, lam i ^ 2 =
        2 * (K₃.edgeCount : ℝ) +
          ∑ e ∈ K₃.underlyingGraph.edgeFinset, (K₃.edgeDegreeSum e : ℝ) :=
      sum_sq_signlessLapEigenvalues₀ K₃
    rw [Fin.sum_univ_three, hedge, hsum_deg_sq] at hs2
    norm_num at hs2
    linarith
  have hlam1 : lam 1 = 1 := by
    nlinarith [hlam0, hsum, hsq, sq_nonneg (lam 1 - 1), sq_nonneg (lam 2 - 1)]
  have hlam2 : lam 2 = 1 := by linarith
  ext i
  fin_cases i <;> simp [lam, hlam0, hlam1, hlam2]

/-- The largest $Q_\gamma$-eigenvalue of `ofSimpleGraph (⊤ : SimpleGraph (Fin 3))` is `4`. -/
theorem maxSignlessLapEigenvalue_ofSimpleGraph_top_fin_three :
    maxSignlessLapEigenvalue (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) = 4 := by
  rw [maxSignlessLapEigenvalue_def, signlessLapEigenvalues₀_ofSimpleGraph_top_fin_three]
  rfl

/-- The smallest $Q_\gamma$-eigenvalue of `ofSimpleGraph (⊤ : SimpleGraph (Fin 3))` is `1`. -/
theorem minSignlessLapEigenvalue_ofSimpleGraph_top_fin_three :
    minSignlessLapEigenvalue (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) = 1 := by
  rw [minSignlessLapEigenvalue_def, signlessLapEigenvalues₀_ofSimpleGraph_top_fin_three]
  rfl

/-- The $\gamma$-signless Laplacian matrix of `ofSimpleGraph (⊤ : SimpleGraph (Fin 3))` is
non-singular. -/
theorem det_gammaSignlessLapMatrix_ofSimpleGraph_top_fin_three_ne_zero :
    (gammaSignlessLapMatrix (ofSimpleGraph (⊤ : SimpleGraph (Fin 3)))).det ≠ 0 := by
  rw [ne_eq, ← minSignlessLapEigenvalue_eq_zero_iff_det_eq_zero,
    minSignlessLapEigenvalue_ofSimpleGraph_top_fin_three]
  norm_num

/-- The sorted $Q_\gamma$-eigenvalues of `directedTriangle` ($\vec{C}_3$) are `(4, 1, 1)`. -/
theorem signlessLapEigenvalues₀_directedTriangle :
    signlessLapEigenvalues₀ directedTriangle = ![4, 1, 1] := by
  have hm : directedTriangle.IsMonostore thirdRootGamma := by
    rw [thirdRootGamma_def]
    exact directedTriangle_isMonostore_exp_two_pi_I_div_three
  rw [isMonostore_signlessLapEigenvalues₀_eq hm,
    signlessLapEigenvalues₀_ofSimpleGraph_congr underlyingGraph_directedTriangle,
    signlessLapEigenvalues₀_ofSimpleGraph_top_fin_three]

/-- The largest $Q_\gamma$-eigenvalue of `directedTriangle` is `4`. -/
theorem maxSignlessLapEigenvalue_directedTriangle :
    maxSignlessLapEigenvalue directedTriangle = 4 := by
  rw [maxSignlessLapEigenvalue_def, signlessLapEigenvalues₀_directedTriangle]
  rfl

/-- The smallest $Q_\gamma$-eigenvalue of `directedTriangle` is `1`. -/
theorem minSignlessLapEigenvalue_directedTriangle :
    minSignlessLapEigenvalue directedTriangle = 1 := by
  rw [minSignlessLapEigenvalue_def, signlessLapEigenvalues₀_directedTriangle]
  rfl

/-- The $\gamma$-signless Laplacian matrix of `directedTriangle` is non-singular. -/
theorem det_gammaSignlessLapMatrix_directedTriangle_ne_zero :
    (gammaSignlessLapMatrix directedTriangle).det ≠ 0 := by
  rw [ne_eq, ← minSignlessLapEigenvalue_eq_zero_iff_det_eq_zero,
    minSignlessLapEigenvalue_directedTriangle]
  norm_num

/-- The sorted $Q_\gamma$-eigenvalues of `monostoreMixedTriangle` are `(4, 1, 1)`. -/
theorem signlessLapEigenvalues₀_monostoreMixedTriangle :
    signlessLapEigenvalues₀ monostoreMixedTriangle = ![4, 1, 1] := by
  rw [isMonostore_signlessLapEigenvalues₀_eq isMonostore_monostoreMixedTriangle,
    signlessLapEigenvalues₀_ofSimpleGraph_congr underlyingGraph_monostoreMixedTriangle,
    signlessLapEigenvalues₀_ofSimpleGraph_top_fin_three]

/-- The largest $Q_\gamma$-eigenvalue of `monostoreMixedTriangle` is `4`. -/
theorem maxSignlessLapEigenvalue_monostoreMixedTriangle :
    maxSignlessLapEigenvalue monostoreMixedTriangle = 4 := by
  rw [maxSignlessLapEigenvalue_def, signlessLapEigenvalues₀_monostoreMixedTriangle]
  rfl

/-- The smallest $Q_\gamma$-eigenvalue of `monostoreMixedTriangle` is `1`. -/
theorem minSignlessLapEigenvalue_monostoreMixedTriangle :
    minSignlessLapEigenvalue monostoreMixedTriangle = 1 := by
  rw [minSignlessLapEigenvalue_def, signlessLapEigenvalues₀_monostoreMixedTriangle]
  rfl

/-- The $\gamma$-signless Laplacian matrix of `monostoreMixedTriangle` is non-singular. -/
theorem det_gammaSignlessLapMatrix_monostoreMixedTriangle_ne_zero :
    (gammaSignlessLapMatrix monostoreMixedTriangle).det ≠ 0 := by
  rw [ne_eq, ← minSignlessLapEigenvalue_eq_zero_iff_det_eq_zero,
    minSignlessLapEigenvalue_monostoreMixedTriangle]
  norm_num

private lemma not_published_cassels_bound_of_monostore_top {X : MixedGraph (Fin 3)}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (hG : X.underlyingGraph = (⊤ : SimpleGraph (Fin 3)))
    (hm : X.IsMonostore thirdRootGamma) :
    X.underlyingGraph.Connected ∧
      X.edgeCount = 3 ∧
      (gammaSignlessLapMatrix X).det ≠ 0 ∧
      (2 * (X.edgeCount : ℝ) + 2 +
          ∑ e ∈ X.underlyingGraph.edgeFinset, (X.edgeDegreeSum e : ℝ)) /
        ((X.edgeCount : ℝ) - 1) ^ 2 = 5 ∧
      (maxSignlessLapEigenvalue X + minSignlessLapEigenvalue X) ^ 2 /
        ((Fintype.card (Fin 3) : ℝ) *
          maxSignlessLapEigenvalue X * minSignlessLapEigenvalue X) = 25 / 12 ∧
      ¬ ((2 * (X.edgeCount : ℝ) + 2 +
            ∑ e ∈ X.underlyingGraph.edgeFinset, (X.edgeDegreeSum e : ℝ)) /
          ((X.edgeCount : ℝ) - 1) ^ 2 ≤
        (maxSignlessLapEigenvalue X + minSignlessLapEigenvalue X) ^ 2 /
          ((Fintype.card (Fin 3) : ℝ) *
            maxSignlessLapEigenvalue X * minSignlessLapEigenvalue X)) := by
  have hconn : X.underlyingGraph.Connected := by
    rw [hG]
    exact SimpleGraph.connected_top
  have hdeg : ∀ v : Fin 3, X.degree v = 2 := fun v ↦ by
    rw [degree_def, ← SimpleGraph.ncard_neighborSet, hG, SimpleGraph.ncard_neighborSet]
    exact (by decide : ∀ u : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree u = 2) v
  have hedge : X.edgeCount = 3 := by
    have h2 : 2 * X.edgeCount = 6 := by
      rw [← X.sum_degree_eq_two_mul_edgeCount, Fin.sum_univ_three, hdeg 0, hdeg 1, hdeg 2]
    omega
  have heig : signlessLapEigenvalues₀ X = ![4, 1, 1] := by
    rw [isMonostore_signlessLapEigenvalues₀_eq hm, signlessLapEigenvalues₀_ofSimpleGraph_congr hG,
      signlessLapEigenvalues₀_ofSimpleGraph_top_fin_three]
  have hmax : maxSignlessLapEigenvalue X = 4 := by
    rw [maxSignlessLapEigenvalue_def, heig]; rfl
  have hmin : minSignlessLapEigenvalue X = 1 := by
    rw [minSignlessLapEigenvalue_def, heig]; rfl
  have hdet : (gammaSignlessLapMatrix X).det ≠ 0 := by
    rw [ne_eq, ← minSignlessLapEigenvalue_eq_zero_iff_det_eq_zero, hmin]
    norm_num
  have hdeg_sum : ∑ e ∈ X.underlyingGraph.edgeFinset, (X.edgeDegreeSum e : ℝ) = 12 := by
    have hnat : ∑ e ∈ X.underlyingGraph.edgeFinset, X.edgeDegreeSum e = 12 := by
      rw [X.sum_edgeDegreeSum_eq_sum_degree_sq, Fin.sum_univ_three, hdeg 0, hdeg 1, hdeg 2]
      norm_num
    exact_mod_cast hnat
  have hlhs :
      (2 * (X.edgeCount : ℝ) + 2 +
          ∑ e ∈ X.underlyingGraph.edgeFinset, (X.edgeDegreeSum e : ℝ)) /
        ((X.edgeCount : ℝ) - 1) ^ 2 = 5 := by
    rw [hedge, hdeg_sum]
    norm_num
  have hrhs :
      (maxSignlessLapEigenvalue X + minSignlessLapEigenvalue X) ^ 2 /
        ((Fintype.card (Fin 3) : ℝ) *
          maxSignlessLapEigenvalue X * minSignlessLapEigenvalue X) = 25 / 12 := by
    rw [hmax, hmin, Fintype.card_fin]
    norm_num
  refine ⟨hconn, hedge, hdet, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- **Counterexample on $K_3$**: on `ofSimpleGraph (⊤ : SimpleGraph (Fin 3))` ($n = m = 3$),
the underlying graph is connected with `3` digons and `0` arcs, $Q_\gamma$ is non-singular,
the literal published left-hand side equals `5`, and the right-hand side equals `25 / 12`,
refuting the displayed inequality of Theorem 10. -/
theorem not_published_cassels_bound_ofSimpleGraph_top_fin_three :
    (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).underlyingGraph.Connected ∧
      (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).digonCount = 3 ∧
      (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).arcCount = 0 ∧
      (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).edgeCount = 3 ∧
      (gammaSignlessLapMatrix (ofSimpleGraph (⊤ : SimpleGraph (Fin 3)))).det ≠ 0 ∧
      (2 * ((ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).edgeCount : ℝ) + 2 +
          ∑ e ∈ (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).underlyingGraph.edgeFinset,
            ((ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).edgeDegreeSum e : ℝ)) /
        (((ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).edgeCount : ℝ) - 1) ^ 2 = 5 ∧
      (maxSignlessLapEigenvalue (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) +
          minSignlessLapEigenvalue (ofSimpleGraph (⊤ : SimpleGraph (Fin 3)))) ^ 2 /
        ((Fintype.card (Fin 3) : ℝ) *
          maxSignlessLapEigenvalue (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) *
          minSignlessLapEigenvalue (ofSimpleGraph (⊤ : SimpleGraph (Fin 3)))) = 25 / 12 ∧
      ¬ ((2 * ((ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).edgeCount : ℝ) + 2 +
            ∑ e ∈ (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).underlyingGraph.edgeFinset,
              ((ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).edgeDegreeSum e : ℝ)) /
          (((ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).edgeCount : ℝ) - 1) ^ 2 ≤
        (maxSignlessLapEigenvalue (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) +
            minSignlessLapEigenvalue (ofSimpleGraph (⊤ : SimpleGraph (Fin 3)))) ^ 2 /
          ((Fintype.card (Fin 3) : ℝ) *
            maxSignlessLapEigenvalue (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) *
            minSignlessLapEigenvalue (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))))) := by
  obtain ⟨hconn, hedge, hdet, hlhs, hrhs, hnot⟩ :=
    not_published_cassels_bound_of_monostore_top
      (underlyingGraph_ofSimpleGraph (⊤ : SimpleGraph (Fin 3)))
      (isMonostore_ofSimpleGraph (⊤ : SimpleGraph (Fin 3)) thirdRootGamma)
  exact ⟨hconn, by decide, by decide, hedge, hdet, hlhs, hrhs, hnot⟩

/-- **Counterexample on $\vec{C}_3$**: on `directedTriangle` ($n = m = 3$), the underlying graph is
connected with `0` digons and `3` oriented arcs, $Q_\gamma$ is non-singular,
the literal published left-hand side equals `5`, and the right-hand side equals `25 / 12`,
refuting the displayed inequality of Theorem 10. -/
theorem not_published_cassels_bound_directedTriangle :
    directedTriangle.underlyingGraph.Connected ∧
      directedTriangle.digonCount = 0 ∧
      directedTriangle.arcCount = 3 ∧
      directedTriangle.edgeCount = 3 ∧
      (gammaSignlessLapMatrix directedTriangle).det ≠ 0 ∧
      (2 * (directedTriangle.edgeCount : ℝ) + 2 +
          ∑ e ∈ directedTriangle.underlyingGraph.edgeFinset,
            (directedTriangle.edgeDegreeSum e : ℝ)) /
        ((directedTriangle.edgeCount : ℝ) - 1) ^ 2 = 5 ∧
      (maxSignlessLapEigenvalue directedTriangle +
          minSignlessLapEigenvalue directedTriangle) ^ 2 /
        ((Fintype.card (Fin 3) : ℝ) *
          maxSignlessLapEigenvalue directedTriangle *
          minSignlessLapEigenvalue directedTriangle) = 25 / 12 ∧
      ¬ ((2 * (directedTriangle.edgeCount : ℝ) + 2 +
            ∑ e ∈ directedTriangle.underlyingGraph.edgeFinset,
              (directedTriangle.edgeDegreeSum e : ℝ)) /
          ((directedTriangle.edgeCount : ℝ) - 1) ^ 2 ≤
        (maxSignlessLapEigenvalue directedTriangle +
            minSignlessLapEigenvalue directedTriangle) ^ 2 /
          ((Fintype.card (Fin 3) : ℝ) *
            maxSignlessLapEigenvalue directedTriangle *
            minSignlessLapEigenvalue directedTriangle)) := by
  have hm : directedTriangle.IsMonostore thirdRootGamma := by
    rw [thirdRootGamma_def]
    exact directedTriangle_isMonostore_exp_two_pi_I_div_three
  obtain ⟨hconn, hedge, hdet, hlhs, hrhs, hnot⟩ :=
    not_published_cassels_bound_of_monostore_top underlyingGraph_directedTriangle hm
  exact ⟨hconn, digonCount_directedTriangle, arcCount_directedTriangle, hedge, hdet, hlhs, hrhs,
    hnot⟩

/-- **Counterexample on a mixed triangle**: on `monostoreMixedTriangle` ($n = m = 3$), the
underlying graph is connected with `1` digon and `2` oriented arcs, $Q_\gamma$ is non-singular,
the literal published left-hand side equals `5`, and the right-hand side equals `25 / 12`,
refuting the displayed inequality of Theorem 10. -/
theorem not_published_cassels_bound_monostoreMixedTriangle :
    monostoreMixedTriangle.underlyingGraph.Connected ∧
      monostoreMixedTriangle.digonCount = 1 ∧
      monostoreMixedTriangle.arcCount = 2 ∧
      monostoreMixedTriangle.edgeCount = 3 ∧
      (gammaSignlessLapMatrix monostoreMixedTriangle).det ≠ 0 ∧
      (2 * (monostoreMixedTriangle.edgeCount : ℝ) + 2 +
          ∑ e ∈ monostoreMixedTriangle.underlyingGraph.edgeFinset,
            (monostoreMixedTriangle.edgeDegreeSum e : ℝ)) /
        ((monostoreMixedTriangle.edgeCount : ℝ) - 1) ^ 2 = 5 ∧
      (maxSignlessLapEigenvalue monostoreMixedTriangle +
          minSignlessLapEigenvalue monostoreMixedTriangle) ^ 2 /
        ((Fintype.card (Fin 3) : ℝ) *
          maxSignlessLapEigenvalue monostoreMixedTriangle *
          minSignlessLapEigenvalue monostoreMixedTriangle) = 25 / 12 ∧
      ¬ ((2 * (monostoreMixedTriangle.edgeCount : ℝ) + 2 +
            ∑ e ∈ monostoreMixedTriangle.underlyingGraph.edgeFinset,
              (monostoreMixedTriangle.edgeDegreeSum e : ℝ)) /
          ((monostoreMixedTriangle.edgeCount : ℝ) - 1) ^ 2 ≤
        (maxSignlessLapEigenvalue monostoreMixedTriangle +
            minSignlessLapEigenvalue monostoreMixedTriangle) ^ 2 /
          ((Fintype.card (Fin 3) : ℝ) *
            maxSignlessLapEigenvalue monostoreMixedTriangle *
            minSignlessLapEigenvalue monostoreMixedTriangle)) := by
  obtain ⟨hconn, hedge, hdet, hlhs, hrhs, hnot⟩ :=
    not_published_cassels_bound_of_monostore_top underlyingGraph_monostoreMixedTriangle
      isMonostore_monostoreMixedTriangle
  exact ⟨hconn, digonCount_monostoreMixedTriangle, arcCount_monostoreMixedTriangle, hedge, hdet,
    hlhs, hrhs, hnot⟩

/-- **Case-2 refutation of the literal published Theorem 10 (`signless10.tex:416-426`) under all
standing and local hypotheses**: there is no universal inequality of the displayed form holding for
all finite nonempty weakly connected mixed graphs `X` containing both digons and oriented arcs with
non-singular `gammaSignlessLapMatrix X`. -/
theorem not_published_cassels_bound :
    ¬ (∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
        (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc],
        X.underlyingGraph.Connected →
        0 < X.digonCount →
        0 < X.arcCount →
        X.underlyingGraph.edgeFinset.Nonempty →
        (gammaSignlessLapMatrix X).det ≠ 0 →
        (2 * (X.edgeCount : ℝ) + 2 +
            ∑ e ∈ X.underlyingGraph.edgeFinset, (X.edgeDegreeSum e : ℝ)) /
          ((X.edgeCount : ℝ) - 1) ^ 2 ≤
        (maxSignlessLapEigenvalue X + minSignlessLapEigenvalue X) ^ 2 /
          ((Fintype.card V : ℝ) *
            maxSignlessLapEigenvalue X * minSignlessLapEigenvalue X)) := by
  classical
  intro hfor
  let X : MixedGraph (ULift (Fin 3)) :=
    { digon :=
        { Adj a b := monostoreMixedTriangle.digon.Adj a.down b.down
          symm := ⟨fun _ _ h ↦ h.symm⟩
          loopless := ⟨fun a h ↦ monostoreMixedTriangle.digon.loopless.irrefl a.down h⟩ }
      arc a b := monostoreMixedTriangle.arc a.down b.down
      arc_asymm := fun _ _ h₁ h₂ ↦ monostoreMixedTriangle.arc_asymm h₁ h₂
      disjoint_digon_arc := fun _ _ hd ha ↦ monostoreMixedTriangle.disjoint_digon_arc hd ha }
  let φ : X.Iso monostoreMixedTriangle := ⟨Equiv.ulift, .rfl, .rfl⟩
  have hG : X.underlyingGraph = (⊤ : SimpleGraph (ULift (Fin 3))) := by
    ext a b
    have h1 : monostoreMixedTriangle.underlyingGraph.Adj a.down b.down ↔ a.down ≠ b.down := by
      rw [underlyingGraph_monostoreMixedTriangle, SimpleGraph.top_adj]
    have h2 := (φ.toUnderlyingGraphIso.map_adj_iff (v := a) (w := b)).symm
    change X.underlyingGraph.Adj a b ↔ a ≠ b
    rw [h2]
    change monostoreMixedTriangle.underlyingGraph.Adj a.down b.down ↔ a ≠ b
    rw [h1, ne_eq, ne_eq, ULift.ext_iff]
  have hconn : X.underlyingGraph.Connected := by
    rw [hG]; exact SimpleGraph.connected_top
  have hdig : 0 < X.digonCount := by
    rw [digonCount_def]
    refine Finset.card_pos.mpr ⟨s(ULift.up 1, ULift.up 2), ?_⟩
    rw [digonFinset_def, SimpleGraph.mem_edgeFinset]
    exact Or.inl ⟨rfl, rfl⟩
  have harc : 0 < X.arcCount := by
    rw [arcCount_def]
    refine Finset.card_pos.mpr ⟨(ULift.up 1, ULift.up 0), ?_⟩
    rw [arcFinset_def, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Or.inl rfl, rfl⟩
  have hedge_ne : X.underlyingGraph.edgeFinset.Nonempty := by
    refine ⟨s(ULift.up 1, ULift.up 2), ?_⟩
    rw [SimpleGraph.mem_edgeFinset, hG, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    exact fun h ↦ absurd (congrArg ULift.down h) (by decide : (1 : Fin 3) ≠ 2)
  have hdeg : ∀ v : ULift (Fin 3), X.degree v = 2 := fun v ↦ by
    rw [degree_def, ← SimpleGraph.ncard_neighborSet]
    have heq : X.underlyingGraph.neighborSet v =
        Equiv.ulift.symm '' ((⊤ : SimpleGraph (Fin 3)).neighborSet v.down) := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, hG, SimpleGraph.top_adj, Set.mem_image]
      constructor
      · intro hw
        refine ⟨w.down, ?_, rfl⟩
        exact fun h ↦ hw (ULift.ext h)
      · rintro ⟨a, ha, rfl⟩ h
        exact ha (congrArg ULift.down h)
    rw [heq, Set.ncard_image_of_injective _ Equiv.ulift.symm.injective,
      SimpleGraph.ncard_neighborSet]
    exact (by decide : ∀ u : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree u = 2) v.down
  have hedge : X.edgeCount = 3 := by
    have h2 : 2 * X.edgeCount = 6 := by
      rw [← X.sum_degree_eq_two_mul_edgeCount, Finset.sum_congr rfl fun v _ ↦ hdeg v,
        Finset.sum_const, Finset.card_univ, Fintype.card_ulift, Fintype.card_fin, smul_eq_mul]
    omega
  have hdeg_sum : ∑ e ∈ X.underlyingGraph.edgeFinset, (X.edgeDegreeSum e : ℝ) = 12 := by
    have hnat : ∑ e ∈ X.underlyingGraph.edgeFinset, X.edgeDegreeSum e = 12 := by
      rw [X.sum_edgeDegreeSum_eq_sum_degree_sq]
      simp [hdeg, Fintype.card_ulift]
    exact_mod_cast hnat
  have hreidx : (gammaSignlessLapMatrix X).reindex Equiv.ulift Equiv.ulift =
      gammaSignlessLapMatrix monostoreMixedTriangle := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, gammaSignlessLapMatrix_diag,
        hdeg]
      have hd_m : monostoreMixedTriangle.degree u = 2 := by
        rw [degree_def, ← SimpleGraph.ncard_neighborSet, underlyingGraph_monostoreMixedTriangle,
          SimpleGraph.ncard_neighborSet]
        exact (by decide : ∀ a : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree a = 2) u
      rw [hd_m]
    · have hne' : Equiv.ulift.symm u ≠ Equiv.ulift.symm v :=
        fun h ↦ huv (Equiv.ulift.symm.injective h)
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, gammaSignlessLapMatrix_offDiag X hne',
        gammaSignlessLapMatrix_offDiag monostoreMixedTriangle huv]
      exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M u v)
        (φ.reindex_hermitianAdjMatrix thirdRootGamma)
  have hchar : (gammaSignlessLapMatrix X).charpoly =
      (gammaSignlessLapMatrix monostoreMixedTriangle).charpoly := by
    rw [← Matrix.charpoly_reindex Equiv.ulift (gammaSignlessLapMatrix X), hreidx]
  have hlist : List.ofFn (signlessLapEigenvalues₀ X) = [4, 1, 1] := by
    rw [signlessLapEigenvalues₀_def, ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
      hchar, (isHermitian_gammaSignlessLapMatrix
        monostoreMixedTriangle).sort_roots_charpoly_eq_eigenvalues₀,
      ← signlessLapEigenvalues₀_def, signlessLapEigenvalues₀_monostoreMixedTriangle]
    rfl
  have hmax : maxSignlessLapEigenvalue X = 4 := by
    have h0 := congrArg (fun l : List ℝ ↦ l[0]?) hlist
    simp only [List.getElem?_ofFn, Fintype.card_pos, ↓reduceDIte] at h0
    rw [maxSignlessLapEigenvalue_def]
    simpa using h0
  have hmin : minSignlessLapEigenvalue X = 1 := by
    have h2 := congrArg (fun l : List ℝ ↦ l[2]?) hlist
    rw [List.getElem?_ofFn] at h2
    split_ifs at h2 with hlt
    · have heq : (⟨2, hlt⟩ : Fin _) =
          ⟨_, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
        ext; simp [Fintype.card_ulift]
      rw [minSignlessLapEigenvalue_def, ← heq]
      simpa using h2
    · simp at h2
  have hdet : (gammaSignlessLapMatrix X).det ≠ 0 := by
    rw [ne_eq, ← minSignlessLapEigenvalue_eq_zero_iff_det_eq_zero, hmin]
    norm_num
  have hbad := hfor (ULift (Fin 3)) X hconn hdig harc hedge_ne hdet
  rw [hedge, hdeg_sum, hmax, hmin, Fintype.card_ulift, Fintype.card_fin] at hbad
  norm_num at hbad

/-- **Case-2 refutation of the literal unrestricted Theorem 10 (`signless10.tex:421-426`)**:
the displayed inequality also fails without standing connectivity, mixedness, or non-emptiness
hypotheses. -/
theorem not_published_cassels_bound_unrestricted :
    ¬ (∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
        (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc],
        (gammaSignlessLapMatrix X).det ≠ 0 →
        (2 * (X.edgeCount : ℝ) + 2 +
            ∑ e ∈ X.underlyingGraph.edgeFinset, (X.edgeDegreeSum e : ℝ)) /
          ((X.edgeCount : ℝ) - 1) ^ 2 ≤
        (maxSignlessLapEigenvalue X + minSignlessLapEigenvalue X) ^ 2 /
          ((Fintype.card V : ℝ) *
            maxSignlessLapEigenvalue X * minSignlessLapEigenvalue X)) :=
  fun h ↦ not_published_cassels_bound fun V _ _ _ X _ _ _ _ _ _ hdet ↦ h V X hdet

end ThreeVertexCounterexamples

/-! ### 3. Repaired Cassels-Type Bounds for Non-Singular $Q_\gamma(X)$ -/

section RepairedCasselsBounds

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {X : MixedGraph V}
  [DecidableRel X.digon.Adj] [DecidableRel X.arc]

private lemma cassels_signlessLap_of_unit_weights (hdet : (gammaSignlessLapMatrix X).det ≠ 0)
    {c : Fin (Fintype.card V) → ℝ} {R T : ℝ}
    (hc_nn : ∀ i, 0 ≤ c i) (hc_sum : ∑ i, c i = 1) (hR : 0 < R)
    (hmom1 : ∑ i, c i * signlessLapEigenvalues₀ X i = 2 * R / (Fintype.card V : ℝ))
    (hmom2 : ∑ i, c i * signlessLapEigenvalues₀ X i ^ 2 = T / (Fintype.card V : ℝ)) :
    T / R ^ 2 ≤
      (maxSignlessLapEigenvalue X + minSignlessLapEigenvalue X) ^ 2 /
        ((Fintype.card V : ℝ) * maxSignlessLapEigenvalue X * minSignlessLapEigenvalue X) := by
  have : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmin_pos : 0 < minSignlessLapEigenvalue X :=
    minSignlessLapEigenvalue_pos_of_det_ne_zero hdet
  have hmax_pos : 0 < maxSignlessLapEigenvalue X :=
    hmin_pos.trans_le (minSignlessLapEigenvalue_le_maxSignlessLapEigenvalue X)
  have hcass := cassels_inequality_unit_weights (signlessLapEigenvalues₀_antitone X)
    (by rwa [← minSignlessLapEigenvalue_def]) hc_nn hc_sum
  rw [← maxSignlessLapEigenvalue_def, ← minSignlessLapEigenvalue_def, hmom1, hmom2] at hcass
  have hlhs_eq :
      (T / (Fintype.card V : ℝ)) / (2 * R / (Fintype.card V : ℝ)) ^ 2 =
        ((Fintype.card V : ℝ) / 4) * (T / R ^ 2) := by
    field_simp [hn_pos.ne', hR.ne']
    ring
  have hrhs_eq :
      (maxSignlessLapEigenvalue X + minSignlessLapEigenvalue X) ^ 2 /
          (4 * maxSignlessLapEigenvalue X * minSignlessLapEigenvalue X) =
        ((Fintype.card V : ℝ) / 4) *
          ((maxSignlessLapEigenvalue X + minSignlessLapEigenvalue X) ^ 2 /
            ((Fintype.card V : ℝ) *
              maxSignlessLapEigenvalue X * minSignlessLapEigenvalue X)) := by
    field_simp [hn_pos.ne', hmax_pos.ne', hmin_pos.ne']
  rw [hlhs_eq, hrhs_eq] at hcass
  exact le_of_mul_le_mul_left hcass (by positivity)

private lemma cassels_signlessLap_signed_weights_moments {u v : V} (huv : X.underlyingGraph.Adj u v)
    {σ : ℝ} (hσ : |σ| ≤ 1) :
    let P := rankOneProj (isHermitian_gammaSignlessLapMatrix X)
    let c : Fin (Fintype.card V) → ℝ := fun i ↦
      (1 + 2 * σ * (star (gammaSignlessLapMatrix X u v) * P i u v).re) / (Fintype.card V : ℝ)
    (∀ i, 0 ≤ c i) ∧
      ∑ i, c i = 1 ∧
      ∑ i, c i * signlessLapEigenvalues₀ X i =
        (2 * (X.edgeCount : ℝ) + 2 * σ) / (Fintype.card V : ℝ) ∧
      ∑ i, c i * signlessLapEigenvalues₀ X i ^ 2 =
        (2 * (X.edgeCount : ℝ) +
          2 * σ * (star (gammaSignlessLapMatrix X u v) * (gammaSignlessLapMatrix X ^ 2) u v).re +
          ∑ e ∈ X.underlyingGraph.edgeFinset, (X.edgeDegreeSum e : ℝ)) /
          (Fintype.card V : ℝ) := by
  set Q := gammaSignlessLapMatrix X
  set hQ := isHermitian_gammaSignlessLapMatrix X
  set P := rankOneProj hQ
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm_Q : ‖Q u v‖ = 1 := norm_gammaSignlessLapMatrix_offDiag_of_adj huv
  have hnorm_star : ‖star (Q u v)‖ = 1 := by rw [norm_star, hnorm_Q]
  let c : Fin (Fintype.card V) → ℝ := fun i ↦ (1 + 2 * σ * (star (Q u v) * P i u v).re) / n
  have hc_nn : ∀ i, 0 ≤ c i := fun i ↦ by
    have habs : |(star (Q u v) * P i u v).re| ≤ 1 / 2 :=
      abs_re_mul_rankOneProj_apply_le_half hQ huv.ne hnorm_star i
    have hprod : |σ * (star (Q u v) * P i u v).re| ≤ 1 / 2 := by
      rw [abs_mul]
      calc
        |σ| * |(star (Q u v) * P i u v).re| ≤ 1 * (1 / 2) :=
          mul_le_mul hσ habs (abs_nonneg _) zero_le_one
        _ = 1 / 2 := one_mul _
    have hnum : 0 ≤ 1 + 2 * σ * (star (Q u v) * P i u v).re := by
      linarith [(abs_le.mp hprod).1]
    exact div_nonneg hnum hn_pos.le
  have hsum_P0 : ∑ i : Fin (Fintype.card V), (star (Q u v) * P i u v).re = 0 := by
    rw [← Complex.re_sum, ← Finset.mul_sum, sum_rankOneProj_apply_of_ne hQ huv.ne, mul_zero,
      Complex.zero_re]
  have hc_sum : ∑ i, c i = 1 := by
    change ∑ i, (1 + (2 * σ) * (star (Q u v) * P i u v).re) / n = 1
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_P0, mul_zero, add_zero]
    simp [Finset.sum_const, n, hn_pos.ne']
  have hsum_P1 :
      ∑ i : Fin (Fintype.card V),
          (star (Q u v) * P i u v).re * signlessLapEigenvalues₀ X i = 1 := by
    have hterm : ∀ i : Fin (Fintype.card V),
        (star (Q u v) * P i u v).re * signlessLapEigenvalues₀ X i =
          (star (Q u v) * ((signlessLapEigenvalues₀ X i : ℂ) * P i u v)).re := fun i ↦ by
      rw [mul_comm _ (signlessLapEigenvalues₀ X i),
        ← Complex.re_ofReal_mul (signlessLapEigenvalues₀ X i), mul_left_comm]
    simp_rw [hterm]
    rw [← Complex.re_sum, ← Finset.mul_sum, signlessLapEigenvalues₀_def,
      ← apply_eq_sum_eigenvalues₀_mul_rankOneProj hQ u v,
      star_mul_self_of_norm_eq_one hnorm_Q, Complex.one_re]
  have hmom1 : ∑ i, c i * signlessLapEigenvalues₀ X i = (2 * (X.edgeCount : ℝ) + 2 * σ) / n := by
    have hexp : ∀ i : Fin (Fintype.card V),
        c i * signlessLapEigenvalues₀ X i =
          (signlessLapEigenvalues₀ X i +
            2 * σ * ((star (Q u v) * P i u v).re * signlessLapEigenvalues₀ X i)) / n :=
      fun i ↦ by dsimp [c]; ring
    simp_rw [hexp]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, sum_signlessLapEigenvalues₀ X,
      hsum_P1, mul_one]
  have hsq_entry :
      (Q ^ 2) u v =
        ∑ i : Fin (Fintype.card V), ((signlessLapEigenvalues₀ X i ^ 2 : ℝ) : ℂ) * P i u v := by
    have hmat := congrArg (fun M ↦ M u v) (sq_eq_sum_eigenvalues₀_sq_smul_rankOneProj hQ)
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, signlessLapEigenvalues₀_def]
      using hmat
  have hsum_P2 :
      ∑ i : Fin (Fintype.card V),
          (star (Q u v) * P i u v).re * signlessLapEigenvalues₀ X i ^ 2 =
        (star (Q u v) * (Q ^ 2) u v).re := by
    have hterm : ∀ i : Fin (Fintype.card V),
        (star (Q u v) * P i u v).re * signlessLapEigenvalues₀ X i ^ 2 =
          (star (Q u v) * (((signlessLapEigenvalues₀ X i ^ 2 : ℝ) : ℂ) * P i u v)).re :=
      fun i ↦ by
        rw [mul_comm _ (signlessLapEigenvalues₀ X i ^ 2),
          ← Complex.re_ofReal_mul (signlessLapEigenvalues₀ X i ^ 2), mul_left_comm]
    simp_rw [hterm]
    rw [← Complex.re_sum, ← Finset.mul_sum, ← hsq_entry]
  have hmom2 :
      ∑ i, c i * signlessLapEigenvalues₀ X i ^ 2 =
        (2 * (X.edgeCount : ℝ) + 2 * σ * (star (Q u v) * (Q ^ 2) u v).re +
          ∑ e ∈ X.underlyingGraph.edgeFinset, (X.edgeDegreeSum e : ℝ)) / n := by
    have hexp : ∀ i : Fin (Fintype.card V),
        c i * signlessLapEigenvalues₀ X i ^ 2 =
          (signlessLapEigenvalues₀ X i ^ 2 +
            2 * σ * ((star (Q u v) * P i u v).re * signlessLapEigenvalues₀ X i ^ 2)) / n :=
      fun i ↦ by dsimp [c]; ring
    simp_rw [hexp]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_sq_signlessLapEigenvalues₀ X, hsum_P2]
    ring
  exact ⟨hc_nn, hc_sum, hmom1, hmom2⟩

/-- **Cassels-type signless Laplacian bound along an edge (`c_i⁻` form)**: if $Q_\gamma(X)$ is
non-singular and `u` and `v` are adjacent in `X.underlyingGraph`, then
$\frac{2m - 2\,\mathrm{Re}(\overline{(Q_\gamma)_{uv}}\,(Q_\gamma^2)_{uv}) +
\sum_{e \in E(\Gamma(X))} (\deg(a) + \deg(b))}{(m - 1)^2} \le
\frac{(\lambda_1 + \lambda_n)^2}{n \lambda_1 \lambda_n}$. -/
theorem cassels_signlessLap_bound_of_adj (hdet : (gammaSignlessLapMatrix X).det ≠ 0) {u v : V}
    (huv : X.underlyingGraph.Adj u v) :
    (2 * (X.edgeCount : ℝ) -
        2 * (star (gammaSignlessLapMatrix X u v) * (gammaSignlessLapMatrix X ^ 2) u v).re +
        ∑ e ∈ X.underlyingGraph.edgeFinset, (X.edgeDegreeSum e : ℝ)) /
      ((X.edgeCount : ℝ) - 1) ^ 2 ≤
      (maxSignlessLapEigenvalue X + minSignlessLapEigenvalue X) ^ 2 /
        ((Fintype.card V : ℝ) * maxSignlessLapEigenvalue X * minSignlessLapEigenvalue X) := by
  obtain ⟨hc_nn, hc_sum, hmom1, hmom2⟩ :=
    cassels_signlessLap_signed_weights_moments huv (σ := -1) (by norm_num)
  have hm3 : (3 : ℝ) ≤ (X.edgeCount : ℝ) := by
    exact_mod_cast three_le_edgeCount_of_det_gammaSignlessLapMatrix_ne_zero hdet
  refine cassels_signlessLap_of_unit_weights hdet hc_nn hc_sum (by linarith) ?_ ?_
  · rw [hmom1]; ring
  · rw [hmom2]; ring

/-- **Cassels-type signless Laplacian bound along an unoriented digon**: if $Q_\gamma(X)$ is
non-singular and `X.digon.Adj u v`, then $(Q_\gamma)_{uv} = 1$, so
$\frac{2m - 2\,\mathrm{Re}((Q_\gamma^2)_{uv}) +
\sum_{e \in E(\Gamma(X))} (\deg(a) + \deg(b))}{(m - 1)^2} \le
\frac{(\lambda_1 + \lambda_n)^2}{n \lambda_1 \lambda_n}$. -/
theorem cassels_signlessLap_bound_of_digon (hdet : (gammaSignlessLapMatrix X).det ≠ 0) {u v : V}
    (hd : X.digon.Adj u v) :
    (2 * (X.edgeCount : ℝ) - 2 * ((gammaSignlessLapMatrix X ^ 2) u v).re +
        ∑ e ∈ X.underlyingGraph.edgeFinset, (X.edgeDegreeSum e : ℝ)) /
      ((X.edgeCount : ℝ) - 1) ^ 2 ≤
      (maxSignlessLapEigenvalue X + minSignlessLapEigenvalue X) ^ 2 /
        ((Fintype.card V : ℝ) * maxSignlessLapEigenvalue X * minSignlessLapEigenvalue X) := by
  have h := cassels_signlessLap_bound_of_adj hdet (X.adj_underlyingGraph_of_digon hd)
  rwa [gammaSignlessLapMatrix_of_digon hd, star_one, one_mul] at h

/-- **Existential Cassels-type signless Laplacian bound**: for any finite mixed graph `X` on a
nonempty vertex type with non-singular $Q_\gamma(X)$ (requiring no separate edge hypothesis since
$\det Q_\gamma(X) \ne 0 \implies |E(\Gamma(X))| \ge 3$), there exist adjacent vertices `u` and `v`
satisfying the edgewise `c_i⁻` Cassels-type signless Laplacian inequality. -/
theorem exists_adj_cassels_signlessLap_bound (hdet : (gammaSignlessLapMatrix X).det ≠ 0) :
    ∃ u v : V, X.underlyingGraph.Adj u v ∧
      (2 * (X.edgeCount : ℝ) -
          2 * (star (gammaSignlessLapMatrix X u v) * (gammaSignlessLapMatrix X ^ 2) u v).re +
          ∑ e ∈ X.underlyingGraph.edgeFinset, (X.edgeDegreeSum e : ℝ)) /
        ((X.edgeCount : ℝ) - 1) ^ 2 ≤
        (maxSignlessLapEigenvalue X + minSignlessLapEigenvalue X) ^ 2 /
          ((Fintype.card V : ℝ) * maxSignlessLapEigenvalue X * minSignlessLapEigenvalue X) := by
  have hm3 : 3 ≤ X.edgeCount := three_le_edgeCount_of_det_gammaSignlessLapMatrix_ne_zero hdet
  have hpos : 0 < X.underlyingGraph.edgeFinset.card := by
    rw [← edgeCount_def]; omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  induction e using Sym2.ind with
  | _ u v =>
    have huv : X.underlyingGraph.Adj u v := X.underlyingGraph.mem_edgeFinset.mp he
    exact ⟨u, v, huv, cassels_signlessLap_bound_of_adj hdet huv⟩

/-- **Companion Cassels-type signless Laplacian bound (`c_i⁺` form)**: if $Q_\gamma(X)$ is
non-singular and `u` and `v` are adjacent in `X.underlyingGraph`, then
$\frac{2m + 2\,\mathrm{Re}(\overline{(Q_\gamma)_{uv}}\,(Q_\gamma^2)_{uv}) +
\sum_{e \in E(\Gamma(X))} (\deg(a) + \deg(b))}{(m + 1)^2} \le
\frac{(\lambda_1 + \lambda_n)^2}{n \lambda_1 \lambda_n}$. -/
theorem cassels_signlessLap_bound_add_of_adj (hdet : (gammaSignlessLapMatrix X).det ≠ 0) {u v : V}
    (huv : X.underlyingGraph.Adj u v) :
    (2 * (X.edgeCount : ℝ) +
        2 * (star (gammaSignlessLapMatrix X u v) * (gammaSignlessLapMatrix X ^ 2) u v).re +
        ∑ e ∈ X.underlyingGraph.edgeFinset, (X.edgeDegreeSum e : ℝ)) /
      ((X.edgeCount : ℝ) + 1) ^ 2 ≤
      (maxSignlessLapEigenvalue X + minSignlessLapEigenvalue X) ^ 2 /
        ((Fintype.card V : ℝ) * maxSignlessLapEigenvalue X * minSignlessLapEigenvalue X) := by
  obtain ⟨hc_nn, hc_sum, hmom1, hmom2⟩ :=
    cassels_signlessLap_signed_weights_moments huv (σ := 1) (by norm_num)
  refine cassels_signlessLap_of_unit_weights hdet hc_nn hc_sum (by positivity) ?_ ?_
  · rw [hmom1]; ring
  · rw [hmom2]; ring

/-- **Uniform-weight Cassels-type signless Laplacian bound**: for any finite mixed graph `X` on a
nonempty vertex type with non-singular $Q_\gamma(X)$, choosing uniform weights $c_i = 1 / n$ yields
$\frac{2m + \sum_{e \in E(\Gamma(X))} (\deg(a) + \deg(b))}{m^2} \le
\frac{(\lambda_1 + \lambda_n)^2}{n \lambda_1 \lambda_n}$. -/
theorem cassels_signlessLap_bound_uniform (hdet : (gammaSignlessLapMatrix X).det ≠ 0) :
    (2 * (X.edgeCount : ℝ) +
        ∑ e ∈ X.underlyingGraph.edgeFinset, (X.edgeDegreeSum e : ℝ)) /
      (X.edgeCount : ℝ) ^ 2 ≤
      (maxSignlessLapEigenvalue X + minSignlessLapEigenvalue X) ^ 2 /
        ((Fintype.card V : ℝ) * maxSignlessLapEigenvalue X * minSignlessLapEigenvalue X) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hm3 : (3 : ℝ) ≤ (X.edgeCount : ℝ) := by
    exact_mod_cast three_le_edgeCount_of_det_gammaSignlessLapMatrix_ne_zero hdet
  let c : Fin (Fintype.card V) → ℝ := fun _ ↦ 1 / n
  have hc_nn : ∀ i, 0 ≤ c i := fun _ ↦ by positivity
  have hc_sum : ∑ i, c i = 1 := by simp [c, Finset.sum_const, n, hn_pos.ne']
  refine cassels_signlessLap_of_unit_weights hdet hc_nn hc_sum (by linarith) ?_ ?_
  · simp only [c, one_div, inv_mul_eq_div, ← Finset.sum_div, sum_signlessLapEigenvalues₀ X]
    rfl
  · simp only [c, one_div, inv_mul_eq_div, ← Finset.sum_div, sum_sq_signlessLapEigenvalues₀ X]
    rfl

end RepairedCasselsBounds

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses on `Fin 4` -/

section IntendedDomainWitnesses

/-- A connected $4$-vertex tadpole mixed graph on `Fin 4` having `2` unoriented digons (`{0, 1}` and
`{2, 3}`), `2` oriented arcs (`1 → 2` and `2 → 0`), and non-singular $Q_\gamma$ (witnessed by the
odd triangle `{0, 1, 2}`). -/
@[expose]
def intendedNonSingularMixedFour : MixedGraph (Fin 4) where
  digon :=
    { Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  arc u v := (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
  arc_asymm := by decide
  disjoint_digon_arc := by decide

/-- Decidability of digon adjacency on `intendedNonSingularMixedFour`. -/
instance instDecidableRelIntendedNonSingularMixedFourDigonAdj :
    DecidableRel intendedNonSingularMixedFour.digon.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

/-- Decidability of the arc relation on `intendedNonSingularMixedFour`. -/
instance instDecidableRelIntendedNonSingularMixedFourArc :
    DecidableRel intendedNonSingularMixedFour.arc :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)))

/-- **Joint intended-domain non-vacuity in the non-singular regime**: `intendedNonSingularMixedFour`
is weakly connected, contains `2` unoriented digons and `2` oriented arcs, has nonempty edge set,
and has non-singular $\gamma$-signless Laplacian matrix $Q_\gamma$. -/
theorem intendedNonSingularMixedFour_nonvacuity :
    intendedNonSingularMixedFour.underlyingGraph.Connected ∧
      intendedNonSingularMixedFour.digonCount = 2 ∧
      intendedNonSingularMixedFour.arcCount = 2 ∧
      intendedNonSingularMixedFour.underlyingGraph.edgeFinset.Nonempty ∧
      (gammaSignlessLapMatrix intendedNonSingularMixedFour).det ≠ 0 := by
  set G := intendedNonSingularMixedFour.underlyingGraph
  have h01 : G.Adj 0 1 := by decide
  have h12 : G.Adj 1 2 := by decide
  have h20 : G.Adj 2 0 := by decide
  have h23 : G.Adj 2 3 := by decide
  have hr0 : ∀ u : Fin 4, G.Reachable 0 u := fun u ↦ by
    fin_cases u
    · exact .refl 0
    · exact h01.reachable
    · exact h20.symm.reachable
    · exact h20.symm.reachable.trans h23.reachable
  have hconn : G.Connected := ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩
  have hnot_bip : ¬ G.IsBipartite := by
    rintro ⟨c⟩
    have hc01 : c 0 ≠ c 1 := c.valid h01
    have hc12 : c 1 ≠ c 2 := c.valid h12
    have hc20 : c 2 ≠ c 0 := c.valid h20
    omega
  have hdet : (gammaSignlessLapMatrix intendedNonSingularMixedFour).det ≠ 0 := fun h0 ↦
    hnot_bip ((det_gammaSignlessLapMatrix_eq_zero_iff_of_connected hconn).mp h0).2
  exact ⟨hconn, by decide, by decide, ⟨s(0, 1), by decide⟩, hdet⟩

/-- A connected $4$-cycle mixed graph `0 - 1 - 2 - 3 - 0` on `Fin 4` having `2` unoriented digons
(`{2, 3}` and `{3, 0}`) and `2` oriented arcs (`0 → 1` and `2 → 1`), which is bipartite and
$\gamma$-monostore (hence singular). -/
@[expose]
def intendedSingularMixedFour : MixedGraph (Fin 4) where
  digon :=
    { Adj u v := (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  arc u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)
  arc_asymm := by decide
  disjoint_digon_arc := by decide

/-- Decidability of digon adjacency on `intendedSingularMixedFour`. -/
instance instDecidableRelIntendedSingularMixedFourDigonAdj :
    DecidableRel intendedSingularMixedFour.digon.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)))

/-- Decidability of the arc relation on `intendedSingularMixedFour`. -/
instance instDecidableRelIntendedSingularMixedFourArc :
    DecidableRel intendedSingularMixedFour.arc :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)))

/-- **Joint intended-domain non-vacuity in the singular bipartite $\gamma$-monostore regime**:
`intendedSingularMixedFour` is weakly connected, contains `2` unoriented digons and `2` oriented
arcs, is $\gamma$-monostore with bipartite underlying simple graph, and satisfies
$\det Q_\gamma = 0$. -/
theorem intendedSingularMixedFour_nonvacuity :
    intendedSingularMixedFour.underlyingGraph.Connected ∧
      intendedSingularMixedFour.digonCount = 2 ∧
      intendedSingularMixedFour.arcCount = 2 ∧
      intendedSingularMixedFour.IsMonostore thirdRootGamma ∧
      intendedSingularMixedFour.underlyingGraph.IsBipartite ∧
      (gammaSignlessLapMatrix intendedSingularMixedFour).det = 0 := by
  set G := intendedSingularMixedFour.underlyingGraph
  have h01 : G.Adj 0 1 := by decide
  have h12 : G.Adj 1 2 := by decide
  have h03 : G.Adj 0 3 := by decide
  have hr0 : ∀ u : Fin 4, G.Reachable 0 u := fun u ↦ by
    fin_cases u
    · exact .refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h03.reachable
  have hconn : G.Connected := ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩
  have hbip : G.IsBipartite :=
    (SimpleGraph.Coloring.mk
      (fun u : Fin 4 ↦ if u = 0 ∨ u = 2 then (0 : Fin 2) else 1) (by decide)).colorable
  have hmono : intendedSingularMixedFour.IsMonostore thirdRootGamma := by
    refine isMonostore_thirdRootGamma_of_potential
      (s := fun i : Fin 4 ↦ if i = 1 then thirdRootGamma else 1)
      (fun i ↦ by split_ifs <;> simp) ?_ ?_
    · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have hdet : (gammaSignlessLapMatrix intendedSingularMixedFour).det = 0 :=
    (det_gammaSignlessLapMatrix_eq_zero_iff_of_connected hconn).mpr ⟨hmono, hbip⟩
  exact ⟨hconn, by decide, by decide, hmono, hbip, hdet⟩

end IntendedDomainWitnesses

end Papers.arxiv_2205_12359
