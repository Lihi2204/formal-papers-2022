module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Böttcher, Mason A. Porter, "Complex
   networks with complex weights", arXiv:2212.06257 (v2), https://arxiv.org/abs/2212.06257, DOI:
   https://doi.org/10.1103/PhysRevE.109.024314. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2212_06257.Defs
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Distributions.Semicircle.LocationScale
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.RandomMatrices.Wigner
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Graph Energy and Wigner Semicircle Spectrum

Formalization of Section V (, Eqs. (23)–(24)), Appendix B
(, Eqs. (B1)–(B5)), and Appendix C (,
Eqs. (C1)–(C2)) of Böttcher and Porter, *Complex networks with complex weights*
(`arXiv:2212.06257v2`).

## Main declarations

- `graphEnergy_nonneg`, `graphEnergy_zero`, `graphEnergy_eq_zero_iff`: basic properties of
  Hermitian graph energy `E(G) = ∑ i, |λ_i|`.
- `isHermitian_adjMatrix_complex`, `energy_eq_graphEnergy`: equivalence between `SimpleGraph.energy`
  from `PaperLib.Combinatorics.SimpleGraph.Energy` and `graphEnergy` on the complex adjacency
  matrix.
- `completeAdjMatrix`, `completeAdjMatrix_isHermitian`, `completeAdjMatrix_eigenvector_cases`,
  `graphEnergy_completeAdjMatrix`, `simpleGraph_adjMatrix_top_eq_completeAdjMatrix`,
  `energy_top_eq_two_mul_sub_one`: spectrum `{(N - 1), -1^{(N - 1)}}` and exact energy
  `2 * (N - 1)` of the complete graph `K_N` (both as `completeAdjMatrix N` and as
  `(⊤ : SimpleGraph (Fin N)).energy`).
- `wignerSemicircleDensity`, `semicircleReal_zero_eq_withDensity`,
  `integral_abs_semicircleReal`, `integral_sq_semicircleReal`: Wigner semicircle density, exact
  first absolute moment `(8 / (3 * π)) * σ₂`, and second moment `σ₂^2`.
- `integral_sq_spectralMeasure_smul`, `integral_sq_spectralMeasure_wignerMatrix_of_const_normSq`,
  `tendsto_integral_sq_spectralMeasure_wignerMatrix`, `erratum_appB_wigner_scaling_discrepancy`,
  `erratum_appB_wigner_scaling_witness`: second spectral moment of rescaled Hermitian matrices and
  `TauCeti.Probability.wignerMatrix`, resolving the Appendix B line 700 `X_N / N` vs `X_N / √N`
  scaling discrepancy.
- `erBinaryVar`, `erUniformRealVar`, `erUniformRealVar_eq`, `thinnedUniformMeasure`,
  `variance_thinnedUniformMeasure`, `erratum_eqB3_counterexample`,
  `erUniformRealVar_zero_four_thirds`: exact edge-weight variances for binary and uniformly
  real-weighted Erdős–Rényi networks, probability-space realization of the thinned uniform law,
  and counterexample to the compiled Eq. (B3) typo.
- `variance_mul_of_indepFun`, `complexVariance`, `integral_sqrt_unitInterval`,
  `integral_id_unitInterval`, `mean_cos_quarter_period`, `mean_sin_quarter_period`,
  `mean_cos_sq_quarter_period`, `mean_sin_sq_quarter_period`,
  `complexVariance_polar_of_indepFun`, `complexPolarERMeasure`,
  `complexVariance_complexPolarERMeasure`, `erComplexVar`, `erVariance_ordering_unitInterval`:
  product and complex variance identities, quarter-period and unit-interval moment integrals,
  explicit polar probability-space realization `complexPolarERMeasure`, exact complex-weighted
  Erdős–Rényi variance `p / 2 - 32 * p^2 / (9 * π^2)`, and strict comparison
  `0 < σ_{2,ℂ}^2 < σ_{2,[0,4/3)}^2` for `p ∈ (0, 1]`.

## Source correspondence

- `cplx-weights.tex`, Section V (,
  Eqs. (23)–(24), lines 476–512), Appendix B (, Eqs. (B1)–(B5),
  lines 692–747), and Appendix C (, Eqs. (C1)–(C2), lines 750–768).

## Formalization Notes

- Appendix B (`cplx-weights.tex`, line 700): states that the eigenvalue distribution of `X_N / N`
  converges to the Wigner semicircle distribution `φ` of variance `σ₂^2` (Eq. (B1)); the classical
  Wigner normalization yielding variance `σ₂^2` in the limit is `X_N / √N` (matching the `N^{3/2}`
  energy scaling in Eqs. (24), (B4), (B5)), whereas `X_N / N` gives vanishing second spectral moment
  as `N → ∞`. See `erratum_appB_wigner_scaling_discrepancy` and
  `erratum_appB_wigner_scaling_witness`.
- Appendix B, Eq. (B3) (`cplx-weights.tex`, line 727; with Eq. (B2) at line 714): the compiled
  expression `(1 / 12) * p * (4 * (a^2 + a * b + b^2) - 3 * (a - b)^2 * p)` has
  `3 * (a - b)^2 * p` instead of `3 * (a + b)^2 * p`, differing from the exact variance of a
  Bernoulli(`p`)-thinned `Uniform[a, b)` weight by `-a * b * p^2`. See
  `erUniformRealVar_ne_compiled_eqB3` and `erratum_eqB3_counterexample`.
-/

namespace Papers.arxiv_2212_06257

open MeasureTheory
open scoped BigOperators ComplexConjugate Matrix NNReal ENNReal ProbabilityTheory

public section

section BasicGraphEnergy

variable {V : Type*}

/-- Graph energy `E(G) = ∑ i, |λ_i|` is non-negative for every Hermitian weight matrix. -/
theorem graphEnergy_nonneg [Fintype V] [DecidableEq V]
    {W : Matrix V V ℂ} (hW : W.IsHermitian) :
    0 ≤ graphEnergy hW := by
  rw [graphEnergy_def]
  exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _

/-- The zero weight matrix has zero graph energy. -/
theorem graphEnergy_zero [Fintype V] [DecidableEq V] :
    graphEnergy (Matrix.isHermitian_zero : (0 : Matrix V V ℂ).IsHermitian) = 0 := by
  rw [graphEnergy_def]
  have heig : (Matrix.isHermitian_zero : (0 : Matrix V V ℂ).IsHermitian).eigenvalues = 0 :=
    (Matrix.isHermitian_zero : (0 : Matrix V V ℂ).IsHermitian).eigenvalues_eq_zero_iff.mpr rfl
  simp [heig]

/-- A Hermitian weight matrix has zero graph energy if and only if it is the zero matrix. -/
theorem graphEnergy_eq_zero_iff [Fintype V] [DecidableEq V]
    {W : Matrix V V ℂ} (hW : W.IsHermitian) :
    graphEnergy hW = 0 ↔ W = 0 := by
  rw [graphEnergy_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, abs_eq_zero]
  rw [← funext_iff]
  exact hW.eigenvalues_eq_zero_iff

end BasicGraphEnergy

section CompleteGraphEnergy

/-- Adjacency matrix `A = u uᵀ - I_N` of the complete graph `K_N` (`0` on the diagonal, `1`
off-diagonal). -/
def completeAdjMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j ↦ if i = j then 0 else 1

theorem completeAdjMatrix_def (N : ℕ) :
    completeAdjMatrix N = fun i j ↦ if i = j then 0 else 1 := by
  unfold completeAdjMatrix; rfl

@[simp]
theorem completeAdjMatrix_apply (N : ℕ) (i j : Fin N) :
    completeAdjMatrix N i j = if i = j then 0 else 1 := by
  unfold completeAdjMatrix; rfl

/-- Matrix decomposition `A = u uᵀ - I_N` for the complete graph `K_N`. -/
theorem completeAdjMatrix_eq_vecMulVec_sub_one (N : ℕ) :
    completeAdjMatrix N =
      Matrix.vecMulVec (fun _ : Fin N ↦ (1 : ℂ)) (fun _ : Fin N ↦ (1 : ℂ)) - 1 := by
  ext i j
  simp only [completeAdjMatrix_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
    mul_one, Matrix.one_apply]
  split_ifs <;> ring

/-- The complete graph adjacency matrix is Hermitian. -/
theorem completeAdjMatrix_isHermitian (N : ℕ) :
    (completeAdjMatrix N).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, completeAdjMatrix_apply, eq_comm]
  split_ifs <;> simp

/-- Action of `completeAdjMatrix N` on a vector `v`: `(A v)_i = (∑ j, v_j) - v_i`. -/
theorem completeAdjMatrix_mulVec (N : ℕ) (v : Fin N → ℂ) (i : Fin N) :
    (completeAdjMatrix N *ᵥ v) i = (∑ j : Fin N, v j) - v i := by
  simp only [Matrix.mulVec, dotProduct, completeAdjMatrix_apply]
  have hterm : ∀ j : Fin N, (if i = j then (0 : ℂ) else 1) * v j =
      v j - if i = j then v j else 0 := fun j ↦ by split_ifs <;> ring
  simp [hterm, Finset.sum_sub_distrib]

/-- The all-ones vector `u = (1, ..., 1)` is an eigenvector of `completeAdjMatrix N` with
eigenvalue `N - 1`. -/
theorem completeAdjMatrix_mulVec_ones (N : ℕ) :
    completeAdjMatrix N *ᵥ (fun _ : Fin N ↦ (1 : ℂ)) =
      ((N : ℂ) - 1) • (fun _ : Fin N ↦ (1 : ℂ)) := by
  ext i
  rw [completeAdjMatrix_mulVec]
  simp [Pi.smul_apply, smul_eq_mul]

/-- Every vector `v` orthogonal to the all-ones vector (`∑ j, v_j = 0`) is an eigenvector of
`completeAdjMatrix N` with eigenvalue `-1`. -/
theorem completeAdjMatrix_mulVec_of_sum_eq_zero (N : ℕ) {v : Fin N → ℂ}
    (hv : ∑ j : Fin N, v j = 0) :
    completeAdjMatrix N *ᵥ v = (-1 : ℂ) • v := by
  ext i
  rw [completeAdjMatrix_mulVec, hv]
  simp [Pi.smul_apply, smul_eq_mul]

/-- Characterization of the `(N - 1)`-eigenspace of `completeAdjMatrix N` for `2 ≤ N`: it is
1-dimensional and spanned by the all-ones vector `u`. -/
theorem completeAdjMatrix_eigenspace_top_iff {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℂ) :
    completeAdjMatrix N *ᵥ v = (((N : ℝ) - 1 : ℝ) : ℂ) • v ↔
      ∃ c : ℂ, v = c • (fun _ : Fin N ↦ (1 : ℂ)) := by
  constructor
  · intro hv
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨(∑ j : Fin N, v j) / (N : ℂ), ?_⟩
    ext i
    have hi := congr_fun hv i
    rw [completeAdjMatrix_mulVec, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one] at hi
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    have hNi : (N : ℂ) * v i = ∑ j : Fin N, v j := by linear_combination -hi
    calc
      v i = ((N : ℂ) * v i) / (N : ℂ) := by rw [mul_div_cancel_left₀ _ hN0]
      _ = (∑ j : Fin N, v j) / (N : ℂ) := by rw [hNi]
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, completeAdjMatrix_mulVec_ones, smul_comm]
    simp

/-- Characterization of the `(-1)`-eigenspace of `completeAdjMatrix N`: it consists precisely of
vectors orthogonal to the all-ones vector (`∑ j, v_j = 0`). -/
theorem completeAdjMatrix_eigenspace_neg_one_iff (N : ℕ) (v : Fin N → ℂ) :
    completeAdjMatrix N *ᵥ v = (-1 : ℂ) • v ↔ ∑ j : Fin N, v j = 0 := by
  constructor
  · intro hv
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hi := congr_fun hv ⟨0, Nat.pos_of_ne_zero hN⟩
      rw [completeAdjMatrix_mulVec, Pi.smul_apply, smul_eq_mul] at hi
      linear_combination hi
  · exact completeAdjMatrix_mulVec_of_sum_eq_zero N

/-- Every real eigenvalue `μ` of `completeAdjMatrix N` is either `(N : ℝ) - 1` (with eigenvector
proportional to the all-ones vector) or `-1` (with eigenvector orthogonal to the all-ones
vector). -/
theorem completeAdjMatrix_eigenvector_cases (N : ℕ) {μ : ℝ} {v : Fin N → ℂ}
    (hv : v ≠ 0) (heig : completeAdjMatrix N *ᵥ v = (μ : ℂ) • v) :
    (μ = (N : ℝ) - 1 ∧ ∃ c : ℂ, v = c • (fun _ : Fin N ↦ (1 : ℂ))) ∨
      (μ = -1 ∧ ∑ j : Fin N, v j = 0) := by
  by_cases hsum : ∑ j : Fin N, v j = 0
  · right
    refine ⟨?_, hsum⟩
    have hcomp := completeAdjMatrix_mulVec_of_sum_eq_zero N hsum
    rw [heig] at hcomp
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hci := congr_fun hcomp i
    simp only [Pi.smul_apply, smul_eq_mul] at hci
    exact_mod_cast (mul_right_cancel₀ hi (hci.trans (by ring)) : (μ : ℂ) = -1)
  · left
    have hμ1 : (μ : ℂ) + 1 ≠ 0 := by
      intro h0
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      have hci := congr_fun heig i
      rw [completeAdjMatrix_mulVec, Pi.smul_apply, smul_eq_mul] at hci
      apply hsum
      linear_combination hci + h0 * v i
    have hv_prop : v = ((∑ j : Fin N, v j) / ((μ : ℂ) + 1)) • (fun _ : Fin N ↦ (1 : ℂ)) := by
      ext i
      have hci := congr_fun heig i
      rw [completeAdjMatrix_mulVec, Pi.smul_apply, smul_eq_mul] at hci
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      have hmul : ((μ : ℂ) + 1) * v i = ∑ j : Fin N, v j := by linear_combination -hci
      rw [eq_div_iff hμ1]
      linear_combination hmul
    refine ⟨?_, (∑ j : Fin N, v j) / ((μ : ℂ) + 1), hv_prop⟩
    have hsum_eq : ∑ j : Fin N, v j = (N : ℂ) * ((∑ j : Fin N, v j) / ((μ : ℂ) + 1)) := by
      conv_lhs => rw [hv_prop]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hmul' : (∑ j : Fin N, v j) * ((μ : ℂ) + 1) = (∑ j : Fin N, v j) * (N : ℂ) := by
      calc
        (∑ j : Fin N, v j) * ((μ : ℂ) + 1)
          = ((N : ℂ) * ((∑ j : Fin N, v j) / ((μ : ℂ) + 1))) * ((μ : ℂ) + 1) := by
              rw [← hsum_eq]
        _ = (∑ j : Fin N, v j) * (N : ℂ) := by
              rw [mul_assoc, div_mul_cancel₀ _ hμ1, mul_comm]
    have hμ_real : μ + 1 = (N : ℝ) := by exact_mod_cast mul_left_cancel₀ hsum hmul'
    linarith

/-- Appendix C, Eq. (C2): the graph energy of the complete graph `K_N` (`1 ≤ N`) is
`E(K_N) = ∑_{i=1}^N |λ_i| = 2(N - 1)`. -/
theorem graphEnergy_completeAdjMatrix {N : ℕ} (hN : 1 ≤ N) :
    graphEnergy (completeAdjMatrix_isHermitian N) = 2 * ((N : ℝ) - 1) := by
  let hA := completeAdjMatrix_isHermitian N
  let s : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ hA.eigenvalues k = (N : ℝ) - 1
  have hbasis_ne : ∀ k : Fin N, (⇑(hA.eigenvectorBasis k) : Fin N → ℂ) ≠ 0 := by
    intro k h0
    have hnorm := hA.eigenvectorBasis.orthonormal.1 k
    have hb0 : hA.eigenvectorBasis k = 0 := by ext j; exact congr_fun h0 j
    rw [hb0, norm_zero] at hnorm
    norm_num at hnorm
  have hcases : ∀ k : Fin N,
      (hA.eigenvalues k = (N : ℝ) - 1 ∧
        ∃ c : ℂ, ⇑(hA.eigenvectorBasis k) = c • (fun _ : Fin N ↦ (1 : ℂ))) ∨
      (hA.eigenvalues k = -1 ∧ ∑ j : Fin N, ⇑(hA.eigenvectorBasis k) j = 0) :=
    fun k ↦ completeAdjMatrix_eigenvector_cases N (hbasis_ne k) (hA.mulVec_eigenvectorBasis k)
  have hnot_s : ∀ k ∈ Finset.univ \ s, hA.eigenvalues k = -1 := by
    intro k hk
    have hne : hA.eigenvalues k ≠ (N : ℝ) - 1 := by simpa [s] using hk
    rcases hcases k with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact absurd heq hne
    · exact heq
  have hs_le : s.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k₁ hk₁ k₂ hk₂
    by_contra hne
    have h1 : hA.eigenvalues k₁ = (N : ℝ) - 1 := by simpa [s] using hk₁
    have h2 : hA.eigenvalues k₂ = (N : ℝ) - 1 := by simpa [s] using hk₂
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    obtain ⟨c₁, hc₁⟩ : ∃ c : ℂ, ⇑(hA.eigenvectorBasis k₁) = c • (fun _ : Fin N ↦ (1 : ℂ)) := by
      rcases hcases k₁ with ⟨_, h⟩ | ⟨heq, _⟩
      · exact h
      · linarith
    obtain ⟨c₂, hc₂⟩ : ∃ c : ℂ, ⇑(hA.eigenvectorBasis k₂) = c • (fun _ : Fin N ↦ (1 : ℂ)) := by
      rcases hcases k₂ with ⟨_, h⟩ | ⟨heq, _⟩
      · exact h
      · linarith
    have hc₁_ne : c₁ ≠ 0 := fun hc0 ↦ hbasis_ne k₁ (by simp [hc₁, hc0])
    have hc₂_ne : c₂ ≠ 0 := fun hc0 ↦ hbasis_ne k₂ (by simp [hc₂, hc0])
    have horth := hA.eigenvectorBasis.orthonormal.2 hne
    dsimp only at horth
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [dotProduct, hc₁, hc₂, hN0, hc₁_ne, hc₂_ne] at horth
  have hs_ne_zero : s.card ≠ 0 := by
    intro hs0
    have hs_empty : s = ∅ := Finset.card_eq_zero.mp hs0
    have hall : ∀ k : Fin N, hA.eigenvalues k = -1 := fun k ↦ hnot_s k (by simp [hs_empty])
    have htr := hA.trace_eq_sum_eigenvalues
    have htr0 : (completeAdjMatrix N).trace = 0 := by
      dsimp [Matrix.trace, Matrix.diag]
      simp [completeAdjMatrix_apply]
    rw [htr0] at htr
    simp_rw [hall] at htr
    simp at htr
    omega
  have hs_card : s.card = 1 := by omega
  have hN_sub_nonneg : 0 ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [graphEnergy_def, ← Finset.sum_sdiff (Finset.subset_univ s)]
  have hsum_s : ∑ k ∈ s, |hA.eigenvalues k| = (N : ℝ) - 1 := by
    have hcongr : ∑ k ∈ s, |hA.eigenvalues k| = ∑ _k ∈ s, ((N : ℝ) - 1) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [(by simpa [s] using hk : hA.eigenvalues k = (N : ℝ) - 1), abs_of_nonneg hN_sub_nonneg]
    rw [hcongr, Finset.sum_const, hs_card, one_nsmul]
  have hsum_sdiff : ∑ k ∈ Finset.univ \ s, |hA.eigenvalues k| = (N : ℝ) - 1 := by
    have hcongr : ∑ k ∈ Finset.univ \ s, |hA.eigenvalues k| =
        ∑ _k ∈ Finset.univ \ s, (1 : ℝ) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hnot_s k hk]; norm_num
    rw [hcongr, Finset.sum_const, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, hs_card, nsmul_eq_mul, mul_one, Nat.cast_sub hN,
      Nat.cast_one]
  linarith

/-- The real adjacency matrix of a simple graph, cast entrywise to `ℂ`, is Hermitian. -/
theorem isHermitian_adjMatrix_complex {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.adjMatrix ℝ).map Complex.ofReal).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
    Complex.conj_ofReal, SimpleGraph.adjMatrix_apply, G.adj_comm]

/-- For every finite simple graph `G`, `SimpleGraph.energy G` from
`PaperLib.Combinatorics.SimpleGraph.Energy` agrees with `graphEnergy` applied to the
complex-valued adjacency matrix. -/
theorem energy_eq_graphEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy = graphEnergy (isHermitian_adjMatrix_complex G) := by
  let hR := G.isHermitian_adjMatrix_real
  let hC := isHermitian_adjMatrix_complex G
  have hchar : ((G.adjMatrix ℝ).map Complex.ofReal).charpoly =
      (G.adjMatrix ℝ).charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map (G.adjMatrix ℝ) Complex.ofRealHom
  have hcharC : ((G.adjMatrix ℝ).map Complex.ofReal).charpoly =
      ∏ i : V, (Polynomial.X - Polynomial.C (hC.eigenvalues i : ℂ)) := by
    simpa [RCLike.ofReal_eq_complex_ofReal] using hC.charpoly_eq
  have hcharR : (G.adjMatrix ℝ).charpoly =
      ∏ i : V, (Polynomial.X - Polynomial.C (hR.eigenvalues i)) := by
    simpa [RCLike.ofReal_real_eq_id] using hR.charpoly_eq
  have hprod :
      ∏ i : V, (Polynomial.X - Polynomial.C (hC.eigenvalues i : ℂ)) =
        ∏ i : V, (Polynomial.X - Polynomial.C (hR.eigenvalues i : ℂ)) := by
    rw [← hcharC, hchar, hcharR, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hroots :
      (Finset.univ.val.map hC.eigenvalues).map Complex.ofReal =
        (Finset.univ.val.map hR.eigenvalues).map Complex.ofReal := by
    have hr := congrArg Polynomial.roots hprod
    rw [Polynomial.roots_prod_X_sub_C_map, Polynomial.roots_prod_X_sub_C_map] at hr
    simpa [Multiset.map_map, Function.comp_def] using hr
  have hmult : Finset.univ.val.map hC.eigenvalues = Finset.univ.val.map hR.eigenvalues :=
    Multiset.map_injective Complex.ofReal_injective hroots
  have hsum : ∑ i : V, |hC.eigenvalues i| = ∑ i : V, |hR.eigenvalues i| := by
    have hs := congrArg (fun m : Multiset ℝ ↦ (m.map abs).sum) hmult
    simpa [Multiset.map_map, Function.comp_def] using hs
  rw [SimpleGraph.energy_def]
  have henergy :
      ∑ i : Fin (Fintype.card V), |G.adjEigenvalues i| = ∑ i : V, |hR.eigenvalues i| := by
    refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) _ _
      fun i ↦ ?_
    rw [SimpleGraph.adjEigenvalues_def, hR.eigenvalues_apply_equivOfCardEq]
  rw [henergy, ← hsum, graphEnergy_def]

/-- The real adjacency matrix of the complete graph `⊤ : SimpleGraph (Fin N)`, cast entrywise to
`ℂ`, equals `completeAdjMatrix N`. -/
theorem simpleGraph_adjMatrix_top_eq_completeAdjMatrix (N : ℕ) :
    ((⊤ : SimpleGraph (Fin N)).adjMatrix ℝ).map Complex.ofReal = completeAdjMatrix N := by
  ext i j
  simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj,
    completeAdjMatrix_apply]
  by_cases hij : i = j <;> simp [hij]

private lemma graphEnergy_congr_matrix {V : Type*} [Fintype V] [DecidableEq V]
    {W₁ W₂ : Matrix V V ℂ} (hW : W₁ = W₂) (h1 : W₁.IsHermitian) (h2 : W₂.IsHermitian) :
    graphEnergy h1 = graphEnergy h2 := by
  subst hW; rfl

/-- Equivalence between `(⊤ : SimpleGraph (Fin N)).energy` and `graphEnergy` of
`completeAdjMatrix N`. -/
theorem energy_top_eq_graphEnergy_completeAdjMatrix (N : ℕ) :
    (⊤ : SimpleGraph (Fin N)).energy = graphEnergy (completeAdjMatrix_isHermitian N) := by
  rw [energy_eq_graphEnergy (⊤ : SimpleGraph (Fin N))]
  refine graphEnergy_congr_matrix (simpleGraph_adjMatrix_top_eq_completeAdjMatrix N)
    (isHermitian_adjMatrix_complex (⊤ : SimpleGraph (Fin N))) (completeAdjMatrix_isHermitian N)

/-- Appendix C, Eq. (C2) via `PaperLib.Combinatorics.SimpleGraph.Energy`: for `1 ≤ N`, the
graph energy of `(⊤ : SimpleGraph (Fin N))` equals `2 * (N - 1)`. -/
theorem energy_top_eq_two_mul_sub_one {N : ℕ} (hN : 1 ≤ N) :
    (⊤ : SimpleGraph (Fin N)).energy = 2 * ((N : ℝ) - 1) := by
  rw [energy_top_eq_graphEnergy_completeAdjMatrix, graphEnergy_completeAdjMatrix hN]

end CompleteGraphEnergy

section WignerSemicircleMoment

/-- Wigner semicircle probability density `φ(x) = (2 π σ₂^2)⁻¹ √(4 σ₂^2 - x^2) 1_{|x| < 2 σ₂}`
(Appendix B, Eq. (B1)). -/
noncomputable def wignerSemicircleDensity (σ₂ x : ℝ) : ℝ :=
  if |x| < 2 * σ₂ then
    (1 / (2 * Real.pi * σ₂ ^ 2)) * Real.sqrt (4 * σ₂ ^ 2 - x ^ 2)
  else 0

theorem wignerSemicircleDensity_def (σ₂ x : ℝ) :
    wignerSemicircleDensity σ₂ x =
      if |x| < 2 * σ₂ then
        (1 / (2 * Real.pi * σ₂ ^ 2)) * Real.sqrt (4 * σ₂ ^ 2 - x ^ 2)
      else 0 := by
  unfold wignerSemicircleDensity; rfl

/-- For `|x| < 2 * σ₂` (which entails `0 < σ₂`), `wignerSemicircleDensity σ₂ x` equals
`(1 / (2 * π * σ₂^2)) * √(4 * σ₂^2 - x^2)`. -/
theorem wignerSemicircleDensity_eq {σ₂ x : ℝ} (hx : |x| < 2 * σ₂) :
    wignerSemicircleDensity σ₂ x =
      (1 / (2 * Real.pi * σ₂ ^ 2)) * Real.sqrt (4 * σ₂ ^ 2 - x ^ 2) := by
  rw [wignerSemicircleDensity_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Outside `(-2 * σ₂, 2 * σ₂)` (i.e., for `2 * σ₂ ≤ |x|`), `wignerSemicircleDensity σ₂ x`
vanishes. -/
theorem wignerSemicircleDensity_eq_zero_of_le_abs {σ₂ x : ℝ} (hx : 2 * σ₂ ≤ |x|) :
    wignerSemicircleDensity σ₂ x = 0 := by
  rw [wignerSemicircleDensity_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_gt

/-- Characterization of `TauCeti.Probability.semicircleReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩` (`0 < σ₂`)
as Lebesgue measure with density `wignerSemicircleDensity σ₂` (Appendix B, Eq. (B1)). -/
theorem semicircleReal_zero_eq_withDensity {σ₂ : ℝ} (hσ : 0 < σ₂) :
    TauCeti.Probability.semicircleReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (wignerSemicircleDensity σ₂ x)) := by
  let v : ℝ≥0 := ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  have hv : 0 < v := Subtype.mk_lt_mk.mpr (sq_pos_of_pos hσ)
  have hv_coe : (v : ℝ) = σ₂ ^ 2 := rfl
  change TauCeti.Probability.semicircleReal 0 v = _
  rw [TauCeti.Probability.semicircleReal_eq_withDensity 0 hv]
  congr 1 with x
  by_cases hlt : |x| < 2 * σ₂
  · rw [wignerSemicircleDensity_eq hlt, hv_coe, sub_zero, one_div]
  · have hx_le : 2 * σ₂ ≤ |x| := not_lt.mp hlt
    have hnonpos : 4 * (v : ℝ) - (x - 0) ^ 2 ≤ 0 := by
      have hsq : (2 * σ₂) ^ 2 ≤ |x| ^ 2 := by nlinarith [hσ, abs_nonneg x]
      rw [sq_abs] at hsq
      rw [hv_coe, sub_zero]
      linarith
    rw [wignerSemicircleDensity_eq_zero_of_le_abs hx_le, Real.sqrt_eq_zero_of_nonpos hnonpos,
      mul_zero]

private lemma integral_mul_sqrt_one_sub_sq :
    ∫ x in (0 : ℝ)..1, x * Real.sqrt (1 - x ^ 2) = 1 / 3 := by
  let F : ℝ → ℝ := fun x ↦ -(1 / 3 : ℝ) * (1 - x ^ 2) ^ ((3 : ℝ) / 2)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (x * Real.sqrt (1 - x ^ 2)) x := by
    intro x hx
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).const_sub (1 : ℝ))
    have h2 := HasDerivAt.rpow_const h1 (Or.inl hpos.ne') (p := (3 : ℝ) / 2)
    have h3 := h2.const_mul (-(1 / 3 : ℝ))
    have hexp : ((3 : ℝ) / 2) - 1 = (1 : ℝ) / 2 := by norm_num
    rw [hexp, ← Real.sqrt_eq_rpow] at h3
    convert h3 using 1
    ring
  have hcont : ContinuousOn F (Set.Icc 0 1) :=
    (continuous_const.mul ((continuous_const.sub (continuous_pow 2)).rpow_const
      fun _ ↦ Or.inr (by norm_num))).continuousOn
  have hint : IntervalIntegrable (fun x : ℝ ↦ x * Real.sqrt (1 - x ^ 2)) volume 0 1 :=
    (continuous_id.mul (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_pow 2)))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := (0 : ℝ)) (b := (1 : ℝ))
    (by norm_num) hcont hderiv hint]
  dsimp [F]; norm_num

/-- First absolute moment of the standard Wigner semicircle law on `[-1, 1]`:
`∫ x, |x| ∂semicircleMeasure = 4 / (3 * π)`. -/
theorem integral_abs_semicircleMeasure :
    ∫ x, |x| ∂TauCeti.Probability.semicircleMeasure = 4 / (3 * Real.pi) := by
  rw [TauCeti.Probability.integral_semicircleMeasure_eq_intervalIntegral]
  simp_rw [smul_eq_mul]
  have hcont : Continuous fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) * |x| :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).mul continuous_abs
  have hsplit :
      ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) * |x| =
        (∫ x in (-1 : ℝ)..0, Real.sqrt (1 - x ^ 2) * |x|) +
          (∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) * |x|) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)).symm
  have hpos_part :
      ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) * |x| =
        ∫ x in (0 : ℝ)..1, x * Real.sqrt (1 - x ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    rw [abs_of_nonneg hx.1, mul_comm]
  have hneg_part :
      ∫ x in (-1 : ℝ)..0, Real.sqrt (1 - x ^ 2) * |x| =
        ∫ x in (0 : ℝ)..1, x * Real.sqrt (1 - x ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) * |x|) (a := (-1 : ℝ)) (b := 0)
    simp only [neg_zero, neg_neg, even_two.neg_pow, abs_neg] at hcomp
    rw [hcomp, hpos_part]
  rw [hsplit, hneg_part, hpos_part, integral_mul_sqrt_one_sub_sq]
  ring

/-- Appendix B, Eq. (B1), and Eqs. (24), (B4), (B5): first absolute moment of the centered Wigner
semicircle distribution with variance `σ₂^2` (`0 ≤ σ₂`):
`∫ x, |x| ∂(semicircleReal 0 ⟨σ₂^2, sq_nonneg σ₂⟩) = (8 / (3 * π)) * σ₂`. -/
theorem integral_abs_semicircleReal {σ₂ : ℝ} (hσ : 0 ≤ σ₂) :
    ∫ x, |x| ∂(TauCeti.Probability.semicircleReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) =
      (8 / (3 * Real.pi)) * σ₂ := by
  let v : ℝ≥0 := ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  change ∫ x, |x| ∂(TauCeti.Probability.semicircleReal 0 v) = _
  rw [TauCeti.Probability.semicircleReal_def]
  have hsqrt : Real.sqrt (v : ℝ) = σ₂ := Real.sqrt_sq hσ
  have hmap :
      ∫ y, |y| ∂(TauCeti.Probability.semicircleMeasure.map
        (fun x : ℝ ↦ 0 + 2 * Real.sqrt (v : ℝ) * x)) =
        ∫ x, |2 * σ₂ * x| ∂TauCeti.Probability.semicircleMeasure := by
    rw [integral_map]
    · simp [hsqrt]
    · exact (measurable_const.add (measurable_const.mul measurable_id)).aemeasurable
    · exact continuous_abs.stronglyMeasurable.aestronglyMeasurable
  rw [hmap]
  have habs : ∀ x : ℝ, |2 * σ₂ * x| = (2 * σ₂) * |x| := fun x ↦ by
    rw [abs_mul, abs_of_nonneg (by linarith)]
  simp_rw [habs, integral_const_mul, integral_abs_semicircleMeasure]
  ring

/-- Normalized semicircle energy prefactor `(8 / (3 * π)) * √v` as a function of the off-diagonal
edge-weight variance `v = σ₂^2`. -/
noncomputable def erNormalizedEnergyFactor (v : ℝ) : ℝ :=
  (8 / (3 * Real.pi)) * Real.sqrt v

theorem erNormalizedEnergyFactor_def (v : ℝ) :
    erNormalizedEnergyFactor v = (8 / (3 * Real.pi)) * Real.sqrt v := by
  unfold erNormalizedEnergyFactor; rfl

theorem erNormalizedEnergyFactor_sq {σ₂ : ℝ} (hσ : 0 ≤ σ₂) :
    erNormalizedEnergyFactor (σ₂ ^ 2) = (8 / (3 * Real.pi)) * σ₂ := by
  rw [erNormalizedEnergyFactor_def, Real.sqrt_sq hσ]

/-- Second moment of the centered Wigner semicircle distribution with variance `σ₂^2` (Appendix B,
Eq. (B1)): `∫ x, x ^ 2 ∂(semicircleReal 0 ⟨σ₂^2, sq_nonneg σ₂⟩) = σ₂ ^ 2`. -/
theorem integral_sq_semicircleReal (σ₂ : ℝ) :
    ∫ x, x ^ 2 ∂(TauCeti.Probability.semicircleReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) = σ₂ ^ 2 := by
  let v : ℝ≥0 := ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  change ∫ x, x ^ 2 ∂(TauCeti.Probability.semicircleReal 0 v) = (v : ℝ)
  have hmem : MemLp (id : ℝ → ℝ) 2 (TauCeti.Probability.semicircleReal 0 v) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (TauCeti.Probability.integrable_pow_semicircleReal 0 v 2)
  have hvar := ProbabilityTheory.variance_eq_sub hmem
  rw [TauCeti.Probability.variance_id_semicircleReal] at hvar
  have hid : ∫ x, id x ∂TauCeti.Probability.semicircleReal 0 v = 0 :=
    TauCeti.Probability.integral_id_semicircleReal 0 v
  have hid2 :
      ∫ x, (id ^ 2) x ∂TauCeti.Probability.semicircleReal 0 v =
        ∫ x, x ^ 2 ∂TauCeti.Probability.semicircleReal 0 v := rfl
  rw [hid, hid2] at hvar
  have hv_coe : (v : ℝ) = σ₂ ^ 2 := rfl
  rw [hv_coe] at hvar
  linarith

end WignerSemicircleMoment

section WignerScalingDiscrepancy

/-- Real scalar multiples of Hermitian complex matrices remain Hermitian. -/
theorem isHermitian_ofReal_smul {V : Type*} {X : Matrix V V ℂ} (hX : X.IsHermitian) (c : ℝ) :
    ((c : ℂ) • X).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  have hij := congrFun (congrFun hX.eq i) j
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at hij
  rw [hij]

/-- Second moment of the empirical spectral measure of `(c : ℂ) • X` for a Hermitian matrix `X`:
`∫ x, x ^ 2 dμ = (c ^ 2 / N) ∑_{i, j} |X_{ij}|^2`. -/
theorem integral_sq_spectralMeasure_smul {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {X : Matrix V V ℂ} (hX : X.IsHermitian) (c : ℝ)
    (hXc : ((c : ℂ) • X).IsHermitian := isHermitian_ofReal_smul hX c) :
    ∫ x, x ^ 2 ∂(((c : ℂ) • X).spectralMeasure hXc : Measure ℝ) =
      (c ^ 2 / (Fintype.card V : ℝ)) * ∑ i : V, ∑ j : V, Complex.normSq (X i j) := by
  rw [Matrix.integral_pow_spectralMeasure ((c : ℂ) • X) hXc 2, RCLike.re_to_complex]
  have hpow : ((c : ℂ) • X) ^ 2 = ((c : ℂ) ^ 2) • (X ^ 2) := by
    rw [sq, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← sq]
  have htr : (((c : ℂ) • X) ^ 2).trace = (c : ℂ) ^ 2 * (X ^ 2).trace := by
    rw [hpow, Matrix.trace_smul, smul_eq_mul]
  have htr_re : (((c : ℂ) • X) ^ 2).trace.re = c ^ 2 * (X ^ 2).trace.re := by
    rw [htr, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hXsq : (X ^ 2).trace.re = ∑ i : V, ∑ j : V, Complex.normSq (X i j) := by
    rw [sq, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : X j i = starRingEnd ℂ (X i j) := by
      have h := congrFun (congrFun hX.eq j) i
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using h.symm
    rw [hji, Complex.mul_conj, Complex.ofReal_re]
  rw [htr_re, hXsq]
  ring

/-- Unnormalized `n × n` Hermitian Wigner matrix `X_n` built from upper-triangular entries `ξ`
and real diagonal entries `η` (Appendix B, lines 692–698). -/
def unnormalizedWignerMatrix {Ω : Type*} (ξ : TauCeti.Probability.StrictUpper → Ω → ℂ)
    (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if h : i.val < j.val then ξ ⟨(i.val, j.val), h⟩ ω
    else if h' : j.val < i.val then star (ξ ⟨(j.val, i.val), h'⟩ ω)
    else (η i.val ω : ℂ)

theorem unnormalizedWignerMatrix_def {Ω : Type*}
    (ξ : TauCeti.Probability.StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    unnormalizedWignerMatrix ξ η n ω =
      Matrix.of fun i j ↦
        if h : i.val < j.val then ξ ⟨(i.val, j.val), h⟩ ω
        else if h' : j.val < i.val then star (ξ ⟨(j.val, i.val), h'⟩ ω)
        else (η i.val ω : ℂ) := by
  unfold unnormalizedWignerMatrix; rfl

@[simp]
theorem unnormalizedWignerMatrix_apply {Ω : Type*}
    (ξ : TauCeti.Probability.StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (i j : Fin n) :
    unnormalizedWignerMatrix ξ η n ω i j =
      if h : i.val < j.val then ξ ⟨(i.val, j.val), h⟩ ω
      else if h' : j.val < i.val then star (ξ ⟨(j.val, i.val), h'⟩ ω)
      else (η i.val ω : ℂ) := by
  simp [unnormalizedWignerMatrix]

/-- Every realization of `unnormalizedWignerMatrix` is Hermitian. -/
theorem isHermitian_unnormalizedWignerMatrix {Ω : Type*}
    (ξ : TauCeti.Probability.StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (unnormalizedWignerMatrix ξ η n ω).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, unnormalizedWignerMatrix_apply, Complex.star_def]
  rcases lt_trichotomy i.val j.val with h | h | h
  · simp [h, h.not_gt]
  · simp [Fin.ext h]
  · simp [h, h.not_gt]

/-- `TauCeti.Probability.wignerMatrix` equals `(Real.sqrt n)⁻¹ • unnormalizedWignerMatrix`. -/
theorem wignerMatrix_eq_inv_sqrt_smul_unnormalized {Ω : Type*}
    (ξ : TauCeti.Probability.StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    TauCeti.Probability.wignerMatrix ξ η n ω =
      (((Real.sqrt n)⁻¹ : ℝ) : ℂ) • unnormalizedWignerMatrix ξ η n ω := by
  ext i j
  simp [TauCeti.Probability.wignerMatrix_apply, unnormalizedWignerMatrix_apply, Matrix.smul_apply]

private lemma sum_normSq_unnormalizedWignerMatrix {Ω : Type*}
    (ξ : TauCeti.Probability.StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n)
    (ω : Ω) (σ₂ : ℝ) (hη : ∀ i : ℕ, η i ω = 0)
    (hξ : ∀ p : TauCeti.Probability.StrictUpper, Complex.normSq (ξ p ω) = σ₂ ^ 2) :
    ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (unnormalizedWignerMatrix ξ η n ω i j) =
      (n : ℝ) * ((n : ℝ) - 1) * σ₂ ^ 2 := by
  have hEntry : ∀ i j : Fin n,
      Complex.normSq (unnormalizedWignerMatrix ξ η n ω i j) =
        if i = j then 0 else σ₂ ^ 2 := fun i j ↦ by
    rw [unnormalizedWignerMatrix_apply]
    rcases lt_trichotomy i.val j.val with h | h | h
    · have hne : i ≠ j := fun heq ↦ by subst heq; exact lt_irrefl _ h
      simp [h, hne, hξ]
    · have heq : i = j := Fin.ext h
      simp [heq, hη]
    · have hne : i ≠ j := fun heq ↦ by subst heq; exact lt_irrefl _ h
      have hnot : ¬ i.val < j.val := not_lt_of_gt h
      simp [h, hnot, hne, Complex.normSq_conj, hξ]
  have hRow : ∀ i : Fin n,
      ∑ j : Fin n, Complex.normSq (unnormalizedWignerMatrix ξ η n ω i j) =
        ((n : ℝ) - 1) * σ₂ ^ 2 := fun i ↦ by
    simp_rw [hEntry]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    have hrest :
        ∑ j ∈ Finset.univ.erase i, (if i = j then (0 : ℝ) else σ₂ ^ 2) =
          ∑ _j ∈ Finset.univ.erase i, σ₂ ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
  simp_rw [hRow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private lemma integral_sq_spectralMeasure_congr {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A B : Matrix V V ℂ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∫ x, x ^ 2 ∂(A.spectralMeasure hA : Measure ℝ) =
      ∫ x, x ^ 2 ∂(B.spectralMeasure hB : Measure ℝ) := by
  subst hAB; rfl

/-- Second moment of the empirical spectral measure of `TauCeti.Probability.wignerMatrix`
(`X_n / √n`) when diagonal entries vanish and off-diagonal entries have squared modulus `σ₂^2`:
`∫ x, x ^ 2 dμ = ((n - 1) / n) * σ₂^2`. -/
theorem integral_sq_spectralMeasure_wignerMatrix_of_const_normSq {Ω : Type*}
    (ξ : TauCeti.Probability.StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ) (n : ℕ) [NeZero n]
    (ω : Ω) (σ₂ : ℝ) (hη : ∀ i : ℕ, η i ω = 0)
    (hξ : ∀ p : TauCeti.Probability.StrictUpper, Complex.normSq (ξ p ω) = σ₂ ^ 2) :
    ∫ x, x ^ 2 ∂((TauCeti.Probability.wignerMatrix ξ η n ω).spectralMeasure
      (TauCeti.Probability.isHermitian_wignerMatrix ξ η n ω) : Measure ℝ) =
      (((n : ℝ) - 1) / (n : ℝ)) * σ₂ ^ 2 := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let hX := isHermitian_unnormalizedWignerMatrix ξ η n ω
  let hS := isHermitian_ofReal_smul hX (Real.sqrt n)⁻¹
  have hcongr := integral_sq_spectralMeasure_congr
    (wignerMatrix_eq_inv_sqrt_smul_unnormalized ξ η n ω)
    (TauCeti.Probability.isHermitian_wignerMatrix ξ η n ω) hS
  have h := integral_sq_spectralMeasure_smul hX (Real.sqrt n)⁻¹ hS
  rw [hcongr, h, sum_normSq_unnormalizedWignerMatrix ξ η hn_pos ω σ₂ hη hξ, Fintype.card_fin,
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp [hn_ne]

/-- Second moment of the empirical spectral measure under the compiled `1 / n` scaling
`n⁻¹ • X_n` (`cplx-weights.tex`, line 700): `∫ x, x ^ 2 dμ = ((n - 1) / n^2) * σ₂^2`. -/
theorem integral_sq_spectralMeasure_unnormalizedWignerMatrix_div_card {Ω : Type*}
    (ξ : TauCeti.Probability.StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ) (n : ℕ) [NeZero n]
    (ω : Ω) (σ₂ : ℝ) (hη : ∀ i : ℕ, η i ω = 0)
    (hξ : ∀ p : TauCeti.Probability.StrictUpper, Complex.normSq (ξ p ω) = σ₂ ^ 2) :
    ∫ x, x ^ 2 ∂(((((n : ℝ)⁻¹ : ℝ) : ℂ) • unnormalizedWignerMatrix ξ η n ω).spectralMeasure
      (isHermitian_ofReal_smul (isHermitian_unnormalizedWignerMatrix ξ η n ω) (n : ℝ)⁻¹) :
      Measure ℝ) = (((n : ℝ) - 1) / (n : ℝ) ^ 2) * σ₂ ^ 2 := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [integral_sq_spectralMeasure_smul (isHermitian_unnormalizedWignerMatrix ξ η n ω) (n : ℝ)⁻¹,
    sum_normSq_unnormalizedWignerMatrix ξ η hn_pos ω σ₂ hη hξ, Fintype.card_fin]
  field_simp [hn_ne]

/-- With the standard Wigner normalization `X_n / √n` (`TauCeti.Probability.wignerMatrix`), the
second spectral moment converges to `σ₂^2 = ∫ x, x ^ 2 ∂(semicircleReal 0 ⟨σ₂^2, _⟩)`. -/
theorem tendsto_integral_sq_spectralMeasure_wignerMatrix {Ω : Type*}
    (ξ : TauCeti.Probability.StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ)
    (ω : Ω) (σ₂ : ℝ) (hη : ∀ i : ℕ, η i ω = 0)
    (hξ : ∀ p : TauCeti.Probability.StrictUpper, Complex.normSq (ξ p ω) = σ₂ ^ 2) :
    Filter.Tendsto
      (fun n : ℕ ↦ if hn : 0 < n then
        have : NeZero n := ⟨hn.ne'⟩
        ∫ x, x ^ 2 ∂((TauCeti.Probability.wignerMatrix ξ η n ω).spectralMeasure
          (TauCeti.Probability.isHermitian_wignerMatrix ξ η n ω) : Measure ℝ)
      else 0)
      Filter.atTop (nhds (σ₂ ^ 2)) := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (((n : ℝ) - 1) / (n : ℝ)) * σ₂ ^ 2)
      Filter.atTop (nhds (σ₂ ^ 2)) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hsub : Filter.Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) * σ₂ ^ 2)
        Filter.atTop (nhds ((1 - 0) * σ₂ ^ 2)) :=
      ((tendsto_const_nhds.sub hinv).mul tendsto_const_nhds)
    rw [sub_zero, one_mul] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  simp only [hn_pos, ↓reduceDIte]
  exact (integral_sq_spectralMeasure_wignerMatrix_of_const_normSq ξ η n ω σ₂ hη hξ).symm

/-- Under the compiled `X_n / n` scaling (`cplx-weights.tex`, line 700), the second spectral
moment converges to `0` as `n → ∞`. -/
theorem tendsto_integral_sq_spectralMeasure_unnormalizedWignerMatrix_div_card {Ω : Type*}
    (ξ : TauCeti.Probability.StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ)
    (ω : Ω) (σ₂ : ℝ) (hη : ∀ i : ℕ, η i ω = 0)
    (hξ : ∀ p : TauCeti.Probability.StrictUpper, Complex.normSq (ξ p ω) = σ₂ ^ 2) :
    Filter.Tendsto
      (fun n : ℕ ↦ if hn : 0 < n then
        have : NeZero n := ⟨hn.ne'⟩
        ∫ x, x ^ 2 ∂(((((n : ℝ)⁻¹ : ℝ) : ℂ) • unnormalizedWignerMatrix ξ η n ω).spectralMeasure
          (isHermitian_ofReal_smul (isHermitian_unnormalizedWignerMatrix ξ η n ω) (n : ℝ)⁻¹) :
          Measure ℝ)
      else 0)
      Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ - (n : ℝ)⁻¹ ^ 2) * σ₂ ^ 2)
      Filter.atTop (nhds 0) := by
    simpa using ((hinv.sub (hinv.pow 2)).mul (tendsto_const_nhds (x := σ₂ ^ 2)))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : NeZero n := ⟨hn_pos.ne'⟩
  simp only [hn_pos, ↓reduceDIte]
  rw [integral_sq_spectralMeasure_unnormalizedWignerMatrix_div_card ξ η n ω σ₂ hη hξ]
  field_simp [hn0]

/-- Discrepancy in Appendix B (`cplx-weights.tex`, line 700): for `σ₂ ≠ 0`, normalizing by `N⁻¹`
(`X_N / N`) sends the second spectral moment to `0 ≠ σ₂^2`, whereas normalizing by `(√N)⁻¹`
(`X_N / √N = TauCeti.Probability.wignerMatrix`) sends it to `σ₂^2`, matching the second moment of
`TauCeti.Probability.semicircleReal 0 ⟨σ₂^2, _⟩` (Eq. (B1)). -/
theorem erratum_appB_wigner_scaling_discrepancy {Ω : Type*}
    (ξ : TauCeti.Probability.StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ)
    (ω : Ω) {σ₂ : ℝ} (hσ : σ₂ ≠ 0) (hη : ∀ i : ℕ, η i ω = 0)
    (hξ : ∀ p : TauCeti.Probability.StrictUpper, Complex.normSq (ξ p ω) = σ₂ ^ 2) :
    ∫ x, x ^ 2 ∂(TauCeti.Probability.semicircleReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) = σ₂ ^ 2 ∧
      (0 : ℝ) ≠ σ₂ ^ 2 ∧
      Filter.Tendsto
        (fun n : ℕ ↦ if hn : 0 < n then
          have : NeZero n := ⟨hn.ne'⟩
          ∫ x, x ^ 2 ∂(((((n : ℝ)⁻¹ : ℝ) : ℂ) • unnormalizedWignerMatrix ξ η n ω).spectralMeasure
            (isHermitian_ofReal_smul (isHermitian_unnormalizedWignerMatrix ξ η n ω) (n : ℝ)⁻¹) :
            Measure ℝ)
        else 0)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ if hn : 0 < n then
          have : NeZero n := ⟨hn.ne'⟩
          ∫ x, x ^ 2 ∂((TauCeti.Probability.wignerMatrix ξ η n ω).spectralMeasure
            (TauCeti.Probability.isHermitian_wignerMatrix ξ η n ω) : Measure ℝ)
        else 0)
        Filter.atTop
        (nhds (∫ x, x ^ 2 ∂(TauCeti.Probability.semicircleReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩))) := by
  refine ⟨integral_sq_semicircleReal σ₂, ?_,
    tendsto_integral_sq_spectralMeasure_unnormalizedWignerMatrix_div_card ξ η ω σ₂ hη hξ, ?_⟩
  · exact (sq_pos_of_ne_zero hσ).ne
  · rw [integral_sq_semicircleReal]
    exact tendsto_integral_sq_spectralMeasure_wignerMatrix ξ η ω σ₂ hη hξ

/-- Concrete non-vacuity witness for `erratum_appB_wigner_scaling_discrepancy` at `σ₂ = 1`
using the zero-diagonal unit-modulus Wigner data `ξ = 1, η = 0`. -/
theorem erratum_appB_wigner_scaling_witness :
    let ξ : TauCeti.Probability.StrictUpper → Unit → ℂ := fun _ _ ↦ 1
    let η : ℕ → Unit → ℝ := fun _ _ ↦ 0
    ∫ x, x ^ 2 ∂(TauCeti.Probability.semicircleReal 0 1) = 1 ∧
      Filter.Tendsto
        (fun n : ℕ ↦ if hn : 0 < n then
          have : NeZero n := ⟨hn.ne'⟩
          ∫ x, x ^ 2 ∂(((((n : ℝ)⁻¹ : ℝ) : ℂ) • unnormalizedWignerMatrix ξ η n ()).spectralMeasure
            (isHermitian_ofReal_smul (isHermitian_unnormalizedWignerMatrix ξ η n ()) (n : ℝ)⁻¹) :
            Measure ℝ)
        else 0)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ if hn : 0 < n then
          have : NeZero n := ⟨hn.ne'⟩
          ∫ x, x ^ 2 ∂((TauCeti.Probability.wignerMatrix ξ η n ()).spectralMeasure
            (TauCeti.Probability.isHermitian_wignerMatrix ξ η n ()) : Measure ℝ)
        else 0)
        Filter.atTop (nhds 1) := by
  intro ξ η
  have h := erratum_appB_wigner_scaling_discrepancy ξ η () (σ₂ := 1) one_ne_zero
    (fun _ ↦ rfl) (fun _ ↦ by simp [ξ])
  have h0 :
      TauCeti.Probability.semicircleReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ =
        TauCeti.Probability.semicircleReal 0 1 := by
    congr 1
    exact NNReal.eq (one_pow 2)
  have h1 : ∫ x, x ^ 2 ∂TauCeti.Probability.semicircleReal 0 1 = 1 := by
    rw [← h0, h.1]
    norm_num
  have h3 : Filter.Tendsto
      (fun n : ℕ ↦ if hn : 0 < n then
        have : NeZero n := ⟨hn.ne'⟩
        ∫ x, x ^ 2 ∂((TauCeti.Probability.wignerMatrix ξ η n ()).spectralMeasure
          (TauCeti.Probability.isHermitian_wignerMatrix ξ η n ()) : Measure ℝ)
      else 0)
      Filter.atTop (nhds 1) := by
    have h3' := h.2.2.2
    rw [h0, h1] at h3'
    exact h3'
  exact ⟨h1, h.2.2.1, h3⟩

end WignerScalingDiscrepancy

section ErdősRényiVariances

/-- Off-diagonal edge-weight variance `σ₂^2 = p(1 - p)` for binary Erdős–Rényi networks
`G(N, p)` (Section V, Eq. (24), and Appendix B, line 708). -/
def erBinaryVar (p : ℝ) : ℝ :=
  p * (1 - p)

theorem erBinaryVar_def (p : ℝ) :
    erBinaryVar p = p * (1 - p) := by
  unfold erBinaryVar; rfl

theorem erBinaryVar_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ erBinaryVar p := by
  rw [erBinaryVar_def]
  exact mul_nonneg hp0 (sub_nonneg.mpr hp1)

/-- Variance of a Bernoulli(`p`) indicator random variable on a probability space equals
`p(1 - p)`. -/
theorem variance_indicator_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    ProbabilityTheory.variance (s.indicator (fun _ : Ω ↦ (1 : ℝ))) μ = erBinaryVar (μ.real s) := by
  have hmem : MemLp (s.indicator (fun _ : Ω ↦ (1 : ℝ))) 2 μ :=
    memLp_indicator_const 2 hs.nullMeasurableSet 1 (Or.inr (measure_ne_top μ s))
  rw [ProbabilityTheory.variance_eq_sub hmem]
  have hsq : (s.indicator (fun _ : Ω ↦ (1 : ℝ))) ^ 2 = s.indicator (fun _ : Ω ↦ (1 : ℝ)) := by
    ext ω; by_cases hω : ω ∈ s <;> simp [hω]
  rw [hsq, integral_indicator_const 1 hs, smul_eq_mul, mul_one, erBinaryVar_def]
  ring

/-- Binary Erdős–Rényi normalized graph energy prefactor `(8 / (3 * π)) * √(p(1 - p))`
(Section V, Eq. (24)). -/
theorem erNormalizedEnergyFactor_binary (p : ℝ) :
    erNormalizedEnergyFactor (erBinaryVar p) = (8 / (3 * Real.pi)) * Real.sqrt (p * (1 - p)) := by
  rw [erNormalizedEnergyFactor_def, erBinaryVar_def]

/-- Off-diagonal edge-weight variance for a Bernoulli(`p`)-thinned `Uniform[a, b)` random weight
(Appendix B, Eqs. (B2)–(B3), lines 714–727). -/
noncomputable def erUniformRealVar (p a b : ℝ) : ℝ :=
  p * ((b - a)⁻¹ * ∫ x in a..b, x ^ 2) - (p * ((b - a)⁻¹ * ∫ x in a..b, x)) ^ 2

theorem erUniformRealVar_def (p a b : ℝ) :
    erUniformRealVar p a b =
      p * ((b - a)⁻¹ * ∫ x in a..b, x ^ 2) - (p * ((b - a)⁻¹ * ∫ x in a..b, x)) ^ 2 := by
  unfold erUniformRealVar; rfl

/-- Exact closed form of the Bernoulli(`p`)-thinned `Uniform[a, b)` edge-weight variance for
`a ≠ b`: `σ₂^2 = (1 / 12) * p * (4 * (a^2 + a * b + b^2) - 3 * (a + b)^2 * p)`. -/
theorem erUniformRealVar_eq {p a b : ℝ} (hab : a ≠ b) :
    erUniformRealVar p a b =
      (1 / 12) * p * (4 * (a ^ 2 + a * b + b ^ 2) - 3 * (a + b) ^ 2 * p) := by
  rw [erUniformRealVar_def]
  have hint2 : ∫ x in a..b, x ^ 2 = (b ^ 3 - a ^ 3) / 3 := by rw [integral_pow]; norm_num
  have hint1 : ∫ x in a..b, x = (b ^ 2 - a ^ 2) / 2 := by simp
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [hint2, hint1]
  field_simp [hba]
  ring

/-- Joint probability law on `Bool × ℝ` of a Bernoulli(`p`) edge indicator and an independent
`Uniform[a, b)` real edge weight (Appendix B, Eq. (B2), line 714). -/
noncomputable def thinnedUniformMeasure (p : unitInterval) (a b : ℝ) : Measure (Bool × ℝ) :=
  (ProbabilityTheory.bernoulliMeasure true false p).prod
    (TauCeti.Probability.uniformMeasure a b)

theorem thinnedUniformMeasure_def (p : unitInterval) (a b : ℝ) :
    thinnedUniformMeasure p a b =
      (ProbabilityTheory.bernoulliMeasure true false p).prod
        (TauCeti.Probability.uniformMeasure a b) := by
  unfold thinnedUniformMeasure; rfl

theorem isProbabilityMeasure_thinnedUniformMeasure (p : unitInterval) {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (thinnedUniformMeasure p a b) := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  rw [thinnedUniformMeasure_def]; infer_instance

/-- Square-integrability of the Bernoulli(`p`)-thinned `Uniform[a, b)` weight
`fun x : Bool × ℝ ↦ if x.1 then x.2 else 0` under `thinnedUniformMeasure p a b` for `a < b`. -/
theorem memLp_thinnedUniformMeasure (p : unitInterval) {a b : ℝ} (hab : a < b) :
    MemLp (fun x : Bool × ℝ ↦ if x.1 then x.2 else 0) 2 (thinnedUniformMeasure p a b) := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have := isProbabilityMeasure_thinnedUniformMeasure p hab
  have hfn : (fun x : Bool × ℝ ↦ if x.1 then x.2 else 0) =
      fun x ↦ (fun c : Bool ↦ if c then (1 : ℝ) else 0) x.1 * x.2 := by
    ext x; cases x.1 <;> simp
  have hmeas : Measurable (fun x : Bool × ℝ ↦ if x.1 then x.2 else 0) :=
    hfn ▸ ((measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      measurable_fst).mul measurable_snd
  have hae : ∀ᵐ x ∂thinnedUniformMeasure p a b, x.2 ∈ Set.Ioc a b :=
    thinnedUniformMeasure_def p a b ▸ Measure.quasiMeasurePreserving_snd.ae
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := a) (b := b))
  refine MemLp.of_bound hmeas.aestronglyMeasurable (max |a| |b|) ?_
  filter_upwards [hae] with x hx
  have hbound : |x.2| ≤ max |a| |b| := abs_le.mpr ⟨by
    have : -max |a| |b| ≤ -|a| := neg_le_neg (le_max_left _ _)
    linarith [neg_abs_le a, hx.1], hx.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  cases x.1 <;> simp [le_max_iff, abs_nonneg, hbound]

/-- Expectation of the Bernoulli(`p`)-thinned `Uniform[a, b)` weight under
`thinnedUniformMeasure p a b` equals `p * ((b - a)⁻¹ * ∫ x in a..b, x)` when `a < b`. -/
theorem integral_thinnedUniformMeasure (p : unitInterval) {a b : ℝ} (hab : a < b) :
    ∫ x : Bool × ℝ, (if x.1 then x.2 else 0) ∂(thinnedUniformMeasure p a b) =
      (p : ℝ) * ((b - a)⁻¹ * ∫ x in a..b, x) := by
  have hfn : (fun x : Bool × ℝ ↦ if x.1 then x.2 else 0) =
      fun x ↦ (fun c : Bool ↦ if c then (1 : ℝ) else 0) x.1 * x.2 := by
    ext x; cases x.1 <;> simp
  rw [thinnedUniformMeasure_def, hfn]
  exact (integral_prod_mul (fun c : Bool ↦ if c then (1 : ℝ) else 0) id).trans (by
    simp [ProbabilityTheory.integral_bernoulliMeasure,
      TauCeti.Probability.integral_uniformMeasure hab.le])

/-- For `a < b`, the variance of the Bernoulli(`p`)-thinned `Uniform[a, b)` random weight
`fun x : Bool × ℝ ↦ if x.1 then x.2 else 0` under `thinnedUniformMeasure p a b` equals
`erUniformRealVar (p : ℝ) a b` (Appendix B, Eqs. (B2)–(B3)). -/
theorem variance_thinnedUniformMeasure (p : unitInterval) {a b : ℝ} (hab : a < b) :
    ProbabilityTheory.variance (fun x : Bool × ℝ ↦ if x.1 then x.2 else 0)
        (thinnedUniformMeasure p a b) =
      erUniformRealVar (p : ℝ) a b := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have := isProbabilityMeasure_thinnedUniformMeasure p hab
  rw [ProbabilityTheory.variance_eq_sub (memLp_thinnedUniformMeasure p hab),
    integral_thinnedUniformMeasure p hab]
  have hsq : ((fun x : Bool × ℝ ↦ if x.1 then x.2 else 0) ^ 2) =
      fun x : Bool × ℝ ↦ (fun c : Bool ↦ if c then (1 : ℝ) else 0) x.1 * x.2 ^ 2 := by
    ext x; dsimp [Pi.pow_apply]; cases x.1 <;> simp
  have hprod := integral_prod_mul (μ := ProbabilityTheory.bernoulliMeasure true false p)
    (ν := TauCeti.Probability.uniformMeasure a b)
    (fun c : Bool ↦ if c then (1 : ℝ) else 0) (fun y : ℝ ↦ y ^ 2)
  rw [hsq, thinnedUniformMeasure_def, hprod, ProbabilityTheory.integral_bernoulliMeasure,
    TauCeti.Probability.integral_uniformMeasure hab.le, erUniformRealVar_def]
  simp [smul_eq_mul]

/-- Difference between the exact Bernoulli(`p`)-thinned `Uniform[a, b)` variance and the
compiled formula `(1 / 12) * p * (4 * (a^2 + a * b + b^2) - 3 * (a - b)^2 * p)` in Appendix B,
Eq. (B3) (`cplx-weights.tex`, line 727). -/
theorem erUniformRealVar_sub_compiled_eqB3 {p a b : ℝ} (hab : a ≠ b) :
    erUniformRealVar p a b -
        (1 / 12) * p * (4 * (a ^ 2 + a * b + b ^ 2) - 3 * (a - b) ^ 2 * p) =
      -a * b * p ^ 2 := by
  rw [erUniformRealVar_eq hab]
  ring

/-- Whenever `a ≠ b`, `a ≠ 0`, `b ≠ 0`, and `p ≠ 0`, the compiled expression in Appendix B,
Eq. (B3) (`cplx-weights.tex`, line 727) differs strictly from the true variance
`erUniformRealVar p a b`. -/
theorem erUniformRealVar_ne_compiled_eqB3 {p a b : ℝ}
    (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0) (hp : p ≠ 0) :
    erUniformRealVar p a b ≠
      (1 / 12) * p * (4 * (a ^ 2 + a * b + b ^ 2) - 3 * (a - b) ^ 2 * p) := by
  intro heq
  have hsub := erUniformRealVar_sub_compiled_eqB3 (p := p) hab
  rw [heq, sub_self] at hsub
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hb) (pow_ne_zero 2 hp) hsub.symm

/-- Concrete counterexample for the Appendix B, Eq. (B3) (`cplx-weights.tex`, line 727) sign
discrepancy: at `a = 1`, `b = 3`, `p = 1 / 2`, the true variance is `7 / 6` whereas the
compiled expression evaluates to `23 / 12`. -/
theorem erratum_eqB3_counterexample :
    erUniformRealVar (1 / 2) 1 3 = 7 / 6 ∧
      (1 / 12 : ℝ) * (1 / 2) * (4 * (1 ^ 2 + 1 * 3 + 3 ^ 2) - 3 * (1 - 3) ^ 2 * (1 / 2)) =
        23 / 12 ∧
      erUniformRealVar (1 / 2) 1 3 ≠
        (1 / 12 : ℝ) * (1 / 2) * (4 * (1 ^ 2 + 1 * 3 + 3 ^ 2) - 3 * (1 - 3) ^ 2 * (1 / 2)) := by
  have htrue : erUniformRealVar (1 / 2) 1 3 = 7 / 6 := by
    rw [erUniformRealVar_eq (by norm_num)]; norm_num
  have hcomp :
      (1 / 12 : ℝ) * (1 / 2) * (4 * (1 ^ 2 + 1 * 3 + 3 ^ 2) - 3 * (1 - 3) ^ 2 * (1 / 2)) =
        23 / 12 := by norm_num
  refine ⟨htrue, hcomp, ?_⟩
  rw [htrue, hcomp]
  norm_num

/-- Appendix B, Eq. (B4) (`cplx-weights.tex`, line 734): for `w_{ij} ~ Uniform[0, 4 / 3)`
thinned by `p`, the variance is `σ₂^2 = 4(4 - 3p)p / 27`. -/
theorem erUniformRealVar_zero_four_thirds (p : ℝ) :
    erUniformRealVar p 0 (4 / 3) = 4 * (4 - 3 * p) * p / 27 := by
  rw [erUniformRealVar_eq (by norm_num)]
  ring

theorem erUniformRealVar_zero_four_thirds_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ erUniformRealVar p 0 (4 / 3) := by
  rw [erUniformRealVar_zero_four_thirds]
  have h43 : 0 ≤ 4 - 3 * p := by linarith
  positivity

/-- Normalized graph energy prefactor `(8 / (3 * π)) * √(4(4 - 3p)p / 27)` for real-weighted
Erdős–Rényi networks with weights in `[0, 4 / 3)` (Appendix B, Eq. (B4)). -/
theorem erNormalizedEnergyFactor_uniform_real (p : ℝ) :
    erNormalizedEnergyFactor (erUniformRealVar p 0 (4 / 3)) =
      (8 / (3 * Real.pi)) * Real.sqrt (4 * (4 - 3 * p) * p / 27) := by
  rw [erNormalizedEnergyFactor_def, erUniformRealVar_zero_four_thirds]

/-- Appendix B, line 745: variance of the product `X * Y` of two independent square-integrable
real random variables on a probability space:
`Var(X Y) = (Var(X) + E[X]^2)(Var(Y) + E[Y]^2) - E[X]^2 E[Y]^2`. -/
theorem variance_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hindep : ProbabilityTheory.IndepFun X Y μ) :
    ProbabilityTheory.variance (fun ω ↦ X ω * Y ω) μ =
      (ProbabilityTheory.variance X μ + (∫ ω, X ω ∂μ) ^ 2) *
        (ProbabilityTheory.variance Y μ + (∫ ω, Y ω ∂μ) ^ 2) -
        (∫ ω, X ω ∂μ) ^ 2 * (∫ ω, Y ω ∂μ) ^ 2 := by
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ := hY.integrable_sq
  have hindep2 : ProbabilityTheory.IndepFun (fun ω ↦ X ω ^ 2) (fun ω ↦ Y ω ^ 2) μ :=
    hindep.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hXY2 : Integrable (fun ω ↦ (X ω * Y ω) ^ 2) μ := by
    have heq : (fun ω ↦ (X ω * Y ω) ^ 2) = (fun ω ↦ X ω ^ 2 * Y ω ^ 2) := by ext ω; ring
    rw [heq]; exact hindep2.integrable_mul hX2 hY2
  have hXY : MemLp (fun ω ↦ X ω * Y ω) 2 μ :=
    (memLp_two_iff_integrable_sq (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable)).mpr hXY2
  have hmom : ∀ (Z : Ω → ℝ), MemLp Z 2 μ →
      ProbabilityTheory.variance Z μ + (∫ ω, Z ω ∂μ) ^ 2 = ∫ ω, Z ω ^ 2 ∂μ := by
    intro Z hZ; rw [ProbabilityTheory.variance_eq_sub hZ]; dsimp [Pi.pow_apply]; ring
  rw [ProbabilityTheory.variance_eq_sub hXY]
  have hint_sq :
      ∫ ω, ((fun ω ↦ X ω * Y ω) ^ 2) ω ∂μ = (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, Y ω ^ 2 ∂μ) := by
    have heq : ((fun ω ↦ X ω * Y ω) ^ 2) = fun ω ↦ X ω ^ 2 * Y ω ^ 2 := by
      ext ω; dsimp [Pi.pow_apply]; ring
    rw [heq]
    exact hindep2.integral_fun_mul_eq_mul_integral hX2.aestronglyMeasurable hY2.aestronglyMeasurable
  rw [hint_sq, hmom X hX, hmom Y hY,
    hindep.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable]
  ring

/-- Variance `Var(Z) = Var(Re Z) + Var(Im Z)` of a complex-valued random variable
(Appendix B, line 745). -/
noncomputable def complexVariance {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω → ℂ) (μ : Measure Ω := by volume_tac) : ℝ :=
  ProbabilityTheory.variance (fun ω ↦ (Z ω).re) μ +
    ProbabilityTheory.variance (fun ω ↦ (Z ω).im) μ

theorem complexVariance_def {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℂ) (μ : Measure Ω) :
    complexVariance Z μ =
      ProbabilityTheory.variance (fun ω ↦ (Z ω).re) μ +
        ProbabilityTheory.variance (fun ω ↦ (Z ω).im) μ := by
  unfold complexVariance; rfl

/-- Exact mean `∫_0^1 √u du = 2 / 3` of the radius `r = √ε` for `ε ~ Uniform[0, 1)`. -/
theorem integral_sqrt_unitInterval :
    ∫ u in (0 : ℝ)..1, Real.sqrt u = 2 / 3 := by
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < (1 : ℝ) / 2))]
  norm_num

/-- Mean `(4 / 3)⁻¹ ∫_0^{4/3} x dx = 2 / 3` of `Uniform[0, 4 / 3)`, matching the mean radius of
`r = √ε` (`cplx-weights.tex`, line 500). -/
theorem integral_uniform_zero_four_thirds_mean :
    (4 / 3 : ℝ)⁻¹ * ∫ x in (0 : ℝ)..(4 / 3), x = 2 / 3 := by
  have hint : ∫ x in (0 : ℝ)..(4 / 3), x = ((4 / 3 : ℝ) ^ 2 - 0 ^ 2) / 2 := by simp
  rw [hint]; norm_num

/-- Exact second moment `∫_0^1 u du = 1 / 2` of the radius `r = √ε` for `ε ~ Uniform[0, 1)`. -/
theorem integral_id_unitInterval :
    ∫ u in (0 : ℝ)..1, u = 1 / 2 := by
  have hint : ∫ u in (0 : ℝ)..1, u = ((1 : ℝ) ^ 2 - 0 ^ 2) / 2 := by simp
  rw [hint]; norm_num

/-- Exact mean `(2 / π) ∫_0^{π/2} cos φ dφ = 2 / π` for `φ ~ Uniform[0, π / 2)`. -/
theorem mean_cos_quarter_period :
    (2 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos φ = 2 / Real.pi := by
  rw [integral_cos, Real.sin_pi_div_two, Real.sin_zero]; ring

/-- Exact mean `(2 / π) ∫_0^{π/2} sin φ dφ = 2 / π` for `φ ~ Uniform[0, π / 2)`. -/
theorem mean_sin_quarter_period :
    (2 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ = 2 / Real.pi := by
  rw [integral_sin, Real.cos_zero, Real.cos_pi_div_two]; ring

/-- Exact second moment `(2 / π) ∫_0^{π/2} cos^2 φ dφ = 1 / 2` for `φ ~ Uniform[0, π / 2)`. -/
theorem mean_cos_sq_quarter_period :
    (2 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos φ ^ 2 = 1 / 2 := by
  rw [integral_cos_sq, Real.cos_pi_div_two, Real.sin_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

/-- Exact second moment `(2 / π) ∫_0^{π/2} sin^2 φ dφ = 1 / 2` for `φ ~ Uniform[0, π / 2)`. -/
theorem mean_sin_sq_quarter_period :
    (2 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ ^ 2 = 1 / 2 := by
  rw [integral_sin_sq, Real.sin_zero, Real.cos_pi_div_two]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

/-- Off-diagonal edge-weight variance `σ₂^2 = p / 2 - 32 p^2 / (9 π^2)` for complex-weighted
Erdős–Rényi networks with `r = √ε`, `ε ~ Uniform[0, 1)`, and `φ ~ Uniform[0, π / 2)`
(Appendix B, Eq. (B5), line 741). -/
noncomputable def erComplexVar (p : ℝ) : ℝ :=
  p / 2 - 32 * p ^ 2 / (9 * Real.pi ^ 2)

theorem erComplexVar_def (p : ℝ) :
    erComplexVar p = p / 2 - 32 * p ^ 2 / (9 * Real.pi ^ 2) := by
  unfold erComplexVar; rfl

/-- Derivation of the complex-weighted Erdős–Rényi edge-weight variance `erComplexVar p` from
independent thinned magnitude `R` (`E[R] = p ∫_0^1 √u du`, `E[R^2] = p ∫_0^1 u du`) and uniform
quarter-circle phase `φ ~ Uniform[0, π / 2)` (`Z = R exp(i φ)`). -/
theorem complexVariance_polar_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {R φ : Ω → ℝ} {p : ℝ}
    (hR : MemLp R 2 μ) (hφ_meas : Measurable φ) (hindep : ProbabilityTheory.IndepFun R φ μ)
    (hR_mean : ∫ ω, R ω ∂μ = p * ∫ u in (0 : ℝ)..1, Real.sqrt u)
    (hR_sq : ∫ ω, R ω ^ 2 ∂μ = p * ∫ u in (0 : ℝ)..1, u)
    (hcos_mean : ∫ ω, Real.cos (φ ω) ∂μ = (2 / Real.pi) * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t)
    (hsin_mean : ∫ ω, Real.sin (φ ω) ∂μ = (2 / Real.pi) * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t)
    (hcos_sq : ∫ ω, Real.cos (φ ω) ^ 2 ∂μ =
      (2 / Real.pi) * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t ^ 2)
    (hsin_sq : ∫ ω, Real.sin (φ ω) ^ 2 ∂μ =
      (2 / Real.pi) * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ 2) :
    complexVariance (fun ω ↦ (R ω : ℂ) * Complex.exp (Complex.I * (φ ω : ℂ))) μ =
      erComplexVar p := by
  have hcos_mem : MemLp (fun ω ↦ Real.cos (φ ω)) 2 μ :=
    MemLp.of_bound ((Real.measurable_cos.comp hφ_meas).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ by simpa using Real.abs_cos_le_one (φ ω))
  have hsin_mem : MemLp (fun ω ↦ Real.sin (φ ω)) 2 μ :=
    MemLp.of_bound ((Real.measurable_sin.comp hφ_meas).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ by simpa using Real.abs_sin_le_one (φ ω))
  have hre_fn :
      (fun ω ↦ ((R ω : ℂ) * Complex.exp (Complex.I * (φ ω : ℂ))).re) =
        fun ω ↦ R ω * Real.cos (φ ω) := by
    ext ω; rw [mul_comm Complex.I (φ ω : ℂ), Complex.exp_mul_I]
    simp [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  have him_fn :
      (fun ω ↦ ((R ω : ℂ) * Complex.exp (Complex.I * (φ ω : ℂ))).im) =
        fun ω ↦ R ω * Real.sin (φ ω) := by
    ext ω; rw [mul_comm Complex.I (φ ω : ℂ), Complex.exp_mul_I]
    simp [Complex.add_im, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  have hmom : ∀ (Z : Ω → ℝ), MemLp Z 2 μ →
      ProbabilityTheory.variance Z μ + (∫ ω, Z ω ∂μ) ^ 2 = ∫ ω, Z ω ^ 2 ∂μ := by
    intro Z hZ; rw [ProbabilityTheory.variance_eq_sub hZ]; dsimp [Pi.pow_apply]; ring
  rw [complexVariance_def, hre_fn, him_fn,
    variance_mul_of_indepFun hR hcos_mem (hindep.comp measurable_id Real.measurable_cos),
    variance_mul_of_indepFun hR hsin_mem (hindep.comp measurable_id Real.measurable_sin),
    hmom R hR, hmom _ hcos_mem, hmom _ hsin_mem,
    hR_sq, integral_id_unitInterval, hcos_sq, mean_cos_sq_quarter_period,
    hsin_sq, mean_sin_sq_quarter_period, hR_mean, integral_sqrt_unitInterval,
    hcos_mean, mean_cos_quarter_period, hsin_mean, mean_sin_quarter_period, erComplexVar_def]
  ring

/-- Joint probability law on `(Bool × ℝ) × ℝ` of a Bernoulli(`p`)-thinned `Uniform[0, 1)`
squared-radius parameter and an independent `Uniform[0, π / 2)` phase (Section V & Appendix B,
Eq. (B5)). -/
noncomputable def complexPolarERMeasure (p : unitInterval) : Measure ((Bool × ℝ) × ℝ) :=
  ((ProbabilityTheory.bernoulliMeasure true false p).prod
    (TauCeti.Probability.uniformMeasure 0 1)).prod
      (TauCeti.Probability.uniformMeasure 0 (Real.pi / 2))

theorem complexPolarERMeasure_def (p : unitInterval) :
    complexPolarERMeasure p =
      ((ProbabilityTheory.bernoulliMeasure true false p).prod
        (TauCeti.Probability.uniformMeasure 0 1)).prod
          (TauCeti.Probability.uniformMeasure 0 (Real.pi / 2)) := by
  unfold complexPolarERMeasure; rfl

scoped instance instIsProbabilityMeasureComplexPolarERMeasure (p : unitInterval) :
    IsProbabilityMeasure (complexPolarERMeasure p) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (Real.pi / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.pi_div_two_pos
  rw [complexPolarERMeasure_def]
  infer_instance

/-- Independence of the thinned radius `R(ω) = 1_{ω.1.1} √(ω.1.2)` and phase `φ(ω) = ω.2` under
`complexPolarERMeasure p`. -/
theorem indepFun_complexPolarERMeasure (p : unitInterval) :
    ProbabilityTheory.IndepFun
      (fun ω : (Bool × ℝ) × ℝ ↦ if ω.1.1 then Real.sqrt ω.1.2 else 0)
      (fun ω : (Bool × ℝ) × ℝ ↦ ω.2) (complexPolarERMeasure p) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (Real.pi / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.pi_div_two_pos
  have hfn : (fun x : Bool × ℝ ↦ if x.1 then Real.sqrt x.2 else 0) =
      fun x ↦ (fun c : Bool ↦ if c then (1 : ℝ) else 0) x.1 * Real.sqrt x.2 := by
    ext x; cases x.1 <;> simp
  have hR_meas : Measurable (fun x : Bool × ℝ ↦ if x.1 then Real.sqrt x.2 else 0) := by
    rw [hfn]
    exact ((measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      measurable_fst).mul (Real.continuous_sqrt.measurable.comp measurable_snd)
  rw [complexPolarERMeasure_def]
  exact ProbabilityTheory.indepFun_prod hR_meas measurable_id

/-- Square-integrability of the thinned radius `R(ω) = 1_{ω.1.1} √(ω.1.2)` under
`complexPolarERMeasure p`. -/
theorem memLp_radius_complexPolarERMeasure (p : unitInterval) :
    MemLp (fun ω : (Bool × ℝ) × ℝ ↦ if ω.1.1 then Real.sqrt ω.1.2 else 0) 2
      (complexPolarERMeasure p) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (Real.pi / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.pi_div_two_pos
  have hfn : (fun ω : (Bool × ℝ) × ℝ ↦ if ω.1.1 then Real.sqrt ω.1.2 else 0) =
      fun ω ↦ (fun c : Bool ↦ if c then (1 : ℝ) else 0) ω.1.1 * Real.sqrt ω.1.2 := by
    ext ω; cases ω.1.1 <;> simp
  have hmeas : Measurable (fun ω : (Bool × ℝ) × ℝ ↦ if ω.1.1 then Real.sqrt ω.1.2 else 0) := by
    rw [hfn]
    exact ((measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (measurable_fst.comp measurable_fst)).mul
      (Real.continuous_sqrt.measurable.comp (measurable_snd.comp measurable_fst))
  have hae : ∀ᵐ ω ∂complexPolarERMeasure p, ω.1.2 ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [complexPolarERMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_snd.ae
        (TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1)))
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards [hae] with ω hω
  cases hb : ω.1.1
  · simp
  · simp only [↓reduceIte, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr hω.2

/-- Exact variance `erComplexVar (p : ℝ)` of the complex-weighted Erdős–Rényi random edge weight
`Z(ω) = (R ω : ℂ) * exp(i * φ ω)` on `complexPolarERMeasure p` (Appendix B, Eq. (B5)). -/
theorem complexVariance_complexPolarERMeasure (p : unitInterval) :
    complexVariance
        (fun ω : (Bool × ℝ) × ℝ ↦
          ((if ω.1.1 then Real.sqrt ω.1.2 else 0 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ω.2 : ℂ)))
        (complexPolarERMeasure p) =
      erComplexVar (p : ℝ) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (Real.pi / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.pi_div_two_pos
  let μB := ProbabilityTheory.bernoulliMeasure true false p
  let μU1 := TauCeti.Probability.uniformMeasure 0 1
  let μU2 := TauCeti.Probability.uniformMeasure 0 (Real.pi / 2)
  have hpi2 : ((Real.pi / 2 - 0 : ℝ)⁻¹) = 2 / Real.pi := by rw [sub_zero, inv_div]
  have hradius : ∀ g : ℝ → ℝ, g 0 = 0 →
      ∫ ω : (Bool × ℝ) × ℝ, (if ω.1.1 then g ω.1.2 else 0) ∂(complexPolarERMeasure p) =
        (p : ℝ) * ∫ u, g u ∂μU1 := by
    intro g _
    have hf : (fun x : Bool × ℝ ↦ if x.1 then g x.2 else 0) =
        fun x ↦ (fun c : Bool ↦ if c then (1 : ℝ) else 0) x.1 * g x.2 := by
      ext x; cases x.1 <;> simp
    rw [complexPolarERMeasure_def, integral_fun_fst (μ := μB.prod μU1) (ν := μU2)
      (fun x : Bool × ℝ ↦ if x.1 then g x.2 else 0),
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul, hf,
      integral_prod_mul (fun c : Bool ↦ if c then (1 : ℝ) else 0) g,
      ProbabilityTheory.integral_bernoulliMeasure]
    simp
  have hR_mean :
      ∫ ω : (Bool × ℝ) × ℝ, (if ω.1.1 then Real.sqrt ω.1.2 else 0) ∂(complexPolarERMeasure p) =
        (p : ℝ) * ∫ u in (0 : ℝ)..1, Real.sqrt u := by
    rw [hradius Real.sqrt Real.sqrt_zero, TauCeti.Probability.integral_uniformMeasure zero_le_one]
    simp
  have hR_sq :
      ∫ ω : (Bool × ℝ) × ℝ, (if ω.1.1 then Real.sqrt ω.1.2 else 0) ^ 2
          ∂(complexPolarERMeasure p) =
        (p : ℝ) * ∫ u in (0 : ℝ)..1, u := by
    have hsq : ∀ ω : (Bool × ℝ) × ℝ,
        (if ω.1.1 then Real.sqrt ω.1.2 else 0) ^ 2 =
          if ω.1.1 then Real.sqrt ω.1.2 ^ 2 else 0 := fun ω ↦ by cases ω.1.1 <;> simp
    simp_rw [hsq]
    rw [hradius (fun u ↦ Real.sqrt u ^ 2) (by simp)]
    have hae_sq : ∫ u, Real.sqrt u ^ 2 ∂μU1 = ∫ u, u ∂μU1 :=
      integral_congr_ae <| by
        filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1)] with u hu
        exact Real.sq_sqrt hu.1.le
    rw [hae_sq, TauCeti.Probability.integral_uniformMeasure zero_le_one]
    simp
  have hphase : ∀ g : ℝ → ℝ,
      ∫ ω : (Bool × ℝ) × ℝ, g ω.2 ∂(complexPolarERMeasure p) =
        (2 / Real.pi) * ∫ t in (0 : ℝ)..(Real.pi / 2), g t := by
    intro g
    rw [complexPolarERMeasure_def, integral_fun_snd (μ := μB.prod μU1) (ν := μU2) g,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
      TauCeti.Probability.integral_uniformMeasure Real.pi_div_two_pos.le, smul_eq_mul, hpi2]
  have hcos_mean := hphase Real.cos
  have hsin_mean := hphase Real.sin
  have hcos_sq := hphase (fun t ↦ Real.cos t ^ 2)
  have hsin_sq := hphase (fun t ↦ Real.sin t ^ 2)
  exact complexVariance_polar_of_indepFun
    (memLp_radius_complexPolarERMeasure p) measurable_snd (indepFun_complexPolarERMeasure p)
    hR_mean hR_sq hcos_mean hsin_mean hcos_sq hsin_sq

/-- Normalized graph energy prefactor `(8 / (3 * π)) * √(p / 2 - 32 p^2 / (9 π^2))` for
complex-weighted Erdős–Rényi networks (Appendix B, Eq. (B5)). -/
theorem erNormalizedEnergyFactor_complex (p : ℝ) :
    erNormalizedEnergyFactor (erComplexVar p) =
      (8 / (3 * Real.pi)) * Real.sqrt (p / 2 - 32 * p ^ 2 / (9 * Real.pi ^ 2)) := by
  rw [erNormalizedEnergyFactor_def, erComplexVar_def]

/-- Strict positivity of the complex-weighted Erdős–Rényi edge-weight variance
`erComplexVar p = p / 2 - 32 p^2 / (9 π^2)` for all `p ∈ (0, 1]`. -/
theorem erComplexVar_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < erComplexVar p := by
  rw [erComplexVar_def]
  have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hden_pos : (0 : ℝ) < 9 * Real.pi ^ 2 := by linarith
  have hp2 : p ^ 2 ≤ p := by nlinarith
  have hbound : 32 * p ^ 2 / (9 * Real.pi ^ 2) < p / 2 := by
    rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith
  linarith

theorem erComplexVar_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ erComplexVar p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp [erComplexVar_def]
  · exact (erComplexVar_pos hp_pos hp1).le

/-- For all `p ∈ (0, 1]`, the real-weighted Erdős–Rényi variance on `[0, 4 / 3)` strictly exceeds
the complex-weighted Erdős–Rényi variance: `erComplexVar p < erUniformRealVar p 0 (4 / 3)`. -/
theorem erUniformRealVar_zero_four_thirds_gt_erComplexVar {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    erComplexVar p < erUniformRealVar p 0 (4 / 3) := by
  rw [erComplexVar_def, erUniformRealVar_zero_four_thirds]
  have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hden_pos : (0 : ℝ) < 9 * Real.pi ^ 2 := by positivity
  have hp2 : p ^ 2 ≤ p := by nlinarith
  have hfrac : 9.6 * p ^ 2 / 27 < 32 * p ^ 2 / (9 * Real.pi ^ 2) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 27) hden_pos]; nlinarith [sq_pos_of_pos hp0]
  linarith

/-- Strict ordering `0 < p / 2 - 32 p^2 / (9 π^2) < 4(4 - 3p)p / 27` for `p ∈ (0, 1]`. -/
theorem erVariance_ordering_unitInterval {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < erComplexVar p ∧ erComplexVar p < erUniformRealVar p 0 (4 / 3) :=
  ⟨erComplexVar_pos hp0 hp1, erUniformRealVar_zero_four_thirds_gt_erComplexVar hp0 hp1⟩

end ErdősRényiVariances

end

end Papers.arxiv_2212_06257
