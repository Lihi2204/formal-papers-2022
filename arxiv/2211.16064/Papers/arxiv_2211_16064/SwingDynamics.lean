module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Delabays, Andrey Y. Lokhov, Melvyn
   Tyloo, Marc Vuffray, "Locating the source of forced oscillations in transmission power
   grids", arXiv:2211.16064 (v2), https://arxiv.org/abs/2211.16064, DOI:
   https://doi.org/10.1103/PRXEnergy.2.023009. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16064.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Linearized Swing Dynamics and Three-Node Benchmark

Formalization of the equivalence between the second-order linearized swing equations
(`app:swing_equations`, `eq:swing`) and the first-order state-space formulation (`eq:dyn`),
together with the explicit three-node resonance test case (`app:test_cases_details`, `eq:3nodes`),
verified under standard Lean axioms.

## Main results

- `Papers.arxiv_2211_16064.weightedLaplacian_mulVec_apply`: Action of the susceptance-weighted
  Laplacian matrix on a phase vector.
- `Papers.arxiv_2211_16064.weightedLaplacian_simpleGraph_eq_neg_lapMatrix`: Identification of
  the unit-weight grid Laplacian with `-G.lapMatrix ℝ`.
- `Papers.arxiv_2211_16064.swingStateMatrix_mulVec_eq_swingDrift`: Equivalence between the
  unforced block state-space drift `A *ᵥ (θ, ω)` and the linearized swing vector field.
- `Papers.arxiv_2211_16064.swingStateMatrix_forced_mulVec`: Equivalence with additive single-node
  sinusoidal forcing `γ e_l cos(2π(ft + φ))`.
- `Papers.arxiv_2211_16064.threeNodeTestMatrix_eq_swingStateMatrix`: Exact decomposition of the
  three-node state matrix into `swingStateMatrix` plus diagonal shunt terms.

## Source correspondence

- `final-arxiv.tex`, Appendix S1 (`app:swing_equations`, `eq:swing`, `eq:dyn`)
- `final-arxiv.tex`, Appendix S2 (`app:test_cases_details`, `eq:3nodes`)
-/

public section

namespace Papers.arxiv_2211_16064

open scoped BigOperators Matrix

section WeightedLaplacianProperties

/-- When the susceptance matrix `b` is symmetric, the weighted Laplacian `weightedLaplacian b`
is also symmetric. -/
theorem weightedLaplacian_isSymm {n : ℕ} {b : Matrix (Fin n) (Fin n) ℝ} (hb : b.IsSymm) :
    (weightedLaplacian b).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij
    rfl
  · rw [weightedLaplacian_apply_ne b (Ne.symm hij), weightedLaplacian_apply_ne b hij]
    exact congrFun (congrFun hb i) j

/-- Action of the susceptance-weighted Laplacian matrix on a phase vector `θ`:
`(L *ᵥ θ)_i = -∑_j b_{ij} (θ_i - θ_j)`. -/
theorem weightedLaplacian_mulVec_apply {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ) (i : Fin n) :
    (weightedLaplacian b *ᵥ θ) i = -∑ j : Fin n, b i j * (θ i - θ j) := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    weightedLaplacian_apply_diag]
  have hL :
      ∑ j ∈ Finset.univ.erase i, weightedLaplacian b i j * θ j =
        ∑ j ∈ Finset.univ.erase i, b i j * θ j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [weightedLaplacian_apply_ne b (Finset.ne_of_mem_erase hj).symm]
  have hR :
      ∑ j : Fin n, b i j * (θ i - θ j) =
        ∑ j ∈ Finset.univ.erase i, b i j * (θ i - θ j) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp
  rw [hL, hR]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Constant phase shifts lie in the kernel of `weightedLaplacian b`. -/
theorem weightedLaplacian_mulVec_const {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    weightedLaplacian b *ᵥ Function.const (Fin n) c = 0 := by
  ext i
  simp [weightedLaplacian_mulVec_apply]

/-- For unit susceptances on the edges of a simple graph `G`, `weightedLaplacian` coincides with
`-G.lapMatrix ℝ`. -/
theorem weightedLaplacian_simpleGraph_eq_neg_lapMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    weightedLaplacian (Matrix.of fun i j ↦ if G.Adj i j then (1 : ℝ) else 0) =
      -G.lapMatrix ℝ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [weightedLaplacian_apply_diag]
    have hdeg :
        ∑ k ∈ Finset.univ.erase i, (if G.Adj i k then (1 : ℝ) else 0) = (G.degree i : ℝ) := by
      have hsum := G.degree_eq_sum_if_adj (R := ℝ) i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hsum
      simpa using hsum.symm
    simp [Matrix.of_apply, hdeg, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix]
  · rw [weightedLaplacian_apply_ne _ hij]
    simp [Matrix.of_apply, hij, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix]

end WeightedLaplacianProperties

section StateSpaceEquivalence

/-- First-block action of `swingStateMatrix m d b` on `(θ, ω)` recovers the angular velocity
`ω`. -/
theorem swingStateMatrix_mulVec_inl {n : ℕ} (m d : Fin n → ℝ)
    (b : Matrix (Fin n) (Fin n) ℝ) (θ ω : Fin n → ℝ) (i : Fin n) :
    (swingStateMatrix m d b *ᵥ Sum.elim θ ω) (Sum.inl i) = ω i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp [Matrix.one_apply]

/-- Second-block action of `swingStateMatrix m d b` on `(θ, ω)` recovers the unforced angular
acceleration `m_i⁻¹ (-∑_j b_{ij}(θ_i - θ_j) - d_i ω_i)`. -/
theorem swingStateMatrix_mulVec_inr {n : ℕ} (m d : Fin n → ℝ)
    (b : Matrix (Fin n) (Fin n) ℝ) (θ ω : Fin n → ℝ) (i : Fin n) :
    (swingStateMatrix m d b *ᵥ Sum.elim θ ω) (Sum.inr i) =
      (m i)⁻¹ * (-∑ j : Fin n, b i j * (θ i - θ j) - d i * ω i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h1 :
      ∑ j : Fin n, swingStateMatrix m d b (Sum.inr i) (Sum.inl j) * θ j =
        (m i)⁻¹ * (weightedLaplacian b *ᵥ θ) i := by
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have h2 :
      ∑ j : Fin n, swingStateMatrix m d b (Sum.inr i) (Sum.inr j) * ω j =
        -((m i)⁻¹ * d i) * ω i := by
    simp
  rw [h1, h2, weightedLaplacian_mulVec_apply]
  ring

/-- Equivalence between the unforced first-order state-space drift `A *ᵥ (θ, ω)` and the
second-order linearized swing vector field `swingDrift m d b θ ω`. -/
theorem swingStateMatrix_mulVec_eq_swingDrift {n : ℕ} (m d : Fin n → ℝ)
    (b : Matrix (Fin n) (Fin n) ℝ) (θ ω : Fin n → ℝ) :
    swingStateMatrix m d b *ᵥ Sum.elim θ ω =
      Sum.elim (swingDrift m d b θ ω).1 (swingDrift m d b θ ω).2 := by
  ext (i | i)
  · simp [swingStateMatrix_mulVec_inl]
  · simp [swingStateMatrix_mulVec_inr]

/-- Equivalence between the forced first-order state-space drift with sinusoidal injection
`γ e_l cos(2π(ft + φ))` at node `l` and the forced linearized swing equations. -/
theorem swingStateMatrix_forced_mulVec {n : ℕ} (m d : Fin n → ℝ)
    (b : Matrix (Fin n) (Fin n) ℝ) (θ ω : Fin n → ℝ) (γ f t φ : ℝ) (l : Fin n) :
    swingStateMatrix m d b *ᵥ Sum.elim θ ω +
      Sum.elim (0 : Fin n → ℝ)
        (Pi.single l ((m l)⁻¹ * γ * Real.cos (2 * Real.pi * (f * t + φ)))) =
      Sum.elim (swingDrift m d b θ ω).1
        (fun i ↦ (swingDrift m d b θ ω).2 i +
          (Pi.single l ((m l)⁻¹ * γ * Real.cos (2 * Real.pi * (f * t + φ))) : Fin n → ℝ) i) := by
  rw [swingStateMatrix_mulVec_eq_swingDrift]
  ext (i | i) <;> by_cases h : i = l <;> simp [h]

end StateSpaceEquivalence

section ThreeNodeTestCase

/-- Exact decomposition of the three-node resonance benchmark state matrix `threeNodeTestMatrix`
into `swingStateMatrix` with uniform inertia `17`, dampings `(1.7, 17, 170)`, symmetric
couplings `(40, -40, 4)`, and diagonal shunt terms `(-417/17, 23/17, -57/17)`. -/
theorem threeNodeTestMatrix_eq_swingStateMatrix :
    threeNodeTestMatrix =
      swingStateMatrix (![17, 17, 17]) (![17 / 10, 17, 170])
        (Matrix.of fun i j : Fin 3 ↦
          match i.val, j.val with
          | 0, 1 => 40
          | 0, 2 => -40
          | 1, 0 => 40
          | 1, 2 => 4
          | 2, 0 => -40
          | 2, 1 => 4
          | _, _ => 0) +
      Matrix.fromBlocks 0 0
        (Matrix.diagonal (![-(417 / 17 : ℝ), 23 / 17, -(57 / 17)])) 0 := by
  ext (i | i) (j | j)
  · rw [threeNodeTestMatrix_def]
    simp [swingStateMatrix_apply₁₁]
  · rw [threeNodeTestMatrix_def]
    simp [swingStateMatrix_apply₁₂]
  · rw [threeNodeTestMatrix_def]
    simp only [Matrix.add_apply, Matrix.fromBlocks_apply₂₁, swingStateMatrix_apply₂₁,
      weightedLaplacian_def, Matrix.of_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three] <;> norm_num
  · rw [threeNodeTestMatrix_def]
    simp only [Matrix.add_apply, Matrix.fromBlocks_apply₂₂, swingStateMatrix_apply₂₂,
      Matrix.diagonal_apply, Matrix.neg_apply, Matrix.zero_apply, add_zero]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Trace of the three-node benchmark state matrix equals `-111 / 10`. -/
theorem threeNodeTestMatrix_trace :
    Matrix.trace threeNodeTestMatrix = -(111 / 10 : ℝ) := by
  rw [threeNodeTestMatrix_def, Matrix.trace]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.diag_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    Matrix.neg_apply, Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

end ThreeNodeTestCase

end Papers.arxiv_2211_16064
