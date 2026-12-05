module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Gong, Desmond J. Higham, Konstantinos
   Zygalakis, "Generative Hypergraph Models and Spectral Embedding", arXiv:2207.13895 (v1),
   https://arxiv.org/abs/2207.13895. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13895.Defs
public import Papers.arxiv_2207_13895.GenerativeModel
public import Papers.arxiv_2207_13895.LaplacianDefs
public import Papers.arxiv_2207_13895.ModelComparison
public import Papers.arxiv_2207_13895.PeriodicEmbedding
public import Papers.arxiv_2207_13895.SpectralEmbedding

import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Statement Discrepancy Counterexamples and Non-Vacuity Witnesses

This module completes the formalization of Gong, Higham, and Zygalakis (`arXiv:2207.13895v1`) by:

1. Constructing a concrete non-degenerate mixed dyadic–triadic hypergraph (`witnessHypergraph` on
   `Fin 3` with edges `{{0, 1}, {1, 2}, {0, 1, 2}}` and weights `c_2 = 1, c_3 = 1/3`), proving its
   exact spectrum `λ₁ = 0 < λ₂ = 2 < λ₃ = 4`, and inhabiting `SpectralConnectedAssump` to
   establish intended-domain non-vacuity.
2. Proving both general (`n = |V| ≥ 2`, exact value `(1 - 1/n) * λ₂ < λ₂`) and concrete (`Fin 3`)
   counterexamples to the printed centering constraint `\mathbf{x}'\mathbf{1} = 1` and
   `\boldsymbol{\psi}^H\mathbf{1} = 1` in `main.tex` (lines 272
   and 362), showing both that `\mathbf{v}^{[2]}` violates `\mathbf{x}'\mathbf{1} = 1` and that
   unit vectors with `\mathbf{x}'\mathbf{1} = 1` achieve strictly smaller Rayleigh quotient
   `(1 - 1 / |V|) * \lambda_2 < \lambda_2`.
3. Formalizing the balanced cardinality weight `c_t = 1 / (t * (t - 1))` (line 212) and the
   canonical linear `{1, ..., n}` and periodic `{2π k / n}` discrete alphabets (lines 426–428),
   instantiating Theorem 5.1, verifying Algorithm 3 on `witnessHypergraph`,
   and witnessing interior positive-`γ` MLE existence on the 4-vertex path hypergraph
   (`exists_mle_witness_path4`).

## Formalization notes

- Lines 272 and 362 of `main.tex` (`arXiv:2207.13895v1`) print
  `\mathbf{x}'\mathbf{1} = 1` and `\boldsymbol{\psi}^H\mathbf{1} = 1` in place of
  `\mathbf{x}'\mathbf{1} = 0` and `\boldsymbol{\psi}^H\mathbf{1} = 0`; disproved generally and
  constructively on `witnessHypergraph` below.
- Lines 364–366 assert unconditionally that `\mathbf{v}^{[2]}` cannot be proportional to a
  unit-circle vector `(e^{i\theta_j})_{j=1}^n`; `exists_even_card_fiedlerVector_eq_const_mul_exp`
  exhibits a concrete 4-vertex connected hypergraph (`evenCardWitnessHypergraph`) satisfying all
  standing assumptions where `\mathbf{v}^{[2]} = \pm \frac{1}{2}(1, 1, -1, -1)` is proportional to
  `(e^{i\theta_j})_{j=0}^3` for `\theta = (0, 0, \pi, \pi)`.
-/

public section

namespace Papers.arxiv_2207_13895

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Concrete Non-Degenerate Mixed Dyadic–Triadic Hypergraph Witness -/

section Witness

/-- Concrete mixed dyadic–triadic hypergraph on `Fin 3` with edges `{0, 1}`, `{1, 2}`, and
`{0, 1, 2}`. -/
def witnessHypergraph : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {({0, 1} : Set (Fin 3)), {1, 2}, {0, 1, 2}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Canonical cardinality weights `c_2 = 1`, `c_3 = 1 / 3` (`c_t = 0` otherwise). -/
noncomputable def witnessWeights (t : ℕ) : ℝ :=
  if t = 2 then 1 else if t = 3 then 1 / 3 else 0

/-- `witnessHypergraph` satisfies `HasEdgeCardRange _ 3`. -/
theorem witnessHypergraph_hasEdgeCardRange : HasEdgeCardRange witnessHypergraph 3 := by
  rw [hasEdgeCardRange_def]
  intro e he
  simp only [witnessHypergraph, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl
  · rw [show ({0, 1} : Set (Fin 3)) = (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) by simp,
      Set.ncard_coe_finset]; decide
  · rw [show ({1, 2} : Set (Fin 3)) = (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) by simp,
      Set.ncard_coe_finset]; decide
  · rw [show ({0, 1, 2} : Set (Fin 3)) = (({0, 1, 2} : Finset (Fin 3)) : Set (Fin 3)) by simp,
      Set.ncard_coe_finset]; decide

/-- `witnessWeights t ≥ 0` for all `2 ≤ t ≤ 3`. -/
theorem witnessWeights_nonneg : ∀ t ∈ Finset.Icc 2 3, 0 ≤ witnessWeights t := by
  intro t ht
  have ht' : t = 2 ∨ t = 3 := by
    have := Finset.mem_Icc.mp ht; omega
  rcases ht' with rfl | rfl <;> simp [witnessWeights]

private lemma witnessHypergraph_edgeFinset :
    witnessHypergraph.edgeFinset =
      ({({0, 1} : Finset (Fin 3)), {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by
  ext R
  rw [Hypergraph.mem_edgeFinset]
  simp only [witnessHypergraph, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
    Finset.mem_singleton]
  constructor <;> rintro (h | h | h)
  · left; exact Finset.coe_injective (by simpa using h)
  · right; left; exact Finset.coe_injective (by simpa using h)
  · right; right; exact Finset.coe_injective (by simpa using h)
  · left; subst h; simp
  · right; left; subst h; simp
  · right; right; subst h; simp

private lemma witness_adj2_01 : orderAdjMatrix witnessHypergraph 2 0 1 = 1 := by
  rw [orderAdjMatrix_of_ne witnessHypergraph 2 (by decide), witnessHypergraph_edgeFinset]
  norm_cast

private lemma witness_adj2_02 : orderAdjMatrix witnessHypergraph 2 0 2 = 0 := by
  rw [orderAdjMatrix_of_ne witnessHypergraph 2 (by decide), witnessHypergraph_edgeFinset]
  norm_cast

private lemma witness_adj2_12 : orderAdjMatrix witnessHypergraph 2 1 2 = 1 := by
  rw [orderAdjMatrix_of_ne witnessHypergraph 2 (by decide), witnessHypergraph_edgeFinset]
  norm_cast

private lemma witness_adj3_ne {i j : Fin 3} (hij : i ≠ j) :
    orderAdjMatrix witnessHypergraph 3 i j = 1 := by
  rw [orderAdjMatrix_of_ne witnessHypergraph 3 hij, witnessHypergraph_edgeFinset]
  fin_cases i <;> fin_cases j <;> first | exact absurd (by decide) hij | norm_cast

private lemma witness_adj2 (i j : Fin 3) :
    orderAdjMatrix witnessHypergraph 2 i j =
      (![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]] : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  have h10 : orderAdjMatrix witnessHypergraph 2 1 0 = 1 :=
    (orderAdjMatrix_symm witnessHypergraph 2 1 0).trans witness_adj2_01
  have h20 : orderAdjMatrix witnessHypergraph 2 2 0 = 0 :=
    (orderAdjMatrix_symm witnessHypergraph 2 2 0).trans witness_adj2_02
  have h21 : orderAdjMatrix witnessHypergraph 2 2 1 = 1 :=
    (orderAdjMatrix_symm witnessHypergraph 2 2 1).trans witness_adj2_12
  fin_cases i <;> fin_cases j <;>
    simp [orderAdjMatrix_self, witness_adj2_01, witness_adj2_02, witness_adj2_12, h10, h20, h21]

private lemma witness_adj3 (i j : Fin 3) :
    orderAdjMatrix witnessHypergraph 3 i j =
      (![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]] : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [orderAdjMatrix_self, witness_adj3_ne (by decide : (0 : Fin 3) ≠ 1),
      witness_adj3_ne (by decide : (0 : Fin 3) ≠ 2),
      witness_adj3_ne (by decide : (1 : Fin 3) ≠ 0),
      witness_adj3_ne (by decide : (1 : Fin 3) ≠ 2),
      witness_adj3_ne (by decide : (2 : Fin 3) ≠ 0),
      witness_adj3_ne (by decide : (2 : Fin 3) ≠ 1)]

private lemma hypergraphLaplacian_witnessHypergraph_apply (i j : Fin 3) :
    hypergraphLaplacian witnessHypergraph 3 witnessWeights i j =
      (![![5 / 3, -(4 / 3), -(1 / 3)],
         ![-(4 / 3), 8 / 3, -(4 / 3)],
         ![-(1 / 3), -(4 / 3), 5 / 3]] : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  have hIcc : (Finset.Icc 2 3 : Finset ℕ) = {2, 3} := by decide
  rw [hypergraphLaplacian_def, hIcc]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, witnessWeights,
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
  fin_cases i <;> fin_cases j <;>
    (first
      | (rw [orderLaplacian_apply_self, orderLaplacian_apply_self];
         simp [Fin.sum_univ_three, witness_adj2, witness_adj3])
      | (rw [orderLaplacian_apply_of_ne _ _ (by decide),
           orderLaplacian_apply_of_ne _ _ (by decide)];
         simp [witness_adj2, witness_adj3])) <;>
    norm_num

/-- `binarizedGraph witnessHypergraph 3 witnessWeights` is connected. -/
theorem binarizedGraph_witnessHypergraph_connected :
    (binarizedGraph witnessHypergraph 3 witnessWeights).Connected where
  preconnected i j := by
    by_cases hij : i = j
    · subst hij; exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      rw [binarizedGraph_adj, hypergraphLaplacian_witnessHypergraph_apply]
      fin_cases i <;> fin_cases j <;> simp_all
  nonempty := ⟨0⟩

private lemma quadForm_witnessHypergraph (x : Fin 3 → ℝ) :
    x ⬝ᵥ (hypergraphLaplacian witnessHypergraph 3 witnessWeights *ᵥ x) =
      (4 / 3 : ℝ) * (x 0 - x 1) ^ 2 + (4 / 3 : ℝ) * (x 1 - x 2) ^ 2 +
        (1 / 3 : ℝ) * (x 0 - x 2) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three,
    hypergraphLaplacian_witnessHypergraph_apply]
  simp
  ring

/-- Every vector `x : Fin 3 → ℝ` orthogonal to `1` satisfies `2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (L *ᵥ x)` on
`witnessHypergraph`. -/
theorem two_mul_dotProduct_le_quadForm_witnessHypergraph {x : Fin 3 → ℝ}
    (hx0 : x ⬝ᵥ (1 : Fin 3 → ℝ) = 0) :
    2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (hypergraphLaplacian witnessHypergraph 3 witnessWeights *ᵥ x) := by
  rw [quadForm_witnessHypergraph]
  have hsum : x 0 + x 1 + x 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using hx0
  have hnorm : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, sq, add_assoc]
  rw [hnorm]
  nlinarith [sq_nonneg (x 0 - 2 * x 1 + x 2), sq_nonneg (x 0 + x 1 + x 2)]

/-- The second smallest eigenvalue `λ₂` of `hypergraphLaplacian witnessHypergraph 3 witnessWeights`
equals `2`. -/
theorem fiedlerEigenvalue_witnessHypergraph :
    fiedlerEigenvalue witnessHypergraph 3 witnessWeights (by decide) = 2 := by
  apply le_antisymm
  · let w : Fin 3 → ℝ :=
      fun i ↦ if i = 0 then 1 / Real.sqrt 2 else if i = 2 then -(1 / Real.sqrt 2) else 0
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hw1 : w ⬝ᵥ w = 1 := by
      simp only [w, dotProduct, Fin.sum_univ_three, ↓reduceIte,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide]
      have : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [div_mul_div_comm, one_mul, ← sq, hsq2]
      linarith
    have hw0 : w ⬝ᵥ (1 : Fin 3 → ℝ) = 0 := by
      simp [w, dotProduct, Fin.sum_univ_three]
    have hwq : w ⬝ᵥ (hypergraphLaplacian witnessHypergraph 3 witnessWeights *ᵥ w) = 2 := by
      rw [quadForm_witnessHypergraph]
      simp only [w, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
        show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide]
      have h1 : (1 / Real.sqrt 2 - 0) ^ 2 = 1 / 2 := by
        rw [sub_zero, div_pow, one_pow, hsq2]
      have h2 : (0 - -(1 / Real.sqrt 2)) ^ 2 = 1 / 2 := by
        rw [zero_sub, neg_neg, div_pow, one_pow, hsq2]
      have h3 : (1 / Real.sqrt 2 - -(1 / Real.sqrt 2)) ^ 2 = 2 := by
        have hrew : 1 / Real.sqrt 2 - -(1 / Real.sqrt 2) = 2 / Real.sqrt 2 := by ring
        rw [hrew, div_pow, hsq2]; norm_num
      rw [h1, h2, h3]; norm_num
    calc fiedlerEigenvalue witnessHypergraph 3 witnessWeights (by decide)
        ≤ w ⬝ᵥ (hypergraphLaplacian witnessHypergraph 3 witnessWeights *ᵥ w) :=
          fiedlerEigenvalue_le_quadForm_of_orth_one witnessWeights_nonneg (by decide) hw1 hw0
      _ = 2 := hwq
  · have hv1 := fiedlerVector_dotProduct_self witnessHypergraph 3 witnessWeights (by decide)
    have hv0 := fiedlerVector_dotProduct_one witnessWeights_nonneg
      binarizedGraph_witnessHypergraph_connected (by decide)
    have hq := quadForm_fiedlerVector witnessHypergraph 3 witnessWeights (by decide)
    have hle := two_mul_dotProduct_le_quadForm_witnessHypergraph hv0
    linarith

/-- The third smallest eigenvalue `λ₃` of `hypergraphLaplacian witnessHypergraph 3 witnessWeights`
equals `4`. -/
theorem thirdEigenvalue_witnessHypergraph :
    thirdEigenvalue witnessHypergraph 3 witnessWeights (by decide) = 4 := by
  have hL : (hypergraphLaplacian witnessHypergraph 3 witnessWeights).IsHermitian :=
    isHermitian_hypergraphLaplacian witnessHypergraph 3 witnessWeights
  have htrace : (hypergraphLaplacian witnessHypergraph 3 witnessWeights).trace = 6 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three,
      hypergraphLaplacian_witnessHypergraph_apply]
    norm_num
  have hsum_eig : ∑ k : Fin 3, hL.eigenvaluesInc (k.cast (Fintype.card_fin 3).symm) =
      (hypergraphLaplacian witnessHypergraph 3 witnessWeights).trace := by
    rw [hL.trace_eq_sum_eigenvalues]
    simp_rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀,
      RCLike.ofReal_real_eq_id, id_eq]
    let e : Fin 3 ≃ Fin (Fintype.card (Fin 3)) :=
      (finCongr (Fintype.card_fin 3).symm).trans
        (Fin.revPerm.trans (Fintype.equivOfCardEq rfl))
    exact Fintype.sum_equiv e _ _ (fun k ↦ by
      congr 1; exact (Equiv.symm_apply_apply (Fintype.equivOfCardEq rfl) _).symm)
  rw [Fin.sum_univ_three, htrace] at hsum_eig
  have h0 : hL.eigenvaluesInc ((0 : Fin 3).cast (Fintype.card_fin 3).symm) = 0 :=
    eigenvaluesInc_hypergraphLaplacian_zero witnessWeights_nonneg (by decide)
  have h1 : hL.eigenvaluesInc ((1 : Fin 3).cast (Fintype.card_fin 3).symm) = 2 := by
    change hL.eigenvaluesInc ⟨1, by decide⟩ = 2
    rw [← fiedlerEigenvalue_def _ _ _ (by decide), fiedlerEigenvalue_witnessHypergraph]
  have h2 : hL.eigenvaluesInc ((2 : Fin 3).cast (Fintype.card_fin 3).symm) =
      thirdEigenvalue witnessHypergraph 3 witnessWeights (by decide) := by
    rw [thirdEigenvalue_def]
    congr 1
  linarith

/-- Concrete non-degenerate inhabitant of `SpectralConnectedAssump` on `witnessHypergraph` with
`T = 3` and `witnessWeights` (`c_2 = 1, c_3 = 1/3`), showing `λ₁ = 0 < λ₂ = 2 < λ₃ = 4`. -/
theorem witnessSpectralConnectedAssump :
    SpectralConnectedAssump witnessHypergraph 3 witnessWeights where
  connected := binarizedGraph_witnessHypergraph_connected
  weights_nonneg := witnessWeights_nonneg
  two_le_card := by decide
  fiedler_simple h3 := by
    rw [← fiedlerEigenvalue_def _ _ _ (Nat.le_of_succ_le h3), ← thirdEigenvalue_def _ _ _ h3,
      fiedlerEigenvalue_witnessHypergraph, thirdEigenvalue_witnessHypergraph]
    norm_num

end Witness

/-! ### 2. Discrepancy Counterexamples for Printed `x' 1 = 1` and `ψᴴ 1 = 1` (Lines 272 and 362) -/

section DiscrepancyCounterexamples

/-- Under connectedness and `c_t ≥ 0` with `2 ≤ |V|`, the Fiedler vector `v^{[2]}` satisfies
`v^{[2]} ⬝ᵥ 1 = 0 ≠ 1`, violating the printed constraint `x' 1 = 1` in line 272. -/
theorem not_fiedlerVector_dotProduct_one_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hconn : (binarizedGraph G T c).Connected)
    (hcard : 2 ≤ Fintype.card V) :
    fiedlerVector G T c hcard ⬝ᵥ (1 : V → ℝ) ≠ 1 := by
  rw [fiedlerVector_dotProduct_one hc hconn hcard]
  norm_num

/-- **General exact minimum under printed `x' 1 = 1` (lines 272 & 362)**: for any connected
hypergraph on `n = |V| ≥ 2` vertices with `c_t ≥ 0`, every `x : V → ℝ` with `‖x‖₂ = 1` and
`x' 1 = 1` satisfies `(1 - 1 / n) * λ₂ ≤ x' L x`, and the unit vector
`x = (1 / n) • 1 + √(1 - 1 / n) • v^{[2]}` achieves exact value `(1 - 1 / n) * λ₂ < λ₂`. -/
theorem isLeast_quadForm_of_dotProduct_one_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hconn : (binarizedGraph G T c).Connected)
    (hcard : 2 ≤ Fintype.card V) :
    let n : ℝ := (Fintype.card V : ℝ)
    let lam2 : ℝ := fiedlerEigenvalue G T c hcard
    (∀ x : V → ℝ, x ⬝ᵥ x = 1 → x ⬝ᵥ (1 : V → ℝ) = 1 →
      (1 - 1 / n) * lam2 ≤ x ⬝ᵥ (hypergraphLaplacian G T c *ᵥ x)) ∧
    (∃ x : V → ℝ, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ (1 : V → ℝ) = 1 ∧
      x ⬝ᵥ (hypergraphLaplacian G T c *ᵥ x) = (1 - 1 / n) * lam2 ∧
      x ⬝ᵥ (hypergraphLaplacian G T c *ᵥ x) < lam2) := by
  intro n lam2
  have hn_pos : (0 : ℝ) < n := by
    dsimp only [n]
    exact_mod_cast (by omega : 0 < Fintype.card V)
  have hn_ge : (2 : ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast hcard
  have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = n := by
    simp [n, dotProduct]
  have hL1 : hypergraphLaplacian G T c *ᵥ (1 : V → ℝ) = 0 :=
    hypergraphLaplacian_mulVec_one G T c
  have hL_symm : ∀ a b : V → ℝ, a ⬝ᵥ (hypergraphLaplacian G T c *ᵥ b) =
      b ⬝ᵥ (hypergraphLaplacian G T c *ᵥ a) := fun a b ↦ by
    have hsym : (hypergraphLaplacian G T c)ᵀ = hypergraphLaplacian G T c := by
      ext i j; simpa [Matrix.conjTranspose_apply] using
        congr_fun (congr_fun (isHermitian_hypergraphLaplacian G T c) i) j
    rw [Matrix.dotProduct_mulVec]
    conv_lhs => rw [← hsym, Matrix.vecMul_transpose, dotProduct_comm]
  have h1L : ∀ z : V → ℝ, (1 : V → ℝ) ⬝ᵥ (hypergraphLaplacian G T c *ᵥ z) = 0 := fun z ↦ by
    rw [hL_symm, hL1, dotProduct_zero]
  have hlam2_pos : 0 < lam2 := fiedlerEigenvalue_pos hc hconn hcard
  refine ⟨fun x hx1 hx0 ↦ ?_, ?_⟩
  · let y : V → ℝ := x - (1 / n : ℝ) • (1 : V → ℝ)
    have hy0 : y ⬝ᵥ (1 : V → ℝ) = 0 := by
      dsimp only [y]
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hx0, h11, one_div_mul_cancel hn_pos.ne',
        sub_self]
    have h1y : (1 : V → ℝ) ⬝ᵥ y = 0 := by rwa [dotProduct_comm]
    have hy_norm : y ⬝ᵥ y = 1 - 1 / n := by
      dsimp only [y]
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hx1, hx0, dotProduct_comm (1 : V → ℝ) x, hx0, h11]
      field_simp [hn_pos.ne']
      ring
    have hq_eq : x ⬝ᵥ (hypergraphLaplacian G T c *ᵥ x) =
        y ⬝ᵥ (hypergraphLaplacian G T c *ᵥ y) := by
      have hx_eq : x = (1 / n : ℝ) • (1 : V → ℝ) + y := by
        ext v; simp [y]
      conv_lhs => rw [hx_eq]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hL1, smul_zero, zero_add, add_dotProduct,
        smul_dotProduct, smul_eq_mul, h1L y, mul_zero, zero_add]
    have hrr := fiedlerEigenvalue_mul_dotProduct_le_quadForm (G := G) hc hcard hy0
    rw [hq_eq, mul_comm (1 - 1 / n) lam2]
    calc lam2 * (1 - 1 / n) = lam2 * (y ⬝ᵥ y) := by rw [hy_norm]
      _ ≤ y ⬝ᵥ (hypergraphLaplacian G T c *ᵥ y) := hrr
  · let v2 := fiedlerVector G T c hcard
    have hcoef_nonneg : 0 ≤ 1 - 1 / n := by
      rw [sub_nonneg, div_le_one hn_pos]; linarith
    have hsq : Real.sqrt (1 - 1 / n) ^ 2 = 1 - 1 / n := Real.sq_sqrt hcoef_nonneg
    let x : V → ℝ := (1 / n : ℝ) • (1 : V → ℝ) + Real.sqrt (1 - 1 / n) • v2
    have hv1 : v2 ⬝ᵥ v2 = 1 := fiedlerVector_dotProduct_self G T c hcard
    have hv0 : v2 ⬝ᵥ (1 : V → ℝ) = 0 := fiedlerVector_dotProduct_one hc hconn hcard
    have h1v : (1 : V → ℝ) ⬝ᵥ v2 = 0 := by rwa [dotProduct_comm]
    have hx1 : x ⬝ᵥ x = 1 := by
      dsimp only [x]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, h11, h1v, hv0, hv1]
      have hsq' : Real.sqrt (1 - 1 / n) * Real.sqrt (1 - 1 / n) = 1 - 1 / n := by
        rw [← sq, hsq]
      calc (1 / n) * ((1 / n) * n) + (1 / n) * (Real.sqrt (1 - 1 / n) * 0) +
            (Real.sqrt (1 - 1 / n) * ((1 / n) * 0) +
              Real.sqrt (1 - 1 / n) * (Real.sqrt (1 - 1 / n) * 1))
          = (1 / n) * ((1 / n) * n) + (1 - 1 / n) := by rw [mul_one, hsq']; ring
        _ = 1 := by field_simp [hn_pos.ne']; ring
    have hx0 : x ⬝ᵥ (1 : V → ℝ) = 1 := by
      dsimp only [x]
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, h11, hv0,
        mul_zero, add_zero, one_div_mul_cancel hn_pos.ne']
    have hxq : x ⬝ᵥ (hypergraphLaplacian G T c *ᵥ x) = (1 - 1 / n) * lam2 := by
      dsimp only [x]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hL1, smul_zero, zero_add,
        add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        show hypergraphLaplacian G T c *ᵥ v2 = lam2 • v2 from
          hypergraphLaplacian_mulVec_fiedlerVector G T c hcard,
        dotProduct_smul, smul_eq_mul, h1v, mul_zero, mul_zero, mul_zero, zero_add]
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hv1, mul_one]
      rw [mul_left_comm, ← sq, hsq, mul_comm]
    have hlt : (1 - 1 / n) * lam2 < lam2 := by
      have : 0 < (1 / n) * lam2 := mul_pos (one_div_pos.mpr hn_pos) hlam2_pos
      linarith
    exact ⟨x, hx1, hx0, hxq, hxq ▸ hlt⟩

/-- **Counterexample to line 272**: on `witnessHypergraph` (`Fin 3`, `c_2 = 1, c_3 = 1/3`), there
exists a unit vector `x` (`‖x‖₂ = 1`) satisfying the printed constraint `x' 1 = 1` whose quadratic
form `x' L x = 4 / 3` is strictly smaller than `λ₂ = 2`. -/
theorem exists_unit_dotProduct_one_quadForm_lt_fiedlerEigenvalue :
    HasEdgeCardRange witnessHypergraph 3 ∧
    SpectralConnectedAssump witnessHypergraph 3 witnessWeights ∧
    ∃ x : Fin 3 → ℝ,
      x ⬝ᵥ x = 1 ∧
      x ⬝ᵥ (1 : Fin 3 → ℝ) = 1 ∧
      x ⬝ᵥ (hypergraphLaplacian witnessHypergraph 3 witnessWeights *ᵥ x) <
        fiedlerEigenvalue witnessHypergraph 3 witnessWeights (by decide) := by
  obtain ⟨_, ⟨x, hx1, hx0, _, hlt⟩⟩ := isLeast_quadForm_of_dotProduct_one_eq_one
    witnessWeights_nonneg binarizedGraph_witnessHypergraph_connected (by decide)
  exact ⟨witnessHypergraph_hasEdgeCardRange, witnessSpectralConnectedAssump, x, hx1, hx0, hlt⟩

/-- **Counterexample to line 362**: on `witnessHypergraph`, there exists a unit complex vector
`ψ : Fin 3 → ℂ` satisfying the printed constraint `ψᴴ 1 = 1` whose quadratic form `Re(ψᴴ L ψ)` is
strictly smaller than `λ₂ = 2`. -/
theorem exists_unit_complex_dotProduct_one_reQuadForm_lt_fiedlerEigenvalue :
    HasEdgeCardRange witnessHypergraph 3 ∧
    SpectralConnectedAssump witnessHypergraph 3 witnessWeights ∧
    ∃ ψ : Fin 3 → ℂ,
      (∑ i : Fin 3, ‖ψ i‖ ^ 2) = 1 ∧
      (∑ i : Fin 3, star (ψ i)) = 1 ∧
      Complex.re (star ψ ⬝ᵥ
        ((hypergraphLaplacian witnessHypergraph 3 witnessWeights).map (algebraMap ℝ ℂ) *ᵥ ψ)) <
        fiedlerEigenvalue witnessHypergraph 3 witnessWeights (by decide) := by
  obtain ⟨hrange, hassump, x, hx1, hx0, hxq⟩ :=
    exists_unit_dotProduct_one_quadForm_lt_fiedlerEigenvalue
  refine ⟨hrange, hassump, fun i ↦ (x i : ℂ), ?_, ?_, ?_⟩
  · simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hx1
  · apply Complex.ext
    · simpa [dotProduct, Complex.re_sum] using hx0
    · simp [Complex.im_sum]
  · have hre : Complex.re (star (fun i ↦ (x i : ℂ)) ⬝ᵥ
        ((hypergraphLaplacian witnessHypergraph 3 witnessWeights).map (algebraMap ℝ ℂ) *ᵥ
          (fun i ↦ (x i : ℂ)))) =
        x ⬝ᵥ (hypergraphLaplacian witnessHypergraph 3 witnessWeights *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp
    rwa [hre]

/-- Concrete 4-vertex mixed dyadic–quadruadic hypergraph on `Fin 4` with edges
`{0, 1}`, `{2, 3}`, and `{0, 1, 2, 3}` for refuting the unqualified unit-circle
non-proportionality claim (`main.tex:364-366`) when `|V|` is even. -/
def evenCardWitnessHypergraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {({0, 1} : Set (Fin 4)), {2, 3}, {0, 1, 2, 3}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Weights `c_2 = 1`, `c_4 = 1` (`c_t = 0` otherwise) on `evenCardWitnessHypergraph`. -/
def evenCardWitnessWeights (t : ℕ) : ℝ :=
  if t = 2 ∨ t = 4 then 1 else 0

private lemma evenCardWitnessHypergraph_edgeFinset :
    evenCardWitnessHypergraph.edgeFinset =
      ({({0, 1} : Finset (Fin 4)), {2, 3}, {0, 1, 2, 3}} : Finset (Finset (Fin 4))) := by
  ext R
  rw [Hypergraph.mem_edgeFinset]
  simp only [evenCardWitnessHypergraph, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_insert, Finset.mem_singleton]
  constructor <;> rintro (h | h | h)
  · left; exact Finset.coe_injective (by simpa using h)
  · right; left; exact Finset.coe_injective (by simpa using h)
  · right; right; exact Finset.coe_injective (by simpa using h)
  · left; subst h; simp
  · right; left; subst h; simp
  · right; right; subst h; simp

private lemma evenCardWitness_adj2_ne {i j : Fin 4} (hij : i ≠ j) :
    orderAdjMatrix evenCardWitnessHypergraph 2 i j =
      (![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]] :
        Matrix (Fin 4) (Fin 4) ℝ) i j := by
  rw [orderAdjMatrix_of_ne evenCardWitnessHypergraph 2 hij, evenCardWitnessHypergraph_edgeFinset]
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | simp [Finset.filter_insert, Finset.filter_singleton]

private lemma evenCardWitness_adj2 (i j : Fin 4) :
    orderAdjMatrix evenCardWitnessHypergraph 2 i j =
      (![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]] :
        Matrix (Fin 4) (Fin 4) ℝ) i j := by
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> simp [orderAdjMatrix_self]
  · exact evenCardWitness_adj2_ne hij

private lemma evenCardWitness_adj4_ne {i j : Fin 4} (hij : i ≠ j) :
    orderAdjMatrix evenCardWitnessHypergraph 4 i j =
      (![![0, 1, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]] :
        Matrix (Fin 4) (Fin 4) ℝ) i j := by
  rw [orderAdjMatrix_of_ne evenCardWitnessHypergraph 4 hij, evenCardWitnessHypergraph_edgeFinset]
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | simp [Finset.filter_insert, Finset.filter_singleton]

private lemma evenCardWitness_adj4 (i j : Fin 4) :
    orderAdjMatrix evenCardWitnessHypergraph 4 i j =
      (![![0, 1, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]] :
        Matrix (Fin 4) (Fin 4) ℝ) i j := by
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> simp [orderAdjMatrix_self]
  · exact evenCardWitness_adj4_ne hij

private lemma hypergraphLaplacian_evenCardWitnessHypergraph_apply (i j : Fin 4) :
    hypergraphLaplacian evenCardWitnessHypergraph 4 evenCardWitnessWeights i j =
      (![![4, -2, -1, -1],
         ![-2, 4, -1, -1],
         ![-1, -1, 4, -2],
         ![-1, -1, -2, 4]] : Matrix (Fin 4) (Fin 4) ℝ) i j := by
  have hIcc : (Finset.Icc 2 4 : Finset ℕ) = {2, 3, 4} := by decide
  rw [hypergraphLaplacian_def, hIcc]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, evenCardWitnessWeights,
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton]
  norm_num
  fin_cases i <;> fin_cases j <;>
    (first
      | (rw [orderLaplacian_apply_self, orderLaplacian_apply_self];
         simp [Fin.sum_univ_four, evenCardWitness_adj2, evenCardWitness_adj4])
      | (rw [orderLaplacian_apply_of_ne _ _ (by decide),
           orderLaplacian_apply_of_ne _ _ (by decide)];
         simp [evenCardWitness_adj2, evenCardWitness_adj4])) <;>
    norm_num

private lemma quadForm_evenCardWitnessHypergraph (x : Fin 4 → ℝ) :
    x ⬝ᵥ (hypergraphLaplacian evenCardWitnessHypergraph 4 evenCardWitnessWeights *ᵥ x) =
      2 * (x 0 - x 1) ^ 2 + 2 * (x 2 - x 3) ^ 2 +
        (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 + (x 1 - x 2) ^ 2 + (x 1 - x 3) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four,
    hypergraphLaplacian_evenCardWitnessHypergraph_apply]
  simp
  ring

/-- **Counterexample to the unqualified unit-circle non-proportionality claim
(`main.tex:364-366`)**: on `evenCardWitnessHypergraph` (`Fin 4`, edges
`{{0, 1}, {2, 3}, {0, 1, 2, 3}}`, weights `c_2 = c_4 = 1`), all standing and Section 3–4
hypotheses hold (`HasEdgeCardRange`, `SpectralConnectedAssump` with simple `λ₂ = 4 < λ₃ = 6`,
and `3 ≤ Fintype.card (Fin 4)`), yet `fiedlerVector` is proportional (`± 1 / 2`) to
`j ↦ Complex.exp (θ j * Complex.I)` for `θ = ![0, 0, Real.pi, Real.pi] ∈ [0, 2π)^4`. -/
theorem exists_even_card_fiedlerVector_eq_const_mul_exp :
    HasEdgeCardRange evenCardWitnessHypergraph 4 ∧
    SpectralConnectedAssump evenCardWitnessHypergraph 4 evenCardWitnessWeights ∧
    (∃ (α : ℂ) (θ : Fin 4 → ℝ),
      (∀ j : Fin 4, θ j ∈ Set.Ico 0 (2 * Real.pi)) ∧
      ∀ j : Fin 4,
        (fiedlerVector evenCardWitnessHypergraph 4 evenCardWitnessWeights (by decide) j : ℂ) =
          α * Complex.exp ((θ j : ℂ) * Complex.I)) := by
  have hrange : HasEdgeCardRange evenCardWitnessHypergraph 4 := by
    rw [hasEdgeCardRange_def]
    intro e he
    simp only [evenCardWitnessHypergraph, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · rw [show ({0, 1} : Set (Fin 4)) = (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) by simp,
        Set.ncard_coe_finset]; decide
    · rw [show ({2, 3} : Set (Fin 4)) = (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) by simp,
        Set.ncard_coe_finset]; decide
    · rw [show ({0, 1, 2, 3} : Set (Fin 4)) =
          (({0, 1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) by simp,
        Set.ncard_coe_finset]; decide
  have hw : ∀ t ∈ Finset.Icc 2 4, 0 ≤ evenCardWitnessWeights t := by
    intro t _
    dsimp only [evenCardWitnessWeights]
    split_ifs <;> norm_num
  have hconn : (binarizedGraph evenCardWitnessHypergraph 4 evenCardWitnessWeights).Connected :=
    { preconnected := fun i j ↦ by
        by_cases hij : i = j
        · subst hij; exact SimpleGraph.Reachable.refl _
        · refine SimpleGraph.Adj.reachable ?_
          rw [binarizedGraph_adj, hypergraphLaplacian_evenCardWitnessHypergraph_apply]
          fin_cases i <;> fin_cases j <;> simp_all
      nonempty := ⟨0⟩ }
  have hlam2 : fiedlerEigenvalue evenCardWitnessHypergraph 4 evenCardWitnessWeights (by decide) =
    4 := by
    apply le_antisymm
    · let w : Fin 4 → ℝ := ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)]
      have hw1 : w ⬝ᵥ w = 1 := by
        simp [w, dotProduct, Fin.sum_univ_four]
        norm_num
      have hw0 : w ⬝ᵥ (1 : Fin 4 → ℝ) = 0 := by
        simp [w, dotProduct, Fin.sum_univ_four]
      have hwq :
          w ⬝ᵥ (hypergraphLaplacian evenCardWitnessHypergraph 4 evenCardWitnessWeights *ᵥ w) =
            4 := by
        rw [quadForm_evenCardWitnessHypergraph]
        simp [w]
        norm_num
      calc fiedlerEigenvalue evenCardWitnessHypergraph 4 evenCardWitnessWeights (by decide)
          ≤ w ⬝ᵥ (hypergraphLaplacian evenCardWitnessHypergraph 4 evenCardWitnessWeights *ᵥ w) :=
            fiedlerEigenvalue_le_quadForm_of_orth_one hw (by decide) hw1 hw0
        _ = 4 := hwq
    · have hv1 :=
        fiedlerVector_dotProduct_self evenCardWitnessHypergraph 4 evenCardWitnessWeights (by decide)
      have hv0 := fiedlerVector_dotProduct_one hw hconn (by decide)
      have hq :=
        quadForm_fiedlerVector evenCardWitnessHypergraph 4 evenCardWitnessWeights (by decide)
      set v := fiedlerVector evenCardWitnessHypergraph 4 evenCardWitnessWeights (by decide)
      have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by
        simpa [dotProduct, Fin.sum_univ_four, add_assoc] using hv0
      have hnorm : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_four, sq, add_assoc] using hv1
      have hq' :
          2 * (v 0 - v 1) ^ 2 + 2 * (v 2 - v 3) ^ 2 +
            (v 0 - v 2) ^ 2 + (v 0 - v 3) ^ 2 + (v 1 - v 2) ^ 2 + (v 1 - v 3) ^ 2 =
            fiedlerEigenvalue evenCardWitnessHypergraph 4 evenCardWitnessWeights (by decide) := by
        rw [← hq, quadForm_evenCardWitnessHypergraph]
      nlinarith [sq_nonneg (v 0 + v 1 + v 2 + v 3), sq_nonneg (v 0 - v 1), sq_nonneg (v 2 - v 3)]
  have hassump : SpectralConnectedAssump evenCardWitnessHypergraph 4 evenCardWitnessWeights :=
    { connected := hconn
      weights_nonneg := hw
      two_le_card := by decide
      fiedler_simple := fun h3 ↦ by
        set L := hypergraphLaplacian evenCardWitnessHypergraph 4 evenCardWitnessWeights
        have hL : L.IsHermitian :=
          isHermitian_hypergraphLaplacian evenCardWitnessHypergraph 4 evenCardWitnessWeights
        let u₁ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
        let u₂ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)]
        let u₃ : EuclideanSpace ℝ (Fin 4) :=
          WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0, 0]
        let u₄ : EuclideanSpace ℝ (Fin 4) :=
          WithLp.toLp 2 ![0, 0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
          rw [← mul_inv, ← sq, hsq2, one_div]
        let b0 : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![u₄, u₃, u₂, u₁]
        have hb0_orth : Orthonormal ℝ b0 := by
          rw [orthonormal_iff_ite]
          intro i j
          fin_cases i <;> fin_cases j <;>
            simp only [b0, u₁, u₂, u₃, u₄, PiLp.inner_apply, Fin.sum_univ_four,
              RCLike.inner_apply, conj_trivial] <;>
            norm_num [hinv2]
        have hb0_span : ⊤ ≤ Submodule.span ℝ (Set.range b0) :=
          le_of_eq (hb0_orth.linearIndependent.span_eq_top_of_card_eq_finrank
            (by simp [finrank_euclideanSpace])).symm
        let b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
          OrthonormalBasis.mk hb0_orth hb0_span
        have hT : L.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hL
        let μ : Fin 4 → ℝ := ![6, 6, 4, 0]
        have hμ_anti : Antitone μ := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all [μ, Fin.le_def] <;> norm_num
        have heig_b : ∀ r : Fin 4, L.toEuclideanLin (b r) = (μ r : ℝ) • b r := fun r ↦ by
          ext v
          have hcoe : (b r : EuclideanSpace ℝ (Fin 4)) = b0 r :=
            congrFun (OrthonormalBasis.coe_mk hb0_orth hb0_span) r
          rw [hcoe]
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_four, L, hypergraphLaplacian_evenCardWitnessHypergraph_apply,
            PiLp.smul_apply, smul_eq_mul]
          fin_cases r <;> fin_cases v <;>
            simp [b0, u₁, u₂, u₃, u₄, μ] <;>
            ring
        have heig_eq := hT.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace b hμ_anti heig_b
        have hlam2_eq :
            hL.eigenvaluesInc ⟨1, Nat.lt_of_lt_of_le (by decide) h3⟩ = 4 := by
          rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀]
          have h2 : hT.eigenvalues finrank_euclideanSpace ⟨2, by decide⟩ = 4 :=
            (congrFun heig_eq ⟨2, by decide⟩).trans rfl
          have hrev :
              (⟨1, Nat.lt_of_lt_of_le (by decide) h3⟩ : Fin (Fintype.card (Fin 4))).rev =
                ⟨2, by decide⟩ := by
            ext; simp
          rwa [hrev]
        have hlam3_eq : hL.eigenvaluesInc ⟨2, h3⟩ = 6 := by
          rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀]
          have h1 : hT.eigenvalues finrank_euclideanSpace ⟨1, by decide⟩ = 6 :=
            (congrFun heig_eq ⟨1, by decide⟩).trans rfl
          have hrev :
              (⟨2, h3⟩ : Fin (Fintype.card (Fin 4))).rev = ⟨1, by decide⟩ := by
            ext; simp
          rwa [hrev]
        rw [hlam2_eq, hlam3_eq]
        norm_num }
  refine ⟨hrange, hassump, ?_⟩
  let u : Fin 4 → ℝ := ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)]
  have hu1 : u ⬝ᵥ u = 1 := by
    simp [u, dotProduct, Fin.sum_univ_four]
    norm_num
  have hu_eig :
      hypergraphLaplacian evenCardWitnessHypergraph 4 evenCardWitnessWeights *ᵥ u =
        fiedlerEigenvalue evenCardWitnessHypergraph 4 evenCardWitnessWeights (by decide) • u := by
    rw [hlam2]
    ext i
    fin_cases i <;>
      simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        hypergraphLaplacian_evenCardWitnessHypergraph_apply] <;>
      norm_num
  have hsign := eq_or_eq_neg_fiedlerVector_of_mulVec_eq hassump hu1 hu_eig
  let θ : Fin 4 → ℝ := ![0, 0, Real.pi, Real.pi]
  have hθ_mem : ∀ j : Fin 4, θ j ∈ Set.Ico 0 (2 * Real.pi) := fun j ↦ by
    fin_cases j
    · exact ⟨le_rfl, by positivity⟩
    · exact ⟨le_rfl, by positivity⟩
    · exact ⟨Real.pi_pos.le, by dsimp [θ]; linarith [Real.pi_pos]⟩
    · exact ⟨Real.pi_pos.le, by dsimp [θ]; linarith [Real.pi_pos]⟩
  rcases hsign with huv | huv
  · refine ⟨(1 / 2 : ℂ), θ, hθ_mem, fun j ↦ ?_⟩
    rw [← huv]
    fin_cases j <;> simp [u, θ]
  · refine ⟨(-(1 / 2) : ℂ), θ, hθ_mem, fun j ↦ ?_⟩
    have hv_eq : fiedlerVector evenCardWitnessHypergraph 4 evenCardWitnessWeights (by decide) =
      -u :=
      neg_eq_iff_eq_neg.mp huv.symm
    rw [hv_eq]
    fin_cases j <;> simp [u, θ]

end DiscrepancyCounterexamples

/-! ### 3. Balanced Cardinality Weights and Canonical Discrete Alphabets -/

section BalancedAndAlphabets

/-- Balanced cardinality weight `c_t = 1 / (t * (t - 1))` from line 212 of `main.tex`. -/
noncomputable def balancedOrderWeight (t : ℕ) : ℝ :=
  1 / ((t : ℝ) * ((t : ℝ) - 1))

/-- `balancedOrderWeight t` is strictly positive for every `2 ≤ t`. -/
theorem balancedOrderWeight_pos {t : ℕ} (ht : 2 ≤ t) : 0 < balancedOrderWeight t := by
  rw [balancedOrderWeight]
  have ht1 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  exact div_pos zero_lt_one (mul_pos (by linarith) (by linarith))

/-- `balancedOrderWeight t` is non-negative for every `2 ≤ t`. -/
theorem balancedOrderWeight_nonneg {t : ℕ} (ht : 2 ≤ t) : 0 ≤ balancedOrderWeight t :=
  (balancedOrderWeight_pos ht).le

/-- Canonical linear discrete alphabet `{1, 2, ..., n}` on `Fin n` (lines 192 and 426). -/
noncomputable def linearGridAlphabet (n : ℕ) : Fin n → ℝ :=
  fun i ↦ (i : ℝ) + 1

/-- `linearGridAlphabet n` assigns distinct real positions to distinct vertices. -/
theorem linearGridAlphabet_injective (n : ℕ) : Function.Injective (linearGridAlphabet n) := by
  intro i j hij
  have hval : (i : ℝ) = (j : ℝ) := by
    dsimp only [linearGridAlphabet] at hij; linarith
  exact Fin.ext (Nat.cast_injective hval)

/-- Canonical equally-spaced periodic angle alphabet `{2π k / n}_{k=0}^{n-1}` in `[0, 2π)` on
`Fin n` (lines 427–428). -/
noncomputable def periodicGridAlphabet (n : ℕ) : Fin n → ℝ :=
  fun i ↦ 2 * Real.pi * (i : ℝ) / n

/-- For `0 < n`, every angle in `periodicGridAlphabet n` lies in `[0, 2π)`. -/
theorem periodicGridAlphabet_mem_Ico {n : ℕ} (hn : 0 < n) (i : Fin n) :
    periodicGridAlphabet n i ∈ Set.Ico 0 (2 * Real.pi) := by
  dsimp only [periodicGridAlphabet]
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hi_lt : (i : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.2
  refine ⟨div_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hn'.le, ?_⟩
  rw [div_lt_iff₀ hn']
  nlinarith [Real.pi_pos]

/-- `periodicGridAlphabet n` assigns distinct angles to distinct vertices. -/
theorem periodicGridAlphabet_injective (n : ℕ) : Function.Injective (periodicGridAlphabet n) := by
  intro i j hij
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only [periodicGridAlphabet] at hij
    field_simp [hn'] at hij
    exact Fin.ext (Nat.cast_injective hij)

/-- Theorem 5.1 instantiated on the canonical linear grid `{1, ..., n}` (`Fin n`). -/
theorem isMinOn_totalLinearIncoherence_grid_iff_isMaxOn_logLikelihood {n : ℕ}
    {G : Hypergraph (Fin n)} {T : ℕ} (hT : HasEdgeCardRange G T) {γ : ℝ} (hγ : 0 < γ)
    (c : ℕ → ℝ) {x : Fin n → ℝ} (hx : x ∈ permConstraintSet (linearGridAlphabet n)) :
    IsMinOn (totalLinearIncoherence G T c) (permConstraintSet (linearGridAlphabet n)) x ↔
      IsMaxOn (hypergraphLogLikelihood G T γ c linearIncoherence)
        (permConstraintSet (linearGridAlphabet n)) x :=
  isMinOn_totalLinearIncoherence_iff_isMaxOn_logLikelihood hT hγ c hx

/-- Theorem 5.1 instantiated on the canonical periodic grid `{2π k / n}` (`Fin n`). -/
theorem isMinOn_totalPeriodicIncoherence_grid_iff_isMaxOn_logLikelihood {n : ℕ}
    {G : Hypergraph (Fin n)} {T : ℕ} (hT : HasEdgeCardRange G T) {γ : ℝ} (hγ : 0 < γ)
    (c : ℕ → ℝ) {θ : Fin n → ℝ} (hθ : θ ∈ permConstraintSet (periodicGridAlphabet n)) :
    IsMinOn (totalPeriodicIncoherence G T c) (permConstraintSet (periodicGridAlphabet n)) θ ↔
      IsMaxOn (hypergraphLogLikelihood G T γ c periodicIncoherence)
        (permConstraintSet (periodicGridAlphabet n)) θ :=
  isMinOn_totalPeriodicIncoherence_iff_isMaxOn_logLikelihood hT hγ c hθ

/-- Non-vacuity witness for Remark 3.1 (`higherDimLinearSpectralEmbedding`) and Algorithm 3
(`prefersLinearModel_or_prefersPeriodicModel_or_eq`) on `witnessHypergraph`. -/
theorem witness_remark3_1_and_algo3_nonvacuous :
    (∀ l : Fin 2, (fun i ↦ higherDimLinearSpectralEmbedding witnessHypergraph 3
      witnessWeights (by decide) i l) ⬝ᵥ (1 : Fin 3 → ℝ) = 0) ∧
    (totalHigherDimLinearIncoherence witnessHypergraph 3 witnessWeights
      (higherDimLinearSpectralEmbedding (d := 2) witnessHypergraph 3 witnessWeights
        (by decide)) = 12) ∧
    (prefersLinearModel witnessHypergraph 3 witnessWeights (by decide) ∨
      prefersPeriodicModel witnessHypergraph 3 witnessWeights (by decide) ∨
      linearModelMaxLogLikelihood witnessHypergraph 3 witnessWeights (by decide) =
        periodicModelMaxLogLikelihood witnessHypergraph 3 witnessWeights (by decide)) := by
  refine ⟨fun l ↦ higherDimLinearSpectralEmbedding_dotProduct_one witnessWeights_nonneg
      binarizedGraph_witnessHypergraph_connected (by decide) l, ?_,
    prefersLinearModel_or_prefersPeriodicModel_or_eq witnessHypergraph 3 witnessWeights (by decide)⟩
  rw [totalHigherDimLinearIncoherence_embedding_eq, Fin.sum_univ_two]
  have h1 : (isHermitian_hypergraphLaplacian witnessHypergraph 3 witnessWeights).eigenvaluesInc
      ⟨↑(0 : Fin 2) + 1, by decide⟩ = 2 := by
    have h1' := fiedlerEigenvalue_witnessHypergraph
    rw [fiedlerEigenvalue_def] at h1'
    simpa only [Fin.val_zero, zero_add] using h1'
  have h2 : (isHermitian_hypergraphLaplacian witnessHypergraph 3 witnessWeights).eigenvaluesInc
      ⟨↑(1 : Fin 2) + 1, by decide⟩ = 4 := by
    have h2' := thirdEigenvalue_witnessHypergraph
    rw [thirdEigenvalue_def] at h2'
    simpa only [Fin.val_one] using h2'
  rw [h1, h2]
  norm_num

/-- Concrete 4-vertex path hypergraph on `Fin 4` with dyadic edges `{0, 1}`, `{1, 2}`, `{2, 3}`
for witnessing interior positive-`γ` MLE existence
(`exists_pos_hasDerivAt_hypergraphLogLikelihood_zero`). -/
def path4Hypergraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {({0, 1} : Set (Fin 4)), {1, 2}, {2, 3}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Non-vacuous interior MLE witness on `path4Hypergraph` (`Fin 4`, `T = 2`, `c ≡ 1`) with
`x = linearGridAlphabet 4`: observed total incoherence `6` satisfies `0 < 6 < (1 / 2) * 40`,
yielding a unique positive stationary maximizer `γ₀ > 0` attaining `maxLogLikelihood`. -/
theorem exists_mle_witness_path4 :
    HasEdgeCardRange path4Hypergraph 2 ∧
    totalLinearIncoherence path4Hypergraph 2 (fun _ ↦ 1) (linearGridAlphabet 4) = 6 ∧
    (∑ R ∈ candidateEdges (Fin 4) 2, (1 : ℝ) * linearIncoherence (linearGridAlphabet 4) R) = 40 ∧
    ∃! γ₀ : ℝ, 0 < γ₀ ∧
      HasDerivAt (fun γ' ↦ hypergraphLogLikelihood path4Hypergraph 2 γ' (fun _ ↦ 1)
        linearIncoherence (linearGridAlphabet 4)) 0 γ₀ ∧
      maxLogLikelihood path4Hypergraph 2 (fun _ ↦ 1) linearIncoherence (linearGridAlphabet 4) =
        hypergraphLogLikelihood path4Hypergraph 2 γ₀ (fun _ ↦ 1) linearIncoherence
          (linearGridAlphabet 4) := by
  have hT : HasEdgeCardRange path4Hypergraph 2 := by
    rw [hasEdgeCardRange_def]
    intro e he
    simp only [path4Hypergraph, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · rw [show ({0, 1} : Set (Fin 4)) = (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) by simp,
        Set.ncard_coe_finset]; decide
    · rw [show ({1, 2} : Set (Fin 4)) = (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) by simp,
        Set.ncard_coe_finset]; decide
    · rw [show ({2, 3} : Set (Fin 4)) = (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) by simp,
        Set.ncard_coe_finset]; decide
  have hEdge : path4Hypergraph.edgeFinset =
      ({({0, 1} : Finset (Fin 4)), {1, 2}, {2, 3}} : Finset (Finset (Fin 4))) := by
    ext R
    rw [Hypergraph.mem_edgeFinset]
    simp only [path4Hypergraph, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor <;> rintro (h | h | h)
    · left; exact Finset.coe_injective (by simpa using h)
    · right; left; exact Finset.coe_injective (by simpa using h)
    · right; right; exact Finset.coe_injective (by simpa using h)
    · left; subst h; simp
    · right; left; subst h; simp
    · right; right; subst h; simp
  have hCand : candidateEdges (Fin 4) 2 =
      ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} :
        Finset (Finset (Fin 4))) := by
    rw [candidateEdges_def]
    decide
  have hinc : ∀ a b : Fin 4, a ≠ b →
      linearIncoherence (linearGridAlphabet 4) {a, b} = 2 * ((a : ℝ) - (b : ℝ)) ^ 2 := by
    intro a b hab
    rw [linearIncoherence_def, Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab]
    simp only [linearGridAlphabet]
    ring
  have hobs : totalLinearIncoherence path4Hypergraph 2 (fun _ ↦ 1) (linearGridAlphabet 4) = 6 := by
    rw [totalLinearIncoherence_def, totalIncoherence_eq_sum_edges hT, hEdge]
    simp only [one_mul]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hinc 0 1 (by decide), hinc 1 2 (by decide), hinc 2 3 (by decide)]
    norm_num
  have hsum : (∑ R ∈ candidateEdges (Fin 4) 2,
      (1 : ℝ) * linearIncoherence (linearGridAlphabet 4) R) = 40 := by
    rw [hCand]
    simp only [one_mul]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      hinc 0 1 (by decide), hinc 0 2 (by decide), hinc 0 3 (by decide),
      hinc 1 2 (by decide), hinc 1 3 (by decide), hinc 2 3 (by decide)]
    norm_num
  have hobs' : totalIncoherence path4Hypergraph 2 (fun _ ↦ 1) linearIncoherence
      (linearGridAlphabet 4) = 6 := by
    rw [← totalLinearIncoherence_def]
    exact hobs
  obtain ⟨γ₀, ⟨hγ₀_pos, hγ₀_deriv⟩, hγ₀_uniq⟩ :=
    exists_pos_hasDerivAt_hypergraphLogLikelihood_zero hT (fun _ ↦ 1) linearIncoherence
      (linearGridAlphabet 4) (by linarith) (by linarith)
  refine ⟨hT, hobs, hsum, γ₀, ⟨hγ₀_pos, hγ₀_deriv,
    maxLogLikelihood_eq_of_hasDerivAt_zero path4Hypergraph 2 (fun _ ↦ 1) linearIncoherence
      (linearGridAlphabet 4) hγ₀_pos hγ₀_deriv⟩, ?_⟩
  rintro γ₁ ⟨hγ₁_pos, hγ₁_deriv, -⟩
  exact hγ₀_uniq γ₁ ⟨hγ₁_pos, hγ₁_deriv⟩

end BalancedAndAlphabets

end Papers.arxiv_2207_13895
