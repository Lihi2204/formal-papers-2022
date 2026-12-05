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

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Papers.arxiv_2207_13895.Defs
public import Papers.arxiv_2207_13895.LaplacianDefs

import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Linear Hypergraph Spectral Embedding

Formalizes Section 3 of Gong, Higham, and Zygalakis
(`arXiv:2207.13895v1`): Proposition 3.1, Assumption 3.1, links from `λ₂` to
`SimpleGraph.WeightedGraph.algebraicConnectivity` and `SimpleGraph.algebraicConnectivity`,
Rayleigh–Ritz on `1ᗮ`, uniqueness up to sign under simplicity of `λ₂`, Algorithm 1, and Remark
3.1 on
`d`-dimensional embeddings (extending the 1D centering `x' 1 = 0` and unit-norm constraints of
Section 3 to orthonormal frames).
-/

public section

namespace Papers.arxiv_2207_13895

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Proposition 3.1 and Remark 3.1: Linear Quadratic Form Identities -/

section LinearQuadForm

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_orderAdjMatrix_mul_sq (G : Hypergraph V) {T t : ℕ}
    (ht2 : 2 ≤ t) (htT : t ≤ T) (x : V → ℝ) :
    ∑ i : V, ∑ j : V, orderAdjMatrix G t i j * (x i - x j) ^ 2 =
      ∑ R ∈ candidateEdges V T with R.card = t, edgeIndicator G R * linearIncoherence x R := by
  calc ∑ i : V, ∑ j : V, orderAdjMatrix G t i j * (x i - x j) ^ 2
      = ∑ i : V, ∑ j : V, ∑ R ∈ candidateEdges V T with R.card = t,
          edgeIndicator G R * (if i ∈ R then 1 else 0) * (if j ∈ R then 1 else 0) *
            (x i - x j) ^ 2 := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          by_cases hij : i = j
          · subst hij; simp
          · rw [orderAdjMatrix_of_ne_eq_sum G ht2 htT hij, Finset.sum_mul]
    _ = ∑ R ∈ candidateEdges V T with R.card = t, ∑ i : V, ∑ j : V,
          edgeIndicator G R * (if i ∈ R then 1 else 0) * (if j ∈ R then 1 else 0) *
            (x i - x j) ^ 2 := by
              rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    _ = ∑ R ∈ candidateEdges V T with R.card = t, edgeIndicator G R * linearIncoherence x R := by
        have hfilt : ∀ R : Finset V, Finset.univ.filter (fun i : V ↦ i ∈ R) = R :=
          fun _ ↦ by ext; simp
        refine Finset.sum_congr rfl fun R _ ↦ ?_
        rw [linearIncoherence_def]; simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
        simp_rw [ite_mul, one_mul, zero_mul]; rw [← Finset.sum_filter, hfilt]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_filter, hfilt]

/-- **Proposition 3.1**:
`x ⬝ᵥ (L *ᵥ x) = (1 / 2) * η_lin(G, x)`. -/
theorem quadForm_hypergraphLaplacian (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (x : V → ℝ) :
    x ⬝ᵥ (hypergraphLaplacian G T c *ᵥ x) = (1 / 2 : ℝ) * totalLinearIncoherence G T c x := by
  rw [hypergraphLaplacian_def, Matrix.sum_mulVec, dotProduct_sum]
  simp_rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, orderLaplacian_quadForm]
  rw [totalLinearIncoherence_def, totalIncoherence_def, ← Finset.sum_fiberwise_of_maps_to
    (s := candidateEdges V T) (t := Finset.Icc 2 T) (g := Finset.card)
    (fun R hR ↦ Finset.mem_Icc.mpr (mem_candidateEdges.mp hR)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_; obtain ⟨ht2, htT⟩ := Finset.mem_Icc.mp ht
  rw [sum_orderAdjMatrix_mul_sq G ht2 htT x, ← mul_assoc, mul_comm (c t), mul_assoc, Finset.mul_sum]
  congr 1; exact Finset.sum_congr (M :=
    ℝ) rfl fun R hR ↦ by rw [(Finset.mem_filter.mp hR).2, mul_assoc]

/-- Edge-sum corollary of Proposition 3.1 when `HasEdgeCardRange G T`. -/
theorem quadForm_hypergraphLaplacian_eq_half_sum_edges {G : Hypergraph V} {T : ℕ}
    (hT : HasEdgeCardRange G T) (c : ℕ → ℝ) (x : V → ℝ) :
    x ⬝ᵥ (hypergraphLaplacian G T c *ᵥ x) =
      (1 / 2 : ℝ) * ∑ R ∈ G.edgeFinset, c R.card * linearIncoherence x R := by
  rw [quadForm_hypergraphLaplacian, totalLinearIncoherence_def, totalIncoherence_eq_sum_edges hT]

/-- **Remark 3.1**: summing the coordinate quadratic
forms of `X : V → EuclideanSpace ℝ (Fin d)` recovers `(1 / 2) * η_lin^{(d)}(G, X)`. -/
theorem sum_quadForm_hypergraphLaplacian_eq_half_totalHigherDim {d : ℕ}
    (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (X : V → EuclideanSpace ℝ (Fin d)) :
    ∑ l : Fin d, (fun i ↦ X i l) ⬝ᵥ (hypergraphLaplacian G T c *ᵥ (fun i ↦ X i l)) =
      (1 / 2 : ℝ) * totalHigherDimLinearIncoherence G T c X := by
  simp_rw [quadForm_hypergraphLaplacian, totalHigherDimLinearIncoherence_def,
    totalLinearIncoherence_def, totalIncoherence_def, higherDimLinearIncoherence_def,
    linearIncoherence_def, ← Finset.mul_sum]
  congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun R _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]; congr 2
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun l _ ↦ by simp [Real.norm_eq_abs,
    sq_abs]

end LinearQuadForm

/-! ### 2. Assumption 3.1: Connectedness and Nullspace of `L` -/

section Connectedness

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def laplacianBasis (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) :
    OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_hypergraphLaplacian G T c)).eigenvectorBasis finrank_euclideanSpace

private lemma laplacianBasis_def (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) :
    laplacianBasis G T c = (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_hypergraphLaplacian G T c)).eigenvectorBasis finrank_euclideanSpace := rfl

private lemma quadForm_hypergraphLaplacian_eq_half_sum_offDiag
    (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (x : V → ℝ) :
    x ⬝ᵥ (hypergraphLaplacian G T c *ᵥ x) = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
      (if i = j then 0 else -hypergraphLaplacian G T c i j) * (x i - x j) ^ 2 := by
  conv_lhs => rw [hypergraphLaplacian_def, Matrix.sum_mulVec, dotProduct_sum]
  simp_rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, orderLaplacian_quadForm]
  have hpull : ∀ t : ℕ, c t * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V, orderAdjMatrix G t i j *
      (x i - x j) ^ 2) = (1 / 2 : ℝ) * (c t * ∑ i : V, ∑ j : V, orderAdjMatrix G t i j *
      (x i - x j) ^ 2) := fun _ ↦ by ring
  simp_rw [hpull]; rw [← Finset.mul_sum]; congr 1
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), hypergraphLaplacian_apply_of_ne G T c hij,
      neg_neg, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hypergraphLaplacian_mulVec_laplacianBasis
    (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (k : Fin (Fintype.card V)) :
    hypergraphLaplacian G T c *ᵥ (laplacianBasis G T c k).ofLp =
      (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc k.rev •
        (laplacianBasis G T c k).ofLp := by
  have hT : (hypergraphLaplacian G T c).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_hypergraphLaplacian G T c)
  have h := congrArg WithLp.ofLp (hT.apply_eigenvectorBasis finrank_euclideanSpace k)
  ext v; have hv := congr_fun h v
  simp only [laplacianBasis, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀, Fin.rev_rev,
    PiLp.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq] at hv ⊢; exact hv

/-- **Assumption 3.1 (kernel quadratic form)**: when `c_t ≥ 0` and `binarizedGraph G T c` is
connected, `x ⬝ᵥ (L *ᵥ x) = 0` iff `x` is constant across all vertices. -/
theorem quadForm_hypergraphLaplacian_eq_zero_iff {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hconn : (binarizedGraph G T c).Connected) (x : V → ℝ) :
    x ⬝ᵥ (hypergraphLaplacian G T c *ᵥ x) = 0 ↔ ∃ α : ℝ, x = fun _ ↦ α := by
  constructor
  · intro hq; rw [quadForm_hypergraphLaplacian_eq_half_sum_offDiag] at hq
    have hsum : ∑ i : V, ∑ j : V,
        (if i = j then 0 else -hypergraphLaplacian G T c i j) * (x i - x j) ^ 2 = 0 := by linarith
    have hnonneg : ∀ i ∈ (Finset.univ : Finset V), ∀ j ∈ (Finset.univ : Finset V),
        0 ≤ (if i = j then 0 else -hypergraphLaplacian G T c i j) * (x i - x j) ^ 2 :=
          fun i _ j _ ↦ by
      by_cases hij : i = j
      · simp [hij]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), hypergraphLaplacian_apply_of_ne G T c hij,
          neg_neg]
        exact mul_nonneg (Finset.sum_nonneg fun t ht ↦
          mul_nonneg (hc t ht) (orderAdjMatrix_nonneg G t i j)) (sq_nonneg _)
    have hadj : ∀ i j : V, (binarizedGraph G T c).Adj i j → x i = x j := fun i j hij ↦ by
      rw [binarizedGraph_adj] at hij
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦
        Finset.sum_nonneg (hnonneg u hu)).mp hsum i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (hnonneg i (Finset.mem_univ i))).mp
        hi j (Finset.mem_univ j)
      rw [ite_eq_right_iff.mpr (fun h ↦ (hij.1 h).elim)] at hj
      rcases mul_eq_zero.mp hj with h0 | hsq
      · exact (neg_ne_zero.mpr hij.2 h0).elim
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    obtain ⟨i₀⟩ := hconn.nonempty; refine ⟨x i₀, funext fun j ↦ ?_⟩
    have hreach := (SimpleGraph.reachable_iff_reflTransGen i₀ j).mp (hconn.preconnected i₀ j)
    induction hreach with | refl => rfl | tail _ hstep ih => exact (hadj _ _ hstep).symm.trans ih
  · rintro ⟨α, rfl⟩
    rw [show (fun _ : V ↦ α) = α • (1 : V → ℝ) from funext fun _ ↦ by simp,
      Matrix.mulVec_smul, hypergraphLaplacian_mulVec_one, smul_zero, dotProduct_zero]

/-- **Assumption 3.1 (kernel of `L`)**: when `c_t ≥ 0` and `binarizedGraph G T c` is connected,
`L *ᵥ x = 0` iff `x` is constant. -/
theorem hypergraphLaplacian_mulVec_eq_zero_iff {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hconn : (binarizedGraph G T c).Connected) (x : V → ℝ) :
    hypergraphLaplacian G T c *ᵥ x = 0 ↔ ∃ α : ℝ, x = fun _ ↦ α := by
  refine ⟨fun hx ↦ (quadForm_hypergraphLaplacian_eq_zero_iff hc hconn x).mp (by
    rw [hx, dotProduct_zero]), ?_⟩
  rintro ⟨α, rfl⟩; rw [show (fun _ : V ↦ α) = α • (1 : V → ℝ) from funext fun _ ↦ by simp,
    Matrix.mulVec_smul, hypergraphLaplacian_mulVec_one, smul_zero]

/-- Any real eigenvector of `hypergraphLaplacian G T c` corresponding to a nonzero eigenvalue `μ`
is orthogonal to the all-ones vector `1`. -/
theorem eigenvector_dotProduct_one_eq_zero (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    {v : V → ℝ} {μ : ℝ} (hv : hypergraphLaplacian G T c *ᵥ v = μ • v) (hμ : μ ≠ 0) :
    v ⬝ᵥ (1 : V → ℝ) = 0 := by
  have hsym : (hypergraphLaplacian G T c)ᵀ = hypergraphLaplacian G T c := by
    ext i j; simpa [Matrix.conjTranspose_apply] using
      congr_fun (congr_fun (isHermitian_hypergraphLaplacian G T c) i) j
  have hmul : μ * (v ⬝ᵥ (1 : V → ℝ)) = 0 := by
    rw [← smul_eq_mul, ← smul_dotProduct, ← hv, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← hsym, Matrix.vecMul_transpose, hypergraphLaplacian_mulVec_one, zero_dotProduct]
  exact (mul_eq_zero.mp hmul).resolve_left hμ

/-- The smallest ascending eigenvalue of `hypergraphLaplacian G T c` is `0` when `c_t ≥ 0` and
`1 ≤ Fintype.card V`. -/
theorem eigenvaluesInc_hypergraphLaplacian_zero {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hcard : 1 ≤ Fintype.card V) :
    (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc ⟨0, hcard⟩ = 0 := by
  rcases isEmpty_or_nonempty V with hempty | ⟨⟨i⟩⟩
  · exfalso; simp [Fintype.card_eq_zero] at hcard
  · have h1ne : (1 : V → ℝ) ≠ 0 := fun h ↦ by simpa using congr_fun h i
    have hle := @Matrix.IsHermitian.eigenvaluesInc_zero_le_rayleighQuotient
      _ _ _ (⟨i⟩ : Nonempty V) _ (isHermitian_hypergraphLaplacian G T c) (1 : V → ℝ) h1ne
    rw [Matrix.rayleighQuotient_def, hypergraphLaplacian_mulVec_one, dotProduct_zero,
      zero_div] at hle
    exact le_antisymm hle ((posSemidef_hypergraphLaplacian G T hc).eigenvaluesInc_nonneg ⟨0, hcard⟩)

private lemma laplacianBasis_zero_eq_const {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hconn : (binarizedGraph G T c).Connected)
    (hcard : 1 ≤ Fintype.card V) :
    ∃ α₀ : ℝ, (laplacianBasis G T c (⟨0, hcard⟩ : Fin (Fintype.card V)).rev).ofLp = fun _ ↦ α₀ := by
  refine (hypergraphLaplacian_mulVec_eq_zero_iff hc hconn _).mp ?_
  rw [hypergraphLaplacian_mulVec_laplacianBasis, Fin.rev_rev,
    @eigenvaluesInc_hypergraphLaplacian_zero V _ _ G T c hc hcard, zero_smul]

end Connectedness

/-! ### 3. Rayleigh–Ritz on `1ᗮ`, Uniqueness up to Sign, Algorithm 1, and Remark 3.1 -/

section LinearSpectralEmbedding

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The second smallest ascending eigenvalue `λ₂` of `hypergraphLaplacian G T c`. -/
noncomputable def fiedlerEigenvalue (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hcard : 2 ≤ Fintype.card V) : ℝ :=
  (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩

/-- Unfolding lemma for `fiedlerEigenvalue`. -/
lemma fiedlerEigenvalue_def (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (hcard : 2 ≤ Fintype.card V) :
    fiedlerEigenvalue G T c hcard =
      (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc
        ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩ := by unfold fiedlerEigenvalue; rfl

/-- The unit Fiedler eigenvector `v^{[2]}` corresponding to `λ₂`. -/
noncomputable def fiedlerVector (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hcard : 2 ≤ Fintype.card V) : V → ℝ :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_hypergraphLaplacian G T c)).eigenvectorBasis finrank_euclideanSpace
    (⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩ : Fin (Fintype.card V)).rev).ofLp

/-- Unfolding lemma for `fiedlerVector`. -/
lemma fiedlerVector_def (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (hcard : 2 ≤ Fintype.card V) :
    fiedlerVector G T c hcard =
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (isHermitian_hypergraphLaplacian G T c)).eigenvectorBasis finrank_euclideanSpace
        (⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩ : Fin (Fintype.card V)).rev).ofLp := by
  unfold fiedlerVector; rfl

/-- `fiedlerVector` is an eigenvector of `hypergraphLaplacian G T c` with eigenvalue `λ₂`. -/
theorem hypergraphLaplacian_mulVec_fiedlerVector (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hcard : 2 ≤ Fintype.card V) :
    hypergraphLaplacian G T c *ᵥ fiedlerVector G T c hcard =
      fiedlerEigenvalue G T c hcard • fiedlerVector G T c hcard := by
  rw [fiedlerVector_def, ← laplacianBasis_def, hypergraphLaplacian_mulVec_laplacianBasis,
    Fin.rev_rev, fiedlerEigenvalue_def]

/-- `fiedlerVector` has unit Euclidean norm (`v^{[2]} ⬝ᵥ v^{[2]} = 1`). -/
theorem fiedlerVector_dotProduct_self (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hcard : 2 ≤ Fintype.card V) : fiedlerVector G T c hcard ⬝ᵥ fiedlerVector G T c hcard = 1 := by
  set idx₁ : Fin (Fintype.card V) := ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩
  have hsq : ‖laplacianBasis G T c idx₁.rev‖ ^ 2 = 1 := by
    rw [(laplacianBasis G T c).orthonormal.1 idx₁.rev, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa [fiedlerVector_def, laplacianBasis, dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]
    using hsq

/-- `fiedlerVector` achieves the quadratic form value `λ₂`. -/
theorem quadForm_fiedlerVector (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hcard : 2 ≤ Fintype.card V) :
    fiedlerVector G T c hcard ⬝ᵥ (hypergraphLaplacian G T c *ᵥ fiedlerVector G T c hcard) =
      fiedlerEigenvalue G T c hcard := by
  rw [hypergraphLaplacian_mulVec_fiedlerVector, dotProduct_smul, smul_eq_mul,
    fiedlerVector_dotProduct_self, mul_one]

private lemma le_rev_one_of_ne_rev_zero {n : ℕ} (hn : 2 ≤ n) {i : Fin n}
    (hi : i ≠ (⟨0, by omega⟩ : Fin n).rev) : i ≤ (⟨1, by omega⟩ : Fin n).rev := by
  have hi_ne : i.1 ≠ n - 1 := fun h ↦ hi (Fin.ext (by simp [Fin.val_rev, h]))
  rw [Fin.le_def, Fin.val_rev]; have := i.2; dsimp only; omega

omit [DecidableEq V] in
private lemma exists_unit_of_ne_zero {y : V → ℝ} (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (r⁻¹ • y) ⬝ᵥ (r⁻¹ • y) = 1 := by
  have hpos : 0 < y ⬝ᵥ y := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    fun h ↦ hy (funext fun i ↦ mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp h.symm i
        (Finset.mem_univ i)))
  refine ⟨Real.sqrt (y ⬝ᵥ y), Real.sqrt_pos.mpr hpos, ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma quadForm_eq_sum_eigenvalues₀_repr (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (x : V → ℝ) :
    x ⬝ᵥ (hypergraphLaplacian G T c *ᵥ x) =
      ∑ i : Fin (Fintype.card V), (isHermitian_hypergraphLaplacian G T c).eigenvalues₀ i *
        ‖(laplacianBasis G T c).repr (WithLp.toLp 2 x) i‖ ^ 2 := by
  set hL := isHermitian_hypergraphLaplacian G T c
  have hT : (hypergraphLaplacian G T c).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hL
  set b := laplacianBasis G T c; set u : EuclideanSpace ℝ V := WithLp.toLp 2 x
  rw [show x ⬝ᵥ (hypergraphLaplacian G T c *ᵥ x) =
    ⟪(hypergraphLaplacian G T c).toEuclideanLin u, u⟫_ℝ by
    simp [u, dotProduct, PiLp.inner_apply, Matrix.toLpLin_apply]]
  conv_lhs => rw [← b.sum_repr u]
  simp only [b, laplacianBasis, map_sum, map_smul, hT.apply_eigenvectorBasis finrank_euclideanSpace,
    smul_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, RCLike.ofReal_real_eq_id, id_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun _ _ hji ↦ by
    rw [(hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.2 hji, mul_zero])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim), real_inner_self_eq_norm_sq,
    (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 i, one_pow, mul_one,
    Real.norm_eq_abs, sq_abs, Matrix.IsHermitian.eigenvalues₀]; ring

private lemma sum_sq_repr_eq_one_of_dotProduct_self (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    {x : V → ℝ} (hx1 : x ⬝ᵥ x = 1) :
    ∑ i : Fin (Fintype.card V), ‖(laplacianBasis G T c).repr (WithLp.toLp 2 x) i‖ ^ 2 = 1 := by
  set u : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [u, dotProduct, Real.norm_eq_abs, sq,
        abs_mul_abs_self] using hx1
    nlinarith [norm_nonneg u]
  have hsq := (laplacianBasis G T c).sum_sq_norm_inner_right u
  simp_rw [← (laplacianBasis G T c).repr_apply_apply] at hsq; rw [hsq, hu_norm, one_pow]

/-- **Rayleigh–Ritz Theorem on `1ᗮ`** (`[HJ85, Theorem 4.2.2]`): for any unit vector `x : V → ℝ`
orthogonal to `1`, `λ₂ ≤ x ⬝ᵥ (L *ᵥ x)`. -/
theorem fiedlerEigenvalue_le_quadForm_of_orth_one {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hcard : 2 ≤ Fintype.card V) {x : V → ℝ}
    (hx1 : x ⬝ᵥ x = 1) (hx0 : x ⬝ᵥ (1 : V → ℝ) = 0) :
    fiedlerEigenvalue G T c hcard ≤ x ⬝ᵥ (hypergraphLaplacian G T c *ᵥ x) := by
  set hL := isHermitian_hypergraphLaplacian G T c; set b := laplacianBasis G T c
  have hT : (hypergraphLaplacian G T c).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hL
  set idx₁ : Fin (Fintype.card V) := ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩
  set i₀ : Fin (Fintype.card V) := (⟨0, Nat.lt_of_lt_of_le (by decide) hcard⟩ :
    Fin (Fintype.card V)).rev
  rcases eq_or_lt_of_le ((posSemidef_hypergraphLaplacian G T hc).eigenvaluesInc_nonneg idx₁)
    with hzero | hpos
  · rw [fiedlerEigenvalue_def, ← hzero]
    simpa using (posSemidef_hypergraphLaplacian G T hc).dotProduct_mulVec_nonneg x
  · set u₁ : EuclideanSpace ℝ V := WithLp.toLp 2 (1 : V → ℝ)
    have hu₁_ker : (hypergraphLaplacian G T c).toEuclideanLin u₁ = 0 :=
      WithLp.ofLp_injective 2 (by
        simpa [u₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
          hypergraphLaplacian_mulVec_one G T c)
    have hrepr₁ : ∀ i : Fin (Fintype.card V), i ≠ i₀ → b.repr u₁ i = 0 := fun i hi ↦ by
      have h0 : ⟪(hypergraphLaplacian G T c).toEuclideanLin (b i), u₁⟫_ℝ = 0 := by
        rw [hT (b i) u₁, hu₁_ker, inner_zero_right]
      have hmul_zero : hL.eigenvalues₀ i * b.repr u₁ i = 0 := by
        have h1 : hL.eigenvalues₀ i * ⟪b i, u₁⟫_ℝ = 0 := by
          simpa [b, laplacianBasis, hT.apply_eigenvectorBasis finrank_euclideanSpace,
            inner_smul_left, Matrix.IsHermitian.eigenvalues₀] using h0
        rwa [← b.repr_apply_apply] at h1
      exact (mul_eq_zero.mp hmul_zero).resolve_left
        (lt_of_lt_of_le hpos (hL.eigenvalues₀_antitone (le_rev_one_of_ne_rev_zero hcard hi))).ne'
    have hu₁_eq : u₁ = (b.repr u₁ i₀) • b i₀ := by
      conv_lhs => rw [← b.sum_repr u₁]
      exact Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hrepr₁ i hi])
        (fun hi ↦ (hi (Finset.mem_univ i₀)).elim)
    have hc₀_ne : b.repr u₁ i₀ ≠ 0 := fun hc₀ ↦ by
      rw [hc₀, zero_smul] at hu₁_eq
      obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have hv := congr_fun (congrArg WithLp.ofLp hu₁_eq) v; simp [u₁] at hv
    have hrepr₀ : b.repr (WithLp.toLp 2 x) i₀ = 0 := by
      have horth1 : ⟪u₁, WithLp.toLp 2 x⟫_ℝ = 0 := by
        simpa [u₁, PiLp.inner_apply, dotProduct, mul_comm] using hx0
      rw [hu₁_eq, inner_smul_left, RCLike.conj_to_real, ← b.repr_apply_apply] at horth1
      exact (mul_eq_zero.mp horth1).resolve_left hc₀_ne
    rw [quadForm_eq_sum_eigenvalues₀_repr, fiedlerEigenvalue_def,
      Matrix.IsHermitian.eigenvaluesInc_def]
    calc hL.eigenvalues₀ idx₁.rev
        = ∑ i : Fin (Fintype.card V),
            hL.eigenvalues₀ idx₁.rev * ‖b.repr (WithLp.toLp 2 x) i‖ ^ 2 := by
          rw [← Finset.mul_sum, sum_sq_repr_eq_one_of_dotProduct_self G T c hx1, mul_one]
      _ ≤ ∑ i : Fin (Fintype.card V),
            hL.eigenvalues₀ i * ‖b.repr (WithLp.toLp 2 x) i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hi : i = i₀
          · subst hi; simp [hrepr₀]
          · exact mul_le_mul_of_nonneg_right
              (hL.eigenvalues₀_antitone (le_rev_one_of_ne_rev_zero hcard hi)) (sq_nonneg _)

/-- Homogeneous Rayleigh–Ritz bound on `1ᗮ`: for any `x : V → ℝ` with `x ⬝ᵥ 1 = 0`,
`λ₂ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (L *ᵥ x)`. -/
theorem fiedlerEigenvalue_mul_dotProduct_le_quadForm {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hcard : 2 ≤ Fintype.card V) {x : V → ℝ}
    (hx0 : x ⬝ᵥ (1 : V → ℝ) = 0) :
    fiedlerEigenvalue G T c hcard * (x ⬝ᵥ x) ≤ x ⬝ᵥ (hypergraphLaplacian G T c *ᵥ x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨r, hr, hr1⟩ := exists_unit_of_ne_zero hx
    have hr0 : (r⁻¹ • x) ⬝ᵥ (1 : V → ℝ) = 0 := by rw [smul_dotProduct, hx0, smul_zero]
    have hrr := fiedlerEigenvalue_le_quadForm_of_orth_one (G := G) hc hcard hr1 hr0
    have hquad : (r⁻¹ • x) ⬝ᵥ (hypergraphLaplacian G T c *ᵥ (r⁻¹ • x)) =
        (r * r)⁻¹ * (x ⬝ᵥ (hypergraphLaplacian G T c *ᵥ x)) := by
      rw [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        mul_inv, ← mul_assoc]
    have hxx : (r * r)⁻¹ * (x ⬝ᵥ x) = 1 := by
      simpa [smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_inv, mul_assoc] using hr1
    have hxx_eq : x ⬝ᵥ x = r * r := by
      calc x ⬝ᵥ x = (r * r) * ((r * r)⁻¹ * (x ⬝ᵥ x)) := by
            rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hr.ne' hr.ne'), one_mul]
        _ = r * r := by rw [hxx, mul_one]
    rw [hquad] at hrr
    have hmul := mul_le_mul_of_nonneg_left hrr (mul_nonneg hr.le hr.le)
    rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hr.ne' hr.ne'), one_mul] at hmul
    rwa [hxx_eq, mul_comm]

private lemma exists_unit_orth_one_quadForm_eq_fiedlerEigenvalue (G : Hypergraph V) (T : ℕ)
    (c : ℕ → ℝ) (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hcard : 2 ≤ Fintype.card V) :
    ∃ y : V → ℝ, y ⬝ᵥ y = 1 ∧ y ⬝ᵥ (1 : V → ℝ) = 0 ∧
      y ⬝ᵥ (hypergraphLaplacian G T c *ᵥ y) = fiedlerEigenvalue G T c hcard := by
  set hL := isHermitian_hypergraphLaplacian G T c; set b := laplacianBasis G T c
  set idx₁ : Fin (Fintype.card V) := ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩
  set i₀ : Fin (Fintype.card V) := (⟨0, Nat.lt_of_lt_of_le (by decide) hcard⟩ :
    Fin (Fintype.card V)).rev
  rcases eq_or_lt_of_le ((posSemidef_hypergraphLaplacian G T hc).eigenvaluesInc_nonneg idx₁)
    with hzero | hpos
  · have hlam0 := eigenvaluesInc_hypergraphLaplacian_zero (G := G) (T := T) hc (by omega)
    have hlam1 : hL.eigenvaluesInc idx₁ = 0 := hzero.symm
    set v₀ := (b i₀).ofLp; set v₁ := (b idx₁.rev).ofLp
    have hv₀_ker : hypergraphLaplacian G T c *ᵥ v₀ = 0 := by
      rw [hypergraphLaplacian_mulVec_laplacianBasis, Fin.rev_rev, hlam0, zero_smul]
    have hv₁_ker : hypergraphLaplacian G T c *ᵥ v₁ = 0 := by
      rw [hypergraphLaplacian_mulVec_laplacianBasis, Fin.rev_rev, hlam1, zero_smul]
    set α₀ := v₀ ⬝ᵥ (1 : V → ℝ); set α₁ := v₁ ⬝ᵥ (1 : V → ℝ); set y := α₁ • v₀ - α₀ • v₁
    by_cases hy : y = 0
    · have hi_ne : i₀ ≠ idx₁.rev := fun h ↦ by
        have := congrArg Fin.rev h; simp only [i₀, idx₁, Fin.rev_rev, Fin.mk.injEq] at this; omega
      have hvec : α₁ • b i₀ - α₀ • b idx₁.rev = 0 :=
        WithLp.ofLp_injective 2 (by ext v; simpa [y, v₀, v₁] using congr_fun hy v)
      have hα₁_z : α₁ = 0 := by
        simpa [inner_sub_right, inner_smul_right, b.orthonormal.1 i₀, b.orthonormal.2 hi_ne]
          using congrArg (fun z ↦ ⟪b i₀, z⟫_ℝ) hvec
      have hv₁_self : v₁ ⬝ᵥ v₁ = 1 := by
        have h := fiedlerVector_dotProduct_self G T c hcard
        rwa [fiedlerVector_def, ← laplacianBasis_def] at h
      exact ⟨v₁, hv₁_self, hα₁_z, by
        rw [hv₁_ker, dotProduct_zero, fiedlerEigenvalue_def, hlam1]⟩
    · obtain ⟨r, _, hr1⟩ := exists_unit_of_ne_zero hy
      have hy0 : y ⬝ᵥ (1 : V → ℝ) = 0 := by
        simp [y, α₀, α₁, sub_dotProduct, smul_dotProduct]; ring
      have hy_ker : hypergraphLaplacian G T c *ᵥ y = 0 := by
        simp [y, Matrix.mulVec_sub, Matrix.mulVec_smul, hv₀_ker, hv₁_ker]
      exact ⟨r⁻¹ • y, hr1, by rw [smul_dotProduct, hy0, smul_zero], by
        rw [Matrix.mulVec_smul, hy_ker, smul_zero, dotProduct_zero, fiedlerEigenvalue_def, hlam1]⟩
  · refine ⟨fiedlerVector G T c hcard, fiedlerVector_dotProduct_self G T c hcard, ?_,
      quadForm_fiedlerVector G T c hcard⟩
    exact eigenvector_dotProduct_one_eq_zero G T c
      (hypergraphLaplacian_mulVec_fiedlerVector G T c hcard)
      (by rw [fiedlerEigenvalue_def]; exact hpos.ne')

/-- `fiedlerEigenvalue G T c hcard` equals the algebraic connectivity of the associated
weighted graph `hypergraphWeightedGraph G T c hc`. -/
theorem fiedlerEigenvalue_eq_algebraicConnectivity (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hcard : 2 ≤ Fintype.card V) :
    fiedlerEigenvalue G T c hcard =
      (hypergraphWeightedGraph G T c hc).algebraicConnectivity := by
  set X := hypergraphWeightedGraph G T c hc
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx_sum, hx_ne, hx_ray⟩ := X.algebraicConnectivity_attained hcard
    have hx0 : x ⬝ᵥ (1 : V → ℝ) = 0 := by simpa [dotProduct] using hx_sum
    have hx_pos : 0 < x ⬝ᵥ x := by
      obtain ⟨v, hv⟩ := Function.ne_iff.mp hx_ne
      exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
        ⟨v, Finset.mem_univ v, mul_self_pos.mpr hv⟩
    have hrr := fiedlerEigenvalue_mul_dotProduct_le_quadForm (G := G) hc hcard hx0
    rw [← hypergraphWeightedGraph_laplacian G T c hc] at hrr
    have hq_eq : x ⬝ᵥ (X.laplacian *ᵥ x) = X.algebraicConnectivity * (x ⬝ᵥ x) := by
      rw [← hx_ray, div_mul_cancel₀ _ hx_pos.ne']
    rw [hq_eq] at hrr
    exact le_of_mul_le_mul_right hrr hx_pos
  · obtain ⟨y, hy1, hy0, hyq⟩ :=
      exists_unit_orth_one_quadForm_eq_fiedlerEigenvalue G T c hc hcard
    have hy_sum : ∑ i : V, y i = 0 := by simpa [dotProduct] using hy0
    have hle := X.algebraicConnectivity_mul_dotProduct_le hy_sum
    rw [hy1, mul_one, hypergraphWeightedGraph_laplacian, hyq] at hle
    exact hle

/-- `0 < fiedlerEigenvalue G T c hcard` if and only if `binarizedGraph G T c` is connected. -/
theorem fiedlerEigenvalue_pos_iff_connected (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hcard : 2 ≤ Fintype.card V) :
    0 < fiedlerEigenvalue G T c hcard ↔ (binarizedGraph G T c).Connected := by
  constructor
  · intro hpos
    by_contra hnot
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rw [SimpleGraph.connected_iff] at hnot
    have hnot_pre : ¬ (binarizedGraph G T c).Preconnected := fun hpre ↦ hnot ⟨hpre, hne⟩
    simp only [SimpleGraph.Preconnected, not_forall] at hnot_pre
    obtain ⟨u, v, huv⟩ := hnot_pre
    classical
    let S : Finset V := Finset.univ.filter fun w ↦ (binarizedGraph G T c).Reachable u w
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩
    have hvS : v ∉ S := fun hv ↦ huv (Finset.mem_filter.mp hv).2
    let x : V → ℝ := fun w ↦ if w ∈ S then (Sᶜ.card : ℝ) else -(S.card : ℝ)
    have hx0 : x ⬝ᵥ (1 : V → ℝ) = 0 := by
      simp only [dotProduct, Pi.one_apply, mul_one]
      rw [← Finset.sum_add_sum_compl S x]
      have h1 : ∑ w ∈ S, x w = (S.card : ℝ) * (Sᶜ.card : ℝ) := by
        calc ∑ w ∈ S, x w = ∑ _w ∈ S, (Sᶜ.card : ℝ) :=
              Finset.sum_congr rfl fun w hw ↦ by simp [x, hw]
          _ = (S.card : ℝ) * (Sᶜ.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ w ∈ Sᶜ, x w = (Sᶜ.card : ℝ) * (-(S.card : ℝ)) := by
        calc ∑ w ∈ Sᶜ, x w = ∑ _w ∈ Sᶜ, (-(S.card : ℝ)) :=
              Finset.sum_congr rfl fun w hw ↦ by simp [x, Finset.mem_compl.mp hw]
          _ = (Sᶜ.card : ℝ) * (-(S.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [h1, h2]; ring
    have hx_pos : 0 < x ⬝ᵥ x := by
      refine Finset.sum_pos' (fun w _ ↦ mul_self_nonneg (x w)) ⟨u, Finset.mem_univ u, ?_⟩
      have hsc_pos : (0 : ℝ) < Sᶜ.card :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, Finset.mem_compl.mpr hvS⟩)
      have hxu : x u = (Sᶜ.card : ℝ) := by simp [x, huS]
      rw [hxu]; exact mul_pos hsc_pos hsc_pos
    have hquad : x ⬝ᵥ (hypergraphLaplacian G T c *ᵥ x) = 0 := by
      rw [quadForm_hypergraphLaplacian_eq_half_sum_offDiag]
      suffices hzero : ∑ i : V, ∑ j : V,
          (if i = j then 0 else -hypergraphLaplacian G T c i j) * (x i - x j) ^ 2 = 0 by
        rw [hzero, mul_zero]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · by_cases hadj : (binarizedGraph G T c).Adj i j
        · have hij_S : i ∈ S ↔ j ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun hi ↦ hi.trans hadj.reachable, fun hj ↦ hj.trans hadj.symm.reachable⟩
          have hx_eq : x i = x j := by simp only [x, hij_S]
          simp [hx_eq]
        · rw [binarizedGraph_adj] at hadj
          have hL0 : hypergraphLaplacian G T c i j = 0 := by
            by_contra hneL; exact hadj ⟨hij, hneL⟩
          simp [hij, hL0]
    have hrr := fiedlerEigenvalue_mul_dotProduct_le_quadForm (G := G) hc hcard hx0
    rw [hquad] at hrr
    exact (mul_pos hpos hx_pos).not_ge hrr
  · intro hconn
    rw [fiedlerEigenvalue_eq_algebraicConnectivity G T c hc hcard]
    exact (hypergraphWeightedGraph G T c hc).algebraicConnectivity_pos
      (by rwa [hypergraphWeightedGraph_graph]) hcard

/-- For a simple graph `G` viewed as a `2`-uniform hypergraph with unit weight `c ≡ 1`,
`fiedlerEigenvalue G.toHypergraph 2 (fun _ ↦ 1) hcard` equals `G.algebraicConnectivity`. -/
theorem fiedlerEigenvalue_simpleGraph_toHypergraph (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) :
    fiedlerEigenvalue G.toHypergraph 2 (fun _ ↦ 1) hcard = G.algebraicConnectivity := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hc : ∀ t ∈ Finset.Icc 2 2, 0 ≤ (fun _ : ℕ ↦ (1 : ℝ)) t := fun _ _ ↦ zero_le_one
  have hL : hypergraphLaplacian G.toHypergraph 2 (fun _ ↦ 1) = G.lapMatrix ℝ := by
    rw [hypergraphLaplacian_two_const_one, orderLaplacian_simpleGraph_toHypergraph]
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu1, hu0, heig⟩ := G.exists_unit_eigenvector_algebraicConnectivity
    have hu1' : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu1
    have hu0' : u ⬝ᵥ (1 : V → ℝ) = 0 := by simpa [dotProduct] using hu0
    have hrr := fiedlerEigenvalue_le_quadForm_of_orth_one (G := G.toHypergraph) hc hcard hu1' hu0'
    rwa [hL, heig, dotProduct_smul, smul_eq_mul, hu1', mul_one] at hrr
  · obtain ⟨y, hy1, hy0, hyq⟩ :=
      exists_unit_orth_one_quadForm_eq_fiedlerEigenvalue G.toHypergraph 2 (fun _ ↦ 1) hc hcard
    have hy_sum : ∑ x : V, y x = 0 := by simpa [dotProduct] using hy0
    have hy_sq : ∑ x : V, y x ^ 2 = 1 := by simpa [dotProduct, sq] using hy1
    have hle := G.algebraicConnectivity_mul_sum_sq_le_lapMatrix hy_sum
    rwa [hy_sq, mul_one, ← hL, hyq] at hle

/-- Under `hc` and connectedness, `fiedlerEigenvalue G T c hcard` is strictly positive. -/
theorem fiedlerEigenvalue_pos {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hconn : (binarizedGraph G T c).Connected)
    (hcard : 2 ≤ Fintype.card V) : 0 < fiedlerEigenvalue G T c hcard :=
  (fiedlerEigenvalue_pos_iff_connected G T c hc hcard).mpr hconn

/-- Under `hc` and connectedness of `binarizedGraph G T c` with `2 ≤ Fintype.card V`, the second
smallest ascending eigenvalue `λ₂` of `hypergraphLaplacian G T c` is strictly positive. -/
theorem eigenvaluesInc_hypergraphLaplacian_one_pos {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hconn : (binarizedGraph G T c).Connected)
    (hcard : 2 ≤ Fintype.card V) :
    0 < (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc
      ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩ :=
  fiedlerEigenvalue_pos hc hconn hcard

/-- Every ascending eigenvalue `λ_k` with `1 ≤ k` of `hypergraphLaplacian G T c` is strictly
positive under connectedness and `c_t ≥ 0`. -/
theorem eigenvaluesInc_hypergraphLaplacian_pos_of_one_le {G : Hypergraph V} {T : ℕ}
    {c : ℕ → ℝ} (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t)
    (hconn : (binarizedGraph G T c).Connected) {k : Fin (Fintype.card V)} (hk : 1 ≤ k.1) :
    0 < (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc k :=
  lt_of_lt_of_le (eigenvaluesInc_hypergraphLaplacian_one_pos hc hconn (by omega))
    ((isHermitian_hypergraphLaplacian G T c).eigenvaluesInc_mono (Fin.mk_le_mk.mpr hk))

/-- Under `hc` and connectedness of `binarizedGraph G T c`, `λ_k = 0` iff `k = 0`, establishing
that `0` is a simple eigenvalue with all other eigenvalues strictly positive (`Assumption 3.1`). -/
theorem eigenvaluesInc_hypergraphLaplacian_eq_zero_iff {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hconn : (binarizedGraph G T c).Connected)
    (k : Fin (Fintype.card V)) :
    (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc k = 0 ↔ k.1 = 0 := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · by_contra hk0
    exact (eigenvaluesInc_hypergraphLaplacian_pos_of_one_le hc hconn
      (Nat.pos_of_ne_zero hk0)).ne' hk
  · have hcard : 1 ≤ Fintype.card V := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
    have hk' : k = ⟨0, hcard⟩ := Fin.ext hk
    simpa [hk'] using eigenvaluesInc_hypergraphLaplacian_zero (G := G) (T := T) hc hcard

/-- Under `hc` and connectedness, `fiedlerVector` is orthogonal to `1`. -/
theorem fiedlerVector_dotProduct_one {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hconn : (binarizedGraph G T c).Connected)
    (hcard : 2 ≤ Fintype.card V) : fiedlerVector G T c hcard ⬝ᵥ (1 : V → ℝ) = 0 :=
  eigenvector_dotProduct_one_eq_zero G T c (hypergraphLaplacian_mulVec_fiedlerVector G T c hcard)
    (fiedlerEigenvalue_pos hc hconn hcard).ne'

private lemma repr_rev_zero_eq_zero_of_connected {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hconn : (binarizedGraph G T c).Connected)
    (hcard : 1 ≤ Fintype.card V) {x : V → ℝ} (hx0 : x ⬝ᵥ (1 : V → ℝ) = 0) :
    (laplacianBasis G T c).repr (WithLp.toLp 2 x) (⟨0, hcard⟩ : Fin (Fintype.card V)).rev = 0 := by
  obtain ⟨α₀, hα₀⟩ := laplacianBasis_zero_eq_const hc hconn hcard
  rw [(laplacianBasis G T c).repr_apply_apply,
    show ⟪laplacianBasis G T c (⟨0, hcard⟩ : Fin (Fintype.card V)).rev, WithLp.toLp 2 x⟫_ℝ =
      ∑ v : V, (laplacianBasis G T c (⟨0, hcard⟩ : Fin (Fintype.card V)).rev).ofLp v * x v by
      simp [PiLp.inner_apply, mul_comm], hα₀,
    show ∑ v : V, α₀ * x v = α₀ * (x ⬝ᵥ (1 : V → ℝ)) by simp [dotProduct, Finset.mul_sum],
    hx0, mul_zero]

/-- Under `SpectralConnectedAssump G T c` (simplicity of `λ₂`), any unit vector `x : V → ℝ`
orthogonal to `1` whose quadratic form equals `λ₂` equals `±fiedlerVector`. -/
theorem eq_or_eq_neg_fiedlerVector_of_quadForm_eq {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hassump : SpectralConnectedAssump G T c) {x : V → ℝ}
    (hx1 : x ⬝ᵥ x = 1) (hx0 : x ⬝ᵥ (1 : V → ℝ) = 0)
    (hq : x ⬝ᵥ (hypergraphLaplacian G T c *ᵥ x) =
      fiedlerEigenvalue G T c hassump.two_le_card) :
    x = fiedlerVector G T c hassump.two_le_card ∨
      x = -fiedlerVector G T c hassump.two_le_card := by
  set hL := isHermitian_hypergraphLaplacian G T c; set b := laplacianBasis G T c
  set u : EuclideanSpace ℝ V := WithLp.toLp 2 x
  set idx₁ : Fin (Fintype.card V) := ⟨1, Nat.lt_of_lt_of_le (by decide) hassump.two_le_card⟩
  set i₀ : Fin (Fintype.card V) :=
    (⟨0, Nat.lt_of_lt_of_le (by decide) hassump.two_le_card⟩ : Fin (Fintype.card V)).rev
  set i₁ : Fin (Fintype.card V) := idx₁.rev
  have hrepr₀ : b.repr u i₀ = 0 :=
    repr_rev_zero_eq_zero_of_connected hassump.weights_nonneg hassump.connected _ hx0
  have hparseval := sum_sq_repr_eq_one_of_dotProduct_self G T c hx1
  have hsum_diff :
      ∑ i : Fin (Fintype.card V), (hL.eigenvalues₀ i - hL.eigenvalues₀ i₁) * ‖b.repr u i‖ ^ 2 =
        0 := by
    simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hparseval, mul_one]
    have hq' := hq
    rw [quadForm_eq_sum_eigenvalues₀_repr, fiedlerEigenvalue_def,
      Matrix.IsHermitian.eigenvaluesInc_def] at hq'; linarith
  have hterm_zero : ∀ i : Fin (Fintype.card V), i ≠ i₀ →
      (hL.eigenvalues₀ i - hL.eigenvalues₀ i₁) * ‖b.repr u i‖ ^ 2 = 0 := fun i _ ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
      by_cases hj : j = i₀
      · subst hj; simp [hrepr₀]
      · exact mul_nonneg (sub_nonneg.mpr
          (hL.eigenvalues₀_antitone (le_rev_one_of_ne_rev_zero hassump.two_le_card hj)))
          (sq_nonneg _)).mp hsum_diff i (Finset.mem_univ i)
  have hrepr_zero : ∀ i : Fin (Fintype.card V), i ≠ i₁ → b.repr u i = 0 := fun i hi ↦ by
    by_cases hi₀ : i = i₀
    · subst hi₀; exact hrepr₀
    · have hi_rev0 : i.rev.1 ≠ 0 := fun h0 ↦ hi₀ (by
        have hrev : i.rev = ⟨0, by have := hassump.two_le_card; omega⟩ := Fin.ext h0
        simpa only [Fin.rev_rev] using congrArg Fin.rev hrev)
      have hi_rev1 : i.rev.1 ≠ 1 := fun h1 ↦ hi (by
        have hrev : i.rev = idx₁ := Fin.ext h1
        simpa only [Fin.rev_rev] using congrArg Fin.rev hrev)
      have h3 : 3 ≤ Fintype.card V := by have := i.rev.2; omega
      have hlt : hL.eigenvalues₀ i₁ < hL.eigenvalues₀ i := by
        have hsimp := hassump.fiedler_simple h3
        have hmono := hL.eigenvaluesInc_mono
          (show (⟨2, h3⟩ : Fin (Fintype.card V)) ≤ i.rev by rw [Fin.le_def]; dsimp only; omega)
        rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def]
          at hsimp hmono; rw [Fin.rev_rev] at hmono; exact lt_of_lt_of_le hsimp hmono
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (hterm_zero i hi₀)).resolve_left (sub_ne_zero.mpr hlt.ne')))
  have hu_eq : u = (b.repr u i₁) • b i₁ := by
    conv_lhs => rw [← b.sum_repr u]
    exact Finset.sum_eq_single i₁ (fun i _ hi ↦ by simp [hrepr_zero i hi])
      (fun hi ↦ (hi (Finset.mem_univ i₁)).elim)
  have hcoeff_sq : (b.repr u i₁) ^ 2 = 1 := by
    have h1 := hparseval; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)] at h1
    have hrest : ∑ i ∈ Finset.univ.erase i₁, ‖b.repr u i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hrepr_zero i (Finset.mem_erase.mp hi).1]
    rw [hrest, add_zero, Real.norm_eq_abs, sq_abs] at h1; exact h1
  rcases sq_eq_one_iff.mp hcoeff_sq with hc1 | hcm1
  · left; have hvec := congrArg WithLp.ofLp hu_eq
    rw [hc1, one_smul] at hvec; rw [fiedlerVector_def, ← laplacianBasis_def]; exact hvec
  · right; have hvec := congrArg WithLp.ofLp hu_eq
    rw [hcm1, neg_one_smul] at hvec; rw [fiedlerVector_def, ← laplacianBasis_def]; exact hvec

/-- Any unit eigenvector `x : V → ℝ` of `hypergraphLaplacian G T c` with eigenvalue `λ₂` equals
`±fiedlerVector` under `SpectralConnectedAssump G T c`. -/
theorem eq_or_eq_neg_fiedlerVector_of_mulVec_eq {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hassump : SpectralConnectedAssump G T c) {x : V → ℝ} (hx1 : x ⬝ᵥ x = 1)
    (heig : hypergraphLaplacian G T c *ᵥ x =
      fiedlerEigenvalue G T c hassump.two_le_card • x) :
    x = fiedlerVector G T c hassump.two_le_card ∨
      x = -fiedlerVector G T c hassump.two_le_card := by
  have hx0 := eigenvector_dotProduct_one_eq_zero G T c heig
    (fiedlerEigenvalue_pos hassump.weights_nonneg hassump.connected hassump.two_le_card).ne'
  have hq : x ⬝ᵥ (hypergraphLaplacian G T c *ᵥ x) =
      fiedlerEigenvalue G T c hassump.two_le_card := by
    rw [heig, dotProduct_smul, smul_eq_mul, hx1, mul_one]
  exact eq_or_eq_neg_fiedlerVector_of_quadForm_eq hassump hx1 hx0 hq

/-- **Algorithm 1**: Linear Hypergraph Embedding assigning each
node `i : V` the coordinate `v^{[2]}_i` from the Fiedler eigenvector of `L`. -/
noncomputable def linearSpectralEmbedding (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hcard : 2 ≤ Fintype.card V) : V → ℝ := fiedlerVector G T c hcard

/-- Unfolding lemma for `linearSpectralEmbedding`. -/
lemma linearSpectralEmbedding_def (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hcard : 2 ≤ Fintype.card V) :
    linearSpectralEmbedding G T c hcard = fiedlerVector G T c hcard := by
  unfold linearSpectralEmbedding; rfl

/-- Under `SpectralConnectedAssump G T c`, `linearSpectralEmbedding` minimizes total linear
incoherence `η_lin(G, x)` over all unit vectors `x` orthogonal to `1`, achieving `2 * λ₂`. -/
theorem linearSpectralEmbedding_minimizes_totalLinearIncoherence {G : Hypergraph V}
    {T : ℕ} {c : ℕ → ℝ} (hassump : SpectralConnectedAssump G T c) :
    totalLinearIncoherence G T c (linearSpectralEmbedding G T c hassump.two_le_card) =
        2 * fiedlerEigenvalue G T c hassump.two_le_card ∧
      ∀ x : V → ℝ, x ⬝ᵥ x = 1 → x ⬝ᵥ (1 : V → ℝ) = 0 →
        totalLinearIncoherence G T c (linearSpectralEmbedding G T c hassump.two_le_card) ≤
          totalLinearIncoherence G T c x := by
  have hval : totalLinearIncoherence G T c
      (linearSpectralEmbedding G T c hassump.two_le_card) =
      2 * fiedlerEigenvalue G T c hassump.two_le_card := by
    have hq := quadForm_hypergraphLaplacian G T c
      (linearSpectralEmbedding G T c hassump.two_le_card)
    rw [linearSpectralEmbedding_def] at hq ⊢; rw [quadForm_fiedlerVector] at hq; linarith
  refine ⟨hval, fun x hx1 hx0 ↦ ?_⟩
  have hq := quadForm_hypergraphLaplacian G T c x
  have hrr := fiedlerEigenvalue_le_quadForm_of_orth_one (G := G)
    hassump.weights_nonneg hassump.two_le_card hx1 hx0; linarith

/-- Under `SpectralConnectedAssump G T c`, any unit vector `x : V → ℝ` orthogonal to `1` that
minimizes `totalLinearIncoherence G T c` equals `± linearSpectralEmbedding G T c`. -/
theorem linearSpectralEmbedding_unique_up_to_sign {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hassump : SpectralConnectedAssump G T c) {x : V → ℝ}
    (hx1 : x ⬝ᵥ x = 1) (hx0 : x ⬝ᵥ (1 : V → ℝ) = 0)
    (hmin : totalLinearIncoherence G T c x =
      totalLinearIncoherence G T c (linearSpectralEmbedding G T c hassump.two_le_card)) :
    x = linearSpectralEmbedding G T c hassump.two_le_card ∨
      x = -linearSpectralEmbedding G T c hassump.two_le_card := by
  have hq : x ⬝ᵥ (hypergraphLaplacian G T c *ᵥ x) =
      fiedlerEigenvalue G T c hassump.two_le_card := by
    have hq1 := quadForm_hypergraphLaplacian G T c x
    have hval := (linearSpectralEmbedding_minimizes_totalLinearIncoherence hassump).1; linarith
  rw [linearSpectralEmbedding_def]
  exact eq_or_eq_neg_fiedlerVector_of_quadForm_eq hassump hx1 hx0 hq

/-- `linearSpectralEmbedding` has unit Euclidean norm (`v^{[2]} ⬝ᵥ v^{[2]} = 1`). -/
theorem linearSpectralEmbedding_dotProduct_self (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hcard : 2 ≤ Fintype.card V) :
    linearSpectralEmbedding G T c hcard ⬝ᵥ linearSpectralEmbedding G T c hcard = 1 := by
  rw [linearSpectralEmbedding_def]; exact fiedlerVector_dotProduct_self G T c hcard

/-- Under `hc` and connectedness, `linearSpectralEmbedding` is orthogonal to `1`. -/
theorem linearSpectralEmbedding_dotProduct_one {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hconn : (binarizedGraph G T c).Connected)
    (hcard : 2 ≤ Fintype.card V) :
    linearSpectralEmbedding G T c hcard ⬝ᵥ (1 : V → ℝ) = 0 := by
  rw [linearSpectralEmbedding_def]; exact fiedlerVector_dotProduct_one hc hconn hcard

/-- **Remark 3.1**: `d`-dimensional linear spectral
embedding `X : V → EuclideanSpace ℝ (Fin d)` formed by placing the eigenvectors corresponding to
the `d` smallest nonzero eigenvalues `λ₂, …, λ_{d+1}` of `L` in the columns. -/
noncomputable def higherDimLinearSpectralEmbedding {d : ℕ} (G : Hypergraph V) (T : ℕ)
    (c : ℕ → ℝ) (hd : d + 1 ≤ Fintype.card V) : V → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ WithLp.toLp 2 fun k : Fin d ↦
    ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_hypergraphLaplacian G T c)).eigenvectorBasis finrank_euclideanSpace
      (⟨k.1 + 1, by have := k.2; omega⟩ : Fin (Fintype.card V)).rev).ofLp i

/-- Unfolding lemma for `higherDimLinearSpectralEmbedding`. -/
lemma higherDimLinearSpectralEmbedding_def {d : ℕ} (G : Hypergraph V) (T : ℕ)
    (c : ℕ → ℝ) (hd : d + 1 ≤ Fintype.card V) :
    higherDimLinearSpectralEmbedding G T c hd =
      fun i ↦ WithLp.toLp 2 fun k : Fin d ↦
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
          (isHermitian_hypergraphLaplacian G T c)).eigenvectorBasis finrank_euclideanSpace
          (⟨k.1 + 1, by have := k.2; omega⟩ : Fin (Fintype.card V)).rev).ofLp i := by
  unfold higherDimLinearSpectralEmbedding; rfl

/-- For `d = 1`, the unique coordinate of `higherDimLinearSpectralEmbedding` coincides with
`linearSpectralEmbedding` (`Remark 3.1` generalizes `Algorithm 1`). -/
theorem higherDimLinearSpectralEmbedding_one_apply (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hcard : 1 + 1 ≤ Fintype.card V) (i : V) :
    higherDimLinearSpectralEmbedding G T c hcard i 0 =
      linearSpectralEmbedding G T c hcard i := by
  simp [higherDimLinearSpectralEmbedding_def, linearSpectralEmbedding_def, fiedlerVector_def]

/-- Under `hc` and connectedness of `binarizedGraph G T c`, each coordinate vector of
`higherDimLinearSpectralEmbedding G T c hd` is orthogonal to `1`. -/
theorem higherDimLinearSpectralEmbedding_dotProduct_one {d : ℕ} {G : Hypergraph V} {T : ℕ}
    {c : ℕ → ℝ} (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t)
    (hconn : (binarizedGraph G T c).Connected) (hd : d + 1 ≤ Fintype.card V) (l : Fin d) :
    (fun i ↦ higherDimLinearSpectralEmbedding G T c hd i l) ⬝ᵥ (1 : V → ℝ) = 0 := by
  set idx : Fin (Fintype.card V) := ⟨l.1 + 1, by have := l.2; omega⟩
  have heig : hypergraphLaplacian G T c *ᵥ
      (fun i ↦ higherDimLinearSpectralEmbedding G T c hd i l) =
      (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc idx •
        (fun i ↦ higherDimLinearSpectralEmbedding G T c hd i l) := by
    simpa [higherDimLinearSpectralEmbedding_def, laplacianBasis, idx, Fin.rev_rev] using
      hypergraphLaplacian_mulVec_laplacianBasis G T c idx.rev
  exact eigenvector_dotProduct_one_eq_zero G T c heig
    (eigenvaluesInc_hypergraphLaplacian_pos_of_one_le (G := G) (T := T) hc hconn
      (k := idx) (by dsimp [idx]; omega)).ne'

/-- The `d` coordinate vectors of `higherDimLinearSpectralEmbedding G T c hd` are mutually
orthonormal in `EuclideanSpace ℝ V`. -/
theorem higherDimLinearSpectralEmbedding_orthonormal {d : ℕ} (G : Hypergraph V) (T : ℕ)
    (c : ℕ → ℝ) (hd : d + 1 ≤ Fintype.card V) :
    Orthonormal ℝ (fun l : Fin d ↦
      WithLp.toLp 2 (fun i ↦ higherDimLinearSpectralEmbedding G T c hd i l)) := by
  let f : Fin d → Fin (Fintype.card V) :=
    fun l ↦ (⟨l.1 + 1, by have := l.2; omega⟩ : Fin (Fintype.card V)).rev
  have hf_inj : Function.Injective f := fun _ _ h ↦ by
    have := congrArg Fin.rev h; simp only [f, Fin.rev_rev, Fin.mk.injEq] at this
    exact Fin.ext (by omega)
  have heq : (fun l : Fin d ↦
      WithLp.toLp 2 (fun i ↦ higherDimLinearSpectralEmbedding G T c hd i l)) =
      laplacianBasis G T c ∘ f := by
    ext l v; simp [higherDimLinearSpectralEmbedding_def, laplacianBasis, f]
  rw [heq]; exact (laplacianBasis G T c).orthonormal.comp f hf_inj

/-- `higherDimLinearSpectralEmbedding G T c hd` achieves total higher-dimensional linear
incoherence `2 * ∑ k : Fin d, λ_{k+2}`. -/
theorem totalHigherDimLinearIncoherence_embedding_eq {d : ℕ} (G : Hypergraph V) (T : ℕ)
    (c : ℕ → ℝ) (hd : d + 1 ≤ Fintype.card V) :
    totalHigherDimLinearIncoherence G T c (higherDimLinearSpectralEmbedding G T c hd) =
      2 * ∑ k : Fin d, (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc
        ⟨k.1 + 1, by have := k.2; omega⟩ := by
  have hsum := sum_quadForm_hypergraphLaplacian_eq_half_totalHigherDim G T c
    (higherDimLinearSpectralEmbedding G T c hd)
  have horth := higherDimLinearSpectralEmbedding_orthonormal G T c hd
  have hterm : ∀ l : Fin d,
      (fun i ↦ higherDimLinearSpectralEmbedding G T c hd i l) ⬝ᵥ
        (hypergraphLaplacian G T c *ᵥ
          (fun i ↦ higherDimLinearSpectralEmbedding G T c hd i l)) =
        (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc
          ⟨l.1 + 1, by have := l.2; omega⟩ := fun l ↦ by
    set idx : Fin (Fintype.card V) := ⟨l.1 + 1, by have := l.2; omega⟩
    have heig : hypergraphLaplacian G T c *ᵥ
        (fun i ↦ higherDimLinearSpectralEmbedding G T c hd i l) =
        (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc idx •
          (fun i ↦ higherDimLinearSpectralEmbedding G T c hd i l) := by
      simpa [higherDimLinearSpectralEmbedding_def, laplacianBasis, idx, Fin.rev_rev] using
        hypergraphLaplacian_mulVec_laplacianBasis G T c idx.rev
    have hsq : ‖WithLp.toLp 2 (fun i ↦ higherDimLinearSpectralEmbedding G T c hd i l)‖ ^ 2 = 1 := by
      rw [horth.1 l, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    have hself : (fun i ↦ higherDimLinearSpectralEmbedding G T c hd i l) ⬝ᵥ
        (fun i ↦ higherDimLinearSpectralEmbedding G T c hd i l) = 1 := by
      simpa [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self] using hsq
    rw [heig, dotProduct_smul, smul_eq_mul, hself, mul_one]
  simp_rw [hterm] at hsum; linarith

private lemma sum_ite_lt_eq {n d : ℕ} (hd : d ≤ n) (g : Fin n → ℝ) :
    ∑ i : Fin n, (if i.1 < d then g i else 0) =
      ∑ k : Fin d, g ⟨k.1, Nat.lt_of_lt_of_le k.2 hd⟩ := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin d))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun k _ ↦ ⟨⟨k.1, Nat.lt_of_lt_of_le k.2 hd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_weighted_nondecreasing_ge_prefix {n d : ℕ} (hd : d ≤ n)
    (lam : Fin n → ℝ) (hmono : Monotone lam) (w : Fin n → ℝ)
    (hw0 : ∀ i : Fin n, 0 ≤ w i) (hw1 : ∀ i : Fin n, w i ≤ 1)
    (hwsum : ∑ i : Fin n, w i = (d : ℝ)) :
    ∑ k : Fin d, lam ⟨k.1, Nat.lt_of_lt_of_le k.2 hd⟩ ≤ ∑ i : Fin n, lam i * w i := by
  rcases eq_or_lt_of_le hd with rfl | hdn
  · have hw_eq : ∀ i : Fin d, w i = 1 := fun i ↦ by
      have hsub0 : ∑ j : Fin d, (1 - w j) = 0 := by
        rw [Finset.sum_sub_distrib, hwsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, sub_self]
      linarith [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hw1 j)).mp
        hsub0 i (Finset.mem_univ i)]
    simp [hw_eq]
  · let cut : ℝ := lam ⟨d, hdn⟩
    have hterm : ∀ i : Fin n,
        (if i.1 < d then lam i else 0) + cut * (w i - if i.1 < d then (1 : ℝ) else 0) ≤
          lam i * w i := fun i ↦ by
      split_ifs with hid
      · have hle : lam i ≤ cut := hmono (Fin.mk_le_mk.mpr (Nat.le_of_lt hid)); nlinarith [hw1 i]
      · have hge : cut ≤ lam i := hmono (Fin.mk_le_mk.mpr (Nat.not_lt.mp hid)); nlinarith [hw0 i]
    have hsum_ind : ∑ i : Fin n, (if i.1 < d then (1 : ℝ) else 0) = (d : ℝ) := by
      rw [sum_ite_lt_eq hd (fun _ ↦ (1 : ℝ)), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hle_sum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hterm i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hwsum, hsum_ind,
      sub_self, mul_zero, add_zero, sum_ite_lt_eq hd lam] at hle_sum; exact hle_sum

private lemma sum_erase_rev_zero_eq {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n).rev, f i =
      ∑ j : Fin (n - 1), f (⟨j.1 + 1, by omega⟩ : Fin n).rev := by
  let embed : Fin (n - 1) → Fin n := fun j ↦ (⟨j.1 + 1, by omega⟩ : Fin n).rev
  refine (Finset.sum_bij (fun j _ ↦ embed j)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
      have := congrArg Fin.rev h
      simp only [embed, Fin.rev_rev, Fin.mk.injEq] at this; omega, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ by
      have := congrArg Fin.rev h; simp only [embed, Fin.rev_rev, Fin.mk.injEq] at this
      exact Fin.ext (by omega))
    (fun i hi ↦ by
      have hne := (Finset.mem_erase.mp hi).1
      have hrev_ne : i.rev.1 ≠ 0 := fun h0 ↦ hne (by
        have hrev : i.rev = ⟨0, hn⟩ := Fin.ext h0
        simpa only [Fin.rev_rev] using congrArg Fin.rev hrev)
      have hrev_pos : 0 < i.rev.1 := Nat.pos_of_ne_zero hrev_ne
      have hrev_lt : i.rev.1 < n := i.rev.2
      refine ⟨⟨i.rev.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      have hidx : (⟨i.rev.1 - 1 + 1, by omega⟩ : Fin n) = i.rev :=
        Fin.ext (Nat.sub_add_cancel hrev_pos)
      dsimp only [embed]; rw [hidx, Fin.rev_rev]) (fun _ _ ↦ rfl)).symm

/-- **Remark 3.1 (, lines 301–303)**: for any
`d`-dimensional embedding `X : V → EuclideanSpace ℝ (Fin d)` whose coordinate vectors
`u_l = (i ↦ X i l)` are mutually orthonormal and orthogonal to `1`, the sum of the `d` smallest
nonzero Laplacian eigenvalues is bounded above by `(1 / 2) * η_lin^{(d)}(G, X)`. -/
theorem sum_eigenvaluesInc_le_half_totalHigherDim_of_orthonormal_orth_one
    {d : ℕ} {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hconn : (binarizedGraph G T c).Connected)
    (hd : d + 1 ≤ Fintype.card V) (X : V → EuclideanSpace ℝ (Fin d))
    (horth_one : ∀ l : Fin d, (fun i ↦ X i l) ⬝ᵥ (1 : V → ℝ) = 0)
    (horthonorm : Orthonormal ℝ (fun l : Fin d ↦ (WithLp.toLp 2 (fun i ↦ X i l) :
      EuclideanSpace ℝ V))) :
    (∑ k : Fin d, (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc
      ⟨k.1 + 1, by have := k.2; omega⟩) ≤
      (1 / 2 : ℝ) * totalHigherDimLinearIncoherence G T c X := by
  rw [← sum_quadForm_hypergraphLaplacian_eq_half_totalHigherDim]
  set hL := isHermitian_hypergraphLaplacian G T c; set b := laplacianBasis G T c
  set u : Fin d → EuclideanSpace ℝ V := fun l ↦ WithLp.toLp 2 (fun i ↦ X i l)
  simp_rw [quadForm_eq_sum_eigenvalues₀_repr]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  let n1 := Fintype.card V - 1
  let embed : Fin n1 → Fin (Fintype.card V) := fun j ↦ (⟨j.1 + 1, by omega⟩ :
    Fin (Fintype.card V)).rev
  let lam : Fin n1 → ℝ := fun j ↦ hL.eigenvaluesInc ⟨j.1 + 1, by omega⟩
  let w : Fin n1 → ℝ := fun j ↦ ∑ l : Fin d, ‖b.repr (u l) (embed j)‖ ^ 2
  have hmono : Monotone lam := fun _ _ hab ↦
    hL.eigenvaluesInc_mono (Fin.mk_le_mk.mpr (Nat.add_le_add_right hab 1))
  have hw0 : ∀ j : Fin n1, 0 ≤ w j := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw1 : ∀ j : Fin n1, w j ≤ 1 := fun j ↦ by
    simpa [w, b.repr_apply_apply, real_inner_comm] using
      horthonorm.sum_inner_products_le (b (embed j)) (s := Finset.univ)
  let i₀ : Fin (Fintype.card V) := (⟨0, by omega⟩ : Fin (Fintype.card V)).rev
  have hrepr₀ : ∀ l : Fin d, b.repr (u l) i₀ = 0 := fun l ↦
    repr_rev_zero_eq_zero_of_connected hc hconn (by omega) (horth_one l)
  have hwsum : ∑ j : Fin n1, w j = (d : ℝ) := by
    dsimp only [w]; rw [Finset.sum_comm]
    have hper_l : ∀ l : Fin d, ∑ j : Fin n1, ‖b.repr (u l) (embed j)‖ ^ 2 = 1 := fun l ↦ by
      have hparseval : ∑ i : Fin (Fintype.card V), ‖b.repr (u l) i‖ ^ 2 = 1 := by
        have hsq := b.sum_sq_norm_inner_right (u l); simp_rw [← b.repr_apply_apply] at hsq
        rw [hsq, horthonorm.1 l, one_pow]
      rw [← hparseval, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        hrepr₀ l, norm_zero, zero_pow (by decide), zero_add, sum_erase_rev_zero_eq (by omega)]
    simp_rw [hper_l, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsplit : ∑ i : Fin (Fintype.card V),
      hL.eigenvalues₀ i * ∑ l : Fin d, ‖b.repr (u l) i‖ ^ 2 = ∑ j : Fin n1, lam j * w j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      show hL.eigenvalues₀ i₀ * ∑ l : Fin d, ‖b.repr (u l) i₀‖ ^ 2 = 0 by simp [hrepr₀],
      zero_add, sum_erase_rev_zero_eq (by omega)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [lam, w, embed,
      Matrix.IsHermitian.eigenvaluesInc_def]
  rw [hsplit]; exact sum_weighted_nondecreasing_ge_prefix (by omega) lam hmono w hw0 hw1 hwsum

/-- **Remark 3.1 (Global optimality)**: under `hc` and connectedness of `binarizedGraph G T c`,
`higherDimLinearSpectralEmbedding G T c hd` achieves `2 * ∑_{k=0}^{d-1} λ_{k+2}` and minimizes
`totalHigherDimLinearIncoherence G T c X` over all centered orthonormal frames
`X : V → EuclideanSpace ℝ (Fin d)`. -/
theorem higherDimLinearSpectralEmbedding_minimizes_totalHigherDimLinearIncoherence
    {d : ℕ} {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hconn : (binarizedGraph G T c).Connected)
    (hd : d + 1 ≤ Fintype.card V) :
    totalHigherDimLinearIncoherence G T c (higherDimLinearSpectralEmbedding G T c hd) =
        2 * ∑ k : Fin d, (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc
          ⟨k.1 + 1, by have := k.2; omega⟩ ∧
      ∀ X : V → EuclideanSpace ℝ (Fin d),
        (∀ l : Fin d, (fun i ↦ X i l) ⬝ᵥ (1 : V → ℝ) = 0) →
        Orthonormal ℝ (fun l : Fin d ↦ WithLp.toLp 2 (fun i ↦ X i l)) →
        totalHigherDimLinearIncoherence G T c (higherDimLinearSpectralEmbedding G T c hd) ≤
          totalHigherDimLinearIncoherence G T c X := by
  refine ⟨totalHigherDimLinearIncoherence_embedding_eq G T c hd, fun X horth_one horthonorm ↦ ?_⟩
  have hbound := sum_eigenvaluesInc_le_half_totalHigherDim_of_orthonormal_orth_one
    hc hconn hd X horth_one horthonorm
  have hval := totalHigherDimLinearIncoherence_embedding_eq G T c hd; linarith

/-- Scaling weights `c` by `α ≥ 0` scales every ascending eigenvalue `λ_k` of
`hypergraphLaplacian G T c` by `α` (`main.tex:683`). -/
theorem eigenvaluesInc_hypergraphLaplacian_smul_weights (G : Hypergraph V) (T : ℕ)
    {α : ℝ} (hα : 0 ≤ α) (c : ℕ → ℝ) (k : Fin (Fintype.card V)) :
    (isHermitian_hypergraphLaplacian G T (fun t ↦ α * c t)).eigenvaluesInc k =
      α * (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc k := by
  set hL := isHermitian_hypergraphLaplacian G T c
  set hL' := isHermitian_hypergraphLaplacian G T (fun t ↦ α * c t)
  have hT : (hypergraphLaplacian G T c).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hL
  have hT' : (hypergraphLaplacian G T (fun t ↦ α * c t)).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hL'
  have hL_eq : hypergraphLaplacian G T (fun t ↦ α * c t) = α • hypergraphLaplacian G T c := by
    simp_rw [hypergraphLaplacian_def, ← smul_smul, ← Finset.smul_sum]
  have hμ : Antitone (fun r : Fin (Fintype.card V) ↦ α * hL.eigenvalues₀ r) :=
    fun _ _ hab ↦ mul_le_mul_of_nonneg_left (hL.eigenvalues₀_antitone hab) hα
  have hw : ∀ r : Fin (Fintype.card V),
      (hypergraphLaplacian G T (fun t ↦ α * c t)).toEuclideanLin (laplacianBasis G T c r) =
        ((α * hL.eigenvalues₀ r : ℝ) : ℝ) • laplacianBasis G T c r := fun r ↦ by
    rw [hL_eq, map_smul, LinearMap.smul_apply]
    have hbase := hT.apply_eigenvectorBasis finrank_euclideanSpace r
    rw [← laplacianBasis_def] at hbase
    rw [hbase, smul_smul]; rfl
  have heig := hT'.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace (laplacianBasis G T c) hμ hw
  rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def]
  exact congr_fun heig k.rev

/-- Scaling weights `c` by `α ≥ 0` scales `fiedlerEigenvalue` by `α` (`main.tex:683`). -/
theorem fiedlerEigenvalue_smul_weights (G : Hypergraph V) (T : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (c : ℕ → ℝ) (hcard : 2 ≤ Fintype.card V) :
    fiedlerEigenvalue G T (fun t ↦ α * c t) hcard = α * fiedlerEigenvalue G T c hcard := by
  rw [fiedlerEigenvalue_def, fiedlerEigenvalue_def,
    eigenvaluesInc_hypergraphLaplacian_smul_weights G T hα c]

/-- Under `SpectralConnectedAssump G T c`, scaling all weights `c` by `α > 0` leaves
`linearSpectralEmbedding` invariant up to sign (`main.tex:683`). -/
theorem linearSpectralEmbedding_smul_weights {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hassump : SpectralConnectedAssump G T c) {α : ℝ} (hα : 0 < α) :
    linearSpectralEmbedding G T (fun t ↦ α * c t) hassump.two_le_card =
      linearSpectralEmbedding G T c hassump.two_le_card ∨
    linearSpectralEmbedding G T (fun t ↦ α * c t) hassump.two_le_card =
      -linearSpectralEmbedding G T c hassump.two_le_card := by
  let c' : ℕ → ℝ := fun t ↦ α * c t
  have hc' : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c' t :=
    fun t ht ↦ mul_nonneg hα.le (hassump.weights_nonneg t ht)
  have hconn' : (binarizedGraph G T c').Connected := by
    rw [binarizedGraph_smul_weights G T hα.ne' c]; exact hassump.connected
  have hassump' : SpectralConnectedAssump G T c' :=
    { connected := hconn'
      weights_nonneg := hc'
      two_le_card := hassump.two_le_card
      fiedler_simple := fun h3 ↦ by
        rw [eigenvaluesInc_hypergraphLaplacian_smul_weights G T hα.le c,
          eigenvaluesInc_hypergraphLaplacian_smul_weights G T hα.le c]
        exact mul_lt_mul_of_pos_left (hassump.fiedler_simple h3) hα }
  have hx1 : linearSpectralEmbedding G T c' hassump.two_le_card ⬝ᵥ
      linearSpectralEmbedding G T c' hassump.two_le_card = 1 :=
    linearSpectralEmbedding_dotProduct_self G T c' hassump.two_le_card
  have hx0 : linearSpectralEmbedding G T c' hassump.two_le_card ⬝ᵥ (1 : V → ℝ) = 0 :=
    linearSpectralEmbedding_dotProduct_one hc' hconn' hassump.two_le_card
  have htot : ∀ y : V → ℝ, totalLinearIncoherence G T c' y = α * totalLinearIncoherence G T c y :=
    fun y ↦ by
      simp_rw [c', totalLinearIncoherence_def, totalIncoherence_def, mul_assoc, ← Finset.mul_sum]
  have hmin : totalLinearIncoherence G T c (linearSpectralEmbedding G T c' hassump.two_le_card) =
      totalLinearIncoherence G T c (linearSpectralEmbedding G T c hassump.two_le_card) := by
    apply mul_left_cancel₀ hα.ne'
    rw [← htot, (linearSpectralEmbedding_minimizes_totalLinearIncoherence hassump').1,
      fiedlerEigenvalue_smul_weights G T hα.le c hassump.two_le_card,
      (linearSpectralEmbedding_minimizes_totalLinearIncoherence hassump).1]; ring
  exact linearSpectralEmbedding_unique_up_to_sign hassump hx1 hx0 hmin

end LinearSpectralEmbedding

end Papers.arxiv_2207_13895
