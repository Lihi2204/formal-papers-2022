module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Stewart Fabila-Carrasco, Fernando
   Lledó, Olaf Post, "Isospectral graphs via spectral bracketing", arXiv:2207.03924,
   https://arxiv.org/abs/2207.03924, DOI: https://doi.org/10.1016/j.laa.2024.04.027. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03924.Basic

/-!
# Spectral Bracketing and Graph Perturbations

Formalizes Section 3 of Fabila-Carrasco, Lledó, and Post
(`arXiv:2207.03924v1`): the spectral shift preorder $G \preccurlyeq_t G'$, spectral bracketing
$G' \preccurlyeq_{t'} G \preccurlyeq_{t''} G'$, multiplicity stability under bracketing,
vertex-contraction spectral bracketing
$G^\mp \preccurlyeq \widetilde{G}^\mp \preccurlyeq_t G^\mp$,
the main spectral determination theorem, and the trace-sum and
known-eigenvalue extensions.

## Main declarations

- `Papers.arxiv_2207_03924.SpectralPreorder`,
  `Papers.arxiv_2207_03924.SignlessSpectralPreorder`,
  `Papers.arxiv_2207_03924.SpectralBracketing`,
  `Papers.arxiv_2207_03924.SignlessSpectralBracketing`
- `Papers.arxiv_2207_03924.count_eigenvalue_ge_of_spectralBracketing`,
  `Papers.arxiv_2207_03924.signless_count_eigenvalue_ge_of_spectralBracketing`
- `Papers.arxiv_2207_03924.contraction_spectralBracketing`,
  `Papers.arxiv_2207_03924.contraction_signlessSpectralBracketing`
- `Papers.arxiv_2207_03924.HasMultiplicityInSpec`,
  `Papers.arxiv_2207_03924.HasMultiplicityInSignlessSpec`,
  `Papers.arxiv_2207_03924.laplacianSpectrum_eq_biUnion_of_spectralBracketing`,
  `Papers.arxiv_2207_03924.signlessSpectrum_eq_biUnion_of_spectralBracketing`
- `Papers.arxiv_2207_03924.sum_laplacianSpectrum_eq_order`,
  `Papers.arxiv_2207_03924.laplacianSpectrum_eq_of_one_missing`,
  `Papers.arxiv_2207_03924.signlessSpectrum_eq_of_one_missing`,
  `Papers.arxiv_2207_03924.bipartite_mem_laplacianSpectrum_iff_two_sub`,
  `Papers.arxiv_2207_03924.bipartite_signlessSpectrum_eq_laplacianSpectrum`,
  `Papers.arxiv_2207_03924.bipartite_count_laplacianSpectrum_eq_two_sub`

## Source correspondence

Corresponds to `main.tex` Section 3: `\label{def:spectral-ordering}`, and `\label{rem:main.idea}`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_03924

open Finset Matrix SimpleGraph
open scoped Function

/-! ### 3.1 Spectral Preorder and Spectral Bracketing -/

section SpectralPreorder

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  (G : SimpleGraph V) (G' : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel G'.Adj]

/-- Spectral shift preorder `G ≼_t G'` for the standard Laplacian:
`|G| ≥ |G'| - t` and `λ_k(G) ≤ λ_{k + t}(G')` for all `0 ≤ k` with `k + t < |G'|`. -/
def SpectralPreorder (t : ℕ) : Prop :=
  Matrix.SpectralLe G.isHermitian_normLapMatrix G'.isHermitian_normLapMatrix t

/-- Spectral shift preorder `G^+ ≼_t (G')^+` for the signless standard Laplacian. -/
def SignlessSpectralPreorder (t : ℕ) : Prop :=
  Matrix.SpectralLe G.isHermitian_normSignlessLapMatrix G'.isHermitian_normSignlessLapMatrix t

end SpectralPreorder

section SpectralBracketingDef

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  (G' : SimpleGraph W) (G : SimpleGraph V) [DecidableRel G'.Adj] [DecidableRel G.Adj]

/-- Two-sided spectral bracketing `G' ≼_{t'} G ≼_{t''} G'` for the standard Laplacian. -/
def SpectralBracketing (t' t'' : ℕ) : Prop :=
  SpectralPreorder G' G t' ∧ SpectralPreorder G G' t''

/-- Two-sided spectral bracketing `(G')^+ ≼_{t'} G^+ ≼_{t''} (G')^+` for the signless standard
Laplacian. -/
def SignlessSpectralBracketing (t' t'' : ℕ) : Prop :=
  SignlessSpectralPreorder G' G t' ∧ SignlessSpectralPreorder G G' t''

end SpectralBracketingDef

section SpectralPreorder

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  (G : SimpleGraph V) (G' : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel G'.Adj]

/-- Definitional expansion of `SpectralPreorder`. -/
lemma spectralPreorder_def (t : ℕ) :
    SpectralPreorder G G' t =
      Matrix.SpectralLe G.isHermitian_normLapMatrix G'.isHermitian_normLapMatrix t := rfl

/-- Definitional expansion of `SignlessSpectralPreorder`. -/
lemma signlessSpectralPreorder_def (t : ℕ) :
    SignlessSpectralPreorder G G' t =
      Matrix.SpectralLe G.isHermitian_normSignlessLapMatrix
        G'.isHermitian_normSignlessLapMatrix t := rfl

/-- Reflexivity `G ≼_0 G` of the spectral preorder. -/
theorem spectralPreorder_refl : SpectralPreorder G G 0 :=
  Matrix.SpectralLe.refl G.isHermitian_normLapMatrix

/-- Reflexivity `G^+ ≼_0 G^+` of the signless spectral preorder. -/
theorem signlessSpectralPreorder_refl : SignlessSpectralPreorder G G 0 :=
  Matrix.SpectralLe.refl G.isHermitian_normSignlessLapMatrix

/-- Transitivity of the spectral preorder: `G ≼_{t'} G'` and `G' ≼_{t''} G''` imply
`G ≼_{t' + t''} G''`. -/
theorem spectralPreorder_trans {U : Type*} [Fintype U] [DecidableEq U] {G'' : SimpleGraph U}
    [DecidableRel G''.Adj] {t' t'' : ℕ}
    (h1 : SpectralPreorder G G' t') (h2 : SpectralPreorder G' G'' t'') :
    SpectralPreorder G G'' (t' + t'') :=
  Matrix.SpectralLe.trans h1 h2

/-- Transitivity of the signless spectral preorder. -/
theorem signlessSpectralPreorder_trans {U : Type*} [Fintype U] [DecidableEq U]
    {G'' : SimpleGraph U} [DecidableRel G''.Adj] {t' t'' : ℕ}
    (h1 : SignlessSpectralPreorder G G' t') (h2 : SignlessSpectralPreorder G' G'' t'') :
    SignlessSpectralPreorder G G'' (t' + t'') :=
  Matrix.SpectralLe.trans h1 h2

/-- **Proposition 3.4**: if `G' ≼_{t'} G ≼_{t''} G'` and `λ` has
multiplicity `μ` in `σ(G')`, then `λ` has multiplicity at least `μ - (t' + t'')` in `σ(G)`. -/
theorem count_eigenvalue_ge_of_spectralBracketing {t' t'' : ℕ}
    (hbr : SpectralBracketing G' G t' t'') (lam : ℝ) :
    (laplacianSpectrum G').count lam - (t' + t'') ≤ (laplacianSpectrum G).count lam := by
  simpa only [laplacianSpectrum_def, Multiset.coe_count] using
    Matrix.SpectralLe.count_le_count_of_interlacing hbr.1 hbr.2 lam

/-- Signless counterpart of Proposition 3.4. -/
theorem signless_count_eigenvalue_ge_of_spectralBracketing {t' t'' : ℕ}
    (hbr : SignlessSpectralBracketing G' G t' t'') (lam : ℝ) :
    (signlessSpectrum G').count lam - (t' + t'') ≤ (signlessSpectrum G).count lam := by
  simpa only [signlessSpectrum_def, Multiset.coe_count] using
    Matrix.SpectralLe.count_le_count_of_interlacing hbr.1 hbr.2 lam

end SpectralPreorder

/-! ### 3.2 Spectral Bracketing and Vertex Contraction -/

section VertexContractionBracketing

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private lemma normLapMatrix_contractGraph_eq (r : Setoid V) [Fintype (Quotient r)]
    [DecidableEq (Quotient r)] [DecidableRel (contractGraph G r).Adj] :
    (contractGraph G r).normLapMatrix = (G.contractVertices r).normLapMatrix := by
  simp only [contractGraph_def]; congr

omit [DecidableEq V] in
private lemma normSignlessLapMatrix_contractGraph_eq (r : Setoid V) [Fintype (Quotient r)]
    [DecidableEq (Quotient r)] [DecidableRel (contractGraph G r).Adj] :
    (contractGraph G r).normSignlessLapMatrix =
      (G.contractVertices r).normSignlessLapMatrix := by
  simp only [contractGraph_def]; congr

/-- **Proposition 3.5**: contracting vertices of a graph `G` without
isolated vertices along an admissible equivalence relation `r` yields
`G ≼ G / r ≼_t G` with shrinking number `t = |G| - |G / r|`. -/
theorem contraction_spectralBracketing (r : Setoid V) [Fintype (Quotient r)]
    [DecidableEq (Quotient r)] [DecidableRel (contractGraph G r).Adj]
    (hdeg : HasNoIsolatedVertices G) (hr : IsAdmissibleContraction G r) :
    SpectralBracketing G (contractGraph G r) 0 (shrinkingNumber G r) := by
  have hM := normLapMatrix_contractGraph_eq G r
  refine ⟨?_, ?_⟩
  · rw [spectralPreorder_def]
    convert hr.spectralLe_normLapMatrix hdeg using 2
  · rw [spectralPreorder_def, shrinkingNumber_def]
    convert hr.spectralLe_normLapMatrix_shift hdeg using 2

/-- Symmetric reading `G / r ≼_t G ≼ G / r` of Proposition 3.5. -/
theorem contraction_spectralBracketing_symm (r : Setoid V) [Fintype (Quotient r)]
    [DecidableEq (Quotient r)] [DecidableRel (contractGraph G r).Adj]
    (hdeg : HasNoIsolatedVertices G) (hr : IsAdmissibleContraction G r) :
    SpectralBracketing (contractGraph G r) G (shrinkingNumber G r) 0 :=
  ⟨(contraction_spectralBracketing G r hdeg hr).2,
    (contraction_spectralBracketing G r hdeg hr).1⟩

/-- **Proposition 3.5 (`\label{prp:homomorphism}`, signless version)**:
`G^+ ≼ (G / r)^+ ≼_t G^+` with shrinking number `t = |G| - |G / r|`. -/
theorem contraction_signlessSpectralBracketing (r : Setoid V) [Fintype (Quotient r)]
    [DecidableEq (Quotient r)] [DecidableRel (contractGraph G r).Adj]
    (hdeg : HasNoIsolatedVertices G) (hr : IsAdmissibleContraction G r) :
    SignlessSpectralBracketing G (contractGraph G r) 0 (shrinkingNumber G r) := by
  have hM := normSignlessLapMatrix_contractGraph_eq G r
  refine ⟨?_, ?_⟩
  · rw [signlessSpectralPreorder_def]
    convert hr.spectralLe_normSignlessLapMatrix hdeg using 2
  · rw [signlessSpectralPreorder_def, shrinkingNumber_def]
    convert hr.spectralLe_normSignlessLapMatrix_shift hdeg using 2

/-- Symmetric reading `(G / r)^+ ≼_t G^+ ≼ (G / r)^+` of Proposition 3.5. -/
theorem contraction_signlessSpectralBracketing_symm (r : Setoid V) [Fintype (Quotient r)]
    [DecidableEq (Quotient r)] [DecidableRel (contractGraph G r).Adj]
    (hdeg : HasNoIsolatedVertices G) (hr : IsAdmissibleContraction G r) :
    SignlessSpectralBracketing (contractGraph G r) G (shrinkingNumber G r) 0 :=
  ⟨(contraction_signlessSpectralBracketing G r hdeg hr).2,
    (contraction_signlessSpectralBracketing G r hdeg hr).1⟩

end VertexContractionBracketing

/-! ### 3.3 Determination of the Spectrum by Spectral Bracketing -/

section SpectralDetermination

/-- **Definition 3.6**: multiset `Λ` has multiplicity at least `μ` in `σ(G)` (`Λ^{(μ)} ⊂ σ(G)`). -/
def HasMultiplicityInSpec {V : Type*} [Fintype V] [DecidableEq V]
    (S : Multiset ℝ) (mu : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  mu • S ≤ ((laplacianSpectrum G : List ℝ) : Multiset ℝ)

/-- Definitional expansion of `HasMultiplicityInSpec`. -/
lemma hasMultiplicityInSpec_def {V : Type*} [Fintype V] [DecidableEq V]
    (S : Multiset ℝ) (mu : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasMultiplicityInSpec S mu G = (mu • S ≤ ((laplacianSpectrum G : List ℝ) : Multiset ℝ)) := rfl

/-- **Definition 3.6 (signless)**: multiset `Λ` has multiplicity at least `μ` in `σ(G^+)`. -/
def HasMultiplicityInSignlessSpec {V : Type*} [Fintype V] [DecidableEq V]
    (S : Multiset ℝ) (mu : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  mu • S ≤ ((signlessSpectrum G : List ℝ) : Multiset ℝ)

/-- Definitional expansion of `HasMultiplicityInSignlessSpec`. -/
lemma hasMultiplicityInSignlessSpec_def {V : Type*} [Fintype V] [DecidableEq V]
    (S : Multiset ℝ) (mu : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasMultiplicityInSignlessSpec S mu G =
      (mu • S ≤ ((signlessSpectrum G : List ℝ) : Multiset ℝ)) := rfl

/-- **Theorem 3.7**: if `G` is spectrally bracketed by auxiliary
graphs `G_j` (`j ∈ J`) with `G_j ≼_{t'_j} G ≼_{t''_j} G_j`, pairwise disjoint spectral sets
`Λ_j` of multiplicities `μ_j > t'_j + t''_j`, and `|G| = ∑_{j ∈ J} (μ_j - t_j) |Λ_j|`, then
`σ(G) = ⊎_{j ∈ J} Λ_j^{(μ_j - t_j)}`. -/
theorem laplacianSpectrum_eq_biUnion_of_spectralBracketing
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {J : Type*} [Fintype J] {W : J → Type*} [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
    (G_aux : ∀ j, SimpleGraph (W j)) [∀ j, DecidableRel (G_aux j).Adj]
    (Λ : J → Finset ℝ) (t' t'' mu : J → ℕ)
    (hbr : ∀ j, SpectralBracketing (G_aux j) G (t' j) (t'' j))
    (hmult : ∀ j, HasMultiplicityInSpec (Λ j).val (mu j) (G_aux j))
    (hdisj : Pairwise (Disjoint on Λ))
    (hcard : graphOrder G = ∑ j : J, (mu j - (t' j + t'' j)) * (Λ j).card) :
    ((laplacianSpectrum G : List ℝ) : Multiset ℝ) =
      ∑ j : J, (mu j - (t' j + t'' j)) • (Λ j).val :=
  Matrix.eq_sum_nsmul_of_spectral_bracketing G.isHermitian_normLapMatrix
    (fun j ↦ (G_aux j).isHermitian_normLapMatrix) hdisj
    (fun j ↦ (hbr j).1) (fun j ↦ (hbr j).2)
    (fun j lam hlam ↦ by
      have hc := Multiset.le_iff_count.mp (hmult j) lam
      rw [Multiset.count_nsmul, Multiset.count_eq_of_nodup (Λ j).nodup] at hc
      simp only [Finset.mem_val.mpr hlam, ↓reduceIte, mul_one] at hc
      exact hc)
    hcard

/-- **Theorem 3.7 (`\label{thm:main.idea}`, signless Laplacian)**: multiset determination of
`σ(G^+)` by spectral bracketing. -/
theorem signlessSpectrum_eq_biUnion_of_spectralBracketing
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {J : Type*} [Fintype J] {W : J → Type*} [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
    (G_aux : ∀ j, SimpleGraph (W j)) [∀ j, DecidableRel (G_aux j).Adj]
    (Λ : J → Finset ℝ) (t' t'' mu : J → ℕ)
    (hbr : ∀ j, SignlessSpectralBracketing (G_aux j) G (t' j) (t'' j))
    (hmult : ∀ j, HasMultiplicityInSignlessSpec (Λ j).val (mu j) (G_aux j))
    (hdisj : Pairwise (Disjoint on Λ))
    (hcard : graphOrder G = ∑ j : J, (mu j - (t' j + t'' j)) * (Λ j).card) :
    ((signlessSpectrum G : List ℝ) : Multiset ℝ) =
      ∑ j : J, (mu j - (t' j + t'' j)) • (Λ j).val :=
  Matrix.eq_sum_nsmul_of_spectral_bracketing G.isHermitian_normSignlessLapMatrix
    (fun j ↦ (G_aux j).isHermitian_normSignlessLapMatrix) hdisj
    (fun j ↦ (hbr j).1) (fun j ↦ (hbr j).2)
    (fun j lam hlam ↦ by
      have hc := Multiset.le_iff_count.mp (hmult j) lam
      rw [Multiset.count_nsmul, Multiset.count_eq_of_nodup (Λ j).nodup] at hc
      simp only [Finset.mem_val.mpr hlam, ↓reduceIte, mul_one] at hc
      exact hc)
    hcard

private lemma sum_ofFn_eigenvaluesInc_eq_trace {U : Type*} [Fintype U] [DecidableEq U]
    {M : Matrix U U ℝ} (hM : M.IsHermitian) :
    (List.ofFn hM.eigenvaluesInc).sum = M.trace := by
  let c : Fin (Fintype.card U) ≃ Fin (Fintype.card U) := Fin.revPerm
  let e : U ≃ Fin (Fintype.card U) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card U))).symm
  have htr := hM.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [List.sum_ofFn]
  calc ∑ i : Fin (Fintype.card U), hM.eigenvaluesInc i
      = ∑ i : Fin (Fintype.card U), hM.eigenvalues₀ i :=
        Fintype.sum_equiv c _ _ fun i ↦ by simp [c, IsHermitian.eigenvaluesInc_def]
    _ = ∑ v : U, hM.eigenvalues v :=
        (Fintype.sum_equiv e _ _ fun v ↦ by simp [e, Matrix.IsHermitian.eigenvalues]).symm
    _ = M.trace := htr.symm

/-- **Remark 3.8(b) trace identity**: when `G` has no isolated vertices, the sum of all
eigenvalues in `σ(G)` equals `tr(Δ_G) = |G|`. -/
theorem sum_laplacianSpectrum_eq_order {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : HasNoIsolatedVertices G) :
    (laplacianSpectrum G).sum = (graphOrder G : ℝ) := by
  have htr : G.normLapMatrix.trace = (Fintype.card V : ℝ) := by
    simp [Matrix.trace, fun i ↦ (hdeg i).ne']
  rw [laplacianSpectrum_def, sum_ofFn_eigenvaluesInc_eq_trace, htr, graphOrder_def]

/-- **Remark 3.8(b) trace identity (signless)**: when `G` has no isolated vertices, the sum of all
eigenvalues in `σ(G^+)` equals `tr(Δ_{G^+}) = |G|`. -/
theorem sum_signlessSpectrum_eq_order {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : HasNoIsolatedVertices G) :
    (signlessSpectrum G).sum = (graphOrder G : ℝ) := by
  have htr : G.normSignlessLapMatrix.trace = (Fintype.card V : ℝ) := by
    simp [Matrix.trace, fun i ↦ (hdeg i).ne']
  rw [signlessSpectrum_def, sum_ofFn_eigenvaluesInc_eq_trace, htr, graphOrder_def]

private lemma sum_nat_sub_eq_subtype {J : Type*} [Fintype J] {α : Type*} [AddCommMonoid α]
    (t' t'' mu : J → ℕ) (f : J → ℕ → α) (hf0 : ∀ j, f j 0 = 0) :
    ∑ j : J, f j (mu j - (t' j + t'' j)) =
      ∑ j : {j : J // t' j + t'' j < mu j}, f j.1 (mu j.1 - (t' j.1 + t'' j.1)) := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun j : J ↦ t' j + t'' j < mu j)
    (fun _ ↦ by simp) (fun j ↦ f j (mu j - (t' j + t'' j))), Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · rfl
  · rw [Nat.sub_eq_zero_of_le (not_lt.mp hj), hf0]

/-- **Remark 3.8(b)**: if `∑_{j ∈ J} (μ_j - t_j) |Λ_j| = |G| - 1`,
then the single missing eigenvalue is uniquely determined by the trace `tr(Δ_G) = |G|`. -/
theorem laplacianSpectrum_eq_of_one_missing
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : HasNoIsolatedVertices G)
    {J : Type*} [Fintype J] {W : J → Type*} [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
    (G_aux : ∀ j, SimpleGraph (W j)) [∀ j, DecidableRel (G_aux j).Adj]
    (Λ : J → Finset ℝ) (t' t'' mu : J → ℕ)
    (hbr : ∀ j, SpectralBracketing (G_aux j) G (t' j) (t'' j))
    (hmult : ∀ j, HasMultiplicityInSpec (Λ j).val (mu j) (G_aux j))
    (hdisj : Pairwise (Disjoint on Λ))
    (hcard : graphOrder G = (∑ j : J, (mu j - (t' j + t'' j)) * (Λ j).card) + 1) :
    ((laplacianSpectrum G : List ℝ) : Multiset ℝ) =
      (∑ j : J, (mu j - (t' j + t'' j)) • (Λ j).val) +
        {(graphOrder G : ℝ) -
          ∑ j : J, ((mu j - (t' j + t'' j) : ℕ) : ℝ) * ∑ lam ∈ Λ j, lam} := by
  have htr : G.normLapMatrix.trace = (graphOrder G : ℝ) := by
    rw [graphOrder_def]
    simp [Matrix.trace, fun i ↦ (hdeg i).ne']
  have hc1 := sum_nat_sub_eq_subtype t' t'' mu (fun j k ↦ k * (Λ j).card) (fun _ ↦ zero_mul _)
  have hc2 := sum_nat_sub_eq_subtype t' t'' mu (fun j k ↦ k • (Λ j).val) (fun _ ↦ zero_nsmul _)
  have hc3 : (∑ j : J, ((mu j - (t' j + t'' j) : ℕ) : ℝ) * ∑ lam ∈ Λ j, lam) =
      ∑ j : {j : J // t' j + t'' j < mu j},
        ((mu j.1 : ℝ) - ((t' j.1 : ℝ) + (t'' j.1 : ℝ))) * ∑ lam ∈ Λ j.1, lam := by
    rw [sum_nat_sub_eq_subtype t' t'' mu
      (fun j k ↦ (k : ℝ) * ∑ lam ∈ Λ j, lam) (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_sub j.2.le, Nat.cast_add]
  rw [← htr, hc2, hc3, add_comm, Multiset.singleton_add]
  exact Matrix.eq_trace_sub_sum_of_one_missing G.isHermitian_normLapMatrix
    (fun j : {j : J // t' j + t'' j < mu j} ↦ (G_aux j.1).isHermitian_normLapMatrix)
    (fun _ _ hne ↦ hdisj (Subtype.coe_ne_coe.mpr hne)) (fun j ↦ j.2)
    (fun j ↦ (hbr j.1).1) (fun j ↦ (hbr j.1).2)
    (fun j lam hlam ↦ by
      have hc := Multiset.le_iff_count.mp (hmult j.1) lam
      rw [Multiset.count_nsmul, Multiset.count_eq_of_nodup (Λ j.1).nodup] at hc
      simp only [Finset.mem_val.mpr hlam, ↓reduceIte, mul_one] at hc
      exact hc)
    (hcard.trans (congrArg (· + 1) hc1)).symm

/-- **Remark 3.8(b) (`\label{one.ev.missing}`, signless)**: recovery of the single missing
eigenvalue in `σ(G^+)` via `tr(Δ_{G^+}) = |G|`. -/
theorem signlessSpectrum_eq_of_one_missing
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : HasNoIsolatedVertices G)
    {J : Type*} [Fintype J] {W : J → Type*} [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
    (G_aux : ∀ j, SimpleGraph (W j)) [∀ j, DecidableRel (G_aux j).Adj]
    (Λ : J → Finset ℝ) (t' t'' mu : J → ℕ)
    (hbr : ∀ j, SignlessSpectralBracketing (G_aux j) G (t' j) (t'' j))
    (hmult : ∀ j, HasMultiplicityInSignlessSpec (Λ j).val (mu j) (G_aux j))
    (hdisj : Pairwise (Disjoint on Λ))
    (hcard : graphOrder G = (∑ j : J, (mu j - (t' j + t'' j)) * (Λ j).card) + 1) :
    ((signlessSpectrum G : List ℝ) : Multiset ℝ) =
      (∑ j : J, (mu j - (t' j + t'' j)) • (Λ j).val) +
        {(graphOrder G : ℝ) -
          ∑ j : J, ((mu j - (t' j + t'' j) : ℕ) : ℝ) * ∑ lam ∈ Λ j, lam} := by
  have htr : G.normSignlessLapMatrix.trace = (graphOrder G : ℝ) := by
    rw [graphOrder_def]
    simp [Matrix.trace, fun i ↦ (hdeg i).ne']
  have hc1 := sum_nat_sub_eq_subtype t' t'' mu (fun j k ↦ k * (Λ j).card) (fun _ ↦ zero_mul _)
  have hc2 := sum_nat_sub_eq_subtype t' t'' mu (fun j k ↦ k • (Λ j).val) (fun _ ↦ zero_nsmul _)
  have hc3 : (∑ j : J, ((mu j - (t' j + t'' j) : ℕ) : ℝ) * ∑ lam ∈ Λ j, lam) =
      ∑ j : {j : J // t' j + t'' j < mu j},
        ((mu j.1 : ℝ) - ((t' j.1 : ℝ) + (t'' j.1 : ℝ))) * ∑ lam ∈ Λ j.1, lam := by
    rw [sum_nat_sub_eq_subtype t' t'' mu
      (fun j k ↦ (k : ℝ) * ∑ lam ∈ Λ j, lam) (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_sub j.2.le, Nat.cast_add]
  rw [← htr, hc2, hc3, add_comm, Multiset.singleton_add]
  exact Matrix.eq_trace_sub_sum_of_one_missing G.isHermitian_normSignlessLapMatrix
    (fun j : {j : J // t' j + t'' j < mu j} ↦ (G_aux j.1).isHermitian_normSignlessLapMatrix)
    (fun _ _ hne ↦ hdisj (Subtype.coe_ne_coe.mpr hne)) (fun j ↦ j.2)
    (fun j ↦ (hbr j.1).1) (fun j ↦ (hbr j.1).2)
    (fun j lam hlam ↦ by
      have hc := Multiset.le_iff_count.mp (hmult j.1) lam
      rw [Multiset.count_nsmul, Multiset.count_eq_of_nodup (Λ j.1).nodup] at hc
      simp only [Finset.mem_val.mpr hlam, ↓reduceIte, mul_one] at hc
      exact hc)
    (hcard.trans (congrArg (· + 1) hc1)).symm

/-- **Remark 3.8(b) known-eigenvalue singleton**: any known eigenvalue `lam ∈ σ(G)` can be
placed as a singleton set `{lam}` with auxiliary graph `G`, `t' = t'' = 0`, and `μ = 1`. -/
theorem knownEigenvalue_singleton_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} (hlam : lam ∈ laplacianSpectrum G) :
    SpectralBracketing G G 0 0 ∧ HasMultiplicityInSpec ({lam} : Finset ℝ).val 1 G := by
  refine ⟨⟨spectralPreorder_refl G, spectralPreorder_refl G⟩, ?_⟩
  rw [HasMultiplicityInSpec, one_smul]
  exact Multiset.singleton_le.mpr (Multiset.mem_coe.mpr hlam)

/-- **Remark 3.8(b) known-eigenvalue singleton (signless)**: any known eigenvalue `lam ∈ σ(G^+)`
can be placed as a singleton set `{lam}` with auxiliary graph `G`, `t' = t'' = 0`, and `μ = 1`. -/
theorem knownEigenvalue_singleton_signlessSpec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} (hlam : lam ∈ signlessSpectrum G) :
    SignlessSpectralBracketing G G 0 0 ∧
      HasMultiplicityInSignlessSpec ({lam} : Finset ℝ).val 1 G := by
  refine ⟨⟨signlessSpectralPreorder_refl G, signlessSpectralPreorder_refl G⟩, ?_⟩
  rw [HasMultiplicityInSignlessSpec, one_smul]
  exact Multiset.singleton_le.mpr (Multiset.mem_coe.mpr hlam)

/-- **Remark 3.8(b) bipartite spectral symmetry**: when `G` is bipartite without isolated
vertices, `λ ∈ σ(G)` if and only if `2 - λ ∈ σ(G)`. -/
theorem bipartite_mem_laplacianSpectrum_iff_two_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : HasNoIsolatedVertices G)
    (hbip : G.IsBipartite) (lam : ℝ) :
    lam ∈ laplacianSpectrum G ↔ 2 - lam ∈ laplacianSpectrum G := by
  rw [← Multiset.mem_coe, ← Multiset.mem_coe, coe_laplacianSpectrum_eq_roots_charpoly]
  conv_rhs =>
    rw [← hbip.charpoly_normSignlessLapMatrix_eq,
      G.roots_charpoly_normSignlessLapMatrix_eq_map_two_sub hdeg, Multiset.mem_map]
  refine ⟨fun h ↦ ⟨lam, h, rfl⟩, fun ⟨x, hx, hxeq⟩ ↦ ?_⟩
  have hxl : x = lam := by linarith
  rwa [hxl] at hx

/-- **Remark 3.8(b) bipartite signless-Laplacian coincidence**: when `G` is bipartite, the
ordered spectra `σ(G^+)` and `σ(G)` coincide. -/
theorem bipartite_signlessSpectrum_eq_laplacianSpectrum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    signlessSpectrum G = laplacianSpectrum G := by
  have hroots : ((signlessSpectrum G : List ℝ) : Multiset ℝ) =
      ((laplacianSpectrum G : List ℝ) : Multiset ℝ) := by
    rw [coe_signlessSpectrum_eq_roots_charpoly, coe_laplacianSpectrum_eq_roots_charpoly,
      hbip.charpoly_normSignlessLapMatrix_eq]
  have hs1 : (signlessSpectrum G).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦
      G.isHermitian_normSignlessLapMatrix.eigenvaluesInc_mono hij.le
  have hs2 : (laplacianSpectrum G).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦
      G.isHermitian_normLapMatrix.eigenvaluesInc_mono hij.le
  exact (Multiset.coe_eq_coe.mp hroots).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hs1 hs2

/-- **Remark 3.8(b) bipartite spectral multiplicity symmetry**: when `G` is bipartite without
isolated vertices, `λ` and `2 - λ` have the same multiplicity in `σ(G)`. -/
theorem bipartite_count_laplacianSpectrum_eq_two_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : HasNoIsolatedVertices G)
    (hbip : G.IsBipartite) (lam : ℝ) :
    (laplacianSpectrum G).count lam = (laplacianSpectrum G).count (2 - lam) := by
  rw [← Multiset.coe_count, ← Multiset.coe_count, coe_laplacianSpectrum_eq_roots_charpoly]
  conv_rhs =>
    rw [← hbip.charpoly_normSignlessLapMatrix_eq,
      G.roots_charpoly_normSignlessLapMatrix_eq_map_two_sub hdeg]
  exact (Multiset.count_map_eq_count' (fun x : ℝ ↦ 2 - x) G.normLapMatrix.charpoly.roots
    (fun a b (h : (2 : ℝ) - a = 2 - b) ↦ by linarith) lam).symm

end SpectralDetermination

end Papers.arxiv_2207_03924

end
