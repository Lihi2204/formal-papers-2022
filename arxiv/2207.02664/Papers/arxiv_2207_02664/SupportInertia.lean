module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lei Zhang, Yaoping Hou, "Nodal domain theorems of signed hypergraphs", arXiv:2207.02664 (v2),
https://arxiv.org/abs/2207.02664. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_02664.QuadraticInertia

import Papers.arxiv_2207_02664.DuvalReiner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Shifted Inertia, Interlacing Counting, and Support Quadratic Bridge

This module formalizes the shifted Hermitian inertia identity, Cauchy interlacing inertia
counting on principal submatrices, and the `2`-uniform quadratic-form bridge on the nonzero support
`Ω = {v | f v ≠ 0}` linking `posInertia ((symmNormLaplacian - μ I)_Ω)` to `S(f)`, `l(Γ[Ω])`,
and `l_+(Γ, f)` via Lemma 4.2, Lemma 3.5, and Lemma 5.10 (Zhang–Hou, `arXiv:2207.02664v2`).

## Main declarations

- `SignedHypergraph.posInertia_sub_smul_one_eq`: positive inertia of `A - μ • 1` counts
  eigenvalues strictly exceeding `μ`.
- `SignedHypergraph.le_card_sub_posInertia_submatrix`: principal-submatrix Cauchy interlacing
  bound `(t : ℤ) - (|V| - |S|) ≤ |S| - posInertia ((M - μ • 1)_S)`.
- `SignedHypergraph.adjMatrix_eq_ite_edgeSign_of_twoUniform`,
  `SignedHypergraph.cyclomaticNum_eq_of_edgeEquiv`: `2`-uniform off-diagonal adjacency entry and
  cyclomatic-number invariance under edge-preserving vertex equivalences.
- `SignedHypergraph.supportSub_card_sub_posInertia_le`: `2`-uniform quadratic-form lower bound on
  the nonzero support `Ω = {v | f v ≠ 0}`.

## Source correspondence

- `111.tex` (`arXiv:2207.02664v2`):
  - Section 5:
    `SignedHypergraph.posInertia_sub_smul_one_eq`,
    `SignedHypergraph.le_card_sub_posInertia_submatrix`,
    `SignedHypergraph.supportSub_card_sub_posInertia_le`.
-/

public section

namespace Papers.arxiv_2207_02664

open scoped BigOperators Finset InnerProductSpace Matrix

namespace SignedHypergraph

/-! ### 1. Shifted Inertia and Interlacing Counting -/

section ShiftedInertia

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma eigenvaluesInc_sub_smul_one {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (μ : ℝ)
    (j : Fin (Fintype.card ι)) :
    (hA.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all μ))).eigenvaluesInc j =
      hA.eigenvaluesInc j - μ := by
  let hSub := hA.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all μ))
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let hTsub := Matrix.isSymmetric_toEuclideanLin_iff.mpr hSub
  let hn : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  let b := hT.eigenvectorBasis hn
  have hanti : Antitone (fun i : Fin (Fintype.card ι) ↦ hT.eigenvalues hn i - μ) :=
    fun i₁ i₂ hij ↦ sub_le_sub_right (hT.eigenvalues_antitone hn hij) μ
  have hev : ∀ i : Fin (Fintype.card ι),
      (A - μ • (1 : Matrix ι ι ℝ)).toEuclideanLin (b i) =
        (hT.eigenvalues hn i - μ) • b i := fun i ↦ by
    apply WithLp.ofLp_injective 2
    have h1 : (A.toEuclideanLin (b i)).ofLp = A *ᵥ (b i).ofLp := rfl
    have h2 : A.toEuclideanLin (b i) = hT.eigenvalues hn i • b i := hT.apply_eigenvectorBasis hn i
    have h3 : A *ᵥ (b i).ofLp = hT.eigenvalues hn i • (b i).ofLp := by
      rw [← h1, h2]; rfl
    change (A - μ • (1 : Matrix ι ι ℝ)) *ᵥ (b i).ofLp = ((hT.eigenvalues hn i - μ) • b i).ofLp
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h3, sub_smul]; rfl
  have heq := hTsub.eigenvalues_eq_of_eigenbasis hn b hanti hev
  have hl : hSub.eigenvaluesInc j = hTsub.eigenvalues hn j.rev := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def]; rfl
  have hr : hA.eigenvaluesInc j = hT.eigenvalues hn j.rev := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def]; rfl
  rw [hl, hr, heq]

/-- Positive index of inertia of `A - μ • 1` equals the number of eigenvalues of `A` strictly
exceeding `μ`. -/
theorem posInertia_sub_smul_one_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (μ : ℝ) :
    posInertia (hA.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all μ))) =
      #{j : Fin (Fintype.card ι) | μ < hA.eigenvaluesInc j} := by
  rw [posInertia_eq_card_eigenvaluesInc]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eigenvaluesInc_sub_smul_one hA μ j]
  exact sub_pos

end ShiftedInertia

section InterlacingCount

private lemma submatrix_sub_smul_one {V : Type*} [DecidableEq V] (Γ : SignedHypergraph V)
    (S : Finset V) (μ : ℝ) :
    (Γ.symmNormLaplacian - μ • (1 : Matrix V V ℝ)).submatrix
        (Function.Embedding.subtype (· ∈ S)) (Function.Embedding.subtype (· ∈ S)) =
      Γ.symmNormLaplacian.submatrix
          (Function.Embedding.subtype (· ∈ S)) (Function.Embedding.subtype (· ∈ S)) -
        μ • (1 : Matrix S S ℝ) := by
  ext i j
  simp [Matrix.submatrix_apply, Matrix.one_apply, Subtype.val_injective.eq_iff]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Principal-submatrix Cauchy interlacing count: if every eigenvalue of `Γ` of index `< t`
satisfies `Γ.eigenvalues i ≤ μ`, then on any subset `S : Finset V`,
`(t : ℤ) - (|V| - |S|) ≤ |S| - posInertia ((Γ.symmNormLaplacian - μ • 1)_S)`. -/
theorem le_card_sub_posInertia_submatrix (Γ : SignedHypergraph V) (S : Finset V) (μ : ℝ)
    {t : ℕ} (ht : t ≤ Fintype.card V)
    (hle : ∀ i : Fin (Fintype.card V), i.1 < t → Γ.eigenvalues i ≤ μ) :
    (t : ℤ) - ((Fintype.card V : ℤ) - (S.card : ℤ)) ≤
      (S.card : ℤ) - (posInertia ((Γ.isHermitian_symmNormLaplacian.sub
        (Matrix.isHermitian_one.smul (IsSelfAdjoint.all μ))).submatrix
          (Function.Embedding.subtype (· ∈ S))) : ℤ) := by
  classical
  let hSub := Γ.isHermitian_symmNormLaplacian.submatrix (Function.Embedding.subtype (· ∈ S))
  let hSubShift := hSub.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all μ))
  let hLHS := (Γ.isHermitian_symmNormLaplacian.sub
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all μ))).submatrix
      (Function.Embedding.subtype (· ∈ S))
  have hp_eq : posInertia hLHS = #{j : Fin (Fintype.card S) | μ < hSub.eigenvaluesInc j} := by
    rw [posInertia_congr_eq (submatrix_sub_smul_one Γ S μ) hLHS hSubShift,
      posInertia_sub_smul_one_eq hSub μ]
  rw [hp_eq]
  have hS_le : Fintype.card S ≤ Fintype.card V :=
    Fintype.card_le_of_embedding (Function.Embedding.subtype (· ∈ S))
  let d : ℕ := t - (Fintype.card V - Fintype.card S)
  have hd_le : d ≤ Fintype.card S := by omega
  let J : Finset (Fin (Fintype.card S)) :=
    Finset.univ.filter (fun j : Fin (Fintype.card S) ↦ hSub.eigenvaluesInc j ≤ μ)
  have hd_le_J : d ≤ J.card := by
    let φ : Fin d → Fin (Fintype.card S) := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hd_le⟩
    have hφ_inj : Function.Injective φ := fun a b h ↦
      Fin.ext (congrArg (fun k : Fin (Fintype.card S) ↦ k.1) h)
    have hφ_mem : ∀ i : Fin d, φ i ∈ J := fun i ↦ by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hinter := (Γ.eigenvalues_submatrix_interlace S (φ i)).2
      have hidx : (φ i).1 + (Fintype.card V - Fintype.card S) < t := by
        change i.1 + (Fintype.card V - Fintype.card S) < t; omega
      exact hinter.trans (hle _ hidx)
    simpa [Fintype.card_fin] using
      Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin d)))
        φ (fun i _ ↦ hφ_mem i) (fun a _ b _ h ↦ hφ_inj h)
  have hpart : J.card + #{j : Fin (Fintype.card S) | μ < hSub.eigenvaluesInc j} =
      Fintype.card S := by
    dsimp only [J]
    simp_rw [← not_le]
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hSc : Fintype.card S = S.card := Fintype.card_coe S
  omega

end InterlacingCount

/-! ### 2. Quadratic Form Bridge on Support `Ω` -/

section SupportQuadraticBridge

private lemma eq_of_isHermitian_dotProduct_eq {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (heq : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x)) : A = B := by
  classical
  have hAs : Aᵀ = A := Matrix.conjTranspose_eq_transpose_of_trivial A ▸ hA.eq
  have hBs : Bᵀ = B := Matrix.conjTranspose_eq_transpose_of_trivial B ▸ hB.eq
  have hquad_single : ∀ (M : Matrix ι ι ℝ) (i : ι),
      (Pi.single i (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single i 1) = M i i := fun M i ↦ by
    simp [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  have hquad_pair : ∀ (M : Matrix ι ι ℝ), Mᵀ = M → ∀ i j : ι,
      (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ (M *ᵥ (Pi.single i 1 + Pi.single j 1)) =
        M i i + 2 * M i j + M j j := fun M hMs i j ↦ by
    have hMji : M j i = M i j := congrFun (congrFun hMs i) j
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul, single_dotProduct, one_mul, Matrix.col_apply, hMji]
    ring
  ext i j
  have hii := (hquad_single A i).symm.trans ((heq (Pi.single i 1)).trans (hquad_single B i))
  have hjj := (hquad_single A j).symm.trans ((heq (Pi.single j 1)).trans (hquad_single B j))
  have hij := (hquad_pair A hAs i j).symm.trans
    ((heq (Pi.single i 1 + Pi.single j 1)).trans (hquad_pair B hBs i j))
  linarith

/-- On a `2`-uniform signed hypergraph, the off-diagonal adjacency entry `adjMatrix u w` equals
`edgeSign {u, w}` when `{u, w} ∈ edges` and `0` otherwise. -/
theorem adjMatrix_eq_ite_edgeSign_of_twoUniform {V : Type*} [DecidableEq V]
    (Γ : SignedHypergraph V) (h2 : ∀ e ∈ Γ.edges, e.card = 2) {u w : V} (huw : u ≠ w) :
    Γ.adjMatrix u w = if ({u, w} : Finset V) ∈ Γ.edges then Γ.edgeSign {u, w} else 0 := by
  rw [Γ.adjMatrix_apply_of_ne huw]
  by_cases he : ({u, w} : Finset V) ∈ Γ.edges
  · rw [ite_eq_left_iff.mpr fun h ↦ (h he).elim]
    have hfilt : Γ.edges.filter (fun e ↦ u ∈ e ∧ w ∈ e) = {{u, w}} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨heΓ, hu, hw⟩ ↦ (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hw⟩)
          (by rw [h2 e heΓ, Finset.card_pair huw])).symm,
        fun h ↦ h ▸ ⟨he, by simp, by simp⟩⟩
    rw [hfilt, Finset.sum_singleton]
  · rw [ite_eq_right_iff.mpr fun h ↦ (he h).elim]
    have hfilt : Γ.edges.filter (fun e ↦ u ∈ e ∧ w ∈ e) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro heΓ hu hw
      have hEq : e = {u, w} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hw⟩)
        (by rw [h2 e heΓ, Finset.card_pair huw])).symm
      exact he (hEq ▸ heΓ)
    rw [hfilt, Finset.sum_empty]

private noncomputable def hypergraphIsoOfEdgeEquiv {V₁ V₂ : Type*} [DecidableEq V₂]
    {Γ₁ : SignedHypergraph V₁} {Γ₂ : SignedHypergraph V₂} (φ : V₁ ≃ V₂)
    (hE : Γ₂.edges = Γ₁.edges.image (Finset.image φ)) :
    Γ₁.toHypergraph.Iso Γ₂.toHypergraph := by
  classical
  exact Hypergraph.Iso.ofBijectiveEdges
    { toFun := fun v ↦ ⟨φ v.1, by simp [toHypergraph_vertexSet]⟩
      invFun := fun v ↦ ⟨φ.symm v.1, by simp [toHypergraph_vertexSet]⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
    (fun _ h ↦ by
      obtain ⟨e, he, rfl⟩ := h
      refine ⟨e.image φ, hE ▸ Finset.mem_image_of_mem _ he, ?_⟩
      ext w; rw [Finset.mem_coe, Finset.mem_image, Hypergraph.mem_mapSet_iff]
      exact ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, by simp [toHypergraph_vertexSet]⟩, ha, rfl⟩,
        by rintro ⟨⟨a, _⟩, ha, rfl⟩; exact ⟨a, ha, rfl⟩⟩)
    (fun _ h ↦ by
      obtain ⟨f, hf, rfl⟩ := h; rw [hE, Finset.mem_image] at hf; obtain ⟨e, he, rfl⟩ := hf
      refine ⟨e, he, ?_⟩
      ext w; rw [Finset.mem_coe, Hypergraph.mem_mapSet_iff]
      exact ⟨fun hw ↦ ⟨⟨φ w, by simp [toHypergraph_vertexSet]⟩,
          Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hw), φ.symm_apply_apply w⟩,
        by rintro ⟨⟨a, _⟩, ha, rfl⟩
           rw [Finset.mem_coe, Finset.mem_image] at ha
           obtain ⟨b, hb, hab⟩ := ha
           dsimp at hab
           change φ.symm a ∈ e
           rwa [← hab, φ.symm_apply_apply]⟩)

private lemma componentCount_eq_of_hypergraphIso {V₁ V₂ : Type*}
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} (φ : H₁.Iso H₂) :
    H₁.componentCount = H₂.componentCount := by
  have hmap : ∀ u (hu : u ∈ H₁.vertexSet),
      φ.mapSet (H₁.componentOf u) = H₂.componentOf (φ.toEquiv ⟨u, hu⟩).1 := fun u hu ↦ by
    ext w; simp only [φ.mem_mapSet_iff, Hypergraph.mem_componentOf_iff]
    exact ⟨fun ⟨hw, hr⟩ ↦ by simpa using (φ.vertReachable_iff (u := ⟨u, hu⟩)
        (v := φ.toEquiv.symm ⟨w, hw⟩)).mpr hr,
      fun hr ↦ ⟨hr.2.1, (φ.vertReachable_iff (u := ⟨u, hu⟩)
        (v := φ.toEquiv.symm ⟨w, hr.2.1⟩)).mp (by simpa using hr)⟩⟩
  have himg : φ.mapSet '' H₁.components = H₂.components := by
    ext D; simp only [Set.mem_image, Hypergraph.mem_components_iff]
    exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨_, (φ.toEquiv ⟨u, hu⟩).2, (hmap u hu).symm⟩,
      by rintro ⟨w, hw, rfl⟩
         refine ⟨H₁.componentOf (φ.toEquiv.symm ⟨w, hw⟩).1,
           ⟨_, (φ.toEquiv.symm ⟨w, hw⟩).2, rfl⟩, ?_⟩
         simpa using hmap _ (φ.toEquiv.symm ⟨w, hw⟩).2⟩
  have hinj : Set.InjOn φ.mapSet H₁.components := fun _ hC₁ _ hC₂ h ↦ by
    rw [← φ.symm_mapSet_mapSet (H₁.subset_vertexSet_of_mem_components hC₁), h,
      φ.symm_mapSet_mapSet (H₁.subset_vertexSet_of_mem_components hC₂)]
  rw [Hypergraph.componentCount_def, Hypergraph.componentCount_def, ← himg, hinj.ncard_image]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An edge-preserving vertex equivalence preserves the hypergraph cyclomatic number. -/
theorem cyclomaticNum_eq_of_edgeEquiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₂] {Γ₁ : SignedHypergraph V₁} {Γ₂ : SignedHypergraph V₂}
    (φ : V₁ ≃ V₂) (hE : Γ₂.edges = Γ₁.edges.image (Finset.image φ)) :
    Γ₁.cyclomaticNum = Γ₂.cyclomaticNum := by
  classical
  have hsum : ∑ e ∈ Γ₂.edges, ((e.card : ℤ) - 1) = ∑ e ∈ Γ₁.edges, ((e.card : ℤ) - 1) := by
    rw [hE, Finset.sum_image]
    · exact Finset.sum_congr rfl fun e _ ↦ by rw [Finset.card_image_of_injective _ φ.injective]
    · intro e₁ _ e₂ _ heq; ext x; have hx := Finset.ext_iff.mp heq (φ x); simpa using hx
  have hcc : Γ₁.componentCount = Γ₂.componentCount := by
    rw [componentCount_def, componentCount_def]
    exact componentCount_eq_of_hypergraphIso (hypergraphIsoOfEdgeEquiv φ hE)
  rw [cyclomaticNum_def, cyclomaticNum_def, hsum, Fintype.card_congr φ, hcc]

/-- Quadratic-form lower bound on the nonzero support `Ω = {v | f v ≠ 0}`: when `Γ` is
`2`-uniform with positive vertex degrees and `L f = μ f`,
`|Ω| - posInertia ((M - μ I)_Ω) ≤ S(f) + l(Γ[Ω]) - l_+(Γ, f)`. -/
theorem supportSub_card_sub_posInertia_le (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) (h2 : ∀ e ∈ Γ.edges, e.card = 2) {f : V → ℝ} {μ : ℝ}
    (hf : Γ.normLaplacian *ᵥ f = μ • f) :
    let Ω : Finset V := Finset.univ.filter (fun v ↦ f v ≠ 0)
    let hMΩ := (Γ.isHermitian_symmNormLaplacian.sub
      (Matrix.isHermitian_one.smul (IsSelfAdjoint.all μ))).submatrix
        (Function.Embedding.subtype (· ∈ Ω))
    (Ω.card : ℤ) - (posInertia hMΩ : ℤ) ≤
      (Γ.strongDomainCount f : ℤ) + (Γ.induceSub Ω).cyclomaticNum - Γ.strongCyclomaticNum f := by
  classical
  intro Ω hMΩ
  let MΩ : Matrix Ω Ω ℝ :=
    (Γ.symmNormLaplacian - μ • (1 : Matrix V V ℝ)).submatrix
      (Function.Embedding.subtype (· ∈ Ω)) (Function.Embedding.subtype (· ∈ Ω))
  let DΩ : Matrix Ω Ω ℝ := Matrix.diagonal (fun u : Ω ↦ Γ.scaleToSymm f u.1)
  let aΩ : Ω → Ω → ℝ := fun u w ↦ (1 / 2 : ℝ) * Γ.adjMatrix u.1 w.1 * f u.1 * f w.1
  have ha_symm : ∀ u w : Ω, aΩ u w = aΩ w u := fun u w ↦ by
    have hsym := congrFun (congrFun Γ.isSymm_adjMatrix.eq u.1) w.1
    change (1 / 2 : ℝ) * Γ.adjMatrix u.1 w.1 * f u.1 * f w.1 =
      (1 / 2 : ℝ) * Γ.adjMatrix w.1 u.1 * f w.1 * f u.1
    rw [Matrix.transpose_apply] at hsym; rw [hsym]; ring
  have hD_unit : IsUnit DΩ.det := by
    rw [Matrix.det_diagonal]
    refine Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun u _ ↦ ?_)
    have hfu : f u.1 ≠ 0 := (Finset.mem_filter.mp u.2).2
    have hsq : Real.sqrt (Γ.degree u.1) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg u.1))).ne'
    exact mul_ne_zero hsq hfu
  have hquad_eq : ∀ x : Ω → ℝ,
      x ⬝ᵥ ((DΩᴴ * MΩ * DΩ) *ᵥ x) = x ⬝ᵥ (symmPairMatrix aΩ *ᵥ x) := fun x ↦ by
    let xtilde : V → ℝ := fun v ↦ if hv : v ∈ Ω then x ⟨v, hv⟩ else 0
    let hvec : V → ℝ := fun v ↦ xtilde v * f v
    let ytilde : V → ℝ := Γ.scaleToSymm hvec
    have hy_off : ∀ v : V, v ∉ Ω → ytilde v = 0 := fun v hv ↦ by
      have hfv : f v = 0 := by simpa [Ω] using hv
      simp [ytilde, scaleToSymm_def, hvec, hfv]
    have hy_on : ∀ u : Ω, ytilde u.1 = (DΩ *ᵥ x) u := fun u ↦ by
      simp [ytilde, scaleToSymm_def, hvec, xtilde, u.2, DΩ, Matrix.mulVec_diagonal]; ring
    have hD_dot : x ⬝ᵥ ((DΩᴴ * MΩ * DΩ) *ᵥ x) = (DΩ *ᵥ x) ⬝ᵥ (MΩ *ᵥ (DΩ *ᵥ x)) := by
      have hDH : DΩᴴ = DΩ := by
        ext i j; by_cases h : i = j
        · simp [DΩ, Matrix.conjTranspose_apply, h]
        · simp [DΩ, Matrix.conjTranspose_apply, h, Ne.symm h]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hDH,
        show (Matrix.vecMul x DΩ) = DΩ *ᵥ x from by
          rw [← Matrix.mulVec_transpose, Matrix.diagonal_transpose]]
      rw [Matrix.mulVec_mulVec]
    have hM_dot : (DΩ *ᵥ x) ⬝ᵥ (MΩ *ᵥ (DΩ *ᵥ x)) =
        ytilde ⬝ᵥ ((Γ.symmNormLaplacian - μ • (1 : Matrix V V ℝ)) *ᵥ ytilde) := by
      have houter : (∑ v : V, ytilde v *
          ∑ w : V, (Γ.symmNormLaplacian - μ • (1 : Matrix V V ℝ)) v w * ytilde w) =
          ∑ v ∈ Ω, ytilde v *
            ∑ w ∈ Ω, (Γ.symmNormLaplacian - μ • (1 : Matrix V V ℝ)) v w * ytilde w := by
        rw [← Finset.sum_subset (Finset.subset_univ Ω) (fun v _ hv ↦ by simp [hy_off v hv])]
        refine Finset.sum_congr rfl fun v _ ↦ congrArg (ytilde v * ·) ?_
        exact (Finset.sum_subset (Finset.subset_univ Ω)
          (fun w _ hw ↦ by simp [hy_off w hw])).symm
      rw [dotProduct, dotProduct]
      change ∑ u : Ω, (DΩ *ᵥ x) u * (MΩ *ᵥ (DΩ *ᵥ x)) u =
        ∑ v : V, ytilde v * ∑ w : V, (Γ.symmNormLaplacian - μ • (1 : Matrix V V ℝ)) v w * ytilde w
      rw [houter, ← Finset.sum_coe_sort Ω]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hy_on u]
      congr 1
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_coe_sort Ω]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hy_on w]
      rfl
    have hDR_dot : ytilde ⬝ᵥ ((Γ.symmNormLaplacian - μ • (1 : Matrix V V ℝ)) *ᵥ ytilde) =
        Γ.weightedInner hvec (Γ.normLaplacian *ᵥ hvec) -
          Γ.weightedInner hvec (fun v ↦ xtilde v * (Γ.normLaplacian *ᵥ f) v) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
      change ytilde ⬝ᵥ (Γ.symmNormLaplacian *ᵥ ytilde) - μ * (ytilde ⬝ᵥ ytilde) = _
      rw [show Γ.symmNormLaplacian *ᵥ ytilde = Γ.scaleToSymm (Γ.normLaplacian *ᵥ hvec) from
          Γ.symmNormLaplacian_mulVec_scaleToSymm hdeg hvec,
        Γ.dotProduct_scaleToSymm, Γ.dotProduct_scaleToSymm, hf]
      congr 1
      simp only [weightedInner_def, hvec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    have hL42 := Γ.weightedInner_mul_normLaplacian_mul_eq hdeg xtilde f
    rw [hD_dot, hM_dot, hDR_dot, show (Γ.weightedInner hvec (Γ.normLaplacian *ᵥ hvec) -
        Γ.weightedInner hvec (fun v ↦ xtilde v * (Γ.normLaplacian *ᵥ f) v)) =
        (1 / 2 : ℝ) * ∑ v₁ : V, ∑ v₂ : V,
          (if v₁ = v₂ then 0 else (Γ.degree v₁ : ℝ) * (-Γ.normLaplacian v₁ v₂)) *
            f v₁ * f v₂ * (xtilde v₁ - xtilde v₂) ^ 2 from by linarith,
      dotProduct_symmPairMatrix_mulVec aΩ ha_symm x]
    have hrew : (1 / 2 : ℝ) * ∑ v₁ : V, ∑ v₂ : V,
        (if v₁ = v₂ then 0 else (Γ.degree v₁ : ℝ) * (-Γ.normLaplacian v₁ v₂)) *
          f v₁ * f v₂ * (xtilde v₁ - xtilde v₂) ^ 2 =
        ∑ v₁ : V, ∑ v₂ : V,
          ((1 / 2 : ℝ) * Γ.adjMatrix v₁ v₂ * f v₁ * f v₂) * (xtilde v₁ - xtilde v₂) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
      by_cases hv : v₁ = v₂
      · subst hv; simp
      · simp only [hv, ↓reduceIte, Γ.degree_mul_neg_normLaplacian_of_ne hdeg hv]; ring
    rw [hrew]
    have hrest : ∑ v₁ : V, ∑ v₂ : V,
        ((1 / 2 : ℝ) * Γ.adjMatrix v₁ v₂ * f v₁ * f v₂) * (xtilde v₁ - xtilde v₂) ^ 2 =
        ∑ v₁ ∈ Ω, ∑ v₂ ∈ Ω,
          ((1 / 2 : ℝ) * Γ.adjMatrix v₁ v₂ * f v₁ * f v₂) * (xtilde v₁ - xtilde v₂) ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ Ω) (fun v₁ _ hv₁ ↦
        Finset.sum_eq_zero fun v₂ _ ↦ by
          have hf1 : f v₁ = 0 := by simpa [Ω] using hv₁
          simp [hf1])]
      refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
      exact (Finset.sum_subset (Finset.subset_univ Ω) fun v₂ _ hv₂ ↦ by
        have hf2 : f v₂ = 0 := by simpa [Ω] using hv₂
        simp [hf2]).symm
    rw [hrest, ← Finset.sum_coe_sort Ω]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_coe_sort Ω]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [aΩ, xtilde, u.2, w.2]
  let hPair := isHermitian_symmPairMatrix aΩ ha_symm
  have hmat_eq : DΩᴴ * MΩ * DΩ = symmPairMatrix aΩ :=
    eq_of_isHermitian_dotProduct_eq (Matrix.isHermitian_conjTranspose_mul_mul DΩ hMΩ) hPair hquad_eq
  have hp_eq : posInertia hMΩ = posInertia hPair := by
    rw [← posInertia_congr_left_transpose hD_unit hMΩ,
      posInertia_congr_eq hmat_eq (Matrix.isHermitian_conjTranspose_mul_mul DΩ hMΩ) hPair]
  let H : SignedHypergraph Ω := Γ.strictSub Ω
  let E_pos : Finset (Finset Ω) :=
    H.edges.filter (fun e' ↦ ∀ u ∈ e', ∀ w ∈ e', u ≠ w →
      0 < f u.1 * Γ.edgeSign (e'.image Subtype.val) * f w.1)
  let H' : SignedHypergraph Ω := H.restrictEdges E_pos
  have hH2 : ∀ e' ∈ H.edges, e'.card = 2 := fun e' he' ↦ by
    rw [← Finset.card_image_of_injective e' Subtype.val_injective]
    exact h2 _ ((mem_strictSub_edges_iff Γ Ω).mp he')
  have hH_edges : ∀ {u w : Ω}, u ≠ w → (({u, w} : Finset Ω) ∈ H.edges ↔ aΩ u w ≠ 0) :=
    fun {u w} huw ↦ by
      have huw' : u.1 ≠ w.1 := fun h ↦ huw (Subtype.ext h)
      have him : ({u, w} : Finset Ω).image Subtype.val = {u.1, w.1} := by simp
      rw [mem_strictSub_edges_iff, him]
      have hfu : f u.1 ≠ 0 := (Finset.mem_filter.mp u.2).2
      have hfw : f w.1 ≠ 0 := (Finset.mem_filter.mp w.2).2
      dsimp only [aΩ]
      rw [Γ.adjMatrix_eq_ite_edgeSign_of_twoUniform h2 huw']
      constructor
      · intro he
        rw [ite_eq_left_iff.mpr fun h ↦ (h he).elim]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Γ.edgeSign_ne_zero he)) hfu) hfw
      · intro ha0; by_contra hne
        simp [hne] at ha0
  have hH'_sub : H'.edges ⊆ H.edges := fun e' he' ↦ ((mem_restrictEdges_edges_iff H E_pos).mp he').1
  have hH'_edges : ∀ {u w : Ω}, u ≠ w → (({u, w} : Finset Ω) ∈ H'.edges ↔ 0 < aΩ u w) :=
    fun {u w} huw ↦ by
      have huw' : u.1 ≠ w.1 := fun h ↦ huw (Subtype.ext h)
      have him : ({u, w} : Finset Ω).image Subtype.val = {u.1, w.1} := by simp
      rw [mem_restrictEdges_edges_iff, Finset.mem_filter]
      have hadj := Γ.adjMatrix_eq_ite_edgeSign_of_twoUniform h2 huw'
      constructor
      · rintro ⟨heH, -, hpos⟩
        have heΓ : ({u.1, w.1} : Finset V) ∈ Γ.edges := by
          simpa [him] using (mem_strictSub_edges_iff Γ Ω).mp heH
        have hp := hpos u (by simp) w (by simp) huw
        rw [him] at hp
        change 0 < (1 / 2 : ℝ) * Γ.adjMatrix u.1 w.1 * f u.1 * f w.1
        rw [hadj, ite_eq_left_iff.mpr fun h ↦ (h heΓ).elim]
        linarith
      · intro ha_pos
        have ha0 : aΩ u w ≠ 0 := ha_pos.ne'
        have heH := (hH_edges huw).mpr ha0
        have heΓ : ({u.1, w.1} : Finset V) ∈ Γ.edges := by
          simpa [him] using (mem_strictSub_edges_iff Γ Ω).mp heH
        have hpos_uw : 0 < f u.1 * Γ.edgeSign {u.1, w.1} * f w.1 := by
          change 0 < (1 / 2 : ℝ) * Γ.adjMatrix u.1 w.1 * f u.1 * f w.1 at ha_pos
          rw [hadj, ite_eq_left_iff.mpr fun h ↦ (h heΓ).elim] at ha_pos
          linarith
        refine ⟨heH, heH, fun a ha b hb hab ↦ ?_⟩
        rw [him]; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hpos_uw
        · linarith
        · exact absurd rfl hab
  obtain ⟨T, hT_sub, -, hT_cc, -, hT_cyc, -⟩ :=
    exists_spanningHyperforest_of_twoUniform H' fun e' he' ↦ hH2 e' (hH'_sub he')
  have hbound := twoUniform_quadratic_inertia_bounds aΩ ha_symm H H' T hH2
    (fun {u w} huw ↦ hH_edges huw) hH'_sub (fun {u w} huw ↦ hH'_edges huw)
    hT_sub hT_cc
  let eEquiv : Ω ≃ {v : V // f v ≠ 0} :=
    { toFun := fun u ↦ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
      invFun := fun u ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hH'_supp_edges : (Γ.supportStrongSubhypergraph f).edges =
      H'.edges.image (Finset.image eEquiv) := by
    ext e''
    rw [mem_supportStrongSubhypergraph_edges_iff, mem_strongSubhypergraph_edges_iff,
      Finset.mem_image]
    constructor
    · rintro ⟨heΓ, hstrong⟩
      let e' : Finset Ω := e''.image eEquiv.symm
      have him_e' : e'.image Subtype.val = e''.image Subtype.val := by
        ext z; simp only [e', Finset.mem_image]
        exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩,
          fun ⟨a, ha, h⟩ ↦ ⟨eEquiv.symm a, ⟨a, ha, rfl⟩, h⟩⟩
      refine ⟨e', ?_, ?_⟩
      · rw [mem_restrictEdges_edges_iff, Finset.mem_filter, mem_strictSub_edges_iff]
        refine ⟨by rwa [him_e'], by rwa [him_e'], fun u hu w hw huw ↦ ?_⟩
        have hu'' : u.1 ∈ e''.image Subtype.val := him_e' ▸ Finset.mem_image_of_mem Subtype.val hu
        have hw'' : w.1 ∈ e''.image Subtype.val := him_e' ▸ Finset.mem_image_of_mem Subtype.val hw
        rw [him_e']
        exact hstrong u.1 hu'' w.1 hw'' (fun h ↦ huw (Subtype.ext h))
      · ext x; simp only [e', Finset.mem_image]
        exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa [eEquiv] using ha,
          fun hx ↦ ⟨eEquiv.symm x, ⟨x, hx, rfl⟩, eEquiv.apply_symm_apply x⟩⟩
    · rintro ⟨e', he', rfl⟩
      rw [mem_restrictEdges_edges_iff, Finset.mem_filter, mem_strictSub_edges_iff] at he'
      rcases he' with ⟨heΓ, -, hstrong⟩
      have him_eq : (e'.image eEquiv).image Subtype.val = e'.image Subtype.val := by
        ext z; simp only [Finset.mem_image]
        exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩,
          fun ⟨a, ha, h⟩ ↦ ⟨eEquiv a, ⟨a, ha, rfl⟩, h⟩⟩
      rw [him_eq]
      refine ⟨heΓ, fun x hx y hy hxy ↦ ?_⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      exact hstrong u hu w hw (fun h ↦ hxy (congrArg Subtype.val h))
  let T_S : SignedHypergraph {v : V // f v ≠ 0} :=
    (Γ.supportStrongSubhypergraph f).restrictEdges (T.edges.image (Finset.image eEquiv))
  have hTS_edges : T_S.edges = T.edges.image (Finset.image eEquiv) := by
    ext e''; simp only [T_S, mem_restrictEdges_edges_iff, Finset.mem_image, and_iff_right_iff_imp]
    rintro ⟨e', he', rfl⟩
    rw [hH'_supp_edges]; exact Finset.mem_image_of_mem _ (hT_sub he')
  have hTS_sub : T_S.edges ⊆ (Γ.supportStrongSubhypergraph f).edges := fun e'' he'' ↦ by
    rw [hTS_edges, Finset.mem_image] at he''; obtain ⟨e', he', rfl⟩ := he''
    rw [hH'_supp_edges]; exact Finset.mem_image_of_mem _ (hT_sub he')
  have hTS_cc : T_S.componentCount = (Γ.supportStrongSubhypergraph f).componentCount := by
    rw [componentCount_def, componentCount_def,
      ← componentCount_eq_of_hypergraphIso (hypergraphIsoOfEdgeEquiv eEquiv hTS_edges),
      ← componentCount_eq_of_hypergraphIso (hypergraphIsoOfEdgeEquiv eEquiv hH'_supp_edges),
      ← componentCount_def, ← componentCount_def]
    exact hT_cc
  have hTS_cyc : T_S.cyclomaticNum = 0 :=
    (cyclomaticNum_eq_of_edgeEquiv eEquiv hTS_edges).symm.trans hT_cyc
  have hTS_ne : ∀ e'' ∈ T_S.edges, e''.Nonempty := fun e'' he'' ↦ by
    have heΓ := ((mem_strongSubhypergraph_edges_iff Γ f).mp
      ((mem_supportStrongSubhypergraph_edges_iff Γ f).mp (hTS_sub he''))).1
    rw [← Finset.card_pos, ← Finset.card_image_of_injective _ Subtype.val_injective, h2 _ heΓ]
    decide
  have hTS_acyc : T_S.toHypergraph.IsAcyclic :=
    (T_S.isAcyclic_iff_cyclomaticNum_eq_zero hTS_ne).mpr hTS_cyc
  have hlemma35 := Γ.twoUniform_strongDomainCount_eq_sub_sum_card_sub_one h2 f T_S
    hTS_sub hTS_cc hTS_acyc
  have hT_sum : ∑ e'' ∈ T_S.edges, ((e''.card : ℤ) - 1) =
      ∑ e' ∈ T.edges, ((e'.card : ℤ) - 1) := by
    rw [hTS_edges, Finset.sum_image]
    · exact Finset.sum_congr rfl fun e' _ ↦ by
        rw [Finset.card_image_of_injective _ eEquiv.injective]
    · intro e₁ _ e₂ _ heq; ext x; have hx := Finset.ext_iff.mp heq (eEquiv x); simpa using hx
  have hH'_cyc_eq : H'.cyclomaticNum = (Γ.strongCyclomaticNum f : ℤ) := by
    rw [strongCyclomaticNum_eq_supportStrongSubhypergraph_cyclomaticNum]
    exact cyclomaticNum_eq_of_edgeEquiv eEquiv hH'_supp_edges
  have hH'_sum : ∑ e' ∈ H'.edges, ((e'.card : ℤ) - 1) =
      ∑ e' ∈ T.edges, ((e'.card : ℤ) - 1) + (Γ.strongCyclomaticNum f : ℤ) := by
    have hTc := hT_cyc
    rw [cyclomaticNum_def, hT_cc] at hTc
    have hHc := hH'_cyc_eq
    rw [cyclomaticNum_def] at hHc
    omega
  have hΩ_card : Fintype.card {v : V // f v ≠ 0} = Ω.card := by
    rw [← Fintype.card_coe Ω]; exact Fintype.card_congr eEquiv.symm
  have hH_cyc : H.cyclomaticNum = (Γ.induceSub Ω).cyclomaticNum :=
    (Γ.twoUniform_induceSub_cyclomaticNum_eq_strictSub h2 Ω).symm
  have hupp := hbound.2.2
  rw [← hp_eq, hH'_sum, hH_cyc] at hupp
  rw [hT_sum, hΩ_card] at hlemma35
  omega

end SupportQuadraticBridge

end SignedHypergraph

end Papers.arxiv_2207_02664
