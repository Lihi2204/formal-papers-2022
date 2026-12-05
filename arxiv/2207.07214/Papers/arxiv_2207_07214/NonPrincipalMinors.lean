module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xiong, Gui-Xian Tian, Shu-Yu Cui, "More
   on minors of Hermitian (quasi-)Laplacian matrix of the second kind for mixed graphs",
   arXiv:2207.07214, https://arxiv.org/abs/2207.07214. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07214.TreeMatchingContrib
public import PaperLib.LinearAlgebra.Matrix.Adjugate

/-!
# Non-Principal Minors of Hermitian (Quasi-)Laplacian Matrices (Theorems 3.5 and 3.6)

Formalizes the repaired versions of Theorems 3.5 and 3.6 of `arXiv:2207.07214`, expressing arbitrary
equal-size non-principal minors `det L[V₁, V₂]` and `det Q[V₁, V₂]` via Cauchy–Binet expansion
over `(quasi-)generalized matchings` between `V₁` and `V₂`.

## Main declarations

- `matchingTreePath`, `matchingTreeArcDiff`, `matchingTreeDigonCount`, `matchingTreePathLength`,
  `matchingTreeComps`
- `det_hermitianLapSecond_nonPrincipalMinor` (Theorem 3.5, repaired)
- `det_hermitianLapSecond_nonPrincipalMinor_simplified` (Theorem 3.5, repaired simplified form)
- `det_hermitianQuasiLapSecond_nonPrincipalMinor` (Theorem 3.6, repaired)

## Source correspondence

- `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex`:
  - Theorem 3.5 (lines 507–513): `det_hermitianLapSecond_nonPrincipalMinor`,
    `det_hermitianLapSecond_nonPrincipalMinor_simplified`.
  - Theorem 3.6 (lines 515–521): `det_hermitianQuasiLapSecond_nonPrincipalMinor`.

## Formalization Notes

See `README.md#formalization-notes`: Theorems 3.5 and 3.6 in the source paper inherit the
swapped `a`/`b` exponent and missing `(-1)^(m - 1)` path-length sign from Lemmas 3.3–3.4 and omit
the relative vertex-matching permutation sign `matchingSign X V₁ V₂ E₁ hM e₁ e₂` (`ε(Γ)`).
-/

public section

open Finset SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2207_07214

/-! ### 1. Matching-Tree Path Data -/

section MatchingPathData

variable {V : Type*} [DecidableEq V]

/-- The unique path in a matching tree component `c` of `edgeSubgraph X E₁` from its unique
vertex in `V₁ \ V₂` to its unique vertex in `V₂ \ V₁`, lifted to `X.underlyingGraph`. -/
noncomputable def matchingTreePath (X : MixedGraph V) (V₁ V₂ : Finset V)
    (E₁ : Finset (Sym2 V)) (c : (edgeSubgraph X E₁).ConnectedComponent)
    (hc : IsMatchingTreeComp X V₁ V₂ E₁ c) :
    X.underlyingGraph.Walk (matchingTreeVertexU X V₁ V₂ E₁ hc).1
      (matchingTreeVertexV X V₁ V₂ E₁ hc).1 :=
  (treePath hc.isTree (matchingTreeVertexU X V₁ V₂ E₁ hc)
    (matchingTreeVertexV X V₁ V₂ E₁ hc)).1.map (compHom X E₁ c)

/-- Definitional expansion of `matchingTreePath`. -/
theorem matchingTreePath_def (X : MixedGraph V) (V₁ V₂ : Finset V)
    (E₁ : Finset (Sym2 V)) (c : (edgeSubgraph X E₁).ConnectedComponent)
    (hc : IsMatchingTreeComp X V₁ V₂ E₁ c) :
    matchingTreePath X V₁ V₂ E₁ c hc =
      (treePath hc.isTree (matchingTreeVertexU X V₁ V₂ E₁ hc)
        (matchingTreeVertexV X V₁ V₂ E₁ hc)).1.map (compHom X E₁ c) := by rfl

/-- Signed arc difference `a - b` along `matchingTreePath` in a matching tree component `c`
(and `0` if `c` is not a matching tree component). -/
noncomputable def matchingTreeArcDiff (X : MixedGraph V) [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) : ℤ := by
  classical
  exact if hc : IsMatchingTreeComp X V₁ V₂ E₁ c then
    let q := matchingTreePath X V₁ V₂ E₁ c hc
    (walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)
  else 0

/-- Evaluation of `matchingTreeArcDiff` on a matching tree component. -/
theorem matchingTreeArcDiff_of_isMatchingTree (X : MixedGraph V) [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    {c : (edgeSubgraph X E₁).ConnectedComponent} (hc : IsMatchingTreeComp X V₁ V₂ E₁ c) :
    matchingTreeArcDiff X V₁ V₂ E₁ c =
      (walkForwardCount X (matchingTreePath X V₁ V₂ E₁ c hc) : ℤ) -
        (walkBackwardCount X (matchingTreePath X V₁ V₂ E₁ c hc) : ℤ) := by
  classical
  unfold matchingTreeArcDiff
  exact dite_eq_left hc

/-- Digon count `c` along `matchingTreePath` in a matching tree component `c`
(and `0` otherwise). -/
noncomputable def matchingTreeDigonCount (X : MixedGraph V)
    [DecidableRel X.digon.Adj]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) : ℕ := by
  classical
  exact if hc : IsMatchingTreeComp X V₁ V₂ E₁ c then
    walkDigonCount X (matchingTreePath X V₁ V₂ E₁ c hc)
  else 0

/-- Evaluation of `matchingTreeDigonCount` on a matching tree component. -/
theorem matchingTreeDigonCount_of_isMatchingTree (X : MixedGraph V)
    [DecidableRel X.digon.Adj]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    {c : (edgeSubgraph X E₁).ConnectedComponent} (hc : IsMatchingTreeComp X V₁ V₂ E₁ c) :
    matchingTreeDigonCount X V₁ V₂ E₁ c =
      walkDigonCount X (matchingTreePath X V₁ V₂ E₁ c hc) := by
  classical
  unfold matchingTreeDigonCount
  exact dite_eq_left hc

/-- Length `m` of `matchingTreePath` in a matching tree component `c` (and `0` otherwise). -/
noncomputable def matchingTreePathLength (X : MixedGraph V)
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) : ℕ := by
  classical
  exact if hc : IsMatchingTreeComp X V₁ V₂ E₁ c then
    (matchingTreePath X V₁ V₂ E₁ c hc).length
  else 0

/-- Evaluation of `matchingTreePathLength` on a matching tree component. -/
theorem matchingTreePathLength_of_isMatchingTree (X : MixedGraph V)
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    {c : (edgeSubgraph X E₁).ConnectedComponent} (hc : IsMatchingTreeComp X V₁ V₂ E₁ c) :
    matchingTreePathLength X V₁ V₂ E₁ c =
      (matchingTreePath X V₁ V₂ E₁ c hc).length := by
  classical
  unfold matchingTreePathLength
  exact dite_eq_left hc

/-- Finset of all matching tree components of `edgeSubgraph X E₁` between `V₁` and `V₂`. -/
noncomputable def matchingTreeComps [Fintype V] (X : MixedGraph V)
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) :
    Finset (edgeSubgraph X E₁).ConnectedComponent := by
  classical
  exact Finset.univ.filter fun c ↦ IsMatchingTreeComp X V₁ V₂ E₁ c

/-- Membership characterization of `matchingTreeComps`. -/
@[simp] theorem mem_matchingTreeComps [Fintype V] (X : MixedGraph V)
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) :
    c ∈ matchingTreeComps X V₁ V₂ E₁ ↔ IsMatchingTreeComp X V₁ V₂ E₁ c := by
  classical
  unfold matchingTreeComps
  simp

end MatchingPathData

/-! ### 2. Non-Principal Cauchy–Binet and Block Reductions -/

section CauchyBinetAndBlocks

private lemma finset_prod_zpow {ι : Type*} (s : Finset ι) (z : ℂ) (hz : z ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, z ^ f i = z ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hz]

private lemma det_submatrix_mul_conjTranspose_nonPrincipal {V : Type*}
    {E : Finset (Sym2 V)} (M : Matrix V E ℂ)
    {V₁ V₂ : Finset V} {α : Type*} [Fintype α] [DecidableEq α]
    (e₁ : α ≃ V₁) (e₂ : α ≃ V₂)
    (w : Finset (Sym2 V) → ℂ)
    (hw : ∀ (E₁ : Finset (Sym2 V)) (hsub : E₁ ⊆ E) (eE : α ≃ E₁),
      (Matrix.of fun i j : α ↦ M (e₁ i).1 ⟨(eE j).1, hsub (eE j).2⟩).det *
        star ((Matrix.of fun i j : α ↦ M (e₂ i).1 ⟨(eE j).1, hsub (eE j).2⟩).det) = w E₁) :
    ((M * Mᴴ).submatrix (fun i : α ↦ (e₁ i).1) (fun j : α ↦ (e₂ j).1)).det =
      ∑ E₁ ∈ Finset.powersetCard (Fintype.card α) E, w E₁ := by
  classical
  let k : ℕ := Fintype.card α
  let eα : Fin k ≃ α := (Fintype.equivFin α).symm
  let eE : Fin E.card ≃ E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
  let A₁ : Matrix (Fin k) (Fin E.card) ℂ :=
    Matrix.of fun i j ↦ M (e₁ (eα i)).1 (eE j)
  let A₂ : Matrix (Fin k) (Fin E.card) ℂ :=
    Matrix.of fun i j ↦ M (e₂ (eα i)).1 (eE j)
  have hmul :
      ((M * Mᴴ).submatrix (fun i : α ↦ (e₁ i).1) (fun j : α ↦ (e₂ j).1)).submatrix eα eα =
        A₁ * A₂ᴴ := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A₁, A₂,
      Matrix.of_apply]
    exact (eE.sum_comp (fun e : E ↦ M (e₁ (eα i)).1 e * star (M (e₂ (eα j)).1 e))).symm
  rw [← Matrix.det_submatrix_equiv_self eα, hmul, Matrix.det_mul_eq_sum_fin_orderEmb]
  let imgFin : (Fin k ↪o Fin E.card) → Finset (Sym2 V) :=
    fun emb ↦ Finset.univ.image (fun j : Fin k ↦ (eE (emb j)).1)
  have himg_mem : ∀ emb : Fin k ↪o Fin E.card,
      imgFin emb ∈ Finset.powersetCard k E := fun emb ↦ by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact (eE (emb j)).2
    · rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦
        emb.injective (eE.injective (Subtype.ext h))), Finset.card_fin]
  have himg_inj : ∀ emb₁ ∈ (Finset.univ : Finset (Fin k ↪o Fin E.card)),
      ∀ emb₂ ∈ (Finset.univ : Finset (Fin k ↪o Fin E.card)),
      imgFin emb₁ = imgFin emb₂ → emb₁ = emb₂ := by
    intro emb₁ _ emb₂ _ heq
    let s : Finset (Fin E.card) := Finset.univ.image emb₁
    have hs_eq : s = Finset.univ.image emb₂ := by
      ext t
      simp only [s, Finset.mem_image, Finset.mem_univ, true_and]
      have hmem : (eE t).1 ∈ imgFin emb₁ ↔ (eE t).1 ∈ imgFin emb₂ := by rw [heq]
      simp only [imgFin, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      constructor
      · rintro ⟨j, rfl⟩
        obtain ⟨j', hj'⟩ := hmem.mp ⟨j, rfl⟩
        exact ⟨j', eE.injective (Subtype.ext hj')⟩
      · rintro ⟨j, rfl⟩
        obtain ⟨j', hj'⟩ := hmem.mpr ⟨j, rfl⟩
        exact ⟨j', eE.injective (Subtype.ext hj')⟩
    have hcard_s : s.card = k := by
      rw [Finset.card_image_of_injective _ emb₁.injective, Finset.card_fin]
    have h1 : emb₁ = s.orderEmbOfFin hcard_s :=
      DFunLike.coe_injective <| Finset.orderEmbOfFin_unique hcard_s
        (fun j ↦ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) emb₁.strictMono
    have h2 : emb₂ = s.orderEmbOfFin hcard_s :=
      DFunLike.coe_injective <| Finset.orderEmbOfFin_unique hcard_s (fun j ↦ by
        rw [hs_eq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) emb₂.strictMono
    exact h1.trans h2.symm
  have himg_surj : ∀ E₁ ∈ Finset.powersetCard k E,
      ∃ emb, ∃ (_ : emb ∈ (Finset.univ : Finset (Fin k ↪o Fin E.card))),
        imgFin emb = E₁ := by
    intro E₁ hE₁
    rw [Finset.mem_powersetCard] at hE₁
    let s : Finset (Fin E.card) := E₁.attach.image (fun e ↦ eE.symm ⟨e.1, hE₁.1 e.2⟩)
    have hcard_s : s.card = k := by
      rw [Finset.card_image_of_injective E₁.attach (f := fun e : E₁ ↦ eE.symm ⟨e.1, hE₁.1 e.2⟩)
        (fun a b h ↦ Subtype.ext (congrArg (fun z : E ↦ z.1) (eE.symm.injective h))),
        Finset.card_attach, hE₁.2]
    refine ⟨s.orderEmbOfFin hcard_s, Finset.mem_univ _, ?_⟩
    ext x
    simp only [imgFin, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      have hj : s.orderEmbOfFin hcard_s j ∈ s := Finset.orderEmbOfFin_mem s hcard_s j
      obtain ⟨e, _, he⟩ := Finset.mem_image.mp hj
      rw [← he, Equiv.apply_symm_apply]
      exact e.2
    · intro hx
      have hmem_s : eE.symm ⟨x, hE₁.1 hx⟩ ∈ s :=
        Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
      have hrange : Set.range (s.orderEmbOfFin hcard_s) = (s : Set (Fin E.card)) :=
        Finset.range_orderEmbOfFin s hcard_s
      have hmem_r : eE.symm ⟨x, hE₁.1 hx⟩ ∈ Set.range (s.orderEmbOfFin hcard_s) := by
        rw [hrange]; exact hmem_s
      obtain ⟨j, hj⟩ := hmem_r
      exact ⟨j, by rw [hj, Equiv.apply_symm_apply]⟩
  refine Finset.sum_bij (fun emb _ ↦ imgFin emb) (fun emb _ ↦ himg_mem emb) himg_inj himg_surj ?_
  intro emb _
  have hconj : A₂ᴴ.submatrix emb id = (A₂.submatrix id emb)ᴴ := by ext i j; rfl
  rw [hconj, Matrix.det_conjTranspose]
  have hsub : imgFin emb ⊆ E := (Finset.mem_powersetCard.mp (himg_mem emb)).1
  have hcard : (imgFin emb).card = k := (Finset.mem_powersetCard.mp (himg_mem emb)).2
  let eE_emb : Fin k ≃ imgFin emb :=
    Equiv.ofBijective
      (fun j ↦ ⟨(eE (emb j)).1, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩) <|
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun j₁ j₂ h ↦
          emb.injective (eE.injective (Subtype.ext (congrArg (fun z : imgFin emb ↦ z.1) h))),
          by rw [Fintype.card_fin, Fintype.card_coe, hcard]⟩
  let eE' : α ≃ imgFin emb := eα.symm.trans eE_emb
  have hmat₁ : A₁.submatrix id emb =
      (Matrix.of fun i j : α ↦ M (e₁ i).1 ⟨(eE' j).1, hsub (eE' j).2⟩).submatrix eα eα := by
    ext i j
    simp [A₁, eE', eE_emb]
  have hmat₂ : A₂.submatrix id emb =
      (Matrix.of fun i j : α ↦ M (e₂ i).1 ⟨(eE' j).1, hsub (eE' j).2⟩).submatrix eα eα := by
    ext i j
    simp [A₂, eE', eE_emb]
  rw [hmat₁, hmat₂, Matrix.det_submatrix_equiv_self eα, Matrix.det_submatrix_equiv_self eα]
  exact hw (imgFin emb) hsub eE'

private lemma det_prod_cancel_sign {C : Type*} [Fintype C] (s : ℤˣ) (P₁ P₂ : C → ℂ) :
    ((s : ℂ) * ∏ c, P₁ c) * (star (s : ℂ) * star (∏ c, P₂ c)) =
      ∏ c, (P₁ c * star (P₂ c)) := by
  have hs : (s : ℂ) * star (s : ℂ) = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  calc ((s : ℂ) * ∏ c, P₁ c) * (star (s : ℂ) * star (∏ c, P₂ c))
      = ((s : ℂ) * star (s : ℂ)) * ((∏ c, P₁ c) * star (∏ c, P₂ c)) := by ring
    _ = ∏ c, (P₁ c * star (P₂ c)) := by
        rw [hs, one_mul, star_prod, ← Finset.prod_mul_distrib]

private lemma matching_block_prod_align {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] [DecidableEq α] (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (M : Matrix V X.underlyingGraph.edgeFinset ℂ)
    (hzero : ∀ v e, v ∉ e.1 → M v e = 0)
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    [DecidableEq (edgeSubgraph X E₁).ConnectedComponent]
    (hM : IsMatchingComponents X V₁ V₂ E₁)
    (hsub₁ : ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
      Fintype.card {v : V₁ // (edgeSubgraph X E₁).connectedComponentMk v.1 = c} =
        Fintype.card {e : E₁ // edgeComp X E₁ e = c})
    (e₁ : α ≃ V₁) (e₂ : α ≃ V₂) (eE : α ≃ E₁) :
    let mEquiv := matchingVertexEquiv X V₁ V₂ E₁ hM
    let f : α → (edgeSubgraph X E₁).ConnectedComponent :=
      fun i ↦ (edgeSubgraph X E₁).connectedComponentMk (e₁ i).1
    let g : α → (edgeSubgraph X E₁).ConnectedComponent :=
      fun j ↦ edgeComp X E₁ (eE j)
    ∃ eBlk : ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
        {i : α // f i = c} ≃ {j : α // g j = c},
      (Matrix.of fun i j : α ↦ M (e₁ i).1 ⟨(eE j).1, hM.subset (eE j).2⟩).det *
        star ((Matrix.of fun i j : α ↦
          M (e₂ i).1 ⟨(eE j).1, hM.subset (eE j).2⟩).det) =
      (matchingSign X V₁ V₂ E₁ hM e₁ e₂ : ℂ) *
        ∏ c : (edgeSubgraph X E₁).ConnectedComponent,
          ((Matrix.of fun i j : {a : α // f a = c} ↦
              M (e₁ i.1).1 ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩).det *
            star ((Matrix.of fun i j : {a : α // f a = c} ↦
              M (mEquiv (e₁ i.1)).1
                ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩).det)) := by
  classical
  intro mEquiv f g
  have hsub := hM.subset
  let M₁ : Matrix α α ℂ := Matrix.of fun i j ↦ M (e₁ i).1 ⟨(eE j).1, hsub (eE j).2⟩
  let M₂ : Matrix α α ℂ := Matrix.of fun i j ↦ M (e₂ i).1 ⟨(eE j).1, hsub (eE j).2⟩
  let σm : Equiv.Perm α := e₁.trans (mEquiv.trans e₂.symm)
  let M₂' : Matrix α α ℂ := Matrix.of fun i j ↦ M (mEquiv (e₁ i)).1 ⟨(eE j).1, hsub (eE j).2⟩
  have hsub₂ : M₂.submatrix σm id = M₂' := by
    ext i j; simp [M₂, M₂', σm]
  have hdet₂ := Matrix.det_permute σm M₂
  rw [hsub₂] at hdet₂
  have hsq : ((Equiv.Perm.sign σm : ℂ)) * ((Equiv.Perm.sign σm : ℂ)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σm) with hs | hs <;> simp [hs]
  have hstar_s : star (Equiv.Perm.sign σm : ℂ) = (Equiv.Perm.sign σm : ℂ) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σm) with hs | hs <;> simp [hs]
  have hM₂ : star M₂.det = (matchingSign X V₁ V₂ E₁ hM e₁ e₂ : ℂ) * star M₂'.det := by
    rw [matchingSign_def]
    calc star M₂.det = star (((Equiv.Perm.sign σm : ℂ) * (Equiv.Perm.sign σm : ℂ)) * M₂.det) := by
            rw [hsq, one_mul]
      _ = (Equiv.Perm.sign σm : ℂ) * star ((Equiv.Perm.sign σm : ℂ) * M₂.det) := by
            rw [mul_assoc, star_mul', hstar_s]
      _ = _ := by rw [← hdet₂]
  have hzero₁ : ∀ i j : α, f i ≠ g j → M₁ i j = 0 := fun i j hne ↦ by
    apply hzero
    intro hmem
    exact hne (edgeComp_eq_of_mem X E₁ hsub (eE j) hmem).symm
  have hzero₂ : ∀ i j : α, f i ≠ g j → M₂' i j = 0 := fun i j hne ↦ by
    apply hzero
    intro hmem
    have heq := (edgeComp_eq_of_mem X E₁ hsub (eE j) hmem).symm
    rw [matchingVertexEquiv_comp X V₁ V₂ E₁ hM (e₁ i)] at heq
    exact hne heq
  have eBlk : ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
      {i : α // f i = c} ≃ {j : α // g j = c} := fun c ↦
    Fintype.equivOfCardEq <| by
      have h1 : Fintype.card {i : α // f i = c} =
          Fintype.card {v : V₁ // (edgeSubgraph X E₁).connectedComponentMk v.1 = c} :=
        Fintype.card_congr
          ⟨fun i ↦ ⟨e₁ i.1, i.2⟩, fun v ↦ ⟨e₁.symm v.1, by simpa [f] using v.2⟩,
            fun i ↦ Subtype.ext (e₁.symm_apply_apply i.1),
            fun v ↦ Subtype.ext (e₁.apply_symm_apply v.1)⟩
      have h2 : Fintype.card {j : α // g j = c} =
          Fintype.card {e : E₁ // edgeComp X E₁ e = c} :=
        Fintype.card_congr
          ⟨fun j ↦ ⟨eE j.1, j.2⟩, fun e ↦ ⟨eE.symm e.1, by simpa [g] using e.2⟩,
            fun j ↦ Subtype.ext (eE.symm_apply_apply j.1),
            fun e ↦ Subtype.ext (eE.apply_symm_apply e.1)⟩
      rw [h1, h2]
      exact hsub₁ c
  refine ⟨eBlk, ?_⟩
  have hblk₁ := det_eq_sign_mul_prod_blocks M₁ f g hzero₁ eBlk
  have hblk₂ := det_eq_sign_mul_prod_blocks M₂' f g hzero₂ eBlk
  dsimp only at hblk₁ hblk₂
  change M₁.det * star M₂.det = _
  rw [hM₂, ← mul_assoc, mul_comm M₁.det _, mul_assoc, hblk₁, hblk₂, star_mul']
  congr 1
  rw [det_prod_cancel_sign]
  convert rfl <;> rfl

private lemma comp_card_eq_of_isMatchingComponents {V : Type*} [Fintype V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ : Finset V) (E₁ : Finset (Sym2 V))
    [DecidableEq (edgeSubgraph X E₁).ConnectedComponent]
    (hGM : IsSubstructureI X V₁ E₁ ∨ IsSubstructureII X V₁ E₁)
    (c : (edgeSubgraph X E₁).ConnectedComponent) :
    Fintype.card {v : V₁ // (edgeSubgraph X E₁).connectedComponentMk v.1 = c} =
      Fintype.card {e : E₁ // edgeComp X E₁ e = c} := by
  classical
  rcases hGM with hSI | hSII
  · rw [isSubstructureI_iff] at hSI
    refine comp_card_eq_of_rootlessOrUnicyclic X V₁ E₁ hSI.1 c ?_
    rcases hSI.2 c with ht | ⟨hu, _⟩
    · exact Or.inl ht
    · exact Or.inr hu
  · rw [isSubstructureII_iff] at hSII
    refine comp_card_eq_of_rootlessOrUnicyclic X V₁ E₁ hSII.1 c ?_
    rcases hSII.2 c with ht | ⟨hu, _⟩
    · exact Or.inl ht
    · exact Or.inr hu

private noncomputable def compEdgeBlockEquiv {V α β : Type*} [Fintype V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (E₁ : Finset (Sym2 V)) (hsub : E₁ ⊆ X.underlyingGraph.edgeFinset)
    (eE : α ≃ E₁) (c : (edgeSubgraph X E₁).ConnectedComponent)
    [Fintype c.supp] [DecidableRel (compGraph X E₁ c).Adj]
    (eBlk : β ≃ {j : α // edgeComp X E₁ (eE j) = c}) :
    β ≃ (compGraph X E₁ c).edgeFinset :=
  eBlk.trans <|
    ({ toFun := fun j ↦ ⟨eE j.1, j.2⟩
       invFun := fun e ↦ ⟨eE.symm e.1, by simp [e.2]⟩
       left_inv := fun j ↦ Subtype.ext (eE.symm_apply_apply j.1)
       right_inv := fun e ↦ Subtype.ext (eE.apply_symm_apply e.1) } :
      {j : α // edgeComp X E₁ (eE j) = c} ≃ {e : E₁ // edgeComp X E₁ e = c}).trans
    (compEdgeEquiv X E₁ hsub c)

private lemma compEdgeBlockEquiv_map {V α β : Type*} [Fintype V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (E₁ : Finset (Sym2 V)) (hsub : E₁ ⊆ X.underlyingGraph.edgeFinset)
    (eE : α ≃ E₁) (c : (edgeSubgraph X E₁).ConnectedComponent)
    [Fintype c.supp] [DecidableRel (compGraph X E₁ c).Adj]
    (eBlk : β ≃ {j : α // edgeComp X E₁ (eE j) = c}) (j : β) :
    mapEdgeFinset X (compHom X E₁ c) (compEdgeBlockEquiv X E₁ hsub eE c eBlk j) =
      ⟨(eE (eBlk j).1).1, hsub (eE (eBlk j).1).2⟩ := by
  exact compEdgeEquiv_map X E₁ hsub c ⟨eE (eBlk j).1, (eBlk j).2⟩

private lemma matchingTree_row_equiv_and_swap {V α : Type*} [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) (hM : IsMatchingComponents X V₁ V₂ E₁)
    (e₁ : α ≃ V₁) (eE : α ≃ E₁)
    {c : (edgeSubgraph X E₁).ConnectedComponent}
    [Fintype c.supp] [DecidableRel (compGraph X E₁ c).Adj]
    (hc : IsMatchingTreeComp X V₁ V₂ E₁ c)
    (eBlk : {i : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ i).1 = c} ≃
      {j : α // edgeComp X E₁ (eE j) = c}) :
    let u := matchingTreeVertexU X V₁ V₂ E₁ hc
    let v := matchingTreeVertexV X V₁ V₂ E₁ hc
    let huv := matchingTreeVertexU_ne_V X V₁ V₂ E₁ hc
    let f : α → (edgeSubgraph X E₁).ConnectedComponent :=
      fun i ↦ (edgeSubgraph X E₁).connectedComponentMk (e₁ i).1
    ∃ (eV_c : {a : α // f a = c} ≃ {w : c.supp // w ≠ v})
      (eE_c : {a : α // f a = c} ≃ (compGraph X E₁ c).edgeFinset),
      (∀ i : {a : α // f a = c},
        (e₁ i.1).1 = compHom X E₁ c (eV_c i).1) ∧
      (∀ i : {a : α // f a = c},
        (matchingVertexEquiv X V₁ V₂ E₁ hM (e₁ i.1)).1 =
          compHom X E₁ c (swapRootEquiv u v huv (eV_c i)).1) ∧
      (∀ j : {a : α // f a = c},
        ⟨(eE (eBlk j).1).1, hM.subset (eE (eBlk j).1).2⟩ =
          mapEdgeFinset X (compHom X E₁ c) (eE_c j)) := by
  classical
  intro u v huv f
  have hv_sdiff : v.1 ∈ V₂ \ V₁ := matchingTreeVertexV_mem X V₁ V₂ E₁ hc
  have hu_sdiff : u.1 ∈ V₁ \ V₂ := matchingTreeVertexU_mem X V₁ V₂ E₁ hc
  let eV_c : {a : α // f a = c} ≃ {w : c.supp // w ≠ v} :=
    { toFun := fun i ↦ ⟨⟨(e₁ i.1).1, i.2⟩,
        fun hwv ↦ (Finset.mem_sdiff.mp hv_sdiff).2 (hwv ▸ (e₁ i.1).2)⟩
      invFun := fun w ↦
        ⟨e₁.symm ⟨w.1.1, by_contra fun hn ↦ by
          have hw2 : w.1.1 ∈ V₂ := by
            rcases Finset.mem_union.mp (hc.mem_union w.1) with h1 | h2
            · exact absurd h1 hn
            · exact h2
          exact w.2 (matchingTreeVertexV_unique X V₁ V₂ E₁ hc (Finset.mem_sdiff.mpr ⟨hw2, hn⟩))⟩,
          by dsimp only [f]; rw [e₁.apply_symm_apply]; exact w.1.2⟩
      left_inv := fun i ↦ Subtype.ext (by simp)
      right_inv := fun w ↦ Subtype.ext (Subtype.ext (by simp)) }
  let eE_c := compEdgeBlockEquiv X E₁ hM.subset eE c eBlk
  refine ⟨eV_c, eE_c, fun _ ↦ rfl, fun i ↦ ?_, fun j ↦ ?_⟩
  · by_cases hiu : (e₁ i.1).1 = u.1
    · have heV_u : (eV_c i).1 = u := Subtype.ext hiu
      have hswap : (swapRootEquiv u v huv (eV_c i)).1 = v := by
        apply Subtype.ext
        rw [swapRootEquiv_apply_val, ite_eq_left heV_u]
      rw [compHom_apply, hswap]
      have he1_eq : e₁ i.1 = ⟨u.1, (Finset.mem_sdiff.mp hu_sdiff).1⟩ := Subtype.ext hiu
      rw [he1_eq, matchingVertexEquiv_matchingTreeVertexU X V₁ V₂ E₁ hM hc]
    · have hi2 : (e₁ i.1).1 ∈ V₂ := by
        by_contra hnot
        have heq := matchingTreeVertexU_unique X V₁ V₂ E₁ hc (w := ⟨(e₁ i.1).1, i.2⟩)
          (Finset.mem_sdiff.mpr ⟨(e₁ i.1).2, hnot⟩)
        exact hiu (congrArg Subtype.val heq)
      have heV_ne : (eV_c i).1 ≠ u := fun h ↦ hiu (congrArg Subtype.val h)
      have hswap : (swapRootEquiv u v huv (eV_c i)).1 = ⟨(e₁ i.1).1, i.2⟩ := by
        apply Subtype.ext
        rw [swapRootEquiv_apply_val, ite_eq_right heV_ne]
        rfl
      rw [matchingVertexEquiv_of_mem X V₁ V₂ E₁ hM hi2, compHom_apply, hswap]
  · exact (compEdgeBlockEquiv_map X E₁ hM.subset eE c eBlk j).symm

end CauchyBinetAndBlocks

/-! ### 3. Theorems 3.5 and 3.6: Non-Principal Minors of `L(M_G)` and `Q(M_G)` -/

section Theorems35And36

variable {V : Type*} [DecidableEq V]

private lemma matchingTree_not_isUnicyclicComp [Fintype V] (X : MixedGraph V)
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    {c : (edgeSubgraph X E₁).ConnectedComponent}
    (hm : IsMatchingTreeComp X V₁ V₂ E₁ c) (hu : IsUnicyclicComp X (V₁ ∩ V₂) E₁ c) :
    False := by
  classical
  rw [isUnicyclicComp_iff] at hu
  exact hu.1.not_isAcyclic hm.isTree.isAcyclic

private lemma matchingTree_not_commonTree (X : MixedGraph V)
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    {c : (edgeSubgraph X E₁).ConnectedComponent}
    (hm : IsMatchingTreeComp X V₁ V₂ E₁ c)
    (hc : IsRootlessTreeComp X (V₁ ∩ V₂) E₁ c ∧ ∀ w : c.supp, w.1 ∈ V₁ ∪ V₂ → w.1 ∈ V₁ ∩ V₂) :
    False := by
  have hu := matchingTreeVertexU_mem X V₁ V₂ E₁ hm
  have h12 := hc.2 (matchingTreeVertexU X V₁ V₂ E₁ hm)
    (Finset.mem_union_left _ (Finset.mem_sdiff.mp hu).1)
  exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_inter.mp h12).2

variable [Fintype V]

private lemma nonPrincipal_summand_L_of_mem (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (o : DigonOrientation X)
    {V₁ V₂ : Finset V} {α : Type*} [Fintype α] [DecidableEq α]
    (e₁ : α ≃ V₁) (e₂ : α ≃ V₂)
    (E₁ : Finset (Sym2 V)) (hGM : IsGeneralizedMatchingI X V₁ V₂ E₁)
    (eE : α ≃ E₁) :
    let hM := hGM.isMatchingComponents
    let S := incidenceS X o
    let Tcomps := matchingTreeComps X V₁ V₂ E₁
    (Matrix.of fun i j : α ↦ S (e₁ i).1 ⟨(eE j).1, hM.subset (eE j).2⟩).det *
        star ((Matrix.of fun i j : α ↦ S (e₂ i).1 ⟨(eE j).1, hM.subset (eE j).2⟩).det) =
      (matchingSign X V₁ V₂ E₁ hM e₁ e₂ : ℂ) *
        (-1 : ℂ) ^ (∑ c ∈ Tcomps, (matchingTreePathLength X V₁ V₂ E₁ c - 1)) *
        (-1 : ℂ) ^ (∑ c ∈ Tcomps, matchingTreeDigonCount X V₁ V₂ E₁ c) *
        (-omega2) ^ (∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁ c) *
        ((3 : ℂ) ^ countPhiComps X (V₁ ∩ V₂) E₁ .phi2 *
          (4 : ℂ) ^ countPhiComps X (V₁ ∩ V₂) E₁ .phi3) := by
  classical
  intro hM S Tcomps
  have hS := isIncidenceS_incidenceS X o
  have hSI := (isGeneralizedMatchingI_iff_isSubstructureI X V₁ V₂ E₁).mp hGM
  obtain ⟨eBlk, halign⟩ := matching_block_prod_align X S
    (fun _ _ hv ↦ hS.eq_zero_of_notMem hv) V₁ V₂ E₁ hM
    (fun c ↦ comp_card_eq_of_isMatchingComponents X V₁ E₁ (Or.inl hSI.1) c) e₁ e₂ eE
  rw [halign]
  have hcomps := (isGeneralizedMatchingI_iff_components X V₁ V₂ E₁).mp hGM
  let P2 : (edgeSubgraph X E₁).ConnectedComponent → Prop := fun c ↦
    IsUnicyclicComp X (V₁ ∩ V₂) E₁ c ∧
      ∃ (u : c.supp) (p : (compGraph X E₁ c).Walk u u),
        p.IsCycle ∧ walkPhiClass X (compWalkMap X E₁ c p) = .phi2
  let P3 : (edgeSubgraph X E₁).ConnectedComponent → Prop := fun c ↦
    IsUnicyclicComp X (V₁ ∩ V₂) E₁ c ∧
      ∃ (u : c.supp) (p : (compGraph X E₁ c).Walk u u),
        p.IsCycle ∧ walkPhiClass X (compWalkMap X E₁ c p) = .phi3
  let S2 := Finset.univ.filter P2
  let S3 := Finset.univ.filter P3
  have hc2 : countPhiComps X (V₁ ∩ V₂) E₁ .phi2 = S2.card := by
    convert countPhiComps_eq_card X (V₁ ∩ V₂) E₁ .phi2 P2 (fun _ ↦ Iff.rfl)
  have hc3 : countPhiComps X (V₁ ∩ V₂) E₁ .phi3 = S3.card := by
    convert countPhiComps_eq_card X (V₁ ∩ V₂) E₁ .phi3 P3 (fun _ ↦ Iff.rfl)
  have hdisj : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro c h2 h3
    obtain ⟨huni, u₁, p₁, hp₁, hcl₁⟩ := (Finset.mem_filter.mp h2).2
    obtain ⟨_, u₂, p₂, hp₂, hcl₂⟩ := (Finset.mem_filter.mp h3).2
    rw [isUnicyclicComp_iff] at huni
    have heq := (unicyclic_cycle_class_unique X huni.1 (compHom X E₁ c)
      (compHom_injective X E₁ c) p₁ p₂ hp₁ hp₂).1
    rw [walkPhiClass_compWalkMap] at hcl₁ hcl₂
    rw [hcl₁, hcl₂] at heq
    exact PhiClass.noConfusion heq
  let treeTerm : (edgeSubgraph X E₁).ConnectedComponent → ℂ := fun c ↦
    (-1 : ℂ) ^ (matchingTreePathLength X V₁ V₂ E₁ c - 1) *
      (-1 : ℂ) ^ matchingTreeDigonCount X V₁ V₂ E₁ c *
      (-omega2) ^ matchingTreeArcDiff X V₁ V₂ E₁ c
  let blk : (edgeSubgraph X E₁).ConnectedComponent → ℂ := fun c ↦
    (Matrix.of fun i j : {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ↦
        S (e₁ i.1).1 ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩).det *
      star ((Matrix.of fun i j ↦
        S (matchingVertexEquiv X V₁ V₂ E₁ hM (e₁ i.1)).1
          ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩).det)
  have hblk_eq : ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
      blk c = (if c ∈ Tcomps then treeTerm c else 1) *
        ((if c ∈ S2 then (3 : ℂ) else 1) * (if c ∈ S3 then (4 : ℂ) else 1)) := by
    intro c
    have hsame : (∀ w : c.supp, w.1 ∈ V₁ ∪ V₂ → w.1 ∈ V₁ ∩ V₂) →
        blk c = ‖(Matrix.of fun i j :
          {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ↦
            S (e₁ i.1).1 ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩).det‖ ^ 2 := by
      intro hmem12
      let A := Matrix.of fun i j :
          {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ↦
        S (e₁ i.1).1 ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩
      have hB : (Matrix.of fun i j :
          {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ↦
            S (matchingVertexEquiv X V₁ V₂ E₁ hM (e₁ i.1)).1
              ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩) = A := by
        ext i j
        simp only [Matrix.of_apply, A]
        have hi2 : (e₁ i.1).1 ∈ V₂ :=
          (Finset.mem_inter.mp (hmem12 ⟨(e₁ i.1).1, i.2⟩
            (Finset.mem_union_left _ (e₁ i.1).2))).2
        rw [matchingVertexEquiv_of_mem X V₁ V₂ E₁ hM hi2]
      dsimp only [blk]
      rw [hB, Complex.star_def, Complex.mul_conj']
    rcases hcomps.2 c with hc_comm | hm
    · rw [isCommonSubstructureIComp_iff] at hc_comm
      rcases hc_comm with ht | ⟨hu, hno4⟩
      · have hnotT : c ∉ Tcomps := fun h ↦ by
          rw [mem_matchingTreeComps] at h
          exact matchingTree_not_commonTree X V₁ V₂ E₁ h ht
        have htr := (isRootlessTreeComp_iff X (V₁ ∩ V₂) E₁ c).mp ht.1
        have hnot2 : c ∉ S2 := fun h ↦ by
          obtain ⟨huni, _⟩ := (Finset.mem_filter.mp h).2
          rw [isUnicyclicComp_iff] at huni
          exact huni.1.not_isAcyclic htr.1.isAcyclic
        have hnot3 : c ∉ S3 := fun h ↦ by
          obtain ⟨huni, _⟩ := (Finset.mem_filter.mp h).2
          rw [isUnicyclicComp_iff] at huni
          exact huni.1.not_isAcyclic htr.1.isAcyclic
        simp only [hnotT, hnot2, hnot3, ↓reduceIte, mul_one]
        rw [hsame ht.2]
        obtain ⟨hT, r, hrnot, hruniq⟩ := htr
        let eV_c : {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ≃
            {w : c.supp // w ≠ r} :=
          { toFun := fun i ↦ ⟨⟨(e₁ i.1).1, i.2⟩, fun hwr ↦ by
              have h12 := ht.2 ⟨(e₁ i.1).1, i.2⟩ (Finset.mem_union_left _ (e₁ i.1).2)
              exact hrnot (hwr ▸ h12)⟩
            invFun := fun w ↦ ⟨e₁.symm ⟨w.1.1, by_contra fun hn1 ↦ w.2 (hruniq w.1 (fun hn12 ↦
              hn1 (Finset.mem_inter.mp hn12).1))⟩, by
                rw [e₁.apply_symm_apply]; exact w.1.2⟩
            left_inv := fun i ↦ Subtype.ext (by simp)
            right_inv := fun w ↦ Subtype.ext (Subtype.ext (by simp)) }
        let eE_c := compEdgeBlockEquiv X E₁ hM.subset eE c (eBlk c)
        have hmat : (Matrix.of fun i j :
            {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ↦
              S (e₁ i.1).1 ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩) =
            Matrix.of fun i j ↦
              S (compHom X E₁ c (eV_c i).1) (mapEdgeFinset X (compHom X E₁ c) (eE_c j)) := by
          ext i j
          simp only [Matrix.of_apply, eV_c, compHom_apply]
          congr 1
          exact (compEdgeBlockEquiv_map X E₁ hM.subset eE c (eBlk c) j).symm
        rw [hmat, norm_det_isIncidenceS_rootlessTree X hS hT (compHom X E₁ c)
          (compHom_injective X E₁ c) r eV_c eE_c]
        norm_num
      · have hnotT : c ∉ Tcomps := fun h ↦ by
          rw [mem_matchingTreeComps] at h
          exact matchingTree_not_isUnicyclicComp X V₁ V₂ E₁ h hu
        have hu' := (isUnicyclicComp_iff X (V₁ ∩ V₂) E₁ c).mp hu
        rw [hsame (fun w _ ↦ hu'.2 w)]
        let eV_c : {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ≃ c.supp :=
          { toFun := fun i ↦ ⟨(e₁ i.1).1, i.2⟩
            invFun := fun w ↦ ⟨e₁.symm ⟨w.1, (Finset.mem_inter.mp (hu'.2 w)).1⟩, by
              rw [e₁.apply_symm_apply]; exact w.2⟩
            left_inv := fun i ↦ Subtype.ext (by simp)
            right_inv := fun w ↦ Subtype.ext (by simp) }
        let eE_c := compEdgeBlockEquiv X E₁ hM.subset eE c (eBlk c)
        have hmat : (Matrix.of fun i j :
            {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ↦
              S (e₁ i.1).1 ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩) =
            Matrix.of fun i j ↦
              S (compHom X E₁ c (eV_c i)) (mapEdgeFinset X (compHom X E₁ c) (eE_c j)) := by
          ext i j
          simp only [Matrix.of_apply, eV_c, compHom_apply]
          congr 1
          exact (compEdgeBlockEquiv_map X E₁ hM.subset eE c (eBlk c) j).symm
        have hnotac := hu'.1.not_isAcyclic
        unfold SimpleGraph.IsAcyclic at hnotac
        push Not at hnotac
        obtain ⟨u₀, p₀, hp₀⟩ := hnotac
        rw [hmat, norm_det_isIncidenceS_unicyclic X hS hu'.1 (compHom X E₁ c)
          (compHom_injective X E₁ c) p₀ hp₀ eV_c eE_c]
        have hne4 := hno4 u₀ p₀ hp₀
        have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
        cases hcl : walkPhiClass X (compWalkMap X E₁ c p₀)
        · have hnot2 : c ∉ S2 := fun h ↦ by
            obtain ⟨_, u', p', hp', hcl'⟩ := (Finset.mem_filter.mp h).2
            have heq := (unicyclic_cycle_class_unique X hu'.1 (compHom X E₁ c)
              (compHom_injective X E₁ c) p₀ p' hp₀ hp').1
            rw [← walkPhiClass_compWalkMap, ← walkPhiClass_compWalkMap, hcl, hcl'] at heq
            exact PhiClass.noConfusion heq
          have hnot3 : c ∉ S3 := fun h ↦ by
            obtain ⟨_, u', p', hp', hcl'⟩ := (Finset.mem_filter.mp h).2
            have heq := (unicyclic_cycle_class_unique X hu'.1 (compHom X E₁ c)
              (compHom_injective X E₁ c) p₀ p' hp₀ hp').1
            rw [← walkPhiClass_compWalkMap, ← walkPhiClass_compWalkMap, hcl, hcl'] at heq
            exact PhiClass.noConfusion heq
          rw [← walkPhiClass_compWalkMap, hcl]
          simp [hnotT, hnot2, hnot3]
        · have hm2 : c ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, u₀, p₀, hp₀, hcl⟩
          have hnot3 : c ∉ S3 := Finset.disjoint_left.mp hdisj hm2
          rw [← walkPhiClass_compWalkMap, hcl]
          simp [hnotT, hm2, hnot3, hsq3]
        · have hm3 : c ∈ S3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, u₀, p₀, hp₀, hcl⟩
          have hnot2 : c ∉ S2 := Finset.disjoint_right.mp hdisj hm3
          rw [← walkPhiClass_compWalkMap, hcl]
          simp [hnotT, hnot2, hm3]
          norm_num
        · exact absurd hcl hne4
    · have hmT : c ∈ Tcomps := (mem_matchingTreeComps X V₁ V₂ E₁ c).mpr hm
      have hnot2 : c ∉ S2 := fun h ↦ by
        obtain ⟨huni, _⟩ := (Finset.mem_filter.mp h).2
        exact matchingTree_not_isUnicyclicComp X V₁ V₂ E₁ hm huni
      have hnot3 : c ∉ S3 := fun h ↦ by
        obtain ⟨huni, _⟩ := (Finset.mem_filter.mp h).2
        exact matchingTree_not_isUnicyclicComp X V₁ V₂ E₁ hm huni
      simp only [hmT, hnot2, hnot3, ↓reduceIte, mul_one]
      obtain ⟨eV_c, eE_c, he₁, he₂, heE⟩ :=
        matchingTree_row_equiv_and_swap X V₁ V₂ E₁ hM e₁ eE hm (eBlk c)
      have hmat₁ : (Matrix.of fun i j :
          {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ↦
            S (e₁ i.1).1 ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩) =
          Matrix.of fun i j ↦
            S (compHom X E₁ c (eV_c i).1) (mapEdgeFinset X (compHom X E₁ c) (eE_c j)) := by
        ext i j; simp only [Matrix.of_apply, he₁ i, heE j]
      have hmat₂ : (Matrix.of fun i j :
          {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ↦
            S (matchingVertexEquiv X V₁ V₂ E₁ hM (e₁ i.1)).1
              ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩) =
          Matrix.of fun i j ↦
            S (compHom X E₁ c
                (swapRootEquiv (matchingTreeVertexU X V₁ V₂ E₁ hm)
                  (matchingTreeVertexV X V₁ V₂ E₁ hm)
                  (matchingTreeVertexU_ne_V X V₁ V₂ E₁ hm) (eV_c i)).1)
              (mapEdgeFinset X (compHom X E₁ c) (eE_c j)) := by
        ext i j; simp only [Matrix.of_apply, he₂ i, heE j]
      change (Matrix.of _).det * star ((Matrix.of _).det) = treeTerm c
      rw [hmat₁, hmat₂, det_mul_star_isIncidenceS_tree X hS hm.isTree (compHom X E₁ c)
        (compHom_injective X E₁ c) (matchingTreeVertexU_ne_V X V₁ V₂ E₁ hm) eV_c eE_c]
      simp only [treeTerm, matchingTreePathLength_of_isMatchingTree X V₁ V₂ E₁ hm,
        matchingTreeDigonCount_of_isMatchingTree X V₁ V₂ E₁ hm,
        matchingTreeArcDiff_of_isMatchingTree X V₁ V₂ E₁ hm, matchingTreePath_def]
      rfl
  calc _
      = (matchingSign X V₁ V₂ E₁ hM e₁ e₂ : ℂ) *
          ∏ c : (edgeSubgraph X E₁).ConnectedComponent,
            ((if c ∈ Tcomps then treeTerm c else 1) *
              ((if c ∈ S2 then (3 : ℂ) else 1) * (if c ∈ S3 then (4 : ℂ) else 1))) := by
          congr 1
          convert Finset.prod_congr rfl (fun c _ ↦ hblk_eq c)
    _ = _ := by
          simp_rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
            Finset.prod_const, ← hc2, ← hc3]
          have htree_prod : ∏ c ∈ Tcomps, treeTerm c =
              (-1 : ℂ) ^ (∑ c ∈ Tcomps, (matchingTreePathLength X V₁ V₂ E₁ c - 1)) *
                (-1 : ℂ) ^ (∑ c ∈ Tcomps, matchingTreeDigonCount X V₁ V₂ E₁ c) *
                (-omega2) ^ (∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁ c) := by
            simp only [treeTerm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
              finset_prod_zpow Tcomps (-omega2) (neg_ne_zero.mpr omega2_ne_zero)]
          rw [htree_prod]
          ring

private lemma nonPrincipal_summand_L_of_not (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (o : DigonOrientation X)
    {V₁ V₂ : Finset V} {α : Type*} [Fintype α] [DecidableEq α]
    (e₁ : α ≃ V₁) (e₂ : α ≃ V₂)
    (E₁ : Finset (Sym2 V)) (hsub : E₁ ⊆ X.underlyingGraph.edgeFinset)
    (hnot : ¬ IsGeneralizedMatchingI X V₁ V₂ E₁) (eE : α ≃ E₁) :
    let S := incidenceS X o
    (Matrix.of fun i j : α ↦ S (e₁ i).1 ⟨(eE j).1, hsub (eE j).2⟩).det *
        star ((Matrix.of fun i j : α ↦ S (e₂ i).1 ⟨(eE j).1, hsub (eE j).2⟩).det) = 0 := by
  classical
  intro S
  have hS := isIncidenceS_incidenceS X o
  rw [isGeneralizedMatchingI_iff_isSubstructureI, not_and_or] at hnot
  rcases hnot with h1 | h2
  · have hnorm := norm_det_isIncidenceS_substructure X hS V₁ E₁ hsub e₁ eE
    simp only [h1, ↓reduceIte, norm_eq_zero] at hnorm
    rw [hnorm, zero_mul]
  · have hnorm := norm_det_isIncidenceS_substructure X hS V₂ E₁ hsub e₂ eE
    simp only [h2, ↓reduceIte, norm_eq_zero] at hnorm
    rw [hnorm, star_zero, mul_zero]

private lemma nonPrincipal_summand_Q_of_mem (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {V₁ V₂ : Finset V} {α : Type*} [Fintype α] [DecidableEq α]
    (e₁ : α ≃ V₁) (e₂ : α ≃ V₂)
    (E₁ : Finset (Sym2 V)) (hGM : IsGeneralizedMatchingII X V₁ V₂ E₁)
    (eE : α ≃ E₁) :
    let hM := hGM.isMatchingComponents
    let Tmat := incidenceT X
    let Tcomps := matchingTreeComps X V₁ V₂ E₁
    (Matrix.of fun i j : α ↦ Tmat (e₁ i).1 ⟨(eE j).1, hM.subset (eE j).2⟩).det *
        star ((Matrix.of fun i j : α ↦
          Tmat (e₂ i).1 ⟨(eE j).1, hM.subset (eE j).2⟩).det) =
      (matchingSign X V₁ V₂ E₁ hM e₁ e₂ : ℂ) *
        (-1 : ℂ) ^ (∑ c ∈ Tcomps, (matchingTreePathLength X V₁ V₂ E₁ c - 1)) *
        omega2 ^ (∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁ c) *
        ((3 : ℂ) ^ countPsiComps X (V₁ ∩ V₂) E₁ .psi2 *
          (4 : ℂ) ^ countPsiComps X (V₁ ∩ V₂) E₁ .psi3) := by
  classical
  intro hM Tmat Tcomps
  have hTmat := isIncidenceT_incidenceT X
  have hSII := (isGeneralizedMatchingII_iff_isSubstructureII X V₁ V₂ E₁).mp hGM
  obtain ⟨eBlk, halign⟩ := matching_block_prod_align X Tmat
    (fun _ _ hv ↦ hTmat.eq_zero_of_notMem hv) V₁ V₂ E₁ hM
    (fun c ↦ comp_card_eq_of_isMatchingComponents X V₁ E₁ (Or.inr hSII.1) c) e₁ e₂ eE
  rw [halign]
  have hcomps := (isGeneralizedMatchingII_iff_components X V₁ V₂ E₁).mp hGM
  let P2 : (edgeSubgraph X E₁).ConnectedComponent → Prop := fun c ↦
    IsUnicyclicComp X (V₁ ∩ V₂) E₁ c ∧
      ∃ (u : c.supp) (p : (compGraph X E₁ c).Walk u u),
        p.IsCycle ∧ walkPsiClass X (compWalkMap X E₁ c p) = .psi2
  let P3 : (edgeSubgraph X E₁).ConnectedComponent → Prop := fun c ↦
    IsUnicyclicComp X (V₁ ∩ V₂) E₁ c ∧
      ∃ (u : c.supp) (p : (compGraph X E₁ c).Walk u u),
        p.IsCycle ∧ walkPsiClass X (compWalkMap X E₁ c p) = .psi3
  let S2 := Finset.univ.filter P2
  let S3 := Finset.univ.filter P3
  have hc2 : countPsiComps X (V₁ ∩ V₂) E₁ .psi2 = S2.card := by
    convert countPsiComps_eq_card X (V₁ ∩ V₂) E₁ .psi2 P2 (fun _ ↦ Iff.rfl)
  have hc3 : countPsiComps X (V₁ ∩ V₂) E₁ .psi3 = S3.card := by
    convert countPsiComps_eq_card X (V₁ ∩ V₂) E₁ .psi3 P3 (fun _ ↦ Iff.rfl)
  have hdisj : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro c h2 h3
    obtain ⟨huni, u₁, p₁, hp₁, hcl₁⟩ := (Finset.mem_filter.mp h2).2
    obtain ⟨_, u₂, p₂, hp₂, hcl₂⟩ := (Finset.mem_filter.mp h3).2
    rw [isUnicyclicComp_iff] at huni
    have heq := (unicyclic_cycle_class_unique X huni.1 (compHom X E₁ c)
      (compHom_injective X E₁ c) p₁ p₂ hp₁ hp₂).2
    rw [walkPsiClass_compWalkMap] at hcl₁ hcl₂
    rw [hcl₁, hcl₂] at heq
    exact PsiClass.noConfusion heq
  let treeTerm : (edgeSubgraph X E₁).ConnectedComponent → ℂ := fun c ↦
    (-1 : ℂ) ^ (matchingTreePathLength X V₁ V₂ E₁ c - 1) *
      omega2 ^ matchingTreeArcDiff X V₁ V₂ E₁ c
  let blk : (edgeSubgraph X E₁).ConnectedComponent → ℂ := fun c ↦
    (Matrix.of fun i j : {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ↦
        Tmat (e₁ i.1).1 ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩).det *
      star ((Matrix.of fun i j ↦
        Tmat (matchingVertexEquiv X V₁ V₂ E₁ hM (e₁ i.1)).1
          ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩).det)
  have hblk_eq : ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
      blk c = (if c ∈ Tcomps then treeTerm c else 1) *
        ((if c ∈ S2 then (3 : ℂ) else 1) * (if c ∈ S3 then (4 : ℂ) else 1)) := by
    intro c
    have hsame : (∀ w : c.supp, w.1 ∈ V₁ ∪ V₂ → w.1 ∈ V₁ ∩ V₂) →
        blk c = ‖(Matrix.of fun i j :
          {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ↦
            Tmat (e₁ i.1).1 ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩).det‖ ^ 2 := by
      intro hmem12
      let A := Matrix.of fun i j :
          {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ↦
        Tmat (e₁ i.1).1 ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩
      have hB : (Matrix.of fun i j :
          {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ↦
            Tmat (matchingVertexEquiv X V₁ V₂ E₁ hM (e₁ i.1)).1
              ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩) = A := by
        ext i j
        simp only [Matrix.of_apply, A]
        have hi2 : (e₁ i.1).1 ∈ V₂ :=
          (Finset.mem_inter.mp (hmem12 ⟨(e₁ i.1).1, i.2⟩
            (Finset.mem_union_left _ (e₁ i.1).2))).2
        rw [matchingVertexEquiv_of_mem X V₁ V₂ E₁ hM hi2]
      dsimp only [blk]
      rw [hB, Complex.star_def, Complex.mul_conj']
    rcases hcomps.2 c with hc_comm | hm
    · rw [isCommonSubstructureIIComp_iff] at hc_comm
      rcases hc_comm with ht | ⟨hu, hno4⟩
      · have hnotT : c ∉ Tcomps := fun h ↦ by
          rw [mem_matchingTreeComps] at h
          exact matchingTree_not_commonTree X V₁ V₂ E₁ h ht
        have htr := (isRootlessTreeComp_iff X (V₁ ∩ V₂) E₁ c).mp ht.1
        have hnot2 : c ∉ S2 := fun h ↦ by
          obtain ⟨huni, _⟩ := (Finset.mem_filter.mp h).2
          rw [isUnicyclicComp_iff] at huni
          exact huni.1.not_isAcyclic htr.1.isAcyclic
        have hnot3 : c ∉ S3 := fun h ↦ by
          obtain ⟨huni, _⟩ := (Finset.mem_filter.mp h).2
          rw [isUnicyclicComp_iff] at huni
          exact huni.1.not_isAcyclic htr.1.isAcyclic
        simp only [hnotT, hnot2, hnot3, ↓reduceIte, mul_one]
        rw [hsame ht.2]
        obtain ⟨hT, r, hrnot, hruniq⟩ := htr
        let eV_c : {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ≃
            {w : c.supp // w ≠ r} :=
          { toFun := fun i ↦ ⟨⟨(e₁ i.1).1, i.2⟩, fun hwr ↦ by
              have h12 := ht.2 ⟨(e₁ i.1).1, i.2⟩ (Finset.mem_union_left _ (e₁ i.1).2)
              exact hrnot (hwr ▸ h12)⟩
            invFun := fun w ↦ ⟨e₁.symm ⟨w.1.1, by_contra fun hn1 ↦ w.2 (hruniq w.1 (fun hn12 ↦
              hn1 (Finset.mem_inter.mp hn12).1))⟩, by
                rw [e₁.apply_symm_apply]; exact w.1.2⟩
            left_inv := fun i ↦ Subtype.ext (by simp)
            right_inv := fun w ↦ Subtype.ext (Subtype.ext (by simp)) }
        let eE_c := compEdgeBlockEquiv X E₁ hM.subset eE c (eBlk c)
        have hmat : (Matrix.of fun i j :
            {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ↦
              Tmat (e₁ i.1).1 ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩) =
            Matrix.of fun i j ↦
              Tmat (compHom X E₁ c (eV_c i).1) (mapEdgeFinset X (compHom X E₁ c) (eE_c j)) := by
          ext i j
          simp only [Matrix.of_apply, eV_c, compHom_apply]
          congr 1
          exact (compEdgeBlockEquiv_map X E₁ hM.subset eE c (eBlk c) j).symm
        rw [hmat, norm_det_isIncidenceT_rootlessTree X hTmat hT (compHom X E₁ c)
          (compHom_injective X E₁ c) r eV_c eE_c]
        norm_num
      · have hnotT : c ∉ Tcomps := fun h ↦ by
          rw [mem_matchingTreeComps] at h
          exact matchingTree_not_isUnicyclicComp X V₁ V₂ E₁ h hu
        have hu' := (isUnicyclicComp_iff X (V₁ ∩ V₂) E₁ c).mp hu
        rw [hsame (fun w _ ↦ hu'.2 w)]
        let eV_c : {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ≃ c.supp :=
          { toFun := fun i ↦ ⟨(e₁ i.1).1, i.2⟩
            invFun := fun w ↦ ⟨e₁.symm ⟨w.1, (Finset.mem_inter.mp (hu'.2 w)).1⟩, by
              rw [e₁.apply_symm_apply]; exact w.2⟩
            left_inv := fun i ↦ Subtype.ext (by simp)
            right_inv := fun w ↦ Subtype.ext (by simp) }
        let eE_c := compEdgeBlockEquiv X E₁ hM.subset eE c (eBlk c)
        have hmat : (Matrix.of fun i j :
            {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ↦
              Tmat (e₁ i.1).1 ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩) =
            Matrix.of fun i j ↦
              Tmat (compHom X E₁ c (eV_c i)) (mapEdgeFinset X (compHom X E₁ c) (eE_c j)) := by
          ext i j
          simp only [Matrix.of_apply, eV_c, compHom_apply]
          congr 1
          exact (compEdgeBlockEquiv_map X E₁ hM.subset eE c (eBlk c) j).symm
        have hnotac := hu'.1.not_isAcyclic
        unfold SimpleGraph.IsAcyclic at hnotac
        push Not at hnotac
        obtain ⟨u₀, p₀, hp₀⟩ := hnotac
        rw [hmat, norm_det_isIncidenceT_unicyclic X hTmat hu'.1 (compHom X E₁ c)
          (compHom_injective X E₁ c) p₀ hp₀ eV_c eE_c]
        have hne4 := hno4 u₀ p₀ hp₀
        have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
        cases hcl : walkPsiClass X (compWalkMap X E₁ c p₀)
        · have hnot2 : c ∉ S2 := fun h ↦ by
            obtain ⟨_, u', p', hp', hcl'⟩ := (Finset.mem_filter.mp h).2
            have heq := (unicyclic_cycle_class_unique X hu'.1 (compHom X E₁ c)
              (compHom_injective X E₁ c) p₀ p' hp₀ hp').2
            rw [← walkPsiClass_compWalkMap, ← walkPsiClass_compWalkMap, hcl, hcl'] at heq
            exact PsiClass.noConfusion heq
          have hnot3 : c ∉ S3 := fun h ↦ by
            obtain ⟨_, u', p', hp', hcl'⟩ := (Finset.mem_filter.mp h).2
            have heq := (unicyclic_cycle_class_unique X hu'.1 (compHom X E₁ c)
              (compHom_injective X E₁ c) p₀ p' hp₀ hp').2
            rw [← walkPsiClass_compWalkMap, ← walkPsiClass_compWalkMap, hcl, hcl'] at heq
            exact PsiClass.noConfusion heq
          rw [← walkPsiClass_compWalkMap, hcl]
          simp [hnotT, hnot2, hnot3]
        · have hm2 : c ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, u₀, p₀, hp₀, hcl⟩
          have hnot3 : c ∉ S3 := Finset.disjoint_left.mp hdisj hm2
          rw [← walkPsiClass_compWalkMap, hcl]
          simp [hnotT, hm2, hnot3, hsq3]
        · have hm3 : c ∈ S3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, u₀, p₀, hp₀, hcl⟩
          have hnot2 : c ∉ S2 := Finset.disjoint_right.mp hdisj hm3
          rw [← walkPsiClass_compWalkMap, hcl]
          simp [hnotT, hnot2, hm3]
          norm_num
        · exact absurd hcl hne4
    · have hmT : c ∈ Tcomps := (mem_matchingTreeComps X V₁ V₂ E₁ c).mpr hm
      have hnot2 : c ∉ S2 := fun h ↦ by
        obtain ⟨huni, _⟩ := (Finset.mem_filter.mp h).2
        exact matchingTree_not_isUnicyclicComp X V₁ V₂ E₁ hm huni
      have hnot3 : c ∉ S3 := fun h ↦ by
        obtain ⟨huni, _⟩ := (Finset.mem_filter.mp h).2
        exact matchingTree_not_isUnicyclicComp X V₁ V₂ E₁ hm huni
      simp only [hmT, hnot2, hnot3, ↓reduceIte, mul_one]
      obtain ⟨eV_c, eE_c, he₁, he₂, heE⟩ :=
        matchingTree_row_equiv_and_swap X V₁ V₂ E₁ hM e₁ eE hm (eBlk c)
      have hmat₁ : (Matrix.of fun i j :
          {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ↦
            Tmat (e₁ i.1).1 ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩) =
          Matrix.of fun i j ↦
            Tmat (compHom X E₁ c (eV_c i).1) (mapEdgeFinset X (compHom X E₁ c) (eE_c j)) := by
        ext i j; simp only [Matrix.of_apply, he₁ i, heE j]
      have hmat₂ : (Matrix.of fun i j :
          {a : α // (edgeSubgraph X E₁).connectedComponentMk (e₁ a).1 = c} ↦
            Tmat (matchingVertexEquiv X V₁ V₂ E₁ hM (e₁ i.1)).1
              ⟨(eE (eBlk c j).1).1, hM.subset (eE (eBlk c j).1).2⟩) =
          Matrix.of fun i j ↦
            Tmat (compHom X E₁ c
                (swapRootEquiv (matchingTreeVertexU X V₁ V₂ E₁ hm)
                  (matchingTreeVertexV X V₁ V₂ E₁ hm)
                  (matchingTreeVertexU_ne_V X V₁ V₂ E₁ hm) (eV_c i)).1)
              (mapEdgeFinset X (compHom X E₁ c) (eE_c j)) := by
        ext i j; simp only [Matrix.of_apply, he₂ i, heE j]
      change (Matrix.of _).det * star ((Matrix.of _).det) = treeTerm c
      rw [hmat₁, hmat₂, det_mul_star_isIncidenceT_tree X hTmat hm.isTree (compHom X E₁ c)
        (compHom_injective X E₁ c) (matchingTreeVertexU_ne_V X V₁ V₂ E₁ hm) eV_c eE_c]
      simp only [treeTerm, matchingTreePathLength_of_isMatchingTree X V₁ V₂ E₁ hm,
        matchingTreeArcDiff_of_isMatchingTree X V₁ V₂ E₁ hm, matchingTreePath_def]
      rfl
  calc _
      = (matchingSign X V₁ V₂ E₁ hM e₁ e₂ : ℂ) *
          ∏ c : (edgeSubgraph X E₁).ConnectedComponent,
            ((if c ∈ Tcomps then treeTerm c else 1) *
              ((if c ∈ S2 then (3 : ℂ) else 1) * (if c ∈ S3 then (4 : ℂ) else 1))) := by
          congr 1
          convert Finset.prod_congr rfl (fun c _ ↦ hblk_eq c)
    _ = _ := by
          simp_rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
            Finset.prod_const, ← hc2, ← hc3]
          have htree_prod : ∏ c ∈ Tcomps, treeTerm c =
              (-1 : ℂ) ^ (∑ c ∈ Tcomps, (matchingTreePathLength X V₁ V₂ E₁ c - 1)) *
                omega2 ^ (∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁ c) := by
            simp only [treeTerm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
              finset_prod_zpow Tcomps omega2 omega2_ne_zero]
          rw [htree_prod]
          ring

private lemma nonPrincipal_summand_Q_of_not (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {V₁ V₂ : Finset V} {α : Type*} [Fintype α] [DecidableEq α]
    (e₁ : α ≃ V₁) (e₂ : α ≃ V₂)
    (E₁ : Finset (Sym2 V)) (hsub : E₁ ⊆ X.underlyingGraph.edgeFinset)
    (hnot : ¬ IsGeneralizedMatchingII X V₁ V₂ E₁) (eE : α ≃ E₁) :
    let Tmat := incidenceT X
    (Matrix.of fun i j : α ↦ Tmat (e₁ i).1 ⟨(eE j).1, hsub (eE j).2⟩).det *
        star ((Matrix.of fun i j : α ↦ Tmat (e₂ i).1 ⟨(eE j).1, hsub (eE j).2⟩).det) = 0 := by
  classical
  intro Tmat
  have hTmat := isIncidenceT_incidenceT X
  rw [isGeneralizedMatchingII_iff_isSubstructureII, not_and_or] at hnot
  rcases hnot with h1 | h2
  · have hnorm := norm_det_isIncidenceT_substructure X hTmat V₁ E₁ hsub e₁ eE
    simp only [h1, ↓reduceIte, norm_eq_zero] at hnorm
    rw [hnorm, zero_mul]
  · have hnorm := norm_det_isIncidenceT_substructure X hTmat V₂ E₁ hsub e₂ eE
    simp only [h2, ↓reduceIte, norm_eq_zero] at hnorm
    rw [hnorm, star_zero, mul_zero]

/-- **Theorem 3.5 (repaired)** (lines 507–513): explicit expression for any equal-size
non-principal minor `det L[V₁, V₂]` of `hermitianLapSecond X` over all generalized matchings
between `V₁` and `V₂` (`e₁ : α ≃ V₁`, `e₂ : α ≃ V₂`). -/
theorem det_hermitianLapSecond_nonPrincipalMinor (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {V₁ V₂ : Finset V} {α : Type*} [Fintype α] [DecidableEq α]
    (e₁ : α ≃ V₁) (e₂ : α ≃ V₂) :
    ((hermitianLapSecond X).submatrix (fun i : α ↦ (e₁ i).1) (fun j : α ↦ (e₂ j).1)).det =
      ∑ E₁ ∈ (generalizedMatchingIFinset X V₁ V₂).attach,
        let hM := ((mem_generalizedMatchingIFinset X V₁ V₂ E₁.1).mp E₁.2).isMatchingComponents
        let Tcomps := matchingTreeComps X V₁ V₂ E₁.1
        (matchingSign X V₁ V₂ E₁.1 hM e₁ e₂ : ℂ) *
          (-1 : ℂ) ^ (∑ c ∈ Tcomps, (matchingTreePathLength X V₁ V₂ E₁.1 c - 1)) *
          (-1 : ℂ) ^ (∑ c ∈ Tcomps, matchingTreeDigonCount X V₁ V₂ E₁.1 c) *
          (-omega2) ^ (∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁.1 c) *
          ((3 : ℂ) ^ countPhiComps X (V₁ ∩ V₂) E₁.1 .phi2 *
            (4 : ℂ) ^ countPhiComps X (V₁ ∩ V₂) E₁.1 .phi3) := by
  classical
  obtain ⟨o⟩ := DigonOrientation.nonempty X
  rw [← incidenceS_mul_conjTranspose X o]
  let w : Finset (Sym2 V) → ℂ := fun E₁ ↦
    if hGM : IsGeneralizedMatchingI X V₁ V₂ E₁ then
      let hM := hGM.isMatchingComponents
      let Tcomps := matchingTreeComps X V₁ V₂ E₁
      (matchingSign X V₁ V₂ E₁ hM e₁ e₂ : ℂ) *
        (-1 : ℂ) ^ (∑ c ∈ Tcomps, (matchingTreePathLength X V₁ V₂ E₁ c - 1)) *
        (-1 : ℂ) ^ (∑ c ∈ Tcomps, matchingTreeDigonCount X V₁ V₂ E₁ c) *
        (-omega2) ^ (∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁ c) *
        ((3 : ℂ) ^ countPhiComps X (V₁ ∩ V₂) E₁ .phi2 *
          (4 : ℂ) ^ countPhiComps X (V₁ ∩ V₂) E₁ .phi3)
    else 0
  have hw_eval : ∀ (E₁ : Finset (Sym2 V)) (hsub : E₁ ⊆ X.underlyingGraph.edgeFinset)
      (eE : α ≃ E₁),
      (Matrix.of fun i j : α ↦ incidenceS X o (e₁ i).1 ⟨(eE j).1, hsub (eE j).2⟩).det *
        star ((Matrix.of fun i j : α ↦
          incidenceS X o (e₂ i).1 ⟨(eE j).1, hsub (eE j).2⟩).det) = w E₁ := fun E₁ hsub eE ↦ by
    by_cases hGM : IsGeneralizedMatchingI X V₁ V₂ E₁
    · dsimp only [w]
      rw [dite_eq_left hGM]
      exact nonPrincipal_summand_L_of_mem X o e₁ e₂ E₁ hGM eE
    · dsimp only [w]
      rw [dite_eq_right hGM]
      exact nonPrincipal_summand_L_of_not X o e₁ e₂ E₁ hsub hGM eE
  rw [det_submatrix_mul_conjTranspose_nonPrincipal (incidenceS X o) e₁ e₂ w hw_eval]
  have hsub_fin : generalizedMatchingIFinset X V₁ V₂ ⊆
      Finset.powersetCard (Fintype.card α) X.underlyingGraph.edgeFinset := by
    intro E₁ hE₁
    rw [mem_generalizedMatchingIFinset, isGeneralizedMatchingI_iff_isSubstructureI] at hE₁
    have hsub := ((isSubstructureI_iff X V₁ E₁).mp hE₁.1).1
    have hcard₁ : Fintype.card α = V₁.card := (Fintype.card_congr e₁).trans (Fintype.card_coe V₁)
    have hcard₂ := isSubstructureI_card_eq X hE₁.1
    exact Finset.mem_powersetCard.mpr ⟨hsub, hcard₂.symm.trans hcard₁.symm⟩
  rw [← Finset.sum_subset hsub_fin]
  · rw [← Finset.sum_attach (generalizedMatchingIFinset X V₁ V₂) w]
    refine Finset.sum_congr rfl fun E₁ _ ↦ ?_
    have hGM := (mem_generalizedMatchingIFinset X V₁ V₂ E₁.1).mp E₁.2
    dsimp only [w]
    rw [dite_eq_left hGM]
  · intro E₁ _ hnot
    rw [mem_generalizedMatchingIFinset] at hnot
    dsimp only [w]
    rw [dite_eq_right hnot]

private lemma neg_one_pow_path_term {V : Type*} (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {u v : V} (q : X.underlyingGraph.Walk u v) (huv : u ≠ v) :
    (-1 : ℂ) ^ (q.length - 1) * (-1 : ℂ) ^ walkDigonCount X q *
        (-omega2) ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) =
      -omega2 ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) := by
  have hsum := walkForwardCount_add_walkBackwardCount_add_walkDigonCount X q
  have hqpos : 0 < q.length := by
    by_contra h0
    have hl : q.length = 0 := by omega
    exact huv (Walk.eq_of_length_eq_zero hl)
  have hneg1 : (-1 : ℂ) ^ (q.length - 1) = -((-1 : ℂ) ^ q.length) := by
    have hpow : (-1 : ℂ) ^ q.length = (-1 : ℂ) ^ (q.length - 1) * (-1 : ℂ) := by
      conv_lhs => rw [show q.length = (q.length - 1) + 1 by omega, pow_succ]
    rw [hpow]; ring
  have hneg_pow : (-omega2) ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) =
      (-1 : ℂ) ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) *
        omega2 ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) := by
    rw [show (-omega2 : ℂ) = (-1 : ℂ) * omega2 by ring, mul_zpow]
  have hpow_even : (-1 : ℂ) ^ ((q.length : ℤ) + (walkDigonCount X q : ℤ) +
      ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ))) = 1 := by
    have hexp : (q.length : ℤ) + (walkDigonCount X q : ℤ) +
        ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) =
        2 * ((walkForwardCount X q : ℤ) + (walkDigonCount X q : ℤ)) := by omega
    rw [hexp, zpow_mul]
    norm_num
  rw [hneg1, hneg_pow]
  calc -((-1 : ℂ) ^ q.length) * (-1 : ℂ) ^ walkDigonCount X q *
          ((-1 : ℂ) ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) *
            omega2 ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)))
      = -((-1 : ℂ) ^ ((q.length : ℤ) + (walkDigonCount X q : ℤ) +
            ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ))) *
          omega2 ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ))) := by
        rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
        simp only [zpow_natCast]; ring
    _ = -omega2 ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) := by
        rw [hpow_even, one_mul]

private lemma matchingTree_simp_prod (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) :
    let Tcomps := matchingTreeComps X V₁ V₂ E₁
    (-1 : ℂ) ^ (∑ c ∈ Tcomps, (matchingTreePathLength X V₁ V₂ E₁ c - 1)) *
        (-1 : ℂ) ^ (∑ c ∈ Tcomps, matchingTreeDigonCount X V₁ V₂ E₁ c) *
        (-omega2) ^ (∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁ c) =
      (-1 : ℂ) ^ Tcomps.card * omega2 ^ (∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁ c) := by
  classical
  intro Tcomps
  have hlhs : (-1 : ℂ) ^ (∑ c ∈ Tcomps, (matchingTreePathLength X V₁ V₂ E₁ c - 1)) *
        (-1 : ℂ) ^ (∑ c ∈ Tcomps, matchingTreeDigonCount X V₁ V₂ E₁ c) *
        (-omega2) ^ (∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁ c) =
      ∏ c ∈ Tcomps, ((-1 : ℂ) ^ (matchingTreePathLength X V₁ V₂ E₁ c - 1) *
        (-1 : ℂ) ^ matchingTreeDigonCount X V₁ V₂ E₁ c *
        (-omega2) ^ matchingTreeArcDiff X V₁ V₂ E₁ c) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      finset_prod_zpow Tcomps (-omega2) (neg_ne_zero.mpr omega2_ne_zero)]
  have hrhs : (-1 : ℂ) ^ Tcomps.card *
        omega2 ^ (∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁ c) =
      ∏ c ∈ Tcomps, (-omega2 ^ matchingTreeArcDiff X V₁ V₂ E₁ c) := by
    have heq : ∏ c ∈ Tcomps, (-omega2 ^ matchingTreeArcDiff X V₁ V₂ E₁ c) =
        ∏ c ∈ Tcomps, ((-1 : ℂ) * omega2 ^ matchingTreeArcDiff X V₁ V₂ E₁ c) :=
      Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [heq, Finset.prod_mul_distrib, Finset.prod_const,
      finset_prod_zpow Tcomps omega2 omega2_ne_zero]
  rw [hlhs, hrhs]
  refine Finset.prod_congr rfl fun c hc ↦ ?_
  rw [mem_matchingTreeComps] at hc
  rw [matchingTreePathLength_of_isMatchingTree X V₁ V₂ E₁ hc,
    matchingTreeDigonCount_of_isMatchingTree X V₁ V₂ E₁ hc,
    matchingTreeArcDiff_of_isMatchingTree X V₁ V₂ E₁ hc]
  exact neg_one_pow_path_term X (matchingTreePath X V₁ V₂ E₁ c hc)
    (fun h ↦ matchingTreeVertexU_ne_V X V₁ V₂ E₁ hc (Subtype.ext h))

/-- **Theorem 3.5 (repaired, simplified form)** (lines 507–513): each matching tree `M_T` in
`Γ` simplifies to `-omega2 ^ (a - b)`, giving `(-1)^|Tcomps| * omega2 ^ (∑ (a - b))` times
`matchingSign` and the unicyclic factor `3 ^ γ₁ * 4 ^ γ₂`. -/
theorem det_hermitianLapSecond_nonPrincipalMinor_simplified (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {V₁ V₂ : Finset V} {α : Type*} [Fintype α] [DecidableEq α]
    (e₁ : α ≃ V₁) (e₂ : α ≃ V₂) :
    ((hermitianLapSecond X).submatrix (fun i : α ↦ (e₁ i).1) (fun j : α ↦ (e₂ j).1)).det =
      ∑ E₁ ∈ (generalizedMatchingIFinset X V₁ V₂).attach,
        let hM := ((mem_generalizedMatchingIFinset X V₁ V₂ E₁.1).mp E₁.2).isMatchingComponents
        let Tcomps := matchingTreeComps X V₁ V₂ E₁.1
        (matchingSign X V₁ V₂ E₁.1 hM e₁ e₂ : ℂ) *
          (-1 : ℂ) ^ Tcomps.card *
          omega2 ^ (∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁.1 c) *
          ((3 : ℂ) ^ countPhiComps X (V₁ ∩ V₂) E₁.1 .phi2 *
            (4 : ℂ) ^ countPhiComps X (V₁ ∩ V₂) E₁.1 .phi3) := by
  rw [det_hermitianLapSecond_nonPrincipalMinor X e₁ e₂]
  refine Finset.sum_congr rfl fun E₁ _ ↦ ?_
  have hsimp := matchingTree_simp_prod X V₁ V₂ E₁.1
  dsimp only at hsimp ⊢
  set hM := ((mem_generalizedMatchingIFinset X V₁ V₂ E₁.1).mp E₁.2).isMatchingComponents
  set Tcomps := matchingTreeComps X V₁ V₂ E₁.1
  set sgn : ℂ := (matchingSign X V₁ V₂ E₁.1 hM e₁ e₂ : ℂ)
  set U : ℂ := (3 : ℂ) ^ countPhiComps X (V₁ ∩ V₂) E₁.1 .phi2 *
    (4 : ℂ) ^ countPhiComps X (V₁ ∩ V₂) E₁.1 .phi3
  calc sgn * (-1 : ℂ) ^ (∑ c ∈ Tcomps, (matchingTreePathLength X V₁ V₂ E₁.1 c - 1)) *
          (-1 : ℂ) ^ (∑ c ∈ Tcomps, matchingTreeDigonCount X V₁ V₂ E₁.1 c) *
          (-omega2) ^ (∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁.1 c) * U
      = sgn * ((-1 : ℂ) ^ (∑ c ∈ Tcomps, (matchingTreePathLength X V₁ V₂ E₁.1 c - 1)) *
            (-1 : ℂ) ^ (∑ c ∈ Tcomps, matchingTreeDigonCount X V₁ V₂ E₁.1 c) *
            (-omega2) ^ (∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁.1 c)) * U := by ring
    _ = sgn * ((-1 : ℂ) ^ Tcomps.card *
          omega2 ^ (∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁.1 c)) * U := by rw [hsimp]
    _ = sgn * (-1 : ℂ) ^ Tcomps.card *
          omega2 ^ (∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁.1 c) * U := by ring

/-- **Theorem 3.6 (repaired)** (lines 515–521): explicit expression for any equal-size
non-principal minor `det Q[V₁, V₂]` of `hermitianQuasiLapSecond X` over all quasi-generalized
matchings between `V₁` and `V₂` (`e₁ : α ≃ V₁`, `e₂ : α ≃ V₂`). -/
theorem det_hermitianQuasiLapSecond_nonPrincipalMinor (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {V₁ V₂ : Finset V} {α : Type*} [Fintype α] [DecidableEq α]
    (e₁ : α ≃ V₁) (e₂ : α ≃ V₂) :
    ((hermitianQuasiLapSecond X).submatrix (fun i : α ↦ (e₁ i).1) (fun j : α ↦ (e₂ j).1)).det =
      ∑ E₁ ∈ (generalizedMatchingIIFinset X V₁ V₂).attach,
        let hM := ((mem_generalizedMatchingIIFinset X V₁ V₂ E₁.1).mp E₁.2).isMatchingComponents
        let Tcomps := matchingTreeComps X V₁ V₂ E₁.1
        (matchingSign X V₁ V₂ E₁.1 hM e₁ e₂ : ℂ) *
          (-1 : ℂ) ^ (∑ c ∈ Tcomps, (matchingTreePathLength X V₁ V₂ E₁.1 c - 1)) *
          omega2 ^ (∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁.1 c) *
          ((3 : ℂ) ^ countPsiComps X (V₁ ∩ V₂) E₁.1 .psi2 *
            (4 : ℂ) ^ countPsiComps X (V₁ ∩ V₂) E₁.1 .psi3) := by
  classical
  rw [← incidenceT_mul_conjTranspose X]
  let w : Finset (Sym2 V) → ℂ := fun E₁ ↦
    if hGM : IsGeneralizedMatchingII X V₁ V₂ E₁ then
      let hM := hGM.isMatchingComponents
      let Tcomps := matchingTreeComps X V₁ V₂ E₁
      (matchingSign X V₁ V₂ E₁ hM e₁ e₂ : ℂ) *
        (-1 : ℂ) ^ (∑ c ∈ Tcomps, (matchingTreePathLength X V₁ V₂ E₁ c - 1)) *
        omega2 ^ (∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁ c) *
        ((3 : ℂ) ^ countPsiComps X (V₁ ∩ V₂) E₁ .psi2 *
          (4 : ℂ) ^ countPsiComps X (V₁ ∩ V₂) E₁ .psi3)
    else 0
  have hw_eval : ∀ (E₁ : Finset (Sym2 V)) (hsub : E₁ ⊆ X.underlyingGraph.edgeFinset)
      (eE : α ≃ E₁),
      (Matrix.of fun i j : α ↦ incidenceT X (e₁ i).1 ⟨(eE j).1, hsub (eE j).2⟩).det *
        star ((Matrix.of fun i j : α ↦
          incidenceT X (e₂ i).1 ⟨(eE j).1, hsub (eE j).2⟩).det) = w E₁ := fun E₁ hsub eE ↦ by
    by_cases hGM : IsGeneralizedMatchingII X V₁ V₂ E₁
    · dsimp only [w]
      rw [dite_eq_left hGM]
      exact nonPrincipal_summand_Q_of_mem X e₁ e₂ E₁ hGM eE
    · dsimp only [w]
      rw [dite_eq_right hGM]
      exact nonPrincipal_summand_Q_of_not X e₁ e₂ E₁ hsub hGM eE
  rw [det_submatrix_mul_conjTranspose_nonPrincipal (incidenceT X) e₁ e₂ w hw_eval]
  have hsub_fin : generalizedMatchingIIFinset X V₁ V₂ ⊆
      Finset.powersetCard (Fintype.card α) X.underlyingGraph.edgeFinset := by
    intro E₁ hE₁
    rw [mem_generalizedMatchingIIFinset, isGeneralizedMatchingII_iff_isSubstructureII] at hE₁
    have hsub := ((isSubstructureII_iff X V₁ E₁).mp hE₁.1).1
    have hcard₁ : Fintype.card α = V₁.card := (Fintype.card_congr e₁).trans (Fintype.card_coe V₁)
    have hcard₂ := isSubstructureII_card_eq X hE₁.1
    exact Finset.mem_powersetCard.mpr ⟨hsub, hcard₂.symm.trans hcard₁.symm⟩
  rw [← Finset.sum_subset hsub_fin]
  · rw [← Finset.sum_attach (generalizedMatchingIIFinset X V₁ V₂) w]
    refine Finset.sum_congr rfl fun E₁ _ ↦ ?_
    have hGM := (mem_generalizedMatchingIIFinset X V₁ V₂ E₁.1).mp E₁.2
    dsimp only [w]
    rw [dite_eq_left hGM]
  · intro E₁ _ hnot
    rw [mem_generalizedMatchingIIFinset] at hnot
    dsimp only [w]
    rw [dite_eq_right hnot]

end Theorems35And36

end Papers.arxiv_2207_07214
