module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Jun Yuan, Shaowei Sun, Dijian Wang,
   "Hermitian adjacency matrices of mixed multigraphs", arXiv:2206.12777 (v1),
   https://arxiv.org/abs/2206.12777. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12777.CycleValue

/-!
# Three-Way Switching, Unitary Conjugation, Cospectrality, and Walk-Weight Transport

Edge-wise and matrix-conjugation three-way switching on mixed multigraphs, unitary diagonal
switching matrices, equivalence of the two switching notions on simple mixed graphs, Proposition 3.2
(cospectrality invariance), and telescoping walk-weight transport, adapted from Section 3 of
Bo-Jun Yuan, Shaowei Sun, and Dijian Wang, *Hermitian adjacency matrices of mixed multigraphs*
(`arXiv:2206.12777v1`).

## Main declarations

* `Papers.arxiv_2206_12777.MixedMultigraph.AreThreeWaySwitching`,
  `Papers.arxiv_2206_12777.MixedMultigraph.AreMatrixThreeWaySwitching`,
  `Papers.arxiv_2206_12777.MixedMultigraph.switchingDiag`: edge-wise three-way switching,
  matrix conjugation $N(M'') = D^{-1} N(M') D$ with $D_{vv} \in \mathfrak{W}$, and unitary
  diagonal switching matrices.
* `Papers.arxiv_2206_12777.MixedMultigraph.vertexEquivOfUnderlyingGraphEq`,
  `Papers.arxiv_2206_12777.MixedMultigraph.areMatrixThreeWaySwitching_iff_matrix_conj`:
  vertex-set transport and finite-vertex matrix-conjugation characterization.
* `Papers.arxiv_2206_12777.MixedMultigraph.AreThreeWaySwitching.areMatrixThreeWaySwitching`,
  `Papers.arxiv_2206_12777.MixedMultigraph.IsSimple.areMatrixThreeWaySwitching_iff`: edge-wise
  implies matrix-wise unconditionally, and equivalence holds for simple mixed graphs (while a
  parallel-edge multigraph counterexample is constructed in `SwitchingCharacterization`).
* `Papers.arxiv_2206_12777.MixedMultigraph.AreMatrixThreeWaySwitching.areCospectral`,
  `Papers.arxiv_2206_12777.MixedMultigraph.AreThreeWaySwitching.areCospectral`: Proposition 3.2.
* `Papers.arxiv_2206_12777.MixedMultigraph.walkWeight_mapLe_of_forall_edge`,
  `Papers.arxiv_2206_12777.MixedMultigraph.AreThreeWaySwitching.walkWeight_mapLe_eq`:
  telescoping walk-weight formula and closed-walk weight invariance under three-way switching.

## Source correspondence

* Section 3, Definition 3.1 `\label{sixm}` (lines 315–320):
  `MixedMultigraph.AreThreeWaySwitching`, `MixedMultigraph.AreMatrixThreeWaySwitching`,
  `MixedMultigraph.switchingDiag`, `MixedMultigraph.areMatrixThreeWaySwitching_iff_matrix_conj`,
  `MixedMultigraph.AreThreeWaySwitching.areMatrixThreeWaySwitching`,
  `MixedMultigraph.IsSimple.areMatrixThreeWaySwitching_iff`.
* Section 3, Proposition 3.2 `\label{sixcos}` (lines 326–328):
  `MixedMultigraph.AreMatrixThreeWaySwitching.areCospectral`,
  `MixedMultigraph.AreThreeWaySwitching.areCospectral`.
* Section 3, Theorem 3.3 proof preparation (walk-weight transport):
  `MixedMultigraph.walkWeight_mapLe_of_forall_edge`,
  `MixedMultigraph.AreThreeWaySwitching.walkWeight_mapLe_eq`.

## Formalization Notes

None (for the parallel-edge counterexample to the multigraph equivalence claimed in Definition 3.1,
see `Papers.arxiv_2206_12777.areMatrixThreeWaySwitching_not_iff_areThreeWaySwitching` in
`SwitchingCharacterization`).
-/

public section

namespace Papers.arxiv_2206_12777

open Set
open scoped Graph

universe u v

namespace MixedMultigraph

section ThreeWaySwitching

variable {α : Type u} {β : Type v}

/-- Edge-wise three-way switching (Definition 3.1): `M'` and `M''` share the same underlying
multigraph and admit a vertex labeling `f : α → sixthRootsSubgroup` such that
`(f u)⁻¹ * M'.edgeWeight e u v * (f v) = M''.edgeWeight e u v` on every link `e` of `G`. -/
def AreThreeWaySwitching (M' M'' : MixedMultigraph α β) : Prop :=
  M'.underlyingGraph = M''.underlyingGraph ∧
    ∃ f : α → sixthRootsSubgroup,
      ∀ ⦃e : β⦄ ⦃u v : α⦄, M'.underlyingGraph.IsLink e u v →
        ((f u : ℂˣ) : ℂ)⁻¹ * M'.edgeWeight e u v * ((f v : ℂˣ) : ℂ) = M''.edgeWeight e u v

theorem areThreeWaySwitching_def (M' M'' : MixedMultigraph α β) :
    M'.AreThreeWaySwitching M'' ↔
      M'.underlyingGraph = M''.underlyingGraph ∧
        ∃ f : α → sixthRootsSubgroup,
          ∀ ⦃e : β⦄ ⦃u v : α⦄, M'.underlyingGraph.IsLink e u v →
            ((f u : ℂˣ) : ℂ)⁻¹ * M'.edgeWeight e u v * ((f v : ℂˣ) : ℂ) =
              M''.edgeWeight e u v :=
  Iff.rfl

theorem AreThreeWaySwitching.underlyingGraph_eq {M' M'' : MixedMultigraph α β}
    (h : M'.AreThreeWaySwitching M'') : M'.underlyingGraph = M''.underlyingGraph :=
  ((areThreeWaySwitching_def _ _).mp h).1

/-- Matrix-conjugation three-way switching (Definition 3.1): `M'` and `M''` share the same
underlying multigraph and admit `f : α → sixthRootsSubgroup` such that entrywise
`(f u)⁻¹ * N(M')_{uv} * (f v) = N(M'')_{uv}`. -/
def AreMatrixThreeWaySwitching (M' M'' : MixedMultigraph α β) : Prop :=
  ∃ hg : M'.underlyingGraph = M''.underlyingGraph,
    ∃ f : α → sixthRootsSubgroup,
      ∀ u v : M'.vertexSet,
        ((f u.1 : ℂˣ) : ℂ)⁻¹ * M'.hermitianAdjMatrix u v * ((f v.1 : ℂˣ) : ℂ) =
          M''.hermitianAdjMatrix
            ⟨u.1, M''.vertexSet_def.symm ▸ hg ▸ M'.vertexSet_def ▸ u.2⟩
            ⟨v.1, M''.vertexSet_def.symm ▸ hg ▸ M'.vertexSet_def ▸ v.2⟩

theorem areMatrixThreeWaySwitching_def (M' M'' : MixedMultigraph α β) :
    M'.AreMatrixThreeWaySwitching M'' ↔
      ∃ hg : M'.underlyingGraph = M''.underlyingGraph,
        ∃ f : α → sixthRootsSubgroup,
          ∀ u v : M'.vertexSet,
            ((f u.1 : ℂˣ) : ℂ)⁻¹ * M'.hermitianAdjMatrix u v * ((f v.1 : ℂˣ) : ℂ) =
              M''.hermitianAdjMatrix
                ⟨u.1, M''.vertexSet_def.symm ▸ hg ▸ M'.vertexSet_def ▸ u.2⟩
                ⟨v.1, M''.vertexSet_def.symm ▸ hg ▸ M'.vertexSet_def ▸ v.2⟩ :=
  Iff.rfl

theorem AreMatrixThreeWaySwitching.underlyingGraph_eq {M' M'' : MixedMultigraph α β}
    (h : M'.AreMatrixThreeWaySwitching M'') : M'.underlyingGraph = M''.underlyingGraph :=
  ((areMatrixThreeWaySwitching_def _ _).mp h).1

/-- Unitary diagonal matrix $D = \mathrm{diag}(f(v))_{v \in V(M)}$ associated with a vertex
labeling $f : \alpha \to \mathfrak{W}$. -/
noncomputable def switchingDiag (M : MixedMultigraph α β) [DecidableEq M.vertexSet]
    [Fintype M.vertexSet] (f : α → sixthRootsSubgroup) :
    Matrix.unitaryGroup M.vertexSet ℂ :=
  ⟨Matrix.diagonal (fun v : M.vertexSet ↦ ((f v.1 : ℂˣ) : ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    have h1 : (fun w : M.vertexSet ↦ ((f w.1 : ℂˣ) : ℂ) * star ((f w.1 : ℂˣ) : ℂ)) =
        fun _ ↦ 1 := funext fun w ↦
      mul_star_of_mem_sixthRootsSet ((mem_sixthRootsSubgroup_iff).mp (f w.1).2)
    simp_rw [Pi.star_apply]
    rw [h1, Matrix.diagonal_one]⟩

@[simp]
theorem switchingDiag_apply (M : MixedMultigraph α β) [DecidableEq M.vertexSet]
    [Fintype M.vertexSet] (f : α → sixthRootsSubgroup) (u v : M.vertexSet) :
    (M.switchingDiag f : Matrix M.vertexSet M.vertexSet ℂ) u v =
      if u = v then ((f u.1 : ℂˣ) : ℂ) else 0 := by
  simp [switchingDiag, Matrix.diagonal_apply]

@[simp]
theorem switchingDiag_inv_apply (M : MixedMultigraph α β) [DecidableEq M.vertexSet]
    [Fintype M.vertexSet] (f : α → sixthRootsSubgroup) (u v : M.vertexSet) :
    ((M.switchingDiag f : Matrix M.vertexSet M.vertexSet ℂ)⁻¹) u v =
      if u = v then ((f u.1 : ℂˣ) : ℂ)⁻¹ else 0 := by
  have hstar : ((M.switchingDiag f : Matrix M.vertexSet M.vertexSet ℂ)⁻¹) u v =
      star ((M.switchingDiag f : Matrix M.vertexSet M.vertexSet ℂ) v u) := by
    rw [Matrix.inv_eq_left_inv (Matrix.UnitaryGroup.star_mul_self (M.switchingDiag f)),
      Matrix.star_apply]
  rw [hstar, switchingDiag_apply]
  by_cases huv : u = v
  · subst huv
    simp [inv_eq_star_of_mem_sixthRootsSet ((mem_sixthRootsSubgroup_iff).mp (f u.1).2)]
  · simp [huv, Ne.symm huv]

/-- Matrix conjugation by `M.switchingDiag f` scales the `(u, v)`-entry of `M.hermitianAdjMatrix`
by `(f u)⁻¹ * ... * (f v)`. -/
theorem switchingDiag_conj_apply (M : MixedMultigraph α β) [DecidableEq M.vertexSet]
    [Fintype M.vertexSet] (f : α → sixthRootsSubgroup) (u v : M.vertexSet) :
    ((M.switchingDiag f : Matrix M.vertexSet M.vertexSet ℂ)⁻¹ * M.hermitianAdjMatrix *
        (M.switchingDiag f : Matrix M.vertexSet M.vertexSet ℂ)) u v =
      ((f u.1 : ℂˣ) : ℂ)⁻¹ * M.hermitianAdjMatrix u v * ((f v.1 : ℂˣ) : ℂ) := by
  have hdiag :
      (M.switchingDiag f : Matrix M.vertexSet M.vertexSet ℂ) =
        Matrix.diagonal (fun x : M.vertexSet ↦ ((f x.1 : ℂˣ) : ℂ)) := by
    ext i j
    rw [switchingDiag_apply, Matrix.diagonal_apply]
  have hinv :
      (M.switchingDiag f : Matrix M.vertexSet M.vertexSet ℂ)⁻¹ =
        Matrix.diagonal (fun x : M.vertexSet ↦ ((f x.1 : ℂˣ) : ℂ)⁻¹) := by
    ext x y
    rw [switchingDiag_inv_apply, Matrix.diagonal_apply]
  rw [hinv, hdiag, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- Equivalence between vertex sets of two mixed multigraphs sharing the same underlying graph. -/
def vertexEquivOfUnderlyingGraphEq {M' M'' : MixedMultigraph α β}
    (hg : M'.underlyingGraph = M''.underlyingGraph) : M'.vertexSet ≃ M''.vertexSet where
  toFun u := ⟨u.1, M''.vertexSet_def.symm ▸ hg ▸ M'.vertexSet_def ▸ u.2⟩
  invFun u := ⟨u.1, M'.vertexSet_def.symm ▸ hg.symm ▸ M''.vertexSet_def ▸ u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem vertexEquivOfUnderlyingGraphEq_apply_val {M' M'' : MixedMultigraph α β}
    (hg : M'.underlyingGraph = M''.underlyingGraph) (u : M'.vertexSet) :
    (vertexEquivOfUnderlyingGraphEq hg u).1 = u.1 := by
  simp [vertexEquivOfUnderlyingGraphEq]

@[simp]
theorem vertexEquivOfUnderlyingGraphEq_symm_val {M' M'' : MixedMultigraph α β}
    (hg : M'.underlyingGraph = M''.underlyingGraph) (u : M''.vertexSet) :
    ((vertexEquivOfUnderlyingGraphEq hg).symm u).1 = u.1 := by
  simp [vertexEquivOfUnderlyingGraphEq]

/-- Finite-vertex matrix-conjugation formulation of `AreMatrixThreeWaySwitching`:
`M'.AreMatrixThreeWaySwitching M''` holds iff `M'.underlyingGraph = M''.underlyingGraph` and
`N(M'') = D⁻¹ N(M') D` (up to the vertex-set cast) for a unitary diagonal matrix
`D = switchingDiag M' f`. -/
theorem areMatrixThreeWaySwitching_iff_matrix_conj (M' M'' : MixedMultigraph α β)
    [DecidableEq M'.vertexSet] [Fintype M'.vertexSet] :
    M'.AreMatrixThreeWaySwitching M'' ↔
      ∃ hg : M'.underlyingGraph = M''.underlyingGraph,
        ∃ f : α → sixthRootsSubgroup,
          Matrix.reindex (vertexEquivOfUnderlyingGraphEq hg) (vertexEquivOfUnderlyingGraphEq hg)
            ((M'.switchingDiag f : Matrix M'.vertexSet M'.vertexSet ℂ)⁻¹ *
              M'.hermitianAdjMatrix *
              (M'.switchingDiag f : Matrix M'.vertexSet M'.vertexSet ℂ)) =
            M''.hermitianAdjMatrix := by
  refine ⟨fun ⟨hg, f, hf⟩ ↦ ⟨hg, f, ?_⟩, fun ⟨hg, f, hconj⟩ ↦ ⟨hg, f, ?_⟩⟩
  · ext u v
    let u' : M'.vertexSet := (vertexEquivOfUnderlyingGraphEq hg).symm u
    let v' : M'.vertexSet := (vertexEquivOfUnderlyingGraphEq hg).symm v
    have h1 := hf u' v'
    have hu'' : (⟨u'.1, M''.vertexSet_def.symm ▸ hg ▸ M'.vertexSet_def ▸ u'.2⟩ : M''.vertexSet) =
        u := Subtype.ext (vertexEquivOfUnderlyingGraphEq_symm_val hg u)
    have hv'' : (⟨v'.1, M''.vertexSet_def.symm ▸ hg ▸ M'.vertexSet_def ▸ v'.2⟩ : M''.vertexSet) =
        v := Subtype.ext (vertexEquivOfUnderlyingGraphEq_symm_val hg v)
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, switchingDiag_conj_apply]
    simpa [u', v', hu'', hv''] using h1
  · intro u v
    have h := congrArg (fun A ↦ A (vertexEquivOfUnderlyingGraphEq hg u)
      (vertexEquivOfUnderlyingGraphEq hg v)) hconj
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, switchingDiag_conj_apply] using h

private theorem sixthRootsSubgroup_coe_ne_zero (w : sixthRootsSubgroup) :
    ((w : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _

private theorem sixthRootsSubgroup_inv_coe_complex (w : sixthRootsSubgroup) :
    (((w⁻¹ : sixthRootsSubgroup) : ℂˣ) : ℂ) = ((w : ℂˣ) : ℂ)⁻¹ := by
  change ((w : ℂˣ)⁻¹ : ℂˣ).val = ((w : ℂˣ) : ℂ)⁻¹
  exact Units.val_inv_eq_inv_val (w : ℂˣ)

private theorem sixthRootsSubgroup_mul_coe_complex (w₁ w₂ : sixthRootsSubgroup) :
    (((w₁ * w₂ : sixthRootsSubgroup) : ℂˣ) : ℂ) =
      ((w₁ : ℂˣ) : ℂ) * ((w₂ : ℂˣ) : ℂ) := rfl

private theorem switching_factor_of_edgeWeight (M' M'' : MixedMultigraph α β)
    (f : α → sixthRootsSubgroup)
    (hf : ∀ ⦃e : β⦄ ⦃u v : α⦄, M'.underlyingGraph.IsLink e u v →
      ((f u : ℂˣ) : ℂ)⁻¹ * M'.edgeWeight e u v * ((f v : ℂˣ) : ℂ) = M''.edgeWeight e u v)
    {u v : α} (k : Fin 6) (hk : ((f u)⁻¹ * f v) = finSixEquivSixthRootsSubgroup k) :
    ∀ {e : β}, M'.underlyingGraph.IsLink e u v →
      sixthRootOmega ^ (k : ℕ) * M'.edgeWeight e u v = M''.edgeWeight e u v := by
  intro e he
  have h1 := hf he
  have h2 : sixthRootOmega ^ (k : ℕ) = ((f u : ℂˣ) : ℂ)⁻¹ * ((f v : ℂˣ) : ℂ) := by
    have hk' := congrArg (fun x : sixthRootsSubgroup ↦ ((x : ℂˣ) : ℂ)) hk
    rw [coe_finSixEquivSixthRootsSubgroup_apply, sixthRootsSubgroup_mul_coe_complex,
      sixthRootsSubgroup_inv_coe_complex] at hk'
    exact hk'.symm
  rw [h2]
  linear_combination h1

/-- Edge-wise three-way switching is reflexive. -/
theorem AreThreeWaySwitching.refl (M : MixedMultigraph α β) : M.AreThreeWaySwitching M :=
  ⟨rfl, fun _ ↦ 1, fun _ _ _ _ ↦ by simp⟩

/-- Edge-wise three-way switching is symmetric. -/
theorem AreThreeWaySwitching.symm {M' M'' : MixedMultigraph α β}
    (h : M'.AreThreeWaySwitching M'') : M''.AreThreeWaySwitching M' := by
  rcases (areThreeWaySwitching_def _ _).mp h with ⟨hg, f, hf⟩
  refine ⟨hg.symm, fun x ↦ (f x)⁻¹, fun e u v he ↦ ?_⟩
  have he' : M'.underlyingGraph.IsLink e u v := hg ▸ he
  have h1 := hf he'
  rw [sixthRootsSubgroup_inv_coe_complex (f u), sixthRootsSubgroup_inv_coe_complex (f v), inv_inv]
  calc
    ((f u : ℂˣ) : ℂ) * M''.edgeWeight e u v * ((f v : ℂˣ) : ℂ)⁻¹
        = ((f u : ℂˣ) : ℂ) * (((f u : ℂˣ) : ℂ)⁻¹ * M'.edgeWeight e u v *
            ((f v : ℂˣ) : ℂ)) * ((f v : ℂˣ) : ℂ)⁻¹ := by rw [← h1]
    _ = (((f u : ℂˣ) : ℂ) * ((f u : ℂˣ) : ℂ)⁻¹) * M'.edgeWeight e u v *
            (((f v : ℂˣ) : ℂ) * ((f v : ℂˣ) : ℂ)⁻¹) := by ring
    _ = M'.edgeWeight e u v := by
        rw [mul_inv_cancel₀ (sixthRootsSubgroup_coe_ne_zero _),
          mul_inv_cancel₀ (sixthRootsSubgroup_coe_ne_zero _), one_mul, mul_one]

/-- Edge-wise three-way switching is transitive. -/
theorem AreThreeWaySwitching.trans {M₁ M₂ M₃ : MixedMultigraph α β}
    (h₁₂ : M₁.AreThreeWaySwitching M₂) (h₂₃ : M₂.AreThreeWaySwitching M₃) :
    M₁.AreThreeWaySwitching M₃ := by
  rcases (areThreeWaySwitching_def _ _).mp h₁₂ with ⟨hg₁₂, f₁₂, hf₁₂⟩
  rcases (areThreeWaySwitching_def _ _).mp h₂₃ with ⟨hg₂₃, f₂₃, hf₂₃⟩
  refine ⟨hg₁₂.trans hg₂₃, fun x ↦ f₁₂ x * f₂₃ x, fun e u v he₁ ↦ ?_⟩
  have he₂ : M₂.underlyingGraph.IsLink e u v := hg₁₂ ▸ he₁
  have h1 := hf₁₂ he₁
  have h2 := hf₂₃ he₂
  rw [sixthRootsSubgroup_mul_coe_complex (f₁₂ u) (f₂₃ u),
    sixthRootsSubgroup_mul_coe_complex (f₁₂ v) (f₂₃ v), mul_inv]
  calc
    (((f₁₂ u : ℂˣ) : ℂ)⁻¹ * ((f₂₃ u : ℂˣ) : ℂ)⁻¹) * M₁.edgeWeight e u v *
        (((f₁₂ v : ℂˣ) : ℂ) * ((f₂₃ v : ℂˣ) : ℂ))
        = ((f₂₃ u : ℂˣ) : ℂ)⁻¹ * (((f₁₂ u : ℂˣ) : ℂ)⁻¹ * M₁.edgeWeight e u v *
            ((f₁₂ v : ℂˣ) : ℂ)) * ((f₂₃ v : ℂˣ) : ℂ) := by ring
    _ = ((f₂₃ u : ℂˣ) : ℂ)⁻¹ * M₂.edgeWeight e u v * ((f₂₃ v : ℂˣ) : ℂ) := by rw [h1]
    _ = M₃.edgeWeight e u v := h2

/-- Matrix-wise three-way switching is reflexive. -/
theorem AreMatrixThreeWaySwitching.refl (M : MixedMultigraph α β) :
    M.AreMatrixThreeWaySwitching M :=
  ⟨rfl, fun _ ↦ 1, fun _ _ ↦ by simp⟩

/-- Matrix-wise three-way switching is symmetric. -/
theorem AreMatrixThreeWaySwitching.symm {M' M'' : MixedMultigraph α β}
    (h : M'.AreMatrixThreeWaySwitching M'') : M''.AreMatrixThreeWaySwitching M' := by
  rcases (areMatrixThreeWaySwitching_def _ _).mp h with ⟨hg, f, hf⟩
  refine ⟨hg.symm, fun x ↦ (f x)⁻¹, fun u v ↦ ?_⟩
  let u' : M'.vertexSet := ⟨u.1, M'.vertexSet_def.symm ▸ hg.symm ▸ M''.vertexSet_def ▸ u.2⟩
  let v' : M'.vertexSet := ⟨v.1, M'.vertexSet_def.symm ▸ hg.symm ▸ M''.vertexSet_def ▸ v.2⟩
  have h1 := hf u' v'
  have hu'' : (⟨u'.1, M''.vertexSet_def.symm ▸ hg ▸ M'.vertexSet_def ▸ u'.2⟩ : M''.vertexSet) = u :=
    Subtype.ext rfl
  have hv'' : (⟨v'.1, M''.vertexSet_def.symm ▸ hg ▸ M'.vertexSet_def ▸ v'.2⟩ : M''.vertexSet) = v :=
    Subtype.ext rfl
  rw [hu'', hv''] at h1
  rw [sixthRootsSubgroup_inv_coe_complex (f u.1), sixthRootsSubgroup_inv_coe_complex (f v.1),
    inv_inv]
  calc
    ((f u.1 : ℂˣ) : ℂ) * M''.hermitianAdjMatrix u v * ((f v.1 : ℂˣ) : ℂ)⁻¹
        = ((f u.1 : ℂˣ) : ℂ) * (((f u.1 : ℂˣ) : ℂ)⁻¹ * M'.hermitianAdjMatrix u' v' *
            ((f v.1 : ℂˣ) : ℂ)) * ((f v.1 : ℂˣ) : ℂ)⁻¹ := by rw [h1]
    _ = (((f u.1 : ℂˣ) : ℂ) * ((f u.1 : ℂˣ) : ℂ)⁻¹) * M'.hermitianAdjMatrix u' v' *
            (((f v.1 : ℂˣ) : ℂ) * ((f v.1 : ℂˣ) : ℂ)⁻¹) := by ring
    _ = M'.hermitianAdjMatrix u' v' := by
        rw [mul_inv_cancel₀ (sixthRootsSubgroup_coe_ne_zero _),
          mul_inv_cancel₀ (sixthRootsSubgroup_coe_ne_zero _), one_mul, mul_one]

/-- Matrix-wise three-way switching is transitive. -/
theorem AreMatrixThreeWaySwitching.trans {M₁ M₂ M₃ : MixedMultigraph α β}
    (h₁₂ : M₁.AreMatrixThreeWaySwitching M₂) (h₂₃ : M₂.AreMatrixThreeWaySwitching M₃) :
    M₁.AreMatrixThreeWaySwitching M₃ := by
  rcases (areMatrixThreeWaySwitching_def _ _).mp h₁₂ with ⟨hg₁₂, f₁₂, hf₁₂⟩
  rcases (areMatrixThreeWaySwitching_def _ _).mp h₂₃ with ⟨hg₂₃, f₂₃, hf₂₃⟩
  refine ⟨hg₁₂.trans hg₂₃, fun x ↦ f₁₂ x * f₂₃ x, fun u v ↦ ?_⟩
  let u₂ : M₂.vertexSet := ⟨u.1, M₂.vertexSet_def.symm ▸ hg₁₂ ▸ M₁.vertexSet_def ▸ u.2⟩
  let v₂ : M₂.vertexSet := ⟨v.1, M₂.vertexSet_def.symm ▸ hg₁₂ ▸ M₁.vertexSet_def ▸ v.2⟩
  have h1 := hf₁₂ u v
  have h2 := hf₂₃ u₂ v₂
  rw [sixthRootsSubgroup_mul_coe_complex (f₁₂ u.1) (f₂₃ u.1),
    sixthRootsSubgroup_mul_coe_complex (f₁₂ v.1) (f₂₃ v.1), mul_inv]
  calc
    (((f₁₂ u.1 : ℂˣ) : ℂ)⁻¹ * ((f₂₃ u.1 : ℂˣ) : ℂ)⁻¹) * M₁.hermitianAdjMatrix u v *
        (((f₁₂ v.1 : ℂˣ) : ℂ) * ((f₂₃ v.1 : ℂˣ) : ℂ))
        = ((f₂₃ u.1 : ℂˣ) : ℂ)⁻¹ * (((f₁₂ u.1 : ℂˣ) : ℂ)⁻¹ * M₁.hermitianAdjMatrix u v *
            ((f₁₂ v.1 : ℂˣ) : ℂ)) * ((f₂₃ v.1 : ℂˣ) : ℂ) := by ring
    _ = ((f₂₃ u.1 : ℂˣ) : ℂ)⁻¹ * M₂.hermitianAdjMatrix u₂ v₂ * ((f₂₃ v.1 : ℂˣ) : ℂ) := by
        rw [h1]
    _ = _ := h2

private theorem one_ne_sixthRootOmega : (1 : ℂ) ≠ sixthRootOmega := fun h ↦ by
  simpa using (sixthRootOmega_sector_eq_iff (p₁ := 1) (q₁ := 0) (r₁ := 0)
    (p₂ := 0) (q₂ := 1) (r₂ := 0) (Or.inl rfl) (Or.inr rfl)).mp (by simpa using h)

private theorem one_ne_star_sixthRootOmega : (1 : ℂ) ≠ star sixthRootOmega := fun h ↦ by
  simpa using (sixthRootOmega_sector_eq_iff (p₁ := 1) (q₁ := 0) (r₁ := 0)
    (p₂ := 0) (q₂ := 0) (r₂ := 1) (Or.inl rfl) (Or.inl rfl)).mp (by simpa using h)

private theorem sixthRootOmega_ne_star_sixthRootOmega : sixthRootOmega ≠ star sixthRootOmega :=
  fun h ↦ by
    simpa using (sixthRootOmega_sector_eq_iff (p₁ := 0) (q₁ := 1) (r₁ := 0)
      (p₂ := 0) (q₂ := 0) (r₂ := 1) (Or.inr rfl) (Or.inl rfl)).mp (by simpa using h)

private theorem edgeWeight_eq_one_iff {M : MixedMultigraph α β} {e : β} {u v : α}
    (h : M.underlyingGraph.IsLink e u v) : M.edgeWeight e u v = 1 ↔ M.isUndir e u v := by
  refine ⟨fun hw ↦ ?_, M.edgeWeight_of_isUndir⟩
  rcases M.isLink_trichotomy h with hu | hf | hb
  · exact hu
  · rw [M.edgeWeight_of_isArc hf] at hw
    exact absurd hw.symm one_ne_sixthRootOmega
  · rw [M.edgeWeight_of_isArc_rev hb] at hw
    exact absurd hw.symm one_ne_star_sixthRootOmega

private theorem edgeWeight_eq_omega_iff {M : MixedMultigraph α β} {e : β} {u v : α}
    (h : M.underlyingGraph.IsLink e u v) :
    M.edgeWeight e u v = sixthRootOmega ↔ M.isArc e u v := by
  refine ⟨fun hw ↦ ?_, M.edgeWeight_of_isArc⟩
  rcases M.isLink_trichotomy h with hu | hf | hb
  · rw [M.edgeWeight_of_isUndir hu] at hw
    exact absurd hw one_ne_sixthRootOmega
  · exact hf
  · rw [M.edgeWeight_of_isArc_rev hb] at hw
    exact absurd hw.symm sixthRootOmega_ne_star_sixthRootOmega

private theorem edgeWeight_eq_star_omega_iff {M : MixedMultigraph α β} {e : β} {u v : α}
    (h : M.underlyingGraph.IsLink e u v) :
    M.edgeWeight e u v = star sixthRootOmega ↔ M.isArc e v u := by
  refine ⟨fun hw ↦ ?_, M.edgeWeight_of_isArc_rev⟩
  rcases M.isLink_trichotomy h with hu | hf | hb
  · rw [M.edgeWeight_of_isUndir hu] at hw
    exact absurd hw one_ne_star_sixthRootOmega
  · rw [M.edgeWeight_of_isArc hf] at hw
    exact absurd hw sixthRootOmega_ne_star_sixthRootOmega
  · exact hb

private theorem link_rotation_counts (M' M'' : MixedMultigraph α β)
    (hg : M'.underlyingGraph = M''.underlyingGraph) {u v : α} (k : Fin 6)
    (hrot : ∀ {e : β}, M'.underlyingGraph.IsLink e u v →
      sixthRootOmega ^ (k : ℕ) * M'.edgeWeight e u v = M''.edgeWeight e u v) :
    SixthRootSectorRel k (M'.undirEdgeCount u v) (M'.arcCount u v) (M'.arcCount v u)
      (M''.undirEdgeCount u v) (M''.arcCount u v) (M''.arcCount v u) := by
  have h1w := one_ne_sixthRootOmega
  have h1s := one_ne_star_sixthRootOmega
  have hws := sixthRootOmega_ne_star_sixthRootOmega
  have halpha : ∀ {e : β}, M'.underlyingGraph.IsLink e u v →
      match k.1 with
      | 0 => M'.edgeWeight e u v = M''.edgeWeight e u v
      | 1 => (M'.edgeWeight e u v = 1 ∧ M''.edgeWeight e u v = sixthRootOmega) ∨
          (M'.edgeWeight e u v = star sixthRootOmega ∧ M''.edgeWeight e u v = 1)
      | 2 => M'.edgeWeight e u v = star sixthRootOmega ∧ M''.edgeWeight e u v = sixthRootOmega
      | 3 => False
      | 4 => M'.edgeWeight e u v = sixthRootOmega ∧ M''.edgeWeight e u v = star sixthRootOmega
      | _ => (M'.edgeWeight e u v = 1 ∧ M''.edgeWeight e u v = star sixthRootOmega) ∨
          (M'.edgeWeight e u v = sixthRootOmega ∧ M''.edgeWeight e u v = 1) :=
    fun hlink ↦ (sixthRootOmega_pow_mul_edgeWeight_alphabet_iff k
      (M'.edgeWeight_mem_alphabet hlink) (M''.edgeWeight_mem_alphabet (hg ▸ hlink))).mp
        (hrot hlink)
  rw [M'.undirEdgeCount_def, M'.arcCount_def, M'.arcCount_def,
    M''.undirEdgeCount_def, M''.arcCount_def, M''.arcCount_def]
  fin_cases k <;> rw [sixthRootSectorRel_def] <;> dsimp only
  · refine ⟨congrArg Set.ncard (Set.ext fun e ↦ ?_), congrArg Set.ncard (Set.ext fun e ↦ ?_),
        congrArg Set.ncard (Set.ext fun e ↦ ?_)⟩
    · exact ⟨fun h ↦ (edgeWeight_eq_one_iff (hg ▸ ((M'.isUndir_iff e u v).mp h).1)).mp
          ((halpha ((M'.isUndir_iff e u v).mp h).1).symm.trans (M'.edgeWeight_of_isUndir h)),
        fun h ↦ (edgeWeight_eq_one_iff (hg ▸ ((M''.isUndir_iff e u v).mp h).1)).mp
          ((halpha (hg ▸ ((M''.isUndir_iff e u v).mp h).1)).trans (M''.edgeWeight_of_isUndir h))⟩
    · exact ⟨fun h ↦ (edgeWeight_eq_omega_iff (hg ▸ M'.isArc_isLink h)).mp
          ((halpha (M'.isArc_isLink h)).symm.trans (M'.edgeWeight_of_isArc h)),
        fun h ↦ (edgeWeight_eq_omega_iff (hg ▸ M''.isArc_isLink h)).mp
          ((halpha (hg ▸ M''.isArc_isLink h)).trans (M''.edgeWeight_of_isArc h))⟩
    · exact ⟨fun h ↦ (edgeWeight_eq_star_omega_iff (hg ▸ (M'.isArc_isLink h).symm)).mp
          ((halpha (M'.isArc_isLink h).symm).symm.trans (M'.edgeWeight_of_isArc_rev h)),
        fun h ↦ (edgeWeight_eq_star_omega_iff (hg ▸ (M''.isArc_isLink h).symm)).mp
          ((halpha (hg ▸ (M''.isArc_isLink h).symm)).trans (M''.edgeWeight_of_isArc_rev h))⟩
  · have hq1 : {e | M'.isArc e u v} = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
      have ha := halpha (M'.isArc_isLink he)
      rw [M'.edgeWeight_of_isArc he] at ha
      rcases ha with ⟨h, _⟩ | ⟨h, _⟩
      · exact h1w h.symm
      · exact hws h
    have hr2 : {e | M''.isArc e v u} = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
      have ha := halpha (hg ▸ (M''.isArc_isLink he).symm)
      rw [M''.edgeWeight_of_isArc_rev he] at ha
      rcases ha with ⟨_, h⟩ | ⟨_, h⟩
      · exact hws h.symm
      · exact h1s h.symm
    have hp2 : {e | M''.isUndir e u v} = {e | M'.isArc e v u} := Set.ext fun e ↦ by
      refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
      · have hlink : M'.underlyingGraph.IsLink e u v := hg ▸ ((M''.isUndir_iff e u v).mp he).1
        have ha := halpha hlink
        rw [M''.edgeWeight_of_isUndir he] at ha
        rcases ha with ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h h1w
        · exact (edgeWeight_eq_star_omega_iff hlink).mp h
      · have hlink : M'.underlyingGraph.IsLink e u v := (M'.isArc_isLink he).symm
        have hr := hrot hlink
        rw [M'.edgeWeight_of_isArc_rev he, pow_one, sixthRootOmega_mul_star] at hr
        exact (edgeWeight_eq_one_iff (hg ▸ hlink)).mp hr.symm
    have hq2 : {e | M''.isArc e u v} = {e | M'.isUndir e u v} := Set.ext fun e ↦ by
      refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
      · have hlink : M'.underlyingGraph.IsLink e u v := hg ▸ M''.isArc_isLink he
        have ha := halpha hlink
        rw [M''.edgeWeight_of_isArc he] at ha
        rcases ha with ⟨h, _⟩ | ⟨_, h⟩
        · exact (edgeWeight_eq_one_iff hlink).mp h
        · exact absurd h h1w.symm
      · have hlink := ((M'.isUndir_iff e u v).mp he).1
        have hr := hrot hlink
        rw [M'.edgeWeight_of_isUndir he, pow_one, mul_one] at hr
        exact (edgeWeight_eq_omega_iff (hg ▸ hlink)).mp hr.symm
    simp [hq1, hr2, hp2, hq2]
  · have hp1 : {e | M'.isUndir e u v} = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
      have ha := halpha ((M'.isUndir_iff e u v).mp he).1
      rw [M'.edgeWeight_of_isUndir he] at ha
      exact h1s ha.1
    have hq1 : {e | M'.isArc e u v} = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
      have ha := halpha (M'.isArc_isLink he)
      rw [M'.edgeWeight_of_isArc he] at ha
      exact hws ha.1
    have hp2 : {e | M''.isUndir e u v} = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
      have ha := halpha (hg ▸ ((M''.isUndir_iff e u v).mp he).1)
      rw [M''.edgeWeight_of_isUndir he] at ha
      exact h1w ha.2
    have hr2 : {e | M''.isArc e v u} = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
      have ha := halpha (hg ▸ (M''.isArc_isLink he).symm)
      rw [M''.edgeWeight_of_isArc_rev he] at ha
      exact hws ha.2.symm
    have hq2 : {e | M''.isArc e u v} = {e | M'.isArc e v u} := Set.ext fun e ↦ by
      refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
      · have hlink : M'.underlyingGraph.IsLink e u v := hg ▸ M''.isArc_isLink he
        exact (edgeWeight_eq_star_omega_iff hlink).mp (halpha hlink).1
      · have hlink : M'.underlyingGraph.IsLink e u v := (M'.isArc_isLink he).symm
        have hr := hrot hlink
        rw [M'.edgeWeight_of_isArc_rev he] at hr
        have hsq : sixthRootOmega ^ 2 * star sixthRootOmega = sixthRootOmega := by
          calc
            sixthRootOmega ^ 2 * star sixthRootOmega
                = sixthRootOmega * (sixthRootOmega * star sixthRootOmega) := by ring
            _ = sixthRootOmega := by rw [sixthRootOmega_mul_star, mul_one]
        rw [hsq] at hr
        exact (edgeWeight_eq_omega_iff (hg ▸ hlink)).mp hr.symm
    simp [hp1, hq1, hp2, hr2, hq2]
  · have hp1 : {e | M'.isUndir e u v} = ∅ :=
      Set.eq_empty_of_forall_notMem fun e he ↦ halpha ((M'.isUndir_iff e u v).mp he).1
    have hq1 : {e | M'.isArc e u v} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ he ↦ halpha (M'.isArc_isLink he)
    have hr1 : {e | M'.isArc e v u} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ he ↦ halpha (M'.isArc_isLink he).symm
    have hp2 : {e | M''.isUndir e u v} = ∅ :=
      Set.eq_empty_of_forall_notMem fun e he ↦ halpha (hg ▸ ((M''.isUndir_iff e u v).mp he).1)
    have hq2 : {e | M''.isArc e u v} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ he ↦ halpha (hg ▸ M''.isArc_isLink he)
    have hr2 : {e | M''.isArc e v u} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ he ↦ halpha (hg ▸ (M''.isArc_isLink he).symm)
    simp [hp1, hq1, hr1, hp2, hq2, hr2]
  · have hp1 : {e | M'.isUndir e u v} = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
      have ha := halpha ((M'.isUndir_iff e u v).mp he).1
      rw [M'.edgeWeight_of_isUndir he] at ha
      exact h1w ha.1
    have hr1 : {e | M'.isArc e v u} = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
      have ha := halpha (M'.isArc_isLink he).symm
      rw [M'.edgeWeight_of_isArc_rev he] at ha
      exact hws ha.1.symm
    have hp2 : {e | M''.isUndir e u v} = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
      have ha := halpha (hg ▸ ((M''.isUndir_iff e u v).mp he).1)
      rw [M''.edgeWeight_of_isUndir he] at ha
      exact h1s ha.2
    have hq2 : {e | M''.isArc e u v} = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
      have ha := halpha (hg ▸ M''.isArc_isLink he)
      rw [M''.edgeWeight_of_isArc he] at ha
      exact hws ha.2
    have hr2 : {e | M''.isArc e v u} = {e | M'.isArc e u v} := Set.ext fun e ↦ by
      refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
      · have hlink : M'.underlyingGraph.IsLink e u v := hg ▸ (M''.isArc_isLink he).symm
        exact (edgeWeight_eq_omega_iff hlink).mp (halpha hlink).1
      · have hlink : M'.underlyingGraph.IsLink e u v := M'.isArc_isLink he
        have hr := hrot hlink
        rw [M'.edgeWeight_of_isArc he] at hr
        have hfive : sixthRootOmega ^ 4 * sixthRootOmega = star sixthRootOmega := by
          calc
            sixthRootOmega ^ 4 * sixthRootOmega = sixthRootOmega ^ 5 := by ring
            _ = star sixthRootOmega := sixthRootOmega_pow_five
        rw [hfive] at hr
        exact (edgeWeight_eq_star_omega_iff (hg ▸ hlink)).mp hr.symm
    simp [hp1, hr1, hp2, hq2, hr2]
  · have hr1 : {e | M'.isArc e v u} = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
      have ha := halpha (M'.isArc_isLink he).symm
      rw [M'.edgeWeight_of_isArc_rev he] at ha
      rcases ha with ⟨h, _⟩ | ⟨h, _⟩
      · exact h1s h.symm
      · exact hws h.symm
    have hq2 : {e | M''.isArc e u v} = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
      have ha := halpha (hg ▸ M''.isArc_isLink he)
      rw [M''.edgeWeight_of_isArc he] at ha
      rcases ha with ⟨_, h⟩ | ⟨_, h⟩
      · exact hws h
      · exact h1w h.symm
    have hp2 : {e | M''.isUndir e u v} = {e | M'.isArc e u v} := Set.ext fun e ↦ by
      refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
      · have hlink : M'.underlyingGraph.IsLink e u v := hg ▸ ((M''.isUndir_iff e u v).mp he).1
        have ha := halpha hlink
        rw [M''.edgeWeight_of_isUndir he] at ha
        rcases ha with ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h h1s
        · exact (edgeWeight_eq_omega_iff hlink).mp h
      · have hlink : M'.underlyingGraph.IsLink e u v := M'.isArc_isLink he
        have hr := hrot hlink
        rw [M'.edgeWeight_of_isArc he, sixthRootOmega_pow_five, star_mul_sixthRootOmega] at hr
        exact (edgeWeight_eq_one_iff (hg ▸ hlink)).mp hr.symm
    have hr2 : {e | M''.isArc e v u} = {e | M'.isUndir e u v} := Set.ext fun e ↦ by
      refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
      · have hlink : M'.underlyingGraph.IsLink e u v := hg ▸ (M''.isArc_isLink he).symm
        have ha := halpha hlink
        rw [M''.edgeWeight_of_isArc_rev he] at ha
        rcases ha with ⟨h, _⟩ | ⟨_, h⟩
        · exact (edgeWeight_eq_one_iff hlink).mp h
        · exact absurd h h1s.symm
      · have hlink := ((M'.isUndir_iff e u v).mp he).1
        have hr := hrot hlink
        rw [M'.edgeWeight_of_isUndir he, mul_one, sixthRootOmega_pow_five] at hr
        exact (edgeWeight_eq_star_omega_iff (hg ▸ hlink)).mp hr.symm
    simp [hr1, hq2, hp2, hr2]

/-- Edge-wise three-way switching implies matrix-conjugation three-way switching unconditionally
(without requiring finiteness of edge or vertex sets). -/
theorem AreThreeWaySwitching.areMatrixThreeWaySwitching {M' M'' : MixedMultigraph α β}
    (h : M'.AreThreeWaySwitching M'') : M'.AreMatrixThreeWaySwitching M'' := by
  rcases (areThreeWaySwitching_def _ _).mp h with ⟨hg, f, hf⟩
  refine ⟨hg, f, fun u v ↦ ?_⟩
  obtain ⟨k, hk⟩ := finSixEquivSixthRootsSubgroup.surjective ((f u.1)⁻¹ * f v.1)
  have hrot : ∀ {e : β}, M'.underlyingGraph.IsLink e u.1 v.1 →
      sixthRootOmega ^ (k : ℕ) * M'.edgeWeight e u.1 v.1 = M''.edgeWeight e u.1 v.1 :=
    fun {e} he ↦ switching_factor_of_edgeWeight M' M'' f hf k hk.symm he
  have hk_val : sixthRootOmega ^ (k : ℕ) = ((f u.1 : ℂˣ) : ℂ)⁻¹ * ((f v.1 : ℂˣ) : ℂ) := by
    have hk' := congrArg (fun x : sixthRootsSubgroup ↦ ((x : ℂˣ) : ℂ)) hk
    rw [sixthRootsSubgroup_mul_coe_complex, sixthRootsSubgroup_inv_coe_complex,
      coe_finSixEquivSixthRootsSubgroup_apply] at hk'
    exact hk'
  rw [show ((f u.1 : ℂˣ) : ℂ)⁻¹ * M'.hermitianAdjMatrix u v * ((f v.1 : ℂˣ) : ℂ) =
      sixthRootOmega ^ (k : ℕ) * M'.hermitianAdjMatrix u v by rw [hk_val]; ring]
  rw [M'.hermitianAdjMatrix_apply, M''.hermitianAdjMatrix_apply]
  exact (sixthRootOmega_pow_mul_sector_eq_iff k (M'.arcCount_eq_zero_or_eq_zero u.1 v.1)
      (M''.arcCount_eq_zero_or_eq_zero u.1 v.1)).mpr
    (link_rotation_counts M' M'' hg k hrot)

private theorem simple_counts_eq_of_isLink {M : MixedMultigraph α β} (hS : M.IsSimple)
    {e : β} {u v : α} (he : M.underlyingGraph.IsLink e u v) :
    (M.isUndir e u v → M.undirEdgeCount u v = 1 ∧ M.arcCount u v = 0 ∧ M.arcCount v u = 0) ∧
    (M.isArc e u v → M.undirEdgeCount u v = 0 ∧ M.arcCount u v = 1 ∧ M.arcCount v u = 0) ∧
    (M.isArc e v u → M.undirEdgeCount u v = 0 ∧ M.arcCount u v = 0 ∧ M.arcCount v u = 1) := by
  have hSg : M.underlyingGraph.Simple := (M.isSimple_iff).mp hS
  have huniq : ∀ e', M.underlyingGraph.IsLink e' u v → e' = e :=
    fun e' he' ↦ hSg.eq_of_isLink he' he
  refine ⟨fun hu ↦ ⟨?_, ?_, ?_⟩, fun hf ↦ ⟨?_, ?_, ?_⟩, fun hb ↦ ⟨?_, ?_, ?_⟩⟩
  · have hset : {e' | M.isUndir e' u v} = {e} := by
      ext e'; exact ⟨fun h' ↦ huniq e' ((M.isUndir_iff e' u v).mp h').1, fun h' ↦ h' ▸ hu⟩
    rw [undirEdgeCount_def, hset, Set.ncard_singleton]
  · have hset : {e' | M.isArc e' u v} = ∅ := Set.eq_empty_of_forall_notMem fun e' h' ↦ by
      rcases huniq e' (M.isArc_isLink h') with rfl
      exact M.isUndir_not_isArc hu u v h'
    rw [arcCount_def, hset, Set.ncard_empty]
  · have hset : {e' | M.isArc e' v u} = ∅ := Set.eq_empty_of_forall_notMem fun e' h' ↦ by
      rcases huniq e' (M.isArc_isLink h').symm with rfl
      exact M.isUndir_not_isArc hu v u h'
    rw [arcCount_def, hset, Set.ncard_empty]
  · have hset : {e' | M.isUndir e' u v} = ∅ := Set.eq_empty_of_forall_notMem fun e' h' ↦ by
      have hl' := ((M.isUndir_iff e' u v).mp h').1
      rcases huniq e' hl' with rfl
      exact M.isUndir_not_isArc h' u v hf
    rw [undirEdgeCount_def, hset, Set.ncard_empty]
  · have hset : {e' | M.isArc e' u v} = {e} := by
      ext e'; exact ⟨fun h' ↦ huniq e' (M.isArc_isLink h'), fun h' ↦ h' ▸ hf⟩
    rw [arcCount_def, hset, Set.ncard_singleton]
  · have hset : {e' | M.isArc e' v u} = ∅ :=
      Set.eq_empty_of_forall_notMem fun e' h' ↦ M.no_digon hf h'
    rw [arcCount_def, hset, Set.ncard_empty]
  · have hset : {e' | M.isUndir e' u v} = ∅ := Set.eq_empty_of_forall_notMem fun e' h' ↦ by
      have hl' := ((M.isUndir_iff e' u v).mp h').1
      rcases huniq e' hl' with rfl
      exact M.isUndir_not_isArc h' v u hb
    rw [undirEdgeCount_def, hset, Set.ncard_empty]
  · have hset : {e' | M.isArc e' u v} = ∅ :=
      Set.eq_empty_of_forall_notMem fun e' h' ↦ M.no_digon h' hb
    rw [arcCount_def, hset, Set.ncard_empty]
  · have hset : {e' | M.isArc e' v u} = {e} := by
      ext e'; exact ⟨fun h' ↦ huniq e' (M.isArc_isLink h').symm, fun h' ↦ h' ▸ hb⟩
    rw [arcCount_def, hset, Set.ncard_singleton]

private theorem hermitianAdjMatrix_eq_edgeWeight_of_isSimple {M : MixedMultigraph α β}
    (hS : M.IsSimple) {e : β} {u v : α} (he : M.underlyingGraph.IsLink e u v) :
    M.hermitianAdjMatrix ⟨u, M.vertexSet_def.symm ▸ he.left_mem⟩
        ⟨v, M.vertexSet_def.symm ▸ he.right_mem⟩ = M.edgeWeight e u v := by
  have hc := simple_counts_eq_of_isLink hS he
  rcases M.isLink_trichotomy he with hu | hf | hb
  · obtain ⟨h1, h2, h3⟩ := hc.1 hu
    simp [hermitianAdjMatrix_apply, h1, h2, h3, M.edgeWeight_of_isUndir hu]
  · obtain ⟨h1, h2, h3⟩ := hc.2.1 hf
    simp [hermitianAdjMatrix_apply, h1, h2, h3, M.edgeWeight_of_isArc hf]
  · obtain ⟨h1, h2, h3⟩ := hc.2.2 hb
    simp [hermitianAdjMatrix_apply, h1, h2, h3, M.edgeWeight_of_isArc_rev hb]

/-- For simple mixed graphs, matrix-wise three-way switching and edge-wise three-way switching
are equivalent (the simple-graph case of Definition 3.1). -/
theorem IsSimple.areMatrixThreeWaySwitching_iff {M' M'' : MixedMultigraph α β}
    (hS : M'.IsSimple) : M'.AreMatrixThreeWaySwitching M'' ↔ M'.AreThreeWaySwitching M'' := by
  refine ⟨fun hmat ↦ ?_, AreThreeWaySwitching.areMatrixThreeWaySwitching⟩
  rcases (areMatrixThreeWaySwitching_def _ _).mp hmat with ⟨hg, f, hf⟩
  refine ⟨hg, f, fun e u v he ↦ ?_⟩
  have hS'' : M''.IsSimple := by simpa [isSimple_iff, ← hg] using hS
  have he'' : M''.underlyingGraph.IsLink e u v := hg ▸ he
  rw [← hermitianAdjMatrix_eq_edgeWeight_of_isSimple hS he,
    ← hermitianAdjMatrix_eq_edgeWeight_of_isSimple hS'' he'']
  exact hf ⟨u, M'.vertexSet_def.symm ▸ he.left_mem⟩ ⟨v, M'.vertexSet_def.symm ▸ he.right_mem⟩

/-- Proposition 3.2: Matrix-conjugation three-way switching preserves the
spectrum (finite-vertex case). -/
theorem AreMatrixThreeWaySwitching.areCospectral {M' M'' : MixedMultigraph α β}
    [Finite M'.vertexSet] [Finite M''.vertexSet]
    (h : M'.AreMatrixThreeWaySwitching M'') : M'.AreCospectral M'' := by
  classical
  let _instF' : Fintype M'.vertexSet := Fintype.ofFinite M'.vertexSet
  rcases (areMatrixThreeWaySwitching_iff_matrix_conj M' M'').mp h with ⟨hg, f, hconj⟩
  exact (areCospectral_iff_charpoly_eq M' M'').mpr
    (charpoly_eq_of_unitary_conj M' M'' (vertexEquivOfUnderlyingGraphEq hg)
      (M'.switchingDiag f) hconj).symm

/-- Proposition 3.2: Three-way switching on any finite-vertex mixed multigraph
produces a cospectral mixed multigraph. -/
theorem AreThreeWaySwitching.areCospectral {M' M'' : MixedMultigraph α β}
    [Finite M'.vertexSet] [Finite M''.vertexSet]
    (h : M'.AreThreeWaySwitching M'') : M'.AreCospectral M'' :=
  h.areMatrixThreeWaySwitching.areCospectral

/-- Telescoping walk-weight transformation under edge-wise three-way switching. -/
theorem walkWeight_mapLe_of_forall_edge {M' M'' : MixedMultigraph α β}
    (hg : M'.underlyingGraph = M''.underlyingGraph) (f : α → sixthRootsSubgroup)
    (hf : ∀ ⦃e : β⦄ ⦃u v : α⦄, M'.underlyingGraph.IsLink e u v →
      ((f u : ℂˣ) : ℂ)⁻¹ * M'.edgeWeight e u v * ((f v : ℂˣ) : ℂ) = M''.edgeWeight e u v)
    {u v : α} (p : M'.underlyingGraph.Walk u v) :
    ((f u : ℂˣ) : ℂ)⁻¹ * M'.walkWeight p * ((f v : ℂˣ) : ℂ) =
      M''.walkWeight (p.mapLe hg.le) := by
  induction p with
  | nil =>
    rw [Graph.Walk.mapLe_nil, walkWeight_nil, walkWeight_nil, mul_one,
      inv_mul_cancel₀ (sixthRootsSubgroup_coe_ne_zero _)]
  | @cons x y z e h p ih =>
    rw [Graph.Walk.mapLe_cons, walkWeight_cons, walkWeight_cons, ← hf h, ← ih]
    have hy : ((f y : ℂˣ) : ℂ) * ((f y : ℂˣ) : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ (sixthRootsSubgroup_coe_ne_zero _)
    calc
      ((f x : ℂˣ) : ℂ)⁻¹ * (M'.edgeWeight e x y * M'.walkWeight p) * ((f z : ℂˣ) : ℂ)
          = (((f x : ℂˣ) : ℂ)⁻¹ * M'.edgeWeight e x y) *
              (((f y : ℂˣ) : ℂ) * ((f y : ℂˣ) : ℂ)⁻¹) *
              (M'.walkWeight p * ((f z : ℂˣ) : ℂ)) := by rw [hy]; ring
      _ = (((f x : ℂˣ) : ℂ)⁻¹ * M'.edgeWeight e x y * ((f y : ℂˣ) : ℂ)) *
              (((f y : ℂˣ) : ℂ)⁻¹ * M'.walkWeight p * ((f z : ℂˣ) : ℂ)) := by ring

/-- Under edge-wise three-way switching, every closed walk (and in particular every mixed cycle)
retains the same weight. -/
theorem AreThreeWaySwitching.walkWeight_mapLe_eq {M' M'' : MixedMultigraph α β}
    (h : M'.AreThreeWaySwitching M'') {v : α} (c : M'.underlyingGraph.Walk v v) :
    M''.walkWeight (c.mapLe h.underlyingGraph_eq.le) = M'.walkWeight c := by
  rcases (areThreeWaySwitching_def _ _).mp h with ⟨hg, f, hf⟩
  rw [← walkWeight_mapLe_of_forall_edge hg f hf c]
  calc
    ((f v : ℂˣ) : ℂ)⁻¹ * M'.walkWeight c * ((f v : ℂˣ) : ℂ)
        = (((f v : ℂˣ) : ℂ) * ((f v : ℂˣ) : ℂ)⁻¹) * M'.walkWeight c := by ring
    _ = M'.walkWeight c := by rw [mul_inv_cancel₀ (sixthRootsSubgroup_coe_ne_zero _), one_mul]

end ThreeWaySwitching

end MixedMultigraph

end Papers.arxiv_2206_12777
