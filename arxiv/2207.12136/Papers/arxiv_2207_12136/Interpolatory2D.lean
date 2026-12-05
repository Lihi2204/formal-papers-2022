module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosa Donat, Sergio López Ureña, "A
   Multiresolution approach to solve large-scale optimization problems", arXiv:2207.12136,
   https://arxiv.org/abs/2207.12136. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12136.Interpolatory1D
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# 2D Tensor-Product Interpolatory Multiresolution Framework

Formalization of the 2D tensor-product interpolatory MRF (, lines 481–489, and
Section 4 , , ) from Donat and
López-Ureña, `arXiv:2207.12136`:
1. Discrete level-`k` spaces `Fin ((gridCount J₀ k + 1) * (gridCount J₀ k + 1)) → ℝ` canonically
   identified via `finProdFinEquiv` with `Fin (gridCount J₀ k + 1) × Fin (gridCount J₀ k + 1) → ℝ`
   (`interp2DToGrid`, norm-preserving in `ℓ_∞`).
2. Tensor-product decimation `interp2DDecim`, prediction `interp2DPred` (`interp1DPred` along axis 1
   then axis 2), complementary detail extraction `interp2DExtract`, and detail lifting
   `interp2DLiftDetail` across `(2i+1, 2j)`, `(2i, 2j+1)`, `(2i+1, 2j+1)`, bundled as `interp2DMRF`.
3. Tensor-product functoriality for `predIter` (`interp2DMRF_predIter_eq`), giving Property S with
   constants `(1, d₂ ^ 2)` from 1D Property S `(1, d₂)` (`interp2DMRF_hasPropertyS_of_1D`).
4. Bivariate polynomial exactness for `MvPolynomial (Fin 2) ℝ` of degree `≤ ord.deg` in each
   variable (`interp2DPred_eval_mvPoly`, `interp2D_detailMap_mvPoly_eq_zero`).
5. High-order `O(h_{k+1}^{n+1})` detail decay (`interp2D_detailMap_norm_le_of_contDiffOn`) and
   Section 4 `C^2` detail decay `O(h_{k+1}^2)` (`interp2D_detailMap_norm_le_of_contDiffOn_two`),
   proved under standard Lean axioms by slicing and reusing 1D estimates from `Interpolatory1D`.

## Source correspondence

`MRoptimization_final.tex`:
*  (lines 481–489),  (lines 1378–1418): `interp2DMRF`,
  `interp2DToGrid`, `interp2DMRF_predIter_eq`, `interp2DMRF_hasPropertyS_of_1D`,
  `interp2D_detailMap_norm_le_of_contDiffOn`.
* Section 4.2 (, , lines 1514–1525):
  `interp2D_detailMap_norm_le_of_contDiffOn_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_12136

open scoped BigOperators Polynomial

section IndexingAndEquiv

/-- Dimension `(J_k + 1) * (J_k + 1)` of the 2D tensor-product grid at resolution level `k`. -/
@[expose] def interp2DDim (J₀ k : ℕ) : ℕ :=
  (gridCount J₀ k + 1) * (gridCount J₀ k + 1)
/-- Definitional unfolding of `interp2DDim`. -/
theorem interp2DDim_def (J₀ : ℕ) :
    interp2DDim J₀ = fun k ↦ (gridCount J₀ k + 1) * (gridCount J₀ k + 1) := by rfl
/-- Evaluation of `interp2DDim`. -/
@[simp, grind =] theorem interp2DDim_apply (J₀ k : ℕ) :
    interp2DDim J₀ k = (gridCount J₀ k + 1) * (gridCount J₀ k + 1) := by rfl
/-- Expression of `interp2DDim` as `(gridCount J₀ k + 1) ^ 2`. -/
theorem interp2DDim_eq_sq (J₀ k : ℕ) : interp2DDim J₀ k = (gridCount J₀ k + 1) ^ 2 := by
  rw [interp2DDim_apply, sq]

/-- Detail dimension `N_{k+1} - N_k` of the 2D tensor-product MRF at level `k`. -/
@[expose] def interp2DDetailDim (J₀ k : ℕ) : ℕ :=
  (gridCount J₀ (k + 1) + 1) * (gridCount J₀ (k + 1) + 1) -
    (gridCount J₀ k + 1) * (gridCount J₀ k + 1)
/-- Definitional unfolding of `interp2DDetailDim`. -/
theorem interp2DDetailDim_def (J₀ : ℕ) :
    interp2DDetailDim J₀ = fun k ↦
      (gridCount J₀ (k + 1) + 1) * (gridCount J₀ (k + 1) + 1) -
        (gridCount J₀ k + 1) * (gridCount J₀ k + 1) := by rfl
/-- Explicit polynomial formula `detailDim k = 3 * J_k^2 + 2 * J_k`. -/
theorem interp2DDetailDim_eq (J₀ k : ℕ) :
    interp2DDetailDim J₀ k = 3 * (gridCount J₀ k) ^ 2 + 2 * gridCount J₀ k := by
  rw [interp2DDetailDim, gridCount_succ]
  have h : (2 * gridCount J₀ k + 1) * (2 * gridCount J₀ k + 1) =
      (gridCount J₀ k + 1) * (gridCount J₀ k + 1) +
        (3 * (gridCount J₀ k) ^ 2 + 2 * gridCount J₀ k) := by ring
  rw [h, Nat.add_sub_cancel_left]
/-- Strict dimension increase `dim k < dim (k + 1)` in 2D when `0 < J₀`. -/
theorem interp2D_dim_lt (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    interp2DDim J₀ k < interp2DDim J₀ (k + 1) := by
  have hk : 0 < gridCount J₀ k := gridCount_pos_of_pos (lt_of_lt_of_le ord.deg_pos hJ) k
  rw [interp2DDim_apply, interp2DDim_apply, gridCount_succ]; nlinarith
/-- Exact dimension split `dim (k + 1) = dim k + detailDim k` in 2D. -/
theorem interp2D_dim_succ_eq (J₀ k : ℕ) :
    interp2DDim J₀ (k + 1) = interp2DDim J₀ k + interp2DDetailDim J₀ k := by
  rw [interp2DDim_apply, interp2DDim_apply, interp2DDetailDim_eq, gridCount_succ]; ring

/-- Index type for the three complementary fine-but-not-coarse detail subsets at level `k`:
`inl (i, j) ↦ (2i + 1, 2j)`, `inr (inl (i, j)) ↦ (2i, 2j + 1)`,
`inr (inr (i, j)) ↦ (2i + 1, 2j + 1)`. -/
abbrev Interp2DDetailIdx (J : ℕ) : Type :=
  (Fin J × Fin (J + 1)) ⊕ (Fin (J + 1) × Fin J) ⊕ (Fin J × Fin J)

/-- Canonical `ContinuousLinearEquiv` reindexing `β → ℝ` to `α → ℝ` along `e : α ≃ β`. -/
noncomputable def reindexPiCLE {α β : Type*} (e : α ≃ β) :
    (β → ℝ) ≃L[ℝ] (α → ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi fun a ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (e a))
    (ContinuousLinearMap.pi fun b ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (e.symm b))
    (fun v ↦ by ext b; simp) (fun w ↦ by ext a; simp)
/-- Pointwise evaluation of `reindexPiCLE`. -/
@[simp, grind =] theorem reindexPiCLE_apply {α β : Type*} (e : α ≃ β)
    (v : β → ℝ) (a : α) : reindexPiCLE e v a = v (e a) := by rfl
/-- Pointwise evaluation of `(reindexPiCLE e).symm`. -/
@[simp, grind =] theorem reindexPiCLE_symm_apply {α β : Type*}
    (e : α ≃ β) (w : α → ℝ) (b : β) : (reindexPiCLE e).symm w b = w (e.symm b) := by rfl
/-- `reindexPiCLE e` preserves the `ℓ_∞` norm. -/
@[simp] theorem norm_reindexPiCLE {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (v : β → ℝ) : ‖reindexPiCLE e v‖ = ‖v‖ := by
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun a ↦ norm_le_pi_norm v (e a)) ?_
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun b ↦ by
    simpa [reindexPiCLE_apply] using norm_le_pi_norm (reindexPiCLE e v) (e.symm b)
/-- `(reindexPiCLE e).symm` preserves the `ℓ_∞` norm. -/
@[simp] theorem norm_reindexPiCLE_symm {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (w : α → ℝ) : ‖(reindexPiCLE e).symm w‖ = ‖w‖ := by
  simpa using (norm_reindexPiCLE e ((reindexPiCLE e).symm w)).symm

/-- Canonical `ContinuousLinearEquiv` between flat 2D vectors `Fin (interp2DDim J₀ k) → ℝ`
and 2D grid functions `Fin (gridCount J₀ k + 1) × Fin (gridCount J₀ k + 1) → ℝ`. -/
noncomputable def interp2DToGrid (J₀ k : ℕ) :
    (Fin (interp2DDim J₀ k) → ℝ) ≃L[ℝ]
      (Fin (gridCount J₀ k + 1) × Fin (gridCount J₀ k + 1) → ℝ) :=
  reindexPiCLE (finProdFinEquiv (m := gridCount J₀ k + 1) (n := gridCount J₀ k + 1))
/-- Definitional unfolding of `interp2DToGrid`. -/
theorem interp2DToGrid_def (J₀ k : ℕ) : interp2DToGrid J₀ k =
    reindexPiCLE (finProdFinEquiv (m := gridCount J₀ k + 1) (n := gridCount J₀ k + 1)) := by rfl
/-- Pointwise evaluation of `interp2DToGrid`. -/
@[simp, grind =] theorem interp2DToGrid_apply (J₀ k : ℕ) (v : Fin (interp2DDim J₀ k) → ℝ)
    (p : Fin (gridCount J₀ k + 1) × Fin (gridCount J₀ k + 1)) :
    interp2DToGrid J₀ k v p = v (finProdFinEquiv p) := by rfl
/-- Pointwise evaluation of `(interp2DToGrid J₀ k).symm`. -/
@[simp, grind =] theorem interp2DToGrid_symm_apply (J₀ k : ℕ)
    (G : Fin (gridCount J₀ k + 1) × Fin (gridCount J₀ k + 1) → ℝ) (r : Fin (interp2DDim J₀ k)) :
    (interp2DToGrid J₀ k).symm G r = G (finProdFinEquiv.symm r) := by rfl
/-- `interp2DToGrid` preserves the `ℓ_∞` norm: `‖toGrid v‖ = ‖v‖`. -/
@[simp] theorem norm_interp2DToGrid (J₀ k : ℕ) (v : Fin (interp2DDim J₀ k) → ℝ) :
    ‖interp2DToGrid J₀ k v‖ = ‖v‖ := norm_reindexPiCLE _ v
/-- `(interp2DToGrid J₀ k).symm` preserves the `ℓ_∞` norm. -/
@[simp] theorem norm_interp2DToGrid_symm (J₀ k : ℕ)
    (G : Fin (gridCount J₀ k + 1) × Fin (gridCount J₀ k + 1) → ℝ) :
    ‖(interp2DToGrid J₀ k).symm G‖ = ‖G‖ := norm_reindexPiCLE_symm _ G

/-- Explicit equivalence between the 3 complementary detail index subsets and
`Fin (interp2DDetailDim J₀ k)`. -/
def interp2DDetailIdxEquiv (J₀ k : ℕ) :
    Interp2DDetailIdx (gridCount J₀ k) ≃ Fin (interp2DDetailDim J₀ k) :=
  let J := gridCount J₀ k
  let e₁ : (Fin (J + 1) × Fin J) ⊕ (Fin J × Fin J) ≃ Fin ((J + 1) * J + J * J) :=
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  let e₂ : Interp2DDetailIdx J ≃ Fin (J * (J + 1) + ((J + 1) * J + J * J)) :=
    (Equiv.sumCongr finProdFinEquiv e₁).trans finSumFinEquiv
  e₂.trans (finCongr (by rw [interp2DDetailDim_eq]; ring))

/-- Canonical `ContinuousLinearEquiv` between `Fin (interp2DDetailDim J₀ k) → ℝ` and
`Interp2DDetailIdx (gridCount J₀ k) → ℝ`. -/
noncomputable def interp2DDetailCLE (J₀ k : ℕ) :
    (Fin (interp2DDetailDim J₀ k) → ℝ) ≃L[ℝ] (Interp2DDetailIdx (gridCount J₀ k) → ℝ) :=
  reindexPiCLE (interp2DDetailIdxEquiv J₀ k)
/-- Pointwise evaluation of `interp2DDetailCLE`. -/
@[simp, grind =] theorem interp2DDetailCLE_apply (J₀ k : ℕ)
    (d : Fin (interp2DDetailDim J₀ k) → ℝ) (idx : Interp2DDetailIdx (gridCount J₀ k)) :
    interp2DDetailCLE J₀ k d idx = d (interp2DDetailIdxEquiv J₀ k idx) := by rfl
/-- Pointwise evaluation of `(interp2DDetailCLE J₀ k).symm`. -/
@[simp, grind =] theorem interp2DDetailCLE_symm_apply (J₀ k : ℕ)
    (d : Interp2DDetailIdx (gridCount J₀ k) → ℝ) (r : Fin (interp2DDetailDim J₀ k)) :
    (interp2DDetailCLE J₀ k).symm d r = d ((interp2DDetailIdxEquiv J₀ k).symm r) := by rfl
/-- `interp2DDetailCLE` preserves the `ℓ_∞` norm. -/
@[simp] theorem norm_interp2DDetailCLE (J₀ k : ℕ) (d : Fin (interp2DDetailDim J₀ k) → ℝ) :
    ‖interp2DDetailCLE J₀ k d‖ = ‖d‖ := norm_reindexPiCLE _ d
/-- `(interp2DDetailCLE J₀ k).symm` preserves the `ℓ_∞` norm. -/
@[simp] theorem norm_interp2DDetailCLE_symm (J₀ k : ℕ)
    (d : Interp2DDetailIdx (gridCount J₀ k) → ℝ) :
    ‖(interp2DDetailCLE J₀ k).symm d‖ = ‖d‖ := norm_reindexPiCLE_symm _ d

/-- Embedding of `Interp2DDetailIdx (gridCount J₀ k)` into the `(k + 1)`-level fine grid:
`(2i + 1, 2j)`, `(2i, 2j + 1)`, and `(2i + 1, 2j + 1)`. -/
def interp2DDetailToFine (J₀ k : ℕ) :
    Interp2DDetailIdx (gridCount J₀ k) →
      Fin (gridCount J₀ (k + 1) + 1) × Fin (gridCount J₀ (k + 1) + 1)
  | Sum.inl (i, j) =>
      (⟨2 * i.1 + 1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩,
       ⟨2 * j.1, by have := j.isLt; have := gridCount_succ J₀ k; omega⟩)
  | Sum.inr (Sum.inl (i, j)) =>
      (⟨2 * i.1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩,
       ⟨2 * j.1 + 1, by have := j.isLt; have := gridCount_succ J₀ k; omega⟩)
  | Sum.inr (Sum.inr (i, j)) =>
      (⟨2 * i.1 + 1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩,
       ⟨2 * j.1 + 1, by have := j.isLt; have := gridCount_succ J₀ k; omega⟩)
/-- Evaluation of `interp2DDetailToFine` on `Sum.inl`. -/
@[simp] theorem interp2DDetailToFine_inl (J₀ k : ℕ)
    (i : Fin (gridCount J₀ k)) (j : Fin (gridCount J₀ k + 1)) :
    interp2DDetailToFine J₀ k (Sum.inl (i, j)) =
      (⟨2 * i.1 + 1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩,
       ⟨2 * j.1, by have := j.isLt; have := gridCount_succ J₀ k; omega⟩) := by rfl
/-- Evaluation of `interp2DDetailToFine` on `Sum.inr (Sum.inl _)`. -/
@[simp] theorem interp2DDetailToFine_inr_inl (J₀ k : ℕ)
    (i : Fin (gridCount J₀ k + 1)) (j : Fin (gridCount J₀ k)) :
    interp2DDetailToFine J₀ k (Sum.inr (Sum.inl (i, j))) =
      (⟨2 * i.1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩,
       ⟨2 * j.1 + 1, by have := j.isLt; have := gridCount_succ J₀ k; omega⟩) := by rfl
/-- Evaluation of `interp2DDetailToFine` on `Sum.inr (Sum.inr _)`. -/
@[simp] theorem interp2DDetailToFine_inr_inr (J₀ k : ℕ) (i j : Fin (gridCount J₀ k)) :
    interp2DDetailToFine J₀ k (Sum.inr (Sum.inr (i, j))) =
      (⟨2 * i.1 + 1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩,
       ⟨2 * j.1 + 1, by have := j.isLt; have := gridCount_succ J₀ k; omega⟩) := by rfl

/-- Partial inverse sending fine grid points to `none` on `(2i, 2j)` and `some idx` otherwise. -/
def interp2DFineToDetail (J₀ k : ℕ)
    (p : Fin (gridCount J₀ (k + 1) + 1) × Fin (gridCount J₀ (k + 1) + 1)) :
    Option (Interp2DDetailIdx (gridCount J₀ k)) :=
  have := p.1.isLt; have := p.2.isLt; have := gridCount_succ J₀ k
  if _ : p.1.1 % 2 = 0 then
    if _ : p.2.1 % 2 = 0 then none
    else some (Sum.inr (Sum.inl (⟨p.1.1 / 2, by omega⟩, ⟨p.2.1 / 2, by omega⟩)))
  else
    if _ : p.2.1 % 2 = 0 then some (Sum.inl (⟨p.1.1 / 2, by omega⟩, ⟨p.2.1 / 2, by omega⟩))
    else some (Sum.inr (Sum.inr (⟨p.1.1 / 2, by omega⟩, ⟨p.2.1 / 2, by omega⟩)))

@[simp] theorem interp2DFineToDetail_even (J₀ k : ℕ) (i j : Fin (gridCount J₀ k + 1)) :
    interp2DFineToDetail J₀ k
      (⟨2 * i.1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩,
       ⟨2 * j.1, by have := j.isLt; have := gridCount_succ J₀ k; omega⟩) = none := by
  simp [interp2DFineToDetail, show (2 * i.1) % 2 = 0 from by omega,
    show (2 * j.1) % 2 = 0 from by omega]

@[simp] theorem interp2DFineToDetail_toFine (J₀ k : ℕ)
    (idx : Interp2DDetailIdx (gridCount J₀ k)) :
    interp2DFineToDetail J₀ k (interp2DDetailToFine J₀ k idx) = some idx := by
  rcases idx with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩) <;>
    simp only [interp2DDetailToFine_inl, interp2DDetailToFine_inr_inl, interp2DDetailToFine_inr_inr,
      interp2DFineToDetail] <;> split_ifs <;> try omega
  · exact congrArg (some ∘ Sum.inl)
      (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  · exact congrArg (some ∘ Sum.inr ∘ Sum.inl)
      (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  · exact congrArg (some ∘ Sum.inr ∘ Sum.inr)
      (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))

end IndexingAndEquiv

section TensorOperators

/-- Tensor-product action `T ⊗ I_n` applying a 1D continuous linear operator `T` along axis 1. -/
noncomputable def tensorAxis1 {m₁ m₂ : ℕ} (T : (Fin m₁ → ℝ) →L[ℝ] (Fin m₂ → ℝ)) (n : ℕ) :
    (Fin m₁ × Fin n → ℝ) →L[ℝ] (Fin m₂ × Fin n → ℝ) :=
  ContinuousLinearMap.pi fun p ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m₂) (φ := fun _ ↦ ℝ) p.1).comp
      (T.comp (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin m₁ × Fin n) (φ := fun _ ↦ ℝ) (i, p.2)))
/-- Definitional unfolding of `tensorAxis1`. -/
theorem tensorAxis1_def {m₁ m₂ : ℕ} (T : (Fin m₁ → ℝ) →L[ℝ] (Fin m₂ → ℝ)) (n : ℕ) :
    tensorAxis1 T n = ContinuousLinearMap.pi fun p ↦
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m₂) (φ := fun _ ↦ ℝ) p.1).comp
        (T.comp (ContinuousLinearMap.pi fun i ↦
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin m₁ × Fin n) (φ := fun _ ↦ ℝ)
            (i, p.2))) := by rfl
/-- Pointwise evaluation of `tensorAxis1`:
`(tensorAxis1 T n G) (i, j) = T (fun i' ↦ G (i', j)) i`. -/
@[simp, grind =] theorem tensorAxis1_apply {m₁ m₂ : ℕ} (T : (Fin m₁ → ℝ) →L[ℝ] (Fin m₂ → ℝ))
    (n : ℕ) (G : Fin m₁ × Fin n → ℝ) (i : Fin m₂) (j : Fin n) :
    tensorAxis1 T n G (i, j) = T (fun i' ↦ G (i', j)) i := by rfl

/-- Tensor-product action `I_m ⊗ S` applying a 1D continuous linear operator `S` along axis 2. -/
noncomputable def tensorAxis2 (m : ℕ) {n₁ n₂ : ℕ} (S : (Fin n₁ → ℝ) →L[ℝ] (Fin n₂ → ℝ)) :
    (Fin m × Fin n₁ → ℝ) →L[ℝ] (Fin m × Fin n₂ → ℝ) :=
  ContinuousLinearMap.pi fun p ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n₂) (φ := fun _ ↦ ℝ) p.2).comp
      (S.comp (ContinuousLinearMap.pi fun j ↦
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin m × Fin n₁) (φ := fun _ ↦ ℝ) (p.1, j)))
/-- Definitional unfolding of `tensorAxis2`. -/
theorem tensorAxis2_def (m : ℕ) {n₁ n₂ : ℕ} (S : (Fin n₁ → ℝ) →L[ℝ] (Fin n₂ → ℝ)) :
    tensorAxis2 m S = ContinuousLinearMap.pi fun p ↦
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n₂) (φ := fun _ ↦ ℝ) p.2).comp
        (S.comp (ContinuousLinearMap.pi fun j ↦
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin m × Fin n₁) (φ := fun _ ↦ ℝ)
            (p.1, j))) := by rfl
/-- Pointwise evaluation of `tensorAxis2`:
`(tensorAxis2 m S G) (i, j) = S (fun j' ↦ G (i, j')) j`. -/
@[simp, grind =] theorem tensorAxis2_apply (m : ℕ) {n₁ n₂ : ℕ}
    (S : (Fin n₁ → ℝ) →L[ℝ] (Fin n₂ → ℝ)) (G : Fin m × Fin n₁ → ℝ) (i : Fin m) (j : Fin n₂) :
    tensorAxis2 m S G (i, j) = S (fun j' ↦ G (i, j')) j := by rfl

/-- Identity functoriality for `tensorAxis1`. -/
@[simp] theorem tensorAxis1_id (m n : ℕ) :
    tensorAxis1 (ContinuousLinearMap.id ℝ (Fin m → ℝ)) n = ContinuousLinearMap.id ℝ _ := by
  ext G p; rfl
/-- Identity functoriality for `tensorAxis2`. -/
@[simp] theorem tensorAxis2_id (m n : ℕ) :
    tensorAxis2 m (ContinuousLinearMap.id ℝ (Fin n → ℝ)) = ContinuousLinearMap.id ℝ _ := by
  ext G p; rfl
/-- Composition functoriality for `tensorAxis1`. -/
theorem tensorAxis1_comp {m₁ m₂ m₃ : ℕ} (T₂ : (Fin m₂ → ℝ) →L[ℝ] (Fin m₃ → ℝ))
    (T₁ : (Fin m₁ → ℝ) →L[ℝ] (Fin m₂ → ℝ)) (n : ℕ) :
    tensorAxis1 (T₂.comp T₁) n = (tensorAxis1 T₂ n).comp (tensorAxis1 T₁ n) := by
  ext G ⟨i, j⟩; rfl
/-- Composition functoriality for `tensorAxis2`. -/
theorem tensorAxis2_comp (m : ℕ) {n₁ n₂ n₃ : ℕ} (S₂ : (Fin n₂ → ℝ) →L[ℝ] (Fin n₃ → ℝ))
    (S₁ : (Fin n₁ → ℝ) →L[ℝ] (Fin n₂ → ℝ)) :
    tensorAxis2 m (S₂.comp S₁) = (tensorAxis2 m S₂).comp (tensorAxis2 m S₁) := by
  ext G ⟨i, j⟩; rfl

/-- Axis-1 and axis-2 tensor actions commute: `(T ⊗ I) ∘ (I ⊗ S) = (I ⊗ S) ∘ (T ⊗ I)`. -/
theorem tensorAxis1_tensorAxis2_comm {m₁ m₂ n₁ n₂ : ℕ}
    (T : (Fin m₁ → ℝ) →L[ℝ] (Fin m₂ → ℝ)) (S : (Fin n₁ → ℝ) →L[ℝ] (Fin n₂ → ℝ)) :
    (tensorAxis1 T n₂).comp (tensorAxis2 m₁ S) =
      (tensorAxis2 m₂ S).comp (tensorAxis1 T n₁) := by
  ext G ⟨i, j⟩
  simp only [ContinuousLinearMap.comp_apply, tensorAxis1_apply, tensorAxis2_apply]
  let e (r : Fin m₁) : Fin m₁ → ℝ := fun i' ↦ if i' = r then 1 else 0
  have hcol : ∀ j' : Fin n₁, (fun i' ↦ G (i', j')) = ∑ r : Fin m₁, G (r, j') • e r := fun j' ↦ by
    ext i'; simp [e]
  have hT_col : ∀ j' : Fin n₁, T (fun i' ↦ G (i', j')) i =
      ∑ r : Fin m₁, G (r, j') * T (e r) i := fun j' ↦ by
    rw [hcol j', map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [smul_eq_mul]
  have hS_sum : S (fun j' ↦ T (fun i' ↦ G (i', j')) i) j =
      ∑ r : Fin m₁, T (e r) i * S (fun j' ↦ G (r, j')) j := by
    have hfn : (fun j' ↦ T (fun i' ↦ G (i', j')) i) =
        ∑ r : Fin m₁, T (e r) i • (fun j' ↦ G (r, j')) := by
      ext j'; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hT_col j']
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hfn, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [smul_eq_mul]
  have hrow : (fun r ↦ S (fun j' ↦ G (r, j')) j) =
      ∑ r : Fin m₁, S (fun j' ↦ G (r, j')) j • e r := by ext r'; simp [e]
  rw [hS_sum, hrow, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [smul_eq_mul, mul_comm]

/-- `ℓ_∞` norm bound for `tensorAxis1 T n` from a uniform `ℓ_∞` bound on `T`. -/
theorem norm_tensorAxis1_le {m₁ m₂ : ℕ} (T : (Fin m₁ → ℝ) →L[ℝ] (Fin m₂ → ℝ)) (n : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (hT : ∀ v : Fin m₁ → ℝ, ‖T v‖ ≤ C * ‖v‖)
    (G : Fin m₁ × Fin n → ℝ) : ‖tensorAxis1 T n G‖ ≤ C * ‖G‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg G))).mpr fun ⟨i, j⟩ ↦ ?_
  rw [tensorAxis1_apply]
  refine ((norm_le_pi_norm (T fun i' ↦ G (i', j)) i).trans (hT _)).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg (norm_nonneg G)).mpr fun i' ↦ norm_le_pi_norm G (i', j)) hC

/-- `ℓ_∞` norm bound for `tensorAxis2 m S` from a uniform `ℓ_∞` bound on `S`. -/
theorem norm_tensorAxis2_le (m : ℕ) {n₁ n₂ : ℕ} (S : (Fin n₁ → ℝ) →L[ℝ] (Fin n₂ → ℝ))
    {C : ℝ} (hC : 0 ≤ C) (hS : ∀ w : Fin n₁ → ℝ, ‖S w‖ ≤ C * ‖w‖)
    (G : Fin m × Fin n₁ → ℝ) : ‖tensorAxis2 m S G‖ ≤ C * ‖G‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg G))).mpr fun ⟨i, j⟩ ↦ ?_
  rw [tensorAxis2_apply]
  refine ((norm_le_pi_norm (S fun j' ↦ G (i, j')) j).trans (hS _)).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg (norm_nonneg G)).mpr fun j' ↦ norm_le_pi_norm G (i, j')) hC

end TensorOperators

section TwoDMRFOperators

/-- Grid-level 2D decimation operator `(D_{k+1}^k G)_{i,j} = G_{2i, 2j}`. -/
noncomputable def interp2DDecimGrid (J₀ k : ℕ) :
    (Fin (gridCount J₀ (k + 1) + 1) × Fin (gridCount J₀ (k + 1) + 1) → ℝ) →L[ℝ]
      (Fin (gridCount J₀ k + 1) × Fin (gridCount J₀ k + 1) → ℝ) :=
  (tensorAxis2 (gridCount J₀ k + 1) (interp1DDecim J₀ k)).comp
    (tensorAxis1 (interp1DDecim J₀ k) (gridCount J₀ (k + 1) + 1))
/-- Definitional unfolding of `interp2DDecimGrid`. -/
theorem interp2DDecimGrid_def (J₀ k : ℕ) : interp2DDecimGrid J₀ k =
    (tensorAxis2 (gridCount J₀ k + 1) (interp1DDecim J₀ k)).comp
      (tensorAxis1 (interp1DDecim J₀ k) (gridCount J₀ (k + 1) + 1)) := by rfl
/-- Pointwise evaluation of `interp2DDecimGrid`. -/
@[simp, grind =] theorem interp2DDecimGrid_apply (J₀ k : ℕ)
    (G : Fin (gridCount J₀ (k + 1) + 1) × Fin (gridCount J₀ (k + 1) + 1) → ℝ)
    (i j : Fin (gridCount J₀ k + 1)) :
    interp2DDecimGrid J₀ k G (i, j) =
      G (⟨2 * i.1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩,
         ⟨2 * j.1, by have := j.isLt; have := gridCount_succ J₀ k; omega⟩) := by
  simp [interp2DDecimGrid_def]

/-- Grid-level 2D tensor-product prediction operator `(I ⊗ P_y) ∘ (P_x ⊗ I)`. -/
noncomputable def interp2DPredGrid (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (Fin (gridCount J₀ k + 1) × Fin (gridCount J₀ k + 1) → ℝ) →L[ℝ]
      (Fin (gridCount J₀ (k + 1) + 1) × Fin (gridCount J₀ (k + 1) + 1) → ℝ) :=
  (tensorAxis2 (gridCount J₀ (k + 1) + 1) (interp1DPred ord J₀ hJ k)).comp
    (tensorAxis1 (interp1DPred ord J₀ hJ k) (gridCount J₀ k + 1))
/-- Definitional unfolding of `interp2DPredGrid`. -/
theorem interp2DPredGrid_def (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    interp2DPredGrid ord J₀ hJ k =
      (tensorAxis2 (gridCount J₀ (k + 1) + 1) (interp1DPred ord J₀ hJ k)).comp
        (tensorAxis1 (interp1DPred ord J₀ hJ k) (gridCount J₀ k + 1)) := by rfl
/-- Even-even interpolation property `(interp2DPredGrid G) (2i, 2j) = G (i, j)`. -/
@[simp] theorem interp2DPredGrid_even (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (G : Fin (gridCount J₀ k + 1) × Fin (gridCount J₀ k + 1) → ℝ)
    (i j : Fin (gridCount J₀ k + 1)) :
    interp2DPredGrid ord J₀ hJ k G
        (⟨2 * i.1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩,
         ⟨2 * j.1, by have := j.isLt; have := gridCount_succ J₀ k; omega⟩) = G (i, j) := by
  simp [interp2DPredGrid_def]

/-- Grid-level 2D detail extraction on the three complementary fine-but-not-coarse subsets. -/
noncomputable def interp2DExtractGrid (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (Fin (gridCount J₀ (k + 1) + 1) × Fin (gridCount J₀ (k + 1) + 1) → ℝ) →L[ℝ]
      (Interp2DDetailIdx (gridCount J₀ k) → ℝ) :=
  ContinuousLinearMap.pi fun idx ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (interp2DDetailToFine J₀ k idx)).comp
      (ContinuousLinearMap.id ℝ _ - (interp2DPredGrid ord J₀ hJ k).comp (interp2DDecimGrid J₀ k))
/-- Definitional unfolding of `interp2DExtractGrid`. -/
theorem interp2DExtractGrid_def (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    interp2DExtractGrid ord J₀ hJ k = ContinuousLinearMap.pi fun idx ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (interp2DDetailToFine J₀ k idx)).comp
        (ContinuousLinearMap.id ℝ _ -
          (interp2DPredGrid ord J₀ hJ k).comp (interp2DDecimGrid J₀ k)) := by rfl
/-- Pointwise evaluation of `interp2DExtractGrid`. -/
@[simp, grind =] theorem interp2DExtractGrid_apply (ord : InterpOrder) (J₀ : ℕ)
    (hJ : ord.deg ≤ J₀) (k : ℕ)
    (G : Fin (gridCount J₀ (k + 1) + 1) × Fin (gridCount J₀ (k + 1) + 1) → ℝ)
    (idx : Interp2DDetailIdx (gridCount J₀ k)) :
    interp2DExtractGrid ord J₀ hJ k G idx =
      G (interp2DDetailToFine J₀ k idx) -
        interp2DPredGrid ord J₀ hJ k (interp2DDecimGrid J₀ k G)
          (interp2DDetailToFine J₀ k idx) := by rfl

/-- Grid-level 2D detail lifting placing `0` on `(2i, 2j)` and detail values on the three
complementary fine subsets. -/
noncomputable def interp2DLiftDetailGrid (J₀ k : ℕ) :
    (Interp2DDetailIdx (gridCount J₀ k) → ℝ) →L[ℝ]
      (Fin (gridCount J₀ (k + 1) + 1) × Fin (gridCount J₀ (k + 1) + 1) → ℝ) :=
  ContinuousLinearMap.pi fun p ↦ match interp2DFineToDetail J₀ k p with
    | none => 0
    | some idx => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) idx
/-- Definitional unfolding of `interp2DLiftDetailGrid`. -/
theorem interp2DLiftDetailGrid_def (J₀ k : ℕ) :
    interp2DLiftDetailGrid J₀ k = ContinuousLinearMap.pi fun p ↦
      match interp2DFineToDetail J₀ k p with
      | none => 0
      | some idx => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) idx := by rfl
/-- Detail lifting vanishes on coarse nodes `(2i, 2j)`. -/
@[simp] theorem interp2DLiftDetailGrid_even (J₀ k : ℕ)
    (d : Interp2DDetailIdx (gridCount J₀ k) → ℝ) (i j : Fin (gridCount J₀ k + 1)) :
    interp2DLiftDetailGrid J₀ k d
        (⟨2 * i.1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩,
         ⟨2 * j.1, by have := j.isLt; have := gridCount_succ J₀ k; omega⟩) = 0 := by
  rw [interp2DLiftDetailGrid_def, ContinuousLinearMap.pi_apply, interp2DFineToDetail_even]; rfl
/-- Detail lifting recovers `d idx` at `interp2DDetailToFine J₀ k idx`. -/
@[simp] theorem interp2DLiftDetailGrid_toFine (J₀ k : ℕ)
    (d : Interp2DDetailIdx (gridCount J₀ k) → ℝ) (idx : Interp2DDetailIdx (gridCount J₀ k)) :
    interp2DLiftDetailGrid J₀ k d (interp2DDetailToFine J₀ k idx) = d idx := by
  rw [interp2DLiftDetailGrid_def, ContinuousLinearMap.pi_apply, interp2DFineToDetail_toFine]; rfl

private theorem interp2DGrid_decim_pred (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (G : Fin (gridCount J₀ k + 1) × Fin (gridCount J₀ k + 1) → ℝ) :
    interp2DDecimGrid J₀ k (interp2DPredGrid ord J₀ hJ k G) = G := by
  ext ⟨i, j⟩; simp
private theorem interp2DGrid_decim_liftDetail (J₀ k : ℕ)
    (d : Interp2DDetailIdx (gridCount J₀ k) → ℝ) :
    interp2DDecimGrid J₀ k (interp2DLiftDetailGrid J₀ k d) = 0 := by
  ext ⟨i, j⟩; simp
private theorem interp2DGrid_extract_pred (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (G : Fin (gridCount J₀ k + 1) × Fin (gridCount J₀ k + 1) → ℝ) :
    interp2DExtractGrid ord J₀ hJ k (interp2DPredGrid ord J₀ hJ k G) = 0 := by
  ext idx; simp [interp2DGrid_decim_pred]
private theorem interp2DGrid_extract_liftDetail (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) (d : Interp2DDetailIdx (gridCount J₀ k) → ℝ) :
    interp2DExtractGrid ord J₀ hJ k (interp2DLiftDetailGrid J₀ k d) = d := by
  ext idx; simp [interp2DGrid_decim_liftDetail]
private theorem interp2DGrid_reconstruct (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (G : Fin (gridCount J₀ (k + 1) + 1) × Fin (gridCount J₀ (k + 1) + 1) → ℝ) :
    interp2DPredGrid ord J₀ hJ k (interp2DDecimGrid J₀ k G) +
      interp2DLiftDetailGrid J₀ k (interp2DExtractGrid ord J₀ hJ k G) = G := by
  ext ⟨a, b⟩
  simp only [Pi.add_apply]
  have ha_lt := a.isLt; have hb_lt := b.isLt; have hgc := gridCount_succ J₀ k
  by_cases ha : a.1 % 2 = 0 <;> by_cases hb : b.1 % 2 = 0
  · let i : Fin (gridCount J₀ k + 1) := ⟨a.1 / 2, by omega⟩
    let j : Fin (gridCount J₀ k + 1) := ⟨b.1 / 2, by omega⟩
    have hp : (a, b) = (⟨2 * i.1, by have := i.isLt; omega⟩,
        ⟨2 * j.1, by have := j.isLt; omega⟩) :=
      Prod.ext (Fin.ext (by simp [i]; omega)) (Fin.ext (by simp [j]; omega))
    rw [hp, interp2DPredGrid_even, interp2DLiftDetailGrid_even, add_zero, interp2DDecimGrid_apply]
  · let idx : Interp2DDetailIdx (gridCount J₀ k) :=
      Sum.inr (Sum.inl (⟨a.1 / 2, by omega⟩, ⟨b.1 / 2, by omega⟩))
    have hp : (a, b) = interp2DDetailToFine J₀ k idx :=
      Prod.ext (Fin.ext (by simp [idx]; omega)) (Fin.ext (by simp [idx]; omega))
    rw [hp, interp2DLiftDetailGrid_toFine, interp2DExtractGrid_apply]; ring
  · let idx : Interp2DDetailIdx (gridCount J₀ k) :=
      Sum.inl (⟨a.1 / 2, by omega⟩, ⟨b.1 / 2, by omega⟩)
    have hp : (a, b) = interp2DDetailToFine J₀ k idx :=
      Prod.ext (Fin.ext (by simp [idx]; omega)) (Fin.ext (by simp [idx]; omega))
    rw [hp, interp2DLiftDetailGrid_toFine, interp2DExtractGrid_apply]; ring
  · let idx : Interp2DDetailIdx (gridCount J₀ k) :=
      Sum.inr (Sum.inr (⟨a.1 / 2, by omega⟩, ⟨b.1 / 2, by omega⟩))
    have hp : (a, b) = interp2DDetailToFine J₀ k idx :=
      Prod.ext (Fin.ext (by simp [idx]; omega)) (Fin.ext (by simp [idx]; omega))
    rw [hp, interp2DLiftDetailGrid_toFine, interp2DExtractGrid_apply]; ring

/-- 2D interpolatory decimation operator `D_{k+1}^k : ℝ^{N_{k+1}} →L[ℝ] ℝ^{N_k}`. -/
noncomputable def interp2DDecim (J₀ k : ℕ) :
    (Fin (interp2DDim J₀ (k + 1)) → ℝ) →L[ℝ] (Fin (interp2DDim J₀ k) → ℝ) :=
  ((interp2DToGrid J₀ k).symm.toContinuousLinearMap).comp
    ((interp2DDecimGrid J₀ k).comp (interp2DToGrid J₀ (k + 1)).toContinuousLinearMap)
/-- Definitional unfolding of `interp2DDecim`. -/
theorem interp2DDecim_def (J₀ k : ℕ) :
    interp2DDecim J₀ k = ((interp2DToGrid J₀ k).symm.toContinuousLinearMap).comp
      ((interp2DDecimGrid J₀ k).comp (interp2DToGrid J₀ (k + 1)).toContinuousLinearMap) := by rfl
/-- Grid evaluation of `interp2DDecim`. -/
@[simp, grind =] theorem interp2DToGrid_interp2DDecim (J₀ k : ℕ)
    (z : Fin (interp2DDim J₀ (k + 1)) → ℝ) :
    interp2DToGrid J₀ k (interp2DDecim J₀ k z) =
      interp2DDecimGrid J₀ k (interp2DToGrid J₀ (k + 1) z) := by
  rw [interp2DDecim_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact (interp2DToGrid J₀ k).apply_symm_apply _

/-- 2D tensor-product interpolatory prediction operator `P_k^{k+1} : ℝ^{N_k} →L[ℝ] ℝ^{N_{k+1}}`. -/
noncomputable def interp2DPred (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (Fin (interp2DDim J₀ k) → ℝ) →L[ℝ] (Fin (interp2DDim J₀ (k + 1)) → ℝ) :=
  ((interp2DToGrid J₀ (k + 1)).symm.toContinuousLinearMap).comp
    ((interp2DPredGrid ord J₀ hJ k).comp (interp2DToGrid J₀ k).toContinuousLinearMap)
/-- Definitional unfolding of `interp2DPred`. -/
theorem interp2DPred_def (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    interp2DPred ord J₀ hJ k = ((interp2DToGrid J₀ (k + 1)).symm.toContinuousLinearMap).comp
      ((interp2DPredGrid ord J₀ hJ k).comp (interp2DToGrid J₀ k).toContinuousLinearMap) := by
  rfl
/-- Grid evaluation of `interp2DPred`. -/
@[simp, grind =] theorem interp2DToGrid_interp2DPred (ord : InterpOrder) (J₀ : ℕ)
    (hJ : ord.deg ≤ J₀) (k : ℕ) (z : Fin (interp2DDim J₀ k) → ℝ) :
    interp2DToGrid J₀ (k + 1) (interp2DPred ord J₀ hJ k z) =
      interp2DPredGrid ord J₀ hJ k (interp2DToGrid J₀ k z) := by
  rw [interp2DPred_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact (interp2DToGrid J₀ (k + 1)).apply_symm_apply _

/-- 2D detail-extraction operator `G_{k+1}^k : ℝ^{N_{k+1}} →L[ℝ] ℝ^{detailDim k}`. -/
noncomputable def interp2DExtract (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (Fin (interp2DDim J₀ (k + 1)) → ℝ) →L[ℝ] (Fin (interp2DDetailDim J₀ k) → ℝ) :=
  ((interp2DDetailCLE J₀ k).symm.toContinuousLinearMap).comp
    ((interp2DExtractGrid ord J₀ hJ k).comp (interp2DToGrid J₀ (k + 1)).toContinuousLinearMap)
/-- Definitional unfolding of `interp2DExtract`. -/
theorem interp2DExtract_def (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    interp2DExtract ord J₀ hJ k = ((interp2DDetailCLE J₀ k).symm.toContinuousLinearMap).comp
      ((interp2DExtractGrid ord J₀ hJ k).comp (interp2DToGrid J₀ (k + 1)).toContinuousLinearMap) :=
  by rfl
/-- Detail-index evaluation of `interp2DExtract`. -/
@[simp, grind =] theorem interp2DDetailCLE_interp2DExtract (ord : InterpOrder) (J₀ : ℕ)
    (hJ : ord.deg ≤ J₀) (k : ℕ) (z : Fin (interp2DDim J₀ (k + 1)) → ℝ) :
    interp2DDetailCLE J₀ k (interp2DExtract ord J₀ hJ k z) =
      interp2DExtractGrid ord J₀ hJ k (interp2DToGrid J₀ (k + 1) z) := by
  rw [interp2DExtract_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact (interp2DDetailCLE J₀ k).apply_symm_apply _

/-- 2D detail-lifting operator `E_k^{k+1} : ℝ^{detailDim k} →L[ℝ] ℝ^{N_{k+1}}`. -/
noncomputable def interp2DLiftDetail (J₀ k : ℕ) :
    (Fin (interp2DDetailDim J₀ k) → ℝ) →L[ℝ] (Fin (interp2DDim J₀ (k + 1)) → ℝ) :=
  ((interp2DToGrid J₀ (k + 1)).symm.toContinuousLinearMap).comp
    ((interp2DLiftDetailGrid J₀ k).comp (interp2DDetailCLE J₀ k).toContinuousLinearMap)
/-- Definitional unfolding of `interp2DLiftDetail`. -/
theorem interp2DLiftDetail_def (J₀ k : ℕ) :
    interp2DLiftDetail J₀ k = ((interp2DToGrid J₀ (k + 1)).symm.toContinuousLinearMap).comp
      ((interp2DLiftDetailGrid J₀ k).comp (interp2DDetailCLE J₀ k).toContinuousLinearMap) := by
  rfl
/-- Grid evaluation of `interp2DLiftDetail`. -/
@[simp, grind =] theorem interp2DToGrid_interp2DLiftDetail (J₀ k : ℕ)
    (d : Fin (interp2DDetailDim J₀ k) → ℝ) :
    interp2DToGrid J₀ (k + 1) (interp2DLiftDetail J₀ k d) =
      interp2DLiftDetailGrid J₀ k (interp2DDetailCLE J₀ k d) := by
  rw [interp2DLiftDetail_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact (interp2DToGrid J₀ (k + 1)).apply_symm_apply _

/-- Consistency `D_{k+1}^k P_k^{k+1} = I_k` for the 2D interpolatory MRF. -/
theorem interp2DDecim_comp_pred (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (z : Fin (interp2DDim J₀ k) → ℝ) :
    interp2DDecim J₀ k (interp2DPred ord J₀ hJ k z) = z := by
  apply (interp2DToGrid J₀ k).injective
  rw [interp2DToGrid_interp2DDecim, interp2DToGrid_interp2DPred, interp2DGrid_decim_pred]
/-- Decimation kills lifted details in 2D: `D_{k+1}^k E_k^{k+1} = 0`. -/
theorem interp2DDecim_comp_liftDetail (J₀ k : ℕ) (d : Fin (interp2DDetailDim J₀ k) → ℝ) :
    interp2DDecim J₀ k (interp2DLiftDetail J₀ k d) = 0 := by
  apply (interp2DToGrid J₀ k).injective
  rw [interp2DToGrid_interp2DDecim, interp2DToGrid_interp2DLiftDetail,
    interp2DGrid_decim_liftDetail, map_zero]
/-- Predictions carry zero details in 2D: `G_{k+1}^k P_k^{k+1} = 0`. -/
theorem interp2DExtract_comp_pred (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (z : Fin (interp2DDim J₀ k) → ℝ) :
    interp2DExtract ord J₀ hJ k (interp2DPred ord J₀ hJ k z) = 0 := by
  apply (interp2DDetailCLE J₀ k).injective
  rw [interp2DDetailCLE_interp2DExtract, interp2DToGrid_interp2DPred, interp2DGrid_extract_pred,
    map_zero]
/-- Detail extraction recovers lifted details in 2D: `G_{k+1}^k E_k^{k+1} = I`. -/
theorem interp2DExtract_comp_liftDetail (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (d : Fin (interp2DDetailDim J₀ k) → ℝ) :
    interp2DExtract ord J₀ hJ k (interp2DLiftDetail J₀ k d) = d := by
  apply (interp2DDetailCLE J₀ k).injective
  rw [interp2DDetailCLE_interp2DExtract, interp2DToGrid_interp2DLiftDetail,
    interp2DGrid_extract_liftDetail]
/-- Exact two-scale reconstruction in 2D: `P_k^{k+1} D_{k+1}^k z + E_k^{k+1} G_{k+1}^k z = z`. -/
theorem interp2D_reconstruct_eq (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (z : Fin (interp2DDim J₀ (k + 1)) → ℝ) :
    interp2DPred ord J₀ hJ k (interp2DDecim J₀ k z) +
      interp2DLiftDetail J₀ k (interp2DExtract ord J₀ hJ k z) = z := by
  apply (interp2DToGrid J₀ (k + 1)).injective
  rw [map_add, interp2DToGrid_interp2DPred, interp2DToGrid_interp2DDecim,
    interp2DToGrid_interp2DLiftDetail, interp2DDetailCLE_interp2DExtract, interp2DGrid_reconstruct]

/-- 2D tensor-product interpolatory MRF (, lines 481–489) bundled as a
`LinearMultiresolution`. -/
@[expose] noncomputable def interp2DMRF (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) :
    LinearMultiresolution where
  dim := interp2DDim J₀
  detailDim := interp2DDetailDim J₀
  dim_lt := interp2D_dim_lt ord J₀ hJ
  dim_succ_eq := interp2D_dim_succ_eq J₀
  decim := interp2DDecim J₀
  pred := interp2DPred ord J₀ hJ
  extract := interp2DExtract ord J₀ hJ
  liftDetail := interp2DLiftDetail J₀
  decim_comp_pred := interp2DDecim_comp_pred ord J₀ hJ
  decim_comp_liftDetail := interp2DDecim_comp_liftDetail J₀
  extract_comp_pred := interp2DExtract_comp_pred ord J₀ hJ
  extract_comp_liftDetail := interp2DExtract_comp_liftDetail ord J₀ hJ
  reconstruct_eq := interp2D_reconstruct_eq ord J₀ hJ

/-- Dimension `dim k` of `interp2DMRF`. -/
theorem interp2DMRF_dim (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (interp2DMRF ord J₀ hJ).dim k = interp2DDim J₀ k := rfl
/-- Dimension `dim k` of `interp2DMRF` equals `(gridCount J₀ k + 1) ^ 2`. -/
@[simp] theorem interp2DMRF_dim_eq (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (interp2DMRF ord J₀ hJ).dim k = (gridCount J₀ k + 1) ^ 2 := interp2DDim_eq_sq J₀ k
/-- Detail dimension `detailDim k` of `interp2DMRF`. -/
theorem interp2DMRF_detailDim (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (interp2DMRF ord J₀ hJ).detailDim k = interp2DDetailDim J₀ k := rfl
/-- Explicit polynomial formula `3 * J_k^2 + 2 * J_k` for `(interp2DMRF ...).detailDim k`. -/
theorem interp2DMRF_detailDim_eq (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (interp2DMRF ord J₀ hJ).detailDim k = 3 * (gridCount J₀ k) ^ 2 + 2 * gridCount J₀ k :=
  interp2DDetailDim_eq J₀ k
/-- Decimation operator of `interp2DMRF`. -/
theorem interp2DMRF_decim (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (interp2DMRF ord J₀ hJ).decim k = interp2DDecim J₀ k := rfl
/-- Prediction operator of `interp2DMRF`. -/
theorem interp2DMRF_pred (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (interp2DMRF ord J₀ hJ).pred k = interp2DPred ord J₀ hJ k := rfl
/-- Detail-extraction operator of `interp2DMRF`. -/
theorem interp2DMRF_extract (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (interp2DMRF ord J₀ hJ).extract k = interp2DExtract ord J₀ hJ k := rfl
/-- Detail-lifting operator of `interp2DMRF`. -/
theorem interp2DMRF_liftDetail (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (interp2DMRF ord J₀ hJ).liftDetail k = interp2DLiftDetail J₀ k := rfl

private theorem interp2DMRF_predIter_self (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (m : ℕ) (z : Fin (interp2DDim J₀ m) → ℝ) :
    (interp2DMRF ord J₀ hJ).predIter m m le_rfl z = z :=
  DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).predIter_self m) z
private theorem interp2DMRF_predIter_succ_right (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {m j : ℕ} (hmj : m ≤ j) (z : Fin (interp2DDim J₀ m) → ℝ) :
    (interp2DMRF ord J₀ hJ).predIter m (j + 1) (hmj.trans j.le_succ) z =
      interp2DPred ord J₀ hJ j ((interp2DMRF ord J₀ hJ).predIter m j hmj z) :=
  DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).predIter_succ_right hmj) z
private theorem interp2DMRF_decimIter_self (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (m : ℕ) (z : Fin (interp2DDim J₀ m) → ℝ) :
    (interp2DMRF ord J₀ hJ).decimIter m m le_rfl z = z :=
  DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).decimIter_self m) z
private theorem interp2DMRF_decimIter_succ_right (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {m j : ℕ} (hmj : m ≤ j) (z : Fin (interp2DDim J₀ (j + 1)) → ℝ) :
    (interp2DMRF ord J₀ hJ).decimIter m (j + 1) (hmj.trans j.le_succ) z =
      (interp2DMRF ord J₀ hJ).decimIter m j hmj (interp2DDecim J₀ j z) :=
  DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).decimIter_succ_right hmj) z

/-- Decimation does not increase the `ℓ_∞` norm: `‖interp2DDecim J₀ k z‖ ≤ ‖z‖`. -/
@[simp] theorem interp2DDecim_norm_le (J₀ k : ℕ) (z : Fin (interp2DDim J₀ (k + 1)) → ℝ) :
    ‖interp2DDecim J₀ k z‖ ≤ ‖z‖ := by
  rw [← norm_interp2DToGrid J₀ k, interp2DToGrid_interp2DDecim, ← norm_interp2DToGrid J₀ (k + 1)]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun ⟨i, j⟩ ↦ ?_
  rw [interp2DDecimGrid_apply]; exact norm_le_pi_norm _ _

/-- Detail lifting does not increase the `ℓ_∞` norm: `‖interp2DLiftDetail J₀ k d‖ ≤ ‖d‖`. -/
@[simp] theorem interp2DLiftDetail_norm_le (J₀ k : ℕ)
    (d : Fin (interp2DDetailDim J₀ k) → ℝ) : ‖interp2DLiftDetail J₀ k d‖ ≤ ‖d‖ := by
  rw [← norm_interp2DToGrid J₀ (k + 1), interp2DToGrid_interp2DLiftDetail,
    ← norm_interp2DDetailCLE J₀ k]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun p ↦ ?_
  rw [interp2DLiftDetailGrid_def, ContinuousLinearMap.pi_apply]
  cases h : interp2DFineToDetail J₀ k p with
  | none =>
    simp only [zero_apply, norm_zero]
    exact norm_nonneg _
  | some idx =>
    simpa only [ContinuousLinearMap.proj_apply] using norm_le_pi_norm (interp2DDetailCLE J₀ k d) idx

/-- Pointwise evaluation of `u : ℝ × ℝ → ℝ` on the 2D dyadic grid at level `k`, packed into
`Fin (interp2DDim J₀ k) → ℝ`. -/
noncomputable def interp2DEval (J₀ k : ℕ) (u : ℝ × ℝ → ℝ) : Fin (interp2DDim J₀ k) → ℝ :=
  (interp2DToGrid J₀ k).symm fun p ↦ u (gridPoint J₀ k p.1, gridPoint J₀ k p.2)
/-- Definitional unfolding of `interp2DEval`. -/
theorem interp2DEval_def (J₀ k : ℕ) (u : ℝ × ℝ → ℝ) : interp2DEval J₀ k u =
    (interp2DToGrid J₀ k).symm fun p ↦ u (gridPoint J₀ k p.1, gridPoint J₀ k p.2) := by rfl
/-- Pointwise evaluation of `interp2DEval`. -/
@[simp, grind =] theorem interp2DEval_apply (J₀ k : ℕ) (u : ℝ × ℝ → ℝ)
    (r : Fin (interp2DDim J₀ k)) : interp2DEval J₀ k u r =
      u (gridPoint J₀ k (finProdFinEquiv.symm r).1,
         gridPoint J₀ k (finProdFinEquiv.symm r).2) := by rfl
/-- Grid unpacking of `interp2DEval`. -/
@[simp] theorem interp2DToGrid_interp2DEval (J₀ k : ℕ) (u : ℝ × ℝ → ℝ) :
    interp2DToGrid J₀ k (interp2DEval J₀ k u) =
      fun p ↦ u (gridPoint J₀ k p.1, gridPoint J₀ k p.2) := by
  rw [interp2DEval_def, (interp2DToGrid J₀ k).apply_symm_apply]
/-- 2D decimation restricts grid evaluations cleanly: `D_{k+1}^k (eval_{k+1} u) = eval_k u`. -/
theorem interp2DDecim_eval (J₀ k : ℕ) (u : ℝ × ℝ → ℝ) :
    interp2DDecim J₀ k (interp2DEval J₀ (k + 1) u) = interp2DEval J₀ k u := by
  apply (interp2DToGrid J₀ k).injective
  ext ⟨i, j⟩
  rw [interp2DToGrid_interp2DDecim, interp2DDecimGrid_apply, interp2DToGrid_interp2DEval,
    interp2DToGrid_interp2DEval]
  dsimp only
  rw [gridPoint_even, gridPoint_even]

end TwoDMRFOperators

section PredIterAndPropertyS

/-- Iterated 2D decimation is non-expansive in `ℓ_∞`: `‖decimIter ℓ k z‖ ≤ ‖z‖`. -/
theorem interp2DMRF_decimIter_norm_le (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) (z : Fin ((interp2DMRF ord J₀ hJ).dim k) → ℝ) :
    ‖(interp2DMRF ord J₀ hJ).decimIter ℓ k hℓk z‖ ≤ ‖z‖ := by
  induction k with
  | zero =>
    obtain rfl : ℓ = 0 := Nat.le_zero.mp hℓk
    rw [DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).decimIter_self 0) z]
    exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hℓk with rfl | hlt
    · rw [DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).decimIter_self (k + 1)) z]
      exact le_rfl
    · have hℓk' : ℓ ≤ k := Nat.lt_succ_iff.mp hlt
      have hstep : (interp2DMRF ord J₀ hJ).decimIter ℓ (k + 1) hℓk z =
          (interp2DMRF ord J₀ hJ).decimIter ℓ k hℓk' (interp2DDecim J₀ k z) :=
        DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).decimIter_succ_right hℓk') z
      rw [hstep]
      exact (ih hℓk' _).trans (interp2DDecim_norm_le J₀ k z)

/-- Unconditional lower norm bound `1 * ‖z‖ ≤ ‖predIter ℓ k z‖` in the 2D interpolatory MRF. -/
theorem interp2DMRF_norm_le_predIter (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) (z : Fin ((interp2DMRF ord J₀ hJ).dim ℓ) → ℝ) :
    1 * ‖z‖ ≤ ‖(interp2DMRF ord J₀ hJ).predIter ℓ k hℓk z‖ := by
  rw [one_mul]
  calc ‖z‖
      = ‖(interp2DMRF ord J₀ hJ).decimIter ℓ k hℓk
          ((interp2DMRF ord J₀ hJ).predIter ℓ k hℓk z)‖ := by
          rw [LinearMultiresolution.decimIter_predIter]
    _ ≤ ‖(interp2DMRF ord J₀ hJ).predIter ℓ k hℓk z‖ :=
        interp2DMRF_decimIter_norm_le ord J₀ hJ hℓk _

private theorem interp2DToGrid_pred (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (z : Fin ((interp2DMRF ord J₀ hJ).dim k) → ℝ) :
    interp2DToGrid J₀ (k + 1) ((interp2DMRF ord J₀ hJ).pred k z) =
      interp2DPredGrid ord J₀ hJ k (interp2DToGrid J₀ k z) :=
  interp2DToGrid_interp2DPred ord J₀ hJ k z

private theorem norm_interp2DToGrid_dim (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) (z : Fin ((interp2DMRF ord J₀ hJ).dim k) → ℝ) :
    ‖interp2DToGrid J₀ k z‖ = ‖z‖ :=
  norm_interp2DToGrid J₀ k z

private noncomputable def predIter1D (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (ℓ k : ℕ) (hℓk : ℓ ≤ k) :
    (Fin (gridCount J₀ ℓ + 1) → ℝ) →L[ℝ] (Fin (gridCount J₀ k + 1) → ℝ) :=
  (interp1DMRF ord J₀ hJ).predIter ℓ k hℓk

private lemma predIter1D_succ_right (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) :
    predIter1D ord J₀ hJ ℓ (k + 1) (hℓk.trans k.le_succ) =
      (interp1DPred ord J₀ hJ k).comp (predIter1D ord J₀ hJ ℓ k hℓk) :=
  (interp1DMRF ord J₀ hJ).predIter_succ_right hℓk

private lemma interp2DPredGrid_tensor (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (ℓ k : ℕ) (P : (Fin (gridCount J₀ ℓ + 1) → ℝ) →L[ℝ] (Fin (gridCount J₀ k + 1) → ℝ))
    (g : Fin (gridCount J₀ ℓ + 1) × Fin (gridCount J₀ ℓ + 1) → ℝ) :
    interp2DPredGrid ord J₀ hJ k (tensorAxis2 (gridCount J₀ k + 1) P
      (tensorAxis1 P (gridCount J₀ ℓ + 1) g)) =
      tensorAxis2 (gridCount J₀ (k + 1) + 1) ((interp1DPred ord J₀ hJ k).comp P)
        (tensorAxis1 ((interp1DPred ord J₀ hJ k).comp P) (gridCount J₀ ℓ + 1) g) := by
  rw [interp2DPredGrid_def, ContinuousLinearMap.comp_apply]
  have hcomm := congrArg (fun T ↦ T (tensorAxis1 P (gridCount J₀ ℓ + 1) g))
    (tensorAxis1_tensorAxis2_comm (interp1DPred ord J₀ hJ k) P)
  simp only [ContinuousLinearMap.comp_apply] at hcomm
  rw [hcomm, ← ContinuousLinearMap.comp_apply (tensorAxis1 (interp1DPred ord J₀ hJ k) _),
    ← tensorAxis1_comp, ← ContinuousLinearMap.comp_apply
      (tensorAxis2 (gridCount J₀ (k + 1) + 1) (interp1DPred ord J₀ hJ k)), ← tensorAxis2_comp]

/-- **Tensor-product functoriality for iterated prediction**: applying `(interp2DMRF ...).predIter`
between levels `ℓ ≤ k` equals applying `(interp1DMRF ...).predIter ℓ k` along axis 1 then
along axis 2. -/
theorem interp2DMRF_predIter_eq (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) (z : Fin ((interp2DMRF ord J₀ hJ).dim ℓ) → ℝ) :
    interp2DToGrid J₀ k ((interp2DMRF ord J₀ hJ).predIter ℓ k hℓk z) =
      tensorAxis2 (gridCount J₀ k + 1) ((interp1DMRF ord J₀ hJ).predIter ℓ k hℓk)
        (tensorAxis1 ((interp1DMRF ord J₀ hJ).predIter ℓ k hℓk) (gridCount J₀ ℓ + 1)
          (interp2DToGrid J₀ ℓ z)) := by
  induction k with
  | zero =>
    obtain rfl : ℓ = 0 := Nat.le_zero.mp hℓk
    rw [DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).predIter_self 0) z,
      LinearMultiresolution.predIter_self, tensorAxis1_id, tensorAxis2_id]
    rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hℓk with rfl | hlt
    · rw [DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).predIter_self (k + 1)) z,
        LinearMultiresolution.predIter_self, tensorAxis1_id, tensorAxis2_id]
      rfl
    · have hℓk' : ℓ ≤ k := Nat.lt_succ_iff.mp hlt
      have h1 : (interp1DPred ord J₀ hJ k).comp (predIter1D ord J₀ hJ ℓ k hℓk') =
          predIter1D ord J₀ hJ ℓ (k + 1) hℓk :=
        (predIter1D_succ_right ord J₀ hJ hℓk').symm
      have ih' : interp2DToGrid J₀ k ((interp2DMRF ord J₀ hJ).predIter ℓ k hℓk' z) =
          tensorAxis2 (gridCount J₀ k + 1) (predIter1D ord J₀ hJ ℓ k hℓk')
            (tensorAxis1 (predIter1D ord J₀ hJ ℓ k hℓk') (gridCount J₀ ℓ + 1)
              (interp2DToGrid J₀ ℓ z)) := ih hℓk'
      have hres : interp2DToGrid J₀ (k + 1)
          ((interp2DMRF ord J₀ hJ).predIter ℓ (k + 1) hℓk z) =
          tensorAxis2 (gridCount J₀ (k + 1) + 1) (predIter1D ord J₀ hJ ℓ (k + 1) hℓk)
            (tensorAxis1 (predIter1D ord J₀ hJ ℓ (k + 1) hℓk) (gridCount J₀ ℓ + 1)
              (interp2DToGrid J₀ ℓ z)) := by
        calc interp2DToGrid J₀ (k + 1) ((interp2DMRF ord J₀ hJ).predIter ℓ (k + 1) hℓk z)
            = interp2DToGrid J₀ (k + 1) ((interp2DMRF ord J₀ hJ).pred k
                ((interp2DMRF ord J₀ hJ).predIter ℓ k hℓk' z)) :=
              congrArg (interp2DToGrid J₀ (k + 1))
                (DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).predIter_succ_right hℓk') z)
          _ = interp2DPredGrid ord J₀ hJ k (interp2DToGrid J₀ k
                ((interp2DMRF ord J₀ hJ).predIter ℓ k hℓk' z)) :=
              interp2DToGrid_pred ord J₀ hJ k _
          _ = interp2DPredGrid ord J₀ hJ k (tensorAxis2 (gridCount J₀ k + 1)
                (predIter1D ord J₀ hJ ℓ k hℓk')
                (tensorAxis1 (predIter1D ord J₀ hJ ℓ k hℓk') (gridCount J₀ ℓ + 1)
                  (interp2DToGrid J₀ ℓ z))) :=
              congrArg (interp2DPredGrid ord J₀ hJ k) ih'
          _ = tensorAxis2 (gridCount J₀ (k + 1) + 1)
                ((interp1DPred ord J₀ hJ k).comp (predIter1D ord J₀ hJ ℓ k hℓk'))
                (tensorAxis1 ((interp1DPred ord J₀ hJ k).comp
                  (predIter1D ord J₀ hJ ℓ k hℓk')) (gridCount J₀ ℓ + 1)
                  (interp2DToGrid J₀ ℓ z)) :=
              interp2DPredGrid_tensor ord J₀ hJ ℓ k _ _
          _ = tensorAxis2 (gridCount J₀ (k + 1) + 1) (predIter1D ord J₀ hJ ℓ (k + 1) hℓk)
                (tensorAxis1 (predIter1D ord J₀ hJ ℓ (k + 1) hℓk) (gridCount J₀ ℓ + 1)
                  (interp2DToGrid J₀ ℓ z)) := by rw [h1]
      exact hres

/-- Finite-horizon Property S transfer: if `interp1DMRF` satisfies `HasPropertySUpTo L 1 d₂`,
then `interp2DMRF` satisfies `HasPropertySUpTo L 1 (d₂ ^ 2)`. -/
theorem interp2DMRF_hasPropertySUpTo_of_1D (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {L : ℕ} {d₂ : ℝ} (hS : (interp1DMRF ord J₀ hJ).HasPropertySUpTo L 1 d₂) :
    (interp2DMRF ord J₀ hJ).HasPropertySUpTo L 1 (d₂ ^ 2) := by
  obtain ⟨_, hd₂, hbound⟩ := (LinearMultiresolution.hasPropertySUpTo_iff _ _ _ _).mp hS
  rw [LinearMultiresolution.hasPropertySUpTo_iff]
  refine ⟨zero_lt_one, sq_pos_of_pos hd₂, fun ℓ k hlt hkL hℓk z ↦ ?_⟩
  refine ⟨interp2DMRF_norm_le_predIter ord J₀ hJ hℓk z, ?_⟩
  have h1D : ∀ v : Fin ((interp1DMRF ord J₀ hJ).dim ℓ) → ℝ,
      ‖(interp1DMRF ord J₀ hJ).predIter ℓ k hℓk v‖ ≤ d₂ * ‖v‖ := fun v ↦
    (hbound ℓ k hlt hkL hℓk v).2
  have hnorm : ‖(interp2DMRF ord J₀ hJ).predIter ℓ k hℓk z‖ =
      ‖interp2DToGrid J₀ k ((interp2DMRF ord J₀ hJ).predIter ℓ k hℓk z)‖ :=
    (norm_interp2DToGrid_dim ord J₀ hJ k _).symm
  rw [hnorm, interp2DMRF_predIter_eq ord J₀ hJ hℓk z]
  have hax1 := norm_tensorAxis1_le ((interp1DMRF ord J₀ hJ).predIter ℓ k hℓk)
    (gridCount J₀ ℓ + 1) hd₂.le h1D (interp2DToGrid J₀ ℓ z)
  have hax2 := norm_tensorAxis2_le (gridCount J₀ k + 1)
    ((interp1DMRF ord J₀ hJ).predIter ℓ k hℓk) hd₂.le h1D
    (tensorAxis1 ((interp1DMRF ord J₀ hJ).predIter ℓ k hℓk) (gridCount J₀ ℓ + 1)
      (interp2DToGrid J₀ ℓ z))
  calc ‖tensorAxis2 (gridCount J₀ k + 1) _ _‖
      ≤ d₂ * ‖tensorAxis1 _ (gridCount J₀ ℓ + 1) (interp2DToGrid J₀ ℓ z)‖ := hax2
    _ ≤ d₂ * (d₂ * ‖interp2DToGrid J₀ ℓ z‖) := mul_le_mul_of_nonneg_left hax1 hd₂.le
    _ = d₂ ^ 2 * ‖z‖ := by rw [norm_interp2DToGrid_dim]; ring

/-- Global Property S transfer: if `interp1DMRF` satisfies `HasPropertyS 1 d₂`,
then `interp2DMRF` satisfies `HasPropertyS 1 (d₂ ^ 2)`. -/
theorem interp2DMRF_hasPropertyS_of_1D (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {d₂ : ℝ} (hS : (interp1DMRF ord J₀ hJ).HasPropertyS 1 d₂) :
    (interp2DMRF ord J₀ hJ).HasPropertyS 1 (d₂ ^ 2) := by
  obtain ⟨_, hd₂, _⟩ := (LinearMultiresolution.hasPropertyS_iff _ _ _).mp hS
  rw [LinearMultiresolution.hasPropertyS_iff]
  refine ⟨zero_lt_one, sq_pos_of_pos hd₂, fun ℓ k hlt hℓk z ↦ ?_⟩
  have hup := (LinearMultiresolution.hasPropertySUpTo_iff _ _ _ _).mp
    (interp2DMRF_hasPropertySUpTo_of_1D ord J₀ hJ (hS.upTo k))
  exact hup.2.2 ℓ k hlt le_rfl hℓk z

end PredIterAndPropertyS

section PolynomialExactness

/-- 1D prediction reproduces every univariate real polynomial of degree at most `ord.deg`. -/
theorem interp1DPred_eval_poly (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    {p : ℝ[X]} (hp : p.natDegree ≤ ord.deg) :
    interp1DPred ord J₀ hJ k (fun i ↦ p.eval (gridPoint J₀ k i)) =
      fun j ↦ p.eval (gridPoint J₀ (k + 1) j) := by
  ext j; have hj_lt := j.isLt; have hgc := gridCount_succ J₀ k
  by_cases hj : j.1 % 2 = 0
  · let i : Fin (gridCount J₀ k + 1) := ⟨j.1 / 2, by omega⟩
    have hj_eq : j = ⟨2 * i.1, by have := i.isLt; omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hj_eq, interp1DPred_even, gridPoint_even]
  · let i : Fin (gridCount J₀ k) := ⟨j.1 / 2, by omega⟩
    have hj_eq : j = ⟨2 * i.1 + 1, by have := i.isLt; omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hj_eq, interp1DPred_odd, interp1DOddVal_eval_poly ord J₀ hJ k hp i]

private noncomputable def sliceX (p : MvPolynomial (Fin 2) ℝ) (y : ℝ) : ℝ[X] :=
  MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else Polynomial.C y) p

private noncomputable def sliceY (p : MvPolynomial (Fin 2) ℝ) (x : ℝ) : ℝ[X] :=
  MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 ↦ if i = 1 then Polynomial.X else Polynomial.C x) p

private theorem sliceX_eval (p : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    (sliceX p y).eval x = MvPolynomial.eval ![x, y] p := by
  change ((Polynomial.evalRingHom x).comp (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else Polynomial.C y))) p =
    (MvPolynomial.eval ![x, y]) p
  congr 1; refine MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun i ↦ ?_)
  fin_cases i <;> simp

private theorem sliceY_eval (p : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    (sliceY p x).eval y = MvPolynomial.eval ![x, y] p := by
  change ((Polynomial.evalRingHom y).comp (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 ↦ if i = 1 then Polynomial.X else Polynomial.C x))) p =
    (MvPolynomial.eval ![x, y]) p
  congr 1; refine MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun i ↦ ?_)
  fin_cases i <;> simp

private theorem sliceX_natDegree_le (p : MvPolynomial (Fin 2) ℝ) (y : ℝ) :
    (sliceX p y).natDegree ≤ p.degreeOf 0 := by
  have hsum : sliceX p y = ∑ m ∈ p.support,
      Polynomial.C (p.coeff m * y ^ m 1) * Polynomial.X ^ m 0 := by
    conv_lhs => rw [sliceX, p.as_sum, MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero, ← Polynomial.C_pow]
    rw [mul_comm (Polynomial.X ^ m 0), ← mul_assoc, ← Polynomial.C_mul]
  rw [hsum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.degreeOf_le_iff.mp le_rfl m hm)

private theorem sliceY_natDegree_le (p : MvPolynomial (Fin 2) ℝ) (x : ℝ) :
    (sliceY p x).natDegree ≤ p.degreeOf 1 := by
  have hsum : sliceY p x = ∑ m ∈ p.support,
      Polynomial.C (p.coeff m * x ^ m 0) * Polynomial.X ^ m 1 := by
    conv_lhs => rw [sliceY, p.as_sum, MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp only [↓reduceIte, Fin.isValue, zero_ne_one, ← Polynomial.C_pow]
    rw [← mul_assoc, ← Polynomial.C_mul]
  rw [hsum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.degreeOf_le_iff.mp le_rfl m hm)

/-- 2D tensor-product prediction reproduces every bivariate polynomial `p : MvPolynomial (Fin 2) ℝ`
with degree at most `ord.deg` in each variable `X 0` and `X 1`. -/
theorem interp2DPred_eval_mvPoly (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    {p : MvPolynomial (Fin 2) ℝ} (hp0 : p.degreeOf 0 ≤ ord.deg) (hp1 : p.degreeOf 1 ≤ ord.deg) :
    interp2DPred ord J₀ hJ k (interp2DEval J₀ k fun q ↦ MvPolynomial.eval ![q.1, q.2] p) =
      interp2DEval J₀ (k + 1) fun q ↦ MvPolynomial.eval ![q.1, q.2] p := by
  apply (interp2DToGrid J₀ (k + 1)).injective
  rw [interp2DToGrid_interp2DPred, interp2DToGrid_interp2DEval, interp2DToGrid_interp2DEval,
    interp2DPredGrid_def, ContinuousLinearMap.comp_apply]
  have hx : tensorAxis1 (interp1DPred ord J₀ hJ k) (gridCount J₀ k + 1)
      (fun q ↦ MvPolynomial.eval ![gridPoint J₀ k q.1, gridPoint J₀ k q.2] p) =
      fun q ↦ MvPolynomial.eval ![gridPoint J₀ (k + 1) q.1, gridPoint J₀ k q.2] p := by
    ext ⟨a, j⟩; rw [tensorAxis1_apply]
    have h1 := congrFun (interp1DPred_eval_poly ord J₀ hJ k
      ((sliceX_natDegree_le p (gridPoint J₀ k j)).trans hp0)) a
    simpa only [sliceX_eval] using h1
  rw [hx]; ext ⟨a, b⟩; rw [tensorAxis2_apply]
  have h2 := congrFun (interp1DPred_eval_poly ord J₀ hJ k
    ((sliceY_natDegree_le p (gridPoint J₀ (k + 1) a)).trans hp1)) b
  simpa only [sliceY_eval] using h2

/-- Iterated 2D prediction reproduces bivariate polynomials of coordinatewise degree `≤ ord.deg`. -/
theorem interp2DMRF_predIter_eval_mvPoly (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {k L : ℕ} (hkL : k ≤ L) {p : MvPolynomial (Fin 2) ℝ}
    (hp0 : p.degreeOf 0 ≤ ord.deg) (hp1 : p.degreeOf 1 ≤ ord.deg) :
    (interp2DMRF ord J₀ hJ).predIter k L hkL
        (interp2DEval J₀ k fun q ↦ MvPolynomial.eval ![q.1, q.2] p) =
      interp2DEval J₀ L fun q ↦ MvPolynomial.eval ![q.1, q.2] p := by
  induction L with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkL
    exact interp2DMRF_predIter_self ord J₀ hJ 0 _
  | succ L ih =>
    rcases eq_or_lt_of_le hkL with rfl | hlt
    · exact interp2DMRF_predIter_self ord J₀ hJ (L + 1) _
    · have hkL' : k ≤ L := Nat.lt_succ_iff.mp hlt
      rw [interp2DMRF_predIter_succ_right ord J₀ hJ hkL', ih hkL']
      exact interp2DPred_eval_mvPoly ord J₀ hJ L hp0 hp1

/-- Vanishing of 2D multiresolution details on evaluations of bivariate polynomials of degree at
most `ord.deg` in each variable `X 0` and `X 1`. -/
theorem interp2D_detailMap_mvPoly_eq_zero (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {k L : ℕ} (hkL : k + 1 ≤ L) {p : MvPolynomial (Fin 2) ℝ}
    (hp0 : p.degreeOf 0 ≤ ord.deg) (hp1 : p.degreeOf 1 ≤ ord.deg) :
    (interp2DMRF ord J₀ hJ).detailMap k L hkL
        (interp2DEval J₀ L fun q ↦ MvPolynomial.eval ![q.1, q.2] p) = 0 := by
  have hkL0 : k ≤ L := Nat.le_of_succ_le hkL
  rw [← interp2DMRF_predIter_eval_mvPoly ord J₀ hJ hkL0 hp0 hp1]
  exact (interp2DMRF ord J₀ hJ).detailMap_predIter le_rfl hkL _

end PolynomialExactness

section DetailDecay

/-- Iterated 2D decimation restricts fine-grid evaluations directly to coarse-grid evaluations:
`D_L^k (eval_L u) = eval_k u`. -/
theorem interp2DMRF_decimIter_eval (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {k L : ℕ} (hkL : k ≤ L) (u : ℝ × ℝ → ℝ) :
    (interp2DMRF ord J₀ hJ).decimIter k L hkL (interp2DEval J₀ L u) = interp2DEval J₀ k u := by
  induction L with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkL
    exact interp2DMRF_decimIter_self ord J₀ hJ 0 _
  | succ L ih =>
    rcases eq_or_lt_of_le hkL with rfl | hlt
    · exact interp2DMRF_decimIter_self ord J₀ hJ (L + 1) _
    · rw [interp2DMRF_decimIter_succ_right ord J₀ hJ (Nat.lt_succ_iff.mp hlt), interp2DDecim_eval]
      exact ih _

/-- Multiscale detail extraction on fine-grid evaluations `eval_L u` reduces to single-step
extraction on level `k + 1`. -/
theorem interp2D_detailMap_eq_extract (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {k L : ℕ} (hkL : k + 1 ≤ L) (u : ℝ × ℝ → ℝ) :
    (interp2DMRF ord J₀ hJ).detailMap k L hkL (interp2DEval J₀ L u) =
      interp2DExtract ord J₀ hJ k (interp2DEval J₀ (k + 1) u) :=
  (DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).detailMap_def k L hkL) (interp2DEval J₀ L u)).trans
    (congrArg (interp2DExtract ord J₀ hJ k) (interp2DMRF_decimIter_eval ord J₀ hJ hkL u))

private lemma abs_sub_interp1DPred_eval_le_detailMap (ord : InterpOrder) (J₀ : ℕ)
    (hJ : ord.deg ≤ J₀) (k : ℕ) (f : ℝ → ℝ) (j : Fin (gridCount J₀ (k + 1) + 1)) :
    |f (gridPoint J₀ (k + 1) j) -
        interp1DPred ord J₀ hJ k (fun i ↦ f (gridPoint J₀ k i)) j| ≤
      ‖(interp1DMRF ord J₀ hJ).detailMap k (k + 1) le_rfl
        (fun j' ↦ f (gridPoint J₀ (k + 1) j'))‖ := by
  have hj_lt := j.isLt; have hgc := gridCount_succ J₀ k
  by_cases hj : j.1 % 2 = 0
  · let i : Fin (gridCount J₀ k + 1) := ⟨j.1 / 2, by omega⟩
    have hj_eq : j = ⟨2 * i.1, by have := i.isLt; omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hj_eq, gridPoint_even, interp1DPred_even, sub_self, abs_zero]
    exact norm_nonneg _
  · let i : Fin (gridCount J₀ k) := ⟨j.1 / 2, by omega⟩
    have hj_eq : j = ⟨2 * i.1 + 1, by have := i.isLt; omega⟩ := Fin.ext (by dsimp [i]; omega)
    have hdm : (interp1DMRF ord J₀ hJ).detailMap k (k + 1) le_rfl
        (fun j' ↦ f (gridPoint J₀ (k + 1) j')) =
        interp1DExtract ord J₀ hJ k (fun j' ↦ f (gridPoint J₀ (k + 1) j')) :=
      interp1D_detailMap_eq_extract ord J₀ hJ le_rfl f
    have hext : f (gridPoint J₀ (k + 1) ⟨2 * i.1 + 1, by have := i.isLt; omega⟩) -
        interp1DPred ord J₀ hJ k (fun i' ↦ f (gridPoint J₀ k i'))
          ⟨2 * i.1 + 1, by have := i.isLt; omega⟩ =
        interp1DExtract ord J₀ hJ k (fun j' ↦ f (gridPoint J₀ (k + 1) j')) i := by
      rw [interp1DExtract_eq_sub_pred, interp1DDecim_eval]
    rw [hj_eq, hext, ← hdm, ← Real.norm_eq_abs]
    exact norm_le_pi_norm _ i

private lemma interp2D_detailMap_norm_le_of_slice_bounds (ord : InterpOrder) (J₀ : ℕ)
    (hJ : ord.deg ≤ J₀) {k L : ℕ} (hkL : k + 1 ≤ L) {u : ℝ × ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hCx : ∀ b : Fin (gridCount J₀ (k + 1) + 1),
      ‖(interp1DMRF ord J₀ hJ).detailMap k (k + 1) le_rfl
        (fun a ↦ u (gridPoint J₀ (k + 1) a, gridPoint J₀ (k + 1) b))‖ ≤ C)
    (hCy : ∀ i : Fin (gridCount J₀ k + 1),
      ‖(interp1DMRF ord J₀ hJ).detailMap k (k + 1) le_rfl
        (fun b ↦ u (gridPoint J₀ k i, gridPoint J₀ (k + 1) b))‖ ≤ C) :
    ‖(interp2DMRF ord J₀ hJ).detailMap k L hkL (interp2DEval J₀ L u)‖ ≤ 4 * C := by
  have hnorm : ‖(interp2DMRF ord J₀ hJ).detailMap k L hkL (interp2DEval J₀ L u)‖ =
      ‖interp2DDetailCLE J₀ k (interp2DExtract ord J₀ hJ k (interp2DEval J₀ (k + 1) u))‖ := by
    rw [interp2D_detailMap_eq_extract ord J₀ hJ hkL u]
    exact (norm_interp2DDetailCLE J₀ k _).symm
  rw [hnorm, interp2DDetailCLE_interp2DExtract]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun idx ↦ ?_
  rw [interp2DExtractGrid_apply, interp2DToGrid_interp2DEval, Real.norm_eq_abs]
  let u_fine : Fin (gridCount J₀ (k + 1) + 1) × Fin (gridCount J₀ (k + 1) + 1) → ℝ :=
    fun p ↦ u (gridPoint J₀ (k + 1) p.1, gridPoint J₀ (k + 1) p.2)
  let w : Fin (gridCount J₀ k + 1) × Fin (gridCount J₀ (k + 1) + 1) → ℝ :=
    fun p ↦ u (gridPoint J₀ k p.1, gridPoint J₀ (k + 1) p.2)
  have hdecim : interp2DDecimGrid J₀ k u_fine =
      fun p ↦ u (gridPoint J₀ k p.1, gridPoint J₀ k p.2) := by
    ext ⟨i, j⟩
    simp only [interp2DDecimGrid_apply, u_fine]
    rw [gridPoint_even, gridPoint_even]
  have hpred_eq : interp2DPredGrid ord J₀ hJ k (interp2DDecimGrid J₀ k u_fine) =
      tensorAxis1 (interp1DPred ord J₀ hJ k) (gridCount J₀ (k + 1) + 1)
        (tensorAxis2 (gridCount J₀ k + 1) (interp1DPred ord J₀ hJ k)
          (interp2DDecimGrid J₀ k u_fine)) := by
    rw [interp2DPredGrid_def]
    exact congrArg (fun T ↦ T (interp2DDecimGrid J₀ k u_fine))
      (tensorAxis1_tensorAxis2_comm (interp1DPred ord J₀ hJ k)
        (interp1DPred ord J₀ hJ k)).symm
  let err₁ := u_fine - tensorAxis1 (interp1DPred ord J₀ hJ k) (gridCount J₀ (k + 1) + 1) w
  let err₂ := w - tensorAxis2 (gridCount J₀ k + 1) (interp1DPred ord J₀ hJ k)
    (interp2DDecimGrid J₀ k u_fine)
  have herr₁ : ‖err₁‖ ≤ C := by
    refine (pi_norm_le_iff_of_nonneg hC).mpr fun ⟨a, b⟩ ↦ ?_
    rw [Real.norm_eq_abs]
    exact (abs_sub_interp1DPred_eval_le_detailMap ord J₀ hJ k
      (fun t ↦ u (t, gridPoint J₀ (k + 1) b)) a).trans (hCx b)
  have herr₂ : ‖err₂‖ ≤ C := by
    refine (pi_norm_le_iff_of_nonneg hC).mpr fun ⟨i, b⟩ ↦ ?_
    simp only [err₂, Pi.sub_apply, tensorAxis2_apply, hdecim, w, Real.norm_eq_abs]
    exact (abs_sub_interp1DPred_eval_le_detailMap ord J₀ hJ k
      (fun t ↦ u (gridPoint J₀ k i, t)) b).trans (hCy i)
  have hax1 := norm_tensorAxis1_le (interp1DPred ord J₀ hJ k) (gridCount J₀ (k + 1) + 1)
    (by norm_num) (interp1DPred_norm_le ord J₀ hJ k) err₂
  have hsplit : u_fine - interp2DPredGrid ord J₀ hJ k (interp2DDecimGrid J₀ k u_fine) =
      err₁ + tensorAxis1 (interp1DPred ord J₀ hJ k) (gridCount J₀ (k + 1) + 1) err₂ := by
    rw [hpred_eq]; dsimp [err₁, err₂]; rw [map_sub]; abel
  have htotal :
      ‖u_fine - interp2DPredGrid ord J₀ hJ k (interp2DDecimGrid J₀ k u_fine)‖ ≤ 4 * C := by
    rw [hsplit]
    calc ‖err₁ + tensorAxis1 (interp1DPred ord J₀ hJ k) (gridCount J₀ (k + 1) + 1) err₂‖
        ≤ ‖err₁‖ +
            ‖tensorAxis1 (interp1DPred ord J₀ hJ k) (gridCount J₀ (k + 1) + 1) err₂‖ :=
          norm_add_le _ _
      _ ≤ C + 3 * ‖err₂‖ := add_le_add herr₁ hax1
      _ ≤ C + 3 * C := by linarith
      _ = 4 * C := by ring
  change |(u_fine - interp2DPredGrid ord J₀ hJ k (interp2DDecimGrid J₀ k u_fine))
      (interp2DDetailToFine J₀ k idx)| ≤ 4 * C
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (u_fine - interp2DPredGrid ord J₀ hJ k (interp2DDecimGrid J₀ k u_fine))
    (interp2DDetailToFine J₀ k idx)).trans htotal

/-- **2D `O(h_{k+1}^{n+1})` detail decay** (, lines 484–489):
for `u ∈ C^{n+1}([0, 1]^2)` whose `(n + 1)`-th slice derivatives along `x` and `y` are bounded
by `B` on `[0, 1]^2`, the level-`k` 2D detail coefficients of `eval_L u` satisfy
`‖d^k‖ ≤ (4 * B / (n + 1)! * (2n)^{n+1}) * h_{k+1}^{n+1}` for all `k + 1 ≤ L`. -/
theorem interp2D_detailMap_norm_le_of_contDiffOn (ord : InterpOrder) (J₀ : ℕ)
    (hJ : ord.deg ≤ J₀) {k L : ℕ} (hkL : k + 1 ≤ L) {u : ℝ × ℝ → ℝ} {B : ℝ}
    (hu : ContDiffOn ℝ (ord.deg + 1 : ℕ) u (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hBx : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin (ord.deg + 1) (fun t ↦ u (t, y)) (Set.Icc (0 : ℝ) 1) x| ≤ B)
    (hBy : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin (ord.deg + 1) (fun t ↦ u (x, t)) (Set.Icc (0 : ℝ) 1) y| ≤ B) :
    ‖(interp2DMRF ord J₀ hJ).detailMap k L hkL (interp2DEval J₀ L u)‖ ≤
      (4 * B / ((ord.deg + 1).factorial : ℝ) * (2 * ord.deg : ℝ) ^ (ord.deg + 1)) *
        (gridStep J₀ (k + 1)) ^ (ord.deg + 1) := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans
    (hBx 0 (Set.left_mem_Icc.mpr zero_le_one) 0 (Set.left_mem_Icc.mpr zero_le_one))
  have hk1 := (gridStep_pos (lt_of_lt_of_le ord.deg_pos hJ) (k + 1)).le
  let C : ℝ := (B / ((ord.deg + 1).factorial : ℝ) * (2 * ord.deg : ℝ) ^ (ord.deg + 1)) *
    (gridStep J₀ (k + 1)) ^ (ord.deg + 1)
  have hCx : ∀ b : Fin (gridCount J₀ (k + 1) + 1),
      ‖(interp1DMRF ord J₀ hJ).detailMap k (k + 1) le_rfl
        (fun a ↦ u (gridPoint J₀ (k + 1) a, gridPoint J₀ (k + 1) b))‖ ≤ C := fun b ↦ by
    have hb := gridPoint_mem_Icc J₀ (k + 1) b
    exact interp1D_detailMap_norm_le_of_contDiffOn ord J₀ hJ le_rfl
      (hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ ht ↦ ⟨ht, hb⟩) (hBx _ hb)
  have hCy : ∀ i : Fin (gridCount J₀ k + 1),
      ‖(interp1DMRF ord J₀ hJ).detailMap k (k + 1) le_rfl
        (fun b ↦ u (gridPoint J₀ k i, gridPoint J₀ (k + 1) b))‖ ≤ C := fun i ↦ by
    have hi := gridPoint_mem_Icc J₀ k i
    exact interp1D_detailMap_norm_le_of_contDiffOn ord J₀ hJ le_rfl
      (hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ ht ↦ ⟨hi, ht⟩) (hBy _ hi)
  refine (interp2D_detailMap_norm_le_of_slice_bounds ord J₀ hJ hkL
    (by positivity) hCx hCy).trans_eq ?_
  dsimp [C]; ring

/-- **Section 4 `C^2` 2D detail decay** (`O(h_{k+1}^2)`): for functions `u ∈ C^2([0, 1]^2)` with
second slice derivatives bounded by `B` (as in  and ),
the 2D detail coefficients satisfy `‖d^k‖ ≤ (8 * B * (2n)^2) * h_{k+1}^2` uniformly for
`ord ∈ {deg1, deg3, deg5}`. -/
theorem interp2D_detailMap_norm_le_of_contDiffOn_two (ord : InterpOrder) (J₀ : ℕ)
    (hJ : ord.deg ≤ J₀) {k L : ℕ} (hkL : k + 1 ≤ L) {u : ℝ × ℝ → ℝ} {B : ℝ}
    (hu : ContDiffOn ℝ (2 : ℕ) u (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hBx : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin 2 (fun t ↦ u (t, y)) (Set.Icc (0 : ℝ) 1) x| ≤ B)
    (hBy : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin 2 (fun t ↦ u (x, t)) (Set.Icc (0 : ℝ) 1) y| ≤ B) :
    ‖(interp2DMRF ord J₀ hJ).detailMap k L hkL (interp2DEval J₀ L u)‖ ≤
      (8 * B * (2 * ord.deg : ℝ) ^ 2) * (gridStep J₀ (k + 1)) ^ 2 := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans
    (hBx 0 (Set.left_mem_Icc.mpr zero_le_one) 0 (Set.left_mem_Icc.mpr zero_le_one))
  have hk1 := (gridStep_pos (lt_of_lt_of_le ord.deg_pos hJ) (k + 1)).le
  let C : ℝ := (2 * B * (2 * ord.deg : ℝ) ^ 2) * (gridStep J₀ (k + 1)) ^ 2
  have hCx : ∀ b : Fin (gridCount J₀ (k + 1) + 1),
      ‖(interp1DMRF ord J₀ hJ).detailMap k (k + 1) le_rfl
        (fun a ↦ u (gridPoint J₀ (k + 1) a, gridPoint J₀ (k + 1) b))‖ ≤ C := fun b ↦ by
    have hb := gridPoint_mem_Icc J₀ (k + 1) b
    exact interp1D_detailMap_norm_le_of_contDiffOn_two ord J₀ hJ le_rfl
      (hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ ht ↦ ⟨ht, hb⟩) (hBx _ hb)
  have hCy : ∀ i : Fin (gridCount J₀ k + 1),
      ‖(interp1DMRF ord J₀ hJ).detailMap k (k + 1) le_rfl
        (fun b ↦ u (gridPoint J₀ k i, gridPoint J₀ (k + 1) b))‖ ≤ C := fun i ↦ by
    have hi := gridPoint_mem_Icc J₀ k i
    exact interp1D_detailMap_norm_le_of_contDiffOn_two ord J₀ hJ le_rfl
      (hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ ht ↦ ⟨hi, ht⟩) (hBy _ hi)
  refine (interp2D_detailMap_norm_le_of_slice_bounds ord J₀ hJ hkL
    (by positivity) hCx hCy).trans_eq ?_
  dsimp [C]; ring

end DetailDecay

end Papers.arxiv_2207_12136
