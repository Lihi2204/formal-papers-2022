module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Jian, Zhang Bangzhong, Li Jinlin,
   "Iterative Complexity and Its Applications of Linearized Generalized Alternating Direction
   Method of Multipliers with Multi-block Case", arXiv:2204.08273 (v1),
   https://arxiv.org/abs/2204.08273v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Linearized Generalized ADMM (Multi-Block): Definitions, Variational Form, and Matrix Identities

Foundational definitions, variational inequality reformulation, block matrices
`G₁`, `Q`, `M`, `H`, `N`, and Lemma 2.1 for He–Zhang–Li (`arXiv:2204.08273v1`).

## Main declarations

* **Block vector embedding and quadratic forms**: `RIdx`, `WIdx`, `UVar`, `WVar`, `toBlockVec`,
  `wPairing`, `quadForm`, `quadForm_sub_identity`, `dot_sub_mulVec_sub_eq`.
* **Optimization problem and VI formulation**: `primalConstraintSet`, `viConstraintSet`,
  `totalObj`, `IsProblemMin`, `viMap`, `IsVISol`, `wPairing_sub_viMap_eq_zero`,
  `IsVISol.isProblemMin`, `isVISol_of_lagrangeMultiplier`.
* **Block matrices and Lemma 2.1 (repaired)**: `matG₁`, `matQ`, `matM`, `matH`, `matN`,
  `matQ_eq_matH_mul_matM`, `matH_isSymm`, `matH_posDef_iff`, `matH_posDef`,
  `matQ_transpose_add_matQ_sub`, `matN_isSymm`, `matN_posDef_iff`, `matN_posDef`,
  `posDef_diag_of_matG₁_posDef`, `matG₁_posDef_of_twoBlock_bound`,
  `matG₁_posDef_of_twoBlock_frobNorm`.

## Source correspondence

`LGADMM-template.tex`:
- Section 1, eq. (1): `primalConstraintSet`, `totalObj`, `IsProblemMin`.
- Section 2, eqs. (7)–(9): `viConstraintSet`, `viMap`, `IsVISol`, `IsVISol.isProblemMin`.
- Section 2, eqs. (10)–(12), 2-block `G₁` norm condition, and Lemma 2.1: `matG₁`, `matQ`, `matM`,
  `matH`, `matN`, `matQ_eq_matH_mul_matM`, `matH_posDef_iff`, `matN_posDef_iff`,
  `matG₁_posDef_of_twoBlock_bound`, `matG₁_posDef_of_twoBlock_frobNorm`.

## Formalization Notes

Lemma 2.1 (II)–(III) in the preprint assumes only `P_m + (ρ / γ) A_mᵀ A_m ≻ 0`. By Schur
complement, `H ≻ 0` holds iff `G₁ ≻ 0` and `P_m + ρ (2 - γ) A_mᵀ A_m ≻ 0`, and `N ≻ 0` holds
iff `G₁ ≻ 0` and `P_m ≻ 0` (for `ρ > 0`, `γ ∈ (0, 2)`). Also, the Section 2 claim that a
solution of (1) automatically yields a VI solution requires a constraint qualification (such as
existence of a Lagrange multiplier); see `Errata.lean`.
-/

noncomputable section

open Matrix Set Topology

namespace Papers.arxiv_2204_08273

/-! ### Block index types and Euclidean equivalence -/

section BlockIndices

@[expose] public section

/-- Index type for the first `r = m - 1` parallel primal blocks. -/
abbrev RIdx (r : ℕ) (J : Fin (r + 1) → Type*) : Type _ :=
  (i : Fin r) × J i.castSucc

/-- Full primal-dual block index type `((i : Fin r) × J i) ⊕ (J (Fin.last r) ⊕ L)`. -/
abbrev WIdx (r : ℕ) (J : Fin (r + 1) → Type*) (L : Type*) : Type _ :=
  RIdx r J ⊕ (J (Fin.last r) ⊕ L)

/-- Primal variable space `((i : Fin (r + 1)) → (J i → ℝ))`. -/
abbrev UVar (r : ℕ) (J : Fin (r + 1) → Type*) : Type _ :=
  (i : Fin (r + 1)) → (J i → ℝ)

/-- Primal-dual variable space `w = (x₁, ..., x_m, y)`. -/
abbrev WVar (r : ℕ) (J : Fin (r + 1) → Type*) (L : Type*) : Type _ :=
  UVar r J × (L → ℝ)

end

end BlockIndices

public section

section Equivalence

variable {r : ℕ} {J : Fin (r + 1) → Type*} {L : Type*}

/-- Linear equivalence flattening `w = (u, y) : WVar r J L` to `WIdx r J L → ℝ`. -/
def toBlockVec : WVar r J L ≃ₗ[ℝ] (WIdx r J L → ℝ) where
  toFun w := Sum.elim (fun p : RIdx r J ↦ w.1 p.1.castSucc p.2)
    (Sum.elim (w.1 (Fin.last r)) w.2)
  invFun v :=
    (Fin.snoc (α := fun i : Fin (r + 1) ↦ J i → ℝ)
      (fun i : Fin r ↦ fun j : J i.castSucc ↦ v (Sum.inl ⟨i, j⟩))
      (fun j ↦ v (Sum.inr (Sum.inl j))),
     fun l ↦ v (Sum.inr (Sum.inr l)))
  left_inv w := by
    refine Prod.ext (funext fun k ↦ ?_) (funext fun l ↦ rfl)
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · ext j; simp
    · ext j; simp
  right_inv v := by
    ext x
    rcases x with ⟨i, j⟩ | (j | l) <;> simp
  map_add' w₁ w₂ := by
    ext x
    rcases x with ⟨i, j⟩ | (j | l) <;> simp
  map_smul' c w := by
    ext x
    rcases x with ⟨i, j⟩ | (j | l) <;> simp

@[simp]
theorem toBlockVec_apply_inl (w : WVar r J L) (i : Fin r) (j : J i.castSucc) :
    toBlockVec w (Sum.inl ⟨i, j⟩) = w.1 i.castSucc j := by
  rw [toBlockVec]; rfl

@[simp]
theorem toBlockVec_apply_inr_inl (w : WVar r J L) (j : J (Fin.last r)) :
    toBlockVec w (Sum.inr (Sum.inl j)) = w.1 (Fin.last r) j := by
  rw [toBlockVec]; rfl

@[simp]
theorem toBlockVec_apply_inr_inr (w : WVar r J L) (l : L) :
    toBlockVec w (Sum.inr (Sum.inr l)) = w.2 l := by
  rw [toBlockVec]; rfl

@[simp]
theorem toBlockVec_symm_apply_castSucc (v : WIdx r J L → ℝ) (i : Fin r) (j : J i.castSucc) :
    (toBlockVec.symm v).1 i.castSucc j = v (Sum.inl ⟨i, j⟩) := by
  have h0 : (toBlockVec.symm v).1 =
      Fin.snoc (α := fun k : Fin (r + 1) ↦ J k → ℝ)
        (fun i' : Fin r ↦ fun j' : J i'.castSucc ↦ v (Sum.inl ⟨i', j'⟩))
        (fun j' ↦ v (Sum.inr (Sum.inl j'))) := by
    rw [toBlockVec]; rfl
  rw [h0, Fin.snoc_castSucc]

@[simp]
theorem toBlockVec_symm_apply_last (v : WIdx r J L → ℝ) (j : J (Fin.last r)) :
    (toBlockVec.symm v).1 (Fin.last r) j = v (Sum.inr (Sum.inl j)) := by
  have h0 : (toBlockVec.symm v).1 =
      Fin.snoc (α := fun k : Fin (r + 1) ↦ J k → ℝ)
        (fun i' : Fin r ↦ fun j' : J i'.castSucc ↦ v (Sum.inl ⟨i', j'⟩))
        (fun j' ↦ v (Sum.inr (Sum.inl j'))) := by
    rw [toBlockVec]; rfl
  rw [h0, Fin.snoc_last]

@[simp]
theorem toBlockVec_symm_apply_snd (v : WIdx r J L → ℝ) (l : L) :
    (toBlockVec.symm v).2 l = v (Sum.inr (Sum.inr l)) := by
  rw [toBlockVec]; rfl

/-- Euclidean inner product `(w₁, w₂) ↦ ∑ i, w₁.1 i ⬝ᵥ w₂.1 i + w₁.2 ⬝ᵥ w₂.2` on `WVar`. -/
def wPairing [∀ i, Fintype (J i)] [Fintype L] (w₁ w₂ : WVar r J L) : ℝ :=
  (∑ i : Fin (r + 1), w₁.1 i ⬝ᵥ w₂.1 i) + w₁.2 ⬝ᵥ w₂.2

theorem wPairing_def [∀ i, Fintype (J i)] [Fintype L] (w₁ w₂ : WVar r J L) :
    wPairing w₁ w₂ = (∑ i : Fin (r + 1), w₁.1 i ⬝ᵥ w₂.1 i) + w₁.2 ⬝ᵥ w₂.2 := by
  rw [wPairing]

/-- Symmetry of the primal-dual inner product `wPairing`. -/
theorem wPairing_comm [∀ i, Fintype (J i)] [Fintype L] (w₁ w₂ : WVar r J L) :
    wPairing w₁ w₂ = wPairing w₂ w₁ := by
  simp only [wPairing_def, dotProduct_comm]

/-- Left additivity of `wPairing`. -/
theorem wPairing_add_left [∀ i, Fintype (J i)] [Fintype L] (w₁ w₂ w₃ : WVar r J L) :
    wPairing (w₁ + w₂) w₃ = wPairing w₁ w₃ + wPairing w₂ w₃ := by
  simp only [wPairing_def, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_dotProduct,
    Finset.sum_add_distrib]
  ring

/-- Left subtraction compatibility of `wPairing`. -/
theorem wPairing_sub_left [∀ i, Fintype (J i)] [Fintype L] (w₁ w₂ w₃ : WVar r J L) :
    wPairing (w₁ - w₂) w₃ = wPairing w₁ w₃ - wPairing w₂ w₃ := by
  simp only [wPairing_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_dotProduct,
    Finset.sum_sub_distrib]
  ring

/-- Left scalar linearity of `wPairing`. -/
theorem wPairing_smul_left [∀ i, Fintype (J i)] [Fintype L] (c : ℝ) (w₁ w₂ : WVar r J L) :
    wPairing (c • w₁) w₂ = c * wPairing w₁ w₂ := by
  simp only [wPairing_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_dotProduct,
    smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Identification of `wPairing` with the Euclidean dot product under `toBlockVec`. -/
theorem wPairing_eq_dotProduct [∀ i, Fintype (J i)] [Fintype L] (w₁ w₂ : WVar r J L) :
    wPairing w₁ w₂ = toBlockVec w₁ ⬝ᵥ toBlockVec w₂ := by
  rw [wPairing_def, Fin.sum_univ_castSucc (f := fun i : Fin (r + 1) ↦ w₁.1 i ⬝ᵥ w₂.1 i)]
  have hrhs : toBlockVec w₁ ⬝ᵥ toBlockVec w₂ =
      (∑ i : Fin r, w₁.1 i.castSucc ⬝ᵥ w₂.1 i.castSucc) +
        (w₁.1 (Fin.last r) ⬝ᵥ w₂.1 (Fin.last r) + w₁.2 ⬝ᵥ w₂.2) := by
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
    refine congr_arg₂ (· + ·) ?_ ?_
    · rw [Fintype.sum_sigma]
      simp only [toBlockVec_apply_inl, dotProduct]
    · simp only [dotProduct, toBlockVec_apply_inr_inl, toBlockVec_apply_inr_inr]
  rw [hrhs, add_assoc]

/-- Matrix quadratic form `quadForm M v := v ⬝ᵥ (M *ᵥ v)` on finite-dimensional vectors. -/
def quadForm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  v ⬝ᵥ (M *ᵥ v)

theorem quadForm_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm M v = v ⬝ᵥ (M *ᵥ v) := by
  rw [quadForm]

@[simp]
theorem quadForm_zero_vec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    quadForm M 0 = 0 := by
  simp [quadForm_def]

@[simp]
theorem quadForm_neg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm M (-v) = quadForm M v := by
  simp [quadForm_def, mulVec_neg]

/-- Quadratic scaling identity `quadForm M (c • v) = c ^ 2 * quadForm M v`. -/
theorem quadForm_smul {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (c : ℝ) (v : ι → ℝ) :
    quadForm M (c • v) = c ^ 2 * quadForm M v := by
  simp only [quadForm_def, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Nonnegativity of `quadForm M` when `M` is positive semidefinite. -/
theorem quadForm_nonneg_of_posSemidef {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (v : ι → ℝ) : 0 ≤ quadForm M v := by
  simpa [quadForm_def] using hM.dotProduct_mulVec_nonneg v

/-- Strict positivity of `quadForm M v` for nonzero `v` when `M` is positive definite. -/
theorem quadForm_pos_of_posDef {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) {v : ι → ℝ} (hv : v ≠ 0) : 0 < quadForm M v := by
  simpa [quadForm_def] using hM.dotProduct_mulVec_pos hv

/-- Zero-characterization `quadForm M v = 0 ↔ v = 0` for positive definite `M`. -/
theorem quadForm_eq_zero_iff_of_posDef {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (v : ι → ℝ) : quadForm M v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hv
  exact (quadForm_pos_of_posDef hM hv).ne' h

/-- Polarization identity for `quadForm M (u - v)` when `M` is symmetric. -/
theorem quadForm_sub_identity {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (u v : ι → ℝ) :
    quadForm M (u - v) = quadForm M u - 2 * (u ⬝ᵥ (M *ᵥ v)) + quadForm M v := by
  have hsym : v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]
  simp only [quadForm_def, mulVec_sub, sub_dotProduct, dotProduct_sub]
  linarith

/-- Polarization identity for `quadForm M (u + v)` when `M` is symmetric. -/
theorem quadForm_add_identity {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (u v : ι → ℝ) :
    quadForm M (u + v) = quadForm M u + 2 * (u ⬝ᵥ (M *ᵥ v)) + quadForm M v := by
  simpa [sub_eq_add_neg, mulVec_neg, dotProduct_neg] using quadForm_sub_identity hM u (-v)

/-- Difference-of-squares polarization identity for symmetric `M`. -/
theorem quadForm_diff_sq_identity {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (c d : ι → ℝ) :
    quadForm M c - quadForm M d = 2 * (c ⬝ᵥ (M *ᵥ (c - d))) - quadForm M (c - d) := by
  have h1 := quadForm_sub_identity hM c d
  have hsym : d ⬝ᵥ (M *ᵥ c) = c ⬝ᵥ (M *ᵥ d) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]
  simp only [quadForm_def, mulVec_sub, dotProduct_sub] at h1 ⊢
  linarith

/-- Four-point bilinear-to-quadratic identity `(a - b)ᵀ M (c - d)` for symmetric `M`. -/
theorem dot_sub_mulVec_sub_eq {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (a b c d : ι → ℝ) :
    (a - b) ⬝ᵥ (M *ᵥ (c - d)) =
      (1 / 2 : ℝ) * (quadForm M (a - d) - quadForm M (a - c) +
        quadForm M (c - b) - quadForm M (d - b)) := by
  have had := quadForm_sub_identity hM a d
  have hac := quadForm_sub_identity hM a c
  have hcb := quadForm_sub_identity hM c b
  have hdb := quadForm_sub_identity hM d b
  have hsym : ∀ x y : ι → ℝ, y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := fun x y ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]
  simp only [sub_dotProduct, dotProduct_sub, mulVec_sub, hsym b c, hsym b d] at had hac hcb hdb ⊢
  linarith

end Equivalence

/-! ### Problem (1) and Variational Inequality (7)–(9) -/

section ProblemAndVI

variable {r : ℕ} {J : Fin (r + 1) → Type*} {L : Type*}

/-- Primal feasible constraint box `𝒳 = ∏ i, X i`. -/
def primalConstraintSet (X : (i : Fin (r + 1)) → Set (J i → ℝ)) : Set (UVar r J) :=
  {u | ∀ i, u i ∈ X i}

theorem mem_primalConstraintSet_iff {X : (i : Fin (r + 1)) → Set (J i → ℝ)} {u : UVar r J} :
    u ∈ primalConstraintSet X ↔ ∀ i, u i ∈ X i := by
  rw [primalConstraintSet]; rfl

/-- Convexity of `primalConstraintSet X` when each block constraint set `X i` is convex. -/
theorem convex_primalConstraintSet {X : (i : Fin (r + 1)) → Set (J i → ℝ)}
    (hX : ∀ i, Convex ℝ (X i)) : Convex ℝ (primalConstraintSet X) := by
  intro u hu v hv a b ha hb hab i
  have hui : u i ∈ X i := mem_primalConstraintSet_iff.mp hu i
  have hvi : v i ∈ X i := mem_primalConstraintSet_iff.mp hv i
  exact hX i hui hvi ha hb hab

/-- Closedness of `primalConstraintSet X` when each block constraint set `X i` is closed. -/
theorem isClosed_primalConstraintSet {X : (i : Fin (r + 1)) → Set (J i → ℝ)}
    (hX : ∀ i, IsClosed (X i)) : IsClosed (primalConstraintSet X) := by
  have heq : primalConstraintSet X = ⋂ i, {u : UVar r J | u i ∈ X i} := by
    ext u
    simp [mem_primalConstraintSet_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ (hX i).preimage (continuous_apply i)

/-- Variational inequality domain `𝒲 = 𝒳 × ℝ^ℓ`. -/
def viConstraintSet (X : (i : Fin (r + 1)) → Set (J i → ℝ)) : Set (WVar r J L) :=
  {w | ∀ i, w.1 i ∈ X i}

@[simp]
theorem mem_viConstraintSet_iff {X : (i : Fin (r + 1)) → Set (J i → ℝ)} {w : WVar r J L} :
    w ∈ viConstraintSet X ↔ ∀ i, w.1 i ∈ X i := by
  rw [viConstraintSet]; rfl

/-- Convexity of `viConstraintSet X` when each block constraint set `X i` is convex. -/
theorem convex_viConstraintSet {X : (i : Fin (r + 1)) → Set (J i → ℝ)}
    (hX : ∀ i, Convex ℝ (X i)) : Convex ℝ (viConstraintSet (L := L) X) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_viConstraintSet_iff] at hw₁ hw₂ ⊢
  intro i
  exact hX i (hw₁ i) (hw₂ i) ha hb hab

/-- Closedness of `viConstraintSet X` when each block constraint set `X i` is closed. -/
theorem isClosed_viConstraintSet {X : (i : Fin (r + 1)) → Set (J i → ℝ)}
    (hX : ∀ i, IsClosed (X i)) : IsClosed (viConstraintSet (L := L) X) := by
  have heq : viConstraintSet (L := L) X =
      (fun w : WVar r J L ↦ w.1) ⁻¹' primalConstraintSet X := by
    ext w
    simp [mem_viConstraintSet_iff, mem_primalConstraintSet_iff]
  rw [heq]
  exact (isClosed_primalConstraintSet hX).preimage continuous_fst

/-- Separable objective `ϑ(u) = ∑ i, ϑ i (u i)`. -/
def totalObj (ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ) (u : UVar r J) : ℝ :=
  ∑ i : Fin (r + 1), ϑ i (u i)

theorem totalObj_def (ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ) (u : UVar r J) :
    totalObj ϑ u = ∑ i : Fin (r + 1), ϑ i (u i) := by
  rw [totalObj]

/-- Convexity of the separable sum objective `totalObj ϑ` on `Set.univ`. -/
theorem convexOn_totalObj {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ}
    (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i)) : ConvexOn ℝ Set.univ (totalObj ϑ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [totalObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (hϑ i).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Continuity of `totalObj ϑ` when each block objective `ϑ i` is convex on `Set.univ` over a
finite index type `J i`. -/
theorem continuous_totalObj [∀ i, Finite (J i)]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i)) :
    Continuous (totalObj ϑ) := by
  classical
  have heq : totalObj ϑ = fun u ↦ ∑ i : Fin (r + 1), ϑ i (u i) := funext (totalObj_def ϑ)
  rw [heq]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  let _ : Fintype (J i) := Fintype.ofFinite (J i)
  have hconv : ConvexOn ℝ Set.univ (fun v : EuclideanSpace ℝ (J i) ↦ ϑ i v.ofLp) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    exact (hϑ i).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hcontLp : Continuous (fun v : EuclideanSpace ℝ (J i) ↦ ϑ i v.ofLp) :=
    continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  have hcont : Continuous (ϑ i) := by
    have hcomp := hcontLp.comp (EuclideanSpace.equiv (J i) ℝ).symm.continuous
    convert hcomp
    ext x
    simp
  exact hcont.comp (continuous_apply i)

/-- Global optimality for the multi-block separable constrained minimization problem. -/
def IsProblemMin [∀ i, Fintype (J i)]
    (ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ)
    (X : (i : Fin (r + 1)) → Set (J i → ℝ))
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ) (u : UVar r J) : Prop :=
  u ∈ primalConstraintSet X ∧ (∑ i : Fin (r + 1), A i *ᵥ u i = b) ∧
    ∀ u' ∈ primalConstraintSet X, (∑ i : Fin (r + 1), A i *ᵥ u' i = b) →
      totalObj ϑ u ≤ totalObj ϑ u'

theorem isProblemMin_iff [∀ i, Fintype (J i)]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ}
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)}
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ} {u : UVar r J} :
    IsProblemMin ϑ X A b u ↔
      (∀ i, u i ∈ X i) ∧ (∑ i : Fin (r + 1), A i *ᵥ u i = b) ∧
        ∀ u', (∀ i, u' i ∈ X i) → (∑ i : Fin (r + 1), A i *ᵥ u' i = b) →
          totalObj ϑ u ≤ totalObj ϑ u' := by
  rw [IsProblemMin]
  simp only [mem_primalConstraintSet_iff]

/-- Affine skew-symmetric variational-inequality mapping
`ℱ(w) = (-(Aᵢᵀ y)ᵢ, ∑ᵢ Aᵢ xᵢ - b)`. -/
def viMap [∀ i, Fintype (J i)] [Fintype L] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ)
    (b : L → ℝ) (w : WVar r J L) : WVar r J L :=
  (fun i ↦ -(A i)ᵀ *ᵥ w.2, (∑ i : Fin (r + 1), A i *ᵥ w.1 i) - b)

@[simp]
theorem viMap_fst [∀ i, Fintype (J i)] [Fintype L] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ)
    (b : L → ℝ) (w : WVar r J L) (i : Fin (r + 1)) :
    (viMap A b w).1 i = -(A i)ᵀ *ᵥ w.2 := by
  rw [viMap]

@[simp]
theorem viMap_snd [∀ i, Fintype (J i)] [Fintype L] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ)
    (b : L → ℝ) (w : WVar r J L) :
    (viMap A b w).2 = (∑ i : Fin (r + 1), A i *ᵥ w.1 i) - b := by
  rw [viMap]

/-- Continuity of the affine variational-inequality operator `viMap A b`. -/
theorem continuous_viMap [∀ i, Fintype (J i)] [Fintype L]
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ) :
    Continuous (viMap A b) := by
  have heq : viMap A b =
      fun w : WVar r J L ↦ (fun i ↦ -(A i)ᵀ *ᵥ w.2, (∑ i : Fin (r + 1), A i *ᵥ w.1 i) - b) := by
    ext1 w; simp [viMap]
  rw [heq]
  refine Continuous.prodMk (continuous_pi fun i ↦ ?_) ?_
  · exact Continuous.matrix_mulVec continuous_const continuous_snd
  · refine Continuous.sub (continuous_finsetSum _ fun i _ ↦ ?_) continuous_const
    exact Continuous.matrix_mulVec continuous_const ((continuous_apply i).comp continuous_fst)

/-- Skew-symmetry / monotonicity identity `(w₁ - w₂)ᵀ (ℱ(w₁) - ℱ(w₂)) = 0`. -/
theorem wPairing_sub_viMap_eq_zero [∀ i, Fintype (J i)] [Fintype L]
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ) (w₁ w₂ : WVar r J L) :
    wPairing (w₁ - w₂) (viMap A b w₁ - viMap A b w₂) = 0 := by
  rw [wPairing_def]
  have h1 : ∀ i : Fin (r + 1),
      (w₁.1 i - w₂.1 i) ⬝ᵥ (-(A i)ᵀ *ᵥ w₁.2 - -(A i)ᵀ *ᵥ w₂.2) =
        -((w₁.2 - w₂.2) ⬝ᵥ (A i *ᵥ (w₁.1 i - w₂.1 i))) := fun i ↦ by
    rw [← Matrix.mulVec_sub, neg_mulVec, dotProduct_neg, dotProduct_mulVec,
      ← mulVec_transpose, Matrix.transpose_transpose, dotProduct_comm]
  have h2 : (w₁.2 - w₂.2) ⬝ᵥ
      (((∑ i : Fin (r + 1), A i *ᵥ w₁.1 i) - b) - ((∑ i : Fin (r + 1), A i *ᵥ w₂.1 i) - b)) =
      ∑ i : Fin (r + 1), (w₁.2 - w₂.2) ⬝ᵥ (A i *ᵥ (w₁.1 i - w₂.1 i)) := by
    rw [show ((∑ i : Fin (r + 1), A i *ᵥ w₁.1 i) - b) -
          ((∑ i : Fin (r + 1), A i *ᵥ w₂.1 i) - b) =
        ∑ i : Fin (r + 1), A i *ᵥ (w₁.1 i - w₂.1 i) by
      simp only [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, mulVec_sub]]
    exact dotProduct_sum _ _ _
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, viMap_fst, viMap_snd, h1, h2,
    Finset.sum_neg_distrib, neg_add_cancel]

/-- Monotonicity of `viMap`: `0 ≤ (w₁ - w₂)ᵀ (ℱ(w₁) - ℱ(w₂))`. -/
theorem wPairing_sub_viMap_nonneg [∀ i, Fintype (J i)] [Fintype L]
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ) (w₁ w₂ : WVar r J L) :
    0 ≤ wPairing (w₁ - w₂) (viMap A b w₁ - viMap A b w₂) := by
  rw [wPairing_sub_viMap_eq_zero]

/-- Solution predicate for the mixed variational inequality `VI(𝒲, ℱ, ϑ)`. -/
def IsVISol [∀ i, Fintype (J i)] [Fintype L] (ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ)
    (X : (i : Fin (r + 1)) → Set (J i → ℝ))
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ) (w : WVar r J L) : Prop :=
  w ∈ viConstraintSet X ∧
    ∀ w' ∈ viConstraintSet X,
      0 ≤ totalObj ϑ w'.1 - totalObj ϑ w.1 + wPairing (w' - w) (viMap A b w)

theorem isVISol_iff [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ}
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)}
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ} {w : WVar r J L} :
    IsVISol ϑ X A b w ↔
      (∀ i, w.1 i ∈ X i) ∧
        ∀ w' : WVar r J L, (∀ i, w'.1 i ∈ X i) →
          0 ≤ totalObj ϑ w'.1 - totalObj ϑ w.1 + wPairing (w' - w) (viMap A b w) := by
  rw [IsVISol]
  simp only [mem_viConstraintSet_iff]

/-- Every solution `w = (u, y)` of `VI(𝒲, ℱ, ϑ)` satisfies primal feasibility `∑ᵢ Aᵢ uᵢ = b`
and global optimality `IsProblemMin ϑ X A b u`. -/
theorem IsVISol.isProblemMin [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ}
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)}
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ} {w : WVar r J L}
    (hw : IsVISol ϑ X A b w) : IsProblemMin ϑ X A b w.1 := by
  rw [isVISol_iff] at hw
  rw [isProblemMin_iff]
  set res : L → ℝ := (∑ i : Fin (r + 1), A i *ᵥ w.1 i) - b
  have hres_le : res ⬝ᵥ res ≤ 0 := by
    have htest := hw.2 (w.1, w.2 - res) hw.1
    simp only [wPairing_def, Prod.fst_sub, Prod.snd_sub, sub_self, Pi.zero_apply,
      zero_dotProduct, Finset.sum_const_zero, zero_add, viMap_snd,
      sub_sub_cancel_left, neg_dotProduct] at htest
    linarith
  have hres_ge : 0 ≤ res ⬝ᵥ res :=
    Finset.sum_nonneg fun l _ ↦ mul_self_nonneg (res l)
  have hres0 : res = 0 :=
    dotProduct_self_eq_zero.mp (le_antisymm hres_le hres_ge)
  have hfeas : ∑ i : Fin (r + 1), A i *ᵥ w.1 i = b := sub_eq_zero.mp hres0
  refine ⟨hw.1, hfeas, fun u' hu' hfeas' ↦ ?_⟩
  have htest := hw.2 (u', w.2) hu'
  simp only [wPairing_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_self,
    zero_dotProduct, add_zero, viMap_fst] at htest
  have hcross : (∑ i : Fin (r + 1), (u' i - w.1 i) ⬝ᵥ (-(A i)ᵀ *ᵥ w.2)) = 0 := by
    have hsum : ∀ i, (u' i - w.1 i) ⬝ᵥ (-(A i)ᵀ *ᵥ w.2) =
        -(w.2 ⬝ᵥ (A i *ᵥ u' i - A i *ᵥ w.1 i)) := fun i ↦ by
      rw [neg_mulVec, dotProduct_neg, dotProduct_mulVec, ← mulVec_transpose,
        Matrix.transpose_transpose, mulVec_sub, dotProduct_comm]
    simp_rw [hsum, Finset.sum_neg_distrib, ← dotProduct_sum, Finset.sum_sub_distrib]
    rw [hfeas', hfeas, sub_self, dotProduct_zero, neg_zero]
  linarith

/-- Converse KKT sufficiency: a feasible `u*` with a dual multiplier `y*` minimizing the
Lagrangian `ϑ(u) - ⟨y*, ∑ᵢ Aᵢ uᵢ - b⟩` over `𝒳` gives a solution `(u*, y*)` of `VI(𝒲, ℱ, ϑ)`. -/
theorem isVISol_of_lagrangeMultiplier [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ}
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)}
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {u : UVar r J} {y : L → ℝ}
    (hu : u ∈ primalConstraintSet X)
    (hfeas : ∑ i : Fin (r + 1), A i *ᵥ u i = b)
    (hlag : ∀ u' ∈ primalConstraintSet X,
      0 ≤ totalObj ϑ u' - totalObj ϑ u - y ⬝ᵥ (∑ i : Fin (r + 1), A i *ᵥ (u' i - u i))) :
    IsVISol ϑ X A b (u, y) := by
  rw [isVISol_iff]
  rw [mem_primalConstraintSet_iff] at hu
  refine ⟨hu, fun w' hw' ↦ ?_⟩
  have hl := hlag w'.1 (mem_primalConstraintSet_iff.mpr hw')
  have hcross : (∑ i : Fin (r + 1), (w'.1 i - u i) ⬝ᵥ (-(A i)ᵀ *ᵥ y)) =
      -(y ⬝ᵥ (∑ i : Fin (r + 1), A i *ᵥ (w'.1 i - u i))) := by
    have hterm : ∀ i, (w'.1 i - u i) ⬝ᵥ (-(A i)ᵀ *ᵥ y) = -(y ⬝ᵥ (A i *ᵥ (w'.1 i - u i))) :=
      fun i ↦ by
        rw [neg_mulVec, dotProduct_neg, dotProduct_mulVec, ← mulVec_transpose,
          Matrix.transpose_transpose, dotProduct_comm]
    simp_rw [hterm, Finset.sum_neg_distrib, ← dotProduct_sum]
  rw [wPairing_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, viMap_fst, viMap_snd, hfeas, sub_self,
    dotProduct_zero, add_zero, hcross] at hl ⊢
  linarith

end ProblemAndVI

/-! ### Block Matrices `G₁`, `Q`, `M`, `H`, `N` and Lemma 2.1 -/

section Matrices

variable {r : ℕ} {J : Fin (r + 1) → Type*} {L : Type*}

/-- Diagonal-and-coupling matrix `G₁` on `RIdx r J`: diagonal blocks `Pᵢ` (`i < r`) and
off-diagonal blocks `-ρ Aᵢᵀ A_{i'}`. -/
def matG₁ [Fintype L] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (ρ : ℝ)
    (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ) :
    Matrix (RIdx r J) (RIdx r J) ℝ :=
  Matrix.of fun ⟨i, j⟩ ⟨i', j'⟩ ↦
    if h : i = i' then P i.castSucc j (h ▸ j')
    else -(ρ * ((A i.castSucc)ᵀ * A i'.castSucc) j j')

private lemma matG₁_apply_diag [Fintype L] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (ρ : ℝ)
    (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ) (i : Fin r) (j j' : J i.castSucc) :
    matG₁ A ρ P ⟨i, j⟩ ⟨i, j'⟩ = P i.castSucc j j' := by
  simp [matG₁]

private lemma matG₁_apply_ne [Fintype L] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (ρ : ℝ)
    (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ)
    {i i' : Fin r} (h : i ≠ i') (j : J i.castSucc) (j' : J i'.castSucc) :
    matG₁ A ρ P ⟨i, j⟩ ⟨i', j'⟩ = -(ρ * ((A i.castSucc)ᵀ * A i'.castSucc) j j') := by
  simp [matG₁, h]

/-- Symmetry of the upper-left coupling block matrix `matG₁ A ρ P` when each `Pᵢ` (`i < r`) is
symmetric. -/
theorem matG₁_isSymm [Fintype L] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (ρ : ℝ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hP : ∀ i : Fin r, (P i.castSucc).IsSymm) :
    (matG₁ A ρ P).IsSymm := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  rw [transpose_apply]
  by_cases h : i = i'
  · subst h
    simpa [matG₁_apply_diag] using congr_arg (fun M : Matrix _ _ ℝ ↦ M j' j) (hP i).eq.symm
  · have h' : i' ≠ i := Ne.symm h
    rw [matG₁_apply_ne _ _ _ h', matG₁_apply_ne _ _ _ h]
    congr 2
    have ht : ((A i'.castSucc)ᵀ * A i.castSucc)ᵀ = (A i.castSucc)ᵀ * A i'.castSucc := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact congr_arg (fun M : Matrix _ _ ℝ ↦ M j j') ht

/-- Block-wise formula for `(matG₁ A ρ P *ᵥ v) ⟨i, j⟩`. -/
theorem matG₁_mulVec [∀ i, Fintype (J i)] [Fintype L]
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (ρ : ℝ)
    (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ)
    (v : RIdx r J → ℝ) (i : Fin r) (j : J i.castSucc) :
    (matG₁ A ρ P *ᵥ v) ⟨i, j⟩ =
      (P i.castSucc *ᵥ (fun j' ↦ v ⟨i, j'⟩)) j -
        ∑ i' ∈ Finset.univ.erase i,
          ρ * ((A i.castSucc)ᵀ *ᵥ (A i'.castSucc *ᵥ (fun j' ↦ v ⟨i', j'⟩))) j := by
  classical
  rw [mulVec, dotProduct, Fintype.sum_sigma,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag : (∑ j' : J i.castSucc, matG₁ A ρ P ⟨i, j⟩ ⟨i, j'⟩ * v ⟨i, j'⟩) =
      (P i.castSucc *ᵥ (fun j' ↦ v ⟨i, j'⟩)) j := by
    simp [mulVec, dotProduct, matG₁_apply_diag]
  have hoff : (∑ i' ∈ Finset.univ.erase i,
      ∑ j' : J i'.castSucc, matG₁ A ρ P ⟨i, j⟩ ⟨i', j'⟩ * v ⟨i', j'⟩) =
      -∑ i' ∈ Finset.univ.erase i,
        ρ * ((A i.castSucc)ᵀ *ᵥ (A i'.castSucc *ᵥ (fun j' ↦ v ⟨i', j'⟩))) j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i' hi' ↦ ?_
    have hne : i ≠ i' := (Finset.ne_of_mem_erase hi').symm
    simp_rw [matG₁_apply_ne A ρ P hne, neg_mul, Finset.sum_neg_distrib]
    congr 1
    have hmul : (((A i.castSucc)ᵀ * A i'.castSucc) *ᵥ (fun j' ↦ v ⟨i', j'⟩)) j =
        ((A i.castSucc)ᵀ *ᵥ (A i'.castSucc *ᵥ (fun j' ↦ v ⟨i', j'⟩))) j := by
      rw [Matrix.mulVec_mulVec]
    rw [← hmul]
    simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hdiag, hoff, sub_eq_add_neg]

/-- Lower-right `(x_m, y)` block of the variational matrix `Q`. -/
def matQ23 [Fintype L] (A_m : Matrix L (J (Fin.last r)) ℝ) (ρ γ : ℝ)
    (P_m : Matrix (J (Fin.last r)) (J (Fin.last r)) ℝ) :
    Matrix (J (Fin.last r) ⊕ L) (J (Fin.last r) ⊕ L) ℝ :=
  let _ : DecidableEq L := Classical.decEq _
  Matrix.fromBlocks (ρ • (A_mᵀ * A_m) + P_m) ((1 - γ) • A_mᵀ) (-A_m)
    ((1 / ρ) • (1 : Matrix L L ℝ))

/-- Full block matrix `Q = diag(G₁, Q₂₃)` appearing in the iterate VI inequality. -/
def matQ [Fintype L] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (ρ γ : ℝ)
    (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ) :
    Matrix (WIdx r J L) (WIdx r J L) ℝ :=
  Matrix.fromBlocks (matG₁ A ρ P) 0 0 (matQ23 (A (Fin.last r)) ρ γ (P (Fin.last r)))

/-- Lower-right `(x_m, y)` block of the update-relation matrix `M`. -/
def matM23 (A_m : Matrix L (J (Fin.last r)) ℝ) (ρ γ : ℝ) :
    Matrix (J (Fin.last r) ⊕ L) (J (Fin.last r) ⊕ L) ℝ :=
  let _ : DecidableEq (J (Fin.last r)) := Classical.decEq _
  let _ : DecidableEq L := Classical.decEq _
  Matrix.fromBlocks (1 : Matrix (J (Fin.last r)) (J (Fin.last r)) ℝ) 0
    (-(ρ • A_m)) (γ • (1 : Matrix L L ℝ))

/-- Full block matrix `M = diag(I, M₂₃)` relating `w^k - w^{k+1}` to `w^k - \bar{w}^k`. -/
def matM (A_m : Matrix L (J (Fin.last r)) ℝ) (ρ γ : ℝ) :
    Matrix (WIdx r J L) (WIdx r J L) ℝ :=
  let _ : DecidableEq (RIdx r J) := Classical.decEq _
  Matrix.fromBlocks (1 : Matrix (RIdx r J) (RIdx r J) ℝ) 0 0 (matM23 A_m ρ γ)

/-- Lower-right `(x_m, y)` block of the metric matrix `H`. -/
def matH23 [Fintype L] (A_m : Matrix L (J (Fin.last r)) ℝ) (ρ γ : ℝ)
    (P_m : Matrix (J (Fin.last r)) (J (Fin.last r)) ℝ) :
    Matrix (J (Fin.last r) ⊕ L) (J (Fin.last r) ⊕ L) ℝ :=
  let _ : DecidableEq L := Classical.decEq _
  Matrix.fromBlocks (P_m + (ρ / γ) • (A_mᵀ * A_m)) (((1 - γ) / γ) • A_mᵀ)
    (((1 - γ) / γ) • A_m) ((1 / (γ * ρ)) • (1 : Matrix L L ℝ))

/-- Full block metric matrix `H = diag(G₁, H₂₃)`. -/
def matH [Fintype L] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (ρ γ : ℝ)
    (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ) :
    Matrix (WIdx r J L) (WIdx r J L) ℝ :=
  Matrix.fromBlocks (matG₁ A ρ P) 0 0 (matH23 (A (Fin.last r)) ρ γ (P (Fin.last r)))

/-- Lower-right `(x_m, y)` block of `N := Qᵀ + Q - Mᵀ H M`. -/
def matN23 (ρ γ : ℝ) (P_m : Matrix (J (Fin.last r)) (J (Fin.last r)) ℝ) :
    Matrix (J (Fin.last r) ⊕ L) (J (Fin.last r) ⊕ L) ℝ :=
  let _ : DecidableEq L := Classical.decEq _
  Matrix.fromBlocks P_m 0 0 (((2 - γ) / ρ) • (1 : Matrix L L ℝ))

/-- Full block matrix `N = Qᵀ + Q - Mᵀ H M = diag(G₁, P_m, ((2 - γ) / ρ) I)`. -/
def matN [Fintype L] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (ρ γ : ℝ)
    (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ) :
    Matrix (WIdx r J L) (WIdx r J L) ℝ :=
  Matrix.fromBlocks (matG₁ A ρ P) 0 0 (matN23 (L := L) ρ γ (P (Fin.last r)))

theorem matQ_def [Fintype L] [DecidableEq L] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ)
    (ρ γ : ℝ) (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ) :
    matQ A ρ γ P = Matrix.fromBlocks (matG₁ A ρ P) 0 0
      (Matrix.fromBlocks (ρ • ((A (Fin.last r))ᵀ * A (Fin.last r)) + P (Fin.last r))
        ((1 - γ) • (A (Fin.last r))ᵀ) (-A (Fin.last r)) ((1 / ρ) • (1 : Matrix L L ℝ))) := by
  rw [matQ, matQ23]
  congr; exact Subsingleton.elim _ _

theorem matM_def [DecidableEq (RIdx r J)] [DecidableEq (J (Fin.last r))] [DecidableEq L]
    (A_m : Matrix L (J (Fin.last r)) ℝ) (ρ γ : ℝ) :
    matM (r := r) (J := J) A_m ρ γ =
      Matrix.fromBlocks (1 : Matrix (RIdx r J) (RIdx r J) ℝ) 0 0
        (Matrix.fromBlocks (1 : Matrix (J (Fin.last r)) (J (Fin.last r)) ℝ) 0
          (-(ρ • A_m)) (γ • (1 : Matrix L L ℝ))) := by
  rw [matM, matM23]
  congr
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

theorem matH_def [Fintype L] [DecidableEq L] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ)
    (ρ γ : ℝ) (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ) :
    matH A ρ γ P = Matrix.fromBlocks (matG₁ A ρ P) 0 0
      (Matrix.fromBlocks (P (Fin.last r) + (ρ / γ) • ((A (Fin.last r))ᵀ * A (Fin.last r)))
        (((1 - γ) / γ) • (A (Fin.last r))ᵀ) (((1 - γ) / γ) • A (Fin.last r))
        ((1 / (γ * ρ)) • (1 : Matrix L L ℝ))) := by
  rw [matH, matH23]
  congr; exact Subsingleton.elim _ _

theorem matN_def [Fintype L] [DecidableEq L] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ)
    (ρ γ : ℝ) (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ) :
    matN A ρ γ P = Matrix.fromBlocks (matG₁ A ρ P) 0 0
      (Matrix.fromBlocks (P (Fin.last r)) 0 0 (((2 - γ) / ρ) • (1 : Matrix L L ℝ))) := by
  rw [matN, matN23]
  congr; exact Subsingleton.elim _ _

/-- Matrix factorization `Q = H M` whenever `ρ ≠ 0` and `γ ≠ 0`. -/
theorem matQ_eq_matH_mul_matM [∀ i, Fintype (J i)] [Fintype L]
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) {ρ γ : ℝ}
    (hρ : ρ ≠ 0) (hγ : γ ≠ 0) (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ) :
    matQ A ρ γ P = matH A ρ γ P * matM (A (Fin.last r)) ρ γ := by
  classical
  rw [matQ, matH, matM, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
  congr 1
  rw [matQ23, matH23, matM23, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, Matrix.mul_neg,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.one_mul]
  congr 1
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    field_simp [hγ]
    ring
  · ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    field_simp [hγ]
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    field_simp [hγ, hρ]
    ring
  · ext i j
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> field_simp [hγ, hρ]

/-- Symmetry of the block metric matrix `matH A ρ γ P` when each `Pᵢ` is symmetric. -/
theorem matH_isSymm [Fintype L] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (ρ γ : ℝ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hP : ∀ i, (P i).IsSymm) :
    (matH A ρ γ P).IsSymm := by
  classical
  rw [matH, Matrix.IsSymm, Matrix.fromBlocks_transpose,
    (matG₁_isSymm A ρ fun i ↦ hP i.castSucc).eq]
  simp only [Matrix.transpose_zero]
  congr 1
  rw [matH23, Matrix.fromBlocks_transpose, Matrix.transpose_add, (hP (Fin.last r)).eq,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_transpose,
    Matrix.transpose_smul, Matrix.transpose_one]

/-- Block matrix contraction identity `Qᵀ + Q - Mᵀ H M = N` for `ρ ≠ 0`, `γ ≠ 0`, and
symmetric `P`. -/
theorem matQ_transpose_add_matQ_sub [∀ i, Fintype (J i)] [Fintype L]
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) {ρ γ : ℝ}
    (hρ : ρ ≠ 0) (hγ : γ ≠ 0) {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hP : ∀ i, (P i).IsSymm) :
    (matQ A ρ γ P)ᵀ + matQ A ρ γ P -
        (matM (A (Fin.last r)) ρ γ)ᵀ * matH A ρ γ P * matM (A (Fin.last r)) ρ γ =
      matN A ρ γ P := by
  classical
  rw [Matrix.mul_assoc, ← matQ_eq_matH_mul_matM A hρ hγ P]
  rw [matQ, matM, matN, Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose,
    (matG₁_isSymm A ρ fun i ↦ hP i.castSucc).eq]
  simp only [Matrix.transpose_zero, Matrix.transpose_one, Matrix.fromBlocks_add,
    Matrix.fromBlocks_multiply, sub_eq_add_neg, Matrix.fromBlocks_neg,
    Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hbot : (matQ23 (A (Fin.last r)) ρ γ (P (Fin.last r)))ᵀ +
      matQ23 (A (Fin.last r)) ρ γ (P (Fin.last r)) -
      (matM23 (A (Fin.last r)) ρ γ)ᵀ * matQ23 (A (Fin.last r)) ρ γ (P (Fin.last r)) =
      matN23 ρ γ (P (Fin.last r)) := by
    rw [matQ23, matM23, matN23]
    simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_add,
      Matrix.fromBlocks_multiply, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_neg, Matrix.transpose_one, Matrix.transpose_zero, (hP (Fin.last r)).eq,
      Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, zero_add]
    congr 1
    · ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    · ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.zero_apply, smul_eq_mul]
      field_simp [hρ]
      ring
    · ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul]
      field_simp [hρ]
      ring
    · ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply, smul_eq_mul]
      split_ifs <;> field_simp [hρ] <;> ring
  ext p q
  rcases p with p1 | p2 <;> rcases q with q1 | q2
  · simp
  · simp
  · simp
  · simpa [sub_eq_add_neg] using congr_fun (congr_fun hbot p2) q2

/-- Symmetry of the block matrix `matN A ρ γ P` when each `Pᵢ` is symmetric. -/
theorem matN_isSymm [Fintype L] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (ρ γ : ℝ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ} (hP : ∀ i, (P i).IsSymm) :
    (matN A ρ γ P).IsSymm := by
  classical
  rw [matN, Matrix.IsSymm, Matrix.fromBlocks_transpose,
    (matG₁_isSymm A ρ fun i ↦ hP i.castSucc).eq]
  simp only [Matrix.transpose_zero]
  congr 1
  rw [matN23, Matrix.fromBlocks_transpose, (hP (Fin.last r)).eq, Matrix.transpose_zero,
    Matrix.transpose_smul, Matrix.transpose_one]
  simp only [Matrix.transpose_zero]

/-- Schur-complement expansion of the quadratic form of `matH23`. -/
theorem quadForm_matH23_eq [Fintype (J (Fin.last r))] [Fintype L]
    (A_m : Matrix L (J (Fin.last r)) ℝ) {ρ γ : ℝ} (hρ : ρ ≠ 0) (hγ : γ ≠ 0)
    (P_m : Matrix (J (Fin.last r)) (J (Fin.last r)) ℝ)
    (u : J (Fin.last r) → ℝ) (z : L → ℝ) :
    quadForm (matH23 A_m ρ γ P_m) (Sum.elim u z) =
      quadForm (P_m + (ρ * (2 - γ)) • (A_mᵀ * A_m)) u +
        (1 / (γ * ρ)) * ((z + ((1 - γ) * ρ) • (A_m *ᵥ u)) ⬝ᵥ
          (z + ((1 - γ) * ρ) • (A_m *ᵥ u))) := by
  classical
  have h1 : (Sum.elim u z) ⬝ᵥ (matH23 A_m ρ γ P_m *ᵥ Sum.elim u z) =
      u ⬝ᵥ ((P_m + (ρ / γ) • (A_mᵀ * A_m)) *ᵥ u + (((1 - γ) / γ) • A_mᵀ) *ᵥ z) +
      z ⬝ᵥ ((((1 - γ) / γ) • A_m) *ᵥ u + ((1 / (γ * ρ)) • (1 : Matrix L L ℝ)) *ᵥ z) := by
    rw [matH23, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  have hnorm : (z + ((1 - γ) * ρ) • (A_m *ᵥ u)) ⬝ᵥ (z + ((1 - γ) * ρ) • (A_m *ᵥ u)) =
      z ⬝ᵥ z + 2 * ((1 - γ) * ρ) * (z ⬝ᵥ (A_m *ᵥ u)) +
        ((1 - γ) * ρ) ^ 2 * ((A_m *ᵥ u) ⬝ᵥ (A_m *ᵥ u)) := by
    have hcomm : (A_m *ᵥ u) ⬝ᵥ z = z ⬝ᵥ (A_m *ᵥ u) := dotProduct_comm _ _
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hcomm]
    ring
  rw [quadForm_def, h1, quadForm_def, hnorm]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    ← Matrix.mulVec_mulVec]
  have htz : u ⬝ᵥ (A_mᵀ *ᵥ z) = z ⬝ᵥ (A_m *ᵥ u) :=
    Matrix.dotProduct_transpose_mulVec A_m u z
  have hau : u ⬝ᵥ (A_mᵀ *ᵥ (A_m *ᵥ u)) = (A_m *ᵥ u) ⬝ᵥ (A_m *ᵥ u) :=
    Matrix.dotProduct_transpose_mulVec A_m u (A_m *ᵥ u)
  have hone : (((1 : Matrix L L ℝ) *ᵥ z)) = z := Matrix.one_mulVec z
  rw [hone, htz, hau]
  field_simp [hγ, hρ]
  ring

private lemma posDef_fromBlocks_diag_iff {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} :
    (Matrix.fromBlocks A 0 0 B).PosDef ↔ A.PosDef ∧ B.PosDef := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x hx ↦ ?_⟩
      · ext i j
        have hs := congr_fun (congr_fun h.isHermitian.eq (Sum.inl i)) (Sum.inl j)
        simpa using hs
      · have hx' : Sum.elim x (0 : β → ℝ) ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by
          simpa using congr_fun h0 (Sum.inl i))
        have hp := h.dotProduct_mulVec_pos hx'
        rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block] at hp
        simpa [Function.comp_def] using hp
    · rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun y hy ↦ ?_⟩
      · ext i j
        have hs := congr_fun (congr_fun h.isHermitian.eq (Sum.inr i)) (Sum.inr j)
        simpa using hs
      · have hy' : Sum.elim (0 : α → ℝ) y ≠ 0 := fun h0 ↦ hy (funext fun j ↦ by
          simpa using congr_fun h0 (Sum.inr j))
        have hp := h.dotProduct_mulVec_pos hy'
        rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block] at hp
        simpa [Function.comp_def] using hp
  · rintro ⟨hA, hB⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.fromBlocks_transpose, hA.isHermitian.isSymm.eq, hB.isHermitian.isSymm.eq]
      simp
    · rcases eq_or_ne (fun i ↦ v (Sum.inl i)) 0 with h1 | h1
      · have h2 : (fun j ↦ v (Sum.inr j)) ≠ 0 := fun h2 ↦ hv (funext fun
          | Sum.inl i => congr_fun h1 i
          | Sum.inr j => congr_fun h2 j)
        have hv' : v = Sum.elim (0 : α → ℝ) (fun j ↦ v (Sum.inr j)) := funext fun
          | Sum.inl i => congr_fun h1 i
          | Sum.inr j => rfl
        rw [hv', Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
        simpa [Function.comp_def] using hB.dotProduct_mulVec_pos h2
      · have hv' : v = Sum.elim (fun i ↦ v (Sum.inl i)) (fun j ↦ v (Sum.inr j)) := funext fun
          | Sum.inl _ => rfl
          | Sum.inr _ => rfl
        have hp1 := hA.dotProduct_mulVec_pos h1
        have hp2 := hB.posSemidef.dotProduct_mulVec_nonneg (fun j ↦ v (Sum.inr j))
        rw [hv', Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
        simp only [Matrix.zero_mulVec, add_zero, zero_add, star_trivial, Function.comp_def,
          Sum.elim_inl, Sum.elim_inr] at hp1 hp2 ⊢
        linarith

/-- Exact necessary and sufficient condition for `matH A ρ γ P` to be positive definite:
for `ρ > 0`, `γ > 0`, and symmetric `P`, `matH A ρ γ P` is positive definite if and only if
`matG₁ A ρ P` is positive definite and `P_m + ρ (2 - γ) A_mᵀ A_m` is positive definite. -/
theorem matH_posDef_iff [∀ i, Finite (J i)] [Fintype L]
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) {ρ γ : ℝ}
    (hρ : 0 < ρ) (hγ0 : 0 < γ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ} (hP : ∀ i, (P i).IsSymm) :
    (matH A ρ γ P).PosDef ↔
      (matG₁ A ρ P).PosDef ∧
        (P (Fin.last r) + (ρ * (2 - γ)) • ((A (Fin.last r))ᵀ * A (Fin.last r))).PosDef := by
  classical
  let _ : Fintype (J (Fin.last r)) := Fintype.ofFinite (J (Fin.last r))
  rw [matH, posDef_fromBlocks_diag_iff]
  refine and_congr_right fun _ ↦ ?_
  set A_m := A (Fin.last r)
  set P_m := P (Fin.last r)
  have hS_symm : (P_m + (ρ * (2 - γ)) • (A_mᵀ * A_m)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, (hP (Fin.last r)).eq, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hH23_symm : (matH23 A_m ρ γ P_m).IsSymm := by
    rw [matH23, Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_add,
      (hP (Fin.last r)).eq, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one]
  constructor
  · intro hH23
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hS_symm, fun u hu ↦ ?_⟩
    set z : L → ℝ := -(((1 - γ) * ρ) • (A_m *ᵥ u))
    have hv : Sum.elim u z ≠ 0 := fun h0 ↦ hu (funext fun i ↦ by
      simpa using congr_fun h0 (Sum.inl i))
    have hp := hH23.dotProduct_mulVec_pos hv
    have hq := quadForm_matH23_eq A_m hρ.ne' hγ0.ne' P_m u z
    simp only [quadForm_def] at hp hq
    simp only [z, neg_add_cancel, dotProduct_zero, mul_zero, add_zero] at hq
    simp only [star_trivial] at hp ⊢
    linarith
  · intro hS
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hH23_symm, fun v hv ↦ ?_⟩
    set u : J (Fin.last r) → ℝ := fun i ↦ v (Sum.inl i)
    set z : L → ℝ := fun l ↦ v (Sum.inr l)
    have hv' : v = Sum.elim u z := funext fun
      | Sum.inl _ => rfl
      | Sum.inr _ => rfl
    rw [hv']
    have hq := quadForm_matH23_eq A_m hρ.ne' hγ0.ne' P_m u z
    simp only [quadForm_def] at hq
    have hc : 0 < 1 / (γ * ρ) := div_pos zero_lt_one (mul_pos hγ0 hρ)
    simp only [star_trivial]
    rcases eq_or_ne u 0 with hu | hu
    · have hz : z ≠ 0 := fun hz ↦ hv (funext fun
        | Sum.inl i => congr_fun hu i
        | Sum.inr l => congr_fun hz l)
      rw [hq, hu, mulVec_zero, dotProduct_zero, mulVec_zero, smul_zero, add_zero, zero_add]
      exact mul_pos hc (Matrix.dotProduct_self_star_pos_iff.mpr hz)
    · have hp1 := hS.dotProduct_mulVec_pos hu
      have hp2 : 0 ≤ (1 / (γ * ρ)) *
          ((z + ((1 - γ) * ρ) • (A_m *ᵥ u)) ⬝ᵥ (z + ((1 - γ) * ρ) • (A_m *ᵥ u))) :=
        mul_nonneg hc.le (Finset.sum_nonneg fun l _ ↦ mul_self_nonneg _)
      simp only [star_trivial] at hp1
      linarith

/-- Sufficient condition for positive definiteness of `matH`: if `matG₁ A ρ P` is positive
definite, `P_m` is positive definite (or positive semidefinite with `A_m` injective), `ρ > 0`,
`γ ∈ (0, 2)`, and all `Pᵢ` are symmetric, then `matH A ρ γ P` is positive definite. -/
theorem matH_posDef [∀ i, Fintype (J i)] [Fintype L]
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) {ρ γ : ℝ}
    (hρ : 0 < ρ) (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ} (hP : ∀ i, (P i).IsSymm)
    (hG₁ : (matG₁ A ρ P).PosDef)
    (hPm : (P (Fin.last r)).PosDef ∨
      ((P (Fin.last r)).PosSemidef ∧ Function.Injective (A (Fin.last r)).mulVec)) :
    (matH A ρ γ P).PosDef := by
  rw [matH_posDef_iff A hρ hγ0 hP]
  refine ⟨hG₁, ?_⟩
  rcases hPm with hPd | ⟨hPsd, hAinj⟩
  · exact hPd.add_posSemidef
      ((Matrix.posSemidef_conjTranspose_mul_self (A (Fin.last r))).smul
        (mul_pos hρ (sub_pos.mpr hγ2)).le)
  · have hPos : ((ρ * (2 - γ)) • ((A (Fin.last r))ᵀ * A (Fin.last r))).PosDef :=
      (Matrix.PosDef.conjTranspose_mul_self (A (Fin.last r)) hAinj).smul
        (mul_pos hρ (sub_pos.mpr hγ2))
    rw [add_comm]
    exact hPos.add_posSemidef hPsd

/-- Exact necessary and sufficient condition for positive definiteness of `matN`:
for `ρ > 0` and `γ < 2`, `matN A ρ γ P` is positive definite iff `matG₁ A ρ P` and `P_m` are
positive definite. -/
theorem matN_posDef_iff [∀ i, Finite (J i)] [Fintype L]
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) {ρ γ : ℝ} (hρ : 0 < ρ) (hγ2 : γ < 2)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ} :
    (matN A ρ γ P).PosDef ↔ (matG₁ A ρ P).PosDef ∧ (P (Fin.last r)).PosDef := by
  classical
  rw [matN, posDef_fromBlocks_diag_iff, matN23, posDef_fromBlocks_diag_iff]
  have hS : (((2 - γ) / ρ) • (1 : Matrix L L ℝ)).PosDef :=
    Matrix.PosDef.one.smul (div_pos (sub_pos.mpr hγ2) hρ)
  tauto

/-- Sufficiency direction of `matN_posDef_iff`: if `matG₁ A ρ P` and `P_m` are positive definite
with `ρ > 0` and `γ < 2`, then `matN A ρ γ P` is positive definite. -/
theorem matN_posDef [∀ i, Finite (J i)] [Fintype L]
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) {ρ γ : ℝ} (hρ : 0 < ρ) (hγ2 : γ < 2)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hG₁ : (matG₁ A ρ P).PosDef) (hPm : (P (Fin.last r)).PosDef) :
    (matN A ρ γ P).PosDef :=
  (matN_posDef_iff A hρ hγ2).mpr ⟨hG₁, hPm⟩

/-- Positive semidefiniteness of `matN A ρ γ P` when `matG₁ A ρ P` and `P_m` are positive
semidefinite with `ρ > 0` and `γ < 2`. -/
theorem matN_posSemidef [∀ i, Finite (J i)] [Fintype L]
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) {ρ γ : ℝ} (hρ : 0 < ρ) (hγ2 : γ < 2)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hG₁ : (matG₁ A ρ P).PosSemidef) (hPm : (P (Fin.last r)).PosSemidef) :
    (matN A ρ γ P).PosSemidef := by
  classical
  let _ : ∀ k, Fintype (J k) := fun k ↦ Fintype.ofFinite (J k)
  rw [matN]
  have h1 : (matN23 (L := L) ρ γ (P (Fin.last r))).PosSemidef := by
    rw [matN23, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.fromBlocks_transpose, hPm.isHermitian.isSymm.eq]; simp, fun v ↦ ?_⟩
    have hv : v = Sum.elim (fun i ↦ v (Sum.inl i)) (fun l ↦ v (Sum.inr l)) := funext fun
      | Sum.inl _ => rfl
      | Sum.inr _ => rfl
    have h1 := hPm.dotProduct_mulVec_nonneg (fun i ↦ v (Sum.inl i))
    have h2 : 0 ≤ ((2 - γ) / ρ) * ((fun l ↦ v (Sum.inr l)) ⬝ᵥ (fun l ↦ v (Sum.inr l))) :=
      mul_nonneg (div_pos (sub_pos.mpr hγ2) hρ).le
        (Finset.sum_nonneg fun l _ ↦ mul_self_nonneg _)
    rw [hv, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, star_trivial, Matrix.smul_mulVec,
      Matrix.one_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr] at h1 ⊢
    rw [dotProduct_smul, smul_eq_mul]
    linarith
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, hG₁.isHermitian.isSymm.eq, h1.isHermitian.isSymm.eq]; simp,
    fun v ↦ ?_⟩
  have hv : v = Sum.elim (fun i ↦ v (Sum.inl i)) (fun j ↦ v (Sum.inr j)) := funext fun
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl
  have hp1 := hG₁.dotProduct_mulVec_nonneg (fun i ↦ v (Sum.inl i))
  have hp2 := h1.dotProduct_mulVec_nonneg (fun j ↦ v (Sum.inr j))
  rw [hv, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, star_trivial, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr] at hp1 hp2 ⊢
  linarith

/-- Positive definiteness of `matG₁` implies each diagonal block `Pᵢ` (`i < r`) is `PosDef`. -/
theorem posDef_diag_of_matG₁_posDef [∀ i, Finite (J i)] [Fintype L]
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {ρ : ℝ}
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ} (hG₁ : (matG₁ A ρ P).PosDef) (i : Fin r) :
    (P i.castSucc).PosDef := by
  classical
  let _ : ∀ k, Fintype (J k) := fun k ↦ Fintype.ofFinite (J k)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext j j'
    have hs := congr_fun (congr_fun hG₁.isHermitian.eq ⟨i, j⟩) ⟨i, j'⟩
    simpa [matG₁_apply_diag] using hs
  · let w : RIdx r J → ℝ := fun ⟨i', j'⟩ ↦ if h : i' = i then v (h ▸ j') else 0
    have hw : w ≠ 0 := fun h0 ↦ hv (funext fun j ↦ by
      have := congr_fun h0 ⟨i, j⟩
      simpa [w] using this)
    have hpos := hG₁.dotProduct_mulVec_pos hw
    have heq : w ⬝ᵥ (matG₁ A ρ P *ᵥ w) = v ⬝ᵥ (P i.castSucc *ᵥ v) := by
      rw [dotProduct, Fintype.sum_sigma]
      rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦ by
        simp [w, hi']) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp only [dotProduct, mulVec]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hrow : (matG₁ A ρ P *ᵥ w) ⟨i, j⟩ = ∑ j' : J i.castSucc, P i.castSucc j j' * v j' := by
        rw [mulVec, dotProduct, Fintype.sum_sigma]
        rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦ by
          simp [w, hi']) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        simp [w, matG₁_apply_diag]
      have hwj : w ⟨i, j⟩ = v j := by simp [w]
      rw [hwj]
      refine congr_arg (v j * ·) ?_
      simpa [mulVec, dotProduct] using hrow
    simpa [star_trivial, heq] using hpos

end Matrices

section TwoBlockMatrices

variable {J : Fin 3 → Type*} {L : Type*}

/-- Quadratic-bound criterion for `matG₁ A ρ P` in the two-parallel-block case (`r = 2`): if
`ρ ≥ 0` and each `Pᵢ - (ρ * cᵢ) I` (`i = 0, 1`) is positive definite where `‖Aᵢ x‖₂² ≤ cᵢ ‖x‖₂²`,
then `matG₁ A ρ P` is positive definite. -/
theorem matG₁_posDef_of_twoBlock_bound [∀ i : Fin 3, Fintype (J i)]
    [∀ i : Fin 3, DecidableEq (J i)] [Fintype L]
    (A : (i : Fin 3) → Matrix L (J i) ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {P : (i : Fin 3) → Matrix (J i) (J i) ℝ} (hP : ∀ i : Fin 2, (P i.castSucc).IsSymm)
    (c : Fin 2 → ℝ)
    (hc : ∀ (i : Fin 2) (x : J i.castSucc → ℝ),
      (A i.castSucc *ᵥ x) ⬝ᵥ (A i.castSucc *ᵥ x) ≤ c i * (x ⬝ᵥ x))
    (hPc : ∀ i : Fin 2,
      (P i.castSucc - (ρ * c i) • (1 : Matrix (J i.castSucc) (J i.castSucc) ℝ)).PosDef) :
    (matG₁ A ρ P).PosDef := by
  classical
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (matG₁_isSymm A ρ hP).eq
  · let v₀ : J 0 → ℝ := fun j ↦ v ⟨0, j⟩
    let v₁ : J 1 → ℝ := fun j ↦ v ⟨1, j⟩
    have hmul0 : ∀ j : J 0,
        (matG₁ A ρ P *ᵥ v) ⟨0, j⟩ =
          (P 0 *ᵥ v₀) j - ρ * ((A 0)ᵀ *ᵥ (A 1 *ᵥ v₁)) j := fun j ↦ by
      have hm := matG₁_mulVec A ρ P v 0 j
      have her : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by
        ext k; fin_cases k <;> simp
      rw [her, Finset.sum_singleton] at hm
      exact hm
    have hmul1 : ∀ j : J 1,
        (matG₁ A ρ P *ᵥ v) ⟨1, j⟩ =
          (P 1 *ᵥ v₁) j - ρ * ((A 1)ᵀ *ᵥ (A 0 *ᵥ v₀)) j := fun j ↦ by
      have hm := matG₁_mulVec A ρ P v 1 j
      have her : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by
        ext k; fin_cases k <;> simp
      rw [her, Finset.sum_singleton] at hm
      exact hm
    have hquad : v ⬝ᵥ (matG₁ A ρ P *ᵥ v) =
        v₀ ⬝ᵥ (P 0 *ᵥ v₀) + v₁ ⬝ᵥ (P 1 *ᵥ v₁) -
          2 * ρ * ((A 0 *ᵥ v₀) ⬝ᵥ (A 1 *ᵥ v₁)) := by
      rw [dotProduct, Fintype.sum_sigma, Fin.sum_univ_two]
      simp_rw [hmul0, hmul1, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ ρ, ← Finset.mul_sum]
      change v₀ ⬝ᵥ (P 0 *ᵥ v₀) - ρ * (v₀ ⬝ᵥ ((A 0)ᵀ *ᵥ (A 1 *ᵥ v₁))) +
          (v₁ ⬝ᵥ (P 1 *ᵥ v₁) - ρ * (v₁ ⬝ᵥ ((A 1)ᵀ *ᵥ (A 0 *ᵥ v₀)))) =
        v₀ ⬝ᵥ (P 0 *ᵥ v₀) + v₁ ⬝ᵥ (P 1 *ᵥ v₁) -
          2 * ρ * ((A 0 *ᵥ v₀) ⬝ᵥ (A 1 *ᵥ v₁))
      rw [Matrix.dotProduct_transpose_mulVec, Matrix.dotProduct_transpose_mulVec,
        dotProduct_comm (A 1 *ᵥ v₁) (A 0 *ᵥ v₀)]
      ring
    have hcs : 0 ≤ (A 0 *ᵥ v₀ - A 1 *ᵥ v₁) ⬝ᵥ (A 0 *ᵥ v₀ - A 1 *ᵥ v₁) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hcomm : (A 1 *ᵥ v₁) ⬝ᵥ (A 0 *ᵥ v₀) = (A 0 *ᵥ v₀) ⬝ᵥ (A 1 *ᵥ v₁) := dotProduct_comm _ _
    simp only [sub_dotProduct, dotProduct_sub, hcomm] at hcs
    have hmix : -(2 * ρ * ((A 0 *ᵥ v₀) ⬝ᵥ (A 1 *ᵥ v₁))) ≥
        -(ρ * ((A 0 *ᵥ v₀) ⬝ᵥ (A 0 *ᵥ v₀)) + ρ * ((A 1 *ᵥ v₁) ⬝ᵥ (A 1 *ᵥ v₁))) := by
      set d00 := (A 0 *ᵥ v₀) ⬝ᵥ (A 0 *ᵥ v₀)
      set d01 := (A 0 *ᵥ v₀) ⬝ᵥ (A 1 *ᵥ v₁)
      set d11 := (A 1 *ᵥ v₁) ⬝ᵥ (A 1 *ᵥ v₁)
      have hmul : 0 ≤ ρ * d00 - 2 * ρ * d01 + ρ * d11 := by
        calc (0 : ℝ) ≤ ρ * (d00 - d01 - (d01 - d11)) := mul_nonneg hρ hcs
          _ = ρ * d00 - 2 * ρ * d01 + ρ * d11 := by ring
      linarith only [hmul]
    have hbd0 : ρ * ((A 0 *ᵥ v₀) ⬝ᵥ (A 0 *ᵥ v₀)) ≤ ρ * (c 0 * (v₀ ⬝ᵥ v₀)) :=
      mul_le_mul_of_nonneg_left (hc 0 v₀) hρ
    have hbd1 : ρ * ((A 1 *ᵥ v₁) ⬝ᵥ (A 1 *ᵥ v₁)) ≤ ρ * (c 1 * (v₁ ⬝ᵥ v₁)) :=
      mul_le_mul_of_nonneg_left (hc 1 v₁) hρ
    have hid0 : v₀ ⬝ᵥ ((P 0 - (ρ * c 0) • (1 : Matrix (J 0) (J 0) ℝ)) *ᵥ v₀) =
        v₀ ⬝ᵥ (P 0 *ᵥ v₀) - ρ * (c 0 * (v₀ ⬝ᵥ v₀)) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      ring
    have hid1 : v₁ ⬝ᵥ ((P 1 - (ρ * c 1) • (1 : Matrix (J 1) (J 1) ℝ)) *ᵥ v₁) =
        v₁ ⬝ᵥ (P 1 *ᵥ v₁) - ρ * (c 1 * (v₁ ⬝ᵥ v₁)) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      ring
    simp only [star_trivial]
    rcases eq_or_ne v₀ 0 with hv₀ | hv₀
    · have hv₁ : v₁ ≠ 0 := fun h ↦ hv (funext fun ⟨i, j⟩ ↦ by
        fin_cases i
        · exact congr_fun hv₀ j
        · exact congr_fun h j)
      have hp0 : 0 ≤ v₀ ⬝ᵥ ((P 0 - (ρ * c 0) • 1) *ᵥ v₀) := by
        simpa [star_trivial] using (hPc 0).posSemidef.dotProduct_mulVec_nonneg v₀
      have hp1 : 0 < v₁ ⬝ᵥ ((P 1 - (ρ * c 1) • 1) *ᵥ v₁) := by
        simpa [star_trivial] using (hPc 1).dotProduct_mulVec_pos hv₁
      linarith
    · have hp0 : 0 < v₀ ⬝ᵥ ((P 0 - (ρ * c 0) • 1) *ᵥ v₀) := by
        simpa [star_trivial] using (hPc 0).dotProduct_mulVec_pos hv₀
      have hp1 : 0 ≤ v₁ ⬝ᵥ ((P 1 - (ρ * c 1) • 1) *ᵥ v₁) := by
        simpa [star_trivial] using (hPc 1).posSemidef.dotProduct_mulVec_nonneg v₁
      linarith

/-- Frobenius-norm criterion for `matG₁ A ρ P` when `r = 2`: if `ρ ≥ 0` and each
`Pᵢ - (ρ ‖Aᵢ‖_F²) I` (`i = 0, 1`) is positive definite, then `matG₁ A ρ P` is positive definite. -/
theorem matG₁_posDef_of_twoBlock_frobNorm [∀ i : Fin 3, Fintype (J i)]
    [∀ i : Fin 3, DecidableEq (J i)] [Fintype L]
    (A : (i : Fin 3) → Matrix L (J i) ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {P : (i : Fin 3) → Matrix (J i) (J i) ℝ} (hP : ∀ i : Fin 2, (P i.castSucc).IsSymm)
    (hPc : ∀ i : Fin 2,
      (P i.castSucc -
        (ρ * ∑ l : L, ∑ j : J i.castSucc, (A i.castSucc l j) ^ 2) •
          (1 : Matrix (J i.castSucc) (J i.castSucc) ℝ)).PosDef) :
    (matG₁ A ρ P).PosDef := by
  refine matG₁_posDef_of_twoBlock_bound A hρ hP
    (fun i ↦ ∑ l : L, ∑ j : J i.castSucc, (A i.castSucc l j) ^ 2) (fun i x ↦ ?_) hPc
  rw [dotProduct, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (J i.castSucc))
    (fun j ↦ A i.castSucc l j) x
  simpa only [mulVec, dotProduct, sq] using hcs

end TwoBlockMatrices

end

end Papers.arxiv_2204_08273
