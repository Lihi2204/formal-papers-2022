module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, Bharat Kumar, Deepmala, A. K.
   Das, "Solution of Tensor Complementarity Problem Using Homotopy Function", arXiv:2205.02042,
   https://arxiv.org/abs/2205.02042. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02042.Defs
public import PaperLib.Geometry.Manifold.Transversality.MeasureSard
public import TauCeti.Geometry.Manifold.RegularValue.Level

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Regularity of the Homotopy Function and Existence of a Smooth Homotopy Path

Formalization of homotopy regularity and path existence (`\label{reg}` in `output.tex`, Section 3),
applying the Section 2 background tools from `MeasureSard`, `TauCeti.regularLevelChartedSpace`, and
`NoncompactLine` (`arXiv:2205.02042`):

1. **Connected homotopy path (`homotopyCurve`)**: `Γ_v^{(0)}` defined as the connected component
   of `(v^{(0)}, 1)` in the zero locus `H_{v^{(0)}}⁻¹(0) ∩ (𝓕₁ × (0, 1])`.
2. **Initial-parameter Jacobian block `L₁` (`initParamJacBlock`)**: explicit block-matrix
   representation of `∂H(v, v^{(0)}, μ) / ∂v^{(0)}`, exact determinant formula
   `det L₁ = μ ^ (4 * |ι|) * ∏ i, x_i^{(0)} * w_i^{(0)}`, and invertibility on
   `𝓕₁ × {μ ≠ 0}`.
3. **Fréchet derivative and surjectivity**: exact identification of `fderiv ℝ (H(v, ·, μ)) v^{(0)}`
   with the linear operator induced by `L₁`, proving surjectivity at every `(v, v^{(0)}, μ)` with
   `v^{(0)} ∈ 𝓕₁` and `μ ≠ 0`.
4. **Parameterized Sard regularity and smooth level submanifold**: `0` is a regular value of the
   joint homotopy map on `(𝓕₁ × (0, 2)) × 𝓕₁`, hence for almost every `v^{(0)} ∈ 𝓕₁` (and a dense
   set of `v^{(0)} ∈ 𝓕₁`) `0` is a regular value of `H_{v^{(0)}}` and its zero locus in
   `𝓕₁ × (0, 2)` is a `1`-dimensional `C^∞` embedded submanifold containing `(v^{(0)}, 1)`.
-/

public section

open Filter Function Matrix Set Topology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2205_02042

/-! ### Part 1: Connected Homotopy Path `Γ_v^{(0)}` -/

section HomotopyCurve

/-- The homotopy path `Γ_v^{(0)}` starting at `(v^{(0)}, 1)`, defined as the connected component
of `(v^{(0)}, 1)` inside `homotopyZeroSet A q v₀ = H_{v^{(0)}}⁻¹(0) ∩ (𝓕₁ × (0, 1])`. -/
@[expose] noncomputable def homotopyCurve {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q : ι → ℝ) (v₀ : StateSpace ι) : Set (StateSpace ι × ℝ) :=
  connectedComponentIn (homotopyZeroSet A q v₀) (v₀, 1)

/-- Definitional expansion of `homotopyCurve`. -/
theorem homotopyCurve_def {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    (v₀ : StateSpace ι) :
    homotopyCurve A q v₀ = connectedComponentIn (homotopyZeroSet A q v₀) (v₀, 1) :=
  rfl

/-- The homotopy path `homotopyCurve A q v₀` is contained in `homotopyZeroSet A q v₀`. -/
theorem homotopyCurve_subset_homotopyZeroSet {m : ℕ} {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) :
    homotopyCurve A q v₀ ⊆ homotopyZeroSet A q v₀ :=
  connectedComponentIn_subset _ _

/-- For `v₀ ∈ interiorDomain ι`, the starting point `(v₀, 1)` belongs to `homotopyCurve`. -/
theorem self_one_mem_homotopyCurve {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) :
    (v₀, (1 : ℝ)) ∈ homotopyCurve A q v₀ :=
  mem_connectedComponentIn (self_one_mem_homotopyZeroSet A q hv₀)

/-- For `v₀ ∈ interiorDomain ι`, `homotopyCurve A q v₀` is connected. -/
theorem isConnected_homotopyCurve {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) :
    IsConnected (homotopyCurve A q v₀) :=
  isConnected_connectedComponentIn_iff.mpr (self_one_mem_homotopyZeroSet A q hv₀)

/-- For `v₀ ∈ interiorDomain ι`, `homotopyCurve A q v₀` is nonempty. -/
theorem homotopyCurve_nonempty {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) :
    (homotopyCurve A q v₀).Nonempty :=
  (isConnected_homotopyCurve A q hv₀).nonempty

end HomotopyCurve

/-! ### Part 2: Initial-Parameter Jacobian Block `L₁` and Determinant -/

section InitParamJacBlock

/-- The `4 × 4` block Jacobian matrix `L₁ = ∂H(v, v^{(0)}, μ) / ∂v^{(0)}` indexed by
`Fin 4 × ι`:
- block `(0, 0)`: `-μ I`,
- block `(1, 0)`: `-μ diag(z₁^{(0)})`, block `(1, 2)`: `-μ diag(x^{(0)})`,
- block `(2, 1)`: `-μ diag(z₂^{(0)})`, block `(2, 3)`: `-μ diag(w^{(0)})`,
- block `(3, 1)`: `-μ I`,
and zero in all remaining blocks. -/
@[expose] def initParamJacBlock {ι : Type*} [DecidableEq ι] (v₀ : StateSpace ι) (μ : ℝ) :
    Matrix (Fin 4 × ι) (Fin 4 × ι) ℝ :=
  Matrix.of fun p q ↦
    if p.2 = q.2 then
      match p.1, q.1 with
      | 0, 0 => -μ
      | 1, 0 => -μ * v₀.2.2.1 p.2
      | 1, 2 => -μ * v₀.1 p.2
      | 2, 1 => -μ * v₀.2.2.2 p.2
      | 2, 3 => -μ * v₀.2.1 p.2
      | 3, 1 => -μ
      | _, _ => 0
    else 0

/-- Definitional expansion of `initParamJacBlock`. -/
theorem initParamJacBlock_def {ι : Type*} [DecidableEq ι] (v₀ : StateSpace ι) (μ : ℝ) :
    initParamJacBlock v₀ μ =
      Matrix.of fun p q ↦
        if p.2 = q.2 then
          match p.1, q.1 with
          | 0, 0 => -μ
          | 1, 0 => -μ * v₀.2.2.1 p.2
          | 1, 2 => -μ * v₀.1 p.2
          | 2, 1 => -μ * v₀.2.2.2 p.2
          | 2, 3 => -μ * v₀.2.1 p.2
          | 3, 1 => -μ
          | _, _ => 0
        else 0 :=
  rfl

/-- Entrywise evaluation of `initParamJacBlock`. -/
@[simp]
theorem initParamJacBlock_apply {ι : Type*} [DecidableEq ι] (v₀ : StateSpace ι) (μ : ℝ)
    (p q : Fin 4 × ι) :
    initParamJacBlock v₀ μ p q =
      if p.2 = q.2 then
        match p.1, q.1 with
        | 0, 0 => -μ
        | 1, 0 => -μ * v₀.2.2.1 p.2
        | 1, 2 => -μ * v₀.1 p.2
        | 2, 1 => -μ * v₀.2.2.2 p.2
        | 2, 3 => -μ * v₀.2.1 p.2
        | 3, 1 => -μ
        | _, _ => 0
      else 0 :=
  rfl

private def rowBlockPerm : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) 3

private def colBlockPerm : Equiv.Perm (Fin 4) := Equiv.swap (2 : Fin 4) 3

private lemma rowBlockPerm_val :
    rowBlockPerm 0 = 0 ∧ rowBlockPerm 1 = 3 ∧ rowBlockPerm 2 = 2 ∧ rowBlockPerm 3 = 1 := by
  decide

private lemma colBlockPerm_val :
    colBlockPerm 0 = 0 ∧ colBlockPerm 1 = 1 ∧ colBlockPerm 2 = 3 ∧ colBlockPerm 3 = 2 := by
  decide

private def rowPerm (ι : Type*) : Equiv.Perm (Fin 4 × ι) :=
  Equiv.prodCongrLeft fun _ ↦ rowBlockPerm

private def colPerm (ι : Type*) : Equiv.Perm (Fin 4 × ι) :=
  Equiv.prodCongrLeft fun _ ↦ colBlockPerm

private lemma sign_rowPerm_mul_sign_colPerm {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Equiv.Perm.sign (rowPerm ι) * Equiv.Perm.sign (colPerm ι) = 1 := by
  have hrow : Equiv.Perm.sign (rowPerm ι) = (-1 : ℤˣ) ^ Fintype.card ι := by
    rw [rowPerm, Equiv.Perm.sign_prodCongrLeft]
    have hswap : Equiv.Perm.sign rowBlockPerm = -1 := Equiv.Perm.sign_swap (by decide)
    simp [hswap]
  have hcol : Equiv.Perm.sign (colPerm ι) = (-1 : ℤˣ) ^ Fintype.card ι := by
    rw [colPerm, Equiv.Perm.sign_prodCongrLeft]
    have hswap : Equiv.Perm.sign colBlockPerm = -1 := Equiv.Perm.sign_swap (by decide)
    simp [hswap]
  rw [hrow, hcol, ← mul_pow, neg_mul_neg, one_mul, one_pow]

private def permutedInitParamJac {ι : Type*} [DecidableEq ι] (v₀ : StateSpace ι) (μ : ℝ) :
    Matrix (Fin 4 × ι) (Fin 4 × ι) ℝ :=
  (initParamJacBlock v₀ μ).submatrix (rowPerm ι) (colPerm ι)

private lemma permutedInitParamJac_apply {ι : Type*} [DecidableEq ι] (v₀ : StateSpace ι) (μ : ℝ)
    (p q : Fin 4 × ι) :
    permutedInitParamJac v₀ μ p q =
      initParamJacBlock v₀ μ (rowBlockPerm p.1, p.2) (colBlockPerm q.1, q.2) :=
  rfl

private lemma blockTriangular_permutedInitParamJac {ι : Type*} [DecidableEq ι]
    (v₀ : StateSpace ι) (μ : ℝ) :
    (permutedInitParamJac v₀ μ).BlockTriangular (fun p : Fin 4 × ι ↦ OrderDual.toDual p.1) := by
  intro p q hpq
  rcases p with ⟨r, i⟩
  rcases q with ⟨c, j⟩
  dsimp at hpq
  rw [permutedInitParamJac_apply, initParamJacBlock_apply]
  split_ifs with hij
  · fin_cases r <;> fin_cases c <;>
      first | exact absurd hpq (by decide) | simp [rowBlockPerm_val, colBlockPerm_val]
  · rfl

private lemma det_squareBlock_permutedInitParamJac {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v₀ : StateSpace ι) (μ : ℝ) (k : Fin 4) :
    ((permutedInitParamJac v₀ μ).toSquareBlock
      (fun p : Fin 4 × ι ↦ OrderDual.toDual p.1) (OrderDual.toDual k)).det =
      ∏ i : ι, permutedInitParamJac v₀ μ (k, i) (k, i) := by
  let e : ι ≃ {p : Fin 4 × ι // OrderDual.toDual p.1 = OrderDual.toDual k} :=
    { toFun := fun i ↦ ⟨(k, i), rfl⟩
      invFun := fun p ↦ p.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨r, i⟩, hr⟩ ↦ by
        have hrk : r = k := OrderDual.toDual.injective hr
        subst hrk
        rfl }
  have hsub : ((permutedInitParamJac v₀ μ).toSquareBlock
      (fun p : Fin 4 × ι ↦ OrderDual.toDual p.1) (OrderDual.toDual k)).submatrix e e =
      Matrix.diagonal (fun i : ι ↦ permutedInitParamJac v₀ μ (k, i) (k, i)) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, e, Matrix.toSquareBlock,
      Matrix.toSquareBlockProp]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, permutedInitParamJac_apply, initParamJacBlock_apply]
  rw [← Matrix.det_submatrix_equiv_self e, hsub, Matrix.det_diagonal]

/-- **Determinant of `L₁ = ∂H/∂v^{(0)}`**:
`det (initParamJacBlock v₀ μ) = μ ^ (4 * |ι|) * ∏ i, x_i^{(0)} * w_i^{(0)}`. -/
theorem det_initParamJacBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v₀ : StateSpace ι) (μ : ℝ) :
    (initParamJacBlock v₀ μ).det =
      μ ^ (4 * Fintype.card ι) * ∏ i : ι, v₀.1 i * v₀.2.1 i := by
  have hperm : (permutedInitParamJac v₀ μ).det = (initParamJacBlock v₀ μ).det := by
    have h1 : permutedInitParamJac v₀ μ =
        ((initParamJacBlock v₀ μ).submatrix (rowPerm ι) id).submatrix id (colPerm ι) := rfl
    rw [h1, Matrix.det_permute', Matrix.det_permute, ← mul_assoc, ← Int.cast_mul,
      ← Units.val_mul, mul_comm (Equiv.Perm.sign (colPerm ι)), sign_rowPerm_mul_sign_colPerm,
      Units.val_one, Int.cast_one, one_mul]
  rw [← hperm, Matrix.BlockTriangular.det_fintype (blockTriangular_permutedInitParamJac v₀ μ),
    ← Fintype.prod_equiv (OrderDual.toDual : Fin 4 ≃ (Fin 4)ᵒᵈ)
      (fun k : Fin 4 ↦ ((permutedInitParamJac v₀ μ).toSquareBlock
        (fun p : Fin 4 × ι ↦ OrderDual.toDual p.1) (OrderDual.toDual k)).det)
      _ (fun _ ↦ rfl),
    Fin.prod_univ_four]
  rw [det_squareBlock_permutedInitParamJac v₀ μ 0, det_squareBlock_permutedInitParamJac v₀ μ 1,
    det_squareBlock_permutedInitParamJac v₀ μ 2, det_squareBlock_permutedInitParamJac v₀ μ 3]
  have hd0 : (fun i : ι ↦ permutedInitParamJac v₀ μ (0, i) (0, i)) = fun _ ↦ -μ := by
    ext i; simp [permutedInitParamJac_apply, rowBlockPerm_val, colBlockPerm_val]
  have hd1 : (fun i : ι ↦ permutedInitParamJac v₀ μ (1, i) (1, i)) = fun _ ↦ -μ := by
    ext i; simp [permutedInitParamJac_apply, rowBlockPerm_val, colBlockPerm_val]
  have hd2 : (fun i : ι ↦ permutedInitParamJac v₀ μ (2, i) (2, i)) =
      fun i ↦ -μ * v₀.2.1 i := by
    ext i; simp [permutedInitParamJac_apply, rowBlockPerm_val, colBlockPerm_val]
  have hd3 : (fun i : ι ↦ permutedInitParamJac v₀ μ (3, i) (3, i)) =
      fun i ↦ -μ * v₀.1 i := by
    ext i; simp [permutedInitParamJac_apply, rowBlockPerm_val, colBlockPerm_val]
  rw [hd0, hd1, hd2, hd3, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  have hpoint : ∀ i : ι,
      ((-μ) * (-μ) * (-μ * v₀.2.1 i) * (-μ * v₀.1 i)) =
        μ ^ 4 * (v₀.1 i * v₀.2.1 i) := fun i ↦ by ring
  simp_rw [hpoint, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul]

/-- When `v₀ ∈ interiorDomain ι` and `μ ≠ 0`, `det (initParamJacBlock v₀ μ) ≠ 0`. -/
theorem det_initParamJacBlock_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) {μ : ℝ} (hμ : μ ≠ 0) :
    (initParamJacBlock v₀ μ).det ≠ 0 := by
  rw [det_initParamJacBlock]
  have hv₀' := mem_interiorDomain.mp hv₀
  refine mul_ne_zero (pow_ne_zero _ hμ) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
  exact mul_ne_zero (ne_of_gt (hv₀'.1 i)) (ne_of_gt (hv₀'.2.1 i))

/-- When `v₀ ∈ interiorDomain ι` and `μ ≠ 0`, `initParamJacBlock v₀ μ` is invertible (`IsUnit`). -/
theorem isUnit_initParamJacBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) {μ : ℝ} (hμ : μ ≠ 0) :
    IsUnit (initParamJacBlock v₀ μ) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (det_initParamJacBlock_ne_zero hv₀ hμ)

end InitParamJacBlock

/-! ### Part 3: Fréchet Derivative with Respect to `v^{(0)}` and Surjectivity -/

section InitParamDeriv

/-- The continuous linear map `StateSpace ι →L[ℝ] StateSpace ι` representing the partial Fréchet
derivative `∂H(v, v^{(0)}, μ) / ∂v^{(0)}` at `v^{(0)} = v₀`. -/
@[expose] def initParamDerivCLM {ι : Type*} (v₀ : StateSpace ι) (μ : ℝ) :
    StateSpace ι →L[ℝ] StateSpace ι where
  toFun dw₀ :=
    ((-μ) • dw₀.1,
      fun i ↦ -μ * v₀.2.2.1 i * dw₀.1 i + -μ * v₀.1 i * dw₀.2.2.1 i,
      fun i ↦ -μ * v₀.2.2.2 i * dw₀.2.1 i + -μ * v₀.2.1 i * dw₀.2.2.2 i,
      (-μ) • dw₀.2.1)
  map_add' x y := by
    refine Prod.ext (smul_add _ _ _)
      (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (smul_add _ _ _))) <;>
      dsimp <;> ring
  map_smul' c x := by
    refine Prod.ext (smul_comm _ _ _)
      (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (smul_comm _ _ _))) <;>
      dsimp <;> ring
  cont := by
    refine Continuous.prodMk (continuous_pi fun i ↦
        continuous_const.mul ((continuous_apply i).comp continuous_fst))
      (Continuous.prodMk (continuous_pi fun i ↦ ?_)
        (Continuous.prodMk (continuous_pi fun i ↦ ?_)
          (continuous_pi fun i ↦
            continuous_const.mul ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))))
    · exact (continuous_const.mul ((continuous_apply i).comp continuous_fst)).add
        (continuous_const.mul ((continuous_apply i).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))))
    · exact (continuous_const.mul ((continuous_apply i).comp
          (continuous_fst.comp continuous_snd))).add
        (continuous_const.mul ((continuous_apply i).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))

/-- Definitional expansion of `initParamDerivCLM`. -/
theorem initParamDerivCLM_def {ι : Type*} (v₀ : StateSpace ι) (μ : ℝ) :
    (initParamDerivCLM v₀ μ : StateSpace ι → StateSpace ι) =
      fun dw₀ ↦
        ((-μ) • dw₀.1,
          fun i ↦ -μ * v₀.2.2.1 i * dw₀.1 i + -μ * v₀.1 i * dw₀.2.2.1 i,
          fun i ↦ -μ * v₀.2.2.2 i * dw₀.2.1 i + -μ * v₀.2.1 i * dw₀.2.2.2 i,
          (-μ) • dw₀.2.1) :=
  rfl

/-- Application formula for `initParamDerivCLM`. -/
@[simp]
theorem initParamDerivCLM_apply {ι : Type*} (v₀ : StateSpace ι) (μ : ℝ) (dw₀ : StateSpace ι) :
    initParamDerivCLM v₀ μ dw₀ =
      ((-μ) • dw₀.1,
        fun i ↦ -μ * v₀.2.2.1 i * dw₀.1 i + -μ * v₀.1 i * dw₀.2.2.1 i,
        fun i ↦ -μ * v₀.2.2.2 i * dw₀.2.1 i + -μ * v₀.2.1 i * dw₀.2.2.2 i,
        (-μ) • dw₀.2.1) :=
  rfl

private def coordX₀ {ι : Type*} (i : ι) : StateSpace ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ)))

private def coordW₀ {ι : Type*} (i : ι) : StateSpace ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).comp
      (ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))))

private def coordZ₁₀ {ι : Type*} (i : ι) : StateSpace ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).comp
      ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).comp
        (ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ)))))

private def coordZ₂₀ {ι : Type*} (i : ι) : StateSpace ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).comp
      ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).comp
        (ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ)))))

/-- The Fréchet derivative of `w₀ ↦ homotopyFun m A q v w₀ μ` at `v₀` equals
`initParamDerivCLM v₀ μ`. -/
theorem hasFDerivAt_homotopyFun_initParam (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v v₀ : StateSpace ι) (μ : ℝ) :
    HasFDerivAt (fun w₀ : StateSpace ι ↦ homotopyFun m A q v w₀ μ)
      (initParamDerivCLM v₀ μ) v₀ := by
  have h1 : HasFDerivAt (fun w₀ : StateSpace ι ↦ homotopyFun₁ m A v w₀ μ)
      (ContinuousLinearMap.pi fun i ↦ (-μ) • coordX₀ i) v₀ := by
    change HasFDerivAt (fun w₀ i ↦ homotopyFun₁ m A v w₀ μ i) _ v₀
    rw [hasFDerivAt_pi]
    intro i
    have heq : (fun w₀ : StateSpace ι ↦ homotopyFun₁ m A v w₀ μ i) =
        fun w₀ ↦ ((1 - μ) * (v.2.1 i - v.2.2.1 i +
          ((m : ℝ) - 1) *
            ((Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) v.1)ᵀ *ᵥ
              (v.1 - v.2.2.2)) i) + μ * v.1 i) + (-μ) * coordX₀ i w₀ := by
      ext w₀
      simp only [homotopyFun₁_apply]
      change _ = _ + (-μ) * w₀.1 i
      ring
    rw [heq]
    exact ((coordX₀ i).hasFDerivAt.const_mul (-μ)).const_add _
  have h2 : HasFDerivAt (fun w₀ : StateSpace ι ↦ homotopyFun₂ v w₀ μ)
      (ContinuousLinearMap.pi fun i ↦
        (-μ * v₀.2.2.1 i) • coordX₀ i + (-μ * v₀.1 i) • coordZ₁₀ i) v₀ := by
    change HasFDerivAt (fun w₀ i ↦ homotopyFun₂ v w₀ μ i) _ v₀
    rw [hasFDerivAt_pi]
    intro i
    have heq : (fun w₀ : StateSpace ι ↦ homotopyFun₂ v w₀ μ i) =
        fun w₀ ↦ v.2.2.1 i * v.1 i - μ * (coordZ₁₀ i w₀ * coordX₀ i w₀) := by
      ext w₀
      simp only [homotopyFun₂_apply]
      rfl
    rw [heq]
    have hmul : HasFDerivAt (fun w₀ : StateSpace ι ↦ coordZ₁₀ i w₀ * coordX₀ i w₀)
        (coordZ₁₀ i v₀ • coordX₀ i + coordX₀ i v₀ • coordZ₁₀ i) v₀ :=
      (coordZ₁₀ i).hasFDerivAt.mul (coordX₀ i).hasFDerivAt
    convert (hmul.const_mul μ).const_sub (v.2.2.1 i * v.1 i) using 1
    refine ContinuousLinearMap.ext fun dw₀ : StateSpace ι ↦ ?_
    change -μ * v₀.2.2.1 i * dw₀.1 i + -μ * v₀.1 i * dw₀.2.2.1 i =
      -(μ * (v₀.2.2.1 i * dw₀.1 i + v₀.1 i * dw₀.2.2.1 i))
    ring
  have h3 : HasFDerivAt (fun w₀ : StateSpace ι ↦ homotopyFun₃ v w₀ μ)
      (ContinuousLinearMap.pi fun i ↦
        (-μ * v₀.2.2.2 i) • coordW₀ i + (-μ * v₀.2.1 i) • coordZ₂₀ i) v₀ := by
    change HasFDerivAt (fun w₀ i ↦ homotopyFun₃ v w₀ μ i) _ v₀
    rw [hasFDerivAt_pi]
    intro i
    have heq : (fun w₀ : StateSpace ι ↦ homotopyFun₃ v w₀ μ i) =
        fun w₀ ↦ v.2.2.2 i * v.2.1 i - μ * (coordZ₂₀ i w₀ * coordW₀ i w₀) +
          (1 - μ) * (v.1 i * v.2.1 i) := by
      ext w₀
      simp only [homotopyFun₃_apply]
      rfl
    rw [heq]
    have hmul : HasFDerivAt (fun w₀ : StateSpace ι ↦ coordZ₂₀ i w₀ * coordW₀ i w₀)
        (coordZ₂₀ i v₀ • coordW₀ i + coordW₀ i v₀ • coordZ₂₀ i) v₀ :=
      (coordZ₂₀ i).hasFDerivAt.mul (coordW₀ i).hasFDerivAt
    convert ((hmul.const_mul μ).const_sub (v.2.2.2 i * v.2.1 i)).add_const
      ((1 - μ) * (v.1 i * v.2.1 i)) using 1
    refine ContinuousLinearMap.ext fun dw₀ : StateSpace ι ↦ ?_
    change -μ * v₀.2.2.2 i * dw₀.2.1 i + -μ * v₀.2.1 i * dw₀.2.2.2 i =
      -(μ * (v₀.2.2.2 i * dw₀.2.1 i + v₀.2.1 i * dw₀.2.2.2 i))
    ring
  have h4 : HasFDerivAt (fun w₀ : StateSpace ι ↦ homotopyFun₄ m A q v w₀ μ)
      (ContinuousLinearMap.pi fun i ↦ (-μ) • coordW₀ i) v₀ := by
    change HasFDerivAt (fun w₀ i ↦ homotopyFun₄ m A q v w₀ μ i) _ v₀
    rw [hasFDerivAt_pi]
    intro i
    have heq : (fun w₀ : StateSpace ι ↦ homotopyFun₄ m A q v w₀ μ i) =
        fun w₀ ↦ (v.2.1 i - (1 - μ) * (Complementarity.tensorMulVec A v.1 i + q i)) +
          (-μ) * coordW₀ i w₀ := by
      ext w₀
      simp only [homotopyFun₄_apply]
      change _ = _ + (-μ) * w₀.2.1 i
      ring
    rw [heq]
    exact ((coordW₀ i).hasFDerivAt.const_mul (-μ)).const_add _
  have heq_fun : (fun w₀ : StateSpace ι ↦ homotopyFun m A q v w₀ μ) =
      fun w₀ ↦ (homotopyFun₁ m A v w₀ μ, homotopyFun₂ v w₀ μ,
        homotopyFun₃ v w₀ μ, homotopyFun₄ m A q v w₀ μ) := by
    ext w₀ <;> rw [homotopyFun_def]
  rw [heq_fun]
  convert h1.prodMk (h2.prodMk (h3.prodMk h4)) using 1
  ext dw₀ <;> rfl

/-- Formula for `fderiv ℝ (fun w₀ ↦ homotopyFun m A q v w₀ μ) v₀`. -/
theorem fderiv_homotopyFun_initParam (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v v₀ : StateSpace ι) (μ : ℝ) :
    fderiv ℝ (fun w₀ : StateSpace ι ↦ homotopyFun m A q v w₀ μ) v₀ = initParamDerivCLM v₀ μ :=
  (hasFDerivAt_homotopyFun_initParam m A q v v₀ μ).fderiv

/-- Linear equivalence identifying `StateSpace ι` with `Fin 4 × ι → ℝ`. -/
def stateSpaceEquivFun (ι : Type*) : StateSpace ι ≃ₗ[ℝ] (Fin 4 × ι → ℝ) where
  toFun (v : StateSpace ι) p := match p.1 with
    | 0 => v.1 p.2
    | 1 => v.2.1 p.2
    | 2 => v.2.2.1 p.2
    | 3 => v.2.2.2 p.2
  invFun (u : Fin 4 × ι → ℝ) :=
    (fun i ↦ u (0, i), fun i ↦ u (1, i), fun i ↦ u (2, i), fun i ↦ u (3, i))
  left_inv v := by rcases v with ⟨x, w, z₁, z₂⟩; rfl
  right_inv u := by ext ⟨k, i⟩; fin_cases k <;> rfl
  map_add' x y := by ext ⟨k, i⟩; fin_cases k <;> rfl
  map_smul' c x := by ext ⟨k, i⟩; fin_cases k <;> rfl

/-- Coordinate evaluation of `stateSpaceEquivFun`. -/
@[simp]
theorem stateSpaceEquivFun_apply {ι : Type*} (v : StateSpace ι) (p : Fin 4 × ι) :
    stateSpaceEquivFun ι v p = match p.1 with
      | 0 => v.1 p.2
      | 1 => v.2.1 p.2
      | 2 => v.2.2.1 p.2
      | 3 => v.2.2.2 p.2 := by
  rfl

/-- Inverse coordinate evaluation of `(stateSpaceEquivFun ι).symm`. -/
@[simp]
theorem stateSpaceEquivFun_symm_apply {ι : Type*} (u : Fin 4 × ι → ℝ) :
    (stateSpaceEquivFun ι).symm u =
      (fun i ↦ u (0, i), fun i ↦ u (1, i), fun i ↦ u (2, i), fun i ↦ u (3, i)) := by
  rfl

/-- `initParamDerivCLM v₀ μ` corresponds under `stateSpaceEquivFun ι` to left multiplication by
`initParamJacBlock v₀ μ`. -/
theorem stateSpaceEquivFun_initParamDerivCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v₀ : StateSpace ι) (μ : ℝ) (dw₀ : StateSpace ι) :
    stateSpaceEquivFun ι (initParamDerivCLM v₀ μ dw₀) =
      (initParamJacBlock v₀ μ).mulVec (stateSpaceEquivFun ι dw₀) := by
  ext ⟨k, i⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hinner : ∀ c : Fin 4,
      (∑ j : ι, initParamJacBlock v₀ μ (k, i) (c, j) * stateSpaceEquivFun ι dw₀ (c, j)) =
        initParamJacBlock v₀ μ (k, i) (c, i) * stateSpaceEquivFun ι dw₀ (c, i) := fun c ↦ by
    refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    simp [initParamJacBlock_apply, Ne.symm hji]
  simp_rw [hinner]
  rw [Fin.sum_univ_four]
  fin_cases k <;> simp [stateSpaceEquivFun, initParamJacBlock_apply, initParamDerivCLM_apply]

/-- When `v₀ ∈ interiorDomain ι` and `μ ≠ 0`, `initParamDerivCLM v₀ μ` is surjective. -/
theorem surjective_initParamDerivCLM {ι : Type*} [Finite ι] {v₀ : StateSpace ι}
    (hv₀ : v₀ ∈ interiorDomain ι) {μ : ℝ} (hμ : μ ≠ 0) :
    Function.Surjective (initParamDerivCLM v₀ μ) := by
  classical
  have := Fintype.ofFinite ι
  intro y
  rcases (isUnit_initParamJacBlock hv₀ hμ).exists_right_inv with ⟨U, hMU⟩
  refine ⟨(stateSpaceEquivFun ι).symm (U.mulVec (stateSpaceEquivFun ι y)), ?_⟩
  apply (stateSpaceEquivFun ι).injective
  rw [stateSpaceEquivFun_initParamDerivCLM, LinearEquiv.apply_symm_apply,
    Matrix.mulVec_mulVec, hMU, Matrix.one_mulVec]

end InitParamDeriv

/-! ### Part 4: Regular Value Theorem and Smooth Homotopy Level Submanifold -/

section RegularityTheorem

/-- **Joint regularity of the homotopy map**: on the product open
domain `(interiorDomain ι ×ˢ Set.Ioo 0 2) ×ˢ interiorDomain ι`, `0` is a regular value of
`(p : (StateSpace ι × ℝ) × StateSpace ι) ↦ homotopyFun m A q p.1.1 p.2 p.1.2`. -/
theorem isRegularValue_homotopyFun_joint (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) :
    TauCeti.IsRegularValue (𝓘(ℝ, StateSpace ι × ℝ).prod 𝓘(ℝ, StateSpace ι))
      𝓘(ℝ, StateSpace ι)
      (fun p : (⟨(interiorDomain ι ×ˢ Set.Ioo (0 : ℝ) 2) ×ˢ interiorDomain ι,
          (isOpen_interiorDomain.prod isOpen_Ioo).prod isOpen_interiorDomain⟩ :
        TopologicalSpace.Opens ((StateSpace ι × ℝ) × StateSpace ι)) ↦
        homotopyFun m A q p.1.1.1 p.1.2 p.1.1.2) 0 := by
  rw [TauCeti.isRegularValue_iff]
  rintro ⟨⟨⟨v, μ⟩, v₀⟩, ⟨⟨_hv, hμ⟩, hv₀⟩⟩ _
  have hμ_ne : μ ≠ 0 := ne_of_gt hμ.1
  let H_joint : (StateSpace ι × ℝ) × StateSpace ι → StateSpace ι :=
    fun p ↦ homotopyFun m A q p.1.1 p.2 p.1.2
  have hH_cd : ContDiff ℝ ∞ H_joint := by
    have hreord : ContDiff ℝ ∞
        (fun p : (StateSpace ι × ℝ) × StateSpace ι ↦ (p.1.1, p.2, p.1.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact (contDiff_homotopyFun m A q).comp hreord
  let ι_init : StateSpace ι → (StateSpace ι × ℝ) × StateSpace ι := fun w₀ ↦ ((v, μ), w₀)
  have hι_cd : ContDiff ℝ ∞ ι_init := contDiff_const.prodMk contDiff_id
  have hcomp_reg : TauCeti.IsRegularPoint 𝓘(ℝ, StateSpace ι) 𝓘(ℝ, StateSpace ι)
      (H_joint ∘ ι_init) v₀ := by
    rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
    have hcomp_eq : (H_joint ∘ ι_init) = fun w₀ ↦ homotopyFun m A q v w₀ μ := rfl
    rw [hcomp_eq, fderiv_homotopyFun_initParam]
    exact surjective_initParamDerivCLM hv₀ hμ_ne
  have hH_md : MDifferentiableAt 𝓘(ℝ, (StateSpace ι × ℝ) × StateSpace ι) 𝓘(ℝ, StateSpace ι)
      H_joint ((v, μ), v₀) :=
    hH_cd.contMDiff.mdifferentiable (by simp) ((v, μ), v₀)
  have hι_md : MDifferentiableAt 𝓘(ℝ, StateSpace ι) 𝓘(ℝ, (StateSpace ι × ℝ) × StateSpace ι)
      ι_init v₀ :=
    hι_cd.contMDiff.mdifferentiable (by simp) v₀
  have hH_reg_self : TauCeti.IsRegularPoint 𝓘(ℝ, (StateSpace ι × ℝ) × StateSpace ι)
      𝓘(ℝ, StateSpace ι) H_joint ((v, μ), v₀) := by
    rw [TauCeti.isRegularPoint_iff] at hcomp_reg ⊢
    rw [mfderiv_comp v₀ hH_md hι_md, ContinuousLinearMap.coe_comp] at hcomp_reg
    exact hcomp_reg.of_comp
  have hH_reg_prod : TauCeti.IsRegularPoint (𝓘(ℝ, StateSpace ι × ℝ).prod 𝓘(ℝ, StateSpace ι))
      𝓘(ℝ, StateSpace ι) H_joint ((v, μ), v₀) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hH_reg_self
  let pt : (⟨(interiorDomain ι ×ˢ Set.Ioo (0 : ℝ) 2) ×ˢ interiorDomain ι,
      (isOpen_interiorDomain.prod isOpen_Ioo).prod isOpen_interiorDomain⟩ :
    TopologicalSpace.Opens ((StateSpace ι × ℝ) × StateSpace ι)) :=
    ⟨((v, μ), v₀), ⟨⟨_hv, hμ⟩, hv₀⟩⟩
  change TauCeti.IsRegularPoint (𝓘(ℝ, StateSpace ι × ℝ).prod 𝓘(ℝ, StateSpace ι))
    𝓘(ℝ, StateSpace ι) (H_joint ∘ Subtype.val) pt
  exact hH_reg_prod.comp (g := Subtype.val) (TauCeti.isRegularPoint_subtype_val pt)

/-- Measure-zero exceptional parameter set: for every tensor `A` and vector `q`, the set of
initial points `v₀ ∈ interiorDomain ι` for which `0` fails to be a regular value of
`p ↦ homotopyFun m A q p.1.1 v₀ p.1.2` on `interiorDomain ι ×ˢ Set.Ioo 0 2` is a Lebesgue null
set (`TauCeti.IsNullSet`). -/
theorem isNullSet_not_isRegularValue_homotopyFun (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) :
    TauCeti.IsNullSet 𝓘(ℝ, StateSpace ι)
      {v₀ : StateSpace ι | ∃ _ : v₀ ∈ interiorDomain ι,
        ¬ TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
          (fun p : (⟨interiorDomain ι ×ˢ Set.Ioo (0 : ℝ) 2,
              isOpen_interiorDomain.prod isOpen_Ioo⟩ :
            TopologicalSpace.Opens (StateSpace ι × ℝ)) ↦
            homotopyFun m A q p.1.1 v₀ p.1.2) 0} := by
  let U_X : TopologicalSpace.Opens (StateSpace ι × ℝ) :=
    ⟨interiorDomain ι ×ˢ Set.Ioo (0 : ℝ) 2, isOpen_interiorDomain.prod isOpen_Ioo⟩
  let W : TopologicalSpace.Opens (StateSpace ι) :=
    ⟨interiorDomain ι, isOpen_interiorDomain⟩
  let F : (⟨(U_X : Set (StateSpace ι × ℝ)) ×ˢ (W : Set (StateSpace ι)), U_X.2.prod W.2⟩ :
      TopologicalSpace.Opens ((StateSpace ι × ℝ) × StateSpace ι)) → StateSpace ι :=
    fun p ↦ homotopyFun m A q p.1.1.1 p.1.2 p.1.1.2
  have hF : ContMDiff (𝓘(ℝ, StateSpace ι × ℝ).prod 𝓘(ℝ, StateSpace ι))
      𝓘(ℝ, StateSpace ι) ∞ F := by
    have hreord : ContDiff ℝ ∞
        (fun p : (StateSpace ι × ℝ) × StateSpace ι ↦ (p.1.1, p.2, p.1.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have hm : ContMDiff (𝓘(ℝ, StateSpace ι × ℝ).prod 𝓘(ℝ, StateSpace ι))
        𝓘(ℝ, StateSpace ι) ∞ (fun p : (StateSpace ι × ℝ) × StateSpace ι ↦
          homotopyFun m A q p.1.1 p.2 p.1.2) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact ((contDiff_homotopyFun m A q).comp hreord).contMDiff
    exact hm.comp contMDiff_subtype_val
  exact Manifold.isNullSet_not_isRegularValue_prod hF (isRegularValue_homotopyFun_joint m A q)

/-- Density of regular initial points: the set of initial points `v₀ ∈ interiorDomain ι` for
which `0` is a regular value of `p ↦ homotopyFun m A q p.1.1 v₀ p.1.2` on
`interiorDomain ι ×ˢ Set.Ioo 0 2` is dense in `interiorDomain ι`. -/
theorem dense_isRegularValue_homotopyFun (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) :
    Dense {v₀ : (⟨interiorDomain ι, isOpen_interiorDomain⟩ :
        TopologicalSpace.Opens (StateSpace ι)) |
      TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
        (fun p : (⟨interiorDomain ι ×ˢ Set.Ioo (0 : ℝ) 2,
            isOpen_interiorDomain.prod isOpen_Ioo⟩ :
          TopologicalSpace.Opens (StateSpace ι × ℝ)) ↦
          homotopyFun m A q p.1.1 v₀.1 p.1.2) 0} := by
  let U_X : TopologicalSpace.Opens (StateSpace ι × ℝ) :=
    ⟨interiorDomain ι ×ˢ Set.Ioo (0 : ℝ) 2, isOpen_interiorDomain.prod isOpen_Ioo⟩
  let W : TopologicalSpace.Opens (StateSpace ι) :=
    ⟨interiorDomain ι, isOpen_interiorDomain⟩
  let F : (⟨(U_X : Set (StateSpace ι × ℝ)) ×ˢ (W : Set (StateSpace ι)), U_X.2.prod W.2⟩ :
      TopologicalSpace.Opens ((StateSpace ι × ℝ) × StateSpace ι)) → StateSpace ι :=
    fun p ↦ homotopyFun m A q p.1.1.1 p.1.2 p.1.1.2
  have hF : ContMDiff (𝓘(ℝ, StateSpace ι × ℝ).prod 𝓘(ℝ, StateSpace ι))
      𝓘(ℝ, StateSpace ι) ∞ F := by
    have hreord : ContDiff ℝ ∞
        (fun p : (StateSpace ι × ℝ) × StateSpace ι ↦ (p.1.1, p.2, p.1.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have hm : ContMDiff (𝓘(ℝ, StateSpace ι × ℝ).prod 𝓘(ℝ, StateSpace ι))
        𝓘(ℝ, StateSpace ι) ∞ (fun p : (StateSpace ι × ℝ) × StateSpace ι ↦
          homotopyFun m A q p.1.1 p.2 p.1.2) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact ((contDiff_homotopyFun m A q).comp hreord).contMDiff
    exact hm.comp contMDiff_subtype_val
  exact Manifold.dense_setOf_isRegularValue_prod hF (isRegularValue_homotopyFun_joint m A q)

/-- Smoothness (`C^∞`) of the slice map `(v, μ) ↦ homotopyFun m A q v v₀ μ` on
`interiorDomain ι ×ˢ Set.Ioo 0 2`. -/
theorem contMDiff_homotopyFun_slice (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) :
    ContMDiff 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι) ∞
      (fun p : (⟨interiorDomain ι ×ˢ Set.Ioo (0 : ℝ) 2,
          isOpen_interiorDomain.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (StateSpace ι × ℝ)) ↦
        homotopyFun m A q p.1.1 v₀ p.1.2) := by
  have hreord : ContDiff ℝ ∞ (fun p : StateSpace ι × ℝ ↦ (p.1, v₀, p.2)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have hm : ContMDiff 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι) ∞
      (fun p : StateSpace ι × ℝ ↦ homotopyFun m A q p.1 v₀ p.2) :=
    ((contDiff_homotopyFun m A q).comp hreord).contMDiff
  exact hm.comp contMDiff_subtype_val

/-- Dimension count: `finrank ℝ (StateSpace ι × ℝ) - finrank ℝ (StateSpace ι) = 1`. -/
theorem finrank_stateSpace_sub {ι : Type*} [Finite ι] :
    Module.finrank ℝ (StateSpace ι × ℝ) - Module.finrank ℝ (StateSpace ι) = 1 := by
  rw [Module.finrank_prod, Module.finrank_self]
  omega

/-- `1`-dimensional `C^∞` level manifold: whenever `0` is a regular value of
`p ↦ homotopyFun m A q p.1.1 v₀ p.1.2` on `interiorDomain ι ×ˢ Set.Ioo 0 2`, the zero level set
carries the canonical `1`-dimensional `C^∞` manifold structure
`TauCeti.regularLevelChartedSpace`. -/
theorem isManifold_regularHomotopyLevel (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      (fun p : (⟨interiorDomain ι ×ˢ Set.Ioo (0 : ℝ) 2,
          isOpen_interiorDomain.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (StateSpace ι × ℝ)) ↦
        homotopyFun m A q p.1.1 v₀ p.1.2) 0) :
    let := TauCeti.regularLevelChartedSpace
      (fun p _ ↦ (contMDiff_homotopyFun_slice m A q v₀ p).of_le (by simp))
      hreg finrank_stateSpace_sub
    IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞
      {p : (⟨interiorDomain ι ×ˢ Set.Ioo (0 : ℝ) 2,
          isOpen_interiorDomain.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (StateSpace ι × ℝ)) //
        homotopyFun m A q p.1.1 v₀ p.1.2 = 0} :=
  TauCeti.isManifold_regularLevel (by simp)
    (fun p _ ↦ contMDiff_homotopyFun_slice m A q v₀ p) hreg finrank_stateSpace_sub

/-- `1`-dimensional `C^∞` embedded submanifold: whenever `0` is a regular value of
`p ↦ homotopyFun m A q p.1.1 v₀ p.1.2` on `interiorDomain ι ×ˢ Set.Ioo 0 2`, the inclusion of
the zero level set into `interiorDomain ι ×ˢ Set.Ioo 0 2` is a `C^∞` smooth embedding. -/
theorem isSmoothEmbedding_coe_regularHomotopyLevel (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      (fun p : (⟨interiorDomain ι ×ˢ Set.Ioo (0 : ℝ) 2,
          isOpen_interiorDomain.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (StateSpace ι × ℝ)) ↦
        homotopyFun m A q p.1.1 v₀ p.1.2) 0) :
    let := TauCeti.regularLevelChartedSpace
      (fun p _ ↦ (contMDiff_homotopyFun_slice m A q v₀ p).of_le (by simp))
      hreg finrank_stateSpace_sub
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ) ∞
      (Subtype.val :
        {p : (⟨interiorDomain ι ×ˢ Set.Ioo (0 : ℝ) 2,
            isOpen_interiorDomain.prod isOpen_Ioo⟩ :
          TopologicalSpace.Opens (StateSpace ι × ℝ)) //
          homotopyFun m A q p.1.1 v₀ p.1.2 = 0} →
        (⟨interiorDomain ι ×ˢ Set.Ioo (0 : ℝ) 2,
            isOpen_interiorDomain.prod isOpen_Ioo⟩ :
          TopologicalSpace.Opens (StateSpace ι × ℝ))) :=
  TauCeti.isSmoothEmbedding_coe_regularLevel (by simp)
    (fun p _ ↦ contMDiff_homotopyFun_slice m A q v₀ p) hreg finrank_stateSpace_sub

/-- For `v₀ ∈ interiorDomain ι`, the starting point `(v₀, 1)` belongs to the regular zero level
set in `interiorDomain ι ×ˢ Set.Ioo 0 2`. -/
theorem startPoint_mem_regularHomotopyLevel (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) :
    homotopyFun m A q
      ((⟨(v₀, (1 : ℝ)), hv₀, by norm_num⟩ :
        (⟨interiorDomain ι ×ˢ Set.Ioo (0 : ℝ) 2,
            isOpen_interiorDomain.prod isOpen_Ioo⟩ :
          TopologicalSpace.Opens (StateSpace ι × ℝ))).1.1)
      v₀
      ((⟨(v₀, (1 : ℝ)), hv₀, by norm_num⟩ :
        (⟨interiorDomain ι ×ˢ Set.Ioo (0 : ℝ) 2,
            isOpen_interiorDomain.prod isOpen_Ioo⟩ :
          TopologicalSpace.Opens (StateSpace ι × ℝ))).1.2) = 0 :=
  homotopyFun_self_one m A q v₀

end RegularityTheorem

end Papers.arxiv_2205_02042
