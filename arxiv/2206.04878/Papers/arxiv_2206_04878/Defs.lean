/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Manish Krishan Lal,
   Xianfu Wang, "Projecting onto rectangular hyperbolic paraboloids in Hilbert space",
   arXiv:2206.04878, https://arxiv.org/abs/2206.04878, DOI:
   https://doi.org/10.23952/asvao.5.2023.2.04. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Definitions for Projections onto Rectangular Hyperbolic Paraboloids

This module introduces the canonical carriers, constraint sets, unitary rotation, and auxiliary
functions from Bauschke, Lal, and Wang (*Projecting onto rectangular hyperbolic paraboloids in
Hilbert space*, `arXiv:2206.04878`, Sections 1–4):

- `Papers.«arxiv-2206.04878».BetaSpace`: the product `X × X × ℝ` endowed with the $\beta$-weighted
  Hilbert norm `‖(x, y, γ)‖ = √(‖x‖² + ‖y‖² + β² |γ|²)`, together with its canonical linear
  isometry equivalence to `WithLp 2 (X × WithLp 2 (X × ℝ))`.
- `Papers.«arxiv-2206.04878».hyperParaboloid` ($C_\alpha$),
  `Papers.«arxiv-2206.04878».stdHyperParaboloid` ($\widetilde{C}_\alpha$),
  `Papers.«arxiv-2206.04878».crossSet` ($C$),
  `Papers.«arxiv-2206.04878».stdCrossSet` ($\widetilde{C}$), and
  `Papers.«arxiv-2206.04878».crossProdR`.
- `Papers.«arxiv-2206.04878».rotOp`: the $\pi/4$ unitary block rotation $A$.
- `Papers.«arxiv-2206.04878».ConicallyDependent`: conical dependence of vectors.
- `Papers.«arxiv-2206.04878».quinticFun`, `Papers.«arxiv-2206.04878».cubicFun₁`,
  `Papers.«arxiv-2206.04878».cubicFun₂` (`quinticFun_def`, `cubicFun₁_def`, `cubicFun₂_def`), and
  `Papers.«arxiv-2206.04878».scalarObj` (`scalarObj_def`): the scalar objective and root-finding
  functions $g, g_1, g_2$.

## Source correspondence

- `submitted.tex:701-740`: standing hypotheses, $\beta$-weighted product norm on
  $X \times X \times \mathbb{R}$, $C_\alpha$, and conical dependence.
- `submitted.tex:782-824`: $\widetilde{C}_\alpha$ and the unitary operator $A$.
- `submitted.tex:869-873`: minimization objective $f(u, v, \gamma)$.
- `submitted.tex:921-929`: the cross $C$ and $\widetilde{C}$.
- `submitted.tex:1050,1069,1096`: root-finding equations $g$, $g_1$, $g_2$.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2206_04878

/-! ### $\beta$-Weighted Product Hilbert Space $X \times X \times \mathbb{R}$ -/

/-- The product `X × X × ℝ` equipped with the $\beta$-weighted Hilbert norm
`‖(x, y, γ)‖ = √(‖x‖² + ‖y‖² + β² |γ|²)`. -/
@[ext]
structure BetaSpace (X : Type*) {β : ℝ} (hβ : 0 < β) where
  /-- First vector component. -/
  x : X
  /-- Second vector component. -/
  y : X
  /-- Real scalar component. -/
  γ : ℝ

section AlgebraicInstances

variable {X : Type*} {β : ℝ} {hβ : 0 < β}

instance [Zero X] : Zero (BetaSpace X hβ) where
  zero := ⟨0, 0, 0⟩

instance [Add X] : Add (BetaSpace X hβ) where
  add a b := ⟨a.x + b.x, a.y + b.y, a.γ + b.γ⟩

instance [Neg X] : Neg (BetaSpace X hβ) where
  neg a := ⟨-a.x, -a.y, -a.γ⟩

instance [Sub X] : Sub (BetaSpace X hβ) where
  sub a b := ⟨a.x - b.x, a.y - b.y, a.γ - b.γ⟩

instance [SMul ℝ X] : SMul ℝ (BetaSpace X hβ) where
  smul c a := ⟨c • a.x, c • a.y, c * a.γ⟩

@[simp]
theorem BetaSpace.zero_x [Zero X] : (0 : BetaSpace X hβ).x = 0 := by rfl

@[simp]
theorem BetaSpace.zero_y [Zero X] : (0 : BetaSpace X hβ).y = 0 := by rfl

@[simp]
theorem BetaSpace.zero_γ [Zero X] : (0 : BetaSpace X hβ).γ = 0 := by rfl

@[simp]
theorem BetaSpace.add_x [Add X] (a b : BetaSpace X hβ) : (a + b).x = a.x + b.x := by rfl

@[simp]
theorem BetaSpace.add_y [Add X] (a b : BetaSpace X hβ) : (a + b).y = a.y + b.y := by rfl

@[simp]
theorem BetaSpace.add_γ [Add X] (a b : BetaSpace X hβ) : (a + b).γ = a.γ + b.γ := by rfl

@[simp]
theorem BetaSpace.neg_x [Neg X] (a : BetaSpace X hβ) : (-a).x = -a.x := by rfl

@[simp]
theorem BetaSpace.neg_y [Neg X] (a : BetaSpace X hβ) : (-a).y = -a.y := by rfl

@[simp]
theorem BetaSpace.neg_γ [Neg X] (a : BetaSpace X hβ) : (-a).γ = -a.γ := by rfl

@[simp]
theorem BetaSpace.sub_x [Sub X] (a b : BetaSpace X hβ) : (a - b).x = a.x - b.x := by rfl

@[simp]
theorem BetaSpace.sub_y [Sub X] (a b : BetaSpace X hβ) : (a - b).y = a.y - b.y := by rfl

@[simp]
theorem BetaSpace.sub_γ [Sub X] (a b : BetaSpace X hβ) : (a - b).γ = a.γ - b.γ := by rfl

@[simp]
theorem BetaSpace.smul_x [SMul ℝ X] (c : ℝ) (a : BetaSpace X hβ) :
    (c • a).x = c • a.x := by rfl

@[simp]
theorem BetaSpace.smul_y [SMul ℝ X] (c : ℝ) (a : BetaSpace X hβ) :
    (c • a).y = c • a.y := by rfl

@[simp]
theorem BetaSpace.smul_γ [SMul ℝ X] (c : ℝ) (a : BetaSpace X hβ) :
    (c • a).γ = c * a.γ := by rfl

@[simp]
theorem BetaSpace.mk_add_mk [Add X] (x₁ y₁ : X) (γ₁ : ℝ) (x₂ y₂ : X) (γ₂ : ℝ) :
    (⟨x₁, y₁, γ₁⟩ : BetaSpace X hβ) + ⟨x₂, y₂, γ₂⟩ = ⟨x₁ + x₂, y₁ + y₂, γ₁ + γ₂⟩ := by rfl

@[simp]
theorem BetaSpace.mk_sub_mk [Sub X] (x₁ y₁ : X) (γ₁ : ℝ) (x₂ y₂ : X) (γ₂ : ℝ) :
    (⟨x₁, y₁, γ₁⟩ : BetaSpace X hβ) - ⟨x₂, y₂, γ₂⟩ = ⟨x₁ - x₂, y₁ - y₂, γ₁ - γ₂⟩ := by rfl

@[simp]
theorem BetaSpace.smul_mk [SMul ℝ X] (c : ℝ) (x y : X) (γ : ℝ) :
    c • (⟨x, y, γ⟩ : BetaSpace X hβ) = ⟨c • x, c • y, c * γ⟩ := by rfl

instance [AddCommGroup X] : AddCommGroup (BetaSpace X hβ) where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul n a := ⟨n • a.x, n • a.y, n • a.γ⟩
  nsmul_zero a := BetaSpace.ext (AddMonoid.nsmul_zero a.x) (AddMonoid.nsmul_zero a.y)
    (AddMonoid.nsmul_zero a.γ)
  nsmul_succ n a := BetaSpace.ext (AddMonoid.nsmul_succ n a.x) (AddMonoid.nsmul_succ n a.y)
    (AddMonoid.nsmul_succ n a.γ)
  neg := (-·)
  sub := (· - ·)
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul n a := ⟨n • a.x, n • a.y, n • a.γ⟩
  zsmul_zero' a := BetaSpace.ext (SubNegMonoid.zsmul_zero' a.x) (SubNegMonoid.zsmul_zero' a.y)
    (SubNegMonoid.zsmul_zero' a.γ)
  zsmul_succ' n a := BetaSpace.ext (SubNegMonoid.zsmul_succ' n a.x) (SubNegMonoid.zsmul_succ' n a.y)
    (SubNegMonoid.zsmul_succ' n a.γ)
  zsmul_neg' n a := BetaSpace.ext (SubNegMonoid.zsmul_neg' n a.x) (SubNegMonoid.zsmul_neg' n a.y)
    (SubNegMonoid.zsmul_neg' n a.γ)
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]

instance [AddCommGroup X] [Module ℝ X] : Module ℝ (BetaSpace X hβ) where
  smul := (· • ·)
  one_smul a := by ext <;> simp
  mul_smul c₁ c₂ a := by ext <;> simp [mul_smul, mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [smul_add, mul_add]
  add_smul c₁ c₂ a := by ext <;> simp [add_smul, add_mul]
  zero_smul a := by ext <;> simp

end AlgebraicInstances

/-- Canonical linear equivalence identifying `BetaSpace X hβ` with
`WithLp 2 (X × WithLp 2 (X × ℝ))` via `(x, y, γ) ↦ (x, y, β * γ)`. -/
noncomputable def BetaSpace.toProdL2 (X : Type*) [AddCommGroup X] [Module ℝ X] {β : ℝ}
    (hβ : 0 < β) : BetaSpace X hβ ≃ₗ[ℝ] WithLp 2 (X × WithLp 2 (X × ℝ)) where
  toFun z := WithLp.toLp 2 (z.x, WithLp.toLp 2 (z.y, β * z.γ))
  invFun w := ⟨w.fst, w.snd.fst, β⁻¹ * w.snd.snd⟩
  map_add' a b := by
    apply WithLp.ofLp_injective
    ext
    · simp
    · apply WithLp.ofLp_injective
      ext <;> simp [mul_add]
  map_smul' c a := by
    apply WithLp.ofLp_injective
    ext
    · simp
    · apply WithLp.ofLp_injective
      ext <;> simp [mul_left_comm]
  left_inv z := by ext <;> simp [hβ.ne']
  right_inv w := by
    apply WithLp.ofLp_injective
    ext
    · rfl
    · apply WithLp.ofLp_injective
      ext <;> simp [hβ.ne']

@[simp]
theorem BetaSpace.toProdL2_apply {X : Type*} [AddCommGroup X] [Module ℝ X] {β : ℝ}
    (hβ : 0 < β) (z : BetaSpace X hβ) :
    BetaSpace.toProdL2 X hβ z = WithLp.toLp 2 (z.x, WithLp.toLp 2 (z.y, β * z.γ)) := by rfl

@[simp]
theorem BetaSpace.toProdL2_symm_apply {X : Type*} [AddCommGroup X] [Module ℝ X] {β : ℝ}
    (hβ : 0 < β) (w : WithLp 2 (X × WithLp 2 (X × ℝ))) :
    (BetaSpace.toProdL2 X hβ).symm w = ⟨w.fst, w.snd.fst, β⁻¹ * w.snd.snd⟩ := by rfl

section InnerProductInstances

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {β : ℝ} {hβ : 0 < β}

noncomputable instance : NormedAddCommGroup (BetaSpace X hβ) :=
  NormedAddCommGroup.induced (BetaSpace X hβ) (WithLp 2 (X × WithLp 2 (X × ℝ)))
    (BetaSpace.toProdL2 X hβ).toAddMonoidHom (BetaSpace.toProdL2 X hβ).injective

noncomputable instance : NormedSpace ℝ (BetaSpace X hβ) :=
  NormedSpace.induced ℝ (BetaSpace X hβ) (WithLp 2 (X × WithLp 2 (X × ℝ)))
    (BetaSpace.toProdL2 X hβ).toLinearMap

noncomputable instance : InnerProductSpace ℝ (BetaSpace X hβ) where
  inner a b := ⟪BetaSpace.toProdL2 X hβ a, BetaSpace.toProdL2 X hβ b⟫
  norm_sq_eq_re_inner x := by
    change ‖BetaSpace.toProdL2 X hβ x‖ ^ 2 =
      RCLike.re ⟪BetaSpace.toProdL2 X hβ x, BetaSpace.toProdL2 X hβ x⟫
    exact norm_sq_eq_re_inner _
  conj_inner_symm x y := inner_conj_symm _ _
  add_left x y z := by
    change ⟪BetaSpace.toProdL2 X hβ (x + y), BetaSpace.toProdL2 X hβ z⟫ = _
    rw [map_add, inner_add_left]
  smul_left x y r := by
    change ⟪BetaSpace.toProdL2 X hβ (r • x), BetaSpace.toProdL2 X hβ y⟫ = _
    rw [map_smul, inner_smul_left]

end InnerProductInstances

/-- The canonical linear isometry equivalence `BetaSpace X hβ ≃ₗᵢ[ℝ]
WithLp 2 (X × WithLp 2 (X × ℝ))`. -/
noncomputable def BetaSpace.toProdL2Iso (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} (hβ : 0 < β) :
    BetaSpace X hβ ≃ₗᵢ[ℝ] WithLp 2 (X × WithLp 2 (X × ℝ)) where
  toLinearEquiv := BetaSpace.toProdL2 X hβ
  norm_map' _ := by rfl

@[simp]
theorem BetaSpace.toProdL2Iso_apply {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) (z : BetaSpace X hβ) :
    BetaSpace.toProdL2Iso X hβ z =
      WithLp.toLp 2 (z.x, WithLp.toLp 2 (z.y, β * z.γ)) := by rfl

@[simp]
theorem BetaSpace.toProdL2Iso_symm_apply {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} (hβ : 0 < β) (w : WithLp 2 (X × WithLp 2 (X × ℝ))) :
    (BetaSpace.toProdL2Iso X hβ).symm w = ⟨w.fst, w.snd.fst, β⁻¹ * w.snd.snd⟩ := by rfl

section NormAndInner

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {β : ℝ} {hβ : 0 < β}

instance [CompleteSpace X] : CompleteSpace (BetaSpace X hβ) :=
  (BetaSpace.toProdL2Iso X hβ).toIsometryEquiv.completeSpace_iff.mpr inferInstance

instance [FiniteDimensional ℝ X] : FiniteDimensional ℝ (BetaSpace X hβ) :=
  (BetaSpace.toProdL2 X hβ).symm.finiteDimensional

instance [FiniteDimensional ℝ X] : ProperSpace (BetaSpace X hβ) :=
  FiniteDimensional.proper ℝ (BetaSpace X hβ)

/-- Squared-norm identity on `BetaSpace X hβ`. -/
@[simp]
theorem BetaSpace.norm_sq_eq (z : BetaSpace X hβ) :
    ‖z‖ ^ 2 = ‖z.x‖ ^ 2 + ‖z.y‖ ^ 2 + β ^ 2 * |z.γ| ^ 2 := by
  change ‖BetaSpace.toProdL2 X hβ z‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [BetaSpace.toProdL2_apply, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
  ring

/-- Norm formula `‖(x, y, γ)‖ = √(‖x‖² + ‖y‖² + β² |γ|²)`. -/
theorem BetaSpace.norm_eq_sqrt (z : BetaSpace X hβ) :
    ‖z‖ = √(‖z.x‖ ^ 2 + ‖z.y‖ ^ 2 + β ^ 2 * |z.γ| ^ 2) := by
  rw [← BetaSpace.norm_sq_eq, Real.sqrt_sq (norm_nonneg z)]

/-- Inner-product identity on `BetaSpace X hβ`. -/
@[simp]
theorem BetaSpace.inner_eq (a b : BetaSpace X hβ) :
    ⟪a, b⟫ = ⟪a.x, b.x⟫ + ⟪a.y, b.y⟫ + β ^ 2 * (a.γ * b.γ) := by
  change ⟪BetaSpace.toProdL2 X hβ a, BetaSpace.toProdL2 X hβ b⟫ = _
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [BetaSpace.toProdL2_apply, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
  ring

end NormAndInner

/-- Canonical linear equivalence `BetaSpace X hβ ≃ₗ[ℝ] WithLp 2 (X × X) × ℝ`. -/
noncomputable def BetaSpace.toPairProdEquiv (X : Type*) [AddCommGroup X] [Module ℝ X]
    {β : ℝ} (hβ : 0 < β) :
    BetaSpace X hβ ≃ₗ[ℝ] WithLp 2 (X × X) × ℝ where
  toFun z := (WithLp.toLp 2 (z.x, z.y), z.γ)
  invFun w := ⟨w.1.fst, w.1.snd, w.2⟩
  map_add' a b := by
    ext
    · apply WithLp.ofLp_injective
      ext <;> simp
    · simp
  map_smul' c a := by
    ext
    · apply WithLp.ofLp_injective
      ext <;> simp
    · simp
  left_inv z := by ext <;> rfl
  right_inv w := by
    ext
    · apply WithLp.ofLp_injective
      ext <;> rfl
    · rfl

@[simp]
theorem BetaSpace.toPairProdEquiv_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    {β : ℝ} (hβ : 0 < β) (z : BetaSpace X hβ) :
    BetaSpace.toPairProdEquiv X hβ z = (WithLp.toLp 2 (z.x, z.y), z.γ) := by rfl

@[simp]
theorem BetaSpace.toPairProdEquiv_symm_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    {β : ℝ} (hβ : 0 < β) (w : WithLp 2 (X × X) × ℝ) :
    (BetaSpace.toPairProdEquiv X hβ).symm w = ⟨w.1.fst, w.1.snd, w.2⟩ := by rfl

/-- Canonical linear isometry equivalence
`BetaSpace X hβ ≃ₗᵢ[ℝ] WithLp 2 (WithLp 2 (X × X) × ℝ)` via `((x, y), β * γ)`. -/
noncomputable def BetaSpace.toPairProdL2Iso (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} (hβ : 0 < β) :
    BetaSpace X hβ ≃ₗᵢ[ℝ] WithLp 2 (WithLp 2 (X × X) × ℝ) where
  toFun z := WithLp.toLp 2 (WithLp.toLp 2 (z.x, z.y), β * z.γ)
  invFun w := ⟨w.fst.fst, w.fst.snd, β⁻¹ * w.snd⟩
  map_add' a b := by
    apply WithLp.ofLp_injective
    ext
    · apply WithLp.ofLp_injective
      ext <;> simp
    · simp [mul_add]
  map_smul' c a := by
    apply WithLp.ofLp_injective
    ext
    · apply WithLp.ofLp_injective
      ext <;> simp
    · simp [mul_left_comm]
  left_inv z := by ext <;> simp [hβ.ne']
  right_inv w := by
    apply WithLp.ofLp_injective
    ext
    · apply WithLp.ofLp_injective
      ext <;> rfl
    · simp [hβ.ne']
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖WithLp.toLp 2 (WithLp.toLp 2 (z.x, z.y), β * z.γ)‖ ^ 2 = ‖z‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, BetaSpace.norm_sq_eq]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
    ring

@[simp]
theorem BetaSpace.toPairProdL2Iso_apply {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} (hβ : 0 < β) (z : BetaSpace X hβ) :
    BetaSpace.toPairProdL2Iso X hβ z =
      WithLp.toLp 2 (WithLp.toLp 2 (z.x, z.y), β * z.γ) := by rfl

@[simp]
theorem BetaSpace.toPairProdL2Iso_symm_apply {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} (hβ : 0 < β) (w : WithLp 2 (WithLp 2 (X × X) × ℝ)) :
    (BetaSpace.toPairProdL2Iso X hβ).symm w = ⟨w.fst.fst, w.fst.snd, β⁻¹ * w.snd⟩ := by rfl

/-! ### Constraint Sets, Unitary Rotation, and Conical Dependence -/

/-- The rectangular hyperbolic paraboloid $C_\alpha = \{(x, y, \gamma) \mid \langle x, y \rangle =
\alpha \gamma\}$. -/
def hyperParaboloid (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) (α : ℝ) : Set (BetaSpace X hβ) :=
  {z | ⟪z.x, z.y⟫ = α * z.γ}

theorem hyperParaboloid_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    hyperParaboloid X hβ α = {z | ⟪z.x, z.y⟫ = α * z.γ} := by rfl

@[simp]
theorem mem_hyperParaboloid_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} {hβ : 0 < β} {α : ℝ} {z : BetaSpace X hβ} :
    z ∈ hyperParaboloid X hβ α ↔ ⟪z.x, z.y⟫ = α * z.γ := Iff.rfl

/-- The standard rectangular hyperbolic paraboloid
$\widetilde{C}_\alpha = \{(u, v, \gamma) \mid \|u\|^2 - \|v\|^2 = 2\alpha\gamma\}$. -/
def stdHyperParaboloid (X : Type*) [NormedAddCommGroup X]
    {β : ℝ} (hβ : 0 < β) (α : ℝ) : Set (BetaSpace X hβ) :=
  {z | ‖z.x‖ ^ 2 - ‖z.y‖ ^ 2 = 2 * α * z.γ}

theorem stdHyperParaboloid_def {X : Type*} [NormedAddCommGroup X]
    {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    stdHyperParaboloid X hβ α = {z | ‖z.x‖ ^ 2 - ‖z.y‖ ^ 2 = 2 * α * z.γ} := by rfl

@[simp]
theorem mem_stdHyperParaboloid_iff {X : Type*} [NormedAddCommGroup X]
    {β : ℝ} {hβ : 0 < β} {α : ℝ} {z : BetaSpace X hβ} :
    z ∈ stdHyperParaboloid X hβ α ↔ ‖z.x‖ ^ 2 - ‖z.y‖ ^ 2 = 2 * α * z.γ := Iff.rfl

/-- The cross $C = \{(x, y) \in X \times X \mid \langle x, y \rangle = 0\}$. -/
def crossSet (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    Set (WithLp 2 (X × X)) :=
  {p | ⟪p.fst, p.snd⟫ = 0}

theorem crossSet_def (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    crossSet X = {p : WithLp 2 (X × X) | ⟪p.fst, p.snd⟫ = 0} := by rfl

@[simp]
theorem mem_crossSet_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {p : WithLp 2 (X × X)} :
    p ∈ crossSet X ↔ ⟪p.fst, p.snd⟫ = 0 := Iff.rfl

/-- The standard cross $\widetilde{C} = \{(u, v) \in X \times X \mid \|u\|^2 - \|v\|^2 = 0\}$. -/
def stdCrossSet (X : Type*) [NormedAddCommGroup X] :
    Set (WithLp 2 (X × X)) :=
  {p | ‖p.fst‖ ^ 2 - ‖p.snd‖ ^ 2 = 0}

theorem stdCrossSet_def (X : Type*) [NormedAddCommGroup X] :
    stdCrossSet X = {p : WithLp 2 (X × X) | ‖p.fst‖ ^ 2 - ‖p.snd‖ ^ 2 = 0} := by rfl

@[simp]
theorem mem_stdCrossSet_iff {X : Type*} [NormedAddCommGroup X]
    {p : WithLp 2 (X × X)} :
    p ∈ stdCrossSet X ↔ ‖p.fst‖ ^ 2 - ‖p.snd‖ ^ 2 = 0 := Iff.rfl

/-- Embedding of `S × ℝ` into `BetaSpace X hβ` for `S : Set (WithLp 2 (X × X))`. -/
def crossProdR {X : Type*} {β : ℝ} (hβ : 0 < β) (S : Set (WithLp 2 (X × X))) :
    Set (BetaSpace X hβ) :=
  {z | WithLp.toLp 2 (z.x, z.y) ∈ S}

theorem crossProdR_def {X : Type*} {β : ℝ} (hβ : 0 < β) (S : Set (WithLp 2 (X × X))) :
    crossProdR hβ S = {z | WithLp.toLp 2 (z.x, z.y) ∈ S} := by rfl

@[simp]
theorem mem_crossProdR_iff {X : Type*} {β : ℝ} {hβ : 0 < β}
    {S : Set (WithLp 2 (X × X))} {z : BetaSpace X hβ} :
    z ∈ crossProdR hβ S ↔ WithLp.toLp 2 (z.x, z.y) ∈ S := Iff.rfl

/-- The $\pi/4$ unitary rotation operator
$A(u, v, \gamma) = ((u - v)/\sqrt{2}, (u + v)/\sqrt{2}, \gamma)$ on `BetaSpace X hβ`. -/
noncomputable def rotOp (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) : BetaSpace X hβ ≃ₗᵢ[ℝ] BetaSpace X hβ where
  toFun z := ⟨(√2)⁻¹ • (z.x - z.y), (√2)⁻¹ • (z.x + z.y), z.γ⟩
  invFun w := ⟨(√2)⁻¹ • (w.x + w.y), (√2)⁻¹ • (-w.x + w.y), w.γ⟩
  map_add' a b := by
    ext
    · simp only [BetaSpace.add_x, BetaSpace.add_y, smul_add, smul_sub]
      abel
    · simp only [BetaSpace.add_x, BetaSpace.add_y, smul_add]
      abel
    · simp
  map_smul' c a := by
    ext
    · simp only [BetaSpace.smul_x, BetaSpace.smul_y, RingHom.id_apply, smul_sub,
        smul_comm (√2)⁻¹ c]
    · simp only [BetaSpace.smul_x, BetaSpace.smul_y, RingHom.id_apply, smul_add,
        smul_comm (√2)⁻¹ c]
    · simp
  left_inv z := by
    have h2 : (√2)⁻¹ * (√2)⁻¹ * 2 = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num), inv_mul_cancel₀ (by norm_num)]
    ext
    · change (√2)⁻¹ • ((√2)⁻¹ • (z.x - z.y) + (√2)⁻¹ • (z.x + z.y)) = z.x
      rw [← smul_add, show (z.x - z.y) + (z.x + z.y) = (2 : ℝ) • z.x by
        rw [two_smul]; abel, smul_smul, smul_smul, h2, one_smul]
    · change (√2)⁻¹ • (-((√2)⁻¹ • (z.x - z.y)) + (√2)⁻¹ • (z.x + z.y)) = z.y
      rw [← smul_neg, ← smul_add, show -(z.x - z.y) + (z.x + z.y) = (2 : ℝ) • z.y by
        rw [two_smul]; abel, smul_smul, smul_smul, h2, one_smul]
    · rfl
  right_inv w := by
    have h2 : (√2)⁻¹ * (√2)⁻¹ * 2 = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num), inv_mul_cancel₀ (by norm_num)]
    ext
    · change (√2)⁻¹ • ((√2)⁻¹ • (w.x + w.y) - (√2)⁻¹ • (-w.x + w.y)) = w.x
      rw [← smul_sub, show (w.x + w.y) - (-w.x + w.y) = (2 : ℝ) • w.x by
        rw [two_smul]; abel, smul_smul, smul_smul, h2, one_smul]
    · change (√2)⁻¹ • ((√2)⁻¹ • (w.x + w.y) + (√2)⁻¹ • (-w.x + w.y)) = w.y
      rw [← smul_add, show (w.x + w.y) + (-w.x + w.y) = (2 : ℝ) • w.y by
        rw [two_smul]; abel, smul_smul, smul_smul, h2, one_smul]
    · rfl
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖(⟨(√2)⁻¹ • (z.x - z.y), (√2)⁻¹ • (z.x + z.y), z.γ⟩ : BetaSpace X hβ)‖ ^ 2 =
      ‖z‖ ^ 2
    rw [BetaSpace.norm_sq_eq, BetaSpace.norm_sq_eq]
    have hinv : ((√2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, hinv,
      norm_sub_sq_real, norm_add_sq_real]
    ring

@[simp]
theorem rotOp_apply {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) (z : BetaSpace X hβ) :
    rotOp X hβ z = ⟨(√2)⁻¹ • (z.x - z.y), (√2)⁻¹ • (z.x + z.y), z.γ⟩ := by rfl

@[simp]
theorem rotOp_symm_apply {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) (w : BetaSpace X hβ) :
    (rotOp X hβ).symm w = ⟨(√2)⁻¹ • (w.x + w.y), (√2)⁻¹ • (-w.x + w.y), w.γ⟩ := by rfl

/-- Two vectors `x, x₀ : X` are *conically dependent* if `x = s • x₀` or `x₀ = s • x` for some
`s ≥ 0`. -/
def ConicallyDependent {X : Type*} [SMul ℝ X] (x x₀ : X) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ (x = s • x₀ ∨ x₀ = s • x)

theorem conicallyDependent_def {X : Type*} [SMul ℝ X] (x x₀ : X) :
    ConicallyDependent x x₀ = ∃ s : ℝ, 0 ≤ s ∧ (x = s • x₀ ∨ x₀ = s • x) := by rfl

theorem conicallyDependent_iff {X : Type*} [SMul ℝ X] {x x₀ : X} :
    ConicallyDependent x x₀ ↔ ∃ s : ℝ, 0 ≤ s ∧ (x = s • x₀ ∨ x₀ = s • x) := Iff.rfl

theorem ConicallyDependent.symm {X : Type*} [SMul ℝ X] {x x₀ : X}
    (h : ConicallyDependent x x₀) : ConicallyDependent x₀ x :=
  let ⟨s, hs, hor⟩ := h
  ⟨s, hs, hor.symm⟩

@[simp]
theorem conicallyDependent_zero_left {X : Type*} [AddCommGroup X] [Module ℝ X] (x₀ : X) :
    ConicallyDependent (0 : X) x₀ :=
  ⟨0, le_rfl, Or.inl (zero_smul ℝ x₀).symm⟩

@[simp]
theorem conicallyDependent_zero_right {X : Type*} [AddCommGroup X] [Module ℝ X] (x : X) :
    ConicallyDependent x (0 : X) :=
  ⟨0, le_rfl, Or.inr (zero_smul ℝ x).symm⟩

/-! ### Objective and Scalar Root-Finding Polynomials -/

/-- The squared $\beta$-weighted distance objective $f(z) = \|z - z_0\|_\beta^2$. -/
noncomputable def stdProjObj {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) (z₀ z : BetaSpace X hβ) : ℝ :=
  ‖z - z₀‖ ^ 2

theorem stdProjObj_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) (z₀ z : BetaSpace X hβ) :
    stdProjObj hβ z₀ z = ‖z - z₀‖ ^ 2 := by rfl

@[simp]
theorem stdProjObj_apply {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) (z₀ z : BetaSpace X hβ) :
    stdProjObj hβ z₀ z =
      ‖z.x - z₀.x‖ ^ 2 + ‖z.y - z₀.y‖ ^ 2 + β ^ 2 * |z.γ - z₀.γ| ^ 2 := by
  rw [stdProjObj_def, BetaSpace.norm_sq_eq]
  simp

/-- Quintic rational function $g(\lambda) = \frac{(\lambda^2 + 1) p - 2\lambda q}{(1 - \lambda^2)^2}
- \frac{2\lambda\alpha^2}{\beta^2} - 2\alpha\gamma_0$. -/
noncomputable def quinticFun (α β p q γ₀ lam : ℝ) : ℝ :=
  ((lam ^ 2 + 1) * p - 2 * lam * q) / (1 - lam ^ 2) ^ 2 -
    2 * lam * α ^ 2 / β ^ 2 - 2 * α * γ₀

theorem quinticFun_def (α β p q γ₀ lam : ℝ) :
    quinticFun α β p q γ₀ lam =
      ((lam ^ 2 + 1) * p - 2 * lam * q) / (1 - lam ^ 2) ^ 2 -
        2 * lam * α ^ 2 / β ^ 2 - 2 * α * γ₀ := by rfl

/-- First boundary cubic rational function
$g_1(\lambda) = \frac{n}{(1 - \lambda)^2} + \frac{2\lambda\alpha^2}{\beta^2} + 2\alpha\gamma_0$. -/
noncomputable def cubicFun₁ (α β n γ₀ lam : ℝ) : ℝ :=
  n / (1 - lam) ^ 2 + 2 * lam * α ^ 2 / β ^ 2 + 2 * α * γ₀

theorem cubicFun₁_def (α β n γ₀ lam : ℝ) :
    cubicFun₁ α β n γ₀ lam =
      n / (1 - lam) ^ 2 + 2 * lam * α ^ 2 / β ^ 2 + 2 * α * γ₀ := by rfl

/-- Second boundary cubic rational function
$g_2(\lambda) = \frac{n}{(1 + \lambda)^2} - \frac{2\lambda\alpha^2}{\beta^2} - 2\alpha\gamma_0$. -/
noncomputable def cubicFun₂ (α β n γ₀ lam : ℝ) : ℝ :=
  n / (1 + lam) ^ 2 - 2 * lam * α ^ 2 / β ^ 2 - 2 * α * γ₀

theorem cubicFun₂_def (α β n γ₀ lam : ℝ) :
    cubicFun₂ α β n γ₀ lam =
      n / (1 + lam) ^ 2 - 2 * lam * α ^ 2 / β ^ 2 - 2 * α * γ₀ := by rfl

/-- Reduced two-variable norm objective $(a - a_0)^2 + (b - b_0)^2 +
\beta^2 \bigl(\frac{a^2 - b^2}{2\alpha} - \gamma_0\bigr)^2$ on $[0, \infty)^2$. -/
noncomputable def scalarObj (α β a₀ b₀ γ₀ a b : ℝ) : ℝ :=
  (a - a₀) ^ 2 + (b - b₀) ^ 2 + β ^ 2 * ((a ^ 2 - b ^ 2) / (2 * α) - γ₀) ^ 2

theorem scalarObj_def (α β a₀ b₀ γ₀ a b : ℝ) :
    scalarObj α β a₀ b₀ γ₀ a b =
      (a - a₀) ^ 2 + (b - b₀) ^ 2 + β ^ 2 * ((a ^ 2 - b ^ 2) / (2 * α) - γ₀) ^ 2 := by rfl

end Papers.arxiv_2206_04878
