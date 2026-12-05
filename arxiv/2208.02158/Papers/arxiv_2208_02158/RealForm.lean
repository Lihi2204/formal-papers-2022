module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Boumuki, "An example of a domain
   in a complex flag manifold", arXiv:2208.02158 (v1), https://arxiv.org/abs/2208.02158. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Papers.arxiv_2208_02158.Algebra
public import TauCeti.Topology.Algebra.Quaternion.Unitary
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Homotopy.Product
import TauCeti.Algebra.Lie.Symplectic.Basic

/-!
# Real Form Sp(1, 1), Compact Subgroups S, Sp(2), K, and Intersections

This module formalizes the indefinite real form $G = Sp(1, 1) \subset Sp(2, \mathbb{C})$, its
real Lie algebra $\mathfrak{sp}(1, 1)$, the compact subgroup $S \cong U(1) \times Sp(1) \subset G$,
the maximal compact subgroup $Sp(2) = Sp(2, \mathbb{C}) \cap U(4)$ and
$K = G \cap Sp(2) \cong SU(2) \times SU(2)$, together with claims `(i)` and `(iv)` and the Lie
subalgebra generation $\mathfrak{k}_\mathbb{C} \vee \mathfrak{b} = \mathfrak{sp}(2, \mathbb{C})$
from Nobutaka Boumuki, *An example of a domain in a complex flag manifold* (`arXiv:2208.02158v1`,
Section 1 and Example 1).

## Main declarations

- `Papers.«arxiv-2208.02158».K11`: the signature matrix $\mathrm{diag}(1, -1, 1, -1)$.
- `Papers.«arxiv-2208.02158».G`: the real form $Sp(1, 1) \le Sp(2, \mathbb{C})$.
- `Papers.«arxiv-2208.02158».gReal`, `Papers.«arxiv-2208.02158».gRealPart`,
  `Papers.«arxiv-2208.02158».gImagPart`: the real Lie algebra $\mathfrak{sp}(1, 1)$ and the
  canonical real-imaginary decomposition $\mathfrak{sp}(2, \mathbb{C}) = \mathfrak{sp}(1, 1) +
  i\,\mathfrak{sp}(1, 1)$.
- `Papers.«arxiv-2208.02158».S`, `Papers.«arxiv-2208.02158».sContinuousMulEquiv`,
  `Papers.«arxiv-2208.02158».sContinuousMulEquivQuat`: the compact connected subgroup
  $S \cong U(1) \times Sp(1) \cong U(1) \times SU(2)$ inside $G$.
- `Papers.«arxiv-2208.02158».S_mul_B_subset_Q`: condition `(iv)` $S B \subset Q$.
- `Papers.«arxiv-2208.02158».mem_G_inf_B_iff`, `Papers.«arxiv-2208.02158».S_inf_B_eq_G_inf_B`,
  `Papers.«arxiv-2208.02158».sInfBContinuousMulEquiv`: condition `(i)`
  $S \cap B = G \cap B \cong U(1) \times U(1)$.
- `Papers.«arxiv-2208.02158».Sp2`, `Papers.«arxiv-2208.02158».K`,
  `Papers.«arxiv-2208.02158».KC`, `Papers.«arxiv-2208.02158».kAlg`,
  `Papers.«arxiv-2208.02158».kAlg_sup_bAlg_eq_top`: the maximal compact subgroup $Sp(2)$,
  $K = G \cap Sp(2) \cong SU(2) \times SU(2)$, its complexification $K_\mathbb{C}$, and
  $\mathfrak{k}_\mathbb{C} \vee \mathfrak{b} = \mathfrak{sp}(2, \mathbb{C})$.
-/

public section

namespace Papers.arxiv_2208_02158

open Matrix
open scoped Quaternion

/-! ### The signature matrix `K11` and the real form `G = Sp(1, 1)` -/

/-- The indefinite Hermitian form matrix `diag(1, -1, 1, -1)` on `Fin 2 ⊕ Fin 2`. -/
def K11 : Mat4 :=
  Matrix.diagonal (Sum.elim ![1, -1] ![1, -1])

@[simp]
theorem K11_apply_zero_zero : K11 (.inl 0) (.inl 0) = 1 := by
  rw [K11, Matrix.diagonal_apply_eq]; rfl

@[simp]
theorem K11_apply_one_one : K11 (.inl 1) (.inl 1) = -1 := by
  rw [K11, Matrix.diagonal_apply_eq]; rfl

@[simp]
theorem K11_apply_two_two : K11 (.inr 0) (.inr 0) = 1 := by
  rw [K11, Matrix.diagonal_apply_eq]; rfl

@[simp]
theorem K11_apply_three_three : K11 (.inr 1) (.inr 1) = -1 := by
  rw [K11, Matrix.diagonal_apply_eq]; rfl

@[simp]
theorem K11_apply_ne {i j : Fin 2 ⊕ Fin 2} (h : i ≠ j) : K11 i j = 0 := by
  rw [K11, Matrix.diagonal_apply_ne _ h]

@[simp]
theorem K11_conjTranspose : K11ᴴ = K11 := by
  rw [K11, Matrix.diagonal_conjTranspose]
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;> simp

@[simp]
theorem K11_transpose : K11ᵀ = K11 := by
  rw [K11, Matrix.diagonal_transpose]

@[simp]
theorem K11_mul_K11 : K11 * K11 = 1 := by
  rw [K11, Matrix.diagonal_mul_diagonal]
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;> simp

@[simp]
theorem K11_mul_J : K11 * J (Fin 2) ℂ = J (Fin 2) ℂ * K11 := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J, K11]

/-- The signature matrix `K11` belongs to `Sp(2, ℂ)`. -/
def k11Sp : Sp2C :=
  ⟨K11, by
    rw [SymplecticGroup.mem_iff']
    calc K11ᵀ * J (Fin 2) ℂ * K11
        = K11 * (J (Fin 2) ℂ * K11) := by rw [K11_transpose, Matrix.mul_assoc]
      _ = K11 * (K11 * J (Fin 2) ℂ) := by rw [K11_mul_J]
      _ = (K11 * K11) * J (Fin 2) ℂ := by rw [Matrix.mul_assoc]
      _ = J (Fin 2) ℂ := by rw [K11_mul_K11, one_mul]⟩

@[simp]
theorem coe_k11Sp : (k11Sp : Mat4) = K11 := by
  rw [k11Sp]

@[simp]
theorem k11Sp_inv : k11Sp⁻¹ = k11Sp := by
  apply inv_eq_of_mul_eq_one_left
  ext1
  exact K11_mul_K11

private lemma coe_inv_mul_G (g : Sp2C) : ((g⁻¹ : Sp2C) : Mat4) * (g : Mat4) = 1 := by
  rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl

private lemma coe_mul_inv_G (g : Sp2C) : (g : Mat4) * ((g⁻¹ : Sp2C) : Mat4) = 1 := by
  rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl

private lemma continuous_conjTranspose_mat {α : Type*} [TopologicalSpace α]
    (f : α → Mat4) (hf : Continuous f) : Continuous (fun x ↦ (f x)ᴴ) :=
  continuous_matrix fun i j ↦
    continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hf))

/-- The indefinite real symplectic subgroup `G = Sp(1, 1)` inside `Sp(2, ℂ)`. -/
def G : Subgroup Sp2C where
  carrier := {g | (g : Mat4)ᴴ * K11 * (g : Mat4) = K11}
  one_mem' := by simp
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change ((g₁ : Mat4) * (g₂ : Mat4))ᴴ * K11 * ((g₁ : Mat4) * (g₂ : Mat4)) = K11
    rw [Matrix.conjTranspose_mul]
    calc (g₂ : Mat4)ᴴ * (g₁ : Mat4)ᴴ * K11 * ((g₁ : Mat4) * (g₂ : Mat4))
        = (g₂ : Mat4)ᴴ * ((g₁ : Mat4)ᴴ * K11 * (g₁ : Mat4)) * (g₂ : Mat4) := by
          simp only [Matrix.mul_assoc]
      _ = (g₂ : Mat4)ᴴ * K11 * (g₂ : Mat4) := by rw [h₁]
      _ = K11 := h₂
  inv_mem' {g} hg := by
    have h1 : ((g⁻¹ : Sp2C) : Mat4)ᴴ * ((g : Mat4)ᴴ * K11 * (g : Mat4)) *
        ((g⁻¹ : Sp2C) : Mat4) = ((g⁻¹ : Sp2C) : Mat4)ᴴ * K11 * ((g⁻¹ : Sp2C) : Mat4) := by
      rw [hg]
    have hLHS : ((g⁻¹ : Sp2C) : Mat4)ᴴ * ((g : Mat4)ᴴ * K11 * (g : Mat4)) *
        ((g⁻¹ : Sp2C) : Mat4) = K11 := by
      calc ((g⁻¹ : Sp2C) : Mat4)ᴴ * ((g : Mat4)ᴴ * K11 * (g : Mat4)) * ((g⁻¹ : Sp2C) : Mat4)
          = ((g : Mat4) * ((g⁻¹ : Sp2C) : Mat4))ᴴ * K11 *
              ((g : Mat4) * ((g⁻¹ : Sp2C) : Mat4)) := by
            rw [Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = K11 := by rw [coe_mul_inv_G g]; simp
    exact (hLHS.symm.trans h1).symm

@[simp]
theorem mem_G_iff {g : Sp2C} :
    g ∈ G ↔ (g : Mat4)ᴴ * K11 * (g : Mat4) = K11 :=
  Iff.rfl

/-- `g ∈ G` iff `g⁻¹ = K11 * gᴴ * K11`. -/
theorem mem_G_iff_inv {g : Sp2C} :
    g ∈ G ↔ ((g⁻¹ : Sp2C) : Mat4) = K11 * (g : Mat4)ᴴ * K11 := by
  constructor
  · intro hg
    calc ((g⁻¹ : Sp2C) : Mat4)
        = (K11 * K11) * ((g⁻¹ : Sp2C) : Mat4) := by rw [K11_mul_K11, one_mul]
      _ = K11 * ((g : Mat4)ᴴ * K11 * (g : Mat4)) * ((g⁻¹ : Sp2C) : Mat4) := by
          rw [hg, Matrix.mul_assoc]
      _ = K11 * (g : Mat4)ᴴ * K11 * ((g : Mat4) * ((g⁻¹ : Sp2C) : Mat4)) := by
          simp only [Matrix.mul_assoc]
      _ = K11 * (g : Mat4)ᴴ * K11 := by rw [coe_mul_inv_G g, mul_one]
  · intro hinv
    calc (g : Mat4)ᴴ * K11 * (g : Mat4)
        = (K11 * K11) * (g : Mat4)ᴴ * K11 * (g : Mat4) := by
          rw [K11_mul_K11, one_mul, Matrix.mul_assoc]
      _ = K11 * (K11 * (g : Mat4)ᴴ * K11) * (g : Mat4) := by simp only [Matrix.mul_assoc]
      _ = K11 * (((g⁻¹ : Sp2C) : Mat4) * (g : Mat4)) := by rw [← hinv, Matrix.mul_assoc]
      _ = K11 := by rw [coe_inv_mul_G g, mul_one]

/-- Every element `g ∈ G` also satisfies `g * K11 * gᴴ = K11`. -/
theorem mul_K11_conjTranspose_of_mem_G {g : Sp2C} (hg : g ∈ G) :
    (g : Mat4) * K11 * (g : Mat4)ᴴ = K11 := by
  have hg' : g⁻¹ ∈ G := G.inv_mem hg
  have h : (g : Mat4) = K11 * ((g⁻¹ : Sp2C) : Mat4)ᴴ * K11 := by
    simpa only [inv_inv] using mem_G_iff_inv.mp hg'
  have hH : (g : Mat4)ᴴ = K11 * ((g⁻¹ : Sp2C) : Mat4) * K11 := by
    calc (g : Mat4)ᴴ = (K11 * ((g⁻¹ : Sp2C) : Mat4)ᴴ * K11)ᴴ := by rw [← h]
      _ = K11 * ((g⁻¹ : Sp2C) : Mat4) * K11 := by
          simp only [Matrix.conjTranspose_mul, K11_conjTranspose,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  calc (g : Mat4) * K11 * (g : Mat4)ᴴ
      = (g : Mat4) * K11 * (K11 * ((g⁻¹ : Sp2C) : Mat4) * K11) := by rw [hH]
    _ = ((g : Mat4) * ((K11 * K11) * ((g⁻¹ : Sp2C) : Mat4))) * K11 := by
        simp only [Matrix.mul_assoc]
    _ = ((g : Mat4) * ((g⁻¹ : Sp2C) : Mat4)) * K11 := by rw [K11_mul_K11, one_mul]
    _ = K11 := by rw [coe_mul_inv_G g, one_mul]

/-- `G = Sp(1, 1)` is closed in `Sp(2, ℂ)`. -/
theorem isClosed_G : IsClosed (G : Set Sp2C) := by
  have hcont : Continuous (fun g : Sp2C ↦ (g : Mat4)ᴴ * K11 * (g : Mat4)) :=
    ((continuous_conjTranspose_mat _ continuous_subtype_val).mul continuous_const).mul
      continuous_subtype_val
  exact isClosed_eq hcont continuous_const

/-- `G = Sp(1, 1)` is a proper subgroup of `Sp(2, ℂ)`. -/
theorem G_lt_top : G < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, (1 / 2 : ℂ)]
  have hmem : blockDiagSymp A 1 ∈ Sp2C :=
    blockDiagSymp_mem_symplecticGroup_iff.mpr ⟨by simp [A, Matrix.det_diagonal], by simp⟩
  have hg : (⟨blockDiagSymp A 1, hmem⟩ : Sp2C) ∈ G := h ▸ Subgroup.mem_top _
  have h00 := congrFun (congrFun (mem_G_iff.mp hg) (.inl 0)) (.inl 0)
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    blockDiagSymp_apply, A, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
    Matrix.diagonal_apply_ne, ne_eq, Sum.inl_ne_inr, not_false_eq_true, Sum.inl.injEq,
    zero_ne_one, one_ne_zero, K11, Sum.elim_inl] at h00
  norm_num at h00

/-! ### The real Lie algebra `gReal = sp(1, 1)` and complexification decomposition -/

/-- The conjugate-linear Cartan-type involution `X ↦ -K11 * Xᴴ * K11` on `sp(2, ℂ)`. -/
def sigmaG (X : sp2C) : sp2C :=
  -(sympAd k11Sp ⟨X.1ᴴ, LieAlgebra.Symplectic.conjTranspose_mem_sp X.2⟩)

@[simp]
theorem coe_sigmaG (X : sp2C) :
    ((sigmaG X : sp2C) : Mat4) = -K11 * (X : Mat4)ᴴ * K11 := by
  rw [sigmaG]
  simp [coe_sympAd_apply]

/-- The real Lie subalgebra $\mathfrak{sp}(1, 1)$ inside `RestrictScalars ℝ ℂ sp2C`. -/
def gReal : LieSubalgebra ℝ (RestrictScalars ℝ ℂ sp2C) where
  carrier := {X |
    let X₀ := RestrictScalars.addEquiv ℝ ℂ sp2C X
    (X₀ : Mat4)ᴴ * K11 + K11 * (X₀ : Mat4) = 0}
  zero_mem' := by simp
  add_mem' {X Y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    set X₀ := RestrictScalars.addEquiv ℝ ℂ sp2C X
    set Y₀ := RestrictScalars.addEquiv ℝ ℂ sp2C Y
    change (X₀.1 + Y₀.1)ᴴ * K11 + K11 * (X₀.1 + Y₀.1) = 0
    rw [Matrix.conjTranspose_add, add_mul, mul_add]
    calc X₀.1ᴴ * K11 + Y₀.1ᴴ * K11 + (K11 * X₀.1 + K11 * Y₀.1)
        = (X₀.1ᴴ * K11 + K11 * X₀.1) + (Y₀.1ᴴ * K11 + K11 * Y₀.1) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  smul_mem' r X hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    set X₀ := RestrictScalars.addEquiv ℝ ℂ sp2C X
    change ((r : ℂ) • X₀.1)ᴴ * K11 + K11 * ((r : ℂ) • X₀.1) = 0
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, ← smul_add, hx, smul_zero]
  lie_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    set A : Mat4 := ((RestrictScalars.addEquiv ℝ ℂ sp2C X : sp2C) : Mat4)
    set B : Mat4 := ((RestrictScalars.addEquiv ℝ ℂ sp2C Y : sp2C) : Mat4)
    have hA : Aᴴ * K11 = -(K11 * A) := eq_neg_of_add_eq_zero_left hX
    have hB : Bᴴ * K11 = -(K11 * B) := eq_neg_of_add_eq_zero_left hY
    have hAB : ((RestrictScalars.addEquiv ℝ ℂ sp2C ⁅X, Y⁆ : sp2C) : Mat4) = A * B - B * A := rfl
    rw [hAB, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      sub_mul, mul_sub]
    calc Bᴴ * Aᴴ * K11 - Aᴴ * Bᴴ * K11 + (K11 * (A * B) - K11 * (B * A))
        = Bᴴ * (Aᴴ * K11) - Aᴴ * (Bᴴ * K11) + (K11 * A * B - K11 * B * A) := by
          simp only [Matrix.mul_assoc]
      _ = Bᴴ * (-(K11 * A)) - Aᴴ * (-(K11 * B)) + (K11 * A * B - K11 * B * A) := by rw [hA, hB]
      _ = -(Bᴴ * K11) * A + (Aᴴ * K11) * B + (K11 * A * B - K11 * B * A) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, sub_neg_eq_add]
      _ = -(-(K11 * B)) * A + (-(K11 * A)) * B + (K11 * A * B - K11 * B * A) := by rw [hA, hB]
      _ = 0 := by simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]; abel

/-- Membership criterion for `gReal = sp(1, 1)`. -/
theorem mem_gReal_iff {X : sp2C} :
    (RestrictScalars.addEquiv ℝ ℂ sp2C).symm X ∈ gReal ↔
      (X : Mat4)ᴴ * K11 + K11 * (X : Mat4) = 0 := by
  change ((RestrictScalars.addEquiv ℝ ℂ sp2C
    ((RestrictScalars.addEquiv ℝ ℂ sp2C).symm X) : sp2C) : Mat4)ᴴ * K11 +
    K11 * ((RestrictScalars.addEquiv ℝ ℂ sp2C
      ((RestrictScalars.addEquiv ℝ ℂ sp2C).symm X) : sp2C) : Mat4) = 0 ↔ _
  rw [AddEquiv.apply_symm_apply]

/-- The real `sp(1, 1)`-part `(X + sigmaG X) / 2` of `X ∈ sp(2, ℂ)`. -/
noncomputable def gRealPart (X : sp2C) : sp2C :=
  ((2 : ℂ)⁻¹) • (X + sigmaG X)

/-- The imaginary `sp(1, 1)`-part `(X - sigmaG X) / (2i)` of `X ∈ sp(2, ℂ)`. -/
noncomputable def gImagPart (X : sp2C) : sp2C :=
  gRealPart ((-Complex.I) • X)

theorem gRealPart_mem_gReal (X : sp2C) :
    (RestrictScalars.addEquiv ℝ ℂ sp2C).symm (gRealPart X) ∈ gReal := by
  rw [mem_gReal_iff, gRealPart]
  change ((2 : ℂ)⁻¹ • (X.1 + (sigmaG X : sp2C).1))ᴴ * K11 +
    K11 * ((2 : ℂ)⁻¹ • (X.1 + (sigmaG X : sp2C).1)) = 0
  rw [coe_sigmaG, Matrix.conjTranspose_smul, star_inv₀, Complex.star_def,
    show starRingEnd ℂ (2 : ℂ) = 2 from by simp only [map_ofNat], Matrix.smul_mul,
    Matrix.mul_smul, ← smul_add]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_neg, K11_conjTranspose, Matrix.conjTranspose_conjTranspose, add_mul,
    mul_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hA : X.1ᴴ * K11 + -(K11 * X.1 * (K11 * K11)) +
      (K11 * X.1 + -((K11 * K11) * X.1ᴴ * K11)) = 0 := by
    rw [K11_mul_K11, mul_one, one_mul]
    abel
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc] at hA ⊢
  rw [hA, smul_zero]

theorem gImagPart_mem_gReal (X : sp2C) :
    (RestrictScalars.addEquiv ℝ ℂ sp2C).symm (gImagPart X) ∈ gReal :=
  gRealPart_mem_gReal _

/-- Every `X ∈ sp(2, ℂ)` decomposes as `gRealPart X + I • gImagPart X`. -/
theorem eq_gRealPart_add_I_smul_gImagPart (X : sp2C) :
    X = gRealPart X + Complex.I • gImagPart X := by
  ext1
  rw [gImagPart, gRealPart, gRealPart]
  change X.1 = (2 : ℂ)⁻¹ • (X.1 + (sigmaG X).1) +
    Complex.I • ((2 : ℂ)⁻¹ • ((-Complex.I) • X.1 + (sigmaG ((-Complex.I) • X)).1))
  rw [coe_sigmaG, coe_sigmaG]
  simp only [SetLike.val_smul, Matrix.conjTranspose_smul, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg, Matrix.smul_mul, Matrix.mul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf
  simp [Complex.I_sq]
  ring

/-! ### The compact subgroup `S ≅ U(1) × Sp(1)` and claims `(iv)` and `(i)` -/

private lemma diagCircle_det (x : Circle) :
    (Matrix.diagonal ![(x : ℂ), (x : ℂ)⁻¹]).det = 1 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_two]
  simp

private lemma diagCircle_mem_su2 (x : Circle) :
    Matrix.diagonal ![(x : ℂ), (x : ℂ)⁻¹] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, diagCircle_det x⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← Circle.coe_inv_eq_conj, Circle.coe_inv]

/-- Continuous group embedding `U(1) × SU(2) →* Sp(2, ℂ)`. -/
noncomputable def sHom : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ →* Sp2C where
  toFun p :=
    ⟨blockDiagSymp (Matrix.diagonal ![(p.1 : ℂ), (p.1 : ℂ)⁻¹]) p.2.1,
      blockDiagSymp_mem_symplecticGroup_iff.mpr
        ⟨diagCircle_det p.1, (Matrix.mem_specialUnitaryGroup_iff.mp p.2.2).2⟩⟩
  map_one' := by
    ext i j
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [Circle.coe_one, blockDiagSymp_apply]
  map_mul' p q := by
    ext1
    simp only [Submonoid.coe_mul, blockDiagSymp_mul, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_comm]

@[simp]
theorem coe_sHom_apply (p : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (sHom p : Mat4) = blockDiagSymp (Matrix.diagonal ![(p.1 : ℂ), (p.1 : ℂ)⁻¹]) p.2.1 := by
  rw [sHom]; rfl

theorem continuous_sHom : Continuous sHom := by
  refine continuous_induced_rng.mpr ?_
  have h1 : Continuous (fun p : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
      Matrix.diagonal ![(p.1 : ℂ), (p.1 : ℂ)⁻¹]) := by
    refine continuous_matrix fun i j ↦ ?_
    have hc : Continuous (fun p : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ ↦ (p.1 : ℂ)) :=
      continuous_subtype_val.comp continuous_fst
    have hci : Continuous (fun p : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
        (p.1 : ℂ)⁻¹) :=
      hc.inv₀ fun p ↦ Circle.coe_ne_zero p.1
    fin_cases i <;> fin_cases j
    · simpa using hc
    · simpa using continuous_const
    · simpa using continuous_const
    · simpa using hci
  have h2 : Continuous (fun p : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
      (p.2 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  change Continuous (fun p : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ ↦ (sHom p : Mat4))
  simp_rw [coe_sHom_apply]
  exact continuous_blockDiagSymp.comp (h1.prodMk h2)

theorem sHom_injective : Function.Injective sHom := by
  intro p q h
  have h' := congrArg (fun g : Sp2C ↦ (g : Mat4)) h
  simp only [coe_sHom_apply] at h'
  obtain ⟨hA, hB⟩ := blockDiagSymp_injective h'
  have hx : p.1 = q.1 := by
    apply Subtype.ext
    simpa using congrFun (congrFun hA 0) 0
  have hY : p.2 = q.2 := Subtype.ext hB
  exact Prod.ext hx hY

/-- The compact subgroup `S = sHom.range ≅ U(1) × Sp(1)` of `Sp(2, ℂ)`. -/
noncomputable def S : Subgroup Sp2C :=
  sHom.range

theorem S_eq_sHom_range : S = sHom.range := by
  rw [S]

theorem mem_S_iff {g : Sp2C} :
    g ∈ S ↔ ∃ (x : Circle) (Y : Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (g : Mat4) = blockDiagSymp (Matrix.diagonal ![(x : ℂ), (x : ℂ)⁻¹]) Y.1 := by
  constructor
  · rintro ⟨⟨x, Y⟩, rfl⟩
    exact ⟨x, Y, coe_sHom_apply (x, Y)⟩
  · rintro ⟨x, Y, hg⟩
    refine ⟨(x, Y), Subtype.ext ?_⟩
    rw [coe_sHom_apply, hg]

/-- `S ≤ G = Sp(1, 1)`. -/
theorem S_le_G : S ≤ G := by
  rintro g ⟨⟨x, Y⟩, rfl⟩
  rw [mem_G_iff, coe_sHom_apply]
  have hK11 : K11 = blockDiagSymp 1 (-1) := by
    ext i j
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [K11, blockDiagSymp_apply]
  rw [hK11, blockDiagSymp_conjTranspose, blockDiagSymp_mul, blockDiagSymp_mul]
  congr 1
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  · have hY : (Y : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (Y : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Y.2.1
    rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hY]

/-- `S ≤ Q`. -/
theorem S_le_Q : S ≤ Q := by
  rintro g ⟨⟨x, Y⟩, rfl⟩
  rw [mem_Q_iff_entries, coe_sHom_apply]
  refine ⟨?_, ?_, ?_⟩ <;> simp [blockDiagSymp_apply]

/-- Condition `(iv)`: $S B \subset Q$. -/
theorem S_mul_B_subset_Q : ∀ s ∈ S, ∀ b ∈ B, s * b ∈ Q :=
  fun _ hs _ hb ↦ Q.mul_mem (S_le_Q hs) (B_le_Q hb)

/-- Topological group isomorphism `S ≃ₜ* U(1) × SU(2)`. -/
noncomputable def sContinuousMulEquiv :
    ↥S ≃ₜ* Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  let e : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ ≃* ↥S :=
    MulEquiv.ofBijective sHom.rangeRestrict
      ⟨fun _ _ h ↦ sHom_injective (congrArg Subtype.val h),
        fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let h : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ ≃ₜ ↥S :=
    Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv)
      (continuous_induced_rng.mpr continuous_sHom)
  { toEquiv := h.symm.toEquiv
    map_mul' := e.symm.map_mul'
    continuous_toFun := h.symm.continuous
    continuous_invFun := h.continuous }

/-- Topological group isomorphism `S ≃ₜ* U(1) × Sp(1)` using `unitary ℍ[ℝ]`. -/
noncomputable def sContinuousMulEquivQuat :
    ↥S ≃ₜ* Circle × unitary ℍ[ℝ] :=
  let e := Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm
  sContinuousMulEquiv.trans
    { toFun := fun p ↦ (p.1, e p.2)
      invFun := fun p ↦ (p.1, e.symm p.2)
      left_inv := fun ⟨x, y⟩ ↦ by simp
      right_inv := fun ⟨x, y⟩ ↦ by simp
      map_mul' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by simp
      continuous_toFun := continuous_fst.prodMk (e.continuous.comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk (e.symm.continuous.comp continuous_snd) }

theorem isCompact_S : IsCompact (S : Set Sp2C) := by
  have hS : (S : Set Sp2C) = Set.range sHom := rfl
  rw [hS, ← Set.image_univ]
  exact isCompact_univ.image continuous_sHom

scoped instance compactSpace_S : CompactSpace ↥S :=
  sContinuousMulEquiv.symm.toHomeomorph.compactSpace

scoped instance pathConnectedSpace_S : PathConnectedSpace ↥S :=
  sContinuousMulEquiv.symm.toHomeomorph.pathConnectedSpace

scoped instance connectedSpace_S : ConnectedSpace ↥S :=
  inferInstance

/-! ### Condition `(i)`: `S ∩ B = G ∩ B ≅ U(1) × U(1)` -/

/-- Embedding of the maximal torus `U(1) × U(1)` into `Sp(2, ℂ)`. -/
noncomputable def torusHom : Circle × Circle →* Sp2C where
  toFun p :=
    ⟨Matrix.diagonal (Sum.elim ![(p.1 : ℂ), (p.2 : ℂ)] ![(p.1 : ℂ)⁻¹, (p.2 : ℂ)⁻¹]),
      by
        have heq : Matrix.diagonal (Sum.elim ![(p.1 : ℂ), (p.2 : ℂ)] ![(p.1 : ℂ)⁻¹, (p.2 : ℂ)⁻¹]) =
            blockDiagSymp (Matrix.diagonal ![(p.1 : ℂ), (p.1 : ℂ)⁻¹])
              (Matrix.diagonal ![(p.2 : ℂ), (p.2 : ℂ)⁻¹]) := by
          ext i j
          rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
            simp [blockDiagSymp_apply]
        rw [heq, blockDiagSymp_mem_symplecticGroup_iff]
        exact ⟨diagCircle_det p.1, diagCircle_det p.2⟩⟩
  map_one' := by
    ext i j
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [Circle.coe_one]
  map_mul' p q := by
    ext i j
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.diagonal_mul_diagonal, mul_comm]

@[simp]
theorem coe_torusHom_apply (p : Circle × Circle) :
    (torusHom p : Mat4) =
      Matrix.diagonal (Sum.elim ![(p.1 : ℂ), (p.2 : ℂ)] ![(p.1 : ℂ)⁻¹, (p.2 : ℂ)⁻¹]) := by
  rw [torusHom]; rfl

theorem torusHom_injective : Function.Injective torusHom := by
  intro p q h
  have h' := congrArg (fun g : Sp2C ↦ (g : Mat4)) h
  simp only [coe_torusHom_apply] at h'
  have hx : p.1 = q.1 := by
    apply Subtype.ext
    simpa using congrFun (congrFun h' (.inl 0)) (.inl 0)
  have hy : p.2 = q.2 := by
    apply Subtype.ext
    simpa using congrFun (congrFun h' (.inl 1)) (.inl 1)
  exact Prod.ext hx hy

theorem continuous_torusHom : Continuous torusHom := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j ↦ ?_)
  have hc1 : Continuous (fun p : Circle × Circle ↦ (p.1 : ℂ)) :=
    continuous_subtype_val.comp continuous_fst
  have hc2 : Continuous (fun p : Circle × Circle ↦ (p.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  have hci1 : Continuous (fun p : Circle × Circle ↦ (p.1 : ℂ)⁻¹) :=
    hc1.inv₀ fun p ↦ Circle.coe_ne_zero p.1
  have hci2 : Continuous (fun p : Circle × Circle ↦ (p.2 : ℂ)⁻¹) :=
    hc2.inv₀ fun p ↦ Circle.coe_ne_zero p.2
  change Continuous (fun p : Circle × Circle ↦ (torusHom p : Mat4) i j)
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    first
    | simpa [coe_torusHom_apply] using continuous_const
    | simpa [coe_torusHom_apply] using hc1
    | simpa [coe_torusHom_apply] using hc2
    | simpa [coe_torusHom_apply] using hci1
    | simpa [coe_torusHom_apply] using hci2

/-- Condition `(i)` (explicit diagonal characterization of `G ∩ B`). -/
theorem mem_G_inf_B_iff {g : Sp2C} :
    g ∈ G ⊓ B ↔ ∃ x y : Circle,
      (g : Mat4) = Matrix.diagonal (Sum.elim ![(x : ℂ), (y : ℂ)] ![(x : ℂ)⁻¹, (y : ℂ)⁻¹]) := by
  constructor
  · rintro ⟨hgG, hgB⟩
    have hgB_inv : g⁻¹ ∈ B := B.inv_mem hgB
    obtain ⟨hB12, h32⟩ := mem_B_iff_blocks.mp hgB
    obtain ⟨_, hBi32⟩ := mem_B_iff_blocks.mp hgB_inv
    have h02 : (g : Mat4) (.inl 0) (.inr 0) = 0 := congrFun (congrFun hB12 0) 0
    have h03 : (g : Mat4) (.inl 0) (.inr 1) = 0 := congrFun (congrFun hB12 0) 1
    have h12 : (g : Mat4) (.inl 1) (.inr 0) = 0 := congrFun (congrFun hB12 1) 0
    have h13 : (g : Mat4) (.inl 1) (.inr 1) = 0 := congrFun (congrFun hB12 1) 1
    have hinv_symp : ((g⁻¹ : Sp2C) : Mat4) = -J (Fin 2) ℂ * (g : Mat4)ᵀ * J (Fin 2) ℂ :=
      SymplecticGroup.coe_inv g
    have h01 : (g : Mat4) (.inl 0) (.inl 1) = 0 := by
      have h' := hBi32
      rw [hinv_symp] at h'
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.neg_apply,
        Matrix.J, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.one_apply, ↓reduceIte, one_ne_zero, Matrix.transpose_apply] at h'
      simpa using h'
    have hGKH := mul_K11_conjTranspose_of_mem_G hgG
    have h00_norm : star ((g : Mat4) (.inl 0) (.inl 0)) * (g : Mat4) (.inl 0) (.inl 0) = 1 := by
      have h := congrFun (congrFun hGKH (.inl 0)) (.inl 0)
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, K11, Sum.elim_inl, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne, ne_eq, Sum.inl_ne_inr, not_false_eq_true, Sum.inl.injEq,
        zero_ne_one, Matrix.cons_val_zero, h01, h02, h03, zero_mul, add_zero, mul_zero] at h
      simpa [mul_comm] using h
    have hx_ne : (g : Mat4) (.inl 0) (.inl 0) ≠ 0 := fun hz ↦ by
      rw [hz, mul_zero] at h00_norm
      exact zero_ne_one h00_norm
    have hcol0 : ∀ j, j ≠ .inl 0 → (g : Mat4) j (.inl 0) = 0 := by
      intro j hj
      have h := congrFun (congrFun hGKH (.inl 0)) j
      rw [K11_apply_ne hj.symm] at h
      rcases j with a | a <;> fin_cases a
      · exact False.elim (hj rfl)
      all_goals
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.conjTranspose_apply, K11, Sum.elim_inl, Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne, ne_eq, Sum.inl_ne_inr, not_false_eq_true, Sum.inl.injEq,
          zero_ne_one, Matrix.cons_val_zero, h01, h02, h03, zero_mul, add_zero,
          mul_zero, mul_one] at h
        exact star_eq_zero.mp (mul_left_cancel₀ hx_ne (by simpa [mul_zero] using h))
    have h10 := hcol0 (.inl 1) (by simp)
    have h20 := hcol0 (.inr 0) (by simp)
    have h30 := hcol0 (.inr 1) (by simp)
    have hinvG := mem_G_iff_inv.mp hgG
    have h21 : (g : Mat4) (.inr 0) (.inl 1) = 0 := by
      have h12i : ((g⁻¹ : Sp2C) : Mat4) (.inl 1) (.inr 0) = 0 := by
        rw [hinv_symp]
        simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J, h03]
      rw [hinvG] at h12i
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, K11, Sum.elim_inl, Sum.elim_inr, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne, ne_eq, Sum.inl_ne_inr, not_false_eq_true, Sum.inl.injEq,
        Sum.inr.injEq, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at h12i
      simpa [star_eq_zero] using h12i
    have h23 : (g : Mat4) (.inr 0) (.inr 1) = 0 := by
      have h32i := hBi32
      rw [hinvG] at h32i
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, K11, Sum.elim_inr, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne, ne_eq, Sum.inl_ne_inr, Sum.inr_ne_inl, not_false_eq_true,
        Sum.inr.injEq, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at h32i
      simpa [star_eq_zero] using h32i
    have h22 : (g : Mat4) (.inr 0) (.inr 0) = ((g : Mat4) (.inl 0) (.inl 0))⁻¹ := by
      have hprod := congrFun (congrFun (coe_mul_inv_G g) (.inl 0)) (.inl 0)
      rw [hinv_symp] at hprod
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply,
        ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.transpose_apply, h01, h02, h03,
        mul_zero, add_zero, zero_mul] at hprod
      have hprod' : (g : Mat4) (.inl 0) (.inl 0) * (g : Mat4) (.inr 0) (.inr 0) = 1 := by
        linear_combination hprod
      exact eq_inv_of_mul_eq_one_right hprod'
    have h11_norm : star ((g : Mat4) (.inl 1) (.inl 1)) * (g : Mat4) (.inl 1) (.inl 1) = 1 := by
      have h := congrFun (congrFun hGKH (.inl 1)) (.inl 1)
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, K11, Sum.elim_inl, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne, ne_eq, Sum.inl_ne_inr, not_false_eq_true, Sum.inl.injEq,
        one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, h10, h12, h13,
        zero_mul, add_zero, mul_zero] at h
      linear_combination -h
    have h31 : (g : Mat4) (.inr 1) (.inl 1) = 0 := by
      have hG := congrFun (congrFun (mem_G_iff.mp hgG) (.inl 1)) (.inl 1)
      have hG' :
          -(star ((g : Mat4) (.inl 1) (.inl 1)) * (g : Mat4) (.inl 1) (.inl 1)) +
            -(star ((g : Mat4) (.inr 1) (.inl 1)) * (g : Mat4) (.inr 1) (.inl 1)) = -1 := by
        simpa [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, K11, h01, h21] using hG
      have hsq : star ((g : Mat4) (.inr 1) (.inl 1)) * (g : Mat4) (.inr 1) (.inl 1) = 0 := by
        linear_combination -hG' - h11_norm
      have hz := congrArg Complex.re hsq
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
        sub_neg_eq_add, Complex.zero_re] at hz
      rw [Complex.ext_iff]
      simp only [Complex.zero_re, Complex.zero_im]
      exact ⟨by nlinarith, by nlinarith⟩
    have h33 : (g : Mat4) (.inr 1) (.inr 1) = ((g : Mat4) (.inl 1) (.inl 1))⁻¹ := by
      have hprod := congrFun (congrFun (coe_mul_inv_G g) (.inl 1)) (.inl 1)
      rw [hinv_symp] at hprod
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply,
        ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.transpose_apply, h10, h12, h13,
        mul_zero, add_zero, zero_mul] at hprod
      have hprod' : (g : Mat4) (.inl 1) (.inl 1) * (g : Mat4) (.inr 1) (.inr 1) = 1 := by
        linear_combination hprod
      exact eq_inv_of_mul_eq_one_right hprod'
    have hx_mem : (g : Mat4) (.inl 0) (.inl 0) ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_def]
      have hns : Complex.normSq ((g : Mat4) (.inl 0) (.inl 0)) = 1 := by
        simpa [Complex.star_def, Complex.normSq_apply, ← sq] using congrArg Complex.re h00_norm
      rw [hns, Real.sqrt_one]
    have hy_mem : (g : Mat4) (.inl 1) (.inl 1) ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_def]
      have hns : Complex.normSq ((g : Mat4) (.inl 1) (.inl 1)) = 1 := by
        simpa [Complex.star_def, Complex.normSq_apply, ← sq] using congrArg Complex.re h11_norm
      rw [hns, Real.sqrt_one]
    refine ⟨⟨_, hx_mem⟩, ⟨_, hy_mem⟩, ?_⟩
    ext i j
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [h01, h02, h03, h10, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
  · rintro ⟨x, y, hg⟩
    constructor
    · change g ∈ G
      rw [mem_G_iff, hg]
      ext i j
      rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, K11,
          ← Circle.coe_inv_eq_conj, Circle.coe_inv]
    · change g ∈ B
      rw [mem_B_iff_blocks, hg]
      refine ⟨?_, by simp⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.toBlocks₁₂]

/-- Condition `(i)`: `S ∩ B = G ∩ B`. -/
theorem S_inf_B_eq_G_inf_B : S ⊓ B = G ⊓ B := by
  apply le_antisymm
  · exact inf_le_inf_right B S_le_G
  · intro g hg
    obtain ⟨x, y, hdiag⟩ := mem_G_inf_B_iff.mp hg
    refine ⟨mem_S_iff.mpr ⟨x, ⟨Matrix.diagonal ![(y : ℂ), (y : ℂ)⁻¹], diagCircle_mem_su2 y⟩, ?_⟩,
      hg.2⟩
    rw [hdiag]
    ext i j
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [blockDiagSymp_apply]

theorem mem_S_inf_B_iff {g : Sp2C} :
    g ∈ S ⊓ B ↔ ∃ x y : Circle, (g : Mat4) = (torusHom (x, y) : Mat4) := by
  rw [S_inf_B_eq_G_inf_B, mem_G_inf_B_iff]
  simp only [coe_torusHom_apply]

/-- Topological group isomorphism `S ∩ B ≃ₜ* U(1) × U(1)`. -/
noncomputable def sInfBContinuousMulEquiv : ↥(S ⊓ B) ≃ₜ* Circle × Circle := by
  have hrange : torusHom.range = S ⊓ B := by
    ext g
    simp only [MonoidHom.mem_range, mem_S_inf_B_iff]
    constructor
    · rintro ⟨⟨x, y⟩, rfl⟩
      exact ⟨x, y, rfl⟩
    · rintro ⟨x, y, hg⟩
      exact ⟨(x, y), Subtype.ext hg.symm⟩
  let e : Circle × Circle ≃* ↥(S ⊓ B) :=
    (MulEquiv.ofBijective torusHom.rangeRestrict
      ⟨fun _ _ h ↦ torusHom_injective (congrArg Subtype.val h),
        fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩).trans (MulEquiv.subgroupCongr hrange)
  let h : Circle × Circle ≃ₜ ↥(S ⊓ B) :=
    Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv)
      (continuous_induced_rng.mpr continuous_torusHom)
  exact { toEquiv := h.symm.toEquiv
          map_mul' := e.symm.map_mul'
          continuous_toFun := h.symm.continuous
          continuous_invFun := h.continuous }

/-- Topological group isomorphism `G ∩ B ≃ₜ* U(1) × U(1)`. -/
noncomputable def gInfBContinuousMulEquiv : ↥(G ⊓ B) ≃ₜ* Circle × Circle :=
  let hEq : ↥(G ⊓ B) ≃* ↥(S ⊓ B) := MulEquiv.subgroupCongr S_inf_B_eq_G_inf_B.symm
  let hTop : ↥(G ⊓ B) ≃ₜ ↥(S ⊓ B) :=
    { toEquiv := hEq.toEquiv
      continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val
      continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val }
  { toEquiv := (hEq.trans sInfBContinuousMulEquiv.toMulEquiv).toEquiv
    map_mul' := (hEq.trans sInfBContinuousMulEquiv.toMulEquiv).map_mul'
    continuous_toFun := sInfBContinuousMulEquiv.continuous_toFun.comp hTop.continuous
    continuous_invFun := hTop.symm.continuous.comp sInfBContinuousMulEquiv.continuous_invFun }

theorem isCompact_G_inf_B : IsCompact ((G ⊓ B : Subgroup Sp2C) : Set Sp2C) := by
  rw [← S_inf_B_eq_G_inf_B]
  exact isCompact_S.inter_right isClosed_B

scoped instance compactSpace_G_inf_B : CompactSpace ↥(G ⊓ B) :=
  gInfBContinuousMulEquiv.symm.toHomeomorph.compactSpace

scoped instance pathConnectedSpace_G_inf_B : PathConnectedSpace ↥(G ⊓ B) :=
  gInfBContinuousMulEquiv.symm.toHomeomorph.pathConnectedSpace

scoped instance connectedSpace_G_inf_B : ConnectedSpace ↥(G ⊓ B) :=
  inferInstance

/-! ### Maximal compact subgroups `Sp(2)`, `K = G ∩ Sp(2)`, `K_ℂ`, and Lie generation -/

/-- The compact symplectic group `Sp(2) = Sp(2, ℂ) ∩ U(4)`. -/
def Sp2 : Subgroup Sp2C where
  carrier := {g | (g : Mat4) ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ}
  one_mem' := Submonoid.one_mem (Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ)
  mul_mem' h₁ h₂ := Submonoid.mul_mem (Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ) h₁ h₂
  inv_mem' {g} hg := by
    change ((g⁻¹ : Sp2C) : Mat4) ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ
    have hmul : (g : Mat4) * ((g⁻¹ : Sp2C) : Mat4) = 1 := coe_mul_inv_G g
    have hunit : (g : Mat4)ᴴ * (g : Mat4) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hg
    have hu : ((g⁻¹ : Sp2C) : Mat4) = (g : Mat4)ᴴ := by
      calc ((g⁻¹ : Sp2C) : Mat4)
          = 1 * ((g⁻¹ : Sp2C) : Mat4) := (one_mul _).symm
        _ = ((g : Mat4)ᴴ * (g : Mat4)) * ((g⁻¹ : Sp2C) : Mat4) := by rw [hunit]
        _ = (g : Mat4)ᴴ := by rw [Matrix.mul_assoc, hmul, mul_one]
    rw [hu]
    exact Unitary.star_mem hg

@[simp]
theorem mem_Sp2_iff {g : Sp2C} :
    g ∈ Sp2 ↔ (g : Mat4) ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ :=
  Iff.rfl

theorem isClosed_Sp2 : IsClosed (Sp2 : Set Sp2C) :=
  TauCeti.Matrix.isCompact_unitaryGroup.isClosed.preimage continuous_subtype_val

theorem isCompact_Sp2 : IsCompact (Sp2 : Set Sp2C) := by
  have himg : (Subtype.val : Sp2C → Mat4) '' (Sp2 : Set Sp2C) =
      (Matrix.symplecticGroup (Fin 2) ℂ : Set Mat4) ∩
        (Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ : Set Mat4) := by
    ext M
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g.2, mem_Sp2_iff.mp hg⟩
    · rintro ⟨hSp, hU⟩
      exact ⟨⟨M, hSp⟩, hU, rfl⟩
  have hK : IsCompact ((Subtype.val : Sp2C → Mat4) '' (Sp2 : Set Sp2C)) := by
    rw [himg]
    exact TauCeti.Matrix.isCompact_unitaryGroup.of_isClosed_subset
      (IsClosed.inter (Matrix.isClosed_symplecticGroup (Fin 2) ℂ)
        TauCeti.Matrix.isCompact_unitaryGroup.isClosed)
      Set.inter_subset_right
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hK

/-- The maximal compact subgroup `K = G ∩ Sp(2)` of `G = Sp(1, 1)`. -/
def K : Subgroup Sp2C :=
  G ⊓ Sp2

theorem K_le_G : K ≤ G := inf_le_left
theorem K_le_Sp2 : K ≤ Sp2 := inf_le_right

/-- Continuous embedding `SU(2) × SU(2) →* Sp(2, ℂ)`. -/
noncomputable def kHom :
    Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ →* Sp2C where
  toFun p :=
    ⟨blockDiagSymp p.1.1 p.2.1,
      blockDiagSymp_mem_symplecticGroup_iff.mpr
        ⟨(Matrix.mem_specialUnitaryGroup_iff.mp p.1.2).2,
          (Matrix.mem_specialUnitaryGroup_iff.mp p.2.2).2⟩⟩
  map_one' := by ext1; simp
  map_mul' _ _ := by ext1; simp [blockDiagSymp_mul]

@[simp]
theorem coe_kHom_apply
    (p : Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (kHom p : Mat4) = blockDiagSymp p.1.1 p.2.1 := by
  rw [kHom]; rfl

theorem kHom_injective : Function.Injective kHom := by
  intro p q h
  have h' := congrArg (fun g : Sp2C ↦ (g : Mat4)) h
  simp only [coe_kHom_apply] at h'
  obtain ⟨hA, hB⟩ := blockDiagSymp_injective h'
  exact Prod.ext (Subtype.ext hA) (Subtype.ext hB)

theorem continuous_kHom : Continuous kHom := by
  refine continuous_induced_rng.mpr ?_
  change Continuous (fun p :
    Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
      (kHom p : Mat4))
  simp_rw [coe_kHom_apply]
  exact continuous_blockDiagSymp.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))

theorem mem_K_iff_blocks {g : Sp2C} :
    g ∈ K ↔ ∃ A B : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      (g : Mat4) = blockDiagSymp A.1 B.1 := by
  constructor
  · rintro ⟨hgG, hgSp2⟩
    have hg1 : (g : Mat4)ᴴ * K11 * (g : Mat4) = K11 := mem_G_iff.mp hgG
    have hg2 : (g : Mat4)ᴴ * (g : Mat4) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (mem_Sp2_iff.mp hgSp2)
    have hinv : (g : Mat4) * (g : Mat4)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp (mem_Sp2_iff.mp hgSp2)
    have hcomm : K11 * (g : Mat4) = (g : Mat4) * K11 := by
      calc K11 * (g : Mat4)
          = (g : Mat4) * ((g : Mat4)ᴴ * K11 * (g : Mat4)) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, one_mul]
        _ = (g : Mat4) * K11 := by rw [hg1]
    have hzero : ∀ i j, K11 i i ≠ K11 j j → (g : Mat4) i j = 0 := by
      intro i j hij
      have h := congrFun (congrFun hcomm i) j
      have hL : (K11 * (g : Mat4)) i j = K11 i i * (g : Mat4) i j := by
        simp only [K11, Matrix.diagonal_mul, Matrix.diagonal_apply_eq]
      have hR : ((g : Mat4) * K11) i j = (g : Mat4) i j * K11 j j := by
        simp only [K11, Matrix.mul_diagonal, Matrix.diagonal_apply_eq]
      rw [hL, hR] at h
      by_contra hnz
      exact hij (mul_right_cancel₀ hnz (h.trans (mul_comm _ _)))
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => (g : Mat4) (.inl 0) (.inl 0)
        | 0, 1 => (g : Mat4) (.inl 0) (.inr 0)
        | 1, 0 => (g : Mat4) (.inr 0) (.inl 0)
        | 1, 1 => (g : Mat4) (.inr 0) (.inr 0)
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => (g : Mat4) (.inl 1) (.inl 1)
        | 0, 1 => (g : Mat4) (.inl 1) (.inr 1)
        | 1, 0 => (g : Mat4) (.inr 1) (.inl 1)
        | 1, 1 => (g : Mat4) (.inr 1) (.inr 1)
    have hEq : (g : Mat4) = blockDiagSymp A B := by
      ext i j
      rw [blockDiagSymp_apply]
      rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
        first
        | rfl
        | exact hzero _ _ (by simp [K11]; norm_num)
    have hdet : A.det = 1 ∧ B.det = 1 :=
      blockDiagSymp_mem_symplecticGroup_iff.mp (hEq ▸ g.2)
    have hunit : A ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ B ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [hEq, blockDiagSymp_conjTranspose, blockDiagSymp_mul] at hg2
      constructor <;> rw [Matrix.mem_unitaryGroup_iff']
      · simpa [Matrix.star_eq_conjTranspose] using
          (blockDiagSymp_injective (hg2.trans blockDiagSymp_one.symm)).1
      · simpa [Matrix.star_eq_conjTranspose] using
          (blockDiagSymp_injective (hg2.trans blockDiagSymp_one.symm)).2
    exact ⟨⟨A, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hunit.1, hdet.1⟩⟩,
      ⟨B, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hunit.2, hdet.2⟩⟩, hEq⟩
  · rintro ⟨A, B, hEq⟩
    refine ⟨?_, ?_⟩
    · change g ∈ G
      rw [mem_G_iff, hEq]
      have hK11 : K11 = blockDiagSymp 1 (-1) := by
        ext i j
        rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
          simp [K11, blockDiagSymp_apply]
      rw [hK11, blockDiagSymp_conjTranspose, blockDiagSymp_mul, blockDiagSymp_mul]
      have hA : (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * A.1 = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp A.2.1
      have hB : (B : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * B.1 = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp B.2.1
      congr 1
      · rw [Matrix.mul_one, hA]
      · rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hB]
    · change g ∈ Sp2
      rw [mem_Sp2_iff, Matrix.mem_unitaryGroup_iff', hEq, Matrix.star_eq_conjTranspose,
        blockDiagSymp_conjTranspose, blockDiagSymp_mul]
      have hA : (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * A.1 = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp A.2.1
      have hB : (B : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * B.1 = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp B.2.1
      rw [hA, hB, blockDiagSymp_one]

theorem K_eq_kHom_range : K = kHom.range := by
  ext g
  rw [mem_K_iff_blocks, MonoidHom.mem_range]
  constructor
  · rintro ⟨A, B, hg⟩; exact ⟨(A, B), Subtype.ext (by rw [coe_kHom_apply, hg])⟩
  · rintro ⟨⟨A, B⟩, rfl⟩; exact ⟨A, B, coe_kHom_apply (A, B)⟩

theorem S_le_K : S ≤ K :=
  le_inf S_le_G (fun g ⟨⟨x, Y⟩, h⟩ ↦ by
    rw [← h, mem_Sp2_iff, coe_sHom_apply]
    have hY : (Y : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * Y.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Y.2.1
    have hX : (Matrix.diagonal ![(x : ℂ), (x : ℂ)⁻¹])ᴴ *
        Matrix.diagonal ![(x : ℂ), (x : ℂ)⁻¹] = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (diagCircle_mem_su2 x).1
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, blockDiagSymp_conjTranspose,
      blockDiagSymp_mul, hX, hY, blockDiagSymp_one])

/-- Topological group isomorphism `K ≃ₜ* SU(2) × SU(2)`. -/
noncomputable def kContinuousMulEquiv :
    ↥K ≃ₜ* Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  let e : Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ ≃* ↥K :=
    (MulEquiv.ofBijective kHom.rangeRestrict
      ⟨fun _ _ h ↦ kHom_injective (congrArg Subtype.val h),
        fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩).trans (MulEquiv.subgroupCongr K_eq_kHom_range.symm)
  let h : Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ ≃ₜ ↥K :=
    Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv)
      (continuous_induced_rng.mpr continuous_kHom)
  { toEquiv := h.symm.toEquiv
    map_mul' := e.symm.map_mul'
    continuous_toFun := h.symm.continuous
    continuous_invFun := h.continuous }

private lemma simplyConnectedSpace_prod_helper (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y] :
    SimplyConnectedSpace (X × Y) := by
  rw [simply_connected_iff_paths_homotopic']
  refine ⟨inferInstance, fun {a b} p₁ p₂ ↦ ?_⟩
  have h1 := SimplyConnectedSpace.paths_homotopic (p₁.map continuous_fst) (p₂.map continuous_fst)
  have h2 := SimplyConnectedSpace.paths_homotopic (p₁.map continuous_snd) (p₂.map continuous_snd)
  exact ⟨(Path.Homotopic.prodHomotopy h1.some h2.some).cast
    (by ext t <;> rfl) (by ext t <;> rfl)⟩

scoped instance compactSpace_K : CompactSpace ↥K :=
  kContinuousMulEquiv.symm.toHomeomorph.compactSpace

scoped instance simplyConnectedSpace_K : SimplyConnectedSpace ↥K := by
  have := simplyConnectedSpace_prod_helper (Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (Matrix.specialUnitaryGroup (Fin 2) ℂ)
  exact kContinuousMulEquiv.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

scoped instance pathConnectedSpace_K : PathConnectedSpace ↥K :=
  inferInstance

/-- Continuous embedding `SL(2, ℂ) × SL(2, ℂ) →* Sp(2, ℂ)`. -/
noncomputable def kCHom :
    Matrix.SpecialLinearGroup (Fin 2) ℂ × Matrix.SpecialLinearGroup (Fin 2) ℂ →* Sp2C where
  toFun p :=
    ⟨blockDiagSymp p.1.1 p.2.1,
      blockDiagSymp_mem_symplecticGroup_iff.mpr ⟨p.1.2, p.2.2⟩⟩
  map_one' := by ext1; simp
  map_mul' _ _ := by ext1; simp [blockDiagSymp_mul]

@[simp]
theorem coe_kCHom_apply
    (p : Matrix.SpecialLinearGroup (Fin 2) ℂ × Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (kCHom p : Mat4) = blockDiagSymp p.1.1 p.2.1 := by
  rw [kCHom]; rfl

theorem kCHom_injective : Function.Injective kCHom := by
  intro p q h
  have h' := congrArg (fun g : Sp2C ↦ (g : Mat4)) h
  simp only [coe_kCHom_apply] at h'
  obtain ⟨hA, hB⟩ := blockDiagSymp_injective h'
  exact Prod.ext (Subtype.ext hA) (Subtype.ext hB)

/-- The complexification `K_ℂ = kCHom.range ≅ SL(2, ℂ) × SL(2, ℂ)` of `K`. -/
noncomputable def KC : Subgroup Sp2C :=
  kCHom.range

theorem KC_eq_kCHom_range : KC = kCHom.range := by
  rw [KC]

theorem K_le_KC : K ≤ KC := by
  intro g hg
  obtain ⟨A, B, hEq⟩ := mem_K_iff_blocks.mp hg
  let A' : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨A.1, (Matrix.mem_specialUnitaryGroup_iff.mp A.2).2⟩
  let B' : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨B.1, (Matrix.mem_specialUnitaryGroup_iff.mp B.2).2⟩
  refine ⟨(A', B'), Subtype.ext ?_⟩
  rw [coe_kCHom_apply, hEq]

/-- The complex Lie subalgebra $\mathfrak{k}_\mathbb{C} \cong \mathfrak{sl}(2, \mathbb{C}) \oplus
\mathfrak{sl}(2, \mathbb{C})$ of `sp(2, ℂ)`. -/
def kAlg : LieSubalgebra ℂ sp2C where
  carrier := {X | (X : Mat4) (.inl 0) (.inl 1) = 0 ∧
    (X : Mat4) (.inl 1) (.inl 0) = 0 ∧
    (X : Mat4) (.inl 0) (.inr 1) = 0 ∧
    (X : Mat4) (.inr 0) (.inl 1) = 0}
  zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1],
    by simp [hx.2.2.1, hy.2.2.1], by simp [hx.2.2.2, hy.2.2.2]⟩
  smul_mem' c _ hx := ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2.1], by simp [hx.2.2.2]⟩
  lie_mem' {X Y} hX hY := by
    obtain ⟨hX12, hX21, hXd⟩ := (Matrix.mem_symplecticLieAlgebra_iff X.1).mp X.2
    obtain ⟨hY12, hY21, hYd⟩ := (Matrix.mem_symplecticLieAlgebra_iff Y.1).mp Y.2
    have hX12' : X.1 (.inl 1) (.inr 0) = 0 := (hX12 0 1).symm.trans hX.2.2.1
    have hY12' : Y.1 (.inl 1) (.inr 0) = 0 := (hY12 0 1).symm.trans hY.2.2.1
    have hX30 : X.1 (.inr 1) (.inl 0) = 0 := (hX21 0 1).symm.trans hX.2.2.2
    have hY30 : Y.1 (.inr 1) (.inl 0) = 0 := (hY21 0 1).symm.trans hY.2.2.2
    have hX23 : X.1 (.inr 0) (.inr 1) = 0 := by rw [hXd 0 1, hX.2.1, neg_zero]
    have hY23 : Y.1 (.inr 0) (.inr 1) = 0 := by rw [hYd 0 1, hY.2.1, neg_zero]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]
      simp [hX.1, hX.2.1, hX.2.2.1, hX.2.2.2, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2,
        hX12', hY12', hX30, hY30, hX23, hY23]

@[simp]
theorem mem_kAlg_iff {X : sp2C} :
    X ∈ kAlg ↔ (X : Mat4) (.inl 0) (.inl 1) = 0 ∧
      (X : Mat4) (.inl 1) (.inl 0) = 0 ∧
      (X : Mat4) (.inl 0) (.inr 1) = 0 ∧
      (X : Mat4) (.inr 0) (.inl 1) = 0 :=
  Iff.rfl

theorem mem_kAlg_iff_blocks {X : sp2C} :
    X ∈ kAlg ↔ ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      A.trace = 0 ∧ B.trace = 0 ∧ (X : Mat4) = blockDiagSymp A B := by
  constructor
  · intro hX
    obtain ⟨h12, h21, hd⟩ := (Matrix.mem_symplecticLieAlgebra_iff X.1).mp X.2
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => X.1 (.inl 0) (.inl 0)
      | 0, 1 => X.1 (.inl 0) (.inr 0)
      | 1, 0 => X.1 (.inr 0) (.inl 0)
      | 1, 1 => X.1 (.inr 0) (.inr 0)
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => X.1 (.inl 1) (.inl 1)
      | 0, 1 => X.1 (.inl 1) (.inr 1)
      | 1, 0 => X.1 (.inr 1) (.inl 1)
      | 1, 1 => X.1 (.inr 1) (.inr 1)
    have hEq : (X : Mat4) = blockDiagSymp A B := by
      ext i j
      rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
        simp [A, B, blockDiagSymp_apply, hX.1, hX.2.1, hX.2.2.1, hX.2.2.2,
          (h12 0 1).symm, (h21 0 1).symm, hd 0 1, hd 1 0]
    have htr := blockDiagSymp_mem_sp_iff.mp (hEq ▸ X.2)
    exact ⟨A, B, htr.1, htr.2, hEq⟩
  · rintro ⟨A, B, _, _, hEq⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hEq, blockDiagSymp_apply]

/-- Bracket-generation theorem: $\mathfrak{k}_\mathbb{C}$ and $\mathfrak{b}$ generate
$\mathfrak{sp}(2, \mathbb{C})$ as a complex Lie algebra. -/
theorem kAlg_sup_bAlg_eq_top : kAlg ⊔ bAlg = ⊤ := by
  rw [eq_top_iff]
  intro X _
  have hb : ∀ Y : sp2C, Y ∈ bAlg → Y ∈ kAlg ⊔ bAlg :=
    fun Y h ↦ (le_sup_right : bAlg ≤ kAlg ⊔ bAlg) h
  have hk : ∀ Y : sp2C, Y ∈ kAlg → Y ∈ kAlg ⊔ bAlg :=
    fun Y h ↦ (le_sup_left : kAlg ≤ kAlg ⊔ bAlg) h
  let H₁ : sp2C :=
    ⟨single (.inl 0) (.inl 0) 1 - single (.inr 0) (.inr 0) 1,
      single_inl_inl_sub_single_inr_inr_mem_sp 0 0⟩
  let H₂ : sp2C :=
    ⟨single (.inl 1) (.inl 1) 1 - single (.inr 1) (.inr 1) 1,
      single_inl_inl_sub_single_inr_inr_mem_sp 1 1⟩
  let W₁ : sp2C :=
    ⟨single (.inl 1) (.inl 0) 1 - single (.inr 0) (.inr 1) 1,
      single_inl_inl_sub_single_inr_inr_mem_sp 1 0⟩
  let W₂ : sp2C := ⟨single (.inr 0) (.inl 0) 1, single_inr_inl_mem_sp 0⟩
  let W₃ : sp2C :=
    ⟨single (.inr 0) (.inl 1) 1 + single (.inr 1) (.inl 0) 1, by
      rw [Matrix.mem_symplecticLieAlgebra_iff]
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
        fin_cases i <;> fin_cases j <;> simp⟩
  let W₄ : sp2C := ⟨single (.inr 1) (.inl 1) 1, single_inr_inl_mem_sp 1⟩
  let E₁ : sp2C := ⟨single (.inl 0) (.inr 0) 1, single_inl_inr_mem_sp 0⟩
  let E₂ : sp2C := ⟨single (.inl 1) (.inr 1) 1, single_inl_inr_mem_sp 1⟩
  have hH₁ : H₁ ∈ kAlg ⊔ bAlg := hb H₁ (mem_bAlg_iff.mpr (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [H₁]))
  have hH₂ : H₂ ∈ kAlg ⊔ bAlg := hb H₂ (mem_bAlg_iff.mpr (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [H₂]))
  have hW₁ : W₁ ∈ kAlg ⊔ bAlg := hb W₁ (mem_bAlg_iff.mpr (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [W₁]))
  have hW₂ : W₂ ∈ kAlg ⊔ bAlg := hb W₂ (mem_bAlg_iff.mpr (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [W₂]))
  have hW₃ : W₃ ∈ kAlg ⊔ bAlg := hb W₃ (mem_bAlg_iff.mpr (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [W₃]))
  have hW₄ : W₄ ∈ kAlg ⊔ bAlg := hb W₄ (mem_bAlg_iff.mpr (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [W₄]))
  have hE₁ : E₁ ∈ kAlg ⊔ bAlg := hk E₁ (mem_kAlg_iff.mpr (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [E₁]))
  have hE₂ : E₂ ∈ kAlg ⊔ bAlg := hk E₂ (mem_kAlg_iff.mpr (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [E₂]))
  have hE₃ : ⁅E₁, W₃⁆ ∈ kAlg ⊔ bAlg := (kAlg ⊔ bAlg).lie_mem hE₁ hW₃
  have hE₄ : ⁅E₁, W₁⁆ ∈ kAlg ⊔ bAlg := (kAlg ⊔ bAlg).lie_mem hE₁ hW₁
  let M : sp2C :=
    X.1 (.inl 0) (.inl 0) • H₁ + X.1 (.inl 1) (.inl 1) • H₂ +
      X.1 (.inl 1) (.inl 0) • W₁ + X.1 (.inr 0) (.inl 0) • W₂ +
      X.1 (.inr 0) (.inl 1) • W₃ + X.1 (.inr 1) (.inl 1) • W₄ +
      X.1 (.inl 0) (.inr 0) • E₁ + X.1 (.inl 1) (.inr 1) • E₂ +
      X.1 (.inl 0) (.inl 1) • ⁅E₁, W₃⁆ - X.1 (.inl 0) (.inr 1) • ⁅E₁, W₁⁆
  have hM : M ∈ kAlg ⊔ bAlg :=
    (kAlg ⊔ bAlg).sub_mem
      ((kAlg ⊔ bAlg).add_mem ((kAlg ⊔ bAlg).add_mem ((kAlg ⊔ bAlg).add_mem
        ((kAlg ⊔ bAlg).add_mem ((kAlg ⊔ bAlg).add_mem ((kAlg ⊔ bAlg).add_mem
          ((kAlg ⊔ bAlg).add_mem ((kAlg ⊔ bAlg).add_mem
            ((kAlg ⊔ bAlg).smul_mem _ hH₁) ((kAlg ⊔ bAlg).smul_mem _ hH₂))
            ((kAlg ⊔ bAlg).smul_mem _ hW₁))
            ((kAlg ⊔ bAlg).smul_mem _ hW₂))
            ((kAlg ⊔ bAlg).smul_mem _ hW₃))
            ((kAlg ⊔ bAlg).smul_mem _ hW₄))
            ((kAlg ⊔ bAlg).smul_mem _ hE₁))
            ((kAlg ⊔ bAlg).smul_mem _ hE₂))
            ((kAlg ⊔ bAlg).smul_mem _ hE₃))
      ((kAlg ⊔ bAlg).smul_mem _ hE₄)
  have hXeq : X = M := by
    obtain ⟨h12, h21, hd⟩ := (Matrix.mem_symplecticLieAlgebra_iff X.1).mp X.2
    ext i j
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [M, H₁, H₂, W₁, W₂, W₃, W₄, E₁, E₂, Ring.lie_def, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two, h12 1 0, h21 1 0, hd 0 0, hd 0 1, hd 1 0, hd 1 1]
  rw [hXeq]
  exact hM

end Papers.arxiv_2208_02158
