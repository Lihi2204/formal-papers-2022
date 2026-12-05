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

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Papers.arxiv_2208_02158.Algebra
public import Papers.arxiv_2208_02158.Decomposition
public import Papers.arxiv_2208_02158.RealForm
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Complex.Submersion
public import TauCeti.Geometry.Manifold.Instances.Comap
public import TauCeti.Geometry.Manifold.Instances.Projectivization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.LocalAtTarget
import Papers.arxiv_2208_02158.SimplyConnected
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Projectivization.Map
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Complex Flag Manifolds `Sp(2, ℂ) / B` and `Sp(2, ℂ) / Q` and the Projection `Pr`

This module constructs the complex analytic manifold structures on the homogeneous flag spaces
$X = G_\mathbb{C} / B = Sp(2, \mathbb{C}) / B$ (modeled on $\mathbb{C}^4$) and
$G_\mathbb{C} / Q = Sp(2, \mathbb{C}) / Q \cong \mathbb{CP}^3$ (modeled on $\mathbb{C}^3$),
establishes holomorphic left-translation diffeomorphisms by elements of $Sp(2, \mathbb{C})$, and
proves that the natural $Sp(2, \mathbb{C})$-equivariant projection
$\mathrm{Pr} : Sp(2, \mathbb{C}) / B \to Sp(2, \mathbb{C}) / Q$ is a surjective holomorphic
submersion whose fiber over the basepoint $eQ$ is the image of $Q$ in $Sp(2, \mathbb{C}) / B$,
from Nobutaka Boumuki, *An example of a domain in a complex flag manifold* (`arXiv:2208.02158v1`,
Section 1 and Example 1), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2208.02158».originX`, `Papers.«arxiv-2208.02158».originQ`: basepoints of
  `Sp2C ⧸ B` and `Sp2C ⧸ Q`.
- `Papers.«arxiv-2208.02158».bruhatChartB`, `Papers.«arxiv-2208.02158».instChartedSpaceQuotientB`,
  `Papers.«arxiv-2208.02158».instIsManifoldQuotientB`: translated Bruhat open-cell charts and
  complex manifold structure on `Sp2C ⧸ B`.
- `Papers.«arxiv-2208.02158».leftMulQuotientBDiffeomorph`: holomorphic left-multiplication
  diffeomorphisms on `Sp2C ⧸ B`.
- `Papers.«arxiv-2208.02158».quotientQHomeomorphProj3`,
  `Papers.«arxiv-2208.02158».quotientQDiffeomorphProj3`,
  `Papers.«arxiv-2208.02158».leftMulQuotientQDiffeomorph`: identification
  `Sp2C ⧸ Q ≃ₘ^r ℙ ℂ (Fin 4 → ℂ)` and holomorphic left action on `Sp2C ⧸ Q`.
- `Papers.«arxiv-2208.02158».Pr`, `Papers.«arxiv-2208.02158».contMDiff_Pr`,
  `Papers.«arxiv-2208.02158».mdifferentiable_Pr`, `Papers.«arxiv-2208.02158».isSubmersion_Pr`,
  `Papers.«arxiv-2208.02158».preimage_Pr_originQ`: the holomorphic submersion
  `Pr : Sp2C ⧸ B → Sp2C ⧸ Q` and its basepoint fiber.
-/

public section

namespace Papers.arxiv_2208_02158

open Matrix Set Function Topology
open scoped ContDiff Manifold LinearAlgebra.Projectivization

/-! ### Basepoints, Hausdorff quotients, and Bruhat vector coordinates -/

/-- Type alias for the complex flag manifold $X = Sp(2, \mathbb{C}) / B$. -/
abbrev X : Type := Sp2C ⧸ B

/-- The coset basepoint $eB \in Sp(2, \mathbb{C}) / B$. -/
def originX : Sp2C ⧸ B := ((1 : Sp2C) : Sp2C ⧸ B)

/-- The coset basepoint $eQ \in Sp(2, \mathbb{C}) / Q$. -/
def originQ : Sp2C ⧸ Q := ((1 : Sp2C) : Sp2C ⧸ Q)

@[simp]
theorem originX_eq_mk_one : originX = ((1 : Sp2C) : Sp2C ⧸ B) := by rw [originX]

@[simp]
theorem originQ_eq_mk_one : originQ = ((1 : Sp2C) : Sp2C ⧸ Q) := by rw [originQ]

theorem smul_originX (g : Sp2C) : g • originX = (g : Sp2C ⧸ B) := by
  rw [originX_eq_mk_one]
  change ((g * 1 : Sp2C) : Sp2C ⧸ B) = (g : Sp2C ⧸ B)
  rw [mul_one]

theorem smul_originQ (g : Sp2C) : g • originQ = (g : Sp2C ⧸ Q) := by
  rw [originQ_eq_mk_one]
  change ((g * 1 : Sp2C) : Sp2C ⧸ Q) = (g : Sp2C ⧸ Q)
  rw [mul_one]

private lemma continuous_sp2C_entry (i j : Fin 2 ⊕ Fin 2) :
    Continuous (fun g : Sp2C ↦ (g : Mat4) i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

private lemma continuous_sp2C_inv : Continuous (Inv.inv : Sp2C → Sp2C) := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j ↦ ?_)
  change Continuous (fun g : Sp2C ↦ ((g⁻¹ : Sp2C) : Mat4) i j)
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp only [SymplecticGroup.coe_inv, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
      ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, mul_zero, neg_zero, add_zero, zero_add,
      one_mul, mul_one, neg_mul, mul_neg, neg_neg]
  all_goals first | exact continuous_sp2C_entry _ _ | exact (continuous_sp2C_entry _ _).neg

private instance instIsTopologicalGroupSp2C : IsTopologicalGroup Sp2C where
  continuous_mul := continuous_induced_rng.mpr
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))
  continuous_inv := continuous_sp2C_inv

private lemma t2Space_quotient_of_isClosed {H : Subgroup Sp2C} (hH : IsClosed (H : Set Sp2C)) :
    T2Space (Sp2C ⧸ H) := by
  rw [t2_iff_isClosed_diagonal]
  let π : Sp2C → Sp2C ⧸ H := QuotientGroup.mk
  have hπ : IsOpenQuotientMap (Prod.map π π) :=
    QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk
  rw [← hπ.isQuotientMap.isClosed_preimage]
  have hpre : Prod.map π π ⁻¹' diagonal (Sp2C ⧸ H) = {p : Sp2C × Sp2C | p.1⁻¹ * p.2 ∈ H} := by
    ext ⟨g₁, g₂⟩; simp [π, mem_diagonal_iff, QuotientGroup.eq]
  rw [hpre]
  exact hH.preimage ((continuous_fst.inv).mul continuous_snd)

scoped instance instT2SpaceQuotientB : T2Space (Sp2C ⧸ B) :=
  t2Space_quotient_of_isClosed isClosed_B

scoped instance instT2SpaceQuotientQ : T2Space (Sp2C ⧸ Q) :=
  t2Space_quotient_of_isClosed isClosed_Q

/-- Explicit equivalence between nested 4-tuples `ℂ × ℂ × ℂ × ℂ` and `Fin 4 → ℂ`. -/
def tuple4Equiv : (ℂ × ℂ × ℂ × ℂ) ≃ (Fin 4 → ℂ) where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  invFun v := (v 0, v 1, v 2, v 3)
  left_inv := by rintro ⟨a, b, c, d⟩; rfl
  right_inv v := by ext i; fin_cases i <;> rfl

/-- Vector-indexed opposite unipotent parameterization `(Fin 4 → ℂ) → Sp(2, ℂ)` for `G_ℂ / B`. -/
def nBVec (v : Fin 4 → ℂ) : Sp2C :=
  nB (v 0) (v 1) (v 2) (v 3)

theorem nBVec_apply (v : Fin 4 → ℂ) : nBVec v = nB (v 0) (v 1) (v 2) (v 3) := by rw [nBVec]

private lemma coe_nB_blocks (c s₁ s₂ s₃ : ℂ) :
    (nB c s₁ s₂ s₃ : Mat4) =
      Matrix.fromBlocks !![1, c; 0, 1] !![s₁ - c * s₂, s₂ + c * s₃; s₂, s₃]
        0 !![1, 0; -c, 1] := by
  rw [coe_nB, coe_nQ, coe_eQ, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;> simp <;> ring

private lemma coe_nB_inv_blocks (c s₁ s₂ s₃ : ℂ) :
    (((nB c s₁ s₂ s₃)⁻¹ : Sp2C) : Mat4) =
      Matrix.fromBlocks !![1, -c; 0, 1] !![c * s₂ - s₁, -s₂; -(s₂ + c * s₃), -s₃]
        0 !![1, 0; c, 1] := by
  rw [SymplecticGroup.coe_inv, coe_nB_blocks]
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J]

@[simp]
theorem nBVec_zero : nBVec 0 = 1 := by
  ext1
  rw [nBVec_apply]
  simp only [Pi.zero_apply, coe_nB_blocks, mul_zero, sub_zero, add_zero]
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;> simp

theorem continuous_nBVec : Continuous nBVec := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j ↦ ?_)
  change Continuous (fun v : Fin 4 → ℂ ↦ (nBVec v : Mat4) i j)
  have hv (k : Fin 4) : Continuous (fun v : Fin 4 → ℂ ↦ v k) := continuous_apply k
  simp_rw [nBVec_apply, coe_nB_blocks]
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply]
  exacts [continuous_const, hv 0, continuous_const, continuous_const,
    (hv 1).sub ((hv 0).mul (hv 2)), (hv 2).add ((hv 0).mul (hv 3)), hv 2, hv 3,
    continuous_const, continuous_const, continuous_const, continuous_const,
    continuous_const, continuous_const, (hv 0).neg, continuous_const]

theorem contDiff_coe_nBVec_entry (i j : Fin 2 ⊕ Fin 2) (r : ℕ∞ω) :
    ContDiff ℂ r (fun v : Fin 4 → ℂ ↦ (nBVec v : Mat4) i j) := by
  have hv (k : Fin 4) : ContDiff ℂ r (fun v : Fin 4 → ℂ ↦ v k) :=
    contDiff_apply ℂ (fun _ : Fin 4 ↦ ℂ) k
  simp_rw [nBVec_apply, coe_nB_blocks]
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply]
  exacts [contDiff_const, hv 0, contDiff_const, contDiff_const,
    (hv 1).sub ((hv 0).mul (hv 2)), (hv 2).add ((hv 0).mul (hv 3)), hv 2, hv 3,
    contDiff_const, contDiff_const, contDiff_const, contDiff_const,
    contDiff_const, contDiff_const, (hv 0).neg, contDiff_const]

/-- Explicit rational Bruhat coordinate map on `4 × 4` matrices satisfying the big-cell
nonvanishing conditions `M (.inr 0) (.inr 0) ≠ 0` and `M.toBlocks₂₂.det ≠ 0`. -/
noncomputable def bigCellBVecMat (M : Mat4) : Fin 4 → ℂ :=
  let v₃ := M (.inr 0) (.inr 0)
  let d := M.toBlocks₂₂.det
  ![-M (.inr 1) (.inr 0) / v₃,
    (M (.inl 0) (.inr 0) * v₃ - M (.inl 1) (.inr 0) * M (.inr 1) (.inr 0)) / (v₃ * v₃),
    M (.inl 1) (.inr 0) / v₃,
    (M (.inl 1) (.inr 1) * v₃ - M (.inl 1) (.inr 0) * M (.inr 0) (.inr 1)) / d]

private lemma bigCellBVecMat_zero (M : Mat4) :
    bigCellBVecMat M 0 = -M (.inr 1) (.inr 0) / M (.inr 0) (.inr 0) := by
  rw [bigCellBVecMat]; rfl

private lemma bigCellBVecMat_one (M : Mat4) :
    bigCellBVecMat M 1 =
      (M (.inl 0) (.inr 0) * M (.inr 0) (.inr 0) -
        M (.inl 1) (.inr 0) * M (.inr 1) (.inr 0)) /
        (M (.inr 0) (.inr 0) * M (.inr 0) (.inr 0)) := by
  rw [bigCellBVecMat]; rfl

private lemma bigCellBVecMat_two (M : Mat4) :
    bigCellBVecMat M 2 = M (.inl 1) (.inr 0) / M (.inr 0) (.inr 0) := by
  rw [bigCellBVecMat]; rfl

private lemma bigCellBVecMat_three (M : Mat4) :
    bigCellBVecMat M 3 =
      (M (.inl 1) (.inr 1) * M (.inr 0) (.inr 0) -
        M (.inl 1) (.inr 0) * M (.inr 0) (.inr 1)) / M.toBlocks₂₂.det := by
  rw [bigCellBVecMat]; rfl

/-- The rational Bruhat coordinate formula `bigCellBVecMat` is `ContDiffOn ℂ r` for every
`r : ℕ∞ω` along any `ContDiffOn` family of matrices with `M (.inr 0) (.inr 0) ≠ 0` and
`M.toBlocks₂₂.det ≠ 0`. -/
theorem contDiffOn_bigCellBVec_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → Mat4} {s : Set E} {r : ℕ∞ω}
    (hf : ∀ i j, ContDiffOn ℂ r (fun x ↦ f x i j) s)
    (hmem : ∀ x ∈ s, (f x) (.inr 0) (.inr 0) ≠ 0 ∧ (f x).toBlocks₂₂.det ≠ 0) :
    ContDiffOn ℂ r (fun x ↦ bigCellBVecMat (f x)) s := by
  rw [contDiffOn_pi]
  have hv₃ : ContDiffOn ℂ r (fun x ↦ f x (.inr 0) (.inr 0)) s := hf (.inr 0) (.inr 0)
  have hd : ContDiffOn ℂ r (fun x ↦ (f x).toBlocks₂₂.det) s := by
    simp_rw [Matrix.det_fin_two, Matrix.toBlocks₂₂, Matrix.of_apply]
    exact ((hf _ _).mul (hf _ _)).sub ((hf _ _).mul (hf _ _))
  intro k
  fin_cases k
  · simp_rw [Fin.zero_eta, bigCellBVecMat_zero]
    exact (hf (.inr 1) (.inr 0)).neg.div hv₃ fun x hx ↦ (hmem x hx).1
  · simp_rw [Fin.mk_one, bigCellBVecMat_one]
    exact (((hf (.inl 0) (.inr 0)).mul hv₃).sub
      ((hf (.inl 1) (.inr 0)).mul (hf (.inr 1) (.inr 0)))).div (hv₃.mul hv₃)
      fun x hx ↦ mul_ne_zero (hmem x hx).1 (hmem x hx).1
  · simp_rw [Fin.reduceFinMk, bigCellBVecMat_two]
    exact (hf (.inl 1) (.inr 0)).div hv₃ fun x hx ↦ (hmem x hx).1
  · simp_rw [Fin.reduceFinMk, bigCellBVecMat_three]
    exact (((hf (.inl 1) (.inr 1)).mul hv₃).sub
      ((hf (.inl 1) (.inr 0)).mul (hf (.inr 0) (.inr 1)))).div hd
      fun x hx ↦ (hmem x hx).2

private lemma nBVec_inv_mul_mem_B_of_entries {g : Sp2C}
    (hv₃ : (g : Mat4) (.inr 0) (.inr 0) ≠ 0)
    (hd : (g : Mat4).toBlocks₂₂.det ≠ 0) :
    (nBVec (bigCellBVecMat (g : Mat4)))⁻¹ * g ∈ B := by
  let v := bigCellBVecMat (g : Mat4)
  have hv0 := bigCellBVecMat_zero (g : Mat4)
  have hv1 := bigCellBVecMat_one (g : Mat4)
  have hv2 := bigCellBVecMat_two (g : Mat4)
  have hv3 := bigCellBVecMat_three (g : Mat4)
  have hinv : (((nBVec v)⁻¹ * g : Sp2C) : Mat4) =
      Matrix.fromBlocks !![1, -v 0; 0, 1] !![v 0 * v 2 - v 1, -v 2; -(v 2 + v 0 * v 3), -v 3]
        0 !![1, 0; v 0, 1] * (g : Mat4) := by
    rw [Submonoid.coe_mul, nBVec_apply, coe_nB_inv_blocks]
  have h32 : (((nBVec v)⁻¹ * g : Sp2C) : Mat4) (.inr 1) (.inr 0) = 0 := by
    rw [hinv]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, v, hv0]
    field_simp [hv₃]; ring
  have h12 : (((nBVec v)⁻¹ * g : Sp2C) : Mat4) (.inl 1) (.inr 0) = 0 := by
    rw [hinv]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, v, hv0, hv2]
    field_simp [hv₃]; ring
  have h02 : (((nBVec v)⁻¹ * g : Sp2C) : Mat4) (.inl 0) (.inr 0) = 0 := by
    rw [hinv]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, v, hv0, hv1, hv2]
    field_simp [hv₃]; ring
  have h03 : (((nBVec v)⁻¹ * g : Sp2C) : Mat4) (.inl 0) (.inr 1) = 0 :=
    apply_inl_zero_inr_one_eq_zero_of_mem_Q (mem_Q_iff_entries.mpr ⟨h02, h12, h32⟩)
  have h13 : (((nBVec v)⁻¹ * g : Sp2C) : Mat4) (.inl 1) (.inr 1) = 0 := by
    rw [hinv]
    have hdet_eq : (g : Mat4).toBlocks₂₂.det =
        (g : Mat4) (.inr 0) (.inr 0) * (g : Mat4) (.inr 1) (.inr 1) -
        (g : Mat4) (.inr 0) (.inr 1) * (g : Mat4) (.inr 1) (.inr 0) := by
      rw [Matrix.det_fin_two]; rfl
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, v, hv0, hv2, hv3]
    field_simp [hv₃, hd]
    rw [hdet_eq]; ring
  rw [mem_B_iff_blocks]
  refine ⟨?_, h32⟩
  ext i j
  fin_cases i <;> fin_cases j
  exacts [h02, h03, h12, h13]

private lemma nBVec_eq_of_mul_mem_B {v w : Fin 4 → ℂ} {b : Sp2C} (hb : b ∈ B)
    (hEq : nBVec v * b = nBVec w) : v = w := by
  have hmem : (nBVec w)⁻¹ * nBVec v ∈ B := by
    have : (nBVec w)⁻¹ * nBVec v = b⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [mul_assoc, ← hEq, inv_mul_cancel])
    rw [this]; exact B.inv_mem hb
  obtain ⟨hB₁₂, h32⟩ := mem_B_iff_blocks.mp hmem
  have hprod : (((nBVec w)⁻¹ * nBVec v : Sp2C) : Mat4) =
      Matrix.fromBlocks !![1, -w 0; 0, 1] !![w 0 * w 2 - w 1, -w 2; -(w 2 + w 0 * w 3), -w 3]
        0 !![1, 0; w 0, 1] *
      Matrix.fromBlocks !![1, v 0; 0, 1] !![v 1 - v 0 * v 2, v 2 + v 0 * v 3; v 2, v 3]
        0 !![1, 0; -v 0, 1] := by
    rw [Submonoid.coe_mul, nBVec_apply, nBVec_apply, coe_nB_inv_blocks, coe_nB_blocks]
  have h0 : v 0 = w 0 := by
    rw [hprod] at h32
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h32
    linear_combination -h32
  have h2 : v 2 = w 2 := by
    have h10 := congrFun (congrFun hB₁₂ 1) 0
    change (((nBVec w)⁻¹ * nBVec v : Sp2C) : Mat4) (.inl 1) (.inr 0) = 0 at h10
    rw [hprod, h0] at h10
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h10
    linear_combination h10
  have h3 : v 3 = w 3 := by
    have h11 := congrFun (congrFun hB₁₂ 1) 1
    change (((nBVec w)⁻¹ * nBVec v : Sp2C) : Mat4) (.inl 1) (.inr 1) = 0 at h11
    rw [hprod, h0, h2] at h11
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h11
    linear_combination h11
  have h1 : v 1 = w 1 := by
    have h00 := congrFun (congrFun hB₁₂ 0) 0
    change (((nBVec w)⁻¹ * nBVec v : Sp2C) : Mat4) (.inl 0) (.inr 0) = 0 at h00
    rw [hprod, h0, h2] at h00
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00
    linear_combination h00
  ext k; fin_cases k <;> assumption

theorem nBVec_mem_bigCellB (v : Fin 4 → ℂ) : nBVec v ∈ bigCellB := by
  rw [mem_bigCellB_iff]
  refine ⟨?_, ?_⟩
  · rw [nBVec_apply, coe_nB_blocks]; simp
  · rw [nBVec_apply, coe_nB_blocks, Matrix.toBlocks_fromBlocks₂₂, Matrix.det_fin_two_of]; simp

theorem one_mem_bigCellB : (1 : Sp2C) ∈ bigCellB :=
  nBVec_zero ▸ nBVec_mem_bigCellB 0

theorem mul_mem_bigCellB_of_mem_B {g : Sp2C} (hg : g ∈ bigCellB) {b : Sp2C}
    (hb : b ∈ B) : g * b ∈ bigCellB := by
  obtain ⟨hg₁, hg₂⟩ := mem_bigCellB_iff.mp hg
  obtain ⟨a₁, a₂, u, t₁, t₂, t₃, rfl⟩ := mem_B_iff_exists_bParam.mp hb
  have hblocks₂₂ : (((g * bParam a₁ a₂ u t₁ t₂ t₃ : Sp2C) : Mat4)).toBlocks₂₂ =
      (g : Mat4).toBlocks₂₂ *
        !![(a₁ : ℂ)⁻¹, -(a₁ : ℂ)⁻¹ * u * (a₂ : ℂ)⁻¹; 0, (a₂ : ℂ)⁻¹] := by
    rw [Submonoid.coe_mul, coe_bParam]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  rw [mem_bigCellB_iff]
  refine ⟨?_, ?_⟩
  · have h00 := congrFun (congrFun hblocks₂₂ 0) 0
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at h00
    rw [h00]
    exact mul_ne_zero hg₁ (inv_ne_zero a₁.ne_zero)
  · rw [hblocks₂₂, Matrix.det_mul, Matrix.det_fin_two_of]
    simp only [mul_zero, sub_zero]
    exact mul_ne_zero hg₂ (mul_ne_zero (inv_ne_zero a₁.ne_zero) (inv_ne_zero a₂.ne_zero))

private lemma bigCellBVecMat_mul_of_mem_B {g : Sp2C} (hg : g ∈ bigCellB) {b : Sp2C}
    (hb : b ∈ B) :
    bigCellBVecMat ((g * b : Sp2C) : Mat4) = bigCellBVecMat (g : Mat4) := by
  obtain ⟨hgb₁, hgb₂⟩ := mem_bigCellB_iff.mp (mul_mem_bigCellB_of_mem_B hg hb)
  obtain ⟨hg₁, hg₂⟩ := mem_bigCellB_iff.mp hg
  set v₁ := bigCellBVecMat ((g * b : Sp2C) : Mat4)
  set v₂ := bigCellBVecMat (g : Mat4)
  have hb₁ := nBVec_inv_mul_mem_B_of_entries hgb₁ hgb₂
  have hb₂ := nBVec_inv_mul_mem_B_of_entries hg₁ hg₂
  let c : Sp2C := ((nBVec v₂)⁻¹ * g) * b * ((nBVec v₁)⁻¹ * (g * b))⁻¹
  have hc_mem : c ∈ B := B.mul_mem (B.mul_mem hb₂ hb) (B.inv_mem hb₁)
  exact (nBVec_eq_of_mul_mem_B hc_mem (by dsimp only [c]; group)).symm

@[simp]
theorem bigCellBVecMat_nBVec (v : Fin 4 → ℂ) :
    bigCellBVecMat (nBVec v : Mat4) = v := by
  obtain ⟨hv₁, hv₂⟩ := mem_bigCellB_iff.mp (nBVec_mem_bigCellB v)
  exact nBVec_eq_of_mul_mem_B (nBVec_inv_mul_mem_B_of_entries hv₁ hv₂) (by group)

/-- Vector-valued rational Bruhat coordinate map on `bigCellB`. -/
noncomputable def bigCellBVec (g : bigCellB) : Fin 4 → ℂ :=
  bigCellBVecMat (g.1 : Mat4)

@[simp]
theorem bigCellBVec_eq_bigCellBVecMat (g : bigCellB) :
    bigCellBVec g = bigCellBVecMat (g.1 : Mat4) := by rw [bigCellBVec]

theorem bigCellBVec_nBVec (v : Fin 4 → ℂ) :
    bigCellBVec ⟨nBVec v, nBVec_mem_bigCellB v⟩ = v := by
  rw [bigCellBVec_eq_bigCellBVecMat, bigCellBVecMat_nBVec]

/-! ### Part 1: Translated Bruhat charts and complex manifold structure on `Sp2C ⧸ B` -/

/-- The translated open Bruhat cell `g₀ · (bigCellB · B / B)` in `Sp2C ⧸ B`. -/
def cellSetB (g₀ : Sp2C) : Set (Sp2C ⧸ B) :=
  (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) '' ((g₀ * ·) '' bigCellB)

theorem mem_cellSetB_mk_iff (g₀ g : Sp2C) :
    (g : Sp2C ⧸ B) ∈ cellSetB g₀ ↔ g₀⁻¹ * g ∈ bigCellB := by
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, hEq⟩
    have hb : (g₀ * h)⁻¹ * g ∈ B := QuotientGroup.eq.mp hEq
    have hmul : g₀⁻¹ * g = h * ((g₀ * h)⁻¹ * g) := by group
    rw [hmul]; exact mul_mem_bigCellB_of_mem_B hh hb
  · intro hg
    exact ⟨g, ⟨g₀⁻¹ * g, hg, by simp⟩, rfl⟩

private lemma mem_cellSetB_iff_out (g₀ : Sp2C) (x : Sp2C ⧸ B) :
    x ∈ cellSetB g₀ ↔ g₀⁻¹ * Quotient.out x ∈ bigCellB := by
  conv_lhs => rw [← QuotientGroup.out_eq' x]
  exact mem_cellSetB_mk_iff g₀ (Quotient.out x)

theorem isOpen_cellSetB (g₀ : Sp2C) : IsOpen (cellSetB g₀) := by
  rw [← (QuotientGroup.isQuotientMap_mk B).isOpen_preimage]
  have hpre : (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) ⁻¹' cellSetB g₀ =
      (fun g : Sp2C ↦ g₀⁻¹ * g) ⁻¹' bigCellB := Set.ext (mem_cellSetB_mk_iff g₀)
  rw [hpre]
  exact isOpen_bigCellB.preimage (continuous_const.mul continuous_id)

theorem mem_cellSetB_self (g₀ : Sp2C) : (g₀ : Sp2C ⧸ B) ∈ cellSetB g₀ := by
  rw [mem_cellSetB_mk_iff, inv_mul_cancel]
  exact one_mem_bigCellB

/-- Translated Bruhat `OpenPartialHomeomorph` on `Sp2C ⧸ B` centered at `(g₀ : Sp2C ⧸ B)`. -/
noncomputable def bruhatChartB (g₀ : Sp2C) : OpenPartialHomeomorph (Sp2C ⧸ B) (Fin 4 → ℂ) where
  toFun x := bigCellBVecMat ((g₀⁻¹ * Quotient.out x : Sp2C) : Mat4)
  invFun v := ((g₀ * nBVec v : Sp2C) : Sp2C ⧸ B)
  source := cellSetB g₀
  target := univ
  map_source' _ _ := mem_univ _
  map_target' v _ := by
    rw [mem_cellSetB_mk_iff, inv_mul_cancel_left]
    exact nBVec_mem_bigCellB v
  left_inv' x hx := by
    obtain ⟨hout₁, hout₂⟩ := mem_bigCellB_iff.mp ((mem_cellSetB_iff_out g₀ x).mp hx)
    let v := bigCellBVecMat ((g₀⁻¹ * Quotient.out x : Sp2C) : Mat4)
    have hb := nBVec_inv_mul_mem_B_of_entries hout₁ hout₂
    have hEq : ((g₀ * nBVec v : Sp2C) : Sp2C ⧸ B) = QuotientGroup.mk (Quotient.out x) :=
      QuotientGroup.eq.mpr (by
        have : (g₀ * nBVec v)⁻¹ * Quotient.out x = (nBVec v)⁻¹ * (g₀⁻¹ * Quotient.out x) := by
          group
        rw [this]; exact hb)
    exact hEq.trans (QuotientGroup.out_eq' x)
  right_inv' v _ := by
    let x : Sp2C ⧸ B := ((g₀ * nBVec v : Sp2C) : Sp2C ⧸ B)
    have hb : (g₀ * nBVec v)⁻¹ * Quotient.out x ∈ B :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' x).symm
    have hmul : g₀⁻¹ * Quotient.out x = nBVec v * ((g₀ * nBVec v)⁻¹ * Quotient.out x) := by
      group
    change bigCellBVecMat ((g₀⁻¹ * Quotient.out x : Sp2C) : Mat4) = v
    rw [hmul, bigCellBVecMat_mul_of_mem_B (nBVec_mem_bigCellB v) hb, bigCellBVecMat_nBVec]
  open_source := isOpen_cellSetB g₀
  open_target := isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    let π : Sp2C → Sp2C ⧸ B := QuotientGroup.mk
    have hq : IsOpenQuotientMap ((cellSetB g₀).restrictPreimage π) :=
      QuotientGroup.isOpenQuotientMap_mk.restrictPreimage (cellSetB g₀)
    rw [← hq.continuous_comp_iff]
    let f : π ⁻¹' cellSetB g₀ → Mat4 := fun g ↦ ((g₀⁻¹ * g.1 : Sp2C) : Mat4)
    have hf : ∀ i j, Continuous (fun g : π ⁻¹' cellSetB g₀ ↦ f g i j) := fun i j ↦
      (continuous_sp2C_entry i j).comp (continuous_const.mul continuous_subtype_val)
    have hmem : ∀ g : π ⁻¹' cellSetB g₀,
        (f g) (.inr 0) (.inr 0) ≠ 0 ∧ (f g).toBlocks₂₂.det ≠ 0 := fun g ↦
      mem_bigCellB_iff.mp ((mem_cellSetB_mk_iff g₀ g.1).mp g.2)
    have hv₃ := hf (.inr 0) (.inr 0)
    have hd : Continuous (fun g : π ⁻¹' cellSetB g₀ ↦ (f g).toBlocks₂₂.det) := by
      simp_rw [Matrix.det_fin_two, Matrix.toBlocks₂₂, Matrix.of_apply]
      exact ((hf _ _).mul (hf _ _)).sub ((hf _ _).mul (hf _ _))
    have hcont_f : Continuous (fun g : π ⁻¹' cellSetB g₀ ↦ bigCellBVecMat (f g)) := by
      refine continuous_pi fun k ↦ ?_
      fin_cases k
      · simp_rw [Fin.zero_eta, bigCellBVecMat_zero]
        exact (hf (.inr 1) (.inr 0)).neg.div hv₃ fun g ↦ (hmem g).1
      · simp_rw [Fin.mk_one, bigCellBVecMat_one]
        exact (((hf (.inl 0) (.inr 0)).mul hv₃).sub
          ((hf (.inl 1) (.inr 0)).mul (hf (.inr 1) (.inr 0)))).div (hv₃.mul hv₃)
          fun g ↦ mul_ne_zero (hmem g).1 (hmem g).1
      · simp_rw [Fin.reduceFinMk, bigCellBVecMat_two]
        exact (hf (.inl 1) (.inr 0)).div hv₃ fun g ↦ (hmem g).1
      · simp_rw [Fin.reduceFinMk, bigCellBVecMat_three]
        exact (((hf (.inl 1) (.inr 1)).mul hv₃).sub
          ((hf (.inl 1) (.inr 0)).mul (hf (.inr 0) (.inr 1)))).div hd fun g ↦ (hmem g).2
    refine hcont_f.congr fun g ↦ ?_
    simp only [Function.comp_apply, domRestrict_apply, restrictPreimage_coe]
    have hb : g.1⁻¹ * Quotient.out (π g.1) ∈ B :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' (π g.1)).symm
    have hmul : g₀⁻¹ * Quotient.out (π g.1) = (g₀⁻¹ * g.1) * (g.1⁻¹ * Quotient.out (π g.1)) := by
      group
    change bigCellBVecMat (f g) = bigCellBVecMat ((g₀⁻¹ * Quotient.out (π g.1) : Sp2C) : Mat4)
    rw [hmul, bigCellBVecMat_mul_of_mem_B ((mem_cellSetB_mk_iff g₀ g.1).mp g.2) hb]
  continuousOn_invFun :=
    (QuotientGroup.continuous_mk.comp (continuous_const.mul continuous_nBVec)).continuousOn

@[simp]
theorem bruhatChartB_source (g₀ : Sp2C) : (bruhatChartB g₀).source = cellSetB g₀ := by
  rw [bruhatChartB]

@[simp]
theorem bruhatChartB_target (g₀ : Sp2C) : (bruhatChartB g₀).target = univ := by
  rw [bruhatChartB]

@[simp]
theorem bruhatChartB_symm_apply (g₀ : Sp2C) (v : Fin 4 → ℂ) :
    (bruhatChartB g₀).symm v = ((g₀ * nBVec v : Sp2C) : Sp2C ⧸ B) := by
  rw [bruhatChartB]; rfl

theorem bruhatChartB_mk_apply_of_mem (g₀ g : Sp2C) (hg : g₀⁻¹ * g ∈ bigCellB) :
    bruhatChartB g₀ (g : Sp2C ⧸ B) = bigCellBVecMat ((g₀⁻¹ * g : Sp2C) : Mat4) := by
  let x : Sp2C ⧸ B := (g : Sp2C ⧸ B)
  have hb : g⁻¹ * Quotient.out x ∈ B := QuotientGroup.eq.mp (QuotientGroup.out_eq' x).symm
  have hmul : g₀⁻¹ * Quotient.out x = (g₀⁻¹ * g) * (g⁻¹ * Quotient.out x) := by group
  rw [bruhatChartB]
  change bigCellBVecMat ((g₀⁻¹ * Quotient.out x : Sp2C) : Mat4) = _
  rw [hmul, bigCellBVecMat_mul_of_mem_B hg hb]

@[simp]
theorem bruhatChartB_self_eq_zero (g₀ : Sp2C) :
    bruhatChartB g₀ (g₀ : Sp2C ⧸ B) = 0 := by
  have h0 : (bruhatChartB g₀).symm 0 = (g₀ : Sp2C ⧸ B) := by
    rw [bruhatChartB_symm_apply, nBVec_zero, mul_one]
  rw [← h0]
  exact (bruhatChartB g₀).right_inv (by rw [bruhatChartB_target]; exact mem_univ 0)

/-- Charted space structure on `Sp2C ⧸ B` modeled on `Fin 4 → ℂ` via translated Bruhat charts. -/
noncomputable scoped instance instChartedSpaceQuotientB :
    ChartedSpace (Fin 4 → ℂ) (Sp2C ⧸ B) where
  atlas := range bruhatChartB
  chartAt x := bruhatChartB (Quotient.out x)
  mem_chart_source x := by
    rw [bruhatChartB_source, mem_cellSetB_iff_out, inv_mul_cancel]
    exact one_mem_bigCellB
  chart_mem_atlas x := mem_range_self (Quotient.out x)

private lemma contDiffOn_bruhatChartB_symm_trans (g₁ g₂ : Sp2C) (r : ℕ∞ω) :
    ContDiffOn ℂ r ((bruhatChartB g₁).symm.trans (bruhatChartB g₂))
      ((bruhatChartB g₁).symm.trans (bruhatChartB g₂)).source := by
  let S := ((bruhatChartB g₁).symm.trans (bruhatChartB g₂)).source
  let F : (Fin 4 → ℂ) → Mat4 := fun v ↦ ((g₂⁻¹ * g₁ : Sp2C) : Mat4) * (nBVec v : Mat4)
  have hF_eq (v : Fin 4 → ℂ) : F v = ((g₂⁻¹ * (g₁ * nBVec v) : Sp2C) : Mat4) := by
    simp [F, mul_assoc]
  have hF_diff : ∀ i j, ContDiffOn ℂ r (fun v ↦ F v i j) S := fun i j ↦ by
    refine ContDiff.contDiffOn ?_
    simp_rw [F, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
    exact (((contDiff_const.mul (contDiff_coe_nBVec_entry _ _ r)).add
      (contDiff_const.mul (contDiff_coe_nBVec_entry _ _ r))).add
      ((contDiff_const.mul (contDiff_coe_nBVec_entry _ _ r)).add
      (contDiff_const.mul (contDiff_coe_nBVec_entry _ _ r))))
  have hF_mem : ∀ v ∈ S, (F v) (.inr 0) (.inr 0) ≠ 0 ∧ (F v).toBlocks₂₂.det ≠ 0 := by
    intro v hv
    rw [hF_eq v]
    have hv' : ((g₁ * nBVec v : Sp2C) : Sp2C ⧸ B) ∈ cellSetB g₂ := by
      simpa [S, OpenPartialHomeomorph.trans_source] using hv.2
    exact mem_bigCellB_iff.mp ((mem_cellSetB_mk_iff g₂ (g₁ * nBVec v)).mp hv')
  refine (contDiffOn_bigCellBVec_entries hF_diff hF_mem).congr fun v hv ↦ ?_
  have hv' : ((g₁ * nBVec v : Sp2C) : Sp2C ⧸ B) ∈ cellSetB g₂ := by
    simpa [S, OpenPartialHomeomorph.trans_source] using hv.2
  simp only [OpenPartialHomeomorph.trans_apply, bruhatChartB_symm_apply, hF_eq]
  exact bruhatChartB_mk_apply_of_mem g₂ (g₁ * nBVec v)
    ((mem_cellSetB_mk_iff g₂ (g₁ * nBVec v)).mp hv')

scoped instance instIsManifoldQuotientB (r : ℕ∞ω) :
    IsManifold 𝓘(ℂ, Fin 4 → ℂ) r (Sp2C ⧸ B) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ range bruhatChartB at he
  change e' ∈ range bruhatChartB at he'
  rcases he with ⟨g₁, rfl⟩
  rcases he' with ⟨g₂, rfl⟩
  simpa using contDiffOn_bruhatChartB_symm_trans g₁ g₂ r

scoped instance instIsManifoldRealQuotientB (r : ℕ∞ω) :
    IsManifold 𝓘(ℝ, Fin 4 → ℂ) r (Sp2C ⧸ B) :=
  (instIsManifoldQuotientB r).restrictScalars ℝ

theorem bruhatChartB_mem_maximalAtlas (g₀ : Sp2C) (r : ℕ∞ω) :
    bruhatChartB g₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 4 → ℂ) r (Sp2C ⧸ B) :=
  IsManifold.subset_maximalAtlas ⟨g₀, rfl⟩

theorem contMDiff_leftMul_quotientB (g : Sp2C) (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) r (fun x : Sp2C ⧸ B ↦ g • x) := by
  intro x
  let g₀ := Quotient.out x
  have hx : x ∈ (bruhatChartB g₀).source := by
    rw [bruhatChartB_source, mem_cellSetB_iff_out, inv_mul_cancel]
    exact one_mem_bigCellB
  have hchart := contMDiffOn_of_mem_maximalAtlas (bruhatChartB_mem_maximalAtlas g₀ r)
  have hsymm := contMDiffOn_symm_of_mem_maximalAtlas (bruhatChartB_mem_maximalAtlas (g * g₀) r)
  have hcomp : ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) r
      ((bruhatChartB (g * g₀)).symm ∘ bruhatChartB g₀) (bruhatChartB g₀).source :=
    hsymm.comp hchart fun _ _ ↦ by rw [bruhatChartB_target]; exact mem_univ _
  refine (hcomp.congr fun y hy ↦ ?_).contMDiffAt ((bruhatChartB g₀).open_source.mem_nhds hx)
  conv_lhs => rw [← (bruhatChartB g₀).left_inv hy]
  simp only [Function.comp_apply, bruhatChartB_symm_apply]
  change ((g * (g₀ * nBVec (bruhatChartB g₀ y)) : Sp2C) : Sp2C ⧸ B) =
    (((g * g₀) * nBVec (bruhatChartB g₀ y) : Sp2C) : Sp2C ⧸ B)
  rw [mul_assoc]

theorem mdifferentiable_leftMul_quotientB (g : Sp2C) :
    MDifferentiable 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) (fun x : Sp2C ⧸ B ↦ g • x) :=
  (contMDiff_leftMul_quotientB g ω).mdifferentiable (by simp)

/-- Left multiplication by `g : Sp2C` as a `C^r` (and holomorphic for `r = ω`) diffeomorphism
of `Sp2C ⧸ B`. -/
noncomputable def leftMulQuotientBDiffeomorph (g : Sp2C) (r : ℕ∞ω) :
    (Sp2C ⧸ B) ≃ₘ^r⟮𝓘(ℂ, Fin 4 → ℂ), 𝓘(ℂ, Fin 4 → ℂ)⟯ (Sp2C ⧸ B) where
  toFun x := g • x
  invFun x := g⁻¹ • x
  left_inv x := inv_smul_smul g x
  right_inv x := smul_inv_smul g x
  contMDiff_toFun := contMDiff_leftMul_quotientB g r
  contMDiff_invFun := contMDiff_leftMul_quotientB g⁻¹ r

@[simp]
theorem leftMulQuotientBDiffeomorph_apply (g : Sp2C) (r : ℕ∞ω) (x : Sp2C ⧸ B) :
    leftMulQuotientBDiffeomorph g r x = g • x := by
  rw [leftMulQuotientBDiffeomorph]; rfl

@[simp]
theorem leftMulQuotientBDiffeomorph_symm (g : Sp2C) (r : ℕ∞ω) :
    (leftMulQuotientBDiffeomorph g r).symm = leftMulQuotientBDiffeomorph g⁻¹ r := by
  ext x; rw [leftMulQuotientBDiffeomorph, leftMulQuotientBDiffeomorph]; rfl

/-! ### Part 2: Identification `Sp2C ⧸ Q ≃ₘ^r ℙ ℂ (Fin 4 → ℂ)` and path-connectedness -/

/-- Explicit bijection `(Fin 2 ⊕ Fin 2) ≃ Fin 4` ordering `(.inl 0, .inl 1, .inr 0, .inr 1)` as
`(0, 1, 2, 3)`. -/
def finSumEquiv4 : (Fin 2 ⊕ Fin 2) ≃ Fin 4 where
  toFun
    | .inl 0 => 0
    | .inl 1 => 1
    | .inr 0 => 2
    | .inr 1 => 3
  invFun
    | 0 => .inl 0
    | 1 => .inl 1
    | 2 => .inr 0
    | 3 => .inr 1
  left_inv i := by rcases i with a | a <;> fin_cases a <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Linear equivalence `(Fin 2 ⊕ Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)` induced by `finSumEquiv4`. -/
def vec4LinearEquiv : (Fin 2 ⊕ Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  LinearEquiv.funCongrLeft ℂ ℂ finSumEquiv4.symm

@[simp]
theorem vec4LinearEquiv_apply (w : Fin 2 ⊕ Fin 2 → ℂ) (k : Fin 4) :
    vec4LinearEquiv w k = w (finSumEquiv4.symm k) := by
  rw [vec4LinearEquiv]; rfl

@[simp]
theorem vec4LinearEquiv_symm_apply (v : Fin 4 → ℂ) (i : Fin 2 ⊕ Fin 2) :
    vec4LinearEquiv.symm v i = v (finSumEquiv4 i) := by
  rw [vec4LinearEquiv]
  change v (finSumEquiv4.symm.symm i) = v (finSumEquiv4 i); rfl

/-- Linear automorphism of `Fin 4 → ℂ` given by multiplication by `g : Sp2C`. -/
def sp2CLinearEquiv4 (g : Sp2C) : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toFun v := vec4LinearEquiv ((g : Mat4) *ᵥ vec4LinearEquiv.symm v)
  map_add' _ _ := by simp [Matrix.mulVec_add]
  map_smul' _ _ := by simp [Matrix.mulVec_smul]
  invFun v := vec4LinearEquiv (((g⁻¹ : Sp2C) : Mat4) *ᵥ vec4LinearEquiv.symm v)
  left_inv v := by
    have hinv : ((g⁻¹ : Sp2C) : Mat4) * (g : Mat4) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
    ext k; simp [Matrix.mulVec_mulVec, hinv]
  right_inv v := by
    have hinv : (g : Mat4) * ((g⁻¹ : Sp2C) : Mat4) = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
    ext k; simp [Matrix.mulVec_mulVec, hinv]

/-- Third column (`j = .inr 0`) of `g : Sp2C`, transported to `Fin 4 → ℂ`. -/
def col3Vec (g : Sp2C) : Fin 4 → ℂ :=
  vec4LinearEquiv ((g : Mat4) *ᵥ stdBasis (.inr 0))

@[simp]
theorem col3Vec_apply (g : Sp2C) (k : Fin 4) :
    col3Vec g k = (g : Mat4) (finSumEquiv4.symm k) (.inr 0) := by
  rw [col3Vec, vec4LinearEquiv_apply]
  simp [Matrix.mulVec, dotProduct]

theorem col3Vec_mul (g₁ g₂ : Sp2C) :
    col3Vec (g₁ * g₂) = sp2CLinearEquiv4 g₁ (col3Vec g₂) := by
  rw [col3Vec, col3Vec, sp2CLinearEquiv4]
  change vec4LinearEquiv (((g₁ * g₂ : Sp2C) : Mat4) *ᵥ stdBasis (.inr 0)) =
    vec4LinearEquiv ((g₁ : Mat4) *ᵥ vec4LinearEquiv.symm
      (vec4LinearEquiv ((g₂ : Mat4) *ᵥ stdBasis (.inr 0))))
  rw [LinearEquiv.symm_apply_apply, Submonoid.coe_mul, Matrix.mulVec_mulVec]

theorem col3Vec_one : col3Vec 1 = Pi.single (2 : Fin 4) 1 := by
  ext k; fin_cases k <;> simp [col3Vec_apply, finSumEquiv4]

theorem col3Vec_ne_zero (g : Sp2C) : col3Vec g ≠ 0 := by
  intro h0
  have hmv : (g : Mat4) *ᵥ stdBasis (.inr 0) = 0 :=
    vec4LinearEquiv.injective (by simpa [col3Vec] using h0)
  have hinv : ((g⁻¹ : Sp2C) : Mat4) * (g : Mat4) = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
  have h1 : stdBasis (.inr 0) = 0 := by
    calc stdBasis (.inr 0)
        = (((g⁻¹ : Sp2C) : Mat4) * (g : Mat4)) *ᵥ stdBasis (.inr 0) := by rw [hinv, one_mulVec]
      _ = ((g⁻¹ : Sp2C) : Mat4) *ᵥ ((g : Mat4) *ᵥ stdBasis (.inr 0)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmv, mulVec_zero]
  exact one_ne_zero (α := ℂ) (by simpa using congrFun h1 (.inr 0))

private lemma mk_col3Vec_eq_iff (g₁ g₂ : Sp2C) :
    Projectivization.mk ℂ (col3Vec g₁) (col3Vec_ne_zero g₁) =
      Projectivization.mk ℂ (col3Vec g₂) (col3Vec_ne_zero g₂) ↔ g₁⁻¹ * g₂ ∈ Q := by
  rw [Projectivization.mk_eq_mk_iff, mem_Q_iff_invariant]
  constructor
  · rintro ⟨c, hc⟩
    rw [Units.smul_def] at hc
    have hmv : (g₂ : Mat4) *ᵥ stdBasis (.inr 0) =
        (c : ℂ)⁻¹ • ((g₁ : Mat4) *ᵥ stdBasis (.inr 0)) := by
      have hc' : (c : ℂ) • ((g₂ : Mat4) *ᵥ stdBasis (.inr 0)) =
          (g₁ : Mat4) *ᵥ stdBasis (.inr 0) :=
        vec4LinearEquiv.injective (by simpa [col3Vec] using hc)
      rw [← hc', smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
    have hinv : ((g₁⁻¹ : Sp2C) : Mat4) * (g₁ : Mat4) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
    have he₃ : ((g₁⁻¹ * g₂ : Sp2C) : Mat4) *ᵥ stdBasis (.inr 0) =
        (c : ℂ)⁻¹ • stdBasis (.inr 0) := by
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, hinv, one_mulVec]
    intro v hv
    rw [mem_V₁_iff] at hv ⊢
    have hv_eq : v = v (.inr 0) • stdBasis (.inr 0) := by
      ext i; rcases i with a | a <;> fin_cases a <;> simp [hv.1, hv.2.1, hv.2.2]
    rw [hv_eq, Matrix.mulVec_smul, he₃, smul_smul]
    exact ⟨by simp, by simp, by simp⟩
  · intro hQ
    let M : Mat4 := (g₁⁻¹ * g₂ : Sp2C)
    let w := M *ᵥ stdBasis (.inr 0)
    have hge₃ : w ∈ V₁ := hQ (stdBasis (.inr 0)) (by simp [mem_V₁_iff])
    rw [mem_V₁_iff] at hge₃
    have hw_eq : w = w (.inr 0) • stdBasis (.inr 0) := by
      ext i
      rcases i with a | a <;> fin_cases a
      · simpa using hge₃.1
      · simpa using hge₃.2.1
      · simp
      · simpa using hge₃.2.2
    have ha_ne : w (.inr 0) ≠ 0 := by
      intro ha0
      rw [ha0, zero_smul] at hw_eq
      apply col3Vec_ne_zero (g₁⁻¹ * g₂)
      rw [col3Vec]
      change vec4LinearEquiv w = 0
      rw [hw_eq, map_zero]
    refine ⟨Units.mk0 (w (.inr 0))⁻¹ (inv_ne_zero ha_ne), ?_⟩
    rw [Units.smul_def]
    have hmul : (g₁ : Mat4) * ((g₁⁻¹ : Sp2C) : Mat4) = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
    have hg₂ : (g₂ : Mat4) *ᵥ stdBasis (.inr 0) =
        w (.inr 0) • ((g₁ : Mat4) *ᵥ stdBasis (.inr 0)) := by
      calc (g₂ : Mat4) *ᵥ stdBasis (.inr 0)
          = (g₁ : Mat4) *ᵥ w := by
            simp only [w, M, Submonoid.coe_mul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
              hmul, Matrix.one_mul]
        _ = w (.inr 0) • ((g₁ : Mat4) *ᵥ stdBasis (.inr 0)) := by
            nth_rw 1 [hw_eq]
            rw [Matrix.mulVec_smul]
    simp only [col3Vec, hg₂, map_smul, Units.val_mk0]
    rw [smul_smul, inv_mul_cancel₀ ha_ne, one_smul]

private def sympShear₂₂ (t : ℂ) : Sp2C :=
  ⟨Matrix.fromBlocks !![1, 0; -t, 1] 0 0 !![1, t; 0, 1],
    SymplecticGroup.fromBlocks_diagonal_mem
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])⟩

private lemma exists_col3Vec_eq {w : Fin 4 → ℂ} (hw : w ≠ 0) :
    ∃ g : Sp2C, col3Vec g = w := by
  have hcase2 : ∀ u : Fin 4 → ℂ, u 2 ≠ 0 → ∃ g : Sp2C, col3Vec g = u := by
    intro u hu2
    let a : ℂˣ := Units.mk0 (u 2) hu2
    let b : Sp2C := bParam a⁻¹ 1 0 0 0 0
    let c := -u 3 / u 2
    let s₂ := u 1 / u 2
    let s₁ := u 0 / u 2 + c * s₂
    let n : Sp2C := nBVec ![c, s₁, s₂, 0]
    refine ⟨n * b, ?_⟩
    ext k
    rw [col3Vec_apply, Submonoid.coe_mul]
    have hn : (n : Mat4) = (nB c s₁ s₂ 0 : Mat4) := by simp [n, nBVec_apply]
    rw [hn, coe_nB_blocks, coe_bParam]
    fin_cases k
    · rw [Fin.zero_eta]
      simp only [finSumEquiv4, Equiv.coe_fn_symm_mk, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, a, c, s₁, s₂, Units.val_inv_eq_inv_val, inv_inv, Units.val_mk0]
      field_simp [hu2]; ring
    · rw [Fin.mk_one]
      simp only [finSumEquiv4, Equiv.coe_fn_symm_mk, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, a, c, s₁, s₂, Units.val_inv_eq_inv_val, inv_inv, Units.val_mk0]
      field_simp [hu2]; ring
    · simp [finSumEquiv4, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, a]
    · simp only [Fin.reduceFinMk, finSumEquiv4, Equiv.coe_fn_symm_mk, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, a, c, Units.val_inv_eq_inv_val, inv_inv, Units.val_mk0]
      field_simp [hu2]; ring
  have hpull : ∀ h : Sp2C, (sp2CLinearEquiv4 h w) 2 ≠ 0 → ∃ g : Sp2C, col3Vec g = w := by
    intro h hu2
    obtain ⟨g, hg_col⟩ := hcase2 (sp2CLinearEquiv4 h w) hu2
    refine ⟨h⁻¹ * g, ?_⟩
    rw [col3Vec_mul, hg_col]
    exact (sp2CLinearEquiv4 h).left_inv w
  by_cases hw2 : w 2 ≠ 0
  · exact hcase2 w hw2
  · push Not at hw2
    let J₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
      ⟨!![0, -1; 1, 0], by rw [Matrix.det_fin_two_of]; norm_num⟩
    by_cases hw0 : w 0 ≠ 0
    · refine hpull (kCHom (J₂, 1)) ?_
      simpa [sp2CLinearEquiv4, J₂, finSumEquiv4, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two, blockDiagSymp_apply] using hw0
    · push Not at hw0
      by_cases hw3 : w 3 ≠ 0
      · refine hpull (sympShear₂₂ 1) ?_
        simpa [sp2CLinearEquiv4, sympShear₂₂, finSumEquiv4, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Fin.sum_univ_two, hw2] using hw3
      · push Not at hw3
        have hw1 : w 1 ≠ 0 := fun hw1 ↦ hw (by ext k; fin_cases k <;> assumption)
        refine hpull (sympShear₂₂ 1 * kCHom (1, J₂)) ?_
        simpa [sp2CLinearEquiv4, sympShear₂₂, J₂, Submonoid.coe_mul, finSumEquiv4,
          Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          blockDiagSymp_apply, hw2, hw3] using hw1

private noncomputable def quotientQToProj3 (y : Sp2C ⧸ Q) : ℙ ℂ (Fin 4 → ℂ) :=
  Quotient.liftOn' y (fun g ↦ Projectivization.mk ℂ (col3Vec g) (col3Vec_ne_zero g))
    fun g₁ g₂ h ↦ (mk_col3Vec_eq_iff g₁ g₂).mpr (QuotientGroup.leftRel_apply.mp h)

private lemma quotientQToProj3_mk (g : Sp2C) :
    quotientQToProj3 (g : Sp2C ⧸ Q) =
      Projectivization.mk ℂ (col3Vec g) (col3Vec_ne_zero g) :=
  rfl

private lemma bijective_quotientQToProj3 : Bijective quotientQToProj3 :=
  ⟨fun x₁ x₂ ↦ Quotient.inductionOn₂' x₁ x₂ fun g₁ g₂ h ↦
      QuotientGroup.eq.mpr ((mk_col3Vec_eq_iff g₁ g₂).mp h),
   fun p ↦ by
    obtain ⟨g, hg⟩ := exists_col3Vec_eq p.rep_ne_zero
    refine ⟨(g : Sp2C ⧸ Q), ?_⟩
    rw [quotientQToProj3_mk]
    simp_rw [hg]
    exact Projectivization.mk_rep p⟩

/-- Canonical homeomorphism `Sp2C ⧸ Q ≃ₜ ℙ ℂ (Fin 4 → ℂ)` sending `gQ` to `[g · e₃]`. -/
noncomputable def quotientQHomeomorphProj3 : (Sp2C ⧸ Q) ≃ₜ ℙ ℂ (Fin 4 → ℂ) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective quotientQToProj3 bijective_quotientQToProj3) <| by
    rw [← (QuotientGroup.isOpenQuotientMap_mk (N := Q)).continuous_comp_iff]
    let f : Sp2C → {v : Fin 4 → ℂ // v ≠ 0} := fun g ↦ ⟨col3Vec g, col3Vec_ne_zero g⟩
    have hf : Continuous f :=
      continuous_induced_rng.mpr <| continuous_pi fun k ↦ by
        change Continuous (fun g : Sp2C ↦ col3Vec g k)
        simp_rw [col3Vec_apply]
        exact continuous_sp2C_entry (finSumEquiv4.symm k) (.inr 0)
    exact (Projectivization.continuous_mk'.comp hf).congr fun g ↦ rfl

@[simp]
theorem quotientQHomeomorphProj3_mk (g : Sp2C) :
    quotientQHomeomorphProj3 (g : Sp2C ⧸ Q) =
      Projectivization.mk ℂ (col3Vec g) (col3Vec_ne_zero g) := by
  rw [quotientQHomeomorphProj3, Continuous.homeoOfEquivCompactToT2]
  exact quotientQToProj3_mk g

theorem quotientQHomeomorphProj3_smul (g : Sp2C) (y : Sp2C ⧸ Q) :
    quotientQHomeomorphProj3 (g • y) =
      Projectivization.map (sp2CLinearEquiv4 g).toLinearMap (sp2CLinearEquiv4 g).injective
        (quotientQHomeomorphProj3 y) := by
  refine Quotient.inductionOn' y fun h ↦ ?_
  change quotientQHomeomorphProj3 ((g * h : Sp2C) : Sp2C ⧸ Q) = _
  rw [quotientQHomeomorphProj3_mk, quotientQHomeomorphProj3_mk, Projectivization.map_mk]
  congr 1
  exact col3Vec_mul g h

/-- Charted space structure on `Sp2C ⧸ Q` modeled on `Fin 3 → ℂ` pulled back from
`ℙ ℂ (Fin 4 → ℂ)` along `quotientQHomeomorphProj3`. -/
noncomputable scoped instance instChartedSpaceQuotientQ : ChartedSpace (Fin 3 → ℂ) (Sp2C ⧸ Q) :=
  IsLocalHomeomorph.chartedSpaceComap quotientQHomeomorphProj3.isLocalHomeomorph

scoped instance instIsManifoldQuotientQ (r : ℕ∞ω) :
    IsManifold 𝓘(ℂ, Fin 3 → ℂ) r (Sp2C ⧸ Q) := by
  rw [instChartedSpaceQuotientQ]
  exact IsLocalHomeomorph.isManifold_chartedSpaceComap
    (I := 𝓘(ℂ, Fin 3 → ℂ)) (n := r) quotientQHomeomorphProj3.isLocalHomeomorph

scoped instance instIsManifoldRealQuotientQ (r : ℕ∞ω) :
    IsManifold 𝓘(ℝ, Fin 3 → ℂ) r (Sp2C ⧸ Q) :=
  (instIsManifoldQuotientQ r).restrictScalars ℝ

/-- Canonical `C^r` (and holomorphic for `r = ω`) diffeomorphism
`Sp2C ⧸ Q ≃ₘ^r ℙ ℂ (Fin 4 → ℂ)`. -/
noncomputable def quotientQDiffeomorphProj3 (r : ℕ∞ω) :
    (Sp2C ⧸ Q) ≃ₘ^r⟮𝓘(ℂ, Fin 3 → ℂ), 𝓘(ℂ, Fin 3 → ℂ)⟯ ℙ ℂ (Fin 4 → ℂ) where
  toEquiv := quotientQHomeomorphProj3.toEquiv
  contMDiff_toFun := by
    rw [instChartedSpaceQuotientQ]
    exact IsLocalHomeomorph.contMDiff_chartedSpaceComap
      (I := 𝓘(ℂ, Fin 3 → ℂ)) (n := r) quotientQHomeomorphProj3.isLocalHomeomorph
  contMDiff_invFun := by
    rw [instChartedSpaceQuotientQ]
    exact (IsLocalHomeomorph.contMDiff_chartedSpaceComap_iff
      (I := 𝓘(ℂ, Fin 3 → ℂ)) (I' := 𝓘(ℂ, Fin 3 → ℂ)) (n := r)
      quotientQHomeomorphProj3.isLocalHomeomorph).mpr
      ⟨quotientQHomeomorphProj3.symm.continuous,
        contMDiff_id.congr fun p ↦ quotientQHomeomorphProj3.apply_symm_apply p⟩

@[simp]
theorem coe_quotientQDiffeomorphProj3 (r : ℕ∞ω) :
    ⇑(quotientQDiffeomorphProj3 r) = quotientQHomeomorphProj3 := by
  ext y; rw [quotientQDiffeomorphProj3]; rfl

@[simp]
theorem coe_quotientQDiffeomorphProj3_symm (r : ℕ∞ω) :
    ⇑(quotientQDiffeomorphProj3 r).symm = quotientQHomeomorphProj3.symm := by
  ext p; rw [quotientQDiffeomorphProj3]; rfl

theorem contMDiff_leftMul_quotientQ (g : Sp2C) (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) r (fun y : Sp2C ⧸ Q ↦ g • y) := by
  let hd := ((quotientQDiffeomorphProj3 r).trans
    (Projectivization.mapDiffeomorph (sp2CLinearEquiv4 g) r)).trans
    (quotientQDiffeomorphProj3 r).symm
  refine hd.contMDiff.congr fun y ↦ ?_
  dsimp only [hd]
  simp only [Diffeomorph.coe_trans, Function.comp_apply, coe_quotientQDiffeomorphProj3,
    Projectivization.coe_mapDiffeomorph]
  rw [← quotientQHomeomorphProj3_smul, coe_quotientQDiffeomorphProj3_symm,
    Homeomorph.symm_apply_apply]

theorem mdifferentiable_leftMul_quotientQ (g : Sp2C) :
    MDifferentiable 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) (fun y : Sp2C ⧸ Q ↦ g • y) :=
  (contMDiff_leftMul_quotientQ g ω).mdifferentiable (by simp)

/-- Left multiplication by `g : Sp2C` as a `C^r` (and holomorphic for `r = ω`) diffeomorphism
of `Sp2C ⧸ Q`. -/
noncomputable def leftMulQuotientQDiffeomorph (g : Sp2C) (r : ℕ∞ω) :
    (Sp2C ⧸ Q) ≃ₘ^r⟮𝓘(ℂ, Fin 3 → ℂ), 𝓘(ℂ, Fin 3 → ℂ)⟯ (Sp2C ⧸ Q) where
  toFun y := g • y
  invFun y := g⁻¹ • y
  left_inv y := inv_smul_smul g y
  right_inv y := smul_inv_smul g y
  contMDiff_toFun := contMDiff_leftMul_quotientQ g r
  contMDiff_invFun := contMDiff_leftMul_quotientQ g⁻¹ r

@[simp]
theorem leftMulQuotientQDiffeomorph_apply (g : Sp2C) (r : ℕ∞ω) (y : Sp2C ⧸ Q) :
    leftMulQuotientQDiffeomorph g r y = g • y := by
  rw [leftMulQuotientQDiffeomorph]; rfl

scoped instance pathConnectedSpace_quotientB : PathConnectedSpace (Sp2C ⧸ B) :=
  QuotientGroup.mk_surjective.pathConnectedSpace QuotientGroup.continuous_mk

scoped instance connectedSpace_quotientB : ConnectedSpace (Sp2C ⧸ B) :=
  inferInstance

scoped instance pathConnectedSpace_quotientQ : PathConnectedSpace (Sp2C ⧸ Q) :=
  quotientQHomeomorphProj3.symm.pathConnectedSpace

scoped instance connectedSpace_quotientQ : ConnectedSpace (Sp2C ⧸ Q) :=
  inferInstance

/-! ### Part 3: The natural projection `Pr : Sp2C ⧸ B → Sp2C ⧸ Q` as a holomorphic submersion -/

/-- The natural `Sp(2, ℂ)`-equivariant projection `Sp2C ⧸ B → Sp2C ⧸ Q` induced by `B ≤ Q`. -/
def Pr : Sp2C ⧸ B → Sp2C ⧸ Q :=
  Subgroup.quotientMapOfLE B_le_Q

@[simp]
theorem Pr_mk (g : Sp2C) : Pr (g : Sp2C ⧸ B) = (g : Sp2C ⧸ Q) := by
  rw [Pr, Subgroup.quotientMapOfLE_apply_mk]

theorem Pr_originX : Pr originX = originQ := by
  rw [originX_eq_mk_one, originQ_eq_mk_one]
  exact Pr_mk 1

theorem Pr_surjective : Surjective Pr := fun y ↦
  Quotient.inductionOn' y fun g ↦ ⟨(g : Sp2C ⧸ B), Pr_mk g⟩

theorem Pr_equivariant (g : Sp2C) (x : Sp2C ⧸ B) :
    Pr (g • x) = g • Pr x := by
  refine Quotient.inductionOn' x fun h ↦ ?_
  change Pr ((g * h : Sp2C) : Sp2C ⧸ B) = g • Pr (h : Sp2C ⧸ B)
  rw [Pr_mk, Pr_mk]; rfl

private def prCellCoord (v : Fin 4 → ℂ) : Fin 3 → ℂ :=
  ![v 1 - v 0 * v 2, v 2, -v 0]

private lemma contDiff_prCellCoord (r : ℕ∞ω) : ContDiff ℂ r prCellCoord := by
  rw [contDiff_pi]
  have hv (k : Fin 4) : ContDiff ℂ r (fun v : Fin 4 → ℂ ↦ v k) :=
    contDiff_apply ℂ (fun _ : Fin 4 ↦ ℂ) k
  intro i
  fin_cases i
  · exact (hv 1).sub ((hv 0).mul (hv 2))
  · exact hv 2
  · exact (hv 0).neg

private lemma col3Vec_nBVec (v : Fin 4 → ℂ) :
    col3Vec (nBVec v) = Fin.insertNth (α := fun _ ↦ ℂ) 2 1 (prCellCoord v) := by
  ext k
  rw [col3Vec_apply, nBVec_apply, coe_nB_blocks]
  fin_cases k
  · simp [finSumEquiv4, prCellCoord]
  · simp [finSumEquiv4]; rfl
  · simp [finSumEquiv4]
  · simp [finSumEquiv4]; rfl

theorem contMDiff_Pr (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) r Pr := by
  have hOn1 : ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) r Pr (cellSetB 1) := by
    have hchart : ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) r (bruhatChartB 1) (cellSetB 1) := by
      simpa using contMDiffOn_of_mem_maximalAtlas (bruhatChartB_mem_maximalAtlas 1 r)
    have hpoly : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) r prCellCoord :=
      (contDiff_prCellCoord r).contMDiff
    have haff : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) r
        (Projectivization.affineChart (K := ℂ) (2 : Fin 4)).symm :=
      Projectivization.contMDiff_affineChart_symm (2 : Fin 4) r
    have hcomp : ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) r
        ((quotientQDiffeomorphProj3 r).symm ∘
          (Projectivization.affineChart (K := ℂ) (2 : Fin 4)).symm ∘
          prCellCoord ∘ bruhatChartB 1) (cellSetB 1) :=
      ((quotientQDiffeomorphProj3 r).symm.contMDiff.comp
        (haff.comp hpoly)).comp_contMDiffOn hchart
    refine hcomp.congr fun x hx ↦ ?_
    have hx_eq : (bruhatChartB 1).symm (bruhatChartB 1 x) = x :=
      (bruhatChartB 1).left_inv (by rwa [bruhatChartB_source])
    set v := bruhatChartB 1 x
    conv_lhs => rw [← hx_eq]
    simp only [Function.comp_apply, bruhatChartB_symm_apply, one_mul, Pr_mk,
      coe_quotientQDiffeomorphProj3_symm, Projectivization.affineChart_symm_apply]
    apply quotientQHomeomorphProj3.injective
    rw [Homeomorph.apply_symm_apply, quotientQHomeomorphProj3_mk]
    congr 1
    exact col3Vec_nBVec v
  have hAt1 : ContMDiffAt 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) r Pr originX :=
    hOn1.contMDiffAt ((isOpen_cellSetB 1).mem_nhds (by
      rw [originX_eq_mk_one]; exact mem_cellSetB_self 1))
  intro x
  let g₀ := Quotient.out x
  have hshift : (leftMulQuotientBDiffeomorph g₀⁻¹ r) x = originX := by
    rw [leftMulQuotientBDiffeomorph_apply, originX_eq_mk_one, ← QuotientGroup.out_eq' x]
    change ((g₀⁻¹ * g₀ : Sp2C) : Sp2C ⧸ B) = ((1 : Sp2C) : Sp2C ⧸ B)
    rw [inv_mul_cancel]
  have hAt_shift : ContMDiffAt 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) r Pr
      ((leftMulQuotientBDiffeomorph g₀⁻¹ r) x) := by rwa [hshift]
  have hcomp : ContMDiffAt 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) r
      (leftMulQuotientQDiffeomorph g₀ r ∘ Pr ∘ leftMulQuotientBDiffeomorph g₀⁻¹ r) x :=
    (leftMulQuotientQDiffeomorph g₀ r).contMDiffAt.comp x
      (hAt_shift.comp x (leftMulQuotientBDiffeomorph g₀⁻¹ r).contMDiffAt)
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [Function.comp_apply, Pr_equivariant, smul_inv_smul]

theorem mdifferentiable_Pr :
    MDifferentiable 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) Pr :=
  (contMDiff_Pr ω).mdifferentiable (by simp)

private def prSecCoord (w : Fin 3 → ℂ) : Fin 4 → ℂ :=
  ![-w 2, w 0 - w 1 * w 2, w 1, 0]

private lemma contDiff_prSecCoord (r : ℕ∞ω) : ContDiff ℂ r prSecCoord := by
  rw [contDiff_pi]
  have hw (k : Fin 3) : ContDiff ℂ r (fun w : Fin 3 → ℂ ↦ w k) :=
    contDiff_apply ℂ (fun _ : Fin 3 ↦ ℂ) k
  intro i
  fin_cases i
  · exact (hw 2).neg
  · exact (hw 0).sub ((hw 1).mul (hw 2))
  · exact hw 1
  · exact contDiff_const

private lemma prCellCoord_prSecCoord (w : Fin 3 → ℂ) :
    prCellCoord (prSecCoord w) = w := by
  ext i
  fin_cases i
  · simp [prCellCoord, prSecCoord]; ring
  · simp [prCellCoord, prSecCoord]
  · simp [prCellCoord, prSecCoord]

private lemma prSecCoord_zero : prSecCoord 0 = 0 := by
  ext i; fin_cases i <;> simp [prSecCoord]

private noncomputable def localSecOrigin (y : Sp2C ⧸ Q) : Sp2C ⧸ B :=
  (bruhatChartB 1).symm
    (prSecCoord (Projectivization.affineChart (2 : Fin 4) (quotientQHomeomorphProj3 y)))

private lemma surjective_mfderiv_Pr (x : Sp2C ⧸ B) :
    Surjective (mfderiv 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) Pr x) := by
  let g₀ := Quotient.out x
  let U₀ : Set (Sp2C ⧸ Q) := quotientQHomeomorphProj3 ⁻¹' Projectivization.affineOpen (2 : Fin 4)
  have hU₀_open : IsOpen U₀ :=
    (Projectivization.isOpen_affineOpen (2 : Fin 4)).preimage quotientQHomeomorphProj3.continuous
  have hmk_originQ : quotientQHomeomorphProj3 originQ =
      Projectivization.mk ℂ (Pi.single (2 : Fin 4) 1) (by simp) := by
    rw [originQ_eq_mk_one, quotientQHomeomorphProj3_mk]
    congr 1; exact col3Vec_one
  have horiginQ_mem : originQ ∈ U₀ := by
    change quotientQHomeomorphProj3 originQ ∈ Projectivization.affineOpen (2 : Fin 4)
    rw [hmk_originQ, Projectivization.mk_single_mem_affineOpen_iff]
  have hsec₀_mdiff : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω localSecOrigin originQ := by
    have hsymm : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω (bruhatChartB 1).symm := by
      rw [← contMDiffOn_univ]
      simpa using contMDiffOn_symm_of_mem_maximalAtlas (bruhatChartB_mem_maximalAtlas 1 ω)
    have hpoly : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω prSecCoord :=
      (contDiff_prSecCoord ω).contMDiff
    have haff := Projectivization.contMDiffOn_affineChart (𝕜 := ℂ) (2 : Fin 4) ω
    have hhomeo : ContMDiffOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω
        quotientQHomeomorphProj3 U₀ := by
      rw [← coe_quotientQDiffeomorphProj3 ω]
      exact (quotientQDiffeomorphProj3 ω).contMDiff.contMDiffOn
    have hOn : ContMDiffOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω localSecOrigin U₀ :=
      (hsymm.comp hpoly).comp_contMDiffOn (haff.comp hhomeo fun _ hy ↦ hy)
    exact hOn.contMDiffAt (hU₀_open.mem_nhds horiginQ_mem)
  have hsec₀_origin : localSecOrigin originQ = originX := by
    rw [localSecOrigin, hmk_originQ, Projectivization.affineChart_mk_single, prSecCoord_zero,
      bruhatChartB_symm_apply, nBVec_zero, mul_one, originX_eq_mk_one]
  have hsec₀_rightInv : ∀ y ∈ U₀, Pr (localSecOrigin y) = y := by
    intro y hy
    have hy' : quotientQHomeomorphProj3 y ∈ (Projectivization.affineChart (2 : Fin 4)).source := by
      rw [Projectivization.affineChart_source]; exact hy
    let w := Projectivization.affineChart (2 : Fin 4) (quotientQHomeomorphProj3 y)
    have hp_eq : (Projectivization.affineChart (2 : Fin 4)).symm w =
        quotientQHomeomorphProj3 y :=
      (Projectivization.affineChart (2 : Fin 4)).left_inv hy'
    apply quotientQHomeomorphProj3.injective
    rw [localSecOrigin, bruhatChartB_symm_apply, one_mul, Pr_mk, quotientQHomeomorphProj3_mk]
    have hmk_eq : Projectivization.mk ℂ (col3Vec (nBVec (prSecCoord w)))
        (col3Vec_ne_zero _) = (Projectivization.affineChart (2 : Fin 4)).symm w := by
      rw [Projectivization.affineChart_symm_apply]
      congr 1
      rw [col3Vec_nBVec, prCellCoord_prSecCoord]
    rw [hmk_eq, hp_eq]
  let s : Sp2C ⧸ Q → Sp2C ⧸ B := fun y ↦ g₀ • localSecOrigin (g₀⁻¹ • y)
  have hx_eq : g₀ • originX = x := by
    rw [smul_originX]; exact QuotientGroup.out_eq' x
  have hPrx : g₀⁻¹ • Pr x = originQ := by
    rw [← hx_eq, Pr_equivariant, inv_smul_smul, Pr_originX]
  have hs_apply : s (Pr x) = x := by
    dsimp [s]; rw [hPrx, hsec₀_origin, hx_eq]
  have hs_mdiff : MDifferentiableAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) s (Pr x) := by
    have hsec_shift : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω localSecOrigin
        (leftMulQuotientQDiffeomorph g₀⁻¹ ω (Pr x)) := by
      rw [leftMulQuotientQDiffeomorph_apply, hPrx]; exact hsec₀_mdiff
    have hcont : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω
        (leftMulQuotientBDiffeomorph g₀ ω ∘ localSecOrigin ∘ leftMulQuotientQDiffeomorph g₀⁻¹ ω)
        (Pr x) :=
      (leftMulQuotientBDiffeomorph g₀ ω).contMDiffAt.comp (Pr x)
        (hsec_shift.comp (Pr x) (leftMulQuotientQDiffeomorph g₀⁻¹ ω).contMDiffAt)
    exact hcont.mdifferentiableAt (by simp)
  have h_ev : (Pr ∘ s) =ᶠ[𝓝 (Pr x)] id := by
    let U : Set (Sp2C ⧸ Q) := (fun y : Sp2C ⧸ Q ↦ g₀⁻¹ • y) ⁻¹' U₀
    have hU_open : IsOpen U := hU₀_open.preimage (continuous_const_smul g₀⁻¹)
    have hPrx_mem : Pr x ∈ U := by
      change g₀⁻¹ • Pr x ∈ U₀; rw [hPrx]; exact horiginQ_mem
    filter_upwards [hU_open.mem_nhds hPrx_mem] with y hy
    simp only [Function.comp_apply, id_eq, s, Pr_equivariant, hsec₀_rightInv (g₀⁻¹ • y) hy,
      smul_inv_smul]
  intro v
  refine ⟨mfderiv 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) s (Pr x) v, ?_⟩
  have hcomp := mfderiv_comp_apply_of_eq (I := 𝓘(ℂ, Fin 3 → ℂ)) (I' := 𝓘(ℂ, Fin 4 → ℂ))
    (I'' := 𝓘(ℂ, Fin 3 → ℂ)) (f := s) (g := Pr) (x := Pr x) (y := x)
    (mdifferentiable_Pr x) hs_mdiff hs_apply v
  have hev_v := DFunLike.congr_fun
    (h_ev.mfderiv_eq (I := 𝓘(ℂ, Fin 3 → ℂ)) (I' := 𝓘(ℂ, Fin 3 → ℂ))) v
  rw [mfderiv_id, ContinuousLinearMap.comp_id] at hev_v
  have hpt : id (Pr x) = (Pr ∘ s) (Pr x) := by simp [hs_apply]
  exact eq_of_heq ((heq_of_eq hcomp.symm).trans
    ((heq_of_eq hev_v).trans (TauCeti.heq_tangentSpaceCast hpt v)))

theorem isSubmersion_Pr :
    Manifold.IsSubmersion 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω Pr :=
  (mdifferentiable_Pr.isSubmersionOfComplement_of_surjective_mfderiv le_top
    surjective_mfderiv_Pr).isSubmersion

/-- Fiber characterization over `originQ`: `Pr ⁻¹' {originQ}` is the image of `Q` in `Sp2C ⧸ B`. -/
theorem preimage_Pr_originQ :
    Pr ⁻¹' {originQ} = (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) '' (Q : Set Sp2C) := by
  ext x
  constructor
  · refine Quotient.inductionOn' x fun g hg ↦ ?_
    rw [mem_preimage, mem_singleton_iff, Pr_mk, originQ_eq_mk_one, QuotientGroup.eq,
      mul_one, Subgroup.inv_mem_iff] at hg
    exact ⟨g, hg, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    rw [mem_preimage, mem_singleton_iff, Pr_mk, originQ_eq_mk_one, QuotientGroup.eq,
      mul_one, Subgroup.inv_mem_iff]
    exact hq

end Papers.arxiv_2208_02158
