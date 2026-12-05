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

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Papers.arxiv_2208_02158.Algebra
public import Papers.arxiv_2208_02158.RealForm
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.Symplectic.Basic
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Complex and Real Lie Group Structures via Left-Translated Cayley Charts

This module constructs the complex Lie group structures on $G_\mathbb{C} = Sp(2, \mathbb{C})$
(complex dimension $10$), the parabolic subgroup $Q \subset Sp(2, \mathbb{C})$ (complex dimension
$7$), and the Borel subgroup $B \subset Sp(2, \mathbb{C})$ (complex dimension $6$), together with
the real Lie group structure on $G = Sp(1, 1) \subset Sp(2, \mathbb{C})$ (real dimension $10$) and
the underlying real Lie group structure on $Sp(2, \mathbb{C})$, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2208.02158».cayleyMat`, `Papers.«arxiv-2208.02158».cayleyInv`: the matrix Cayley
  transform $M \mapsto (1 + M)(1 - M)^{-1}$ and its inverse $U \mapsto (1 + U)^{-1}(U - 1)$.
- `Papers.«arxiv-2208.02158».sp2CEquiv`, `Papers.«arxiv-2208.02158».qAlgEquiv`,
  `Papers.«arxiv-2208.02158».bAlgEquiv`, `Papers.«arxiv-2208.02158».gRealEquiv`: explicit linear
  parameterizations and `Module.finrank` formulas (`10`, `7`, `6`, `10`).
- `Papers.«arxiv-2208.02158».instLieGroupSp2C`, `Papers.«arxiv-2208.02158».instLieGroupRealSp2C`,
  `Papers.«arxiv-2208.02158».instLieGroupQ`, `Papers.«arxiv-2208.02158».instLieGroupB`,
  `Papers.«arxiv-2208.02158».instLieGroupG`: scoped complex and real Lie group instances.
- `Papers.«arxiv-2208.02158».contMDiff_sp2C_entry`, `Papers.«arxiv-2208.02158».contMDiff_Q_incl`,
  `Papers.«arxiv-2208.02158».contMDiff_B_incl`, `Papers.«arxiv-2208.02158».contMDiff_G_incl`,
  `Papers.«arxiv-2208.02158».cayleySp2CFun`, `Papers.«arxiv-2208.02158».cayleyGFun`: smooth matrix
  entries, subgroup inclusions, and identity-chart Cayley parameterizations.

## Source correspondence

- `arXiv:2208.02158v1`, Section 1 and Example 1.
-/

public section

namespace Papers.arxiv_2208_02158

open Matrix Set
open scoped ContDiff Manifold Topology

/-- Topological group structure on `Sp(2, ℂ)` with its matrix subspace topology. -/
scoped instance instIsTopologicalGroupSp2C : IsTopologicalGroup Sp2C where
  continuous_inv := continuous_induced_rng.mpr <| by
    change Continuous (fun g : Sp2C ↦ ((g⁻¹ : Sp2C) : Mat4))
    simp_rw [SymplecticGroup.coe_inv]
    exact (continuous_const.mul continuous_subtype_val.matrix_transpose).mul continuous_const

/-! ### Entrywise matrix smoothness and continuity helpers on `Mat4` -/

section MatrixCalculus

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma contDiffOn_finset_prod {ι : Type*} (t : Finset ι) {f : ι → E → ℂ} {s : Set E}
    {r : ℕ∞ω} (hf : ∀ i ∈ t, ContDiffOn 𝕜 r (f i) s) :
    ContDiffOn 𝕜 r (fun x ↦ ∏ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using contDiffOn_const (c := (1 : ℂ))
  | @insert a t ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffOn_mat_const (C : Mat4) {s : Set E} {r : ℕ∞ω} :
    ∀ i j, ContDiffOn 𝕜 r (fun _ : E ↦ C i j) s := fun i j ↦ contDiffOn_const (c := C i j)
private lemma contDiffOn_mat_add {f g : E → Mat4} {s : Set E} {r : ℕ∞ω}
    (hf : ∀ i j, ContDiffOn 𝕜 r (fun x ↦ f x i j) s)
    (hg : ∀ i j, ContDiffOn 𝕜 r (fun x ↦ g x i j) s) :
    ∀ i j, ContDiffOn 𝕜 r (fun x ↦ (f x + g x) i j) s := fun i j ↦ (hf i j).add (hg i j)
private lemma contDiffOn_mat_sub {f g : E → Mat4} {s : Set E} {r : ℕ∞ω}
    (hf : ∀ i j, ContDiffOn 𝕜 r (fun x ↦ f x i j) s)
    (hg : ∀ i j, ContDiffOn 𝕜 r (fun x ↦ g x i j) s) :
    ∀ i j, ContDiffOn 𝕜 r (fun x ↦ (f x - g x) i j) s := fun i j ↦ (hf i j).sub (hg i j)
private lemma contDiffOn_mat_mul {f g : E → Mat4} {s : Set E} {r : ℕ∞ω}
    (hf : ∀ i j, ContDiffOn 𝕜 r (fun x ↦ f x i j) s)
    (hg : ∀ i j, ContDiffOn 𝕜 r (fun x ↦ g x i j) s) :
    ∀ i j, ContDiffOn 𝕜 r (fun x ↦ (f x * g x) i j) s := fun i j ↦ by
  simp_rw [Matrix.mul_apply]; exact ContDiffOn.sum fun k _ ↦ (hf i k).mul (hg k j)
private lemma contDiffOn_mat_transpose {f : E → Mat4} {s : Set E} {r : ℕ∞ω}
    (hf : ∀ i j, ContDiffOn 𝕜 r (fun x ↦ f x i j) s) :
    ∀ i j, ContDiffOn 𝕜 r (fun x ↦ (f x)ᵀ i j) s := fun i j ↦ hf j i
private lemma contDiffOn_mat_det {f : E → Mat4} {s : Set E} {r : ℕ∞ω}
    (hf : ∀ i j, ContDiffOn 𝕜 r (fun x ↦ f x i j) s) :
    ContDiffOn 𝕜 r (fun x ↦ (f x).det) s := by
  simp_rw [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul
    (contDiffOn_finset_prod Finset.univ fun i _ ↦ hf (σ i) i)
private lemma contDiffOn_mat_adjugate {f : E → Mat4} {s : Set E} {r : ℕ∞ω}
    (hf : ∀ i j, ContDiffOn 𝕜 r (fun x ↦ f x i j) s) :
    ∀ i j, ContDiffOn 𝕜 r (fun x ↦ (f x).adjugate i j) s := fun i j ↦ by
  simp_rw [Matrix.adjugate_apply]; refine contDiffOn_mat_det fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha; simp only [Matrix.updateRow_self]; exact contDiffOn_const
  · simp only [Matrix.updateRow_ne ha]; exact hf a b
private lemma contDiffOn_mat_inv {f : E → Mat4} {s : Set E} {r : ℕ∞ω}
    (hf : ∀ i j, ContDiffOn 𝕜 r (fun x ↦ f x i j) s) (hdet : ∀ x ∈ s, (f x).det ≠ 0) :
    ∀ i j, ContDiffOn 𝕜 r (fun x ↦ (f x)⁻¹ i j) s := fun i j ↦ by
  have heq : (fun x ↦ (f x)⁻¹ i j) = fun x ↦ ((f x).det)⁻¹ * (f x).adjugate i j := by
    funext x; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]; exact ((contDiffOn_mat_det hf).inv hdet).mul (contDiffOn_mat_adjugate hf i j)
private lemma continuous_mat_det : Continuous (Matrix.det : Mat4 → ℂ) := continuous_id.matrix_det
private lemma continuousOn_mat_inv {X : Type*} [TopologicalSpace X] {f : X → Mat4} {s : Set X}
    (hf : ContinuousOn f s) (hdet : ∀ x ∈ s, (f x).det ≠ 0) :
    ContinuousOn (fun x ↦ (f x)⁻¹) s := fun x hx ↦ by
  have hinv : ContinuousAt Ring.inverse (f x).det := by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hdet x hx)
  exact (continuousAt_matrix_inv (f x) hinv).comp_continuousWithinAt (hf x hx)
end MatrixCalculus

/-! ### The matrix Cayley transform and subgroup preservation -/

/-- The Cayley transform $M \mapsto (1 + M)(1 - M)^{-1}$ on $4 \times 4$ complex matrices. -/
noncomputable def cayleyMat (M : Mat4) : Mat4 := (1 + M) * (1 - M)⁻¹

/-- Explicit definition of `cayleyMat`. -/
theorem cayleyMat_def (M : Mat4) : cayleyMat M = (1 + M) * (1 - M)⁻¹ := by rw [cayleyMat]
/-- The inverse Cayley transform $U \mapsto (1 + U)^{-1}(U - 1)$ on $4 \times 4$ matrices. -/
noncomputable def cayleyInv (U : Mat4) : Mat4 := (1 + U)⁻¹ * (U - 1)
/-- Explicit definition of `cayleyInv`. -/
theorem cayleyInv_def (U : Mat4) : cayleyInv U = (1 + U)⁻¹ * (U - 1) := by rw [cayleyInv]
@[simp] theorem cayleyMat_zero : cayleyMat 0 = 1 := by
  rw [cayleyMat, add_zero, sub_zero, one_mul]
  exact Matrix.mul_nonsing_inv (1 : Mat4) (by simp) |>.symm.trans (one_mul _) |>.symm
@[simp] theorem cayleyInv_one : cayleyInv 1 = 0 := by rw [cayleyInv, sub_self, mul_zero]
/-- `(1 + 1 : Mat4)` has nonzero determinant (`16 ≠ 0`). -/
theorem det_one_add_one : (1 + (1 : Mat4)).det ≠ 0 := by
  rw [(two_smul ℂ (1 : Mat4)).symm, Matrix.det_smul, Fintype.card_sum, Fintype.card_fin,
    Matrix.det_one]
  norm_num
/-- Entrywise smoothness of `cayleyMat` over `ℂ` or `ℝ` wherever `det(1 - M) ≠ 0`. -/
theorem contDiffOn_cayleyMat_entry {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : E → Mat4} {s : Set E} {r : ℕ∞ω}
    (hf : ∀ i j, ContDiffOn 𝕜 r (fun x ↦ f x i j) s) (hdet : ∀ x ∈ s, (1 - f x).det ≠ 0) :
    ∀ i j, ContDiffOn 𝕜 r (fun x ↦ cayleyMat (f x) i j) s := by
  simp_rw [cayleyMat_def]
  exact contDiffOn_mat_mul (contDiffOn_mat_add (contDiffOn_mat_const 1) hf)
    (contDiffOn_mat_inv (contDiffOn_mat_sub (contDiffOn_mat_const 1) hf) hdet)
/-- Entrywise smoothness of `cayleyInv` over `ℂ` or `ℝ` wherever `det(1 + U) ≠ 0`. -/
theorem contDiffOn_cayleyInv_entry {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : E → Mat4} {s : Set E} {r : ℕ∞ω}
    (hf : ∀ i j, ContDiffOn 𝕜 r (fun x ↦ f x i j) s) (hdet : ∀ x ∈ s, (1 + f x).det ≠ 0) :
    ∀ i j, ContDiffOn 𝕜 r (fun x ↦ cayleyInv (f x) i j) s := by
  simp_rw [cayleyInv_def]
  exact contDiffOn_mat_mul
    (contDiffOn_mat_inv (contDiffOn_mat_add (contDiffOn_mat_const 1) hf) hdet)
    (contDiffOn_mat_sub hf (contDiffOn_mat_const 1))
/-- Algebraic identity `1 + cayleyMat M = 2 • (1 - M)⁻¹` when `det(1 - M) ≠ 0`. -/
theorem one_add_cayleyMat {M : Mat4} (h : (1 - M).det ≠ 0) :
    1 + cayleyMat M = (2 : ℂ) • (1 - M)⁻¹ := by
  have h2 : (1 - M) + (1 + M) = (2 : ℂ) • (1 : Mat4) := by rw [two_smul]; abel
  calc 1 + cayleyMat M
      = (1 - M) * (1 - M)⁻¹ + (1 + M) * (1 - M)⁻¹ := by
        rw [cayleyMat_def, Matrix.mul_nonsing_inv _ h.isUnit]
    _ = (2 : ℂ) • (1 - M)⁻¹ := by rw [← add_mul, h2, Matrix.smul_mul, one_mul]
/-- If `det(1 - M) ≠ 0`, then `det(1 + cayleyMat M) ≠ 0`. -/
theorem det_one_add_cayleyMat_ne_zero {M : Mat4} (h : (1 - M).det ≠ 0) :
    (1 + cayleyMat M).det ≠ 0 := by
  rw [one_add_cayleyMat h, Matrix.det_smul, Fintype.card_sum, Fintype.card_fin]
  refine mul_ne_zero (by norm_num) fun hz ↦ (one_ne_zero (α := ℂ)) ?_
  have hmul := (Matrix.det_nonsing_inv_mul_det (1 - M) h.isUnit).symm
  rwa [hz, zero_mul] at hmul
/-- First-order difference identity `cayleyMat M - 1 = 2 • (M * (1 - M)⁻¹)`. -/
theorem cayleyMat_sub_one {M : Mat4} (h : (1 - M).det ≠ 0) :
    cayleyMat M - 1 = (2 : ℂ) • (M * (1 - M)⁻¹) := by
  have h2 : (1 + M) - (1 - M) = (2 : ℂ) • M := by rw [two_smul]; abel
  calc cayleyMat M - 1
      = (1 + M) * (1 - M)⁻¹ - (1 - M) * (1 - M)⁻¹ := by
        rw [cayleyMat_def, Matrix.mul_nonsing_inv _ h.isUnit]
    _ = (2 : ℂ) • (M * (1 - M)⁻¹) := by rw [← sub_mul, h2, Matrix.smul_mul]

/-- Exact second-order algebraic identity `cayleyMat M = 1 + 2 • M + 2 • ((M * M) * (1 - M)⁻¹)`
when `det(1 - M) ≠ 0`. -/
theorem cayleyMat_second_order {M : Mat4} (h : (1 - M).det ≠ 0) :
    cayleyMat M = 1 + (2 : ℂ) • M + (2 : ℂ) • ((M * M) * (1 - M)⁻¹) := by
  have hsub := eq_add_of_sub_eq' (cayleyMat_sub_one h)
  have hm : M * (1 - M)⁻¹ = M + (M * M) * (1 - M)⁻¹ := by
    calc M * (1 - M)⁻¹
        = (M * (1 - M) + M * M) * (1 - M)⁻¹ := by congr 1; noncomm_ring
      _ = M * ((1 - M) * (1 - M)⁻¹) + (M * M) * (1 - M)⁻¹ := by rw [add_mul, Matrix.mul_assoc]
      _ = M + (M * M) * (1 - M)⁻¹ := by rw [Matrix.mul_nonsing_inv _ h.isUnit, mul_one]
  rw [hsub, hm, smul_add]; abel

/-- One-parameter complex derivative `(d/dt)|_{t=0} (cayleyMat (t • M) i j) = 2 * M i j`. -/
theorem hasDerivAt_cayleyMat_entry_zero (M : Mat4) (i j : Fin 2 ⊕ Fin 2) :
    HasDerivAt (fun t : ℂ ↦ cayleyMat (t • M) i j) (2 * M i j) 0 := by
  let U : Set ℂ := {t : ℂ | (1 - t • M).det ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage
    (continuous_mat_det.comp (continuous_const.sub (continuous_id.smul continuous_const)))
  have h0U : (0 : ℂ) ∈ U := by change (1 - (0 : ℂ) • M).det ≠ 0; simp
  let rem : ℂ → ℂ := fun t ↦ 2 * ((M * M) * (1 - t • M)⁻¹) i j
  have hrem_diff : DifferentiableAt ℂ rem 0 := by
    have hsm : ∀ a b, ContDiffOn ℂ ω (fun t : ℂ ↦ (t • M) a b) U := fun a b ↦ by
      simp_rw [Matrix.smul_apply, smul_eq_mul]; exact contDiffOn_id.mul contDiffOn_const
    have hinv := contDiffOn_mat_inv (contDiffOn_mat_sub (contDiffOn_mat_const 1) hsm) fun _ ht ↦ ht
    have hcont : ContDiffOn ℂ ω rem U :=
      contDiffOn_const.mul (contDiffOn_mat_mul (contDiffOn_mat_const (M * M)) hinv i j)
    exact (hcont.contDiffAt (hU_open.mem_nhds h0U)).differentiableAt (by simp)
  have h1 := (hasDerivAt_const (0 : ℂ) ((1 : Mat4) i j)).add
    (hasDerivAt_const_mul (2 * M i j) (x := (0 : ℂ)))
  have hp : HasDerivAt (fun t : ℂ ↦ t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℂ)
  have hsum : HasDerivAt (((fun _ : ℂ ↦ (1 : Mat4) i j) + fun t : ℂ ↦ (2 * M i j) * t) +
      ((fun t : ℂ ↦ t ^ 2) * rem)) (2 * M i j) 0 := by
    simpa using h1.add (hp.mul hrem_diff.hasDerivAt)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds h0U] with t ht
  rw [cayleyMat_second_order ht]
  simp only [Pi.add_apply, Pi.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, rem]
  have hsq : ((t • M) * (t • M)) * (1 - t • M)⁻¹ = (t ^ 2) • ((M * M) * (1 - t • M)⁻¹) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq, Matrix.smul_mul]
  rw [hsq, Matrix.smul_apply, smul_eq_mul]; ring

/-- Left-inverse property `cayleyInv (cayleyMat M) = M` when `det(1 - M) ≠ 0`. -/
theorem cayleyInv_cayleyMat {M : Mat4} (h : (1 - M).det ≠ 0) :
    cayleyInv (cayleyMat M) = M := by
  have hdetC := det_one_add_cayleyMat_ne_zero h
  have hmul : ((2⁻¹ : ℂ) • (1 - M)) * (1 + cayleyMat M) = 1 := by
    rw [one_add_cayleyMat h, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    exact Matrix.mul_nonsing_inv _ h.isUnit
  have hinvC : (1 + cayleyMat M)⁻¹ = (2⁻¹ : ℂ) • (1 - M) :=
    calc (1 + cayleyMat M)⁻¹
        = (((2⁻¹ : ℂ) • (1 - M)) * (1 + cayleyMat M)) * (1 + cayleyMat M)⁻¹ := by
          rw [hmul, one_mul]
      _ = (2⁻¹ : ℂ) • (1 - M) := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetC.isUnit, mul_one]
  rw [cayleyInv_def, hinvC, cayleyMat_sub_one h, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  norm_num
  have hcomm : (1 - M) * M = M * (1 - M) := by noncomm_ring
  rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h.isUnit, mul_one]

/-- Algebraic identity `1 - cayleyInv U = 2 • (1 + U)⁻¹` when `det(1 + U) ≠ 0`. -/
theorem one_sub_cayleyInv {U : Mat4} (h : (1 + U).det ≠ 0) :
    1 - cayleyInv U = (2 : ℂ) • (1 + U)⁻¹ := by
  have h2 : (1 + U) - (U - 1) = (2 : ℂ) • (1 : Mat4) := by rw [two_smul]; abel
  calc 1 - cayleyInv U
      = (1 + U)⁻¹ * (1 + U) - (1 + U)⁻¹ * (U - 1) := by
        rw [cayleyInv_def, Matrix.nonsing_inv_mul _ h.isUnit]
    _ = (2 : ℂ) • (1 + U)⁻¹ := by rw [← mul_sub, h2, Matrix.mul_smul, mul_one]

/-- If `det(1 + U) ≠ 0`, then `det(1 - cayleyInv U) ≠ 0`. -/
theorem det_one_sub_cayleyInv_ne_zero {U : Mat4} (h : (1 + U).det ≠ 0) :
    (1 - cayleyInv U).det ≠ 0 := by
  rw [one_sub_cayleyInv h, Matrix.det_smul, Fintype.card_sum, Fintype.card_fin]
  refine mul_ne_zero (by norm_num) fun hz ↦ (one_ne_zero (α := ℂ)) ?_
  have hmul := (Matrix.det_nonsing_inv_mul_det (1 + U) h.isUnit).symm
  rwa [hz, zero_mul] at hmul

/-- Right-inverse property `cayleyMat (cayleyInv U) = U` when `det(1 + U) ≠ 0`. -/
theorem cayleyMat_cayleyInv {U : Mat4} (h : (1 + U).det ≠ 0) :
    cayleyMat (cayleyInv U) = U := by
  have hdetI := det_one_sub_cayleyInv_ne_zero h
  have hmul : (1 - cayleyInv U) * ((2⁻¹ : ℂ) • (1 + U)) = 1 := by
    rw [one_sub_cayleyInv h, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    exact Matrix.nonsing_inv_mul _ h.isUnit
  have hinvI : (1 - cayleyInv U)⁻¹ = (2⁻¹ : ℂ) • (1 + U) :=
    calc (1 - cayleyInv U)⁻¹
        = (1 - cayleyInv U)⁻¹ * ((1 - cayleyInv U) * ((2⁻¹ : ℂ) • (1 + U))) := by
          rw [hmul, mul_one]
      _ = (2⁻¹ : ℂ) • (1 + U) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetI.isUnit, one_mul]
  have h2 : (1 + U) + (U - 1) = (2 : ℂ) • U := by rw [two_smul]; abel
  have hadd : 1 + cayleyInv U = (2 : ℂ) • ((1 + U)⁻¹ * U) :=
    calc 1 + cayleyInv U
        = (1 + U)⁻¹ * (1 + U) + (1 + U)⁻¹ * (U - 1) := by
          rw [cayleyInv_def, Matrix.nonsing_inv_mul _ h.isUnit]
      _ = (2 : ℂ) • ((1 + U)⁻¹ * U) := by rw [← mul_add, h2, Matrix.mul_smul]
  rw [cayleyMat_def, hadd, hinvI, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
  have hcomm : U * (1 + U) = (1 + U) * U := by noncomm_ring
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h.isUnit, one_mul]

/-- `cayleyMat (-M) * cayleyMat M = 1` when `det(1 - M) ≠ 0` and `det(1 + M) ≠ 0`. -/
theorem cayleyMat_neg_mul {M : Mat4} (h₁ : (1 - M).det ≠ 0) (h₂ : (1 + M).det ≠ 0) :
    cayleyMat (-M) * cayleyMat M = 1 := by
  rw [cayleyMat_def, cayleyMat_def, (sub_eq_add_neg 1 M).symm, sub_neg_eq_add 1 M]
  calc (1 - M) * (1 + M)⁻¹ * ((1 + M) * (1 - M)⁻¹)
      = (1 - M) * ((1 + M)⁻¹ * (1 + M)) * (1 - M)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (1 - M) * (1 - M)⁻¹ := by rw [Matrix.nonsing_inv_mul _ h₂.isUnit, mul_one]
    _ = 1 := Matrix.mul_nonsing_inv _ h₁.isUnit

/-- `cayleyMat (-M) = (cayleyMat M)⁻¹` when `det(1 - M) ≠ 0` and `det(1 + M) ≠ 0`. -/
theorem cayleyMat_neg {M : Mat4} (h₁ : (1 - M).det ≠ 0) (h₂ : (1 + M).det ≠ 0) :
    cayleyMat (-M) = (cayleyMat M)⁻¹ := by
  have hmul := cayleyMat_neg_mul h₁ h₂
  have hdetC : (cayleyMat M).det ≠ 0 := fun hz ↦ (one_ne_zero (α := ℂ)) <| by
    have hd := (congrArg Matrix.det hmul).symm
    rwa [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at hd
  calc cayleyMat (-M)
      = cayleyMat (-M) * (cayleyMat M * (cayleyMat M)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hdetC.isUnit, mul_one]
    _ = (cayleyMat M)⁻¹ := by rw [← Matrix.mul_assoc, hmul, one_mul]

/-- For every `X ∈ sp(2, ℂ)`, `det(1 + X) = det(1 - X)`. -/
theorem det_one_add_eq_det_one_sub_of_mem_sp2C {X : sp2C} :
    (1 + (X : Mat4)).det = (1 - (X : Mat4)).det := by
  have hsp := (LieAlgebra.Symplectic.mem_sp_iff_J_mul_transpose_mul_J_eq (X : Mat4)).mp X.2
  have hconj : J (Fin 2) ℂ * (1 + (X : Mat4))ᵀ * (-J (Fin 2) ℂ) = 1 - (X : Mat4) := by
    rw [Matrix.transpose_add, Matrix.transpose_one, mul_add, mul_one, add_mul, Matrix.mul_neg,
      Matrix.mul_neg, J_squared (Fin 2) ℂ, neg_neg, hsp, ← sub_eq_add_neg]
  have hd := congrArg Matrix.det hconj
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
  have hJ : (J (Fin 2) ℂ).det * (-J (Fin 2) ℂ).det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_neg, J_squared (Fin 2) ℂ, neg_neg, Matrix.det_one]
  linear_combination hd - (1 + (X : Mat4)).det * hJ

private lemma cayleyInv_eq_sub_mul_inv {U : Mat4} (h : (1 + U).det ≠ 0) :
    cayleyInv U = (U - 1) * (1 + U)⁻¹ := by
  rw [cayleyInv_def]
  have hc : (1 + U) * (U - 1) = (U - 1) * (1 + U) := by noncomm_ring
  calc (1 + U)⁻¹ * (U - 1)
      = (1 + U)⁻¹ * ((U - 1) * (1 + U) * (1 + U)⁻¹) := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h.isUnit, mul_one]
    _ = ((1 + U)⁻¹ * (1 + U)) * (U - 1) * (1 + U)⁻¹ := by rw [← hc]; simp only [Matrix.mul_assoc]
    _ = (U - 1) * (1 + U)⁻¹ := by rw [Matrix.nonsing_inv_mul _ h.isUnit, one_mul]

/-- The Cayley transform maps `{X ∈ sp(2, ℂ) | det(1 - X) ≠ 0}` into `Sp(2, ℂ)`. -/
theorem cayleyMat_mem_Sp2C {X : sp2C} (h : (1 - (X : Mat4)).det ≠ 0) :
    cayleyMat (X : Mat4) ∈ Sp2C := by
  let M : Mat4 := X
  rw [SymplecticGroup.mem_iff', cayleyMat_def]
  have hsp : Mᵀ * J (Fin 2) ℂ = -(J (Fin 2) ℂ * M) := (LieAlgebra.Symplectic.mem_sp M).mp X.2
  have h1 : (1 + M)ᵀ * J (Fin 2) ℂ * (1 + M) = (1 - M)ᵀ * J (Fin 2) ℂ * (1 - M) := by
    rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, add_mul, sub_mul,
      one_mul, hsp]
    noncomm_ring
  have hdetT : ((1 - M)ᵀ).det ≠ 0 := by rwa [Matrix.det_transpose]
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  calc ((1 - M)ᵀ)⁻¹ * (1 + M)ᵀ * J (Fin 2) ℂ * ((1 + M) * (1 - M)⁻¹)
      = ((1 - M)ᵀ)⁻¹ * ((1 - M)ᵀ * J (Fin 2) ℂ * (1 - M)) * (1 - M)⁻¹ := by
        rw [← h1]; simp only [Matrix.mul_assoc]
    _ = J (Fin 2) ℂ := by
        simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetT.isUnit, one_mul]
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h.isUnit, mul_one]

/-- The inverse Cayley transform maps `{g ∈ Sp(2, ℂ) | det(1 + g) ≠ 0}` into `sp(2, ℂ)`. -/
theorem cayleyInv_mem_sp2C {g : Sp2C} (h : (1 + (g : Mat4)).det ≠ 0) :
    cayleyInv (g : Mat4) ∈ sp2C := by
  let U : Mat4 := g
  have hU : (1 + U).det ≠ 0 := h
  rw [LieAlgebra.Symplectic.mem_sp, cayleyInv_eq_sub_mul_inv h, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv]
  have hg : Uᵀ * J (Fin 2) ℂ * U = J (Fin 2) ℂ := SymplecticGroup.mem_iff'.mp g.2
  have hmid : (U - 1)ᵀ * J (Fin 2) ℂ * (1 + U) = -((1 + U)ᵀ * J (Fin 2) ℂ * (U - 1)) := by
    apply eq_neg_of_add_eq_zero_left
    rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one]
    calc (Uᵀ - 1) * J (Fin 2) ℂ * (1 + U) + (1 + Uᵀ) * J (Fin 2) ℂ * (U - 1)
        = (Uᵀ * J (Fin 2) ℂ * U - J (Fin 2) ℂ) + (Uᵀ * J (Fin 2) ℂ * U - J (Fin 2) ℂ) := by
          noncomm_ring
      _ = 0 := by rw [hg, sub_self, add_zero]
  have hdetT : ((1 + U)ᵀ).det ≠ 0 := by rwa [Matrix.det_transpose]
  calc ((1 + U)ᵀ)⁻¹ * (U - 1)ᵀ * J (Fin 2) ℂ
      = ((1 + U)ᵀ)⁻¹ * (U - 1)ᵀ * J (Fin 2) ℂ * ((1 + U) * (1 + U)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hU.isUnit, mul_one]
    _ = ((1 + U)ᵀ)⁻¹ * ((U - 1)ᵀ * J (Fin 2) ℂ * (1 + U)) * (1 + U)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = -((((1 + U)ᵀ)⁻¹ * (1 + U)ᵀ) * J (Fin 2) ℂ * ((U - 1) * (1 + U)⁻¹)) := by
        rw [hmid]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(J (Fin 2) ℂ * ((U - 1) * (1 + U)⁻¹)) := by
        rw [Matrix.nonsing_inv_mul _ hdetT.isUnit, one_mul]

private lemma inv_mulVec_mem_of_mulVec_mem {A : Mat4} (hA : A.det ≠ 0)
    {W : Submodule ℂ (Fin 2 ⊕ Fin 2 → ℂ)} (hW : ∀ v ∈ W, A *ᵥ v ∈ W) :
    ∀ v ∈ W, A⁻¹ *ᵥ v ∈ W := by
  let f : W →ₗ[ℂ] W :=
    { toFun := fun v ↦ ⟨A *ᵥ v.1, hW v.1 v.2⟩
      map_add' := fun u v ↦ Subtype.ext (Matrix.mulVec_add A u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (Matrix.mulVec_smul A c v.1) }
  have h_inj : Function.Injective f := fun v₁ v₂ hv ↦ Subtype.ext <| by
    have h' : A⁻¹ *ᵥ (A *ᵥ v₁.1) = A⁻¹ *ᵥ (A *ᵥ v₂.1) :=
      congrArg (A⁻¹ *ᵥ ·) (congrArg Subtype.val hv)
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA.isUnit,
      Matrix.one_mulVec] using h'
  intro v hv
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective h_inj ⟨v, hv⟩
  have hu' : A *ᵥ u.1 = v := congrArg Subtype.val hu
  rw [← hu', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA.isUnit, Matrix.one_mulVec]
  exact u.2

private lemma cayleyMat_mulVec_mem {M : Mat4} (h : (1 - M).det ≠ 0)
    {W : Submodule ℂ (Fin 2 ⊕ Fin 2 → ℂ)} (hW : ∀ v ∈ W, M *ᵥ v ∈ W) :
    ∀ v ∈ W, cayleyMat M *ᵥ v ∈ W := fun v hv ↦ by
  have hinv := inv_mulVec_mem_of_mulVec_mem h fun w hw ↦ by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; exact W.sub_mem hw (hW w hw)
  rw [cayleyMat_def, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  exact W.add_mem (hinv v hv) (hW _ (hinv v hv))

private lemma cayleyInv_mulVec_mem {U : Mat4} (h : (1 + U).det ≠ 0)
    {W : Submodule ℂ (Fin 2 ⊕ Fin 2 → ℂ)} (hW : ∀ v ∈ W, U *ᵥ v ∈ W) :
    ∀ v ∈ W, cayleyInv U *ᵥ v ∈ W := fun v hv ↦ by
  have hinv := inv_mulVec_mem_of_mulVec_mem h fun w hw ↦ by
    rw [Matrix.add_mulVec, Matrix.one_mulVec]; exact W.add_mem hw (hW w hw)
  rw [cayleyInv_def, ← Matrix.mulVec_mulVec]
  exact hinv _ (by rw [Matrix.sub_mulVec, Matrix.one_mulVec]; exact W.sub_mem (hW v hv) hv)

/-- The Cayley transform maps `{X ∈ qAlg | det(1 - X) ≠ 0}` into `Q`. -/
theorem cayleyMat_mem_Q {X : sp2C} (hX : X ∈ qAlg) (h : (1 - (X : Mat4)).det ≠ 0) :
    (⟨cayleyMat (X : Mat4), cayleyMat_mem_Sp2C h⟩ : Sp2C) ∈ Q :=
  mem_Q_iff_invariant.mpr (cayleyMat_mulVec_mem h (mem_qAlg_iff_invariant.mp hX))

/-- The inverse Cayley transform maps `{g ∈ Q | det(1 + g) ≠ 0}` into `qAlg`. -/
theorem cayleyInv_mem_qAlg {g : Sp2C} (hg : g ∈ Q) (h : (1 + (g : Mat4)).det ≠ 0) :
    (⟨cayleyInv (g : Mat4), cayleyInv_mem_sp2C h⟩ : sp2C) ∈ qAlg :=
  mem_qAlg_iff_invariant.mpr (cayleyInv_mulVec_mem h (mem_Q_iff_invariant.mp hg))

/-- The Cayley transform maps `{X ∈ bAlg | det(1 - X) ≠ 0}` into `B`. -/
theorem cayleyMat_mem_B {X : sp2C} (hX : X ∈ bAlg) (h : (1 - (X : Mat4)).det ≠ 0) :
    (⟨cayleyMat (X : Mat4), cayleyMat_mem_Sp2C h⟩ : Sp2C) ∈ B := by
  obtain ⟨h₁, h₂⟩ := mem_bAlg_iff_invariant.mp hX
  exact mem_B_iff_invariant.mpr ⟨cayleyMat_mulVec_mem h h₁, cayleyMat_mulVec_mem h h₂⟩

/-- The inverse Cayley transform maps `{g ∈ B | det(1 + g) ≠ 0}` into `bAlg`. -/
theorem cayleyInv_mem_bAlg {g : Sp2C} (hg : g ∈ B) (h : (1 + (g : Mat4)).det ≠ 0) :
    (⟨cayleyInv (g : Mat4), cayleyInv_mem_sp2C h⟩ : sp2C) ∈ bAlg := by
  obtain ⟨h₁, h₂⟩ := mem_B_iff_invariant.mp hg
  exact mem_bAlg_iff_invariant.mpr ⟨cayleyInv_mulVec_mem h h₁, cayleyInv_mulVec_mem h h₂⟩

/-- The Cayley transform maps `{X ∈ sp(1, 1) | det(1 - X) ≠ 0}` into `G = Sp(1, 1)`. -/
theorem cayleyMat_mem_G {X : sp2C}
    (hX : (RestrictScalars.addEquiv ℝ ℂ sp2C).symm X ∈ gReal)
    (h : (1 - (X : Mat4)).det ≠ 0) :
    (⟨cayleyMat (X : Mat4), cayleyMat_mem_Sp2C h⟩ : Sp2C) ∈ G := by
  let M : Mat4 := X
  rw [mem_G_iff]; change (cayleyMat M)ᴴ * K11 * cayleyMat M = K11; rw [cayleyMat_def]
  have hK : Mᴴ * K11 = -(K11 * M) := eq_neg_of_add_eq_zero_left (mem_gReal_iff.mp hX)
  have h1 : (1 + M)ᴴ * K11 * (1 + M) = (1 - M)ᴴ * K11 * (1 - M) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, add_mul,
      sub_mul, one_mul, hK]
    noncomm_ring
  have hdetH : ((1 - M)ᴴ).det ≠ 0 := by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv]
  calc ((1 - M)ᴴ)⁻¹ * (1 + M)ᴴ * K11 * ((1 + M) * (1 - M)⁻¹)
      = ((1 - M)ᴴ)⁻¹ * ((1 - M)ᴴ * K11 * (1 - M)) * (1 - M)⁻¹ := by
        rw [← h1]; simp only [Matrix.mul_assoc]
    _ = K11 := by
        simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetH.isUnit, one_mul]
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h.isUnit, mul_one]

/-- The inverse Cayley transform maps `{g ∈ G | det(1 + g) ≠ 0}` into `sp(1, 1)`. -/
theorem cayleyInv_mem_gReal {g : Sp2C} (hg : g ∈ G) (h : (1 + (g : Mat4)).det ≠ 0) :
    (RestrictScalars.addEquiv ℝ ℂ sp2C).symm ⟨cayleyInv (g : Mat4), cayleyInv_mem_sp2C h⟩ ∈
      gReal := by
  let U : Mat4 := g
  have hU : (1 + U).det ≠ 0 := h
  rw [mem_gReal_iff]; change (cayleyInv U)ᴴ * K11 + K11 * cayleyInv U = 0
  have hgK : Uᴴ * K11 * U = K11 := mem_G_iff.mp hg
  have hmid : (U - 1)ᴴ * K11 * (1 + U) = -((1 + U)ᴴ * K11 * (U - 1)) := by
    apply eq_neg_of_add_eq_zero_left
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_one]
    calc (Uᴴ - 1) * K11 * (1 + U) + (1 + Uᴴ) * K11 * (U - 1)
        = (Uᴴ * K11 * U - K11) + (Uᴴ * K11 * U - K11) := by noncomm_ring
      _ = 0 := by rw [hgK, sub_self, add_zero]
  have hdetH : ((1 + U)ᴴ).det ≠ 0 := by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr h
  rw [cayleyInv_eq_sub_mul_inv h, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv]
  have heq : ((1 + U)ᴴ)⁻¹ * (U - 1)ᴴ * K11 = -(K11 * ((U - 1) * (1 + U)⁻¹)) :=
    calc ((1 + U)ᴴ)⁻¹ * (U - 1)ᴴ * K11
        = ((1 + U)ᴴ)⁻¹ * (U - 1)ᴴ * K11 * ((1 + U) * (1 + U)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hU.isUnit, mul_one]
      _ = ((1 + U)ᴴ)⁻¹ * ((U - 1)ᴴ * K11 * (1 + U)) * (1 + U)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = -((((1 + U)ᴴ)⁻¹ * (1 + U)ᴴ) * K11 * ((U - 1) * (1 + U)⁻¹)) := by
          rw [hmid]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(K11 * ((U - 1) * (1 + U)⁻¹)) := by
          rw [Matrix.nonsing_inv_mul _ hdetH.isUnit, one_mul]
  rw [heq, neg_add_cancel]

/-! ### Explicit linear parameterizations and dimensions of `sp2C`, `qAlg`, `bAlg`, `gReal` -/

private def sp2CCoords (M : Mat4) : Fin 10 → ℂ := fun
  | 0 => M (.inl 0) (.inl 0) | 1 => M (.inl 0) (.inl 1) | 2 => M (.inl 1) (.inl 0)
  | 3 => M (.inl 1) (.inl 1) | 4 => M (.inl 0) (.inr 0) | 5 => M (.inl 0) (.inr 1)
  | 6 => M (.inl 1) (.inr 1) | 7 => M (.inr 0) (.inl 0) | 8 => M (.inr 0) (.inl 1)
  | 9 => M (.inr 1) (.inl 1)

private def sp2CMat (v : Fin 10 → ℂ) : Mat4 :=
  Matrix.of fun i j ↦ match i, j with
    | .inl 0, .inl 0 => v 0  | .inl 0, .inl 1 => v 1  | .inl 1, .inl 0 => v 2
    | .inl 1, .inl 1 => v 3  | .inr 0, .inr 0 => -v 0 | .inr 1, .inr 0 => -v 1
    | .inr 0, .inr 1 => -v 2 | .inr 1, .inr 1 => -v 3 | .inl 0, .inr 0 => v 4
    | .inl 0, .inr 1 => v 5  | .inl 1, .inr 0 => v 5  | .inl 1, .inr 1 => v 6
    | .inr 0, .inl 0 => v 7  | .inr 0, .inl 1 => v 8  | .inr 1, .inl 0 => v 8
    | .inr 1, .inl 1 => v 9

private lemma sp2CMat_mem_sp2C (v : Fin 10 → ℂ) : sp2CMat v ∈ sp2C := by
  rw [Matrix.mem_symplecticLieAlgebra_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp [sp2CMat]
private lemma sp2CMat_sp2CCoords {X : sp2C} : sp2CMat (sp2CCoords X.1) = X.1 := by
  obtain ⟨h12, h21, hd⟩ := (Matrix.mem_symplecticLieAlgebra_iff X.1).mp X.2
  ext i j; rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [sp2CMat, sp2CCoords, h12 1 0, h21 1 0, hd 0 0, hd 0 1, hd 1 0, hd 1 1]

/-- Explicit complex linear isomorphism `sp(2, ℂ) ≃ₗ[ℂ] (Fin 10 → ℂ)`. -/
def sp2CEquiv : sp2C ≃ₗ[ℂ] (Fin 10 → ℂ) where
  toFun X := sp2CCoords X.1
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> rfl
  invFun v := ⟨sp2CMat v, sp2CMat_mem_sp2C v⟩
  left_inv X := Subtype.ext sp2CMat_sp2CCoords
  right_inv v := by ext k; fin_cases k <;> rfl

/-- Complex dimension `dim_ℂ sp(2, ℂ) = 10`. -/
theorem finrank_sp2C : Module.finrank ℂ sp2C = 10 := by
  rw [sp2CEquiv.finrank_eq, Module.finrank_fin_fun]

/-- Entrywise smoothness of `(sp2CEquiv.symm v : Mat4)`. -/
theorem contDiff_sp2CEquiv_symm_entry (r : ℕ∞ω) (i j : Fin 2 ⊕ Fin 2) :
    ContDiff ℂ r (fun v : Fin 10 → ℂ ↦ (sp2CEquiv.symm v : Mat4) i j) := by
  have hp (k : Fin 10) : ContDiff ℂ r (fun v : Fin 10 → ℂ ↦ v k) :=
    contDiff_apply ℂ (fun _ ↦ ℂ) k
  change ContDiff ℂ r (fun v : Fin 10 → ℂ ↦ sp2CMat v i j)
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp only [sp2CMat, Matrix.of_apply] <;> first | exact hp _ | exact (hp _).neg

/-- Continuity of `sp2CEquiv.symm : (Fin 10 → ℂ) → sp(2, ℂ)`. -/
theorem continuous_sp2CEquiv_symm : Continuous sp2CEquiv.symm :=
  continuous_induced_rng.mpr <| continuous_matrix fun i j ↦
    (contDiff_sp2CEquiv_symm_entry 0 i j).continuous
/-- Continuity of `sp2CEquiv : sp(2, ℂ) → (Fin 10 → ℂ)`. -/
theorem continuous_sp2CEquiv : Continuous sp2CEquiv :=
  continuous_pi fun k ↦ by fin_cases k <;> exact continuous_subtype_val.matrix_elem _ _

private def qAlgCoords (M : Mat4) : Fin 7 → ℂ := fun
  | 0 => M (.inl 0) (.inl 0) | 1 => M (.inl 1) (.inl 1) | 2 => M (.inl 1) (.inr 1)
  | 3 => M (.inr 1) (.inl 1) | 4 => M (.inl 1) (.inl 0) | 5 => M (.inr 0) (.inl 0)
  | 6 => M (.inr 0) (.inl 1)
private def qAlgMat (v : Fin 7 → ℂ) : Mat4 :=
  Matrix.of fun i j ↦ match i, j with
    | .inl 0, .inl 0 => v 0  | .inl 1, .inl 0 => v 4  | .inl 1, .inl 1 => v 1
    | .inl 1, .inr 1 => v 2  | .inr 0, .inl 0 => v 5  | .inr 0, .inl 1 => v 6
    | .inr 0, .inr 0 => -v 0 | .inr 0, .inr 1 => -v 4 | .inr 1, .inl 0 => v 6
    | .inr 1, .inl 1 => v 3  | .inr 1, .inr 1 => -v 1 | _, _ => 0
private lemma qAlgMat_mem_sp2C (v : Fin 7 → ℂ) : qAlgMat v ∈ sp2C := by
  rw [Matrix.mem_symplecticLieAlgebra_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp [qAlgMat]
private lemma qAlgMat_mem_qAlg (v : Fin 7 → ℂ) :
    (⟨qAlgMat v, qAlgMat_mem_sp2C v⟩ : sp2C) ∈ qAlg := by
  rw [mem_qAlg_iff]; refine ⟨?_, ?_, ?_⟩ <;> simp [qAlgMat]
private lemma qAlgMat_qAlgCoords {X : sp2C} (hX : X ∈ qAlg) :
    qAlgMat (qAlgCoords X.1) = X.1 := by
  obtain ⟨h12, h21, hd⟩ := (Matrix.mem_symplecticLieAlgebra_iff X.1).mp X.2
  obtain ⟨hx1, hx2, hx3⟩ := mem_qAlg_iff.mp hX
  ext i j; rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [qAlgMat, qAlgCoords, hx1, hx2, hx3, h12 1 0, h21 1 0, hd 0 0, hd 0 1, hd 1 0, hd 1 1]

/-- Explicit complex linear isomorphism `qAlg ≃ₗ[ℂ] (Fin 7 → ℂ)`. -/
def qAlgEquiv : qAlg ≃ₗ[ℂ] (Fin 7 → ℂ) where
  toFun X := qAlgCoords (X.1 : Mat4)
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> rfl
  invFun v := ⟨⟨qAlgMat v, qAlgMat_mem_sp2C v⟩, qAlgMat_mem_qAlg v⟩
  left_inv X := Subtype.ext (Subtype.ext (qAlgMat_qAlgCoords X.2))
  right_inv v := by ext k; fin_cases k <;> rfl

/-- Complex dimension `dim_ℂ qAlg = 7`. -/
theorem finrank_qAlg : Module.finrank ℂ qAlg = 7 := by
  rw [qAlgEquiv.finrank_eq, Module.finrank_fin_fun]

private def bAlgCoords (M : Mat4) : Fin 6 → ℂ := fun
  | 0 => M (.inl 0) (.inl 0) | 1 => M (.inl 1) (.inl 1) | 2 => M (.inl 1) (.inl 0)
  | 3 => M (.inr 0) (.inl 0) | 4 => M (.inr 0) (.inl 1) | 5 => M (.inr 1) (.inl 1)
private def bAlgMat (v : Fin 6 → ℂ) : Mat4 :=
  Matrix.of fun i j ↦ match i, j with
    | .inl 0, .inl 0 => v 0  | .inl 1, .inl 0 => v 2  | .inl 1, .inl 1 => v 1
    | .inr 0, .inl 0 => v 3  | .inr 0, .inl 1 => v 4  | .inr 0, .inr 0 => -v 0
    | .inr 0, .inr 1 => -v 2 | .inr 1, .inl 0 => v 4  | .inr 1, .inl 1 => v 5
    | .inr 1, .inr 1 => -v 1 | _, _ => 0
private lemma bAlgMat_mem_sp2C (v : Fin 6 → ℂ) : bAlgMat v ∈ sp2C := by
  rw [Matrix.mem_symplecticLieAlgebra_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp [bAlgMat]
private lemma bAlgMat_mem_bAlg (v : Fin 6 → ℂ) :
    (⟨bAlgMat v, bAlgMat_mem_sp2C v⟩ : sp2C) ∈ bAlg := by
  rw [mem_bAlg_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [bAlgMat]
private lemma bAlgMat_bAlgCoords {X : sp2C} (hX : X ∈ bAlg) :
    bAlgMat (bAlgCoords X.1) = X.1 := by
  obtain ⟨h12, h21, hd⟩ := (Matrix.mem_symplecticLieAlgebra_iff X.1).mp X.2
  obtain ⟨hx1, hx2, hx3, hx4⟩ := mem_bAlg_iff.mp hX
  ext i j; rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [bAlgMat, bAlgCoords, hx1, hx2, hx3, hx4, h12 1 0, h21 1 0, hd 0 0, hd 0 1, hd 1 0, hd 1 1]

/-- Explicit complex linear isomorphism `bAlg ≃ₗ[ℂ] (Fin 6 → ℂ)`. -/
def bAlgEquiv : bAlg ≃ₗ[ℂ] (Fin 6 → ℂ) where
  toFun X := bAlgCoords (X.1 : Mat4)
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> rfl
  invFun v := ⟨⟨bAlgMat v, bAlgMat_mem_sp2C v⟩, bAlgMat_mem_bAlg v⟩
  left_inv X := Subtype.ext (Subtype.ext (bAlgMat_bAlgCoords X.2))
  right_inv v := by ext k; fin_cases k <;> rfl

/-- Complex dimension `dim_ℂ bAlg = 6`. -/
theorem finrank_bAlg : Module.finrank ℂ bAlg = 6 := by
  rw [bAlgEquiv.finrank_eq, Module.finrank_fin_fun]

/-- Underlying `4 × 4` complex matrix of an element of `gReal = sp(1, 1)`. -/
def gRealCoeMat (Y : gReal) : Mat4 := (RestrictScalars.addEquiv ℝ ℂ sp2C Y.1 : Mat4)
/-- Explicit definition of `gRealCoeMat`. -/
theorem gRealCoeMat_def (Y : gReal) :
    gRealCoeMat Y = (RestrictScalars.addEquiv ℝ ℂ sp2C Y.1 : Mat4) := by rw [gRealCoeMat]

private def gRealCoords (M : Mat4) : Fin 10 → ℝ := fun
  | 0 => (M (.inl 0) (.inl 0)).im | 1 => (M (.inl 1) (.inl 1)).im
  | 2 => (M (.inl 0) (.inl 1)).re | 3 => (M (.inl 0) (.inl 1)).im
  | 4 => (M (.inl 0) (.inr 0)).re | 5 => (M (.inl 0) (.inr 0)).im
  | 6 => (M (.inl 1) (.inr 1)).re | 7 => (M (.inl 1) (.inr 1)).im
  | 8 => (M (.inl 0) (.inr 1)).re | 9 => (M (.inl 0) (.inr 1)).im
private def gRealMat (v : Fin 10 → ℝ) : Mat4 :=
  Matrix.of fun i j ↦ match i, j with
    | .inl 0, .inl 0 => Complex.I * (v 0 : ℂ) | .inl 1, .inl 1 => Complex.I * (v 1 : ℂ)
    | .inr 0, .inr 0 => -Complex.I * (v 0 : ℂ) | .inr 1, .inr 1 => -Complex.I * (v 1 : ℂ)
    | .inl 0, .inl 1 => (v 2 : ℂ) + Complex.I * (v 3 : ℂ)
    | .inl 1, .inl 0 => (v 2 : ℂ) - Complex.I * (v 3 : ℂ)
    | .inr 1, .inr 0 => -(v 2 : ℂ) - Complex.I * (v 3 : ℂ)
    | .inr 0, .inr 1 => -(v 2 : ℂ) + Complex.I * (v 3 : ℂ)
    | .inl 0, .inr 0 => (v 4 : ℂ) + Complex.I * (v 5 : ℂ)
    | .inl 0, .inr 1 => (v 8 : ℂ) + Complex.I * (v 9 : ℂ)
    | .inl 1, .inr 0 => (v 8 : ℂ) + Complex.I * (v 9 : ℂ)
    | .inl 1, .inr 1 => (v 6 : ℂ) + Complex.I * (v 7 : ℂ)
    | .inr 0, .inl 0 => -(v 4 : ℂ) + Complex.I * (v 5 : ℂ)
    | .inr 0, .inl 1 => (v 8 : ℂ) - Complex.I * (v 9 : ℂ)
    | .inr 1, .inl 0 => (v 8 : ℂ) - Complex.I * (v 9 : ℂ)
    | .inr 1, .inl 1 => -(v 6 : ℂ) + Complex.I * (v 7 : ℂ)
private lemma gRealMat_mem_sp2C (v : Fin 10 → ℝ) : gRealMat v ∈ sp2C := by
  rw [Matrix.mem_symplecticLieAlgebra_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp [gRealMat] <;> ring
private lemma K11_eq_diag : K11 = Matrix.diagonal (Sum.elim ![1, -1] ![1, -1]) := by
  ext i j; by_cases hij : i = j
  · subst hij; rcases i with a | a <;> fin_cases a <;> simp [Fin.zero_eta, Fin.mk_one]
  · rw [K11_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
private lemma gRealMat_mem_gReal (v : Fin 10 → ℝ) :
    (RestrictScalars.addEquiv ℝ ℂ sp2C).symm ⟨gRealMat v, gRealMat_mem_sp2C v⟩ ∈ gReal := by
  rw [mem_gReal_iff]; change (gRealMat v)ᴴ * K11 + K11 * gRealMat v = 0
  rw [K11_eq_diag]; ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, gRealMat, Matrix.add_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply, Matrix.zero_apply,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_sub, map_neg, map_mul, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal] <;>
    ring
private lemma gReal_entry_eq {M : Mat4} (hK : Mᴴ * K11 + K11 * M = 0) (i j : Fin 2 ⊕ Fin 2) :
    (starRingEnd ℂ) (M j i) * K11 j j + K11 i i * M i j = 0 := by
  rw [K11_eq_diag] at hK ⊢
  simpa only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.conjTranspose_apply, Matrix.zero_apply, Matrix.diagonal_apply_eq,
    Complex.star_def] using congrFun (congrFun hK i) j
private lemma gRealMat_gRealCoords {X : sp2C}
    (hX : (RestrictScalars.addEquiv ℝ ℂ sp2C).symm X ∈ gReal) :
    gRealMat (gRealCoords X.1) = X.1 := by
  obtain ⟨h12, h21, hd⟩ := (Matrix.mem_symplecticLieAlgebra_iff X.1).mp X.2
  have hK : (X.1)ᴴ * K11 + K11 * X.1 = 0 := mem_gReal_iff.mp hX
  have he00 : (X.1 (.inl 0) (.inl 0)).re = 0 := by
    have h := congrArg Complex.re (gReal_entry_eq hK (.inl 0) (.inl 0))
    rw [K11_apply_zero_zero, mul_one, one_mul, Complex.add_re, Complex.conj_re,
      Complex.zero_re] at h
    linarith
  have he11 : (X.1 (.inl 1) (.inl 1)).re = 0 := by
    have h := congrArg Complex.re (gReal_entry_eq hK (.inl 1) (.inl 1))
    rw [K11_apply_one_one, mul_neg, mul_one, neg_mul, one_mul, Complex.add_re, Complex.neg_re,
      Complex.neg_re, Complex.conj_re, Complex.zero_re] at h
    linarith
  have he10 : X.1 (.inl 1) (.inl 0) = (starRingEnd ℂ) (X.1 (.inl 0) (.inl 1)) := by
    have h := gReal_entry_eq hK (.inl 1) (.inl 0)
    rw [K11_apply_zero_zero, K11_apply_one_one] at h; linear_combination -h
  have he20 : X.1 (.inr 0) (.inl 0) = -(starRingEnd ℂ) (X.1 (.inl 0) (.inr 0)) := by
    have h := gReal_entry_eq hK (.inr 0) (.inl 0)
    rw [K11_apply_zero_zero, K11_apply_two_two] at h; linear_combination h
  have he31 : X.1 (.inr 1) (.inl 1) = -(starRingEnd ℂ) (X.1 (.inl 1) (.inr 1)) := by
    have h := gReal_entry_eq hK (.inr 1) (.inl 1)
    rw [K11_apply_one_one, K11_apply_three_three] at h; linear_combination -h
  have he30 : X.1 (.inr 1) (.inl 0) = (starRingEnd ℂ) (X.1 (.inl 0) (.inr 1)) := by
    have h := gReal_entry_eq hK (.inr 1) (.inl 0)
    rw [K11_apply_zero_zero, K11_apply_three_three] at h; linear_combination -h
  have he21 : X.1 (.inr 0) (.inl 1) = (starRingEnd ℂ) (X.1 (.inl 0) (.inr 1)) :=
    (h21 0 1).trans he30
  ext i j; rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;>
    simp [Fin.zero_eta, Fin.mk_one, gRealMat, gRealCoords, h12 1 0,
      hd 0 0, hd 0 1, hd 1 0, hd 1 1, he00, he11, he10, he20, he31, he30, he21]

/-- Explicit real linear isomorphism `sp(1, 1) ≃ₗ[ℝ] (Fin 10 → ℝ)`. -/
noncomputable def gRealEquiv : gReal ≃ₗ[ℝ] (Fin 10 → ℝ) where
  toFun Y := gRealCoords (gRealCoeMat Y)
  map_add' Y₁ Y₂ := by
    ext k
    have hadd : gRealCoeMat (Y₁ + Y₂) = gRealCoeMat Y₁ + gRealCoeMat Y₂ := by
      change ((RestrictScalars.addEquiv ℝ ℂ sp2C (Y₁.1 + Y₂.1) : sp2C) : Mat4) = _
      rw [map_add]; rfl
    rw [hadd]; fin_cases k <;> simp [gRealCoords]
  map_smul' r Y := by
    ext k
    have hsm : gRealCoeMat (r • Y) = (r : ℂ) • gRealCoeMat Y := by
      simp only [gRealCoeMat, SetLike.val_smul, RestrictScalars.addEquiv_map_smul]; rfl
    rw [hsm]; fin_cases k <;> simp [gRealCoords]
  invFun v := ⟨(RestrictScalars.addEquiv ℝ ℂ sp2C).symm ⟨gRealMat v, gRealMat_mem_sp2C v⟩,
    gRealMat_mem_gReal v⟩
  left_inv Y := by
    apply Subtype.ext; apply (RestrictScalars.addEquiv ℝ ℂ sp2C).injective
    rw [AddEquiv.apply_symm_apply]; apply Subtype.ext
    refine gRealMat_gRealCoords ?_; rw [AddEquiv.symm_apply_apply]; exact Y.2
  right_inv v := by
    ext k; simp only [gRealCoeMat, AddEquiv.apply_symm_apply]
    fin_cases k <;> simp [gRealCoords, gRealMat]

/-- Entrywise smoothness of `gRealCoeMat (gRealEquiv.symm v)`. -/
theorem contDiff_gRealEquiv_symm_entry (r : ℕ∞ω) (i j : Fin 2 ⊕ Fin 2) :
    ContDiff ℝ r (fun v : Fin 10 → ℝ ↦ gRealCoeMat (gRealEquiv.symm v) i j) := by
  have hp (k : Fin 10) : ContDiff ℝ r (fun v : Fin 10 → ℝ ↦ (v k : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) k)
  have hEq : (fun v : Fin 10 → ℝ ↦ gRealCoeMat (gRealEquiv.symm v) i j) =
      fun v : Fin 10 → ℝ ↦ gRealMat v i j := by
    funext v; rw [gRealCoeMat, gRealEquiv]
    change ((RestrictScalars.addEquiv ℝ ℂ sp2C
      ((RestrictScalars.addEquiv ℝ ℂ sp2C).symm ⟨gRealMat v, gRealMat_mem_sp2C v⟩) : sp2C) :
        Mat4) i j = gRealMat v i j
    rw [AddEquiv.apply_symm_apply]
  rw [hEq]
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp only [gRealMat, Matrix.of_apply] <;>
    first
    | exact contDiff_const.mul (hp _)
    | exact (hp _).add (contDiff_const.mul (hp _))
    | exact (hp _).sub (contDiff_const.mul (hp _))
    | exact (hp _).neg.add (contDiff_const.mul (hp _))
    | exact (hp _).neg.sub (contDiff_const.mul (hp _))

/-- Real dimension `dim_ℝ sp(1, 1) = 10`. -/
theorem finrank_gReal : Module.finrank ℝ gReal = 10 := by
  rw [gRealEquiv.finrank_eq, Module.finrank_fin_fun]

/-! ### Generic left-translated Cayley atlas and Lie group engine -/

universe u v w z

/-- Specification for a matrix subgroup `Γ` of `Sp(2, ℂ)` equipped with a linear coordinate
parameterization of its Lie algebra closed under the Cayley transform. -/
structure CayleyGroupAtlas (𝕜 : Type u) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (d : ℕ) (Γ : Type v) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] where
  /-- Matrix embedding `Γ → Mat4`. -/
  toMat : Γ → Mat4
  /-- `toMat` preserves `1`. -/
  toMat_one : toMat 1 = 1
  /-- `toMat` preserves multiplication. -/
  toMat_mul : ∀ x y : Γ, toMat (x * y) = toMat x * toMat y
  /-- Every `toMat x` lies in `Sp(2, ℂ)`. -/
  toMat_mem_Sp2C : ∀ x : Γ, toMat x ∈ Sp2C
  /-- `toMat` is injective. -/
  toMat_injective : Function.Injective toMat
  /-- `toMat` induces the topology of `Γ`. -/
  isInducing_toMat : Topology.IsInducing toMat
  /-- Linear Lie algebra parameterization `(Fin d → 𝕜) → Mat4`. -/
  param : (Fin d → 𝕜) → Mat4
  /-- `param` maps `0` to `0`. -/
  param_zero : param 0 = 0
  /-- `param` commutes with negation. -/
  param_neg : ∀ v, param (-v) = -param v
  /-- Every `param v` lies in `sp(2, ℂ)`. -/
  param_mem_sp2C : ∀ v, param v ∈ sp2C
  /-- Every matrix entry of `param` is `C^r` over `𝕜`. -/
  contDiff_param : ∀ (r : ℕ∞ω) i j, ContDiff 𝕜 r (fun v ↦ param v i j)
  /-- Coordinate extraction `Mat4 → (Fin d → 𝕜)`. -/
  coords : Mat4 → (Fin d → 𝕜)
  /-- `coords` is continuous. -/
  continuous_coords : Continuous coords
  /-- `coords` preserves `C^r` smoothness over `𝕜`. -/
  contDiffOn_coords : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : E → Mat4} {s : Set E} {r : ℕ∞ω},
    (∀ i j, ContDiffOn 𝕜 r (fun x ↦ f x i j) s) → ContDiffOn 𝕜 r (fun x ↦ coords (f x)) s
  /-- `coords` is a left inverse to `param`. -/
  coords_param : ∀ v, coords (param v) = v
  /-- Group lift of `cayleyMat (param v)` when `det(1 - param v) ≠ 0`. -/
  mkGroup : ∀ v : Fin d → 𝕜, (1 - param v).det ≠ 0 → Γ
  /-- Matrix value of `mkGroup`. -/
  toMat_mkGroup : ∀ (v : Fin d → 𝕜) (hv : (1 - param v).det ≠ 0),
    toMat (mkGroup v hv) = cayleyMat (param v)
  /-- `cayleyInv (toMat g)` lies in the image of `param` when `det(1 + toMat g) ≠ 0`. -/
  param_coords_cayleyInv : ∀ g : Γ, (1 + toMat g).det ≠ 0 →
    param (coords (cayleyInv (toMat g))) = cayleyInv (toMat g)

section CayleyEngine

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {d : ℕ}
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

private lemma CayleyGroupAtlas.toMat_inv (D : CayleyGroupAtlas 𝕜 d Γ) (x : Γ) :
    D.toMat x⁻¹ = -J (Fin 2) ℂ * (D.toMat x)ᵀ * J (Fin 2) ℂ := by
  let xSp : Sp2C := ⟨D.toMat x, D.toMat_mem_Sp2C x⟩
  have h1 : D.toMat x⁻¹ * D.toMat x = 1 := by rw [← D.toMat_mul, inv_mul_cancel, D.toMat_one]
  have h2 : (xSp : Mat4) * ((xSp⁻¹ : Sp2C) : Mat4) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
  calc D.toMat x⁻¹
      = (D.toMat x⁻¹ * D.toMat x) * ((xSp⁻¹ : Sp2C) : Mat4) := by rw [Matrix.mul_assoc, h2, mul_one]
    _ = -J (Fin 2) ℂ * (D.toMat x)ᵀ * J (Fin 2) ℂ := by
        rw [h1, one_mul, SymplecticGroup.coe_inv xSp]

/-- Open Cayley coordinate domain `{v | det(1 - param v) ≠ 0}` of `D`. -/
def CayleyGroupAtlas.cayleyOpen (D : CayleyGroupAtlas 𝕜 d Γ) : Set (Fin d → 𝕜) :=
  {v | (1 - D.param v).det ≠ 0}

private lemma CayleyGroupAtlas.continuous_param (D : CayleyGroupAtlas 𝕜 d Γ) :
    Continuous D.param :=
  continuous_matrix fun i j ↦ (D.contDiff_param 0 i j).continuous
private lemma CayleyGroupAtlas.isOpen_cayleyOpen (D : CayleyGroupAtlas 𝕜 d Γ) :
    IsOpen D.cayleyOpen :=
  isOpen_ne.preimage (continuous_mat_det.comp (continuous_const.sub D.continuous_param))
private lemma CayleyGroupAtlas.zero_mem_cayleyOpen (D : CayleyGroupAtlas 𝕜 d Γ) :
    (0 : Fin d → 𝕜) ∈ D.cayleyOpen := by
  change (1 - D.param 0).det ≠ 0; rw [D.param_zero, sub_zero, Matrix.det_one]; exact one_ne_zero
private lemma CayleyGroupAtlas.det_one_add_param (D : CayleyGroupAtlas 𝕜 d Γ) (v : Fin d → 𝕜) :
    (1 + D.param v).det = (1 - D.param v).det :=
  det_one_add_eq_det_one_sub_of_mem_sp2C (X := ⟨D.param v, D.param_mem_sp2C v⟩)
private lemma CayleyGroupAtlas.neg_mem_cayleyOpen (D : CayleyGroupAtlas 𝕜 d Γ) {v : Fin d → 𝕜}
    (hv : v ∈ D.cayleyOpen) : -v ∈ D.cayleyOpen := by
  change (1 - D.param (-v)).det ≠ 0; rw [D.param_neg, sub_neg_eq_add, D.det_one_add_param]; exact hv

/-- Totalized Cayley parameterization `(Fin d → 𝕜) → Γ` associated to `D`. -/
noncomputable def CayleyGroupAtlas.cayleyFun (D : CayleyGroupAtlas 𝕜 d Γ)
    (v : Fin d → 𝕜) : Γ := by
  classical exact if hv : (1 - D.param v).det ≠ 0 then D.mkGroup v hv else 1

private lemma CayleyGroupAtlas.toMat_cayleyFun (D : CayleyGroupAtlas 𝕜 d Γ) {v : Fin d → 𝕜}
    (hv : v ∈ D.cayleyOpen) : D.toMat (D.cayleyFun v) = cayleyMat (D.param v) := by
  rw [CayleyGroupAtlas.cayleyFun]; split_ifs with h
  · exact D.toMat_mkGroup v h
  · exact False.elim (h hv)
private lemma CayleyGroupAtlas.cayleyFun_zero (D : CayleyGroupAtlas 𝕜 d Γ) :
    D.cayleyFun 0 = 1 := by
  apply D.toMat_injective
  rw [D.toMat_cayleyFun D.zero_mem_cayleyOpen, D.param_zero, cayleyMat_zero, D.toMat_one]
private lemma CayleyGroupAtlas.cayleyFun_neg (D : CayleyGroupAtlas 𝕜 d Γ) {v : Fin d → 𝕜}
    (hv : v ∈ D.cayleyOpen) : D.cayleyFun (-v) = (D.cayleyFun v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left; apply D.toMat_injective
  have hv_add : (1 + D.param v).det ≠ 0 := by rw [D.det_one_add_param]; exact hv
  rw [D.toMat_mul, D.toMat_cayleyFun (D.neg_mem_cayleyOpen hv), D.toMat_cayleyFun hv,
    D.param_neg, cayleyMat_neg_mul hv hv_add, D.toMat_one]

/-- Left-translated Cayley partial homeomorphism centered at `g₀ : Γ`. -/
noncomputable def CayleyGroupAtlas.chartAt (D : CayleyGroupAtlas 𝕜 d Γ) (g₀ : Γ) :
    OpenPartialHomeomorph Γ (Fin d → 𝕜) where
  toFun g := D.coords (cayleyInv (D.toMat (g₀⁻¹ * g)))
  invFun v := g₀ * D.cayleyFun v
  source := {g : Γ | (1 + D.toMat (g₀⁻¹ * g)).det ≠ 0}
  target := D.cayleyOpen
  map_source' {g} hg := by
    change (1 - D.param (D.coords (cayleyInv (D.toMat (g₀⁻¹ * g))))).det ≠ 0
    rw [D.param_coords_cayleyInv (g₀⁻¹ * g) hg]; exact det_one_sub_cayleyInv_ne_zero hg
  map_target' {v} hv := by
    change (1 + D.toMat (g₀⁻¹ * (g₀ * D.cayleyFun v))).det ≠ 0
    rw [inv_mul_cancel_left, D.toMat_cayleyFun hv]; exact det_one_add_cayleyMat_ne_zero hv
  left_inv' {g} hg := by
    apply D.toMat_injective; rw [D.toMat_mul]
    have hm : D.coords (cayleyInv (D.toMat (g₀⁻¹ * g))) ∈ D.cayleyOpen := by
      change (1 - D.param (D.coords (cayleyInv (D.toMat (g₀⁻¹ * g))))).det ≠ 0
      rw [D.param_coords_cayleyInv (g₀⁻¹ * g) hg]; exact det_one_sub_cayleyInv_ne_zero hg
    rw [D.toMat_cayleyFun hm, D.param_coords_cayleyInv (g₀⁻¹ * g) hg, cayleyMat_cayleyInv hg,
      ← D.toMat_mul, mul_inv_cancel_left]
  right_inv' {v} hv := by
    rw [inv_mul_cancel_left, D.toMat_cayleyFun hv, cayleyInv_cayleyMat hv, D.coords_param]
  open_source := isOpen_ne.preimage <| continuous_mat_det.comp
    (continuous_const.add (D.isInducing_toMat.continuous.comp (continuous_const_mul g₀⁻¹)))
  open_target := D.isOpen_cayleyOpen
  continuousOn_toFun := by
    have hm := D.isInducing_toMat.continuous.comp (continuous_const_mul g₀⁻¹)
    have hinv := continuousOn_mat_inv (continuous_const.add hm).continuousOn
      (s := {g : Γ | (1 + D.toMat (g₀⁻¹ * g)).det ≠ 0}) fun _ hg ↦ hg
    refine D.continuous_coords.comp_continuousOn ?_
    simp_rw [cayleyInv_def]; exact hinv.mul (hm.sub continuous_const).continuousOn
  continuousOn_invFun := by
    refine (continuous_const_mul g₀).comp_continuousOn ?_
    rw [D.isInducing_toMat.continuousOn_iff]
    refine ContinuousOn.congr ?_ fun v hv ↦ D.toMat_cayleyFun hv
    simp_rw [cayleyMat_def]
    exact (continuous_const.add D.continuous_param).continuousOn.mul
      (continuousOn_mat_inv (continuous_const.sub D.continuous_param).continuousOn fun _ hv ↦ hv)

private lemma CayleyGroupAtlas.chartAt_self (D : CayleyGroupAtlas 𝕜 d Γ) (g₀ : Γ) :
    D.chartAt g₀ g₀ = 0 := by
  change D.coords (cayleyInv (D.toMat (g₀⁻¹ * g₀))) = 0
  rw [inv_mul_cancel, D.toMat_one, cayleyInv_one, ← D.param_zero, D.coords_param]

/-- `ChartedSpace` structure induced by `CayleyGroupAtlas`. -/
@[instance_reducible]
noncomputable def CayleyGroupAtlas.chartedSpace (D : CayleyGroupAtlas 𝕜 d Γ) :
    ChartedSpace (Fin d → 𝕜) Γ where
  atlas := Set.range D.chartAt
  chartAt := D.chartAt
  mem_chart_source g₀ := by
    change (1 + D.toMat (g₀⁻¹ * g₀)).det ≠ 0
    rw [inv_mul_cancel, D.toMat_one]; exact det_one_add_one
  chart_mem_atlas g₀ := ⟨g₀, rfl⟩

private lemma CayleyGroupAtlas.chartAt_eq (D : CayleyGroupAtlas 𝕜 d Γ)
    [cs : ChartedSpace (Fin d → 𝕜) Γ] (hcs : cs = D.chartedSpace) (g₀ : Γ) :
    _root_.chartAt (Fin d → 𝕜) g₀ = D.chartAt g₀ := by subst hcs; rfl
private lemma CayleyGroupAtlas.atlas_eq (D : CayleyGroupAtlas 𝕜 d Γ)
    [cs : ChartedSpace (Fin d → 𝕜) Γ] (hcs : cs = D.chartedSpace) :
    atlas (Fin d → 𝕜) Γ = Set.range D.chartAt := by subst hcs; rfl

private lemma CayleyGroupAtlas.isManifold (D : CayleyGroupAtlas 𝕜 d Γ) (r : ℕ∞ω)
    [cs : ChartedSpace (Fin d → 𝕜) Γ] (hcs : cs = D.chartedSpace) :
    IsManifold 𝓘(𝕜, Fin d → 𝕜) r Γ := by
  refine isManifold_of_contDiffOn 𝓘(𝕜, Fin d → 𝕜) r Γ fun e e' he he' ↦ ?_
  rw [D.atlas_eq hcs] at he he'
  obtain ⟨g₁, rfl⟩ := he; obtain ⟨g₂, rfl⟩ := he'
  let s : Set (Fin d → 𝕜) := ((D.chartAt g₁).symm ≫ₕ D.chartAt g₂).source
  have hs_eq : (𝓘(𝕜, Fin d → 𝕜)).symm ⁻¹' s ∩ Set.range (𝓘(𝕜, Fin d → 𝕜)) = s := by simp [s]
  rw [hs_eq]
  have hp : ∀ i j, ContDiffOn 𝕜 r (fun v : Fin d → 𝕜 ↦ D.param v i j) s :=
    fun i j ↦ (D.contDiff_param r i j).contDiffOn
  have hmul : ∀ i j, ContDiffOn 𝕜 r
      (fun v : Fin d → 𝕜 ↦ (D.toMat (g₂⁻¹ * g₁) * cayleyMat (D.param v)) i j) s :=
    contDiffOn_mat_mul (contDiffOn_mat_const (D.toMat (g₂⁻¹ * g₁)))
      (contDiffOn_cayleyMat_entry hp fun _ hv ↦ hv.1)
  have hdet2 : ∀ v ∈ s, (1 + D.toMat (g₂⁻¹ * g₁) * cayleyMat (D.param v)).det ≠ 0 := fun v hv ↦ by
    have hv2 : (1 + D.toMat (g₂⁻¹ * (g₁ * D.cayleyFun v))).det ≠ 0 := hv.2
    rwa [← mul_assoc, D.toMat_mul, D.toMat_cayleyFun hv.1] at hv2
  refine (D.contDiffOn_coords (contDiffOn_cayleyInv_entry
      (f := fun v ↦ D.toMat (g₂⁻¹ * g₁) * cayleyMat (D.param v)) (s := s) hmul hdet2)).congr
      fun v hv ↦ ?_
  change D.coords (cayleyInv (D.toMat (g₂⁻¹ * (g₁ * D.cayleyFun v)))) =
    D.coords (cayleyInv (D.toMat (g₂⁻¹ * g₁) * cayleyMat (D.param v)))
  rw [← mul_assoc, D.toMat_mul, D.toMat_cayleyFun hv.1]

private lemma CayleyGroupAtlas.contMDiffMul (D : CayleyGroupAtlas 𝕜 d Γ) (r : ℕ∞ω)
    [cs : ChartedSpace (Fin d → 𝕜) Γ] (hcs : cs = D.chartedSpace) :
    ContMDiffMul 𝓘(𝕜, Fin d → 𝕜) r Γ := by
  refine { toIsManifold := D.isManifold r hcs, contMDiff_mul := fun ⟨x₀, y₀⟩ ↦ ?_ }
  rw [contMDiffAt_iff]; refine ⟨continuous_mul.continuousAt, ?_⟩
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  have hpt : extChartAt (𝓘(𝕜, Fin d → 𝕜).prod 𝓘(𝕜, Fin d → 𝕜)) (x₀, y₀) (x₀, y₀) = (0, 0) := by
    rw [TauCeti.extChartAt_prod_apply]; simp [D.chartAt_eq hcs, D.chartAt_self]
  rw [hpt]
  let S : Set ((Fin d → 𝕜) × (Fin d → 𝕜)) := D.cayleyOpen ×ˢ D.cayleyOpen
  let F : ((Fin d → 𝕜) × (Fin d → 𝕜)) → Mat4 := fun uv ↦
    D.toMat y₀⁻¹ * cayleyMat (D.param uv.1) * D.toMat y₀ * cayleyMat (D.param uv.2)
  have hFS (n : ℕ∞ω) : ∀ i j, ContDiffOn 𝕜 n (fun uv ↦ F uv i j) S :=
    contDiffOn_mat_mul
      (contDiffOn_mat_mul
        (contDiffOn_mat_mul (contDiffOn_mat_const (D.toMat y₀⁻¹))
          (contDiffOn_cayleyMat_entry
            (fun i j ↦ ((D.contDiff_param n i j).comp contDiff_fst).contDiffOn) fun _ h ↦ h.1))
        (contDiffOn_mat_const (D.toMat y₀)))
      (contDiffOn_cayleyMat_entry
        (fun i j ↦ ((D.contDiff_param n i j).comp contDiff_snd).contDiffOn) fun _ h ↦ h.2)
  let U : Set ((Fin d → 𝕜) × (Fin d → 𝕜)) := S ∩ (fun uv ↦ (1 + F uv).det) ⁻¹' {z : ℂ | z ≠ 0}
  have hU_open : IsOpen U :=
    (contDiffOn_mat_det (contDiffOn_mat_add (contDiffOn_mat_const 1) (hFS 0))).continuousOn
      |>.isOpen_inter_preimage (D.isOpen_cayleyOpen.prod D.isOpen_cayleyOpen) isOpen_ne
  have h0U : ((0 : Fin d → 𝕜), (0 : Fin d → 𝕜)) ∈ U := by
    refine ⟨⟨D.zero_mem_cayleyOpen, D.zero_mem_cayleyOpen⟩, ?_⟩; change (1 + F (0, 0)).det ≠ 0
    simp only [F, D.param_zero, cayleyMat_zero, mul_one, ← D.toMat_mul, inv_mul_cancel, D.toMat_one]
    exact det_one_add_one
  have hF_U : ∀ i j, ContDiffOn 𝕜 r (fun uv ↦ F uv i j) U :=
    fun i j ↦ (hFS r i j).mono inter_subset_left
  have hloc := D.contDiffOn_coords
    (contDiffOn_cayleyInv_entry (f := F) (s := U) hF_U fun _ huv ↦ huv.2)
  refine (hloc.congr fun uv huv ↦ ?_).contDiffAt (hU_open.mem_nhds h0U)
  simp only [Function.comp_apply]
  rw [TauCeti.extChartAt_prod_symm_apply]
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, D.chartAt_eq hcs]
  change D.coords (cayleyInv (D.toMat ((x₀ * y₀)⁻¹ *
    ((x₀ * D.cayleyFun uv.1) * (y₀ * D.cayleyFun uv.2))))) = D.coords (cayleyInv (F uv))
  have hgrp : (x₀ * y₀)⁻¹ * ((x₀ * D.cayleyFun uv.1) * (y₀ * D.cayleyFun uv.2)) =
      y₀⁻¹ * D.cayleyFun uv.1 * y₀ * D.cayleyFun uv.2 := by group
  rw [hgrp, D.toMat_mul, D.toMat_mul, D.toMat_mul, D.toMat_cayleyFun huv.1.1,
    D.toMat_cayleyFun huv.1.2]
private lemma CayleyGroupAtlas.lieGroup (D : CayleyGroupAtlas 𝕜 d Γ) (r : ℕ∞ω)
    [cs : ChartedSpace (Fin d → 𝕜) Γ] (hcs : cs = D.chartedSpace) :
    LieGroup 𝓘(𝕜, Fin d → 𝕜) r Γ := by
  refine { toContMDiffMul := D.contMDiffMul r hcs, contMDiff_inv := fun x₀ ↦ ?_ }
  rw [contMDiffAt_iff]; refine ⟨continuous_inv.continuousAt, ?_⟩
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  have hpt : extChartAt 𝓘(𝕜, Fin d → 𝕜) x₀ x₀ = 0 := by simp [D.chartAt_eq hcs, D.chartAt_self]
  rw [hpt]
  let F : (Fin d → 𝕜) → Mat4 := fun u ↦
    D.toMat x₀ * (-J (Fin 2) ℂ * (cayleyMat (D.param u))ᵀ * J (Fin 2) ℂ) * D.toMat x₀⁻¹
  have hFS (n : ℕ∞ω) : ∀ i j, ContDiffOn 𝕜 n (fun u ↦ F u i j) D.cayleyOpen :=
    contDiffOn_mat_mul
      (contDiffOn_mat_mul (contDiffOn_mat_const (D.toMat x₀))
        (contDiffOn_mat_mul (contDiffOn_mat_mul (contDiffOn_mat_const (-J (Fin 2) ℂ))
          (contDiffOn_mat_transpose (contDiffOn_cayleyMat_entry
            (fun i j ↦ (D.contDiff_param n i j).contDiffOn) fun _ hu ↦ hu)))
          (contDiffOn_mat_const (J (Fin 2) ℂ))))
      (contDiffOn_mat_const (D.toMat x₀⁻¹))
  let U : Set (Fin d → 𝕜) := D.cayleyOpen ∩ (fun u ↦ (1 + F u).det) ⁻¹' {z : ℂ | z ≠ 0}
  have hU_open : IsOpen U :=
    (contDiffOn_mat_det (contDiffOn_mat_add (contDiffOn_mat_const 1) (hFS 0))).continuousOn
      |>.isOpen_inter_preimage D.isOpen_cayleyOpen isOpen_ne
  have h0U : (0 : Fin d → 𝕜) ∈ U := by
    refine ⟨D.zero_mem_cayleyOpen, ?_⟩; change (1 + F 0).det ≠ 0
    have hJ : -J (Fin 2) ℂ * (1 : Mat4)ᵀ * J (Fin 2) ℂ = 1 := by
      rw [Matrix.transpose_one, mul_one, Matrix.neg_mul, J_squared (Fin 2) ℂ, neg_neg]
    simp only [F, D.param_zero, cayleyMat_zero, hJ, mul_one, ← D.toMat_mul, mul_inv_cancel,
      D.toMat_one]
    exact det_one_add_one
  have hF_U : ∀ i j, ContDiffOn 𝕜 r (fun u ↦ F u i j) U :=
    fun i j ↦ (hFS r i j).mono inter_subset_left
  have hloc := D.contDiffOn_coords
    (contDiffOn_cayleyInv_entry (f := F) (s := U) hF_U fun _ hu ↦ hu.2)
  refine (hloc.congr fun u hu ↦ ?_).contDiffAt (hU_open.mem_nhds h0U)
  simp only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq, D.chartAt_eq hcs]
  change D.coords (cayleyInv (D.toMat ((x₀⁻¹)⁻¹ * (x₀ * D.cayleyFun u)⁻¹))) =
    D.coords (cayleyInv (F u))
  have hgrp : (x₀⁻¹)⁻¹ * (x₀ * D.cayleyFun u)⁻¹ = x₀ * (D.cayleyFun u)⁻¹ * x₀⁻¹ := by group
  rw [hgrp, D.toMat_mul, D.toMat_mul, D.toMat_inv (D.cayleyFun u), D.toMat_cayleyFun hu.1]
private lemma CayleyGroupAtlas.contMDiff_entry (D : CayleyGroupAtlas 𝕜 d Γ) (r : ℕ∞ω)
    [cs : ChartedSpace (Fin d → 𝕜) Γ] (hcs : cs = D.chartedSpace) (i j : Fin 2 ⊕ Fin 2) :
    ContMDiff 𝓘(𝕜, Fin d → 𝕜) 𝓘(𝕜, ℂ) r (fun g : Γ ↦ D.toMat g i j) := by
  intro g₀; rw [contMDiffAt_iff]
  refine ⟨(D.isInducing_toMat.continuous.matrix_elem i j).continuousAt, ?_⟩
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  have hpt : extChartAt 𝓘(𝕜, Fin d → 𝕜) g₀ g₀ = 0 := by simp [D.chartAt_eq hcs, D.chartAt_self]
  rw [hpt]
  have hp : ∀ a b, ContDiffOn 𝕜 r (fun u : Fin d → 𝕜 ↦ D.param u a b) D.cayleyOpen :=
    fun a b ↦ (D.contDiff_param r a b).contDiffOn
  have hm := contDiffOn_mat_mul (contDiffOn_mat_const (D.toMat g₀))
    (contDiffOn_cayleyMat_entry hp fun _ hu ↦ hu) i j
  refine (hm.congr fun u hu ↦ ?_).contDiffAt (D.isOpen_cayleyOpen.mem_nhds D.zero_mem_cayleyOpen)
  simp only [Function.comp_apply, extChartAt_coe_symm, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, modelWithCornersSelf_coe_symm, id_eq, D.chartAt_eq hcs]
  change D.toMat (g₀ * D.cayleyFun u) i j = (D.toMat g₀ * cayleyMat (D.param u)) i j
  rw [D.toMat_mul, D.toMat_cayleyFun hu]
private lemma CayleyGroupAtlas.mem_chartAt_one_source_cayleyFun (D : CayleyGroupAtlas 𝕜 d Γ)
    [cs : ChartedSpace (Fin d → 𝕜) Γ] (hcs : cs = D.chartedSpace) {v : Fin d → 𝕜}
    (hv : v ∈ D.cayleyOpen) : D.cayleyFun v ∈ (_root_.chartAt (Fin d → 𝕜) (1 : Γ)).source := by
  rw [D.chartAt_eq hcs 1]
  have hm := (D.chartAt 1).map_target hv; change 1 * D.cayleyFun v ∈ (D.chartAt 1).source at hm
  rwa [one_mul] at hm
private lemma CayleyGroupAtlas.chartAt_one_cayleyFun (D : CayleyGroupAtlas 𝕜 d Γ)
    [cs : ChartedSpace (Fin d → 𝕜) Γ] (hcs : cs = D.chartedSpace) {v : Fin d → 𝕜}
    (hv : v ∈ D.cayleyOpen) : _root_.chartAt (Fin d → 𝕜) (1 : Γ) (D.cayleyFun v) = v := by
  rw [D.chartAt_eq hcs 1]
  have hr := (D.chartAt 1).right_inv hv; change D.chartAt 1 (1 * D.cayleyFun v) = v at hr
  rwa [one_mul] at hr
private lemma CayleyGroupAtlas.contMDiffOn_cayleyFun (D : CayleyGroupAtlas 𝕜 d Γ) (r : ℕ∞ω)
    [cs : ChartedSpace (Fin d → 𝕜) Γ] (hcs : cs = D.chartedSpace) :
    ContMDiffOn 𝓘(𝕜, Fin d → 𝕜) 𝓘(𝕜, Fin d → 𝕜) r D.cayleyFun D.cayleyOpen := by
  have : IsManifold 𝓘(𝕜, Fin d → 𝕜) r Γ := D.isManifold r hcs
  have hsymm : ContMDiffOn 𝓘(𝕜, Fin d → 𝕜) 𝓘(𝕜, Fin d → 𝕜) r
      (_root_.chartAt (Fin d → 𝕜) (1 : Γ)).symm (_root_.chartAt (Fin d → 𝕜) (1 : Γ)).target :=
    contMDiffOn_chart_symm
  rw [D.chartAt_eq hcs 1] at hsymm
  exact hsymm.congr fun v _ ↦ by change D.cayleyFun v = 1 * D.cayleyFun v; exact (one_mul _).symm
private lemma contMDiff_cayleyHom {𝕜' : Type w} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜' ℂ]
    {d₂ : ℕ} [NormedSpace 𝕜 (Fin d₂ → 𝕜')] (D₁ : CayleyGroupAtlas 𝕜 d Γ)
    {Γ₂ : Type z} [Group Γ₂] [TopologicalSpace Γ₂] [IsTopologicalGroup Γ₂]
    (D₂ : CayleyGroupAtlas 𝕜' d₂ Γ₂) [cs₁ : ChartedSpace (Fin d → 𝕜) Γ]
    [cs₂ : ChartedSpace (Fin d₂ → 𝕜') Γ₂] (hcs₁ : cs₁ = D₁.chartedSpace)
    (hcs₂ : cs₂ = D₂.chartedSpace) (φ : Γ →* Γ₂) (hφ_cont : Continuous φ)
    (hφ_mat : ∀ g : Γ, D₂.toMat (φ g) = D₁.toMat g) (r : ℕ∞ω)
    (hcoords : ContDiff 𝕜 r (fun u : Fin d → 𝕜 ↦ D₂.coords (D₁.param u))) :
    ContMDiff 𝓘(𝕜, Fin d → 𝕜) 𝓘(𝕜, Fin d₂ → 𝕜') r φ := by
  intro g₀; rw [contMDiffAt_iff]; refine ⟨hφ_cont.continuousAt, ?_⟩
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  have hpt : extChartAt 𝓘(𝕜, Fin d → 𝕜) g₀ g₀ = 0 := by simp [D₁.chartAt_eq hcs₁, D₁.chartAt_self]
  rw [hpt]
  refine (hcoords.contDiffOn.congr fun u hu ↦ ?_).contDiffAt
    (D₁.isOpen_cayleyOpen.mem_nhds D₁.zero_mem_cayleyOpen)
  simp only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, id_eq, D₁.chartAt_eq hcs₁, D₂.chartAt_eq hcs₂]
  change D₂.coords (cayleyInv (D₂.toMat ((φ g₀)⁻¹ * φ (g₀ * D₁.cayleyFun u)))) =
    D₂.coords (D₁.param u)
  rw [map_mul, inv_mul_cancel_left, hφ_mat, D₁.toMat_cayleyFun hu, cayleyInv_cayleyMat hu]
end CayleyEngine

/-! ### Concrete Cayley data, scoped Lie group instances, and smooth inclusions -/

private lemma contDiff_qAlgMat_entry (r : ℕ∞ω) (i j : Fin 2 ⊕ Fin 2) :
    ContDiff ℂ r (fun v : Fin 7 → ℂ ↦ ((qAlgEquiv.symm v).1 : Mat4) i j) := by
  have hp (k : Fin 7) : ContDiff ℂ r (fun v : Fin 7 → ℂ ↦ v k) := contDiff_apply ℂ (fun _ ↦ ℂ) k
  change ContDiff ℂ r (fun v : Fin 7 → ℂ ↦ qAlgMat v i j)
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp only [qAlgMat, Matrix.of_apply] <;>
    first | exact hp _ | exact (hp _).neg | exact contDiff_const
private lemma contDiff_bAlgMat_entry (r : ℕ∞ω) (i j : Fin 2 ⊕ Fin 2) :
    ContDiff ℂ r (fun v : Fin 6 → ℂ ↦ ((bAlgEquiv.symm v).1 : Mat4) i j) := by
  have hp (k : Fin 6) : ContDiff ℂ r (fun v : Fin 6 → ℂ ↦ v k) := contDiff_apply ℂ (fun _ ↦ ℂ) k
  change ContDiff ℂ r (fun v : Fin 6 → ℂ ↦ bAlgMat v i j)
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp only [bAlgMat, Matrix.of_apply] <;>
    first | exact hp _ | exact (hp _).neg | exact contDiff_const

/-- Canonical Cayley chart specification on `Sp(2, ℂ)`. -/
noncomputable def cayleyAtlasSp2C : CayleyGroupAtlas ℂ 10 Sp2C :=
  { toMat := Subtype.val, toMat_one := rfl, toMat_mul := fun _ _ ↦ rfl
    toMat_mem_Sp2C := fun g ↦ g.2, toMat_injective := Subtype.val_injective
    isInducing_toMat := Topology.IsInducing.subtypeVal
    param := fun v ↦ (sp2CEquiv.symm v : Mat4), param_zero := by rw [map_zero]; rfl
    param_neg := fun v ↦ by rw [map_neg]; rfl, param_mem_sp2C := fun v ↦ (sp2CEquiv.symm v).2
    contDiff_param := contDiff_sp2CEquiv_symm_entry, coords := sp2CCoords
    continuous_coords := continuous_pi fun k ↦ by
      fin_cases k <;> exact continuous_id.matrix_elem _ _
    contDiffOn_coords := fun hf ↦ contDiffOn_pi.mpr fun k ↦ by fin_cases k <;> exact hf _ _
    coords_param := fun v ↦ by ext k; fin_cases k <;> rfl
    mkGroup := fun v hv ↦ ⟨cayleyMat (sp2CEquiv.symm v : Mat4), cayleyMat_mem_Sp2C hv⟩
    toMat_mkGroup := fun _ _ ↦ rfl
    param_coords_cayleyInv := fun g hg ↦
      sp2CMat_sp2CCoords (X := ⟨cayleyInv g.1, cayleyInv_mem_sp2C hg⟩) }

/-- Canonical Cayley chart specification on the parabolic subgroup `Q ⊂ Sp(2, ℂ)`. -/
noncomputable def cayleyAtlasQ : CayleyGroupAtlas ℂ 7 ↥Q :=
  { toMat := fun g ↦ (g.1 : Mat4), toMat_one := rfl, toMat_mul := fun _ _ ↦ rfl
    toMat_mem_Sp2C := fun g ↦ g.1.2
    toMat_injective := Subtype.val_injective.comp Subtype.val_injective
    isInducing_toMat := Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    param := fun v ↦ ((qAlgEquiv.symm v).1 : Mat4), param_zero := by rw [map_zero]; rfl
    param_neg := fun v ↦ by rw [map_neg]; rfl, param_mem_sp2C := fun v ↦ (qAlgEquiv.symm v).1.2
    contDiff_param := contDiff_qAlgMat_entry, coords := qAlgCoords
    continuous_coords := continuous_pi fun k ↦ by
      fin_cases k <;> exact continuous_id.matrix_elem _ _
    contDiffOn_coords := fun hf ↦ contDiffOn_pi.mpr fun k ↦ by fin_cases k <;> exact hf _ _
    coords_param := fun v ↦ by ext k; fin_cases k <;> rfl
    mkGroup := fun v hv ↦ ⟨⟨cayleyMat ((qAlgEquiv.symm v).1 : Mat4), cayleyMat_mem_Sp2C hv⟩,
      cayleyMat_mem_Q (qAlgEquiv.symm v).2 hv⟩
    toMat_mkGroup := fun _ _ ↦ rfl
    param_coords_cayleyInv := fun g hg ↦ qAlgMat_qAlgCoords (cayleyInv_mem_qAlg g.2 hg) }

/-- Canonical Cayley chart specification on the Borel subgroup `B ⊂ Sp(2, ℂ)`. -/
noncomputable def cayleyAtlasB : CayleyGroupAtlas ℂ 6 ↥B :=
  { toMat := fun g ↦ (g.1 : Mat4), toMat_one := rfl, toMat_mul := fun _ _ ↦ rfl
    toMat_mem_Sp2C := fun g ↦ g.1.2
    toMat_injective := Subtype.val_injective.comp Subtype.val_injective
    isInducing_toMat := Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    param := fun v ↦ ((bAlgEquiv.symm v).1 : Mat4), param_zero := by rw [map_zero]; rfl
    param_neg := fun v ↦ by rw [map_neg]; rfl, param_mem_sp2C := fun v ↦ (bAlgEquiv.symm v).1.2
    contDiff_param := contDiff_bAlgMat_entry, coords := bAlgCoords
    continuous_coords := continuous_pi fun k ↦ by
      fin_cases k <;> exact continuous_id.matrix_elem _ _
    contDiffOn_coords := fun hf ↦ contDiffOn_pi.mpr fun k ↦ by fin_cases k <;> exact hf _ _
    coords_param := fun v ↦ by ext k; fin_cases k <;> rfl
    mkGroup := fun v hv ↦ ⟨⟨cayleyMat ((bAlgEquiv.symm v).1 : Mat4), cayleyMat_mem_Sp2C hv⟩,
      cayleyMat_mem_B (bAlgEquiv.symm v).2 hv⟩
    toMat_mkGroup := fun _ _ ↦ rfl
    param_coords_cayleyInv := fun g hg ↦ bAlgMat_bAlgCoords (cayleyInv_mem_bAlg g.2 hg) }

/-- Canonical Cayley chart specification on the real form `G = Sp(1, 1) ⊂ Sp(2, ℂ)`. -/
noncomputable def cayleyAtlasG : CayleyGroupAtlas ℝ 10 ↥G :=
  { toMat := fun g ↦ (g.1 : Mat4), toMat_one := rfl, toMat_mul := fun _ _ ↦ rfl
    toMat_mem_Sp2C := fun g ↦ g.1.2
    toMat_injective := Subtype.val_injective.comp Subtype.val_injective
    isInducing_toMat := Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    param := fun v ↦ gRealCoeMat (gRealEquiv.symm v), param_zero := by simp [gRealCoeMat]
    param_neg := fun v ↦ by simp [gRealCoeMat]
    param_mem_sp2C := fun v ↦ (RestrictScalars.addEquiv ℝ ℂ sp2C (gRealEquiv.symm v).1).2
    contDiff_param := contDiff_gRealEquiv_symm_entry, coords := gRealCoords
    continuous_coords := continuous_pi fun k ↦ by
      fin_cases k <;> first
        | exact Complex.continuous_re.comp (continuous_id.matrix_elem _ _)
        | exact Complex.continuous_im.comp (continuous_id.matrix_elem _ _)
    contDiffOn_coords := fun hf ↦ contDiffOn_pi.mpr fun k ↦ by
      fin_cases k <;> first
        | exact Complex.reCLM.contDiff.comp_contDiffOn (hf _ _)
        | exact Complex.imCLM.contDiff.comp_contDiffOn (hf _ _)
    coords_param := gRealEquiv.right_inv
    mkGroup := fun v hv ↦ ⟨⟨cayleyMat (gRealCoeMat (gRealEquiv.symm v)),
        cayleyMat_mem_Sp2C (X := RestrictScalars.addEquiv ℝ ℂ sp2C (gRealEquiv.symm v).1) hv⟩,
      cayleyMat_mem_G (X := RestrictScalars.addEquiv ℝ ℂ sp2C (gRealEquiv.symm v).1)
        (by rw [AddEquiv.symm_apply_apply]; exact (gRealEquiv.symm v).2) hv⟩
    toMat_mkGroup := fun _ _ ↦ rfl
    param_coords_cayleyInv := fun g hg ↦
      congrArg gRealCoeMat (gRealEquiv.left_inv ⟨_, cayleyInv_mem_gReal g.2 hg⟩) }

/-- Left-translated Cayley `ChartedSpace` on `Sp(2, ℂ)` modelled on `Fin 10 → ℂ`. -/
noncomputable scoped instance instChartedSpaceSp2C : ChartedSpace (Fin 10 → ℂ) Sp2C :=
  cayleyAtlasSp2C.chartedSpace
/-- Complex manifold structure on `Sp(2, ℂ)` for all smoothness orders `r : ℕ∞ω`. -/
scoped instance instIsManifoldSp2C (r : ℕ∞ω) : IsManifold 𝓘(ℂ, Fin 10 → ℂ) r Sp2C :=
  cayleyAtlasSp2C.isManifold r rfl
/-- Underlying real manifold structure on `Sp(2, ℂ)` for all smoothness orders `r : ℕ∞ω`. -/
scoped instance instIsManifoldRealSp2C (r : ℕ∞ω) : IsManifold 𝓘(ℝ, Fin 10 → ℂ) r Sp2C :=
  (instIsManifoldSp2C r).restrictScalars ℝ
/-- Smooth complex multiplication on `Sp(2, ℂ)` for all `r : ℕ∞ω`. -/
scoped instance instContMDiffMulSp2C (r : ℕ∞ω) : ContMDiffMul 𝓘(ℂ, Fin 10 → ℂ) r Sp2C :=
  cayleyAtlasSp2C.contMDiffMul r rfl
/-- Complex Lie group structure on `Sp(2, ℂ)` for all `r : ℕ∞ω`. -/
scoped instance instLieGroupSp2C (r : ℕ∞ω) : LieGroup 𝓘(ℂ, Fin 10 → ℂ) r Sp2C :=
  cayleyAtlasSp2C.lieGroup r rfl
/-- Underlying real smooth multiplication on `Sp(2, ℂ)` for all `r : ℕ∞ω`. -/
scoped instance instContMDiffMulRealSp2C (r : ℕ∞ω) : ContMDiffMul 𝓘(ℝ, Fin 10 → ℂ) r Sp2C where
  contMDiff_mul := by simpa using ((instContMDiffMulSp2C r).contMDiff_mul).restrictScalars ℝ
/-- Underlying real Lie group structure on `Sp(2, ℂ)` for all `r : ℕ∞ω`. -/
scoped instance instLieGroupRealSp2C (r : ℕ∞ω) : LieGroup 𝓘(ℝ, Fin 10 → ℂ) r Sp2C where
  contMDiff_inv := by simpa using ((instLieGroupSp2C r).contMDiff_inv).restrictScalars ℝ

/-- Left-translated Cayley `ChartedSpace` on `Q` modelled on `Fin 7 → ℂ`. -/
noncomputable scoped instance instChartedSpaceQ : ChartedSpace (Fin 7 → ℂ) ↥Q :=
  cayleyAtlasQ.chartedSpace
/-- Complex manifold structure on `Q` for all `r : ℕ∞ω`. -/
scoped instance instIsManifoldQ (r : ℕ∞ω) : IsManifold 𝓘(ℂ, Fin 7 → ℂ) r ↥Q :=
  cayleyAtlasQ.isManifold r rfl
/-- Smooth complex multiplication on `Q` for all `r : ℕ∞ω`. -/
scoped instance instContMDiffMulQ (r : ℕ∞ω) : ContMDiffMul 𝓘(ℂ, Fin 7 → ℂ) r ↥Q :=
  cayleyAtlasQ.contMDiffMul r rfl
/-- Complex Lie group structure on `Q` for all `r : ℕ∞ω`. -/
scoped instance instLieGroupQ (r : ℕ∞ω) : LieGroup 𝓘(ℂ, Fin 7 → ℂ) r ↥Q :=
  cayleyAtlasQ.lieGroup r rfl

/-- Left-translated Cayley `ChartedSpace` on `B` modelled on `Fin 6 → ℂ`. -/
noncomputable scoped instance instChartedSpaceB : ChartedSpace (Fin 6 → ℂ) ↥B :=
  cayleyAtlasB.chartedSpace
/-- Complex manifold structure on `B` for all `r : ℕ∞ω`. -/
scoped instance instIsManifoldB (r : ℕ∞ω) : IsManifold 𝓘(ℂ, Fin 6 → ℂ) r ↥B :=
  cayleyAtlasB.isManifold r rfl
/-- Smooth complex multiplication on `B` for all `r : ℕ∞ω`. -/
scoped instance instContMDiffMulB (r : ℕ∞ω) : ContMDiffMul 𝓘(ℂ, Fin 6 → ℂ) r ↥B :=
  cayleyAtlasB.contMDiffMul r rfl
/-- Complex Lie group structure on `B` for all `r : ℕ∞ω`. -/
scoped instance instLieGroupB (r : ℕ∞ω) : LieGroup 𝓘(ℂ, Fin 6 → ℂ) r ↥B :=
  cayleyAtlasB.lieGroup r rfl

/-- Left-translated Cayley `ChartedSpace` on `G = Sp(1, 1)` modelled on `Fin 10 → ℝ`. -/
noncomputable scoped instance instChartedSpaceG : ChartedSpace (Fin 10 → ℝ) ↥G :=
  cayleyAtlasG.chartedSpace
/-- Real manifold structure on `G = Sp(1, 1)` for all `r : ℕ∞ω`. -/
scoped instance instIsManifoldG (r : ℕ∞ω) : IsManifold 𝓘(ℝ, Fin 10 → ℝ) r ↥G :=
  cayleyAtlasG.isManifold r rfl
/-- Smooth real multiplication on `G = Sp(1, 1)` for all `r : ℕ∞ω`. -/
scoped instance instContMDiffMulG (r : ℕ∞ω) : ContMDiffMul 𝓘(ℝ, Fin 10 → ℝ) r ↥G :=
  cayleyAtlasG.contMDiffMul r rfl
/-- Real Lie group structure on `G = Sp(1, 1)` for all `r : ℕ∞ω`. -/
scoped instance instLieGroupG (r : ℕ∞ω) : LieGroup 𝓘(ℝ, Fin 10 → ℝ) r ↥G :=
  cayleyAtlasG.lieGroup r rfl

/-- Complex `C^r` smoothness of every matrix entry `g ↦ (g : Mat4) i j` on `Sp(2, ℂ)`. -/
theorem contMDiff_sp2C_entry (r : ℕ∞ω) (i j : Fin 2 ⊕ Fin 2) :
    ContMDiff 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, ℂ) r (fun g : Sp2C ↦ (g : Mat4) i j) :=
  cayleyAtlasSp2C.contMDiff_entry r rfl i j
/-- Holomorphy of every matrix entry `g ↦ (g : Mat4) i j` on `Sp(2, ℂ)`. -/
theorem mdifferentiable_sp2C_entry (i j : Fin 2 ⊕ Fin 2) :
    MDifferentiable 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, ℂ) (fun g : Sp2C ↦ (g : Mat4) i j) :=
  (contMDiff_sp2C_entry 1 i j).mdifferentiable one_ne_zero
/-- Underlying real `C^r` smoothness of every matrix entry `g ↦ (g : Mat4) i j` on `Sp(2, ℂ)`. -/
theorem contMDiff_sp2C_entry_real (r : ℕ∞ω) (i j : Fin 2 ⊕ Fin 2) :
    ContMDiff 𝓘(ℝ, Fin 10 → ℂ) 𝓘(ℝ, ℂ) r (fun g : Sp2C ↦ (g : Mat4) i j) := by
  simpa using (contMDiff_sp2C_entry r i j).restrictScalars ℝ

/-- Complex `C^r` smoothness of the subgroup inclusion `Q ↪ Sp(2, ℂ)`. -/
theorem contMDiff_Q_incl (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin 7 → ℂ) 𝓘(ℂ, Fin 10 → ℂ) r (Subtype.val : ↥Q → Sp2C) :=
  contMDiff_cayleyHom cayleyAtlasQ cayleyAtlasSp2C rfl rfl Q.subtype continuous_subtype_val
    (fun _ ↦ rfl) r (contDiffOn_univ.mp <|
      cayleyAtlasSp2C.contDiffOn_coords fun i j ↦ (cayleyAtlasQ.contDiff_param r i j).contDiffOn)
/-- Holomorphy of the subgroup inclusion `Q ↪ Sp(2, ℂ)`. -/
theorem mdifferentiable_Q_incl :
    MDifferentiable 𝓘(ℂ, Fin 7 → ℂ) 𝓘(ℂ, Fin 10 → ℂ) (Subtype.val : ↥Q → Sp2C) :=
  (contMDiff_Q_incl 1).mdifferentiable one_ne_zero

/-- Complex `C^r` smoothness of the subgroup inclusion `B ↪ Sp(2, ℂ)`. -/
theorem contMDiff_B_incl (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin 6 → ℂ) 𝓘(ℂ, Fin 10 → ℂ) r (Subtype.val : ↥B → Sp2C) :=
  contMDiff_cayleyHom cayleyAtlasB cayleyAtlasSp2C rfl rfl B.subtype continuous_subtype_val
    (fun _ ↦ rfl) r (contDiffOn_univ.mp <|
      cayleyAtlasSp2C.contDiffOn_coords fun i j ↦ (cayleyAtlasB.contDiff_param r i j).contDiffOn)
/-- Holomorphy of the subgroup inclusion `B ↪ Sp(2, ℂ)`. -/
theorem mdifferentiable_B_incl :
    MDifferentiable 𝓘(ℂ, Fin 6 → ℂ) 𝓘(ℂ, Fin 10 → ℂ) (Subtype.val : ↥B → Sp2C) :=
  (contMDiff_B_incl 1).mdifferentiable one_ne_zero

/-- Complex `C^r` smoothness of the subgroup inclusion `B ↪ Q`. -/
theorem contMDiff_B_to_Q (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin 6 → ℂ) 𝓘(ℂ, Fin 7 → ℂ) r (Subgroup.inclusion B_le_Q) :=
  contMDiff_cayleyHom cayleyAtlasB cayleyAtlasQ rfl rfl (Subgroup.inclusion B_le_Q)
    (continuous_inclusion B_le_Q) (fun _ ↦ rfl) r (contDiffOn_univ.mp <|
      cayleyAtlasQ.contDiffOn_coords fun i j ↦ (cayleyAtlasB.contDiff_param r i j).contDiffOn)
/-- Holomorphy of the subgroup inclusion `B ↪ Q`. -/
theorem mdifferentiable_B_to_Q :
    MDifferentiable 𝓘(ℂ, Fin 6 → ℂ) 𝓘(ℂ, Fin 7 → ℂ) (Subgroup.inclusion B_le_Q) :=
  (contMDiff_B_to_Q 1).mdifferentiable one_ne_zero

/-- Real `C^r` smoothness of the subgroup inclusion `G = Sp(1, 1) ↪ Sp(2, ℂ)`. -/
theorem contMDiff_G_incl (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, Fin 10 → ℝ) 𝓘(ℝ, Fin 10 → ℂ) r (Subtype.val : ↥G → Sp2C) :=
  contMDiff_cayleyHom cayleyAtlasG cayleyAtlasSp2C rfl rfl G.subtype continuous_subtype_val
    (fun _ ↦ rfl) r
    (contDiff_pi.mpr fun k ↦ by fin_cases k <;> exact cayleyAtlasG.contDiff_param r _ _)

/-! ### Identity-chart Cayley parameterizations for `Sp(2, ℂ)` and `G = Sp(1, 1)` -/

/-- Open Cayley neighborhood `{v : Fin 10 → ℂ | det(1 - sp2CEquiv.symm v) ≠ 0}` of `0`. -/
def cayleyOpenSp2C : Set (Fin 10 → ℂ) := {v | (1 - (sp2CEquiv.symm v : Mat4)).det ≠ 0}
@[simp] theorem mem_cayleyOpenSp2C_iff {v : Fin 10 → ℂ} :
    v ∈ cayleyOpenSp2C ↔ (1 - (sp2CEquiv.symm v : Mat4)).det ≠ 0 := by rw [cayleyOpenSp2C]; rfl
/-- `cayleyOpenSp2C` is open in `Fin 10 → ℂ`. -/
theorem isOpen_cayleyOpenSp2C : IsOpen cayleyOpenSp2C := cayleyAtlasSp2C.isOpen_cayleyOpen
/-- `0 ∈ cayleyOpenSp2C`. -/
theorem zero_mem_cayleyOpenSp2C : (0 : Fin 10 → ℂ) ∈ cayleyOpenSp2C :=
  cayleyAtlasSp2C.zero_mem_cayleyOpen
/-- `cayleyOpenSp2C` is symmetric under negation. -/
theorem neg_mem_cayleyOpenSp2C {v : Fin 10 → ℂ} (hv : v ∈ cayleyOpenSp2C) : -v ∈ cayleyOpenSp2C :=
  cayleyAtlasSp2C.neg_mem_cayleyOpen hv

/-- Cayley element in `Sp(2, ℂ)` associated to `v ∈ cayleyOpenSp2C`. -/
noncomputable def cayleySp2C (v : Fin 10 → ℂ) (hv : v ∈ cayleyOpenSp2C) : Sp2C :=
  ⟨cayleyMat (sp2CEquiv.symm v : Mat4), cayleyMat_mem_Sp2C hv⟩
@[simp] theorem coe_cayleySp2C (v : Fin 10 → ℂ) (hv : v ∈ cayleyOpenSp2C) :
    (cayleySp2C v hv : Mat4) = cayleyMat (sp2CEquiv.symm v : Mat4) := by rw [cayleySp2C]

/-- Totalized Cayley parameterization `(Fin 10 → ℂ) → Sp(2, ℂ)` around `1`. -/
noncomputable def cayleySp2CFun : (Fin 10 → ℂ) → Sp2C := cayleyAtlasSp2C.cayleyFun
@[simp] theorem cayleySp2CFun_zero : cayleySp2CFun 0 = 1 := cayleyAtlasSp2C.cayleyFun_zero
/-- Matrix formula for `cayleySp2CFun` on `cayleyOpenSp2C`. -/
theorem coe_cayleySp2CFun {v : Fin 10 → ℂ} (hv : v ∈ cayleyOpenSp2C) :
    (cayleySp2CFun v : Mat4) = cayleyMat (sp2CEquiv.symm v : Mat4) :=
  cayleyAtlasSp2C.toMat_cayleyFun hv
/-- Agreement of `cayleySp2CFun` with `cayleySp2C` on `cayleyOpenSp2C`. -/
theorem cayleySp2CFun_eq_cayleySp2C {v : Fin 10 → ℂ} (hv : v ∈ cayleyOpenSp2C) :
    cayleySp2CFun v = cayleySp2C v hv := Subtype.ext (coe_cayleySp2CFun hv)
/-- `cayleySp2CFun (-v) = (cayleySp2CFun v)⁻¹` for `v ∈ cayleyOpenSp2C`. -/
theorem cayleySp2CFun_neg {v : Fin 10 → ℂ} (hv : v ∈ cayleyOpenSp2C) :
    cayleySp2CFun (-v) = (cayleySp2CFun v)⁻¹ := cayleyAtlasSp2C.cayleyFun_neg hv
/-- `cayleySp2CFun v` lies in the identity chart source of `Sp(2, ℂ)` for `v ∈ cayleyOpenSp2C`. -/
theorem mem_chartAt_one_source_cayleySp2CFun {v : Fin 10 → ℂ} (hv : v ∈ cayleyOpenSp2C) :
    cayleySp2CFun v ∈ (chartAt (Fin 10 → ℂ) (1 : Sp2C)).source :=
  cayleyAtlasSp2C.mem_chartAt_one_source_cayleyFun rfl hv
/-- In the identity chart of `Sp(2, ℂ)`, `chartAt 1 (cayleySp2CFun v) = v` on `cayleyOpenSp2C`. -/
theorem chartAt_one_cayleySp2CFun {v : Fin 10 → ℂ} (hv : v ∈ cayleyOpenSp2C) :
    chartAt (Fin 10 → ℂ) (1 : Sp2C) (cayleySp2CFun v) = v :=
  cayleyAtlasSp2C.chartAt_one_cayleyFun rfl hv
/-- Complex `C^r` smoothness of `cayleySp2CFun` on `cayleyOpenSp2C`. -/
theorem contMDiffOn_cayleySp2CFun (r : ℕ∞ω) :
    ContMDiffOn 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, Fin 10 → ℂ) r cayleySp2CFun cayleyOpenSp2C :=
  cayleyAtlasSp2C.contMDiffOn_cayleyFun r rfl
/-- Holomorphy of `cayleySp2CFun` on `cayleyOpenSp2C`. -/
theorem mdifferentiableOn_cayleySp2CFun :
    MDifferentiableOn 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, Fin 10 → ℂ) cayleySp2CFun cayleyOpenSp2C :=
  (contMDiffOn_cayleySp2CFun 1).mdifferentiableOn one_ne_zero

/-- Open Cayley neighborhood `{v : Fin 10 → ℝ | det(1 - gRealEquiv.symm v) ≠ 0}` of `0`. -/
def cayleyOpenG : Set (Fin 10 → ℝ) := {v | (1 - gRealCoeMat (gRealEquiv.symm v)).det ≠ 0}
@[simp] theorem mem_cayleyOpenG_iff {v : Fin 10 → ℝ} :
    v ∈ cayleyOpenG ↔ (1 - gRealCoeMat (gRealEquiv.symm v)).det ≠ 0 := by rw [cayleyOpenG]; rfl
/-- `cayleyOpenG` is open in `Fin 10 → ℝ`. -/
theorem isOpen_cayleyOpenG : IsOpen cayleyOpenG := cayleyAtlasG.isOpen_cayleyOpen
/-- `0 ∈ cayleyOpenG`. -/
theorem zero_mem_cayleyOpenG : (0 : Fin 10 → ℝ) ∈ cayleyOpenG := cayleyAtlasG.zero_mem_cayleyOpen
/-- `cayleyOpenG` is symmetric under negation. -/
theorem neg_mem_cayleyOpenG {v : Fin 10 → ℝ} (hv : v ∈ cayleyOpenG) : -v ∈ cayleyOpenG :=
  cayleyAtlasG.neg_mem_cayleyOpen hv

/-- Totalized Cayley parameterization `(Fin 10 → ℝ) → ↥G` around `1`. -/
noncomputable def cayleyGFun : (Fin 10 → ℝ) → ↥G := cayleyAtlasG.cayleyFun
@[simp] theorem cayleyGFun_zero : cayleyGFun 0 = 1 := cayleyAtlasG.cayleyFun_zero
/-- Matrix formula for `cayleyGFun` on `cayleyOpenG`. -/
theorem coe_cayleyGFun {v : Fin 10 → ℝ} (hv : v ∈ cayleyOpenG) :
    ((cayleyGFun v : Sp2C) : Mat4) = cayleyMat (gRealCoeMat (gRealEquiv.symm v)) :=
  cayleyAtlasG.toMat_cayleyFun hv
/-- `cayleyGFun (-v) = (cayleyGFun v)⁻¹` for `v ∈ cayleyOpenG`. -/
theorem cayleyGFun_neg {v : Fin 10 → ℝ} (hv : v ∈ cayleyOpenG) :
    cayleyGFun (-v) = (cayleyGFun v)⁻¹ := cayleyAtlasG.cayleyFun_neg hv
/-- `cayleyGFun v` belongs to the identity chart source of `G` for `v ∈ cayleyOpenG`. -/
theorem mem_chartAt_one_source_cayleyGFun {v : Fin 10 → ℝ} (hv : v ∈ cayleyOpenG) :
    cayleyGFun v ∈ (chartAt (Fin 10 → ℝ) (1 : ↥G)).source :=
  cayleyAtlasG.mem_chartAt_one_source_cayleyFun rfl hv
/-- In the identity chart of `G`, `chartAt 1 (cayleyGFun v) = v` on `cayleyOpenG`. -/
theorem chartAt_one_cayleyGFun {v : Fin 10 → ℝ} (hv : v ∈ cayleyOpenG) :
    chartAt (Fin 10 → ℝ) (1 : ↥G) (cayleyGFun v) = v :=
  cayleyAtlasG.chartAt_one_cayleyFun rfl hv
/-- Real `C^r` smoothness of `cayleyGFun` on `cayleyOpenG`. -/
theorem contMDiffOn_cayleyGFun (r : ℕ∞ω) :
    ContMDiffOn 𝓘(ℝ, Fin 10 → ℝ) 𝓘(ℝ, Fin 10 → ℝ) r cayleyGFun cayleyOpenG :=
  cayleyAtlasG.contMDiffOn_cayleyFun r rfl

end Papers.arxiv_2208_02158
