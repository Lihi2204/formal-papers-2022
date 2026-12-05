module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyoti, Lalit Kumar Vashisht, Uttam Kumar
   Sinha, "Matrix-Valued Gabor Frames over LCA Groups for Operators", arXiv:2209.08551,
   https://arxiv.org/abs/2209.08551. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormaloidOperator.Basic
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Matrix-Valued $L^2(G, \mathbb{C}^{n\times n})$ Spaces, $K$-Frames, and Adjointability

Foundational definitions and operator identities for Hilbert $K$-frames,
$(\Theta, \Theta^*)$-frames, the Frobenius matrix-valued Lebesgue space
$L^2(G, \mathbb{C}^{n\times n})$, its matrix-valued inner product
inner product $\langle \mathbf{f}, \mathbf{g}\rangle = \int_G \mathbf{f}(x)\mathbf{g}^*(x)\,d\mu$,
matrix-inner-product adjointable operators, and hyponormal operators.

## Main declarations

- Section 1: `IsKFrame`, `IsThetaFrame`, `IsKFrame.isBesselFamily`, `isHilbertFrame_isKFrame_id`,
  `isKFrame_id_iff_of_le`, `isKFrame_id_iff`, `IsThetaFrame.isKFrame`.
- Section 2.1: `FrobeniusScope`, `entryCLM`, `singleMatCLM`, `entryLpCLM`, `entryLp`, `ofEntryLp`,
  `ofEntryLpCLM`, `norm_sq_eq_sum_norm_sq_entryLp`, `matrixInner`, `matrixInner_eq_integral`,
  `trace_matrixInner`, `inner_eq_trace_matrixInner`, `frobenius_norm_matrixInner_le`, `leftMulCLM`,
  `rightMulCLM`, `IsMatrixInnerAdjointable`, `isHyponormal_iff_re_trace_matrixInner`.

## Source correspondence

Formalizes Section 1 (Hilbert frames and Găvruta $K$-frames) and Section 2.1 (the Hilbert space
$L^2(G, \mathbb{C}^{n\times n})$, matrix-valued inner product, adjointability, and Definition 2.1 of
hyponormal operators) of `arXiv:2209.08551`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal lp

namespace Papers.arxiv_2209_08551

/- Scoped Frobenius norm, inner product, `ENormedAddCommMonoid`, and `CompleteSpace` instances
for finite matrices, avoiding unexposed `Matrix.frobeniusInnerProductSpace` in downstream `module`
proofs involving `ContinuousLinearMap.adjoint` on `Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ`. -/
namespace FrobeniusScope

attribute [scoped instance]
  Matrix.frobeniusSeminormedAddCommGroup
  Matrix.frobeniusNormedAddCommGroup
  Matrix.frobeniusNormedSpace
  Matrix.frobeniusNormedRing
  Matrix.frobeniusNormedAlgebra
  Matrix.frobeniusIsBoundedSMul
  Matrix.frobeniusNormSMulClass

/-- Exposed Frobenius inner product on matrices compatible with `Matrix.frobeniusNormedSpace`. -/
@[instance_reducible]
def frobeniusInnerProductSpace {𝕜 E m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    InnerProductSpace 𝕜 (Matrix m n E) :=
  let : SeminormedAddCommGroup (Matrix m n E) := Matrix.frobeniusSeminormedAddCommGroup
  { __ := (Matrix.frobeniusNormedSpace : NormedSpace 𝕜 (Matrix m n E))
    inner A B := ∑ i, ∑ j, ⟪A i j, B i j⟫_𝕜
    norm_sq_eq_re_inner A := by
      rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp [map_sum]
    conj_inner_symm A B := by simp
    add_left A B C := by simp [inner_add_left, Finset.sum_add_distrib]
    smul_left A B r := by simp [inner_smul_left, Finset.mul_sum] }

/-- Frobenius `ENormedAddCommMonoid` instance aligned with `Matrix`'s product topology. -/
@[instance_reducible]
def frobeniusENormedAddCommMonoid {m n E : Type*} [Fintype m] [Fintype n]
    [NormedAddCommGroup E] : ENormedAddCommMonoid (Matrix m n E) :=
  @NormedAddCommGroup.toENormedAddCommMonoid (Matrix m n E) Matrix.frobeniusNormedAddCommGroup

/-- Completeness of finite matrices equipped with the Frobenius uniformity. -/
theorem frobeniusCompleteSpace {m n R : Type*} [Fintype m] [Fintype n]
    [NormedAddCommGroup R] [CompleteSpace R] :
    @CompleteSpace (Matrix m n R)
      (Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := R)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (m → n → R))

attribute [scoped instance]
  frobeniusInnerProductSpace
  frobeniusENormedAddCommMonoid
  frobeniusCompleteSpace

end FrobeniusScope

open scoped FrobeniusScope

/-! ### Section 1: Hilbert Frames, Găvruta $K$-Frames, and $(\Theta, \Theta^*)$-Frames -/

section KFrames

variable (𝕜 : Type*) {H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- A family `Φ : ι → H` in a Hilbert space `H` over `𝕜` is a `K`-frame for a bounded linear
operator `K : H →L[𝕜] H` with bounds `a₀, b₀ > 0` if `a₀ * ‖K.adjoint φ‖ ^ 2 ≤ ∑' k, ‖⟪Φ k, φ⟫‖ ^ 2`
and `∑' k, ‖⟪Φ k, φ⟫‖ ^ 2 ≤ b₀ * ‖φ‖ ^ 2` for all `φ : H`. -/
def IsKFrame (K : H →L[𝕜] H) (Φ : ι → H) (a₀ b₀ : ℝ) : Prop :=
  0 < a₀ ∧ 0 < b₀ ∧ ∀ φ : H,
    Summable (fun k ↦ ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) ∧
      a₀ * ‖K.adjoint φ‖ ^ 2 ≤ (∑' k, ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) ∧
      (∑' k, ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) ≤ b₀ * ‖φ‖ ^ 2

theorem isKFrame_def (K : H →L[𝕜] H) (Φ : ι → H) (a₀ b₀ : ℝ) :
    IsKFrame 𝕜 K Φ a₀ b₀ =
      (0 < a₀ ∧ 0 < b₀ ∧ ∀ φ : H,
        Summable (fun k ↦ ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) ∧
          a₀ * ‖K.adjoint φ‖ ^ 2 ≤ (∑' k, ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) ∧
          (∑' k, ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) ≤ b₀ * ‖φ‖ ^ 2) := rfl

@[simp, grind =]
theorem isKFrame_iff {K : H →L[𝕜] H} {Φ : ι → H} {a₀ b₀ : ℝ} :
    IsKFrame 𝕜 K Φ a₀ b₀ ↔
      0 < a₀ ∧ 0 < b₀ ∧ ∀ φ : H,
        Summable (fun k ↦ ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) ∧
          a₀ * ‖K.adjoint φ‖ ^ 2 ≤ (∑' k, ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) ∧
          (∑' k, ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) ≤ b₀ * ‖φ‖ ^ 2 := Iff.rfl

variable {𝕜}

theorem IsKFrame.pos_left {K : H →L[𝕜] H} {Φ : ι → H} {a₀ b₀ : ℝ}
    (h : IsKFrame 𝕜 K Φ a₀ b₀) : 0 < a₀ := h.1

theorem IsKFrame.pos_right {K : H →L[𝕜] H} {Φ : ι → H} {a₀ b₀ : ℝ}
    (h : IsKFrame 𝕜 K Φ a₀ b₀) : 0 < b₀ := h.2.1

theorem IsKFrame.summable {K : H →L[𝕜] H} {Φ : ι → H} {a₀ b₀ : ℝ}
    (h : IsKFrame 𝕜 K Φ a₀ b₀) (φ : H) : Summable (fun k ↦ ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) := (h.2.2 φ).1

theorem IsKFrame.lower_bound {K : H →L[𝕜] H} {Φ : ι → H} {a₀ b₀ : ℝ}
    (h : IsKFrame 𝕜 K Φ a₀ b₀) (φ : H) :
    a₀ * ‖K.adjoint φ‖ ^ 2 ≤ ∑' k, ‖⟪Φ k, φ⟫_𝕜‖ ^ 2 := (h.2.2 φ).2.1

theorem IsKFrame.upper_bound {K : H →L[𝕜] H} {Φ : ι → H} {a₀ b₀ : ℝ}
    (h : IsKFrame 𝕜 K Φ a₀ b₀) (φ : H) :
    (∑' k, ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) ≤ b₀ * ‖φ‖ ^ 2 := (h.2.2 φ).2.2

/-- Every `K`-frame with upper bound `b₀` is a `b₀`-Bessel family. -/
theorem IsKFrame.isBesselFamily {K : H →L[𝕜] H} {Φ : ι → H} {a₀ b₀ : ℝ}
    (h : IsKFrame 𝕜 K Φ a₀ b₀) : InnerProductSpace.IsBesselFamily 𝕜 Φ b₀ :=
  InnerProductSpace.isBesselFamily_iff.mpr ⟨h.pos_right.le, fun φ ↦ ⟨h.summable φ, h.upper_bound φ⟩⟩

private lemma one_adjoint_apply (φ : H) : ((1 : H →L[𝕜] H).adjoint φ) = φ := by
  rw [show (1 : H →L[𝕜] H) = ContinuousLinearMap.id 𝕜 H from rfl,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]

/-- Every ordinary Hilbert frame is a `1`-frame for the identity operator. -/
theorem isHilbertFrame_isKFrame_id {Φ : ι → H} {a₀ b₀ : ℝ}
    (h : InnerProductSpace.IsHilbertFrame 𝕜 Φ a₀ b₀) :
    IsKFrame 𝕜 (1 : H →L[𝕜] H) Φ a₀ b₀ := by
  rw [InnerProductSpace.isHilbertFrame_iff] at h
  refine ⟨h.1, h.1.trans_le h.2.1, fun φ ↦ ?_⟩
  simpa [one_adjoint_apply] using h.2.2 φ

/-- For `a₀ ≤ b₀`, a family is a `1`-frame for the identity operator iff it is a Hilbert frame. -/
theorem isKFrame_id_iff_of_le {Φ : ι → H} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) :
    IsKFrame 𝕜 (1 : H →L[𝕜] H) Φ a₀ b₀ ↔ InnerProductSpace.IsHilbertFrame 𝕜 Φ a₀ b₀ :=
  ⟨fun h ↦ InnerProductSpace.isHilbertFrame_iff.mpr ⟨h.1, hab, fun φ ↦ by
    simpa [one_adjoint_apply] using h.2.2 φ⟩, isHilbertFrame_isKFrame_id⟩

/-- On a nontrivial Hilbert space, a `1`-frame for the identity operator is equivalent to a
Hilbert frame. -/
theorem isKFrame_id_iff [Nontrivial H] {Φ : ι → H} {a₀ b₀ : ℝ} :
    IsKFrame 𝕜 (1 : H →L[𝕜] H) Φ a₀ b₀ ↔ InnerProductSpace.IsHilbertFrame 𝕜 Φ a₀ b₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ isHilbertFrame_isKFrame_id h⟩
  obtain ⟨φ, hφ⟩ := exists_ne (0 : H)
  have hφ_pos : 0 < ‖φ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ)
  have hle : a₀ * ‖φ‖ ^ 2 ≤ b₀ * ‖φ‖ ^ 2 := by
    have hl := h.lower_bound φ
    rw [one_adjoint_apply] at hl
    exact hl.trans (h.upper_bound φ)
  exact (isKFrame_id_iff_of_le (le_of_mul_le_mul_right hle hφ_pos)).mp h

variable (𝕜) in
/-- A family `Φ : ι → H` is a `(Θ, Θ^*)`-frame for a bounded linear operator `Θ : H →L[𝕜] H`
with bounds `a₀, b₀ > 0` if `a₀ * ‖Θ.adjoint φ‖ ^ 2 ≤ ∑' k, ‖⟪Φ k, φ⟫‖ ^ 2 ≤ b₀ * ‖Θ φ‖ ^ 2`
for all `φ : H`. -/
def IsThetaFrame (Θ : H →L[𝕜] H) (Φ : ι → H) (a₀ b₀ : ℝ) : Prop :=
  0 < a₀ ∧ 0 < b₀ ∧ ∀ φ : H,
    Summable (fun k ↦ ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) ∧
      a₀ * ‖Θ.adjoint φ‖ ^ 2 ≤ (∑' k, ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) ∧
      (∑' k, ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) ≤ b₀ * ‖Θ φ‖ ^ 2

theorem isThetaFrame_def (Θ : H →L[𝕜] H) (Φ : ι → H) (a₀ b₀ : ℝ) :
    IsThetaFrame 𝕜 Θ Φ a₀ b₀ =
      (0 < a₀ ∧ 0 < b₀ ∧ ∀ φ : H,
        Summable (fun k ↦ ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) ∧
          a₀ * ‖Θ.adjoint φ‖ ^ 2 ≤ (∑' k, ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) ∧
          (∑' k, ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) ≤ b₀ * ‖Θ φ‖ ^ 2) := rfl

@[simp, grind =]
theorem isThetaFrame_iff {Θ : H →L[𝕜] H} {Φ : ι → H} {a₀ b₀ : ℝ} :
    IsThetaFrame 𝕜 Θ Φ a₀ b₀ ↔
      0 < a₀ ∧ 0 < b₀ ∧ ∀ φ : H,
        Summable (fun k ↦ ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) ∧
          a₀ * ‖Θ.adjoint φ‖ ^ 2 ≤ (∑' k, ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) ∧
          (∑' k, ‖⟪Φ k, φ⟫_𝕜‖ ^ 2) ≤ b₀ * ‖Θ φ‖ ^ 2 := Iff.rfl

/-- Every `(Θ, Θ^*)`-frame for `Θ ≠ 0` is a `Θ`-frame with upper bound `b₀ * ‖Θ‖ ^ 2`. -/
theorem IsThetaFrame.isKFrame {Θ : H →L[𝕜] H} {Φ : ι → H} {a₀ b₀ : ℝ}
    (h : IsThetaFrame 𝕜 Θ Φ a₀ b₀) (hΘ : Θ ≠ 0) :
    IsKFrame 𝕜 Θ Φ a₀ (b₀ * ‖Θ‖ ^ 2) := by
  have hnorm : 0 < ‖Θ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hΘ)
  refine ⟨h.1, mul_pos h.2.1 hnorm, fun φ ↦ ⟨(h.2.2 φ).1, (h.2.2 φ).2.1, ?_⟩⟩
  calc ∑' k, ‖⟪Φ k, φ⟫_𝕜‖ ^ 2
      ≤ b₀ * ‖Θ φ‖ ^ 2 := (h.2.2 φ).2.2
    _ ≤ b₀ * (‖Θ‖ * ‖φ‖) ^ 2 := by
        have hb0 : 0 ≤ b₀ := h.2.1.le
        have hΘφ : ‖Θ φ‖ ≤ ‖Θ‖ * ‖φ‖ := Θ.le_opNorm φ
        gcongr
    _ = b₀ * ‖Θ‖ ^ 2 * ‖φ‖ ^ 2 := by ring

end KFrames

/-! ### Section 2.1: $L^2(G, \mathbb{C}^{n\times n})$, Matrix Inner Product, and Adjointability -/

section MatrixL2Space

private lemma frobenius_inner_def_eq {𝕜 E m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] (A B : Matrix m n E) :
    ⟪A, B⟫_𝕜 = ∑ i, ∑ j, ⟪A i j, B i j⟫_𝕜 := rfl

theorem frobenius_inner_eq_trace_conjTranspose_mul_eq {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] (A B : Matrix m n 𝕜) :
    ⟪A, B⟫_𝕜 = (Aᴴ * B).trace := by
  change (∑ i, ∑ j, ⟪A i j, B i j⟫_𝕜) = (Aᴴ * B).trace
  simp only [RCLike.inner_apply', Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, RCLike.star_def]
  exact Finset.sum_comm

variable {G : Type*} [MeasurableSpace G] {μ : Measure G} {n : ℕ}

/-- Entry coordinate projection `Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ` for the Frobenius norm. -/
def entryCLM (n : ℕ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm A i j)

@[simp, grind =]
theorem entryCLM_apply (n : ℕ) (i j : Fin n) (A : Matrix (Fin n) (Fin n) ℂ) :
    entryCLM n i j A = A i j := rfl

/-- Single-entry matrix embedding `ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ` for the Frobenius norm. -/
def singleMatCLM (n : ℕ) (i j : Fin n) : ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ Matrix.of fun i' j' ↦ if i' = i ∧ j' = j then z else 0
      map_add' := fun z₁ z₂ ↦ by
        ext i' j'; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun c z ↦ by
        ext i' j'; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp }
    1 (fun z ↦ by
      rw [one_mul, Matrix.frobenius_norm_def]
      change (∑ i' : Fin n, ∑ j' : Fin n,
          ‖(if i' = i ∧ j' = j then z else 0 : ℂ)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ‖z‖
      have hsum : (∑ i' : Fin n, ∑ j' : Fin n,
          ‖(if i' = i ∧ j' = j then z else 0 : ℂ)‖ ^ (2 : ℝ)) = ‖z‖ ^ (2 : ℝ) := by
        rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦ by
          simp [hi']) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
        rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hj'])
          (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
        simp
      rw [hsum, ← Real.rpow_mul (norm_nonneg z)]; norm_num)

@[simp, grind =]
theorem singleMatCLM_apply (n : ℕ) (i j : Fin n) (z : ℂ) (i' j' : Fin n) :
    singleMatCLM n i j z i' j' = if i' = i ∧ j' = j then z else 0 := rfl

/-- The `(i, j)`-th component of `f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ` in `Lp ℂ 2 μ`. -/
def entryLpCLM (μ : Measure G) (n : ℕ) (i j : Fin n) :
    Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (entryCLM n i j).compLpL 2 μ

/-- The `(i, j)`-th scalar `L²` entry of a matrix-valued `L²` function. -/
def entryLp (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (i j : Fin n) : Lp ℂ 2 μ :=
  entryLpCLM μ n i j f

theorem entryLp_def (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (i j : Fin n) :
    entryLp f i j = entryLpCLM μ n i j f := rfl

theorem coeFn_entryLp (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (i j : Fin n) :
    entryLp f i j =ᵐ[μ] fun x ↦ f x i j :=
  (entryCLM n i j).coeFn_compLp f

@[simp] theorem entryLp_zero (i j : Fin n) :
    entryLp (0 : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) i j = 0 := map_zero _
@[simp] theorem entryLp_add (f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (i j : Fin n) :
    entryLp (f + g) i j = entryLp f i j + entryLp g i j := map_add _ f g
@[simp] theorem entryLp_sub (f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (i j : Fin n) :
    entryLp (f - g) i j = entryLp f i j - entryLp g i j := map_sub _ f g
@[simp] theorem entryLp_neg (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (i j : Fin n) :
    entryLp (-f) i j = -entryLp f i j := map_neg _ f
@[simp] theorem entryLp_smul (c : ℂ) (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (i j : Fin n) :
    entryLp (c • f) i j = c • entryLp f i j := map_smul _ c f

/-- Assemble a matrix of scalar `L²` functions into `Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ`. -/
def ofEntryLp (F : Matrix (Fin n) (Fin n) (Lp ℂ 2 μ)) : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ :=
  ∑ i : Fin n, ∑ j : Fin n, (singleMatCLM n i j).compLpL 2 μ (F i j)

theorem ofEntryLp_def (F : Matrix (Fin n) (Fin n) (Lp ℂ 2 μ)) :
    ofEntryLp F = ∑ i : Fin n, ∑ j : Fin n, (singleMatCLM n i j).compLpL 2 μ (F i j) := rfl

@[simp]
theorem ofEntryLp_zero :
    ofEntryLp (0 : Matrix (Fin n) (Fin n) (Lp ℂ 2 μ)) = 0 := by
  simp only [ofEntryLp, Matrix.zero_apply, map_zero, Finset.sum_const_zero]

theorem ofEntryLp_add (F₁ F₂ : Matrix (Fin n) (Fin n) (Lp ℂ 2 μ)) :
    ofEntryLp (F₁ + F₂) = ofEntryLp F₁ + ofEntryLp F₂ := by
  simp only [ofEntryLp, Matrix.add_apply, map_add, Finset.sum_add_distrib]

theorem ofEntryLp_smul (c : ℂ) (F : Matrix (Fin n) (Fin n) (Lp ℂ 2 μ)) :
    ofEntryLp (c • F) = c • ofEntryLp F := by
  simp only [ofEntryLp, Matrix.smul_apply, map_smul, Finset.smul_sum]

theorem coeFn_ofEntryLp (F : Matrix (Fin n) (Fin n) (Lp ℂ 2 μ)) :
    ofEntryLp F =ᵐ[μ] fun x ↦ Matrix.of fun i j ↦ F i j x := by
  have hsum : ⇑(ofEntryLp F) =ᵐ[μ]
      fun x ↦ ∑ i : Fin n, ∑ j : Fin n, singleMatCLM n i j (F i j x) := by
    rw [ofEntryLp]
    have hfin : ∀ i : Fin n, ⇑(∑ j : Fin n, (singleMatCLM n i j).compLpL 2 μ (F i j)) =ᵐ[μ]
        fun x ↦ ∑ j : Fin n, singleMatCLM n i j (F i j x) := fun i ↦ by
      refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
      filter_upwards [ae_all_iff.mpr fun j ↦ (singleMatCLM n i j).coeFn_compLpL (F i j)] with x hx
      exact Finset.sum_congr rfl fun j _ ↦ hx j
    refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
    filter_upwards [ae_all_iff.mpr hfin] with x hx
    exact Finset.sum_congr rfl fun i _ ↦ hx i
  filter_upwards [hsum] with x hx
  rw [hx]; ext i' j'
  have hmat : (∑ i : Fin n, ∑ j : Fin n, singleMatCLM n i j (F i j x)) i' j' =
      ∑ i : Fin n, ∑ j : Fin n, singleMatCLM n i j (F i j x) i' j' := by
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Matrix.sum_apply i' j' _ _
  rw [hmat, Matrix.of_apply]
  simp only [singleMatCLM_apply]
  rw [Finset.sum_eq_single i' (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
    simp [Ne.symm hi]) (fun hi ↦ (hi (Finset.mem_univ i')).elim),
    Finset.sum_eq_single j' (fun j _ hj ↦ by simp [Ne.symm hj])
    (fun hj ↦ (hj (Finset.mem_univ j')).elim)]
  simp

theorem norm_ofEntryLp (F : Matrix (Fin n) (Fin n) (Lp ℂ 2 μ)) : ‖ofEntryLp F‖ = ‖F‖ := by
  have h1 : ‖ofEntryLp F‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖F i j‖ ^ 2 := by
    apply Complex.ofReal_injective
    have hL : ((‖ofEntryLp F‖ ^ 2 : ℝ) : ℂ) = ⟪ofEntryLp F, ofEntryLp F⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hR : ((∑ i : Fin n, ∑ j : Fin n, ‖F i j‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : Fin n, ∑ j : Fin n, ⟪F i j, F i j⟫_ℂ := by
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hL, hR, MeasureTheory.L2.inner_def]
    have hid : (fun x : G ↦ ⟪(ofEntryLp F) x, (ofEntryLp F) x⟫_ℂ) =ᵐ[μ]
        fun x : G ↦ ∑ i : Fin n, ∑ j : Fin n, ⟪F i j x, F i j x⟫_ℂ := by
      filter_upwards [coeFn_ofEntryLp F] with x hx
      rw [hx, frobenius_inner_def_eq]; rfl
    rw [integral_congr_ae hid, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      L2.integrable_inner (F i j) (F i j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ L2.integrable_inner (F i j) (F i j)]
    rfl
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsq : ‖ofEntryLp F‖ ^ 2 = (√(∑ i : Fin n, ∑ j : Fin n, ‖F i j‖ ^ (2 : ℝ))) ^ 2 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simpa only [Real.rpow_two] using h1
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq

/-- Assemble a matrix of `L²` scalar functions into `Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ`. -/
def ofEntryLpCLM (μ : Measure G) (n : ℕ) :
    Matrix (Fin n) (Fin n) (Lp ℂ 2 μ) →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ :=
  LinearMap.mkContinuous
    { toFun := ofEntryLp
      map_add' := ofEntryLp_add
      map_smul' := ofEntryLp_smul }
    1 (fun F ↦ by
      change ‖ofEntryLp F‖ ≤ 1 * ‖F‖
      rw [one_mul, norm_ofEntryLp])

@[simp, grind =]
theorem ofEntryLpCLM_apply (F : Matrix (Fin n) (Fin n) (Lp ℂ 2 μ)) :
    ofEntryLpCLM μ n F = ofEntryLp F := rfl

@[simp]
theorem entryLp_ofEntryLp (F : Matrix (Fin n) (Fin n) (Lp ℂ 2 μ)) (i j : Fin n) :
    entryLp (ofEntryLp F) i j = F i j := by
  ext1
  filter_upwards [coeFn_entryLp (ofEntryLp F) i j, coeFn_ofEntryLp F] with x h1 h2
  rw [h1, h2]; rfl

@[simp]
theorem ofEntryLp_entryLp (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    ofEntryLp (Matrix.of fun i j ↦ entryLp f i j) = f := by
  ext1
  filter_upwards [coeFn_ofEntryLp (Matrix.of fun i j ↦ entryLp f i j),
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (fun j ↦ coeFn_entryLp f i j)] with x h1 h2
  rw [h1]; ext i j; exact h2 i j

/-- Hilbert inner product of two matrix-valued `L²` functions in terms of their scalar entries. -/
theorem inner_eq_sum_inner_entryLp (f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    ⟪f, g⟫_ℂ = ∑ i : Fin n, ∑ j : Fin n, ⟪entryLp f i j, entryLp g i j⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def]
  have hid : (fun x : G ↦ ⟪f x, g x⟫_ℂ) =ᵐ[μ]
      fun x : G ↦ ∑ i : Fin n, ∑ j : Fin n, ⟪entryLp f i j x, entryLp g i j x⟫_ℂ := by
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (fun j ↦ coeFn_entryLp f i j),
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (fun j ↦ coeFn_entryLp g i j)] with x hxf hxg
    rw [frobenius_inner_def_eq]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hxf i j, hxg i j]
  rw [integral_congr_ae hid, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    L2.integrable_inner (entryLp f i j) (entryLp g i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ L2.integrable_inner (entryLp f i j) (entryLp g i j)]
  rfl

/-- Squared Frobenius `L²` norm equals the sum of squared `L²` norms of entries. -/
theorem norm_sq_eq_sum_norm_sq_entryLp (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    ‖f‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖entryLp f i j‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : ((∑ i : Fin n, ∑ j : Fin n, ‖entryLp f i j‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin n, ∑ j : Fin n, ⟪entryLp f i j, entryLp f i j⟫_ℂ := by
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h1, h2, inner_eq_sum_inner_entryLp]

/-- Bochner integrability of a matrix-valued function is equivalent to entrywise integrability. -/
theorem integrable_matrix_iff {f : G → Matrix (Fin n) (Fin n) ℂ} :
    Integrable f μ ↔ ∀ i j : Fin n, Integrable (fun x ↦ f x i j) μ := by
  refine ⟨fun hf i j ↦ (entryCLM n i j).integrable_comp hf, fun h ↦ ?_⟩
  have hsum : (fun x ↦ ∑ i : Fin n, ∑ j : Fin n, singleMatCLM n i j (f x i j)) = f := by
    ext x i' j'
    have hmat : (∑ i : Fin n, ∑ j : Fin n, singleMatCLM n i j (f x i j)) i' j' =
        ∑ i : Fin n, ∑ j : Fin n, singleMatCLM n i j (f x i j) i' j' := by
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Matrix.sum_apply i' j' _ _
    rw [hmat]
    simp only [singleMatCLM_apply]
    rw [Finset.sum_eq_single i' (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [Ne.symm hi]) (fun hi ↦ (hi (Finset.mem_univ i')).elim),
      Finset.sum_eq_single j' (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun hj ↦ (hj (Finset.mem_univ j')).elim)]
    simp
  rw [← hsum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (singleMatCLM n i j).integrable_comp (h i j)

/-- Entrywise evaluation of the Bochner integral of an integrable matrix-valued function. -/
theorem integral_matrix_apply {f : G → Matrix (Fin n) (Fin n) ℂ} (hf : Integrable f μ)
    (i j : Fin n) : (∫ x, f x ∂μ) i j = ∫ x, f x i j ∂μ :=
  ((entryCLM n i j).integral_comp_comm hf).symm

/-- The matrix-valued inner product `⟨f, g⟩ = ∫ x, f(x) g(x)^* dμ` on `L²(G, ℂ^{n×n})`. -/
def matrixInner (f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i k ↦ ∑ j : Fin n, ⟪entryLp g k j, entryLp f i j⟫_ℂ

theorem matrixInner_def (f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    matrixInner f g = Matrix.of fun i k ↦ ∑ j : Fin n, ⟪entryLp g k j, entryLp f i j⟫_ℂ := rfl

@[simp, grind =]
theorem matrixInner_apply (f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (i k : Fin n) :
    matrixInner f g i k = ∑ j : Fin n, ⟪entryLp g k j, entryLp f i j⟫_ℂ := rfl

/-- The matrix-valued inner product equals the Bochner integral `∫ x, f(x) * (g(x))ᴴ ∂μ`. -/
theorem matrixInner_eq_integral (f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    matrixInner f g = ∫ x, f x * (g x)ᴴ ∂μ := by
  have heq : ∀ i k : Fin n, (fun x ↦ ∑ j : Fin n, ⟪entryLp g k j x, entryLp f i j x⟫_ℂ) =ᵐ[μ]
      fun x ↦ (f x * (g x)ᴴ) i k := fun i k ↦ by
    filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (fun b ↦ coeFn_entryLp f a b),
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (fun b ↦ coeFn_entryLp g a b)] with x hxf hxg
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, RCLike.inner_apply']
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hxf i j, hxg k j, mul_comm]
  have hint : Integrable (fun x ↦ f x * (g x)ᴴ) μ := integrable_matrix_iff.mpr fun i k ↦
    (integrable_finsetSum _ fun j _ ↦
      L2.integrable_inner (entryLp g k j) (entryLp f i j)).congr (heq i k)
  ext i k
  rw [integral_matrix_apply hint i k, matrixInner_apply, ← integral_congr_ae (heq i k),
    integral_finsetSum _ fun j _ ↦ L2.integrable_inner (entryLp g k j) (entryLp f i j)]
  simp_rw [MeasureTheory.L2.inner_def]

/-- Trace of the matrix inner product recovers the Hilbert inner product `⟪g, f⟫_ℂ`. -/
theorem trace_matrixInner (f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    (matrixInner f g).trace = ⟪g, f⟫_ℂ := by
  rw [Matrix.trace, inner_eq_sum_inner_entryLp]
  simp only [Matrix.diag_apply, matrixInner_apply]

theorem inner_eq_trace_matrixInner (f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    ⟪f, g⟫_ℂ = (matrixInner g f).trace :=
  (trace_matrixInner g f).symm

theorem re_trace_matrixInner_self (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    RCLike.re (matrixInner f f).trace = ‖f‖ ^ 2 := by
  rw [trace_matrixInner, inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow]

@[simp]
theorem matrixInner_conjTranspose (f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    (matrixInner f g)ᴴ = matrixInner g f := by
  ext i k
  simp only [Matrix.conjTranspose_apply, matrixInner_apply, RCLike.star_def, map_sum,
    inner_conj_symm]

@[simp] theorem matrixInner_zero_left (g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    matrixInner 0 g = 0 := by ext i k; simp [matrixInner_apply]
@[simp] theorem matrixInner_zero_right (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    matrixInner f 0 = 0 := by ext i k; simp [matrixInner_apply]
theorem matrixInner_add_left (f₁ f₂ g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    matrixInner (f₁ + f₂) g = matrixInner f₁ g + matrixInner f₂ g := by
  ext i k; simp [matrixInner_apply, inner_add_right, Finset.sum_add_distrib]
theorem matrixInner_add_right (f g₁ g₂ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    matrixInner f (g₁ + g₂) = matrixInner f g₁ + matrixInner f g₂ := by
  ext i k; simp [matrixInner_apply, inner_add_left, Finset.sum_add_distrib]
theorem matrixInner_sub_left (f₁ f₂ g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    matrixInner (f₁ - f₂) g = matrixInner f₁ g - matrixInner f₂ g := by
  ext i k; simp [matrixInner_apply, inner_sub_right, Finset.sum_sub_distrib]
theorem matrixInner_sub_right (f g₁ g₂ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    matrixInner f (g₁ - g₂) = matrixInner f g₁ - matrixInner f g₂ := by
  ext i k; simp [matrixInner_apply, inner_sub_left, Finset.sum_sub_distrib]
theorem matrixInner_neg_left (f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    matrixInner (-f) g = -matrixInner f g := by ext i k; simp [matrixInner_apply]
theorem matrixInner_neg_right (f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    matrixInner f (-g) = -matrixInner f g := by ext i k; simp [matrixInner_apply]
theorem matrixInner_smul_left (c : ℂ) (f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    matrixInner (c • f) g = c • matrixInner f g := by
  ext i k; simp [matrixInner_apply, inner_smul_right, Finset.mul_sum]
theorem matrixInner_smul_right (c : ℂ) (f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    matrixInner f (c • g) = conj c • matrixInner f g := by
  ext i k; simp [matrixInner_apply, inner_smul_left, Finset.mul_sum]

theorem frobenius_norm_matrixInner_comm (f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    ‖matrixInner f g‖ = ‖matrixInner g f‖ := by
  rw [← matrixInner_conjTranspose f g, Matrix.frobenius_norm_conjTranspose]

/-- Cauchy–Schwarz bound for the Frobenius norm of `matrixInner`:
`‖matrixInner f g‖ ≤ ‖f‖ * ‖g‖`. -/
theorem frobenius_norm_matrixInner_le (f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    ‖matrixInner f g‖ ≤ ‖f‖ * ‖g‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg f) (norm_nonneg g))).mp ?_
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, mul_pow,
    norm_sq_eq_sum_norm_sq_entryLp f, norm_sq_eq_sum_norm_sq_entryLp g]
  have hrow : ∀ i k : Fin n, Complex.normSq (matrixInner f g i k) ≤
      (∑ j : Fin n, ‖entryLp f i j‖ ^ 2) * (∑ j : Fin n, ‖entryLp g k j‖ ^ 2) := fun i k ↦ by
    rw [Complex.normSq_eq_norm_sq, matrixInner_apply]
    have htri : ‖∑ j : Fin n, ⟪entryLp g k j, entryLp f i j⟫_ℂ‖ ≤
        ∑ j : Fin n, ‖entryLp f i j‖ * ‖entryLp g k j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [mul_comm]; exact norm_inner_le_norm _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
  calc ∑ i : Fin n, ∑ k : Fin n, Complex.normSq (matrixInner f g i k)
      ≤ ∑ i : Fin n, ∑ k : Fin n,
          (∑ j : Fin n, ‖entryLp f i j‖ ^ 2) * (∑ j : Fin n, ‖entryLp g k j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hrow i k
    _ = (∑ i : Fin n, ∑ j : Fin n, ‖entryLp f i j‖ ^ 2) *
          (∑ k : Fin n, ∑ j : Fin n, ‖entryLp g k j‖ ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Constant-matrix left multiplication `A * ·` on `Matrix (Fin n) (Fin n) ℂ` as a CLM. -/
def leftMulMatCLM (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ A * B, map_add' := mul_add A, map_smul' := Matrix.mul_smul A }
    ‖A‖ (Matrix.frobenius_norm_mul A)

@[simp, grind =]
theorem leftMulMatCLM_apply (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    leftMulMatCLM n A B = A * B := rfl

/-- Constant-matrix left multiplication `f ↦ A * f` on `Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ`. -/
def leftMulCLM (μ : Measure G) (A : Matrix (Fin n) (Fin n) ℂ) :
    Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ :=
  (leftMulMatCLM n A).compLpL 2 μ

theorem coeFn_leftMulCLM (A : Matrix (Fin n) (Fin n) ℂ) (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    leftMulCLM μ A f =ᵐ[μ] fun x ↦ A * f x :=
  (leftMulMatCLM n A).coeFn_compLp f

theorem norm_leftMulCLM_le (A : Matrix (Fin n) (Fin n) ℂ) : ‖leftMulCLM μ A‖ ≤ ‖A‖ :=
  (ContinuousLinearMap.norm_compLpL_le (leftMulMatCLM n A)).trans
    (LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _)

theorem matrixInner_leftMulCLM_left (A : Matrix (Fin n) (Fin n) ℂ)
    (f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    matrixInner (leftMulCLM μ A f) g = A * matrixInner f g := by
  rw [matrixInner_eq_integral, matrixInner_eq_integral]
  have hint : Integrable (fun x ↦ f x * (g x)ᴴ) μ := by
    refine integrable_matrix_iff.mpr fun i k ↦ ?_
    have hsum : (fun x ↦ ∑ j : Fin n, ⟪entryLp g k j x, entryLp f i j x⟫_ℂ) =ᵐ[μ]
        fun x ↦ (f x * (g x)ᴴ) i k := by
      filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (fun b ↦ coeFn_entryLp f a b),
        ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (fun b ↦ coeFn_entryLp g a b)] with x hxf hxg
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, RCLike.inner_apply']
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hxf i j, hxg k j, mul_comm]
    exact (integrable_finsetSum _ fun j _ ↦
      L2.integrable_inner (entryLp g k j) (entryLp f i j)).congr hsum
  calc ∫ x, (leftMulCLM μ A f) x * (g x)ᴴ ∂μ
      = ∫ x, leftMulMatCLM n A (f x * (g x)ᴴ) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [coeFn_leftMulCLM A f] with x hx
          rw [hx, leftMulMatCLM_apply, Matrix.mul_assoc]
    _ = A * ∫ x, f x * (g x)ᴴ ∂μ := (leftMulMatCLM n A).integral_comp_comm hint

@[simp]
theorem leftMulCLM_zero : leftMulCLM μ (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  ext1 f; ext1
  filter_upwards [coeFn_leftMulCLM (0 : Matrix (Fin n) (Fin n) ℂ) f,
    Lp.coeFn_zero (Matrix (Fin n) (Fin n) ℂ) 2 μ] with x h1 h2
  change (leftMulCLM μ (0 : Matrix (Fin n) (Fin n) ℂ) f) x =
    (0 : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) x
  rw [h1, h2, Pi.zero_apply, zero_mul]

@[simp]
theorem leftMulCLM_one :
    leftMulCLM μ (1 : Matrix (Fin n) (Fin n) ℂ) =
      ContinuousLinearMap.id ℂ (Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) := by
  ext1 f; ext1
  filter_upwards [coeFn_leftMulCLM (1 : Matrix (Fin n) (Fin n) ℂ) f] with x h; simp [h]

theorem leftMulCLM_add (A B : Matrix (Fin n) (Fin n) ℂ) :
    leftMulCLM μ (A + B) = leftMulCLM μ A + leftMulCLM μ B := by
  ext1 f; ext1
  filter_upwards [coeFn_leftMulCLM (A + B) f,
    Lp.coeFn_add (leftMulCLM μ A f) (leftMulCLM μ B f),
    coeFn_leftMulCLM A f, coeFn_leftMulCLM B f] with x h1 h2 h3 h4
  change (leftMulCLM μ (A + B) f) x = (leftMulCLM μ A f + leftMulCLM μ B f) x
  rw [h1, h2, Pi.add_apply, h3, h4, add_mul]

theorem leftMulCLM_smul (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    leftMulCLM μ (c • A) = c • leftMulCLM μ A := by
  ext1 f; ext1
  filter_upwards [coeFn_leftMulCLM (c • A) f,
    Lp.coeFn_smul c (leftMulCLM μ A f), coeFn_leftMulCLM A f] with x h1 h2 h3
  change (leftMulCLM μ (c • A) f) x = (c • leftMulCLM μ A f) x
  rw [h1, h2, Pi.smul_apply, h3, Matrix.smul_mul]

theorem leftMulCLM_mul (A B : Matrix (Fin n) (Fin n) ℂ) :
    leftMulCLM μ (A * B) = leftMulCLM μ A ∘L leftMulCLM μ B := by
  ext1 f; ext1
  filter_upwards [coeFn_leftMulCLM (A * B) f,
    coeFn_leftMulCLM A (leftMulCLM μ B f), coeFn_leftMulCLM B f] with x h1 h2 h3
  simp [h1, h2, h3, Matrix.mul_assoc]

@[simp]
theorem adjoint_leftMulCLM (A : Matrix (Fin n) (Fin n) ℂ) :
    (leftMulCLM μ A).adjoint = leftMulCLM μ Aᴴ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  calc ⟪leftMulCLM μ Aᴴ f, g⟫_ℂ
      = conj ⟪g, leftMulCLM μ Aᴴ f⟫_ℂ := (inner_conj_symm _ _).symm
    _ = conj (matrixInner (leftMulCLM μ Aᴴ f) g).trace := by rw [trace_matrixInner]
    _ = (matrixInner (leftMulCLM μ Aᴴ f) g)ᴴ.trace := (Matrix.trace_conjTranspose _).symm
    _ = (Aᴴ * matrixInner f g)ᴴ.trace := by rw [matrixInner_leftMulCLM_left]
    _ = (matrixInner g f * A).trace := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, matrixInner_conjTranspose]
    _ = (A * matrixInner g f).trace := Matrix.trace_mul_comm _ _
    _ = (matrixInner (leftMulCLM μ A g) f).trace := by rw [matrixInner_leftMulCLM_left]
    _ = ⟪f, leftMulCLM μ A g⟫_ℂ := trace_matrixInner _ _

/-- Constant-matrix right multiplication `· * A` on `Matrix (Fin n) (Fin n) ℂ` as a CLM. -/
def rightMulMatCLM (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ B * A, map_add' := fun B₁ B₂ ↦ add_mul B₁ B₂ A
      map_smul' := fun c B ↦ Matrix.smul_mul c B A }
    ‖A‖ (fun B ↦ (Matrix.frobenius_norm_mul B A).trans_eq (mul_comm _ _))

@[simp, grind =]
theorem rightMulMatCLM_apply (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    rightMulMatCLM n A B = B * A := rfl

/-- Constant-matrix right multiplication `f ↦ f * A` on `Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ`. -/
def rightMulCLM (μ : Measure G) (A : Matrix (Fin n) (Fin n) ℂ) :
    Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ :=
  (rightMulMatCLM n A).compLpL 2 μ

theorem coeFn_rightMulCLM (A : Matrix (Fin n) (Fin n) ℂ) (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    rightMulCLM μ A f =ᵐ[μ] fun x ↦ f x * A :=
  (rightMulMatCLM n A).coeFn_compLp f

theorem matrixInner_rightMulCLM_left (A : Matrix (Fin n) (Fin n) ℂ)
    (f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    matrixInner (rightMulCLM μ A f) g = matrixInner f (rightMulCLM μ Aᴴ g) := by
  rw [matrixInner_eq_integral, matrixInner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_rightMulCLM A f, coeFn_rightMulCLM Aᴴ g] with x h1 h2
  rw [h1, h2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- A bounded linear operator `T` on `Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ` is **adjointable with
respect to the matrix-valued inner product** if `⟨T f, g⟩ = ⟨f, T^* g⟩` for all `f, g`. -/
def IsMatrixInnerAdjointable
    (T : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) : Prop :=
  ∀ f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ, matrixInner (T f) g = matrixInner f (T.adjoint g)

theorem isMatrixInnerAdjointable_def
    (T : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    IsMatrixInnerAdjointable T =
      (∀ f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ,
        matrixInner (T f) g = matrixInner f (T.adjoint g)) := rfl

@[simp, grind =]
theorem isMatrixInnerAdjointable_iff
    {T : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ} :
    IsMatrixInnerAdjointable T ↔
      ∀ f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ,
        matrixInner (T f) g = matrixInner f (T.adjoint g) := Iff.rfl

/-- An operator is matrix-inner-product adjointable iff there exists any `S` satisfying
`matrixInner (T f) g = matrixInner f (S g)` (and in that case `S = T.adjoint`). -/
theorem isMatrixInnerAdjointable_iff_exists
    {T : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ} :
    IsMatrixInnerAdjointable T ↔
      ∃ S : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ,
        ∀ f g : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ, matrixInner (T f) g = matrixInner f (S g) := by
  refine ⟨fun h ↦ ⟨T.adjoint, h⟩, fun ⟨S, hS⟩ ↦ ?_⟩
  rw [isMatrixInnerAdjointable_iff]
  intro f g
  have hS_eq : S = T.adjoint := (ContinuousLinearMap.eq_adjoint_iff S T).2 fun a b ↦ by
    rw [inner_eq_trace_matrixInner, inner_eq_trace_matrixInner, hS b a,
      ← matrixInner_conjTranspose, Matrix.trace_conjTranspose,
      ← matrixInner_conjTranspose, Matrix.trace_conjTranspose]
  rw [← hS_eq]; exact hS f g

theorem isMatrixInnerAdjointable_id :
    IsMatrixInnerAdjointable
      (ContinuousLinearMap.id ℂ (Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)) := by
  rw [isMatrixInnerAdjointable_iff]
  intro f g; simp [ContinuousLinearMap.adjoint_id]

theorem isMatrixInnerAdjointable_rightMulCLM (A : Matrix (Fin n) (Fin n) ℂ) :
    IsMatrixInnerAdjointable (rightMulCLM μ A) :=
  isMatrixInnerAdjointable_iff_exists.mpr
    ⟨rightMulCLM μ Aᴴ, fun f g ↦ matrixInner_rightMulCLM_left A f g⟩

@[simp]
theorem adjoint_rightMulCLM (A : Matrix (Fin n) (Fin n) ℂ) :
    (rightMulCLM μ A).adjoint = rightMulCLM μ Aᴴ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [inner_eq_trace_matrixInner, inner_eq_trace_matrixInner, matrixInner_rightMulCLM_left A g f]

theorem IsMatrixInnerAdjointable.adjoint
    {T : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ}
    (hT : IsMatrixInnerAdjointable T) : IsMatrixInnerAdjointable T.adjoint := by
  rw [isMatrixInnerAdjointable_iff] at hT ⊢
  intro f g
  have h1 := congrArg Matrix.conjTranspose (hT g f)
  simpa only [matrixInner_conjTranspose, ContinuousLinearMap.adjoint_adjoint] using h1.symm

theorem IsMatrixInnerAdjointable.comp
    {T₁ T₂ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ}
    (h₁ : IsMatrixInnerAdjointable T₁) (h₂ : IsMatrixInnerAdjointable T₂) :
    IsMatrixInnerAdjointable (T₁ ∘L T₂) := by
  rw [isMatrixInnerAdjointable_iff] at h₁ h₂ ⊢
  intro f g
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply, h₁, h₂]

theorem IsMatrixInnerAdjointable.add
    {T₁ T₂ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ}
    (h₁ : IsMatrixInnerAdjointable T₁) (h₂ : IsMatrixInnerAdjointable T₂) :
    IsMatrixInnerAdjointable (T₁ + T₂) := by
  rw [isMatrixInnerAdjointable_iff] at h₁ h₂ ⊢
  intro f g
  simp only [add_apply, map_add, matrixInner_add_left,
    matrixInner_add_right, h₁ f g, h₂ f g]

theorem IsMatrixInnerAdjointable.smul (c : ℂ)
    {T : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ}
    (hT : IsMatrixInnerAdjointable T) : IsMatrixInnerAdjointable (c • T) := by
  rw [isMatrixInnerAdjointable_iff] at hT ⊢
  intro f g
  have hadj : (c • T).adjoint = star c • T.adjoint :=
    map_smulₛₗ ContinuousLinearMap.adjoint c T
  simp only [smul_apply, hadj, matrixInner_smul_left, matrixInner_smul_right,
    RCLike.star_def, RCLike.conj_conj, hT f g]

/-- Trace characterization of hyponormality on `Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ`:
`U.IsHyponormal` iff `tr ⟨U U^* f, f⟩ ≤ tr ⟨U^* U f, f⟩` for all `f`. -/
theorem isHyponormal_iff_re_trace_matrixInner
    (U : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    U.IsHyponormal ↔ ∀ f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ,
      RCLike.re (matrixInner (U (U.adjoint f)) f).trace ≤
        RCLike.re (matrixInner (U.adjoint (U f)) f).trace := by
  rw [ContinuousLinearMap.isHyponormal_iff_norm_adjoint_le]
  refine forall_congr' fun f ↦ ?_
  have hL : RCLike.re (matrixInner (U (U.adjoint f)) f).trace = ‖U.adjoint f‖ ^ 2 := by
    rw [trace_matrixInner, ← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K,
      RCLike.re_ofReal_pow]
  have hR : RCLike.re (matrixInner (U.adjoint (U f)) f).trace = ‖U f‖ ^ 2 := by
    rw [trace_matrixInner, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
      RCLike.re_ofReal_pow]
  rw [hL, hR]
  exact ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
    fun h ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h⟩

end MatrixL2Space

end Papers.arxiv_2209_08551

end
