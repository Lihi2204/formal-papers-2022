/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Hirokawa, "Can quantum Rabi model
   with A^2-term avoid no-go theorem for spontaneous SUSY breaking?", arXiv:2209.04546 (v3),
   https://arxiv.org/abs/2209.04546. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.UnboundedOperator.HeisenbergAlgebra
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Spin-1/2 Pauli Algebra and 1-Mode Boson Schwartz Operators

Canonical spin-1/2 Pauli operators and 1-mode bosonic annihilation, creation, number, and field
operators on the Schwartz core `𝓢(ℝ, ℂ) ⊂ L²(ℝ; ℂ)` and composite Hilbert space
`WithLp 2 (L²(ℝ; ℂ) × L²(ℝ; ℂ))`.

## Main declarations

* `Papers.«arxiv-2209.04546».BosonHilbert`, `Papers.«arxiv-2209.04546».RabiHilbert`: canonical
  1-mode boson Hilbert space `Lp ℂ 2 volume` and composite atom–boson Hilbert space.
* `Papers.«arxiv-2209.04546».pauliXMat`, `pauliYMat`, `pauliZMat`, `sigmaPlusMat`,
  `sigmaMinusMat`: Pauli and spin ladder matrices via `TauCeti.pauli`.
* `Papers.«arxiv-2209.04546».spinTensorOp`, `sigmaXOp`, `sigmaZOp`, `sigmaPlusOp`,
  `sigmaMinusOp`: bounded block operators on `RabiHilbert`.
* `Papers.«arxiv-2209.04546».schwartzSubmodule`, `schwartzSpinSubmodule`,
  `dense_schwartzSubmodule`, `dense_schwartzSpinSubmodule`: dense Schwartz cores.
* `Papers.«arxiv-2209.04546».annihilationSchwartz`, `creationSchwartz`,
  `bosonNumberHalfSchwartz`, `bosonFieldSchwartz`, `bosonFieldSqSchwartz`: bosonic operators on
  `𝓢(ℝ, ℂ)`.

## Source correspondence

* `hirokawa_comment_rev2.tex` (`arXiv:2209.04546v3`):
  lines 103–128 ($\sigma_\pm$, Pauli matrices, $a, a^\dagger, a^\dagger a + 1/2, a + a^\dagger$).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory SchwartzMap
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2209_04546

/-! ### 1. Hilbert Spaces and Spin-1/2 Pauli Algebra -/

/-- Canonical 1-mode boson Hilbert space `L²(ℝ; ℂ)`. -/
abbrev BosonHilbert : Type := Lp ℂ 2 (volume : Measure ℝ)

/-- Canonical composite 2-level atom and 1-mode boson Hilbert space `ℂ² ⊗ L²(ℝ; ℂ)`. -/
abbrev RabiHilbert : Type := WithLp 2 (BosonHilbert × BosonHilbert)

private lemma rabiHilbert_ext {ψ φ : RabiHilbert} (h1 : ψ.fst = φ.fst) (h2 : ψ.snd = φ.snd) :
    ψ = φ :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Pauli matrix `σₓ` constructed from `TauCeti.pauli`. -/
def pauliXMat : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- Pauli matrix `σ_y` constructed from `TauCeti.pauli`. -/
def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- Pauli matrix `σ_z` constructed from `TauCeti.pauli`. -/
def pauliZMat : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

/-- Spin creation operator `σ₊ := (1 / 2) * (σₓ + i σ_y)`. -/
def sigmaPlusMat : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (pauliXMat + Complex.I • pauliYMat)

/-- Spin annihilation operator `σ₋ := (1 / 2) * (σₓ - i σ_y)`. -/
def sigmaMinusMat : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (pauliXMat - Complex.I • pauliYMat)

theorem pauliXMat_def : pauliXMat = TauCeti.pauli ![1, 0, 0] := by rfl
theorem pauliYMat_def : pauliYMat = TauCeti.pauli ![0, 1, 0] := by rfl
theorem pauliZMat_def : pauliZMat = TauCeti.pauli ![0, 0, 1] := by rfl

theorem sigmaPlusMat_def :
    sigmaPlusMat = (1 / 2 : ℂ) • (pauliXMat + Complex.I • pauliYMat) := by rfl

theorem sigmaMinusMat_def :
    sigmaMinusMat = (1 / 2 : ℂ) • (pauliXMat - Complex.I • pauliYMat) := by rfl

@[simp]
theorem pauliXMat_eq : pauliXMat = !![(0 : ℂ), 1; 1, 0] := by
  rw [pauliXMat_def, TauCeti.pauli_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem pauliYMat_eq : pauliYMat = !![(0 : ℂ), -Complex.I; Complex.I, 0] := by
  rw [pauliYMat_def, TauCeti.pauli_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem pauliZMat_eq : pauliZMat = !![(1 : ℂ), 0; 0, -1] := by
  rw [pauliZMat_def, TauCeti.pauli_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem sigmaPlusMat_eq : sigmaPlusMat = !![(0 : ℂ), 1; 0, 0] := by
  rw [sigmaPlusMat_def, pauliXMat_eq, pauliYMat_eq]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

@[simp]
theorem sigmaMinusMat_eq : sigmaMinusMat = !![(0 : ℂ), 0; 1, 0] := by
  rw [sigmaMinusMat_def, pauliXMat_eq, pauliYMat_eq]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

theorem pauliXMat_sq : pauliXMat * pauliXMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem pauliZMat_sq : pauliZMat * pauliZMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem sigmaPlusMat_add_sigmaMinusMat : sigmaPlusMat + sigmaMinusMat = pauliXMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem sigmaPlusMat_mul_sigmaPlusMat : sigmaPlusMat * sigmaPlusMat = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem sigmaMinusMat_mul_sigmaMinusMat : sigmaMinusMat * sigmaMinusMat = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem sigmaPlusMat_conjTranspose : sigmaPlusMatᴴ = sigmaMinusMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

theorem sigmaMinusMat_conjTranspose : sigmaMinusMatᴴ = sigmaPlusMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- Lift a `2 × 2` spin matrix `M` and a bounded boson operator `T` to `M ⊗ T` on
`RabiHilbert`. -/
def spinTensorOp (M : Matrix (Fin 2) (Fin 2) ℂ) (T : BosonHilbert →L[ℂ] BosonHilbert) :
    RabiHilbert →L[ℂ] RabiHilbert :=
  ContinuousLinearMap.blockOp (M 0 0 • T) (M 0 1 • T) (M 1 0 • T) (M 1 1 • T)

theorem spinTensorOp_def (M : Matrix (Fin 2) (Fin 2) ℂ)
    (T : BosonHilbert →L[ℂ] BosonHilbert) :
    spinTensorOp M T =
      ContinuousLinearMap.blockOp (M 0 0 • T) (M 0 1 • T) (M 1 0 • T) (M 1 1 • T) := by rfl

@[simp]
theorem spinTensorOp_apply (M : Matrix (Fin 2) (Fin 2) ℂ)
    (T : BosonHilbert →L[ℂ] BosonHilbert) (ψ : RabiHilbert) :
    spinTensorOp M T ψ =
      WithLp.toLp 2 (M 0 0 • T ψ.fst + M 0 1 • T ψ.snd,
        M 1 0 • T ψ.fst + M 1 1 • T ψ.snd) := by rfl

@[simp]
theorem spinTensorOp_one_one :
    spinTensorOp (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : BosonHilbert →L[ℂ] BosonHilbert) = 1 := by
  refine ContinuousLinearMap.ext fun ψ ↦ rabiHilbert_ext ?_ ?_
  · simp
  · simp

theorem spinTensorOp_comp (M N : Matrix (Fin 2) (Fin 2) ℂ)
    (S T : BosonHilbert →L[ℂ] BosonHilbert) :
    spinTensorOp M S ∘L spinTensorOp N T = spinTensorOp (M * N) (S ∘L T) := by
  refine ContinuousLinearMap.ext fun ψ ↦ rabiHilbert_ext ?_ ?_ <;>
  · simp only [ContinuousLinearMap.comp_apply, spinTensorOp_apply, WithLp.toLp_fst,
      WithLp.toLp_snd, map_add, map_smul, smul_add, smul_smul, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, add_smul]
    abel

theorem spinTensorOp_add_mat (M N : Matrix (Fin 2) (Fin 2) ℂ)
    (T : BosonHilbert →L[ℂ] BosonHilbert) :
    spinTensorOp (M + N) T = spinTensorOp M T + spinTensorOp N T := by
  refine ContinuousLinearMap.ext fun ψ ↦ rabiHilbert_ext ?_ ?_ <;>
  · simp only [spinTensorOp_apply, Matrix.add_apply, add_smul, add_apply, WithLp.ofLp_add,
      WithLp.fst, WithLp.snd, Prod.fst_add, Prod.snd_add]
    abel

theorem spinTensorOp_smul_mat (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (T : BosonHilbert →L[ℂ] BosonHilbert) :
    spinTensorOp (c • M) T = c • spinTensorOp M T := by
  refine ContinuousLinearMap.ext fun ψ ↦ rabiHilbert_ext ?_ ?_ <;>
  · simp [smul_add, smul_smul]

theorem spinTensorOp_adjoint (M : Matrix (Fin 2) (Fin 2) ℂ)
    (T : BosonHilbert →L[ℂ] BosonHilbert) :
    (spinTensorOp M T).adjoint = spinTensorOp Mᴴ T.adjoint := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  simp only [spinTensorOp_apply, WithLp.prod_inner_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Matrix.conjTranspose_apply,
    ContinuousLinearMap.adjoint_inner_left, RCLike.star_def, Complex.conj_conj]
  change (M 0 0 * ⟪x.fst, T y.fst⟫_ℂ + M 1 0 * ⟪x.snd, T y.fst⟫_ℂ) +
      (M 0 1 * ⟪x.fst, T y.snd⟫_ℂ + M 1 1 * ⟪x.snd, T y.snd⟫_ℂ) =
    (M 0 0 * ⟪x.fst, T y.fst⟫_ℂ + M 0 1 * ⟪x.fst, T y.snd⟫_ℂ) +
      (M 1 0 * ⟪x.snd, T y.fst⟫_ℂ + M 1 1 * ⟪x.snd, T y.snd⟫_ℂ)
  ring

/-- Bounded Pauli `σₓ ⊗ I` operator on `RabiHilbert`. -/
def sigmaXOp : RabiHilbert →L[ℂ] RabiHilbert :=
  spinTensorOp pauliXMat 1

/-- Bounded Pauli `σ_z ⊗ I` operator on `RabiHilbert`. -/
def sigmaZOp : RabiHilbert →L[ℂ] RabiHilbert :=
  spinTensorOp pauliZMat 1

/-- Bounded spin-raising operator `σ₊ ⊗ I` on `RabiHilbert`. -/
def sigmaPlusOp : RabiHilbert →L[ℂ] RabiHilbert :=
  spinTensorOp sigmaPlusMat 1

/-- Bounded spin-lowering operator `σ₋ ⊗ I` on `RabiHilbert`. -/
def sigmaMinusOp : RabiHilbert →L[ℂ] RabiHilbert :=
  spinTensorOp sigmaMinusMat 1

theorem sigmaXOp_def : sigmaXOp = spinTensorOp pauliXMat 1 := by rfl
theorem sigmaZOp_def : sigmaZOp = spinTensorOp pauliZMat 1 := by rfl
theorem sigmaPlusOp_def : sigmaPlusOp = spinTensorOp sigmaPlusMat 1 := by rfl
theorem sigmaMinusOp_def : sigmaMinusOp = spinTensorOp sigmaMinusMat 1 := by rfl

@[simp]
theorem sigmaXOp_apply (ψ : RabiHilbert) :
    sigmaXOp ψ = WithLp.toLp 2 (ψ.snd, ψ.fst) := by
  refine rabiHilbert_ext ?_ ?_ <;> simp [sigmaXOp_def]

@[simp]
theorem sigmaZOp_apply (ψ : RabiHilbert) :
    sigmaZOp ψ = WithLp.toLp 2 (ψ.fst, -ψ.snd) := by
  refine rabiHilbert_ext ?_ ?_ <;> simp [sigmaZOp_def]

@[simp]
theorem sigmaPlusOp_apply (ψ : RabiHilbert) :
    sigmaPlusOp ψ = WithLp.toLp 2 (ψ.snd, 0) := by
  refine rabiHilbert_ext ?_ ?_ <;> simp [sigmaPlusOp_def]

@[simp]
theorem sigmaMinusOp_apply (ψ : RabiHilbert) :
    sigmaMinusOp ψ = WithLp.toLp 2 (0, ψ.fst) := by
  refine rabiHilbert_ext ?_ ?_ <;> simp [sigmaMinusOp_def]

theorem isSelfAdjoint_sigmaXOp : IsSelfAdjoint sigmaXOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp [WithLp.prod_inner_apply]
  ring

theorem isSelfAdjoint_sigmaZOp : IsSelfAdjoint sigmaZOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp [WithLp.prod_inner_apply]

theorem sigmaXOp_mul_sigmaXOp : sigmaXOp * sigmaXOp = 1 := by
  refine ContinuousLinearMap.ext fun ψ ↦ rabiHilbert_ext ?_ ?_ <;> simp

theorem sigmaZOp_mul_sigmaZOp : sigmaZOp * sigmaZOp = 1 := by
  refine ContinuousLinearMap.ext fun ψ ↦ rabiHilbert_ext ?_ ?_ <;> simp

theorem sigmaPlusOp_add_sigmaMinusOp : sigmaPlusOp + sigmaMinusOp = sigmaXOp := by
  refine ContinuousLinearMap.ext fun ψ ↦ rabiHilbert_ext ?_ ?_ <;> simp

theorem adjoint_sigmaPlusOp : sigmaPlusOp.adjoint = sigmaMinusOp := by
  rw [sigmaPlusOp_def, spinTensorOp_adjoint, sigmaPlusMat_conjTranspose, sigmaMinusOp_def]
  congr 1
  exact ContinuousLinearMap.adjoint_id

theorem adjoint_sigmaMinusOp : sigmaMinusOp.adjoint = sigmaPlusOp := by
  rw [← adjoint_sigmaPlusOp, ContinuousLinearMap.adjoint_adjoint]

/-! ### 2. Schwartz Core and Bosonic Creation/Annihilation Operators -/

/-- Canonical embedding of `𝓢(ℝ, ℂ)` into `BosonHilbert` is injective. -/
theorem toLp_schwartz_injective :
    Function.Injective (fun f : 𝓢(ℝ, ℂ) ↦ (f.toLp 2 (volume : Measure ℝ) : BosonHilbert)) := by
  intro f g hfg
  have hae : (f : ℝ → ℂ) =ᵐ[volume] g := by
    filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume, Lp.ext_iff.mp hfg] with x hf hg h
    exact hf.symm.trans (h.trans hg)
  have hzero : volume {x : ℝ | f x ≠ g x} = 0 := ae_iff.mp hae
  have hopen : IsOpen {x : ℝ | f x ≠ g x} := isOpen_ne_fun f.continuous g.continuous
  refine SchwartzMap.ext fun x ↦ by_contra fun hne ↦ ?_
  exact hopen.measure_ne_zero volume ⟨x, hne⟩ hzero

/-- The dense Schwartz subspace inside `BosonHilbert`. -/
def schwartzSubmodule : Submodule ℂ BosonHilbert :=
  LinearMap.range (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume : 𝓢(ℝ, ℂ) →ₗ[ℂ] BosonHilbert)

theorem schwartzSubmodule_def :
    schwartzSubmodule =
      LinearMap.range (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume : 𝓢(ℝ, ℂ) →ₗ[ℂ] BosonHilbert) :=
  by rfl

@[simp]
theorem mem_schwartzSubmodule_iff {ψ : BosonHilbert} :
    ψ ∈ schwartzSubmodule ↔ ∃ f : 𝓢(ℝ, ℂ), f.toLp 2 volume = ψ := by
  simp [schwartzSubmodule_def, SchwartzMap.toLpCLM_apply]

theorem dense_schwartzSubmodule : Dense (schwartzSubmodule : Set BosonHilbert) := by
  rw [dense_iff_closure_eq]
  refine Set.eq_univ_of_forall fun ψ ↦ ?_
  have h := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top ψ
  have heq : (schwartzSubmodule : Set BosonHilbert) =
      Set.range ⇑(SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) := by
    ext x
    simp only [SetLike.mem_coe, mem_schwartzSubmodule_iff, Set.mem_range,
      SchwartzMap.toLpCLM_apply]
  rwa [heq]

/-- The dense two-component Schwartz spinor subspace inside `RabiHilbert`. -/
def schwartzSpinSubmodule : Submodule ℂ RabiHilbert :=
  (schwartzSubmodule.prod schwartzSubmodule).comap
    (WithLp.linearEquiv 2 ℂ (BosonHilbert × BosonHilbert)).toLinearMap

theorem schwartzSpinSubmodule_def :
    schwartzSpinSubmodule =
      (schwartzSubmodule.prod schwartzSubmodule).comap
        (WithLp.linearEquiv 2 ℂ (BosonHilbert × BosonHilbert)).toLinearMap := by rfl

@[simp]
theorem mem_schwartzSpinSubmodule_iff {ψ : RabiHilbert} :
    ψ ∈ schwartzSpinSubmodule ↔
      ∃ f g : 𝓢(ℝ, ℂ), ψ = WithLp.toLp 2 (f.toLp 2 volume, g.toLp 2 volume) := by
  simp only [schwartzSpinSubmodule_def, Submodule.mem_comap, LinearEquiv.coe_coe,
    WithLp.linearEquiv_apply, Submodule.mem_prod, mem_schwartzSubmodule_iff]
  constructor
  · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    exact ⟨f, g, rabiHilbert_ext hf.symm hg.symm⟩
  · rintro ⟨f, g, rfl⟩
    exact ⟨⟨f, rfl⟩, ⟨g, rfl⟩⟩

theorem dense_schwartzSpinSubmodule : Dense (schwartzSpinSubmodule : Set RabiHilbert) := by
  rw [Metric.dense_iff]
  intro ψ r hr
  obtain ⟨u, hu, hfu⟩ := Metric.mem_closure_iff.mp
    (dense_schwartzSubmodule.closure_eq ▸ Set.mem_univ ψ.fst) (r / 2) (by positivity)
  rw [SetLike.mem_coe, mem_schwartzSubmodule_iff] at hu
  obtain ⟨f, rfl⟩ := hu
  obtain ⟨v, hv, hgv⟩ := Metric.mem_closure_iff.mp
    (dense_schwartzSubmodule.closure_eq ▸ Set.mem_univ ψ.snd) (r / 2) (by positivity)
  rw [SetLike.mem_coe, mem_schwartzSubmodule_iff] at hv
  obtain ⟨g, rfl⟩ := hv
  refine ⟨WithLp.toLp 2 (f.toLp 2 volume, g.toLp 2 volume), ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, show WithLp.toLp 2 (f.toLp 2 volume, g.toLp 2 volume) - ψ =
        WithLp.toLp 2 (f.toLp 2 volume - ψ.fst, g.toLp 2 volume - ψ.snd) from
      rabiHilbert_ext (by simp) (by simp)]
    have hnorm : ‖WithLp.toLp 2 (f.toLp 2 volume - ψ.fst, g.toLp 2 volume - ψ.snd)‖ ≤
        ‖f.toLp 2 volume - ψ.fst‖ + ‖g.toLp 2 volume - ψ.snd‖ := by
      simp only [WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by
        nlinarith [norm_nonneg (f.toLp 2 volume - ψ.fst), norm_nonneg (g.toLp 2 volume - ψ.snd)]⟩
    rw [dist_eq_norm, norm_sub_rev] at hfu hgv
    linarith
  · exact mem_schwartzSpinSubmodule_iff.mpr ⟨f, g, rfl⟩

/-- 1-mode bosonic annihilation operator `a = (1 / √2)(q + i p)` on `𝓢(ℝ, ℂ)`. -/
def annihilationSchwartz : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    (MeasureTheory.positionSchwartzCLM + Complex.I • MeasureTheory.momentumSchwartzCLM)

/-- 1-mode bosonic creation operator `a† = (1 / √2)(q - i p)` on `𝓢(ℝ, ℂ)`. -/
def creationSchwartz : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    (MeasureTheory.positionSchwartzCLM - Complex.I • MeasureTheory.momentumSchwartzCLM)

/-- Bosonic free-energy number operator `a† a + 1/2` on `𝓢(ℝ, ℂ)`. -/
def bosonNumberHalfSchwartz : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  creationSchwartz ∘L annihilationSchwartz + (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)

/-- Bosonic quadrature `a + a†` on `𝓢(ℝ, ℂ)`. -/
def bosonFieldSchwartz : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  annihilationSchwartz + creationSchwartz

/-- Quadratic field `(a + a†)²` on `𝓢(ℝ, ℂ)`. -/
def bosonFieldSqSchwartz : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  bosonFieldSchwartz ∘L bosonFieldSchwartz

theorem annihilationSchwartz_def :
    annihilationSchwartz = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
      (MeasureTheory.positionSchwartzCLM + Complex.I • MeasureTheory.momentumSchwartzCLM) := by
  rfl

theorem creationSchwartz_def :
    creationSchwartz = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
      (MeasureTheory.positionSchwartzCLM - Complex.I • MeasureTheory.momentumSchwartzCLM) := by
  rfl

theorem bosonNumberHalfSchwartz_def :
    bosonNumberHalfSchwartz =
      creationSchwartz ∘L annihilationSchwartz + (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) :=
  by rfl

theorem bosonFieldSchwartz_def :
    bosonFieldSchwartz = annihilationSchwartz + creationSchwartz := by rfl

theorem bosonFieldSqSchwartz_def :
    bosonFieldSqSchwartz = bosonFieldSchwartz ∘L bosonFieldSchwartz := by rfl

theorem bosonFieldSchwartz_eq_sqrt_two_position :
    bosonFieldSchwartz = ((Real.sqrt 2 : ℝ) : ℂ) • MeasureTheory.positionSchwartzCLM := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have hinv : 2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [← h2, mul_assoc, mul_inv_cancel₀ hs, mul_one]
  ext f x
  simp only [bosonFieldSchwartz_def, annihilationSchwartz_def, creationSchwartz_def,
    add_apply, smul_apply, sub_apply, smul_eq_mul]
  linear_combination (MeasureTheory.positionSchwartzCLM f x) * hinv

theorem bosonFieldSqSchwartz_eq_two_position_sq :
    bosonFieldSqSchwartz =
      (2 : ℂ) • (MeasureTheory.positionSchwartzCLM ∘L MeasureTheory.positionSchwartzCLM) := by
  rw [bosonFieldSqSchwartz_def, bosonFieldSchwartz_eq_sqrt_two_position,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [h2]

theorem bosonNumberHalfSchwartz_eq_half_oscillator :
    bosonNumberHalfSchwartz =
      (1 / 2 : ℂ) • (MeasureTheory.positionSchwartzCLM ∘L MeasureTheory.positionSchwartzCLM +
        MeasureTheory.momentumSchwartzCLM ∘L MeasureTheory.momentumSchwartzCLM) := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hccr := MeasureTheory.positionSchwartzCLM_comm_momentumSchwartzCLM
  ext f x
  have hfx := DFunLike.congr_fun (DFunLike.congr_fun hccr f) x
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul] at hfx
  have hfx1 : ((1 / 2 : ℂ) * Complex.I) *
      ((positionSchwartzCLM (momentumSchwartzCLM f)) x -
        (momentumSchwartzCLM (positionSchwartzCLM f)) x) = -(1 / 2 : ℂ) * f x := by
    rw [hfx, ← mul_assoc, mul_assoc (1 / 2 : ℂ), Complex.I_mul_I]
    ring
  simp only [bosonNumberHalfSchwartz_def, creationSchwartz_def, annihilationSchwartz_def,
    add_apply, ContinuousLinearMap.comp_apply, smul_apply, sub_apply, map_smul, map_add,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  ring_nf
  rw [h2, Complex.I_sq]
  linear_combination hfx1

@[simp]
theorem annihilationSchwartz_hermite (n : ℕ) :
    annihilationSchwartz (MeasureTheory.hermiteComplexSchwartz n) =
      ((Real.sqrt (n : ℝ) : ℝ) : ℂ) • MeasureTheory.hermiteComplexSchwartz (n - 1) := by
  rw [annihilationSchwartz_def, smul_apply, add_apply, smul_apply,
    MeasureTheory.position_add_I_smul_momentum_hermiteComplexSchwartz n, smul_smul]
  congr 1
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  rw [Real.sqrt_mul (by norm_num),
    inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

@[simp]
theorem creationSchwartz_hermite (n : ℕ) :
    creationSchwartz (MeasureTheory.hermiteComplexSchwartz n) =
      ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • MeasureTheory.hermiteComplexSchwartz (n + 1) := by
  rw [creationSchwartz_def, smul_apply, sub_apply, smul_apply,
    MeasureTheory.position_sub_I_smul_momentum_hermiteComplexSchwartz n, smul_smul]
  congr 1
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  rw [Real.sqrt_mul (by norm_num),
    inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

@[simp]
theorem bosonNumberHalfSchwartz_hermite (n : ℕ) :
    bosonNumberHalfSchwartz (MeasureTheory.hermiteComplexSchwartz n) =
      (((n : ℝ) + 1 / 2 : ℝ) : ℂ) • MeasureTheory.hermiteComplexSchwartz n := by
  rw [bosonNumberHalfSchwartz_def, add_apply, ContinuousLinearMap.comp_apply,
    annihilationSchwartz_hermite]
  cases n with
  | zero =>
    simp [ContinuousLinearMap.id_apply]
  | succ m =>
    rw [map_smul, creationSchwartz_hermite, smul_smul]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, smul_apply,
      ContinuousLinearMap.id_apply, ← add_smul]
    congr 1
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    norm_num

end Papers.arxiv_2209_04546

end
