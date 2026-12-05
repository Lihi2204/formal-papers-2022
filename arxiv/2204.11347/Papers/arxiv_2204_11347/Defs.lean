module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomás Godoy, Pablo Rocha, "A decay estimate
   for the Fourier transform of certain singular measures in $\mathbb{R}^{4}$ and applications",
   arXiv:2204.11347, https://arxiv.org/abs/2204.11347. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Map

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Core Definitions for Singular Measures in $\mathbb{R}^4$ with Nonisotropic Homogeneity

This file defines the Euclidean spaces, nonisotropic dilations, open and closed sectors,
Hessian matrices, the quadratic form $Q_x$ and its symmetric matrix $K(x)$, elliptic points,
hypotheses H1--H4, the graph $\Sigma$, the singular measure $\mu_U$, the unnormalized Fourier
transform, convolution operators, restriction boundedness, and the $L^p$-improving type set
$E_\mu$ from Sections 1--4 of Godoy and Rocha (`arXiv:2204.11347`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace ENNReal Matrix Topology SchwartzMap

/-! ### Euclidean spaces and coordinate constructors -/

/-- Two-dimensional real Euclidean space $\mathbb{R}^2$. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Four-dimensional real Euclidean space $\mathbb{R}^4$. -/
abbrev R4 := EuclideanSpace ℝ (Fin 4)

/-- Construct a vector `(x₁, x₂)` in `R2`. -/
noncomputable def vec2 (x₁ x₂ : ℝ) : R2 := !₂[x₁, x₂]

theorem vec2_def (x₁ x₂ : ℝ) : vec2 x₁ x₂ = !₂[x₁, x₂] := by
  rw [vec2]

@[simp]
theorem vec2_apply_zero (x₁ x₂ : ℝ) : vec2 x₁ x₂ 0 = x₁ := by
  rw [vec2_def]
  rfl

@[simp]
theorem vec2_apply_one (x₁ x₂ : ℝ) : vec2 x₁ x₂ 1 = x₂ := by
  rw [vec2_def]
  rfl

@[simp]
theorem vec2_eta (x : R2) : vec2 (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> simp

theorem vec2_eq_iff (x₁ x₂ y₁ y₂ : ℝ) : vec2 x₁ x₂ = vec2 y₁ y₂ ↔ x₁ = y₁ ∧ x₂ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun v : R2 ↦ v 0) h,
      by simpa using congrArg (fun v : R2 ↦ v 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
theorem vec2_zero : vec2 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem vec2_add (x₁ x₂ y₁ y₂ : ℝ) : vec2 (x₁ + y₁) (x₂ + y₂) = vec2 x₁ x₂ + vec2 y₁ y₂ := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem smul_vec2 (c x₁ x₂ : ℝ) : c • vec2 x₁ x₂ = vec2 (c * x₁) (c * x₂) := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem inner_vec2 (x₁ x₂ y₁ y₂ : ℝ) : ⟪vec2 x₁ x₂, vec2 y₁ y₂⟫_ℝ = x₁ * y₁ + x₂ * y₂ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, mul_comm]

@[simp]
theorem norm_sq_vec2 (x₁ x₂ : ℝ) : ‖vec2 x₁ x₂‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2]
  ring

/-- Combine two vectors `x', x'' ∈ R2` into `(x', x'') ∈ R4`. -/
noncomputable def joinR2 (x' x'' : R2) : R4 := !₂[x' 0, x' 1, x'' 0, x'' 1]

/-- First two coordinates of a vector in `R4`. -/
noncomputable def fstR2 (ξ : R4) : R2 := vec2 (ξ 0) (ξ 1)

/-- Last two coordinates of a vector in `R4`. -/
noncomputable def sndR2 (ξ : R4) : R2 := vec2 (ξ 2) (ξ 3)

theorem joinR2_def (x' x'' : R2) : joinR2 x' x'' = !₂[x' 0, x' 1, x'' 0, x'' 1] := by
  rw [joinR2]

theorem fstR2_def (ξ : R4) : fstR2 ξ = vec2 (ξ 0) (ξ 1) := by
  rw [fstR2]

theorem sndR2_def (ξ : R4) : sndR2 ξ = vec2 (ξ 2) (ξ 3) := by
  rw [sndR2]

@[simp]
theorem joinR2_apply_zero (x' x'' : R2) : joinR2 x' x'' 0 = x' 0 := by
  rw [joinR2_def]
  rfl

@[simp]
theorem joinR2_apply_one (x' x'' : R2) : joinR2 x' x'' 1 = x' 1 := by
  rw [joinR2_def]
  rfl

@[simp]
theorem joinR2_apply_two (x' x'' : R2) : joinR2 x' x'' 2 = x'' 0 := by
  rw [joinR2_def]
  rfl

@[simp]
theorem joinR2_apply_three (x' x'' : R2) : joinR2 x' x'' 3 = x'' 1 := by
  rw [joinR2_def]
  rfl

@[simp]
theorem fstR2_joinR2 (x' x'' : R2) : fstR2 (joinR2 x' x'') = x' := by
  ext i
  fin_cases i <;> simp [fstR2_def]

@[simp]
theorem sndR2_joinR2 (x' x'' : R2) : sndR2 (joinR2 x' x'') = x'' := by
  ext i
  fin_cases i <;> simp [sndR2_def]

@[simp]
theorem joinR2_fstR2_sndR2 (ξ : R4) : joinR2 (fstR2 ξ) (sndR2 ξ) = ξ := by
  ext i
  fin_cases i <;> simp [fstR2_def, sndR2_def]

@[simp]
theorem joinR2_zero : joinR2 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem joinR2_add (x₁' x₂' x₁'' x₂'' : R2) :
    joinR2 (x₁' + x₂') (x₁'' + x₂'') = joinR2 x₁' x₁'' + joinR2 x₂' x₂'' := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem smul_joinR2 (c : ℝ) (x' x'' : R2) : c • joinR2 x' x'' = joinR2 (c • x') (c • x'') := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem inner_joinR2 (x' x'' y' y'' : R2) :
    ⟪joinR2 x' x'', joinR2 y' y''⟫_ℝ = ⟪x', y'⟫_ℝ + ⟪x'', y''⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four,
    Fin.sum_univ_two, joinR2_apply_zero, joinR2_apply_one, joinR2_apply_two, joinR2_apply_three,
    star_trivial]
  ring

@[simp]
theorem norm_sq_joinR2 (x' x'' : R2) : ‖joinR2 x' x''‖ ^ 2 = ‖x'‖ ^ 2 + ‖x''‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_joinR2]

theorem continuous_vec2 : Continuous fun p : ℝ × ℝ ↦ vec2 p.1 p.2 := by
  have hpi : Continuous fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have hcomp : Continuous fun p : ℝ × ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2] :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi
  convert hcomp using 1
  ext p i
  rw [vec2_def]
  rfl

theorem continuous_fstR2 : Continuous fstR2 := by
  have hfn : fstR2 = fun ξ : R4 ↦ vec2 (ξ 0) (ξ 1) := by
    ext ξ
    rw [fstR2_def]
  rw [hfn]
  exact continuous_vec2.comp
    ((EuclideanSpace.proj (0 : Fin 4)).continuous.prodMk
      (EuclideanSpace.proj (1 : Fin 4)).continuous)

theorem continuous_sndR2 : Continuous sndR2 := by
  have hfn : sndR2 = fun ξ : R4 ↦ vec2 (ξ 2) (ξ 3) := by
    ext ξ
    rw [sndR2_def]
  rw [hfn]
  exact continuous_vec2.comp
    ((EuclideanSpace.proj (2 : Fin 4)).continuous.prodMk
      (EuclideanSpace.proj (3 : Fin 4)).continuous)

theorem continuous_joinR2 : Continuous fun p : R2 × R2 ↦ joinR2 p.1 p.2 := by
  have hpi : Continuous fun p : R2 × R2 ↦ (![p.1 0, p.1 1, p.2 0, p.2 1] : Fin 4 → ℝ) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_fst
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_fst
    · exact (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd
  have hcomp : Continuous fun p : R2 × R2 ↦
      (EuclideanSpace.equiv (Fin 4) ℝ).symm ![p.1 0, p.1 1, p.2 0, p.2 1] :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp hpi
  convert hcomp using 1
  ext p i
  rw [joinR2_def]
  rfl

/-- The unit circle $S^1 \subset \mathbb{R}^2$. -/
noncomputable def unitCircle2 : Set R2 := Metric.sphere 0 1

theorem unitCircle2_def : unitCircle2 = Metric.sphere 0 1 := by
  rw [unitCircle2]

@[simp]
theorem mem_unitCircle2_iff (ζ : R2) : ζ ∈ unitCircle2 ↔ ‖ζ‖ = 1 := by
  rw [unitCircle2_def, mem_sphere_iff_norm, sub_zero]

theorem isCompact_unitCircle2 : IsCompact unitCircle2 := by
  rw [unitCircle2_def]
  exact isCompact_sphere 0 1

theorem nonempty_unitCircle2 : unitCircle2.Nonempty := by
  refine ⟨vec2 1 0, ?_⟩
  rw [mem_unitCircle2_iff]
  have hsq : ‖vec2 1 0‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_vec2]
    norm_num
  nlinarith [norm_nonneg (vec2 1 0)]

/-! ### Nonisotropic dilations -/

/-- Nonisotropic dilation $t \bullet (x_1, x_2) = (t^{\alpha_1} x_1, t^{\alpha_2} x_2)$ on
$\mathbb{R}^2$. -/
noncomputable def anisoDil (α₁ α₂ t : ℝ) (x : R2) : R2 := vec2 (t ^ α₁ * x 0) (t ^ α₂ * x 1)

/-- Nonisotropic dilation $t \odot (\xi', \xi'') = (t \bullet \xi', t^m \xi'')$ on
$\mathbb{R}^4$. -/
noncomputable def anisoDil4 (α₁ α₂ m t : ℝ) (ξ : R4) : R4 :=
  joinR2 (anisoDil α₁ α₂ t (fstR2 ξ)) (t ^ m • sndR2 ξ)

theorem anisoDil_def (α₁ α₂ t : ℝ) (x : R2) :
    anisoDil α₁ α₂ t x = vec2 (t ^ α₁ * x 0) (t ^ α₂ * x 1) := by
  rw [anisoDil]

@[simp]
theorem anisoDil_apply_zero (α₁ α₂ t : ℝ) (x : R2) : anisoDil α₁ α₂ t x 0 = t ^ α₁ * x 0 := by
  rw [anisoDil_def, vec2_apply_zero]

@[simp]
theorem anisoDil_apply_one (α₁ α₂ t : ℝ) (x : R2) : anisoDil α₁ α₂ t x 1 = t ^ α₂ * x 1 := by
  rw [anisoDil_def, vec2_apply_one]

@[simp]
theorem anisoDil_zero (α₁ α₂ t : ℝ) : anisoDil α₁ α₂ t 0 = 0 := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem anisoDil_one (α₁ α₂ : ℝ) (x : R2) : anisoDil α₁ α₂ 1 x = x := by
  ext i
  fin_cases i <;> simp

theorem anisoDil_mul (α₁ α₂ : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (x : R2) :
    anisoDil α₁ α₂ t₁ (anisoDil α₁ α₂ t₂ x) = anisoDil α₁ α₂ (t₁ * t₂) x := by
  ext i
  fin_cases i <;> simp [Real.mul_rpow ht₁.le ht₂.le, mul_assoc]

theorem anisoDil4_def (α₁ α₂ m t : ℝ) (ξ : R4) :
    anisoDil4 α₁ α₂ m t ξ = joinR2 (anisoDil α₁ α₂ t (fstR2 ξ)) (t ^ m • sndR2 ξ) := by
  rw [anisoDil4]

@[simp]
theorem fstR2_anisoDil4 (α₁ α₂ m t : ℝ) (ξ : R4) :
    fstR2 (anisoDil4 α₁ α₂ m t ξ) = anisoDil α₁ α₂ t (fstR2 ξ) := by
  rw [anisoDil4_def, fstR2_joinR2]

@[simp]
theorem sndR2_anisoDil4 (α₁ α₂ m t : ℝ) (ξ : R4) :
    sndR2 (anisoDil4 α₁ α₂ m t ξ) = t ^ m • sndR2 ξ := by
  rw [anisoDil4_def, sndR2_joinR2]

@[simp]
theorem anisoDil4_one (α₁ α₂ m : ℝ) (ξ : R4) : anisoDil4 α₁ α₂ m 1 ξ = ξ := by
  rw [anisoDil4_def]
  simp

theorem anisoDil4_mul (α₁ α₂ m : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ξ : R4) :
    anisoDil4 α₁ α₂ m t₁ (anisoDil4 α₁ α₂ m t₂ ξ) = anisoDil4 α₁ α₂ m (t₁ * t₂) ξ := by
  simp [anisoDil4_def, anisoDil_mul α₁ α₂ ht₁ ht₂, Real.mul_rpow ht₁.le ht₂.le, mul_smul]

/-! ### Nonisotropic sectors -/

/-- Open infinite nonisotropic sector $V^{a,b} = \{ t \bullet (1, s) : s \in (a, b),\, t > 0 \}$. -/
noncomputable def sectorV (α₁ α₂ a b : ℝ) : Set R2 :=
  {x | ∃ s ∈ Ioo a b, ∃ t : ℝ, 0 < t ∧ x = anisoDil α₁ α₂ t (vec2 1 s)}

/-- Truncated open sector $V_1^{c,d} = \{ t \bullet (1, s) : s \in (c, d),\, 0 < t < 1 \}$. -/
noncomputable def sectorV1 (α₁ α₂ c d : ℝ) : Set R2 :=
  {x | ∃ s ∈ Ioo c d, ∃ t ∈ Ioo (0 : ℝ) 1, x = anisoDil α₁ α₂ t (vec2 1 s)}

/-- Closed sector minus the origin
$\overline{V^{c,d}} \setminus \{0\} = \{ t \bullet (1, s) : s \in [c, d],\, t > 0 \}$. -/
noncomputable def sectorVClosed (α₁ α₂ c d : ℝ) : Set R2 :=
  {x | ∃ s ∈ Icc c d, ∃ t : ℝ, 0 < t ∧ x = anisoDil α₁ α₂ t (vec2 1 s)}

theorem mem_sectorV_iff {α₁ α₂ a b : ℝ} {x : R2} :
    x ∈ sectorV α₁ α₂ a b ↔ ∃ s ∈ Ioo a b, ∃ t : ℝ, 0 < t ∧ x = anisoDil α₁ α₂ t (vec2 1 s) := by
  rw [sectorV]
  rfl

theorem mem_sectorV1_iff {α₁ α₂ c d : ℝ} {x : R2} :
    x ∈ sectorV1 α₁ α₂ c d ↔
      ∃ s ∈ Ioo c d, ∃ t ∈ Ioo (0 : ℝ) 1, x = anisoDil α₁ α₂ t (vec2 1 s) := by
  rw [sectorV1]
  rfl

theorem mem_sectorVClosed_iff {α₁ α₂ c d : ℝ} {x : R2} :
    x ∈ sectorVClosed α₁ α₂ c d ↔
      ∃ s ∈ Icc c d, ∃ t : ℝ, 0 < t ∧ x = anisoDil α₁ α₂ t (vec2 1 s) := by
  rw [sectorVClosed]
  rfl

theorem anisoDil_vec2_mem_sectorV {α₁ α₂ a b s t : ℝ} (hs : s ∈ Ioo a b) (ht : 0 < t) :
    anisoDil α₁ α₂ t (vec2 1 s) ∈ sectorV α₁ α₂ a b :=
  mem_sectorV_iff.mpr ⟨s, hs, t, ht, rfl⟩

theorem sectorV1_subset_sectorV (α₁ α₂ c d : ℝ) :
    sectorV1 α₁ α₂ c d ⊆ sectorV α₁ α₂ c d := by
  intro x hx
  rcases mem_sectorV1_iff.mp hx with ⟨s, hs, t, ht, rfl⟩
  exact mem_sectorV_iff.mpr ⟨s, hs, t, ht.1, rfl⟩

theorem sectorVClosed_subset_sectorV {α₁ α₂ a b c d : ℝ} (hac : a < c) (hdb : d < b) :
    sectorVClosed α₁ α₂ c d ⊆ sectorV α₁ α₂ a b := by
  intro x hx
  rcases mem_sectorVClosed_iff.mp hx with ⟨s, hs, t, ht, rfl⟩
  exact mem_sectorV_iff.mpr ⟨s, ⟨lt_of_lt_of_le hac hs.1, lt_of_le_of_lt hs.2 hdb⟩, t, ht, rfl⟩

theorem anisoDil_mem_sectorV_iff {α₁ α₂ a b t : ℝ} (ht : 0 < t) (x : R2) :
    anisoDil α₁ α₂ t x ∈ sectorV α₁ α₂ a b ↔ x ∈ sectorV α₁ α₂ a b := by
  simp only [mem_sectorV_iff]
  constructor
  · rintro ⟨s, hs, τ, hτ, hEq⟩
    refine ⟨s, hs, t⁻¹ * τ, mul_pos (inv_pos.mpr ht) hτ, ?_⟩
    calc
      x = anisoDil α₁ α₂ (t⁻¹ * t) x := by simp [inv_mul_cancel₀ ht.ne']
      _ = anisoDil α₁ α₂ t⁻¹ (anisoDil α₁ α₂ t x) :=
          (anisoDil_mul α₁ α₂ (inv_pos.mpr ht) ht x).symm
      _ = anisoDil α₁ α₂ t⁻¹ (anisoDil α₁ α₂ τ (vec2 1 s)) := by rw [hEq]
      _ = anisoDil α₁ α₂ (t⁻¹ * τ) (vec2 1 s) :=
          anisoDil_mul α₁ α₂ (inv_pos.mpr ht) hτ (vec2 1 s)
  · rintro ⟨s, hs, τ, hτ, rfl⟩
    exact ⟨s, hs, t * τ, mul_pos ht hτ, anisoDil_mul α₁ α₂ ht hτ (vec2 1 s)⟩

private noncomputable def sectorCoordT (α₁ : ℝ) (x : R2) : ℝ := (x 0) ^ (1 / α₁)

private noncomputable def sectorCoordS (α₁ α₂ : ℝ) (x : R2) : ℝ := x 1 / (x 0) ^ (α₂ / α₁)

private theorem sectorCoord_inv {α₁ α₂ t s : ℝ} (hα₁ : α₁ ≠ 0) (ht : 0 < t) :
    sectorCoordT α₁ (anisoDil α₁ α₂ t (vec2 1 s)) = t ∧
      sectorCoordS α₁ α₂ (anisoDil α₁ α₂ t (vec2 1 s)) = s := by
  have h1 : (t ^ α₁) ^ (1 / α₁) = t := by
    rw [← Real.rpow_mul ht.le, mul_one_div_cancel hα₁, Real.rpow_one]
  have h2 : (t ^ α₁) ^ (α₂ / α₁) = t ^ α₂ := by
    rw [← Real.rpow_mul ht.le, mul_div_cancel₀ _ hα₁]
  refine ⟨?_, ?_⟩
  · rw [sectorCoordT, anisoDil_apply_zero, vec2_apply_zero, mul_one, h1]
  · rw [sectorCoordS, anisoDil_apply_one, anisoDil_apply_zero, vec2_apply_one, vec2_apply_zero,
      mul_one, h2, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ht α₂).ne']

private theorem anisoDil_sectorCoord {α₁ α₂ : ℝ} (hα₁ : α₁ ≠ 0) {x : R2} (hx₀ : 0 < x 0) :
    anisoDil α₁ α₂ (sectorCoordT α₁ x) (vec2 1 (sectorCoordS α₁ α₂ x)) = x := by
  have h1 : ((x 0) ^ (1 / α₁)) ^ α₁ = x 0 := by
    rw [← Real.rpow_mul hx₀.le, one_div_mul_cancel hα₁, Real.rpow_one]
  have h2 : ((x 0) ^ (1 / α₁)) ^ α₂ = (x 0) ^ (α₂ / α₁) := by
    rw [← Real.rpow_mul hx₀.le, one_div_mul_eq_div]
  have hpos : 0 < (x 0) ^ (α₂ / α₁) := Real.rpow_pos_of_pos hx₀ _
  ext i
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [anisoDil_apply_zero, vec2_apply_zero, mul_one, sectorCoordT, h1]
  · simp only [Fin.mk_one]
    rw [anisoDil_apply_one, vec2_apply_one, sectorCoordT, sectorCoordS, h2,
      mul_div_cancel₀ _ hpos.ne']

private theorem sectorV_eq_inter {α₁ α₂ a b : ℝ} (hα₁ : α₁ ≠ 0) :
    sectorV α₁ α₂ a b = {x : R2 | 0 < x 0} ∩ {x : R2 | sectorCoordS α₁ α₂ x ∈ Ioo a b} := by
  ext x
  rw [mem_sectorV_iff, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · simp [Real.rpow_pos_of_pos ht α₁]
    · rw [(sectorCoord_inv hα₁ ht).2]
      exact hs
  · rintro ⟨hx₀, hs⟩
    refine ⟨sectorCoordS α₁ α₂ x, hs, sectorCoordT α₁ x, Real.rpow_pos_of_pos hx₀ _, ?_⟩
    exact (anisoDil_sectorCoord hα₁ hx₀).symm

private theorem sectorV1_eq_inter {α₁ α₂ c d : ℝ} (hα₁ : α₁ ≠ 0) :
    sectorV1 α₁ α₂ c d =
      {x : R2 | 0 < x 0} ∩
        ({x : R2 | sectorCoordT α₁ x ∈ Ioo (0 : ℝ) 1} ∩
          {x : R2 | sectorCoordS α₁ α₂ x ∈ Ioo c d}) := by
  ext x
  simp only [mem_sectorV1_iff, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [Real.rpow_pos_of_pos ht.1 α₁]
    · rw [(sectorCoord_inv hα₁ ht.1).1]
      exact ht
    · rw [(sectorCoord_inv hα₁ ht.1).2]
      exact hs
  · rintro ⟨hx₀, ht, hs⟩
    exact ⟨sectorCoordS α₁ α₂ x, hs, sectorCoordT α₁ x, ht, (anisoDil_sectorCoord hα₁ hx₀).symm⟩

private theorem continuousOn_sectorCoordT (α₁ : ℝ) :
    ContinuousOn (sectorCoordT α₁) {x : R2 | 0 < x 0} := by
  intro x hx
  have h0 : ContinuousAt (fun y : R2 ↦ y 0) x :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt
  exact ((Real.continuousAt_rpow_const (x 0) (1 / α₁) (Or.inl (ne_of_gt hx))).comp
    (f := fun y : R2 ↦ y 0) h0).continuousWithinAt

private theorem continuousOn_sectorCoordS (α₁ α₂ : ℝ) :
    ContinuousOn (sectorCoordS α₁ α₂) {x : R2 | 0 < x 0} := by
  intro x hx
  have h0 : ContinuousAt (fun y : R2 ↦ y 0) x :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt
  have hnum : ContinuousAt (fun y : R2 ↦ y 1) x :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousAt
  have hden : ContinuousAt (fun y : R2 ↦ (y 0) ^ (α₂ / α₁)) x :=
    (Real.continuousAt_rpow_const (x 0) (α₂ / α₁) (Or.inl (ne_of_gt hx))).comp
      (f := fun y : R2 ↦ y 0) h0
  exact (hnum.div hden (Real.rpow_pos_of_pos hx _).ne').continuousWithinAt

theorem isOpen_sectorV {α₁ α₂ a b : ℝ} (hα₁ : α₁ ≠ 0) : IsOpen (sectorV α₁ α₂ a b) := by
  rw [sectorV_eq_inter hα₁]
  have hU : IsOpen {x : R2 | 0 < x 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
  exact (continuousOn_sectorCoordS α₁ α₂).isOpen_inter_preimage hU isOpen_Ioo

theorem isOpen_sectorV1 {α₁ α₂ c d : ℝ} (hα₁ : α₁ ≠ 0) : IsOpen (sectorV1 α₁ α₂ c d) := by
  rw [sectorV1_eq_inter hα₁]
  have hU : IsOpen {x : R2 | 0 < x 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hT : IsOpen ({x : R2 | 0 < x 0} ∩ {x : R2 | sectorCoordT α₁ x ∈ Ioo (0 : ℝ) 1}) :=
    (continuousOn_sectorCoordT α₁).isOpen_inter_preimage hU isOpen_Ioo
  have hS : IsOpen ({x : R2 | 0 < x 0} ∩ {x : R2 | sectorCoordS α₁ α₂ x ∈ Ioo c d}) :=
    (continuousOn_sectorCoordS α₁ α₂).isOpen_inter_preimage hU isOpen_Ioo
  convert hT.inter hS using 1
  ext x
  simp only [mem_inter_iff]
  tauto

theorem sectorVClosed_eq_closure_diff_zero {α₁ α₂ c d : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hcd : c < d) :
    sectorVClosed α₁ α₂ c d = closure (sectorV α₁ α₂ c d) \ {0} := by
  ext x
  rw [mem_sectorVClosed_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← closure_Ioo hcd.ne] at hs
      rw [mem_closure_iff_seq_limit] at hs ⊢
      rcases hs with ⟨u, hu_mem, hu_lim⟩
      refine ⟨fun n ↦ anisoDil α₁ α₂ t (vec2 1 (u n)),
        fun n ↦ mem_sectorV_iff.mpr ⟨u n, hu_mem n, t, ht, rfl⟩, ?_⟩
      have hcont : Continuous fun r : ℝ ↦ anisoDil α₁ α₂ t (vec2 1 r) := by
        have hfn : (fun r : ℝ ↦ anisoDil α₁ α₂ t (vec2 1 r)) =
            fun r : ℝ ↦ vec2 (t ^ α₁) (t ^ α₂ * r) := by
          ext r
          simp [anisoDil_def]
        rw [hfn]
        exact continuous_vec2.comp (continuous_const.prodMk (continuous_const.mul continuous_id))
      exact hcont.continuousAt.tendsto.comp hu_lim
    · simp only [mem_singleton_iff]
      intro h0
      have h0' := congrArg (fun v : R2 ↦ v 0) h0
      simp only [anisoDil_apply_zero, vec2_apply_zero, mul_one, PiLp.zero_apply] at h0'
      exact (Real.rpow_pos_of_pos ht α₁).ne' h0'
  · rintro ⟨hx_cl, hx_ne⟩
    rw [mem_closure_iff_seq_limit] at hx_cl
    rcases hx_cl with ⟨u, hu_mem, hu_lim⟩
    have hx₀_nonneg : 0 ≤ x 0 := by
      refine ge_of_tendsto'
        (((EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt (x := x)).tendsto.comp hu_lim)
        fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rcases mem_sectorV_iff.mp (hu_mem n) with ⟨s, _, t, ht, hEq⟩
      rw [hEq]
      simp [(Real.rpow_pos_of_pos ht α₁).le]
    have hx₀_pos : 0 < x 0 := by
      refine lt_of_le_of_ne hx₀_nonneg (fun hx₀_eq ↦ hx_ne ?_)
      have ht_lim : Tendsto (fun n ↦ sectorCoordT α₁ (u n)) atTop (𝓝 0) := by
        have h0lim : Tendsto (fun n ↦ u n 0) atTop (𝓝 0) := by
          have hlim0 :=
            ((EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt (x := x)).tendsto.comp hu_lim
          exact hx₀_eq ▸ hlim0
        have hcont0 : ContinuousAt (fun r : ℝ ↦ r ^ (1 / α₁)) 0 :=
          Real.continuousAt_rpow_const 0 (1 / α₁) (Or.inr (by positivity))
        have hcomp0 : Tendsto (fun n ↦ (u n 0) ^ (1 / α₁)) atTop (𝓝 (0 ^ (1 / α₁))) :=
          hcont0.tendsto.comp h0lim
        rwa [Real.zero_rpow (by positivity : (1 / α₁) ≠ 0)] at hcomp0
      have hx₁_eq : x 1 = 0 := by
        refine tendsto_nhds_unique
          (((EuclideanSpace.proj (1 : Fin 2)).continuous.continuousAt (x := x)).tendsto.comp hu_lim)
          ?_
        have hbound : ∀ n, ‖u n 1‖ ≤ (sectorCoordT α₁ (u n)) ^ α₂ * max |c| |d| := by
          intro n
          rcases mem_sectorV_iff.mp (hu_mem n) with ⟨s, hs, t, ht, hEq⟩
          have ht_eq : sectorCoordT α₁ (u n) = t := by
            rw [hEq]
            exact (sectorCoord_inv hα₁.ne' ht).1
          rw [ht_eq, hEq]
          simp only [anisoDil_apply_one, vec2_apply_one, Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos ht α₂)]
          gcongr
          exact abs_le.mpr ⟨by linarith [hs.1, neg_abs_le c, le_max_left |c| |d|],
            by linarith [hs.2, le_abs_self d, le_max_right |c| |d|]⟩
        have hlim0 : Tendsto (fun n ↦ (sectorCoordT α₁ (u n)) ^ α₂ * max |c| |d|) atTop (𝓝 0) := by
          have hpow : Tendsto (fun n ↦ (sectorCoordT α₁ (u n)) ^ α₂) atTop (𝓝 0) := by
            have hcont2 : ContinuousAt (fun r : ℝ ↦ r ^ α₂) 0 :=
              Real.continuousAt_rpow_const 0 α₂ (Or.inr hα₂.le)
            have hcomp2 :
                Tendsto (fun n ↦ (sectorCoordT α₁ (u n)) ^ α₂) atTop (𝓝 ((0 : ℝ) ^ α₂)) :=
              hcont2.tendsto.comp ht_lim
            rwa [Real.zero_rpow hα₂.ne'] at hcomp2
          simpa using hpow.mul_const (max |c| |d|)
        exact squeeze_zero_norm hbound hlim0
      ext i
      fin_cases i
      · exact hx₀_eq.symm
      · exact hx₁_eq
    have hopen0 : IsOpen {y : R2 | 0 < y 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
    have hs_lim : Tendsto (fun n ↦ sectorCoordS α₁ α₂ (u n)) atTop (𝓝 (sectorCoordS α₁ α₂ x)) :=
      ((continuousOn_sectorCoordS α₁ α₂ x hx₀_pos).continuousAt
        (hopen0.mem_nhds hx₀_pos)).tendsto.comp hu_lim
    have hs_mem : sectorCoordS α₁ α₂ x ∈ Icc c d := by
      refine isClosed_Icc.mem_of_tendsto hs_lim (Eventually.of_forall fun n ↦ ?_)
      rcases mem_sectorV_iff.mp (hu_mem n) with ⟨s, hs, t, ht, hEq⟩
      rw [hEq, (sectorCoord_inv hα₁.ne' ht).2]
      exact Ioo_subset_Icc_self hs
    exact ⟨sectorCoordS α₁ α₂ x, hs_mem, sectorCoordT α₁ x, Real.rpow_pos_of_pos hx₀_pos _,
      (anisoDil_sectorCoord hα₁.ne' hx₀_pos).symm⟩

/-! ### Partial derivatives, Hessian, quadratic form $Q_x$, and symmetric matrix $K(x)$ -/

/-- First coordinate partial derivative $\partial_{x_1} f(x)$. -/
noncomputable def partial1 (f : R2 → ℝ) (x : R2) : ℝ := fderiv ℝ f x (vec2 1 0)

/-- Second coordinate partial derivative $\partial_{x_2} f(x)$. -/
noncomputable def partial2 (f : R2 → ℝ) (x : R2) : ℝ := fderiv ℝ f x (vec2 0 1)

/-- $2 \times 2$ Hessian matrix of second partial derivatives of $f : \mathbb{R}^2 \to \mathbb{R}$
at $x$. -/
noncomputable def hessian2 (f : R2 → ℝ) (x : R2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => partial1 (partial1 f) x
    | 0, 1 => partial1 (partial2 f) x
    | 1, 0 => partial2 (partial1 f) x
    | 1, 1 => partial2 (partial2 f) x

/-- Quadratic form $Q_x(\zeta) = \det(\zeta_1 \varphi_1''(x) + \zeta_2 \varphi_2''(x))$. -/
noncomputable def quadFormQ (φ : R2 → R2) (x ζ : R2) : ℝ :=
  Matrix.det (ζ 0 • hessian2 (fun y ↦ φ y 0) x + ζ 1 • hessian2 (fun y ↦ φ y 1) x)

/-- $(1, 1)$ entry $k_{11}(x) = \det \varphi_1''(x)$ of the symmetric matrix $K(x)$. -/
noncomputable def k11 (φ : R2 → R2) (x : R2) : ℝ :=
  Matrix.det (hessian2 (fun y ↦ φ y 0) x)

/-- $(2, 2)$ entry $k_{22}(x) = \det \varphi_2''(x)$ of the symmetric matrix $K(x)$. -/
noncomputable def k22 (φ : R2 → R2) (x : R2) : ℝ :=
  Matrix.det (hessian2 (fun y ↦ φ y 1) x)

/-- Off-diagonal entry $k_{12}(x) = k_{21}(x)$ of the symmetric matrix $K(x)$. -/
noncomputable def k12 (φ : R2 → R2) (x : R2) : ℝ :=
  (1 / 2 : ℝ) *
    (partial1 (partial1 (fun y ↦ φ y 0)) x * partial2 (partial2 (fun y ↦ φ y 1)) x +
      partial2 (partial2 (fun y ↦ φ y 0)) x * partial1 (partial1 (fun y ↦ φ y 1)) x -
      2 * partial1 (partial2 (fun y ↦ φ y 0)) x * partial1 (partial2 (fun y ↦ φ y 1)) x)

/-- Associated $2 \times 2$ symmetric matrix $K(x) = (k_{ij}(x))$ representing $Q_x$. -/
noncomputable def symMatrixK (φ : R2 → R2) (x : R2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then k11 φ x else k22 φ x) else k12 φ x

theorem partial1_def (f : R2 → ℝ) (x : R2) : partial1 f x = fderiv ℝ f x (vec2 1 0) := by
  rw [partial1]

theorem partial1_fun_def (f : R2 → ℝ) : partial1 f = fun x ↦ fderiv ℝ f x (vec2 1 0) := by
  ext x
  rw [partial1_def]

theorem partial2_def (f : R2 → ℝ) (x : R2) : partial2 f x = fderiv ℝ f x (vec2 0 1) := by
  rw [partial2]

theorem partial2_fun_def (f : R2 → ℝ) : partial2 f = fun x ↦ fderiv ℝ f x (vec2 0 1) := by
  ext x
  rw [partial2_def]

@[simp]
theorem hessian2_apply_zero_zero (f : R2 → ℝ) (x : R2) :
    hessian2 f x 0 0 = partial1 (partial1 f) x := by
  rw [hessian2]
  rfl

@[simp]
theorem hessian2_apply_zero_one (f : R2 → ℝ) (x : R2) :
    hessian2 f x 0 1 = partial1 (partial2 f) x := by
  rw [hessian2]
  rfl

@[simp]
theorem hessian2_apply_one_zero (f : R2 → ℝ) (x : R2) :
    hessian2 f x 1 0 = partial2 (partial1 f) x := by
  rw [hessian2]
  rfl

@[simp]
theorem hessian2_apply_one_one (f : R2 → ℝ) (x : R2) :
    hessian2 f x 1 1 = partial2 (partial2 f) x := by
  rw [hessian2]
  rfl

theorem quadFormQ_def (φ : R2 → R2) (x ζ : R2) :
    quadFormQ φ x ζ =
      Matrix.det (ζ 0 • hessian2 (fun y ↦ φ y 0) x + ζ 1 • hessian2 (fun y ↦ φ y 1) x) := by
  rw [quadFormQ]

theorem k11_def (φ : R2 → R2) (x : R2) :
    k11 φ x = Matrix.det (hessian2 (fun y ↦ φ y 0) x) := by
  rw [k11]

theorem k22_def (φ : R2 → R2) (x : R2) :
    k22 φ x = Matrix.det (hessian2 (fun y ↦ φ y 1) x) := by
  rw [k22]

theorem k12_def (φ : R2 → R2) (x : R2) :
    k12 φ x =
      (1 / 2 : ℝ) *
        (partial1 (partial1 (fun y ↦ φ y 0)) x * partial2 (partial2 (fun y ↦ φ y 1)) x +
          partial2 (partial2 (fun y ↦ φ y 0)) x * partial1 (partial1 (fun y ↦ φ y 1)) x -
          2 * partial1 (partial2 (fun y ↦ φ y 0)) x * partial1 (partial2 (fun y ↦ φ y 1)) x) := by
  rw [k12]

@[simp]
theorem symMatrixK_apply_zero_zero (φ : R2 → R2) (x : R2) : symMatrixK φ x 0 0 = k11 φ x := by
  rw [symMatrixK]
  rfl

@[simp]
theorem symMatrixK_apply_zero_one (φ : R2 → R2) (x : R2) : symMatrixK φ x 0 1 = k12 φ x := by
  rw [symMatrixK]
  rfl

@[simp]
theorem symMatrixK_apply_one_zero (φ : R2 → R2) (x : R2) : symMatrixK φ x 1 0 = k12 φ x := by
  rw [symMatrixK]
  rfl

@[simp]
theorem symMatrixK_apply_one_one (φ : R2 → R2) (x : R2) : symMatrixK φ x 1 1 = k22 φ x := by
  rw [symMatrixK]
  rfl

theorem symMatrixK_isSymm (φ : R2 → R2) (x : R2) : (symMatrixK φ x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symMatrixK]

theorem partial2_partial1_eq {f : R2 → ℝ} {x : R2} (hf : ContDiffAt ℝ 2 f x) :
    partial2 (partial1 f) x = partial1 (partial2 f) x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right_succ).differentiableAt one_ne_zero
  have h1 : partial2 (partial1 f) x = fderiv ℝ (fderiv ℝ f) x (vec2 0 1) (vec2 1 0) := by
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (vec2 1 0)) ∘ fderiv ℝ f) x (vec2 0 1) = _
    rw [(ContinuousLinearMap.apply ℝ ℝ (vec2 1 0)).hasFDerivAt.comp x
      hdiff.hasFDerivAt |>.fderiv]
    rfl
  have h2 : partial1 (partial2 f) x = fderiv ℝ (fderiv ℝ f) x (vec2 1 0) (vec2 0 1) := by
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (vec2 0 1)) ∘ fderiv ℝ f) x (vec2 1 0) = _
    rw [(ContinuousLinearMap.apply ℝ ℝ (vec2 0 1)).hasFDerivAt.comp x
      hdiff.hasFDerivAt |>.fderiv]
    rfl
  rw [h1, h2]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq (vec2 0 1) (vec2 1 0)

theorem quadFormQ_eq_inner_symMatrixK {φ : R2 → R2} {x : R2}
    (hφ : ContDiffAt ℝ 2 φ x) (ζ : R2) :
    quadFormQ φ x ζ =
      ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm (symMatrixK φ x *ᵥ (fun i ↦ ζ i)), ζ⟫_ℝ := by
  have hφ0 : ContDiffAt ℝ 2 (fun y ↦ φ y 0) x := by
    change ContDiffAt ℝ 2 ((EuclideanSpace.proj (0 : Fin 2)) ∘ φ) x
    exact (EuclideanSpace.proj (0 : Fin 2)).contDiff.contDiffAt.comp x hφ
  have hφ1 : ContDiffAt ℝ 2 (fun y ↦ φ y 1) x := by
    change ContDiffAt ℝ 2 ((EuclideanSpace.proj (1 : Fin 2)) ∘ φ) x
    exact (EuclideanSpace.proj (1 : Fin 2)).contDiff.contDiffAt.comp x hφ
  have hs0 : partial2 (partial1 fun y ↦ φ y 0) x = partial1 (partial2 fun y ↦ φ y 0) x :=
    partial2_partial1_eq hφ0
  have hs1 : partial2 (partial1 fun y ↦ φ y 1) x = partial1 (partial2 fun y ↦ φ y 1) x :=
    partial2_partial1_eq hφ1
  have hrhs :
      ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm (symMatrixK φ x *ᵥ (fun i ↦ ζ i)), ζ⟫_ℝ =
        ζ 0 * (symMatrixK φ x *ᵥ (fun i ↦ ζ i)) 0 +
          ζ 1 * (symMatrixK φ x *ᵥ (fun i ↦ ζ i)) 1 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
    rfl
  rw [hrhs]
  simp only [quadFormQ, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    hessian2, Matrix.of_apply, hs0, hs1, k11, k22, k12, symMatrixK, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, zero_ne_one, one_ne_zero, ite_true, ite_false]
  ring

/-! ### Elliptic points -/

/-- A point $x$ is elliptic for $\varphi$ if $Q_x(\zeta) \neq 0$ for all $\zeta \in S^1$. -/
def IsEllipticPoint (φ : R2 → R2) (x : R2) : Prop :=
  ∀ ζ ∈ unitCircle2, quadFormQ φ x ζ ≠ 0

theorem isEllipticPoint_iff (φ : R2 → R2) (x : R2) :
    IsEllipticPoint φ x ↔ ∀ ζ ∈ unitCircle2, quadFormQ φ x ζ ≠ 0 :=
  Iff.rfl

theorem isEllipticPoint_iff_sInf_pos (φ : R2 → R2) (x : R2) :
    IsEllipticPoint φ x ↔ 0 < sInf ((fun ζ ↦ |quadFormQ φ x ζ|) '' unitCircle2) := by
  have hcont : Continuous fun ζ : R2 ↦ |quadFormQ φ x ζ| := by
    refine Continuous.abs ?_
    have hfn : quadFormQ φ x = fun ζ : R2 ↦
        Matrix.det (ζ 0 • hessian2 (fun y ↦ φ y 0) x + ζ 1 • hessian2 (fun y ↦ φ y 1) x) := by
      ext ζ
      rw [quadFormQ]
    rw [hfn]
    simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h0 : Continuous fun ζ : R2 ↦ ζ 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun ζ : R2 ↦ ζ 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
    fun_prop
  have hcomp : IsCompact ((fun ζ ↦ |quadFormQ φ x ζ|) '' unitCircle2) :=
    isCompact_unitCircle2.image hcont
  have hne : ((fun ζ ↦ |quadFormQ φ x ζ|) '' unitCircle2).Nonempty :=
    nonempty_unitCircle2.image _
  constructor
  · intro hell
    rcases hcomp.sInf_mem hne with ⟨ζ₀, hζ₀, hEq⟩
    rw [← hEq]
    exact abs_pos.mpr (hell ζ₀ hζ₀)
  · intro hpos ζ hζ
    have hle : sInf ((fun ζ ↦ |quadFormQ φ x ζ|) '' unitCircle2) ≤ |quadFormQ φ x ζ| :=
      csInf_le hcomp.bddBelow ⟨ζ, hζ, rfl⟩
    exact abs_pos.mp (lt_of_lt_of_le hpos hle)

/-! ### Hypotheses H1--H4 and auxiliary homogeneity parameters -/

/-- Homogeneity degree $\beta = 2(m - \alpha_1 - \alpha_2)$ of the entries of $K(x)$. -/
noncomputable def homDegBeta (α₁ α₂ m : ℝ) : ℝ := 2 * (m - α₁ - α₂)

theorem homDegBeta_def (α₁ α₂ m : ℝ) : homDegBeta α₁ α₂ m = 2 * (m - α₁ - α₂) := by
  rw [homDegBeta]

/-- Hypothesis H1: $\varphi$ is real analytic on $V^{a,b}$. -/
def HasHypH1 (φ : R2 → R2) (α₁ α₂ a b : ℝ) : Prop :=
  ContDiffOn ℝ ω φ (sectorV α₁ α₂ a b)

/-- Hypothesis H2: $\alpha_1, \alpha_2 > 0$, $\alpha_1 \neq \alpha_2$,
$m \ge 3(\alpha_1 + \alpha_2)$, and $\varphi(t \bullet x) = t^m \varphi(x)$ on $V^{a,b}$. -/
def HasHypH2 (φ : R2 → R2) (α₁ α₂ m a b : ℝ) : Prop :=
  0 < α₁ ∧ 0 < α₂ ∧ α₁ ≠ α₂ ∧ 3 * (α₁ + α₂) ≤ m ∧
    ∀ x ∈ sectorV α₁ α₂ a b, ∀ t : ℝ, 0 < t → φ (anisoDil α₁ α₂ t x) = t ^ m • φ x

/-- Hypothesis H3: for $a < c \le \sigma \le d < b$, the nonelliptic points of $\varphi$ in
$\overline{V^{c,d}} \setminus \{0\}$ form the ray $\{ t \bullet (1, \sigma) : t > 0 \}$. -/
def HasHypH3 (φ : R2 → R2) (α₁ α₂ a b c d σ : ℝ) : Prop :=
  a < c ∧ c ≤ σ ∧ σ ≤ d ∧ d < b ∧
    {x ∈ sectorVClosed α₁ α₂ c d | ¬ IsEllipticPoint φ x} =
      {x | ∃ t : ℝ, 0 < t ∧ x = anisoDil α₁ α₂ t (vec2 1 σ)}

/-- Hypothesis H4: $\max \{ n_1, n_2 \} < \frac{2m}{\alpha_1 + \alpha_2} - 3$ with
$n_1, n_2 \ge 1$. -/
def HasHypH4 (α₁ α₂ m : ℝ) (n₁ n₂ : ℕ) : Prop :=
  1 ≤ n₁ ∧ 1 ≤ n₂ ∧ ((max n₁ n₂ : ℕ) : ℝ) < 2 * m / (α₁ + α₂) - 3

theorem hasHypH1_iff (φ : R2 → R2) (α₁ α₂ a b : ℝ) :
    HasHypH1 φ α₁ α₂ a b ↔ ContDiffOn ℝ ω φ (sectorV α₁ α₂ a b) := Iff.rfl

theorem hasHypH2_iff (φ : R2 → R2) (α₁ α₂ m a b : ℝ) :
    HasHypH2 φ α₁ α₂ m a b ↔
      0 < α₁ ∧ 0 < α₂ ∧ α₁ ≠ α₂ ∧ 3 * (α₁ + α₂) ≤ m ∧
        ∀ x ∈ sectorV α₁ α₂ a b, ∀ t : ℝ, 0 < t → φ (anisoDil α₁ α₂ t x) = t ^ m • φ x :=
  Iff.rfl

theorem hasHypH3_iff (φ : R2 → R2) (α₁ α₂ a b c d σ : ℝ) :
    HasHypH3 φ α₁ α₂ a b c d σ ↔
      a < c ∧ c ≤ σ ∧ σ ≤ d ∧ d < b ∧
        {x ∈ sectorVClosed α₁ α₂ c d | ¬ IsEllipticPoint φ x} =
          {x | ∃ t : ℝ, 0 < t ∧ x = anisoDil α₁ α₂ t (vec2 1 σ)} :=
  Iff.rfl

theorem hasHypH4_iff (α₁ α₂ m : ℝ) (n₁ n₂ : ℕ) :
    HasHypH4 α₁ α₂ m n₁ n₂ ↔
      1 ≤ n₁ ∧ 1 ≤ n₂ ∧ ((max n₁ n₂ : ℕ) : ℝ) < 2 * m / (α₁ + α₂) - 3 :=
  Iff.rfl

/-- Directional slice function $G(\zeta, s) = \langle \varphi(1, s), \zeta \rangle$. -/
noncomputable def sliceG (φ : R2 → R2) (ζ : R2) (s : ℝ) : ℝ := ⟪φ (vec2 1 s), ζ⟫_ℝ

theorem sliceG_def (φ : R2 → R2) (ζ : R2) (s : ℝ) :
    sliceG φ ζ s = ⟪φ (vec2 1 s), ζ⟫_ℝ := by
  rw [sliceG]

/-! ### Graph $\Sigma$, singular measure $\mu$, Fourier transform, restriction, and type set -/

/-- Graph $\Sigma = \{ (x, \varphi(x)) : x \in U \} \subset \mathbb{R}^4$. -/
noncomputable def graphSigma (φ : R2 → R2) (U : Set R2) : Set R4 :=
  (fun x ↦ joinR2 x (φ x)) '' U

theorem graphSigma_def (φ : R2 → R2) (U : Set R2) :
    graphSigma φ U = (fun x ↦ joinR2 x (φ x)) '' U := by
  rw [graphSigma]

@[simp]
theorem mem_graphSigma_iff (φ : R2 → R2) (U : Set R2) (ξ : R4) :
    ξ ∈ graphSigma φ U ↔ ∃ x ∈ U, joinR2 x (φ x) = ξ := by
  rw [graphSigma_def]
  rfl

theorem joinR2_mem_graphSigma_iff (φ : R2 → R2) (U : Set R2) (x : R2) :
    joinR2 x (φ x) ∈ graphSigma φ U ↔ x ∈ U := by
  rw [mem_graphSigma_iff]
  constructor
  · rintro ⟨y, hy, hEq⟩
    have hyx : y = x := by
      simpa using congrArg fstR2 hEq
    rwa [← hyx]
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Singular Borel measure $\mu_U(E) = \int_U \chi_E(x, \varphi(x)) \, dx$ on $\mathbb{R}^4$. -/
noncomputable def singularMeasureU (φ : R2 → R2) (U : Set R2) : Measure R4 :=
  (Measure.restrict volume U).map (fun x ↦ joinR2 x (φ x))

/-- Fixed singular measure $\mu = \mu_{V_1^{c,d}}$ on $\mathbb{R}^4$. -/
noncomputable def singularMeasure (φ : R2 → R2) (α₁ α₂ c d : ℝ) : Measure R4 :=
  singularMeasureU φ (sectorV1 α₁ α₂ c d)

theorem singularMeasureU_def (φ : R2 → R2) (U : Set R2) :
    singularMeasureU φ U = (Measure.restrict volume U).map (fun x ↦ joinR2 x (φ x)) := by
  rw [singularMeasureU]

theorem singularMeasure_def (φ : R2 → R2) (α₁ α₂ c d : ℝ) :
    singularMeasure φ α₁ α₂ c d = singularMeasureU φ (sectorV1 α₁ α₂ c d) := by
  rw [singularMeasure]

theorem singularMeasureU_apply {φ : R2 → R2} {U : Set R2} (hU : MeasurableSet U)
    (hφ : ContinuousOn φ U) {E : Set R4} (hE : MeasurableSet E) :
    singularMeasureU φ U E = Measure.restrict volume U ((fun x ↦ joinR2 x (φ x)) ⁻¹' E) := by
  have hcont : ContinuousOn (fun x ↦ joinR2 x (φ x)) U :=
    continuous_joinR2.comp_continuousOn (continuousOn_id.prodMk hφ)
  rw [singularMeasureU]
  exact Measure.map_apply_of_aemeasurable (hcont.aemeasurable hU) hE

theorem integral_singularMeasureU {φ : R2 → R2} {U : Set R2} (hU : MeasurableSet U)
    (hφ : ContinuousOn φ U) {g : R4 → ℂ} (hg : AEStronglyMeasurable g (singularMeasureU φ U)) :
    ∫ ξ, g ξ ∂(singularMeasureU φ U) = ∫ x in U, g (joinR2 x (φ x)) := by
  have hcont : ContinuousOn (fun x ↦ joinR2 x (φ x)) U :=
    continuous_joinR2.comp_continuousOn (continuousOn_id.prodMk hφ)
  rw [singularMeasureU] at hg ⊢
  exact integral_map (hcont.aemeasurable hU) hg

theorem isFiniteMeasure_singularMeasure {φ : R2 → R2} {α₁ α₂ c d : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    IsFiniteMeasure (singularMeasure φ α₁ α₂ c d) := by
  rw [singularMeasure_def, singularMeasureU_def]
  have hfin : IsFiniteMeasure (Measure.restrict volume (sectorV1 α₁ α₂ c d)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    have hsub : sectorV1 α₁ α₂ c d ⊆ Metric.closedBall 0 (1 + max |c| |d|) := by
      intro x hx
      rcases mem_sectorV1_iff.mp hx with ⟨s, hs, t, ht, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have ht1 : t ^ α₁ ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le hα₁.le
      have ht2 : t ^ α₂ ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le hα₂.le
      have hs_abs : |s| ≤ max |c| |d| :=
        abs_le.mpr ⟨by linarith [hs.1, neg_abs_le c, le_max_left |c| |d|],
          by linarith [hs.2, le_abs_self d, le_max_right |c| |d|]⟩
      have hnorm_sq : ‖anisoDil α₁ α₂ t (vec2 1 s)‖ ^ 2 ≤ (1 + max |c| |d|) ^ 2 := by
        rw [anisoDil_def, norm_sq_vec2, vec2_apply_zero, vec2_apply_one, mul_one]
        have h0 : (t ^ α₁) ^ 2 ≤ 1 ^ 2 := by
          nlinarith [Real.rpow_pos_of_pos ht.1 α₁]
        have h1 : (t ^ α₂ * s) ^ 2 ≤ (max |c| |d|) ^ 2 := by
          have habs : |t ^ α₂ * s| ≤ max |c| |d| := by
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 α₂)]
            nlinarith [abs_nonneg s]
          nlinarith [sq_abs (t ^ α₂ * s), abs_nonneg (t ^ α₂ * s)]
        have hmax_nonneg : 0 ≤ max |c| |d| := le_trans (abs_nonneg c) (le_max_left |c| |d|)
        nlinarith
      have hrad_nonneg : 0 ≤ 1 + max |c| |d| := by
        linarith [abs_nonneg c, le_max_left |c| |d|]
      nlinarith [norm_nonneg (anisoDil α₁ α₂ t (vec2 1 s))]
    exact lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top
  exact @Measure.isFiniteMeasure_map R2 R4 _ _
    (Measure.restrict volume (sectorV1 α₁ α₂ c d)) hfin (fun x ↦ joinR2 x (φ x))

/-- Unnormalized Fourier transform
$\widehat{f}(\xi) = \int e^{-i \langle x, \xi \rangle} f(x) \, dx$ used in the paper. -/
noncomputable def fourierUnnorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] (f : E → ℂ) (ξ : E) : ℂ :=
  ∫ x, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) * f x

/-- Unnormalized Fourier transform
$\widehat{\nu}(\xi) = \int e^{-i \langle x, \xi \rangle} \, d\nu(x)$ of a measure $\nu$. -/
noncomputable def fourierMeasureUnnorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (ξ : E) : ℂ :=
  ∫ x, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) ∂ν

theorem fourierUnnorm_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] (f : E → ℂ) :
    fourierUnnorm f = fun ξ ↦ ∫ x, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) * f x := by
  ext ξ
  rw [fourierUnnorm]

@[simp]
theorem fourierUnnorm_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] (f : E → ℂ) (ξ : E) :
    fourierUnnorm f ξ = ∫ x, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) * f x := by
  rw [fourierUnnorm]

theorem fourierMeasureUnnorm_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) :
    fourierMeasureUnnorm ν = fun ξ ↦ ∫ x, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) ∂ν := by
  ext ξ
  rw [fourierMeasureUnnorm]

@[simp]
theorem fourierMeasureUnnorm_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (ξ : E) :
    fourierMeasureUnnorm ν ξ = ∫ x, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) ∂ν := by
  rw [fourierMeasureUnnorm]

theorem fourierMeasureUnnorm_singularMeasure {φ : R2 → R2} {α₁ α₂ c d : ℝ}
    (hα₁ : α₁ ≠ 0) (hφ : ContinuousOn φ (sectorV1 α₁ α₂ c d)) (ξ' ξ'' : R2) :
    fourierMeasureUnnorm (singularMeasure φ α₁ α₂ c d) (joinR2 ξ' ξ'') =
      ∫ x in sectorV1 α₁ α₂ c d,
        Complex.exp (-(((⟪x, ξ'⟫_ℝ + ⟪φ x, ξ''⟫_ℝ : ℝ) : ℂ) * Complex.I)) := by
  rw [fourierMeasureUnnorm_apply, singularMeasure_def,
    integral_singularMeasureU (isOpen_sectorV1 hα₁).measurableSet hφ]
  · refine setIntegral_congr_fun (isOpen_sectorV1 hα₁).measurableSet fun x _ ↦ ?_
    simp [inner_joinR2]
  · refine Continuous.aestronglyMeasurable ?_
    fun_prop

/-- Convolution $(\nu \ast f)(x) = \int f(x - y) \, d\nu(y)$ of a measure $\nu$ with a
function $f$. -/
noncomputable def measureConvolution {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (ν : Measure E) (f : E → ℂ) (x : E) : ℂ :=
  ∫ y, f (x - y) ∂ν

/-- Convolution $(g \ast f)(x) = \int g(x - y) f(y) \, dy$ of two functions on $E$. -/
noncomputable def funcConvolution {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (g f : E → ℂ) (x : E) : ℂ :=
  ∫ y, g (x - y) * f y

theorem measureConvolution_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (ν : Measure E) (f : E → ℂ) :
    measureConvolution ν f = fun x ↦ ∫ y, f (x - y) ∂ν := by
  ext x
  rw [measureConvolution]

@[simp]
theorem measureConvolution_apply {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (ν : Measure E) (f : E → ℂ) (x : E) :
    measureConvolution ν f x = ∫ y, f (x - y) ∂ν := by
  rw [measureConvolution]

theorem funcConvolution_def {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (g f : E → ℂ) :
    funcConvolution g f = fun x ↦ ∫ y, g (x - y) * f y := by
  ext x
  rw [funcConvolution]

@[simp]
theorem funcConvolution_apply {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (g f : E → ℂ) (x : E) :
    funcConvolution g f x = ∫ y, g (x - y) * f y := by
  rw [funcConvolution]

/-- $L^p(\mathbb{R}^4) \to L^q(\Sigma, d\mu_U)$ boundedness of the Fourier restriction
operator $\mathcal{R}f = \widehat{f}|_\Sigma$ on Schwartz functions. -/
def HasRestrictionBound (φ : R2 → R2) (U : Set R2) (p q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓢(R4, ℂ),
    eLpNorm (fourierUnnorm (fun x ↦ f x)) q (singularMeasureU φ U) ≤
      ENNReal.ofReal C * eLpNorm (fun x ↦ f x) p volume

theorem hasRestrictionBound_iff (φ : R2 → R2) (U : Set R2) (p q : ℝ≥0∞) :
    HasRestrictionBound φ U p q ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓢(R4, ℂ),
        eLpNorm (fourierUnnorm (fun x ↦ f x)) q (singularMeasureU φ U) ≤
          ENNReal.ofReal C * eLpNorm (fun x ↦ f x) p volume :=
  Iff.rfl

/-- $L^p(\mathbb{R}^4) \to L^q(\mathbb{R}^4)$ boundedness of $T_\nu f = \nu \ast f$ on
Schwartz functions. -/
def HasConvBound (ν : Measure R4) (p q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓢(R4, ℂ),
    eLpNorm (measureConvolution ν (fun x ↦ f x)) q volume ≤
      ENNReal.ofReal C * eLpNorm (fun x ↦ f x) p volume

theorem hasConvBound_iff (ν : Measure R4) (p q : ℝ≥0∞) :
    HasConvBound ν p q ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓢(R4, ℂ),
        eLpNorm (measureConvolution ν (fun x ↦ f x)) q volume ≤
          ENNReal.ofReal C * eLpNorm (fun x ↦ f x) p volume :=
  Iff.rfl

/-- Type set $E_\nu \subseteq [0, 1] \times [0, 1]$ of pairs $(1/p, 1/q)$ for which
$T_\nu f = \nu \ast f$ extends boundedly from $L^p(\mathbb{R}^4)$ to $L^q(\mathbb{R}^4)$. -/
def typeSetE (ν : Measure R4) : Set (ℝ × ℝ) :=
  {pt | pt.1 ∈ Icc (0 : ℝ) 1 ∧ pt.2 ∈ Icc (0 : ℝ) 1 ∧
    HasConvBound ν (ENNReal.ofReal pt.1)⁻¹ (ENNReal.ofReal pt.2)⁻¹}

theorem mem_typeSetE_iff (ν : Measure R4) (pt : ℝ × ℝ) :
    pt ∈ typeSetE ν ↔
      pt.1 ∈ Icc (0 : ℝ) 1 ∧ pt.2 ∈ Icc (0 : ℝ) 1 ∧
        HasConvBound ν (ENNReal.ofReal pt.1)⁻¹ (ENNReal.ofReal pt.2)⁻¹ :=
  Iff.rfl

end Papers.arxiv_2204_11347

end
