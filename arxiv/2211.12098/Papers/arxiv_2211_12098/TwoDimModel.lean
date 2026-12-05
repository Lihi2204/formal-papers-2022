module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Berrone, Tommaso Vanzan, "Weak
   scalability of domain decomposition methods for discrete fracture networks",
   arXiv:2211.12098, https://arxiv.org/abs/2211.12098. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CosineSeries
public import «Papers».arxiv_2211_12098.OneDimModel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two-Dimensional Rectangular DFN Model and Fourier Separation

Formalization of the two-dimensional rectangular discrete fracture network (DFN) PDE model, OSM
iteration, separated mode-`ω` ODE and `k = 0` reductions, cosine Fourier orthogonality and
synthesis, and unconditional non-vacuity witnesses from Section 3 of Stefano Berrone and Tommaso
Vanzan, *Weak scalability of domain decomposition methods for discrete fracture networks*
(`arXiv:2211.12098`, `Vanzan_mini06.tex`, lines 265–325).

## Main declarations

- **2D rectangular fracture PDE and OSM**: `modeWaveNumber`, `HasOneSidedDerivAt₁`,
  `Is2DHarmonicFracture`, `SolvesFracture2D`, `Is2DOSMStep`.
- **Separated mode-`ω` ODE and `k = 0` reductions**: `SolvesMode1D`, `solvesMode1D_zero_iff`,
  `solvesMode1D_congr`, `is2DHarmonicFracture_mul_cos_of_solvesMode1D`, `SolvesModeFracture1D`,
  `solvesModeFracture1D_zero_iff`, `Is2DModeOSMStep`, `is2DModeOSMStep_zero_iff`.
- **Fourier cosine orthogonality, synthesis, and non-vacuity**: `solvesFracture2D_mul_cos`,
  `is2DOSMStep_mul_cos`, `is2DOSMStep_fourierSum`, `fourierCosMode2D`,
  `fourierCosMode2D_fourierSum`, `exists_nontrivial_is2DHarmonicFracture`,
- `Vanzan_mini06.tex`, lines 318–325: `fourierCosMode2D`, `fourierCosMode2D_fourierSum`.
-/

public section

namespace Papers.arxiv_2211_12098

noncomputable section

open Filter Set Topology
open scoped Real Interval

/-! ### 1. Wave Number and 2D Fracture Geometry, PDE, and OSM -/

/-- Transverse Fourier wave number `ω_k = k * π / L` for mode index `k` and width `L`. -/
def modeWaveNumber (L k : ℝ) : ℝ := k * Real.pi / L

theorem modeWaveNumber_def (L k : ℝ) : modeWaveNumber L k = k * Real.pi / L := by
  unfold modeWaveNumber; rfl

@[simp]
theorem modeWaveNumber_zero (L : ℝ) : modeWaveNumber L 0 = 0 := by simp [modeWaveNumber_def]

theorem modeWaveNumber_pos {L k : ℝ} (hL : 0 < L) (hk : 0 < k) : 0 < modeWaveNumber L k := by
  rw [modeWaveNumber_def]; exact div_pos (mul_pos hk Real.pi_pos) hL

theorem modeWaveNumber_ne_zero {L k : ℝ} (hL : L ≠ 0) (hk : k ≠ 0) : modeWaveNumber L k ≠ 0 := by
  rw [modeWaveNumber_def]; exact div_ne_zero (mul_ne_zero hk Real.pi_ne_zero) hL

/-- One-sided left and right partial derivatives of `u : ℝ × ℝ → ℝ` with respect to `τ₁`
along the trace line `τ₁ = γ` at transverse coordinate `τ₂`. -/
def HasOneSidedDerivAt₁ (u : ℝ × ℝ → ℝ) (γ τ₂ dL dR : ℝ) : Prop :=
  HasOneSidedDerivAt (fun τ₁ ↦ u (τ₁, τ₂)) γ dL dR

theorem hasOneSidedDerivAt₁_def (u : ℝ × ℝ → ℝ) (γ τ₂ dL dR : ℝ) :
    HasOneSidedDerivAt₁ u γ τ₂ dL dR = HasOneSidedDerivAt (fun τ₁ ↦ u (τ₁, τ₂)) γ dL dR := by
  unfold HasOneSidedDerivAt₁; rfl

@[simp, grind =]
theorem hasOneSidedDerivAt₁_iff (u : ℝ × ℝ → ℝ) (γ τ₂ dL dR : ℝ) :
    HasOneSidedDerivAt₁ u γ τ₂ dL dR ↔ HasOneSidedDerivAt (fun τ₁ ↦ u (τ₁, τ₂)) γ dL dR := by
  unfold HasOneSidedDerivAt₁; exact Iff.rfl

/-- Classical 2D Laplace equation `-ν * (∂_{τ₁τ₁} u + ∂_{τ₂τ₂} u) = 0` on `(a, b) × (0, L)`
with continuity on `[a, b] × [0, L]` and homogeneous Neumann conditions at `τ₂ = 0, L`. -/
def Is2DHarmonicFracture (ν L : ℝ) (u : ℝ × ℝ → ℝ) (a b : ℝ) : Prop :=
  ContinuousOn u (Set.Icc a b ×ˢ Set.Icc 0 L) ∧
    (∃ u₁ u₂ u₁₁ u₂₂ : ℝ × ℝ → ℝ, ∀ x ∈ Set.Ioo a b ×ˢ Set.Ioo 0 L,
      HasDerivAt (fun t ↦ u (t, x.2)) (u₁ x) x.1 ∧ HasDerivAt (fun t ↦ u₁ (t, x.2)) (u₁₁ x) x.1 ∧
      HasDerivAt (fun s ↦ u (x.1, s)) (u₂ x) x.2 ∧ HasDerivAt (fun s ↦ u₂ (x.1, s)) (u₂₂ x) x.2 ∧
      -ν * (u₁₁ x + u₂₂ x) = 0) ∧
    (∀ τ₁ ∈ Set.Ioo a b, HasDerivWithinAt (fun s ↦ u (τ₁, s)) 0 (Set.Ici 0) 0 ∧
      HasDerivWithinAt (fun s ↦ u (τ₁, s)) 0 (Set.Iic L) L)

theorem is2DHarmonicFracture_def (ν L : ℝ) (u : ℝ × ℝ → ℝ) (a b : ℝ) :
    Is2DHarmonicFracture ν L u a b = (ContinuousOn u (Set.Icc a b ×ˢ Set.Icc 0 L) ∧
      (∃ u₁ u₂ u₁₁ u₂₂ : ℝ × ℝ → ℝ, ∀ x ∈ Set.Ioo a b ×ˢ Set.Ioo 0 L,
        HasDerivAt (fun t ↦ u (t, x.2)) (u₁ x) x.1 ∧
        HasDerivAt (fun t ↦ u₁ (t, x.2)) (u₁₁ x) x.1 ∧
        HasDerivAt (fun s ↦ u (x.1, s)) (u₂ x) x.2 ∧
        HasDerivAt (fun s ↦ u₂ (x.1, s)) (u₂₂ x) x.2 ∧ -ν * (u₁₁ x + u₂₂ x) = 0) ∧
      (∀ τ₁ ∈ Set.Ioo a b, HasDerivWithinAt (fun s ↦ u (τ₁, s)) 0 (Set.Ici 0) 0 ∧
        HasDerivWithinAt (fun s ↦ u (τ₁, s)) 0 (Set.Iic L) L)) := by
  unfold Is2DHarmonicFracture; rfl

/-- Homogeneous 2D fracture PDE, transverse Neumann BCs, trace regularity, and endpoint BCs
on rectangular fracture `F_j = [0, L]^2` (`j : Fin N`, `2 ≤ N`). -/
def SolvesFracture2D (bc : BoundaryKind) (N : ℕ) (L γ₁ γ₂ ν : ℝ)
    (u : ℝ × ℝ → ℝ) (j : Fin N) : Prop :=
  2 ≤ N ∧ if j.val = 0 then
    Is2DHarmonicFracture ν L u 0 γ₂ ∧ Is2DHarmonicFracture ν L u γ₂ L ∧
    (∀ τ₂ ∈ Set.Ioo 0 L, ∃ dL dR, HasOneSidedDerivAt₁ u γ₂ τ₂ dL dR) ∧
    (∀ τ₂ ∈ Set.Icc 0 L, u (0, τ₂) = 0) ∧ (∀ τ₂ ∈ Set.Icc 0 L, match bc with
      | .dirichlet => u (L, τ₂) = 0
      | .neumann => HasDerivWithinAt (fun t ↦ u (t, τ₂)) 0 (Set.Iic L) L)
  else if j.val + 1 = N then
    Is2DHarmonicFracture ν L u 0 γ₁ ∧ Is2DHarmonicFracture ν L u γ₁ L ∧
    (∀ τ₂ ∈ Set.Ioo 0 L, ∃ dL dR, HasOneSidedDerivAt₁ u γ₁ τ₂ dL dR) ∧
    (∀ τ₂ ∈ Set.Icc 0 L, match bc with
      | .dirichlet => u (0, τ₂) = 0
      | .neumann => HasDerivWithinAt (fun t ↦ u (t, τ₂)) 0 (Set.Ici 0) 0) ∧
    (∀ τ₂ ∈ Set.Icc 0 L, u (L, τ₂) = 0)
  else
    Is2DHarmonicFracture ν L u 0 γ₁ ∧ Is2DHarmonicFracture ν L u γ₁ γ₂ ∧
    Is2DHarmonicFracture ν L u γ₂ L ∧
    (∀ τ₂ ∈ Set.Ioo 0 L, ∃ dL dR, HasOneSidedDerivAt₁ u γ₁ τ₂ dL dR) ∧
    (∀ τ₂ ∈ Set.Ioo 0 L, ∃ dL dR, HasOneSidedDerivAt₁ u γ₂ τ₂ dL dR) ∧
    (∀ τ₂ ∈ Set.Icc 0 L, match bc with
      | .dirichlet => u (0, τ₂) = 0 ∧ u (L, τ₂) = 0
      | .neumann => HasDerivWithinAt (fun t ↦ u (t, τ₂)) 0 (Set.Ici 0) 0 ∧
        HasDerivWithinAt (fun t ↦ u (t, τ₂)) 0 (Set.Iic L) L)

theorem solvesFracture2D_def (bc : BoundaryKind) (N : ℕ) (L γ₁ γ₂ ν : ℝ)
    (u : ℝ × ℝ → ℝ) (j : Fin N) :
    SolvesFracture2D bc N L γ₁ γ₂ ν u j = (2 ≤ N ∧ if j.val = 0 then
      Is2DHarmonicFracture ν L u 0 γ₂ ∧ Is2DHarmonicFracture ν L u γ₂ L ∧
      (∀ τ₂ ∈ Set.Ioo 0 L, ∃ dL dR, HasOneSidedDerivAt₁ u γ₂ τ₂ dL dR) ∧
      (∀ τ₂ ∈ Set.Icc 0 L, u (0, τ₂) = 0) ∧ (∀ τ₂ ∈ Set.Icc 0 L, match bc with
        | .dirichlet => u (L, τ₂) = 0
        | .neumann => HasDerivWithinAt (fun t ↦ u (t, τ₂)) 0 (Set.Iic L) L)
    else if j.val + 1 = N then
      Is2DHarmonicFracture ν L u 0 γ₁ ∧ Is2DHarmonicFracture ν L u γ₁ L ∧
      (∀ τ₂ ∈ Set.Ioo 0 L, ∃ dL dR, HasOneSidedDerivAt₁ u γ₁ τ₂ dL dR) ∧
      (∀ τ₂ ∈ Set.Icc 0 L, match bc with
        | .dirichlet => u (0, τ₂) = 0
        | .neumann => HasDerivWithinAt (fun t ↦ u (t, τ₂)) 0 (Set.Ici 0) 0) ∧
      (∀ τ₂ ∈ Set.Icc 0 L, u (L, τ₂) = 0)
    else
      Is2DHarmonicFracture ν L u 0 γ₁ ∧ Is2DHarmonicFracture ν L u γ₁ γ₂ ∧
      Is2DHarmonicFracture ν L u γ₂ L ∧
      (∀ τ₂ ∈ Set.Ioo 0 L, ∃ dL dR, HasOneSidedDerivAt₁ u γ₁ τ₂ dL dR) ∧
      (∀ τ₂ ∈ Set.Ioo 0 L, ∃ dL dR, HasOneSidedDerivAt₁ u γ₂ τ₂ dL dR) ∧
      (∀ τ₂ ∈ Set.Icc 0 L, match bc with
        | .dirichlet => u (0, τ₂) = 0 ∧ u (L, τ₂) = 0
        | .neumann => HasDerivWithinAt (fun t ↦ u (t, τ₂)) 0 (Set.Ici 0) 0 ∧
          HasDerivWithinAt (fun t ↦ u (t, τ₂)) 0 (Set.Iic L) L)) := by
  unfold SolvesFracture2D; rfl

/-- One 2D homogeneous OSM error step from `ePrev` to `eNext` with conormal flux jumps
`ν_j * [[∂_{τ₁} e_j]]` and Robin parameters `sMinus, sPlus` along each trace segment `S_m`. -/
def Is2DOSMStep (bc : BoundaryKind) (N : ℕ) (L γ₁ γ₂ : ℝ) (ν : Fin N → ℝ)
    (ePrev eNext : Fin N → ℝ × ℝ → ℝ) (sMinus sPlus : Fin (N - 1) → ℝ) : Prop :=
  IsStaircaseGeom L γ₁ γ₂ ∧ 2 ≤ N ∧
    (∀ j : Fin N, SolvesFracture2D bc N L γ₁ γ₂ (ν j) (eNext j) j) ∧
    (∀ m : Fin (N - 1), ∀ τ₂ ∈ Set.Ioo 0 L, ∃ dLm dRm dLsPrev dRsPrev,
      HasOneSidedDerivAt₁ (eNext ⟨m.val, by omega⟩) γ₂ τ₂ dLm dRm ∧
      HasOneSidedDerivAt₁ (ePrev ⟨m.val + 1, by omega⟩) γ₁ τ₂ dLsPrev dRsPrev ∧
      ν ⟨m.val, by omega⟩ * derivJump dLm dRm + sMinus m * eNext ⟨m.val, by omega⟩ (γ₂, τ₂) =
        -(ν ⟨m.val + 1, by omega⟩ * derivJump dLsPrev dRsPrev) +
          sMinus m * ePrev ⟨m.val + 1, by omega⟩ (γ₁, τ₂)) ∧
    (∀ m : Fin (N - 1), ∀ τ₂ ∈ Set.Ioo 0 L, ∃ dLs dRs dLmPrev dRmPrev,
      HasOneSidedDerivAt₁ (eNext ⟨m.val + 1, by omega⟩) γ₁ τ₂ dLs dRs ∧
      HasOneSidedDerivAt₁ (ePrev ⟨m.val, by omega⟩) γ₂ τ₂ dLmPrev dRmPrev ∧
      ν ⟨m.val + 1, by omega⟩ * derivJump dLs dRs + sPlus m * eNext ⟨m.val + 1, by omega⟩ (γ₁, τ₂) =
        -(ν ⟨m.val, by omega⟩ * derivJump dLmPrev dRmPrev) +
          sPlus m * ePrev ⟨m.val, by omega⟩ (γ₂, τ₂))

theorem is2DOSMStep_def (bc : BoundaryKind) (N : ℕ) (L γ₁ γ₂ : ℝ) (ν : Fin N → ℝ)
    (ePrev eNext : Fin N → ℝ × ℝ → ℝ) (sMinus sPlus : Fin (N - 1) → ℝ) :
    Is2DOSMStep bc N L γ₁ γ₂ ν ePrev eNext sMinus sPlus =
      (IsStaircaseGeom L γ₁ γ₂ ∧ 2 ≤ N ∧
        (∀ j : Fin N, SolvesFracture2D bc N L γ₁ γ₂ (ν j) (eNext j) j) ∧
        (∀ m : Fin (N - 1), ∀ τ₂ ∈ Set.Ioo 0 L, ∃ dLm dRm dLsPrev dRsPrev,
          HasOneSidedDerivAt₁ (eNext ⟨m.val, by omega⟩) γ₂ τ₂ dLm dRm ∧
          HasOneSidedDerivAt₁ (ePrev ⟨m.val + 1, by omega⟩) γ₁ τ₂ dLsPrev dRsPrev ∧
          ν ⟨m.val, by omega⟩ * derivJump dLm dRm + sMinus m * eNext ⟨m.val, by omega⟩ (γ₂, τ₂) =
            -(ν ⟨m.val + 1, by omega⟩ * derivJump dLsPrev dRsPrev) +
              sMinus m * ePrev ⟨m.val + 1, by omega⟩ (γ₁, τ₂)) ∧
        (∀ m : Fin (N - 1), ∀ τ₂ ∈ Set.Ioo 0 L, ∃ dLs dRs dLmPrev dRmPrev,
          HasOneSidedDerivAt₁ (eNext ⟨m.val + 1, by omega⟩) γ₁ τ₂ dLs dRs ∧
          HasOneSidedDerivAt₁ (ePrev ⟨m.val, by omega⟩) γ₂ τ₂ dLmPrev dRmPrev ∧
          ν ⟨m.val + 1, by omega⟩ * derivJump dLs dRs +
              sPlus m * eNext ⟨m.val + 1, by omega⟩ (γ₁, τ₂) =
            -(ν ⟨m.val, by omega⟩ * derivJump dLmPrev dRmPrev) +
              sPlus m * ePrev ⟨m.val, by omega⟩ (γ₂, τ₂))) := by
  unfold Is2DOSMStep; rfl

/-! ### 2. Separated Mode-ω ODE and k = 0 Reduction -/

/-- Separated mode-`ω` 1D ODE `-ν * (v'' - ω^2 * v) = 0` on `(a, b)` with continuity on `[a, b]`. -/
def SolvesMode1D (ν ω : ℝ) (v : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContinuousOn v (Set.Icc a b) ∧ ∃ v' v'' : ℝ → ℝ, ∀ τ ∈ Set.Ioo a b,
    HasDerivAt v (v' τ) τ ∧ HasDerivAt v' (v'' τ) τ ∧ -ν * (v'' τ - ω ^ 2 * v τ) = 0

theorem solvesMode1D_def (ν ω : ℝ) (v : ℝ → ℝ) (a b : ℝ) :
    SolvesMode1D ν ω v a b = (ContinuousOn v (Set.Icc a b) ∧ ∃ v' v'' : ℝ → ℝ,
      ∀ τ ∈ Set.Ioo a b, HasDerivAt v (v' τ) τ ∧ HasDerivAt v' (v'' τ) τ ∧
        -ν * (v'' τ - ω ^ 2 * v τ) = 0) := by
  unfold SolvesMode1D; rfl

@[simp, grind =]
theorem solvesMode1D_iff (ν ω : ℝ) (v : ℝ → ℝ) (a b : ℝ) :
    SolvesMode1D ν ω v a b ↔ ContinuousOn v (Set.Icc a b) ∧ ∃ v' v'' : ℝ → ℝ,
      ∀ τ ∈ Set.Ioo a b, HasDerivAt v (v' τ) τ ∧ HasDerivAt v' (v'' τ) τ ∧
        -ν * (v'' τ - ω ^ 2 * v τ) = 0 := by
  rw [solvesMode1D_def]

/-- At wave number `ω = 0`, `SolvesMode1D` reduces identically to `SolvesOnIoo ν (fun _ ↦ 0)`. -/
theorem solvesMode1D_zero_iff (ν : ℝ) (v : ℝ → ℝ) (a b : ℝ) :
    SolvesMode1D ν 0 v a b ↔ SolvesOnIoo ν (fun _ ↦ 0) v a b := by
  simp [solvesMode1D_iff, solvesOnIoo_iff]

/-- Congruence of `SolvesMode1D` under `Set.EqOn` on `[a, b]`. -/
theorem solvesMode1D_congr {ν ω : ℝ} {u v : ℝ → ℝ} {a b : ℝ}
    (huv : Set.EqOn u v (Set.Icc a b)) (hv : SolvesMode1D ν ω v a b) :
    SolvesMode1D ν ω u a b := by
  rw [solvesMode1D_def] at hv ⊢; rcases hv with ⟨hcv, v', v'', hv'⟩
  refine ⟨hcv.congr huv, v', v'', fun τ hτ ↦ ?_⟩
  have hev : u =ᶠ[𝓝 τ] v := Filter.eventuallyEq_of_mem (Icc_mem_nhds hτ.1 hτ.2) fun _ hx ↦ huv hx
  exact ⟨(hv' τ hτ).1.congr_of_eventuallyEq hev, (hv' τ hτ).2.1,
    by rw [huv ⟨hτ.1.le, hτ.2.le⟩]; exact (hv' τ hτ).2.2⟩

/-- Separation of variables: if `v` solves `SolvesMode1D ν (modeWaveNumber L n) v a b`, then
`v(τ₁) * cos(ω_n * τ₂)` satisfies `Is2DHarmonicFracture`. -/
theorem is2DHarmonicFracture_mul_cos_of_solvesMode1D {ν L a b : ℝ} {n : ℕ} {v : ℝ → ℝ}
    (hL : 0 < L) (hv : SolvesMode1D ν (modeWaveNumber L (n : ℝ)) v a b) :
    Is2DHarmonicFracture ν L
      (fun x : ℝ × ℝ ↦ v x.1 * Real.cos (modeWaveNumber L (n : ℝ) * x.2)) a b := by
  set ω := modeWaveNumber L (n : ℝ)
  rw [solvesMode1D_def] at hv; rcases hv with ⟨hcont, v', v'', hv'⟩; rw [is2DHarmonicFracture_def]
  have hcos : ∀ s : ℝ, HasDerivAt (fun t ↦ Real.cos (ω * t)) (-Real.sin (ω * s) * ω) s :=
    fun s ↦ ((Real.hasDerivAt_cos (ω * s)).comp s
      ((hasDerivAt_id s).const_mul ω)).congr_deriv (by ring)
  have hsin : ∀ s : ℝ,
      HasDerivAt (fun t ↦ -Real.sin (ω * t) * ω) (-(Real.cos (ω * s) * ω) * ω) s :=
    fun s ↦ (((Real.hasDerivAt_sin (ω * s)).comp s
      ((hasDerivAt_id s).const_mul ω)).neg.mul_const ω).congr_deriv (by ring)
  refine ⟨(hcont.comp continuous_fst.continuousOn fun x hx ↦ (Set.mem_prod.mp hx).1).mul
    (by fun_prop), ?_, ?_⟩
  · refine ⟨fun x ↦ v' x.1 * Real.cos (ω * x.2), fun x ↦ v x.1 * (-Real.sin (ω * x.2) * ω),
      fun x ↦ v'' x.1 * Real.cos (ω * x.2),
      fun x ↦ v x.1 * (-(Real.cos (ω * x.2) * ω) * ω), fun x hx ↦ ?_⟩
    rw [Set.mem_prod] at hx; rcases hv' x.1 hx.1 with ⟨hv1, hv2, hpde⟩
    refine ⟨hv1.mul_const (Real.cos (ω * x.2)), hv2.mul_const (Real.cos (ω * x.2)),
      (hcos x.2).const_mul (v x.1), (hsin x.2).const_mul (v x.1), ?_⟩
    calc -ν * (v'' x.1 * Real.cos (ω * x.2) + v x.1 * (-(Real.cos (ω * x.2) * ω) * ω))
        = (-ν * (v'' x.1 - ω ^ 2 * v x.1)) * Real.cos (ω * x.2) := by ring
      _ = 0 := by rw [hpde, zero_mul]
  · intro τ₁ _
    have hωL : ω * L = (n : ℝ) * Real.pi := by
      simp only [ω, modeWaveNumber_def]; exact div_mul_cancel₀ _ hL.ne'
    exact ⟨(((hcos 0).const_mul (v τ₁)).congr_deriv (by simp)).hasDerivWithinAt,
      (((hcos L).const_mul (v τ₁)).congr_deriv
        (by rw [hωL, Real.sin_nat_mul_pi]; ring)).hasDerivWithinAt⟩

/-- Homogeneous mode-`ω` PDE, trace regularity, and endpoint BCs on fracture `j : Fin N`. -/
def SolvesModeFracture1D (bc : BoundaryKind) (N : ℕ) (L γ₁ γ₂ ν ω : ℝ)
    (v : ℝ → ℝ) (j : Fin N) : Prop :=
  2 ≤ N ∧ if j.val = 0 then
    SolvesMode1D ν ω v 0 γ₂ ∧ SolvesMode1D ν ω v γ₂ L ∧
    (∃ dL dR, HasOneSidedDerivAt v γ₂ dL dR) ∧ v 0 = 0 ∧
    match bc with | .dirichlet => v L = 0 | .neumann => HasDerivWithinAt v 0 (Set.Iic L) L
  else if j.val + 1 = N then
    SolvesMode1D ν ω v 0 γ₁ ∧ SolvesMode1D ν ω v γ₁ L ∧
    (∃ dL dR, HasOneSidedDerivAt v γ₁ dL dR) ∧
    (match bc with | .dirichlet => v 0 = 0 | .neumann => HasDerivWithinAt v 0 (Set.Ici 0) 0) ∧
    v L = 0
  else
    SolvesMode1D ν ω v 0 γ₁ ∧ SolvesMode1D ν ω v γ₁ γ₂ ∧ SolvesMode1D ν ω v γ₂ L ∧
    (∃ dL dR, HasOneSidedDerivAt v γ₁ dL dR) ∧ (∃ dL dR, HasOneSidedDerivAt v γ₂ dL dR) ∧
    match bc with
    | .dirichlet => v 0 = 0 ∧ v L = 0
    | .neumann => HasDerivWithinAt v 0 (Set.Ici 0) 0 ∧ HasDerivWithinAt v 0 (Set.Iic L) L

theorem solvesModeFracture1D_def (bc : BoundaryKind) (N : ℕ) (L γ₁ γ₂ ν ω : ℝ)
    (v : ℝ → ℝ) (j : Fin N) :
    SolvesModeFracture1D bc N L γ₁ γ₂ ν ω v j = (2 ≤ N ∧ if j.val = 0 then
      SolvesMode1D ν ω v 0 γ₂ ∧ SolvesMode1D ν ω v γ₂ L ∧
      (∃ dL dR, HasOneSidedDerivAt v γ₂ dL dR) ∧ v 0 = 0 ∧
      match bc with | .dirichlet => v L = 0 | .neumann => HasDerivWithinAt v 0 (Set.Iic L) L
    else if j.val + 1 = N then
      SolvesMode1D ν ω v 0 γ₁ ∧ SolvesMode1D ν ω v γ₁ L ∧
      (∃ dL dR, HasOneSidedDerivAt v γ₁ dL dR) ∧
      (match bc with | .dirichlet => v 0 = 0 | .neumann => HasDerivWithinAt v 0 (Set.Ici 0) 0) ∧
      v L = 0
    else
      SolvesMode1D ν ω v 0 γ₁ ∧ SolvesMode1D ν ω v γ₁ γ₂ ∧ SolvesMode1D ν ω v γ₂ L ∧
      (∃ dL dR, HasOneSidedDerivAt v γ₁ dL dR) ∧ (∃ dL dR, HasOneSidedDerivAt v γ₂ dL dR) ∧
      match bc with
      | .dirichlet => v 0 = 0 ∧ v L = 0
      | .neumann =>
        HasDerivWithinAt v 0 (Set.Ici 0) 0 ∧ HasDerivWithinAt v 0 (Set.Iic L) L) := by
  unfold SolvesModeFracture1D; rfl

/-- At wave number `ω = 0`, `SolvesModeFracture1D` reduces identically to `SolvesFracture1D`. -/
theorem solvesModeFracture1D_zero_iff (bc : BoundaryKind) (N : ℕ) (L γ₁ γ₂ ν : ℝ)
    (v : ℝ → ℝ) (j : Fin N) :
    SolvesModeFracture1D bc N L γ₁ γ₂ ν 0 v j ↔
      SolvesFracture1D bc N L γ₁ γ₂ ν (fun _ ↦ 0) v j := by
  simp only [solvesModeFracture1D_def, solvesFracture1D_def, solvesMode1D_zero_iff]; exact Iff.rfl

/-- One mode-`ω` homogeneous OSM error step from `ePrev` to `eNext` with conormal flux jumps
`ν_j * [[∂_{τ₁} e_j]]` and Robin parameters `sMinus, sPlus`. -/
def Is2DModeOSMStep (bc : BoundaryKind) (N : ℕ) (L γ₁ γ₂ : ℝ) (ν : Fin N → ℝ) (ω : ℝ)
    (ePrev eNext : Fin N → ℝ → ℝ) (sMinus sPlus : Fin (N - 1) → ℝ) : Prop :=
  IsStaircaseGeom L γ₁ γ₂ ∧ 2 ≤ N ∧
    (∀ j : Fin N, SolvesModeFracture1D bc N L γ₁ γ₂ (ν j) ω (eNext j) j) ∧
    (∀ m : Fin (N - 1), ∃ dLm dRm dLsPrev dRsPrev,
      HasOneSidedDerivAt (eNext ⟨m.val, by omega⟩) γ₂ dLm dRm ∧
      HasOneSidedDerivAt (ePrev ⟨m.val + 1, by omega⟩) γ₁ dLsPrev dRsPrev ∧
      ν ⟨m.val, by omega⟩ * derivJump dLm dRm + sMinus m * eNext ⟨m.val, by omega⟩ γ₂ =
        -(ν ⟨m.val + 1, by omega⟩ * derivJump dLsPrev dRsPrev) +
          sMinus m * ePrev ⟨m.val + 1, by omega⟩ γ₁) ∧
    (∀ m : Fin (N - 1), ∃ dLs dRs dLmPrev dRmPrev,
      HasOneSidedDerivAt (eNext ⟨m.val + 1, by omega⟩) γ₁ dLs dRs ∧
      HasOneSidedDerivAt (ePrev ⟨m.val, by omega⟩) γ₂ dLmPrev dRmPrev ∧
      ν ⟨m.val + 1, by omega⟩ * derivJump dLs dRs + sPlus m * eNext ⟨m.val + 1, by omega⟩ γ₁ =
        -(ν ⟨m.val, by omega⟩ * derivJump dLmPrev dRmPrev) +
          sPlus m * ePrev ⟨m.val, by omega⟩ γ₂)

theorem is2DModeOSMStep_def (bc : BoundaryKind) (N : ℕ) (L γ₁ γ₂ : ℝ) (ν : Fin N → ℝ) (ω : ℝ)
    (ePrev eNext : Fin N → ℝ → ℝ) (sMinus sPlus : Fin (N - 1) → ℝ) :
    Is2DModeOSMStep bc N L γ₁ γ₂ ν ω ePrev eNext sMinus sPlus =
      (IsStaircaseGeom L γ₁ γ₂ ∧ 2 ≤ N ∧
        (∀ j : Fin N, SolvesModeFracture1D bc N L γ₁ γ₂ (ν j) ω (eNext j) j) ∧
        (∀ m : Fin (N - 1), ∃ dLm dRm dLsPrev dRsPrev,
          HasOneSidedDerivAt (eNext ⟨m.val, by omega⟩) γ₂ dLm dRm ∧
          HasOneSidedDerivAt (ePrev ⟨m.val + 1, by omega⟩) γ₁ dLsPrev dRsPrev ∧
          ν ⟨m.val, by omega⟩ * derivJump dLm dRm + sMinus m * eNext ⟨m.val, by omega⟩ γ₂ =
            -(ν ⟨m.val + 1, by omega⟩ * derivJump dLsPrev dRsPrev) +
              sMinus m * ePrev ⟨m.val + 1, by omega⟩ γ₁) ∧
        (∀ m : Fin (N - 1), ∃ dLs dRs dLmPrev dRmPrev,
          HasOneSidedDerivAt (eNext ⟨m.val + 1, by omega⟩) γ₁ dLs dRs ∧
          HasOneSidedDerivAt (ePrev ⟨m.val, by omega⟩) γ₂ dLmPrev dRmPrev ∧
          ν ⟨m.val + 1, by omega⟩ * derivJump dLs dRs + sPlus m * eNext ⟨m.val + 1, by omega⟩ γ₁ =
            -(ν ⟨m.val, by omega⟩ * derivJump dLmPrev dRmPrev) +
              sPlus m * ePrev ⟨m.val, by omega⟩ γ₂)) := by
  unfold Is2DModeOSMStep; rfl

/-- At wave number `ω = 0`, the 2D mode OSM step reduces identically to `Is1DOSMStep`. -/
theorem is2DModeOSMStep_zero_iff (bc : BoundaryKind) (N : ℕ) (L γ₁ γ₂ : ℝ)
    (ν : Fin N → ℝ) (ePrev eNext : Fin N → ℝ → ℝ) (sMinus sPlus : Fin (N - 1) → ℝ) :
    Is2DModeOSMStep bc N L γ₁ γ₂ ν 0 ePrev eNext sMinus sPlus ↔
      Is1DOSMStep bc N L γ₁ γ₂ ν (fun _ _ ↦ 0) ePrev eNext sMinus sPlus := by
  simp only [is2DModeOSMStep_def, is1DOSMStep_def, solvesModeFracture1D_zero_iff]

/-! ### 3. Fourier Cosine Orthogonality, Mode Extraction, and 2D Synthesis -/

private lemma osd₁_mul_cos {v : ℝ → ℝ} {γ dL dR : ℝ} (ω τ₂ : ℝ)
    (hd : HasOneSidedDerivAt v γ dL dR) :
    HasOneSidedDerivAt₁ (fun x : ℝ × ℝ ↦ v x.1 * Real.cos (ω * x.2)) γ τ₂
      (dL * Real.cos (ω * τ₂)) (dR * Real.cos (ω * τ₂)) := by
  rw [hasOneSidedDerivAt₁_iff, hasOneSidedDerivAt_iff] at *
  exact ⟨hd.1.mul_const (Real.cos (ω * τ₂)), hd.2.mul_const (Real.cos (ω * τ₂))⟩

private lemma osd₁_add {u w : ℝ × ℝ → ℝ} {γ τ₂ a b c d : ℝ}
    (hu : HasOneSidedDerivAt₁ u γ τ₂ a b) (hw : HasOneSidedDerivAt₁ w γ τ₂ c d) :
    HasOneSidedDerivAt₁ (fun x ↦ u x + w x) γ τ₂ (a + c) (b + d) := by
  rw [hasOneSidedDerivAt₁_iff, hasOneSidedDerivAt_iff] at *
  exact ⟨hu.1.fun_add hw.1, hu.2.fun_add hw.2⟩

private lemma harmonic2D_add {ν L a b : ℝ} {u w : ℝ × ℝ → ℝ}
    (hu : Is2DHarmonicFracture ν L u a b) (hw : Is2DHarmonicFracture ν L w a b) :
    Is2DHarmonicFracture ν L (fun x ↦ u x + w x) a b := by
  rw [is2DHarmonicFracture_def] at *; rcases hu with ⟨hcu, ⟨u₁, u₂, u₁₁, u₂₂, hu'⟩, hnu⟩
  rcases hw with ⟨hcw, ⟨w₁, w₂, w₁₁, w₂₂, hw'⟩, hnw⟩
  refine ⟨hcu.add hcw, ⟨fun x ↦ u₁ x + w₁ x, fun x ↦ u₂ x + w₂ x, fun x ↦ u₁₁ x + w₁₁ x,
    fun x ↦ u₂₂ x + w₂₂ x, fun x hx ↦ ⟨(hu' x hx).1.fun_add (hw' x hx).1,
      (hu' x hx).2.1.fun_add (hw' x hx).2.1, (hu' x hx).2.2.1.fun_add (hw' x hx).2.2.1,
      (hu' x hx).2.2.2.1.fun_add (hw' x hx).2.2.2.1,
      by linear_combination (hu' x hx).2.2.2.2 + (hw' x hx).2.2.2.2⟩⟩,
    fun τ₁ hτ ↦ ⟨((hnu τ₁ hτ).1.fun_add (hnw τ₁ hτ).1).congr_deriv (add_zero 0),
      ((hnu τ₁ hτ).2.fun_add (hnw τ₁ hτ).2).congr_deriv (add_zero 0)⟩⟩

private lemma neumann_add {s : Set ℝ} {c : ℝ} {u w : ℝ → ℝ}
    (hu : HasDerivWithinAt u 0 s c) (hw : HasDerivWithinAt w 0 s c) :
    HasDerivWithinAt (fun t ↦ u t + w t) 0 s c :=
  (hu.fun_add hw).congr_deriv (add_zero 0)

private lemma exists_osd₁_add {u w : ℝ × ℝ → ℝ} {γ τ₂ : ℝ}
    (hu : ∃ dL dR, HasOneSidedDerivAt₁ u γ τ₂ dL dR)
    (hw : ∃ dL dR, HasOneSidedDerivAt₁ w γ τ₂ dL dR) :
    ∃ dL dR, HasOneSidedDerivAt₁ (fun x ↦ u x + w x) γ τ₂ dL dR := by
  rcases hu with ⟨a, b, ha⟩; rcases hw with ⟨c, d, hc⟩; exact ⟨a + c, b + d, osd₁_add ha hc⟩

private lemma solvesFracture2D_add {bc : BoundaryKind} {N : ℕ} {L γ₁ γ₂ ν : ℝ}
    {u w : ℝ × ℝ → ℝ} {j : Fin N}
    (hu : SolvesFracture2D bc N L γ₁ γ₂ ν u j) (hw : SolvesFracture2D bc N L γ₁ γ₂ ν w j) :
    SolvesFracture2D bc N L γ₁ γ₂ ν (fun x ↦ u x + w x) j := by
  rw [solvesFracture2D_def] at *; refine ⟨hu.1, ?_⟩
  rcases hu with ⟨_, hu⟩; rcases hw with ⟨_, hw⟩; split_ifs at hu hw ⊢
  · rcases hu with ⟨h1, h2, hd1, h0, hL⟩; rcases hw with ⟨w1, w2, wd1, w0, wL⟩
    refine ⟨harmonic2D_add h1 w1, harmonic2D_add h2 w2,
      fun τ₂ hτ ↦ exists_osd₁_add (hd1 τ₂ hτ) (wd1 τ₂ hτ),
      fun τ₂ hτ ↦ by simp [h0 τ₂ hτ, w0 τ₂ hτ], fun τ₂ hτ ↦ ?_⟩
    have huL := hL τ₂ hτ; have hwL := wL τ₂ hτ
    cases bc <;> dsimp only at huL hwL ⊢ <;> [simp [huL, hwL]; exact neumann_add huL hwL]
  · rcases hu with ⟨h1, h2, hd1, h0, hL⟩; rcases hw with ⟨w1, w2, wd1, w0, wL⟩
    refine ⟨harmonic2D_add h1 w1, harmonic2D_add h2 w2,
      fun τ₂ hτ ↦ exists_osd₁_add (hd1 τ₂ hτ) (wd1 τ₂ hτ),
      fun τ₂ hτ ↦ ?_, fun τ₂ hτ ↦ by simp [hL τ₂ hτ, wL τ₂ hτ]⟩
    have hu0 := h0 τ₂ hτ; have hw0 := w0 τ₂ hτ
    cases bc <;> dsimp only at hu0 hw0 ⊢ <;> [simp [hu0, hw0]; exact neumann_add hu0 hw0]
  · rcases hu with ⟨h1, h2, h3, hd1, hd2, hbc⟩; rcases hw with ⟨w1, w2, w3, wd1, wd2, wbc⟩
    refine ⟨harmonic2D_add h1 w1, harmonic2D_add h2 w2, harmonic2D_add h3 w3,
      fun τ₂ hτ ↦ exists_osd₁_add (hd1 τ₂ hτ) (wd1 τ₂ hτ),
      fun τ₂ hτ ↦ exists_osd₁_add (hd2 τ₂ hτ) (wd2 τ₂ hτ), fun τ₂ hτ ↦ ?_⟩
    have hubc := hbc τ₂ hτ; have hwbc := wbc τ₂ hτ
    cases bc <;> dsimp only at hubc hwbc ⊢ <;>
      [exact ⟨by simp [hubc.1, hwbc.1], by simp [hubc.2, hwbc.2]⟩;
       exact ⟨neumann_add hubc.1 hwbc.1, neumann_add hubc.2 hwbc.2⟩]

private lemma is2DOSMStep_add {bc : BoundaryKind} {N : ℕ} {L γ₁ γ₂ : ℝ} {ν : Fin N → ℝ}
    {ePrev₁ ePrev₂ eNext₁ eNext₂ : Fin N → ℝ × ℝ → ℝ} {sMinus sPlus : Fin (N - 1) → ℝ}
    (h1 : Is2DOSMStep bc N L γ₁ γ₂ ν ePrev₁ eNext₁ sMinus sPlus)
    (h2 : Is2DOSMStep bc N L γ₁ γ₂ ν ePrev₂ eNext₂ sMinus sPlus) :
    Is2DOSMStep bc N L γ₁ γ₂ ν
      (fun j x ↦ ePrev₁ j x + ePrev₂ j x) (fun j x ↦ eNext₁ j x + eNext₂ j x) sMinus sPlus := by
  rw [is2DOSMStep_def] at *
  rcases h1 with ⟨hgeom, hN, h1Sol, h1L, h1R⟩; rcases h2 with ⟨_, _, h2Sol, h2L, h2R⟩
  refine ⟨hgeom, hN, fun j ↦ solvesFracture2D_add (h1Sol j) (h2Sol j), fun m τ₂ hτ ↦ ?_,
    fun m τ₂ hτ ↦ ?_⟩
  · rcases h1L m τ₂ hτ with ⟨a1, b1, c1, d1, ha1, hc1, hr1⟩
    rcases h2L m τ₂ hτ with ⟨a2, b2, c2, d2, ha2, hc2, hr2⟩
    exact ⟨a1 + a2, b1 + b2, c1 + c2, d1 + d2, osd₁_add ha1 ha2, osd₁_add hc1 hc2,
      by simp only [derivJump_def] at hr1 hr2 ⊢; linear_combination hr1 + hr2⟩
  · rcases h1R m τ₂ hτ with ⟨a1, b1, c1, d1, ha1, hc1, hr1⟩
    rcases h2R m τ₂ hτ with ⟨a2, b2, c2, d2, ha2, hc2, hr2⟩
    exact ⟨a1 + a2, b1 + b2, c1 + c2, d1 + d2, osd₁_add ha1 ha2, osd₁_add hc1 hc2,
      by simp only [derivJump_def] at hr1 hr2 ⊢; linear_combination hr1 + hr2⟩

/-- Synthesis of a single Fourier cosine mode on fracture `j`: if `0 < L` and `v` satisfies
`SolvesModeFracture1D bc N L γ₁ γ₂ ν (modeWaveNumber L k) v j`, then
`v(τ₁) * cos(ω_k * τ₂)` satisfies `SolvesFracture2D bc N L γ₁ γ₂ ν _ j`. -/
theorem solvesFracture2D_mul_cos {bc : BoundaryKind} {N : ℕ} {L γ₁ γ₂ ν : ℝ} {k : ℕ}
    {v : ℝ → ℝ} {j : Fin N} (hL : 0 < L)
    (hv : SolvesModeFracture1D bc N L γ₁ γ₂ ν (modeWaveNumber L (k : ℝ)) v j) :
    SolvesFracture2D bc N L γ₁ γ₂ ν
      (fun x : ℝ × ℝ ↦ v x.1 * Real.cos (modeWaveNumber L (k : ℝ) * x.2)) j := by
  set ω := modeWaveNumber L (k : ℝ); rw [solvesModeFracture1D_def] at hv; rw [solvesFracture2D_def]
  refine ⟨hv.1, ?_⟩; rcases hv with ⟨_, hbody⟩; split_ifs at hbody ⊢
  · rcases hbody with ⟨h1, h2, ⟨_, _, hd⟩, h0, hEnd⟩
    refine ⟨is2DHarmonicFracture_mul_cos_of_solvesMode1D hL h1,
      is2DHarmonicFracture_mul_cos_of_solvesMode1D hL h2,
      fun τ₂ _ ↦ ⟨_, _, osd₁_mul_cos ω τ₂ hd⟩, fun _ _ ↦ by simp [h0], fun τ₂ _ ↦ ?_⟩
    cases bc <;> dsimp only at hEnd ⊢ <;>
      [simp [hEnd]; exact (hEnd.mul_const _).congr_deriv (zero_mul _)]
  · rcases hbody with ⟨h1, h2, ⟨_, _, hd⟩, h0, hEnd⟩
    refine ⟨is2DHarmonicFracture_mul_cos_of_solvesMode1D hL h1,
      is2DHarmonicFracture_mul_cos_of_solvesMode1D hL h2,
      fun τ₂ _ ↦ ⟨_, _, osd₁_mul_cos ω τ₂ hd⟩, fun τ₂ _ ↦ ?_, fun _ _ ↦ by simp [hEnd]⟩
    cases bc <;> dsimp only at h0 ⊢ <;>
      [simp [h0]; exact (h0.mul_const _).congr_deriv (zero_mul _)]
  · rcases hbody with ⟨h1, h2, h3, ⟨_, _, hd1⟩, ⟨_, _, hd2⟩, hbc⟩
    refine ⟨is2DHarmonicFracture_mul_cos_of_solvesMode1D hL h1,
      is2DHarmonicFracture_mul_cos_of_solvesMode1D hL h2,
      is2DHarmonicFracture_mul_cos_of_solvesMode1D hL h3,
      fun τ₂ _ ↦ ⟨_, _, osd₁_mul_cos ω τ₂ hd1⟩, fun τ₂ _ ↦ ⟨_, _, osd₁_mul_cos ω τ₂ hd2⟩,
      fun τ₂ _ ↦ ?_⟩
    cases bc <;> dsimp only at hbc ⊢ <;> [exact ⟨by simp [hbc.1], by simp [hbc.2]⟩;
      exact ⟨(hbc.1.mul_const _).congr_deriv (zero_mul _),
        (hbc.2.mul_const _).congr_deriv (zero_mul _)⟩]

/-- Single-mode 2D OSM synthesis: a mode-`k` step `Is2DModeOSMStep` lifts to a 2D OSM step
`Is2DOSMStep` via multiplication by `cos(ω_k * τ₂)`. -/
theorem is2DOSMStep_mul_cos {bc : BoundaryKind} {N : ℕ} {L γ₁ γ₂ : ℝ} {ν : Fin N → ℝ}
    {k : ℕ} {ePrev eNext : Fin N → ℝ → ℝ} {sMinus sPlus : Fin (N - 1) → ℝ}
    (hstep : Is2DModeOSMStep bc N L γ₁ γ₂ ν (modeWaveNumber L (k : ℝ))
      ePrev eNext sMinus sPlus) :
    Is2DOSMStep bc N L γ₁ γ₂ ν
      (fun j (x : ℝ × ℝ) ↦ ePrev j x.1 * Real.cos (modeWaveNumber L (k : ℝ) * x.2))
      (fun j (x : ℝ × ℝ) ↦ eNext j x.1 * Real.cos (modeWaveNumber L (k : ℝ) * x.2))
      sMinus sPlus := by
  set ω := modeWaveNumber L (k : ℝ); rw [is2DModeOSMStep_def] at hstep; rw [is2DOSMStep_def]
  rcases hstep with ⟨hgeom, hN, hSol, hRobinL, hRobinR⟩
  refine ⟨hgeom, hN, fun j ↦ solvesFracture2D_mul_cos hgeom.L_pos (hSol j), fun m τ₂ _ ↦ ?_,
    fun m τ₂ _ ↦ ?_⟩
  · rcases hRobinL m with ⟨a, b, c, d, ha, hc, hr⟩
    exact ⟨a * Real.cos (ω * τ₂), b * Real.cos (ω * τ₂), c * Real.cos (ω * τ₂),
      d * Real.cos (ω * τ₂), osd₁_mul_cos ω τ₂ ha, osd₁_mul_cos ω τ₂ hc,
      by simp only [derivJump_def] at hr ⊢; linear_combination Real.cos (ω * τ₂) * hr⟩
  · rcases hRobinR m with ⟨a, b, c, d, ha, hc, hr⟩
    exact ⟨a * Real.cos (ω * τ₂), b * Real.cos (ω * τ₂), c * Real.cos (ω * τ₂),
      d * Real.cos (ω * τ₂), osd₁_mul_cos ω τ₂ ha, osd₁_mul_cos ω τ₂ hc,
      by simp only [derivJump_def] at hr ⊢; linear_combination Real.cos (ω * τ₂) * hr⟩

private lemma solvesOnIoo_zero (ν a b : ℝ) : SolvesOnIoo ν (fun _ ↦ 0) (fun _ ↦ 0) a b :=
  (solvesOnIoo_iff _ _ _ _ _).mpr ⟨continuousOn_const, fun _ ↦ 0, fun _ ↦ 0,
    fun τ _ ↦ ⟨hasDerivAt_const τ 0, hasDerivAt_const τ 0, mul_zero _⟩⟩

private lemma osd_zero (γ : ℝ) : HasOneSidedDerivAt (fun _ : ℝ ↦ (0 : ℝ)) γ 0 0 :=
  (hasOneSidedDerivAt_iff _ _ _ _).mpr
    ⟨hasDerivWithinAt_const γ _ 0, hasDerivWithinAt_const γ _ 0⟩

private lemma solvesFracture1D_zero (bc : BoundaryKind) (N : ℕ) (L γ₁ γ₂ ν : ℝ)
    (hN : 2 ≤ N) (j : Fin N) :
    SolvesFracture1D bc N L γ₁ γ₂ ν (fun _ ↦ 0) (fun _ ↦ 0) j := by
  rw [solvesFracture1D_def]; refine ⟨hN, ?_⟩; split_ifs
  · refine ⟨solvesOnIoo_zero ν 0 γ₂, solvesOnIoo_zero ν γ₂ L, ⟨0, 0, osd_zero γ₂⟩, rfl, ?_⟩
    cases bc <;> [rfl; exact hasDerivWithinAt_const L _ 0]
  · refine ⟨solvesOnIoo_zero ν 0 γ₁, solvesOnIoo_zero ν γ₁ L, ⟨0, 0, osd_zero γ₁⟩, ?_, rfl⟩
    cases bc <;> [rfl; exact hasDerivWithinAt_const 0 _ 0]
  · refine ⟨solvesOnIoo_zero ν 0 γ₁, solvesOnIoo_zero ν γ₁ γ₂, solvesOnIoo_zero ν γ₂ L,
      ⟨0, 0, osd_zero γ₁⟩, ⟨0, 0, osd_zero γ₂⟩, ?_⟩
    cases bc <;> [exact ⟨rfl, rfl⟩;
      exact ⟨hasDerivWithinAt_const 0 _ 0, hasDerivWithinAt_const L _ 0⟩]

/-- Finite Fourier cosine superposition of mode-`k` OSM steps satisfies `Is2DOSMStep`. -/
theorem is2DOSMStep_fourierSum {bc : BoundaryKind} {N : ℕ} {L γ₁ γ₂ : ℝ} {ν : Fin N → ℝ}
    {K : ℕ} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hN : 2 ≤ N)
    {ePrev eNext : ℕ → Fin N → ℝ → ℝ} {sMinus sPlus : Fin (N - 1) → ℝ}
    (hstep : ∀ k < K, Is2DModeOSMStep bc N L γ₁ γ₂ ν (modeWaveNumber L (k : ℝ))
      (ePrev k) (eNext k) sMinus sPlus) :
    Is2DOSMStep bc N L γ₁ γ₂ ν
      (fun j (x : ℝ × ℝ) ↦ ∑ k ∈ Finset.range K,
        ePrev k j x.1 * Real.cos (modeWaveNumber L (k : ℝ) * x.2))
      (fun j (x : ℝ × ℝ) ↦ ∑ k ∈ Finset.range K,
        eNext k j x.1 * Real.cos (modeWaveNumber L (k : ℝ) * x.2))
      sMinus sPlus := by
  induction K with
  | zero =>
    have h0 : Is2DModeOSMStep bc N L γ₁ γ₂ ν (modeWaveNumber L ((0 : ℕ) : ℝ))
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) sMinus sPlus := by
      rw [Nat.cast_zero, modeWaveNumber_zero, is2DModeOSMStep_zero_iff, is1DOSMStep_def]
      refine ⟨hgeom, hN, fun j ↦ solvesFracture1D_zero bc N L γ₁ γ₂ (ν j) hN j,
        fun _ ↦ ⟨0, 0, 0, 0, osd_zero γ₂, osd_zero γ₁, by simp⟩,
        fun _ ↦ ⟨0, 0, 0, 0, osd_zero γ₁, osd_zero γ₂, by simp⟩⟩
    simpa only [Finset.range_zero, Finset.sum_empty, zero_mul] using is2DOSMStep_mul_cos h0
  | succ K ih =>
    simp_rw [Finset.sum_range_succ]
    exact is2DOSMStep_add (ih fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
      (is2DOSMStep_mul_cos (hstep K (Nat.lt_succ_self K)))

/-- Transverse `k`-th Fourier cosine coefficient `\tilde{u}(\tau_1, k)` on `[0, L]`. -/
def fourierCosMode2D (L : ℝ) (u : ℝ × ℝ → ℝ) (k : ℕ) (τ₁ : ℝ) : ℝ :=
  (if k = 0 then 1 / L else 2 / L) *
    ∫ τ₂ in (0 : ℝ)..L, u (τ₁, τ₂) * Real.cos (modeWaveNumber L (k : ℝ) * τ₂)

theorem fourierCosMode2D_def (L : ℝ) (u : ℝ × ℝ → ℝ) (k : ℕ) (τ₁ : ℝ) :
    fourierCosMode2D L u k τ₁ = (if k = 0 then 1 / L else 2 / L) *
      ∫ τ₂ in (0 : ℝ)..L, u (τ₁, τ₂) * Real.cos (modeWaveNumber L (k : ℝ) * τ₂) := by
  unfold fourierCosMode2D; rfl

private lemma intervalIntegral_sum_aux {s : Finset ℕ} {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b ∧
      ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert i s hi ih =>
    obtain ⟨his, hsum⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfi := hf i (Finset.mem_insert_self i s); simp only [Finset.sum_insert hi]
    exact ⟨hfi.add his, by rw [intervalIntegral.integral_add hfi his, hsum]⟩

/-- Exact mode extraction on finite Fourier cosine superpositions: for `0 < L` and `m < K`,
`fourierCosMode2D` recovers the `m`-th coefficient `v m τ₁` by cosine orthogonality. -/
theorem fourierCosMode2D_fourierSum {L : ℝ} {K m : ℕ} {v : ℕ → ℝ → ℝ} {τ₁ : ℝ}
    (hL : 0 < L) (hm : m < K) :
    fourierCosMode2D L
      (fun x : ℝ × ℝ ↦ ∑ k ∈ Finset.range K,
        v k x.1 * Real.cos (modeWaveNumber L (k : ℝ) * x.2)) m τ₁ = v m τ₁ := by
  rw [fourierCosMode2D_def]
  have hint : ∀ k ∈ Finset.range K, IntervalIntegrable
      (fun τ₂ : ℝ ↦ v k τ₁ * (Real.cos (modeWaveNumber L (k : ℝ) * τ₂) *
        Real.cos (modeWaveNumber L (m : ℝ) * τ₂))) MeasureTheory.volume 0 L :=
    fun k _ ↦ (by fun_prop : Continuous fun τ₂ : ℝ ↦ v k τ₁ *
      (Real.cos (modeWaveNumber L (k : ℝ) * τ₂) *
        Real.cos (modeWaveNumber L (m : ℝ) * τ₂))).intervalIntegrable 0 L
  have hsum : (∫ τ₂ in (0 : ℝ)..L, (∑ k ∈ Finset.range K,
      v k τ₁ * Real.cos (modeWaveNumber L (k : ℝ) * τ₂)) *
      Real.cos (modeWaveNumber L (m : ℝ) * τ₂)) =
    ∑ k ∈ Finset.range K, v k τ₁ * ∫ τ₂ in (0 : ℝ)..L,
      Real.cos (modeWaveNumber L (k : ℝ) * τ₂) *
        Real.cos (modeWaveNumber L (m : ℝ) * τ₂) := by
    simp_rw [Finset.sum_mul, mul_assoc]; rw [(intervalIntegral_sum_aux hint).2]
    exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
  have harg : ∀ (n : ℕ) (τ₂ : ℝ),
      modeWaveNumber L (n : ℝ) * τ₂ = (n : ℝ) * Real.pi * (τ₂ - 0) / (L - 0) :=
    fun n τ₂ ↦ by rw [modeWaveNumber_def]; ring
  have horth : ∀ k ∈ Finset.range K, k ≠ m →
      v k τ₁ * (∫ τ₂ in (0 : ℝ)..L, Real.cos (modeWaveNumber L (k : ℝ) * τ₂) *
        Real.cos (modeWaveNumber L (m : ℝ) * τ₂)) = 0 := by
    intro k _ hkm; have h0 := TauCeti.integral_cos_mul_cos_eq_zero (a := 0) (b := L) hkm
    simp_rw [← harg] at h0; rw [h0, mul_zero]
  have hdiag : (∫ τ₂ in (0 : ℝ)..L, Real.cos (modeWaveNumber L (m : ℝ) * τ₂) *
      Real.cos (modeWaveNumber L (m : ℝ) * τ₂)) = if m = 0 then L else L / 2 := by
    have hsq := TauCeti.integral_cos_sq (a := 0) (b := L) m
    simp_rw [← harg, sq] at hsq; simpa using hsq
  dsimp only
  rw [hsum, Finset.sum_eq_single m horth fun hm' ↦ absurd (Finset.mem_range.mpr hm) hm', hdiag]
  by_cases hm0 : m = 0 <;> simp only [hm0, ↓reduceIte] <;> field_simp [hL.ne']

/-- Unconditional non-vacuity witness for `Is2DHarmonicFracture` exhibiting a genuinely
two-dimensional `k = 1` hyperbolic-sine separated solution. -/
theorem exists_nontrivial_is2DHarmonicFracture :
    ∃ (ν L a b : ℝ) (u : ℝ × ℝ → ℝ),
      0 < ν ∧ 0 < L ∧ a < b ∧ Is2DHarmonicFracture ν L u a b ∧
        u ((a + b) / 2, 0) ≠ 0 ∧ u ((a + b) / 2, L) ≠ u ((a + b) / 2, 0) := by
  let ω := modeWaveNumber 1 ((1 : ℕ) : ℝ)
  have hω : ω = Real.pi := by simp [ω, modeWaveNumber_def]
  have hsh : 0 < Real.sinh (Real.pi * (2 / 3 / 2)) := Real.sinh_pos_iff.mpr (by positivity)
  have hmode : SolvesMode1D 1 ω (fun τ ↦ Real.sinh (ω * τ)) 0 (2 / 3) :=
    (solvesMode1D_iff _ _ _ _ _).mpr ⟨by fun_prop, fun τ ↦ ω * Real.cosh (ω * τ),
      fun τ ↦ ω ^ 2 * Real.sinh (ω * τ), fun τ _ ↦ ⟨((Real.hasDerivAt_sinh (ω * τ)).comp τ
        ((hasDerivAt_id τ).const_mul ω)).congr_deriv (by ring), (((Real.hasDerivAt_cosh
        (ω * τ)).comp τ ((hasDerivAt_id τ).const_mul ω)).const_mul ω).congr_deriv (by ring),
      by ring⟩⟩
  refine ⟨1, 1, 0, 2 / 3, fun x ↦ Real.sinh (ω * x.1) * Real.cos (ω * x.2),
    by norm_num, by norm_num, by norm_num,
    is2DHarmonicFracture_mul_cos_of_solvesMode1D (n := 1) (by norm_num) hmode, ?_, ?_⟩
  · simp [hω]
  · simp [hω]; linarith

/-- Unconditional non-vacuity witness for `Is2DOSMStep` under both Dirichlet and Neumann
boundary conditions via the `k = 0` mode reduction. -/
theorem exists_nontrivial_is2DOSMStep :
    ∀ bc : BoundaryKind, ∃ (L γ₁ γ₂ p : ℝ) (ePrev eNext : Fin 2 → ℝ × ℝ → ℝ),
      Is2DOSMStep bc 2 L γ₁ γ₂ (fun _ ↦ 1) ePrev eNext (fun _ ↦ p) (fun _ ↦ p) ∧
        0 < p ∧ ePrev 0 (γ₂, 0) ≠ 0 ∧ eNext 0 (γ₂, 0) ≠ 0 := by
  intro bc
  obtain ⟨L, γ₁, γ₂, p, ePrev, eNext, hstep, hp, hneP, hneN⟩ := exists_nontrivial_is1DOSMStep bc
  have hmode : Is2DModeOSMStep bc 2 L γ₁ γ₂ (fun _ ↦ 1) (modeWaveNumber L ((0 : ℕ) : ℝ))
      ePrev eNext (fun _ ↦ p) (fun _ ↦ p) := by simpa [is2DModeOSMStep_zero_iff] using hstep
  refine ⟨L, γ₁, γ₂, p,
    fun j x ↦ ePrev j x.1 * Real.cos (modeWaveNumber L ((0 : ℕ) : ℝ) * x.2),
    fun j x ↦ eNext j x.1 * Real.cos (modeWaveNumber L ((0 : ℕ) : ℝ) * x.2),
    is2DOSMStep_mul_cos hmode, hp, by simpa using hneP, by simpa using hneN⟩

end

end Papers.arxiv_2211_12098
