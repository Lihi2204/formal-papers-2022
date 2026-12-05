module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Propagation of minima for nonlocal operators", arXiv:2208.08164 (v1),
   https://arxiv.org/abs/2208.08164v1, DOI: https://doi.org/10.1017/prm.2023.49. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.FractionalDirichlet
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Nonlocal Directional, Truncated Laplacian, and Fractional Eigenvalue Operators

This module formalizes the one-dimensional directional fractional second-difference operator
`dirFracOp` ($\mathcal{I}_\xi$), the $k$-th fractional truncated Laplacian `fracTruncLaplacian`
($\mathcal{I}^-_k$), the $k$-th fractional eigenvalue operator `fracEigenOp` ($\mathcal{I}_k$),
the nonlocal viscosity supersolution predicates (`IsTruncLaplViscositySupersol`,
`IsFracEigenViscositySupersol`), and basic `sInf`/`sSup` extraction APIs on
`EuclideanSpace ℝ (Fin N)`.

## Main declarations

* `Papers.arxiv_2208_08164.fractionalDirConst`,
  `Papers.arxiv_2208_08164.fractionalDirConst_pos`,
  `Papers.arxiv_2208_08164.tendsto_fractionalDirConst_div`: the canonical 1D fractional
  Laplacian normalizing constant $C_s$, its positivity on $(0, 1)$, and its $s \to 1^-$ asymptotic.
* `Papers.arxiv_2208_08164.dirFracIntegrand`, `Papers.arxiv_2208_08164.dirFracOp`:
  directional fractional operator $\mathcal{I}_\xi$.
* `Papers.arxiv_2208_08164.fracTruncLaplacian`, `Papers.arxiv_2208_08164.subspaceDirSup`,
  `Papers.arxiv_2208_08164.fracEigenOp`: the $k$-th fractional truncated Laplacian
  $\mathcal{I}^-_k$ and $k$-th fractional eigenvalue $\mathcal{I}_k$.
* `Papers.arxiv_2208_08164.testSplice`,
  `Papers.arxiv_2208_08164.IsTruncLaplViscositySupersol`,
  `Papers.arxiv_2208_08164.IsFracEigenViscositySupersol`: test-function splice and nonlocal
  viscosity supersolution predicates.
* `Papers.arxiv_2208_08164.exists_orthonormal_sum_dirFracOp_lt`,
  `Papers.arxiv_2208_08164.exists_submodule_forall_unit_dirFracOp_lt`,
  `Papers.arxiv_2208_08164.fracTruncLaplacian_le_zero_of_exists`,
  `Papers.arxiv_2208_08164.fracEigenOp_le_zero_of_exists`,
  `Papers.arxiv_2208_08164.dirFracOp_le_zero_of_nonpos`: unguarded `sInf`/`sSup` extraction and
  comparison APIs.

## Source correspondence

* `main.tex` (`arXiv:2208.08164v1`):
  Section 1, `\label{eq1}` (`dirFracOp`), `\label{eq2}` (`fracTruncLaplacian`),
  `\label{eq3}` (`fracEigenOp`), and viscosity supersolution testing
  (`IsTruncLaplViscositySupersol`, `IsFracEigenViscositySupersol`, `testSplice`).

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_08164

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

section Constant

/-- The canonical 1D fractional Laplacian normalizing constant
`C_s = 2 s · 2^{2s - 1} Γ(1/2 + s) / (√π Γ(1 - s))`. -/
def fractionalDirConst (s : ℝ) : ℝ :=
  MeasureTheory.fractionalKernelConst 1 (2 * s)

theorem fractionalDirConst_def (s : ℝ) :
    fractionalDirConst s = MeasureTheory.fractionalKernelConst 1 (2 * s) := by
  rfl

/-- For `s ∈ (0, 1)`, the normalizing constant `fractionalDirConst s` is strictly positive. -/
theorem fractionalDirConst_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < fractionalDirConst s := by
  rw [fractionalDirConst_def]
  exact MeasureTheory.fractionalKernelConst_pos 1 (by linarith [hs.1]) (by linarith [hs.2])

/-- As `s → 1⁻`, `fractionalDirConst s / (2 * (1 - s)) → 1`. -/
theorem tendsto_fractionalDirConst_div :
    Tendsto (fun s : ℝ ↦ fractionalDirConst s / (2 * (1 - s))) (𝓝[<] 1) (𝓝 1) := by
  let g : ℝ → ℝ := fun s ↦
    s * (2 : ℝ) ^ (2 * s - 1) * Real.Gamma ((1 + 2 * s) / 2) /
      (Real.sqrt Real.pi * Real.Gamma (2 - s))
  have heq : (fun s : ℝ ↦ fractionalDirConst s / (2 * (1 - s))) =ᶠ[𝓝[<] 1] g := by
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hmem] with s hs
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
    have hrec : Real.Gamma (2 - s) = (1 - s) * Real.Gamma (1 - s) := by
      simpa [show (1 - s) + 1 = 2 - s by ring] using Real.Gamma_add_one h1s_pos.ne'
    have hpi : Real.pi ^ ((1 : ℝ) / 2) = Real.sqrt Real.pi := by
      rw [Real.sqrt_eq_rpow]
    rw [fractionalDirConst_def, MeasureTheory.fractionalKernelConst_def, Nat.cast_one, hpi]
    have h1 : 1 - (2 * s) / 2 = 1 - s := by ring
    rw [h1]
    have hg1 : Real.Gamma (1 - s) ≠ 0 := (Real.Gamma_pos_of_pos h1s_pos).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    dsimp only [g]
    rw [hrec]
    field_simp [h1s_pos.ne', hg1, hspi]
  have hcont_g : ContinuousAt g 1 := by
    have hc1 : ContinuousAt (fun s : ℝ ↦ s) 1 := continuousAt_id
    have hc2 : ContinuousAt (fun s : ℝ ↦ (2 : ℝ) ^ (2 * s - 1)) 1 :=
      continuousAt_const.rpow (by fun_prop) (Or.inl two_ne_zero)
    have hc3 : ContinuousAt (fun s : ℝ ↦ Real.Gamma ((1 + 2 * s) / 2)) 1 := by
      have hg : ContinuousAt Real.Gamma ((fun s : ℝ ↦ (1 + 2 * s) / 2) 1) :=
        (Real.differentiableAt_Gamma fun m ↦ by
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          linarith).continuousAt
      have hl : ContinuousAt (fun s : ℝ ↦ (1 + 2 * s) / 2) 1 :=
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div_const 2
      exact ContinuousAt.comp (f := fun s : ℝ ↦ (1 + 2 * s) / 2) hg hl
    have hc4 : ContinuousAt (fun s : ℝ ↦ Real.Gamma (2 - s)) 1 := by
      have hg : ContinuousAt Real.Gamma ((fun s : ℝ ↦ 2 - s) 1) :=
        (Real.differentiableAt_Gamma fun m ↦ by
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          linarith).continuousAt
      exact ContinuousAt.comp (f := fun s : ℝ ↦ 2 - s) hg (continuousAt_const.sub continuousAt_id)
    refine ((hc1.mul hc2).mul hc3).div (continuousAt_const.mul hc4) ?_
    have hg1 : Real.Gamma (2 - (1 : ℝ)) = 1 := by norm_num [Real.Gamma_one]
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [hg1, mul_one]
    exact hspi
  have hg_one : g 1 = 1 := by
    dsimp only [g]
    have h32 : Real.Gamma ((1 + 2 * (1 : ℝ)) / 2) = Real.sqrt Real.pi / 2 := by
      have h12 : (1 + 2 * (1 : ℝ)) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
      rw [h12, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have h21 : Real.Gamma (2 - (1 : ℝ)) = 1 := by norm_num [Real.Gamma_one]
    have hpow : (2 : ℝ) ^ (2 * (1 : ℝ) - 1) = 2 := by norm_num
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [h32, h21, hpow]
    field_simp [hspi]
  have htend : Tendsto g (𝓝[<] 1) (𝓝 1) := by
    conv_rhs => rw [← hg_one]
    exact hcont_g.tendsto.mono_left nhdsWithin_le_nhds
  exact htend.congr' heq.symm

end Constant

section Operators

variable {N : ℕ}

/-- Symmetric second-difference integrand for the directional fractional operator at `x` along
direction `ξ` with order `s`. -/
def dirFracIntegrand (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (τ : ℝ) : ℝ :=
  (u (x + τ • ξ) + u (x - τ • ξ) - 2 * u x) / τ ^ (1 + 2 * s)

theorem dirFracIntegrand_def (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (τ : ℝ) :
    dirFracIntegrand s ξ u x τ =
      (u (x + τ • ξ) + u (x - τ • ξ) - 2 * u x) / τ ^ (1 + 2 * s) := by
  rfl

@[simp]
theorem dirFracIntegrand_neg (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (τ : ℝ) :
    dirFracIntegrand s (-ξ) u x τ = dirFracIntegrand s ξ u x τ := by
  simp only [dirFracIntegrand_def, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  ring_nf

@[simp]
theorem dirFracIntegrand_zero_dir (s : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (τ : ℝ) :
    dirFracIntegrand s 0 u x τ = 0 := by
  simp only [dirFracIntegrand_def, smul_zero, add_zero, sub_zero]
  ring_nf

/-- The directional 1D fractional operator
`I_ξ u(x) = C_s ∫_0^∞ (u(x + τ ξ) + u(x - τ ξ) - 2 u(x)) / τ^{1 + 2s} dτ`. -/
def dirFracOp (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  fractionalDirConst s * ∫ τ in Ioi (0 : ℝ), dirFracIntegrand s ξ u x τ

theorem dirFracOp_def (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    dirFracOp s ξ u x =
      fractionalDirConst s * ∫ τ in Ioi (0 : ℝ), dirFracIntegrand s ξ u x τ := by
  rfl

@[simp]
theorem dirFracOp_neg (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    dirFracOp s (-ξ) u x = dirFracOp s ξ u x := by
  simp [dirFracOp_def]

@[simp]
theorem dirFracOp_zero_dir (s : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    dirFracOp s 0 u x = 0 := by
  simp [dirFracOp_def]

/-- The $k$-th fractional truncated Laplacian
`I^-_k u(x) = inf { ∑_{i=1}^k I_{ξ_i} u(x) : {ξ_i}_{i=1}^k ∈ V_k }`. -/
def fracTruncLaplacian (s : ℝ) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  sInf {r : ℝ | ∃ ξ : Fin k → EuclideanSpace ℝ (Fin N),
    Orthonormal ℝ ξ ∧ ∑ i : Fin k, dirFracOp s (ξ i) u x = r}

theorem fracTruncLaplacian_def (s : ℝ) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    fracTruncLaplacian s k u x =
      sInf {r : ℝ | ∃ ξ : Fin k → EuclideanSpace ℝ (Fin N),
        Orthonormal ℝ ξ ∧ ∑ i : Fin k, dirFracOp s (ξ i) u x = r} := by
  rfl

/-- Directional supremum `sup { I_ξ u(x) : ξ ∈ V, ‖ξ‖ = 1 }` over a subspace `V`. -/
def subspaceDirSup (s : ℝ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  sSup {r : ℝ | ∃ ξ ∈ V, ‖ξ‖ = 1 ∧ dirFracOp s ξ u x = r}

theorem subspaceDirSup_def (s : ℝ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    subspaceDirSup s V u x = sSup {r : ℝ | ∃ ξ ∈ V, ‖ξ‖ = 1 ∧ dirFracOp s ξ u x = r} := by
  rfl

/-- The $k$-th fractional eigenvalue
`I_k u(x) = inf_{dim V = k} sup_{ξ ∈ V, ‖ξ‖ = 1} I_ξ u(x)`. -/
def fracEigenOp (s : ℝ) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  sInf {r : ℝ | ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
    Module.finrank ℝ V = k ∧ subspaceDirSup s V u x = r}

theorem fracEigenOp_def (s : ℝ) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    fracEigenOp s k u x = sInf {r : ℝ | ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      Module.finrank ℝ V = k ∧ subspaceDirSup s V u x = r} := by
  rfl

/-- Spliced test function agreeing with `φ` on `B_δ(x₀)` and with `u` outside `B_δ(x₀)`. -/
def testSplice (u φ : EuclideanSpace ℝ (Fin N) → ℝ) (x₀ : EuclideanSpace ℝ (Fin N))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ := by
  classical
  exact if x ∈ Metric.ball x₀ δ then φ x else u x

theorem testSplice_def (u φ : EuclideanSpace ℝ (Fin N) → ℝ) (x₀ : EuclideanSpace ℝ (Fin N))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    testSplice u φ x₀ δ x = by classical exact if x ∈ Metric.ball x₀ δ then φ x else u x := by
  rfl

@[simp]
theorem testSplice_of_mem {u φ : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin N)}
    {δ : ℝ} (hx : x ∈ Metric.ball x₀ δ) :
    testSplice u φ x₀ δ x = φ x := by
  classical
  rw [testSplice_def]
  simp [hx]

@[simp]
theorem testSplice_of_notMem {u φ : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin N)}
    {δ : ℝ} (hx : x ∉ Metric.ball x₀ δ) :
    testSplice u φ x₀ δ x = u x := by
  classical
  rw [testSplice_def]
  simp [hx]

theorem testSplice_self {u φ : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {δ : ℝ} (hδ : 0 < δ) :
    testSplice u φ x₀ δ x₀ = φ x₀ :=
  testSplice_of_mem (Metric.mem_ball_self hδ)

/-- Viscosity supersolution of `I^-_k u ≤ 0` in `Ω`: for every `x₀ ∈ Ω`, `δ > 0`, and
`φ ∈ C²(closedBall x₀ δ)` touching `u` from below at `x₀` on `ball x₀ δ`, the spliced function
`ψ = testSplice u φ x₀ δ` satisfies `fracTruncLaplacian s k ψ x₀ ≤ 0`. -/
def IsTruncLaplViscositySupersol (s : ℝ) (k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ δ : ℝ, 0 < δ → ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
    ContDiffOn ℝ 2 φ (Metric.closedBall x₀ δ) →
    φ x₀ = u x₀ →
    (∀ x ∈ Metric.ball x₀ δ, φ x ≤ u x) →
    fracTruncLaplacian s k (testSplice u φ x₀ δ) x₀ ≤ 0

theorem isTruncLaplViscositySupersol_iff (s : ℝ) (k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsTruncLaplViscositySupersol s k Ω u ↔
      ∀ x₀ ∈ Ω, ∀ δ : ℝ, 0 < δ → ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiffOn ℝ 2 φ (Metric.closedBall x₀ δ) →
        φ x₀ = u x₀ →
        (∀ x ∈ Metric.ball x₀ δ, φ x ≤ u x) →
        fracTruncLaplacian s k (testSplice u φ x₀ δ) x₀ ≤ 0 :=
  Iff.rfl

/-- Viscosity supersolution of `I_k u ≤ 0` in `Ω`: for every `x₀ ∈ Ω`, `δ > 0`, and
`φ ∈ C²(closedBall x₀ δ)` touching `u` from below at `x₀` on `ball x₀ δ`, the spliced function
`ψ = testSplice u φ x₀ δ` satisfies `fracEigenOp s k ψ x₀ ≤ 0`. -/
def IsFracEigenViscositySupersol (s : ℝ) (k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ δ : ℝ, 0 < δ → ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
    ContDiffOn ℝ 2 φ (Metric.closedBall x₀ δ) →
    φ x₀ = u x₀ →
    (∀ x ∈ Metric.ball x₀ δ, φ x ≤ u x) →
    fracEigenOp s k (testSplice u φ x₀ δ) x₀ ≤ 0

theorem isFracEigenViscositySupersol_iff (s : ℝ) (k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsFracEigenViscositySupersol s k Ω u ↔
      ∀ x₀ ∈ Ω, ∀ δ : ℝ, 0 < δ → ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiffOn ℝ 2 φ (Metric.closedBall x₀ δ) →
        φ x₀ = u x₀ →
        (∀ x ∈ Metric.ball x₀ δ, φ x ≤ u x) →
        fracEigenOp s k (testSplice u φ x₀ δ) x₀ ≤ 0 :=
  Iff.rfl

end Operators

section InfSupAPI

variable {N : ℕ}

private lemma exists_orthonormal_fin (k : ℕ) (hk : k ≤ N) :
    ∃ ξ : Fin k → EuclideanSpace ℝ (Fin N), Orthonormal ℝ ξ := by
  let ξ : Fin k → EuclideanSpace ℝ (Fin N) :=
    fun i ↦ EuclideanSpace.single (Fin.castLE hk i) (1 : ℝ)
  refine ⟨ξ, orthonormal_iff_ite.mpr fun i j ↦ ?_⟩
  simp only [ξ, EuclideanSpace.inner_single_left, PiLp.ofLp_single]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma exists_submodule_finrank_eq (k : ℕ) (hk : k ≤ N) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin N)), Module.finrank ℝ V = k := by
  obtain ⟨ξ, hξ⟩ := exists_orthonormal_fin (N := N) k hk
  refine ⟨Submodule.span ℝ (Set.range ξ), ?_⟩
  rw [finrank_span_eq_card hξ.linearIndependent, Fintype.card_fin]

private lemma exists_unit_mem_submodule {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {k : ℕ} (hk1 : 1 ≤ k) (hV : Module.finrank ℝ V = k) :
    ∃ ξ ∈ V, ‖ξ‖ = 1 := by
  have hVne : V ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hV; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  refine ⟨‖v‖⁻¹ • v, V.smul_mem _ hv, ?_⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]

/-- Extraction from `fracTruncLaplacian s k u x ≤ 0`: whenever `k ≤ N` and `dirFracOp s · u x` is
uniformly bounded on unit vectors, for every `ε > 0` there exists an orthonormal `k`-frame `ξ`
with `∑ i, dirFracOp s (ξ i) u x < ε`. -/
theorem exists_orthonormal_sum_dirFracOp_lt {s : ℝ} {k : ℕ} (hk : k ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    {M : ℝ} (hM : ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ = 1 → |dirFracOp s ξ u x| ≤ M)
    (hle : fracTruncLaplacian s k u x ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : Fin k → EuclideanSpace ℝ (Fin N),
      Orthonormal ℝ ξ ∧ ∑ i : Fin k, dirFracOp s (ξ i) u x < ε := by
  let S : Set ℝ := {r : ℝ | ∃ ξ : Fin k → EuclideanSpace ℝ (Fin N),
    Orthonormal ℝ ξ ∧ ∑ i : Fin k, dirFracOp s (ξ i) u x = r}
  have hS_ne : S.Nonempty := by
    obtain ⟨ξ, hξ⟩ := exists_orthonormal_fin (N := N) k hk
    exact ⟨_, ξ, hξ, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨-((k : ℝ) * M), ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    have hsum : -(∑ i : Fin k, M) ≤ ∑ i : Fin k, dirFracOp s (ξ i) u x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ ↦ (abs_le.mp (hM (ξ i) (hξ.1 i))).1
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  have hlt : sInf S < ε := (fracTruncLaplacian_def s k u x ▸ hle).trans_lt hε
  obtain ⟨r, ⟨ξ, hξ, rfl⟩, hr⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hlt
  exact ⟨ξ, hξ, hr⟩

/-- Extraction from `fracEigenOp s k u x ≤ 0`: whenever `1 ≤ k ≤ N` and `dirFracOp s · u x` is
uniformly bounded on unit vectors, for every `ε > 0` there exists a `k`-dimensional subspace `V`
such that `dirFracOp s ξ u x < ε` for every unit vector `ξ ∈ V`. -/
theorem exists_submodule_forall_unit_dirFracOp_lt {s : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    {M : ℝ} (hM : ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ = 1 → |dirFracOp s ξ u x| ≤ M)
    (hle : fracEigenOp s k u x ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      Module.finrank ℝ V = k ∧ ∀ ξ ∈ V, ‖ξ‖ = 1 → dirFracOp s ξ u x < ε := by
  let T : Set ℝ := {r : ℝ | ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
    Module.finrank ℝ V = k ∧ subspaceDirSup s V u x = r}
  have hT_ne : T.Nonempty := by
    obtain ⟨V, hV⟩ := exists_submodule_finrank_eq (N := N) k hkN
    exact ⟨_, V, hV, rfl⟩
  have hT_bdd : BddBelow T := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨V, hV, rfl⟩
    obtain ⟨ξ₀, hξ₀V, hξ₀1⟩ := exists_unit_mem_submodule hk1 hV
    have hV_bdd : BddAbove {r : ℝ | ∃ ξ ∈ V, ‖ξ‖ = 1 ∧ dirFracOp s ξ u x = r} :=
      ⟨M, fun _ ⟨ξ, _, hξ1, hr⟩ ↦ hr ▸ (abs_le.mp (hM ξ hξ1)).2⟩
    have h1 : -M ≤ dirFracOp s ξ₀ u x := (abs_le.mp (hM ξ₀ hξ₀1)).1
    exact h1.trans (le_csSup hV_bdd ⟨ξ₀, hξ₀V, hξ₀1, rfl⟩)
  have hlt : sInf T < ε := (fracEigenOp_def s k u x ▸ hle).trans_lt hε
  obtain ⟨r, ⟨V, hV, rfl⟩, hr⟩ := (csInf_lt_iff hT_bdd hT_ne).mp hlt
  have hV_bdd : BddAbove {r : ℝ | ∃ ξ ∈ V, ‖ξ‖ = 1 ∧ dirFracOp s ξ u x = r} :=
    ⟨M, fun _ ⟨ξ, _, hξ1, hr'⟩ ↦ hr' ▸ (abs_le.mp (hM ξ hξ1)).2⟩
  refine ⟨V, hV, fun ξ hξV hξ1 ↦ ?_⟩
  exact (le_csSup hV_bdd ⟨ξ, hξV, hξ1, rfl⟩).trans_lt hr

/-- Upper bound for `fracTruncLaplacian`: if `dirFracOp s · u x` is uniformly bounded on unit
vectors and some orthonormal `k`-frame has `∑ i, dirFracOp s (ξ i) u x ≤ 0`, then
`fracTruncLaplacian s k u x ≤ 0`. -/
theorem fracTruncLaplacian_le_zero_of_exists {s : ℝ} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    {M : ℝ} (hM : ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ = 1 → |dirFracOp s ξ u x| ≤ M)
    {ξ : Fin k → EuclideanSpace ℝ (Fin N)} (hξ : Orthonormal ℝ ξ)
    (hle : ∑ i : Fin k, dirFracOp s (ξ i) u x ≤ 0) :
    fracTruncLaplacian s k u x ≤ 0 := by
  let S : Set ℝ := {r : ℝ | ∃ ξ : Fin k → EuclideanSpace ℝ (Fin N),
    Orthonormal ℝ ξ ∧ ∑ i : Fin k, dirFracOp s (ξ i) u x = r}
  have hS_bdd : BddBelow S := by
    refine ⟨-((k : ℝ) * M), ?_⟩
    rintro _ ⟨η, hη, rfl⟩
    have hsum : -(∑ i : Fin k, M) ≤ ∑ i : Fin k, dirFracOp s (η i) u x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ ↦ (abs_le.mp (hM (η i) (hη.1 i))).1
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  exact (csInf_le hS_bdd ⟨ξ, hξ, rfl⟩).trans hle

/-- Upper bound for `fracEigenOp`: if `1 ≤ k`, `dirFracOp s · u x` is uniformly bounded on unit
vectors, and some `k`-dimensional subspace `V` satisfies `dirFracOp s ξ u x ≤ 0` for all
unit `ξ ∈ V`, then `fracEigenOp s k u x ≤ 0`. -/
theorem fracEigenOp_le_zero_of_exists {s : ℝ} {k : ℕ} (hk1 : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    {M : ℝ} (hM : ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ = 1 → |dirFracOp s ξ u x| ≤ M)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hV : Module.finrank ℝ V = k)
    (hle : ∀ ξ ∈ V, ‖ξ‖ = 1 → dirFracOp s ξ u x ≤ 0) :
    fracEigenOp s k u x ≤ 0 := by
  let T : Set ℝ := {r : ℝ | ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
    Module.finrank ℝ W = k ∧ subspaceDirSup s W u x = r}
  have hT_bdd : BddBelow T := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨W, hW, rfl⟩
    obtain ⟨ξ₀, hξ₀W, hξ₀1⟩ := exists_unit_mem_submodule hk1 hW
    have hW_bdd : BddAbove {r : ℝ | ∃ ξ ∈ W, ‖ξ‖ = 1 ∧ dirFracOp s ξ u x = r} :=
      ⟨M, fun _ ⟨ξ, _, hξ1, hr⟩ ↦ hr ▸ (abs_le.mp (hM ξ hξ1)).2⟩
    exact ((abs_le.mp (hM ξ₀ hξ₀1)).1).trans (le_csSup hW_bdd ⟨ξ₀, hξ₀W, hξ₀1, rfl⟩)
  have hV_ne : {r : ℝ | ∃ ξ ∈ V, ‖ξ‖ = 1 ∧ dirFracOp s ξ u x = r}.Nonempty := by
    obtain ⟨ξ₀, hξ₀V, hξ₀1⟩ := exists_unit_mem_submodule hk1 hV
    exact ⟨_, ξ₀, hξ₀V, hξ₀1, rfl⟩
  have hsup_le : subspaceDirSup s V u x ≤ 0 :=
    csSup_le hV_ne fun _ ⟨ξ, hξV, hξ1, hr⟩ ↦ hr ▸ hle ξ hξV hξ1
  exact (csInf_le hT_bdd ⟨V, hV, rfl⟩).trans hsup_le

/-- If `s ∈ (0, 1)` and the symmetric second difference of `u` at `x` along `ξ` is nonpositive
for all `τ > 0`, then `dirFracOp s ξ u x ≤ 0` (including when non-integrable, where the Bochner
integral is `0`). -/
theorem dirFracOp_le_zero_of_nonpos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {ξ : EuclideanSpace ℝ (Fin N)} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)}
    (hle : ∀ τ : ℝ, 0 < τ → u (x + τ • ξ) + u (x - τ • ξ) - 2 * u x ≤ 0) :
    dirFracOp s ξ u x ≤ 0 := by
  rw [dirFracOp_def]
  refine mul_nonpos_of_nonneg_of_nonpos (fractionalDirConst_pos hs).le ?_
  refine integral_nonpos_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  rw [dirFracIntegrand_def]
  exact div_nonpos_of_nonpos_of_nonneg (hle τ hτ) (Real.rpow_nonneg hτ.le _)

end InfSupAPI

end Papers.arxiv_2208_08164
