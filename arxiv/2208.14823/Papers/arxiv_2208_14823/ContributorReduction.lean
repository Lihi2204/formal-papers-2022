module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mathew Zuparic, Sergiy Shelyag, Maia Angelova, Ye Zhu, and Alexander Kalloniatis,
"Modelling host population support for combat adversaries", arXiv:2208.14823 (v1),
https://arxiv.org/abs/2208.14823. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.ODE.LinearScalar
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2208_14823.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Contributing Case Analytic Reduction for Host-Support Combat Dynamics

Formalizes the analytic reduction of the symmetric contributing host-support combat system to a
small-oscillation ODE system, an exact closed-form exponential representation for neutral host
population $\Gamma(t)$, an equivalent second-order integro-differential equation for
$\alpha(t) = \int_0^t \epsilon(\tau)\,d\tau$, its forced autonomous approximation, and its
linearised second-order ODE, together with global and local solution existence witnesses.

## Main declarations

- **Symmetric reduced system**: `IsSymmContributorSolOn`, `IsSymmContributorSol`,
  `isSymmContributorSolOn_of_symm_diag`, `isSymmContributorSolOn_Ioi_of_sharp`,
  `abs_contributorBDot_sub_symm_le`, `IsSymmContributorSolOn.hasDerivAt_totalGreen`,
  `isSymmContributorSolOn_add_const_iff`, `IsSymmContributorSolOn.hasDerivAt_sub_carryingCapacity`.
- **Small-oscillation system & balance**: `IsSmallOscSolOn`, `IsSmallOscSol`,
  `IsSmallOscSolOn.deriv_Gamma_pos_iff`, `IsSmallOscSolOn.deriv_Gamma_neg_iff`,
  `IsSmallOscSolOn.hasDerivAt_balance`, `IsSmallOscSolOn.balance_integral_eq`, `oscTimescale`,
  `oscTimescale_pos`, `IsSmallOscSolOn.balance_at_oscTimescale`.
- **Closed-form neutral population**: `IsSmallOscSolOn.Gamma_eq_mul_exp_integral`,
  `IsSmallOscSolOn.Gamma_pos`, `IsSmallOscSolOn.g_eq_mul_exp_integral`, `IsSmallOscSolOn.g_pos`,
  `IsSmallOscSolOn.two_mul_deriv_g_mul_Gamma_mul_eps`,
  `IsSmallOscSolOn.two_mul_deriv_g_div_deriv_Gamma`,
  `IsSmallOscSolOn.neg_two_eps_mul_balance_deriv`, `IsSmallOscSolOn.kTB_mul_log_Gamma_div`,
  `IsSmallOscSolOn.Gamma_eq_closed_form`.
- **Integro-differential reduction & equivalence**: `IsSmallOscSolOn.hasDerivAt_g_mul_exp`,
  `IsSmallOscSolOn.integrating_factor_g`, `IsSmallOscSolOn.hasDerivAt_deriv_eps`,
  `IsSmallOscSolOn.second_order_eps`, `IsSmallOscSolOn.first_integrated_eps`, `alphaOfEps`,
  `IsContributorIntegroDiffSolOn`, `IsContributorIntegroDiffSol`, `gammaOfAlpha`,
  `gammaOfAlpha_pos`, `gOfAlpha`,
  `IsSmallOscSolOn.isContributorIntegroDiffSolOn_alphaOfEps`,
  `IsContributorIntegroDiffSolOn.isSmallOscSolOn_reconstruct`,
  `exists_isSmallOscSolOn_iff_exists_isContributorIntegroDiffSolOn`,
  `exists_isSmallOscSol_iff_exists_isContributorIntegroDiffSol`.
- **Forced autonomous & linearised ODEs**: `IsForcedAutonomousSolOn`, `IsForcedAutonomousSol`,
  `linearForcing`, `IsLinearisedAlphaSolOn`, `IsLinearisedAlphaSol`,
  `IsLinearisedAlphaSol.on`, `linearised_exp_cancellation_iff`,
  `IsContributorIntegroDiffSolOn.forcedAutonomous_residual`,
  `IsForcedAutonomousSolOn.linearised_residual`.
- **Existence & non-vacuity witnesses**: `zeroSupport_isSmallOscSol`,
  `zeroSupport_isContributorIntegroDiffSol`, `exists_local_isSymmContributorSolOn`,
  `exists_local_isSmallOscSolOn`, `exists_local_isContributorIntegroDiffSolOn`,
  `exists_local_isForcedAutonomousSolOn`, `exists_local_contributor_benchmark`,
  `exists_local_symmContributor_fig_witness`.

## Source correspondence

Section 3.4 of Mathew Zuparic, Sergiy Shelyag, Maia Angelova, Ye Zhu, and
Alexander Kalloniatis, *Modelling host population support for combat adversaries*
(`arXiv:2208.14823v1`):
- , : `IsSymmContributorSolOn`,
  `isSymmContributorSolOn_of_symm_diag`, `hasDerivAt_totalGreen`,
  `isSymmContributorSolOn_add_const_iff`, `hasDerivAt_sub_carryingCapacity`.
- , , : `IsSmallOscSolOn`,
  `deriv_Gamma_pos_iff`, `deriv_Gamma_neg_iff`, `hasDerivAt_balance`, `balance_integral_eq`,
  `oscTimescale`, `oscTimescale_pos`, `balance_at_oscTimescale`.
- : `Gamma_eq_mul_exp_integral`, `Gamma_pos`,
  `two_mul_deriv_g_mul_Gamma_mul_eps`, `two_mul_deriv_g_div_deriv_Gamma`,
  `neg_two_eps_mul_balance_deriv`, `kTB_mul_log_Gamma_div`, `Gamma_eq_closed_form`.
- , , : `hasDerivAt_g_mul_exp`,
  `integrating_factor_g`, `hasDerivAt_deriv_eps`, `second_order_eps`, `first_integrated_eps`,
  `alphaOfEps`, `IsContributorIntegroDiffSolOn`, `isContributorIntegroDiffSolOn_alphaOfEps`,
  `isSmallOscSolOn_reconstruct`, `exists_isSmallOscSolOn_iff_exists_isContributorIntegroDiffSolOn`.
- , : `IsForcedAutonomousSolOn`, `linearForcing`,
  `IsLinearisedAlphaSolOn`, `IsLinearisedAlphaSol`, `linearised_exp_cancellation_iff`,
  `forcedAutonomous_residual`, `linearised_residual`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2208_14823

/-! ### Private analytic helpers -/

private lemma hasDerivAt_integral_of_continuousOn_nhds {f : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (hcont : ContinuousOn f s) (ht : Set.uIcc 0 t ⊆ s) (hs : s ∈ 𝓝 t) :
    HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, f u) (f t) t := by
  obtain ⟨U, hUs, hUopen, htU⟩ := mem_nhds_iff.mp hs
  exact intervalIntegral.integral_hasDerivAt_right (hcont.mono ht).intervalIntegrable
    ((hcont.mono hUs).stronglyMeasurableAtFilter hUopen t htU) (hcont.continuousAt hs)

private lemma eq_of_continuousOn_uIcc_hasDerivAt_zero {F : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn F (Set.uIcc a b))
    (hderiv : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt F 0 x) : F b = F a := by
  rcases lt_or_eq_of_le (min_le_max (a := a) (b := b)) with hlt | heq
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hlt
      (by simpa [Set.uIcc] using hcont) hderiv
    have h0 : F (max a b) - F (min a b) = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt hlt))
    rcases le_total a b with hab | hba
    · simp only [min_eq_left hab, max_eq_right hab] at h0; linarith
    · simp only [min_eq_right hba, max_eq_left hba] at h0; linarith
  · rcases le_total a b with hab | hba
    · simp only [min_eq_left hab, max_eq_right hab] at heq; simp [heq]
    · simp only [min_eq_right hba, max_eq_left hba] at heq; simp [heq]

private lemma contDiffOn_two_of_hasDerivAt_open {f f' f'' : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hf : ∀ t ∈ s, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ s, HasDerivAt f' (f'' t) t) (hf'' : ContinuousOn f'' s) : ContDiffOn ℝ 2 f s := by
  have hd : DifferentiableOn ℝ f s := fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt
  have hd' : DifferentiableOn ℝ f' s :=
    fun t ht ↦ (hf' t ht).differentiableAt.differentiableWithinAt
  have hc1 : ContDiffOn ℝ 1 f' s := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    exact ⟨hd', by simp, contDiffOn_zero.mpr (hf''.congr fun t ht ↦ (hf' t ht).deriv)⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
  exact ⟨hd, by simp, hc1.congr fun t ht ↦ (hf t ht).deriv⟩

private lemma hasDerivAt_of_contDiffOn_two {α : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hα : ContDiffOn ℝ 2 α s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt α (deriv α t) t ∧ HasDerivAt (deriv α) (iteratedDeriv 2 α t) t := by
  have h1 := (contDiffOn_succ_iff_deriv_of_isOpen hs).mp
    (show ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) α s from hα)
  have h2 := (contDiffOn_succ_iff_deriv_of_isOpen hs).mp
    (show ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (deriv α) s from h1.2.2)
  exact ⟨(h1.1.differentiableAt (hs.mem_nhds ht)).hasDerivAt,
    by simpa [iteratedDeriv_succ] using (h2.1.differentiableAt (hs.mem_nhds ht)).hasDerivAt⟩

private lemma exists_local_ode3 {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hf : ContDiff ℝ 1 f) (x₀ : ℝ × ℝ × ℝ) :
    ∃ δ > 0, ∃ φ : ℝ → ℝ × ℝ × ℝ, φ 0 = x₀ ∧ ∀ t ∈ Set.Ioo (-δ) δ,
      HasDerivAt (fun τ ↦ (φ τ).1) (f (φ t)).1 t ∧
      HasDerivAt (fun τ ↦ (φ τ).2.1) (f (φ t)).2.1 t ∧
      HasDerivAt (fun τ ↦ (φ τ).2.2) (f (φ t)).2.2 t := by
  obtain ⟨φ, hφ0, δ, hδ, hφ⟩ :=
    (hf.contDiffAt (x := x₀)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  refine ⟨δ, hδ, φ, hφ0, fun t ht ↦ ?_⟩
  have hder : HasDerivAt φ (f (φ t)) t := hφ t (by simpa using ht)
  have h23 : HasDerivAt (fun τ ↦ (φ τ).2) (f (φ t)).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hder
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hder,
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h23,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h23⟩

/-! ### Section 1: Symmetric reduced contributor system and shift around carrying capacity -/

section SymmContributor
variable (kTB kCR : ℝ) (s : Set ℝ) (B g Γ : ℝ → ℝ)

/-- A triple `(B, g, Γ)` solves the symmetric reduced contributing host-support ODE system on `s`
with transfer rate `kTB` and carrying capacity `kCR`. -/
def IsSymmContributorSolOn : Prop :=
  ∀ t ∈ s, HasDerivAt B (-B t + kTB * g t) t ∧
    HasDerivAt g (g t * Γ t * B t * (1 - B t / kCR) - kTB * g t) t ∧
    HasDerivAt Γ (-2 * g t * Γ t * B t * (1 - B t / kCR)) t

theorem isSymmContributorSolOn_def : IsSymmContributorSolOn kTB kCR s B g Γ ↔
    ∀ t ∈ s, HasDerivAt B (-B t + kTB * g t) t ∧
      HasDerivAt g (g t * Γ t * B t * (1 - B t / kCR) - kTB * g t) t ∧
      HasDerivAt Γ (-2 * g t * Γ t * B t * (1 - B t / kCR)) t := Iff.rfl

@[simp, grind =]
theorem isSymmContributorSolOn_iff : IsSymmContributorSolOn kTB kCR s B g Γ ↔
    ∀ t ∈ s, HasDerivAt B (-B t + kTB * g t) t ∧
      HasDerivAt g (g t * Γ t * B t * (1 - B t / kCR) - kTB * g t) t ∧
      HasDerivAt Γ (-2 * g t * Γ t * B t * (1 - B t / kCR)) t := Iff.rfl

/-- A triple `(B, g, Γ)` solves the symmetric reduced contributing ODE system on `ℝ`. -/
def IsSymmContributorSol : Prop := IsSymmContributorSolOn kTB kCR Set.univ B g Γ

theorem isSymmContributorSol_def :
    IsSymmContributorSol kTB kCR B g Γ ↔ IsSymmContributorSolOn kTB kCR Set.univ B g Γ := Iff.rfl

@[simp, grind =]
theorem isSymmContributorSol_iff : IsSymmContributorSol kTB kCR B g Γ ↔
    ∀ t, HasDerivAt B (-B t + kTB * g t) t ∧
      HasDerivAt g (g t * Γ t * B t * (1 - B t / kCR) - kTB * g t) t ∧
      HasDerivAt Γ (-2 * g t * Γ t * B t * (1 - B t / kCR)) t := by
  simp [isSymmContributorSol_def, isSymmContributorSolOn_def]

end SymmContributor

section SymmContributorProps
variable {kTB kCR : ℝ} {s s' : Set ℝ} {B g Γ : ℝ → ℝ}

/-- Restriction of a solution of the symmetric reduced contributor system to a subset. -/
theorem IsSymmContributorSolOn.mono (h : IsSymmContributorSolOn kTB kCR s B g Γ) (hss : s' ⊆ s) :
    IsSymmContributorSolOn kTB kCR s' B g Γ := fun t ht ↦ h t (hss ht)

/-- Exact algebraic reduction of the symmetric 5D contributor rates (`B = R`, `g = γ`) in the
sharp Heaviside regime (`Θ = 1`) to the 3D system . -/
theorem isSymmContributorSolOn_of_symm_diag {kTB kCR : ℝ} {s : Set ℝ} {B R g γ Γ : ℝ → ℝ}
    (hBR : ∀ t ∈ s, B t = R t) (hgγ : ∀ t ∈ s, g t = γ t)
    (hB : ∀ t ∈ s, HasDerivAt B (-R t + kTB * γ t) t)
    (hg : ∀ t ∈ s, HasDerivAt g (g t * Γ t * R t * (1 - R t / kCR) - kTB * g t) t)
    (hΓ : ∀ t ∈ s, HasDerivAt Γ
      (-g t * Γ t * R t * (1 - R t / kCR) - γ t * Γ t * B t * (1 - B t / kCR)) t) :
    IsSymmContributorSolOn kTB kCR s B g Γ := by
  intro t ht
  refine ⟨(hB t ht).congr_deriv ?_, (hg t ht).congr_deriv ?_, (hΓ t ht).congr_deriv ?_⟩
  · rw [hBR t ht, hgγ t ht]
  · rw [hBR t ht]
  · rw [hBR t ht, hgγ t ht]; ring

/-- Sharp-Heaviside symmetric reduction on `(0, ∞)` from `HasDerivWithinAt` on `[0, ∞)`, using
`Ici 0 ∈ 𝓝 t` for `t > 0`. -/
theorem isSymmContributorSolOn_Ioi_of_sharp {kTB kCR : ℝ} {B R g γ Γ : ℝ → ℝ}
    (hBR : ∀ t ∈ Ici (0 : ℝ), B t = R t) (hgγ : ∀ t ∈ Ici (0 : ℝ), g t = γ t)
    (hB : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt B (-R t + kTB * γ t) (Ici 0) t)
    (hg : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt g (g t * Γ t * R t * (1 - R t / kCR) - kTB * g t) (Ici 0) t)
    (hΓ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt Γ
      (-g t * Γ t * R t * (1 - R t / kCR) - γ t * Γ t * B t * (1 - B t / kCR)) (Ici 0) t) :
    IsSymmContributorSolOn kTB kCR (Ioi 0) B g Γ :=
  isSymmContributorSolOn_of_symm_diag
    (fun t ht ↦ hBR t ht.le) (fun t ht ↦ hgγ t ht.le)
    (fun t ht ↦ (hB t ht.le).hasDerivAt (Ici_mem_nhds ht))
    (fun t ht ↦ (hg t ht.le).hasDerivAt (Ici_mem_nhds ht))
    (fun t ht ↦ (hΓ t ht.le).hasDerivAt (Ici_mem_nhds ht))

/-- Quantitative sharp-Heaviside approximation error for the symmetric diagonal rate
`contributorBDot kTB α B B g` relative to `-B + kTB * g`. -/
theorem abs_contributorBDot_sub_symm_le {kTB α B g : ℝ} (hα : 0 ≤ α) :
    |contributorBDot kTB α B B g - (-B + kTB * g)| ≤
      |B| * Real.exp (-2 * (α * (B - 4 / α))) +
        |kTB * g| * Real.exp (-2 * (α * (g - 4 / α))) := by
  have heq : contributorBDot kTB α B B g - (-B + kTB * g) =
      B * (1 - smoothHeaviside α B) - (kTB * g) * (1 - smoothHeaviside α g) := by
    rw [contributorBDot_def]; ring
  have hb0 : 0 ≤ 1 - smoothHeaviside α B := sub_nonneg.mpr (smoothHeaviside_le_one α B)
  have hg0 : 0 ≤ 1 - smoothHeaviside α g := sub_nonneg.mpr (smoothHeaviside_le_one α g)
  rw [heq]
  calc |B * (1 - smoothHeaviside α B) - (kTB * g) * (1 - smoothHeaviside α g)|
      ≤ |B * (1 - smoothHeaviside α B)| + |(kTB * g) * (1 - smoothHeaviside α g)| :=
          abs_sub _ _
    _ = |B| * (1 - smoothHeaviside α B) + |kTB * g| * (1 - smoothHeaviside α g) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg hg0]
    _ ≤ |B| * Real.exp (-2 * (α * (B - 4 / α))) +
          |kTB * g| * Real.exp (-2 * (α * (g - 4 / α))) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (one_sub_smoothHeaviside_le hα) (abs_nonneg B))
          (mul_le_mul_of_nonneg_left (one_sub_smoothHeaviside_le hα) (abs_nonneg (kTB * g)))

/-- Total Green population `2 * g + Γ` (with symmetric support `γ = g`) satisfies the exact
depletion law `d/dt (2 * g + Γ) = -2 * kTB * g` along any symmetric contributor solution. -/
theorem IsSymmContributorSolOn.hasDerivAt_totalGreen
    (h : IsSymmContributorSolOn kTB kCR s B g Γ) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ 2 * g τ + Γ τ) (-2 * kTB * g t) t := by
  obtain ⟨_, hg, hΓ⟩ := h t ht; convert (hg.const_mul 2).add hΓ using 1; ring

/-- Exact change of variables `B(t) = kCR + ε(t)` in the symmetric reduced contributor system for
`kCR ≠ 0`, isolating the exact `O(ε^2)` residual terms in the `g` and `Γ` equations. -/
theorem isSymmContributorSolOn_add_const_iff (hkCR : kCR ≠ 0) {ε : ℝ → ℝ} :
    IsSymmContributorSolOn kTB kCR s (fun t ↦ kCR + ε t) g Γ ↔
      ∀ t ∈ s, HasDerivAt ε (-kCR - ε t + kTB * g t) t ∧
        HasDerivAt g (-g t * Γ t * ε t - kTB * g t - (g t * Γ t / kCR) * ε t ^ 2) t ∧
        HasDerivAt Γ (2 * g t * Γ t * ε t + (2 * g t * Γ t / kCR) * ε t ^ 2) t := by
  simp only [isSymmContributorSolOn_iff]
  refine forall₂_congr fun t _ ↦ ?_
  have hB : -(kCR + ε t) + kTB * g t = -kCR - ε t + kTB * g t := by ring
  have hg : g t * Γ t * (kCR + ε t) * (1 - (kCR + ε t) / kCR) - kTB * g t =
      -g t * Γ t * ε t - kTB * g t - (g t * Γ t / kCR) * ε t ^ 2 := by field_simp [hkCR]; ring
  have hΓ : -2 * g t * Γ t * (kCR + ε t) * (1 - (kCR + ε t) / kCR) =
      2 * g t * Γ t * ε t + (2 * g t * Γ t / kCR) * ε t ^ 2 := by field_simp [hkCR]; ring
  rw [hB, hg, hΓ, hasDerivAt_const_add_iff]

/-- Pointwise shifted equations for `ε(t) = B(t) - kCR` along a solution `(B, g, Γ)` of the
symmetric reduced contributor system with `kCR ≠ 0`. -/
theorem IsSymmContributorSolOn.hasDerivAt_sub_carryingCapacity (hkCR : kCR ≠ 0)
    (h : IsSymmContributorSolOn kTB kCR s B g Γ) {t : ℝ} (ht : t ∈ s) :
    let ε := fun τ ↦ B τ - kCR
    HasDerivAt ε (-kCR - ε t + kTB * g t) t ∧
    HasDerivAt g (-g t * Γ t * ε t - kTB * g t - (g t * Γ t / kCR) * ε t ^ 2) t ∧
    HasDerivAt Γ (2 * g t * Γ t * ε t + (2 * g t * Γ t / kCR) * ε t ^ 2) t := by
  intro ε; have hB : (fun τ ↦ kCR + ε τ) = B := by funext τ; simp [ε]
  rw [← hB] at h; exact (isSymmContributorSolOn_add_const_iff hkCR).mp h t ht

end SymmContributorProps

/-! ### Section 2: Small-oscillation ODE system and flow direction -/

section SmallOsc
variable (kTB kCR : ℝ) (s : Set ℝ) (ε g Γ : ℝ → ℝ)

/-- A triple `(ε, g, Γ)` solves the small-oscillation contributing ODE system on `s`, obtained by
dropping the `O(ε^2)` residual terms from the shifted symmetric contributor system. -/
def IsSmallOscSolOn : Prop :=
  ∀ t ∈ s, HasDerivAt ε (-kCR - ε t + kTB * g t) t ∧
    HasDerivAt g (-g t * Γ t * ε t - kTB * g t) t ∧ HasDerivAt Γ (2 * g t * Γ t * ε t) t

theorem isSmallOscSolOn_def : IsSmallOscSolOn kTB kCR s ε g Γ ↔
    ∀ t ∈ s, HasDerivAt ε (-kCR - ε t + kTB * g t) t ∧
      HasDerivAt g (-g t * Γ t * ε t - kTB * g t) t ∧ HasDerivAt Γ (2 * g t * Γ t * ε t) t :=
  Iff.rfl

@[simp, grind =]
theorem isSmallOscSolOn_iff : IsSmallOscSolOn kTB kCR s ε g Γ ↔
    ∀ t ∈ s, HasDerivAt ε (-kCR - ε t + kTB * g t) t ∧
      HasDerivAt g (-g t * Γ t * ε t - kTB * g t) t ∧ HasDerivAt Γ (2 * g t * Γ t * ε t) t :=
  Iff.rfl

/-- A triple `(ε, g, Γ)` solves the small-oscillation contributing ODE system on all of `ℝ`. -/
def IsSmallOscSol : Prop := IsSmallOscSolOn kTB kCR Set.univ ε g Γ

theorem isSmallOscSol_def :
    IsSmallOscSol kTB kCR ε g Γ ↔ IsSmallOscSolOn kTB kCR Set.univ ε g Γ := Iff.rfl

@[simp, grind =]
theorem isSmallOscSol_iff : IsSmallOscSol kTB kCR ε g Γ ↔
    ∀ t, HasDerivAt ε (-kCR - ε t + kTB * g t) t ∧
      HasDerivAt g (-g t * Γ t * ε t - kTB * g t) t ∧ HasDerivAt Γ (2 * g t * Γ t * ε t) t := by
  simp [isSmallOscSol_def, isSmallOscSolOn_def]

end SmallOsc

section SmallOscProps
variable {kTB kCR : ℝ} {s s' : Set ℝ} {ε g Γ : ℝ → ℝ}

/-- Restriction of a small-oscillation solution to a subset. -/
theorem IsSmallOscSolOn.mono (h : IsSmallOscSolOn kTB kCR s ε g Γ) (hss : s' ⊆ s) :
    IsSmallOscSolOn kTB kCR s' ε g Γ := fun t ht ↦ h t (hss ht)

/-- Total Green depletion `d/dt (2 * g + Γ) = -2 * kTB * g` is preserved identically in the
small-oscillation system. -/
theorem IsSmallOscSolOn.hasDerivAt_totalGreen (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (ht : t ∈ s) : HasDerivAt (fun τ ↦ 2 * g τ + Γ τ) (-2 * kTB * g t) t := by
  obtain ⟨_, hg, hΓ⟩ := h t ht; convert (hg.const_mul 2).add hΓ using 1; ring

/-- When `g t > 0` and `Γ t > 0`, neutral population `Γ` is strictly increasing at `t` (flow from
`g` to `Γ`) if and only if `ε t > 0`. -/
theorem IsSmallOscSolOn.deriv_Gamma_pos_iff (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (ht : t ∈ s) (hg : 0 < g t) (hΓ : 0 < Γ t) : 0 < deriv Γ t ↔ 0 < ε t := by
  rw [(h t ht).2.2.deriv]; exact mul_pos_iff_of_pos_left (by positivity)

/-- When `g t > 0` and `Γ t > 0`, neutral population `Γ` is strictly decreasing at `t` (flow from
`Γ` to `g`) if and only if `ε t < 0`. -/
theorem IsSmallOscSolOn.deriv_Gamma_neg_iff (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (ht : t ∈ s) (hg : 0 < g t) (hΓ : 0 < Γ t) : deriv Γ t < 0 ↔ ε t < 0 := by
  rw [(h t ht).2.2.deriv]
  have hpos : 0 < 2 * g t * Γ t := by positivity
  constructor <;> intro hlt <;> nlinarith

/-- When `g t > 0` and `Γ t > 0`, `deriv Γ t = 0` if and only if `ε t = 0`. -/
theorem IsSmallOscSolOn.deriv_Gamma_eq_zero_iff (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (ht : t ∈ s) (hg : 0 < g t) (hΓ : 0 < Γ t) : deriv Γ t = 0 ↔ ε t = 0 := by
  rw [(h t ht).2.2.deriv]; exact mul_eq_zero.trans (or_iff_right (by positivity))

/-! ### Section 3: Linear combination balance and natural timescale -/

/-- The linear combination `ε + g + Γ / 2` satisfies `d/dt (ε + g + Γ / 2) = -kCR - ε` along any
small-oscillation solution. -/
theorem IsSmallOscSolOn.hasDerivAt_balance (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (ht : t ∈ s) : HasDerivAt (fun τ ↦ ε τ + g τ + Γ τ / 2) (-kCR - ε t) t := by
  obtain ⟨hε, hg, hΓ⟩ := h t ht; convert (hε.add hg).add (hΓ.div_const 2) using 1; ring

/-- Integrated balance law on `[0, t]` (or `[t, 0]`) for a small-oscillation solution with
`ε 0 = 0`. -/
theorem IsSmallOscSolOn.balance_integral_eq (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (ht : Set.uIcc 0 t ⊆ s) (hε0 : ε 0 = 0) :
    ε t + g t + Γ t / 2 = g 0 + Γ 0 / 2 - kCR * t - ∫ τ in (0 : ℝ)..t, ε τ := by
  have hcont_ε : ContinuousOn ε (Set.uIcc 0 t) :=
    fun τ hτ ↦ (h τ (ht hτ)).1.continuousAt.continuousWithinAt
  have hint_ε : IntervalIntegrable ε volume 0 t := hcont_ε.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ h.hasDerivAt_balance (ht hτ)) (intervalIntegrable_const.sub hint_ε)
  have hsplit : ∫ τ in (0 : ℝ)..t, (-kCR - ε τ) = -kCR * t - ∫ τ in (0 : ℝ)..t, ε τ := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_ε,
      intervalIntegral.integral_const]; simp [smul_eq_mul, mul_comm]
  rw [hsplit, hε0] at hftc; linarith

end SmallOscProps

/-- Natural oscillatory timescale `(1 / kCR) * (g₀ + Γ₀ / 2)`. -/
noncomputable def oscTimescale (kCR g₀ Γ₀ : ℝ) : ℝ := (1 / kCR) * (g₀ + Γ₀ / 2)

theorem oscTimescale_def (kCR g₀ Γ₀ : ℝ) :
    oscTimescale kCR g₀ Γ₀ = (1 / kCR) * (g₀ + Γ₀ / 2) := rfl

@[simp, grind =]
theorem mul_oscTimescale {kCR : ℝ} (hkCR : kCR ≠ 0) (g₀ Γ₀ : ℝ) :
    kCR * oscTimescale kCR g₀ Γ₀ = g₀ + Γ₀ / 2 := by rw [oscTimescale_def]; field_simp [hkCR]

/-- The natural oscillatory timescale is strictly positive whenever `kCR > 0` and
`g₀ + Γ₀ / 2 > 0`. -/
theorem oscTimescale_pos {kCR g₀ Γ₀ : ℝ} (hkCR : 0 < kCR) (hsum : 0 < g₀ + Γ₀ / 2) :
    0 < oscTimescale kCR g₀ Γ₀ := by rw [oscTimescale_def]; positivity

section SmallOscAnalytic
variable {kTB kCR : ℝ} {s : Set ℝ} {ε g Γ : ℝ → ℝ}

/-- At `t = oscTimescale kCR (g 0) (Γ 0)` with `kCR ≠ 0` and `ε 0 = 0`, the affine forcing in the
integrated balance law cancels identically, leaving only `-∫ τ in 0..t_f, ε τ`. -/
theorem IsSmallOscSolOn.balance_at_oscTimescale (hkCR : kCR ≠ 0)
    (h : IsSmallOscSolOn kTB kCR s ε g Γ) (hε0 : ε 0 = 0)
    (htf : Set.uIcc 0 (oscTimescale kCR (g 0) (Γ 0)) ⊆ s) :
    let tf := oscTimescale kCR (g 0) (Γ 0)
    ε tf + g tf + Γ tf / 2 = -∫ τ in (0 : ℝ)..tf, ε τ := by
  intro tf; have hbal := h.balance_integral_eq htf hε0
  have hmul : kCR * tf = g 0 + Γ 0 / 2 := mul_oscTimescale hkCR (g 0) (Γ 0); linarith

/-! ### Section 4: Exact closed-form exponential representation for neutral host population -/

/-- Exact integrating-factor representation `Γ(t) = Γ(0) * exp (∫_0^t 2 * g(τ) * ε(τ) dτ)` along
any small-oscillation solution on an interval containing `0` and `t`. -/
theorem IsSmallOscSolOn.Gamma_eq_mul_exp_integral (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (ht : Set.uIcc 0 t ⊆ s) : Γ t = Γ 0 * Real.exp (∫ τ in (0 : ℝ)..t, 2 * g τ * ε τ) := by
  let q : ℝ → ℝ := fun τ ↦ 2 * g τ * ε τ
  have hcont_q : ContinuousOn q (Set.uIcc 0 t) :=
    (continuousOn_const.mul (fun τ hτ ↦ (h τ (ht hτ)).2.1.continuousAt.continuousWithinAt)).mul
      (fun τ hτ ↦ (h τ (ht hτ)).1.continuousAt.continuousWithinAt)
  have hcont_Γ : ContinuousOn Γ (Set.uIcc 0 t) :=
    fun τ hτ ↦ (h τ (ht hτ)).2.2.continuousAt.continuousWithinAt
  let F : ℝ → ℝ := fun τ ↦ Γ τ * Real.exp (-(∫ u in (0 : ℝ)..τ, q u))
  have hcont_F : ContinuousOn F (Set.uIcc 0 t) := hcont_Γ.mul (Real.continuous_exp.comp_continuousOn
    (intervalIntegral.continuousOn_primitive_interval hcont_q.integrableOn_Icc).neg)
  have hderiv_F : ∀ x ∈ Set.Ioo (min 0 t) (max 0 t), HasDerivAt F 0 x := fun x hx ↦ by
    have hx' : x ∈ Set.uIcc 0 t := Set.Ioo_subset_Icc_self hx
    have hprim := hasDerivAt_integral_of_continuousOn_nhds hcont_q
      (Set.uIcc_subset_uIcc Set.left_mem_uIcc hx') (Icc_mem_nhds hx.1 hx.2)
    convert (h x (ht hx')).2.2.mul hprim.neg.exp using 1; simp only [q]; ring
  have hF_eq : F t = Γ 0 := by
    simpa [F] using eq_of_continuousOn_uIcc_hasDerivAt_zero hcont_F hderiv_F
  calc Γ t = F t * Real.exp (∫ u in (0 : ℝ)..t, q u) := by simp [F, mul_assoc, ← Real.exp_add]
    _ = Γ 0 * Real.exp (∫ u in (0 : ℝ)..t, q u) := by rw [hF_eq]

/-- Strict positivity of `Γ` is propagated along any small-oscillation solution with `Γ 0 > 0`. -/
theorem IsSmallOscSolOn.Gamma_pos (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (ht : Set.uIcc 0 t ⊆ s) (hΓ0 : 0 < Γ 0) : 0 < Γ t := by
  rw [h.Gamma_eq_mul_exp_integral ht]; exact mul_pos hΓ0 (Real.exp_pos _)

/-- Exact integrating-factor representation `g(t) = g(0) * exp (∫_0^t (-Γ(τ) * ε(τ) - kTB) dτ)`
along any small-oscillation solution on an interval containing `0` and `t`. -/
theorem IsSmallOscSolOn.g_eq_mul_exp_integral (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (ht : Set.uIcc 0 t ⊆ s) :
    g t = g 0 * Real.exp (∫ τ in (0 : ℝ)..t, (-Γ τ * ε τ - kTB)) := by
  let q : ℝ → ℝ := fun τ ↦ -Γ τ * ε τ - kTB
  have hcont_Γ : ContinuousOn Γ (Set.uIcc 0 t) :=
    fun τ hτ ↦ (h τ (ht hτ)).2.2.continuousAt.continuousWithinAt
  have hcont_ε : ContinuousOn ε (Set.uIcc 0 t) :=
    fun τ hτ ↦ (h τ (ht hτ)).1.continuousAt.continuousWithinAt
  have hcont_q : ContinuousOn q (Set.uIcc 0 t) :=
    (hcont_Γ.neg.mul hcont_ε).sub continuousOn_const
  have hcont_g : ContinuousOn g (Set.uIcc 0 t) :=
    fun τ hτ ↦ (h τ (ht hτ)).2.1.continuousAt.continuousWithinAt
  let F : ℝ → ℝ := fun τ ↦ g τ * Real.exp (-(∫ u in (0 : ℝ)..τ, q u))
  have hcont_F : ContinuousOn F (Set.uIcc 0 t) :=
    hcont_g.mul (Real.continuous_exp.comp_continuousOn
      (intervalIntegral.continuousOn_primitive_interval hcont_q.integrableOn_Icc).neg)
  have hderiv_F : ∀ x ∈ Set.Ioo (min 0 t) (max 0 t), HasDerivAt F 0 x := fun x hx ↦ by
    have hx' : x ∈ Set.uIcc 0 t := Set.Ioo_subset_Icc_self hx
    have hprim := hasDerivAt_integral_of_continuousOn_nhds hcont_q
      (Set.uIcc_subset_uIcc Set.left_mem_uIcc hx') (Icc_mem_nhds hx.1 hx.2)
    convert (h x (ht hx')).2.1.mul hprim.neg.exp using 1; simp only [q]; ring
  have hF_eq : F t = g 0 := by
    simpa [F] using eq_of_continuousOn_uIcc_hasDerivAt_zero hcont_F hderiv_F
  calc g t = F t * Real.exp (∫ u in (0 : ℝ)..t, q u) := by simp [F, mul_assoc, ← Real.exp_add]
    _ = g 0 * Real.exp (∫ u in (0 : ℝ)..t, q u) := by rw [hF_eq]

/-- Strict positivity of `g` is propagated along any small-oscillation solution with `g 0 > 0`. -/
theorem IsSmallOscSolOn.g_pos (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (ht : Set.uIcc 0 t ⊆ s) (hg0 : 0 < g 0) : 0 < g t := by
  rw [h.g_eq_mul_exp_integral ht]; exact mul_pos hg0 (Real.exp_pos _)

/-- Division-free form of the `dg/dΓ` relation along any small-oscillation solution:
`2 * deriv g t * (Γ t * ε t) = -deriv Γ t * (Γ t * ε t + kTB)`. -/
theorem IsSmallOscSolOn.two_mul_deriv_g_mul_Gamma_mul_eps (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (ht : t ∈ s) : 2 * deriv g t * (Γ t * ε t) = -deriv Γ t * (Γ t * ε t + kTB) := by
  rw [(h t ht).2.1.deriv, (h t ht).2.2.deriv]; ring

/-- Quotient form `2 * (deriv g t / deriv Γ t) = -1 - kTB / (Γ t * ε t)` when `g t`, `Γ t`, and
`ε t` are nonzero. -/
theorem IsSmallOscSolOn.two_mul_deriv_g_div_deriv_Gamma (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (ht : t ∈ s) (hg : g t ≠ 0) (hΓ : Γ t ≠ 0) (hε : ε t ≠ 0) :
    2 * (deriv g t / deriv Γ t) = -1 - kTB / (Γ t * ε t) := by
  rw [(h t ht).2.1.deriv, (h t ht).2.2.deriv]; field_simp [hg, hΓ, hε]

/-- Differential elimination of `g`: `-2 * ε * (deriv ε + kCR + ε) = -kTB * (deriv Γ / Γ)`
wherever `Γ t ≠ 0`. -/
theorem IsSmallOscSolOn.neg_two_eps_mul_balance_deriv (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (ht : t ∈ s) (hΓ : Γ t ≠ 0) :
    -2 * ε t * (deriv ε t + kCR + ε t) = -kTB * (deriv Γ t / Γ t) := by
  rw [(h t ht).1.deriv, (h t ht).2.2.deriv]; field_simp [hΓ]; ring

private lemma kTB_mul_integral_two_g_eps (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (ht : Set.uIcc 0 t ⊆ s) (hε0 : ε 0 = 0) :
    kTB * ∫ τ in (0 : ℝ)..t, 2 * g τ * ε τ =
      ε t ^ 2 + 2 * ∫ τ in (0 : ℝ)..t, (kCR * ε τ + ε τ ^ 2) := by
  have hcont_ε : ContinuousOn ε (Set.uIcc 0 t) :=
    fun τ hτ ↦ (h τ (ht hτ)).1.continuousAt.continuousWithinAt
  have hcont_g : ContinuousOn g (Set.uIcc 0 t) :=
    fun τ hτ ↦ (h τ (ht hτ)).2.1.continuousAt.continuousWithinAt
  have hint_sq : IntervalIntegrable (fun τ ↦ 2 * ε τ * (-kCR - ε τ + kTB * g τ)) volume 0 t :=
    ((continuousOn_const.mul hcont_ε).mul
      ((continuousOn_const.sub hcont_ε).add (continuousOn_const.mul hcont_g))).intervalIntegrable
  have hftc : ∫ τ in (0 : ℝ)..t, 2 * ε τ * (-kCR - ε τ + kTB * g τ) = ε t ^ 2 - ε 0 ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ by convert (h τ (ht hτ)).1.pow 2 using 1; ring) hint_sq
  have hint_poly : IntervalIntegrable (fun τ ↦ kCR * ε τ + ε τ ^ 2) volume 0 t :=
    ((continuousOn_const.mul hcont_ε).add (hcont_ε.pow 2)).intervalIntegrable
  calc kTB * ∫ τ in (0 : ℝ)..t, 2 * g τ * ε τ
      = ∫ τ in (0 : ℝ)..t, kTB * (2 * g τ * ε τ) := (intervalIntegral.integral_const_mul kTB _).symm
    _ = ∫ τ in (0 : ℝ)..t, (2 * ε τ * (-kCR - ε τ + kTB * g τ) + 2 * (kCR * ε τ + ε τ ^ 2)) :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
    _ = (∫ τ in (0 : ℝ)..t, 2 * ε τ * (-kCR - ε τ + kTB * g τ)) +
        ∫ τ in (0 : ℝ)..t, 2 * (kCR * ε τ + ε τ ^ 2) :=
        intervalIntegral.integral_add hint_sq (hint_poly.const_mul 2)
    _ = (ε t ^ 2 - ε 0 ^ 2) + 2 * ∫ τ in (0 : ℝ)..t, (kCR * ε τ + ε τ ^ 2) := by
        rw [hftc, intervalIntegral.integral_const_mul]
    _ = ε t ^ 2 + 2 * ∫ τ in (0 : ℝ)..t, (kCR * ε τ + ε τ ^ 2) := by simp [hε0]

/-- Logarithmic closed form `kTB * log (Γ t / Γ 0) = ε t ^ 2 + 2 * ∫_0^t (kCR * ε + ε ^ 2)`
for any small-oscillation solution with `ε 0 = 0` and `0 < Γ 0`. -/
theorem IsSmallOscSolOn.kTB_mul_log_Gamma_div (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (ht : Set.uIcc 0 t ⊆ s) (hε0 : ε 0 = 0) (hΓ0 : 0 < Γ 0) :
    kTB * Real.log (Γ t / Γ 0) = ε t ^ 2 + 2 * ∫ τ in (0 : ℝ)..t, (kCR * ε τ + ε τ ^ 2) := by
  have hdiv : Γ t / Γ 0 = Real.exp (∫ τ in (0 : ℝ)..t, 2 * g τ * ε τ) := by
    rw [h.Gamma_eq_mul_exp_integral ht, mul_div_cancel_left₀ _ (ne_of_gt hΓ0)]
  rw [hdiv, Real.log_exp]; exact kTB_mul_integral_two_g_eps h ht hε0

/-- Exact closed-form exponential formula expressing `Γ(t)` purely in terms of `ε` for any
small-oscillation solution with `ε 0 = 0` and `kTB ≠ 0`. -/
theorem IsSmallOscSolOn.Gamma_eq_closed_form (hkTB : kTB ≠ 0)
    (h : IsSmallOscSolOn kTB kCR s ε g Γ) {t : ℝ} (ht : Set.uIcc 0 t ⊆ s) (hε0 : ε 0 = 0) :
    Γ t = Γ 0 * Real.exp ((ε t ^ 2 + 2 * ∫ τ in (0 : ℝ)..t, (kCR * ε τ + ε τ ^ 2)) / kTB) := by
  rw [h.Gamma_eq_mul_exp_integral ht, ← kTB_mul_integral_two_g_eps h ht hε0,
    mul_div_cancel_left₀ _ hkTB]

/-! ### Section 5: Integrating factor and equivalent second-order integro-differential equation -/

/-- Integrating-factor derivative `d/dt (g(t) * exp(kTB * t)) = exp(kTB * t) * (-deriv Γ t / 2)`
along any small-oscillation solution. -/
theorem IsSmallOscSolOn.hasDerivAt_g_mul_exp (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ g τ * Real.exp (kTB * τ)) (Real.exp (kTB * t) * (-(deriv Γ t / 2))) t := by
  obtain ⟨_, hg, hΓ⟩ := h t ht
  have hexp : HasDerivAt (fun τ ↦ Real.exp (kTB * τ)) (Real.exp (kTB * t) * kTB) t :=
    (by simpa using (hasDerivAt_id t).const_mul kTB : HasDerivAt (fun τ ↦ kTB * τ) kTB t).exp
  rw [hΓ.deriv]; convert hg.mul hexp using 1; ring

/-- Integrating-factor identity `exp(-kTB * t) * d/dt (g(t) * exp(kTB * t)) = g'(t) + kTB * g(t)
= -(1 / 2) * Γ'(t)`. -/
theorem IsSmallOscSolOn.integrating_factor_g (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (ht : t ∈ s) :
    Real.exp (-kTB * t) * deriv (fun τ ↦ g τ * Real.exp (kTB * τ)) t = deriv g t + kTB * g t ∧
      deriv g t + kTB * g t = -(1 / 2) * deriv Γ t := by
  have hd_prod := (h.hasDerivAt_g_mul_exp ht).deriv
  have hd_g := (h t ht).2.1.deriv; have hd_Γ := (h t ht).2.2.deriv
  have hexp : Real.exp (-kTB * t) * Real.exp (kTB * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  exact ⟨by rw [hd_prod, ← mul_assoc, hexp, one_mul, hd_g, hd_Γ]; ring,
    by rw [hd_g, hd_Γ]; ring⟩

/-- Differentiating the `ε` equation in a neighborhood `s ∈ 𝓝 t` yields the exact second-order
derivative of `ε` in terms of `ε`, `deriv ε`, and `deriv Γ`. -/
theorem IsSmallOscSolOn.hasDerivAt_deriv_eps (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (hs : s ∈ 𝓝 t) : HasDerivAt (deriv ε)
      (-(kTB + 1) * deriv ε t - kTB * ε t - (kTB / 2) * deriv Γ t - kTB * kCR) t := by
  obtain ⟨hε, hg, hΓ⟩ := h t (mem_of_mem_nhds hs)
  have hev : deriv ε =ᶠ[𝓝 t] fun τ ↦ -kCR - ε τ + kTB * g τ :=
    Filter.eventually_of_mem hs fun τ hτ ↦ (h τ hτ).1.deriv
  have hrhs := ((hε.const_sub (-kCR)).add (hg.const_mul kTB)).congr_of_eventuallyEq hev
  rw [hε.deriv, hΓ.deriv]; convert hrhs using 1; ring

/-- Second-order differential equation satisfied by `ε` at any point `t` with `s ∈ 𝓝 t`:
`ε'' + (kTB + 1) * ε' + kTB * ε = -(kTB / 2) * Γ' - kTB * kCR`. -/
theorem IsSmallOscSolOn.second_order_eps (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (hs : s ∈ 𝓝 t) :
    iteratedDeriv 2 ε t + (kTB + 1) * deriv ε t + kTB * ε t = -(kTB / 2) * deriv Γ t - kTB * kCR :=
  by rw [show iteratedDeriv 2 ε t = deriv (deriv ε) t by simp [iteratedDeriv_succ],
    (h.hasDerivAt_deriv_eps hs).deriv]; ring

/-- First integral of the second-order equation for `ε` along any small-oscillation solution with
`ε 0 = 0`. -/
theorem IsSmallOscSolOn.first_integrated_eps (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (ht : Set.uIcc 0 t ⊆ s) (hε0 : ε 0 = 0) :
    deriv ε t + (kTB + 1) * ε t + kTB * (∫ τ in (0 : ℝ)..t, ε τ) + (kTB / 2) * Γ t =
      kTB * (g 0 + Γ 0 / 2 - kCR * t) - kCR := by
  have hmul : kTB * (ε t + g t + Γ t / 2) =
      kTB * (g 0 + Γ 0 / 2 - kCR * t - ∫ τ in (0 : ℝ)..t, ε τ) :=
    congrArg (kTB * ·) (h.balance_integral_eq ht hε0)
  have hdε := (h t (ht Set.right_mem_uIcc)).1.deriv; linarith

/-- Initial velocity `deriv ε 0 = -kCR + kTB * g 0` when `0 ∈ s` and `ε 0 = 0`. -/
theorem IsSmallOscSolOn.deriv_eps_zero (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    (h0 : (0 : ℝ) ∈ s) (hε0 : ε 0 = 0) : deriv ε 0 = -kCR + kTB * g 0 := by
  have hd0 := (h 0 h0).1.deriv; linarith

end SmallOscAnalytic

/-- Integrated oscillation variable `α(t) = ∫_0^t ε(τ) dτ`. -/
noncomputable def alphaOfEps (ε : ℝ → ℝ) (t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, ε τ

theorem alphaOfEps_def (ε : ℝ → ℝ) (t : ℝ) : alphaOfEps ε t = ∫ τ in (0 : ℝ)..t, ε τ := rfl

@[simp, grind =]
theorem alphaOfEps_zero (ε : ℝ → ℝ) : alphaOfEps ε 0 = 0 := by simp [alphaOfEps_def]

section AlphaOfEpsProps
variable {kTB kCR : ℝ} {s : Set ℝ} {ε g Γ : ℝ → ℝ}

/-- Along a small-oscillation solution, `alphaOfEps ε` has derivative `ε t` at every `t` with
`s ∈ 𝓝 t` and `uIcc 0 t ⊆ s`. -/
theorem IsSmallOscSolOn.hasDerivAt_alphaOfEps (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    {t : ℝ} (hs : s ∈ 𝓝 t) (ht : Set.uIcc 0 t ⊆ s) : HasDerivAt (alphaOfEps ε) (ε t) t :=
  hasDerivAt_integral_of_continuousOn_nhds
    (fun τ hτ ↦ (h τ hτ).1.continuousAt.continuousWithinAt) ht hs

/-- On an open convex set `s` containing `0`, `deriv (alphaOfEps ε)` equals `ε` on `s` and has
derivative `deriv ε t` at every `t ∈ s`. -/
theorem IsSmallOscSolOn.hasDerivAt_deriv_alphaOfEps (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (deriv (alphaOfEps ε)) (deriv ε t) t := by
  have hev : deriv (alphaOfEps ε) =ᶠ[𝓝 t] ε :=
    Filter.eventually_of_mem (hs_open.mem_nhds ht) fun τ hτ ↦
      (h.hasDerivAt_alphaOfEps (hs_open.mem_nhds hτ) (hs_conv.ordConnected.uIcc_subset h0 hτ)).deriv
  have hdε : HasDerivAt ε (deriv ε t) t := by have hεt := (h t ht).1; rwa [← hεt.deriv] at hεt
  exact hdε.congr_of_eventuallyEq hev

/-- Initial first derivative `deriv (alphaOfEps ε) 0 = 0` when `s ∈ 𝓝 0` and `ε 0 = 0`. -/
theorem IsSmallOscSolOn.deriv_alphaOfEps_zero (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    (hs : s ∈ 𝓝 0) (hε0 : ε 0 = 0) : deriv (alphaOfEps ε) 0 = 0 := by
  have hsub : Set.uIcc (0 : ℝ) 0 ⊆ s := fun τ hτ ↦ by
    have : τ = 0 := by simpa using hτ
    simpa [this] using mem_of_mem_nhds hs
  rw [(h.hasDerivAt_alphaOfEps hs hsub).deriv, hε0]

/-- Initial second derivative `iteratedDeriv 2 (alphaOfEps ε) 0 = -kCR + kTB * g 0` on an open
convex set `s` containing `0` when `ε 0 = 0`. -/
theorem IsSmallOscSolOn.iteratedDeriv_two_alphaOfEps_zero (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) (hε0 : ε 0 = 0) :
    iteratedDeriv 2 (alphaOfEps ε) 0 = -kCR + kTB * g 0 := by
  rw [show iteratedDeriv 2 (alphaOfEps ε) 0 = deriv (deriv (alphaOfEps ε)) 0 by
    simp [iteratedDeriv_succ],
    (h.hasDerivAt_deriv_alphaOfEps hs_open hs_conv h0 h0).deriv, h.deriv_eps_zero h0 hε0]

end AlphaOfEpsProps

section IntegroDiff
variable (kTB kCR g₀ Γ₀ : ℝ) (s : Set ℝ) (α : ℝ → ℝ)

/-- A `C^2` function `α` solves the exact second-order integro-differential equation for the
integrated oscillation variable on `s`. -/
def IsContributorIntegroDiffSolOn : Prop :=
  ContDiffOn ℝ 2 α s ∧ ∀ t ∈ s,
    iteratedDeriv 2 α t + (kTB * Γ₀ / 2) *
      Real.exp ((deriv α t ^ 2 + 2 * (kCR * α t + ∫ τ in (0 : ℝ)..t, deriv α τ ^ 2)) / kTB) +
      (kTB + 1) * deriv α t + kTB * α t = kTB * (g₀ + Γ₀ / 2 - kCR * t) - kCR

theorem isContributorIntegroDiffSolOn_def : IsContributorIntegroDiffSolOn kTB kCR g₀ Γ₀ s α ↔
    ContDiffOn ℝ 2 α s ∧ ∀ t ∈ s,
      iteratedDeriv 2 α t + (kTB * Γ₀ / 2) *
        Real.exp ((deriv α t ^ 2 + 2 * (kCR * α t + ∫ τ in (0 : ℝ)..t, deriv α τ ^ 2)) / kTB) +
        (kTB + 1) * deriv α t + kTB * α t = kTB * (g₀ + Γ₀ / 2 - kCR * t) - kCR := Iff.rfl

@[simp, grind =]
theorem isContributorIntegroDiffSolOn_iff : IsContributorIntegroDiffSolOn kTB kCR g₀ Γ₀ s α ↔
    ContDiffOn ℝ 2 α s ∧ ∀ t ∈ s,
      iteratedDeriv 2 α t + (kTB * Γ₀ / 2) *
        Real.exp ((deriv α t ^ 2 + 2 * (kCR * α t + ∫ τ in (0 : ℝ)..t, deriv α τ ^ 2)) / kTB) +
        (kTB + 1) * deriv α t + kTB * α t = kTB * (g₀ + Γ₀ / 2 - kCR * t) - kCR := Iff.rfl

/-- A `C^2` function `α` solves the exact contributor integro-differential equation on `ℝ`. -/
def IsContributorIntegroDiffSol : Prop := IsContributorIntegroDiffSolOn kTB kCR g₀ Γ₀ Set.univ α

theorem isContributorIntegroDiffSol_def : IsContributorIntegroDiffSol kTB kCR g₀ Γ₀ α ↔
    IsContributorIntegroDiffSolOn kTB kCR g₀ Γ₀ Set.univ α := Iff.rfl

@[simp, grind =]
theorem isContributorIntegroDiffSol_iff : IsContributorIntegroDiffSol kTB kCR g₀ Γ₀ α ↔
    ContDiffOn ℝ 2 α Set.univ ∧ ∀ t,
      iteratedDeriv 2 α t + (kTB * Γ₀ / 2) *
        Real.exp ((deriv α t ^ 2 + 2 * (kCR * α t + ∫ τ in (0 : ℝ)..t, deriv α τ ^ 2)) / kTB) +
        (kTB + 1) * deriv α t + kTB * α t = kTB * (g₀ + Γ₀ / 2 - kCR * t) - kCR := by
  simp [isContributorIntegroDiffSol_def, isContributorIntegroDiffSolOn_def]

end IntegroDiff

/-- Forward reduction: for any small-oscillation solution `(ε, g, Γ)` on an open convex set `s`
containing `0` with `ε 0 = 0` and `kTB ≠ 0`, `α = alphaOfEps ε` is `C^2` on `s` and solves the
exact integro-differential equation with `g₀ = g 0` and `Γ₀ = Γ 0`. -/
theorem IsSmallOscSolOn.isContributorIntegroDiffSolOn_alphaOfEps {kTB kCR : ℝ} (hkTB : kTB ≠ 0)
    {s : Set ℝ} {ε g Γ : ℝ → ℝ} (h : IsSmallOscSolOn kTB kCR s ε g Γ)
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) (hε0 : ε 0 = 0) :
    IsContributorIntegroDiffSolOn kTB kCR (g 0) (Γ 0) s (alphaOfEps ε) := by
  have hcont_ε : ContinuousOn ε s := fun τ hτ ↦ (h τ hτ).1.continuousAt.continuousWithinAt
  have hcont_g : ContinuousOn g s := fun τ hτ ↦ (h τ hτ).2.1.continuousAt.continuousWithinAt
  have hc2 : ContDiffOn ℝ 2 (alphaOfEps ε) s := contDiffOn_two_of_hasDerivAt_open hs_open
    (fun t ht ↦ h.hasDerivAt_alphaOfEps (hs_open.mem_nhds ht)
      (hs_conv.ordConnected.uIcc_subset h0 ht))
    (fun t ht ↦ (h t ht).1) ((continuousOn_const.sub hcont_ε).add (continuousOn_const.mul hcont_g))
  refine ⟨hc2, fun t ht ↦ ?_⟩
  have hsub : Set.uIcc 0 t ⊆ s := hs_conv.ordConnected.uIcc_subset h0 ht
  have hd1 : ∀ τ ∈ Set.uIcc 0 t, deriv (alphaOfEps ε) τ = ε τ := fun τ hτ ↦
    (h.hasDerivAt_alphaOfEps (hs_open.mem_nhds (hsub hτ))
      (hs_conv.ordConnected.uIcc_subset h0 (hsub hτ))).deriv
  have hd2 : iteratedDeriv 2 (alphaOfEps ε) t = deriv ε t := by
    rw [show iteratedDeriv 2 (alphaOfEps ε) t = deriv (deriv (alphaOfEps ε)) t by
      simp [iteratedDeriv_succ], (h.hasDerivAt_deriv_alphaOfEps hs_open hs_conv h0 ht).deriv]
  have hint_sq : ∫ τ in (0 : ℝ)..t, deriv (alphaOfEps ε) τ ^ 2 = ∫ τ in (0 : ℝ)..t, ε τ ^ 2 :=
    intervalIntegral.integral_congr fun τ hτ ↦ by rw [hd1 τ hτ]
  have hint1 : IntervalIntegrable (fun τ ↦ kCR * ε τ) volume 0 t :=
    (hcont_ε.mono hsub).intervalIntegrable.const_mul kCR
  have hint2 : IntervalIntegrable (fun τ ↦ ε τ ^ 2) volume 0 t :=
    ((hcont_ε.mono hsub).pow 2).intervalIntegrable
  have hlin : ∫ τ in (0 : ℝ)..t, (kCR * ε τ + ε τ ^ 2) =
      kCR * alphaOfEps ε t + ∫ τ in (0 : ℝ)..t, ε τ ^ 2 := by
    rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, alphaOfEps_def]
  have hfi := h.first_integrated_eps hsub hε0
  rw [h.Gamma_eq_closed_form hkTB hsub hε0] at hfi
  rw [hd2, hd1 t Set.right_mem_uIcc, hint_sq, ← hlin, alphaOfEps_def]; linarith

/-- Neutral population reconstructed from a solution `α` of the integro-differential equation. -/
noncomputable def gammaOfAlpha (kTB kCR Γ₀ : ℝ) (α : ℝ → ℝ) (t : ℝ) : ℝ :=
  Γ₀ * Real.exp ((deriv α t ^ 2 + 2 * (kCR * α t + ∫ τ in (0 : ℝ)..t, deriv α τ ^ 2)) / kTB)

theorem gammaOfAlpha_def (kTB kCR Γ₀ : ℝ) (α : ℝ → ℝ) (t : ℝ) :
    gammaOfAlpha kTB kCR Γ₀ α t =
      Γ₀ * Real.exp ((deriv α t ^ 2 + 2 * (kCR * α t + ∫ τ in (0 : ℝ)..t, deriv α τ ^ 2)) / kTB) :=
  rfl

/-- At `t = 0`, `gammaOfAlpha` evaluates to `Γ₀` whenever `α 0 = 0` and `deriv α 0 = 0`. -/
theorem gammaOfAlpha_zero (kTB kCR Γ₀ : ℝ) {α : ℝ → ℝ} (hα0 : α 0 = 0) (hdα0 : deriv α 0 = 0) :
    gammaOfAlpha kTB kCR Γ₀ α 0 = Γ₀ := by simp [gammaOfAlpha_def, hα0, hdα0]

/-- Strict positivity of `gammaOfAlpha` whenever `Γ₀ > 0`. -/
theorem gammaOfAlpha_pos (kTB kCR : ℝ) {Γ₀ : ℝ} (hΓ0 : 0 < Γ₀) (α : ℝ → ℝ) (t : ℝ) :
    0 < gammaOfAlpha kTB kCR Γ₀ α t := by
  rw [gammaOfAlpha_def]; exact mul_pos hΓ0 (Real.exp_pos _)

/-- Supporting population reconstructed from a solution `α` of the integro-differential equation
via the integral balance relation. -/
noncomputable def gOfAlpha (kTB kCR g₀ Γ₀ : ℝ) (α : ℝ → ℝ) (t : ℝ) : ℝ :=
  g₀ + Γ₀ / 2 - kCR * t - α t - deriv α t - gammaOfAlpha kTB kCR Γ₀ α t / 2

theorem gOfAlpha_def (kTB kCR g₀ Γ₀ : ℝ) (α : ℝ → ℝ) (t : ℝ) :
    gOfAlpha kTB kCR g₀ Γ₀ α t =
      g₀ + Γ₀ / 2 - kCR * t - α t - deriv α t - gammaOfAlpha kTB kCR Γ₀ α t / 2 := rfl

/-- At `t = 0`, `gOfAlpha` evaluates to `g₀` whenever `α 0 = 0` and `deriv α 0 = 0`. -/
theorem gOfAlpha_zero (kTB kCR g₀ Γ₀ : ℝ) {α : ℝ → ℝ} (hα0 : α 0 = 0) (hdα0 : deriv α 0 = 0) :
    gOfAlpha kTB kCR g₀ Γ₀ α 0 = g₀ := by
  rw [gOfAlpha_def, gammaOfAlpha_zero kTB kCR Γ₀ hα0 hdα0, hα0, hdα0]; ring

/-- Any solution `α` of the integro-differential equation with `0 ∈ s`, `α 0 = 0`, and
`deriv α 0 = 0` automatically has initial acceleration `iteratedDeriv 2 α 0 = -kCR + kTB * g₀`. -/
theorem IsContributorIntegroDiffSolOn.iteratedDeriv_two_zero {kTB kCR g₀ Γ₀ : ℝ} {s : Set ℝ}
    {α : ℝ → ℝ} (hα : IsContributorIntegroDiffSolOn kTB kCR g₀ Γ₀ s α)
    (h0 : (0 : ℝ) ∈ s) (hα0 : α 0 = 0) (hdα0 : deriv α 0 = 0) :
    iteratedDeriv 2 α 0 = -kCR + kTB * g₀ := by
  have heq := hα.2 0 h0
  simp only [hα0, hdα0, intervalIntegral.integral_same] at heq; norm_num at heq; linarith

/-- Converse reconstruction: any `C^2` solution `α` of the integro-differential equation on an
open convex set `s` containing `0` with `kTB ≠ 0` induces a solution
`(deriv α, gOfAlpha kTB kCR g₀ Γ₀ α, gammaOfAlpha kTB kCR Γ₀ α)` of the small-oscillation
system on `s`. -/
theorem IsContributorIntegroDiffSolOn.isSmallOscSolOn_reconstruct {kTB kCR g₀ Γ₀ : ℝ}
    (hkTB : kTB ≠ 0) {s : Set ℝ} {α : ℝ → ℝ}
    (hα : IsContributorIntegroDiffSolOn kTB kCR g₀ Γ₀ s α)
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) :
    IsSmallOscSolOn kTB kCR s (deriv α)
      (gOfAlpha kTB kCR g₀ Γ₀ α) (gammaOfAlpha kTB kCR Γ₀ α) := by
  have hcont_dα : ContinuousOn (deriv α) s :=
    hα.1.continuousOn_deriv_of_isOpen hs_open (by norm_num)
  intro t ht
  obtain ⟨hdα, hd2α⟩ := hasDerivAt_of_contDiffOn_two hs_open hα.1 ht
  have heq := hα.2 t ht
  have hkg : kTB * gOfAlpha kTB kCR g₀ Γ₀ α t = iteratedDeriv 2 α t + deriv α t + kCR := by
    rw [gOfAlpha_def, gammaOfAlpha_def]; linarith
  have hε_eq : HasDerivAt (deriv α) (-kCR - deriv α t + kTB * gOfAlpha kTB kCR g₀ Γ₀ α t) t := by
    convert hd2α using 1; linarith
  have hprim : HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, deriv α u ^ 2) (deriv α t ^ 2) t :=
    hasDerivAt_integral_of_continuousOn_nhds (hcont_dα.pow 2)
      (hs_conv.ordConnected.uIcc_subset h0 ht) (hs_open.mem_nhds ht)
  have hsq : HasDerivAt (fun τ ↦ deriv α τ ^ 2) (2 * deriv α t * iteratedDeriv 2 α t) t := by
    convert hd2α.pow 2 using 1; ring
  have hE : HasDerivAt
      (fun τ ↦ (deriv α τ ^ 2 + 2 * (kCR * α τ + ∫ u in (0 : ℝ)..τ, deriv α u ^ 2)) / kTB)
      (2 * gOfAlpha kTB kCR g₀ Γ₀ α t * deriv α t) t := by
    convert (hsq.add (((hdα.const_mul kCR).add hprim).const_mul 2)).div_const kTB using 1
    have hnum : 2 * deriv α t * iteratedDeriv 2 α t + 2 * (kCR * deriv α t + deriv α t ^ 2) =
        kTB * (2 * gOfAlpha kTB kCR g₀ Γ₀ α t * deriv α t) := by
      calc 2 * deriv α t * iteratedDeriv 2 α t + 2 * (kCR * deriv α t + deriv α t ^ 2)
          = 2 * deriv α t * (iteratedDeriv 2 α t + deriv α t + kCR) := by ring
        _ = 2 * deriv α t * (kTB * gOfAlpha kTB kCR g₀ Γ₀ α t) := by rw [← hkg]
        _ = kTB * (2 * gOfAlpha kTB kCR g₀ Γ₀ α t * deriv α t) := by ring
    rw [hnum, mul_div_cancel_left₀ _ hkTB]
  have hΓ_eq : HasDerivAt (gammaOfAlpha kTB kCR Γ₀ α)
      (2 * gOfAlpha kTB kCR g₀ Γ₀ α t * gammaOfAlpha kTB kCR Γ₀ α t * deriv α t) t := by
    have hmul : HasDerivAt (gammaOfAlpha kTB kCR Γ₀ α) _ t := hE.exp.const_mul Γ₀
    convert hmul using 1; rw [gammaOfAlpha_def]; ring
  have hg_eq : HasDerivAt (gOfAlpha kTB kCR g₀ Γ₀ α)
      (-gOfAlpha kTB kCR g₀ Γ₀ α t * gammaOfAlpha kTB kCR Γ₀ α t * deriv α t -
        kTB * gOfAlpha kTB kCR g₀ Γ₀ α t) t := by
    have hkt : HasDerivAt (fun τ ↦ kCR * τ) kCR t := by simpa using (hasDerivAt_id t).const_mul kCR
    have hcomb : HasDerivAt (gOfAlpha kTB kCR g₀ Γ₀ α) _ t :=
      (((hkt.const_sub (g₀ + Γ₀ / 2)).sub hdα).sub hd2α).sub (hΓ_eq.div_const 2)
    convert hcomb using 1; linarith
  exact ⟨hε_eq, hg_eq, hΓ_eq⟩

/-- Exact bijective equivalence on an open convex set `s` containing `0` (for `kTB ≠ 0`): a curve
`ε` is the oscillation component of a small-oscillation solution with initial values `(0, g₀, Γ₀)`
if and only if `ε = deriv α` on `s` for a `C^2` solution `α` of the integro-differential equation
with `α 0 = 0` and `deriv α 0 = 0`. -/
theorem exists_isSmallOscSolOn_iff_exists_isContributorIntegroDiffSolOn {kTB kCR g₀ Γ₀ : ℝ}
    (hkTB : kTB ≠ 0) {s : Set ℝ} (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (h0 : (0 : ℝ) ∈ s) (ε : ℝ → ℝ) :
    (ε 0 = 0 ∧ ∃ g Γ, g 0 = g₀ ∧ Γ 0 = Γ₀ ∧ IsSmallOscSolOn kTB kCR s ε g Γ) ↔
      (∃ α, α 0 = 0 ∧ deriv α 0 = 0 ∧
        IsContributorIntegroDiffSolOn kTB kCR g₀ Γ₀ s α ∧ ∀ t ∈ s, deriv α t = ε t) := by
  constructor
  · rintro ⟨hε0, g, Γ, hg0, hΓ0, hsol⟩
    refine ⟨alphaOfEps ε, alphaOfEps_zero ε,
      hsol.deriv_alphaOfEps_zero (hs_open.mem_nhds h0) hε0, ?_, fun t ht ↦ ?_⟩
    · rw [← hg0, ← hΓ0]
      exact hsol.isContributorIntegroDiffSolOn_alphaOfEps hkTB hs_open hs_conv h0 hε0
    · exact (hsol.hasDerivAt_alphaOfEps (hs_open.mem_nhds ht)
        (hs_conv.ordConnected.uIcc_subset h0 ht)).deriv
  · rintro ⟨α, hα0, hdα0, hα, hαε⟩
    have hrec := hα.isSmallOscSolOn_reconstruct hkTB hs_open hs_conv h0
    refine ⟨by rw [← hαε 0 h0, hdα0], gOfAlpha kTB kCR g₀ Γ₀ α, gammaOfAlpha kTB kCR Γ₀ α,
      gOfAlpha_zero kTB kCR g₀ Γ₀ hα0 hdα0, gammaOfAlpha_zero kTB kCR Γ₀ hα0 hdα0, fun t ht ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hrec t ht
    have hev : ε =ᶠ[𝓝 t] deriv α :=
      Filter.eventually_of_mem (hs_open.mem_nhds ht) fun τ hτ ↦ (hαε τ hτ).symm
    have h1' : HasDerivAt ε (-kCR - ε t + kTB * gOfAlpha kTB kCR g₀ Γ₀ α t) t := by
      rw [← hαε t ht]; exact h1.congr_of_eventuallyEq hev
    rw [hαε t ht] at h2 h3; exact ⟨h1', h2, h3⟩

/-- Global bijective equivalence on `ℝ` between small-oscillation trajectories `ε` (with `ε 0 = 0`)
and `C^2` solutions `α` of the exact integro-differential equation (with `α 0 = deriv α 0 = 0`)
for `kTB ≠ 0`. -/
theorem exists_isSmallOscSol_iff_exists_isContributorIntegroDiffSol {kTB kCR g₀ Γ₀ : ℝ}
    (hkTB : kTB ≠ 0) (ε : ℝ → ℝ) :
    (ε 0 = 0 ∧ ∃ g Γ, g 0 = g₀ ∧ Γ 0 = Γ₀ ∧ IsSmallOscSol kTB kCR ε g Γ) ↔
      (∃ α, α 0 = 0 ∧ deriv α 0 = 0 ∧
        IsContributorIntegroDiffSol kTB kCR g₀ Γ₀ α ∧ ∀ t, deriv α t = ε t) := by
  simpa [isSmallOscSol_def, isContributorIntegroDiffSol_def] using
    exists_isSmallOscSolOn_iff_exists_isContributorIntegroDiffSolOn
      (kCR := kCR) (g₀ := g₀) (Γ₀ := Γ₀) hkTB isOpen_univ convex_univ (Set.mem_univ 0) ε

/-! ### Section 6: Forced autonomous approximation and linearised second-order ODE -/

section Approximations
variable (kTB kCR g₀ Γ₀ : ℝ) (s : Set ℝ) (α : ℝ → ℝ)

/-- A `C^2` function `α` solves the forced autonomous ODE approximation on `s` obtained by
dropping the integral term `∫_0^t (deriv α)^2` in the exponential of the exact integro-differential
equation. -/
def IsForcedAutonomousSolOn : Prop :=
  ContDiffOn ℝ 2 α s ∧ ∀ t ∈ s,
    iteratedDeriv 2 α t + (kTB + 1) * deriv α t + kTB * α t +
      (kTB * Γ₀ / 2) * Real.exp ((deriv α t ^ 2 + 2 * kCR * α t) / kTB) =
      kTB * (g₀ + Γ₀ / 2 - kCR * t) - kCR

theorem isForcedAutonomousSolOn_def : IsForcedAutonomousSolOn kTB kCR g₀ Γ₀ s α ↔
    ContDiffOn ℝ 2 α s ∧ ∀ t ∈ s,
      iteratedDeriv 2 α t + (kTB + 1) * deriv α t + kTB * α t +
        (kTB * Γ₀ / 2) * Real.exp ((deriv α t ^ 2 + 2 * kCR * α t) / kTB) =
        kTB * (g₀ + Γ₀ / 2 - kCR * t) - kCR := Iff.rfl

@[simp, grind =]
theorem isForcedAutonomousSolOn_iff : IsForcedAutonomousSolOn kTB kCR g₀ Γ₀ s α ↔
    ContDiffOn ℝ 2 α s ∧ ∀ t ∈ s,
      iteratedDeriv 2 α t + (kTB + 1) * deriv α t + kTB * α t +
        (kTB * Γ₀ / 2) * Real.exp ((deriv α t ^ 2 + 2 * kCR * α t) / kTB) =
        kTB * (g₀ + Γ₀ / 2 - kCR * t) - kCR := Iff.rfl

/-- A `C^2` function `α` solves the forced autonomous ODE approximation on all of `ℝ`. -/
def IsForcedAutonomousSol : Prop := IsForcedAutonomousSolOn kTB kCR g₀ Γ₀ Set.univ α

theorem isForcedAutonomousSol_def : IsForcedAutonomousSol kTB kCR g₀ Γ₀ α ↔
    IsForcedAutonomousSolOn kTB kCR g₀ Γ₀ Set.univ α := Iff.rfl

@[simp, grind =]
theorem isForcedAutonomousSol_iff : IsForcedAutonomousSol kTB kCR g₀ Γ₀ α ↔
    ContDiffOn ℝ 2 α Set.univ ∧ ∀ t,
      iteratedDeriv 2 α t + (kTB + 1) * deriv α t + kTB * α t +
        (kTB * Γ₀ / 2) * Real.exp ((deriv α t ^ 2 + 2 * kCR * α t) / kTB) =
        kTB * (g₀ + Γ₀ / 2 - kCR * t) - kCR := by
  simp [isForcedAutonomousSol_def, isForcedAutonomousSolOn_def]

/-- Linear forcing term `t ↦ kTB * (g₀ - kCR * t) - kCR` of the linearised second-order equation
for the integrated deviation variable `α`. -/
def linearForcing (kTB kCR g₀ t : ℝ) : ℝ := kTB * (g₀ - kCR * t) - kCR

theorem linearForcing_def (kTB kCR g₀ : ℝ) :
    linearForcing kTB kCR g₀ = fun t ↦ kTB * (g₀ - kCR * t) - kCR := rfl

@[simp, grind =]
theorem linearForcing_apply (kTB kCR g₀ t : ℝ) :
    linearForcing kTB kCR g₀ t = kTB * (g₀ - kCR * t) - kCR := rfl

/-- `C²` solution predicate on `s ⊆ ℝ` for the linearised forced damped second-order ODE
`α''(t) + (kTB + 1) * α'(t) + (kTB + kCR * Γ₀) * α(t) = kTB * (g₀ - kCR * t) - kCR`. -/
def IsLinearisedAlphaSolOn : Prop :=
  ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) (fun _ ↦ kTB + 1) (fun _ ↦ kTB + kCR * Γ₀)
    (linearForcing kTB kCR g₀) s α

theorem isLinearisedAlphaSolOn_def :
    IsLinearisedAlphaSolOn kTB kCR g₀ Γ₀ s α =
      ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) (fun _ ↦ kTB + 1) (fun _ ↦ kTB + kCR * Γ₀)
        (linearForcing kTB kCR g₀) s α := rfl

@[simp, grind =]
theorem isLinearisedAlphaSolOn_iff : IsLinearisedAlphaSolOn kTB kCR g₀ Γ₀ s α ↔
    (∀ t ∈ s, ContDiffAt ℝ 2 α t) ∧ ∀ t ∈ s,
      iteratedDeriv 2 α t + (kTB + 1) * deriv α t + (kTB + kCR * Γ₀) * α t =
        kTB * (g₀ - kCR * t) - kCR := by
  rw [isLinearisedAlphaSolOn_def, ODE.isSecondOrderLinearSolOn_iff]
  simp only [ODE.secondOrderLinearOp_apply, one_mul, linearForcing_apply]

/-- Global `C²` solution predicate on `ℝ` for the linearised forced damped second-order ODE
`α''(t) + (kTB + 1) * α'(t) + (kTB + kCR * Γ₀) * α(t) = kTB * (g₀ - kCR * t) - kCR`. -/
def IsLinearisedAlphaSol : Prop :=
  ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ kTB + 1) (fun _ ↦ kTB + kCR * Γ₀)
    (linearForcing kTB kCR g₀) α

theorem isLinearisedAlphaSol_def :
    IsLinearisedAlphaSol kTB kCR g₀ Γ₀ α =
      ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ kTB + 1) (fun _ ↦ kTB + kCR * Γ₀)
        (linearForcing kTB kCR g₀) α := rfl

@[simp, grind =]
theorem isLinearisedAlphaSol_iff : IsLinearisedAlphaSol kTB kCR g₀ Γ₀ α ↔
    ContDiff ℝ 2 α ∧ ∀ t : ℝ,
      iteratedDeriv 2 α t + (kTB + 1) * deriv α t + (kTB + kCR * Γ₀) * α t =
        kTB * (g₀ - kCR * t) - kCR := by
  rw [isLinearisedAlphaSol_def, ODE.isSecondOrderLinearSol_iff]
  simp only [ODE.secondOrderLinearOp_apply, one_mul, linearForcing_apply]

end Approximations

/-- Restrict a global solution of the linearised contributor ODE to any subset `s ⊆ ℝ`. -/
theorem IsLinearisedAlphaSol.on {kTB kCR g₀ Γ₀ : ℝ} {α : ℝ → ℝ}
    (hα : IsLinearisedAlphaSol kTB kCR g₀ Γ₀ α) (s : Set ℝ) :
    IsLinearisedAlphaSolOn kTB kCR g₀ Γ₀ s α := by
  rw [isLinearisedAlphaSol_def] at hα
  rw [isLinearisedAlphaSolOn_def]
  exact hα.on s

/-- Exact algebraic cancellation when replacing the exponential in the forced autonomous equation
by its first-order linearisation `1 + (2 * kCR / kTB) * a₀` (for `kTB ≠ 0`): the constant term
`kTB * Γ₀ / 2` cancels identically from both sides, yielding the linearised contributor ODE. -/
theorem linearised_exp_cancellation_iff {kTB : ℝ} (hkTB : kTB ≠ 0) (kCR g₀ Γ₀ t a₀ a₁ a₂ : ℝ) :
    a₂ + (kTB + 1) * a₁ + kTB * a₀ + (kTB * Γ₀ / 2) * (1 + (2 * kCR / kTB) * a₀) =
        kTB * (g₀ + Γ₀ / 2 - kCR * t) - kCR ↔
      a₂ + (kTB + 1) * a₁ + (kTB + kCR * Γ₀) * a₀ = linearForcing kTB kCR g₀ t := by
  rw [linearForcing_apply]
  have hlhs : a₂ + (kTB + 1) * a₁ + kTB * a₀ + (kTB * Γ₀ / 2) * (1 + (2 * kCR / kTB) * a₀) =
      a₂ + (kTB + 1) * a₁ + (kTB + kCR * Γ₀) * a₀ + kTB * Γ₀ / 2 := by field_simp [hkTB]; ring
  have hrhs :
      kTB * (g₀ + Γ₀ / 2 - kCR * t) - kCR = kTB * (g₀ - kCR * t) - kCR + kTB * Γ₀ / 2 := by ring
  rw [hlhs, hrhs]; exact add_left_inj (kTB * Γ₀ / 2)

/-- Exact residual between the integro-differential equation and the forced autonomous ODE
approximation along any solution `α` of the exact integro-differential equation. -/
theorem IsContributorIntegroDiffSolOn.forcedAutonomous_residual {kTB kCR g₀ Γ₀ : ℝ}
    {s : Set ℝ} {α : ℝ → ℝ} (hα : IsContributorIntegroDiffSolOn kTB kCR g₀ Γ₀ s α)
    {t : ℝ} (ht : t ∈ s) :
    (iteratedDeriv 2 α t + (kTB + 1) * deriv α t + kTB * α t +
        (kTB * Γ₀ / 2) * Real.exp ((deriv α t ^ 2 + 2 * kCR * α t) / kTB)) -
      (kTB * (g₀ + Γ₀ / 2 - kCR * t) - kCR) =
      -(kTB * Γ₀ / 2) * Real.exp ((deriv α t ^ 2 + 2 * kCR * α t) / kTB) *
        (Real.exp ((2 * ∫ τ in (0 : ℝ)..t, deriv α τ ^ 2) / kTB) - 1) := by
  have heq := hα.2 t ht
  have hexp :
      Real.exp ((deriv α t ^ 2 + 2 * (kCR * α t + ∫ τ in (0 : ℝ)..t, deriv α τ ^ 2)) / kTB) =
        Real.exp ((deriv α t ^ 2 + 2 * kCR * α t) / kTB) *
          Real.exp ((2 * ∫ τ in (0 : ℝ)..t, deriv α τ ^ 2) / kTB) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp] at heq; linarith

/-- Exact residual between the forced autonomous ODE and the linearised contributor ODE along any
solution `α` of the forced autonomous equation (for `kTB ≠ 0`). -/
theorem IsForcedAutonomousSolOn.linearised_residual {kTB kCR g₀ Γ₀ : ℝ} (hkTB : kTB ≠ 0)
    {s : Set ℝ} {α : ℝ → ℝ} (hα : IsForcedAutonomousSolOn kTB kCR g₀ Γ₀ s α)
    {t : ℝ} (ht : t ∈ s) :
    (iteratedDeriv 2 α t + (kTB + 1) * deriv α t + (kTB + kCR * Γ₀) * α t) -
      linearForcing kTB kCR g₀ t =
      -(kTB * Γ₀ / 2) *
        (Real.exp ((deriv α t ^ 2 + 2 * kCR * α t) / kTB) - (1 + (2 * kCR / kTB) * α t)) := by
  rw [linearForcing_apply]
  have heq := hα.2 t ht
  have hcancel : (kTB * Γ₀ / 2) * (1 + (2 * kCR / kTB) * α t) =
      kTB * Γ₀ / 2 + kCR * Γ₀ * α t := by field_simp [hkTB]
  linarith

/-! ### Section 7: Global and local non-vacuity and existence witnesses -/

/-- Explicit global nontrivial solution of the small-oscillation system on all of `ℝ` with zero
active support `g ≡ 0`, constant neutral population `Γ ≡ Γ₀`, and
`ε(t) = -kCR * (1 - exp(-t))` (satisfying `ε 0 = 0`). -/
theorem zeroSupport_isSmallOscSol (kTB kCR Γ₀ : ℝ) :
    IsSmallOscSol kTB kCR (fun t ↦ -kCR * (1 - Real.exp (-t))) (fun _ ↦ 0) (fun _ ↦ Γ₀) := by
  intro t _
  refine ⟨?_, by simpa using hasDerivAt_const t (0 : ℝ), by simpa using hasDerivAt_const t Γ₀⟩
  have hsub : HasDerivAt (fun τ ↦ 1 - Real.exp (-τ)) (-(Real.exp (-t) * (-1))) t :=
    (hasDerivAt_neg t).exp.const_sub 1
  convert hsub.const_mul (-kCR) using 1; ring

/-- Explicit global solution `α(t) = -kCR * (t + exp(-t) - 1)` of the exact contributor
integro-differential equation on all of `ℝ` for `g₀ = 0` and any `kTB ≠ 0`, `kCR`, `Γ₀`. -/
theorem zeroSupport_isContributorIntegroDiffSol {kTB : ℝ} (hkTB : kTB ≠ 0) (kCR Γ₀ : ℝ) :
    IsContributorIntegroDiffSol kTB kCR 0 Γ₀ (fun t ↦ -kCR * (t + Real.exp (-t) - 1)) := by
  let ε : ℝ → ℝ := fun t ↦ -kCR * (1 - Real.exp (-t))
  let α : ℝ → ℝ := fun t ↦ -kCR * (t + Real.exp (-t) - 1)
  have hsol := zeroSupport_isSmallOscSol kTB kCR Γ₀
  have hα_deriv : ∀ t, HasDerivAt α (ε t) t := fun t ↦ by
    have hmul : HasDerivAt α (-kCR * (1 + Real.exp (-t) * (-1))) t :=
      (((hasDerivAt_id t).add (hasDerivAt_neg t).exp).sub_const 1).const_mul (-kCR)
    have hval : -kCR * (1 + Real.exp (-t) * (-1)) = ε t := by simp only [ε]; ring
    rwa [hval] at hmul
  have hα_eq : alphaOfEps ε = α := by
    funext t
    have hcont : ContinuousOn ε (Set.uIcc 0 t) :=
      fun τ _ ↦ (hsol τ (Set.mem_univ τ)).1.continuousAt.continuousWithinAt
    rw [alphaOfEps_def, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hα_deriv τ) hcont.intervalIntegrable]; simp [α]
  have hres := hsol.isContributorIntegroDiffSolOn_alphaOfEps hkTB isOpen_univ convex_univ
    (Set.mem_univ 0) (by simp)
  rw [hα_eq] at hres; exact hres

/-- Local existence of solutions to the symmetric reduced contributor ODE system for arbitrary
parameters and initial values via Picard–Lindelöf. -/
theorem exists_local_isSymmContributorSolOn (kTB kCR B₀ g₀ Γ₀ : ℝ) :
    ∃ δ > 0, ∃ B g Γ, B 0 = B₀ ∧ g 0 = g₀ ∧ Γ 0 = Γ₀ ∧
      IsSymmContributorSolOn kTB kCR (Set.Ioo (-δ) δ) B g Γ := by
  let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x ↦
    (-x.1 + kTB * x.2.1, x.2.1 * x.2.2 * x.1 * (1 - x.1 / kCR) - kTB * x.2.1,
      -2 * x.2.1 * x.2.2 * x.1 * (1 - x.1 / kCR))
  obtain ⟨δ, hδ, φ, hφ0, hφ⟩ := exists_local_ode3 (by fun_prop : ContDiff ℝ 1 f) (B₀, g₀, Γ₀)
  exact ⟨δ, hδ, (fun t ↦ (φ t).1), (fun t ↦ (φ t).2.1), (fun t ↦ (φ t).2.2),
    congrArg Prod.fst hφ0, congrArg (fun x ↦ x.2.1) hφ0, congrArg (fun x ↦ x.2.2) hφ0, hφ⟩

/-- Local existence of solutions to the small-oscillation ODE system for arbitrary parameters and
initial values via Picard–Lindelöf. -/
theorem exists_local_isSmallOscSolOn (kTB kCR ε₀ g₀ Γ₀ : ℝ) :
    ∃ δ > 0, ∃ ε g Γ, ε 0 = ε₀ ∧ g 0 = g₀ ∧ Γ 0 = Γ₀ ∧
      IsSmallOscSolOn kTB kCR (Set.Ioo (-δ) δ) ε g Γ := by
  let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x ↦
    (-kCR - x.1 + kTB * x.2.1, -x.2.1 * x.2.2 * x.1 - kTB * x.2.1, 2 * x.2.1 * x.2.2 * x.1)
  obtain ⟨δ, hδ, φ, hφ0, hφ⟩ := exists_local_ode3 (by fun_prop : ContDiff ℝ 1 f) (ε₀, g₀, Γ₀)
  exact ⟨δ, hδ, (fun t ↦ (φ t).1), (fun t ↦ (φ t).2.1), (fun t ↦ (φ t).2.2),
    congrArg Prod.fst hφ0, congrArg (fun x ↦ x.2.1) hφ0, congrArg (fun x ↦ x.2.2) hφ0, hφ⟩

/-- Local existence of `C^2` solutions to the exact contributor integro-differential equation for
arbitrary `kTB ≠ 0`, `kCR`, `g₀`, `Γ₀` with initial data `α 0 = 0`, `deriv α 0 = 0`, and
`iteratedDeriv 2 α 0 = -kCR + kTB * g₀`. -/
theorem exists_local_isContributorIntegroDiffSolOn {kTB : ℝ} (hkTB : kTB ≠ 0) (kCR g₀ Γ₀ : ℝ) :
    ∃ δ > 0, ∃ α, α 0 = 0 ∧ deriv α 0 = 0 ∧ iteratedDeriv 2 α 0 = -kCR + kTB * g₀ ∧
      IsContributorIntegroDiffSolOn kTB kCR g₀ Γ₀ (Set.Ioo (-δ) δ) α := by
  obtain ⟨δ, hδ, ε, g, Γ, hε0, hg0, hΓ0, hsol⟩ := exists_local_isSmallOscSolOn kTB kCR 0 g₀ Γ₀
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hα := hsol.isContributorIntegroDiffSolOn_alphaOfEps hkTB isOpen_Ioo (convex_Ioo _ _) h0 hε0
  rw [hg0, hΓ0] at hα
  have hacc := hsol.iteratedDeriv_two_alphaOfEps_zero isOpen_Ioo (convex_Ioo _ _) h0 hε0
  exact ⟨δ, hδ, alphaOfEps ε, alphaOfEps_zero ε,
    hsol.deriv_alphaOfEps_zero (isOpen_Ioo.mem_nhds h0) hε0, by rwa [hg0] at hacc, hα⟩

/-- Local existence of `C^2` solutions to the forced autonomous ODE approximation for arbitrary
parameters and initial values `(α₀, α₁)` via Picard–Lindelöf on the augmented autonomous
system `(τ, α, v)`. -/
theorem exists_local_isForcedAutonomousSolOn (kTB kCR g₀ Γ₀ α₀ α₁ : ℝ) :
    ∃ δ > 0, ∃ α, α 0 = α₀ ∧ deriv α 0 = α₁ ∧
      IsForcedAutonomousSolOn kTB kCR g₀ Γ₀ (Set.Ioo (-δ) δ) α := by
  let F : ℝ × ℝ × ℝ → ℝ := fun x ↦
    kTB * (g₀ + Γ₀ / 2 - kCR * x.1) - kCR - (kTB + 1) * x.2.2 - kTB * x.2.1 -
      (kTB * Γ₀ / 2) * Real.exp ((x.2.2 ^ 2 + 2 * kCR * x.2.1) / kTB)
  let vf : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x ↦ (1, x.2.2, F x)
  obtain ⟨δ, hδ, φ, hφ0, hφ⟩ := exists_local_ode3 (by fun_prop : ContDiff ℝ 1 vf) (0, α₀, α₁)
  let τf : ℝ → ℝ := fun t ↦ (φ t).1; let α : ℝ → ℝ := fun t ↦ (φ t).2.1
  let v : ℝ → ℝ := fun t ↦ (φ t).2.2
  have hτ0 : τf 0 = 0 := congrArg Prod.fst hφ0
  have hα0 : α 0 = α₀ := congrArg (fun x ↦ x.2.1) hφ0
  have hv0 : v 0 = α₁ := congrArg (fun x ↦ x.2.2) hφ0
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hτ_id : ∀ t ∈ Set.Ioo (-δ) δ, τf t = t := fun t ht ↦ by
    have hsub := (convex_Ioo (-δ) δ).ordConnected.uIcc_subset h0 ht
    have hdiff : ∀ x ∈ Set.uIcc 0 t, HasDerivAt (fun u ↦ τf u - u) 0 x := fun x hx ↦ by
      have hsub' : HasDerivAt (fun u ↦ τf u - u) (1 - 1) x :=
        (hφ x (hsub hx)).1.sub (hasDerivAt_id x)
      rwa [sub_self] at hsub'
    have heq := eq_of_continuousOn_uIcc_hasDerivAt_zero
      (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hdiff x (Set.Ioo_subset_Icc_self hx))
    linarith [hτ0]
  have hcont_φ : ContinuousOn φ (Set.Ioo (-δ) δ) := fun t ht ↦
    (hφ t ht).1.continuousAt.continuousWithinAt.prodMk
      ((hφ t ht).2.1.continuousAt.continuousWithinAt.prodMk
        (hφ t ht).2.2.continuousAt.continuousWithinAt)
  have hc2 : ContDiffOn ℝ 2 α (Set.Ioo (-δ) δ) := contDiffOn_two_of_hasDerivAt_open isOpen_Ioo
    (fun t ht ↦ (hφ t ht).2.1) (fun t ht ↦ (hφ t ht).2.2)
    ((by fun_prop : Continuous F).comp_continuousOn hcont_φ)
  have hdα0 : deriv α 0 = α₁ := ((hφ 0 h0).2.1.deriv : deriv α 0 = v 0).trans hv0
  refine ⟨δ, hδ, α, hα0, hdα0, hc2, fun t ht ↦ ?_⟩
  have hd1 : deriv α t = v t := (hφ t ht).2.1.deriv
  have hev : deriv α =ᶠ[𝓝 t] v :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu ↦ (hφ u hu).2.1.deriv
  have hd2 : iteratedDeriv 2 α t = F (φ t) := by
    rw [show iteratedDeriv 2 α t = deriv (deriv α) t by simp [iteratedDeriv_succ],
      ((hφ t ht).2.2.congr_of_eventuallyEq hev).deriv]
  have hτt : (φ t).1 = t := hτ_id t ht
  rw [hd2, hd1]; simp only [F, hτt, α, v]; ring

/-- Concrete non-vacuity benchmark at `kTB = 1`, `kCR = 1`, `g₀ = 3`, `Γ₀ = 20`, `ε₀ = 0`:
there exists a local solution `(ε, g, Γ)` of the small-oscillation system together with its
equivalent `C^2` integro-differential solution `α` on `(-δ, δ)` with strictly positive `Γ`,
`deriv α = ε`, initial acceleration `iteratedDeriv 2 α 0 = 2`, and natural timescale
`oscTimescale 1 3 20 = 13`. -/
theorem exists_local_contributor_benchmark :
    ∃ δ > 0, ∃ ε g Γ α, ε 0 = 0 ∧ g 0 = 3 ∧ Γ 0 = 20 ∧ α 0 = 0 ∧ deriv α 0 = 0 ∧
      iteratedDeriv 2 α 0 = 2 ∧ oscTimescale 1 3 20 = 13 ∧
      IsSmallOscSolOn 1 1 (Set.Ioo (-δ) δ) ε g Γ ∧
      IsContributorIntegroDiffSolOn 1 1 3 20 (Set.Ioo (-δ) δ) α ∧
      ∀ t ∈ Set.Ioo (-δ) δ, 0 < Γ t ∧ deriv α t = ε t := by
  obtain ⟨δ, hδ, ε, g, Γ, hε0, hg0, hΓ0, hsol⟩ := exists_local_isSmallOscSolOn 1 1 0 3 20
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hα := hsol.isContributorIntegroDiffSolOn_alphaOfEps one_ne_zero isOpen_Ioo
    (convex_Ioo _ _) h0 hε0
  rw [hg0, hΓ0] at hα
  have hacc := hsol.iteratedDeriv_two_alphaOfEps_zero isOpen_Ioo (convex_Ioo _ _) h0 hε0
  rw [hg0] at hacc
  refine ⟨δ, hδ, ε, g, Γ, alphaOfEps ε, hε0, hg0, hΓ0, alphaOfEps_zero ε,
    hsol.deriv_alphaOfEps_zero (isOpen_Ioo.mem_nhds h0) hε0, by linarith,
    by norm_num [oscTimescale_def], hsol, hα, fun t ht ↦ ?_⟩
  have hsub := (convex_Ioo (-δ) δ).ordConnected.uIcc_subset h0 ht
  exact ⟨hsol.Gamma_pos hsub (by linarith),
    (hsol.hasDerivAt_alphaOfEps (isOpen_Ioo.mem_nhds ht) hsub).deriv⟩

/-- Concrete non-vacuity witness for the symmetric reduced contributor ODE system at `kTB = 1`,
`kCR = 1`, and initial data `(B₀, g₀, Γ₀) = (1, 3, 20)`. -/
theorem exists_local_symmContributor_fig_witness :
    ∃ δ > 0, ∃ B g Γ, B 0 = 1 ∧ g 0 = 3 ∧ Γ 0 = 20 ∧
      IsSymmContributorSolOn 1 1 (Set.Ioo (-δ) δ) B g Γ :=
  exists_local_isSymmContributorSolOn 1 1 1 3 20

end Papers.arxiv_2208_14823
