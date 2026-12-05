module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lingyue Shen, Ping Lin, Zhiliang Xu, Shixin Xu, "Thermodynamically Consistent Diffuse Interface
Model for Cell Adhesion and Aggregation", arXiv:2205.07190, https://arxiv.org/abs/2205.07190v1.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2205_07190.DiscreteLemmas

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Continuous Dimensionless Energy Dissipation Law (Theorem 2.1)

Formalizes Section 2.2 of `arXiv:2205.07190` (lines 510–613) under standard Lean axioms:
* Dimensionless energies (`kineticEnergy`, `cellEnergy`, `wallEnergy`, `continuousTotalEnergy`),
  `boundaryChemicalPotential`, `continuousDissipation`, and `IsContinuousPhaseFieldFlow`.
* Balance identities `hasDerivAt_kineticEnergy` (`\eqref{kin_nd}`),
  `cahnHilliard_chemical_pairing` (`\eqref{phit1}`), `hasDerivAt_cellAndWallEnergy` (`\eqref{mut}`),
  and `inextensibility_multiplier_pairing` (`\eqref{lamda}`).
* Theorem 2.1 (`\label{thm:edp}`, `\eqref{energye3}`): `hasDerivAt_continuousTotalEnergy`,
  `continuousDissipation_nonneg`, `hasDerivAt_continuousTotalEnergy_nonpos`.
* Joint non-vacuity witness `isContinuousPhaseFieldFlow_quiescent_witness` on $B(0, 1) \subset
  \mathbb{R}^2$ and sign-discrepancy counterexample `continuousCahnHilliard_sign_counterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff InnerProductSpace Matrix Topology

namespace Papers.arxiv_2205_07190

/-! ### Dimensionless Continuous Energies, Dissipation, and PDE System -/

section Definitions

variable {d N : ℕ}

/-- Dimensionless kinetic energy $\frac{1}{2}\int_\Omega \|\mathbf{u}\|^2\,d\mathbf{x}$. -/
@[expose] def kineticEnergy (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Ω, ‖u x‖ ^ 2
theorem kineticEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    kineticEnergy Ω u = (1 / 2 : ℝ) * ∫ x in Ω, ‖u x‖ ^ 2 := rfl

/-- Dimensionless cellular bending, inextensibility, and cell–cell interaction energy. -/
@[expose] def cellEnergy (Ω : Set (EuclideanSpace ℝ (Fin d))) (Re ε κ_B M_s α q₁ q₂ : ℝ)
    (S₀ : Fin N → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (κ_B / (2 * Re * ε)) * (∑ i : Fin N, ∫ x in Ω, phaseCurvature ε (φ i) x ^ 2) +
    M_s * ∑ i : Fin N, (surfaceAreaFunctional Ω ε (φ i) - S₀ i) ^ 2 / (2 * Re * S₀ i) +
    (α / Re) * ∫ x in Ω, multiInteraction q₁ q₂ (fun i ↦ φ i x)
theorem cellEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (Re ε κ_B M_s α q₁ q₂ : ℝ)
    (S₀ : Fin N → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    cellEnergy Ω Re ε κ_B M_s α q₁ q₂ S₀ φ = (κ_B / (2 * Re * ε)) *
      (∑ i : Fin N, ∫ x in Ω, phaseCurvature ε (φ i) x ^ 2) + M_s * ∑ i : Fin N,
      (surfaceAreaFunctional Ω ε (φ i) - S₀ i) ^ 2 / (2 * Re * S₀ i) +
      (α / Re) * ∫ x in Ω, multiInteraction q₁ q₂ (fun i ↦ φ i x) := rfl

/-- Dimensionless cell–wall adhesion energy
$\frac{\alpha}{Re}\sum_i \int_\Omega f_w(\phi_i)\,d\mathbf{x}$. -/
@[expose] def wallEnergy (Ω : Set (EuclideanSpace ℝ (Fin d))) (Re α qw₁ qw₂ : ℝ)
    (φw : EuclideanSpace ℝ (Fin d) → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (α / Re) * ∑ i : Fin N, ∫ x in Ω, pairInteraction qw₁ qw₂ (φ i x) (φw x)
theorem wallEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (Re α qw₁ qw₂ : ℝ)
    (φw : EuclideanSpace ℝ (Fin d) → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    wallEnergy Ω Re α qw₁ qw₂ φw φ =
      (α / Re) * ∑ i : Fin N, ∫ x in Ω, pairInteraction qw₁ qw₂ (φ i x) (φw x) := rfl

/-- Total dimensionless energy $\mathcal{E}_{kin}+\mathcal{E}_{cell}+\mathcal{E}_w$. -/
@[expose] def continuousTotalEnergy (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Re ε κ_B M_s α q₁ q₂ qw₁ qw₂ : ℝ) (S₀ : Fin N → ℝ) (φw : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  kineticEnergy Ω u + cellEnergy Ω Re ε κ_B M_s α q₁ q₂ S₀ φ + wallEnergy Ω Re α qw₁ qw₂ φw φ
theorem continuousTotalEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Re ε κ_B M_s α q₁ q₂ qw₁ qw₂ : ℝ) (S₀ : Fin N → ℝ) (φw : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuousTotalEnergy Ω Re ε κ_B M_s α q₁ q₂ qw₁ qw₂ S₀ φw u φ = kineticEnergy Ω u +
      cellEnergy Ω Re ε κ_B M_s α q₁ q₂ S₀ φ + wallEnergy Ω Re α qw₁ qw₂ φw φ := rfl

/-- Boundary chemical force $L(\phi_i) = \kappa_B \partial_{\mathbf{n}} f(\phi_i)
+ \varepsilon \mathcal{M}_s \frac{S(\phi_i)-S_0}{S_0}\partial_{\mathbf{n}}\phi_i$. -/
@[expose] def boundaryChemicalPotential (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (ε κ_B M_s S₀ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  κ_B * normalDeriv ρ (phaseCurvature ε φ) x +
    ε * M_s * ((surfaceAreaFunctional Ω ε φ - S₀) / S₀) * normalDeriv ρ φ x
theorem boundaryChemicalPotential_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (ε κ_B M_s S₀ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    boundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ x = κ_B * normalDeriv ρ (phaseCurvature ε φ) x +
      ε * M_s * ((surfaceAreaFunctional Ω ε φ - S₀) / S₀) * normalDeriv ρ φ x := rfl

/-- Dimensionless continuous dissipation rate matching Eq. `\eqref{energye3}`. -/
@[expose] def continuousDissipation (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (Re ε M_φ ξ κ l_s : ℝ)
    (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ φ_t μ lam : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / Re) * ((∫ x in Ω, 2 * η x * matContract (symmGradMat u x) (symmGradMat u x)) +
    M_φ * ∑ i : Fin N, (∫ x in Ω, ‖gradient (μ i) x‖ ^ 2) +
    ξ * ∑ i : Fin N, (∫ x in Ω, ε ^ 2 * φ i x ^ 2 * ‖gradient (lam i) x‖ ^ 2) +
    κ * ∑ i : Fin N,
      (∫ x, materialDerivBoundary ρ u (φ_t i) (φ i) x ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω)) +
    l_s⁻¹ * ∫ x, ‖tangentialPart ρ u x‖ ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω))
theorem continuousDissipation_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (Re ε M_φ ξ κ l_s : ℝ)
    (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ φ_t μ lam : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuousDissipation Ω ρ Re ε M_φ ξ κ l_s η u φ φ_t μ lam =
      (1 / Re) * ((∫ x in Ω, 2 * η x * matContract (symmGradMat u x) (symmGradMat u x)) +
        M_φ * ∑ i : Fin N, (∫ x in Ω, ‖gradient (μ i) x‖ ^ 2) +
        ξ * ∑ i : Fin N, (∫ x in Ω, ε ^ 2 * φ i x ^ 2 * ‖gradient (lam i) x‖ ^ 2) +
        κ * ∑ i : Fin N,
          (∫ x, materialDerivBoundary ρ u (φ_t i) (φ i) x ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        l_s⁻¹ * ∫ x, ‖tangentialPart ρ u x‖ ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω)) := rfl

/-- Smooth solution predicate for `\eqref{sys_nd}`–`\eqref{bd_nd}` on a smooth bounded domain
$\Omega \subset \mathbb{R}^d$ ($d \ge 2$) defined by $\rho$. -/
def IsContinuousPhaseFieldFlow (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (Re ε M_φ κ_B M_s α q₁ q₂ qw₁ qw₂ ξ κ l_s : ℝ)
    (S₀ : Fin N → ℝ) (φw η : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ μ lam : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  2 ≤ d ∧ TauCeti.PDE.IsSmoothBoundedDomain Ω ∧ ContDiff ℝ ∞ ρ ∧
  (∀ x ∈ Ω, 0 < ρ x) ∧ (∀ x ∈ frontier Ω, ρ x = 0) ∧ (∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1) ∧
  0 < Re ∧ ε ≠ 0 ∧ (∀ i : Fin N, S₀ i ≠ 0) ∧ ContDiff ℝ 1 φw ∧ ContDiff ℝ 1 η ∧
  ContDiff ℝ 2 (Function.uncurry u) ∧ (∀ t : ℝ, ContDiff ℝ 1 (P t)) ∧
  (∀ i : Fin N, ContDiff ℝ 4 (Function.uncurry (φ i))) ∧
  (∀ i : Fin N, ∀ t : ℝ, ContDiff ℝ 2 (μ i t)) ∧
  (∀ i : Fin N, ∀ t : ℝ, ContDiff ℝ 2 (lam i t)) ∧
  (∀ t : ℝ, ∀ x ∈ Ω,
    Re • (deriv (fun s ↦ u s x) t + TauCeti.PDE.directionalConvection (u t) (u t) x) +
      gradient (P t) x = matDiv (fun y ↦ (2 * η y) • symmGradMat (u t) y) x +
      ∑ i : Fin N, μ i t x • gradient (φ i t) x + ∑ i : Fin N, matDiv (fun y ↦
        lam i t y • (surfaceDelta ε (φ i t) y • surfaceProj (gradient (φ i t) y))) x) ∧
  (∀ t : ℝ, ∀ x ∈ Ω, TauCeti.PDE.divVec (u t) x = 0) ∧
  (∀ t : ℝ, ∀ i : Fin N, ∀ x ∈ Ω, deriv (fun s ↦ φ i s x) t + ⟪u t x, gradient (φ i t) x⟫_ℝ =
    M_φ * Laplacian.laplacian (μ i t) x) ∧
  (∀ t : ℝ, ∀ i : Fin N, ∀ x ∈ Ω, μ i t x = κ_B * bendingVariation ε (φ i t) x +
    M_s * ((surfaceAreaFunctional Ω ε (φ i t) - S₀ i) / S₀ i) * phaseCurvature ε (φ i t) x +
    α * multiInteractionPartial q₁ q₂ (fun j ↦ φ j t x) i +
    α * pairInteractionDeriv₁ qw₁ qw₂ (φ i t x) (φw x)) ∧
  (∀ t : ℝ, ∀ i : Fin N, ∀ x ∈ Ω, surfaceDelta ε (φ i t) x *
    matContract (surfaceProj (gradient (φ i t) x)) (gradMat (u t) x) +
    ξ * ε ^ 2 * TauCeti.PDE.divVec (fun y ↦ φ i t y ^ 2 • gradient (lam i t) y) x = 0) ∧
  (∀ t : ℝ, ∀ x ∈ frontier Ω, ⟪u t x, outwardNormal ρ x⟫_ℝ = 0) ∧
  (∀ t : ℝ, ∀ x ∈ frontier Ω, -l_s⁻¹ • tangentialPart ρ (u t) x =
    tangentialPart ρ (fun y ↦ matMulVec ((2 * η y) • symmGradMat (u t) y +
      ∑ i : Fin N, lam i t y • (surfaceDelta ε (φ i t) y •
        surfaceProj (gradient (φ i t) y))) (outwardNormal ρ y)) x -
    ∑ i : Fin N, boundaryChemicalPotential Ω ρ ε κ_B M_s (S₀ i) (φ i t) x •
      surfaceGradient ρ (φ i t) x) ∧
  (∀ t : ℝ, ∀ i : Fin N, ∀ x ∈ frontier Ω,
    κ * materialDerivBoundary ρ (u t) (fun y ↦ deriv (fun s ↦ φ i s y) t) (φ i t) x +
      boundaryChemicalPotential Ω ρ ε κ_B M_s (S₀ i) (φ i t) x = 0) ∧
  (∀ t : ℝ, ∀ i : Fin N, ∀ x ∈ frontier Ω, phaseCurvature ε (φ i t) x = 0) ∧
  (∀ t : ℝ, ∀ i : Fin N, ∀ x ∈ frontier Ω, normalDeriv ρ (μ i t) x = 0) ∧
  (∀ t : ℝ, ∀ i : Fin N, ∀ x ∈ frontier Ω, normalDeriv ρ (lam i t) x = 0)

end Definitions

/-! ### Intermediate Identities (`\eqref{kin_nd}`–`\eqref{lamda}`) and Theorem 2.1 -/

section FlowResults

private abbrev ESp (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d N : ℕ}

private lemma cd_space {α β : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] {k : WithTop ℕ∞}
    {f : ℝ → α → β} (hf : ContDiff ℝ k (Function.uncurry f)) (t : ℝ) : ContDiff ℝ k (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma cd_time {α β : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] {k : WithTop ℕ∞}
    {f : ℝ → α → β} (hf : ContDiff ℝ k (Function.uncurry f)) (x : α) :
    ContDiff ℝ k (fun t ↦ f t x) := hf.comp (contDiff_id.prodMk contDiff_const)

private lemma cd_norm_sq {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {k : WithTop ℕ∞} {f : α → ESp d} (hf : ContDiff ℝ k f) : ContDiff ℝ k (fun x ↦ ‖f x‖ ^ 2) :=
  (show (fun x ↦ ‖f x‖ ^ 2) = fun x ↦ ⟪f x, f x⟫_ℝ from
    funext fun _ ↦ (real_inner_self_eq_norm_sq _).symm) ▸ hf.inner ℝ hf

private lemma hda_norm_sq {f : ℝ → ESp d} {f' : ESp d} {t₀ : ℝ} (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun t ↦ ‖f t‖ ^ 2) (2 * ⟪f', f t₀⟫_ℝ) t₀ := by
  rw [show (fun t ↦ ‖f t‖ ^ 2) = fun t ↦ ⟪f t, f t⟫_ℝ from
    funext fun _ ↦ (real_inner_self_eq_norm_sq _).symm]
  exact (hf.inner ℝ hf).congr_deriv (by rw [real_inner_comm]; ring)

private lemma iOn_c {Ω : Set (ESp d)} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {f : ESp d → ℝ}
    (hf : Continuous f) : IntegrableOn f Ω :=
  (hf.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure

private lemma iOn_cmul {Ω : Set (ESp d)} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (c : ℝ)
    {f g : ESp d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IntegrableOn (fun x ↦ c * f x * g x) Ω :=
  IntegrableOn.congr_fun ((iOn_c hΩ (hf.mul hg)).const_mul c)
    (fun _ _ ↦ by dsimp only [Pi.mul_apply]; ring) hΩ.isOpen.measurableSet

private lemma iOn_mul {Ω : Set (ESp d)} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {f g : ESp d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IntegrableOn (fun x ↦ f x * g x) Ω := iOn_c hΩ (hf.mul hg)

private lemma setInt_add {Ω : Set (ESp d)} {f g : ESp d → ℝ}
    (hf : IntegrableOn f Ω) (hg : IntegrableOn g Ω) :
    (∫ x in Ω, (f x + g x)) = (∫ x in Ω, f x) + (∫ x in Ω, g x) :=
  integral_add hf hg

private lemma setInt_sub {Ω : Set (ESp d)} {f g : ESp d → ℝ}
    (hf : IntegrableOn f Ω) (hg : IntegrableOn g Ω) :
    (∫ x in Ω, (f x - g x)) = (∫ x in Ω, f x) - (∫ x in Ω, g x) :=
  integral_sub hf hg

private lemma iOn_add {Ω : Set (ESp d)} {f g : ESp d → ℝ}
    (hf : IntegrableOn f Ω) (hg : IntegrableOn g Ω) :
    IntegrableOn (fun x ↦ f x + g x) Ω := hf.add hg

private lemma cont_grad {f : ESp d → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ (ESp d)).symm.continuous.comp (hf.continuous_fderiv (by simp))

private lemma cont_outNormal {ρ : ESp d → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    Continuous (outwardNormal ρ) := (cont_grad (hρ.of_le (m := 1) (by norm_num))).neg

private lemma iSurf_c (hd : 2 ≤ d) {Ω : Set (ESp d)}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {g : ESp d → ℝ} (hg : Continuous g) :
    Integrable g (TauCeti.PDE.surfaceMeasure Ω) := by
  have _ := TauCeti.PDE.isFiniteMeasure_surfaceMeasure hd hΩ
  obtain ⟨C, hC⟩ := (hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx using hC x hx

private lemma iSurf_mul (hd : 2 ≤ d) {Ω : Set (ESp d)}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {f g : ESp d → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun x ↦ f x * g x) (TauCeti.PDE.surfaceMeasure Ω) := iSurf_c hd hΩ (hf.mul hg)

private lemma surf_zero_of_fr {Ω : Set (ESp d)} {g : ESp d → ℝ}
    (hg : ∀ x ∈ frontier Ω, g x = 0) : ∫ x, g x ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx using hg x hx

private lemma cont_inner_sum {w v : ESp d → ESp d} {a : ESp d → Fin d → ℝ}
    (ha : ∀ i : Fin d, Continuous (fun x ↦ a x i)) (hw : ∀ x i, w x i = a x i)
    (hv : Continuous v) : Continuous (fun x ↦ ⟪w x, v x⟫_ℝ) := by
  rw [show (fun x ↦ ⟪w x, v x⟫_ℝ) = fun x ↦ ∑ i : Fin d, v x i * a x i from funext fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [star_trivial, hw x i]]
  exact continuous_finsetSum _ fun i _ ↦
    ((EuclideanSpace.proj i : ESp d →L[ℝ] ℝ).continuous.comp hv).mul (ha i)

private lemma cont_matDiv_in {T : ESp d → Matrix (Fin d) (Fin d) ℝ} {v : ESp d → ESp d}
    (hT : ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ T x i j)) (hv : Continuous v) :
    Continuous (fun x ↦ ⟪matDiv T x, v x⟫_ℝ) :=
  cont_inner_sum (fun i ↦ continuous_finsetSum _ fun j _ ↦
    ((hT i j).continuous_fderiv (by simp)).clm_apply continuous_const)
    (fun _ _ ↦ matDiv_apply _ _ _) hv

private lemma cont_matMulVec_in {T : ESp d → Matrix (Fin d) (Fin d) ℝ} {n v : ESp d → ESp d}
    (hT : ∀ i j : Fin d, Continuous (fun x ↦ T x i j)) (hn : Continuous n) (hv : Continuous v) :
    Continuous (fun x ↦ ⟪matMulVec (T x) (n x), v x⟫_ℝ) :=
  cont_inner_sum (fun i ↦ continuous_finsetSum _ fun j _ ↦
    (hT i j).mul ((EuclideanSpace.proj j : ESp d →L[ℝ] ℝ).continuous.comp hn))
    (fun _ _ ↦ matMulVec_apply _ _ _) hv

private lemma cont_surfGrad {ρ φ : ESp d → ℝ} (hρ : ContDiff ℝ 1 ρ) (hφ : ContDiff ℝ 1 φ) :
    Continuous (surfaceGradient ρ φ) := by
  have hn : Continuous (outwardNormal ρ) := (cont_grad hρ).neg
  have hg := cont_grad hφ
  rw [show surfaceGradient ρ φ = fun x ↦ gradient φ x - ⟪gradient φ x, outwardNormal ρ x⟫_ℝ •
      outwardNormal ρ x from funext fun _ ↦ by rw [surfaceGradient_def, normalDeriv_def]]
  exact hg.sub ((Continuous.inner (𝕜 := ℝ) hg hn).smul hn)

private lemma cont_bdChem {Ω : Set (ESp d)} {ρ φ : ESp d → ℝ} (ε κ_B M_s S₀ : ℝ)
    (hρ : ContDiff ℝ 1 ρ) (hφ : ContDiff ℝ 3 φ) :
    Continuous (boundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ) := by
  have hn := (cont_grad hρ).neg; have hgφ := cont_grad (hφ.of_le (m := 1) (by norm_num))
  have hgf := cont_grad (contDiff_phaseCurvature (k := 1) ε hφ)
  rw [show boundaryChemicalPotential Ω ρ ε κ_B M_s S₀ φ = fun x ↦
      κ_B * ⟪gradient (phaseCurvature ε φ) x, outwardNormal ρ x⟫_ℝ + ε * M_s *
        ((surfaceAreaFunctional Ω ε φ - S₀) / S₀) * ⟪gradient φ x, outwardNormal ρ x⟫_ℝ from
    funext fun _ ↦ by rw [boundaryChemicalPotential_def, normalDeriv_def, normalDeriv_def]]
  exact (continuous_const.mul (hgf.inner hn)).add (continuous_const.mul (hgφ.inner hn))

private lemma cd_pair {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {k : WithTop ℕ∞}
    (q₁ q₂ : ℝ) {f g : α → ℝ} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun x ↦ pairInteraction q₁ q₂ (f x) (g x)) :=
  ((contDiff_const.mul ((hf.add contDiff_const).pow 2)).mul ((hg.add contDiff_const).pow 2)).sub
    ((contDiff_const.mul (((hf.pow 2).sub contDiff_const).pow 2)).mul
      (((hg.pow 2).sub contDiff_const).pow 2))

private lemma cont_pairDeriv₁ (qw₁ qw₂ : ℝ) {φ φw : ESp d → ℝ} (hφ : Continuous φ)
    (hφw : Continuous φw) : Continuous (fun x ↦ pairInteractionDeriv₁ qw₁ qw₂ (φ x) (φw x)) := by
  simp only [pairInteractionDeriv₁_def]; fun_prop

private lemma cont_multiPartial (q₁ q₂ : ℝ) {φ : Fin N → ESp d → ℝ}
    (hφ : ∀ i, Continuous (φ i)) (i : Fin N) :
    Continuous (fun x ↦ multiInteractionPartial q₁ q₂ (fun j ↦ φ j x) i) := by
  simp only [multiInteractionPartial_def]
  exact continuous_finsetSum _ fun j _ ↦ cont_pairDeriv₁ q₁ q₂ (hφ i) (hφ j)

private lemma ch_pairing_aux (hd : 2 ≤ d) {Ω : Set (ESp d)}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {ρ : ESp d → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1) (Re c : ℝ)
    {u : ESp d → ESp d} {φ_t φ μ : Fin N → ESp d → ℝ}
    (hu : ContDiff ℝ 1 u) (hφ_t : ∀ i : Fin N, ContDiff ℝ 1 (φ_t i))
    (hφ : ∀ i : Fin N, ContDiff ℝ 2 (φ i)) (hμ : ∀ i : Fin N, ContDiff ℝ 2 (μ i))
    (hpde : ∀ i : Fin N, ∀ x ∈ Ω,
      φ_t i x + ⟪u x, gradient (φ i) x⟫_ℝ = c * Laplacian.laplacian (μ i) x)
    (hbd : ∀ i : Fin N, ∀ x ∈ frontier Ω, normalDeriv ρ (μ i) x = 0) :
    ((1 / Re) * ∑ i : Fin N, ∫ x in Ω, φ_t i x * μ i x) +
      (1 / Re) * (∑ i : Fin N, ∫ x in Ω, ⟪u x, gradient (φ i) x⟫_ℝ * μ i x) =
      -(1 / Re) * c * ∑ i : Fin N, ∫ x in Ω, ‖gradient (μ i) x‖ ^ 2 := by
  have hterm : ∀ i : Fin N, ((∫ x in Ω, φ_t i x * μ i x) +
      ∫ x in Ω, ⟪u x, gradient (φ i) x⟫_ℝ * μ i x) = -c * ∫ x in Ω, ‖gradient (μ i) x‖ ^ 2 :=
    fun i ↦ by
      rw [← integral_add (iOn_mul hΩ (hφ_t i).continuous (hμ i).continuous)
          (iOn_mul hΩ (hu.continuous.inner (cont_grad ((hφ i).of_le (m := 1) (by norm_num))))
            (hμ i).continuous),
        setIntegral_congr_fun hΩ.isOpen.measurableSet
          (g := fun x ↦ c * (Laplacian.laplacian (μ i) x * μ i x))
          (fun x hx ↦ by linear_combination (μ i x) * hpde i x hx),
        integral_const_mul, greenFirstIdentity_outwardNormal hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm
          (hμ i) ((hμ i).of_le (m := 1) (by norm_num)),
        surf_zero_of_fr fun x hx ↦ by rw [hbd i x hx, mul_zero],
        show (∫ x in Ω, ⟪gradient (μ i) x, gradient (μ i) x⟫_ℝ) =
            ∫ x in Ω, ‖gradient (μ i) x‖ ^ 2 from
          setIntegral_congr_fun hΩ.isOpen.measurableSet fun _ _ ↦ real_inner_self_eq_norm_sq _]
      ring
  rw [← mul_add, ← Finset.sum_add_distrib]; simp_rw [hterm, ← Finset.mul_sum]; ring

variable {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
  {Re ε M_φ κ_B M_s α q₁ q₂ qw₁ qw₂ ξ κ l_s : ℝ}
  {S₀ : Fin N → ℝ} {φw η : EuclideanSpace ℝ (Fin d) → ℝ}
  {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {P : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {φ μ lam : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Kinetic-energy rate identity (`\eqref{kin_nd}`, lines 576–580)**:
for a smooth solution of the momentum, incompressibility, no-penetration, and Navier slip
equations, $\frac{d}{dt}\mathcal{E}_{kin}(t_0)$ equals the viscous, inextensibility-stress,
wall-slip, dynamic boundary-forcing, and Korteweg capillary-work contributions. -/
theorem hasDerivAt_kineticEnergy
    (hflow : IsContinuousPhaseFieldFlow Ω ρ Re ε M_φ κ_B M_s α q₁ q₂ qw₁ qw₂ ξ κ l_s
      S₀ φw η u P φ μ lam) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ kineticEnergy Ω (u t)) ((1 / Re) *
      (-(∫ x in Ω, 2 * η x * matContract (symmGradMat (u t₀) x) (symmGradMat (u t₀) x)) -
       (∑ i : Fin N, ∫ x in Ω, lam i t₀ x * surfaceDelta ε (φ i t₀) x *
         matContract (surfaceProj (gradient (φ i t₀) x)) (gradMat (u t₀) x)) -
       l_s⁻¹ * (∫ x, ‖tangentialPart ρ (u t₀) x‖ ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω)) +
       (∑ i : Fin N, ∫ x, boundaryChemicalPotential Ω ρ ε κ_B M_s (S₀ i) (φ i t₀) x *
         ⟪u t₀ x, surfaceGradient ρ (φ i t₀) x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) +
       ∑ i : Fin N, ∫ x in Ω, μ i t₀ x * ⟪gradient (φ i t₀) x, u t₀ x⟫_ℝ)) t₀ := by
  obtain ⟨hd, hΩ, hρ_cd, hρ_pos, hρ_zero, hρ_norm, hRe, _, _, _, hη, hu, hP, hφ, hμ, hlam,
    hmom, hdiv, _, _, _, hbd_nopen, hbd_slip, _, _, _, _⟩ := hflow
  have hu_cd1 := hu.of_le (m := 1) (by norm_num)
  have hnorm_cd : ContDiff ℝ 1 (Function.uncurry fun t x ↦ ‖u t x‖ ^ 2) := cd_norm_sq hu_cd1
  have hkin_deriv : HasDerivAt (fun t ↦ kineticEnergy Ω (u t))
      (∫ x in Ω, ⟪deriv (fun s ↦ u s x) t₀, u t₀ x⟫_ℝ) t₀ := by
    refine ((hasDerivAt_setIntegral_of_contDiff hΩ.isOpen hΩ.isBounded hnorm_cd t₀).const_mul
      (1 / 2 : ℝ)).congr_deriv ?_
    rw [← integral_const_mul]; refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
    rw [(hda_norm_sq (((cd_time hu_cd1 x).differentiable (by simp) t₀).hasDerivAt)).deriv]; ring
  let T_visc := fun y ↦ (2 * η y) • symmGradMat (u t₀) y
  let T_surf := fun i y ↦
    lam i t₀ y • (surfaceDelta ε (φ i t₀) y • surfaceProj (gradient (φ i t₀) y))
  have hut₀ := cd_space hu t₀; have hut₀_1 := hut₀.of_le (m := 1) (by norm_num)
  have hT_visc_cd := contDiff_viscousStress_entry hη hut₀
  have hT_surf_cd := fun k ↦ contDiff_surfaceTensionTensor_entry ε
    ((hlam k t₀).of_le (m := 1) (by norm_num)) ((cd_space (hφ k) t₀).of_le (m := 2) (by norm_num))
  have hsurf_ibp := fun i : Fin N ↦ by
    have h := integral_inner_matDiv_eq hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm (hT_surf_cd i) hut₀_1
    rwa [show (∫ x in Ω, matContract (T_surf i x) (gradMat (u t₀) x)) =
        ∫ x in Ω, lam i t₀ x * surfaceDelta ε (φ i t₀) x *
          matContract (surfaceProj (gradient (φ i t₀) x)) (gradMat (u t₀) x) from
      setIntegral_congr_fun hΩ.isOpen.measurableSet fun _ _ ↦ by
        simp only [T_surf, matContract_smul_left, mul_assoc]] at h
  have hρ_1 := hρ_cd.of_le (m := 1) (by norm_num); have hgn_c := cont_outNormal hρ_cd
  have hbd_comb :
      (∫ x, ⟪matMulVec (T_visc x) (outwardNormal ρ x), u t₀ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        ∑ i : Fin N, ∫ x, ⟪matMulVec (T_surf i x) (outwardNormal ρ x), u t₀ x⟫_ℝ
          ∂(TauCeti.PDE.surfaceMeasure Ω) =
      -(l_s⁻¹ * ∫ x, ‖tangentialPart ρ (u t₀) x‖ ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        ∑ i : Fin N, ∫ x, boundaryChemicalPotential Ω ρ ε κ_B M_s (S₀ i) (φ i t₀) x *
          ⟪u t₀ x, surfaceGradient ρ (φ i t₀) x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω) := by
    have hs1 := iSurf_c hd hΩ
      (cont_matMulVec_in (fun i j ↦ (hT_visc_cd i j).continuous) hgn_c hut₀_1.continuous)
    have hs2_i : ∀ i ∈ Finset.univ, Integrable
        (fun x ↦ ⟪matMulVec (T_surf i x) (outwardNormal ρ x), u t₀ x⟫_ℝ)
        (TauCeti.PDE.surfaceMeasure Ω) := fun i _ ↦ iSurf_c hd hΩ
      (cont_matMulVec_in (fun j k ↦ (hT_surf_cd i j k).continuous) hgn_c hut₀_1.continuous)
    have hs3_i : ∀ i ∈ Finset.univ, Integrable (fun x ↦
        boundaryChemicalPotential Ω ρ ε κ_B M_s (S₀ i) (φ i t₀) x *
          ⟪u t₀ x, surfaceGradient ρ (φ i t₀) x⟫_ℝ) (TauCeti.PDE.surfaceMeasure Ω) := fun i _ ↦
      iSurf_mul hd hΩ (cont_bdChem ε κ_B M_s (S₀ i) hρ_1
        ((cd_space (hφ i) t₀).of_le (m := 3) (by norm_num)))
        (hut₀_1.continuous.inner (cont_surfGrad hρ_1
          ((cd_space (hφ i) t₀).of_le (m := 1) (by norm_num))))
    have htan_c : Continuous (tangentialPart ρ (u t₀)) := by
      rw [show tangentialPart ρ (u t₀) = fun x ↦ u t₀ x -
          ⟪u t₀ x, outwardNormal ρ x⟫_ℝ • outwardNormal ρ x from
        funext fun x ↦ tangentialPart_def ρ (u t₀) x]
      exact hut₀_1.continuous.sub ((Continuous.inner (𝕜 := ℝ) hut₀_1.continuous hgn_c).smul hgn_c)
    have hs_slip : Integrable (fun x ↦ -(l_s⁻¹ * ‖tangentialPart ρ (u t₀) x‖ ^ 2))
        (TauCeti.PDE.surfaceMeasure Ω) :=
      iSurf_c hd hΩ ((continuous_const (y := l_s⁻¹)).mul (htan_c.norm.pow 2)).neg
    rw [← integral_finsetSum Finset.univ hs2_i,
      ← integral_add hs1 (integrable_finsetSum Finset.univ hs2_i),
      ← integral_finsetSum Finset.univ hs3_i, ← integral_const_mul, ← integral_neg,
      ← integral_add hs_slip (integrable_finsetSum Finset.univ hs3_i)]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
    have hslip := inner_slipBC_self (hbd_nopen t₀ x hx) (hbd_slip t₀ x hx)
    have hmv : matMulVec (T_visc x + ∑ i : Fin N, T_surf i x) (outwardNormal ρ x) =
        matMulVec (T_visc x) (outwardNormal ρ x) +
          ∑ i : Fin N, matMulVec (T_surf i x) (outwardNormal ρ x) := by
      ext j
      rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
      simp only [matMulVec_apply, Matrix.add_apply, Matrix.sum_apply,
        add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hmv, inner_add_left, sum_inner] at hslip; linarith
  have hRe_eq :
      Re * (∫ x in Ω, ⟪deriv (fun s ↦ u s x) t₀, u t₀ x⟫_ℝ) =
        -(∫ x in Ω, 2 * η x * matContract (symmGradMat (u t₀) x) (symmGradMat (u t₀) x)) -
        (∑ i : Fin N, ∫ x in Ω, lam i t₀ x * surfaceDelta ε (φ i t₀) x *
          matContract (surfaceProj (gradient (φ i t₀) x)) (gradMat (u t₀) x)) -
        l_s⁻¹ * (∫ x, ‖tangentialPart ρ (u t₀) x‖ ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        (∑ i : Fin N, ∫ x, boundaryChemicalPotential Ω ρ ε κ_B M_s (S₀ i) (φ i t₀) x *
          ⟪u t₀ x, surfaceGradient ρ (φ i t₀) x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        ∑ i : Fin N, ∫ x in Ω, μ i t₀ x * ⟪gradient (φ i t₀) x, u t₀ x⟫_ℝ := by
    rw [← integral_const_mul]
    have hpt : ∀ x ∈ Ω, Re * ⟪deriv (fun s ↦ u s x) t₀, u t₀ x⟫_ℝ =
        (⟪matDiv T_visc x, u t₀ x⟫_ℝ + ∑ i : Fin N, μ i t₀ x * ⟪gradient (φ i t₀) x, u t₀ x⟫_ℝ +
          ∑ i : Fin N, ⟪matDiv (T_surf i) x, u t₀ x⟫_ℝ -
          Re * ⟪TauCeti.PDE.directionalConvection (u t₀) (u t₀) x, u t₀ x⟫_ℝ) -
        ⟪gradient (P t₀) x, u t₀ x⟫_ℝ := fun x hx ↦ by
      have hm := congrArg (fun v : ESp d ↦ ⟪v, u t₀ x⟫_ℝ) (hmom t₀ x hx)
      simp only [inner_add_left, real_inner_smul_left, sum_inner] at hm; linarith
    dsimp only [T_visc] at hpt
    have hi2_i : ∀ i ∈ Finset.univ, IntegrableOn
        (fun x ↦ μ i t₀ x * ⟪gradient (φ i t₀) x, u t₀ x⟫_ℝ) Ω := fun i _ ↦ iOn_mul hΩ
      (hμ i t₀).continuous
      ((cont_grad ((cd_space (hφ i) t₀).of_le (m := 1) (by norm_num))).inner hut₀_1.continuous)
    have hi3_i : ∀ i ∈ Finset.univ, IntegrableOn (fun x ↦ ⟪matDiv (T_surf i) x, u t₀ x⟫_ℝ) Ω :=
      fun i _ ↦ iOn_c hΩ (cont_matDiv_in (hT_surf_cd i) hut₀_1.continuous)
    have hcont_conv : Continuous (fun x ↦
        ⟪TauCeti.PDE.directionalConvection (u t₀) (u t₀) x, u t₀ x⟫_ℝ) := by
      rw [show TauCeti.PDE.directionalConvection (u t₀) (u t₀) = fun x ↦ fderiv ℝ (u t₀) x (u t₀ x)
        from funext (TauCeti.PDE.directionalConvection_apply (u t₀) (u t₀))]
      exact ((hut₀_1.continuous_fderiv (by simp)).clm_apply hut₀_1.continuous).inner
        hut₀_1.continuous
    have hi1 := iOn_c hΩ (cont_matDiv_in hT_visc_cd hut₀_1.continuous)
    have hi2 := integrable_finsetSum Finset.univ hi2_i
    have hi3 := integrable_finsetSum Finset.univ hi3_i
    have hi4 := (iOn_c hΩ hcont_conv).const_mul Re
    have hi5 := iOn_c hΩ ((cont_grad (hP t₀)).inner hut₀_1.continuous)
    have hsplit : (∫ x in Ω,
        (⟪matDiv (fun y ↦ (2 * η y) • symmGradMat (u t₀) y) x, u t₀ x⟫_ℝ +
          ∑ i : Fin N, μ i t₀ x * ⟪gradient (φ i t₀) x, u t₀ x⟫_ℝ +
          ∑ i : Fin N, ⟪matDiv (T_surf i) x, u t₀ x⟫_ℝ -
          Re * ⟪TauCeti.PDE.directionalConvection (u t₀) (u t₀) x, u t₀ x⟫_ℝ) -
        ⟪gradient (P t₀) x, u t₀ x⟫_ℝ) =
        (∫ x in Ω, ⟪matDiv (fun y ↦ (2 * η y) • symmGradMat (u t₀) y) x, u t₀ x⟫_ℝ) +
        (∫ x in Ω, ∑ i : Fin N, μ i t₀ x * ⟪gradient (φ i t₀) x, u t₀ x⟫_ℝ) +
        (∫ x in Ω, ∑ i : Fin N, ⟪matDiv (T_surf i) x, u t₀ x⟫_ℝ) -
        (∫ x in Ω, Re * ⟪TauCeti.PDE.directionalConvection (u t₀) (u t₀) x, u t₀ x⟫_ℝ) -
        (∫ x in Ω, ⟪gradient (P t₀) x, u t₀ x⟫_ℝ) := by
      have h12 := setInt_add hi1 hi2
      have h123 := setInt_add (hi1.add hi2) hi3
      have h1234 := setInt_sub ((hi1.add hi2).add hi3) hi4
      have h12345 := setInt_sub (((hi1.add hi2).add hi3).sub hi4) hi5
      simp only [Pi.add_apply, Pi.sub_apply] at h123 h1234 h12345
      exact h12345.trans (by rw [h1234, h123, h12])
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hpt, hsplit,
      integral_finsetSum _ hi2_i, integral_finsetSum _ hi3_i,
      integral_const_mul, integral_convection_inner_self_eq_zero hd hΩ hρ_cd hρ_pos hρ_zero
        hρ_norm hut₀_1 (hdiv t₀) (hbd_nopen t₀),
      integral_inner_gradient_pressure_eq_zero hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm
        (hP t₀) hut₀_1 (hdiv t₀) (hbd_nopen t₀),
      integral_inner_matDiv_eq hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hT_visc_cd hut₀_1,
      show (∫ x in Ω, matContract ((2 * η x) • symmGradMat (u t₀) x) (gradMat (u t₀) x)) =
          ∫ x in Ω, 2 * η x * matContract (symmGradMat (u t₀) x) (symmGradMat (u t₀) x) from
        setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ by
          rw [matContract_viscous_gradMat (η x) (u t₀) x]]
    dsimp only [T_surf]
    dsimp only [T_visc, T_surf] at hbd_comb
    simp_rw [hsurf_ibp, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    linarith [hbd_comb]
  refine hkin_deriv.congr_deriv ?_; rw [← hRe_eq, ← mul_assoc, one_div_mul_cancel hRe.ne', one_mul]

/-- **Cahn–Hilliard / chemical-potential pairing (`\eqref{phit1}`, line 589)**:
pairing $\partial_t \phi_i + \mathbf{u}\cdot\nabla\phi_i = \mathcal{M}\Delta\mu_i$ with
$\frac{\mu_i}{Re}$ under $\partial_{\mathbf{n}}\mu_i = 0$ on $\partial\Omega$. -/
theorem cahnHilliard_chemical_pairing
    (hflow : IsContinuousPhaseFieldFlow Ω ρ Re ε M_φ κ_B M_s α q₁ q₂ qw₁ qw₂ ξ κ l_s
      S₀ φw η u P φ μ lam) (t₀ : ℝ) :
    (1 / Re) * (∑ i : Fin N, ∫ x in Ω, deriv (fun s ↦ φ i s x) t₀ * μ i t₀ x) +
      (1 / Re) * (∑ i : Fin N, ∫ x in Ω, ⟪u t₀ x, gradient (φ i t₀) x⟫_ℝ * μ i t₀ x) =
      -(1 / Re) * M_φ * ∑ i : Fin N, ∫ x in Ω, ‖gradient (μ i t₀) x‖ ^ 2 := by
  obtain ⟨hd, hΩ, hρ_cd, hρ_pos, hρ_zero, hρ_norm, _, _, _, _, _, hu, _, hφ, hμ, _,
    _, _, hch, _, _, _, _, _, _, hbd_μ, _⟩ := hflow
  exact ch_pairing_aux hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm Re M_φ
    ((cd_space hu t₀).of_le (m := 1) (by norm_num))
    (fun i ↦ contDiff_timeDeriv_of_contDiff_uncurry (k := 1)
      ((hφ i).of_le (m := 2) (by norm_num)) t₀)
    (fun i ↦ (cd_space (hφ i) t₀).of_le (m := 2) (by norm_num))
    (fun i ↦ hμ i t₀) (hch t₀) (hbd_μ t₀)

/-- Time derivative of the dimensionless surface-area functional $S(\phi_i(t))$ along a jointly
$C^2$ trajectory. -/
theorem hasDerivAt_surfaceAreaFunctional (hd : 2 ≤ d)
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (ε : ℝ) {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ surfaceAreaFunctional Ω ε (ψ t))
      ((∫ x in Ω, phaseCurvature ε (ψ t₀) x * deriv (fun s ↦ ψ s x) t₀) +
        ∫ x, ε * normalDeriv ρ (ψ t₀) x * deriv (fun s ↦ ψ s x) t₀
          ∂(TauCeti.PDE.surfaceMeasure Ω)) t₀ := by
  have hdens_cd : ContDiff ℝ 1 (Function.uncurry fun t x ↦ surfaceAreaDensity ε (ψ t) x) :=
    (contDiff_const.mul (cd_norm_sq (contDiff_gradient_space_of_contDiff_uncurry hψ))).add
      ((contDiff_doubleWell.comp (hψ.of_le (m := 1) (by norm_num))).div_const ε)
  have hψt₀ := cd_space hψ t₀
  have hdt_cd := contDiff_timeDeriv_of_contDiff_uncurry (k := 1) (by simpa using hψ) t₀
  have hpt : ∀ x, deriv (fun s ↦ surfaceAreaDensity ε (ψ s) x) t₀ =
      ε * ⟪gradient (ψ t₀) x, gradient (fun y ↦ deriv (fun s ↦ ψ s y) t₀) x⟫_ℝ +
        (doubleWellDeriv (ψ t₀ x) / ε) * deriv (fun s ↦ ψ s x) t₀ := fun x ↦ by
    have hdψ := ((cd_time (hψ.of_le (m := 1) (by norm_num)) x).differentiable
      (by simp) t₀).hasDerivAt
    have htot := ((hda_norm_sq
      (hasDerivAt_gradient_space_of_contDiff_uncurry hψ t₀ x)).const_mul (ε / 2)).add
      (((hasDerivAt_doubleWell (ψ t₀ x)).comp t₀ hdψ).div_const ε)
    change HasDerivAt (fun s ↦ surfaceAreaDensity ε (ψ s) x) _ t₀ at htot
    rw [htot.deriv, real_inner_comm]; ring
  have hi2 : IntegrableOn (fun x ↦
      (doubleWellDeriv (ψ t₀ x) / ε) * deriv (fun s ↦ ψ s x) t₀) Ω :=
    iOn_mul hΩ (((contDiff_doubleWellDeriv (k := 0)).continuous.comp
      hψt₀.continuous).div_const ε) hdt_cd.continuous
  have hgreen1 := greenFirstIdentity_outwardNormal hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hψt₀ hdt_cd
  have hvol_eq : -(ε * ∫ x in Ω, Laplacian.laplacian (ψ t₀) x * deriv (fun s ↦ ψ s x) t₀) +
      ∫ x in Ω, (doubleWellDeriv (ψ t₀ x) / ε) * deriv (fun s ↦ ψ s x) t₀ =
      ∫ x in Ω, phaseCurvature ε (ψ t₀) x * deriv (fun s ↦ ψ s x) t₀ := by
    have h1 : IntegrableOn (fun x ↦ (-ε) * (Laplacian.laplacian (ψ t₀) x *
        deriv (fun s ↦ ψ s x) t₀)) Ω :=
      iOn_c hΩ (continuous_const.mul (hψt₀.continuous_laplacian.mul hdt_cd.continuous))
    rw [show -(ε * ∫ x in Ω, Laplacian.laplacian (ψ t₀) x * deriv (fun s ↦ ψ s x) t₀) =
        (-ε) * ∫ x in Ω, Laplacian.laplacian (ψ t₀) x * deriv (fun s ↦ ψ s x) t₀ by ring,
      ← integral_const_mul (-ε), ← setInt_add h1 hi2]
    exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ by rw [phaseCurvature_def]; ring
  have hi1 := iOn_mul hΩ (continuous_const (y := ε))
    ((cont_grad (hψt₀.of_le (m := 1) (by norm_num))).inner (cont_grad hdt_cd))
  refine (hasDerivAt_setIntegral_of_contDiff hΩ.isOpen hΩ.isBounded hdens_cd t₀).congr_deriv ?_
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ hpt x,
    setInt_add hi1 hi2, integral_const_mul,
    show (∫ x, ε * normalDeriv ρ (ψ t₀) x * deriv (fun s ↦ ψ s x) t₀
        ∂(TauCeti.PDE.surfaceMeasure Ω)) = ε * (∫ x, deriv (fun s ↦ ψ s x) t₀ *
        normalDeriv ρ (ψ t₀) x ∂(TauCeti.PDE.surfaceMeasure Ω)) from by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)]
  linarith [congrArg (ε * ·) hgreen1, hvol_eq]

private lemma hasDerivAt_bending_sq (hd : 2 ≤ d)
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (hε : ε ≠ 0) {ψ : ℝ → ESp d → ℝ} (hψ : ContDiff ℝ 4 (Function.uncurry ψ)) (t₀ : ℝ)
    (hbd_f : ∀ x ∈ frontier Ω, phaseCurvature ε (ψ t₀) x = 0) :
    HasDerivAt (fun t ↦ ∫ x in Ω, phaseCurvature ε (ψ t) x ^ 2)
      ((2 * ε) * ((∫ x in Ω, bendingVariation ε (ψ t₀) x * deriv (fun s ↦ ψ s x) t₀) +
        ∫ x, normalDeriv ρ (phaseCurvature ε (ψ t₀)) x * deriv (fun s ↦ ψ s x) t₀
          ∂(TauCeti.PDE.surfaceMeasure Ω))) t₀ := by
  have hψ3 := hψ.of_le (m := 3) (by norm_num)
  have hf_cd : ContDiff ℝ 1 (Function.uncurry fun t x ↦ phaseCurvature ε (ψ t) x) :=
    (contDiff_const.mul (contDiff_laplacian_space_of_contDiff_uncurry hψ3)).add
      ((contDiff_doubleWellDeriv.comp (hψ.of_le (m := 1) (by norm_num))).div_const ε)
  have hfi_t₀ := contDiff_phaseCurvature (k := 2) ε (cd_space hψ t₀)
  have hdt_cd := contDiff_timeDeriv_of_contDiff_uncurry (k := 2) (by simpa using hψ3) t₀
  have hpt : ∀ x, deriv (fun s ↦ phaseCurvature ε (ψ s) x ^ 2) t₀ =
      (2 * ε) * (-Laplacian.laplacian (fun y ↦ deriv (fun s ↦ ψ s y) t₀) x *
          phaseCurvature ε (ψ t₀) x +
        (doubleWellDeriv₂ (ψ t₀ x) / ε ^ 2) * phaseCurvature ε (ψ t₀) x *
          deriv (fun s ↦ ψ s x) t₀) := fun x ↦ by
    have hdψ := ((cd_time (hψ.of_le (m := 1) (by norm_num)) x).differentiable
      (by simp) t₀).hasDerivAt
    have htot := (((hasDerivAt_laplacian_space_of_contDiff_uncurry hψ3 t₀ x).const_mul (-ε)).add
      (((hasDerivAt_doubleWellDeriv (ψ t₀ x)).comp t₀ hdψ).div_const ε)).pow 2
    change HasDerivAt (fun s ↦ phaseCurvature ε (ψ s) x ^ 2) _ t₀ at htot
    rw [htot.deriv]; dsimp only [Pi.add_apply, Function.comp_apply]; rw [← phaseCurvature_def]
    field_simp [hε]; ring
  have hgn_c := cont_outNormal hρ_cd
  have hgreen2 := greenSecondIdentity_outwardNormal hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hfi_t₀ hdt_cd
  have hs1 : Integrable (fun x ↦ deriv (fun s ↦ ψ s x) t₀ *
      normalDeriv ρ (phaseCurvature ε (ψ t₀)) x) (TauCeti.PDE.surfaceMeasure Ω) :=
    iSurf_mul hd hΩ hdt_cd.continuous
      ((cont_grad (hfi_t₀.of_le (m := 1) (by norm_num))).inner hgn_c)
  have hs2 : Integrable (fun x ↦ phaseCurvature ε (ψ t₀) x *
      normalDeriv ρ (fun y ↦ deriv (fun s ↦ ψ s y) t₀) x) (TauCeti.PDE.surfaceMeasure Ω) :=
    iSurf_mul hd hΩ hfi_t₀.continuous
      ((cont_grad (hdt_cd.of_le (m := 1) (by norm_num))).inner hgn_c)
  rw [integral_sub hs1 hs2, surf_zero_of_fr
      (g := fun x ↦ phaseCurvature ε (ψ t₀) x * normalDeriv ρ (fun y ↦ deriv (fun s ↦ ψ s y) t₀) x)
      fun x hx ↦ by rw [hbd_f x hx, zero_mul], sub_zero] at hgreen2
  have hi_lap := iOn_mul hΩ hdt_cd.continuous_laplacian hfi_t₀.continuous
  have hi_lap' := iOn_mul hΩ hfi_t₀.continuous_laplacian hdt_cd.continuous
  have hi_dw : IntegrableOn (fun x ↦ (doubleWellDeriv₂ (ψ t₀ x) / ε ^ 2) *
      phaseCurvature ε (ψ t₀) x * deriv (fun s ↦ ψ s x) t₀) Ω :=
    iOn_c hΩ (((((contDiff_doubleWellDeriv₂ (k := 0)).continuous.comp
      (cd_space (hψ.of_le (m := 1) (by norm_num)) t₀).continuous).div_const
        (ε ^ 2)).mul hfi_t₀.continuous).mul hdt_cd.continuous)
  rw [setInt_sub hi_lap' hi_lap] at hgreen2
  have hbend_eq : -(∫ x in Ω, Laplacian.laplacian (phaseCurvature ε (ψ t₀)) x *
      deriv (fun s ↦ ψ s x) t₀) + ∫ x in Ω, (doubleWellDeriv₂ (ψ t₀ x) / ε ^ 2) *
      phaseCurvature ε (ψ t₀) x * deriv (fun s ↦ ψ s x) t₀ =
      ∫ x in Ω, bendingVariation ε (ψ t₀) x * deriv (fun s ↦ ψ s x) t₀ := by
    have h1 : IntegrableOn (fun x ↦ -(Laplacian.laplacian (phaseCurvature ε (ψ t₀)) x *
        deriv (fun s ↦ ψ s x) t₀)) Ω := hi_lap'.neg
    rw [show -(∫ x in Ω, Laplacian.laplacian (phaseCurvature ε (ψ t₀)) x *
        deriv (fun s ↦ ψ s x) t₀) = ∫ x in Ω, -(Laplacian.laplacian (phaseCurvature ε (ψ t₀)) x *
        deriv (fun s ↦ ψ s x) t₀) from (integral_neg _).symm, ← setInt_add h1 hi_dw]
    exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ by rw [bendingVariation_def]; ring
  have hfsq_cd : ContDiff ℝ 1 (Function.uncurry fun t x ↦ phaseCurvature ε (ψ t) x ^ 2) :=
    hf_cd.pow 2
  refine (hasDerivAt_setIntegral_of_contDiff hΩ.isOpen hΩ.isBounded hfsq_cd t₀).congr_deriv ?_
  have h_neg_lap : IntegrableOn (fun x ↦ -Laplacian.laplacian (fun y ↦ deriv (fun s ↦ ψ s y) t₀) x *
      phaseCurvature ε (ψ t₀) x) Ω :=
    hi_lap.neg.congr_fun (fun _ _ ↦ by dsimp only [Pi.neg_apply]; ring) hΩ.isOpen.measurableSet
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ hpt x, integral_const_mul,
    setInt_add h_neg_lap hi_dw,
    show (∫ x in Ω, -Laplacian.laplacian (fun y ↦ deriv (fun s ↦ ψ s y) t₀) x *
        phaseCurvature ε (ψ t₀) x) = -(∫ x in Ω,
        Laplacian.laplacian (fun y ↦ deriv (fun s ↦ ψ s y) t₀) x * phaseCurvature ε (ψ t₀) x) from
      by rw [← integral_neg]; exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun _ _ ↦ by ring,
    show (∫ x, normalDeriv ρ (phaseCurvature ε (ψ t₀)) x * deriv (fun s ↦ ψ s x) t₀
        ∂(TauCeti.PDE.surfaceMeasure Ω)) = ∫ x, deriv (fun s ↦ ψ s x) t₀ *
        normalDeriv ρ (phaseCurvature ε (ψ t₀)) x ∂(TauCeti.PDE.surfaceMeasure Ω) from
      integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)]
  congr 1; linarith [hgreen2, hbend_eq]

/-- **Cell and wall free-energy rate identity (`\eqref{mut}`, lines 594–601)**:
$\frac{d}{dt}(\mathcal{E}_{cell} + \mathcal{E}_w)(t_0) = \frac{1}{Re}\sum_i \int_\Omega \mu_i
\partial_t \phi_i\,d\mathbf{x} + \frac{1}{Re}\sum_i \int_{\partial\Omega} L(\phi_i)
\partial_t \phi_i\,ds$. -/
theorem hasDerivAt_cellAndWallEnergy
    (hflow : IsContinuousPhaseFieldFlow Ω ρ Re ε M_φ κ_B M_s α q₁ q₂ qw₁ qw₂ ξ κ l_s
      S₀ φw η u P φ μ lam) (t₀ : ℝ) :
    HasDerivAt
      (fun t ↦ cellEnergy Ω Re ε κ_B M_s α q₁ q₂ S₀ (fun i ↦ φ i t) +
        wallEnergy Ω Re α qw₁ qw₂ φw (fun i ↦ φ i t))
      ((1 / Re) * (∑ i : Fin N, ∫ x in Ω, μ i t₀ x * deriv (fun s ↦ φ i s x) t₀) +
        (1 / Re) * ∑ i : Fin N, ∫ x,
          boundaryChemicalPotential Ω ρ ε κ_B M_s (S₀ i) (φ i t₀) x *
            deriv (fun s ↦ φ i s x) t₀ ∂(TauCeti.PDE.surfaceMeasure Ω)) t₀ := by
  obtain ⟨hd, hΩ, hρ_cd, hρ_pos, hρ_zero, hρ_norm, hRe, hε, hS₀, hφw, _, _, _, hφ, _, _,
    _, _, _, hmu_eq, _, _, _, _, hbd_f, _, _⟩ := hflow
  have hRe_ne : Re ≠ 0 := hRe.ne'; have hgn_c := cont_outNormal hρ_cd
  have hdt_c := fun i ↦ (contDiff_timeDeriv_of_contDiff_uncurry (k := 1)
    ((hφ i).of_le (m := 2) (by norm_num)) t₀).continuous
  have hφi1 := fun i ↦ (cd_space (hφ i) t₀).of_le (m := 1) (by norm_num)
  have hsurf_pen : ∀ i : Fin N, HasDerivAt
      (fun t ↦ (surfaceAreaFunctional Ω ε (φ i t) - S₀ i) ^ 2 / (2 * Re * S₀ i))
      (((surfaceAreaFunctional Ω ε (φ i t₀) - S₀ i) / (Re * S₀ i)) *
        ((∫ x in Ω, phaseCurvature ε (φ i t₀) x * deriv (fun s ↦ φ i s x) t₀) +
          ∫ x, ε * normalDeriv ρ (φ i t₀) x * deriv (fun s ↦ φ i s x) t₀
            ∂(TauCeti.PDE.surfaceMeasure Ω))) t₀ := fun i ↦ by
    have hS := hasDerivAt_surfaceAreaFunctional hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm
      ε ((hφ i).of_le (m := 2) (by norm_num)) t₀
    refine (((hS.sub_const (S₀ i)).pow 2).div_const (2 * Re * S₀ i)).congr_deriv ?_
    have hSi_ne := hS₀ i; field_simp [hRe_ne, hSi_ne]; ring
  have hinter : HasDerivAt (fun t ↦ ∫ x in Ω, multiInteraction q₁ q₂ (fun i ↦ φ i t x))
      (∑ i : Fin N, ∫ x in Ω, multiInteractionPartial q₁ q₂ (fun j ↦ φ j t₀ x) i *
        deriv (fun s ↦ φ i s x) t₀) t₀ := by
    have hH_cd : ContDiff ℝ 1
        (Function.uncurry fun t x ↦ multiInteraction q₁ q₂ (fun i ↦ φ i t x)) := by
      simp only [multiInteraction_def]
      exact contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
        cd_pair q₁ q₂ ((hφ i).of_le (m := 1) (by norm_num)) ((hφ j).of_le (m := 1) (by norm_num)))
    refine (hasDerivAt_setIntegral_of_contDiff hΩ.isOpen hΩ.isBounded hH_cd t₀).congr_deriv ?_
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦
      (hasDerivAt_multiInteraction fun i ↦
        ((cd_time ((hφ i).of_le (m := 1) (by norm_num)) x).differentiable
          (by simp) t₀).hasDerivAt).deriv]
    exact integral_finsetSum
      (f := fun i x ↦ multiInteractionPartial q₁ q₂ (fun j ↦ φ j t₀ x) i *
        deriv (fun s ↦ φ i s x) t₀)
      Finset.univ fun i _ ↦ iOn_mul hΩ
        (cont_multiPartial q₁ q₂ (fun j ↦ (hφi1 j).continuous) i) (hdt_c i)
  have hwall_i : ∀ i : Fin N,
      HasDerivAt (fun t ↦ ∫ x in Ω, pairInteraction qw₁ qw₂ (φ i t x) (φw x))
        (∫ x in Ω, pairInteractionDeriv₁ qw₁ qw₂ (φ i t₀ x) (φw x) *
          deriv (fun s ↦ φ i s x) t₀) t₀ := fun i ↦ by
    have hi := (hφ i).of_le (m := 1) (by norm_num)
    have hfw_cd : ContDiff ℝ 1
        (Function.uncurry fun t x ↦ pairInteraction qw₁ qw₂ (φ i t x) (φw x)) :=
      cd_pair qw₁ qw₂ hi (hφw.comp contDiff_snd)
    refine (hasDerivAt_setIntegral_of_contDiff hΩ.isOpen hΩ.isBounded hfw_cd t₀).congr_deriv ?_
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
    have hc := (hasDerivAt_pairInteraction_left qw₁ qw₂ (φ i t₀ x) (φw x)).comp t₀
      ((cd_time hi x).differentiable (by simp) t₀).hasDerivAt
    change HasDerivAt (fun s ↦ pairInteraction qw₁ qw₂ (φ i s x) (φw x)) _ t₀ at hc
    exact hc.deriv
  have htot :=
    ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        hasDerivAt_bending_sq hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hε (hφ i) t₀
          (hbd_f t₀ i)).const_mul (κ_B / (2 * Re * ε))).add
      ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hsurf_pen i).const_mul M_s) |>.add
      (hinter.const_mul (α / Re)) |>.add
      ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hwall_i i).const_mul (α / Re))
  refine htot.congr_deriv ?_
  have hvol_merge :
      (κ_B / (2 * Re * ε)) * ∑ i : Fin N, (2 * ε) *
        (∫ x in Ω, bendingVariation ε (φ i t₀) x * deriv (fun s ↦ φ i s x) t₀) +
      M_s * ∑ i : Fin N, ((surfaceAreaFunctional Ω ε (φ i t₀) - S₀ i) / (Re * S₀ i)) *
        (∫ x in Ω, phaseCurvature ε (φ i t₀) x * deriv (fun s ↦ φ i s x) t₀) +
      (α / Re) * ∑ i : Fin N, (∫ x in Ω, multiInteractionPartial q₁ q₂
        (fun j ↦ φ j t₀ x) i * deriv (fun s ↦ φ i s x) t₀) +
      (α / Re) * ∑ i : Fin N, (∫ x in Ω, pairInteractionDeriv₁ qw₁ qw₂
        (φ i t₀ x) (φw x) * deriv (fun s ↦ φ i s x) t₀) =
      (1 / Re) * ∑ i : Fin N, ∫ x in Ω, μ i t₀ x * deriv (fun s ↦ φ i s x) t₀ := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfi_t₀ := contDiff_phaseCurvature (k := 2) ε (cd_space (hφ i) t₀)
    have h1 : IntegrableOn (fun x ↦ κ_B / (2 * Re * ε) * 2 * ε *
        (-Laplacian.laplacian (phaseCurvature ε (φ i t₀)) x +
          doubleWellDeriv₂ (φ i t₀ x) / ε ^ 2 * phaseCurvature ε (φ i t₀) x) *
        deriv (fun s ↦ φ i s x) t₀) Ω :=
      iOn_c hΩ ((continuous_const.mul (hfi_t₀.continuous_laplacian.neg.add
        ((((contDiff_doubleWellDeriv₂ (k := 0)).continuous.comp
          (hφi1 i).continuous).div_const (ε ^ 2)).mul hfi_t₀.continuous))).mul (hdt_c i))
    have h2 := iOn_cmul hΩ
      (M_s * ((surfaceAreaFunctional Ω ε (φ i t₀) - S₀ i) / (Re * S₀ i))) hfi_t₀.continuous
        (hdt_c i)
    have h3 := iOn_cmul hΩ (α / Re) (cont_multiPartial q₁ q₂
      (fun j ↦ (hφi1 j).continuous) i) (hdt_c i)
    have h4 := iOn_cmul hΩ (α / Re) (cont_pairDeriv₁ qw₁ qw₂ (hφi1 i).continuous hφw.continuous)
      (hdt_c i)
    simp_rw [← integral_const_mul, ← mul_assoc, bendingVariation_def]
    have hsum_int :
        (∫ x in Ω, κ_B / (2 * Re * ε) * 2 * ε *
          (-Laplacian.laplacian (phaseCurvature ε (φ i t₀)) x +
            doubleWellDeriv₂ (φ i t₀ x) / ε ^ 2 * phaseCurvature ε (φ i t₀) x) *
          deriv (fun s ↦ φ i s x) t₀) +
        (∫ x in Ω, M_s * ((surfaceAreaFunctional Ω ε (φ i t₀) - S₀ i) / (Re * S₀ i)) *
          phaseCurvature ε (φ i t₀) x * deriv (fun s ↦ φ i s x) t₀) +
        (∫ x in Ω, α / Re * multiInteractionPartial q₁ q₂ (fun j ↦ φ j t₀ x) i *
          deriv (fun s ↦ φ i s x) t₀) +
        (∫ x in Ω, α / Re * pairInteractionDeriv₁ qw₁ qw₂ (φ i t₀ x) (φw x) *
          deriv (fun s ↦ φ i s x) t₀) =
        ∫ x in Ω, (κ_B / (2 * Re * ε) * 2 * ε *
          (-Laplacian.laplacian (phaseCurvature ε (φ i t₀)) x +
            doubleWellDeriv₂ (φ i t₀ x) / ε ^ 2 * phaseCurvature ε (φ i t₀) x) *
          deriv (fun s ↦ φ i s x) t₀ +
          M_s * ((surfaceAreaFunctional Ω ε (φ i t₀) - S₀ i) / (Re * S₀ i)) *
            phaseCurvature ε (φ i t₀) x * deriv (fun s ↦ φ i s x) t₀ +
          α / Re * multiInteractionPartial q₁ q₂ (fun j ↦ φ j t₀ x) i *
            deriv (fun s ↦ φ i s x) t₀ +
          α / Re * pairInteractionDeriv₁ qw₁ qw₂ (φ i t₀ x) (φw x) *
            deriv (fun s ↦ φ i s x) t₀) := by
      rw [← setInt_add h1 h2, ← setInt_add (iOn_add h1 h2) h3,
        ← setInt_add (iOn_add (iOn_add h1 h2) h3) h4]
    rw [hsum_int]
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
    rw [hmu_eq t₀ i x hx, bendingVariation_def]; have hSi_ne := hS₀ i
    field_simp [hRe_ne, hε, hSi_ne]
  have hsurf_merge :
      (κ_B / (2 * Re * ε)) * ∑ i : Fin N, (2 * ε) *
        (∫ x, normalDeriv ρ (phaseCurvature ε (φ i t₀)) x * deriv (fun s ↦ φ i s x) t₀
          ∂(TauCeti.PDE.surfaceMeasure Ω)) +
      M_s * ∑ i : Fin N, ((surfaceAreaFunctional Ω ε (φ i t₀) - S₀ i) / (Re * S₀ i)) *
        (∫ x, ε * normalDeriv ρ (φ i t₀) x * deriv (fun s ↦ φ i s x) t₀
          ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      (1 / Re) * ∑ i : Fin N, ∫ x, boundaryChemicalPotential Ω ρ ε κ_B M_s (S₀ i) (φ i t₀) x *
        deriv (fun s ↦ φ i s x) t₀ ∂(TauCeti.PDE.surfaceMeasure Ω) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgf := cont_grad (contDiff_phaseCurvature (k := 1) ε
      ((cd_space (hφ i) t₀).of_le (m := 3) (by norm_num)))
    have hs1 : Integrable (fun x ↦ κ_B / (2 * Re * ε) * 2 * ε *
        ⟪gradient (phaseCurvature ε (φ i t₀)) x, outwardNormal ρ x⟫_ℝ *
        deriv (fun s ↦ φ i s x) t₀) (TauCeti.PDE.surfaceMeasure Ω) :=
      iSurf_c hd hΩ ((continuous_const.mul (hgf.inner hgn_c)).mul (hdt_c i))
    have hs2 : Integrable (fun x ↦
        M_s * ((surfaceAreaFunctional Ω ε (φ i t₀) - S₀ i) / (Re * S₀ i)) * ε *
        ⟪gradient (φ i t₀) x, outwardNormal ρ x⟫_ℝ *
        deriv (fun s ↦ φ i s x) t₀) (TauCeti.PDE.surfaceMeasure Ω) :=
      iSurf_c hd hΩ ((continuous_const.mul ((cont_grad (hφi1 i)).inner hgn_c)).mul (hdt_c i))
    simp_rw [← integral_const_mul, normalDeriv_def, ← mul_assoc]
    rw [← integral_add hs1 hs2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [boundaryChemicalPotential_def, normalDeriv_def, normalDeriv_def]
    have hSi_ne := hS₀ i; field_simp [hRe_ne, hε, hSi_ne]
  simp_rw [mul_add, Finset.sum_add_distrib] at hvol_merge hsurf_merge ⊢
  linarith [hvol_merge, hsurf_merge]

/-- **Membrane inextensibility / Lagrange-multiplier pairing (`\eqref{lamda}`, line 607)**:
testing $\delta_\varepsilon(\phi_i)(\mathcal{P}_i : \nabla \mathbf{u}) + \xi \varepsilon^2
\nabla \cdot (\phi_i^2 \nabla \lambda_i) = 0$ against $\frac{\lambda_i}{Re}$ under
$\partial_{\mathbf{n}}\lambda_i = 0$ on $\partial\Omega$. -/
theorem inextensibility_multiplier_pairing
    (hflow : IsContinuousPhaseFieldFlow Ω ρ Re ε M_φ κ_B M_s α q₁ q₂ qw₁ qw₂ ξ κ l_s
      S₀ φw η u P φ μ lam) (t₀ : ℝ) :
    (1 / Re) * (∑ i : Fin N, ∫ x in Ω,
        lam i t₀ x * surfaceDelta ε (φ i t₀) x *
          matContract (surfaceProj (gradient (φ i t₀) x)) (gradMat (u t₀) x)) -
      (1 / Re) * (∑ i : Fin N, ∫ x in Ω,
        ξ * ε ^ 2 * φ i t₀ x ^ 2 * ‖gradient (lam i t₀) x‖ ^ 2) = 0 := by
  obtain ⟨hd, hΩ, hρ_cd, hρ_pos, hρ_zero, hρ_norm, _, _, _, _, _, _, _, hφ, _, hlam,
    _, _, _, _, hinext, _, _, _, _, _, hbd_lam⟩ := hflow
  have hterm : ∀ i : Fin N, (∫ x in Ω, lam i t₀ x * surfaceDelta ε (φ i t₀) x *
      matContract (surfaceProj (gradient (φ i t₀) x)) (gradMat (u t₀) x)) -
      (∫ x in Ω, ξ * ε ^ 2 * φ i t₀ x ^ 2 * ‖gradient (lam i t₀) x‖ ^ 2) = 0 := fun i ↦ by
    have hφi_sq : ContDiff ℝ 1 (fun y ↦ φ i t₀ y ^ 2) :=
      ((cd_space (hφ i) t₀).of_le (m := 1) (by norm_num)).pow 2
    have hibp := integral_div_scalar_smul_gradient hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm
      hφi_sq (hlam i t₀) ((hlam i t₀).of_le (m := 1) (by norm_num))
    rw [surf_zero_of_fr fun x hx ↦ by rw [hbd_lam t₀ i x hx, mul_zero], add_zero] at hibp
    have hdiv_c := TauCeti.PDE.continuous_divVec (hφi_sq.smul
      ((InnerProductSpace.toDual ℝ (ESp d)).symm.contDiff.comp
        ((hlam i t₀).fderiv_right (m := 1) (by norm_num))))
    have hi2 : IntegrableOn (fun x ↦ ξ * ε ^ 2 *
        (TauCeti.PDE.divVec (fun y ↦ φ i t₀ y ^ 2 • gradient (lam i t₀) y) x * lam i t₀ x)) Ω :=
      (iOn_c hΩ (hdiv_c.mul (hlam i t₀).continuous)).const_mul (ξ * ε ^ 2)
    have hi1 : IntegrableOn (fun x ↦ lam i t₀ x * surfaceDelta ε (φ i t₀) x *
        matContract (surfaceProj (gradient (φ i t₀) x)) (gradMat (u t₀) x)) Ω := by
      refine hi2.neg.congr ?_
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      have h := congrArg (lam i t₀ x * ·) (hinext t₀ i x hx)
      change -(ξ * ε ^ 2 * (TauCeti.PDE.divVec _ x * lam i t₀ x)) = _; linarith
    have hvol : (∫ x in Ω, lam i t₀ x * surfaceDelta ε (φ i t₀) x *
        matContract (surfaceProj (gradient (φ i t₀) x)) (gradMat (u t₀) x) +
        ξ * ε ^ 2 * (TauCeti.PDE.divVec (fun y ↦ φ i t₀ y ^ 2 • gradient (lam i t₀) y) x *
          lam i t₀ x)) = 0 := by
      rw [setIntegral_congr_fun hΩ.isOpen.measurableSet (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
        linear_combination lam i t₀ x * hinext t₀ i x hx, integral_zero]
    rw [integral_add hi1 hi2, integral_const_mul, hibp] at hvol
    have hnorm_eq : (∫ x in Ω, φ i t₀ x ^ 2 * ⟪gradient (lam i t₀) x, gradient (lam i t₀) x⟫_ℝ) =
        ∫ x in Ω, φ i t₀ x ^ 2 * ‖gradient (lam i t₀) x‖ ^ 2 :=
      setIntegral_congr_fun hΩ.isOpen.measurableSet fun _ _ ↦ by
        rw [real_inner_self_eq_norm_sq]
    rw [hnorm_eq] at hvol
    rw [show (∫ x in Ω, ξ * ε ^ 2 * φ i t₀ x ^ 2 * ‖gradient (lam i t₀) x‖ ^ 2) =
        ξ * ε ^ 2 * ∫ x in Ω, φ i t₀ x ^ 2 * ‖gradient (lam i t₀) x‖ ^ 2 from by
      rw [← integral_const_mul]; exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun _ _ ↦ by
        ring]
    linarith
  rw [← mul_sub, ← Finset.sum_sub_distrib]; simp_rw [hterm, Finset.sum_const_zero, mul_zero]

/-- **Theorem 2.1 (`\label{thm:edp}`, Eq. `\eqref{energye3}`)**:
along any smooth solution of `\eqref{sys_nd}`–`\eqref{bd_nd}`,
$\frac{d}{dt}\mathcal{E}_{total}(t_0) = -\mathcal{D}_{cont}(t_0)$. -/
theorem hasDerivAt_continuousTotalEnergy
    (hflow : IsContinuousPhaseFieldFlow Ω ρ Re ε M_φ κ_B M_s α q₁ q₂ qw₁ qw₂ ξ κ l_s
      S₀ φw η u P φ μ lam) (t₀ : ℝ) :
    HasDerivAt
      (fun t ↦ continuousTotalEnergy Ω Re ε κ_B M_s α q₁ q₂ qw₁ qw₂ S₀ φw (u t)
        (fun i ↦ φ i t))
      (-continuousDissipation Ω ρ Re ε M_φ ξ κ l_s η (u t₀) (fun i ↦ φ i t₀)
        (fun i y ↦ deriv (fun s ↦ φ i s y) t₀) (fun i ↦ μ i t₀) (fun i ↦ lam i t₀)) t₀ := by
  have hkin := hasDerivAt_kineticEnergy hflow t₀; have hcw := hasDerivAt_cellAndWallEnergy hflow t₀
  have hch := cahnHilliard_chemical_pairing hflow t₀
  have hlam := inextensibility_multiplier_pairing hflow t₀
  obtain ⟨hd, hΩ, hρ_cd, _, _, _, _, _, _, _, _, hu, _, hφ, _, _,
    _, _, _, _, _, _, _, hbd_dyn, _, _, _⟩ := hflow
  have hsum := hkin.add hcw
  rw [show ((fun t ↦ kineticEnergy Ω (u t)) + fun t ↦
      (cellEnergy Ω Re ε κ_B M_s α q₁ q₂ S₀ (fun i ↦ φ i t) +
        wallEnergy Ω Re α qw₁ qw₂ φw (fun i ↦ φ i t))) =
      fun t ↦ continuousTotalEnergy Ω Re ε κ_B M_s α q₁ q₂ qw₁ qw₂ S₀ φw (u t)
        (fun i ↦ φ i t) from by
    ext t; dsimp only [Pi.add_apply]; rw [continuousTotalEnergy_def]; ring] at hsum
  refine hsum.congr_deriv ?_
  have hcap_ch : (1 / Re) * (∑ i : Fin N, ∫ x in Ω, μ i t₀ x *
      ⟪gradient (φ i t₀) x, u t₀ x⟫_ℝ) +
      (1 / Re) * (∑ i : Fin N, ∫ x in Ω, μ i t₀ x * deriv (fun s ↦ φ i s x) t₀) =
      -(1 / Re) * M_φ * ∑ i : Fin N, ∫ x in Ω, ‖gradient (μ i t₀) x‖ ^ 2 := by
    rw [show (∑ i : Fin N, ∫ x in Ω, μ i t₀ x * ⟪gradient (φ i t₀) x, u t₀ x⟫_ℝ) =
        ∑ i : Fin N, ∫ x in Ω, ⟪u t₀ x, gradient (φ i t₀) x⟫_ℝ * μ i t₀ x from
      Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ by
        rw [real_inner_comm]; ring,
      show (∑ i : Fin N, ∫ x in Ω, μ i t₀ x * deriv (fun s ↦ φ i s x) t₀) =
        ∑ i : Fin N, ∫ x in Ω, deriv (fun s ↦ φ i s x) t₀ * μ i t₀ x from
      Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun hΩ.isOpen.measurableSet fun _ _ ↦
        mul_comm _ _]
    linarith [hch]
  have hρ_1 := hρ_cd.of_le (m := 1) (by norm_num)
  have hut₀ := (cd_space hu t₀).of_le (m := 1) (by norm_num)
  have hbd_dyn_int : (1 / Re) * ∑ i : Fin N, ∫ x,
      boundaryChemicalPotential Ω ρ ε κ_B M_s (S₀ i) (φ i t₀) x *
        ⟪u t₀ x, surfaceGradient ρ (φ i t₀) x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω) +
      (1 / Re) * ∑ i : Fin N, ∫ x, boundaryChemicalPotential Ω ρ ε κ_B M_s (S₀ i) (φ i t₀) x *
        deriv (fun s ↦ φ i s x) t₀ ∂(TauCeti.PDE.surfaceMeasure Ω) =
      -((1 / Re) * κ * ∑ i : Fin N, ∫ x, materialDerivBoundary ρ (u t₀)
        (fun y ↦ deriv (fun s ↦ φ i s y) t₀) (φ i t₀) x ^ 2
        ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin N,
        (∫ x, boundaryChemicalPotential Ω ρ ε κ_B M_s (S₀ i) (φ i t₀) x *
            ⟪u t₀ x, surfaceGradient ρ (φ i t₀) x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) +
          (∫ x, boundaryChemicalPotential Ω ρ ε κ_B M_s (S₀ i) (φ i t₀) x *
            deriv (fun s ↦ φ i s x) t₀ ∂(TauCeti.PDE.surfaceMeasure Ω)) =
        -κ * ∫ x, materialDerivBoundary ρ (u t₀) (fun y ↦ deriv (fun s ↦ φ i s y) t₀) (φ i t₀) x ^ 2
          ∂(TauCeti.PDE.surfaceMeasure Ω) := fun i ↦ by
      have hL := cont_bdChem (Ω := Ω) ε κ_B M_s (S₀ i) hρ_1
        ((cd_space (hφ i) t₀).of_le (m := 3) (by norm_num))
      rw [← integral_add (iSurf_mul hd hΩ hL (hut₀.continuous.inner
          (cont_surfGrad hρ_1 ((cd_space (hφ i) t₀).of_le (m := 1) (by norm_num)))))
          (iSurf_mul hd hΩ hL (contDiff_timeDeriv_of_contDiff_uncurry (k := 1)
            ((hφ i).of_le (m := 2) (by norm_num)) t₀).continuous), ← integral_const_mul (-κ)]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
      have hL_eq : boundaryChemicalPotential Ω ρ ε κ_B M_s (S₀ i) (φ i t₀) x =
          -κ * materialDerivBoundary ρ (u t₀) (fun y ↦ deriv (fun s ↦ φ i s y) t₀) (φ i t₀) x := by
        linarith [hbd_dyn t₀ i x hx]
      rw [hL_eq, materialDerivBoundary_def]; ring
    simp_rw [hterm, ← Finset.mul_sum]; ring
  rw [continuousDissipation_def, show ξ * ∑ i : Fin N, ∫ x in Ω, ε ^ 2 * φ i t₀ x ^ 2 *
      ‖gradient (lam i t₀) x‖ ^ 2 = ∑ i : Fin N, ∫ x in Ω, ξ * ε ^ 2 * φ i t₀ x ^ 2 *
      ‖gradient (lam i t₀) x‖ ^ 2 from by simp_rw [Finset.mul_sum, ← integral_const_mul, mul_assoc]]
  simp only [mul_add, mul_sub, mul_neg, neg_mul, mul_assoc] at hcap_ch hlam hbd_dyn_int ⊢
  linarith [hcap_ch, hlam, hbd_dyn_int]

/-- **Nonnegativity of the continuous dissipation rate**: when $Re > 0$, $\eta \ge 0$ in
$\Omega$, and $\mathcal{M}, \xi, \kappa, l_s \ge 0$, every term in `continuousDissipation` is
nonnegative. -/
theorem continuousDissipation_nonneg (hΩ_meas : MeasurableSet Ω)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ φ_t μ lam : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hRe : 0 < Re) (hM : 0 ≤ M_φ) (hξ : 0 ≤ ξ) (hκ : 0 ≤ κ) (hls : 0 ≤ l_s)
    (hη : ∀ x ∈ Ω, 0 ≤ η x) :
    0 ≤ continuousDissipation Ω ρ Re ε M_φ ξ κ l_s η u φ φ_t μ lam := by
  rw [continuousDissipation_def]
  refine mul_nonneg (one_div_nonneg.mpr hRe.le)
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_)
  · exact setIntegral_nonneg hΩ_meas fun x hx ↦
      mul_nonneg (mul_nonneg zero_le_two (hη x hx)) (matContract_self_nonneg (symmGradMat u x))
  · exact mul_nonneg hM (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  · exact mul_nonneg hξ (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
  · exact mul_nonneg hκ (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  · exact mul_nonneg (inv_nonneg.mpr hls) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Monotone energy decay corollary of Theorem 2.1**:
under nonnegative physical dissipation parameters ($Re > 0$, $\eta \ge 0$,
$\mathcal{M}, \xi, \kappa, l_s \ge 0$), the time derivative of `continuousTotalEnergy` is
nonpositive. -/
theorem hasDerivAt_continuousTotalEnergy_nonpos
    (hflow : IsContinuousPhaseFieldFlow Ω ρ Re ε M_φ κ_B M_s α q₁ q₂ qw₁ qw₂ ξ κ l_s
      S₀ φw η u P φ μ lam)
    (hM : 0 ≤ M_φ) (hξ : 0 ≤ ξ) (hκ : 0 ≤ κ) (hls : 0 ≤ l_s)
    (hη : ∀ x ∈ Ω, 0 ≤ η x) (t₀ : ℝ) :
    deriv (fun t ↦ continuousTotalEnergy Ω Re ε κ_B M_s α q₁ q₂ qw₁ qw₂ S₀ φw (u t)
      (fun i ↦ φ i t)) t₀ ≤ 0 := by
  rw [(hasDerivAt_continuousTotalEnergy hflow t₀).deriv]
  exact neg_nonpos.mpr (continuousDissipation_nonneg hflow.2.1.isOpen.measurableSet
    hflow.2.2.2.2.2.2.1 hM hξ hκ hls hη)

end FlowResults

/-! ### Joint Non-Vacuity Witness and Cahn–Hilliard Sign Counterexample -/

section NonVacuityAndCounterexample

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma ball_defining_function_props :
    let Ω : Set E2 := Metric.ball 0 1
    let ρ : E2 → ℝ := fun x ↦ (1 - ‖x‖ ^ 2) / 2
    TauCeti.PDE.IsSmoothBoundedDomain Ω ∧ ContDiff ℝ ∞ ρ ∧
    (∀ x ∈ Ω, 0 < ρ x) ∧ (∀ x ∈ frontier Ω, ρ x = 0) ∧
    (∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1) ∧ (∀ x ∈ frontier Ω, ‖x‖ = 1) ∧
    (∀ x : E2, gradient (fun y ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x) := by
  intro Ω ρ
  have hΩ := TauCeti.PDE.isSmoothBoundedDomain_ball (0 : E2) zero_lt_one
  have hnsq : ContDiff ℝ ∞ (fun x : E2 ↦ ‖x‖ ^ 2) := cd_norm_sq contDiff_id
  have hfr_eq : ∀ x ∈ frontier Ω, ‖x‖ = 1 := fun x hx ↦ by
    have hcl : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using
      Metric.closure_ball_subset_closedBall (x := (0 : E2)) (ε := 1) hx.1
    have hnot : ¬ ‖x‖ < 1 := fun hlt ↦
      hx.2 (hΩ.isOpen.interior_eq.symm ▸ (by simpa [Ω, Metric.mem_ball] using hlt))
    linarith
  have hgrad_nsq : ∀ x : E2, gradient (fun y ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x :=
    fun x ↦ by simpa only [sub_zero] using TauCeti.gradient_norm_sq_sub 0 x
  have hgrad_ρ : ∀ x : E2, gradient ρ x = -x := fun x ↦ by
    have h1 : HasGradientAt (fun y : E2 ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
      rw [← hgrad_nsq x]; exact (hnsq.differentiable (by simp) x).hasGradientAt
    have hdiv := ((hasFDerivAt_const (1 : ℝ) x).fun_sub
      (hasGradientAt_iff_hasFDerivAt.mp h1)).const_mul (1 / 2 : ℝ)
    rw [show (fun y : E2 ↦ (1 / 2 : ℝ) * (1 - ‖y‖ ^ 2)) = ρ from
      funext fun y ↦ by dsimp [ρ]; ring] at hdiv
    exact (hasGradientAt_iff_hasFDerivAt.mpr (hdiv.congr_fderiv (by
      ext v; simp [InnerProductSpace.toDual_apply_apply]))).gradient
  refine ⟨hΩ, (contDiff_const.sub hnsq).div_const 2, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_, hfr_eq, hgrad_nsq⟩
  · have hlt : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball] using hx
    have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    change 0 < (1 - ‖x‖ ^ 2) / 2; linarith
  · change (1 - ‖x‖ ^ 2) / 2 = 0; rw [hfr_eq x hx]; norm_num
  · rw [hgrad_ρ x, norm_neg, hfr_eq x hx]

private lemma const_grad_zero (c : ℝ) (x : E2) : gradient (fun _ : E2 ↦ c) x = 0 := by
  apply WithLp.ofLp_injective; ext i; change (gradient (fun _ ↦ c) x).ofLp i = 0; simp [gradient]

private lemma const_lap_zero (c : ℝ) (x : E2) : Laplacian.laplacian (fun _ : E2 ↦ c) x = 0 := by
  rw [← TauCeti.PDE.divVec_gradient_eq_laplacian (contDiff_const.contDiffAt (x := x)),
    show gradient (fun _ : E2 ↦ c) = fun _ ↦ 0 from funext (const_grad_zero c),
    TauCeti.PDE.divVec_eq_sum_single (differentiableAt_const 0)]; simp

/-- **Joint non-vacuity witness for `IsContinuousPhaseFieldFlow`**:
on the open unit disc $\Omega = B(0, 1) \subset \mathbb{R}^2$ with $\rho(x) = (1 - \|x\|^2)/2$,
the quiescent equilibrium $\mathbf{u} = 0$, $\phi_i = \phi_w = -1$, $\mu_i = \lambda_i = 0$,
$P = 0$, $\eta = 1$ satisfies every PDE and boundary condition simultaneously. -/
theorem isContinuousPhaseFieldFlow_quiescent_witness {N : ℕ}
    {Re ε M_φ κ_B M_s α q₁ q₂ qw₁ qw₂ ξ κ l_s : ℝ}
    (hRe : 0 < Re) (hε : ε ≠ 0) {S₀ : Fin N → ℝ} (hS₀ : ∀ i : Fin N, S₀ i ≠ 0) :
    IsContinuousPhaseFieldFlow
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun x ↦ (1 - ‖x‖ ^ 2) / 2)
      Re ε M_φ κ_B M_s α q₁ q₂ qw₁ qw₂ ξ κ l_s S₀
      (fun _ ↦ -1) (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ _ ↦ -1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) := by
  obtain ⟨hΩ, hρ_cd, hρ_pos, hρ_zero, hρ_norm, _, _⟩ := ball_defining_function_props
  have hf_zero : ∀ x : E2, phaseCurvature ε (fun _ : E2 ↦ -1) x = 0 := fun x ↦ by
    rw [phaseCurvature_def, const_lap_zero (-1) x, doubleWellDeriv_neg_one]; ring
  have hg_zero : ∀ x : E2, bendingVariation ε (fun _ : E2 ↦ -1) x = 0 := fun x ↦ by
    rw [bendingVariation_def, show phaseCurvature ε (fun _ : E2 ↦ -1) = fun _ ↦ 0 from
      funext hf_zero, const_lap_zero 0 x]; ring
  have hL_zero : ∀ (i : Fin N) (x : E2), boundaryChemicalPotential (Metric.ball 0 1)
      (fun y ↦ (1 - ‖y‖ ^ 2) / 2) ε κ_B M_s (S₀ i) (fun _ ↦ -1) x = 0 := fun i x ↦ by
    rw [boundaryChemicalPotential_def, show phaseCurvature ε (fun _ : E2 ↦ -1) = fun _ ↦ 0 from
      funext hf_zero, normalDeriv_def, normalDeriv_def, const_grad_zero 0 x,
      const_grad_zero (-1) x]; simp
  have hmd0 : ∀ (M : E2 → Matrix (Fin 2) (Fin 2) ℝ) (x : E2),
      (∀ y j k, M y j k = 0) → matDiv M x = 0 := fun M x hM ↦ by
    apply WithLp.ofLp_injective; ext j; simp [matDiv_apply, hM]
  refine ⟨by decide, hΩ, hρ_cd, hρ_pos, hρ_zero, hρ_norm, hRe, hε, hS₀,
    contDiff_const, contDiff_const, contDiff_const, fun _ ↦ contDiff_const,
    fun _ ↦ contDiff_const, fun _ _ ↦ contDiff_const, fun _ _ ↦ contDiff_const,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x _
    have hmd_visc : matDiv (fun y ↦ (2 : ℝ) • symmGradMat (fun _ : E2 ↦ (0 : E2)) y) x = 0 :=
      hmd0 _ x (fun _ j k ↦ by simp [symmGradMat_apply, gradMat_apply])
    have hmd_zero : matDiv (fun _ : E2 ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) x = 0 :=
      hmd0 _ x (fun _ _ _ ↦ rfl)
    simp [deriv_const, hmd_visc, hmd_zero, const_grad_zero (-1) x,
      TauCeti.PDE.directionalConvection_apply]
  · intro t x _; rw [TauCeti.PDE.divVec_eq_sum_single (differentiableAt_const (0 : E2))]; simp
  · intro t i x _; simp
  · intro t i x _; rw [hg_zero x, hf_zero x, multiInteractionPartial_def]
    simp [show ∀ a b : ℝ, pairInteractionDeriv₁ a b (-1) (-1) = 0 from fun a b ↦ by
      rw [pairInteractionDeriv₁_def]; ring]
  · intro t i x _; dsimp only
    rw [surfaceDelta_def, const_grad_zero (-1) x, show (fun y : E2 ↦
        (-1 : ℝ) ^ 2 • gradient (fun _ : E2 ↦ (0 : ℝ)) y) = fun _ ↦ 0 from funext fun _ ↦ by simp,
      TauCeti.PDE.divVec_eq_sum_single (differentiableAt_const 0)]; simp
  · intro t x _; simp
  · intro t x _; dsimp only
    have hmv : matMulVec ((2 * (1 : ℝ)) • symmGradMat (fun _ : E2 ↦ (0 : E2)) x +
        ∑ i : Fin N, (0 : ℝ) • (surfaceDelta ε (fun _ : E2 ↦ (-1 : ℝ)) x •
          surfaceProj (gradient (fun _ : E2 ↦ (-1 : ℝ)) x)))
        (outwardNormal (fun y ↦ (1 - ‖y‖ ^ 2) / 2) x) = 0 := by
      apply WithLp.ofLp_injective; ext j; simp [matMulVec_apply, symmGradMat_apply, gradMat_apply]
    rw [tangentialPart_def, tangentialPart_def, hmv]; simp [hL_zero]
  · intro t i x _; rw [hL_zero i x, materialDerivBoundary_def]; simp
  · intro t i x _; exact hf_zero x
  · intro t i x _; rw [normalDeriv_def, const_grad_zero 0 x, inner_zero_left]
  · intro t i x _; rw [normalDeriv_def, const_grad_zero 0 x, inner_zero_left]

/-- **Sign-discrepancy counterexample for Eq. `\eqref{sys_nd}` (line 519) vs. Eq. `\eqref{phit1}`
(line 589)**: using $-\mathcal{M}\Delta\mu_i$ reverses the sign in `\eqref{phit1}` to
$+\frac{\mathcal{M}}{Re}\sum_i \int_\Omega \|\nabla\mu_i\|^2\,d\mathbf{x}$, and strictly violates
`\eqref{phit1}` on $\Omega = B(0, 1) \subset \mathbb{R}^2$ for
$\mu_0(x) = \|x\|^2 - \frac{1}{2}\|x\|^4$, $\phi_0(t, x) = -t\,\Delta\mu_0(x)$. -/
theorem continuousCahnHilliard_sign_counterexample :
    (∀ {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
      {Re M_φ : ℝ} {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {φ_t φ μ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ},
      2 ≤ d → TauCeti.PDE.IsSmoothBoundedDomain Ω → ContDiff ℝ ∞ ρ →
      (∀ x ∈ Ω, 0 < ρ x) → (∀ x ∈ frontier Ω, ρ x = 0) →
      (∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1) →
      ContDiff ℝ 1 u → (∀ i : Fin N, ContDiff ℝ 1 (φ_t i)) →
      (∀ i : Fin N, ContDiff ℝ 2 (φ i)) → (∀ i : Fin N, ContDiff ℝ 2 (μ i)) →
      (∀ i : Fin N, ∀ x ∈ Ω,
        φ_t i x + ⟪u x, gradient (φ i) x⟫_ℝ = -M_φ * Laplacian.laplacian (μ i) x) →
      (∀ i : Fin N, ∀ x ∈ frontier Ω, normalDeriv ρ (μ i) x = 0) →
      ((1 / Re) * ∑ i : Fin N, ∫ x in Ω, φ_t i x * μ i x) +
        (1 / Re) * (∑ i : Fin N, ∫ x in Ω, ⟪u x, gradient (φ i) x⟫_ℝ * μ i x) =
        (1 / Re) * M_φ * ∑ i : Fin N, ∫ x in Ω, ‖gradient (μ i) x‖ ^ 2) ∧
    (let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
     let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 - ‖x‖ ^ 2) / 2
     let μ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 - (1 / 2 : ℝ) * (‖x‖ ^ 2) ^ 2
     let φ₀ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦ -t * Laplacian.laplacian μ₀ x
     (∀ x ∈ frontier Ω, normalDeriv ρ μ₀ x = 0) ∧
     (∀ t x, deriv (fun s ↦ φ₀ s x) t + ⟪(0 : EuclideanSpace ℝ (Fin 2)), gradient (φ₀ t) x⟫_ℝ =
       -(1 : ℝ) * Laplacian.laplacian μ₀ x) ∧
     ((1 / (1 : ℝ)) * ∫ x in Ω, deriv (fun s ↦ φ₀ s x) 0 * μ₀ x) +
       (1 / (1 : ℝ)) * (∫ x in Ω, ⟪(0 : EuclideanSpace ℝ (Fin 2)), gradient (φ₀ 0) x⟫_ℝ * μ₀ x) ≠
       -(1 / (1 : ℝ)) * (1 : ℝ) * ∫ x in Ω, ‖gradient μ₀ x‖ ^ 2) := by
  refine ⟨fun {d N Ω ρ Re M_φ u φ_t φ μ} hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu hφ_t hφ hμ
      hpde hbd ↦ by
    simpa [neg_mul] using ch_pairing_aux hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm
      Re (-M_φ) hu hφ_t hφ hμ hpde hbd, ?_⟩
  intro Ω ρ μ₀ φ₀
  obtain ⟨hΩ, hρ_cd, hρ_pos, hρ_zero, hρ_norm, hfr_eq, hgrad_normsq⟩ :=
    ball_defining_function_props
  have hnsq : ContDiff ℝ ∞ (fun x : E2 ↦ ‖x‖ ^ 2) := cd_norm_sq contDiff_id
  have hμ₀_cd : ContDiff ℝ ∞ μ₀ := hnsq.sub (contDiff_const.mul (hnsq.pow 2))
  have hgrad_μ₀ : ∀ x : E2, gradient μ₀ x = (2 - 2 * ‖x‖ ^ 2) • x := fun x ↦ by
    have h1 : HasFDerivAt (fun y : E2 ↦ ‖y‖ ^ 2)
        (InnerProductSpace.toDual ℝ E2 ((2 : ℝ) • x)) x := by
      rw [← hgrad_normsq x]; exact hasGradientAt_iff_hasFDerivAt.mp
        ((hnsq.differentiable (by simp) x).hasGradientAt)
    have h2 : HasFDerivAt μ₀ (InnerProductSpace.toDual ℝ E2 ((2 - 2 * ‖x‖ ^ 2) • x)) x := by
      refine (h1.fun_sub ((h1.pow 2).const_mul (1 / 2 : ℝ))).congr_fderiv ?_
      ext v; simp [InnerProductSpace.toDual_apply_apply]; ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr h2).gradient
  have hbd_μ₀ : ∀ x ∈ frontier Ω, normalDeriv ρ μ₀ x = 0 := fun x hx ↦ by
    rw [normalDeriv_def, hgrad_μ₀ x, hfr_eq x hx]; norm_num
  have hdt_φ₀ : ∀ t x, deriv (fun s ↦ φ₀ s x) t = -Laplacian.laplacian μ₀ x := fun t x ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ -s * Laplacian.laplacian μ₀ x)
        (-1 * Laplacian.laplacian μ₀ x) t := ((hasDerivAt_id t).neg).mul_const _
    change HasDerivAt (fun s ↦ φ₀ s x) _ _ at hd1; simpa using hd1.deriv
  refine ⟨hbd_μ₀, fun t x ↦ by simp [hdt_φ₀ t x], ?_⟩
  have hgreen := greenFirstIdentity_outwardNormal (by decide) hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    (hμ₀_cd.of_le (m := 2) (by norm_num)) (hμ₀_cd.of_le (m := 1) (by norm_num))
  rw [surf_zero_of_fr fun x hx ↦ by rw [hbd_μ₀ x hx, mul_zero], add_zero] at hgreen
  have hvol_eq : (∫ x in Ω, deriv (fun s ↦ φ₀ s x) 0 * μ₀ x) = ∫ x in Ω, ‖gradient μ₀ x‖ ^ 2 := by
    rw [show (∫ x in Ω, deriv (fun s ↦ φ₀ s x) 0 * μ₀ x) =
        -(∫ x in Ω, Laplacian.laplacian μ₀ x * μ₀ x) by
      rw [← integral_neg]; exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ by
        rw [hdt_φ₀ 0 x]; ring, hgreen, neg_neg]
    exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun _ _ ↦ real_inner_self_eq_norm_sq _
  simp only [inner_zero_left, zero_mul, integral_zero, mul_zero, add_zero, one_div, inv_one,
    one_mul, neg_mul]
  rw [hvol_eq]
  have hpos : 0 < ∫ x in Ω, ‖gradient μ₀ x‖ ^ 2 := by
    let x₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)
    have hx₀_norm : ‖x₀‖ = 1 / 2 := by simp [x₀]
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (iOn_c hΩ ((cont_grad (hμ₀_cd.of_le (m := 1) (by norm_num))).norm.pow 2)).integrable]
    refine lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ (by norm_num : (0 : ℝ) < 1 / 4))
      (measure_mono fun y hy ↦ ?_)
    have hdist : ‖y - x₀‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hy_le : ‖y‖ ≤ 3 / 4 := by have := norm_le_insert' y x₀; linarith
    have hy_ge : 1 / 4 ≤ ‖y‖ := by
      have := norm_le_insert' x₀ y; rw [norm_sub_rev] at this; linarith
    refine ⟨?_, by simp only [Metric.mem_ball, dist_zero_right]; linarith⟩
    rw [Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero, hgrad_μ₀ y,
      smul_eq_zero, not_or]
    exact ⟨by nlinarith [norm_nonneg y], fun hy0 ↦ by rw [hy0, norm_zero] at hy_ge; linarith⟩
  linarith

end NonVacuityAndCounterexample

end Papers.arxiv_2205_07190
