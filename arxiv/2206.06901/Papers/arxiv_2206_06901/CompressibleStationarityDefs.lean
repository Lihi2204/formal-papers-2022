module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey McGregor, Andy T. S. Wan,
   "Improving sampling efficacy on high dimensional distributions with thin high density regions
   using Conservative Hamiltonian Monte Carlo", arXiv:2206.06901v2,
   https://arxiv.org/abs/2206.06901, DOI: https://doi.org/10.1093/pnasnexus/pgag178. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.Leapfrog.Basic
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.WithDensity

/-!
# CHMC Acceptance Rates, Transition Kernels, and Reversible Jacobian Identities

Foundational definitions and Jacobian identities for Compressible Hamiltonian Monte Carlo (CHMC)
(`CHMC-main.tex`, Section 1 & `SI.pdf`, Section A) on Euclidean phase space
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`:

1. **Approximate Jacobian determinants, acceptance rates, and transition kernels**: truncated
   step-size expansions `chmcApproxDet` (natural order) and `chmcApproxDetReal` (real order
   $p > 0$), unclamped CHMC acceptance expressions `chmcAcceptRate`, clamped $[0, 1]$-valued
   acceptance probabilities `chmcClampedAcceptProb`, and Markov transition kernels
   `chmcTransitionKernel`.
2. **Reversible diffeomorphisms and Jacobian chain-rule identities**: global $C^1$ invertibility
   of `ProbabilityTheory.momentumFlip`-reversible maps and dimension-general Jacobian determinant
   identities (`det_fderiv_momentumFlip`, `det_fderiv_momentumFlip_comp_momentumFlip`,
   `abs_det_fderiv_momentumFlip_comp_momentumFlip`, `det_fderiv_momentumFlip_comp_mul_self`).
-/

public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2206_06901

local notation:max "PhaseSpace[" d "]" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

section CHMCAcceptanceAndApproxDet

/-- Truncated $m$-term step-size expansion
$J_m(z) = 1 + \sum_{k=0}^{m-1} c_k(z)\,\tau^{(k + 1)p}$ of the Jacobian determinant of a
compressible Hamiltonian Monte Carlo proposal map on
$\mathbb{R}^d \times \mathbb{R}^d$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def chmcApproxDet {d : ℕ} (m p : ℕ)
    (c : Fin m → PhaseSpace[d] → ℝ) (τ : ℝ) (z : PhaseSpace[d]) : ℝ :=
  1 + ∑ k : Fin m, c k z * τ ^ ((k.val + 1) * p)

/-- Definitional unfolding of `chmcApproxDet`. -/
theorem chmcApproxDet_def {d : ℕ} (m p : ℕ)
    (c : Fin m → PhaseSpace[d] → ℝ) (τ : ℝ) (z : PhaseSpace[d]) :
    chmcApproxDet m p c τ z = 1 + ∑ k : Fin m, c k z * τ ^ ((k.val + 1) * p) := rfl

@[simp, grind =]
theorem chmcApproxDet_zero_left {d : ℕ} (p : ℕ)
    (c : Fin 0 → PhaseSpace[d] → ℝ) (τ : ℝ) (z : PhaseSpace[d]) :
    chmcApproxDet 0 p c τ z = 1 := by simp [chmcApproxDet]

@[simp, grind =]
theorem chmcApproxDet_zero_step {d : ℕ} (m : ℕ) {p : ℕ} (hp : 1 ≤ p)
    (c : Fin m → PhaseSpace[d] → ℝ) (z : PhaseSpace[d]) :
    chmcApproxDet m p c 0 z = 1 := by
  rw [chmcApproxDet_def]
  have hzero : ∀ k : Fin m, c k z * (0 : ℝ) ^ ((k.val + 1) * p) = 0 := fun k ↦ by
    rw [zero_pow (Nat.mul_ne_zero (Nat.succ_ne_zero _) (by omega)), mul_zero]
  simp [hzero]

/-- Measurability of `chmcApproxDet` when every coefficient $c_k$ is measurable. -/
theorem measurable_chmcApproxDet {d m p : ℕ} {c : Fin m → PhaseSpace[d] → ℝ}
    (hc : ∀ k, Measurable (c k)) (τ : ℝ) :
    Measurable (chmcApproxDet m p c τ) :=
  measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦ (hc k).mul_const _)

/-- Membership of `chmcApproxDet` in $L^\infty(\mathrm{volume})$ when every coefficient $c_k$
belongs to $L^\infty(\mathrm{volume})$. -/
theorem memLp_top_chmcApproxDet {d m p : ℕ} {c : Fin m → PhaseSpace[d] → ℝ}
    (hc : ∀ k, MemLp (c k) ⊤ volume) (τ : ℝ) :
    MemLp (chmcApproxDet m p c τ) ⊤ volume :=
  (memLp_top_const (1 : ℝ)).add <| by
    convert memLp_finsetSum Finset.univ (fun k _ ↦ (hc k).mul_const (τ ^ ((k.val + 1) * p)))

/-- Real-order truncated $m$-term step-size expansion
$J_m(z) = 1 + \sum_{k=0}^{m-1} c_k(z)\,\tau^{(k + 1)p}$ ($p > 0$) of the Jacobian determinant
of a compressible Hamiltonian Monte Carlo proposal map (`CHMC-main.tex`, Corollary 1). -/
@[expose, nolint defsWithUnderscore]
noncomputable def chmcApproxDetReal {d : ℕ} (m : ℕ) (p : ℝ)
    (c : Fin m → PhaseSpace[d] → ℝ) (τ : ℝ) (z : PhaseSpace[d]) : ℝ :=
  1 + ∑ k : Fin m, c k z * τ ^ (((k.val : ℝ) + 1) * p)

/-- Definitional unfolding of `chmcApproxDetReal`. -/
theorem chmcApproxDetReal_def {d : ℕ} (m : ℕ) (p : ℝ)
    (c : Fin m → PhaseSpace[d] → ℝ) (τ : ℝ) (z : PhaseSpace[d]) :
    chmcApproxDetReal m p c τ z = 1 + ∑ k : Fin m, c k z * τ ^ (((k.val : ℝ) + 1) * p) := rfl

@[simp, grind =]
theorem chmcApproxDetReal_zero_left {d : ℕ} (p : ℝ)
    (c : Fin 0 → PhaseSpace[d] → ℝ) (τ : ℝ) (z : PhaseSpace[d]) :
    chmcApproxDetReal 0 p c τ z = 1 := by simp [chmcApproxDetReal]

/-- Measurability of `chmcApproxDetReal` when every coefficient $c_k$ is measurable. -/
theorem measurable_chmcApproxDetReal {d m : ℕ} {p : ℝ} {c : Fin m → PhaseSpace[d] → ℝ}
    (hc : ∀ k, Measurable (c k)) (τ : ℝ) :
    Measurable (chmcApproxDetReal m p c τ) :=
  measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦ (hc k).mul_const _)

/-- Membership of `chmcApproxDetReal` in $L^\infty(\mathrm{volume})$ when every coefficient $c_k$
belongs to $L^\infty(\mathrm{volume})$. -/
theorem memLp_top_chmcApproxDetReal {d m : ℕ} {p : ℝ} {c : Fin m → PhaseSpace[d] → ℝ}
    (hc : ∀ k, MemLp (c k) ⊤ volume) (τ : ℝ) :
    MemLp (chmcApproxDetReal m p c τ) ⊤ volume :=
  (memLp_top_const (1 : ℝ)).add <| by
    convert memLp_finsetSum Finset.univ
      (fun k _ ↦ (hc k).mul_const (τ ^ (((k.val : ℝ) + 1) * p)))

/-- Unclamped compressible Hamiltonian Monte Carlo acceptance expression
$\alpha(z) = \min\bigl(1, \frac{\pi(\Psi(z))}{\pi(z)}\,J(z)\bigr)$ for proposal map
$\Psi : Z \to Z$, target density $\pi : Z \to \mathbb{R}$, and Jacobian factor
$J : Z \to \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def chmcAcceptRate {Z : Type*} (Ψ : Z → Z) (π J : Z → ℝ) (z : Z) : ℝ :=
  min 1 (π (Ψ z) / π z * J z)

/-- Definitional unfolding of `chmcAcceptRate`. -/
theorem chmcAcceptRate_def {Z : Type*} (Ψ : Z → Z) (π J : Z → ℝ) (z : Z) :
    chmcAcceptRate Ψ π J z = min 1 (π (Ψ z) / π z * J z) := rfl

/-- `chmcAcceptRate` never exceeds $1$. -/
theorem chmcAcceptRate_le_one {Z : Type*} (Ψ : Z → Z) (π J : Z → ℝ) (z : Z) :
    chmcAcceptRate Ψ π J z ≤ 1 := min_le_left 1 _

@[simp, grind =]
theorem chmcAcceptRate_of_apply_eq_zero {Z : Type*} (Ψ : Z → Z) {π : Z → ℝ} (J : Z → ℝ)
    {z : Z} (hπ : π z = 0) : chmcAcceptRate Ψ π J z = 0 := by simp [chmcAcceptRate, hπ]

/-- When $\pi(z) \ge 0$, $\pi(\Psi(z)) \ge 0$, and $J(z) \ge 0$,
`chmcAcceptRate` is nonnegative. -/
theorem chmcAcceptRate_nonneg {Z : Type*} (Ψ : Z → Z) {π J : Z → ℝ} {z : Z}
    (hπz : 0 ≤ π z) (hπΨ : 0 ≤ π (Ψ z)) (hJ : 0 ≤ J z) :
    0 ≤ chmcAcceptRate Ψ π J z :=
  le_min zero_le_one (mul_nonneg (div_nonneg hπΨ hπz) hJ)

/-- Measurability of `chmcAcceptRate` when $\Psi$, $\pi$, and $J$ are measurable. -/
theorem measurable_chmcAcceptRate {Z : Type*} [MeasurableSpace Z] {Ψ : Z → Z} {π J : Z → ℝ}
    (hΨ : Measurable Ψ) (hπ : Measurable π) (hJ : Measurable J) :
    Measurable (chmcAcceptRate Ψ π J) :=
  measurable_const.min (((hπ.comp hΨ).div hπ).mul hJ)

/-- Clamped $[0, 1]$-valued compressible Hamiltonian Monte Carlo acceptance probability
$\max\bigl(0, \min(1, \frac{\pi(\Psi(z))}{\pi(z)}\,J(z))\bigr)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def chmcClampedAcceptProb {Z : Type*} (Ψ : Z → Z) (π J : Z → ℝ)
    (z : Z) : ℝ :=
  max 0 (chmcAcceptRate Ψ π J z)

/-- Definitional unfolding of `chmcClampedAcceptProb`. -/
theorem chmcClampedAcceptProb_def {Z : Type*} (Ψ : Z → Z) (π J : Z → ℝ) (z : Z) :
    chmcClampedAcceptProb Ψ π J z = max 0 (chmcAcceptRate Ψ π J z) := rfl

/-- `chmcClampedAcceptProb` is nonnegative everywhere. -/
theorem chmcClampedAcceptProb_nonneg {Z : Type*} (Ψ : Z → Z) (π J : Z → ℝ) (z : Z) :
    0 ≤ chmcClampedAcceptProb Ψ π J z := le_max_left 0 _

/-- `chmcClampedAcceptProb` is bounded above by $1$ everywhere. -/
theorem chmcClampedAcceptProb_le_one {Z : Type*} (Ψ : Z → Z) (π J : Z → ℝ) (z : Z) :
    chmcClampedAcceptProb Ψ π J z ≤ 1 := max_le zero_le_one (chmcAcceptRate_le_one Ψ π J z)

/-- Pointwise agreement of `chmcClampedAcceptProb` with
`chmcAcceptRate` when $\pi(z) \ge 0$, $\pi(\Psi(z)) \ge 0$, and $J(z) \ge 0$. -/
theorem chmcClampedAcceptProb_eq_chmcAcceptRate {Z : Type*} (Ψ : Z → Z) {π J : Z → ℝ} {z : Z}
    (hπz : 0 ≤ π z) (hπΨ : 0 ≤ π (Ψ z)) (hJ : 0 ≤ J z) :
    chmcClampedAcceptProb Ψ π J z = chmcAcceptRate Ψ π J z :=
  max_eq_right (chmcAcceptRate_nonneg Ψ hπz hπΨ hJ)

/-- Global agreement of `chmcClampedAcceptProb` with
`chmcAcceptRate` when $0 \le \pi$ and $0 \le J$ everywhere. -/
theorem chmcClampedAcceptProb_eq_of_nonneg {Z : Type*} (Ψ : Z → Z) {π J : Z → ℝ}
    (hπ : ∀ z, 0 ≤ π z) (hJ : ∀ z, 0 ≤ J z) (z : Z) :
    chmcClampedAcceptProb Ψ π J z = chmcAcceptRate Ψ π J z :=
  chmcClampedAcceptProb_eq_chmcAcceptRate Ψ (hπ z) (hπ (Ψ z)) (hJ z)

/-- Measurability of `chmcClampedAcceptProb` when $\Psi$, $\pi$, and $J$ are
measurable. -/
theorem measurable_chmcClampedAcceptProb {Z : Type*} [MeasurableSpace Z]
    {Ψ : Z → Z} {π J : Z → ℝ} (hΨ : Measurable Ψ) (hπ : Measurable π) (hJ : Measurable J) :
    Measurable (chmcClampedAcceptProb Ψ π J) :=
  measurable_const.max (measurable_chmcAcceptRate hΨ hπ hJ)

end CHMCAcceptanceAndApproxDet

section CHMCTransitionKernel

variable {Z : Type*} [MeasurableSpace Z]

/-- Markov transition kernel of compressible Hamiltonian Monte Carlo with proposal map
$\Psi : Z \to Z$, rejection map $R : Z \to Z$, target density $\pi : Z \to \mathbb{R}$, and
Jacobian weight $J : Z \to \mathbb{R}$: when $\Psi$, $R$, $\pi$, and $J$ are measurable, sends
state $z$ to $\alpha_+(z)\,\delta_{\Psi(z)} + (1 - \alpha_+(z))\,\delta_{R(z)}$ where
$\alpha_+ = \mathrm{chmcClampedAcceptProb}\,\Psi\,\pi\,J$, and equals $0$ otherwise. -/
@[expose, nolint defsWithUnderscore]
noncomputable def chmcTransitionKernel (Ψ R : Z → Z) (π J : Z → ℝ) : Kernel Z Z :=
  @dite _ (Measurable Ψ ∧ Measurable R ∧ Measurable π ∧ Measurable J)
    (Classical.propDecidable _)
    (fun h ↦
      Kernel.withDensity (Kernel.deterministic Ψ h.1)
        (fun z _ ↦ ENNReal.ofReal (chmcClampedAcceptProb Ψ π J z)) +
      Kernel.withDensity (Kernel.deterministic R h.2.1)
        (fun z _ ↦ ENNReal.ofReal (1 - chmcClampedAcceptProb Ψ π J z)))
    (fun _ ↦ 0)

/-- Definitional unfolding of `chmcTransitionKernel`. -/
theorem chmcTransitionKernel_def (Ψ R : Z → Z) (π J : Z → ℝ) :
    chmcTransitionKernel Ψ R π J =
      @dite _ (Measurable Ψ ∧ Measurable R ∧ Measurable π ∧ Measurable J)
        (Classical.propDecidable _)
        (fun h ↦
          Kernel.withDensity (Kernel.deterministic Ψ h.1)
            (fun z _ ↦ ENNReal.ofReal (chmcClampedAcceptProb Ψ π J z)) +
          Kernel.withDensity (Kernel.deterministic R h.2.1)
            (fun z _ ↦ ENNReal.ofReal (1 - chmcClampedAcceptProb Ψ π J z)))
        (fun _ ↦ 0) := rfl

@[simp]
theorem chmcTransitionKernel_of_not_measurable {Ψ R : Z → Z} {π J : Z → ℝ}
    (h : ¬ (Measurable Ψ ∧ Measurable R ∧ Measurable π ∧ Measurable J)) :
    chmcTransitionKernel Ψ R π J = 0 := by rw [chmcTransitionKernel_def]; exact dite_eq_right h

@[simp, grind =]
theorem chmcTransitionKernel_apply {Ψ R : Z → Z} {π J : Z → ℝ}
    (hΨ : Measurable Ψ) (hR : Measurable R) (hπ : Measurable π) (hJ : Measurable J) (z : Z) :
    chmcTransitionKernel Ψ R π J z =
      ENNReal.ofReal (chmcClampedAcceptProb Ψ π J z) • Measure.dirac (Ψ z) +
        ENNReal.ofReal (1 - chmcClampedAcceptProb Ψ π J z) • Measure.dirac (R z) := by
  have hm : Measurable (chmcClampedAcceptProb Ψ π J) := measurable_chmcClampedAcceptProb hΨ hπ hJ
  have h₁ : Measurable (Function.uncurry fun x (_ : Z) ↦
      ENNReal.ofReal (chmcClampedAcceptProb Ψ π J x)) :=
    hm.ennreal_ofReal.comp measurable_fst
  have h₂ : Measurable (Function.uncurry fun x (_ : Z) ↦
      ENNReal.ofReal (1 - chmcClampedAcceptProb Ψ π J x)) :=
    (measurable_const.sub hm).ennreal_ofReal.comp measurable_fst
  rw [chmcTransitionKernel_def, dite_eq_left ⟨hΨ, hR, hπ, hJ⟩, add_apply,
    Kernel.withDensity_apply _ h₁ z, Kernel.withDensity_apply _ h₂ z,
    Kernel.deterministic_apply hΨ z, Kernel.deterministic_apply hR z]
  congr 1 <;>
    · ext s hs
      rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, lintegral_const,
        Measure.restrict_apply MeasurableSet.univ, univ_inter]

/-- Evaluation of `chmcTransitionKernel` when $0 \le \pi$ and $0 \le J$
everywhere, using `chmcAcceptRate` directly. -/
theorem chmcTransitionKernel_apply_of_nonneg {Ψ R : Z → Z} {π J : Z → ℝ}
    (hΨ : Measurable Ψ) (hR : Measurable R) (hπ : Measurable π) (hJ : Measurable J)
    (hπ_nonneg : ∀ w, 0 ≤ π w) (hJ_nonneg : ∀ w, 0 ≤ J w) (z : Z) :
    chmcTransitionKernel Ψ R π J z =
      ENNReal.ofReal (chmcAcceptRate Ψ π J z) • Measure.dirac (Ψ z) +
        ENNReal.ofReal (1 - chmcAcceptRate Ψ π J z) • Measure.dirac (R z) := by
  rw [chmcTransitionKernel_apply hΨ hR hπ hJ z,
    chmcClampedAcceptProb_eq_of_nonneg Ψ hπ_nonneg hJ_nonneg z]

/-- Setwise evaluation of `chmcTransitionKernel` on a measurable set $S$. -/
theorem chmcTransitionKernel_apply' {Ψ R : Z → Z} {π J : Z → ℝ}
    (hΨ : Measurable Ψ) (hR : Measurable R) (hπ : Measurable π) (hJ : Measurable J)
    (z : Z) {S : Set Z} (hS : MeasurableSet S) :
    chmcTransitionKernel Ψ R π J z S =
      ENNReal.ofReal (chmcClampedAcceptProb Ψ π J z) * S.indicator 1 (Ψ z) +
        ENNReal.ofReal (1 - chmcClampedAcceptProb Ψ π J z) * S.indicator 1 (R z) := by
  rw [chmcTransitionKernel_apply hΨ hR hπ hJ z, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' (Ψ z) hS, Measure.dirac_apply' (R z) hS, smul_eq_mul, smul_eq_mul]

/-- Every `chmcTransitionKernel` is s-finite. -/
instance isSFiniteKernel_chmcTransitionKernel (Ψ R : Z → Z) (π J : Z → ℝ) :
    IsSFiniteKernel (chmcTransitionKernel Ψ R π J) := by
  by_cases h : Measurable Ψ ∧ Measurable R ∧ Measurable π ∧ Measurable J
  · rw [chmcTransitionKernel_def, dite_eq_left h]
    have h₁ : IsSFiniteKernel (Kernel.withDensity (Kernel.deterministic Ψ h.1)
        (fun z _ ↦ ENNReal.ofReal (chmcClampedAcceptProb Ψ π J z))) :=
      Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top
    have h₂ : IsSFiniteKernel (Kernel.withDensity (Kernel.deterministic R h.2.1)
        (fun z _ ↦ ENNReal.ofReal (1 - chmcClampedAcceptProb Ψ π J z))) :=
      Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top
    infer_instance
  · rw [chmcTransitionKernel_of_not_measurable h]; infer_instance

/-- Whenever $\Psi$, $R$, $\pi$, and $J$ are measurable, `chmcTransitionKernel`
is a Markov kernel. -/
theorem isMarkovKernel_chmcTransitionKernel {Ψ R : Z → Z} {π J : Z → ℝ}
    (hΨ : Measurable Ψ) (hR : Measurable R) (hπ : Measurable π) (hJ : Measurable J) :
    IsMarkovKernel (chmcTransitionKernel Ψ R π J) := by
  refine ⟨fun z ↦ ⟨?_⟩⟩
  rw [chmcTransitionKernel_apply' hΨ hR hπ hJ z MeasurableSet.univ, indicator_univ, Pi.one_apply,
    Pi.one_apply, mul_one, mul_one, ← ENNReal.ofReal_add (chmcClampedAcceptProb_nonneg Ψ π J z)
      (sub_nonneg.mpr (chmcClampedAcceptProb_le_one Ψ π J z)), add_sub_cancel, ENNReal.ofReal_one]

end CHMCTransitionKernel

section ReversibleDiffeomorphismAndJacobian

private noncomputable def momentumFlipCLM (d : ℕ) : PhaseSpace[d] →L[ℝ] PhaseSpace[d] :=
  (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prodMap
    (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))

private lemma coe_momentumFlipCLM (d : ℕ) :
    ⇑(momentumFlipCLM d) = (momentumFlip : PhaseSpace[d] → PhaseSpace[d]) := by
  ext ⟨q, p⟩ <;> simp [momentumFlipCLM, momentumFlip_def]

private lemma momentumFlipCLM_comp_self (d : ℕ) :
    (momentumFlipCLM d).comp (momentumFlipCLM d) = ContinuousLinearMap.id ℝ (PhaseSpace[d]) := by
  apply ContinuousLinearMap.ext; rintro ⟨q, p⟩; simp [momentumFlipCLM]

private lemma det_momentumFlipCLM (d : ℕ) : (momentumFlipCLM d).det = (-1 : ℝ) ^ d := by
  change LinearMap.det (momentumFlipCLM d : PhaseSpace[d] →ₗ[ℝ] PhaseSpace[d]) = (-1 : ℝ) ^ d
  have hlm : (momentumFlipCLM d : PhaseSpace[d] →ₗ[ℝ] PhaseSpace[d]) =
      LinearMap.id.prodMap ((-1 : ℝ) • LinearMap.id) := by
    apply LinearMap.ext; rintro ⟨q, p⟩; simp [momentumFlipCLM]
  rw [hlm, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul,
    LinearMap.det_id, mul_one, finrank_euclideanSpace, Fintype.card_fin]

private lemma det_momentumFlipCLM_mul_self (d : ℕ) :
    (momentumFlipCLM d).det * (momentumFlipCLM d).det = 1 := by
  have h := congrArg ContinuousLinearMap.det (momentumFlipCLM_comp_self d)
  simpa [ContinuousLinearMap.det, ContinuousLinearMap.coe_comp, LinearMap.det_comp] using h

/-- On $\mathbb{R}^d \times \mathbb{R}^d$, the Jacobian determinant of
`ProbabilityTheory.momentumFlip` at any phase point equals $(-1)^d$. -/
theorem det_fderiv_momentumFlip {d : ℕ} (z : PhaseSpace[d]) :
    (fderiv ℝ (momentumFlip : PhaseSpace[d] → PhaseSpace[d]) z).det = (-1 : ℝ) ^ d := by
  rw [← coe_momentumFlipCLM d, (momentumFlipCLM d).fderiv, det_momentumFlipCLM d]

/-- On $\mathbb{R}^d \times \mathbb{R}^d$, `ProbabilityTheory.momentumFlip` has unit absolute
Jacobian determinant everywhere. -/
@[simp]
theorem abs_det_fderiv_momentumFlip {d : ℕ} (z : PhaseSpace[d]) :
    |(fderiv ℝ (momentumFlip : PhaseSpace[d] → PhaseSpace[d]) z).det| = 1 := by
  rw [det_fderiv_momentumFlip z, abs_pow, abs_neg, abs_one, one_pow]

/-- If $\Psi$ is $R$-reversible ($R \circ \Psi \circ R \circ \Psi = \mathrm{id}$), then
$R \circ \Psi$ is an involution. -/
theorem involutive_momentumFlip_comp {E : Type*} [InvolutiveNeg E] {Ψ : E × E → E × E}
    (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) :
    Function.Involutive (momentumFlip ∘ Ψ) := fun z ↦ congrFun hR z

/-- If $\Psi$ is $R$-reversible, then $\Psi \circ R \circ \Psi = R$. -/
theorem comp_momentumFlip_comp_self {E : Type*} [InvolutiveNeg E] {Ψ : E × E → E × E}
    (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) :
    Ψ ∘ momentumFlip ∘ Ψ = momentumFlip := by
  ext1 z
  have hz := congrFun hR z
  simp only [Function.comp_apply, id_eq] at hz ⊢
  rw [← momentumFlip_momentumFlip (Ψ (momentumFlip (Ψ z))), hz]

/-- Left-inverse identity $(R \circ \Psi \circ R) \circ \Psi = \mathrm{id}$ for any
$R$-reversible map $\Psi$. -/
theorem leftInverse_momentumFlip_comp_momentumFlip {E : Type*} [InvolutiveNeg E]
    {Ψ : E × E → E × E} (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) :
    Function.LeftInverse (momentumFlip ∘ Ψ ∘ momentumFlip) Ψ := fun z ↦ congrFun hR z

/-- Right-inverse identity $\Psi \circ (R \circ \Psi \circ R) = \mathrm{id}$ for any
$R$-reversible map $\Psi$. -/
theorem rightInverse_momentumFlip_comp_momentumFlip {E : Type*} [InvolutiveNeg E]
    {Ψ : E × E → E × E} (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) :
    Function.RightInverse (momentumFlip ∘ Ψ ∘ momentumFlip) Ψ := fun z' ↦ by
  have hz := congrFun hR (momentumFlip z')
  simp only [Function.comp_apply, id_eq] at hz ⊢
  rw [← momentumFlip_momentumFlip (Ψ (momentumFlip (Ψ (momentumFlip z')))), hz,
    momentumFlip_momentumFlip]

/-- Every $R$-reversible map $\Psi$ on $E \times E$ is bijective, with inverse
$R \circ \Psi \circ R$. -/
theorem bijective_of_momentumFlip_reversible {E : Type*} [InvolutiveNeg E] {Ψ : E × E → E × E}
    (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) :
    Function.Bijective Ψ :=
  ⟨(leftInverse_momentumFlip_comp_momentumFlip hR).injective,
    (rightInverse_momentumFlip_comp_momentumFlip hR).surjective⟩

/-- If $\Psi$ is $C^1$ on $\mathbb{R}^d \times \mathbb{R}^d$, then the conjugated map
$R \circ \Psi \circ R$ is also $C^1$ (making $\Psi$ a global $C^1$ diffeomorphism when
$R \circ \Psi \circ R \circ \Psi = \mathrm{id}$). -/
theorem contDiff_momentumFlip_comp_momentumFlip {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    (hΨ : ContDiff ℝ 1 Ψ) : ContDiff ℝ 1 (momentumFlip ∘ Ψ ∘ momentumFlip) := by
  rw [← coe_momentumFlipCLM d]
  exact ((momentumFlipCLM d).contDiff.of_le le_top).comp
    (hΨ.comp ((momentumFlipCLM d).contDiff.of_le le_top))

/-- Composing a $C^1$ proposal map $\Psi$ on the left with `ProbabilityTheory.momentumFlip`
preserves the absolute value of its Jacobian determinant in every dimension $d \in \mathbb{N}$. -/
theorem abs_det_fderiv_momentumFlip_comp {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    (hΨ : ContDiff ℝ 1 Ψ) (v : PhaseSpace[d]) :
    |(fderiv ℝ (momentumFlip ∘ Ψ) v).det| = |(fderiv ℝ Ψ v).det| := by
  have hdiff : DifferentiableAt ℝ Ψ v := (hΨ.differentiable one_ne_zero) v
  have hf : HasFDerivAt (momentumFlip ∘ Ψ) ((momentumFlipCLM d).comp (fderiv ℝ Ψ v)) v := by
    rw [← coe_momentumFlipCLM d]
    exact (momentumFlipCLM d).hasFDerivAt.comp v hdiff.hasFDerivAt
  rw [hf.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, ← ContinuousLinearMap.det, det_momentumFlipCLM d, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul]

/-- Conjugating a $C^1$ proposal map $\Psi$ by `ProbabilityTheory.momentumFlip` shifts its
Jacobian determinant without sign change:
$\det D(R \circ \Psi \circ R)(z') = \det D\Psi(R(z'))$ for every $d \in \mathbb{N}$. -/
theorem det_fderiv_momentumFlip_comp_momentumFlip {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    (hΨ : ContDiff ℝ 1 Ψ) (z' : PhaseSpace[d]) :
    (fderiv ℝ (momentumFlip ∘ Ψ ∘ momentumFlip) z').det =
      (fderiv ℝ Ψ (momentumFlip z')).det := by
  have hdiff : DifferentiableAt ℝ Ψ (momentumFlip z') :=
    (hΨ.differentiable one_ne_zero) (momentumFlip z')
  have hf : HasFDerivAt (momentumFlip ∘ Ψ ∘ momentumFlip)
      ((momentumFlipCLM d).comp ((fderiv ℝ Ψ (momentumFlip z')).comp (momentumFlipCLM d))) z' := by
    have h₁ : HasFDerivAt (Ψ ∘ momentumFlip)
        ((fderiv ℝ Ψ (momentumFlip z')).comp (momentumFlipCLM d)) z' := by
      rw [← coe_momentumFlipCLM d]
      exact (coe_momentumFlipCLM d ▸ hdiff.hasFDerivAt).comp z' (momentumFlipCLM d).hasFDerivAt
    rw [← coe_momentumFlipCLM d]
    exact (momentumFlipCLM d).hasFDerivAt.comp z' h₁
  rw [hf.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, LinearMap.det_comp,
    ← ContinuousLinearMap.det, ← ContinuousLinearMap.det]
  calc (momentumFlipCLM d).det * ((fderiv ℝ Ψ (momentumFlip z')).det * (momentumFlipCLM d).det)
      = ((momentumFlipCLM d).det * (momentumFlipCLM d).det) *
          (fderiv ℝ Ψ (momentumFlip z')).det := by ring
    _ = (fderiv ℝ Ψ (momentumFlip z')).det := by rw [det_momentumFlipCLM_mul_self d, one_mul]

/-- Absolute-value Jacobian determinant identity
$|\det D(R \circ \Psi \circ R)(z')| = |\det D\Psi(R(z'))|$ for every $C^1$ map $\Psi$ and
$d \in \mathbb{N}$. -/
theorem abs_det_fderiv_momentumFlip_comp_momentumFlip {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    (hΨ : ContDiff ℝ 1 Ψ) (z' : PhaseSpace[d]) :
    |(fderiv ℝ (momentumFlip ∘ Ψ ∘ momentumFlip) z').det| =
      |(fderiv ℝ Ψ (momentumFlip z')).det| := by
  rw [det_fderiv_momentumFlip_comp_momentumFlip hΨ z']

/-- Chain-rule reciprocal determinant identity for $C^1$ $R$-reversible maps:
$(\det D\Psi(R(\Psi(v)))) \cdot (\det D\Psi(v)) = 1$ for every $d \in \mathbb{N}$. -/
theorem det_fderiv_momentumFlip_comp_mul_self {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ) (v : PhaseSpace[d]) :
    (fderiv ℝ Ψ (momentumFlip (Ψ v))).det * (fderiv ℝ Ψ v).det = 1 := by
  have hd : Differentiable ℝ Ψ := hΨ.differentiable one_ne_zero
  let T := momentumFlip ∘ Ψ
  have hT_fderiv : ∀ w, HasFDerivAt T ((momentumFlipCLM d).comp (fderiv ℝ Ψ w)) w := fun w ↦ by
    dsimp [T]; rw [← coe_momentumFlipCLM d]
    exact (momentumFlipCLM d).hasFDerivAt.comp w (hd w).hasFDerivAt
  have hTT : HasFDerivAt (T ∘ T)
      (((momentumFlipCLM d).comp (fderiv ℝ Ψ (T v))).comp
        ((momentumFlipCLM d).comp (fderiv ℝ Ψ v))) v :=
    (hT_fderiv (T v)).comp v (hT_fderiv v)
  have hid : T ∘ T = id := hR
  rw [hid] at hTT
  have hdet := congrArg ContinuousLinearMap.det (hTT.unique (hasFDerivAt_id v))
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_comp,
    ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id,
    ← ContinuousLinearMap.det, ← ContinuousLinearMap.det, ← ContinuousLinearMap.det] at hdet
  calc (fderiv ℝ Ψ (momentumFlip (Ψ v))).det * (fderiv ℝ Ψ v).det
      = ((momentumFlipCLM d).det * (momentumFlipCLM d).det) *
          ((fderiv ℝ Ψ (T v)).det * (fderiv ℝ Ψ v).det) := by
            rw [det_momentumFlipCLM_mul_self d, one_mul]; rfl
    _ = ((momentumFlipCLM d).det * (fderiv ℝ Ψ (T v)).det) *
          ((momentumFlipCLM d).det * (fderiv ℝ Ψ v).det) := by ring
    _ = 1 := hdet

end ReversibleDiffeomorphismAndJacobian

end Papers.arxiv_2206_06901
