module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_09116.BackgroundFlow
public import Papers.arxiv_2207_09116.SpacetimeCalculus

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Classical PDE Formulations and Background Verification

Classical $C^1$ PDE systems for the primitive Euler IBVP `(1.1)`, Riemann invariant IBVP `(2.3)`,
swapped spatial-evolution Cauchy problem `(2.5)`, and perturbation system `(3.2)` / `(4.3)` along
with supersonic background verification for `arXiv:2207.09116v1`.

## Main declarations

- `Papers.arxiv_2207_09116.SatisfiesNonhomogEulerIBVP`,
  `Papers.arxiv_2207_09116.satisfiesNonhomogEulerIBVP_bg`,
  `Papers.arxiv_2207_09116.eulerLambda1_bg_pos_of_isAdmissibleForcing`,
  `Papers.arxiv_2207_09116.eulerLambda1_bg_pos_iff`,
  `Papers.arxiv_2207_09116.eulerLambda1_bg_pos_on_halfStrip_of_log_lt`,
  `Papers.arxiv_2207_09116.riemannBoundaryR`,
  `Papers.arxiv_2207_09116.riemannBoundaryS`,
  `Papers.arxiv_2207_09116.SatisfiesRiemannIBVP`,
  `Papers.arxiv_2207_09116.riemannStarR`,
  `Papers.arxiv_2207_09116.riemannStarS`,
  `Papers.arxiv_2207_09116.SatisfiesSwappedRiemannCauchy`,
  `Papers.arxiv_2207_09116.perturbationStarBoundary`,
  `Papers.arxiv_2207_09116.SatisfiesPerturbationPDEOn`,
  `Papers.arxiv_2207_09116.satisfiesPerturbationPDEOn_matrix_eq`.

## Source correspondence

Corresponds to Sections 1–2 and the perturbation system of Sections 3–4 of `Manuscript1.tex`
(`arXiv:2207.09116v1`):
- System `(1.1)`, Remark 1.1, and Remark 1.3:
  `SatisfiesNonhomogEulerIBVP`, `satisfiesNonhomogEulerIBVP_bg`,
  `eulerLambda1_bg_pos_of_isAdmissibleForcing`, `eulerLambda1_bg_pos_iff`,
  `eulerLambda1_bg_pos_on_halfStrip_of_log_lt`.
- Riemann IBVP `(2.3)`, boundary formulas `(2.4)`, and swapped
  Cauchy problem `(2.5)`: `SatisfiesRiemannIBVP`, `riemannBoundaryR`,
  `riemannBoundaryS`, `riemannStarR`, `riemannStarS`, `SatisfiesSwappedRiemannCauchy`.
- Perturbation system `(3.2)` and matrix form `(4.3)`:
  `perturbationStarBoundary`, `SatisfiesPerturbationPDEOn`, `satisfiesPerturbationPDEOn_matrix_eq`.

## Formalization notes

None in these definitions; see `CornerCompatibility.lean` for the omitted first-order corner
compatibility condition in `(1.4)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open CompressibleEuler Filter Set TopologicalSpace
open scoped ContDiff

/-! ### Classical PDE Formulations and Supersonic Background Verification -/

section ClassicalPDESystems

/-- Classical $C^1$ initial-boundary value problem for the 1D nonhomogeneous isentropic
compressible Euler equations on $[0, \infty) \times [0, L]$. -/
def SatisfiesNonhomogEulerIBVP (a γ L ρBar uBar : ℝ) (α ρL uL : ℝ → ℝ)
    (ρ u : ℝ × ℝ → ℝ) : Prop :=
  let Ω := halfStripDomain L
  ContDiffOn ℝ 1 ρ Ω ∧ ContDiffOn ℝ 1 u Ω ∧ (∀ p ∈ Ω, 0 ≤ ρ p) ∧
  (∀ p ∈ Ω, partialT Ω ρ p + partialX Ω (fun q ↦ ρ q * u q) p = 0) ∧
  (∀ p ∈ Ω, partialT Ω (fun q ↦ ρ q * u q) p +
    partialX Ω (fun q ↦ ρ q * u q ^ 2 + isenPressure a γ (ρ q)) p = α p.1 * ρ p * u p) ∧
  (∀ x ∈ Set.Icc 0 L, ρ (0, x) = ρBar ∧ u (0, x) = uBar) ∧
  (∀ t : ℝ, 0 ≤ t → ρ (t, 0) = ρL t ∧ u (t, 0) = uL t)

theorem satisfiesNonhomogEulerIBVP_def (a γ L ρBar uBar : ℝ) (α ρL uL : ℝ → ℝ)
    (ρ u : ℝ × ℝ → ℝ) :
    SatisfiesNonhomogEulerIBVP a γ L ρBar uBar α ρL uL ρ u ↔
      ContDiffOn ℝ 1 ρ (halfStripDomain L) ∧ ContDiffOn ℝ 1 u (halfStripDomain L) ∧
      (∀ p ∈ halfStripDomain L, 0 ≤ ρ p) ∧
      (∀ p ∈ halfStripDomain L, partialT (halfStripDomain L) ρ p +
        partialX (halfStripDomain L) (fun q ↦ ρ q * u q) p = 0) ∧
      (∀ p ∈ halfStripDomain L,
        partialT (halfStripDomain L) (fun q ↦ ρ q * u q) p +
          partialX (halfStripDomain L) (fun q ↦ ρ q * u q ^ 2 + isenPressure a γ (ρ q)) p =
          α p.1 * ρ p * u p) ∧
      (∀ x ∈ Set.Icc 0 L, ρ (0, x) = ρBar ∧ u (0, x) = uBar) ∧
      (∀ t : ℝ, 0 ≤ t → ρ (t, 0) = ρL t ∧ u (t, 0) = uL t) := Iff.rfl

/-- The background state $(\underline{\rho}, u_\alpha(t))$ is a classical $C^1$ solution of
`SatisfiesNonhomogEulerIBVP` for every continuous $\alpha$, $L > 0$, and $\underline{\rho} \ge 0$.
-/
theorem satisfiesNonhomogEulerIBVP_bg {L ρBar : ℝ} (hL : 0 < L) (hρBar : 0 ≤ ρBar)
    {α : ℝ → ℝ} (hα : Continuous α) (a γ uBar : ℝ) :
    SatisfiesNonhomogEulerIBVP a γ L ρBar uBar α (fun _ ↦ ρBar) (bgVelocity uBar α)
      (fun _ ↦ ρBar) (fun p ↦ bgVelocity uBar α p.1) := by
  let Ω := halfStripDomain L
  have hΩ : UniqueDiffOn ℝ Ω := uniqueDiffOn_halfStripDomain hL
  have hu_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ bgVelocity uBar α p.1) Ω :=
    (contDiff_one_bgVelocity hα uBar).comp_contDiffOn contDiff_fst.contDiffOn
  refine ⟨contDiffOn_const, hu_cd, fun _ _ ↦ hρBar, fun p hp ↦ ?_, fun p hp ↦ ?_,
    fun _ _ ↦ ⟨rfl, bgVelocity_zero_time uBar α⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  · have hd : HasDerivAt (fun t ↦ ρBar * bgVelocity uBar α t)
        (ρBar * (α p.1 * bgVelocity uBar α p.1)) p.1 :=
      (hasDerivAt_bgVelocity hα uBar p.1).const_mul ρBar
    rw [partialT_const hΩ hp, partialX_comp_fst hΩ hp hd, add_zero]
  · have hdT : HasDerivAt (fun t ↦ ρBar * bgVelocity uBar α t)
        (ρBar * (α p.1 * bgVelocity uBar α p.1)) p.1 :=
      (hasDerivAt_bgVelocity hα uBar p.1).const_mul ρBar
    have hdX : HasDerivAt (fun t ↦ ρBar * bgVelocity uBar α t ^ 2 + isenPressure a γ ρBar)
        (ρBar * (2 * bgVelocity uBar α p.1 * (α p.1 * bgVelocity uBar α p.1))) p.1 := by
      have hsq : HasDerivAt (fun t ↦ bgVelocity uBar α t ^ 2)
          (2 * bgVelocity uBar α p.1 ^ (2 - 1) * (α p.1 * bgVelocity uBar α p.1)) p.1 :=
        HasDerivAt.pow (hasDerivAt_bgVelocity hα uBar p.1) 2
      refine ((hsq.const_mul ρBar).add_const _).congr_deriv ?_; ring
    rw [partialT_comp_fst hΩ hp hdT, partialX_comp_fst hΩ hp hdX, add_zero]; ring

/-- Under `IsAdmissibleForcing P α` ($P > 0$) and $\underline{u} > \underline{c}$, the background
state is supersonic for all $t \in \mathbb{R}$. -/
theorem eulerLambda1_bg_pos_of_isAdmissibleForcing {a γ ρBar uBar P : ℝ}
    (hρBar : 0 ≤ ρBar) (hP : 0 < P)
    (hsnc : isenSoundSpeed a γ ρBar < uBar) {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) (t : ℝ) :
    0 < eulerLambda1 a γ ρBar (bgVelocity uBar α t) := by
  have hc_nn : 0 ≤ isenSoundSpeed a γ ρBar := by
    rw [isenSoundSpeed_def]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hρBar _)
  rw [eulerLambda1_pos_iff]
  exact lt_of_lt_of_le hsnc (uBar_le_bgVelocity hP (le_trans hc_nn hsnc.le) hα t)

/-- Logarithmic equivalence for background supersonicity when $a, \gamma, \underline{\rho},
\underline{u} > 0$. -/
theorem eulerLambda1_bg_pos_iff {a γ ρBar uBar : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hρBar : 0 < ρBar) (huBar : 0 < uBar) (α : ℝ → ℝ) (t : ℝ) :
    0 < eulerLambda1 a γ ρBar (bgVelocity uBar α t) ↔
      Real.log (isenSoundSpeed a γ ρBar) - Real.log uBar < forcingIntegral α t := by
  have hc : 0 < isenSoundSpeed a γ ρBar := isenSoundSpeed_pos ha hγ hρBar
  rw [eulerLambda1_pos_iff, bgVelocity_def, ← div_lt_iff₀ huBar,
    ← Real.log_lt_iff_lt_exp (div_pos hc huBar), Real.log_div hc.ne' huBar.ne']

/-- Weakened condition: if $\ln \underline{c} - \ln \underline{u} < \int_0^t \alpha(s)\,ds$ for
all $t \ge 0$, then the background flow is supersonic everywhere on `halfStripDomain L`. -/
theorem eulerLambda1_bg_pos_on_halfStrip_of_log_lt {a γ L ρBar uBar : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hρBar : 0 < ρBar) (huBar : 0 < uBar) {α : ℝ → ℝ}
    (hlog : ∀ t : ℝ, 0 ≤ t →
      Real.log (isenSoundSpeed a γ ρBar) - Real.log uBar < forcingIntegral α t) :
    ∀ p ∈ halfStripDomain L, 0 < eulerLambda1 a γ ρBar (bgVelocity uBar α p.1) :=
  fun p hp ↦ (eulerLambda1_bg_pos_iff ha hγ hρBar huBar α p.1).mpr (hlog p.1 hp.1)

/-- Boundary first Riemann invariant $r_l(t) = r(\rho_l(t), u_l(t))$. -/
def riemannBoundaryR (a γ : ℝ) (ρL uL : ℝ → ℝ) (t : ℝ) : ℝ :=
  riemannInvariantR a γ (ρL t) (uL t)

theorem riemannBoundaryR_def (a γ : ℝ) (ρL uL : ℝ → ℝ) (t : ℝ) :
    riemannBoundaryR a γ ρL uL t = riemannInvariantR a γ (ρL t) (uL t) := rfl

/-- Boundary second Riemann invariant $s_l(t) = s(\rho_l(t), u_l(t))$. -/
def riemannBoundaryS (a γ : ℝ) (ρL uL : ℝ → ℝ) (t : ℝ) : ℝ :=
  riemannInvariantS a γ (ρL t) (uL t)

theorem riemannBoundaryS_def (a γ : ℝ) (ρL uL : ℝ → ℝ) (t : ℝ) :
    riemannBoundaryS a γ ρL uL t = riemannInvariantS a γ (ρL t) (uL t) := rfl

/-- Classical $C^1$ Riemann-invariant IBVP on $[0, \infty) \times [0, L]$. -/
def SatisfiesRiemannIBVP (a γ L ρBar uBar : ℝ) (α ρL uL : ℝ → ℝ) (r s : ℝ × ℝ → ℝ) : Prop :=
  let Ω := halfStripDomain L
  ContDiffOn ℝ 1 r Ω ∧ ContDiffOn ℝ 1 s Ω ∧
  (∀ p ∈ Ω, partialT Ω r p + lambda1OfRiemann γ (r p) (s p) * partialX Ω r p =
    α p.1 * (r p + s p) / 2) ∧
  (∀ p ∈ Ω, partialT Ω s p + lambda2OfRiemann γ (r p) (s p) * partialX Ω s p =
    α p.1 * (r p + s p) / 2) ∧
  (∀ x ∈ Set.Icc 0 L, r (0, x) = riemannInvariantR a γ ρBar uBar ∧
    s (0, x) = riemannInvariantS a γ ρBar uBar) ∧
  (∀ t : ℝ, 0 ≤ t → r (t, 0) = riemannBoundaryR a γ ρL uL t ∧
    s (t, 0) = riemannBoundaryS a γ ρL uL t)

theorem satisfiesRiemannIBVP_def (a γ L ρBar uBar : ℝ) (α ρL uL : ℝ → ℝ) (r s : ℝ × ℝ → ℝ) :
    SatisfiesRiemannIBVP a γ L ρBar uBar α ρL uL r s ↔
      ContDiffOn ℝ 1 r (halfStripDomain L) ∧ ContDiffOn ℝ 1 s (halfStripDomain L) ∧
      (∀ p ∈ halfStripDomain L, partialT (halfStripDomain L) r p +
        lambda1OfRiemann γ (r p) (s p) * partialX (halfStripDomain L) r p =
        α p.1 * (r p + s p) / 2) ∧
      (∀ p ∈ halfStripDomain L, partialT (halfStripDomain L) s p +
        lambda2OfRiemann γ (r p) (s p) * partialX (halfStripDomain L) s p =
        α p.1 * (r p + s p) / 2) ∧
      (∀ x ∈ Set.Icc 0 L, r (0, x) = riemannInvariantR a γ ρBar uBar ∧
        s (0, x) = riemannInvariantS a γ ρBar uBar) ∧
      (∀ t : ℝ, 0 ≤ t → r (t, 0) = riemannBoundaryR a γ ρL uL t ∧
        s (t, 0) = riemannBoundaryS a γ ρL uL t) := Iff.rfl

/-- Piecewise initial data $r_*(t)$ on $x = 0$: $r_l(t)$ for $t > 0$ and $r_\alpha(t)$ for
$t \le 0$. -/
def riemannStarR (a γ ρBar uBar : ℝ) (α ρL uL : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then riemannBoundaryR a γ ρL uL t else bgRiemannR a γ ρBar uBar α t

theorem riemannStarR_def (a γ ρBar uBar : ℝ) (α ρL uL : ℝ → ℝ) (t : ℝ) :
    riemannStarR a γ ρBar uBar α ρL uL t =
      if 0 < t then riemannBoundaryR a γ ρL uL t else bgRiemannR a γ ρBar uBar α t := rfl

/-- Piecewise initial data $s_*(t)$ on $x = 0$: $s_l(t)$ for $t > 0$ and $s_\alpha(t)$ for
$t \le 0$. -/
def riemannStarS (a γ ρBar uBar : ℝ) (α ρL uL : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then riemannBoundaryS a γ ρL uL t else bgRiemannS a γ ρBar uBar α t

theorem riemannStarS_def (a γ ρBar uBar : ℝ) (α ρL uL : ℝ → ℝ) (t : ℝ) :
    riemannStarS a γ ρBar uBar α ρL uL t =
      if 0 < t then riemannBoundaryS a γ ρL uL t else bgRiemannS a γ ρBar uBar α t := rfl

/-- Spatial-evolution Cauchy problem on $\mathbb{R} \times [0, L]$ after exchanging $t$ and $x$. -/
def SatisfiesSwappedRiemannCauchy (a γ L ρBar uBar : ℝ) (α ρL uL : ℝ → ℝ)
    (r s : ℝ × ℝ → ℝ) : Prop :=
  let Ω := fullStripDomain L
  ContDiffOn ℝ 1 r Ω ∧ ContDiffOn ℝ 1 s Ω ∧
  (∀ p ∈ Ω, 0 < lambda1OfRiemann γ (r p) (s p) ∧ 0 < lambda2OfRiemann γ (r p) (s p)) ∧
  (∀ p ∈ Ω, partialX Ω r p + (1 / lambda1OfRiemann γ (r p) (s p)) * partialT Ω r p =
    α p.1 * (r p + s p) / (2 * lambda1OfRiemann γ (r p) (s p))) ∧
  (∀ p ∈ Ω, partialX Ω s p + (1 / lambda2OfRiemann γ (r p) (s p)) * partialT Ω s p =
    α p.1 * (r p + s p) / (2 * lambda2OfRiemann γ (r p) (s p))) ∧
  (∀ t : ℝ, r (t, 0) = riemannStarR a γ ρBar uBar α ρL uL t ∧
    s (t, 0) = riemannStarS a γ ρBar uBar α ρL uL t)

theorem satisfiesSwappedRiemannCauchy_def (a γ L ρBar uBar : ℝ) (α ρL uL : ℝ → ℝ)
    (r s : ℝ × ℝ → ℝ) :
    SatisfiesSwappedRiemannCauchy a γ L ρBar uBar α ρL uL r s ↔
      ContDiffOn ℝ 1 r (fullStripDomain L) ∧ ContDiffOn ℝ 1 s (fullStripDomain L) ∧
      (∀ p ∈ fullStripDomain L,
        0 < lambda1OfRiemann γ (r p) (s p) ∧ 0 < lambda2OfRiemann γ (r p) (s p)) ∧
      (∀ p ∈ fullStripDomain L, partialX (fullStripDomain L) r p +
        (1 / lambda1OfRiemann γ (r p) (s p)) * partialT (fullStripDomain L) r p =
        α p.1 * (r p + s p) / (2 * lambda1OfRiemann γ (r p) (s p))) ∧
      (∀ p ∈ fullStripDomain L, partialX (fullStripDomain L) s p +
        (1 / lambda2OfRiemann γ (r p) (s p)) * partialT (fullStripDomain L) s p =
        α p.1 * (r p + s p) / (2 * lambda2OfRiemann γ (r p) (s p))) ∧
      (∀ t : ℝ, r (t, 0) = riemannStarR a γ ρBar uBar α ρL uL t ∧
        s (t, 0) = riemannStarS a γ ρBar uBar α ρL uL t) := Iff.rfl

/-- Perturbation boundary data $m_*(t)$ on $x = 0$: $(r_l - r_\alpha, s_l - s_\alpha)^T$ for
$t > 0$ and $0$ for $t \le 0$. -/
def perturbationStarBoundary (a γ ρBar uBar : ℝ) (α ρL uL : ℝ → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  if 0 < t then
    vec2OfComponents (riemannBoundaryR a γ ρL uL t - bgRiemannR a γ ρBar uBar α t)
      (riemannBoundaryS a γ ρL uL t - bgRiemannS a γ ρBar uBar α t)
  else 0

theorem perturbationStarBoundary_def (a γ ρBar uBar : ℝ) (α ρL uL : ℝ → ℝ) (t : ℝ) :
    perturbationStarBoundary a γ ρBar uBar α ρL uL t =
      if 0 < t then
        vec2OfComponents (riemannBoundaryR a γ ρL uL t - bgRiemannR a γ ρBar uBar α t)
          (riemannBoundaryS a γ ρL uL t - bgRiemannS a γ ρBar uBar α t)
      else 0 := rfl

/-- Supersonic $C^1$ perturbation PDE system on $\Omega \subseteq \mathbb{R} \times \mathbb{R}$ for
$m = (r - r_\alpha, s - s_\alpha)^T$. -/
def SatisfiesPerturbationPDEOn (a γ ρBar uBar : ℝ) (α : ℝ → ℝ) (Ω : Set (ℝ × ℝ))
    (m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ContDiffOn ℝ 1 m Ω ∧
  (∀ p ∈ Ω,
    0 < lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m p 0)
          (bgRiemannS a γ ρBar uBar α p.1 + m p 1) ∧
    0 < lambda2OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m p 0)
          (bgRiemannS a γ ρBar uBar α p.1 + m p 1)) ∧
  (∀ p ∈ Ω,
    let r := bgRiemannR a γ ρBar uBar α p.1 + m p 0
    let s := bgRiemannS a γ ρBar uBar α p.1 + m p 1
    let lam1 := lambda1OfRiemann γ r s
    let lam2 := lambda2OfRiemann γ r s
    partialX Ω m p 0 + (1 / lam1) * partialT Ω m p 0 =
      (α p.1 / (2 * lam1)) * (m p 0 + m p 1) ∧
    partialX Ω m p 1 + (1 / lam2) * partialT Ω m p 1 =
      (α p.1 / (2 * lam2)) * (m p 0 + m p 1))

theorem satisfiesPerturbationPDEOn_def (a γ ρBar uBar : ℝ) (α : ℝ → ℝ) (Ω : Set (ℝ × ℝ))
    (m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) :
    SatisfiesPerturbationPDEOn a γ ρBar uBar α Ω m ↔
      ContDiffOn ℝ 1 m Ω ∧
      (∀ p ∈ Ω,
        0 < lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m p 0)
              (bgRiemannS a γ ρBar uBar α p.1 + m p 1) ∧
        0 < lambda2OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m p 0)
              (bgRiemannS a γ ρBar uBar α p.1 + m p 1)) ∧
      (∀ p ∈ Ω,
        let r := bgRiemannR a γ ρBar uBar α p.1 + m p 0
        let s := bgRiemannS a γ ρBar uBar α p.1 + m p 1
        let lam1 := lambda1OfRiemann γ r s
        let lam2 := lambda2OfRiemann γ r s
        partialX Ω m p 0 + (1 / lam1) * partialT Ω m p 0 =
          (α p.1 / (2 * lam1)) * (m p 0 + m p 1) ∧
        partialX Ω m p 1 + (1 / lam2) * partialT Ω m p 1 =
          (α p.1 / (2 * lam2)) * (m p 0 + m p 1)) := Iff.rfl

/-- Matrix-vector form $\partial_x m + \Lambda \partial_t m = \frac{\alpha(t)}{2}\tilde{\Lambda}m$
of `SatisfiesPerturbationPDEOn` at any $p \in \Omega$. -/
theorem satisfiesPerturbationPDEOn_matrix_eq {a γ ρBar uBar : ℝ} {α : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} {m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hm : SatisfiesPerturbationPDEOn a γ ρBar uBar α Ω m) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    (fun i : Fin 2 ↦ partialX Ω m p i) +
      (invCharMatrix γ (bgRiemannR a γ ρBar uBar α p.1 + m p 0)
        (bgRiemannS a γ ρBar uBar α p.1 + m p 1)).mulVec (fun i : Fin 2 ↦ partialT Ω m p i) =
      (α p.1 / 2) •
        (tildeCharMatrix γ (bgRiemannR a γ ρBar uBar α p.1 + m p 0)
          (bgRiemannS a γ ρBar uBar α p.1 + m p 1)).mulVec (fun i : Fin 2 ↦ m p i) := by
  have hpde := hm.2.2 p hp
  ext i; fin_cases i
  · simp [Matrix.mulVec]
    have h1 := hpde.1
    change partialX Ω m p 0 + _ = _ at h1
    linear_combination h1
  · simp [Matrix.mulVec]
    have h2 := hpde.2
    change partialX Ω m p 1 + _ = _ at h2
    linear_combination h2

end ClassicalPDESystems

end Papers.arxiv_2207_09116

end
