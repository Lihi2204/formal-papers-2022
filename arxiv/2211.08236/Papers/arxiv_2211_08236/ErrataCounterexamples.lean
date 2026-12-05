module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T Curtright, H Alshal, "Newtonian Gravity
   on an N-Sphere", arXiv:2211.08236 (v1), https://arxiv.org/abs/2211.08236. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08236.SmallAngleGeneralN
public import Papers.arxiv_2211_08236.TwoSphereShell

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexamples to Source Statement Discrepancies

Provides explicit, self-contained counterexamples demonstrating the two statement discrepancies
recorded under `## Formalization Notes` in `Papers/arxiv_2211_08236/README.md` for Curtright and
Alshal, *Newtonian Gravity on an N-Sphere* (`arXiv:2211.08236v1`):

1. Line 158 writes the leading small-angle coefficient of $G(\theta, N)$ for $N > 2$ with $A_N$
   in place of $A_{N - 1}$; at $N = 3$, $\lim_{\theta \to 0^+} \theta G_{\mathrm{radial}}(\theta, 3)
   = -1 / (4\pi) \ne -1 / (2\pi^2) = -1 / ((3 - 2) A_3)$.
2. Eq. (22) (line 403) writes `- f(θ, 0) Heaviside(θ - ϑ)` instead of `+ f(θ, 0) Heaviside(θ - ϑ)`;
   at $(\theta, \vartheta) = (\pi / 2, \pi / 3)$, Eq. (21) evaluates to `-2π` whereas the literal
   Eq. (22) evaluates to `+2π`.

## Main declarations

* `erratum_leading_singularity_area_index_counterexample`: disproof of the literal $A_N$ leading
  coefficient at $N = 3$.
* `erratum_eq22_sign_counterexample`: disproof of the literal minus-sign Eq. (22) at
  $(\theta, \vartheta) = (\pi / 2, \pi / 3)$.
-/

public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Papers.arxiv_2211_08236

/-- Counterexample at `N = 3` to line 158 of `arXiv:2211.08236v1`: the small-angle limit
`lim_{θ → 0⁺} θ * G_radial(θ, 3)` is `-1 / (4π)` (with `A₂ = 4π`), so `θ * G_radial(θ, 3)`
cannot converge to `-1 / ((3 - 2) * A₃) = -1 / (2π²)`. -/
theorem erratum_leading_singularity_area_index_counterexample :
    ¬ Tendsto (fun θ : ℝ ↦ θ ^ (3 - 2) * nsphereGreenRadial θ 3) (𝓝[>] 0)
      (𝓝 (-1 / (((3 : ℝ) - 2) * Metric.unitSphereArea 4))) := by
  intro hfalse
  have htrue := tendsto_nsphereGreenRadial_mul_pow (by omega : 3 ≤ 3)
  have heq : (-1 / (((3 : ℝ) - 2) * Metric.unitSphereArea 3) : ℝ) =
      -1 / (((3 : ℝ) - 2) * Metric.unitSphereArea 4) :=
    tendsto_nhds_unique htrue hfalse
  have hA3 : Metric.unitSphereArea 3 = 4 * Real.pi := by
    rw [unitSphereArea_add_two 0, Metric.unitSphereArea_def, Metric.unitBallVolume_one]
    norm_num; ring
  have hA4 : Metric.unitSphereArea 4 = 2 * Real.pi ^ 2 := by
    rw [unitSphereArea_add_two 1, Metric.unitSphereArea_def, Metric.unitBallVolume_two]
    norm_num; ring
  rw [hA3, hA4] at heq
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi_eq : Real.pi = 2 := by
    field_simp [hpi_ne] at heq
    nlinarith [Real.pi_pos]
  linarith [Real.pi_gt_three]

/-- Counterexample at `(θ, ϑ) = (π / 2, π / 3)` to the minus sign in Eq. (22) (line 403) of
`arXiv:2211.08236v1`: `f(π / 2, π / 3) = -2π`, whereas
`f(π / 2, π) * Heaviside(π / 3 - π / 2) - f(π / 2, 0) * Heaviside(π / 2 - π / 3) = 2π`. -/
theorem erratum_eq22_sign_counterexample :
    ringPolarForceS2 (Real.pi / 2) (Real.pi / 3) ≠
      ringPolarForceS2 (Real.pi / 2) Real.pi * heaviside (Real.pi / 3 - Real.pi / 2) -
        ringPolarForceS2 (Real.pi / 2) 0 * heaviside (Real.pi / 2 - Real.pi / 3) := by
  have hpi2 : Real.pi / 2 ∈ Ioo (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hne : Real.pi / 2 ≠ Real.pi / 3 := by intro h; linarith [Real.pi_pos]
  have hsup := ringPolarForceS2_eq_pole_superposition hpi2 hne
  have h0 : ringPolarForceS2 (Real.pi / 2) 0 = -(2 * Real.pi) := by
    rw [ringPolarForceS2_zero hpi2, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  have hpos : 0 < Real.pi / 2 - Real.pi / 3 := by linarith [Real.pi_pos]
  rw [hsup, h0, heaviside_of_pos hpos]
  linarith [Real.pi_pos]

end Papers.arxiv_2211_08236
