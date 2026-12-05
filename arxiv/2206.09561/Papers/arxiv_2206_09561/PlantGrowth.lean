module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, Isaiah Meyers, "Harmonic
   Oscillators of Mathematical Biology: Many Faces of a Predator-Prey Model", arXiv:2206.09561,
   https://arxiv.org/abs/2206.09561, DOI: https://doi.org/10.1080/0025570X.2022.2055424.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09561.Basic
public import Papers.arxiv_2206_09561.LyapunovTheory
public import Papers.arxiv_2206_09561.PredatorPrey

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Plant Growth Dynamics: 3D Bessonov–Volpert Model, Lyapunov Stabilization, and Growth Dichotomy

Formalization under standard Lean axioms of Section 8 ("Plant Growth",
lines 280--348) of Sergiy Koshkin and Isaiah Meyers, *"Harmonic Oscillators of Mathematical
Biology: Many Faces of a Predator-Prey Model"* (`arXiv:2206.09561`):

1. **Three-dimensional plant-growth systems and equilibria**: `bvField` (`\eqref{BVmodel}`) and
   `bvzField` (`\eqref{BVzmodel}`) on `openPosOctant`, equilibrium classification by `v / σ ≤ y_f`
   vs `y_f < v / σ`, and exact trajectory equivalence under `(x, y, L) ↦ (x, y, L⁻¹)`.
2. **Positivity, monotonicity, and global well-posedness**: forward positivity on `openPosOctant`,
   monotonicity of shoot length $L(t)$ (antitonicity of $z(t) = L(t)^{-1}$), and global forward
   existence and uniqueness for nonnegative locally Lipschitz threshold functions `f`.
3. **3D Lyapunov ansatz, erratum counterexample, and sharp repair**: `bvzLyapunov` (`V_m`), exact
   derivative along `bvzField`, explicit counterexample `not_bvzLyapunov_deriv_nonpos_of_gt_min`
   disproving the line-324 bound `m > (v / σ) * (1 - log (v / σ))`, and the sharp repaired bound
   `-(v / σ * (1 - log (v / σ))) ≤ m` (strict `< m` for zero-dissipation characterization).
4. **Unbounded growth, dichotomy, and stopping criterion**: unbounded growth for `y_f < v / σ`,
   the Theorem 3 dichotomy for `v / σ < y_f` (with post-stopping reduction to Section 5 `α = 0`),
   and the Lyapunov stopping criterion valid for every `m : ℝ`.
5. **Concrete witnesses**: piecewise-linear and smooth $C^1$ threshold models.

## Main declarations

* `bvField`, `bvzField`, `openPosOctant`, `isOpen_openPosOctant`, `locallyLipschitzOn_bvzField`,
  `locallyLipschitzOn_bvField`, `bvField_eq_zero_iff_of_le`, `bvField_ne_zero_of_lt`,
  `bvField_sol_iff_bvzField_sol`
* `monotoneOn_length_of_bvField_Ici`, `mem_openPosOctant_of_bvField_Ici`,
  `isPositivelyInvariant_openPosOctant_bvField`
* `bvzLyapunov`, `hasFDerivAt_bvzLyapunov`, `fderiv_bvzLyapunov`, `continuousOn_bvzLyapunov`,
  `continuousOn_fderiv_bvzLyapunov`, `bvzLyapunov_fderiv_bvzField`
* `not_bvzLyapunov_deriv_nonpos_of_gt_min`, `not_forall_bvzLyapunov_deriv_nonpos_of_gt_min`,
  `nonneg_sub_div_mul_log_add_of_le`, `bvzLyapunov_fderiv_bvzField_nonpos`,
  `bvzLyapunov_fderiv_bvzField_eq_zero_iff`, `bvzLyapunov_antitoneOn_bvzField`
* `existsUnique_globalForwardODESol_bvzField`, `existsUnique_globalForwardODESol_bvField`
* `plantGrowth_tendsto_atTop_of_threshold_lt`, `plantGrowth_post_stopping_dampedPP`,
  `plantGrowth_dichotomy`, `plantGrowth_dichotomy_of_zNeZero`, `plantGrowth_stopping_criterion`
* `witness_plantGrowth_piecewiseLinear`, `witness_plantGrowth_smooth`

## Source correspondence

* `main.tex` (arXiv:2206.09561, Section 8, lines 280--348):
  * `\eqref{BVmodel}`, lines 283--296: `bvField`, `openPosOctant`, `bvField_eq_zero_iff_of_le`,
    `bvField_ne_zero_of_lt`.
  * `\eqref{BVzmodel}`, lines 303--310: `bvzField`, `bvField_sol_iff_bvzField_sol`.
  * `\eqref{Lyapunov3D}`, lines 313--328: `bvzLyapunov`, `bvzLyapunov_fderiv_bvzField`,
    `not_bvzLyapunov_deriv_nonpos_of_gt_min`, `bvzLyapunov_fderiv_bvzField_nonpos`,
    `bvzLyapunov_fderiv_bvzField_eq_zero_iff`.
  * Line 330: `plantGrowth_tendsto_atTop_of_threshold_lt`.
  * Theorem 3 (lines 331--337): `plantGrowth_dichotomy`, `plantGrowth_dichotomy_of_zNeZero`,
    `plantGrowth_post_stopping_dampedPP`.
  * Line 339: `plantGrowth_stopping_criterion`.

## Formalization Notes

* `main.tex` (arXiv:2206.09561, Section 8, line 324): the text
  correctly computes the global minimum of $y - \frac{v}{\sigma}\ln y$ for $y > 0$ as
  $\frac{v}{\sigma}(1 - \ln \frac{v}{\sigma})$, but omits the outer minus sign when choosing $m$
  for $y - \frac{v}{\sigma}\ln y + m \ge 0$, writing
  $m > \frac{v}{\sigma}(1 - \ln \frac{v}{\sigma})$ rather than
  $m \ge -\frac{v}{\sigma}(1 - \ln \frac{v}{\sigma})$. Disproved by
  `not_bvzLyapunov_deriv_nonpos_of_gt_min` and repaired in `bvzLyapunov_fderiv_bvzField_nonpos` and
  `bvzLyapunov_fderiv_bvzField_eq_zero_iff`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2206_09561

/-! ### 1. Vector Fields, Open Positive Octant, Equilibria, and Coordinate Equivalence -/

section VectorFieldsAndEquilibria

/-- Vector field of `\eqref{BVmodel}`: `((v - γ * x * y) / L, γ * x * y - σ * y, f y)`. -/
noncomputable def bvField (v γ σ : ℝ) (f : ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  fun p ↦ ((v - γ * p.1 * p.2.1) / p.2.2, γ * p.1 * p.2.1 - σ * p.2.1, f p.2.1)

/-- Defining equality for `bvField`. -/
theorem bvField_def (v γ σ : ℝ) (f : ℝ → ℝ) : bvField v γ σ f =
    fun p ↦ ((v - γ * p.1 * p.2.1) / p.2.2, γ * p.1 * p.2.1 - σ * p.2.1, f p.2.1) := rfl

/-- Pointwise evaluation of `bvField`. -/
@[simp, grind =]
theorem bvField_apply (v γ σ : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : bvField v γ σ f p =
    ((v - γ * p.1 * p.2.1) / p.2.2, γ * p.1 * p.2.1 - σ * p.2.1, f p.2.1) := rfl

/-- Vector field of `\eqref{BVzmodel}` (`z = L⁻¹`). -/
def bvzField (v γ σ : ℝ) (f : ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  fun p ↦ (v * p.2.2 - γ * p.2.2 * p.1 * p.2.1, γ * p.1 * p.2.1 - σ * p.2.1, -f p.2.1 * p.2.2 ^ 2)

/-- Defining equality for `bvzField`. -/
theorem bvzField_def (v γ σ : ℝ) (f : ℝ → ℝ) : bvzField v γ σ f = fun p ↦
    (v * p.2.2 - γ * p.2.2 * p.1 * p.2.1, γ * p.1 * p.2.1 - σ * p.2.1, -f p.2.1 * p.2.2 ^ 2) := rfl

/-- Pointwise evaluation of `bvzField`. -/
@[simp, grind =]
theorem bvzField_apply (v γ σ : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : bvzField v γ σ f p =
    (v * p.2.2 - γ * p.2.2 * p.1 * p.2.1, γ * p.1 * p.2.1 - σ * p.2.1, -f p.2.1 * p.2.2 ^ 2) := rfl

/-- The open positive octant $\{(x, y, w) \in \mathbb{R}^3 \mid x > 0,\; y > 0,\; w > 0\}$. -/
def openPosOctant : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2}

/-- Defining equality for `openPosOctant`. -/
theorem openPosOctant_def : openPosOctant = {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2} := rfl

/-- Membership characterization for `openPosOctant`. -/
@[simp, grind =]
theorem mem_openPosOctant_iff {p : ℝ × ℝ × ℝ} :
    p ∈ openPosOctant ↔ 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 := Iff.rfl

/-- `openPosOctant` is open in `ℝ × ℝ × ℝ`. -/
theorem isOpen_openPosOctant : IsOpen openPosOctant :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)))

/-- Continuity of `bvField v γ σ f` on `openPosOctant` when `ContinuousOn f (Ioi 0)`. -/
theorem continuousOn_bvField {v γ σ : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) :
    ContinuousOn (bvField v γ σ f) openPosOctant := by
  rw [bvField_def]
  refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_
    (hf.comp (continuous_fst.comp continuous_snd).continuousOn fun _ hp ↦ hp.2.1))
  · exact (continuousOn_const.sub ((continuousOn_const.mul continuous_fst.continuousOn).mul
      (continuous_fst.comp continuous_snd).continuousOn)).div
      (continuous_snd.comp continuous_snd).continuousOn fun _ hp ↦ hp.2.2.ne'
  · exact ((continuousOn_const.mul continuous_fst.continuousOn).mul
      (continuous_fst.comp continuous_snd).continuousOn).sub
      (continuousOn_const.mul (continuous_fst.comp continuous_snd).continuousOn)

/-- Global continuity of `bvzField v γ σ f` when `Continuous f`. -/
theorem continuous_bvzField {v γ σ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (bvzField v γ σ f) := by
  rw [bvzField_def]
  have hf_comp : Continuous (fun p : ℝ × ℝ × ℝ ↦ f p.2.1) :=
    hf.comp (continuous_fst.comp continuous_snd)
  fun_prop

/-- Continuity of `bvzField v γ σ f` on `openPosOctant` when `ContinuousOn f (Ioi 0)`. -/
theorem continuousOn_bvzField {v γ σ : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) :
    ContinuousOn (bvzField v γ σ f) openPosOctant := by
  rw [bvzField_def]
  refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ ?_)
  · exact (continuousOn_const.mul (continuous_snd.comp continuous_snd).continuousOn).sub
      (((continuousOn_const.mul (continuous_snd.comp continuous_snd).continuousOn).mul
        continuous_fst.continuousOn).mul (continuous_fst.comp continuous_snd).continuousOn)
  · exact ((continuousOn_const.mul continuous_fst.continuousOn).mul
      (continuous_fst.comp continuous_snd).continuousOn).sub
      (continuousOn_const.mul (continuous_fst.comp continuous_snd).continuousOn)
  · exact (hf.comp (continuous_fst.comp continuous_snd).continuousOn
      fun _ (hp : _ ∈ openPosOctant) ↦ hp.2.1).neg.mul
      ((continuous_snd.comp continuous_snd).continuousOn.pow 2)

private lemma abs_le_of_lipschitzOnWith {X : Type*} [PseudoMetricSpace X] {s U : Set X}
    {φ : X → ℝ} {K : ℝ≥0} {x a : X} (hx : x ∈ s) (hU : U ∈ 𝓝[s] x)
    (hK : LipschitzOnWith K φ U) (ha : a ∈ U) (hax : dist a x ≤ 1) : |φ a| ≤ |φ x| + K := by
  have hd := hK.dist_le_mul a ha x (mem_of_mem_nhdsWithin hx hU); rw [Real.dist_eq] at hd
  have h1 : |φ a - φ x| ≤ K * 1 := hd.trans (mul_le_mul_of_nonneg_left hax K.2)
  linarith [abs_sub_abs_le_abs_sub (φ a) (φ x)]

private lemma locallyLipschitzOn_mul_real {X : Type*} [PseudoMetricSpace X] {s : Set X}
    {g h : X → ℝ} (hg : LocallyLipschitzOn s g) (hh : LocallyLipschitzOn s h) :
    LocallyLipschitzOn s fun x ↦ g x * h x := fun x hx ↦ by
  obtain ⟨Kg, U₁, hU₁, hKg⟩ := hg hx; obtain ⟨Kh, U₂, hU₂, hKh⟩ := hh hx
  let B : ℝ≥0 := ⟨|g x|, abs_nonneg _⟩ + Kg; let C : ℝ≥0 := ⟨|h x|, abs_nonneg _⟩ + Kh
  refine ⟨Kg * C + B * Kh, U₁ ∩ U₂ ∩ (s ∩ ball x 1), inter_mem (inter_mem hU₁ hU₂)
    (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds x zero_lt_one))),
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  have hha : |h a| ≤ (C : ℝ) := abs_le_of_lipschitzOnWith hx hU₂ hKh ha.1.2 (mem_ball.mp ha.2.2).le
  have hgb : |g b| ≤ (B : ℝ) := abs_le_of_lipschitzOnWith hx hU₁ hKg hb.1.1 (mem_ball.mp hb.2.2).le
  have hdg := hKg.dist_le_mul a ha.1.1 b hb.1.1; have hdh := hKh.dist_le_mul a ha.1.2 b hb.1.2
  rw [Real.dist_eq] at hdg hdh ⊢
  rw [show g a * h a - g b * h b = (g a - g b) * h a + g b * (h a - h b) by ring]
  calc |(g a - g b) * h a + g b * (h a - h b)|
      ≤ |g a - g b| * |h a| + |g b| * |h a - h b| := by
        simpa only [abs_mul] using abs_add_le ((g a - g b) * h a) (g b * (h a - h b))
    _ ≤ ((Kg : ℝ) * dist a b) * (C : ℝ) + (B : ℝ) * ((Kh : ℝ) * dist a b) := by gcongr
    _ = ((Kg * C + B * Kh : ℝ≥0) : ℝ) * dist a b := by push_cast; ring

private lemma locallyLipschitzOn_prodMk {X Y Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] {s : Set X} {g : X → Y} {h : X → Z}
    (hg : LocallyLipschitzOn s g) (hh : LocallyLipschitzOn s h) :
    LocallyLipschitzOn s fun x ↦ (g x, h x) := fun x hx ↦ by
  obtain ⟨Kg, U₁, hU₁, hKg⟩ := hg hx; obtain ⟨Kh, U₂, hU₂, hKh⟩ := hh hx
  refine ⟨max Kg Kh, U₁ ∩ U₂, inter_mem hU₁ hU₂, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  rw [Prod.dist_eq]
  exact max_le
    ((hKg.dist_le_mul a ha.1 b hb.1).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg))
    ((hKh.dist_le_mul a ha.2 b hb.2).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right _ _)) dist_nonneg))

private lemma locallyLipschitzOn_comp_y {f : ℝ → ℝ} (hf : LocallyLipschitzOn (Ioi 0) f) :
    LocallyLipschitzOn openPosOctant (fun p : ℝ × ℝ × ℝ ↦ f p.2.1) := fun p hp ↦ by
  obtain ⟨Kf, U, hU, hKf⟩ := hf hp.2.1
  have hU' : U ∈ 𝓝 p.2.1 := by rwa [isOpen_Ioi.nhdsWithin_eq hp.2.1] at hU
  refine ⟨Kf, (fun q : ℝ × ℝ × ℝ ↦ q.2.1) ⁻¹' U,
    nhdsWithin_le_nhds ((continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds hU'),
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  have hdist : dist a.2.1 b.2.1 ≤ dist a b := by
    rw [Prod.dist_eq, Prod.dist_eq]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  exact (hKf.dist_le_mul a.2.1 ha b.2.1 hb).trans (mul_le_mul_of_nonneg_left hdist Kf.2)

private lemma locallyLipschitzOn_of_contDiffOn_openPosOctant {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g openPosOctant) : LocallyLipschitzOn openPosOctant g := fun _ hp ↦
  let ⟨K, U, hU, hK⟩ := (hg.contDiffAt (isOpen_openPosOctant.mem_nhds hp)).exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

/-- Local Lipschitz continuity of `bvzField v γ σ f` on `openPosOctant` whenever
`LocallyLipschitzOn (Ioi 0) f`. -/
theorem locallyLipschitzOn_bvzField (v γ σ : ℝ) {f : ℝ → ℝ}
    (hf : LocallyLipschitzOn (Ioi 0) f) :
    LocallyLipschitzOn openPosOctant (bvzField v γ σ f) := by
  rw [bvzField_def]
  have hc1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ v * p.2.2 - γ * p.2.2 * p.1 * p.2.1)
      openPosOctant :=
    ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).sub
      (((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).mul contDiff_fst).mul
        (contDiff_fst.comp contDiff_snd))).contDiffOn
  have hc2 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ γ * p.1 * p.2.1 - σ * p.2.1) openPosOctant :=
    (((contDiff_const.mul contDiff_fst).mul (contDiff_fst.comp contDiff_snd)).sub
      (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).contDiffOn
  have h3 := locallyLipschitzOn_mul_real (locallyLipschitzOn_comp_y hf).neg <|
    locallyLipschitzOn_of_contDiffOn_openPosOctant
      ((contDiff_snd.comp contDiff_snd).pow 2).contDiffOn
  exact locallyLipschitzOn_prodMk (locallyLipschitzOn_of_contDiffOn_openPosOctant hc1)
    (locallyLipschitzOn_prodMk (locallyLipschitzOn_of_contDiffOn_openPosOctant hc2) h3)

/-- Local Lipschitz continuity of `bvField v γ σ f` on `openPosOctant` whenever
`LocallyLipschitzOn (Ioi 0) f`. -/
theorem locallyLipschitzOn_bvField (v γ σ : ℝ) {f : ℝ → ℝ}
    (hf : LocallyLipschitzOn (Ioi 0) f) :
    LocallyLipschitzOn openPosOctant (bvField v γ σ f) := by
  rw [bvField_def]
  have hc1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ (v - γ * p.1 * p.2.1) / p.2.2) openPosOctant :=
    ((contDiffOn_const.sub
      ((contDiffOn_const.mul contDiffOn_fst).mul (contDiff_fst.comp contDiff_snd).contDiffOn)).div
      (contDiff_snd.comp contDiff_snd).contDiffOn fun _ hp ↦ hp.2.2.ne')
  have hc2 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ γ * p.1 * p.2.1 - σ * p.2.1) openPosOctant :=
    (((contDiff_const.mul contDiff_fst).mul (contDiff_fst.comp contDiff_snd)).sub
      (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).contDiffOn
  exact locallyLipschitzOn_prodMk (locallyLipschitzOn_of_contDiffOn_openPosOctant hc1)
    (locallyLipschitzOn_prodMk (locallyLipschitzOn_of_contDiffOn_openPosOctant hc2)
      (locallyLipschitzOn_comp_y hf))

private lemma bvField_eq_zero_coords {v γ σ : ℝ} {f : ℝ → ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ) {p : ℝ × ℝ × ℝ} (hp : p ∈ openPosOctant)
    (hp0 : bvField v γ σ f p = 0) :
    p.1 = σ / γ ∧ p.2.1 = v / σ ∧ f p.2.1 = 0 := by
  have h1 : (v - γ * p.1 * p.2.1) / p.2.2 = 0 := congrArg Prod.fst hp0
  have h2 : γ * p.1 * p.2.1 - σ * p.2.1 = 0 := congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.1) hp0
  have h3 : f p.2.1 = 0 := congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.2) hp0
  have hx : p.1 = σ / γ := eq_div_of_mul_eq hγ.ne' <| by
    have hfac : (γ * p.1 - σ) * p.2.1 = 0 := by linarith
    linarith [(mul_eq_zero.mp hfac).resolve_right hp.2.1.ne']
  have hnum : v - γ * p.1 * p.2.1 = 0 := (div_eq_zero_iff.mp h1).resolve_right hp.2.2.ne'
  rw [hx, mul_div_cancel₀ _ hγ.ne'] at hnum
  exact ⟨hx, eq_div_of_mul_eq hσ.ne' (by linarith), h3⟩

/-- Equilibria of `bvField v γ σ f` in `openPosOctant` when `v / σ ≤ y_f`: precisely the line
`{(σ / γ, v / σ, L) | L > 0}`. -/
theorem bvField_eq_zero_iff_of_le {v γ σ y_f : ℝ} {f : ℝ → ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ) (hf : ∀ y, f y = 0 ↔ y ≤ y_f)
    (hle : v / σ ≤ y_f) {p : ℝ × ℝ × ℝ} (hp : p ∈ openPosOctant) :
    bvField v γ σ f p = 0 ↔ p.1 = σ / γ ∧ p.2.1 = v / σ ∧ 0 < p.2.2 := by
  refine ⟨fun hp0 ↦ by
    obtain ⟨hx, hy, _⟩ := bvField_eq_zero_coords hγ hσ hp hp0; exact ⟨hx, hy, hp.2.2⟩,
    fun ⟨hx, hy, _⟩ ↦ ?_⟩
  rw [bvField_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_zero, Prod.snd_zero]
  · rw [hx, hy]; field_simp [hγ.ne', hσ.ne']; ring
  · rw [hx, hy]; field_simp [hγ.ne', hσ.ne']; ring
  · rw [hy, hf]; exact hle

/-- Membership and equilibrium characterization for `bvField v γ σ f` in `openPosOctant` when
`v / σ ≤ y_f`. -/
theorem mem_openPosOctant_and_bvField_eq_zero_iff {v γ σ y_f : ℝ} {f : ℝ → ℝ}
    (hv : 0 < v) (hγ : 0 < γ) (hσ : 0 < σ) (hf : ∀ y, f y = 0 ↔ y ≤ y_f)
    (hle : v / σ ≤ y_f) {p : ℝ × ℝ × ℝ} :
    (p ∈ openPosOctant ∧ bvField v γ σ f p = 0) ↔
      p.1 = σ / γ ∧ p.2.1 = v / σ ∧ 0 < p.2.2 := by
  refine ⟨fun ⟨hp, hp0⟩ ↦ (bvField_eq_zero_iff_of_le hγ hσ hf hle hp).mp hp0, fun h ↦ ?_⟩
  have hp : p ∈ openPosOctant :=
    mem_openPosOctant_iff.mpr ⟨h.1 ▸ div_pos hσ hγ, h.2.1 ▸ div_pos hv hσ, h.2.2⟩
  exact ⟨hp, (bvField_eq_zero_iff_of_le hγ hσ hf hle hp).mpr h⟩

/-- When `y_f < v / σ`, `bvField v γ σ f` has no equilibria in `openPosOctant`. -/
theorem bvField_ne_zero_of_lt {v γ σ y_f : ℝ} {f : ℝ → ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ) (hf : ∀ y, f y = 0 ↔ y ≤ y_f)
    (hlt : y_f < v / σ) {p : ℝ × ℝ × ℝ} (hp : p ∈ openPosOctant) :
    bvField v γ σ f p ≠ 0 := fun hp0 ↦ by
  obtain ⟨_, hy, h3⟩ := bvField_eq_zero_coords hγ hσ hp hp0
  rw [hy, hf] at h3; linarith

private lemma bvToBvz_apply_eq_iff {p p₀ : ℝ × ℝ × ℝ} :
    (p.1, p.2.1, p.2.2⁻¹) = (p₀.1, p₀.2.1, p₀.2.2⁻¹) ↔ p = p₀ := by
  simp [Prod.ext_iff, inv_inj]

private lemma mem_openPosOctant_bvToBvz_iff {p : ℝ × ℝ × ℝ} :
    (p.1, p.2.1, p.2.2⁻¹) ∈ openPosOctant ↔ p ∈ openPosOctant := by
  simp [mem_openPosOctant_iff, inv_pos]

private lemma hasDerivWithinAt_fst {p : ℝ → ℝ × ℝ × ℝ} {d : ℝ × ℝ × ℝ} {J : Set ℝ} {t : ℝ}
    (hp : HasDerivWithinAt p d J t) : HasDerivWithinAt (fun s ↦ (p s).1) d.1 J t :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hp

private lemma hasDerivWithinAt_snd_fst {p : ℝ → ℝ × ℝ × ℝ} {d : ℝ × ℝ × ℝ} {J : Set ℝ} {t : ℝ}
    (hp : HasDerivWithinAt p d J t) : HasDerivWithinAt (fun s ↦ (p s).2.1) d.2.1 J t := by
  simpa only [Function.comp_def, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] using
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t hp

private lemma hasDerivWithinAt_snd_snd {p : ℝ → ℝ × ℝ × ℝ} {d : ℝ × ℝ × ℝ} {J : Set ℝ} {t : ℝ}
    (hp : HasDerivWithinAt p d J t) : HasDerivWithinAt (fun s ↦ (p s).2.2) d.2.2 J t := by
  simpa only [Function.comp_def, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd'] using
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t hp

private lemma hasDerivWithinAt_bvToBvz_iff {v γ σ : ℝ} {f : ℝ → ℝ}
    {p : ℝ → ℝ × ℝ × ℝ} {J : Set ℝ} {t : ℝ} (hpL : (p t).2.2 ≠ 0) :
    HasDerivWithinAt p (bvField v γ σ f (p t)) J t ↔
      HasDerivWithinAt (fun s ↦ ((p s).1, (p s).2.1, (p s).2.2⁻¹))
        (bvzField v γ σ f ((p t).1, (p t).2.1, (p t).2.2⁻¹)) J t := by
  constructor
  · intro hp
    have hx' : HasDerivWithinAt (fun s ↦ (p s).1)
        (v * (p t).2.2⁻¹ - γ * (p t).2.2⁻¹ * (p t).1 * (p t).2.1) J t :=
      (hasDerivWithinAt_fst hp).congr_deriv (by simp [bvField_apply]; field_simp [hpL])
    have hy' : HasDerivWithinAt (fun s ↦ (p s).2.1)
        (γ * (p t).1 * (p t).2.1 - σ * (p t).2.1) J t := hasDerivWithinAt_snd_fst hp
    have hz' : HasDerivWithinAt (fun s ↦ (p s).2.2⁻¹) (-f (p t).2.1 * ((p t).2.2⁻¹) ^ 2) J t :=
      ((hasDerivWithinAt_snd_snd hp).inv hpL).congr_deriv
        (by simp [bvField_apply]; field_simp [hpL])
    simpa only [bvzField_apply] using hx'.prodMk (hy'.prodMk hz')
  · intro hq
    have hx' : HasDerivWithinAt (fun s ↦ (p s).1)
        ((v - γ * (p t).1 * (p t).2.1) / (p t).2.2) J t :=
      (hasDerivWithinAt_fst hq).congr_deriv (by simp [bvzField_apply]; field_simp [hpL])
    have hy' : HasDerivWithinAt (fun s ↦ (p s).2.1)
        (γ * (p t).1 * (p t).2.1 - σ * (p t).2.1) J t := hasDerivWithinAt_snd_fst hq
    have hL : HasDerivWithinAt (fun s ↦ (p s).2.2) (f (p t).2.1) J t :=
      (((hasDerivWithinAt_snd_snd hq).inv (inv_ne_zero hpL)).congr
        (fun _ _ ↦ (inv_inv _).symm) (inv_inv _).symm).congr_deriv
        (by simp [bvzField_apply]; field_simp [hpL])
    simpa only [bvField_apply] using hx'.prodMk (hy'.prodMk hL)

private lemma bvToBvz_on_iff {v γ σ : ℝ} {f : ℝ → ℝ} {J : Set ℝ} {p : ℝ → ℝ × ℝ × ℝ} :
    ((∀ t ∈ J, p t ∈ openPosOctant) ∧
      ∀ t ∈ J, HasDerivWithinAt p (bvField v γ σ f (p t)) J t) ↔
    ((∀ t ∈ J, ((p t).1, (p t).2.1, (p t).2.2⁻¹) ∈ openPosOctant) ∧
      ∀ t ∈ J, HasDerivWithinAt (fun s ↦ ((p s).1, (p s).2.1, (p s).2.2⁻¹))
        (bvzField v γ σ f ((p t).1, (p t).2.1, (p t).2.2⁻¹)) J t) :=
  ⟨fun ⟨hm, hd⟩ ↦ ⟨fun t ht ↦ mem_openPosOctant_bvToBvz_iff.mpr (hm t ht),
      fun t ht ↦ (hasDerivWithinAt_bvToBvz_iff (hm t ht).2.2.ne').mp (hd t ht)⟩,
    fun ⟨hm, hd⟩ ↦ ⟨fun t ht ↦ mem_openPosOctant_bvToBvz_iff.mp (hm t ht),
      fun t ht ↦ (hasDerivWithinAt_bvToBvz_iff
        (mem_openPosOctant_bvToBvz_iff.mp (hm t ht)).2.2.ne').mpr (hd t ht)⟩⟩

/-- Exact equivalence between local forward ODE solutions on `[0, T]` in `openPosOctant` of
`bvField` and `bvzField` under `(x, y, L) ↦ (x, y, L⁻¹)`. -/
theorem bvField_localSol_iff_bvzField_localSol {v γ σ : ℝ} {f : ℝ → ℝ}
    {p₀ : ℝ × ℝ × ℝ} {T : ℝ} {p : ℝ → ℝ × ℝ × ℝ} :
    ODE.IsLocalForwardODESol (bvField v γ σ f) openPosOctant p₀ T p ↔
      ODE.IsLocalForwardODESol (bvzField v γ σ f) openPosOctant (p₀.1, p₀.2.1, p₀.2.2⁻¹) T
        (fun t ↦ ((p t).1, (p t).2.1, (p t).2.2⁻¹)) :=
  ⟨fun hp ↦ let h := bvToBvz_on_iff.mp ⟨fun _ ht ↦ hp.mem_domain ht,
      fun _ ht ↦ hp.hasDerivWithinAt ht⟩; ⟨hp.nonneg, by simp [hp.apply_zero], h.1, h.2⟩,
    fun hq ↦ let h := bvToBvz_on_iff.mpr ⟨fun _ ht ↦ hq.mem_domain ht,
      fun _ ht ↦ hq.hasDerivWithinAt ht⟩
      ⟨hq.nonneg, bvToBvz_apply_eq_iff.mp hq.apply_zero, h.1, h.2⟩⟩

/-- Exact equivalence between half-open forward ODE solutions on `[0, T)` in `openPosOctant` of
`bvField` and `bvzField` under `(x, y, L) ↦ (x, y, L⁻¹)`. -/
theorem bvField_icoSol_iff_bvzField_icoSol {v γ σ : ℝ} {f : ℝ → ℝ}
    {p₀ : ℝ × ℝ × ℝ} {T : ℝ} {p : ℝ → ℝ × ℝ × ℝ} :
    ODE.IsForwardODESolIco (bvField v γ σ f) openPosOctant p₀ T p ↔
      ODE.IsForwardODESolIco (bvzField v γ σ f) openPosOctant (p₀.1, p₀.2.1, p₀.2.2⁻¹) T
        (fun t ↦ ((p t).1, (p t).2.1, (p t).2.2⁻¹)) :=
  ⟨fun hp ↦ let h := bvToBvz_on_iff.mp ⟨fun _ ht ↦ hp.mem_domain ht,
      fun _ ht ↦ hp.hasDerivWithinAt ht⟩; ⟨hp.pos, by simp [hp.apply_zero], h.1, h.2⟩,
    fun hq ↦ let h := bvToBvz_on_iff.mpr ⟨fun _ ht ↦ hq.mem_domain ht,
      fun _ ht ↦ hq.hasDerivWithinAt ht⟩
      ⟨hq.pos, bvToBvz_apply_eq_iff.mp hq.apply_zero, h.1, h.2⟩⟩

/-- Exact equivalence between global forward ODE solutions on `[0, ∞)` in `openPosOctant` of
`bvField` and `bvzField` under `(x, y, L) ↦ (x, y, L⁻¹)`. -/
theorem bvField_sol_iff_bvzField_sol {v γ σ : ℝ} {f : ℝ → ℝ}
    {p₀ : ℝ × ℝ × ℝ} {p : ℝ → ℝ × ℝ × ℝ} :
    ODE.IsGlobalForwardODESol (bvField v γ σ f) openPosOctant p₀ p ↔
      ODE.IsGlobalForwardODESol (bvzField v γ σ f) openPosOctant (p₀.1, p₀.2.1, p₀.2.2⁻¹)
        (fun t ↦ ((p t).1, (p t).2.1, (p t).2.2⁻¹)) :=
  ⟨fun hp ↦ let h := bvToBvz_on_iff.mp ⟨fun _ ht ↦ hp.mem_domain ht,
      fun _ ht ↦ hp.hasDerivWithinAt ht⟩; ⟨by simp [hp.apply_zero], h.1, h.2⟩,
    fun hq ↦ let h := bvToBvz_on_iff.mpr ⟨fun _ ht ↦ hq.mem_domain ht,
      fun _ ht ↦ hq.hasDerivWithinAt ht⟩; ⟨bvToBvz_apply_eq_iff.mp hq.apply_zero, h.1, h.2⟩⟩

end VectorFieldsAndEquilibria

/-! ### 2. Positivity Preservation and Length Monotonicity -/

section PositivityAndMonotonicity

private lemma monotoneOn_snd_snd_of_hasDerivWithinAt_Ico {v γ σ : ℝ} {f : ℝ → ℝ} {T : ℝ}
    {p : ℝ → ℝ × ℝ × ℝ} (hf_nn : ∀ y, 0 ≤ f y)
    (hp : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (bvField v γ σ f (p t)) (Ico 0 T) t) :
    MonotoneOn (fun t ↦ (p t).2.2) (Ico 0 T) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T)
    (fun t ht ↦ (hasDerivWithinAt_snd_snd (hp t ht)).continuousWithinAt)
    (fun t ht ↦ (hasDerivWithinAt_snd_snd (hp t (interior_subset ht))).mono interior_subset)
    (fun _ _ ↦ hf_nn _)

private lemma fst_pos_of_hasDerivWithinAt_bvField_Ico {v γ σ : ℝ} {f : ℝ → ℝ} {T : ℝ}
    {p : ℝ → ℝ × ℝ × ℝ} (hv : 0 < v) (hx0 : 0 < (p 0).1)
    (hL_pos : ∀ t ∈ Ico 0 T, 0 < (p t).2.2)
    (hp : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (bvField v γ σ f (p t)) (Ico 0 T) t) :
    ∀ t ∈ Ico 0 T, 0 < (p t).1 := fun t ht ↦ by
  have hx_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun u ↦ (p u).1)
      ((v - γ * (p s).1 * (p s).2.1) / (p s).2.2) (Ico 0 T) s := fun s hs ↦
    hasDerivWithinAt_fst (hp s hs)
  have hx_cont : ContinuousOn (fun u ↦ (p u).1) (Ico 0 T) := fun s hs ↦
    (hx_deriv s hs).continuousWithinAt
  by_contra hnot
  let S : Set ℝ := {s ∈ Icc 0 t | (p s).1 ≤ 0}
  have hS_closed : IsClosed S :=
    (hx_cont.mono fun _ (hs : _ ∈ Icc 0 t) ↦
      ⟨hs.1, hs.2.trans_lt ht.2⟩).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar : ℝ := sInf S
  have hmem : tstar ∈ S :=
    hS_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, not_lt.mp hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have htstar_pos : 0 < tstar :=
    lt_of_le_of_ne hmem.1.1 (fun h0 ↦ by linarith [h0.symm ▸ hmem.2])
  have hpos_before : ∀ s ∈ Ico 0 tstar, 0 < (p s).1 := fun s hs ↦ by
    by_contra hle; push Not at hle
    exact (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩
      ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hle⟩)
  have hge0 : 0 ≤ (p tstar).1 := by
    have htend : Tendsto (fun u ↦ (p u).1) (𝓝[Ico 0 tstar] tstar) (𝓝 ((p tstar).1)) :=
      (hx_cont tstar ⟨hmem.1.1, hmem.1.2.trans_lt ht.2⟩).mono_left <|
        nhdsWithin_mono tstar fun _ hs ↦ ⟨hs.1, hs.2.le.trans_lt (hmem.1.2.trans_lt ht.2)⟩
    have : (𝓝[Ico 0 tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs ↦ (hpos_before s hs).le)
  have hxstar0 : (p tstar).1 = 0 := le_antisymm hmem.2 hge0
  have hd_at : HasDerivAt (fun u ↦ (p u).1) (v / (p tstar).2.2) tstar := by
    have h := (hx_deriv tstar ⟨hmem.1.1, hmem.1.2.trans_lt ht.2⟩).hasDerivAt
      (Ico_mem_nhds htstar_pos (hmem.1.2.trans_lt ht.2))
    simpa only [hxstar0, mul_zero, zero_mul, sub_zero] using h
  have hd_pos : 0 < v / (p tstar).2.2 :=
    div_pos hv (hL_pos tstar ⟨hmem.1.1, hmem.1.2.trans_lt ht.2⟩)
  have hslope :
      Tendsto (slope (fun u ↦ (p u).1) tstar) (𝓝[<] tstar) (𝓝 (v / (p tstar).2.2)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd_at).mono_left
      (nhdsWithin_mono tstar fun _ (hr : _ < tstar) ↦ ne_of_lt hr)
  have hslope_le : ∀ᶠ s in 𝓝[<] tstar, slope (fun u ↦ (p u).1) tstar s ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT htstar_pos] with s hs
    rw [slope_def_field, hxstar0, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hpos_before s ⟨hs.1.le, hs.2⟩).le
      (sub_nonpos.mpr hs.2.le)
  linarith [le_of_tendsto hslope hslope_le]

/-- Along any solution `p` of `bvField v γ σ f` on `[0, T)` starting in `openPosOctant` with
`0 < v` and `∀ y, 0 ≤ f y`, the solution stays in `openPosOctant` and `(p ·).2.2` is monotone on
`[0, T)`. -/
theorem mem_openPosOctant_of_bvField_Ico {v γ σ T : ℝ} {f : ℝ → ℝ}
    (hv : 0 < v) (hf_nn : ∀ y, 0 ≤ f y) {p : ℝ → ℝ × ℝ × ℝ}
    (hp0 : p 0 ∈ openPosOctant)
    (hp : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (bvField v γ σ f (p t)) (Ico 0 T) t) :
    (∀ t ∈ Ico 0 T, p t ∈ openPosOctant) ∧ MonotoneOn (fun t ↦ (p t).2.2) (Ico 0 T) := by
  have hmono := monotoneOn_snd_snd_of_hasDerivWithinAt_Ico hf_nn hp
  have hL_pos : ∀ t ∈ Ico 0 T, 0 < (p t).2.2 := fun t ht ↦
    lt_of_lt_of_le hp0.2.2 (hmono ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht ht.1)
  have hx_cont : ContinuousOn (fun u ↦ (p u).1) (Ico 0 T) := fun s hs ↦
    (hasDerivWithinAt_fst (hp s hs)).continuousWithinAt
  have hy_deriv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun u ↦ (p u).2.1) ((γ * (p s).1 - σ) • (p s).2.1) (Ico 0 T) s :=
    fun s hs ↦ (hasDerivWithinAt_snd_fst (hp s hs)).congr_deriv (by simp [smul_eq_mul]; ring)
  have hy_pos : ∀ t ∈ Ico 0 T, 0 < (p t).2.1 := fun t ht ↦ by
    have heq := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ico
      ((continuousOn_const.mul hx_cont).sub continuousOn_const) hy_deriv
      ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht
    rw [heq, smul_eq_mul]; exact mul_pos (Real.exp_pos _) hp0.2.1
  have hx_pos := fst_pos_of_hasDerivWithinAt_bvField_Ico hv hp0.1 hL_pos hp
  exact ⟨fun t ht ↦ mem_openPosOctant_iff.mpr ⟨hx_pos t ht, hy_pos t ht, hL_pos t ht⟩, hmono⟩

/-- Along any forward solution `p` of `bvField v γ σ f` on `[0, ∞)` starting in `openPosOctant`
with `0 < v` and `∀ y, 0 ≤ f y`, `p t ∈ openPosOctant` for all `t ≥ 0` and `(p ·).2.2` is
monotone on `[0, ∞)`. -/
theorem mem_openPosOctant_of_bvField_Ici {v γ σ : ℝ} {f : ℝ → ℝ}
    (hv : 0 < v) (hf_nn : ∀ y, 0 ≤ f y) {p : ℝ → ℝ × ℝ × ℝ}
    (hp0 : p 0 ∈ openPosOctant)
    (hp : ∀ t ∈ Ici 0, HasDerivWithinAt p (bvField v γ σ f (p t)) (Ici 0) t) :
    (∀ t ≥ 0, p t ∈ openPosOctant) ∧ MonotoneOn (fun t ↦ (p t).2.2) (Ici 0) :=
  ⟨fun t ht ↦ (mem_openPosOctant_of_bvField_Ico (T := t + 1) hv hf_nn hp0
      (fun s hs ↦ (hp s hs.1).mono Ico_subset_Ici_self)).1 t ⟨ht, by linarith⟩,
    fun a ha b hb hab ↦ (mem_openPosOctant_of_bvField_Ico (T := b + 1) hv hf_nn hp0
      (fun s hs ↦ (hp s hs.1).mono Ico_subset_Ici_self)).2 ⟨ha, by linarith⟩ ⟨hb, by linarith⟩ hab⟩

/-- Monotonicity of shoot length `t ↦ (p t).2.2` along any global forward solution of `bvField` in
`openPosOctant` when `∀ y, 0 ≤ f y`. -/
theorem monotoneOn_length_of_bvField_Ici {v γ σ : ℝ} {f : ℝ → ℝ} (hf_nn : ∀ y, 0 ≤ f y)
    {p₀ : ℝ × ℝ × ℝ} {p : ℝ → ℝ × ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (bvField v γ σ f) openPosOctant p₀ p) :
    MonotoneOn (fun t ↦ (p t).2.2) (Set.Ici 0) := fun _ ha b hb hab ↦
  (monotoneOn_snd_snd_of_hasDerivWithinAt_Ico (T := b + 1) hf_nn
    (fun s hs ↦ (hp.hasDerivWithinAt hs.1).mono Ico_subset_Ici_self))
    ⟨ha, by linarith [show (0 : ℝ) ≤ b from hb]⟩
    ⟨hb, by linarith [show (0 : ℝ) ≤ b from hb]⟩ hab

/-- `openPosOctant` is positively invariant under `bvField v γ σ f` whenever `0 < v` and
`∀ y, 0 ≤ f y`. -/
theorem isPositivelyInvariant_openPosOctant_bvField {v γ σ : ℝ} {f : ℝ → ℝ}
    (hv : 0 < v) (hf_nn : ∀ y, 0 ≤ f y) :
    ODE.IsPositivelyInvariant (bvField v γ σ f) openPosOctant := fun _ hp hp0 _ ht ↦
  (mem_openPosOctant_of_bvField_Ici hv hf_nn (hp.apply_zero.symm ▸ hp0) hp.2.2).1 _ ht

/-- Antitonicity of `t ↦ (q t).2.2` along any half-open forward solution of `bvzField` on `[0, T)`
in `openPosOctant` when `∀ y, 0 ≤ f y`. -/
theorem antitoneOn_z_of_bvzField_Ico {v γ σ T : ℝ} {f : ℝ → ℝ} (hf_nn : ∀ y, 0 ≤ f y)
    {p₀ : ℝ × ℝ × ℝ} {q : ℝ → ℝ × ℝ × ℝ}
    (hq : ODE.IsForwardODESolIco (bvzField v γ σ f) openPosOctant p₀ T q) :
    AntitoneOn (fun t ↦ (q t).2.2) (Ico 0 T) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
    (fun t ht ↦ (hasDerivWithinAt_snd_snd (hq.hasDerivWithinAt ht)).continuousWithinAt)
    (fun t ht ↦ (hasDerivWithinAt_snd_snd (hq.hasDerivWithinAt (interior_subset ht))).mono
      interior_subset)
    (fun t _ ↦ by simpa only [bvzField_apply, neg_mul] using
      neg_nonpos.mpr (mul_nonneg (hf_nn _) (sq_nonneg _)))

/-- Antitonicity of `t ↦ (q t).2.2` along any global forward solution of `bvzField` in
`openPosOctant` when `∀ y, 0 ≤ f y`. -/
theorem antitoneOn_z_of_bvzField_Ici {v γ σ : ℝ} {f : ℝ → ℝ} (hf_nn : ∀ y, 0 ≤ f y)
    {p₀ : ℝ × ℝ × ℝ} {q : ℝ → ℝ × ℝ × ℝ}
    (hq : ODE.IsGlobalForwardODESol (bvzField v γ σ f) openPosOctant p₀ q) :
    AntitoneOn (fun t ↦ (q t).2.2) (Set.Ici 0) := fun a ha b hb hab ↦
  antitoneOn_z_of_bvzField_Ico hf_nn
    (hq.restrict_Ico (by linarith [show (0 : ℝ) ≤ b from hb] : 0 < b + 1))
    ⟨ha, by linarith [show (0 : ℝ) ≤ b from hb]⟩
    ⟨hb, by linarith [show (0 : ℝ) ≤ b from hb]⟩ hab

end PositivityAndMonotonicity

/-! ### 3. 3D Lyapunov Function, Line-324 Erratum Counterexample, and Sharp Repair -/

section Lyapunov3DAndErratum

/-- Three-dimensional Lyapunov ansatz `\eqref{Lyapunov3D}`. -/
noncomputable def bvzLyapunov (v γ σ m : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun p ↦ γ * p.1 - σ * Real.log p.1 + γ * p.2.2 * p.2.1 -
    γ * p.2.2 * (v / σ) * Real.log p.2.1 + m * γ * p.2.2

/-- Defining equality for `bvzLyapunov`. -/
theorem bvzLyapunov_def (v γ σ m : ℝ) : bvzLyapunov v γ σ m = fun p ↦ γ * p.1 - σ * Real.log p.1 +
    γ * p.2.2 * p.2.1 - γ * p.2.2 * (v / σ) * Real.log p.2.1 + m * γ * p.2.2 := rfl

/-- Pointwise evaluation of `bvzLyapunov`. -/
@[simp, grind =]
theorem bvzLyapunov_apply (v γ σ m : ℝ) (p : ℝ × ℝ × ℝ) : bvzLyapunov v γ σ m p =
    γ * p.1 - σ * Real.log p.1 + γ * p.2.2 * p.2.1 -
      γ * p.2.2 * (v / σ) * Real.log p.2.1 + m * γ * p.2.2 := rfl

/-- Exact Fréchet derivative of `bvzLyapunov v γ σ m` at `(x, y, z)` with `x > 0, y > 0`. -/
theorem hasFDerivAt_bvzLyapunov (v γ σ m : ℝ) {p : ℝ × ℝ × ℝ} (hx : 0 < p.1) (hy : 0 < p.2.1) :
    HasFDerivAt (bvzLyapunov v γ σ m)
      ((γ - σ / p.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (γ * p.2.2 - γ * p.2.2 * (v / σ) / p.2.1) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (γ * (p.2.1 - (v / σ) * Real.log p.2.1 + m)) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p := by
  let px := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let py := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let pz := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hpx : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1) px p := px.hasFDerivAt
  have hpy : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1) py p := py.hasFDerivAt
  have hpz : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2) pz p := pz.hasFDerivAt
  have hlogx : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ Real.log q.1) (p.1⁻¹ • px) p :=
    (hpx.log hx.ne').congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp)
  have hlogy : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ Real.log q.2.1) (p.2.1⁻¹ • py) p :=
    (hpy.log hy.ne').congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp)
  have ht1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ γ * q.1 - σ * Real.log q.1)
      ((γ - σ / p.1) • px) p :=
    ((hpx.const_mul γ).sub (hlogx.const_mul σ)).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ by simp [div_eq_mul_inv]; ring)
  have ht2 := (hpz.const_mul γ).fun_mul hpy
  have ht3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ γ * q.2.2 * (v / σ) * Real.log q.2.1)
      ((γ * p.2.2 * (v / σ)) • (p.2.1⁻¹ • py) + Real.log p.2.1 • ((γ * (v / σ)) • pz)) p :=
    (((hpz.const_mul (γ * (v / σ))).fun_mul hlogy).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by ring)).congr_fderiv (ContinuousLinearMap.ext fun q ↦ by
        simp only [py, pz, add_apply, smul_apply, ContinuousLinearMap.coe_comp,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
          smul_eq_mul]; ring)
  refine (((ht1.add (ht2.sub ht3)).add (hpz.const_mul (m * γ))).congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, bvzLyapunov_apply]; ring)).congr_fderiv
    (ContinuousLinearMap.ext fun q ↦ ?_)
  simp only [px, py, pz, add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', Function.comp_apply,
    smul_eq_mul, div_eq_mul_inv]
  ring

/-- Formula for `fderiv ℝ (bvzLyapunov v γ σ m) p` at `(x, y, z)` with `x > 0, y > 0`. -/
theorem fderiv_bvzLyapunov (v γ σ m : ℝ) {p : ℝ × ℝ × ℝ} (hx : 0 < p.1) (hy : 0 < p.2.1) :
    fderiv ℝ (bvzLyapunov v γ σ m) p =
      (γ - σ / p.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (γ * p.2.2 - γ * p.2.2 * (v / σ) / p.2.1) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (γ * (p.2.1 - (v / σ) * Real.log p.2.1 + m)) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) :=
  (hasFDerivAt_bvzLyapunov v γ σ m hx hy).fderiv

/-- Continuity of `bvzLyapunov v γ σ m` on `{p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1}`. -/
theorem continuousOn_bvzLyapunov (v γ σ m : ℝ) :
    ContinuousOn (bvzLyapunov v γ σ m) {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1} :=
  fun _ hp ↦ (hasFDerivAt_bvzLyapunov v γ σ m hp.1 hp.2).continuousAt.continuousWithinAt

/-- Continuity of `fderiv ℝ (bvzLyapunov v γ σ m)` on `{p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1}`. -/
theorem continuousOn_fderiv_bvzLyapunov (v γ σ m : ℝ) :
    ContinuousOn (fderiv ℝ (bvzLyapunov v γ σ m)) {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1} := by
  let S : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2.1}
  have h1 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ γ - σ / p.1) S :=
    continuousOn_const.sub (continuousOn_const.div continuous_fst.continuousOn fun _ hp ↦ hp.1.ne')
  have h2 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ γ * p.2.2 - γ * p.2.2 * (v / σ) / p.2.1) S :=
    (continuousOn_const.mul (continuous_snd.comp continuous_snd).continuousOn).sub
      (((continuousOn_const.mul (continuous_snd.comp continuous_snd).continuousOn).mul
        continuousOn_const).div (continuous_fst.comp continuous_snd).continuousOn
        fun _ hp ↦ hp.2.ne')
  have hlog : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ Real.log p.2.1) S :=
    Real.continuousOn_log.comp (continuous_fst.comp continuous_snd).continuousOn fun _ hp ↦ hp.2.ne'
  have h3 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ γ * (p.2.1 - (v / σ) * Real.log p.2.1 + m)) S :=
    continuousOn_const.mul ((((continuous_fst.comp continuous_snd).continuousOn).sub
      (continuousOn_const.mul hlog)).add continuousOn_const)
  exact (((h1.smul continuousOn_const).add (h2.smul continuousOn_const)).add
    (h3.smul continuousOn_const)).congr fun _ hp ↦ fderiv_bvzLyapunov v γ σ m hp.1 hp.2

/-- Exact derivative of `bvzLyapunov v γ σ m` along `bvzField v γ σ f` whenever `γ ≠ 0`,
`σ ≠ 0`, `0 < p.1`, and `0 < p.2.1`. -/
theorem bvzLyapunov_fderiv_bvzField {v γ σ m : ℝ} {f : ℝ → ℝ}
    (hγ : γ ≠ 0) (hσ : σ ≠ 0) {p : ℝ × ℝ × ℝ} (hx : 0 < p.1) (hy : 0 < p.2.1) :
    fderiv ℝ (bvzLyapunov v γ σ m) p (bvzField v γ σ f p) =
      -(γ ^ 2 * v * p.2.2 / (σ * p.1)) * (p.1 - σ / γ) ^ 2 -
        γ * f p.2.1 * (p.2.1 - (v / σ) * Real.log p.2.1 + m) * p.2.2 ^ 2 := by
  rw [fderiv_bvzLyapunov v γ σ m hx hy]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coe_snd', Function.comp_apply, smul_eq_mul, bvzField_apply]
  field_simp [hx.ne', hy.ne', hγ, hσ]; ring

private lemma lipschitzWith_max_sub (c : ℝ) : LipschitzWith 1 (fun y : ℝ ↦ max (y - c) 0) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rcases le_total (a - c) 0 with ha | ha <;> rcases le_total (b - c) 0 with hb | hb
    · simp [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb, abs_sub_comm]
      linarith [le_abs_self (b - a)]
    · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
      linarith [le_abs_self (a - b)]
    · rw [max_eq_left ha, max_eq_left hb, sub_sub_sub_cancel_right]

/-- **Line-324 Erratum Counterexample**: the paper's condition `m > (v / σ) * (1 - log (v / σ))`
does not make `bvzLyapunov` a Lyapunov function on `openPosOctant`. For
`v = 9, γ = 1, σ = 1, m = 0, y_f = 10` and `f(y) = max (y - 10) 0`, all paper hypotheses hold
(including `v / σ < y_f`, `LocallyLipschitzOn (Ioi 0) f`, and `∀ y, 0 ≤ f y`) and
`9 * (1 - log 9) < 0`, yet the time derivative at `(1, 11, 1) ∈ openPosOctant` is positive. -/
theorem not_bvzLyapunov_deriv_nonpos_of_gt_min :
    let v : ℝ := 9; let γ : ℝ := 1; let σ : ℝ := 1; let m : ℝ := 0; let y_f : ℝ := 10
    let f : ℝ → ℝ := fun y ↦ max (y - 10) 0; let p : ℝ × ℝ × ℝ := (1, 11, 1)
    0 < v ∧ 0 < γ ∧ 0 < σ ∧ 0 < y_f ∧ v / σ < y_f ∧
      Continuous f ∧ Monotone f ∧ LocallyLipschitzOn (Ioi 0) f ∧
      (∀ y, 0 ≤ f y) ∧ (∀ y, f y = 0 ↔ y ≤ y_f) ∧
      p ∈ openPosOctant ∧ (v / σ) * (1 - Real.log (v / σ)) < m ∧
      0 < fderiv ℝ (bvzLyapunov v γ σ m) p (bvzField v γ σ f p) := by
  intro v γ σ m y_f f p
  have hexp2 : Real.exp 2 < 9 := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have hlog9 : 2 < Real.log 9 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hexp2
  have hlog11 : 2 < Real.log 11 := hlog9.trans (Real.log_lt_log (by norm_num) (by norm_num))
  refine ⟨by norm_num, one_pos, one_pos, by norm_num, by norm_num, by fun_prop,
    fun _ _ hab ↦ max_le_max (sub_le_sub_right hab 10) le_rfl,
    (lipschitzWith_max_sub 10).locallyLipschitz.locallyLipschitzOn,
    fun _ ↦ le_max_right _ _, fun y ↦ by dsimp [f, y_f]; rw [max_eq_right_iff, sub_nonpos],
    mem_openPosOctant_iff.mpr ⟨one_pos, by norm_num, one_pos⟩,
    by dsimp [v, σ, m]; nlinarith, ?_⟩
  rw [bvzLyapunov_fderiv_bvzField one_ne_zero one_ne_zero one_pos (by norm_num)]
  dsimp [v, γ, σ, m, f, p]; rw [show max ((11 : ℝ) - 10) 0 = 1 by norm_num]; nlinarith

/-- Negation of the literal universal claim from line 324 of the source preprint (including
`v / σ < y_f`, `LocallyLipschitzOn (Ioi 0) f`, and `∀ y, 0 ≤ f y`). -/
theorem not_forall_bvzLyapunov_deriv_nonpos_of_gt_min :
    ¬ ∀ v γ σ m y_f : ℝ, ∀ f : ℝ → ℝ,
      0 < v → 0 < γ → 0 < σ → 0 < y_f → v / σ < y_f →
      Continuous f → Monotone f → LocallyLipschitzOn (Ioi 0) f →
      (∀ y, 0 ≤ f y) → (∀ y, f y = 0 ↔ y ≤ y_f) →
      (v / σ) * (1 - Real.log (v / σ)) < m →
      ∀ p ∈ openPosOctant,
        fderiv ℝ (bvzLyapunov v γ σ m) p (bvzField v γ σ f p) ≤ 0 := fun h ↦ by
  obtain ⟨hv, hγ, hσ, hyf, hvσ, hfc, hfm, hflip, hfnn, hf0, hp, hm, hpos⟩ :=
    not_bvzLyapunov_deriv_nonpos_of_gt_min
  exact absurd
    (h 9 1 1 0 10 (fun y ↦ max (y - 10) 0) hv hγ hσ hyf hvσ hfc hfm hflip hfnn hf0 hm _ hp)
    (not_le_of_gt hpos)

/-- Sharp lower bound: `0 ≤ y - (v / σ) * log y + m` for `y > 0` when
`-(v / σ * (1 - log (v / σ))) ≤ m`. -/
theorem nonneg_sub_div_mul_log_add_of_le {v σ m y : ℝ}
    (hv : 0 < v) (hσ : 0 < σ) (hm : -(v / σ * (1 - Real.log (v / σ))) ≤ m) (hy : 0 < y) :
    0 ≤ y - (v / σ) * Real.log y + m := by
  have hmin := linearSubLogMin_le zero_lt_one (div_pos hv hσ) hy
  simp only [one_mul, div_one] at hmin; linarith

/-- Strict lower bound: `0 < y - (v / σ) * log y + m` for `y > 0` when
`-(v / σ * (1 - log (v / σ))) < m`. -/
theorem pos_sub_div_mul_log_add_of_lt {v σ m y : ℝ}
    (hv : 0 < v) (hσ : 0 < σ) (hm : -(v / σ * (1 - Real.log (v / σ))) < m) (hy : 0 < y) :
    0 < y - (v / σ) * Real.log y + m := by
  have hmin := linearSubLogMin_le zero_lt_one (div_pos hv hσ) hy
  simp only [one_mul, div_one] at hmin; linarith

/-- **Repaired Lyapunov nonpositivity**: under `0 < v, γ, σ`, `0 ≤ f p.2.1`, and the repaired
bound `-(v / σ * (1 - Real.log (v / σ))) ≤ m`, `bvzLyapunov v γ σ m` has nonpositive derivative
along `bvzField v γ σ f` at every point with `0 < p.1`, `0 < p.2.1`, and `0 ≤ p.2.2`. -/
theorem bvzLyapunov_fderiv_bvzField_nonpos {v γ σ m : ℝ} {f : ℝ → ℝ}
    (hv : 0 < v) (hγ : 0 < γ) (hσ : 0 < σ)
    (hm : -(v / σ * (1 - Real.log (v / σ))) ≤ m)
    {p : ℝ × ℝ × ℝ} (hx : 0 < p.1) (hy : 0 < p.2.1) (hz : 0 ≤ p.2.2) (hf : 0 ≤ f p.2.1) :
    fderiv ℝ (bvzLyapunov v γ σ m) p (bvzField v γ σ f p) ≤ 0 := by
  rw [bvzLyapunov_fderiv_bvzField hγ.ne' hσ.ne' hx hy]
  have h1 : 0 ≤ γ ^ 2 * v * p.2.2 / (σ * p.1) * (p.1 - σ / γ) ^ 2 := by positivity
  have h2 := nonneg_sub_div_mul_log_add_of_le hv hσ hm hy
  have h3 : 0 ≤ γ * f p.2.1 * (p.2.1 - (v / σ) * Real.log p.2.1 + m) * p.2.2 ^ 2 := by positivity
  linarith

/-- **Sharp zero-dissipation locus on `openPosOctant`**: under `0 < v, γ, σ`, `∀ y, 0 ≤ f y`,
and strict `-(v / σ * (1 - Real.log (v / σ))) < m`, the derivative of `bvzLyapunov v γ σ m` along
`bvzField v γ σ f` vanishes at `p ∈ openPosOctant` if and only if `p.1 = σ / γ ∧ f p.2.1 = 0`. -/
theorem bvzLyapunov_fderiv_bvzField_eq_zero_iff {v γ σ m : ℝ} {f : ℝ → ℝ}
    (hv : 0 < v) (hγ : 0 < γ) (hσ : 0 < σ)
    (hm : -(v / σ * (1 - Real.log (v / σ))) < m) (hf : ∀ y, 0 ≤ f y)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ openPosOctant) :
    fderiv ℝ (bvzLyapunov v γ σ m) p (bvzField v γ σ f p) = 0 ↔
      p.1 = σ / γ ∧ f p.2.1 = 0 := by
  have hx := hp.1; have hy := hp.2.1; have hz := hp.2.2
  rw [bvzLyapunov_fderiv_bvzField hγ.ne' hσ.ne' hx hy]
  have hlog_pos := pos_sub_div_mul_log_add_of_lt hv hσ hm hy
  have h1_pos : 0 < γ ^ 2 * v * p.2.2 / (σ * p.1) := by positivity
  have h2_pos : 0 < γ * (p.2.1 - (v / σ) * Real.log p.2.1 + m) * p.2.2 ^ 2 := by positivity
  have ht1 : 0 ≤ (γ ^ 2 * v * p.2.2 / (σ * p.1)) * (p.1 - σ / γ) ^ 2 := by positivity
  have ht2 : 0 ≤ γ * f p.2.1 * (p.2.1 - (v / σ) * Real.log p.2.1 + m) * p.2.2 ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hγ.le (hf _)) hlog_pos.le) (sq_nonneg _)
  refine ⟨fun heq ↦ ?_, fun ⟨hx_eq, hf_eq⟩ ↦ by rw [hx_eq, hf_eq]; simp⟩
  have hz1 : (γ ^ 2 * v * p.2.2 / (σ * p.1)) * (p.1 - σ / γ) ^ 2 = 0 := by linarith
  have hz2 : f p.2.1 * (γ * (p.2.1 - (v / σ) * Real.log p.2.1 + m) * p.2.2 ^ 2) = 0 := by linarith
  exact ⟨by linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left h1_pos.ne')],
    (mul_eq_zero.mp hz2).resolve_right h2_pos.ne'⟩

/-- **Boundary-inclusive zero-dissipation locus**: on `{p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 ≤ p.2.2}`,
the derivative of `bvzLyapunov v γ σ m` along `bvzField v γ σ f` vanishes if and only if
`p.2.2 = 0` or `p.1 = σ / γ ∧ f p.2.1 = 0`. -/
theorem bvzLyapunov_fderiv_bvzField_eq_zero_nonneg_iff {v γ σ m : ℝ} {f : ℝ → ℝ}
    (hv : 0 < v) (hγ : 0 < γ) (hσ : 0 < σ)
    (hm : -(v / σ * (1 - Real.log (v / σ))) < m) (hf : ∀ y, 0 ≤ f y)
    {p : ℝ × ℝ × ℝ} (hx : 0 < p.1) (hy : 0 < p.2.1) (hz : 0 ≤ p.2.2) :
    fderiv ℝ (bvzLyapunov v γ σ m) p (bvzField v γ σ f p) = 0 ↔
      p.2.2 = 0 ∨ (p.1 = σ / γ ∧ f p.2.1 = 0) := by
  rcases hz.eq_or_lt with hz0 | hz_pos
  · rw [bvzLyapunov_fderiv_bvzField hγ.ne' hσ.ne' hx hy, ← hz0]; simp
  · rw [bvzLyapunov_fderiv_bvzField_eq_zero_iff hv hγ hσ hm hf
      (mem_openPosOctant_iff.mpr ⟨hx, hy, hz_pos⟩)]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hz_pos.ne'⟩

/-- Antitonicity of `bvzLyapunov v γ σ m` along half-open forward solutions of `bvzField` on
`[0, T)` in `openPosOctant` under `-(v / σ * (1 - Real.log (v / σ))) ≤ m`. -/
theorem bvzLyapunov_antitoneOn_bvzField_Ico {v γ σ m T : ℝ} {f : ℝ → ℝ}
    (hv : 0 < v) (hγ : 0 < γ) (hσ : 0 < σ)
    (hm : -(v / σ * (1 - Real.log (v / σ))) ≤ m) (hf_nn : ∀ y, 0 ≤ f y)
    {p₀ : ℝ × ℝ × ℝ} {q : ℝ → ℝ × ℝ × ℝ}
    (hq : ODE.IsForwardODESolIco (bvzField v γ σ f) openPosOctant p₀ T q) :
    AntitoneOn (bvzLyapunov v γ σ m ∘ q) (Ico 0 T) := by
  have hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt (bvzLyapunov v γ σ m ∘ q)
      (fderiv ℝ (bvzLyapunov v γ σ m) (q t) (bvzField v γ σ f (q t))) (Ico 0 T) t := fun t ht ↦ by
    have hqt := hq.mem_domain ht
    have hfd := (hasFDerivAt_bvzLyapunov v γ σ m hqt.1 hqt.2.1).comp_hasDerivWithinAt
      t (hq.hasDerivWithinAt ht)
    rwa [← fderiv_bvzLyapunov v γ σ m hqt.1 hqt.2.1] at hfd
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
  have hqt := hq.mem_domain (interior_subset ht)
  exact bvzLyapunov_fderiv_bvzField_nonpos hv hγ hσ hm hqt.1 hqt.2.1 hqt.2.2.le (hf_nn _)

/-- Antitonicity of `bvzLyapunov v γ σ m` along global forward solutions of `bvzField` in
`openPosOctant` under `-(v / σ * (1 - Real.log (v / σ))) ≤ m`. -/
theorem bvzLyapunov_antitoneOn_bvzField {v γ σ m : ℝ} {f : ℝ → ℝ}
    (hv : 0 < v) (hγ : 0 < γ) (hσ : 0 < σ)
    (hm : -(v / σ * (1 - Real.log (v / σ))) ≤ m) (hf_nn : ∀ y, 0 ≤ f y)
    {p₀ : ℝ × ℝ × ℝ} {q : ℝ → ℝ × ℝ × ℝ}
    (hq : ODE.IsGlobalForwardODESol (bvzField v γ σ f) openPosOctant p₀ q) :
    AntitoneOn (bvzLyapunov v γ σ m ∘ q) (Set.Ici 0) := fun a ha b hb hab ↦
  bvzLyapunov_antitoneOn_bvzField_Ico hv hγ hσ hm hf_nn
    (hq.restrict_Ico (by linarith [show (0 : ℝ) ≤ b from hb] : 0 < b + 1))
    ⟨ha, by linarith [show (0 : ℝ) ≤ b from hb]⟩
    ⟨hb, by linarith [show (0 : ℝ) ≤ b from hb]⟩ hab

private lemma linearSubLog_fst_le_of_bvzLyapunov_le {v γ σ m C : ℝ} {w : ℝ × ℝ × ℝ}
    (hv : 0 < v) (hγ : 0 < γ) (hσ : 0 < σ) (hm : -(v / σ * (1 - Real.log (v / σ))) ≤ m)
    (hw : w ∈ openPosOctant) (hV : bvzLyapunov v γ σ m w ≤ C) :
    γ * w.1 - σ * Real.log w.1 ≤ C := by
  have hterm : 0 ≤ γ * w.2.2 * (w.2.1 - (v / σ) * Real.log w.2.1 + m) :=
    mul_nonneg (mul_nonneg hγ.le hw.2.2.le) (nonneg_sub_div_mul_log_add_of_le hv hσ hm hw.2.1)
  rw [bvzLyapunov_apply] at hV; linarith

end Lyapunov3DAndErratum

/-! ### 4. Global Forward Existence and Uniqueness on the Open Positive Octant -/

section GlobalWellPosedness

/-- **Global forward well-posedness for `\eqref{BVzmodel}`**: whenever `0 < v, γ, σ`,
`LocallyLipschitzOn (Ioi 0) f`, `∀ y, 0 ≤ f y`, and `p₀ ∈ openPosOctant`, there exists a unique
global forward ODE solution of `bvzField v γ σ f` on `[0, ∞)` staying inside `openPosOctant`. -/
theorem existsUnique_globalForwardODESol_bvzField {v γ σ : ℝ} {f : ℝ → ℝ} {p₀ : ℝ × ℝ × ℝ}
    (hv : 0 < v) (hγ : 0 < γ) (hσ : 0 < σ)
    (hf_lip : LocallyLipschitzOn (Ioi 0) f) (hf_nn : ∀ y, 0 ≤ f y)
    (hp₀ : p₀ ∈ openPosOctant) :
    ∃ q : ℝ → ℝ × ℝ × ℝ,
      ODE.IsGlobalForwardODESol (bvzField v γ σ f) openPosOctant p₀ q ∧
      ∀ r : ℝ → ℝ × ℝ × ℝ,
        ODE.IsGlobalForwardODESol (bvzField v γ σ f) openPosOctant p₀ r →
          Set.EqOn r q (Set.Ici 0) := by
  have hlip := locallyLipschitzOn_bvzField v γ σ hf_lip
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_openPosOctant hlip hp₀ with
    ⟨q, hq, huniq⟩ | ⟨T_max, hT_pos, q, _, hq, _, hexit⟩
  · exact ⟨q, hq, huniq⟩
  · exfalso
    let m : ℝ := (v / σ) * (Real.log (v / σ) - 1) + 1
    have hm : -(v / σ * (1 - Real.log (v / σ))) ≤ m := by dsimp [m]; linarith
    have hanti_V := bvzLyapunov_antitoneOn_bvzField_Ico hv hγ hσ hm hf_nn hq
    let C₀ : ℝ := bvzLyapunov v γ σ m p₀
    obtain ⟨xmin, xmax, hxmin, _, hbox_x⟩ := exists_compactBox_of_linearSubLog_le hγ hσ C₀
    have hqx_box : ∀ t ∈ Ico 0 T_max, (q t).1 ∈ Icc xmin xmax := fun t ht ↦
      hbox_x (q t).1 (hq.mem_domain ht).1 <|
        linearSubLog_fst_le_of_bvzLyapunov_le hv hγ hσ hm (hq.mem_domain ht) <| by
          simpa only [Function.comp_apply, hq.apply_zero] using hanti_V ⟨le_rfl, hT_pos⟩ ht ht.1
    have hqx_cont : ContinuousOn (fun u ↦ (q u).1) (Ico 0 T_max) := fun s hs ↦
      (hasDerivWithinAt_fst (hq.hasDerivWithinAt hs)).continuousWithinAt
    have hy_deriv : ∀ s ∈ Ico 0 T_max,
        HasDerivWithinAt (fun u ↦ (q u).2.1) ((γ * (q s).1 - σ) • (q s).2.1)
          (Ico 0 T_max) s := fun s hs ↦
      (hasDerivWithinAt_snd_fst (hq.hasDerivWithinAt hs)).congr_deriv
        (by simp [bvzField_apply, smul_eq_mul]; ring)
    let ymin : ℝ := Real.exp (-σ * T_max) * p₀.2.1
    let ymax : ℝ := Real.exp (max 0 (γ * xmax - σ) * T_max) * p₀.2.1
    have hymin_pos : 0 < ymin := mul_pos (Real.exp_pos _) hp₀.2.1
    have hy_box : ∀ t ∈ Ico 0 T_max, (q t).2.1 ∈ Icc ymin ymax := fun t ht ↦ by
      have heq := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ico
        ((continuousOn_const.mul hqx_cont).sub continuousOn_const) hy_deriv
        ⟨le_rfl, hT_pos⟩ ht
      have hsub : uIcc 0 t ⊆ Ico 0 T_max := by
        rw [uIcc_of_le ht.1]; exact fun _ hu ↦ ⟨hu.1, hu.2.trans_lt ht.2⟩
      have hg_int : IntervalIntegrable (fun u ↦ γ * (q u).1 - σ) MeasureTheory.volume 0 t :=
        ((continuousOn_const.mul hqx_cont).sub continuousOn_const).mono hsub |>.intervalIntegrable
      have hint_lo : -σ * T_max ≤ ∫ u in (0 : ℝ)..t, (γ * (q u).1 - σ) := by
        have hmono := intervalIntegral.integral_mono_on ht.1
          (intervalIntegrable_const (c := -σ)) hg_int
          fun u hu ↦ by have hux := (hq.mem_domain ⟨hu.1, hu.2.trans_lt ht.2⟩).1; nlinarith
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        exact (show -σ * T_max ≤ t * (-σ) by nlinarith [ht.2]).trans hmono
      have hint_hi : ∫ u in (0 : ℝ)..t, (γ * (q u).1 - σ) ≤ max 0 (γ * xmax - σ) * T_max := by
        have hmono := intervalIntegral.integral_mono_on ht.1 hg_int
          (intervalIntegrable_const (c := max 0 (γ * xmax - σ)))
          fun u hu ↦ (sub_le_sub_right (mul_le_mul_of_nonneg_left
            (hqx_box u ⟨hu.1, hu.2.trans_lt ht.2⟩).2 hγ.le) σ).trans (le_max_right _ _)
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        linarith [mul_le_mul_of_nonneg_left ht.2.le (le_max_left (0 : ℝ) (γ * xmax - σ))]
      rw [heq, smul_eq_mul, hq.apply_zero]
      exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hint_lo) hp₀.2.1.le,
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hint_hi) hp₀.2.1.le⟩
    obtain ⟨Mf0, hMf0⟩ := (isCompact_Icc.image_of_continuousOn
      (hf_lip.continuousOn.mono fun _ hy ↦ hymin_pos.trans_le hy.1)).isBounded.exists_norm_le
    let Mf : ℝ := max Mf0 0
    have hf_bd : ∀ t ∈ Ico 0 T_max, f (q t).2.1 ≤ Mf := fun t ht ↦
      (le_abs_self _).trans ((hMf0 _ ⟨(q t).2.1, hy_box t ht, rfl⟩).trans (le_max_left _ _))
    have hz_upper : ∀ t ∈ Ico 0 T_max, (q t).2.2 ≤ p₀.2.2 := fun t ht ↦ by
      simpa [hq.apply_zero] using antitoneOn_z_of_bvzField_Ico hf_nn hq ⟨le_rfl, hT_pos⟩ ht ht.1
    have hL_deriv : ∀ t ∈ Ico 0 T_max,
        HasDerivWithinAt (fun u ↦ (q u).2.2⁻¹ - Mf * u) (f (q t).2.1 - Mf) (Ico 0 T_max) t :=
      fun t ht ↦ by
        have hzt := (hq.mem_domain ht).2.2
        exact (((hasDerivWithinAt_snd_snd (hq.hasDerivWithinAt ht)).inv hzt.ne').congr_deriv
          (by simp [bvzField_apply]; field_simp [hzt.ne'])).sub
          (by simpa using ((hasDerivAt_id' t).const_mul Mf).hasDerivWithinAt)
    have hanti_L := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T_max)
      (fun t ht ↦ (hL_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hL_deriv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ sub_nonpos.mpr (hf_bd t (interior_subset ht)))
    let zmin : ℝ := (p₀.2.2⁻¹ + Mf * T_max)⁻¹
    have hzmin_pos : 0 < zmin :=
      inv_pos.mpr (by positivity [inv_pos.mpr hp₀.2.2, le_max_right Mf0 0])
    have hz_lower : ∀ t ∈ Ico 0 T_max, zmin ≤ (q t).2.2 := fun t ht ↦ by
      have hle := hanti_L ⟨le_rfl, hT_pos⟩ ht ht.1
      dsimp only at hle; rw [hq.apply_zero, mul_zero, sub_zero] at hle
      exact inv_le_of_inv_le₀ (hq.mem_domain ht).2.2
        (by linarith [mul_le_mul_of_nonneg_left ht.2.le (le_max_right Mf0 0)])
    let K : Set (ℝ × ℝ × ℝ) := Icc xmin xmax ×ˢ (Icc ymin ymax ×ˢ Icc zmin p₀.2.2)
    obtain ⟨t₀, ht₀, hout⟩ := hexit K (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      fun _ hw ↦ mem_openPosOctant_iff.mpr
        ⟨hxmin.trans_le hw.1.1, hymin_pos.trans_le hw.2.1.1, hzmin_pos.trans_le hw.2.2.1⟩
    exact hout t₀ ⟨le_rfl, ht₀.2⟩
      ⟨hqx_box t₀ ht₀, hy_box t₀ ht₀, hz_lower t₀ ht₀, hz_upper t₀ ht₀⟩

/-- **Global forward well-posedness for `\eqref{BVmodel}`**: whenever `0 < v, γ, σ`,
`LocallyLipschitzOn (Ioi 0) f`, `∀ y, 0 ≤ f y`, and `p₀ ∈ openPosOctant`, there exists a unique
global forward ODE solution `p` of `bvField v γ σ f` on `[0, ∞)` inside `openPosOctant`, and
shoot length `(p ·).2.2` is monotone on `[0, ∞)`. -/
theorem existsUnique_globalForwardODESol_bvField {v γ σ : ℝ} {f : ℝ → ℝ} {p₀ : ℝ × ℝ × ℝ}
    (hv : 0 < v) (hγ : 0 < γ) (hσ : 0 < σ)
    (hf_lip : LocallyLipschitzOn (Ioi 0) f) (hf_nn : ∀ y, 0 ≤ f y)
    (hp₀ : p₀ ∈ openPosOctant) :
    ∃ p : ℝ → ℝ × ℝ × ℝ,
      ODE.IsGlobalForwardODESol (bvField v γ σ f) openPosOctant p₀ p ∧
      MonotoneOn (fun t ↦ (p t).2.2) (Set.Ici 0) ∧
      ∀ r : ℝ → ℝ × ℝ × ℝ,
        ODE.IsGlobalForwardODESol (bvField v γ σ f) openPosOctant p₀ r →
          Set.EqOn r p (Set.Ici 0) := by
  have hq₀ : (p₀.1, p₀.2.1, p₀.2.2⁻¹) ∈ openPosOctant := mem_openPosOctant_bvToBvz_iff.mpr hp₀
  obtain ⟨q, hq, _⟩ := existsUnique_globalForwardODESol_bvzField hv hγ hσ hf_lip hf_nn hq₀
  let p : ℝ → ℝ × ℝ × ℝ := fun t ↦ ((q t).1, (q t).2.1, (q t).2.2⁻¹)
  have hp : ODE.IsGlobalForwardODESol (bvField v γ σ f) openPosOctant p₀ p :=
    bvField_sol_iff_bvzField_sol.mpr (by simpa [p, inv_inv] using hq)
  exact ⟨p, hp, monotoneOn_length_of_bvField_Ici hf_nn hp,
    fun r hr ↦ ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_bvField v γ σ hf_lip) hr hp⟩

end GlobalWellPosedness

/-! ### 5. Unbounded Growth, Threshold Dichotomy, and Simulation Stopping Criterion -/

section AsymptoticsAndDichotomy

private lemma exists_tendsto_of_antitoneOn_bddBelow_Ici {g : ℝ → ℝ}
    (hg : AntitoneOn g (Set.Ici 0)) (hbdd : ∀ t ≥ 0, 0 ≤ g t) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto g atTop (𝓝 L) := by
  have hbdd_below : BddBelow (g '' Ici 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hbdd t ht⟩
  have hne : (g '' Ici 0).Nonempty := ⟨g 0, 0, le_rfl, rfl⟩
  let L : ℝ := sInf (g '' Ici 0)
  refine ⟨L, le_csInf hne (by rintro _ ⟨t, ht, rfl⟩; exact hbdd t ht), tendsto_order.mpr ⟨fun a ha ↦
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ha.trans_le (csInf_le hbdd_below ⟨t, ht, rfl⟩),
    fun b hb ↦ by
      obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hb
      exact (eventually_ge_atTop t₁).mono fun t ht ↦ (hg ht₁ (ht₁.trans ht) ht).trans_lt hlt⟩⟩

private lemma tendsto_of_tendsto_shift {α : Type*} [TopologicalSpace α] {F : ℝ → α} {a : α}
    {T : ℝ} (h : Tendsto (fun t ↦ F (t + T)) atTop (𝓝 a)) : Tendsto F atTop (𝓝 a) := by
  have hcomp := h.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
  simpa only [Function.comp_def, id_eq, neg_add_cancel_right] using hcomp

private lemma tendsto_inv_atTop_of_inv_tendsto_zero {L : ℝ → ℝ}
    (hpos : ∀ t ≥ 0, 0 < L t) (hz : Tendsto (fun t ↦ (L t)⁻¹) atTop (𝓝 0)) :
    Tendsto L atTop atTop :=
  (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hz, (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ inv_pos.mpr (hpos t ht)⟩)).congr
    fun t ↦ inv_inv (L t)

/-- Core convergence helper for `\eqref{BVmodel}` with `ContinuousOn f (Ioi 0)` when `(p t).2.2⁻¹`
converges to `z_star > 0`: the transformed trajectory remains in a compact box inside
`openPosOctant`, so `omegaLimitSet` forces `(p t).1 → σ / γ`, `(p t).2.1 → v / σ`, and
`f (v / σ) = 0`. -/
theorem bvField_tendsto_of_inv_tendsto_pos {v γ σ z_star : ℝ} {f : ℝ → ℝ}
    {p₀ : ℝ × ℝ × ℝ} {p : ℝ → ℝ × ℝ × ℝ}
    (hv : 0 < v) (hγ : 0 < γ) (hσ : 0 < σ)
    (hf_cont : ContinuousOn f (Ioi 0)) (hf_nn : ∀ y, 0 ≤ f y)
    (hp : ODE.IsGlobalForwardODESol (bvField v γ σ f) openPosOctant p₀ p)
    (hz_pos : 0 < z_star) (hz_lim : Tendsto (fun t ↦ (p t).2.2⁻¹) atTop (𝓝 z_star)) :
    Tendsto (fun t ↦ (p t).1) atTop (𝓝 (σ / γ)) ∧
      Tendsto (fun t ↦ (p t).2.1) atTop (𝓝 (v / σ)) ∧ f (v / σ) = 0 := by
  let q : ℝ → ℝ × ℝ × ℝ := fun t ↦ ((p t).1, (p t).2.1, (p t).2.2⁻¹)
  have hq := bvField_sol_iff_bvzField_sol.mp hp
  have hanti_z := antitoneOn_z_of_bvzField_Ici hf_nn hq
  have hz_ge : ∀ t ≥ 0, z_star ≤ (q t).2.2 := fun t ht ↦
    le_of_tendsto hz_lim ((eventually_ge_atTop t).mono fun s hs ↦ hanti_z ht (ht.trans hs) hs)
  have hz_le : ∀ t ≥ 0, (q t).2.2 ≤ (q 0).2.2 := fun t ht ↦ hanti_z le_rfl ht ht
  let m : ℝ := (v / σ) * (Real.log (v / σ) - 1) + 1
  have hm_lt : -(v / σ * (1 - Real.log (v / σ))) < m := by dsimp [m]; linarith
  have hanti_V := bvzLyapunov_antitoneOn_bvzField hv hγ hσ hm_lt.le hf_nn hq
  let C₀ : ℝ := bvzLyapunov v γ σ m (q 0)
  have hV_le : ∀ t ≥ 0, bvzLyapunov v γ σ m (q t) ≤ C₀ := fun t ht ↦ by
    simpa only [Function.comp_apply] using hanti_V le_rfl ht ht
  obtain ⟨xmin, xmax, hxmin, _, hbox_x⟩ := exists_compactBox_of_linearSubLog_le hγ hσ C₀
  let mx : ℝ := σ * (1 - Real.log (σ / γ)); let Cy : ℝ := (C₀ - mx) / (γ * z_star) - m
  have hy_sub : ∀ t ≥ 0, 1 * (q t).2.1 - (v / σ) * Real.log (q t).2.1 ≤ Cy := fun t ht ↦ by
    have hqt := hq.mem_domain ht; have hmx := linearSubLogMin_le hγ hσ hqt.1
    have hlog_nn := nonneg_sub_div_mul_log_add_of_le hv hσ hm_lt.le hqt.2.1
    have hVt := hV_le t ht; rw [bvzLyapunov_apply] at hVt
    have hprod : γ * z_star * ((q t).2.1 - (v / σ) * Real.log (q t).2.1 + m) ≤ C₀ - mx := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hz_ge t ht) hγ.le) hlog_nn
      dsimp [mx] at hmx ⊢; linarith
    have hdiv := (le_div_iff₀' (mul_pos hγ hz_pos)).mpr hprod; dsimp [Cy]; linarith
  obtain ⟨ymin, ymax, hymin, _, hbox_y⟩ :=
    exists_compactBox_of_linearSubLog_le zero_lt_one (div_pos hv hσ) Cy
  let K : Set (ℝ × ℝ × ℝ) := Icc xmin xmax ×ˢ (Icc ymin ymax ×ˢ Icc z_star (q 0).2.2)
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK_open : K ⊆ openPosOctant := fun _ hw ↦ mem_openPosOctant_iff.mpr
    ⟨hxmin.trans_le hw.1.1, hymin.trans_le hw.2.1.1, hz_pos.trans_le hw.2.2.1⟩
  have hqK : ∀ t ≥ 0, q t ∈ K := fun t ht ↦
    ⟨hbox_x (q t).1 (hq.mem_domain ht).1 (linearSubLog_fst_le_of_bvzLyapunov_le hv hγ hσ hm_lt.le
      (hq.mem_domain ht) (hV_le t ht)),
     hbox_y (q t).2.1 (hq.mem_domain ht).2.1 (hy_sub t ht), hz_ge t ht, hz_le t ht⟩
  obtain ⟨hΩ_ne, _, hΩ_sub_K⟩ := omegaLimitSet_isCompact_nonempty_of_isCompact_range hK_comp hqK
  have hlyap : ∀ w ∈ ODE.omegaLimitSet q ∩ openPosOctant,
      fderiv ℝ (bvzLyapunov v γ σ m) w (bvzField v γ σ f w) = 0 :=
    lyapunov_omegaLimit_subset (continuousOn_bvzField hf_cont)
      (fun w hw ↦ by rw [fderiv_bvzLyapunov v γ σ m hw.1 hw.2.1]
                     exact hasFDerivAt_bvzLyapunov v γ σ m hw.1 hw.2.1)
      ((continuousOn_fderiv_bvzLyapunov v γ σ m).mono fun _ hw ↦ ⟨hw.1, hw.2.1⟩)
      (fun w hw ↦ bvzLyapunov_fderiv_bvzField_nonpos hv hγ hσ hm_lt.le hw.1 hw.2.1 hw.2.2.le
        (hf_nn _))
      (fun t ht ↦ hq.mem_domain ht) (fun t ht ↦ hq.hasDerivWithinAt ht)
  have hΩ_z : ∀ w ∈ ODE.omegaLimitSet q, w.2.2 = z_star := fun w hw ↦ by
    obtain ⟨t_seq, _, ht_top, hlim_w⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge 0).mp hw
    exact tendsto_nhds_unique
      ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hlim_w) (hz_lim.comp ht_top)
  have hΩ_xf : ∀ w ∈ ODE.omegaLimitSet q, w.1 = σ / γ ∧ f w.2.1 = 0 := fun w hw ↦
    (bvzLyapunov_fderiv_bvzField_eq_zero_iff hv hγ hσ hm_lt hf_nn (hK_open (hΩ_sub_K hw))).mp
      (hlyap w ⟨hw, hK_open (hΩ_sub_K hw)⟩)
  have hΩ_eq : ∀ w ∈ ODE.omegaLimitSet q, w = (σ / γ, v / σ, z_star) := fun w hw ↦ by
    obtain ⟨ζ, hζ0, hζ_mem, hζ_deriv⟩ :=
      exists_globalForwardODESol_in_omegaLimitSet_of_isCompact hK_comp
        ((continuousOn_bvzField hf_cont).mono hK_open) hqK (fun t ht ↦ hq.hasDerivWithinAt ht) hw
    have hfield_fst : (bvzField v γ σ f w).1 = 0 := (uniqueDiffOn_Ici 0 0 le_rfl).eq_deriv _
      (by simpa only [hζ0] using
        hasDerivWithinAt_fst ((hζ_deriv 0 le_rfl).hasDerivWithinAt (s := Ici 0)))
      ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (σ / γ)).congr
        (fun t ht ↦ (hΩ_xf (ζ t) (hζ_mem t ht).1).1) (hζ0 ▸ (hΩ_xf w hw).1))
    have hwx := (hΩ_xf w hw).1; have hwz := hΩ_z w hw
    rw [bvzField_apply, hwx, hwz] at hfield_fst
    have hsub : z_star * (v - σ * w.2.1) = 0 := by
      calc z_star * (v - σ * w.2.1) = v * z_star - γ * z_star * (σ / γ) * w.2.1 := by
            field_simp [hγ.ne']
        _ = 0 := hfield_fst
    exact Prod.ext hwx (Prod.ext (eq_div_of_mul_eq hσ.ne'
      (by linarith [(mul_eq_zero.mp hsub).resolve_left hz_pos.ne'])) hwz)
  have hΩ_sing : ODE.omegaLimitSet q = {(σ / γ, v / σ, z_star)} := by
    ext w; exact ⟨fun hw ↦ mem_singleton_iff.mpr (hΩ_eq w hw), fun hw ↦ by
      obtain ⟨w₀, hw₀⟩ := hΩ_ne; rwa [mem_singleton_iff.mp hw, ← hΩ_eq w₀ hw₀]⟩
  have hdist := ODE.tendsto_infDist_omegaLimitSet_zero_of_isBounded
    (hK_comp.isBounded.subset (by rintro _ ⟨t, ht, rfl⟩; exact hqK t ht))
  rw [hΩ_sing] at hdist; simp only [Metric.infDist_singleton] at hdist
  have hq_lim := tendsto_iff_dist_tendsto_zero.mpr hdist
  obtain ⟨w₀, hw₀⟩ := hΩ_ne
  have hf_zero : f (v / σ) = 0 := by have h := hΩ_xf w₀ hw₀; rw [hΩ_eq w₀ hw₀] at h; exact h.2
  exact ⟨continuous_fst.continuousAt.tendsto.comp hq_lim,
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hq_lim, hf_zero⟩

/-- **Unbounded growth when `y_f < v / σ`** (line 330): under `ContinuousOn f (Ioi 0)`, every
forward solution of `\eqref{BVmodel}` in `openPosOctant` has `L(t) → ∞` and `L(t)⁻¹ → 0`. -/
theorem plantGrowth_tendsto_atTop_of_threshold_lt {v γ σ y_f : ℝ} {f : ℝ → ℝ}
    {p₀ : ℝ × ℝ × ℝ} {p : ℝ → ℝ × ℝ × ℝ}
    (hv : 0 < v) (hγ : 0 < γ) (hσ : 0 < σ) (hyf : y_f < v / σ)
    (hf_cont : ContinuousOn f (Ioi 0)) (hf_nn : ∀ y, 0 ≤ f y) (hf0 : ∀ y, f y = 0 ↔ y ≤ y_f)
    (hp : ODE.IsGlobalForwardODESol (bvField v γ σ f) openPosOctant p₀ p) :
    Tendsto (fun t ↦ (p t).2.2) atTop atTop ∧ Tendsto (fun t ↦ (p t).2.2⁻¹) atTop (𝓝 0) := by
  have hanti := antitoneOn_z_of_bvzField_Ici hf_nn (bvField_sol_iff_bvzField_sol.mp hp)
  obtain ⟨z_star, hz_nn, hz_lim⟩ :=
    exists_tendsto_of_antitoneOn_bddBelow_Ici hanti fun t ht ↦
      (inv_pos.mpr (hp.mem_domain ht).2.2).le
  have hz_zero : z_star = 0 := by
    by_contra hne
    obtain ⟨_, _, hf_eq⟩ := bvField_tendsto_of_inv_tendsto_pos hv hγ hσ hf_cont hf_nn hp
      (lt_of_le_of_ne hz_nn (Ne.symm hne)) hz_lim
    linarith [(hf0 _).mp hf_eq]
  rw [hz_zero] at hz_lim
  exact ⟨tendsto_inv_atTop_of_inv_tendsto_zero (fun t ht ↦ (hp.mem_domain ht).2.2) hz_lim, hz_lim⟩

/-- **Post-stopping reduction to Section 5 (`α = 0`)**: once shoot growth ceases on
`[T₀, ∞)` (`(p t).2.2 = L_star > 0` for `t ≥ T₀`), the shifted `(x, y)` projection solves
`dampedPPField 0 (γ / L_star) γ (v / L_star) σ` in `openFirstQuadrant` and converges to
`(σ / γ, v / σ)` by `tendsto_coexEquilibrium_of_nonneg_alpha`. -/
theorem plantGrowth_post_stopping_dampedPP {v γ σ T₀ L_star : ℝ} {f : ℝ → ℝ}
    {p₀ : ℝ × ℝ × ℝ} {p : ℝ → ℝ × ℝ × ℝ}
    (hv : 0 < v) (hγ : 0 < γ) (hσ : 0 < σ) (hT₀ : 0 ≤ T₀) (hL : 0 < L_star)
    (hp : ODE.IsGlobalForwardODESol (bvField v γ σ f) openPosOctant p₀ p)
    (hconst : ∀ t ≥ T₀, (p t).2.2 = L_star) :
    ODE.IsGlobalForwardODESol (dampedPPField 0 (γ / L_star) γ (v / L_star) σ) Set.univ
        ((p T₀).1, (p T₀).2.1) (fun t ↦ ((p (t + T₀)).1, (p (t + T₀)).2.1)) ∧
      Tendsto (fun t ↦ (p t).1) atTop (𝓝 (σ / γ)) ∧
      Tendsto (fun t ↦ (p t).2.1) atTop (𝓝 (v / σ)) := by
  let r : ℝ → ℝ × ℝ := fun t ↦ ((p (t + T₀)).1, (p (t + T₀)).2.1)
  have hmaps : MapsTo (fun u : ℝ ↦ u + T₀) (Ici 0) (Ici 0) := fun _ hu ↦ add_nonneg hu hT₀
  have hr_sol : ODE.IsGlobalForwardODESol (dampedPPField 0 (γ / L_star) γ (v / L_star) σ) Set.univ
      ((p T₀).1, (p T₀).2.1) r := by
    refine ⟨by simp [r], fun _ _ ↦ trivial, fun t ht ↦ ?_⟩
    have hpt := (hp.hasDerivWithinAt (hmaps ht)).scomp t
      ((hasDerivAt_id' t).add_const T₀).hasDerivWithinAt hmaps
    have hL_eq : (p (t + T₀)).2.2 = L_star := hconst (t + T₀) (by linarith [show 0 ≤ t from ht])
    have hx' : HasDerivWithinAt (fun u ↦ (p (u + T₀)).1)
        (v / L_star - 0 * (r t).1 - γ / L_star * (r t).1 * (r t).2) (Ici 0) t :=
      (hasDerivWithinAt_fst hpt).congr_deriv (by simp [bvField_apply, hL_eq, r]; ring)
    have hy' : HasDerivWithinAt (fun u ↦ (p (u + T₀)).2.1)
        (γ * (r t).1 * (r t).2 - σ * (r t).2) (Ici 0) t :=
      (hasDerivWithinAt_snd_fst hpt).congr_deriv (by simp [bvField_apply, r])
    simpa only [dampedPPField_apply] using hx'.prodMk hy'
  have hr₀ : ((p T₀).1, (p T₀).2.1) ∈ openFirstQuadrant :=
    mem_openFirstQuadrant_iff.mpr ⟨(hp.mem_domain hT₀).1, (hp.mem_domain hT₀).2.1⟩
  have hr_lim := tendsto_coexEquilibrium_of_nonneg_alpha le_rfl (div_pos hγ hL) hγ (div_pos hv hL)
    hσ (by rw [zero_mul]; positivity) hr₀ hr_sol
  have hcoex : coexEquilibrium 0 (γ / L_star) γ (v / L_star) σ = (σ / γ, v / σ) := by
    rw [coexEquilibrium_def, dampedPPA_def]
    ext <;> simp only [sub_zero]; field_simp [hγ.ne', hL.ne', hσ.ne']
  rw [hcoex] at hr_lim
  exact ⟨hr_sol, tendsto_of_tendsto_shift (continuous_fst.continuousAt.tendsto.comp hr_lim),
    tendsto_of_tendsto_shift (continuous_snd.continuousAt.tendsto.comp hr_lim)⟩

private lemma length_const_of_le_threshold {v γ σ y_f T₀ : ℝ} {f : ℝ → ℝ}
    {p₀ : ℝ × ℝ × ℝ} {p : ℝ → ℝ × ℝ × ℝ}
    (hf0 : ∀ y, f y = 0 ↔ y ≤ y_f)
    (hp : ODE.IsGlobalForwardODESol (bvField v γ σ f) openPosOctant p₀ p)
    (hT₀ : 0 ≤ T₀) (hy_le : ∀ t ≥ T₀, (p t).2.1 ≤ y_f) :
    ∀ t ≥ T₀, (p t).2.2 = (p T₀).2.2 := fun t ht ↦ by
  have hL_deriv : ∀ s ∈ Ici T₀, HasDerivWithinAt (fun u ↦ (p u).2.2) 0 (Ici T₀) s := fun s hs ↦ by
    have hd := hasDerivWithinAt_snd_snd
      ((hp.hasDerivWithinAt (hT₀.trans hs)).mono (Ici_subset_Ici.mpr hT₀))
    simpa only [bvField_apply, (hf0 _).mpr (hy_le s hs)] using hd
  have h := (convex_Ici T₀).norm_image_sub_le_of_norm_hasDerivWithin_le
    hL_deriv (fun _ _ ↦ norm_zero.le) le_rfl ht
  rwa [Real.norm_eq_abs, zero_mul, abs_nonpos_iff, sub_eq_zero] at h

/-- **Global growth dichotomy** (Theorem 3, lines 331--337): when `0 < v, γ, σ`, `v / σ < y_f`,
`ContinuousOn f (Ioi 0)`, `∀ y, 0 ≤ f y`, and `∀ y, f y = 0 ↔ y ≤ y_f`, every global forward
solution `p` of `bvField v γ σ f` in `openPosOctant` satisfies either unbounded shoot growth
`L(t) → ∞`, or finite-time stopping `L(t) = L_star` for all `t ≥ T_star` (with `T_star > 0`,
`L_star > 0`) together with convergence of `(x(t), y(t))` to `(σ / γ, v / σ)`. -/
theorem plantGrowth_dichotomy {v γ σ y_f : ℝ} {f : ℝ → ℝ}
    {p₀ : ℝ × ℝ × ℝ} {p : ℝ → ℝ × ℝ × ℝ}
    (hv : 0 < v) (hγ : 0 < γ) (hσ : 0 < σ) (hvσ : v / σ < y_f)
    (hf_cont : ContinuousOn f (Ioi 0)) (hf_nn : ∀ y, 0 ≤ f y) (hf0 : ∀ y, f y = 0 ↔ y ≤ y_f)
    (hp : ODE.IsGlobalForwardODESol (bvField v γ σ f) openPosOctant p₀ p) :
    Tendsto (fun t ↦ (p t).2.2) atTop atTop ∨
      ∃ T_star > 0, ∃ L_star : ℝ, 0 < L_star ∧ (∀ t ≥ T_star, (p t).2.2 = L_star) ∧
        Tendsto (fun t ↦ (p t).1) atTop (𝓝 (σ / γ)) ∧
        Tendsto (fun t ↦ (p t).2.1) atTop (𝓝 (v / σ)) := by
  have hanti := antitoneOn_z_of_bvzField_Ici hf_nn (bvField_sol_iff_bvzField_sol.mp hp)
  obtain ⟨z_star, hz_nn, hz_lim⟩ :=
    exists_tendsto_of_antitoneOn_bddBelow_Ici hanti fun t ht ↦
      (inv_pos.mpr (hp.mem_domain ht).2.2).le
  rcases hz_nn.eq_or_lt with hz0 | hz_pos
  · exact Or.inl <|
      tendsto_inv_atTop_of_inv_tendsto_zero (fun t ht ↦ (hp.mem_domain ht).2.2) (hz0 ▸ hz_lim)
  · right
    obtain ⟨_, hy_lim, _⟩ :=
      bvField_tendsto_of_inv_tendsto_pos hv hγ hσ hf_cont hf_nn hp hz_pos hz_lim
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hy_lim.eventually (Iio_mem_nhds hvσ))
    let T_star : ℝ := max T₀ 1
    have hT_pos : 0 < T_star := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hL_const := length_const_of_le_threshold hf0 hp hT_pos.le
      fun t ht ↦ (hT₀ t ((le_max_left T₀ 1).trans ht)).le
    have hL_pos : 0 < (p T_star).2.2 := (hp.mem_domain hT_pos.le).2.2
    obtain ⟨_, hx_lim, hy_lim'⟩ :=
      plantGrowth_post_stopping_dampedPP hv hγ hσ hT_pos.le hL_pos hp hL_const
    exact ⟨T_star, hT_pos, (p T_star).2.2, hL_pos, hL_const, hx_lim, hy_lim'⟩

/-- Corollary of `plantGrowth_dichotomy` for global forward solutions of `bvField` on
`{q | q.2.2 ≠ 0}` starting from `p₀ ∈ openPosOctant` under `ContinuousOn f (Ioi 0)`. -/
theorem plantGrowth_dichotomy_of_zNeZero {v γ σ y_f : ℝ} {f : ℝ → ℝ}
    {p₀ : ℝ × ℝ × ℝ} {p : ℝ → ℝ × ℝ × ℝ}
    (hv : 0 < v) (hγ : 0 < γ) (hσ : 0 < σ) (hvσ : v / σ < y_f)
    (hf_cont : ContinuousOn f (Ioi 0)) (hf_nn : ∀ y, 0 ≤ f y) (hf0 : ∀ y, f y = 0 ↔ y ≤ y_f)
    (hp₀ : p₀ ∈ openPosOctant)
    (hp : ODE.IsGlobalForwardODESol (bvField v γ σ f) {q | q.2.2 ≠ 0} p₀ p) :
    Tendsto (fun t ↦ (p t).2.2) atTop atTop ∨
      ∃ T_star > 0, ∃ L_star : ℝ, 0 < L_star ∧ (∀ t ≥ T_star, (p t).2.2 = L_star) ∧
        Tendsto (fun t ↦ (p t).1) atTop (𝓝 (σ / γ)) ∧
        Tendsto (fun t ↦ (p t).2.1) atTop (𝓝 (v / σ)) :=
  plantGrowth_dichotomy hv hγ hσ hvσ hf_cont hf_nn hf0
    ⟨hp.apply_zero,
      (mem_openPosOctant_of_bvField_Ici hv hf_nn (hp.apply_zero.symm ▸ hp₀) hp.2.2).1, hp.2.2⟩

/-- **Simulation stopping criterion** (line 339): when `0 < v, γ, σ` and `v / σ < y_f`, if at
some time `t₀ ≥ 0` a global forward solution `p` of `bvField` in `openPosOctant` satisfies
`bvzLyapunov v γ σ m ((p t₀).1, (p t₀).2.1, (p t₀).2.2⁻¹) ≤`
`bvzLyapunov v γ σ m (σ / γ, y_f, (p t₀).2.2⁻¹)` (for ANY `m : ℝ`, including `m = 0`), then
`y(t) ≤ y_f` and `L(t) = L(t₀)` for all `t ≥ t₀`, and `(x(t), y(t)) → (σ / γ, v / σ)`. -/
theorem plantGrowth_stopping_criterion {v γ σ y_f t₀ : ℝ} (m : ℝ) {f : ℝ → ℝ}
    {p₀ : ℝ × ℝ × ℝ} {p : ℝ → ℝ × ℝ × ℝ}
    (hv : 0 < v) (hγ : 0 < γ) (hσ : 0 < σ) (hvσ : v / σ < y_f)
    (hf0 : ∀ y, f y = 0 ↔ y ≤ y_f)
    (hp : ODE.IsGlobalForwardODESol (bvField v γ σ f) openPosOctant p₀ p)
    (ht₀ : 0 ≤ t₀)
    (hstop : bvzLyapunov v γ σ m ((p t₀).1, (p t₀).2.1, (p t₀).2.2⁻¹) ≤
      bvzLyapunov v γ σ m (σ / γ, y_f, (p t₀).2.2⁻¹)) :
    (∀ t ≥ t₀, (p t).2.1 ≤ y_f ∧ (p t).2.2 = (p t₀).2.2) ∧
      Tendsto (fun t ↦ (p t).1) atTop (𝓝 (σ / γ)) ∧
      Tendsto (fun t ↦ (p t).2.1) atTop (𝓝 (v / σ)) := by
  have hp_t0 := mem_openPosOctant_iff.mp (hp.mem_domain ht₀)
  have hz₀_pos : 0 < (p t₀).2.2⁻¹ := inv_pos.mpr hp_t0.2.2
  have hy_t0_le : (p t₀).2.1 ≤ y_f := by
    by_contra hgt; push Not at hgt
    have hx_min := linearSubLogMin_le hγ hσ hp_t0.1
    have hxeq : γ * (σ / γ) = σ := mul_div_cancel₀ _ hγ.ne'
    have hy_strict := linearSubLog_strictMonoOn zero_lt_one (div_pos hv hσ)
      (by simpa [div_one] using hvσ.le) (by simpa [div_one] using hvσ.le.trans hgt.le) hgt
    simp only [one_mul] at hy_strict
    have hmul := mul_lt_mul_of_pos_left hy_strict (mul_pos hγ hz₀_pos)
    simp only [bvzLyapunov_apply] at hstop; linarith
  have hy_all : ∀ t ≥ t₀, (p t).2.1 ≤ y_f := fun T hT ↦ by
    by_contra hnot; push Not at hnot
    let A : Set ℝ := {t ∈ Icc t₀ T | y_f < (p t).2.1}
    have hTA : T ∈ A := ⟨⟨hT, le_rfl⟩, hnot⟩
    have hAbdd : BddBelow A := ⟨t₀, fun _ hs ↦ hs.1.1⟩
    let t₁ : ℝ := sInf A
    have ht₁_ge : t₀ ≤ t₁ := le_csInf ⟨T, hTA⟩ fun _ hs ↦ hs.1.1
    have ht₁_le : t₁ ≤ T := csInf_le hAbdd hTA
    have ht₁_nonneg : 0 ≤ t₁ := ht₀.trans ht₁_ge
    have hp_t₁ := mem_openPosOctant_iff.mp (hp.mem_domain ht₁_nonneg)
    have hbefore : ∀ s ∈ Ico t₀ t₁, (p s).2.1 ≤ y_f := fun s hs ↦ by
      by_contra hlt; push Not at hlt
      exact (not_le_of_gt hs.2) (csInf_le hAbdd ⟨⟨hs.1, hs.2.le.trans ht₁_le⟩, hlt⟩)
    have hy_t₁_le : (p t₁).2.1 ≤ y_f := by
      rcases ht₁_ge.eq_or_lt with heq | hlt
      · exact heq ▸ hy_t0_le
      · have hcont : ContinuousWithinAt (fun s ↦ (p s).2.1) (Ico t₀ t₁) t₁ :=
          (continuous_fst.comp continuous_snd).continuousAt.comp_continuousWithinAt
            ((hp.continuousOn t₁ ht₁_nonneg).mono fun _ (hs : _ ∈ Ico t₀ t₁) ↦ ht₀.trans hs.1)
        have : (𝓝[Ico t₀ t₁] t₁).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hlt]; infer_instance
        exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall hbefore)
    have hy_t₁_ge : y_f ≤ (p t₁).2.1 := by
      choose a ha_mem ha_lt using fun n : ℕ ↦ exists_lt_of_csInf_lt ⟨T, hTA⟩
        (lt_add_of_pos_right t₁ (by positivity : (0 : ℝ) < (↑n + 1)⁻¹))
      have ha_Ici : Tendsto a atTop (𝓝[Ici 0] t₁) := tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := t₁))
          (by simpa only [add_zero, one_div] using
            (tendsto_const_nhds (x := t₁)).add tendsto_one_div_add_atTop_nhds_zero_nat)
          (fun n ↦ csInf_le hAbdd (ha_mem n)) (fun n ↦ (ha_lt n).le),
         Eventually.of_forall fun n ↦ ht₀.trans (ha_mem n).1.1⟩
      exact ge_of_tendsto ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp
        ((hp.continuousOn t₁ ht₁_nonneg).tendsto.comp ha_Ici))
        (Eventually.of_forall fun n ↦ (ha_mem n).2.le)
    have hy_t₁ : (p t₁).2.1 = y_f := le_antisymm hy_t₁_le hy_t₁_ge
    have hIcc_le : ∀ s ∈ Icc t₀ t₁, (p s).2.1 ≤ y_f := fun s hs ↦
      hs.2.eq_or_lt.elim (fun h ↦ h ▸ hy_t₁_le) (fun h ↦ hbefore s ⟨hs.1, h⟩)
    have hL_const : ∀ s ∈ Icc t₀ t₁, (p s).2.2 = (p t₀).2.2 := fun s hs ↦ by
      have hLd : ∀ u ∈ Icc t₀ t₁, HasDerivWithinAt (fun r ↦ (p r).2.2) 0 (Icc t₀ t₁) u :=
        fun u hu ↦ by
          have hd := hasDerivWithinAt_snd_snd ((hp.hasDerivWithinAt (ht₀.trans hu.1)).mono
            fun _ (hw : _ ∈ Icc t₀ t₁) ↦ ht₀.trans hw.1)
          simpa only [bvField_apply, (hf0 _).mpr (hIcc_le u hu)] using hd
      have h := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
        hLd (fun _ _ ↦ norm_zero.le) ⟨le_rfl, ht₁_ge⟩ hs
      rwa [Real.norm_eq_abs, zero_mul, abs_nonpos_iff, sub_eq_zero] at h
    let W : ℝ → ℝ := fun s ↦ bvzLyapunov v γ σ m ((p s).1, (p s).2.1, (p s).2.2⁻¹)
    have hW_deriv : ∀ s ∈ Icc t₀ t₁, HasDerivWithinAt W
        (-(γ ^ 2 * v * (p s).2.2⁻¹ / (σ * (p s).1)) * ((p s).1 - σ / γ) ^ 2)
        (Icc t₀ t₁) s := fun s hs ↦ by
      have hps := mem_openPosOctant_iff.mp (hp.mem_domain (ht₀.trans hs.1))
      have hqs := (hasDerivWithinAt_bvToBvz_iff hps.2.2.ne').mp
        ((hp.hasDerivWithinAt (ht₀.trans hs.1)).mono fun _ (hu : _ ∈ Icc t₀ t₁) ↦ ht₀.trans hu.1)
      have hVd := (hasFDerivAt_bvzLyapunov v γ σ m (p := ((p s).1, (p s).2.1, (p s).2.2⁻¹))
        hps.1 hps.2.1).comp_hasDerivWithinAt s hqs
      rw [← fderiv_bvzLyapunov v γ σ m (p := ((p s).1, (p s).2.1, (p s).2.2⁻¹)) hps.1 hps.2.1,
        bvzLyapunov_fderiv_bvzField hγ.ne' hσ.ne' (p := ((p s).1, (p s).2.1, (p s).2.2⁻¹))
        hps.1 hps.2.1, (hf0 _).mpr (hIcc_le s hs)] at hVd
      dsimp only [Function.comp_def] at hVd
      simpa only [W, mul_zero, zero_mul, sub_zero] using hVd
    have hW_anti : AntitoneOn W (Icc t₀ t₁) := antitoneOn_of_hasDerivWithinAt_nonpos
      (convex_Icc t₀ t₁) (fun s hs ↦ (hW_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hW_deriv s (interior_subset hs)).mono interior_subset) fun s hs ↦ by
        have hps := hp.mem_domain (ht₀.trans (interior_subset hs).1)
        have hxp := hps.1; have hz_pos := inv_pos.mpr hps.2.2
        have hcoef : 0 ≤ γ ^ 2 * v * (p s).2.2⁻¹ / (σ * (p s).1) := by positivity
        nlinarith [sq_nonneg ((p s).1 - σ / γ)]
    have hW_t1 := (hW_anti ⟨le_rfl, ht₁_ge⟩ ⟨ht₁_ge, le_rfl⟩ ht₁_ge).trans hstop
    have hL_t1 : (p t₁).2.2 = (p t₀).2.2 := hL_const t₁ ⟨ht₁_ge, le_rfl⟩
    simp only [W, bvzLyapunov_apply, hy_t₁, hL_t1] at hW_t1
    have hx_t1_eq : (p t₁).1 = σ / γ := (linearSubLogMin_eq_iff hγ hσ hp_t₁.1).mp <|
      le_antisymm (by have hxeq : γ * (σ / γ) = σ := mul_div_cancel₀ _ hγ.ne'; linarith)
        (linearSubLogMin_le hγ hσ hp_t₁.1)
    let dx : ℝ := (v - σ * y_f) / (p t₀).2.2
    have hdx_neg : dx < 0 :=
      div_neg_of_neg_of_pos (by have := (div_lt_iff₀ hσ).mp hvσ; linarith) hp_t0.2.2
    have hx_deriv_t1 : HasDerivWithinAt (fun s ↦ (p s).1) dx (Ici t₁) t₁ := by
      refine (hasDerivWithinAt_fst ((hp.hasDerivWithinAt ht₁_nonneg).mono
        (Ici_subset_Ici.mpr ht₁_nonneg))).congr_deriv ?_
      simp only [bvField_apply, hx_t1_eq, hy_t₁, hL_t1, dx, mul_div_cancel₀ _ hγ.ne']
    have hslope_x : Tendsto (slope (fun s ↦ (p s).1) t₁) (𝓝[>] t₁) (𝓝 dx) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hx_deriv_t1).mono_left <|
        nhdsWithin_mono t₁ fun _ (hs : t₁ < _) ↦ ⟨hs.le, hs.ne'⟩
    obtain ⟨u, hu, hu_sub⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hslope_x.eventually (Iio_mem_nhds hdx_neg))
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hu
    have hx_lt_after : ∀ s ∈ Ioo t₁ (t₁ + δ), (p s).1 < σ / γ := fun s hs ↦ by
      have hs_ball : s ∈ ball t₁ δ := by
        rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2]
      have hsl : slope (fun u ↦ (p u).1) t₁ s < 0 := hu_sub ⟨hδ_ball hs_ball, hs.1⟩
      rw [slope_def_field, hx_t1_eq] at hsl
      have hnum : (p s).1 - σ / γ < 0 := by
        nlinarith [div_mul_cancel₀ ((p s).1 - σ / γ) (sub_pos.mpr hs.1).ne', sub_pos.mpr hs.1]
      linarith
    have hy_le_after : ∀ a ∈ Ioo t₁ (t₁ + δ), (p a).2.1 ≤ y_f := fun a ha ↦ by
      have hy_d : ∀ s ∈ Ioo t₁ a, HasDerivWithinAt (fun u ↦ (p u).2.1)
          ((γ * (p s).1 - σ) * (p s).2.1) (Ioo t₁ a) s := fun s hs ↦
        (hasDerivWithinAt_snd_fst ((hp.hasDerivWithinAt (ht₁_nonneg.trans hs.1.le)).mono
          fun _ (hu : _ ∈ Ioo t₁ a) ↦ ht₁_nonneg.trans hu.1.le)).congr_deriv
          (by simp [bvField_apply]; ring)
      have hy_cont : ContinuousOn (fun u ↦ (p u).2.1) (Icc t₁ a) := fun s hs ↦
        (continuous_fst.comp continuous_snd).continuousAt.comp_continuousWithinAt
          ((hp.continuousOn s (ht₁_nonneg.trans hs.1)).mono
            fun _ (hu : _ ∈ Icc t₁ a) ↦ ht₁_nonneg.trans hu.1)
      have hI : interior (Icc t₁ a) = Ioo t₁ a := interior_Icc
      have hy_anti : AntitoneOn (fun u ↦ (p u).2.1) (Icc t₁ a) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ a) hy_cont
          (fun s hs ↦ hI ▸ hy_d s (hI ▸ hs))
          (fun s hs ↦ by
            have hs' : s ∈ Ioo t₁ a := hI ▸ hs
            have hxs : (p s).1 < σ / γ := hx_lt_after s ⟨hs'.1, hs'.2.trans ha.2⟩
            have hys : 0 < (p s).2.1 := (hp.mem_domain (ht₁_nonneg.trans hs'.1.le)).2.1
            have hgs : γ * (p s).1 - σ < 0 := by linarith [(lt_div_iff₀' hγ).mp hxs]
            exact mul_nonpos_of_nonpos_of_nonneg hgs.le hys.le)
      have hle := hy_anti ⟨le_rfl, ha.1.le⟩ ⟨ha.1.le, le_rfl⟩ ha.1.le
      dsimp only at hle; exact hy_t₁ ▸ hle
    have hlb : t₁ + δ ≤ t₁ := le_csInf ⟨T, hTA⟩ fun a ha ↦ by
      by_contra hlt; push Not at hlt
      have hne : t₁ ≠ a := fun heq ↦ by linarith [heq ▸ ha.2, hy_t₁]
      exact absurd ha.2 (not_lt_of_ge (hy_le_after a ⟨lt_of_le_of_ne (csInf_le hAbdd ha) hne, hlt⟩))
    linarith
  have hL_const := length_const_of_le_threshold hf0 hp ht₀ hy_all
  obtain ⟨_, hx_lim, hy_lim⟩ :=
    plantGrowth_post_stopping_dampedPP hv hγ hσ ht₀ hp_t0.2.2 hp hL_const
  exact ⟨fun t ht ↦ ⟨hy_all t ht, hL_const t ht⟩, hx_lim, hy_lim⟩

end AsymptoticsAndDichotomy

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- **Piecewise-linear threshold witness** (`v = 1, γ = 1, σ = 1, y_f = 2`,
`f(y) = max (y - 2) 0`): `f` is locally Lipschitz on `(0, ∞)`, global ODE solutions exist
uniquely from `(1, 1, 1)` and `(1, 2, 1)`, the stopping criterion holds at `(1, 2, 1)` (with
constant length `L(t) = 1` and convergence `(x(t), y(t)) → (1, 1)`), and the dichotomy holds from
`(1, 1, 1)`. -/
theorem witness_plantGrowth_piecewiseLinear :
    let v : ℝ := 1; let γ : ℝ := 1; let σ : ℝ := 1; let y_f : ℝ := 2
    let f : ℝ → ℝ := fun y ↦ max (y - 2) 0
    LocallyLipschitzOn (Ioi 0) f ∧
      (∀ L > (0 : ℝ), bvField v γ σ f (1, 1, L) = 0) ∧
      (∃ p : ℝ → ℝ × ℝ × ℝ,
        ODE.IsGlobalForwardODESol (bvField v γ σ f) openPosOctant (1, 1, 1) p ∧
        MonotoneOn (fun t ↦ (p t).2.2) (Set.Ici 0) ∧
        (Tendsto (fun t ↦ (p t).2.2) atTop atTop ∨
          ∃ T_star > 0, ∃ L_star : ℝ, 0 < L_star ∧ (∀ t ≥ T_star, (p t).2.2 = L_star) ∧
            Tendsto (fun t ↦ (p t).1) atTop (𝓝 1) ∧
            Tendsto (fun t ↦ (p t).2.1) atTop (𝓝 1))) ∧
      (∃ q : ℝ → ℝ × ℝ × ℝ,
        ODE.IsGlobalForwardODESol (bvField v γ σ f) openPosOctant (1, 2, 1) q ∧
        (∀ t ≥ 0, (q t).2.1 ≤ y_f ∧ (q t).2.2 = 1) ∧
        Tendsto (fun t ↦ (q t).1) atTop (𝓝 1) ∧
        Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 1)) := by
  intro v γ σ y_f f
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf_nn : ∀ y, 0 ≤ f y := fun _ ↦ le_max_right _ _
  have hf0 : ∀ y, f y = 0 ↔ y ≤ y_f := fun y ↦ by dsimp [f, y_f]; rw [max_eq_right_iff, sub_nonpos]
  have hf_lip : LocallyLipschitzOn (Ioi 0) f :=
    (lipschitzWith_max_sub 2).locallyLipschitz.locallyLipschitzOn
  have heq : ∀ L > (0 : ℝ), bvField v γ σ f (1, 1, L) = 0 := fun L hL ↦
    (bvField_eq_zero_iff_of_le one_pos one_pos hf0 (by norm_num)
      (mem_openPosOctant_iff.mpr ⟨one_pos, one_pos, hL⟩)).mpr ⟨by norm_num, by norm_num, hL⟩
  obtain ⟨p, hp, hmono, _⟩ := existsUnique_globalForwardODESol_bvField
    (p₀ := ((1 : ℝ), (1 : ℝ), (1 : ℝ))) one_pos one_pos one_pos hf_lip hf_nn
    (mem_openPosOctant_iff.mpr ⟨one_pos, one_pos, one_pos⟩)
  have hdich := plantGrowth_dichotomy one_pos one_pos one_pos (by norm_num : (1 : ℝ) / 1 < 2)
    hf_cont.continuousOn hf_nn hf0 hp
  simp only [div_one] at hdich
  obtain ⟨q, hq, _, _⟩ := existsUnique_globalForwardODESol_bvField
    (p₀ := ((1 : ℝ), (2 : ℝ), (1 : ℝ))) one_pos one_pos one_pos hf_lip hf_nn
    (mem_openPosOctant_iff.mpr ⟨one_pos, by norm_num, one_pos⟩)
  have hstop_ineq : bvzLyapunov v γ σ 0 ((q 0).1, (q 0).2.1, (q 0).2.2⁻¹) ≤
      bvzLyapunov v γ σ 0 (σ / γ, y_f, (q 0).2.2⁻¹) := by
    rw [hq.apply_zero]; norm_num [v, γ, σ, y_f]
  obtain ⟨hstop_all, hqx, hqy⟩ := plantGrowth_stopping_criterion 0 one_pos one_pos one_pos
    (by norm_num : (1 : ℝ) / 1 < 2) hf0 hq le_rfl hstop_ineq
  rw [hq.apply_zero] at hstop_all; simp only [div_one] at hqx hqy
  exact ⟨hf_lip, heq, ⟨p, hp, hmono, hdich⟩, ⟨q, hq, hstop_all, hqx, hqy⟩⟩

/-- **Smooth $C^1$ threshold witness**: for `f(y) = if y ≤ 2 then 0 else (y - 2) ^ 2`, `f` is
$C^1$ and locally Lipschitz on `(0, ∞)`. When `v = 1, γ = 1, σ = 1` (`v / σ < y_f`), `(1, 1, L)`
are equilibria for `L > 0` and global solutions exist from `(1, 1, 1)`; when `v = 3, γ = 1, σ = 1`
(`y_f < v / σ`), there are no equilibria in `openPosOctant` and every global solution from
`(1, 1, 1)` blows up (`L(t) → ∞`). -/
theorem witness_plantGrowth_smooth :
    let f : ℝ → ℝ := fun y ↦ if y ≤ 2 then 0 else (y - 2) ^ 2
    ContDiff ℝ 1 f ∧ LocallyLipschitzOn (Ioi 0) f ∧
      (∀ L > (0 : ℝ), bvField 1 1 1 f (1, 1, L) = 0) ∧
      (∃ p : ℝ → ℝ × ℝ × ℝ,
        ODE.IsGlobalForwardODESol (bvField 1 1 1 f) openPosOctant (1, 1, 1) p) ∧
      (∀ q ∈ openPosOctant, bvField 3 1 1 f q ≠ 0) ∧
      (∃ r : ℝ → ℝ × ℝ × ℝ,
        ODE.IsGlobalForwardODESol (bvField 3 1 1 f) openPosOctant (1, 1, 1) r ∧
        Tendsto (fun t ↦ (r t).2.2) atTop atTop ∧
        Tendsto (fun t ↦ (r t).2.2⁻¹) atTop (𝓝 0)) := by
  intro f; let y_f : ℝ := 2; let f' : ℝ → ℝ := fun y ↦ if y ≤ 2 then 0 else 2 * (y - 2)
  have hf_hasDeriv : ∀ y : ℝ, HasDerivAt f (f' y) y := fun y ↦ by
    rcases lt_trichotomy y 2 with hlt | rfl | hgt
    · simpa only [f', ite_eq_left hlt.le] using (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
        (Filter.mem_of_superset (Iio_mem_nhds hlt) fun u (hu : u < 2) ↦ ite_eq_left hu.le)
    · have hleft : HasDerivWithinAt f 0 (Iic 2) 2 :=
        (hasDerivWithinAt_const 2 (Iic 2) (0 : ℝ)).congr (fun u hu ↦ ite_eq_left hu)
          (ite_eq_left le_rfl)
      have hright : HasDerivWithinAt f 0 (Ici 2) 2 := by
        have hd : HasDerivWithinAt (fun u : ℝ ↦ (u - 2) ^ 2) 0 (Ici 2) 2 := by
          simpa using
            (((hasDerivAt_id' (2 : ℝ)).sub_const 2).fun_pow 2).hasDerivWithinAt (s := Ici 2)
        exact hd.congr (fun u hu ↦ by
          dsimp [f]; split_ifs with h; · rw [le_antisymm h hu]; ring
          · rfl) (by simp [f])
      have hunion := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      simpa only [f', ite_eq_left le_rfl] using hunion
    · have hd : HasDerivAt (fun u : ℝ ↦ (u - 2) ^ 2) (2 * (y - 2)) y := by
        simpa using (((hasDerivAt_id' y).sub_const 2).fun_pow 2).congr_deriv (by ring)
      simpa only [f', ite_eq_right (not_le.mpr hgt)] using hd.congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioi_mem_nhds hgt)
          fun u (hu : 2 < u) ↦ ite_eq_right (not_le.mpr hu))
  have hf'_cont : Continuous f' := continuous_if_le continuous_id continuous_const
    continuousOn_const (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    fun y hy ↦ by simp [hy]
  have hf_c1 : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr
    ⟨fun y ↦ (hf_hasDeriv y).differentiableAt, by
      simpa only [show deriv f = f' from funext fun y ↦ (hf_hasDeriv y).deriv] using hf'_cont⟩
  have hf_lip : LocallyLipschitzOn (Ioi 0) f := fun y _ ↦
    let ⟨K, U, hU, hK⟩ := hf_c1.contDiffAt.exists_lipschitzOnWith
    ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
  have hf_nn : ∀ y, 0 ≤ f y := fun y ↦ by dsimp [f]; split_ifs <;> positivity
  have hf0 : ∀ y, f y = 0 ↔ y ≤ y_f := fun y ↦ by
    dsimp [f, y_f]; split_ifs with h
    · exact iff_of_true rfl h
    · exact ⟨fun hsq ↦ False.elim (sub_ne_zero.mpr (not_le.mp h).ne' (sq_eq_zero_iff.mp hsq)),
        fun hle ↦ (h hle).elim⟩
  have heq1 : ∀ L > (0 : ℝ), bvField 1 1 1 f (1, 1, L) = 0 := fun L hL ↦
    (bvField_eq_zero_iff_of_le one_pos one_pos hf0 (by norm_num)
      (mem_openPosOctant_iff.mpr ⟨one_pos, one_pos, hL⟩)).mpr ⟨by norm_num, by norm_num, hL⟩
  obtain ⟨p, hp, _, _⟩ := existsUnique_globalForwardODESol_bvField
    (p₀ := ((1 : ℝ), (1 : ℝ), (1 : ℝ))) one_pos one_pos one_pos hf_lip hf_nn
    (mem_openPosOctant_iff.mpr ⟨one_pos, one_pos, one_pos⟩)
  have hno3 : ∀ q ∈ openPosOctant, bvField 3 1 1 f q ≠ 0 := fun _ hq ↦
    bvField_ne_zero_of_lt one_pos one_pos hf0 (by norm_num : (2 : ℝ) < 3 / 1) hq
  obtain ⟨r, hr, _, _⟩ := existsUnique_globalForwardODESol_bvField
    (p₀ := ((1 : ℝ), (1 : ℝ), (1 : ℝ))) (by norm_num : (0 : ℝ) < 3) one_pos one_pos hf_lip hf_nn
    (mem_openPosOctant_iff.mpr ⟨one_pos, one_pos, one_pos⟩)
  obtain ⟨hr_top, hr_zero⟩ := plantGrowth_tendsto_atTop_of_threshold_lt (by norm_num : (0 : ℝ) < 3)
    one_pos one_pos (by norm_num : (2 : ℝ) < 3 / 1) hf_c1.continuous.continuousOn hf_nn hf0 hr
  exact ⟨hf_c1, hf_lip, heq1, ⟨p, hp⟩, hno3, ⟨r, hr, hr_top, hr_zero⟩⟩

end Witnesses

end Papers.arxiv_2206_09561

end
