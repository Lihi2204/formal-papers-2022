module

/- Source paper attribution (adapted work):
Title: Caustics of light rays and Euler's angle of inclination
Authors: Sergiy Koshkin and Ivan Rocha
Source: arXiv:2206.09510 (v1) (https://arxiv.org/abs/2206.09510; published 2022-06-19;
  PUMP Journal of Undergraduate Research, 3 (2020) 205-225)
Copyright: Copyright © 2020, 2022 Sergiy Koshkin and Ivan Rocha (retained under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
Warranty disclaimer: Provided as-is without warranties of any kind (see CC BY 4.0 Section 5).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: The authors and licensors do not endorse this adapted work or its maintainers. -/

public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2206_09510.MirrorPantograph
public import Papers.arxiv_2206_09510.Pantograph

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Global Uniqueness, Concrete Mirrors, and Non-Verticality of Pantograph Solutions

Formalization of Sections 5.2–5.3 (`main.tex` ll. 479–520) of Sergiy Koshkin and Ivan Rocha,
*Caustics of light rays and Euler's angle of inclination* (`arXiv:2206.09510v1`), under standard
Lean axioms.

Connecting the global analytic continuation `globalMirrorPantograph m a₀` from `Pantograph.lean`
with the mirror pantograph predicate `IsMirrorPantographSol` from `MirrorPantograph.lean`, we prove
Theorem 2 (l. 480): any solution analytic at `0` with vanishing order `m` on `[0, ∞)` forces
`a = (m + 3) / 2 ^ (m + 2)` and agrees globally with `globalMirrorPantograph m a₀` (unique up to
nonzero scale). We then identify the `m = 1` solution with `a₀ * sin θ` and the cycloidal mirror
`cycloidMirrorCurve`, provide concrete mirror witnesses for `m = 0, 1, 2, 3`, and establish
rigorously the Section 5.3 failure of verticality for all `m ≥ 2` and `a₀ ≠ 0`:
`globalMirrorPantograph m a₀ π ≠ 0` (strictly positive when `a₀ > 0`), so `Q(θ) = R(θ) / sin θ`
blows up at `θ = π` and the ratio `R(θ + π) / R(θ)` is not constant (see `README.md`,
`## Formalization Notes`, regarding Eq. (20) vs. Eq. (19) in `main.tex` l. 480).

## Main declarations

- **Mirror pantograph bridges**:
  `Papers.arxiv_2206_09510.isMirrorPantographSol_globalMirrorPantograph`,
  `Papers.arxiv_2206_09510.isMirrorPantographSolOn_globalMirrorPantograph`.
- **Vanishing order at `0` and Maclaurin derivatives**:
  `Papers.arxiv_2206_09510.HasOrderAtZero`,
  `Papers.arxiv_2206_09510.hasOrderAtZero_def`,
  `Papers.arxiv_2206_09510.hasOrderAtZero_iff`,
  `Papers.arxiv_2206_09510.HasOrderAtZero.analyticAt`,
  `Papers.arxiv_2206_09510.hasOrderAtZero_iff_analyticOrderAt`,
  `Papers.arxiv_2206_09510.hasOrderAtZero_iff_iteratedDeriv`,
  `Papers.arxiv_2206_09510.HasOrderAtZero.iteratedDeriv_ne_zero`,
  `Papers.arxiv_2206_09510.HasOrderAtZero.leading_eq`,
  `Papers.arxiv_2206_09510.hasOrderAtZero_globalMirrorPantograph`,
  `Papers.arxiv_2206_09510.iteratedDeriv_globalMirrorPantograph_zero`.
- **Global uniqueness and existence (Theorem 2, l. 480)**:
  `Papers.arxiv_2206_09510.mirrorPantograph_analytic_uniqueness_Ici`,
  `Papers.arxiv_2206_09510.mirrorPantograph_analytic_uniqueness_univ`,
  `Papers.arxiv_2206_09510.existsUnique_global_analytic_mirrorPantographSol_iff`.
- **Cycloid identification and concrete mirror witnesses**:
  `Papers.arxiv_2206_09510.globalMirrorPantograph_one_eq_sin`,
  `Papers.arxiv_2206_09510.isCausticSimilarOn_globalMirrorPantograph`,
  `Papers.arxiv_2206_09510.globalMirrorPantograph_zero_witness`,
  `Papers.arxiv_2206_09510.globalMirrorPantograph_one_witness`,
  `Papers.arxiv_2206_09510.globalMirrorPantograph_two_witness`,
  `Papers.arxiv_2206_09510.globalMirrorPantograph_three_witness`.
- **Non-verticality, pole of `Q` at `π`, and non-constancy of `R(θ + π) / R(θ)` (`m ≥ 2`)**:
  `Papers.arxiv_2206_09510.globalMirrorPantograph_pi_pos_of_two_le`,
  `Papers.arxiv_2206_09510.globalMirrorPantograph_pi_ne_zero_of_two_le`,
  `Papers.arxiv_2206_09510.tendsto_abs_globalMirrorPantograph_div_sin_pi`,
  `Papers.arxiv_2206_09510.not_exists_const_mul_shift_pi_of_two_le`,
  `Papers.arxiv_2206_09510.not_exists_const_ratio_shift_pi_of_two_le`.

## Source correspondence

- `main.tex` (Section 5, Theorem 2, ll. 479–520):
  - Global analytic solution theorem (ll. 480–497): `HasOrderAtZero`,
    `mirrorPantograph_analytic_uniqueness_Ici`, `mirrorPantograph_analytic_uniqueness_univ`,
    `existsUnique_global_analytic_mirrorPantographSol_iff`.
  - Concrete mirrors and cycloid identification (ll. 482–505): `globalMirrorPantograph_one_eq_sin`,
    `isCausticSimilarOn_globalMirrorPantograph`, `globalMirrorPantograph_zero_witness`,
    `globalMirrorPantograph_one_witness`, `globalMirrorPantograph_two_witness`,
    `globalMirrorPantograph_three_witness`.
  - Non-vanishing at `π`, pole of `Q`, and non-constant arc ratio (ll. 499–520):
    `globalMirrorPantograph_pi_pos_of_two_le`, `globalMirrorPantograph_pi_ne_zero_of_two_le`,
    `tendsto_abs_globalMirrorPantograph_div_sin_pi`, `not_exists_const_mul_shift_pi_of_two_le`,
    `not_exists_const_ratio_shift_pi_of_two_le`.
-/

public section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_2206_09510

/-! ### Section 1: Mirror Pantograph Bridges -/

section MirrorBridges

/-- `globalMirrorPantograph m a₀` satisfies `IsMirrorPantographSol (mirrorRatio m)` globally on
`ℝ`. -/
theorem isMirrorPantographSol_globalMirrorPantograph (m : ℕ) (a₀ : ℝ) :
    IsMirrorPantographSol (mirrorRatio m) (globalMirrorPantograph m a₀) :=
  isMirrorPantographSol_iff.mpr (globalMirrorPantograph_ode m a₀)

/-- `globalMirrorPantograph m a₀` satisfies `IsMirrorPantographSolOn (Set.Ici 0) (mirrorRatio m)`
on `[0, ∞)`. -/
theorem isMirrorPantographSolOn_globalMirrorPantograph (m : ℕ) (a₀ : ℝ) :
    IsMirrorPantographSolOn (Set.Ici 0) (mirrorRatio m) (globalMirrorPantograph m a₀) :=
  (isMirrorPantographSol_globalMirrorPantograph m a₀).on (Set.Ici 0)

end MirrorBridges

/-! ### Section 2: Vanishing Order at Zero and Global Uniqueness -/

section GlobalUniqueness

/-- `HasOrderAtZero R m` means `R` behaves like a nonzero multiple of `θ ^ m` near `0`,
explicitly `∃ u, AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ θ in 𝓝 0, R θ = θ ^ m * u θ`. -/
def HasOrderAtZero (R : ℝ → ℝ) (m : ℕ) : Prop :=
  ∃ u : ℝ → ℝ, AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ θ in 𝓝 0, R θ = θ ^ m * u θ

/-- Definitional unfolding of `Papers.arxiv_2206_09510.HasOrderAtZero`. -/
theorem hasOrderAtZero_def (R : ℝ → ℝ) (m : ℕ) :
    HasOrderAtZero R m =
      (∃ u : ℝ → ℝ, AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ θ in 𝓝 0, R θ = θ ^ m * u θ) := by
  rfl

/-- Equivalence unfolding of `Papers.arxiv_2206_09510.HasOrderAtZero`. -/
@[simp, grind =]
theorem hasOrderAtZero_iff {R : ℝ → ℝ} {m : ℕ} :
    HasOrderAtZero R m ↔
      ∃ u : ℝ → ℝ, AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ θ in 𝓝 0, R θ = θ ^ m * u θ := by
  rfl

/-- Any function satisfying `HasOrderAtZero R m` is real-analytic at `0`. -/
theorem HasOrderAtZero.analyticAt {R : ℝ → ℝ} {m : ℕ} (h : HasOrderAtZero R m) :
    AnalyticAt ℝ R 0 := by
  rcases hasOrderAtZero_iff.mp h with ⟨u, hu, _, hRu⟩
  exact ((analyticAt_id.pow m).mul hu).congr (Filter.EventuallyEq.symm hRu)

/-- Equivalence between `HasOrderAtZero R m` and `analyticOrderAt R 0 = (m : ℕ∞)` for functions
analytic at `0`. -/
theorem hasOrderAtZero_iff_analyticOrderAt {R : ℝ → ℝ} {m : ℕ} (hR : AnalyticAt ℝ R 0) :
    HasOrderAtZero R m ↔ analyticOrderAt R 0 = (m : ℕ∞) := by
  rw [hR.analyticOrderAt_eq_natCast, hasOrderAtZero_iff]
  simp only [sub_zero, smul_eq_mul]

/-- Characterization of `HasOrderAtZero R m` by iterated Maclaurin derivatives at `0`:
`(∀ j < m, iteratedDeriv j R 0 = 0) ∧ iteratedDeriv m R 0 ≠ 0`. -/
theorem hasOrderAtZero_iff_iteratedDeriv {R : ℝ → ℝ} {m : ℕ} (hR : AnalyticAt ℝ R 0) :
    HasOrderAtZero R m ↔ (∀ j < m, iteratedDeriv j R 0 = 0) ∧ iteratedDeriv m R 0 ≠ 0 :=
  (hasOrderAtZero_iff_analyticOrderAt hR).trans
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hR)

/-- The `m`-th derivative at `0` of a function with `HasOrderAtZero R m` is nonzero. -/
theorem HasOrderAtZero.iteratedDeriv_ne_zero {R : ℝ → ℝ} {m : ℕ} (h : HasOrderAtZero R m) :
    iteratedDeriv m R 0 ≠ 0 :=
  ((hasOrderAtZero_iff_iteratedDeriv h.analyticAt).mp h).2

/-- The leading coefficient `u 0` in `R θ = θ ^ m * u θ` near `0` equals
`iteratedDeriv m R 0 / m !`. -/
theorem HasOrderAtZero.leading_eq {R u : ℝ → ℝ} {m : ℕ} (hu : AnalyticAt ℝ u 0)
    (hR : ∀ᶠ θ in 𝓝 0, R θ = θ ^ m * u θ) :
    iteratedDeriv m R 0 / (m.factorial : ℝ) = u 0 := by
  have heq : iteratedDeriv m R 0 = iteratedDeriv m (fun θ : ℝ ↦ θ ^ m * u θ) 0 :=
    Filter.EventuallyEq.iteratedDeriv_eq m hR
  have hpow_an : AnalyticAt ℝ (fun θ : ℝ ↦ θ ^ m) 0 := analyticAt_id.pow m
  have hmul : iteratedDeriv m (fun θ : ℝ ↦ θ ^ m * u θ) 0 =
      ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * iteratedDeriv i (fun θ : ℝ ↦ θ ^ m) 0 * iteratedDeriv (m - i) u 0 := by
    simpa only [nsmul_eq_mul] using
      iteratedDeriv_fun_mul (x := (0 : ℝ)) (n := m) hpow_an.contDiffAt hu.contDiffAt
  rw [heq, hmul, Finset.sum_eq_single m]
  · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero]
    rw [iteratedDeriv_fun_pow_zero]
    simp only [↓reduceIte]
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
  · intro i _ hne
    rw [iteratedDeriv_fun_pow_zero, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne)]
    simp
  · intro hm
    exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_self m)))

private lemma analyticAt_real_sinc (θ : ℝ) : AnalyticAt ℝ Real.sinc θ := by
  have hfun : Real.sinc = Complex.reCLM ∘ PaperLib.Complex.sinc ∘ Complex.ofRealCLM :=
    funext fun t ↦ by simp
  rw [hfun]
  exact (Complex.reCLM.analyticAt _).comp
    (((PaperLib.Complex.analyticAt_sinc (θ : ℂ)).restrictScalars (𝕜 := ℝ)).comp
      (Complex.ofRealCLM.analyticAt θ))

/-- `globalMirrorPantograph m a₀` has order `m` at `0` whenever `a₀ ≠ 0`. -/
theorem hasOrderAtZero_globalMirrorPantograph (m : ℕ) {a₀ : ℝ} (ha₀ : a₀ ≠ 0) :
    HasOrderAtZero (globalMirrorPantograph m a₀) m := by
  refine hasOrderAtZero_iff.mpr
    ⟨fun θ : ℝ ↦ Real.sinc θ * (auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 (θ : ℂ)).re,
      (analyticAt_real_sinc 0).mul (analyticOnNhd_auxPantographPowerPart_re ((m : ℤ) - 1) a₀ 0 0
        (by constructor <;> linarith [Real.pi_pos])),
      by simp [ha₀], ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) Real.pi_div_two_pos] with θ hθ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hθ
  exact globalMirrorPantograph_of_abs_lt_pi_div_two m a₀ hθ

/-- Exact Maclaurin vanishing and `m`-th derivative `m ! * a₀` for `globalMirrorPantograph m a₀`
at `0`. -/
theorem iteratedDeriv_globalMirrorPantograph_zero (m : ℕ) (a₀ : ℝ) :
    (∀ j < m, iteratedDeriv j (globalMirrorPantograph m a₀) 0 = 0) ∧
      iteratedDeriv m (globalMirrorPantograph m a₀) 0 = (m.factorial : ℝ) * a₀ := by
  let u : ℝ → ℝ :=
    fun θ : ℝ ↦ Real.sinc θ * (auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 (θ : ℂ)).re
  have hu_an : AnalyticAt ℝ u 0 :=
    (analyticAt_real_sinc 0).mul (analyticOnNhd_auxPantographPowerPart_re ((m : ℤ) - 1) a₀ 0 0
      (by constructor <;> linarith [Real.pi_pos]))
  have hu0 : u 0 = a₀ := by simp [u]
  have hRu : ∀ᶠ θ in 𝓝 0, globalMirrorPantograph m a₀ θ = θ ^ m * u θ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) Real.pi_div_two_pos] with θ hθ
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hθ
    exact globalMirrorPantograph_of_abs_lt_pi_div_two m a₀ hθ
  have hlead := HasOrderAtZero.leading_eq hu_an hRu
  rw [hu0, div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))] at hlead
  refine ⟨fun j hj ↦ ?_, by linarith⟩
  have heq : iteratedDeriv j (globalMirrorPantograph m a₀) 0 =
      iteratedDeriv j (fun θ : ℝ ↦ θ ^ m * u θ) 0 := Filter.EventuallyEq.iteratedDeriv_eq j hRu
  have hpow_an : AnalyticAt ℝ (fun θ : ℝ ↦ θ ^ m) 0 := analyticAt_id.pow m
  have hmul : iteratedDeriv j (fun θ : ℝ ↦ θ ^ m * u θ) 0 =
      ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * iteratedDeriv i (fun θ : ℝ ↦ θ ^ m) 0 * iteratedDeriv (j - i) u 0 := by
    simpa only [nsmul_eq_mul] using
      iteratedDeriv_fun_mul (x := (0 : ℝ)) (n := j) hpow_an.contDiffAt hu_an.contDiffAt
  rw [heq, hmul, Finset.sum_eq_zero]
  intro i hi
  have hij : i < m := (Finset.mem_range.mp hi).trans_le (by omega)
  rw [iteratedDeriv_fun_pow_zero, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hij.ne)]
  simp

private lemma mirrorPantograph_identity_on_ball {a ε : ℝ} {R Rloc : ℝ → ℝ}
    (hε : 0 < ε) (hRloc_an : AnalyticOnNhd ℝ Rloc (Metric.ball 0 ε))
    (hR_eq : ∀ θ ∈ Metric.ball (0 : ℝ) ε, R θ = Rloc θ)
    (hsol : IsMirrorPantographSolOn (Set.Ici 0) a R) :
    ∀ θ ∈ Metric.ball (0 : ℝ) (ε / 2),
      Real.sin θ * deriv Rloc θ - (4 * a * Rloc (2 * θ) - 3 * Real.cos θ * Rloc θ) = 0 := by
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hG_an : AnalyticOnNhd ℝ
      (fun θ : ℝ ↦ Real.sin θ * deriv Rloc θ - (4 * a * Rloc (2 * θ) - 3 * Real.cos θ * Rloc θ))
      (Metric.ball 0 δ) := by
    intro θ hθ
    have hθ_ball : θ ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hθ ⊢
      dsimp [δ] at hθ; linarith
    have h2θ_ball : 2 * θ ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hθ ⊢
      rw [abs_mul, abs_of_pos two_pos]
      dsimp [δ] at hθ; linarith
    have hd_an : AnalyticAt ℝ (deriv Rloc) θ := hRloc_an.deriv θ hθ_ball
    have h2_an : AnalyticAt ℝ (fun t : ℝ ↦ Rloc (2 * t)) θ :=
      (hRloc_an (2 * θ) h2θ_ball).comp (analyticAt_const.mul analyticAt_id)
    exact (Real.analyticAt_sin.mul hd_an).sub
      ((analyticAt_const.mul h2_an).sub ((analyticAt_const.mul Real.analyticAt_cos).mul
        (hRloc_an θ hθ_ball)))
  have hG_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) δ,
      Real.sin θ * deriv Rloc θ - (4 * a * Rloc (2 * θ) - 3 * Real.cos θ * Rloc θ) = 0 := by
    intro θ hθ
    have hθ_ball : θ ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hθ.1]
      dsimp [δ] at hθ; linarith [hθ.2]
    have h2θ_ball : 2 * θ ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_pos (mul_pos two_pos hθ.1)]
      dsimp [δ] at hθ; linarith [hθ.2]
    have hev : R =ᶠ[𝓝 θ] Rloc := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hθ_ball] with t ht
      exact hR_eq t ht
    have hsol_θ := isMirrorPantographSolOn_iff.mp hsol θ hθ.1.le
    rw [hev.deriv_eq, hR_eq θ hθ_ball, hR_eq (2 * θ) h2θ_ball] at hsol_θ
    exact sub_eq_zero.mpr hsol_θ
  have hmem_half : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    linarith
  have hev0 : (fun θ : ℝ ↦ Real.sin θ * deriv Rloc θ -
      (4 * a * Rloc (2 * θ) - 3 * Real.cos θ * Rloc θ)) =ᶠ[𝓝 (δ / 2)] 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨half_pos hδ, half_lt_self hδ⟩ : δ / 2 ∈ Set.Ioo 0 δ)]
      with θ hθ
    exact hG_pos θ hθ
  exact hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℝ) δ).isPreconnected hmem_half hev0

private lemma auxPantographSolOn_of_mirrorPantograph_ball {m : ℕ} {a δ : ℝ} {u : ℝ → ℝ}
    (hδ_pi : δ ≤ π / 4) (hu_an : AnalyticOnNhd ℝ u (Metric.ball 0 (2 * δ)))
    (hG_zero : ∀ θ ∈ Metric.ball (0 : ℝ) δ,
      Real.sin θ * deriv (fun t : ℝ ↦ t ^ m * u t) θ -
        (4 * a * ((2 * θ) ^ m * u (2 * θ)) - 3 * Real.cos θ * (θ ^ m * u θ)) = 0) :
    IsAuxPantographSolOn (Metric.ball 0 δ \ {0}) a
      (fun θ ↦ θ ^ ((m : ℤ) - 1) * (u θ / Real.sinc θ)) := by
  let Rloc : ℝ → ℝ := fun t ↦ t ^ m * u t
  let f : ℝ → ℝ := fun θ ↦ u θ / Real.sinc θ
  let Q : ℝ → ℝ := fun θ ↦ θ ^ ((m : ℤ) - 1) * f θ
  rw [isAuxPantographSolOn_iff]
  intro θ hθ
  have hθ_ball : θ ∈ Metric.ball (0 : ℝ) δ := hθ.1
  have hθ0 : θ ≠ 0 := hθ.2
  have hθ_abs : |θ| < δ := by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hθ_ball
  have hθ_pi4 : |θ| < π / 4 := lt_of_lt_of_le hθ_abs hδ_pi
  have hsin : Real.sin θ ≠ 0 := by
    rcases lt_or_gt_of_ne hθ0 with hneg | hpos
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg
        (by linarith [(abs_lt.mp hθ_pi4).1, Real.pi_pos])).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos
        (by linarith [(abs_lt.mp hθ_pi4).2, Real.pi_pos])).ne'
  have hcos : Real.cos θ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hθ_pi4).1, Real.pi_pos],
      by linarith [(abs_lt.mp hθ_pi4).2, Real.pi_pos]⟩).ne'
  have hsinc_pos : ∀ t ∈ Metric.ball (0 : ℝ) δ, 0 < Real.sinc t := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact Real.sinc_pos (lt_of_lt_of_le ht (by linarith [hδ_pi, Real.pi_pos]))
  have hθ_2δ : θ ∈ Metric.ball (0 : ℝ) (2 * δ) :=
    Metric.ball_subset_ball (by linarith [lt_of_le_of_lt (abs_nonneg θ) hθ_abs]) hθ_ball
  have hQ_diff : DifferentiableAt ℝ Q θ := by
    have hf_diff : DifferentiableAt ℝ f θ :=
      ((hu_an θ hθ_2δ).div (analyticAt_real_sinc θ) (hsinc_pos θ hθ_ball).ne').differentiableAt
    exact (differentiableAt_zpow.mpr (Or.inl hθ0)).mul hf_diff
  have hmul_eq : ∀ t ∈ Metric.ball (0 : ℝ) (2 * δ) \ {0}, Q t * Real.sin t = Rloc t :=
    fun t ht ↦ by
      have ht_abs : |t| < 2 * δ := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht.1
      have ht0 : t ≠ 0 := ht.2
      have hsinc_t : Real.sinc t ≠ 0 :=
        (Real.sinc_pos (lt_of_lt_of_le ht_abs (by linarith [hδ_pi, Real.pi_pos]))).ne'
      dsimp only [Q, f, Rloc]
      rw [Real.sinc_of_ne_zero ht0]
      have hsin_t : Real.sin t ≠ 0 := fun hs ↦ by
        rw [Real.sinc_of_ne_zero ht0, hs, zero_div] at hsinc_t
        exact hsinc_t rfl
      have hpow : t ^ ((m : ℤ) - 1) * t = t ^ m := by
        conv_rhs => rw [← zpow_natCast t m, show (m : ℤ) = ((m : ℤ) - 1) + 1 by omega,
          zpow_add₀ ht0, zpow_one]
      calc
        t ^ ((m : ℤ) - 1) * (u t / (Real.sin t / t)) * Real.sin t
          = t ^ ((m : ℤ) - 1) * (u t * t / Real.sin t * Real.sin t) := by
              rw [div_div_eq_mul_div, mul_assoc]
        _ = (t ^ ((m : ℤ) - 1) * t) * u t := by
              rw [div_mul_cancel₀ _ hsin_t]; ring
        _ = t ^ m * u t := by rw [hpow]
  have hmul_ev : (fun t ↦ Q t * Real.sin t) =ᶠ[𝓝 θ] Rloc := by
    filter_upwards [(Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hθ_2δ, hθ0⟩]
      with t ht
    exact hmul_eq t ht
  have h2θ_mem : 2 * θ ∈ Metric.ball (0 : ℝ) (2 * δ) \ {0} := by
    refine ⟨?_, mul_ne_zero two_ne_zero hθ0⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    linarith
  have hsol_sin : IsMirrorPantographSolOn {θ} a (fun t ↦ Q t * Real.sin t) := by
    rw [isMirrorPantographSolOn_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
    have hG_at := sub_eq_zero.mp (hG_zero θ hθ_ball)
    rw [hmul_ev.deriv_eq, hmul_eq θ ⟨hθ_2δ, hθ0⟩, hmul_eq (2 * θ) h2θ_mem]
    exact hG_at
  exact isAuxPantographSolOn_iff.mp ((isMirrorPantographSolOn_sin_mul_iff hQ_diff hsin hcos).mp
    hsol_sin) θ (Set.mem_singleton θ)

private lemma mirrorPantograph_local_uniqueness {a : ℝ} {m : ℕ} {R : ℝ → ℝ}
    (hord : HasOrderAtZero R m) (hsol : IsMirrorPantographSolOn (Set.Ici 0) a R) :
    a = mirrorRatio m ∧ ∃ δ > 0, ∀ θ ∈ Metric.ball (0 : ℝ) δ,
      R θ = globalMirrorPantograph m (iteratedDeriv m R 0 / (m.factorial : ℝ)) θ := by
  rcases hasOrderAtZero_iff.mp hord with ⟨u, hu, hu0, hRu⟩
  set a₀ : ℝ := iteratedDeriv m R 0 / (m.factorial : ℝ)
  have ha₀ : a₀ = u 0 := HasOrderAtZero.leading_eq hu hRu
  obtain ⟨r₁, hr₁, hu_an⟩ := hu.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hRu_ball⟩ := Metric.mem_nhds_iff.mp hRu
  let ε : ℝ := min r₁ (min r₂ (π / 2))
  have hε : 0 < ε := lt_min hr₁ (lt_min hr₂ Real.pi_div_two_pos)
  have hε_r1 : ε ≤ r₁ := min_le_left _ _
  have hε_r2 : ε ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_pi : ε ≤ π / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let Rloc : ℝ → ℝ := fun θ ↦ θ ^ m * u θ
  have hRloc_an : AnalyticOnNhd ℝ Rloc (Metric.ball 0 ε) := fun θ hθ ↦
    (analyticAt_id.pow m).mul (hu_an θ (Metric.ball_subset_ball hε_r1 hθ))
  have hR_eq : ∀ θ ∈ Metric.ball (0 : ℝ) ε, R θ = Rloc θ := fun θ hθ ↦
    hRu_ball (Metric.ball_subset_ball hε_r2 hθ)
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hG_zero := mirrorPantograph_identity_on_ball hε hRloc_an hR_eq hsol
  let f : ℝ → ℝ := fun θ ↦ u θ / Real.sinc θ
  let Q : ℝ → ℝ := fun θ ↦ θ ^ ((m : ℤ) - 1) * f θ
  have hf_an0 : AnalyticAt ℝ f 0 := hu.div (analyticAt_real_sinc 0) (by simp)
  have hf0 : f 0 ≠ 0 := by simpa [f] using hu0
  have hu_an_2δ : AnalyticOnNhd ℝ u (Metric.ball 0 (2 * δ)) := by
    rw [show 2 * δ = ε by dsimp [δ]; ring]
    exact fun θ hθ ↦ hu_an θ (Metric.ball_subset_ball hε_r1 hθ)
  have hQ_sol : IsAuxPantographSolOn (Metric.ball 0 δ \ {0}) a Q :=
    auxPantographSolOn_of_mirrorPantograph_ball (by dsimp [δ]; linarith) hu_an_2δ hG_zero
  have huniq := isAuxPantographSolOn_analytic_uniqueness hδ hf_an0 hf0
    (Eventually.of_forall fun _ ↦ rfl) hQ_sol
  have ha_eq : a = mirrorRatio m := by
    rw [mirrorRatio_def]
    exact huniq.1
  have hk_ne : ((m : ℤ) - 1) ≠ -3 := by omega
  have hf_ev := huniq.2.1 hk_ne
  have hf0_eq : f 0 = a₀ := by simpa [f] using ha₀.symm
  rw [hf0_eq] at hf_ev
  have hR_ev : R =ᶠ[𝓝 0] globalMirrorPantograph m a₀ := by
    filter_upwards [hRu, hf_ev, Metric.ball_mem_nhds (0 : ℝ) Real.pi_div_two_pos]
      with θ hRθ hfθ hθ_ball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hθ_ball
    rw [hRθ, globalMirrorPantograph_of_abs_lt_pi_div_two m a₀ hθ_ball, ← hfθ]
    have hsinc_ne : Real.sinc θ ≠ 0 :=
      (Real.sinc_pos (lt_trans hθ_ball (by linarith [Real.pi_pos]))).ne'
    dsimp only [f]
    rw [mul_div_cancel₀ _ hsinc_ne]
  obtain ⟨δ₁, hδ₁, hR_ball⟩ := Metric.mem_nhds_iff.mp hR_ev
  exact ⟨ha_eq, δ₁, hδ₁, fun θ hθ ↦ hR_ball hθ⟩

/-- **Necessity and uniqueness on `[0, ∞)`**: if `R` has vanishing order `m` at `0` and solves the
mirror pantograph equation on `Set.Ici 0`, then `a = mirrorRatio m` and `R` agrees with
`globalMirrorPantograph m (iteratedDeriv m R 0 / m !)` on all of `Set.Ici 0`. -/
theorem mirrorPantograph_analytic_uniqueness_Ici {a : ℝ} {m : ℕ} {R : ℝ → ℝ}
    (hord : HasOrderAtZero R m) (hsol : IsMirrorPantographSolOn (Set.Ici 0) a R) :
    a = mirrorRatio m ∧
      ∀ θ ∈ Set.Ici (0 : ℝ),
        R θ = globalMirrorPantograph m (iteratedDeriv m R 0 / (m.factorial : ℝ)) θ := by
  obtain ⟨ha, δ, hδ, hball⟩ := mirrorPantograph_local_uniqueness hord hsol
  set a₀ : ℝ := iteratedDeriv m R 0 / (m.factorial : ℝ)
  have h4a : 4 * mirrorRatio m ≠ 0 := mul_ne_zero (by norm_num) (mirrorRatio_ne_zero m)
  have hpow : ∀ n : ℕ, ∀ θ ∈ Set.Ico (0 : ℝ) ((2 : ℝ) ^ n * δ),
      R θ = globalMirrorPantograph m a₀ θ := by
    intro n
    induction n with
    | zero =>
      intro θ hθ
      apply hball
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hθ.1]
      simpa using hθ.2
    | succ n ih =>
      intro θ hθ
      rcases eq_or_lt_of_le hθ.1 with rfl | hpos
      · exact ih 0 ⟨le_rfl, mul_pos (by positivity) hδ⟩
      · have ht_mem : θ / 2 ∈ Set.Ioo (0 : ℝ) ((2 : ℝ) ^ n * δ) := by
          refine ⟨half_pos hpos, ?_⟩
          rw [pow_succ'] at hθ
          linarith [hθ.2]
        have hev : R =ᶠ[𝓝 (θ / 2)] globalMirrorPantograph m a₀ := by
          filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
          exact ih s ⟨hs.1.le, hs.2⟩
        have hsol_R := isMirrorPantographSolOn_iff.mp hsol (θ / 2) ht_mem.1.le
        have hsol_G := isMirrorPantographSol_iff.mp
          (isMirrorPantographSol_globalMirrorPantograph m a₀) (θ / 2)
        rw [ha, hev.deriv_eq, ih (θ / 2) ⟨ht_mem.1.le, ht_mem.2⟩] at hsol_R
        have hmul : 4 * mirrorRatio m * R (2 * (θ / 2)) =
            4 * mirrorRatio m * globalMirrorPantograph m a₀ (2 * (θ / 2)) := by
          linear_combination -hsol_R + hsol_G
        have heq2 : R (2 * (θ / 2)) = globalMirrorPantograph m a₀ (2 * (θ / 2)) :=
          mul_left_cancel₀ h4a hmul
        simpa [show 2 * (θ / 2) = θ by ring] using heq2
  refine ⟨ha, fun θ hθ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (θ / δ)
  have hN2 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
  have hlt : θ < (2 : ℝ) ^ N * δ :=
    ((div_lt_iff₀ hδ).mp hN).trans (mul_lt_mul_of_pos_right hN2 hδ)
  exact hpow N θ ⟨hθ, hlt⟩

/-- **Global uniqueness on `ℝ`**: if `R` has vanishing order `m` at `0` and satisfies
`IsMirrorPantographSol a R` on all of `ℝ`, then `a = mirrorRatio m` and `R` equals
`globalMirrorPantograph m (iteratedDeriv m R 0 / m !)` everywhere on `ℝ`. -/
theorem mirrorPantograph_analytic_uniqueness_univ {a : ℝ} {m : ℕ} {R : ℝ → ℝ}
    (hord : HasOrderAtZero R m) (hsol : IsMirrorPantographSol a R) :
    a = mirrorRatio m ∧
      ∀ θ : ℝ, R θ = globalMirrorPantograph m (iteratedDeriv m R 0 / (m.factorial : ℝ)) θ := by
  obtain ⟨ha, δ, hδ, hball⟩ := mirrorPantograph_local_uniqueness hord (hsol.on (Set.Ici 0))
  set a₀ : ℝ := iteratedDeriv m R 0 / (m.factorial : ℝ)
  have h4a : 4 * mirrorRatio m ≠ 0 := mul_ne_zero (by norm_num) (mirrorRatio_ne_zero m)
  have hpow : ∀ n : ℕ, ∀ θ ∈ Metric.ball (0 : ℝ) ((2 : ℝ) ^ n * δ),
      R θ = globalMirrorPantograph m a₀ θ := by
    intro n
    induction n with
    | zero => simpa using hball
    | succ n ih =>
      intro θ hθ
      have ht_mem : θ / 2 ∈ Metric.ball (0 : ℝ) ((2 : ℝ) ^ n * δ) := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hθ ⊢
        rw [pow_succ'] at hθ
        rw [abs_div, abs_two]
        linarith
      have hev : R =ᶠ[𝓝 (θ / 2)] globalMirrorPantograph m a₀ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds ht_mem] with s hs
        exact ih s hs
      have hsol_R := isMirrorPantographSol_iff.mp hsol (θ / 2)
      have hsol_G := isMirrorPantographSol_iff.mp
        (isMirrorPantographSol_globalMirrorPantograph m a₀) (θ / 2)
      rw [ha, hev.deriv_eq, ih (θ / 2) ht_mem] at hsol_R
      have hmul : 4 * mirrorRatio m * R (2 * (θ / 2)) =
          4 * mirrorRatio m * globalMirrorPantograph m a₀ (2 * (θ / 2)) := by
        linear_combination -hsol_R + hsol_G
      have heq2 : R (2 * (θ / 2)) = globalMirrorPantograph m a₀ (2 * (θ / 2)) :=
        mul_left_cancel₀ h4a hmul
      simpa [show 2 * (θ / 2) = θ by ring] using heq2
  refine ⟨ha, fun θ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (|θ| / δ)
  have hN2 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
  have hlt : |θ| < (2 : ℝ) ^ N * δ :=
    ((div_lt_iff₀ hδ).mp hN).trans (mul_lt_mul_of_pos_right hN2 hδ)
  exact hpow N θ (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hlt)

/-- **Global Analytic Solution Theorem**: for any `m : ℕ` and `a : ℝ`, there exists a function
`R : ℝ → ℝ` analytic on `[0, ∞)` with `HasOrderAtZero R m` solving the mirror pantograph equation
on `[0, ∞)` if and only if `a = ((m : ℝ) + 3) / (2 : ℝ) ^ (m + 2)`, and any two such solutions
on `[0, ∞)` are nonzero scalar multiples of each other. -/
theorem existsUnique_global_analytic_mirrorPantographSol_iff (m : ℕ) (a : ℝ) :
    ((∃ R : ℝ → ℝ, AnalyticOnNhd ℝ R (Set.Ici 0) ∧ HasOrderAtZero R m ∧
        IsMirrorPantographSolOn (Set.Ici 0) a R) ↔
      a = ((m : ℝ) + 3) / (2 : ℝ) ^ (m + 2)) ∧
    (∀ R₁ R₂ : ℝ → ℝ,
      AnalyticOnNhd ℝ R₁ (Set.Ici 0) → HasOrderAtZero R₁ m →
        IsMirrorPantographSolOn (Set.Ici 0) a R₁ →
      AnalyticOnNhd ℝ R₂ (Set.Ici 0) → HasOrderAtZero R₂ m →
        IsMirrorPantographSolOn (Set.Ici 0) a R₂ →
      ∃ c : ℝ, c ≠ 0 ∧ Set.EqOn R₁ (c • R₂) (Set.Ici 0)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨R, _, hord, hsol⟩
    rw [← mirrorRatio_eq m]
    exact (mirrorPantograph_analytic_uniqueness_Ici hord hsol).1
  · intro ha
    rw [← mirrorRatio_eq m] at ha
    subst ha
    exact ⟨globalMirrorPantograph m 1,
      (analyticOnNhd_globalMirrorPantograph m 1).mono (Set.subset_univ _),
      hasOrderAtZero_globalMirrorPantograph m one_ne_zero,
      isMirrorPantographSolOn_globalMirrorPantograph m 1⟩
  · intro R₁ R₂ hR₁ hord₁ hsol₁ hR₂ hord₂ hsol₂
    have hu₁ := mirrorPantograph_analytic_uniqueness_Ici hord₁ hsol₁
    have hu₂ := mirrorPantograph_analytic_uniqueness_Ici hord₂ hsol₂
    set a₁ : ℝ := iteratedDeriv m R₁ 0 / (m.factorial : ℝ)
    set a₂ : ℝ := iteratedDeriv m R₂ 0 / (m.factorial : ℝ)
    have hne₁ : a₁ ≠ 0 := div_ne_zero
      ((hasOrderAtZero_iff_iteratedDeriv (hR₁ 0 (Set.mem_Ici.mpr le_rfl))).mp hord₁).2
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    have hne₂ : a₂ ≠ 0 := div_ne_zero
      ((hasOrderAtZero_iff_iteratedDeriv (hR₂ 0 (Set.mem_Ici.mpr le_rfl))).mp hord₂).2
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    refine ⟨a₁ / a₂, div_ne_zero hne₁ hne₂, fun θ hθ ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hu₁.2 θ hθ, hu₂.2 θ hθ, ← globalMirrorPantograph_smul, div_mul_cancel₀ _ hne₂]

end GlobalUniqueness

/-! ### Section 3: Concrete Mirrors and Cycloid Identification -/

section ConcreteMirrors

/-- Cycloidal mirror identification: the `m = 1` global analytic solution
`globalMirrorPantograph 1 a₀` equals `θ ↦ a₀ * Real.sin θ` everywhere on `ℝ`. -/
theorem globalMirrorPantograph_one_eq_sin (a₀ θ : ℝ) :
    globalMirrorPantograph 1 a₀ θ = a₀ * Real.sin θ := by
  have hC : globalMirrorPantographC 1 a₀ = fun z : ℂ ↦ (a₀ : ℂ) * Complex.sin z := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (analyticOnNhd_globalMirrorPantographC 1 a₀)
      (fun w _ ↦ analyticAt_const.mul Complex.analyticAt_sin) (z₀ := 0) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) Real.pi_div_two_pos] with w hw
    rw [globalMirrorPantographC_eq_localMirrorSeedC 1 a₀ hw, localMirrorSeedC_def]
    have hpow : auxPantographPowerPart (((1 : ℕ) : ℤ) - 1) a₀ 0 w = (a₀ : ℂ) := by
      rw [show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num, auxPantographPowerPart_def, tsum_eq_single 0]
      · simp
      · intro j hj
        rw [auxPantographCoeff_zero_eq_zero (Nat.pos_of_ne_zero hj) a₀ 0]
        simp
    rw [hpow, pow_one]
    by_cases hw0 : w = 0
    · subst hw0
      simp
    · rw [PaperLib.Complex.sinc_of_ne_zero hw0]
      field_simp [hw0]
  rw [globalMirrorPantograph_def, hC]
  dsimp only
  rw [← Complex.ofReal_sin, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Every global analytic pantograph solution reconstructs a plane curve
`reconstructCurve (globalMirrorPantograph m a₀) 0 0` that is globally similar to its caustic by
reflection with similarity factor `mirrorRatio m`. -/
theorem isCausticSimilarOn_globalMirrorPantograph (m : ℕ) (a₀ : ℝ) :
    IsCausticSimilarOn Set.univ (reconstructCurve (globalMirrorPantograph m a₀) 0 0)
      (globalMirrorPantograph m a₀) reflectionTilt (fun _ ↦ -1) (mirrorRatio m) 0 1 := by
  let R := globalMirrorPantograph m a₀
  let r := reconstructCurve R 0 0
  have hR_an : AnalyticOnNhd ℝ R Set.univ := analyticOnNhd_globalMirrorPantograph m a₀
  have hR_diff : Differentiable ℝ R := fun θ ↦ (hR_an θ trivial).differentiableAt
  have hr : IsInclinationParam r R := isInclinationParam_reconstructCurve hR_diff.continuous 0 0
  have hsol := isMirrorPantographSol_globalMirrorPantograph m a₀
  exact isCausticSimilarOn_of_simEq_of_isOpen isOpen_univ isPreconnected_univ (Or.inl rfl) hr
    (fun θ _ ↦ (hR_diff θ).hasDerivAt.hasDerivWithinAt)
    (fun θ _ ↦ hasDerivWithinAt_reflectionTilt Set.univ θ)
    (fun θ _ ↦ hasDerivWithinAt_const θ Set.univ (-1 : ℝ))
    (fun _ _ ↦ by norm_num)
    (fun θ _ ↦ (mirrorPantograph_simEq_iff (mirrorRatio m) R θ).mpr (hsol.on {θ}))

/-- Concrete witness for `m = 0` (`a = 3 / 4`): global real-analytic solution with nonzero initial
curvature radius `1` at `θ = 0`, solving the mirror pantograph equation and generating a
self-similar reflection caustic on `ℝ`. -/
theorem globalMirrorPantograph_zero_witness :
    mirrorRatio 0 = 3 / 4 ∧
      AnalyticOnNhd ℝ (globalMirrorPantograph 0 1) Set.univ ∧
      HasOrderAtZero (globalMirrorPantograph 0 1) 0 ∧
      globalMirrorPantograph 0 1 0 = 1 ∧
      IsMirrorPantographSol (3 / 4) (globalMirrorPantograph 0 1) ∧
      IsCausticSimilarOn Set.univ (reconstructCurve (globalMirrorPantograph 0 1) 0 0)
        (globalMirrorPantograph 0 1) reflectionTilt (fun _ ↦ -1) (3 / 4) 0 1 := by
  refine ⟨mirrorRatio_zero, analyticOnNhd_globalMirrorPantograph 0 1,
    hasOrderAtZero_globalMirrorPantograph 0 one_ne_zero, ?_, ?_, ?_⟩
  · rw [globalMirrorPantograph_of_abs_lt_pi_div_two 0 1 (by simpa using Real.pi_div_two_pos)]
    simp
  · simpa only [mirrorRatio_zero] using isMirrorPantographSol_globalMirrorPantograph 0 1
  · simpa only [mirrorRatio_zero] using isCausticSimilarOn_globalMirrorPantograph 0 1

/-- Concrete witness for `m = 1` (`a = 1 / 2`): recovers `Real.sin`, the cycloidal mirror
`cycloidMirrorCurve`, and its global reflection-caustic self-similarity. -/
theorem globalMirrorPantograph_one_witness :
    mirrorRatio 1 = 1 / 2 ∧
      AnalyticOnNhd ℝ (globalMirrorPantograph 1 1) Set.univ ∧
      HasOrderAtZero (globalMirrorPantograph 1 1) 1 ∧
      (∀ θ : ℝ, globalMirrorPantograph 1 1 θ = Real.sin θ) ∧
      (∀ θ : ℝ, reconstructCurve (globalMirrorPantograph 1 1) 0 0 θ = cycloidMirrorCurve θ) ∧
      IsMirrorPantographSol (1 / 2) (globalMirrorPantograph 1 1) ∧
      IsCausticSimilarOn Set.univ (reconstructCurve (globalMirrorPantograph 1 1) 0 0)
        (globalMirrorPantograph 1 1) reflectionTilt (fun _ ↦ -1) (1 / 2) 0 1 := by
  have hsin : globalMirrorPantograph 1 1 = Real.sin := funext fun θ ↦ by
    simpa using globalMirrorPantograph_one_eq_sin 1 θ
  refine ⟨mirrorRatio_one, analyticOnNhd_globalMirrorPantograph 1 1,
    hasOrderAtZero_globalMirrorPantograph 1 one_ne_zero,
    fun θ ↦ congrFun hsin θ,
    fun θ ↦ by
      rw [hsin, ← cycloidMirrorCurve_zero]
      exact (eq_reconstructCurve_of_isInclinationParam
        isInclinationParam_cycloidMirrorCurve Real.continuous_sin 0 θ).symm,
    by simpa only [mirrorRatio_one] using isMirrorPantographSol_globalMirrorPantograph 1 1,
    by simpa only [mirrorRatio_one] using isCausticSimilarOn_globalMirrorPantograph 1 1⟩

/-- Concrete witness for `m = 2` (`a = 5 / 16`): global real-analytic solution vanishing to order
`2` at `θ = 0` with `iteratedDeriv 2 R 0 = 2`, solving the mirror pantograph equation and generating
a self-similar reflection caustic on `ℝ`. -/
theorem globalMirrorPantograph_two_witness :
    mirrorRatio 2 = 5 / 16 ∧
      AnalyticOnNhd ℝ (globalMirrorPantograph 2 1) Set.univ ∧
      HasOrderAtZero (globalMirrorPantograph 2 1) 2 ∧
      globalMirrorPantograph 2 1 0 = 0 ∧
      iteratedDeriv 1 (globalMirrorPantograph 2 1) 0 = 0 ∧
      iteratedDeriv 2 (globalMirrorPantograph 2 1) 0 = 2 ∧
      IsMirrorPantographSol (5 / 16) (globalMirrorPantograph 2 1) ∧
      IsCausticSimilarOn Set.univ (reconstructCurve (globalMirrorPantograph 2 1) 0 0)
        (globalMirrorPantograph 2 1) reflectionTilt (fun _ ↦ -1) (5 / 16) 0 1 := by
  have hderiv := iteratedDeriv_globalMirrorPantograph_zero 2 1
  refine ⟨mirrorRatio_two, analyticOnNhd_globalMirrorPantograph 2 1,
    hasOrderAtZero_globalMirrorPantograph 2 one_ne_zero,
    by simp,
    hderiv.1 1 (by norm_num),
    by rw [hderiv.2]; norm_num,
    by simpa only [mirrorRatio_two] using isMirrorPantographSol_globalMirrorPantograph 2 1,
    by simpa only [mirrorRatio_two] using isCausticSimilarOn_globalMirrorPantograph 2 1⟩

/-- Concrete witness for `m = 3` (`a = 3 / 16`): global real-analytic solution vanishing to order
`3` at `θ = 0` with `iteratedDeriv 3 R 0 = 6`, solving the mirror pantograph equation and generating
a self-similar reflection caustic on `ℝ`. -/
theorem globalMirrorPantograph_three_witness :
    mirrorRatio 3 = 3 / 16 ∧
      AnalyticOnNhd ℝ (globalMirrorPantograph 3 1) Set.univ ∧
      HasOrderAtZero (globalMirrorPantograph 3 1) 3 ∧
      globalMirrorPantograph 3 1 0 = 0 ∧
      iteratedDeriv 1 (globalMirrorPantograph 3 1) 0 = 0 ∧
      iteratedDeriv 2 (globalMirrorPantograph 3 1) 0 = 0 ∧
      iteratedDeriv 3 (globalMirrorPantograph 3 1) 0 = 6 ∧
      IsMirrorPantographSol (3 / 16) (globalMirrorPantograph 3 1) ∧
      IsCausticSimilarOn Set.univ (reconstructCurve (globalMirrorPantograph 3 1) 0 0)
        (globalMirrorPantograph 3 1) reflectionTilt (fun _ ↦ -1) (3 / 16) 0 1 := by
  have hderiv := iteratedDeriv_globalMirrorPantograph_zero 3 1
  refine ⟨mirrorRatio_three, analyticOnNhd_globalMirrorPantograph 3 1,
    hasOrderAtZero_globalMirrorPantograph 3 one_ne_zero,
    by simp,
    hderiv.1 1 (by norm_num),
    hderiv.1 2 (by norm_num),
    by rw [hderiv.2]; norm_num,
    by simpa only [mirrorRatio_three] using isMirrorPantographSol_globalMirrorPantograph 3 1,
    by simpa only [mirrorRatio_three] using isCausticSimilarOn_globalMirrorPantograph 3 1⟩

end ConcreteMirrors

/-! ### Section 4: Non-Verticality, Pole of `Q` at `π`, and Non-Constant Arc Ratio (`m ≥ 2`) -/

section NonVerticality

private lemma auxPantographCoeff_nonneg_of_two_le {m : ℕ} (hm : 2 ≤ m) {a₀ : ℝ}
    (ha₀ : 0 < a₀) (n : ℕ) :
    0 ≤ auxPantographCoeff ((m : ℤ) - 1) a₀ 0 n := by
  have hk : (1 : ℤ) ≤ (m : ℤ) - 1 := by omega
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · have hpos := auxPantographCoeff_same_sign_of_one_le hk ha₀.ne' 0 j
    exact (mul_pos_iff_of_pos_left ha₀).mp hpos |>.le
  · rw [auxPantographCoeff_odd_eq_zero (Or.inl (by omega)) j]

private lemma auxPantographPowerPart_re_ge_and_monotoneOn {m : ℕ} (hm : 2 ≤ m) {a₀ : ℝ}
    (ha₀ : 0 < a₀) :
    (∀ θ ∈ Set.Ico (0 : ℝ) 2,
        a₀ ≤ (auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 (θ : ℂ)).re) ∧
      MonotoneOn (fun θ : ℝ ↦ (auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 (θ : ℂ)).re)
        (Set.Ico 0 2) := by
  have hnonneg := auxPantographCoeff_nonneg_of_two_le hm ha₀
  refine ⟨fun θ hθ ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · have hθ_abs : |θ| < 2 := by
      rw [abs_of_nonneg hθ.1]
      exact hθ.2
    have hsum := hasSum_auxPantographPowerPart_re_of_abs_lt_two
      (k := (m : ℤ) - 1) (a₀ := a₀) (a₁ := 0) hθ_abs
    have hle : auxPantographCoeff ((m : ℤ) - 1) a₀ 0 0 * θ ^ 0 ≤
        (auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 (θ : ℂ)).re :=
      le_hasSum hsum 0 fun n _ ↦ mul_nonneg (hnonneg n) (pow_nonneg hθ.1 n)
    simpa [auxPantographCoeff_zero] using hle
  · have hx_abs : |x| < 2 := by
      rw [abs_of_nonneg hx.1]
      exact hx.2
    have hy_abs : |y| < 2 := by
      rw [abs_of_nonneg hy.1]
      exact hy.2
    have hsum_x := hasSum_auxPantographPowerPart_re_of_abs_lt_two
      (k := (m : ℤ) - 1) (a₀ := a₀) (a₁ := 0) hx_abs
    have hsum_y := hasSum_auxPantographPowerPart_re_of_abs_lt_two
      (k := (m : ℤ) - 1) (a₀ := a₀) (a₁ := 0) hy_abs
    exact hasSum_le (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy n)
      (hnonneg n)) hsum_x hsum_y

/-- Rigorous non-vanishing at `θ = π` for `m ≥ 2` and `a₀ > 0`: `globalMirrorPantograph m a₀ π`
is strictly positive (`main.tex` ll. 499–509). -/
theorem globalMirrorPantograph_pi_pos_of_two_le {m : ℕ} (hm : 2 ≤ m) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    0 < globalMirrorPantograph m a₀ π := by
  have hdoub := globalMirrorPantograph_doubling m a₀ (π / 2)
  rw [show 2 * (π / 2) = π by ring, Real.cos_pi_div_two, Real.sin_pi_div_two] at hdoub
  simp only [mul_zero, zero_mul, zero_add, one_mul] at hdoub
  rw [hdoub]
  refine mul_pos (one_div_pos.mpr (mul_pos (by norm_num) (mirrorRatio_pos m))) ?_
  let P : ℝ → ℝ := fun θ ↦ (auxPantographPowerPart ((m : ℤ) - 1) a₀ 0 (θ : ℂ)).re
  have hpi2_mem : π / 2 ∈ Set.Ioo (0 : ℝ) 2 := ⟨Real.pi_div_two_pos, by linarith [Real.pi_lt_four]⟩
  have hpi2_Ico : π / 2 ∈ Set.Ico (0 : ℝ) 2 := ⟨hpi2_mem.1.le, hpi2_mem.2⟩
  have hP_prop := auxPantographPowerPart_re_ge_and_monotoneOn hm ha₀
  have hP_pos : 0 < P (π / 2) := lt_of_lt_of_le ha₀ (hP_prop.1 (π / 2) hpi2_Ico)
  have hP_an : AnalyticAt ℝ P (π / 2) :=
    analyticOnNhd_auxPantographPowerPart_re_two ((m : ℤ) - 1) a₀ 0 (π / 2)
      ⟨by linarith [Real.pi_pos], hpi2_mem.2⟩
  have hP_deriv : HasDerivAt P (deriv P (π / 2)) (π / 2) := hP_an.differentiableAt.hasDerivAt
  have hP_deriv_nonneg : 0 ≤ deriv P (π / 2) := by
    have hslope : Tendsto (slope P (π / 2)) (𝓝[>] (π / 2)) (𝓝 (deriv P (π / 2))) :=
      (hasDerivAt_iff_tendsto_slope.mp hP_deriv).mono_left
        (nhdsWithin_mono (π / 2) fun _ hx ↦ ne_of_gt hx)
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hslope ?_
    filter_upwards [Ioo_mem_nhdsGT hpi2_mem.2] with t ht
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hP_prop.2 hpi2_Ico ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      ht.1.le)) (sub_pos.mpr ht.1).le
  have hev : globalMirrorPantograph m a₀ =ᶠ[𝓝 (π / 2)]
      fun θ ↦ Real.sin θ * (θ ^ (m - 1) * P θ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hpi2_mem] with θ hθ
    have hθ_abs : |θ| < 2 := by rw [abs_of_pos hθ.1]; exact hθ.2
    rw [globalMirrorPantograph_eq_pow_mul_sinc_of_abs_lt_two m a₀ hθ_abs,
      Real.sinc_of_ne_zero hθ.1.ne']
    have hpow : θ ^ m = θ ^ (m - 1) * θ := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    rw [hpow]
    dsimp only [P]
    field_simp [hθ.1.ne']
  have hprod_deriv : HasDerivAt (fun θ ↦ Real.sin θ * (θ ^ (m - 1) * P θ))
      (((m - 1 : ℕ) : ℝ) * (π / 2) ^ (m - 2) * P (π / 2) +
        (π / 2) ^ (m - 1) * deriv P (π / 2)) (π / 2) := by
    have hpow_deriv : HasDerivAt (fun θ : ℝ ↦ θ ^ (m - 1))
        (((m - 1 : ℕ) : ℝ) * (π / 2) ^ (m - 2)) (π / 2) := by
      simpa only [show m - 1 - 1 = m - 2 by omega] using hasDerivAt_pow (m - 1) (π / 2)
    have hinner := hpow_deriv.mul hP_deriv
    have houter := (Real.hasDerivAt_sin (π / 2)).mul hinner
    convert houter using 1
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  rw [hev.deriv_eq, hprod_deriv.deriv]
  have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : 0 < m - 1 := by omega
    exact_mod_cast this
  have hterm1 : 0 < ((m - 1 : ℕ) : ℝ) * (π / 2) ^ (m - 2) * P (π / 2) :=
    mul_pos (mul_pos hm1 (pow_pos Real.pi_div_two_pos _)) hP_pos
  have hterm2 : 0 ≤ (π / 2) ^ (m - 1) * deriv P (π / 2) :=
    mul_nonneg (pow_nonneg Real.pi_div_two_pos.le _) hP_deriv_nonneg
  linarith

/-- For every `m ≥ 2` and `a₀ ≠ 0`, `globalMirrorPantograph m a₀ π ≠ 0`. -/
theorem globalMirrorPantograph_pi_ne_zero_of_two_le {m : ℕ} (hm : 2 ≤ m) {a₀ : ℝ}
    (ha₀ : a₀ ≠ 0) : globalMirrorPantograph m a₀ π ≠ 0 := by
  rw [← mul_one a₀, globalMirrorPantograph_smul]
  exact mul_ne_zero ha₀ (globalMirrorPantograph_pi_pos_of_two_le hm one_pos).ne'

/-- Pole of the auxiliary solution `Q(θ) = R(θ) / sin θ` at `θ = π` for `m ≥ 2` and `a₀ ≠ 0`
(`main.tex` l. 509): `|globalMirrorPantograph m a₀ θ / Real.sin θ| → ∞` as `θ → π`, `θ ≠ π`. -/
theorem tendsto_abs_globalMirrorPantograph_div_sin_pi {m : ℕ} (hm : 2 ≤ m) {a₀ : ℝ}
    (ha₀ : a₀ ≠ 0) :
    Tendsto (fun θ ↦ |globalMirrorPantograph m a₀ θ / Real.sin θ|) (𝓝[≠] π) atTop := by
  have hnum : Tendsto (fun θ ↦ |globalMirrorPantograph m a₀ θ|) (𝓝[≠] π)
      (𝓝 |globalMirrorPantograph m a₀ π|) :=
    ((analyticOnNhd_globalMirrorPantograph m a₀ π trivial).continuousAt.abs.tendsto).mono_left
      nhdsWithin_le_nhds
  have hsin_gt : Tendsto (fun θ ↦ |Real.sin θ|) (𝓝[≠] π) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [Real.sin_pi] using
        (Real.continuous_sin.continuousAt.abs.tendsto.mono_left nhdsWithin_le_nhds :
          Tendsto (fun θ ↦ |Real.sin θ|) (𝓝[≠] π) (𝓝 |Real.sin π|))
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds π Real.pi_div_two_pos)]
        with θ hθ_ne hθ_ball
      rw [Metric.mem_ball, Real.dist_eq] at hθ_ball
      have hsub_ne : θ - π ≠ 0 := sub_ne_zero.mpr hθ_ne
      have hsin_ne : Real.sin (θ - π) ≠ 0 := by
        rcases lt_or_gt_of_ne hsub_ne with hlt | hgt
        · exact (Real.sin_neg_of_neg_of_neg_pi_lt hlt
            (by linarith [(abs_lt.mp hθ_ball).1, Real.pi_pos])).ne
        · exact (Real.sin_pos_of_pos_of_lt_pi hgt
            (by linarith [(abs_lt.mp hθ_ball).2, Real.pi_pos])).ne'
      have heq_sin : |Real.sin θ| = |Real.sin (θ - π)| := by
        rw [← abs_neg (Real.sin (θ - π)), ← Real.sin_neg, neg_sub, Real.sin_pi_sub]
      rw [heq_sin]
      exact abs_pos.mpr hsin_ne
  have hinv : Tendsto (fun θ ↦ |Real.sin θ|⁻¹) (𝓝[≠] π) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsin_gt
  have hmul : Tendsto (fun θ ↦ |globalMirrorPantograph m a₀ θ| * |Real.sin θ|⁻¹) (𝓝[≠] π) atTop :=
    hnum.pos_mul_atTop (abs_pos.mpr (globalMirrorPantograph_pi_ne_zero_of_two_le hm ha₀)) hinv
  refine hmul.congr fun θ ↦ ?_
  rw [← abs_inv, ← abs_mul, ← div_eq_mul_inv]

/-- Non-constancy of `R(θ + π) / R(θ)` on `ℝ` for `m ≥ 2` and `a₀ ≠ 0` (`main.tex` l. 518):
there is no constant `c : ℝ` such that `globalMirrorPantograph m a₀ (θ + π) = c *
globalMirrorPantograph m a₀ θ` for all `θ : ℝ`. -/
theorem not_exists_const_mul_shift_pi_of_two_le {m : ℕ} (hm : 2 ≤ m) {a₀ : ℝ} (ha₀ : a₀ ≠ 0) :
    ¬ ∃ c : ℝ, ∀ θ : ℝ,
      globalMirrorPantograph m a₀ (θ + π) = c * globalMirrorPantograph m a₀ θ := by
  rintro ⟨c, hc⟩
  have h0 := hc 0
  rw [zero_add, globalMirrorPantograph_zero,
    ite_eq_right_iff.mpr (fun hm0 ↦ absurd hm0 (by omega)), mul_zero] at h0
  exact globalMirrorPantograph_pi_ne_zero_of_two_le hm ha₀ h0

/-- Non-constancy of the arc-curvature ratio `R(θ + π) / R(θ)` on `(0, π)` for `m ≥ 2` and
`a₀ ≠ 0` (`main.tex` l. 518): the ratio blows up as `θ → 0⁺`, so it is not constant on
`Set.Ioo 0 π`. -/
theorem not_exists_const_ratio_shift_pi_of_two_le {m : ℕ} (hm : 2 ≤ m) {a₀ : ℝ}
    (ha₀ : a₀ ≠ 0) :
    ¬ ∃ c : ℝ, ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      globalMirrorPantograph m a₀ (θ + π) / globalMirrorPantograph m a₀ θ = c := by
  rintro ⟨c, hc⟩
  have hnum : Tendsto (fun θ ↦ |globalMirrorPantograph m a₀ (θ + π)|) (𝓝[>] 0)
      (𝓝 |globalMirrorPantograph m a₀ π|) := by
    have hcont : Continuous (fun θ : ℝ ↦ |globalMirrorPantograph m a₀ (θ + π)|) :=
      ((continuousOn_univ.mp (analyticOnNhd_globalMirrorPantograph m a₀).continuousOn).comp
        (continuous_id.add continuous_const)).abs
    simpa only [zero_add] using
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hden_gt : Tendsto (fun θ ↦ |globalMirrorPantograph m a₀ θ|) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun θ : ℝ ↦ |globalMirrorPantograph m a₀ θ|) 0 :=
        (analyticOnNhd_globalMirrorPantograph m a₀ 0 trivial).continuousAt.abs
      have h0 : globalMirrorPantograph m a₀ 0 = 0 := by
        rw [globalMirrorPantograph_zero, ite_eq_right_iff.mpr (fun hm0 ↦ absurd hm0 (by omega))]
      simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · have hP_prop := auxPantographPowerPart_re_ge_and_monotoneOn hm one_pos
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with θ hθ
      have hθ_abs : |θ| < 2 := by rw [abs_of_pos hθ.1]; exact hθ.2
      have h1_pos : 0 < globalMirrorPantograph m 1 θ := by
        rw [globalMirrorPantograph_eq_pow_mul_sinc_of_abs_lt_two m 1 hθ_abs]
        have hsinc_pos : 0 < Real.sinc θ :=
          Real.sinc_pos (lt_trans hθ_abs (by linarith [Real.pi_gt_three]))
        have hP_pos : 0 < (auxPantographPowerPart ((m : ℤ) - 1) 1 0 (θ : ℂ)).re :=
          lt_of_lt_of_le one_pos (hP_prop.1 θ ⟨hθ.1.le, hθ.2⟩)
        exact mul_pos (pow_pos hθ.1 m) (mul_pos hsinc_pos hP_pos)
      rw [← mul_one a₀, globalMirrorPantograph_smul]
      exact abs_pos.mpr (mul_ne_zero ha₀ h1_pos.ne')
  have htop : Tendsto (fun θ ↦ |globalMirrorPantograph m a₀ (θ + π) /
      globalMirrorPantograph m a₀ θ|) (𝓝[>] 0) atTop := by
    refine (hnum.pos_mul_atTop (abs_pos.mpr (globalMirrorPantograph_pi_ne_zero_of_two_le hm ha₀))
      (tendsto_inv_nhdsGT_zero.comp hden_gt)).congr fun θ ↦ ?_
    simp only [Function.comp_apply]
    rw [← abs_inv, ← abs_mul, ← div_eq_mul_inv]
  have hconst : Tendsto (fun θ ↦ |globalMirrorPantograph m a₀ (θ + π) /
      globalMirrorPantograph m a₀ θ|) (𝓝[>] 0) (𝓝 |c|) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    rw [hc θ hθ]
  exact not_tendsto_atTop_of_tendsto_nhds hconst htop

end NonVerticality

end Papers.arxiv_2206_09510

