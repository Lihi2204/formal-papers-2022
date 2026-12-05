module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weili Meng, Chao Zhang, "Asymptotic mean
   value properties for the elliptic and parabolic double phase equations", arXiv:2211.16003,
   https://arxiv.org/abs/2211.16003, DOI: https://doi.org/10.1007/s00030-023-00884-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16003.ParabolicAsymptotics
public import Papers.arxiv_2211_16003.ParabolicReduction
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Viscosity Characterization of the Normalized Parabolic Double Phase Equation

Establishes the viscosity equivalence between the normalized parabolic double phase equation
$u_t = |\nabla u|^{2-p}\mathrm{div}(|\nabla u|^{p-2}\nabla u + a(x,t)|\nabla u|^{q-2}\nabla u)$
and its two-lag asymptotic mean value property on $\Omega_T = \Omega \times (0, T)$, together with
the specialization to the normalized parabolic $p$-Laplace equation ($a \equiv 0$) and explicit
planar non-vacuity witnesses, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_16003.exists_parabolicLagCondition`: existence of positive lag denominators
  $(A, B)$ satisfying the parabolic viscosity lag identity.
* `Papers.arxiv_2211_16003.isReducedParabolicDoublePhaseViscositySolution_iff_amvp`: equivalence
  between reduced viscosity solutions and the parabolic asymptotic mean value property for all
  $1 < p \le q$ and nonnegative $a$.
* `Papers.arxiv_2211_16003.isParabolicDoublePhaseViscositySolution_iff_amvp_of_pq_or_zero` and
  `isParabolicDoublePhaseViscositySolution_iff_amvp`: full viscosity equivalence for the normalized
  parabolic double phase equation when $1 < p < q$ (or $1 < p \le q$ with $a = 0$ on $\Omega_T$).
* `Papers.arxiv_2211_16003.isRepairedParabolicDoublePhaseViscositySolution_iff_amvp`:
  full-domain viscosity equivalence for all $1 < p \le q$ and $a \ge 0$ when the $(1 + a(x, t))$
  multiplier is included in the $\nabla_x \phi(x, t) = 0$ branch at $p = q$.
* `Papers.arxiv_2211_16003.normalizedParabolicPLaplaceRHS`,
  `IsNormalizedParabolicPLaplaceViscositySolution`, `normalizedParabolicPLaplaceAMVPRHS`,
  `SatisfiesNormalizedParabolicPLaplaceAMVP`,
  `isNormalizedParabolicPLaplaceViscositySolution_iff_amvp`: definitions and viscosity mean value
  characterization for the normalized parabolic $p$-Laplace equation ($1 < p < \infty$).
* `Papers.arxiv_2211_16003.nonvacuity_parabolic_planar_witnesses`: joint non-vacuity witnesses on
  $B_1(0) \times (0, 2) \subset \mathbb{R}^2 \times \mathbb{R}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.16003`), Sections 1 and 4:
*  (Theorem 1.4, proof in Section 4):
  `exists_parabolicLagCondition`, `isReducedParabolicDoublePhaseViscositySolution_iff_amvp`,
  `isParabolicDoublePhaseViscositySolution_iff_amvp_of_pq_or_zero`,
  `isParabolicDoublePhaseViscositySolution_iff_amvp`, and
  `isRepairedParabolicDoublePhaseViscositySolution_iff_amvp`.
*  (`main.tex:671-680`): `normalizedParabolicPLaplaceRHS`,
  `IsNormalizedParabolicPLaplaceViscositySolution`, `normalizedParabolicPLaplaceAMVPRHS`,
  `SatisfiesNormalizedParabolicPLaplaceAMVP`,
  `isNormalizedParabolicPLaplaceViscositySolution_iff_amvp`. (The subsequent informal remark on
  $p = \infty$ cites the normalized $\infty$-Laplacian result of Manfredi–Parviainen–Rossi.)

## Formalization notes

See `Papers/arxiv_2211_16003/README.md` and `Papers/arxiv_2211_16003/ParabolicCounterexamples.lean`:
* Definition 4.1, Lemma 4.2, and Theorem 1.4 fail at $p = q$ when $a(x, t) > 0$ because the
  $\nabla_x \phi = 0$ branch
  omits $(1 + a(x, t))$. Above, `isReducedParabolicDoublePhaseViscositySolution_iff_amvp` and
  `isRepairedParabolicDoublePhaseViscositySolution_iff_amvp` hold for all $1 < p \le q$ and
  $a \ge 0$, while `isParabolicDoublePhaseViscositySolution_iff_amvp_of_pq_or_zero` and
  `isParabolicDoublePhaseViscositySolution_iff_amvp` impose the sharp hypothesis
  $p < q \lor a = 0$ for the literal Definition 4.1.
* At `main.tex:544`, the prose description of the parabolic asymptotic mean value formula omits
  the $D^2_x \phi = 0$ condition when $\nabla_x \phi = 0$, whereas the proof (`main.tex:645`) and
  the definitions above restrict stationary test functions to $\nabla_x \phi = 0 \land D^2_x \phi =
  0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_16003

open Asymptotics Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient Laplacian

/-! ### Asymptotic Helpers and Viscosity Lag Condition -/

section ParabolicAsymptoticHelpers

private lemma isLittleO_mul_self_of_isLittleO_sq {f : ℝ → ℝ}
    (hf : f =o[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ 2) :
    (fun ε ↦ ε * f ε) =o[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ 2 := by
  have hid : (fun ε : ℝ ↦ ε) =O[𝓝[>] (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [Real.norm_of_nonneg (le_of_lt hε.1), Real.norm_of_nonneg zero_le_one, one_mul]
    exact le_of_lt hε.2
  simpa using hid.mul_isLittleO hf

private lemma iff_exists_isLittleO_le_zero {A C : ℝ} (hC : 0 < C) {F : ℝ → ℝ}
    (hF : (fun ε ↦ F ε + (ε ^ 2 / C) * A) =o[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ 2) :
    0 ≤ A ↔
      ∃ g : ℝ → ℝ, g =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε + g ε ≤ 0 := by
  constructor
  · intro hA
    refine ⟨fun ε ↦ -(F ε + (ε ^ 2 / C) * A), hF.neg_left, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hnonneg : 0 ≤ (ε ^ 2 / C) * A := by positivity
    linarith
  · rintro ⟨g, hg, hle⟩
    have htend :
        Tendsto (fun ε ↦ (F ε + (ε ^ 2 / C) * A + g ε) / ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (hF.add hg).tendsto_div_nhds_zero
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (F ε + (ε ^ 2 / C) * A + g ε) / ε ^ 2 ≤ A / C := by
      filter_upwards [hle, self_mem_nhdsWithin] with ε hε_le hε_pos
      have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
      have hnum : F ε + (ε ^ 2 / C) * A + g ε ≤ ε ^ 2 * (A / C) := by
        have h2 : (ε ^ 2 / C) * A = ε ^ 2 * (A / C) := by ring
        linarith
      exact (div_le_iff₀ hε2_pos).mpr (by simpa [mul_comm] using hnum)
    have hAC : 0 ≤ A / C := le_of_tendsto htend hev
    exact (div_nonneg_iff.mp hAC).resolve_right (fun h ↦ by linarith) |>.1

private lemma iff_exists_isLittleO_zero_le {A C : ℝ} (hC : 0 < C) {F : ℝ → ℝ}
    (hF : (fun ε ↦ F ε + (ε ^ 2 / C) * A) =o[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ 2) :
    A ≤ 0 ↔
      ∃ g : ℝ → ℝ, g =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ F ε + g ε := by
  have hneg : (fun ε ↦ -F ε + (ε ^ 2 / C) * (-A)) =o[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ 2 := by
    convert hF.neg_left using 1
    ext ε; ring
  rw [show (A ≤ 0) ↔ 0 ≤ -A by constructor <;> intro h <;> linarith,
    iff_exists_isLittleO_le_zero hC hneg]
  refine ⟨fun ⟨g, hg, hle⟩ ↦ ⟨-g, hg.neg_left, ?_⟩, fun ⟨g, hg, hge⟩ ↦ ⟨-g, hg.neg_left, ?_⟩⟩
  · filter_upwards [hle] with ε hε; simp only [Pi.neg_apply] at hε ⊢; linarith
  · filter_upwards [hge] with ε hε; simp only [Pi.neg_apply] at hε ⊢; linarith

/-- Existence of positive time-lag denominators $A, B > 0$ satisfying `ParabolicLagCondition`
for any $1 < p \le q$, $a_{\mathrm{val}} \ge 0$, and spatial gradient vector $g$. -/
theorem exists_parabolicLagCondition {N : ℕ} {p q a_val : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (ha : 0 ≤ a_val) (g : EuclideanSpace ℝ (Fin N)) :
    ∃ A B : ℝ, ParabolicLagCondition p q a_val g A B := by
  have hNp : (0 : ℝ) < (N : ℝ) + p := by positivity
  have hNq : (0 : ℝ) < (N : ℝ) + q := by linarith
  have hc2_nonneg : 0 ≤ a_val * ((N : ℝ) + q) * ‖g‖ ^ (q - p) :=
    mul_nonneg (mul_nonneg ha hNq.le) (Real.rpow_nonneg (norm_nonneg g) (q - p))
  simp_rw [parabolicLagCondition_def]
  by_cases hc2 : a_val * ((N : ℝ) + q) * ‖g‖ ^ (q - p) = 0
  · refine ⟨(N : ℝ) + p, 1, hNp, zero_lt_one, ?_⟩
    rw [hc2, zero_div, add_zero, div_self hNp.ne']
  · have hc2_pos : 0 < a_val * ((N : ℝ) + q) * ‖g‖ ^ (q - p) :=
      lt_of_le_of_ne hc2_nonneg (Ne.symm hc2)
    refine ⟨2 * ((N : ℝ) + p), 2 * (a_val * ((N : ℝ) + q) * ‖g‖ ^ (q - p)),
      mul_pos zero_lt_two hNp, mul_pos zero_lt_two hc2_pos, ?_⟩
    have ha_ne : a_val ≠ 0 := fun h ↦ hc2 (by simp [h])
    have hr_ne : ‖g‖ ^ (q - p) ≠ 0 := fun h ↦ hc2 (by simp [h])
    field_simp [hNp.ne', hNq.ne', ha_ne, hr_ne]
    ring

private lemma isLittleO_parabolicAMVPRHS_add_rhs {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) {a_val : ℝ} (ha : 0 ≤ a_val) {da : EuclideanSpace ℝ (Fin N)}
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)} {t A B : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (x, t)) (hgrad : spaceGrad φ x t ≠ 0)
    (hlag : ParabolicLagCondition p q a_val (spaceGrad φ x t) A B) :
    (fun ε ↦ parabolicAMVPRHS p q a_val da φ x t A B ε +
      (ε ^ 2 / (2 * ((N : ℝ) + p) * (1 + doublePhaseWeight p q a_val (spaceGrad φ x t)))) *
        (timeDeriv φ x t - parabolicDoublePhaseRHS p q a_val da φ x t)) =o[𝓝[>] (0 : ℝ)]
      fun ε ↦ ε ^ 2 := by
  rw [parabolicLagCondition_def] at hlag
  obtain ⟨hA, hB, hlag_eq⟩ := hlag
  set M : ℝ := doublePhaseWeight p q a_val (spaceGrad φ x t) with hM_def
  have hNp_ne : (N : ℝ) + p ≠ 0 := by positivity
  have hNq_ne : (N : ℝ) + q ≠ 0 := by linarith [(show (0 : ℝ) < (N : ℝ) + p by positivity)]
  have hNp2_ne : (N : ℝ) + 2 ≠ 0 := by positivity
  have h1M_ne : 1 + M ≠ 0 := (one_add_doublePhaseWeight_pos hp hpq ha (spaceGrad φ x t)).ne'
  have hr1 := (parabolic_extremum_asymptotic hφ hA hgrad).const_mul_left (alphaParam N p / (1 + M))
  have hr2 :=
    (parabolic_ballTimeAverage_asymptotic hN hφ hA).const_mul_left (betaParam N p / (1 + M))
  have hr3 :=
    (parabolic_extremum_asymptotic hφ hB hgrad).const_mul_left (M * alphaParam N q / (1 + M))
  have hr4 :=
    (parabolic_ballTimeAverage_asymptotic hN hφ hB).const_mul_left (M * betaParam N q / (1 + M))
  have hr5 := (isLittleO_mul_self_of_isLittleO_sq
    (parabolic_shiftDiff_ballAverage_asymptotic hN hφ da)).const_mul_left
    (‖spaceGrad φ x t‖ ^ (q - p) / (4 * ((N : ℝ) + p) * (1 + M)))
  refine ((((hr1.add hr2).add hr3).add hr4).add hr5).congr'
    (Filter.Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only
  have htd : timeDeriv φ x t =
      (((N : ℝ) + p) / A + a_val * ((N : ℝ) + q) * ‖spaceGrad φ x t‖ ^ (q - p) / B) *
        timeDeriv φ x t := by
    rw [hlag_eq, one_mul]
  rw [parabolicAMVPRHS_def, parabolicDoublePhaseRHS_def]
  simp_rw [← hM_def]
  nth_rw 5 [htd]
  set IA : ℝ := ⨍ s in Set.Icc (t - ε ^ 2 / A) t,
    (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)
  set JA : ℝ := ⨍ s in Set.Icc (t - ε ^ 2 / A) t, TauCeti.ballAverage volume ε (spaceSlice φ s) x
  set IB : ℝ := ⨍ s in Set.Icc (t - ε ^ 2 / B) t,
    (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)
  set JB : ℝ := ⨍ s in Set.Icc (t - ε ^ 2 / B) t, TauCeti.ballAverage volume ε (spaceSlice φ s) x
  set K : ℝ := shiftDiffBallMean (spaceSlice φ t) x ε da
  rw [real_inner_comm (spaceGrad φ x t) da]
  simp_rw [alphaParam_def, betaParam_def]
  field_simp [hNp_ne, hNq_ne, hNp2_ne, h1M_ne, hA.ne', hB.ne']
  rw [hM_def, doublePhaseWeight_def]
  field_simp [hNp_ne]
  ring

private lemma isLittleO_parabolicAMVPRHS_stationary_add_timeDeriv {N : ℕ} (hN : 1 ≤ N)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) {a_val : ℝ} (ha : 0 ≤ a_val)
    {da : EuclideanSpace ℝ (Fin N)}
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)} {t A B : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (x, t)) (hgrad : spaceGrad φ x t = 0)
    (hhess : spaceHessian φ x t = 0)
    (hlag : ParabolicLagCondition p q a_val (spaceGrad φ x t) A B) :
    (fun ε ↦ parabolicAMVPRHS p q a_val da φ x t A B ε +
      (ε ^ 2 / (2 * ((N : ℝ) + p) * (1 + doublePhaseWeight p q a_val (spaceGrad φ x t)))) *
        timeDeriv φ x t) =o[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ 2 := by
  rw [parabolicLagCondition_def] at hlag
  obtain ⟨hA, hB, hlag_eq⟩ := hlag
  set M : ℝ := doublePhaseWeight p q a_val (spaceGrad φ x t) with hM_def
  have hNp_ne : (N : ℝ) + p ≠ 0 := by positivity
  have hNq_ne : (N : ℝ) + q ≠ 0 := by linarith [(show (0 : ℝ) < (N : ℝ) + p by positivity)]
  have hNp2_ne : (N : ℝ) + 2 ≠ 0 := by positivity
  have h1M_ne : 1 + M ≠ 0 := (one_add_doublePhaseWeight_pos hp hpq ha (spaceGrad φ x t)).ne'
  have hlap0 : spaceLaplacian φ x t = 0 := spaceLaplacian_eq_zero_of_spaceHessian_eq_zero hhess
  have hr1 := (parabolic_extremum_stationary_asymptotic hφ hA hhess).const_mul_left
    (alphaParam N p / (1 + M))
  have hr2 :=
    (parabolic_ballTimeAverage_asymptotic hN hφ hA).const_mul_left (betaParam N p / (1 + M))
  have hr3 := (parabolic_extremum_stationary_asymptotic hφ hB hhess).const_mul_left
    (M * alphaParam N q / (1 + M))
  have hr4 :=
    (parabolic_ballTimeAverage_asymptotic hN hφ hB).const_mul_left (M * betaParam N q / (1 + M))
  have hr5 := (isLittleO_mul_self_of_isLittleO_sq
    (parabolic_shiftDiff_ballAverage_asymptotic hN hφ da)).const_mul_left
    (‖spaceGrad φ x t‖ ^ (q - p) / (4 * ((N : ℝ) + p) * (1 + M)))
  refine ((((hr1.add hr2).add hr3).add hr4).add hr5).congr'
    (Filter.Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hinner0 : ⟪spaceGrad φ x t, da⟫_ℝ = 0 := by rw [hgrad, inner_zero_left]
  have htd : timeDeriv φ x t =
      (((N : ℝ) + p) / A + a_val * ((N : ℝ) + q) * ‖spaceGrad φ x t‖ ^ (q - p) / B) *
        timeDeriv φ x t := by
    rw [hlag_eq, one_mul]
  rw [hlap0, hinner0, parabolicAMVPRHS_def]
  simp_rw [← hM_def]
  nth_rw 5 [htd]
  set IA : ℝ := ⨍ s in Set.Icc (t - ε ^ 2 / A) t,
    (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)
  set JA : ℝ := ⨍ s in Set.Icc (t - ε ^ 2 / A) t, TauCeti.ballAverage volume ε (spaceSlice φ s) x
  set IB : ℝ := ⨍ s in Set.Icc (t - ε ^ 2 / B) t,
    (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)
  set JB : ℝ := ⨍ s in Set.Icc (t - ε ^ 2 / B) t, TauCeti.ballAverage volume ε (spaceSlice φ s) x
  set K : ℝ := shiftDiffBallMean (spaceSlice φ t) x ε da
  simp_rw [alphaParam_def, betaParam_def]
  field_simp [hNp_ne, hNq_ne, hNp2_ne, h1M_ne, hA.ne', hB.ne']
  rw [hM_def, doublePhaseWeight_def]
  field_simp [hNp_ne]
  ring

end ParabolicAsymptoticHelpers

/-! ### Normalized Parabolic Double Phase Characterization -/

section ParabolicDoublePhaseMain

/-- For $N \ge 1$, $1 < p \le q$, nonnegative coefficient $a$, and continuous $u$ on an open
space-time cylinder $\Omega_T = \Omega \times (0, T)$, $u$ is a reduced viscosity solution of the
normalized parabolic double phase equation if and only if $u$ satisfies the parabolic double-phase
asymptotic mean value formula in the viscosity sense. -/
theorem isReducedParabolicDoublePhaseViscositySolution_iff_amvp {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {T p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (ha_nonneg : ∀ z ∈ spaceTimeCylinder Ω T, 0 ≤ a z)
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : ContinuousOn u (spaceTimeCylinder Ω T)) :
    IsReducedParabolicDoublePhaseViscositySolution Ω T p q a u ↔
      SatisfiesParabolicAMVP Ω T p q a u := by
  have hU_open : IsOpen (spaceTimeCylinder Ω T) := by
    rw [spaceTimeCylinder_def]; exact hΩ.prod isOpen_Ioo
  rw [isReducedParabolicDoublePhaseViscositySolution_def, satisfiesParabolicAMVP_def]
  refine ⟨fun ⟨_, hsup, hsub⟩ ↦ ⟨?_, ?_⟩, fun ⟨hsup, hsub⟩ ↦ ⟨hu, ?_, ?_⟩⟩
  · intro x t hxt φ hφ htouch hcase A B hlag
    have hφ_at : ContDiffAt ℝ 2 φ (x, t) := hφ.contDiffAt (hU_open.mem_nhds hxt)
    have hC : 0 < 2 * ((N : ℝ) + p) * (1 + doublePhaseWeight p q (a (x, t)) (spaceGrad φ x t)) :=
      mul_pos (mul_pos zero_lt_two (by positivity))
        (one_add_doublePhaseWeight_pos hp hpq (ha_nonneg (x, t) hxt) (spaceGrad φ x t))
    rcases hcase with hgrad | ⟨hgrad0, hhess0⟩
    · have hF := isLittleO_parabolicAMVPRHS_add_rhs hN hp hpq (ha_nonneg (x, t) hxt)
        (da := spaceGrad a x t) hφ_at hgrad hlag
      have hge : 0 ≤ timeDeriv φ x t -
          parabolicDoublePhaseRHS p q (a (x, t)) (spaceGrad a x t) φ x t :=
        sub_nonneg.mpr ((hsup x t hxt φ hφ htouch).1 hgrad)
      exact (iff_exists_isLittleO_le_zero hC hF).mp hge
    · have hF := isLittleO_parabolicAMVPRHS_stationary_add_timeDeriv hN hp hpq
        (ha_nonneg (x, t) hxt) (da := spaceGrad a x t) hφ_at hgrad0 hhess0 hlag
      have hge : 0 ≤ timeDeriv φ x t := (hsup x t hxt φ hφ htouch).2 hgrad0 hhess0
      exact (iff_exists_isLittleO_le_zero hC hF).mp hge
  · intro x t hxt φ hφ htouch hcase A B hlag
    have hφ_at : ContDiffAt ℝ 2 φ (x, t) := hφ.contDiffAt (hU_open.mem_nhds hxt)
    have hC : 0 < 2 * ((N : ℝ) + p) * (1 + doublePhaseWeight p q (a (x, t)) (spaceGrad φ x t)) :=
      mul_pos (mul_pos zero_lt_two (by positivity))
        (one_add_doublePhaseWeight_pos hp hpq (ha_nonneg (x, t) hxt) (spaceGrad φ x t))
    rcases hcase with hgrad | ⟨hgrad0, hhess0⟩
    · have hF := isLittleO_parabolicAMVPRHS_add_rhs hN hp hpq (ha_nonneg (x, t) hxt)
        (da := spaceGrad a x t) hφ_at hgrad hlag
      have hle : timeDeriv φ x t -
          parabolicDoublePhaseRHS p q (a (x, t)) (spaceGrad a x t) φ x t ≤ 0 :=
        sub_nonpos.mpr ((hsub x t hxt φ hφ htouch).1 hgrad)
      exact (iff_exists_isLittleO_zero_le hC hF).mp hle
    · have hF := isLittleO_parabolicAMVPRHS_stationary_add_timeDeriv hN hp hpq
        (ha_nonneg (x, t) hxt) (da := spaceGrad a x t) hφ_at hgrad0 hhess0 hlag
      have hle : timeDeriv φ x t ≤ 0 := (hsub x t hxt φ hφ htouch).2 hgrad0 hhess0
      exact (iff_exists_isLittleO_zero_le hC hF).mp hle
  · intro x t hxt φ hφ htouch
    have hφ_at : ContDiffAt ℝ 2 φ (x, t) := hφ.contDiffAt (hU_open.mem_nhds hxt)
    have hC : 0 < 2 * ((N : ℝ) + p) * (1 + doublePhaseWeight p q (a (x, t)) (spaceGrad φ x t)) :=
      mul_pos (mul_pos zero_lt_two (by positivity))
        (one_add_doublePhaseWeight_pos hp hpq (ha_nonneg (x, t) hxt) (spaceGrad φ x t))
    obtain ⟨A, B, hlag⟩ :=
      exists_parabolicLagCondition hp hpq (ha_nonneg (x, t) hxt) (spaceGrad φ x t)
    refine ⟨fun hgrad ↦ ?_, fun hgrad0 hhess0 ↦ ?_⟩
    · have hF := isLittleO_parabolicAMVPRHS_add_rhs hN hp hpq (ha_nonneg (x, t) hxt)
        (da := spaceGrad a x t) hφ_at hgrad hlag
      exact sub_nonneg.mp ((iff_exists_isLittleO_le_zero hC hF).mpr
        (hsup x t hxt φ hφ htouch (Or.inl hgrad) A B hlag))
    · have hF := isLittleO_parabolicAMVPRHS_stationary_add_timeDeriv hN hp hpq
        (ha_nonneg (x, t) hxt) (da := spaceGrad a x t) hφ_at hgrad0 hhess0 hlag
      exact (iff_exists_isLittleO_le_zero hC hF).mpr
        (hsup x t hxt φ hφ htouch (Or.inr ⟨hgrad0, hhess0⟩) A B hlag)
  · intro x t hxt φ hφ htouch
    have hφ_at : ContDiffAt ℝ 2 φ (x, t) := hφ.contDiffAt (hU_open.mem_nhds hxt)
    have hC : 0 < 2 * ((N : ℝ) + p) * (1 + doublePhaseWeight p q (a (x, t)) (spaceGrad φ x t)) :=
      mul_pos (mul_pos zero_lt_two (by positivity))
        (one_add_doublePhaseWeight_pos hp hpq (ha_nonneg (x, t) hxt) (spaceGrad φ x t))
    obtain ⟨A, B, hlag⟩ :=
      exists_parabolicLagCondition hp hpq (ha_nonneg (x, t) hxt) (spaceGrad φ x t)
    refine ⟨fun hgrad ↦ ?_, fun hgrad0 hhess0 ↦ ?_⟩
    · have hF := isLittleO_parabolicAMVPRHS_add_rhs hN hp hpq (ha_nonneg (x, t) hxt)
        (da := spaceGrad a x t) hφ_at hgrad hlag
      exact sub_nonpos.mp ((iff_exists_isLittleO_zero_le hC hF).mpr
        (hsub x t hxt φ hφ htouch (Or.inl hgrad) A B hlag))
    · have hF := isLittleO_parabolicAMVPRHS_stationary_add_timeDeriv hN hp hpq
        (ha_nonneg (x, t) hxt) (da := spaceGrad a x t) hφ_at hgrad0 hhess0 hlag
      exact (iff_exists_isLittleO_zero_le hC hF).mpr
        (hsub x t hxt φ hφ htouch (Or.inr ⟨hgrad0, hhess0⟩) A B hlag)

/-- Sharp viscosity characterization of the normalized parabolic double phase equation on an open
space-time cylinder $\Omega_T = \Omega \times (0, T)$ for $N \ge 1$ and $1 < p \le q$ whenever
either $p < q$ or $a = 0$ on $\Omega_T$, assuming $0 \le a$ and continuity of $a$ and $\nabla_x a$
on $\Omega_T$. -/
theorem isParabolicDoublePhaseViscositySolution_iff_amvp_of_pq_or_zero {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {T p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (ha_nonneg : ∀ z ∈ spaceTimeCylinder Ω T, 0 ≤ a z)
    (ha_cont : ContinuousOn a (spaceTimeCylinder Ω T))
    (ha_grad_cont : ContinuousOn (fun z ↦ spaceGrad a z.1 z.2) (spaceTimeCylinder Ω T))
    (hdeg : p < q ∨ ∀ z ∈ spaceTimeCylinder Ω T, a z = 0)
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : ContinuousOn u (spaceTimeCylinder Ω T)) :
    IsParabolicDoublePhaseViscositySolution Ω T p q a u ↔
      SatisfiesParabolicAMVP Ω T p q a u :=
  (isParabolicDoublePhaseViscositySolution_iff_reduced_of_pq_or_zero
    hΩ hp hpq ha_cont ha_grad_cont hdeg u).trans
    (isReducedParabolicDoublePhaseViscositySolution_iff_amvp hN hΩ hp hpq ha_nonneg hu)

/-- Viscosity characterization of the normalized parabolic double phase equation on an open
space-time cylinder $\Omega_T = \Omega \times (0, T)$ for $N \ge 1$ and $1 < p < q$, assuming
$0 \le a$, continuity of $a$ and $\nabla_x a$ on $\Omega_T$, and $u \in C(\Omega_T)$. -/
theorem isParabolicDoublePhaseViscositySolution_iff_amvp {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {T p q : ℝ} (hp : 1 < p) (hpq : p < q)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (ha_nonneg : ∀ z ∈ spaceTimeCylinder Ω T, 0 ≤ a z)
    (ha_cont : ContinuousOn a (spaceTimeCylinder Ω T))
    (ha_grad_cont : ContinuousOn (fun z ↦ spaceGrad a z.1 z.2) (spaceTimeCylinder Ω T))
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : ContinuousOn u (spaceTimeCylinder Ω T)) :
    IsParabolicDoublePhaseViscositySolution Ω T p q a u ↔
      SatisfiesParabolicAMVP Ω T p q a u :=
  isParabolicDoublePhaseViscositySolution_iff_amvp_of_pq_or_zero
    hN hΩ hp hpq.le ha_nonneg ha_cont ha_grad_cont (Or.inl hpq) hu

/-- Full-domain viscosity characterization of the normalized parabolic double phase equation on an
open space-time cylinder $\Omega_T = \Omega \times (0, T)$ for $N \ge 1$ and all $1 < p \le q$,
assuming $0 \le a$, continuity of $a$ and $\nabla_x a$ on $\Omega_T$, and $u \in C(\Omega_T)$,
under the equal-exponent $(1 + a(x, t))$-repaired Definition 4.1. -/
theorem isRepairedParabolicDoublePhaseViscositySolution_iff_amvp {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {T p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (ha_nonneg : ∀ z ∈ spaceTimeCylinder Ω T, 0 ≤ a z)
    (ha_cont : ContinuousOn a (spaceTimeCylinder Ω T))
    (ha_grad_cont : ContinuousOn (fun z ↦ spaceGrad a z.1 z.2) (spaceTimeCylinder Ω T))
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : ContinuousOn u (spaceTimeCylinder Ω T)) :
    IsRepairedParabolicDoublePhaseViscositySolution Ω T p q a u ↔
      SatisfiesParabolicAMVP Ω T p q a u :=
  (isRepairedParabolicDoublePhaseViscositySolution_iff_reduced
    hΩ hp hpq ha_nonneg ha_cont ha_grad_cont u).trans
    (isReducedParabolicDoublePhaseViscositySolution_iff_amvp hN hΩ hp hpq ha_nonneg hu)

end ParabolicDoublePhaseMain

/-! ### Normalized Parabolic $p$-Laplace Equation -/

section NormalizedParabolicPLaplaceCorollary

variable {N : ℕ}

/-- Spatial differential operator $(p - 2)\Delta_{\infty, x} \phi(x, t) + \Delta_x \phi(x, t)$
for the normalized parabolic $p$-Laplace equation when $\nabla_x \phi(x, t) \neq 0$. -/
def normalizedParabolicPLaplaceRHS (p : ℝ) (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  (p - 2) * spaceNormalizedInfLaplacian φ x t + spaceLaplacian φ x t

theorem normalizedParabolicPLaplaceRHS_def (p : ℝ) (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    normalizedParabolicPLaplaceRHS p φ x t =
      (p - 2) * spaceNormalizedInfLaplacian φ x t + spaceLaplacian φ x t := by
  rw [normalizedParabolicPLaplaceRHS]

/-- Viscosity solution to the normalized parabolic $p$-Laplace equation
$u_t = |\nabla u|^{2-p}\mathrm{div}(|\nabla u|^{p-2}\nabla u)$ in $\Omega_T$. -/
def IsNormalizedParabolicPLaplaceViscositySolution
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (T p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  (ContinuousOn u (spaceTimeCylinder Ω T) ∧
    ∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
      ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
        TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) u φ (x, t) →
        if spaceGrad φ x t ≠ 0 then
          normalizedParabolicPLaplaceRHS p φ x t ≤ timeDeriv φ x t
        else
          TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ x t) + spaceLaplacian φ x t ≤
            timeDeriv φ x t) ∧
  (ContinuousOn u (spaceTimeCylinder Ω T) ∧
    ∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
      ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
        TauCeti.PDE.StrictTouchesFromAboveOn (spaceTimeCylinder Ω T) u φ (x, t) →
        if spaceGrad φ x t ≠ 0 then
          timeDeriv φ x t ≤ normalizedParabolicPLaplaceRHS p φ x t
        else
          timeDeriv φ x t ≤
            TauCeti.PDE.symmMaxEigenvalue ((p - 2) • spaceHessian φ x t) + spaceLaplacian φ x t)

theorem isNormalizedParabolicPLaplaceViscositySolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (T p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    IsNormalizedParabolicPLaplaceViscositySolution Ω T p u =
      ((ContinuousOn u (spaceTimeCylinder Ω T) ∧
        ∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
          ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
            ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
            TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) u φ (x, t) →
            if spaceGrad φ x t ≠ 0 then
              normalizedParabolicPLaplaceRHS p φ x t ≤ timeDeriv φ x t
            else
              TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ x t) +
                  spaceLaplacian φ x t ≤
                timeDeriv φ x t) ∧
      (ContinuousOn u (spaceTimeCylinder Ω T) ∧
        ∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
          ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
            ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
            TauCeti.PDE.StrictTouchesFromAboveOn (spaceTimeCylinder Ω T) u φ (x, t) →
            if spaceGrad φ x t ≠ 0 then
              timeDeriv φ x t ≤ normalizedParabolicPLaplaceRHS p φ x t
            else
              timeDeriv φ x t ≤
                TauCeti.PDE.symmMaxEigenvalue ((p - 2) • spaceHessian φ x t) +
                  spaceLaplacian φ x t)) := by
  rw [IsNormalizedParabolicPLaplaceViscositySolution]

/-- Right-hand side of the normalized parabolic $p$-Laplace asymptotic mean value expansion at
scale $\varepsilon$ with time lag $\varepsilon^2 / (N + p)$. -/
def normalizedParabolicPLaplaceAMVPRHS (p : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t ε : ℝ) : ℝ :=
  -φ (x, t) +
    (alphaParam N p / 2) *
      (⨍ s in Set.Icc (t - ε ^ 2 / ((N : ℝ) + p)) t,
        (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)) +
    betaParam N p *
      ⨍ s in Set.Icc (t - ε ^ 2 / ((N : ℝ) + p)) t,
        TauCeti.ballAverage volume ε (spaceSlice φ s) x

theorem normalizedParabolicPLaplaceAMVPRHS_def (p : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t ε : ℝ) :
    normalizedParabolicPLaplaceAMVPRHS p φ x t ε =
      -φ (x, t) +
        (alphaParam N p / 2) *
          (⨍ s in Set.Icc (t - ε ^ 2 / ((N : ℝ) + p)) t,
            (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)) +
        betaParam N p *
          ⨍ s in Set.Icc (t - ε ^ 2 / ((N : ℝ) + p)) t,
            TauCeti.ballAverage volume ε (spaceSlice φ s) x := by
  rw [normalizedParabolicPLaplaceAMVPRHS]

/-- Viscosity sense satisfaction of the normalized parabolic $p$-Laplace asymptotic mean value
formula in $\Omega_T$. -/
def SatisfiesNormalizedParabolicPLaplaceAMVP
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (T p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  (∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
    ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
      TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) u φ (x, t) →
      (spaceGrad φ x t ≠ 0 ∨ (spaceGrad φ x t = 0 ∧ spaceHessian φ x t = 0)) →
      ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
        ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
          normalizedParabolicPLaplaceAMVPRHS p φ x t ε + g ε ≤ 0) ∧
  (∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
    ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
      TauCeti.PDE.StrictTouchesFromAboveOn (spaceTimeCylinder Ω T) u φ (x, t) →
      (spaceGrad φ x t ≠ 0 ∨ (spaceGrad φ x t = 0 ∧ spaceHessian φ x t = 0)) →
      ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
        ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
          0 ≤ normalizedParabolicPLaplaceAMVPRHS p φ x t ε + g ε)

theorem satisfiesNormalizedParabolicPLaplaceAMVP_def
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (T p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    SatisfiesNormalizedParabolicPLaplaceAMVP Ω T p u =
      ((∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
        ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
          ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
          TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) u φ (x, t) →
          (spaceGrad φ x t ≠ 0 ∨ (spaceGrad φ x t = 0 ∧ spaceHessian φ x t = 0)) →
          ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
            ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
              normalizedParabolicPLaplaceAMVPRHS p φ x t ε + g ε ≤ 0) ∧
      (∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
        ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
          ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
          TauCeti.PDE.StrictTouchesFromAboveOn (spaceTimeCylinder Ω T) u φ (x, t) →
          (spaceGrad φ x t ≠ 0 ∨ (spaceGrad φ x t = 0 ∧ spaceHessian φ x t = 0)) →
          ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
            ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
              0 ≤ normalizedParabolicPLaplaceAMVPRHS p φ x t ε + g ε)) := by
  rw [SatisfiesNormalizedParabolicPLaplaceAMVP]

private lemma spaceGrad_zero_const (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    spaceGrad (fun _ : EuclideanSpace ℝ (Fin N) × ℝ ↦ (0 : ℝ)) x t = 0 := by
  rw [spaceGrad_def, spaceSlice_eq]; simp [gradient]

private lemma normalizedParabolicPLaplaceRHS_eq_doublePhase_zero (p : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    normalizedParabolicPLaplaceRHS p φ x t =
      parabolicDoublePhaseRHS p p ((fun _ : EuclideanSpace ℝ (Fin N) × ℝ ↦ (0 : ℝ)) (x, t))
        (spaceGrad (fun _ : EuclideanSpace ℝ (Fin N) × ℝ ↦ (0 : ℝ)) x t) φ x t := by
  rw [normalizedParabolicPLaplaceRHS_def, parabolicDoublePhaseRHS_def, spaceGrad_zero_const]
  simp

private lemma normalizedParabolicPLaplaceAMVPRHS_eq_doublePhase_zero {p : ℝ}
    (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) (t B ε : ℝ) :
    normalizedParabolicPLaplaceAMVPRHS p φ x t ε =
      parabolicAMVPRHS p p ((fun _ : EuclideanSpace ℝ (Fin N) × ℝ ↦ (0 : ℝ)) (x, t))
        (spaceGrad (fun _ : EuclideanSpace ℝ (Fin N) × ℝ ↦ (0 : ℝ)) x t)
        φ x t ((N : ℝ) + p) B ε := by
  have hshift0 : shiftDiffBallMean (spaceSlice φ t) x ε 0 = 0 := by
    rw [shiftDiffBallMean_def]; simp
  rw [normalizedParabolicPLaplaceAMVPRHS_def, parabolicAMVPRHS_def, doublePhaseWeight_def,
    spaceGrad_zero_const, hshift0]
  simp only [zero_mul, add_zero, div_one, one_mul, mul_zero]
  ring

private lemma parabolicLagCondition_zero_iff {p : ℝ} (hp : 1 < p)
    (g : EuclideanSpace ℝ (Fin N)) (A B : ℝ) :
    ParabolicLagCondition p p 0 g A B ↔ A = (N : ℝ) + p ∧ 0 < B := by
  rw [parabolicLagCondition_def]
  have hNp : (0 : ℝ) < (N : ℝ) + p := by positivity
  simp only [zero_mul, zero_div, add_zero]
  constructor
  · rintro ⟨hA, hB, hdiv⟩
    refine ⟨?_, hB⟩
    have hmul := congrArg (fun r ↦ r * A) hdiv
    rw [div_mul_cancel₀ _ hA.ne', one_mul] at hmul
    exact hmul.symm
  · rintro ⟨rfl, hB⟩
    exact ⟨hNp, hB, div_self hNp.ne'⟩

/-- Viscosity equivalence between the normalized parabolic $p$-Laplace equation ($a \equiv 0$,
$1 < p < \infty$) and the parabolic $p$-Laplace asymptotic mean value formula on an open
space-time cylinder $\Omega_T$ ($N \ge 1$). -/
theorem isNormalizedParabolicPLaplaceViscositySolution_iff_amvp {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {T p : ℝ} (hp : 1 < p)
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : ContinuousOn u (spaceTimeCylinder Ω T)) :
    IsNormalizedParabolicPLaplaceViscositySolution Ω T p u ↔
      SatisfiesNormalizedParabolicPLaplaceAMVP Ω T p u := by
  have hgrad0 : (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      spaceGrad (fun _ : EuclideanSpace ℝ (Fin N) × ℝ ↦ (0 : ℝ)) z.1 z.2) = fun _ ↦ 0 :=
    funext fun z ↦ spaceGrad_zero_const z.1 z.2
  have hmain := isParabolicDoublePhaseViscositySolution_iff_amvp_of_pq_or_zero
    hN hΩ hp le_rfl (fun _ _ ↦ le_rfl) continuousOn_const
    (by rw [hgrad0]; exact continuousOn_const) (Or.inr fun _ _ ↦ rfl) hu
  have hvisc : IsNormalizedParabolicPLaplaceViscositySolution Ω T p u ↔
      IsParabolicDoublePhaseViscositySolution Ω T p p (fun _ ↦ 0) u := by
    simp only [isNormalizedParabolicPLaplaceViscositySolution_def,
      isParabolicDoublePhaseViscositySolution_def,
      isParabolicDoublePhaseViscositySupersolution_def,
      isParabolicDoublePhaseViscositySubsolution_def,
      normalizedParabolicPLaplaceRHS_eq_doublePhase_zero]
  have hamvp : SatisfiesNormalizedParabolicPLaplaceAMVP Ω T p u ↔
      SatisfiesParabolicAMVP Ω T p p (fun _ ↦ 0) u := by
    simp only [satisfiesNormalizedParabolicPLaplaceAMVP_def, satisfiesParabolicAMVP_def]
    refine and_congr ?_ ?_
    · refine forall₃_congr fun x t _ ↦ forall₄_congr fun φ _ _ _ ↦ ?_
      constructor
      · intro h A B hlag
        obtain ⟨rfl, _⟩ := (parabolicLagCondition_zero_iff hp _ A B).mp hlag
        simpa [← normalizedParabolicPLaplaceAMVPRHS_eq_doublePhase_zero φ x t B] using h
      · intro h
        have hlag : ParabolicLagCondition p p 0 (spaceGrad φ x t) ((N : ℝ) + p) 1 :=
          (parabolicLagCondition_zero_iff hp _ ((N : ℝ) + p) 1).mpr ⟨rfl, zero_lt_one⟩
        simpa [← normalizedParabolicPLaplaceAMVPRHS_eq_doublePhase_zero φ x t 1]
          using h ((N : ℝ) + p) 1 hlag
    · refine forall₃_congr fun x t _ ↦ forall₄_congr fun φ _ _ _ ↦ ?_
      constructor
      · intro h A B hlag
        obtain ⟨rfl, _⟩ := (parabolicLagCondition_zero_iff hp _ A B).mp hlag
        simpa [← normalizedParabolicPLaplaceAMVPRHS_eq_doublePhase_zero φ x t B] using h
      · intro h
        have hlag : ParabolicLagCondition p p 0 (spaceGrad φ x t) ((N : ℝ) + p) 1 :=
          (parabolicLagCondition_zero_iff hp _ ((N : ℝ) + p) 1).mpr ⟨rfl, zero_lt_one⟩
        simpa [← normalizedParabolicPLaplaceAMVPRHS_eq_doublePhase_zero φ x t 1]
          using h ((N : ℝ) + p) 1 hlag
  exact hvisc.trans (hmain.trans hamvp.symm)

end NormalizedParabolicPLaplaceCorollary

/-! ### Non-Vacuity Witnesses on a Planar Space-Time Cylinder -/

section ParabolicNonVacuity

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def parabolicWitnessOmega : Set Plane := Metric.ball (0 : Plane) 1
private def parabolicWitnessU (z : Plane × ℝ) : ℝ := z.1 0
private def parabolicWitnessA (z : Plane × ℝ) : ℝ := (1 + z.2) * (1 + z.1 1 ^ 2)

private lemma parabolicWitnessU_contDiff : ContDiff ℝ ⊤ parabolicWitnessU :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap.comp
    (ContinuousLinearMap.fst ℝ Plane ℝ)).contDiff

private lemma parabolicWitnessU_spaceGrad (x : Plane) (t : ℝ) :
    spaceGrad parabolicWitnessU x t = EuclideanSpace.single 0 1 := by
  rw [spaceGrad_def, spaceSlice_eq]
  have heq : (fun y : Plane ↦ parabolicWitnessU (y, t)) = fun y ↦ y 0 := rfl
  rw [heq]
  have hfderiv : HasFDerivAt (fun y : Plane ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap.hasFDerivAt
  apply (InnerProductSpace.toDual ℝ Plane).injective
  rw [toDual_gradient, hfderiv.fderiv]
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

private lemma parabolicWitnessU_spaceHessian (x : Plane) (t : ℝ) :
    spaceHessian parabolicWitnessU x t = 0 := by
  rw [spaceHessian_def, ← TauCeti.fderiv_gradient]
  have hg : ∇ (spaceSlice parabolicWitnessU t) =
      Function.const Plane (EuclideanSpace.single 0 (1 : ℝ)) := by
    funext y; rw [← spaceGrad_def, parabolicWitnessU_spaceGrad]; rfl
  rw [hg, fderiv_const]
  simp

private lemma parabolicWitnessA_spaceGrad (x : Plane) (t : ℝ) :
    spaceGrad parabolicWitnessA x t = ((1 + t) * (2 * x 1)) • EuclideanSpace.single 1 1 := by
  rw [spaceGrad_def, spaceSlice_eq]
  let proj1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap
  have hsq : HasFDerivAt (fun y : Plane ↦ proj1 y ^ 2)
      (((2 : ℕ) • proj1 x ^ (2 - 1)) • proj1) x :=
    proj1.hasFDerivAt.pow 2
  have hfderiv : HasFDerivAt (fun y : Plane ↦ parabolicWitnessA (y, t))
      ((1 + t) • (((2 : ℕ) • proj1 x ^ (2 - 1)) • proj1)) x :=
    (hsq.const_add (1 : ℝ)).const_mul (1 + t)
  apply (InnerProductSpace.toDual ℝ Plane).injective
  rw [toDual_gradient, hfderiv.fderiv]
  ext v
  simp [proj1, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  ring

private lemma parabolicWitnessA_inner_witnessU (x : Plane) (t : ℝ) :
    ⟪spaceGrad parabolicWitnessA x t, spaceGrad parabolicWitnessU x t⟫_ℝ = 0 := by
  rw [parabolicWitnessA_spaceGrad, parabolicWitnessU_spaceGrad, real_inner_smul_left,
    EuclideanSpace.inner_single_left]
  simp

private lemma parabolicWitnessU_touchesFromBelow_operators {x : Plane} {t : ℝ}
    (hxt : (x, t) ∈ spaceTimeCylinder parabolicWitnessOmega 2)
    {φ : Plane × ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (spaceTimeCylinder parabolicWitnessOmega 2))
    (htouch : TauCeti.PDE.StrictTouchesFromBelowOn
      (spaceTimeCylinder parabolicWitnessOmega 2) parabolicWitnessU φ (x, t)) :
    spaceGrad φ x t = EuclideanSpace.single 0 1 ∧
      spaceNormalizedInfLaplacian φ x t ≤ 0 ∧
      spaceLaplacian φ x t ≤ 0 ∧
      timeDeriv φ x t = 0 := by
  have hU_open : IsOpen (spaceTimeCylinder parabolicWitnessOmega 2) := by
    rw [spaceTimeCylinder_def]; exact Metric.isOpen_ball.prod isOpen_Ioo
  have hOm_open : IsOpen parabolicWitnessOmega := Metric.isOpen_ball
  have hxt' : x ∈ parabolicWitnessOmega ∧ t ∈ Set.Ioo 0 2 := by
    simpa [spaceTimeCylinder_def] using hxt
  have hφ_at : ContDiffAt ℝ 2 φ (x, t) := hφ.contDiffAt (hU_open.mem_nhds hxt)
  have htouch' := htouch.touchesFromBelowOn
  rw [TauCeti.PDE.touchesFromBelowOn_iff] at htouch'
  obtain ⟨_, huφ_eq, hle_ev⟩ := htouch'
  have hle_nhds : ∀ᶠ p in 𝓝 (x, t), φ p ≤ parabolicWitnessU p := by
    rwa [nhdsWithin_eq_nhds.mpr (hU_open.mem_nhds hxt)] at hle_ev
  have hspace_touch : TauCeti.PDE.TouchesFromBelowOn parabolicWitnessOmega
      (spaceSlice parabolicWitnessU t) (spaceSlice φ t) x := by
    rw [TauCeti.PDE.touchesFromBelowOn_iff]
    refine ⟨hxt'.1, ?_, ?_⟩
    · simpa [spaceSlice_def] using huφ_eq
    · rw [nhdsWithin_eq_nhds.mpr (hOm_open.mem_nhds hxt'.1)]
      simpa [spaceSlice_eq] using
        ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hle_nhds
  have hφ_slice : ContDiffAt ℝ 2 (spaceSlice φ t) x := by
    rw [spaceSlice_eq]; exact hφ_at.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hu_slice : ContDiffAt ℝ 2 (spaceSlice parabolicWitnessU t) x := by
    rw [spaceSlice_eq]
    exact (parabolicWitnessU_contDiff.of_le le_top).contDiffAt.comp x
      (contDiffAt_id.prodMk contDiffAt_const)
  have hq := TauCeti.PDE.mem_lowerSemijet_of_touchesFromBelowOn hφ_slice hspace_touch
  obtain ⟨hgrad_eq, hhess_le⟩ :=
    TauCeti.PDE.eq_gradient_and_hessianOperator_le_of_mem_lowerSemijet
      hOm_open hu_slice hq
  have hgrad_val : spaceGrad φ x t = EuclideanSpace.single 0 1 := by
    rw [spaceGrad_def, hgrad_eq, ← spaceGrad_def, parabolicWitnessU_spaceGrad]
  have hquad : ∀ v : Plane, ⟪spaceHessian φ x t v, v⟫_ℝ ≤ 0 := fun v ↦ by
    have h0 := hhess_le v
    rw [← spaceHessian_def, ← spaceHessian_def, parabolicWitnessU_spaceHessian,
      zero_apply, inner_zero_left] at h0
    exact h0
  have htime_max : IsLocalMax (timeSlice φ x) t := by
    have hts := ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hle_nhds
    filter_upwards [hts] with s hs
    simpa [timeSlice_def, parabolicWitnessU, ← huφ_eq] using hs
  have htime_diff : DifferentiableAt ℝ (timeSlice φ x) t := by
    have ht_at : ContDiffAt ℝ 2 (timeSlice φ x) t := by
      rw [timeSlice_eq]; exact hφ_at.comp t (contDiffAt_const.prodMk contDiffAt_id)
    exact ht_at.differentiableAt (by decide)
  have htd : timeDeriv φ x t = 0 := by
    rw [timeDeriv_def]; exact htime_max.hasDerivAt_eq_zero htime_diff.hasDerivAt
  refine ⟨hgrad_val, ?_, ?_, htd⟩
  · rw [spaceNormalizedInfLaplacian_def, EllipticPDE.normalizedInfinityLaplacian_def,
      TauCeti.PDE.infinityLaplacian_def, div_eq_inv_mul, ← spaceGrad_def, ← spaceHessian_def]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sq_nonneg _)) (hquad _)
  · rw [spaceLaplacian_eq_sum_stdOrthonormalBasis]
    exact Finset.sum_nonpos fun i _ ↦ hquad _

private lemma parabolicWitnessU_touchesFromAbove_operators {x : Plane} {t : ℝ}
    (hxt : (x, t) ∈ spaceTimeCylinder parabolicWitnessOmega 2)
    {φ : Plane × ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (spaceTimeCylinder parabolicWitnessOmega 2))
    (htouch : TauCeti.PDE.StrictTouchesFromAboveOn
      (spaceTimeCylinder parabolicWitnessOmega 2) parabolicWitnessU φ (x, t)) :
    spaceGrad φ x t = EuclideanSpace.single 0 1 ∧
      0 ≤ spaceNormalizedInfLaplacian φ x t ∧
      0 ≤ spaceLaplacian φ x t ∧
      timeDeriv φ x t = 0 := by
  have hneg_touch : TauCeti.PDE.StrictTouchesFromBelowOn
      (spaceTimeCylinder parabolicWitnessOmega 2) (-parabolicWitnessU) (-φ) (x, t) :=
    TauCeti.PDE.strictTouchesFromBelowOn_iff_neg.mpr (by simpa using htouch)
  have hU_open : IsOpen (spaceTimeCylinder parabolicWitnessOmega 2) := by
    rw [spaceTimeCylinder_def]; exact Metric.isOpen_ball.prod isOpen_Ioo
  have hOm_open : IsOpen parabolicWitnessOmega := Metric.isOpen_ball
  have hxt' : x ∈ parabolicWitnessOmega ∧ t ∈ Set.Ioo 0 2 := by
    simpa [spaceTimeCylinder_def] using hxt
  have hφ_at : ContDiffAt ℝ 2 φ (x, t) := hφ.contDiffAt (hU_open.mem_nhds hxt)
  have htouch' := hneg_touch.touchesFromBelowOn
  rw [TauCeti.PDE.touchesFromBelowOn_iff] at htouch'
  obtain ⟨_, huφ_eq, hle_ev⟩ := htouch'
  have hle_nhds : ∀ᶠ p in 𝓝 (x, t), (-φ) p ≤ (-parabolicWitnessU) p := by
    rwa [nhdsWithin_eq_nhds.mpr (hU_open.mem_nhds hxt)] at hle_ev
  have hspace_touch : TauCeti.PDE.TouchesFromBelowOn parabolicWitnessOmega
      (spaceSlice (-parabolicWitnessU) t) (spaceSlice (-φ) t) x := by
    rw [TauCeti.PDE.touchesFromBelowOn_iff]
    refine ⟨hxt'.1, ?_, ?_⟩
    · simpa [spaceSlice_def] using huφ_eq
    · rw [nhdsWithin_eq_nhds.mpr (hOm_open.mem_nhds hxt'.1)]
      simpa [spaceSlice_eq] using
        ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hle_nhds
  have hφ_slice : ContDiffAt ℝ 2 (spaceSlice (-φ) t) x := by
    rw [spaceSlice_eq]; exact hφ_at.neg.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hu_slice : ContDiffAt ℝ 2 (spaceSlice (-parabolicWitnessU) t) x := by
    rw [spaceSlice_eq]
    exact (parabolicWitnessU_contDiff.of_le le_top).neg.contDiffAt.comp x
      (contDiffAt_id.prodMk contDiffAt_const)
  have hq := TauCeti.PDE.mem_lowerSemijet_of_touchesFromBelowOn hφ_slice hspace_touch
  obtain ⟨hgrad_eq, hhess_le⟩ :=
    TauCeti.PDE.eq_gradient_and_hessianOperator_le_of_mem_lowerSemijet
      hOm_open hu_slice hq
  have hgrad_val : spaceGrad φ x t = EuclideanSpace.single 0 1 := by
    have h1 : spaceGrad (-φ) x t = spaceGrad (-parabolicWitnessU) x t := by
      rw [spaceGrad_def, hgrad_eq, ← spaceGrad_def]
    rw [spaceGrad_neg, spaceGrad_neg, neg_inj, parabolicWitnessU_spaceGrad] at h1
    exact h1
  have hquad : ∀ v : Plane, 0 ≤ ⟪spaceHessian φ x t v, v⟫_ℝ := fun v ↦ by
    have h0 := hhess_le v
    rw [← spaceHessian_def, ← spaceHessian_def, spaceHessian_neg, spaceHessian_neg,
      parabolicWitnessU_spaceHessian, neg_zero, zero_apply, inner_zero_left,
      neg_apply, inner_neg_left] at h0
    linarith
  have htime_min : IsLocalMin (timeSlice φ x) t := by
    have hts := ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hle_nhds
    filter_upwards [hts] with s hs
    have hle : φ (x, t) ≤ φ (x, s) := by
      have h1 : (-φ) (x, s) ≤ (-parabolicWitnessU) (x, s) := hs
      have h2 : (-parabolicWitnessU) (x, t) = (-φ) (x, t) := huφ_eq
      simp only [Pi.neg_apply, parabolicWitnessU] at h1 h2
      linarith
    simpa [timeSlice_def] using hle
  have htime_diff : DifferentiableAt ℝ (timeSlice φ x) t := by
    have ht_at : ContDiffAt ℝ 2 (timeSlice φ x) t := by
      rw [timeSlice_eq]; exact hφ_at.comp t (contDiffAt_const.prodMk contDiffAt_id)
    exact ht_at.differentiableAt (by decide)
  have htd : timeDeriv φ x t = 0 := by
    rw [timeDeriv_def]; exact htime_min.hasDerivAt_eq_zero htime_diff.hasDerivAt
  refine ⟨hgrad_val, ?_, ?_, htd⟩
  · rw [spaceNormalizedInfLaplacian_def, EllipticPDE.normalizedInfinityLaplacian_def,
      TauCeti.PDE.infinityLaplacian_def, div_eq_inv_mul, ← spaceGrad_def, ← spaceHessian_def]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hquad _)
  · rw [spaceLaplacian_eq_sum_stdOrthonormalBasis]
    exact Finset.sum_nonneg fun i _ ↦ hquad _

/-- Non-vacuity witness on the planar space-time cylinder $B_1(0) \times (0, 2)$ ($N = 2$,
$p = 2$, $q = 3$ and $p = q = 2$) with spatially varying solution $u(x, t) = x_0$ and space-time
varying coefficient $a(x, t) = (1 + t)(1 + x_1^2)$: all hypotheses and conclusions of the full,
repaired, reduced, normalized parabolic $p$-Laplace, and asymptotic mean value characterizations
hold jointly. -/
theorem nonvacuity_parabolic_planar_witnesses :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let T : ℝ := 2
    let u : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun z ↦ z.1 0
    let a : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun z ↦ (1 + z.2) * (1 + z.1 1 ^ 2)
    IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ 0 < T ∧
    ((0, (1 : ℝ)) ∈ spaceTimeCylinder Ω T) ∧
    (∃ z₁ ∈ spaceTimeCylinder Ω T, ∃ z₂ ∈ spaceTimeCylinder Ω T, u z₁ ≠ u z₂) ∧
    (∃ z₁ ∈ spaceTimeCylinder Ω T, ∃ z₂ ∈ spaceTimeCylinder Ω T, a z₁ ≠ a z₂) ∧
    IsParabolicDoublePhaseViscositySolution Ω T 2 3 a u ∧
    IsRepairedParabolicDoublePhaseViscositySolution Ω T 2 3 a u ∧
    IsReducedParabolicDoublePhaseViscositySolution Ω T 2 3 a u ∧
    SatisfiesParabolicAMVP Ω T 2 3 a u ∧
    IsRepairedParabolicDoublePhaseViscositySolution Ω T 2 2 a u ∧
    IsReducedParabolicDoublePhaseViscositySolution Ω T 2 2 a u ∧
    SatisfiesParabolicAMVP Ω T 2 2 a u ∧
    IsNormalizedParabolicPLaplaceViscositySolution Ω T 2 u ∧
    SatisfiesNormalizedParabolicPLaplaceAMVP Ω T 2 u := by
  have hΩ : IsOpen parabolicWitnessOmega := Metric.isOpen_ball
  have hΩ_conn : IsConnected parabolicWitnessOmega :=
    ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩, (convex_ball (0 : Plane) 1).isPreconnected⟩
  have hΩ_bdd : Bornology.IsBounded parabolicWitnessOmega := Metric.isBounded_ball
  have hT : (0 : ℝ) < 2 := by norm_num
  have hu_cont : ContinuousOn parabolicWitnessU (spaceTimeCylinder parabolicWitnessOmega 2) :=
    parabolicWitnessU_contDiff.continuous.continuousOn
  have ha_c1 : ContDiffOn ℝ 1 parabolicWitnessA (spaceTimeCylinder parabolicWitnessOmega 2) := by
    have hcont : ContDiff ℝ ⊤ parabolicWitnessA :=
      (contDiff_const.add contDiff_snd).mul
        (contDiff_const.add
          (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ Plane ℝ)).contDiff.pow 2))
    exact hcont.contDiffOn.of_le le_top
  have ha_cont : ContinuousOn parabolicWitnessA (spaceTimeCylinder parabolicWitnessOmega 2) :=
    ha_c1.continuousOn
  have ha_grad_cont : ContinuousOn (fun z : Plane × ℝ ↦ spaceGrad parabolicWitnessA z.1 z.2)
      (spaceTimeCylinder parabolicWitnessOmega 2) := by
    have heq : (fun z : Plane × ℝ ↦ spaceGrad parabolicWitnessA z.1 z.2) =
        fun z ↦ ((1 + z.2) * (2 * z.1 1)) • EuclideanSpace.single 1 1 :=
      funext fun z ↦ parabolicWitnessA_spaceGrad z.1 z.2
    rw [heq]
    refine (Continuous.smul ((continuous_const.add continuous_snd).mul
      (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.comp
        continuous_fst))) continuous_const).continuousOn
  have ha_nonneg : ∀ z ∈ spaceTimeCylinder parabolicWitnessOmega 2, 0 ≤ parabolicWitnessA z := by
    intro z hz
    rw [spaceTimeCylinder_def] at hz
    have ht1 : 0 ≤ 1 + z.2 := by linarith [hz.2.1]
    have hx1 : 0 ≤ 1 + z.1 1 ^ 2 := by positivity
    exact mul_nonneg ht1 hx1
  have hz0_mem : ((0 : Plane), (1 : ℝ)) ∈ spaceTimeCylinder parabolicWitnessOmega 2 := by
    rw [spaceTimeCylinder_def]
    exact ⟨Metric.mem_ball_self zero_lt_one, by norm_num, by norm_num⟩
  have hzu_mem : (((1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)), (1 : ℝ)) ∈
      spaceTimeCylinder parabolicWitnessOmega 2 := by
    rw [spaceTimeCylinder_def]
    refine ⟨?_, by norm_num, by norm_num⟩
    rw [parabolicWitnessOmega, Metric.mem_ball, dist_zero_right, norm_smul, PiLp.norm_single]
    norm_num
  have hza_mem : ((0 : Plane), (3 / 2 : ℝ)) ∈ spaceTimeCylinder parabolicWitnessOmega 2 := by
    rw [spaceTimeCylinder_def]
    exact ⟨Metric.mem_ball_self zero_lt_one, by norm_num, by norm_num⟩
  have hu_nonconst : ∃ z₁ ∈ spaceTimeCylinder parabolicWitnessOmega 2,
      ∃ z₂ ∈ spaceTimeCylinder parabolicWitnessOmega 2,
      parabolicWitnessU z₁ ≠ parabolicWitnessU z₂ :=
    ⟨(0, 1), hz0_mem, ((1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ), 1), hzu_mem,
      by simp [parabolicWitnessU]⟩
  have ha_nonconst : ∃ z₁ ∈ spaceTimeCylinder parabolicWitnessOmega 2,
      ∃ z₂ ∈ spaceTimeCylinder parabolicWitnessOmega 2,
      parabolicWitnessA z₁ ≠ parabolicWitnessA z₂ :=
    ⟨(0, 1), hz0_mem, (0, 3 / 2), hza_mem, by simp [parabolicWitnessA]; norm_num⟩
  have hdp_sol : IsParabolicDoublePhaseViscositySolution
      parabolicWitnessOmega 2 2 3 parabolicWitnessA parabolicWitnessU := by
    rw [isParabolicDoublePhaseViscositySolution_def,
      isParabolicDoublePhaseViscositySupersolution_def,
      isParabolicDoublePhaseViscositySubsolution_def]
    refine ⟨⟨hu_cont, ?_⟩, ⟨hu_cont, ?_⟩⟩
    · intro x t hxt φ hφ htouch
      obtain ⟨hgrad, _, hlap, htd⟩ :=
        parabolicWitnessU_touchesFromBelow_operators hxt hφ htouch
      have hg_ne : spaceGrad φ x t ≠ 0 := by rw [hgrad]; simp
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hg_ne hn), parabolicDoublePhaseRHS_def,
        hgrad, ← parabolicWitnessU_spaceGrad x t, parabolicWitnessA_inner_witnessU]
      have hrpow : 0 ≤ ‖spaceGrad parabolicWitnessU x t‖ ^ ((3 : ℝ) - 2) :=
        Real.rpow_nonneg (norm_nonneg _) _
      have hterm2 : parabolicWitnessA (x, t) *
          ‖spaceGrad parabolicWitnessU x t‖ ^ ((3 : ℝ) - 2) *
          (((3 : ℝ) - 2) * spaceNormalizedInfLaplacian φ x t + spaceLaplacian φ x t) ≤ 0 := by
        have hinf : spaceNormalizedInfLaplacian φ x t ≤ 0 :=
          (parabolicWitnessU_touchesFromBelow_operators hxt hφ htouch).2.1
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ha_nonneg (x, t) hxt) hrpow)
          (by linarith)
      linarith
    · intro x t hxt φ hφ htouch
      obtain ⟨hgrad, hinf, hlap, htd⟩ :=
        parabolicWitnessU_touchesFromAbove_operators hxt hφ htouch
      have hg_ne : spaceGrad φ x t ≠ 0 := by rw [hgrad]; simp
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hg_ne hn), parabolicDoublePhaseRHS_def,
        hgrad, ← parabolicWitnessU_spaceGrad x t, parabolicWitnessA_inner_witnessU]
      have hrpow : 0 ≤ ‖spaceGrad parabolicWitnessU x t‖ ^ ((3 : ℝ) - 2) :=
        Real.rpow_nonneg (norm_nonneg _) _
      have hterm2 : 0 ≤ parabolicWitnessA (x, t) *
          ‖spaceGrad parabolicWitnessU x t‖ ^ ((3 : ℝ) - 2) *
          (((3 : ℝ) - 2) * spaceNormalizedInfLaplacian φ x t + spaceLaplacian φ x t) :=
        mul_nonneg (mul_nonneg (ha_nonneg (x, t) hxt) hrpow) (by linarith)
      linarith
  have hdp22_red : IsReducedParabolicDoublePhaseViscositySolution
      parabolicWitnessOmega 2 2 2 parabolicWitnessA parabolicWitnessU := by
    rw [isReducedParabolicDoublePhaseViscositySolution_def]
    refine ⟨hu_cont, ?_, ?_⟩
    · intro x t hxt φ hφ htouch
      obtain ⟨hgrad, _, hlap, htd⟩ :=
        parabolicWitnessU_touchesFromBelow_operators hxt hφ htouch
      refine ⟨fun _ ↦ ?_, fun hgrad0 _ ↦ by rw [hgrad] at hgrad0; simp at hgrad0⟩
      rw [parabolicDoublePhaseRHS_def, hgrad, ← parabolicWitnessU_spaceGrad x t,
        parabolicWitnessA_inner_witnessU]
      simp only [sub_self, zero_mul, zero_add, Real.rpow_zero, mul_one]
      nlinarith [ha_nonneg (x, t) hxt]
    · intro x t hxt φ hφ htouch
      obtain ⟨hgrad, _, hlap, htd⟩ :=
        parabolicWitnessU_touchesFromAbove_operators hxt hφ htouch
      refine ⟨fun _ ↦ ?_, fun hgrad0 _ ↦ by rw [hgrad] at hgrad0; simp at hgrad0⟩
      rw [parabolicDoublePhaseRHS_def, hgrad, ← parabolicWitnessU_spaceGrad x t,
        parabolicWitnessA_inner_witnessU]
      simp only [sub_self, zero_mul, zero_add, Real.rpow_zero, mul_one]
      nlinarith [ha_nonneg (x, t) hxt]
  have hdp_red :=
    (isParabolicDoublePhaseViscositySolution_iff_reduced hΩ (by norm_num) (by norm_num)
      ha_cont ha_grad_cont parabolicWitnessU).mp hdp_sol
  have hdp_rep : IsRepairedParabolicDoublePhaseViscositySolution
      parabolicWitnessOmega 2 2 3 parabolicWitnessA parabolicWitnessU :=
    (isRepairedParabolicDoublePhaseViscositySolution_iff_reduced hΩ (by norm_num) (by norm_num)
      ha_nonneg ha_cont ha_grad_cont parabolicWitnessU).mpr hdp_red
  have hdp22_rep : IsRepairedParabolicDoublePhaseViscositySolution
      parabolicWitnessOmega 2 2 2 parabolicWitnessA parabolicWitnessU :=
    (isRepairedParabolicDoublePhaseViscositySolution_iff_reduced hΩ (by norm_num) le_rfl
      ha_nonneg ha_cont ha_grad_cont parabolicWitnessU).mpr hdp22_red
  have hplap_sol : IsNormalizedParabolicPLaplaceViscositySolution
      parabolicWitnessOmega 2 2 parabolicWitnessU := by
    rw [isNormalizedParabolicPLaplaceViscositySolution_def]
    refine ⟨⟨hu_cont, ?_⟩, ⟨hu_cont, ?_⟩⟩
    · intro x t hxt φ hφ htouch
      obtain ⟨hgrad, _, hlap, htd⟩ :=
        parabolicWitnessU_touchesFromBelow_operators hxt hφ htouch
      have hg_ne : spaceGrad φ x t ≠ 0 := by rw [hgrad]; simp
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hg_ne hn), normalizedParabolicPLaplaceRHS_def]
      linarith
    · intro x t hxt φ hφ htouch
      obtain ⟨hgrad, _, hlap, htd⟩ :=
        parabolicWitnessU_touchesFromAbove_operators hxt hφ htouch
      have hg_ne : spaceGrad φ x t ≠ 0 := by rw [hgrad]; simp
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hg_ne hn), normalizedParabolicPLaplaceRHS_def]
      linarith
  exact ⟨hΩ, hΩ_conn, hΩ_bdd, hT, hz0_mem, hu_nonconst, ha_nonconst, hdp_sol, hdp_rep, hdp_red,
    (isParabolicDoublePhaseViscositySolution_iff_amvp (by omega) hΩ (by norm_num) (by norm_num)
      ha_nonneg ha_cont ha_grad_cont hu_cont).mp hdp_sol,
    hdp22_rep, hdp22_red,
    (isReducedParabolicDoublePhaseViscositySolution_iff_amvp (by omega) hΩ (by norm_num) le_rfl
      ha_nonneg hu_cont).mp hdp22_red,
    hplap_sol,
    (isNormalizedParabolicPLaplaceViscositySolution_iff_amvp (by omega) hΩ (by norm_num)
      hu_cont).mp hplap_sol⟩

end ParabolicNonVacuity

end Papers.arxiv_2211_16003
