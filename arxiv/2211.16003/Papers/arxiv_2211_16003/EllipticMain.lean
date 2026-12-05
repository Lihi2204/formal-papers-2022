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

public import Papers.arxiv_2211_16003.DivergenceExpansion
public import Papers.arxiv_2211_16003.EllipticAsymptotics
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Viscosity Characterization of Elliptic Double Phase and Related Equations via Mean Value Formulas

Establishes the viscosity equivalence between elliptic partial differential equations (both in
expanded second-order form and in divergence-flux form) and their asymptotic mean value properties
on open domains $\Omega \subset \mathbb{R}^N$, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_16003.isEllipticDoublePhaseViscositySolution_iff_amvp`,
  `isEllipticDoublePhaseFluxViscositySolution_iff_amvp`: elliptic double phase characterizations.
* `Papers.arxiv_2211_16003.pLaplaceOp`, `IsPLaplaceViscositySolution`, `pLaplaceAMVPRHS`,
  `SatisfiesPLaplaceAMVP`, `isPLaplaceFluxViscositySolution_iff`,
  `isPLaplaceViscositySolution_iff_amvp`, `isPLaplaceFluxViscositySolution_iff_amvp`:
  constant-exponent $p$-Laplace definitions and characterizations.
* `Papers.arxiv_2211_16003.variableCoeffPLaplaceOp`, `IsVariableCoeffPLaplaceViscositySolution`,
  `variableCoeffPLaplaceAMVPRHS`, `SatisfiesVariableCoeffPLaplaceAMVP`,
  `isVariableCoeffPLaplaceFluxViscositySolution_iff`,
  `isVariableCoeffPLaplaceViscositySolution_iff_amvp`,
  `isVariableCoeffPLaplaceViscositySolution_iff_amvp_of_pos`,
  `isVariableCoeffPLaplaceFluxViscositySolution_iff_amvp`,
  `isVariableCoeffPLaplaceFluxViscositySolution_iff_amvp_of_pos`: variable-coefficient $p$-Laplace
  definitions and characterizations under both $\tilde{a}(x) \ge 1$ and $\tilde{a}(x) > 0$.
* `Papers.arxiv_2211_16003.isVariableExponentPLaplaceViscositySolution_iff_amvp`,
  `isVariableExponentPLaplaceFluxViscositySolution_iff_amvp`: variable-exponent $p(x)$-Laplace
  characterizations.
* `Papers.arxiv_2211_16003.nonvacuity_planar_unitBall_witnesses`: planar unit-ball non-vacuity
  witnesses for all expanded, flux-divergence, and asymptotic mean value formulations.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.16003`), Section 3:
*  (Theorem 1.1, proof in Section 3):
  `isEllipticDoublePhaseViscositySolution_iff_amvp`,
  `isEllipticDoublePhaseFluxViscositySolution_iff_amvp`.
*  (Corollary 3.1): `pLaplaceOp`, `IsPLaplaceViscositySolution`, `pLaplaceAMVPRHS`,
  `SatisfiesPLaplaceAMVP`, `isPLaplaceFluxViscositySolution_iff`,
  `isPLaplaceViscositySolution_iff_amvp`, `isPLaplaceFluxViscositySolution_iff_amvp`.
*  (Corollary 3.3) and Remark 3.4 (`main.tex:464-466`): `variableCoeffPLaplaceOp`,
  `IsVariableCoeffPLaplaceViscositySolution`, `variableCoeffPLaplaceAMVPRHS`,
  `SatisfiesVariableCoeffPLaplaceAMVP`, `isVariableCoeffPLaplaceFluxViscositySolution_iff`,
  `isVariableCoeffPLaplaceViscositySolution_iff_amvp`,
  `isVariableCoeffPLaplaceViscositySolution_iff_amvp_of_pos`,
  `isVariableCoeffPLaplaceFluxViscositySolution_iff_amvp`,
  `isVariableCoeffPLaplaceFluxViscositySolution_iff_amvp_of_pos`.
*  (Theorem 3.5): `isVariableExponentPLaplaceViscositySolution_iff_amvp`,
  `isVariableExponentPLaplaceFluxViscositySolution_iff_amvp`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_16003

open Asymptotics Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient Laplacian

/-! ### Asymptotic Passage Helpers -/

section AsymptoticHelpers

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

private lemma viscosity_iff_amvp_of_pointwise {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContinuousOn u Ω)
    (Op : (EuclideanSpace ℝ (Fin N) → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ)
    (RHS : (EuclideanSpace ℝ (Fin N) → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (hrem : ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffAt ℝ 2 φ x → ∇ φ x ≠ 0 →
      ∃ C > 0, (fun ε ↦ RHS φ x ε + (ε ^ 2 / C) * Op φ x) =o[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ 2) :
    ((LowerSemicontinuousOn u Ω ∧
      ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
        ∇ φ x ≠ 0 → 0 ≤ Op φ x) ∧
    (UpperSemicontinuousOn u Ω ∧
      ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
        ∇ φ x ≠ 0 → Op φ x ≤ 0)) ↔
    ((∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
      ∇ φ x ≠ 0 → ∃ g : ℝ → ℝ, g =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), RHS φ x ε + g ε ≤ 0) ∧
    (∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
      ∇ φ x ≠ 0 → ∃ g : ℝ → ℝ, g =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ RHS φ x ε + g ε)) := by
  refine ⟨fun ⟨⟨_, hsup⟩, ⟨_, hsub⟩⟩ ↦ ⟨?_, ?_⟩,
    fun ⟨hsup, hsub⟩ ↦ ⟨⟨hu.lowerSemicontinuousOn, ?_⟩, ⟨hu.upperSemicontinuousOn, ?_⟩⟩⟩
  · intro x hx φ hφ htouch hgrad
    obtain ⟨C, hC, hF⟩ := hrem x hx φ (hφ.contDiffAt (hΩ.mem_nhds hx)) hgrad
    exact (iff_exists_isLittleO_le_zero hC hF).mp (hsup x hx φ hφ htouch hgrad)
  · intro x hx φ hφ htouch hgrad
    obtain ⟨C, hC, hF⟩ := hrem x hx φ (hφ.contDiffAt (hΩ.mem_nhds hx)) hgrad
    exact (iff_exists_isLittleO_zero_le hC hF).mp (hsub x hx φ hφ htouch hgrad)
  · intro x hx φ hφ htouch hgrad
    obtain ⟨C, hC, hF⟩ := hrem x hx φ (hφ.contDiffAt (hΩ.mem_nhds hx)) hgrad
    exact (iff_exists_isLittleO_le_zero hC hF).mpr (hsup x hx φ hφ htouch hgrad)
  · intro x hx φ hφ htouch hgrad
    obtain ⟨C, hC, hF⟩ := hrem x hx φ (hφ.contDiffAt (hΩ.mem_nhds hx)) hgrad
    exact (iff_exists_isLittleO_zero_le hC hF).mpr (hsub x hx φ hφ htouch hgrad)

private lemma mul_nonpos_iff_of_pos_left_main {c b : ℝ} (hc : 0 < c) :
    c * b ≤ 0 ↔ b ≤ 0 :=
  ⟨fun h ↦ nonpos_of_mul_nonpos_right h hc, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hc.le h⟩

private lemma isLittleO_combined_elliptic_remainders {N : ℕ} (hN : 1 ≤ N)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {x v : EuclideanSpace ℝ (Fin N)}
    (hφ : ContDiffAt ℝ 2 φ x) (hgrad : ∇ φ x ≠ 0) (c₁ c₂ c₃ : ℝ) :
    (fun ε ↦
      c₁ * (-φ x + (1 / 2 : ℝ) * (ballMax φ x ε + ballMin φ x ε) -
        (ε ^ 2 / 2) * EllipticPDE.normalizedInfinityLaplacian φ x) +
      c₂ * (-φ x + TauCeti.ballAverage volume ε φ x -
        (ε ^ 2 / (2 * ((N : ℝ) + 2))) * Δ φ x) +
      c₃ * (ε * (shiftDiffBallMean φ x ε v - 2 * ε * ⟪∇ φ x, v⟫_ℝ))) =o[𝓝[>] (0 : ℝ)]
        fun ε ↦ ε ^ 2 := by
  have hr₁ := (elliptic_extremum_asymptotic hφ hgrad).const_mul_left c₁
  have hr₂ := (elliptic_ballAverage_asymptotic hN hφ).const_mul_left c₂
  have hr₃ := (isLittleO_mul_self_of_isLittleO_sq
    (elliptic_shiftDiff_ballAverage_asymptotic hN hφ v)).const_mul_left c₃
  exact (hr₁.add hr₂).add hr₃

end AsymptoticHelpers

/-! ### Elliptic Double Phase Characterization -/

section EllipticDoublePhaseMain

variable {N : ℕ}

private lemma isLittleO_ellipticAMVPRHS_add_op (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {a_val : ℝ} (ha : 0 ≤ a_val) {da : EuclideanSpace ℝ (Fin N)}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hφ : ContDiffAt ℝ 2 φ x) (hgrad : ∇ φ x ≠ 0) :
    (fun ε ↦ ellipticAMVPRHS p q a_val da φ x ε +
      (ε ^ 2 / (2 * ((N : ℝ) + p) * (1 + doublePhaseWeight p q a_val (∇ φ x)))) *
        ellipticDoublePhaseOp p q a_val da φ x) =o[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ 2 := by
  set M : ℝ := doublePhaseWeight p q a_val (∇ φ x) with hM_def
  have hNp_ne : (N : ℝ) + p ≠ 0 := by positivity
  have hNq_ne : (N : ℝ) + q ≠ 0 := by linarith [(show (0 : ℝ) < (N : ℝ) + p by positivity)]
  have hNp2_ne : (N : ℝ) + 2 ≠ 0 := by positivity
  have h1M_ne : 1 + M ≠ 0 := (one_add_doublePhaseWeight_pos hp hpq ha (∇ φ x)).ne'
  have hM_mul : M * ((N : ℝ) + p) = a_val * ((N : ℝ) + q) * ‖∇ φ x‖ ^ (q - p) := by
    rw [hM_def, doublePhaseWeight_def]; field_simp [hNp_ne]
  have hab_p := alphaParam_add_betaParam hNp_ne
  have hab_q := alphaParam_add_betaParam hNq_ne
  have ha_p := mul_alphaParam hNp_ne
  have ha_q := mul_alphaParam hNq_ne
  have hb_p : ((N : ℝ) + p) * betaParam N p = (N : ℝ) + 2 := by
    rw [betaParam_def]; field_simp [hNp_ne]
  have hb_q : ((N : ℝ) + q) * betaParam N q = (N : ℝ) + 2 := by
    rw [betaParam_def]; field_simp [hNq_ne]
  refine (isLittleO_combined_elliptic_remainders hN hφ hgrad
    ((alphaParam N p + M * alphaParam N q) / (1 + M))
    ((betaParam N p + M * betaParam N q) / (1 + M))
    (‖∇ φ x‖ ^ (q - p) / (4 * ((N : ℝ) + p) * (1 + M))) (v := da)).congr'
    (Filter.Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [ellipticAMVPRHS_def, ← hM_def, ellipticDoublePhaseOp_def, real_inner_comm (∇ φ x) da]
  field_simp [hNp_ne, hNp2_ne, h1M_ne]
  linear_combination
    (-8 * ((N : ℝ) + p) * ((N : ℝ) + 2) * φ x) * hab_p +
    (-8 * ((N : ℝ) + p) * ((N : ℝ) + 2) * M * φ x) * hab_q +
    (-4 * ((N : ℝ) + 2) * ε ^ 2 * EllipticPDE.normalizedInfinityLaplacian φ x) * ha_p +
    (-4 * ((N : ℝ) + 2) * a_val * ‖∇ φ x‖ ^ (q - p) * ε ^ 2 *
      EllipticPDE.normalizedInfinityLaplacian φ x) * ha_q +
    (-4 * ε ^ 2 * Δ φ x) * hb_p +
    (-4 * a_val * ‖∇ φ x‖ ^ (q - p) * ε ^ 2 * Δ φ x) * hb_q +
    (-4 * ((N : ℝ) + 2) * alphaParam N q * ε ^ 2 *
        EllipticPDE.normalizedInfinityLaplacian φ x -
      4 * betaParam N q * ε ^ 2 * Δ φ x) * hM_mul

/-- On an open domain $\Omega \subset \mathbb{R}^N$ ($N \ge 1$), for $1 < p \le q$, nonnegative
coefficient $a$ on $\Omega$, and $u \in C(\Omega)$, $u$ is an expanded-operator viscosity solution
of $-\mathrm{div}(|\nabla u|^{p-2}\nabla u + a(x)|\nabla u|^{q-2}\nabla u) = 0$ in $\Omega$ if and
only if $u$ satisfies the elliptic double-phase asymptotic mean value formula in the viscosity
sense. -/
theorem isEllipticDoublePhaseViscositySolution_iff_amvp (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {a : EuclideanSpace ℝ (Fin N) → ℝ} (ha_nonneg : ∀ x ∈ Ω, 0 ≤ a x)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContinuousOn u Ω) :
    IsEllipticDoublePhaseViscositySolution Ω p q a u ↔ SatisfiesEllipticAMVP Ω p q a u := by
  rw [isEllipticDoublePhaseViscositySolution_def, isEllipticDoublePhaseViscositySupersolution_def,
    isEllipticDoublePhaseViscositySubsolution_def, satisfiesEllipticAMVP_def]
  exact viscosity_iff_amvp_of_pointwise hΩ hu
    (fun φ x ↦ ellipticDoublePhaseOp p q (a x) (∇ a x) φ x)
    (fun φ x ε ↦ ellipticAMVPRHS p q (a x) (∇ a x) φ x ε)
    fun x hx φ hφ_at hgrad ↦
      ⟨2 * ((N : ℝ) + p) * (1 + doublePhaseWeight p q (a x) (∇ φ x)),
        mul_pos (mul_pos zero_lt_two (by positivity))
          (one_add_doublePhaseWeight_pos hp hpq (ha_nonneg x hx) (∇ φ x)),
        isLittleO_ellipticAMVPRHS_add_op hN hp hpq (ha_nonneg x hx) hφ_at hgrad⟩

/-- On an open domain $\Omega \subset \mathbb{R}^N$ ($N \ge 1$), for $1 < p \le q$,
$0 \le a \in C^1(\Omega)$, and $u \in C(\Omega)$, $u$ is a divergence-form flux viscosity solution
of $-\mathrm{div}(|\nabla u|^{p-2}\nabla u + a(x)|\nabla u|^{q-2}\nabla u) = 0$ in $\Omega$ if and
only if $u$ satisfies the elliptic double-phase asymptotic mean value formula in the viscosity
sense. -/
theorem isEllipticDoublePhaseFluxViscositySolution_iff_amvp (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {a : EuclideanSpace ℝ (Fin N) → ℝ} (ha_nonneg : ∀ x ∈ Ω, 0 ≤ a x)
    (ha_c1 : ContDiffOn ℝ 1 a Ω) {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContinuousOn u Ω) :
    IsEllipticDoublePhaseFluxViscositySolution Ω p q a u ↔ SatisfiesEllipticAMVP Ω p q a u :=
  (isEllipticDoublePhaseFluxViscositySolution_iff hΩ p q ha_c1 u).trans
    (isEllipticDoublePhaseViscositySolution_iff_amvp hN hΩ hp hpq ha_nonneg hu)

end EllipticDoublePhaseMain

/-! ### Constant-Exponent $p$-Laplace Equation -/

section PLaplaceCorollary

variable {N : ℕ}

/-- Expanded $p$-Laplace operator $-((p - 2)\Delta_\infty \phi(x) + \Delta \phi(x))$ on
$\mathbb{R}^N$. -/
def pLaplaceOp (p : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -((p - 2) * EllipticPDE.normalizedInfinityLaplacian φ x + Δ φ x)

theorem pLaplaceOp_def (p : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    pLaplaceOp p φ x = -((p - 2) * EllipticPDE.normalizedInfinityLaplacian φ x + Δ φ x) := by
  rw [pLaplaceOp]

/-- Viscosity solution to $-\mathrm{div}(|\nabla u|^{p-2}\nabla u) = 0$ in $\Omega$. -/
def IsPLaplaceViscositySolution (Ω : Set (EuclideanSpace ℝ (Fin N))) (p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (LowerSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
      ∇ φ x ≠ 0 → 0 ≤ pLaplaceOp p φ x) ∧
  (UpperSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
      ∇ φ x ≠ 0 → pLaplaceOp p φ x ≤ 0)

theorem isPLaplaceViscositySolution_def (Ω : Set (EuclideanSpace ℝ (Fin N))) (p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsPLaplaceViscositySolution Ω p u =
      ((LowerSemicontinuousOn u Ω ∧
        ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
          ∇ φ x ≠ 0 → 0 ≤ pLaplaceOp p φ x) ∧
      (UpperSemicontinuousOn u Ω ∧
        ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
          ∇ φ x ≠ 0 → pLaplaceOp p φ x ≤ 0)) := by
  rw [IsPLaplaceViscositySolution]

/-- Right-hand side of the $p$-Laplace asymptotic mean value expansion at scale $\varepsilon$. -/
def pLaplaceAMVPRHS (p : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) : ℝ :=
  -φ x + (alphaParam N p / 2) * (ballMax φ x ε + ballMin φ x ε) +
    betaParam N p * TauCeti.ballAverage volume ε φ x

theorem pLaplaceAMVPRHS_def (p : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    pLaplaceAMVPRHS p φ x ε =
      -φ x + (alphaParam N p / 2) * (ballMax φ x ε + ballMin φ x ε) +
        betaParam N p * TauCeti.ballAverage volume ε φ x := by
  rw [pLaplaceAMVPRHS]

/-- Viscosity sense satisfaction of the $p$-Laplace asymptotic mean value formula in $\Omega$. -/
def SatisfiesPLaplaceAMVP (Ω : Set (EuclideanSpace ℝ (Fin N))) (p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
    ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x → ∇ φ x ≠ 0 →
    ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), pLaplaceAMVPRHS p φ x ε + g ε ≤ 0) ∧
  (∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
    ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x → ∇ φ x ≠ 0 →
    ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), 0 ≤ pLaplaceAMVPRHS p φ x ε + g ε)

theorem satisfiesPLaplaceAMVP_def (Ω : Set (EuclideanSpace ℝ (Fin N))) (p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    SatisfiesPLaplaceAMVP Ω p u =
      ((∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x → ∇ φ x ≠ 0 →
        ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
          ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), pLaplaceAMVPRHS p φ x ε + g ε ≤ 0) ∧
      (∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x → ∇ φ x ≠ 0 →
        ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
          ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), 0 ≤ pLaplaceAMVPRHS p φ x ε + g ε)) := by
  rw [SatisfiesPLaplaceAMVP]

private lemma pLaplaceOp_eq_doublePhase_zero (p : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    pLaplaceOp p φ x =
      ellipticDoublePhaseOp p p ((fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) x)
        (∇ (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) x) φ x := by
  have hgrad0 : ∇ (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) x = 0 := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
    rw [toDual_gradient, show (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) =
      Function.const _ (0 : ℝ) from rfl, fderiv_const]
    simp
  rw [pLaplaceOp_def, ellipticDoublePhaseOp_def, hgrad0]; simp

private lemma pLaplaceAMVPRHS_eq_doublePhase_zero (p : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    pLaplaceAMVPRHS p φ x ε =
      ellipticAMVPRHS p p ((fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) x)
        (∇ (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) x) φ x ε := by
  have hgrad0 : ∇ (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) x = 0 := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
    rw [toDual_gradient, show (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) =
      Function.const _ (0 : ℝ) from rfl, fderiv_const]
    simp
  have hshift0 : shiftDiffBallMean φ x ε 0 = 0 := by rw [shiftDiffBallMean_def]; simp
  rw [pLaplaceAMVPRHS_def, ellipticAMVPRHS_def, doublePhaseWeight_def, hgrad0, hshift0]; ring

/-- Equivalence between divergence-form flux viscosity solutions and expanded-operator viscosity
solutions of $-\mathrm{div}(|\nabla u|^{p-2}\nabla u) = 0$ on an open domain
$\Omega \subset \mathbb{R}^N$. -/
theorem isPLaplaceFluxViscositySolution_iff {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (p : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsPLaplaceFluxViscositySolution Ω p u ↔ IsPLaplaceViscositySolution Ω p u := by
  rw [isPLaplaceFluxViscositySolution_def, isPLaplaceViscositySolution_def]
  have hmul : ∀ {x : EuclideanSpace ℝ (Fin N)}, x ∈ Ω → ∀ {φ : EuclideanSpace ℝ (Fin N) → ℝ},
      ContDiffOn ℝ 2 φ Ω → ∇ φ x ≠ 0 →
      -TauCeti.PDE.pointwiseDiv (fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ φ y)) x =
        ‖∇ φ x‖ ^ (p - 2) * pLaplaceOp p φ x := by
    intro x hx φ hφ hgrad
    rw [pointwiseDiv_pLaplaceFlux_eq p (hφ.contDiffAt (hΩ.mem_nhds hx)) hgrad, pLaplaceOp_def]
    ring
  refine and_congr (and_congr_right fun _ ↦ ?_) (and_congr_right fun _ ↦ ?_)
  · refine forall₂_congr fun x hx ↦ forall₃_congr fun φ hφ _ ↦ imp_congr_right fun hgrad ↦ ?_
    rw [hmul hx hφ hgrad,
      mul_nonneg_iff_of_pos_left (Real.rpow_pos_of_pos (norm_pos_iff.mpr hgrad) (p - 2))]
  · refine forall₂_congr fun x hx ↦ forall₃_congr fun φ hφ _ ↦ imp_congr_right fun hgrad ↦ ?_
    rw [hmul hx hφ hgrad,
      mul_nonpos_iff_of_pos_left_main (Real.rpow_pos_of_pos (norm_pos_iff.mpr hgrad) (p - 2))]

/-- For $1 < p < \infty$ and $u \in C(\Omega)$ on an open domain $\Omega \subset \mathbb{R}^N$
($N \ge 1$), $u$ is an expanded-operator viscosity solution of
$-\mathrm{div}(|\nabla u|^{p-2}\nabla u) = 0$ in $\Omega$ if and only if $u$ satisfies the
$p$-Laplace asymptotic mean value formula in the viscosity sense. -/
theorem isPLaplaceViscositySolution_iff_amvp (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {p : ℝ} (hp : 1 < p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContinuousOn u Ω) :
    IsPLaplaceViscositySolution Ω p u ↔ SatisfiesPLaplaceAMVP Ω p u := by
  have hmain := isEllipticDoublePhaseViscositySolution_iff_amvp hN hΩ hp le_rfl
    (a := fun _ ↦ 0) (fun _ _ ↦ le_rfl) hu
  have hvisc : IsPLaplaceViscositySolution Ω p u ↔
      IsEllipticDoublePhaseViscositySolution Ω p p (fun _ ↦ 0) u := by
    simp only [isPLaplaceViscositySolution_def, isEllipticDoublePhaseViscositySolution_def,
      isEllipticDoublePhaseViscositySupersolution_def,
      isEllipticDoublePhaseViscositySubsolution_def, pLaplaceOp_eq_doublePhase_zero]
  have hamvp : SatisfiesPLaplaceAMVP Ω p u ↔
      SatisfiesEllipticAMVP Ω p p (fun _ ↦ 0) u := by
    simp only [satisfiesPLaplaceAMVP_def, satisfiesEllipticAMVP_def,
      pLaplaceAMVPRHS_eq_doublePhase_zero]
  exact hvisc.trans (hmain.trans hamvp.symm)

/-- For $1 < p < \infty$ and $u \in C(\Omega)$ on an open domain $\Omega \subset \mathbb{R}^N$
($N \ge 1$), $u$ is a divergence-form flux viscosity solution of
$-\mathrm{div}(|\nabla u|^{p-2}\nabla u) = 0$ in $\Omega$ if and only if $u$ satisfies the
$p$-Laplace asymptotic mean value formula in the viscosity sense. -/
theorem isPLaplaceFluxViscositySolution_iff_amvp (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {p : ℝ} (hp : 1 < p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContinuousOn u Ω) :
    IsPLaplaceFluxViscositySolution Ω p u ↔ SatisfiesPLaplaceAMVP Ω p u :=
  (isPLaplaceFluxViscositySolution_iff hΩ p u).trans
    (isPLaplaceViscositySolution_iff_amvp hN hΩ hp hu)

end PLaplaceCorollary

/-! ### Variable-Coefficient $p$-Laplace Equation -/

section VariableCoeffPLaplaceCorollary

variable {N : ℕ}

/-- Expanded variable-coefficient $p$-Laplace operator
$-\tilde{a}(x)((p - 2)\Delta_\infty \phi(x) + \Delta \phi(x)) -
\langle \nabla \tilde{a}(x), \nabla \phi(x) \rangle$ on $\mathbb{R}^N$. -/
def variableCoeffPLaplaceOp (p aTilde_val : ℝ) (daTilde : EuclideanSpace ℝ (Fin N))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -aTilde_val * ((p - 2) * EllipticPDE.normalizedInfinityLaplacian φ x + Δ φ x) -
    ⟪daTilde, ∇ φ x⟫_ℝ

theorem variableCoeffPLaplaceOp_def (p aTilde_val : ℝ) (daTilde : EuclideanSpace ℝ (Fin N))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    variableCoeffPLaplaceOp p aTilde_val daTilde φ x =
      -aTilde_val * ((p - 2) * EllipticPDE.normalizedInfinityLaplacian φ x + Δ φ x) -
        ⟪daTilde, ∇ φ x⟫_ℝ := by
  rw [variableCoeffPLaplaceOp]

/-- Viscosity solution to $-\mathrm{div}(\tilde{a}(x)|\nabla u|^{p-2}\nabla u) = 0$ in
$\Omega$. -/
def IsVariableCoeffPLaplaceViscositySolution (Ω : Set (EuclideanSpace ℝ (Fin N))) (p : ℝ)
    (aTilde : EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (LowerSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
      ∇ φ x ≠ 0 → 0 ≤ variableCoeffPLaplaceOp p (aTilde x) (∇ aTilde x) φ x) ∧
  (UpperSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
      ∇ φ x ≠ 0 → variableCoeffPLaplaceOp p (aTilde x) (∇ aTilde x) φ x ≤ 0)

theorem isVariableCoeffPLaplaceViscositySolution_def (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (p : ℝ) (aTilde : EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsVariableCoeffPLaplaceViscositySolution Ω p aTilde u =
      ((LowerSemicontinuousOn u Ω ∧
        ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
          ∇ φ x ≠ 0 → 0 ≤ variableCoeffPLaplaceOp p (aTilde x) (∇ aTilde x) φ x) ∧
      (UpperSemicontinuousOn u Ω ∧
        ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
          ∇ φ x ≠ 0 → variableCoeffPLaplaceOp p (aTilde x) (∇ aTilde x) φ x ≤ 0)) := by
  rw [IsVariableCoeffPLaplaceViscositySolution]

/-- Right-hand side of the variable-coefficient $p$-Laplace asymptotic mean value expansion at
scale $\varepsilon$. -/
def variableCoeffPLaplaceAMVPRHS (p aTilde_val : ℝ) (daTilde : EuclideanSpace ℝ (Fin N))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) : ℝ :=
  -φ x + (alphaParam N p / 2) * (ballMax φ x ε + ballMin φ x ε) +
    betaParam N p * TauCeti.ballAverage volume ε φ x +
    (ε / (4 * ((N : ℝ) + p) * aTilde_val)) * shiftDiffBallMean φ x ε daTilde

theorem variableCoeffPLaplaceAMVPRHS_def (p aTilde_val : ℝ)
    (daTilde : EuclideanSpace ℝ (Fin N)) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    variableCoeffPLaplaceAMVPRHS p aTilde_val daTilde φ x ε =
      -φ x + (alphaParam N p / 2) * (ballMax φ x ε + ballMin φ x ε) +
        betaParam N p * TauCeti.ballAverage volume ε φ x +
        (ε / (4 * ((N : ℝ) + p) * aTilde_val)) * shiftDiffBallMean φ x ε daTilde := by
  rw [variableCoeffPLaplaceAMVPRHS]

/-- Viscosity sense satisfaction of the variable-coefficient $p$-Laplace asymptotic mean value
formula in $\Omega$. -/
def SatisfiesVariableCoeffPLaplaceAMVP (Ω : Set (EuclideanSpace ℝ (Fin N))) (p : ℝ)
    (aTilde : EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
    ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x → ∇ φ x ≠ 0 →
    ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        variableCoeffPLaplaceAMVPRHS p (aTilde x) (∇ aTilde x) φ x ε + g ε ≤ 0) ∧
  (∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
    ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x → ∇ φ x ≠ 0 →
    ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        0 ≤ variableCoeffPLaplaceAMVPRHS p (aTilde x) (∇ aTilde x) φ x ε + g ε)

theorem satisfiesVariableCoeffPLaplaceAMVP_def (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (p : ℝ) (aTilde : EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    SatisfiesVariableCoeffPLaplaceAMVP Ω p aTilde u =
      ((∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x → ∇ φ x ≠ 0 →
        ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
          ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
            variableCoeffPLaplaceAMVPRHS p (aTilde x) (∇ aTilde x) φ x ε + g ε ≤ 0) ∧
      (∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiffOn ℝ 2 φ Ω → TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x → ∇ φ x ≠ 0 →
        ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
          ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
            0 ≤ variableCoeffPLaplaceAMVPRHS p (aTilde x) (∇ aTilde x) φ x ε + g ε)) := by
  rw [SatisfiesVariableCoeffPLaplaceAMVP]

private lemma gradient_sub_const_eq (f : EuclideanSpace ℝ (Fin N) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ∇ (fun y ↦ f y - c) x = ∇ f x := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
  rw [toDual_gradient, toDual_gradient, fderiv_sub_const]

private lemma variableCoeffPLaplaceOp_eq_doublePhase (p : ℝ)
    (aTilde : EuclideanSpace ℝ (Fin N) → ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    variableCoeffPLaplaceOp p (aTilde x) (∇ aTilde x) φ x =
      ellipticDoublePhaseOp p p ((fun y ↦ aTilde y - 1) x)
        (∇ (fun y ↦ aTilde y - 1) x) φ x := by
  rw [variableCoeffPLaplaceOp_def, ellipticDoublePhaseOp_def, gradient_sub_const_eq]
  simp only [sub_self, Real.rpow_zero, mul_one, one_mul]; ring

private lemma variableCoeffPLaplaceAMVPRHS_eq_doublePhase {p : ℝ} (hp : 1 < p)
    {aTilde : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (ha_ge : 1 ≤ aTilde x) (φ : EuclideanSpace ℝ (Fin N) → ℝ) (ε : ℝ) :
    variableCoeffPLaplaceAMVPRHS p (aTilde x) (∇ aTilde x) φ x ε =
      ellipticAMVPRHS p p ((fun y ↦ aTilde y - 1) x)
        (∇ (fun y ↦ aTilde y - 1) x) φ x ε := by
  have hNp_ne : (N : ℝ) + p ≠ 0 := by positivity
  have ha_ne : aTilde x ≠ 0 := by linarith
  rw [variableCoeffPLaplaceAMVPRHS_def, ellipticAMVPRHS_def, doublePhaseWeight_def,
    gradient_sub_const_eq]
  simp only [sub_self, Real.rpow_zero, mul_one]
  field_simp [hNp_ne, ha_ne]; ring

/-- Equivalence between divergence-form flux viscosity solutions and expanded-operator viscosity
solutions of $-\mathrm{div}(\tilde{a}(x)|\nabla u|^{p-2}\nabla u) = 0$ on an open domain
$\Omega \subset \mathbb{R}^N$ with $\tilde{a} \in C^1(\Omega)$. -/
theorem isVariableCoeffPLaplaceFluxViscositySolution_iff
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (p : ℝ)
    {aTilde : EuclideanSpace ℝ (Fin N) → ℝ} (haTilde_c1 : ContDiffOn ℝ 1 aTilde Ω)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsVariableCoeffPLaplaceFluxViscositySolution Ω p aTilde u ↔
      IsVariableCoeffPLaplaceViscositySolution Ω p aTilde u := by
  rw [isVariableCoeffPLaplaceFluxViscositySolution_def,
    isVariableCoeffPLaplaceViscositySolution_def]
  have hmul : ∀ {x : EuclideanSpace ℝ (Fin N)}, x ∈ Ω → ∀ {φ : EuclideanSpace ℝ (Fin N) → ℝ},
      ContDiffOn ℝ 2 φ Ω → ∇ φ x ≠ 0 →
      -TauCeti.PDE.pointwiseDiv (variableCoeffPLaplaceFlux p aTilde φ) x =
        ‖∇ φ x‖ ^ (p - 2) * variableCoeffPLaplaceOp p (aTilde x) (∇ aTilde x) φ x := by
    intro x hx φ hφ hgrad
    have hΩ_nhds : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
    have ha_diff := ((haTilde_c1 x hx).differentiableWithinAt one_ne_zero).differentiableAt hΩ_nhds
    rw [pointwiseDiv_variableCoeffPLaplaceFlux_eq p ha_diff (hφ.contDiffAt hΩ_nhds) hgrad,
      variableCoeffPLaplaceOp_def]
    ring
  refine and_congr (and_congr_right fun _ ↦ ?_) (and_congr_right fun _ ↦ ?_)
  · refine forall₂_congr fun x hx ↦ forall₃_congr fun φ hφ _ ↦ imp_congr_right fun hgrad ↦ ?_
    rw [hmul hx hφ hgrad,
      mul_nonneg_iff_of_pos_left (Real.rpow_pos_of_pos (norm_pos_iff.mpr hgrad) (p - 2))]
  · refine forall₂_congr fun x hx ↦ forall₃_congr fun φ hφ _ ↦ imp_congr_right fun hgrad ↦ ?_
    rw [hmul hx hφ hgrad,
      mul_nonpos_iff_of_pos_left_main (Real.rpow_pos_of_pos (norm_pos_iff.mpr hgrad) (p - 2))]

/-- For $1 < p < \infty$, coefficient $\tilde{a}(x) \ge 1$, and $u \in C(\Omega)$ on an open
domain $\Omega \subset \mathbb{R}^N$ ($N \ge 1$), $u$ is an expanded-operator viscosity solution of
$-\mathrm{div}(\tilde{a}(x)|\nabla u|^{p-2}\nabla u) = 0$ in $\Omega$ if and only if $u$ satisfies
the variable-coefficient $p$-Laplace asymptotic mean value formula in the viscosity sense. -/
theorem isVariableCoeffPLaplaceViscositySolution_iff_amvp (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {p : ℝ} (hp : 1 < p)
    {aTilde : EuclideanSpace ℝ (Fin N) → ℝ} (haTilde_ge : ∀ x ∈ Ω, 1 ≤ aTilde x)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContinuousOn u Ω) :
    IsVariableCoeffPLaplaceViscositySolution Ω p aTilde u ↔
      SatisfiesVariableCoeffPLaplaceAMVP Ω p aTilde u := by
  let a : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ aTilde y - 1
  have ha_nonneg : ∀ x ∈ Ω, 0 ≤ a x := fun x hx ↦ sub_nonneg.mpr (haTilde_ge x hx)
  have hmain := isEllipticDoublePhaseViscositySolution_iff_amvp hN hΩ hp le_rfl ha_nonneg hu
  have hvisc : IsVariableCoeffPLaplaceViscositySolution Ω p aTilde u ↔
      IsEllipticDoublePhaseViscositySolution Ω p p a u := by
    simp only [isVariableCoeffPLaplaceViscositySolution_def,
      isEllipticDoublePhaseViscositySolution_def,
      isEllipticDoublePhaseViscositySupersolution_def,
      isEllipticDoublePhaseViscositySubsolution_def, variableCoeffPLaplaceOp_eq_doublePhase]
    rfl
  have hamvp : SatisfiesVariableCoeffPLaplaceAMVP Ω p aTilde u ↔
      SatisfiesEllipticAMVP Ω p p a u := by
    simp only [satisfiesVariableCoeffPLaplaceAMVP_def, satisfiesEllipticAMVP_def]
    refine and_congr ?_ ?_ <;>
      refine forall₂_congr fun x hx ↦ forall₄_congr fun φ _ _ _ ↦ exists_congr fun g ↦
        and_congr_right fun _ ↦ eventually_congr (Filter.Eventually.of_forall fun ε ↦ ?_)
    · rw [variableCoeffPLaplaceAMVPRHS_eq_doublePhase hp (haTilde_ge x hx) φ ε]
    · rw [variableCoeffPLaplaceAMVPRHS_eq_doublePhase hp (haTilde_ge x hx) φ ε]
  exact hvisc.trans (hmain.trans hamvp.symm)

private lemma isLittleO_variableCoeffAMVPRHS_add_op (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p)
    {aTilde_val : ℝ} (ha_pos : 0 < aTilde_val) {daTilde : EuclideanSpace ℝ (Fin N)}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hφ : ContDiffAt ℝ 2 φ x) (hgrad : ∇ φ x ≠ 0) :
    (fun ε ↦ variableCoeffPLaplaceAMVPRHS p aTilde_val daTilde φ x ε +
      (ε ^ 2 / (2 * ((N : ℝ) + p) * aTilde_val)) *
        variableCoeffPLaplaceOp p aTilde_val daTilde φ x) =o[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ 2 := by
  have hNp_ne : (N : ℝ) + p ≠ 0 := by positivity
  have hNp2_ne : (N : ℝ) + 2 ≠ 0 := by positivity
  have ha_ne : aTilde_val ≠ 0 := ha_pos.ne'
  refine (isLittleO_combined_elliptic_remainders hN hφ hgrad (alphaParam N p) (betaParam N p)
    (1 / (4 * ((N : ℝ) + p) * aTilde_val)) (v := daTilde)).congr'
    (Filter.Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [variableCoeffPLaplaceAMVPRHS_def, variableCoeffPLaplaceOp_def, alphaParam_def,
    betaParam_def, real_inner_comm (∇ φ x) daTilde]
  field_simp [hNp_ne, hNp2_ne, ha_ne]
  ring

/-- Positive-coefficient extension for the variable-coefficient $p$-Laplace equation: for
$1 < p < \infty$, strictly positive coefficient $\tilde{a}(x) > 0$, and $u \in C(\Omega)$ on an
open domain $\Omega \subset \mathbb{R}^N$ ($N \ge 1$), $u$ is an expanded-operator viscosity
solution of $-\mathrm{div}(\tilde{a}(x)|\nabla u|^{p-2}\nabla u) = 0$ in $\Omega$ if and only if
$u$ satisfies the variable-coefficient $p$-Laplace asymptotic mean value formula in the viscosity
sense. -/
theorem isVariableCoeffPLaplaceViscositySolution_iff_amvp_of_pos (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {p : ℝ} (hp : 1 < p)
    {aTilde : EuclideanSpace ℝ (Fin N) → ℝ} (haTilde_pos : ∀ x ∈ Ω, 0 < aTilde x)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContinuousOn u Ω) :
    IsVariableCoeffPLaplaceViscositySolution Ω p aTilde u ↔
      SatisfiesVariableCoeffPLaplaceAMVP Ω p aTilde u := by
  rw [isVariableCoeffPLaplaceViscositySolution_def, satisfiesVariableCoeffPLaplaceAMVP_def]
  exact viscosity_iff_amvp_of_pointwise hΩ hu
    (fun φ x ↦ variableCoeffPLaplaceOp p (aTilde x) (∇ aTilde x) φ x)
    (fun φ x ε ↦ variableCoeffPLaplaceAMVPRHS p (aTilde x) (∇ aTilde x) φ x ε)
    fun x hx φ hφ_at hgrad ↦
      ⟨2 * ((N : ℝ) + p) * aTilde x,
        mul_pos (mul_pos zero_lt_two (by positivity)) (haTilde_pos x hx),
        isLittleO_variableCoeffAMVPRHS_add_op hN hp (haTilde_pos x hx) hφ_at hgrad⟩

/-- For $1 < p < \infty$, $\tilde{a} \in C^1(\Omega)$ with $\tilde{a}(x) \ge 1$, and
$u \in C(\Omega)$ on an open domain $\Omega \subset \mathbb{R}^N$ ($N \ge 1$), $u$ is a
divergence-form flux viscosity solution of
$-\mathrm{div}(\tilde{a}(x)|\nabla u|^{p-2}\nabla u) = 0$ in $\Omega$ if and only if $u$ satisfies
the variable-coefficient $p$-Laplace asymptotic mean value formula in the viscosity sense. -/
theorem isVariableCoeffPLaplaceFluxViscositySolution_iff_amvp (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {p : ℝ} (hp : 1 < p)
    {aTilde : EuclideanSpace ℝ (Fin N) → ℝ} (haTilde_c1 : ContDiffOn ℝ 1 aTilde Ω)
    (haTilde_ge : ∀ x ∈ Ω, 1 ≤ aTilde x)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContinuousOn u Ω) :
    IsVariableCoeffPLaplaceFluxViscositySolution Ω p aTilde u ↔
      SatisfiesVariableCoeffPLaplaceAMVP Ω p aTilde u :=
  (isVariableCoeffPLaplaceFluxViscositySolution_iff hΩ p haTilde_c1 u).trans
    (isVariableCoeffPLaplaceViscositySolution_iff_amvp hN hΩ hp haTilde_ge hu)

/-- For $1 < p < \infty$, $\tilde{a} \in C^1(\Omega)$ with $\tilde{a}(x) > 0$, and
$u \in C(\Omega)$ on an open domain $\Omega \subset \mathbb{R}^N$ ($N \ge 1$), $u$ is a
divergence-form flux viscosity solution of
$-\mathrm{div}(\tilde{a}(x)|\nabla u|^{p-2}\nabla u) = 0$ in $\Omega$ if and only if $u$ satisfies
the variable-coefficient $p$-Laplace asymptotic mean value formula in the viscosity sense. -/
theorem isVariableCoeffPLaplaceFluxViscositySolution_iff_amvp_of_pos (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {p : ℝ} (hp : 1 < p)
    {aTilde : EuclideanSpace ℝ (Fin N) → ℝ} (haTilde_c1 : ContDiffOn ℝ 1 aTilde Ω)
    (haTilde_pos : ∀ x ∈ Ω, 0 < aTilde x)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContinuousOn u Ω) :
    IsVariableCoeffPLaplaceFluxViscositySolution Ω p aTilde u ↔
      SatisfiesVariableCoeffPLaplaceAMVP Ω p aTilde u :=
  (isVariableCoeffPLaplaceFluxViscositySolution_iff hΩ p haTilde_c1 u).trans
    (isVariableCoeffPLaplaceViscositySolution_iff_amvp_of_pos hN hΩ hp haTilde_pos hu)

end VariableCoeffPLaplaceCorollary

/-! ### Variable-Exponent $p(x)$-Laplace Equation -/

section VariableExponentPLaplaceMain

variable {N : ℕ}

private lemma isLittleO_variableExponentAMVPRHS_add_op (hN : 1 ≤ N)
    {p : EuclideanSpace ℝ (Fin N) → ℝ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hp_gt : 1 < p x)
    (hφ : ContDiffAt ℝ 2 φ x) (hgrad : ∇ φ x ≠ 0) :
    (fun ε ↦ variableExponentAMVPRHS p φ x ε +
      (ε ^ 2 / (2 * ((N : ℝ) + p x))) * variableExponentPLaplaceOp p φ x) =o[𝓝[>] (0 : ℝ)]
        fun ε ↦ ε ^ 2 := by
  have hNp_ne : (N : ℝ) + p x ≠ 0 := by positivity
  have hNp2_ne : (N : ℝ) + 2 ≠ 0 := by positivity
  refine (isLittleO_combined_elliptic_remainders hN hφ hgrad (alphaParam N (p x))
    (betaParam N (p x)) (Real.log ‖∇ φ x‖ / (4 * ((N : ℝ) + p x))) (v := ∇ p x)).congr'
    (Filter.Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [variableExponentAMVPRHS_def, variableExponentPLaplaceOp_def, alphaParam_def,
    betaParam_def, real_inner_comm (∇ φ x) (∇ p x)]
  field_simp [hNp_ne, hNp2_ne]
  ring

/-- For an exponent $1 < p(x) < \infty$ and $u \in C(\Omega)$ on an open domain
$\Omega \subset \mathbb{R}^N$ ($N \ge 1$), $u$ is an expanded-operator viscosity solution of
$-\mathrm{div}(|\nabla u|^{p(x)-2}\nabla u) = 0$ in $\Omega$ if and only if $u$ satisfies the
$p(x)$-Laplace asymptotic mean value formula in the viscosity sense. -/
theorem isVariableExponentPLaplaceViscositySolution_iff_amvp (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {p : EuclideanSpace ℝ (Fin N) → ℝ} (hp_gt : ∀ x ∈ Ω, 1 < p x)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContinuousOn u Ω) :
    IsVariableExponentPLaplaceViscositySolution Ω p u ↔
      SatisfiesVariableExponentAMVP Ω p u := by
  rw [isVariableExponentPLaplaceViscositySolution_def, satisfiesVariableExponentAMVP_def]
  exact viscosity_iff_amvp_of_pointwise hΩ hu
    (fun φ x ↦ variableExponentPLaplaceOp p φ x)
    (fun φ x ε ↦ variableExponentAMVPRHS p φ x ε)
    fun x hx φ hφ_at hgrad ↦
      ⟨2 * ((N : ℝ) + p x),
        mul_pos zero_lt_two (by linarith [hp_gt x hx]),
        isLittleO_variableExponentAMVPRHS_add_op hN (hp_gt x hx) hφ_at hgrad⟩

/-- For $p \in C^1(\Omega)$ with $1 < p(x) < \infty$ and $u \in C(\Omega)$ on an open domain
$\Omega \subset \mathbb{R}^N$ ($N \ge 1$), $u$ is a divergence-form flux viscosity solution of
$-\mathrm{div}(|\nabla u|^{p(x)-2}\nabla u) = 0$ in $\Omega$ if and only if $u$ satisfies the
$p(x)$-Laplace asymptotic mean value formula in the viscosity sense. -/
theorem isVariableExponentPLaplaceFluxViscositySolution_iff_amvp (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {p : EuclideanSpace ℝ (Fin N) → ℝ} (hp_c1 : ContDiffOn ℝ 1 p Ω)
    (hp_gt : ∀ x ∈ Ω, 1 < p x) {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContinuousOn u Ω) :
    IsVariableExponentPLaplaceFluxViscositySolution Ω p u ↔
      SatisfiesVariableExponentAMVP Ω p u :=
  (isVariableExponentPLaplaceFluxViscositySolution_iff hΩ hp_c1 u).trans
    (isVariableExponentPLaplaceViscositySolution_iff_amvp hN hΩ hp_gt hu)

end VariableExponentPLaplaceMain

/-! ### Non-Vacuity Witnesses on the Planar Unit Ball -/

section NonVacuity

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def witnessDomain : Set Plane := Metric.ball (0 : Plane) 1
private def witnessU (x : Plane) : ℝ := x 0
private def witnessCoeff (x : Plane) : ℝ := 1 + x 1 ^ 2
private def witnessExp (x : Plane) : ℝ := 2 + x 1 ^ 2

private lemma witnessU_contDiff : ContDiff ℝ ⊤ witnessU :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff

private lemma witnessU_gradient (x : Plane) :
    ∇ witnessU x = EuclideanSpace.single 0 1 := by
  have hfderiv : HasFDerivAt witnessU
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap.hasFDerivAt
  apply (InnerProductSpace.toDual ℝ Plane).injective
  rw [toDual_gradient, hfderiv.fderiv]
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

private lemma witnessU_hessianOperator (x : Plane) :
    TauCeti.hessianOperator witnessU x = 0 := by
  rw [← TauCeti.fderiv_gradient,
    show (∇ witnessU) = Function.const Plane (EuclideanSpace.single 0 (1 : ℝ)) from
      funext witnessU_gradient,
    fderiv_const]
  simp

private lemma witnessCoeff_gradient (x : Plane) :
    ∇ witnessCoeff x = (2 * x 1) • EuclideanSpace.single 1 1 := by
  let proj1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap
  have hsq : HasFDerivAt (fun y : Plane ↦ proj1 y ^ 2)
      (((2 : ℕ) • proj1 x ^ (2 - 1)) • proj1) x :=
    proj1.hasFDerivAt.pow 2
  have hfderiv : HasFDerivAt witnessCoeff (((2 : ℕ) • proj1 x ^ (2 - 1)) • proj1) x :=
    hsq.const_add (1 : ℝ)
  apply (InnerProductSpace.toDual ℝ Plane).injective
  rw [toDual_gradient, hfderiv.fderiv]
  ext v
  simp [proj1, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

private lemma witnessExp_gradient (x : Plane) :
    ∇ witnessExp x = (2 * x 1) • EuclideanSpace.single 1 1 := by
  apply (InnerProductSpace.toDual ℝ Plane).injective
  have hfun : witnessExp = fun y : Plane ↦ witnessCoeff y + 1 := by
    ext y; simp [witnessExp, witnessCoeff]; ring
  rw [hfun, toDual_gradient, fderiv_add_const, ← toDual_gradient, witnessCoeff_gradient]

private lemma witnessCoeff_inner_witnessU (x : Plane) :
    ⟪∇ witnessCoeff x, ∇ witnessU x⟫_ℝ = 0 := by
  rw [witnessCoeff_gradient, witnessU_gradient, real_inner_smul_left,
    EuclideanSpace.inner_single_left]
  simp

private lemma witnessExp_inner_witnessU (x : Plane) :
    ⟪∇ witnessExp x, ∇ witnessU x⟫_ℝ = 0 := by
  rw [witnessExp_gradient, witnessU_gradient, real_inner_smul_left,
    EuclideanSpace.inner_single_left]
  simp

private lemma planar_laplacian_eq_sum_hessian (φ : Plane → ℝ) (x : Plane) :
    Δ φ x = ∑ i : Fin 2, ⟪TauCeti.hessianOperator φ x (EuclideanSpace.basisFun (Fin 2) ℝ i),
      EuclideanSpace.basisFun (Fin 2) ℝ i⟫_ℝ := by
  rw [congrFun
    (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
      (EuclideanSpace.basisFun (Fin 2) ℝ)) x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← TauCeti.inner_hessianOperator_left]

private lemma witnessU_touchesFromBelow_operators {x : Plane} (hx : x ∈ witnessDomain)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ 2 φ witnessDomain)
    (htouch : TauCeti.PDE.StrictTouchesFromBelowOn witnessDomain witnessU φ x) :
    ∇ φ x = ∇ witnessU x ∧ EllipticPDE.normalizedInfinityLaplacian φ x ≤ 0 ∧ Δ φ x ≤ 0 := by
  have hΩ : IsOpen witnessDomain := Metric.isOpen_ball
  have hφ_at : ContDiffAt ℝ 2 φ x := hφ.contDiffAt (hΩ.mem_nhds hx)
  have hu_at : ContDiffAt ℝ 2 witnessU x := (witnessU_contDiff.of_le le_top).contDiffAt
  have hq := TauCeti.PDE.mem_lowerSemijet_of_touchesFromBelowOn hφ_at htouch.touchesFromBelowOn
  obtain ⟨hgrad_eq, hhess_le⟩ :=
    TauCeti.PDE.eq_gradient_and_hessianOperator_le_of_mem_lowerSemijet hΩ hu_at hq
  have hquad : ∀ v : Plane, ⟪TauCeti.hessianOperator φ x v, v⟫_ℝ ≤ 0 := fun v ↦ by
    have h0 := hhess_le v; rw [witnessU_hessianOperator x, zero_apply, inner_zero_left] at h0
    exact h0
  refine ⟨hgrad_eq, ?_, ?_⟩
  · rw [EllipticPDE.normalizedInfinityLaplacian_def, TauCeti.PDE.infinityLaplacian_def,
      div_eq_inv_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sq_nonneg _)) (hquad _)
  · rw [planar_laplacian_eq_sum_hessian]; exact Finset.sum_nonpos fun i _ ↦ hquad _

private lemma witnessU_touchesFromAbove_operators {x : Plane} (hx : x ∈ witnessDomain)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ 2 φ witnessDomain)
    (htouch : TauCeti.PDE.StrictTouchesFromAboveOn witnessDomain witnessU φ x) :
    ∇ φ x = ∇ witnessU x ∧ 0 ≤ EllipticPDE.normalizedInfinityLaplacian φ x ∧ 0 ≤ Δ φ x := by
  have hΩ : IsOpen witnessDomain := Metric.isOpen_ball
  have hφ_at : ContDiffAt ℝ 2 φ x := hφ.contDiffAt (hΩ.mem_nhds hx)
  have hu_at : ContDiffAt ℝ 2 witnessU x := (witnessU_contDiff.of_le le_top).contDiffAt
  have hq := TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hφ_at htouch.touchesFromAboveOn
  obtain ⟨hgrad_eq, hhess_ge⟩ :=
    TauCeti.PDE.eq_gradient_and_le_hessianOperator_of_mem_upperSemijet hΩ hu_at hq
  have hquad : ∀ v : Plane, 0 ≤ ⟪TauCeti.hessianOperator φ x v, v⟫_ℝ := fun v ↦ by
    have h0 := hhess_ge v; rw [witnessU_hessianOperator x, zero_apply, inner_zero_left] at h0
    exact h0
  refine ⟨hgrad_eq, ?_, ?_⟩
  · rw [EllipticPDE.normalizedInfinityLaplacian_def, TauCeti.PDE.infinityLaplacian_def,
      div_eq_inv_mul]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hquad _)
  · rw [planar_laplacian_eq_sum_hessian]; exact Finset.sum_nonneg fun i _ ↦ hquad _

/-- Non-vacuity witness on the open unit ball in $\mathbb{R}^2$ ($N = 2$, $p = 2$, $q = 3$)
with non-constant solution $u(x) = x_0$, non-constant coefficient $a(x) = 1 + x_1^2$, and
non-constant exponent $p(x) = 2 + x_1^2$: all hypotheses and conclusions of the expanded-operator,
flux-divergence, and asymptotic mean value characterizations hold jointly. -/
theorem nonvacuity_planar_unitBall_witnesses :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let a : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 + x 1 ^ 2
    let pVar : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 + x 1 ^ 2
    IsOpen Ω ∧ (∃ x ∈ Ω, ∃ y ∈ Ω, u x ≠ u y) ∧ (∃ x ∈ Ω, ∃ y ∈ Ω, a x ≠ a y) ∧
    IsEllipticDoublePhaseViscositySolution Ω 2 3 a u ∧
    IsEllipticDoublePhaseFluxViscositySolution Ω 2 3 a u ∧ SatisfiesEllipticAMVP Ω 2 3 a u ∧
    IsPLaplaceViscositySolution Ω 2 u ∧ IsPLaplaceFluxViscositySolution Ω 2 u ∧
    SatisfiesPLaplaceAMVP Ω 2 u ∧
    IsVariableCoeffPLaplaceViscositySolution Ω 2 a u ∧
    IsVariableCoeffPLaplaceFluxViscositySolution Ω 2 a u ∧
    SatisfiesVariableCoeffPLaplaceAMVP Ω 2 a u ∧
    IsVariableExponentPLaplaceViscositySolution Ω pVar u ∧
    IsVariableExponentPLaplaceFluxViscositySolution Ω pVar u ∧
    SatisfiesVariableExponentAMVP Ω pVar u := by
  have hΩ : IsOpen witnessDomain := Metric.isOpen_ball
  have hu_cont : ContinuousOn witnessU witnessDomain :=
    witnessU_contDiff.continuous.continuousOn
  have ha_c1 : ContDiffOn ℝ 1 witnessCoeff witnessDomain :=
    (contDiff_const.add
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff).pow 2)).contDiffOn.of_le le_top
  have ha_ge : ∀ x ∈ witnessDomain, 1 ≤ witnessCoeff x := fun x _ ↦ by
    dsimp only [witnessCoeff]; nlinarith [sq_nonneg (x 1)]
  have ha_nonneg : ∀ x ∈ witnessDomain, 0 ≤ witnessCoeff x := fun x hx ↦ by
    linarith [ha_ge x hx]
  have hp_c1 : ContDiffOn ℝ 1 witnessExp witnessDomain :=
    (contDiff_const.add
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff).pow 2)).contDiffOn.of_le le_top
  have hp_gt : ∀ x ∈ witnessDomain, 1 < witnessExp x := fun x _ ↦ by
    dsimp only [witnessExp]; nlinarith [sq_nonneg (x 1)]
  have h0_mem : (0 : Plane) ∈ witnessDomain := Metric.mem_ball_self zero_lt_one
  have he0_mem : ((1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) ∈ witnessDomain := by
    rw [witnessDomain, Metric.mem_ball, dist_zero_right, norm_smul, PiLp.norm_single]; norm_num
  have he1_mem : ((1 / 2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)) ∈ witnessDomain := by
    rw [witnessDomain, Metric.mem_ball, dist_zero_right, norm_smul, PiLp.norm_single]; norm_num
  have hu_nonconst : ∃ x ∈ witnessDomain, ∃ y ∈ witnessDomain, witnessU x ≠ witnessU y :=
    ⟨0, h0_mem, (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ), he0_mem, by simp [witnessU]⟩
  have ha_nonconst :
      ∃ x ∈ witnessDomain, ∃ y ∈ witnessDomain, witnessCoeff x ≠ witnessCoeff y :=
    ⟨0, h0_mem, (1 / 2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ), he1_mem, by simp [witnessCoeff]⟩
  have hdp_sol :
      IsEllipticDoublePhaseViscositySolution witnessDomain 2 3 witnessCoeff witnessU := by
    rw [isEllipticDoublePhaseViscositySolution_def,
      isEllipticDoublePhaseViscositySupersolution_def,
      isEllipticDoublePhaseViscositySubsolution_def]
    refine ⟨⟨hu_cont.lowerSemicontinuousOn, ?_⟩, ⟨hu_cont.upperSemicontinuousOn, ?_⟩⟩
    · intro x hx φ hφ htouch _
      obtain ⟨hgrad, hinf, hlap⟩ := witnessU_touchesFromBelow_operators hx hφ htouch
      rw [ellipticDoublePhaseOp_def, hgrad, witnessCoeff_inner_witnessU]
      have hrpow : 0 ≤ ‖∇ witnessU x‖ ^ ((3 : ℝ) - 2) := Real.rpow_nonneg (norm_nonneg _) _
      have hterm2 : 0 ≤ witnessCoeff x * ‖∇ witnessU x‖ ^ ((3 : ℝ) - 2) *
          (-(((3 : ℝ) - 2) * EllipticPDE.normalizedInfinityLaplacian φ x + Δ φ x)) :=
        mul_nonneg (mul_nonneg (ha_nonneg x hx) hrpow) (by linarith)
      linarith
    · intro x hx φ hφ htouch _
      obtain ⟨hgrad, hinf, hlap⟩ := witnessU_touchesFromAbove_operators hx hφ htouch
      rw [ellipticDoublePhaseOp_def, hgrad, witnessCoeff_inner_witnessU]
      have hrpow : 0 ≤ ‖∇ witnessU x‖ ^ ((3 : ℝ) - 2) := Real.rpow_nonneg (norm_nonneg _) _
      have hterm2 : 0 ≤ witnessCoeff x * ‖∇ witnessU x‖ ^ ((3 : ℝ) - 2) *
          (((3 : ℝ) - 2) * EllipticPDE.normalizedInfinityLaplacian φ x + Δ φ x) :=
        mul_nonneg (mul_nonneg (ha_nonneg x hx) hrpow) (by linarith)
      linarith
  have hplap_sol : IsPLaplaceViscositySolution witnessDomain 2 witnessU := by
    rw [isPLaplaceViscositySolution_def]
    refine ⟨⟨hu_cont.lowerSemicontinuousOn, ?_⟩, ⟨hu_cont.upperSemicontinuousOn, ?_⟩⟩
    · intro x hx φ hφ htouch _
      obtain ⟨_, _, hlap⟩ := witnessU_touchesFromBelow_operators hx hφ htouch
      rw [pLaplaceOp_def]; linarith
    · intro x hx φ hφ htouch _
      obtain ⟨_, _, hlap⟩ := witnessU_touchesFromAbove_operators hx hφ htouch
      rw [pLaplaceOp_def]; linarith
  have hvc_sol :
      IsVariableCoeffPLaplaceViscositySolution witnessDomain 2 witnessCoeff witnessU := by
    rw [isVariableCoeffPLaplaceViscositySolution_def]
    refine ⟨⟨hu_cont.lowerSemicontinuousOn, ?_⟩, ⟨hu_cont.upperSemicontinuousOn, ?_⟩⟩
    · intro x hx φ hφ htouch _
      obtain ⟨hgrad, _, hlap⟩ := witnessU_touchesFromBelow_operators hx hφ htouch
      rw [variableCoeffPLaplaceOp_def, hgrad, witnessCoeff_inner_witnessU]
      nlinarith [ha_nonneg x hx]
    · intro x hx φ hφ htouch _
      obtain ⟨hgrad, _, hlap⟩ := witnessU_touchesFromAbove_operators hx hφ htouch
      rw [variableCoeffPLaplaceOp_def, hgrad, witnessCoeff_inner_witnessU]
      nlinarith [ha_nonneg x hx]
  have hve_sol :
      IsVariableExponentPLaplaceViscositySolution witnessDomain witnessExp witnessU := by
    rw [isVariableExponentPLaplaceViscositySolution_def]
    refine ⟨⟨hu_cont.lowerSemicontinuousOn, ?_⟩, ⟨hu_cont.upperSemicontinuousOn, ?_⟩⟩
    · intro x hx φ hφ htouch _
      obtain ⟨hgrad, hinf, hlap⟩ := witnessU_touchesFromBelow_operators hx hφ htouch
      rw [variableExponentPLaplaceOp_def, hgrad, witnessExp_inner_witnessU]
      have hp2 : 0 ≤ witnessExp x - 2 := by dsimp only [witnessExp]; nlinarith [sq_nonneg (x 1)]
      nlinarith
    · intro x hx φ hφ htouch _
      obtain ⟨hgrad, hinf, hlap⟩ := witnessU_touchesFromAbove_operators hx hφ htouch
      rw [variableExponentPLaplaceOp_def, hgrad, witnessExp_inner_witnessU]
      have hp2 : 0 ≤ witnessExp x - 2 := by dsimp only [witnessExp]; nlinarith [sq_nonneg (x 1)]
      nlinarith
  exact ⟨hΩ, hu_nonconst, ha_nonconst, hdp_sol,
    (isEllipticDoublePhaseFluxViscositySolution_iff hΩ 2 3 ha_c1 witnessU).mpr hdp_sol,
    (isEllipticDoublePhaseViscositySolution_iff_amvp (by omega) hΩ (by norm_num) (by norm_num)
      ha_nonneg hu_cont).mp hdp_sol,
    hplap_sol, (isPLaplaceFluxViscositySolution_iff hΩ 2 witnessU).mpr hplap_sol,
    (isPLaplaceViscositySolution_iff_amvp (by omega) hΩ (by norm_num) hu_cont).mp hplap_sol,
    hvc_sol, (isVariableCoeffPLaplaceFluxViscositySolution_iff hΩ 2 ha_c1 witnessU).mpr hvc_sol,
    (isVariableCoeffPLaplaceViscositySolution_iff_amvp (by omega) hΩ (by norm_num) ha_ge
      hu_cont).mp hvc_sol,
    hve_sol, (isVariableExponentPLaplaceFluxViscositySolution_iff hΩ hp_c1 witnessU).mpr hve_sol,
    (isVariableExponentPLaplaceViscositySolution_iff_amvp (by omega) hΩ hp_gt
      hu_cont).mp hve_sol⟩

end NonVacuity

end Papers.arxiv_2211_16003
