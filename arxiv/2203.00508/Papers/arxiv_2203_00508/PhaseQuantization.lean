module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong Tian, Zhengchuan Chen, Min Wang,
   Yunjian Jia, Wanli Wen, "Reconfigurable Intelligent Surface-Aided Spectrum Sharing Coexisting
   with Multiple Primary Networks", arXiv:2203.00508 (v2), https://arxiv.org/abs/2203.00508.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2203_00508.SystemModel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Discrete Phase Quantization and NPSP Algorithm

Formalizes Section IV ("The Practical Consideration for the RIS") of Tian et al.
(`arXiv:2203.00508v2`):

1. **Discrete phase quantization P5 and variable splitting P6**: candidate discrete phase set
   `discretePhaseCandidateSet`, P5 feasible set `p5FeasibleSet`, P5/P6 objectives
   `p5Objective` and `p6Objective`, and exact optimality equivalence `p5_equiv_p6` under
   the splitting constraint `\mathbf{b} = \bm{\theta}_d`.
2. **Augmented Lagrangian, dual problem, and subproblem minimizers**: augmented Lagrangian
   `npspLagrangian` (`\mathcal{G}`), interference-split Lagrangian `npspSplitLagrangian`,
   dual function `npspDual` (`\mathcal{L}`) with lower bound `npspLagrangian_bddBelow` and weak
   duality `npspDual_le_p6Optimal`, positive-real denominator invariance
   `complex_arg_div_pos_real`, coordinatewise decoupling `npsp_theta_subproblem_coord_identity`,
   discrete phase minimizers `npsp_theta_subproblem_minimizer` and
   `npspThetaUpdate_splitLagrangian_minimizer`, closed-form `\mathbf{b}`-minimizers
   `npsp_b_unpenalized_minimizer` and `npsp_b_penalized_minimizer` via positive definiteness of
   `npspQuadMatrix` (`npspQuadMatrix_posDef`), and counterexamples
   `npsp_theta_unsplit_erratum_witness`, `npsp_euclid_angle_erratum_witness`, and
   `npsp_eq19_erratum_witness`.
3. **Nearest Point Searching with Penalty (NPSP) Algorithm 2**: algorithm state `NpspState`,
   step transition `npspStep`, iteration trajectory `npspRun`, feasibility invariant
   `npspRun_feasible_of_lt_top`, objective monotonicity `npspRun_monotone`, and threshold
   guarantee `npspRun_threshold`.

## Main declarations

* `Papers.arxiv_2203_00508.discretePhaseCandidateSet`,
  `Papers.arxiv_2203_00508.p5FeasibleSet`,
  `Papers.arxiv_2203_00508.p5Objective`,
  `Papers.arxiv_2203_00508.p6Objective`,
  `Papers.arxiv_2203_00508.p5_equiv_p6`
* `Papers.arxiv_2203_00508.npspLagrangian`,
  `Papers.arxiv_2203_00508.npspSplitLagrangian`,
  `Papers.arxiv_2203_00508.npspDual`,
  `Papers.arxiv_2203_00508.npspLagrangian_bddBelow`,
  `Papers.arxiv_2203_00508.npspDual_le_p6Optimal`,
  `Papers.arxiv_2203_00508.complex_arg_div_pos_real`,
  `Papers.arxiv_2203_00508.npsp_theta_subproblem_coord_identity`,
  `Papers.arxiv_2203_00508.npsp_theta_subproblem_minimizer`,
  `Papers.arxiv_2203_00508.npspThetaUpdate_splitLagrangian_minimizer`,
  `Papers.arxiv_2203_00508.npsp_b_unpenalized_minimizer`,
  `Papers.arxiv_2203_00508.npspQuadMatrix`,
  `Papers.arxiv_2203_00508.npspQuadMatrix_posDef`,
  `Papers.arxiv_2203_00508.npsp_b_penalized_minimizer`,
  `Papers.arxiv_2203_00508.npsp_theta_unsplit_erratum_witness`,
  `Papers.arxiv_2203_00508.npsp_euclid_angle_erratum_witness`,
  `Papers.arxiv_2203_00508.npsp_eq19_erratum_witness`
* `Papers.arxiv_2203_00508.NpspState`,
  `Papers.arxiv_2203_00508.npspStep`,
  `Papers.arxiv_2203_00508.npspRun`,
  `Papers.arxiv_2203_00508.npspRun_feasible_of_lt_top`,
  `Papers.arxiv_2203_00508.npspRun_monotone`,
  `Papers.arxiv_2203_00508.npspRun_threshold`

## Source correspondence

* `RISSS_arx_tz.tex` lines 282–381: problem P5 (–, eq. (13)),
  variable splitting P6 (, eq. (14)), augmented Lagrangian (,
  eq. (15)), dual problem (, eq. (16)), parameter updates
  (–, eqs. (16a)–(16d)), angle invariance, closed-form updates ( eq. (18),
   eq. (19)), and NPSP Algorithm 2.

## Formalization Notes

* **Dimension clash (`N + 1` vs `N`)**: `RISSS_arx_tz.tex` lines 288, 308, and 321 write the
  `(N + 1) × M` matrix `\hat{\mathbf{H}}_{s,j}` (and line 321 omits the conjugate transpose on
  `\bm{\theta}_d^{(k+1)}`) alongside `N`-dimensional vectors `\bm{\theta}_d, \mathbf{b},`
  `\bm{\lambda}`, whereas lines 336–354 use `N × M` matrices `\mathbf{H}_{s,j}`. We unify
  Section IV on `N × M` matrices `H_sj`.
* **Unsplit `\bm{\theta}_d` interference in eqs. (15), (16a), and (17)**: eq. (15)
  (, line 308) places the interference penalty on `\bm{\theta}_d`, coupling
  coordinates when `w_j > 0`, while eq. (17) (, lines 336–341) treats
  `\sum_j w_j (\mathbf{H}_{s,j}\mathbf{v}_s)(\mathbf{H}_{s,j}\mathbf{v}_s)^H` as a scalar
  multiple of `\mathbf{I}_N`. Thus `npspThetaUpdate` does not minimize `npspLagrangian`
  (`npsp_theta_unsplit_erratum_witness`), but instead minimizes `npspSplitLagrangian`
  (`npspThetaUpdate_splitLagrangian_minimizer`), matching `\mathbf{Y}` in
  `npsp_b_penalized_minimizer`.
* **Indicator typo in eq. (15)**: `RISSS_arx_tz.tex` line 311 defines `\mathcal{I}_n(x) = 1`
  rather than `0` on the discrete candidate set (shifting `\mathcal{G}` by `N`). Restricting
  to `discretePhaseCandidateSet` (`0` on support) yields weak duality `npspDual_le_p6Optimal`.
* **Euclidean vs circular angle distance in eq. (18)**: `RISSS_arx_tz.tex` line 344 minimizes
  `\|\bm{\varphi} - \angle(\mathbf{b}^{(k)} +`
  `\bm{\lambda}^{(k)}/\mu)\|` in `\mathbb{R}^N`, which disagrees with maximizing
  `\cos(\varphi_n - \arg(\cdot))` across the `\pm\pi` branch cut; see
  `npsp_euclid_angle_erratum_witness`.
* **Multiplier sign and index in eq. (19)**: `RISSS_arx_tz.tex` line 350
  prints `\mathbf{b}^{(k+1)} = \mathbf{Y}^{-1}(2\bar{\bm{\theta}} + \mu\bm{\theta}_d^{(k+1)} +`
  `\bm{\lambda}^{(k+1)})` rather than `-\bm{\lambda}^{(k)}`; differentiating
  `\mathrm{Re}(\bm{\lambda}^H(\mathbf{b} - \bm{\theta}_d))` yields `-\bm{\lambda}^{(k)}`
  (`npsp_b_penalized_minimizer`, `npsp_eq19_erratum_witness`).
-/

namespace Papers.arxiv_2203_00508

open scoped BigOperators Matrix ComplexOrder

public section

/-! ### Discrete Phase Quantization P5 and Variable Splitting P6 -/

/-- Candidate set of discrete-phase RIS vectors `\bm{\theta}_d \in \mathbb{C}^N` whose `n`-th
entry has modulus `|[\bar{\bm{\theta}}]_n|` and phase in the quantization codebook `\Phi`. -/
def discretePhaseCandidateSet {N : ℕ}
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) :
    Set (EuclideanSpace ℂ (Fin N)) :=
  {θ_d | ∀ n : Fin N, ∃ φ ∈ Φ, θ_d n = (‖θ_bar n‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))}

theorem discretePhaseCandidateSet_def {N : ℕ}
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) :
    discretePhaseCandidateSet θ_bar Φ =
      {θ_d | ∀ n : Fin N, ∃ φ ∈ Φ,
        θ_d n = (‖θ_bar n‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))} := by exact rfl

@[simp]
theorem mem_discretePhaseCandidateSet_iff {N : ℕ}
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) (θ_d : EuclideanSpace ℂ (Fin N)) :
    θ_d ∈ discretePhaseCandidateSet θ_bar Φ ↔
      ∀ n : Fin N, ∃ φ ∈ Φ, θ_d n = (‖θ_bar n‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
  exact Iff.rfl

/-- Feasible set of problem P5 (–): discrete-phase RIS vectors
satisfying all primary-user interference thresholds `\overline{\Gamma}_j`. -/
def p5FeasibleSet {J N M : ℕ}
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) : Set (EuclideanSpace ℂ (Fin N)) :=
  {θ_d ∈ discretePhaseCandidateSet θ_bar Φ |
    ∀ j : Fin J, ‖star θ_d ⬝ᵥ (H_sj j *ᵥ v_s)‖ ^ 2 ≤ Γ_bar j}

theorem p5FeasibleSet_def {J N M : ℕ}
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) :
    p5FeasibleSet θ_bar Φ H_sj Γ_bar v_s =
      {θ_d ∈ discretePhaseCandidateSet θ_bar Φ |
        ∀ j : Fin J, ‖star θ_d ⬝ᵥ (H_sj j *ᵥ v_s)‖ ^ 2 ≤ Γ_bar j} := by exact rfl

@[simp]
theorem mem_p5FeasibleSet_iff {J N M : ℕ}
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) (θ_d : EuclideanSpace ℂ (Fin N)) :
    θ_d ∈ p5FeasibleSet θ_bar Φ H_sj Γ_bar v_s ↔
      θ_d ∈ discretePhaseCandidateSet θ_bar Φ ∧
        ∀ j : Fin J, ‖star θ_d ⬝ᵥ (H_sj j *ᵥ v_s)‖ ^ 2 ≤ Γ_bar j := by
  exact Iff.rfl

/-- Quantization distortion objective `\|\bar{\bm{\theta}} - \bm{\theta}_d\|^2` in problem P5. -/
noncomputable def p5Objective {N : ℕ} (θ_bar θ_d : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ‖θ_bar - θ_d‖ ^ 2

theorem p5Objective_def {N : ℕ} (θ_bar θ_d : EuclideanSpace ℂ (Fin N)) :
    p5Objective θ_bar θ_d = ‖θ_bar - θ_d‖ ^ 2 := by exact rfl

/-- Variable-splitting objective
`\|\bar{\bm{\theta}} - \mathbf{b}\|^2 + (\mu / 2) \|\mathbf{b} - \bm{\theta}_d\|^2`
in problem P6. -/
noncomputable def p6Objective {N : ℕ} (μ : ℝ)
    (θ_bar b θ_d : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ‖θ_bar - b‖ ^ 2 + (μ / 2) * ‖b - θ_d‖ ^ 2

theorem p6Objective_def {N : ℕ} (μ : ℝ)
    (θ_bar b θ_d : EuclideanSpace ℂ (Fin N)) :
    p6Objective μ θ_bar b θ_d = ‖θ_bar - b‖ ^ 2 + (μ / 2) * ‖b - θ_d‖ ^ 2 := by exact rfl

/-- On the splitting diagonal `\mathbf{b} = \bm{\theta}_d`, the P6 objective equals the P5
objective identically for every penalty parameter `\mu`. -/
theorem p6Objective_diag {N : ℕ} (μ : ℝ) (θ_bar θ_d : EuclideanSpace ℂ (Fin N)) :
    p6Objective μ θ_bar θ_d θ_d = p5Objective θ_bar θ_d := by
  simp [p6Objective_def, p5Objective_def]

/-- Exact equivalence between P5 and the split problem P6
under the equality constraint `\mathbf{b} = \bm{\theta}_d`. -/
theorem p5_equiv_p6 {J N M : ℕ} (μ : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) (θ_d : EuclideanSpace ℂ (Fin N)) :
    (θ_d ∈ p5FeasibleSet θ_bar Φ H_sj Γ_bar v_s ∧
      ∀ θ' ∈ p5FeasibleSet θ_bar Φ H_sj Γ_bar v_s,
        p5Objective θ_bar θ_d ≤ p5Objective θ_bar θ') ↔
    ((θ_d, θ_d) ∈ {p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N) |
        p.1 = p.2 ∧ p.2 ∈ p5FeasibleSet θ_bar Φ H_sj Γ_bar v_s} ∧
      ∀ p ∈ {p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N) |
        p.1 = p.2 ∧ p.2 ∈ p5FeasibleSet θ_bar Φ H_sj Γ_bar v_s},
        p6Objective μ θ_bar θ_d θ_d ≤ p6Objective μ θ_bar p.1 p.2) := by
  constructor
  · rintro ⟨hfeas, hopt⟩
    refine ⟨⟨rfl, hfeas⟩, ?_⟩
    rintro ⟨b', θ'⟩ ⟨hb, hfeas'⟩
    dsimp only at hb hfeas'
    rw [hb, p6Objective_diag, p6Objective_diag]
    exact hopt θ' hfeas'
  · rintro ⟨⟨_, hfeas⟩, hopt⟩
    refine ⟨hfeas, fun θ' hfeas' ↦ ?_⟩
    have hle := hopt (θ', θ') ⟨rfl, hfeas'⟩
    simpa only [p6Objective_diag] using hle

/-! ### Augmented Lagrangian, Angle Invariance, and Subproblem Minimizers -/

/-- Augmented Lagrangian `\mathcal{G}(\mathbf{b}, \bm{\theta}_d, \bm{\lambda}, \mathbf{w})`
on the discrete candidate set. -/
noncomputable def npspLagrangian {J N M : ℕ} (μ : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N))
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (b θ_d lam : EuclideanSpace ℂ (Fin N)) (w : Fin J → ℝ) : ℝ :=
  ‖b - θ_bar‖ ^ 2 + (μ / 2) * ‖b - θ_d‖ ^ 2 + (star lam ⬝ᵥ (b - θ_d)).re +
    ∑ j : Fin J, w j * (‖star θ_d ⬝ᵥ (H_sj j *ᵥ v_s)‖ ^ 2 - Γ_bar j)

theorem npspLagrangian_def {J N M : ℕ} (μ : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N))
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (b θ_d lam : EuclideanSpace ℂ (Fin N)) (w : Fin J → ℝ) :
    npspLagrangian μ θ_bar H_sj Γ_bar v_s b θ_d lam w =
      ‖b - θ_bar‖ ^ 2 + (μ / 2) * ‖b - θ_d‖ ^ 2 + (star lam ⬝ᵥ (b - θ_d)).re +
        ∑ j : Fin J, w j * (‖star θ_d ⬝ᵥ (H_sj j *ᵥ v_s)‖ ^ 2 - Γ_bar j) := by exact rfl

/-- Interference-split augmented Lagrangian `\widetilde{\mathcal{G}}` placing the quadratic
interference penalty on the continuous splitting variable `\mathbf{b}`. -/
noncomputable def npspSplitLagrangian {J N M : ℕ} (μ : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N))
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (b θ_d lam : EuclideanSpace ℂ (Fin N)) (w : Fin J → ℝ) : ℝ :=
  ‖b - θ_bar‖ ^ 2 + (μ / 2) * ‖b - θ_d‖ ^ 2 + (star lam ⬝ᵥ (b - θ_d)).re +
    ∑ j : Fin J, w j * (‖star b ⬝ᵥ (H_sj j *ᵥ v_s)‖ ^ 2 - Γ_bar j)

theorem npspSplitLagrangian_def {J N M : ℕ} (μ : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N))
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (b θ_d lam : EuclideanSpace ℂ (Fin N)) (w : Fin J → ℝ) :
    npspSplitLagrangian μ θ_bar H_sj Γ_bar v_s b θ_d lam w =
      ‖b - θ_bar‖ ^ 2 + (μ / 2) * ‖b - θ_d‖ ^ 2 + (star lam ⬝ᵥ (b - θ_d)).re +
        ∑ j : Fin J, w j * (‖star b ⬝ᵥ (H_sj j *ᵥ v_s)‖ ^ 2 - Γ_bar j) := by exact rfl

private lemma euclid_norm_sq_add {N : ℕ} (u v : EuclideanSpace ℂ (Fin N)) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (star u ⬝ᵥ v).re + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, WithLp.ofLp_add, Pi.add_apply, Pi.star_apply, Complex.re_sum,
    Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma re_dotProduct_conj_symm {N : ℕ} (u v : EuclideanSpace ℂ (Fin N)) :
    (star u ⬝ᵥ v).re = (star v ⬝ᵥ u).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Dual function `\mathcal{L}(\bm{\lambda}, \mathbf{w}) = \inf_{\mathbf{b}, \bm{\theta}_d}
\mathcal{G}(\mathbf{b}, \bm{\theta}_d, \bm{\lambda}, \mathbf{w})` over discrete-phase
candidates `\bm{\theta}_d`. -/
noncomputable def npspDual {J N M : ℕ} (μ : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (lam : EuclideanSpace ℂ (Fin N)) (w : Fin J → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ b : EuclideanSpace ℂ (Fin N),
    ∃ θ_d ∈ discretePhaseCandidateSet θ_bar Φ,
      r = npspLagrangian μ θ_bar H_sj Γ_bar v_s b θ_d lam w}

theorem npspDual_def {J N M : ℕ} (μ : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (lam : EuclideanSpace ℂ (Fin N)) (w : Fin J → ℝ) :
    npspDual μ θ_bar Φ H_sj Γ_bar v_s lam w =
      sInf {r : ℝ | ∃ b : EuclideanSpace ℂ (Fin N),
        ∃ θ_d ∈ discretePhaseCandidateSet θ_bar Φ,
          r = npspLagrangian μ θ_bar H_sj Γ_bar v_s b θ_d lam w} := by exact rfl

/-- For `\mu > 0` and nonnegative interference multipliers `\mathbf{w} \succeq 0`, the values
of the augmented Lagrangian `npspLagrangian` over `discretePhaseCandidateSet` are bounded below. -/
theorem npspLagrangian_bddBelow {J N M : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (lam : EuclideanSpace ℂ (Fin N)) {w : Fin J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    BddBelow {r : ℝ | ∃ b : EuclideanSpace ℂ (Fin N),
      ∃ θ_d ∈ discretePhaseCandidateSet θ_bar Φ,
        r = npspLagrangian μ θ_bar H_sj Γ_bar v_s b θ_d lam w} := by
  let c : EuclideanSpace ℂ (Fin N) := ((1 / μ : ℝ) : ℂ) • lam
  refine ⟨-((μ / 2) * ‖c‖ ^ 2) - ∑ j : Fin J, w j * Γ_bar j, ?_⟩
  rintro _ ⟨b, θ_d, _, rfl⟩
  rw [npspLagrangian_def]
  have hquad : (μ / 2) * ‖(b - θ_d) + c‖ ^ 2 =
      (μ / 2) * ‖b - θ_d‖ ^ 2 + (star lam ⬝ᵥ (b - θ_d)).re + (μ / 2) * ‖c‖ ^ 2 := by
    have hre : (star (b - θ_d) ⬝ᵥ c).re = (1 / μ) * (star lam ⬝ᵥ (b - θ_d)).re := by
      have hsm : star (b - θ_d) ⬝ᵥ c = ((1 / μ : ℝ) : ℂ) * (star (b - θ_d) ⬝ᵥ lam) := by
        simp [c, dotProduct, mul_left_comm, Finset.mul_sum]
      rw [hsm, Complex.re_ofReal_mul, re_dotProduct_conj_symm (b - θ_d) lam, WithLp.ofLp_sub]
    rw [euclid_norm_sq_add, hre]
    have hmul : (μ / 2) * (2 * ((1 / μ) * (star lam ⬝ᵥ (b - θ_d)).re)) =
        (star lam ⬝ᵥ (b - θ_d)).re := by field_simp [hμ.ne']
    linarith
  have h1 : 0 ≤ ‖b - θ_bar‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (μ / 2) * ‖(b - θ_d) + c‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : -(∑ j : Fin J, w j * Γ_bar j) ≤
      ∑ j : Fin J, w j * (‖star θ_d ⬝ᵥ (H_sj j *ᵥ v_s)‖ ^ 2 - Γ_bar j) := by
    have hsum : ∑ j : Fin J, w j * (‖star θ_d ⬝ᵥ (H_sj j *ᵥ v_s)‖ ^ 2 - Γ_bar j) =
        (∑ j : Fin J, w j * ‖star θ_d ⬝ᵥ (H_sj j *ᵥ v_s)‖ ^ 2) - ∑ j : Fin J, w j * Γ_bar j := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hnonneg : 0 ≤ ∑ j : Fin J, w j * ‖star θ_d ⬝ᵥ (H_sj j *ᵥ v_s)‖ ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (sq_nonneg _)
    linarith
  linarith

/-- Weak duality between `npspDual` and problems P5/P6: for `\mu > 0`, `\mathbf{w} \succeq 0`,
and every P5-feasible discrete phase
vector `\bm{\theta}_d`, `\mathcal{L}(\bm{\lambda}, \mathbf{w}) \le`
`\|\bar{\bm{\theta}} - \bm{\theta}_d\|^2`. -/
theorem npspDual_le_p6Optimal {J N M : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (lam : EuclideanSpace ℂ (Fin N)) {w : Fin J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {θ_d : EuclideanSpace ℂ (Fin N)}
    (hθ_d : θ_d ∈ p5FeasibleSet θ_bar Φ H_sj Γ_bar v_s) :
    npspDual μ θ_bar Φ H_sj Γ_bar v_s lam w ≤ p5Objective θ_bar θ_d ∧
      npspDual μ θ_bar Φ H_sj Γ_bar v_s lam w ≤ p6Objective μ θ_bar θ_d θ_d := by
  have hdual_le : npspDual μ θ_bar Φ H_sj Γ_bar v_s lam w ≤
      npspLagrangian μ θ_bar H_sj Γ_bar v_s θ_d θ_d lam w := by
    rw [npspDual_def]
    exact csInf_le (npspLagrangian_bddBelow hμ θ_bar Φ H_sj Γ_bar v_s lam hw)
      ⟨θ_d, θ_d, hθ_d.1, rfl⟩
  have hlag_le : npspLagrangian μ θ_bar H_sj Γ_bar v_s θ_d θ_d lam w ≤ p5Objective θ_bar θ_d := by
    rw [npspLagrangian_def, p5Objective_def, norm_sub_rev θ_d θ_bar]
    have hpen : ∑ j : Fin J, w j * (‖star θ_d ⬝ᵥ (H_sj j *ᵥ v_s)‖ ^ 2 - Γ_bar j) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hw j) (sub_nonpos.mpr (hθ_d.2 j))
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, dotProduct_zero, Complex.zero_re]
    linarith
  have hle5 := le_trans hdual_le hlag_le
  exact ⟨hle5, by rwa [p6Objective_diag]⟩

/-- Dividing a complex number by a strictly positive real scalar preserves its principal
argument. -/
theorem complex_arg_div_pos_real (z : ℂ) {c : ℝ} (hc : 0 < c) :
    Complex.arg (z / (c : ℂ)) = Complex.arg z := by
  have heq : z / (c : ℂ) = ((c⁻¹ : ℝ) : ℂ) * z := by
    rw [div_eq_mul_inv, mul_comm, Complex.ofReal_inv]
  rw [heq, Complex.arg_real_mul z (inv_pos.mpr hc)]

private lemma norm_sub_sq_eq_sub_two_re (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (star u * v).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma re_star_mul_polar (z : ℂ) (r φ : ℝ) :
    (star z * ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re =
      ‖z‖ * r * Real.cos (φ - Complex.arg z) := by
  have hz : star z = (‖z‖ : ℂ) * Complex.exp (-((Complex.arg z : ℂ) * Complex.I)) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, mul_comm]
  have hprod : ((‖z‖ : ℂ) * Complex.exp (-((Complex.arg z : ℂ) * Complex.I))) *
      ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
      ((‖z‖ * r : ℝ) : ℂ) * Complex.exp (((φ - Complex.arg z : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sub, mul_mul_mul_comm, ← Complex.exp_add]
    congr 2; ring
  rw [hz, hprod, Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Coordinatewise decoupling identity for the `\bm{\theta}_d`-subproblem objective
`(\mu / 2) \|\mathbf{b} - \bm{\theta}_d\|^2 +`
`\mathrm{Re}(\bm{\lambda}^H(\mathbf{b} - \bm{\theta}_d))`
on the discrete phase candidate set. -/
theorem npsp_theta_subproblem_coord_identity {N : ℕ} (μ : ℝ) (hμ : μ ≠ 0)
    (θ_bar b θ_d lam : EuclideanSpace ℂ (Fin N)) (φ : Fin N → ℝ)
    (hθ : ∀ n : Fin N, θ_d n = (‖θ_bar n‖ : ℂ) * Complex.exp (Complex.I * (φ n : ℂ))) :
    (μ / 2) * ‖b - θ_d‖ ^ 2 + (star lam ⬝ᵥ (b - θ_d)).re =
      ∑ n : Fin N,
        ((μ / 2) * (‖b n‖ ^ 2 + ‖θ_bar n‖ ^ 2) + (star (lam n) * b n).re -
          μ * ‖b n + lam n / (μ : ℂ)‖ * ‖θ_bar n‖ *
            Real.cos (φ n - Complex.arg (b n + lam n / (μ : ℂ)))) := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  simp only [dotProduct, WithLp.ofLp_sub, Pi.sub_apply, Pi.star_apply, Complex.re_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hθn : θ_d.ofLp n = (‖θ_bar.ofLp n‖ : ℂ) * Complex.exp (Complex.I * (φ n : ℂ)) := hθ n
  have hnorm_θn : ‖θ_d.ofLp n‖ = ‖θ_bar.ofLp n‖ := by
    rw [hθn, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_comm (Complex.I),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsq : ‖b.ofLp n - θ_d.ofLp n‖ ^ 2 =
      ‖b.ofLp n‖ ^ 2 + ‖θ_bar.ofLp n‖ ^ 2 - 2 * (star (b.ofLp n) * θ_d.ofLp n).re := by
    rw [norm_sub_sq_eq_sub_two_re, hnorm_θn]
  have hcos : (star (b.ofLp n + lam.ofLp n / (μ : ℂ)) * θ_d.ofLp n).re =
      ‖b.ofLp n + lam.ofLp n / (μ : ℂ)‖ * ‖θ_bar.ofLp n‖ *
        Real.cos (φ n - Complex.arg (b.ofLp n + lam.ofLp n / (μ : ℂ))) := by
    rw [hθn]; exact re_star_mul_polar (b.ofLp n + lam.ofLp n / (μ : ℂ)) ‖θ_bar.ofLp n‖ (φ n)
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have hlin : μ * (star (b.ofLp n + lam.ofLp n / (μ : ℂ)) * θ_d.ofLp n).re =
      μ * (star (b.ofLp n) * θ_d.ofLp n).re + (star (lam.ofLp n) * θ_d.ofLp n).re := by
    have hmul : (μ : ℂ) * (star (b.ofLp n + lam.ofLp n / (μ : ℂ)) * θ_d.ofLp n) =
        (μ : ℂ) * (star (b.ofLp n) * θ_d.ofLp n) + star (lam.ofLp n) * θ_d.ofLp n := by
      simp only [star_add, star_div₀, Complex.star_def, Complex.conj_ofReal]
      calc (μ : ℂ) * ((star (b.ofLp n) + star (lam.ofLp n) / (μ : ℂ)) * θ_d.ofLp n)
          = (μ : ℂ) * (star (b.ofLp n) * θ_d.ofLp n) +
              ((μ : ℂ) / (μ : ℂ)) * (star (lam.ofLp n) * θ_d.ofLp n) := by ring
        _ = (μ : ℂ) * (star (b.ofLp n) * θ_d.ofLp n) + star (lam.ofLp n) * θ_d.ofLp n := by
            rw [div_self hμc, one_mul]
    have hre := congrArg Complex.re hmul
    rw [Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul] at hre
    exact hre
  have hsub_re : (star (lam.ofLp n) * (b.ofLp n - θ_d.ofLp n)).re =
      (star (lam.ofLp n) * b.ofLp n).re - (star (lam.ofLp n) * θ_d.ofLp n).re := by
    rw [mul_sub, Complex.sub_re]
  have hsub_arg : μ * ‖b n + lam n / (μ : ℂ)‖ * ‖θ_bar n‖ *
        Real.cos (φ n - Complex.arg (b n + lam n / (μ : ℂ))) =
      μ * (star (b.ofLp n) * θ_d.ofLp n).re + (star (lam.ofLp n) * θ_d.ofLp n).re := by
    rw [mul_assoc μ, mul_assoc μ, ← hcos]; exact hlin
  rw [hsq, hsub_re, hsub_arg]
  ring

/-- Global optimality of the coordinatewise cosine-maximizing phase assignment on
`discretePhaseCandidateSet θ_bar Φ`. -/
theorem npsp_theta_subproblem_minimizer {N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (θ_bar b lam : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ)
    (φ_star : Fin N → ℝ) (hφ_mem : ∀ n, φ_star n ∈ Φ)
    (hφ_max : ∀ n, ∀ φ ∈ Φ,
      Real.cos (φ - Complex.arg (b n + lam n / (μ : ℂ))) ≤
        Real.cos (φ_star n - Complex.arg (b n + lam n / (μ : ℂ)))) :
    let θ_star : EuclideanSpace ℂ (Fin N) :=
      WithLp.toLp 2 fun n ↦
        (‖θ_bar n‖ : ℂ) * Complex.exp (Complex.I * (φ_star n : ℂ))
    θ_star ∈ discretePhaseCandidateSet θ_bar Φ ∧
      ∀ θ_d ∈ discretePhaseCandidateSet θ_bar Φ,
        (μ / 2) * ‖b - θ_star‖ ^ 2 + (star lam ⬝ᵥ (b - θ_star)).re ≤
          (μ / 2) * ‖b - θ_d‖ ^ 2 + (star lam ⬝ᵥ (b - θ_d)).re := by
  intro θ_star
  refine ⟨fun n ↦ ⟨φ_star n, hφ_mem n, rfl⟩, fun θ_d hθ_d ↦ ?_⟩
  choose φ hφ hθ_eq using hθ_d
  rw [npsp_theta_subproblem_coord_identity μ hμ.ne' θ_bar b θ_star lam φ_star (fun _ ↦ rfl),
    npsp_theta_subproblem_coord_identity μ hμ.ne' θ_bar b θ_d lam φ hθ_eq]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hcoeff : 0 ≤ μ * ‖b n + lam n / (μ : ℂ)‖ * ‖θ_bar n‖ :=
    mul_nonneg (mul_nonneg hμ.le (norm_nonneg _)) (norm_nonneg _)
  have hcos := hφ_max n (φ n) (hφ n)
  nlinarith

/-- Exact closed-form global minimizer and uniqueness for the unpenalized `\mathbf{b}`-subproblem
of `npspLagrangian` when `\mu > 0`:
`\mathbf{b}^* = (2 + \mu)^{-1}(2\bar{\bm{\theta}} + \mu\bm{\theta}_d - \bm{\lambda})`. -/
theorem npsp_b_unpenalized_minimizer {J N M : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (θ_bar : EuclideanSpace ℂ (Fin N))
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (θ_d lam : EuclideanSpace ℂ (Fin N)) (w : Fin J → ℝ) :
    let b_star : EuclideanSpace ℂ (Fin N) :=
      ((1 / (2 + μ) : ℝ) : ℂ) • ((2 : ℂ) • θ_bar + (μ : ℂ) • θ_d - lam)
    ∀ b : EuclideanSpace ℂ (Fin N),
      npspLagrangian μ θ_bar H_sj Γ_bar v_s b_star θ_d lam w ≤
        npspLagrangian μ θ_bar H_sj Γ_bar v_s b θ_d lam w ∧
      (npspLagrangian μ θ_bar H_sj Γ_bar v_s b θ_d lam w =
        npspLagrangian μ θ_bar H_sj Γ_bar v_s b_star θ_d lam w ↔ b = b_star) := by
  intro b_star b
  have h2μ : 0 < 2 + μ := by linarith
  have hid :
      npspLagrangian μ θ_bar H_sj Γ_bar v_s b θ_d lam w =
        npspLagrangian μ θ_bar H_sj Γ_bar v_s b_star θ_d lam w +
          ((2 + μ) / 2) * ‖b - b_star‖ ^ 2 := by
    set d : EuclideanSpace ℂ (Fin N) := b - b_star
    have hb_eq : b = b_star + d := by simp [d]
    have h1 : b - θ_bar = (b_star - θ_bar) + d := by rw [hb_eq]; abel
    have h2 : b - θ_d = (b_star - θ_d) + d := by rw [hb_eq]; abel
    have hgrad :
        2 * (star (b_star - θ_bar) ⬝ᵥ d).re + μ * (star (b_star - θ_d) ⬝ᵥ d).re +
          (star lam ⬝ᵥ d).re = 0 := by
      have hvec : (2 : ℂ) • (b_star - θ_bar) + (μ : ℂ) • (b_star - θ_d) + lam = 0 := by
        have hsmul : ((2 + μ : ℝ) : ℂ) • b_star = (2 : ℂ) • θ_bar + (μ : ℂ) • θ_d - lam := by
          simp only [b_star, smul_smul, ← Complex.ofReal_mul, one_div,
            mul_inv_cancel₀ h2μ.ne', Complex.ofReal_one, one_smul]
        rw [← sub_eq_zero.mpr hsmul, Complex.ofReal_add, Complex.ofReal_ofNat, add_smul, smul_sub,
          smul_sub]
        abel
      have hdot_c : (2 : ℂ) * (star (b_star - θ_bar) ⬝ᵥ d) +
          (μ : ℂ) * (star (b_star - θ_d) ⬝ᵥ d) + (star lam ⬝ᵥ d) = 0 := by
        have h0 : star ((2 : ℂ) • (b_star - θ_bar) + (μ : ℂ) • (b_star - θ_d) + lam) ⬝ᵥ d = 0 := by
          rw [hvec]; simp [dotProduct]
        refine Eq.trans ?_ h0
        simp only [dotProduct, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, Pi.star_apply, star_add, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [Complex.star_def, smul_eq_mul, map_mul, map_ofNat, Complex.conj_ofReal, map_sub]
        ring
      have hre := congrArg Complex.re hdot_c
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
      exact hre
    have hlam_re : (star lam ⬝ᵥ (b - θ_d)).re =
        (star lam ⬝ᵥ (b_star - θ_d)).re + (star lam ⬝ᵥ d).re := by
      rw [show b.ofLp - θ_d.ofLp = (b_star.ofLp - θ_d.ofLp) + d.ofLp from congrArg WithLp.ofLp h2]
      simp only [dotProduct, Pi.add_apply, Pi.star_apply, mul_add,
        Finset.sum_add_distrib, Complex.add_re]
    rw [npspLagrangian_def, npspLagrangian_def, h1, h2, euclid_norm_sq_add, euclid_norm_sq_add,
      hlam_re]
    linarith
  rw [hid]
  refine ⟨?_, ?_⟩
  · have hrem : 0 ≤ ((2 + μ) / 2) * ‖b - b_star‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · constructor
    · intro heq
      have hrem : ((2 + μ) / 2) * ‖b - b_star‖ ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp hrem with hzero | hnorm
      · linarith
      · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    · rintro rfl
      simp

/-- Hermitian matrix `\mathbf{Y} = (2 + \mu)\mathbf{I}_N + 2\sum_{j=1}^J w_j
(\mathbf{H}_{s,j}\mathbf{v}_s)(\mathbf{H}_{s,j}\mathbf{v}_s)^H`. -/
noncomputable def npspQuadMatrix {J N M : ℕ} (μ : ℝ)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (v_s : EuclideanSpace ℂ (Fin M))
    (w : Fin J → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ((2 + μ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
    (2 : ℂ) • ∑ j : Fin J, (w j : ℂ) •
      Matrix.vecMulVec (H_sj j *ᵥ v_s) (star (H_sj j *ᵥ v_s))

theorem npspQuadMatrix_def {J N M : ℕ} (μ : ℝ)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (v_s : EuclideanSpace ℂ (Fin M))
    (w : Fin J → ℝ) :
    npspQuadMatrix μ H_sj v_s w =
      ((2 + μ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
        (2 : ℂ) • ∑ j : Fin J, (w j : ℂ) •
          Matrix.vecMulVec (H_sj j *ᵥ v_s) (star (H_sj j *ᵥ v_s)) := by exact rfl

/-- For `\mu > 0` and nonnegative interference multipliers `w_j \ge 0`, the quadratic matrix
`\mathbf{Y}` is Hermitian positive definite and therefore invertible. -/
theorem npspQuadMatrix_posDef {J N M : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (v_s : EuclideanSpace ℂ (Fin M))
    {w : Fin J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (npspQuadMatrix μ H_sj v_s w).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [npspQuadMatrix_def]
    refine Matrix.IsHermitian.add ?_ ?_
    · ext i k
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Complex.ofReal_add, Complex.ofReal_ofNat]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik, Ne.symm hik]
    · ext i k
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_mul', star_sum, star_ofNat,
        Complex.star_def, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  · rw [npspQuadMatrix_def, Matrix.add_mulVec, dotProduct_add]
    have hdiag : 0 < star x ⬝ᵥ ((((2 + μ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ x) := by
      have heq : star x ⬝ᵥ ((((2 + μ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ x) =
          (((2 + μ) * ∑ n : Fin N, Complex.normSq (x n) : ℝ) : ℂ) := by
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.star_apply, Pi.smul_apply,
          smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [mul_left_comm, Complex.star_def, mul_comm ((starRingEnd ℂ) (x n)), Complex.mul_conj]
      rw [heq]
      refine Complex.zero_lt_real.mpr (mul_pos (by linarith) ?_)
      obtain ⟨n₀, hn₀⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun n _ ↦ Complex.normSq_nonneg _)
        ⟨n₀, Finset.mem_univ n₀, Complex.normSq_pos.mpr hn₀⟩
    have hpen : 0 ≤ star x ⬝ᵥ (((2 : ℂ) • ∑ j : Fin J, (w j : ℂ) •
        Matrix.vecMulVec (H_sj j *ᵥ v_s) (star (H_sj j *ᵥ v_s))) *ᵥ x) := by
      simp only [Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, dotProduct_sum,
        smul_eq_mul]
      refine mul_nonneg (Complex.zero_le_real.mpr (by norm_num)) (Finset.sum_nonneg fun j _ ↦ ?_)
      exact mul_nonneg (Complex.zero_le_real.mpr (hw j))
        ((vecMulVec_self_star_posSemidef (H_sj j *ᵥ v_s)).dotProduct_mulVec_nonneg x)
    exact add_pos_of_pos_of_nonneg hdiag hpen

private lemma re_dotProduct_vecMulVec_self_star {N : ℕ} (u d : Fin N → ℂ) :
    (star d ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ d)).re = ‖star d ⬝ᵥ u‖ ^ 2 := by
  have hquad :
      star d ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ d) =
        (star d ⬝ᵥ u) * star (star d ⬝ᵥ u) := by
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.vecMulVec_apply,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hquad, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Exact closed-form global minimizer and uniqueness for the interference-penalized
`\mathbf{b}`-subproblem of `npspSplitLagrangian` when `\mu > 0` and `\mathbf{w} \succeq 0`:
`\mathbf{b}^* = \mathbf{Y}^{-1}(2\bar{\bm{\theta}} + \mu\bm{\theta}_d - \bm{\lambda})`. -/
theorem npsp_b_penalized_minimizer {J N M : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (θ_bar : EuclideanSpace ℂ (Fin N))
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (θ_d lam : EuclideanSpace ℂ (Fin N)) {w : Fin J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    let Y := npspQuadMatrix μ H_sj v_s w
    let b_star : EuclideanSpace ℂ (Fin N) :=
      WithLp.toLp 2 (Y⁻¹ *ᵥ ((2 : ℂ) • θ_bar + (μ : ℂ) • θ_d - lam).ofLp)
    ∀ b : EuclideanSpace ℂ (Fin N),
      npspSplitLagrangian μ θ_bar H_sj Γ_bar v_s b_star θ_d lam w ≤
        npspSplitLagrangian μ θ_bar H_sj Γ_bar v_s b θ_d lam w ∧
      (npspSplitLagrangian μ θ_bar H_sj Γ_bar v_s b θ_d lam w =
        npspSplitLagrangian μ θ_bar H_sj Γ_bar v_s b_star θ_d lam w ↔ b = b_star) := by
  intro Y b_star b
  have hY : Y.PosDef := npspQuadMatrix_posDef hμ H_sj v_s hw
  have hY_det : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).mp hY.isUnit
  have hYb : Y *ᵥ b_star.ofLp = ((2 : ℂ) • θ_bar + (μ : ℂ) • θ_d - lam).ofLp := by
    change Y *ᵥ (Y⁻¹ *ᵥ ((2 : ℂ) • θ_bar + (μ : ℂ) • θ_d - lam).ofLp) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Y hY_det, Matrix.one_mulVec]
  have hid :
      npspSplitLagrangian μ θ_bar H_sj Γ_bar v_s b θ_d lam w =
        npspSplitLagrangian μ θ_bar H_sj Γ_bar v_s b_star θ_d lam w +
          (1 / 2 : ℝ) * (star (b.ofLp - b_star.ofLp) ⬝ᵥ (Y *ᵥ (b.ofLp - b_star.ofLp))).re := by
    set d : EuclideanSpace ℂ (Fin N) := b - b_star
    have hb_eq : b = b_star + d := by simp [d]
    have h1 : b - θ_bar = (b_star - θ_bar) + d := by rw [hb_eq]; abel
    have h2 : b - θ_d = (b_star - θ_d) + d := by rw [hb_eq]; abel
    have hpen_exp :
        ∑ j : Fin J, w j * (‖star b ⬝ᵥ (H_sj j *ᵥ v_s)‖ ^ 2 - Γ_bar j) =
          ∑ j : Fin J, w j * (‖star b_star ⬝ᵥ (H_sj j *ᵥ v_s)‖ ^ 2 - Γ_bar j) +
            2 * ∑ j : Fin J, w j *
              (star d.ofLp ⬝ᵥ (Matrix.vecMulVec (H_sj j *ᵥ v_s)
                (star (H_sj j *ᵥ v_s)) *ᵥ b_star.ofLp)).re +
            ∑ j : Fin J, w j *
              (star d.ofLp ⬝ᵥ (Matrix.vecMulVec (H_sj j *ᵥ v_s)
                (star (H_sj j *ᵥ v_s)) *ᵥ d.ofLp)).re := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      set u : Fin N → ℂ := H_sj j *ᵥ v_s
      have hnorm_sum : ‖star b ⬝ᵥ u‖ ^ 2 = ‖star b_star ⬝ᵥ u‖ ^ 2 +
          2 * ((star b_star ⬝ᵥ u) * star (star d ⬝ᵥ u)).re + ‖star d ⬝ᵥ u‖ ^ 2 := by
        have hdot_add : star b ⬝ᵥ u = (star b_star ⬝ᵥ u) + (star d ⬝ᵥ u) := by
          rw [hb_eq]; simp [dotProduct, add_mul, Finset.sum_add_distrib]
        rw [hdot_add, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      have hcross : (star d.ofLp ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ b_star.ofLp)).re =
          ((star b_star ⬝ᵥ u) * star (star d ⬝ᵥ u)).re := by
        have hcross_c : star d.ofLp ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ b_star.ofLp) =
            (star d.ofLp ⬝ᵥ u) * star (star b_star.ofLp ⬝ᵥ u) := by
          simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.vecMulVec_apply,
            Finset.sum_mul, Finset.mul_sum, star_sum, star_mul, star_star]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        have hconj : star ((star d.ofLp ⬝ᵥ u) * star (star b_star.ofLp ⬝ᵥ u)) =
            (star b_star ⬝ᵥ u) * star (star d ⬝ᵥ u) := by
          rw [star_mul', star_star, mul_comm]
        rw [hcross_c, ← hconj, Complex.star_def, Complex.conj_re]
      rw [hnorm_sum, hcross, re_dotProduct_vecMulVec_self_star]
      ring
    have hquad_d :
        (star d.ofLp ⬝ᵥ (Y *ᵥ d.ofLp)).re = (2 + μ) * ‖d‖ ^ 2 +
          2 * ∑ j : Fin J, w j * (star d.ofLp ⬝ᵥ (Matrix.vecMulVec (H_sj j *ᵥ v_s)
            (star (H_sj j *ᵥ v_s)) *ᵥ d.ofLp)).re := by
      simp only [Y, npspQuadMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.sum_mulVec, dotProduct_add, dotProduct_smul, dotProduct_sum, smul_eq_mul,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_ofNat, Complex.im_ofNat, Complex.re_sum, Finset.mul_sum]
      congr 1
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Finset.mul_sum]
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    have hgrad :
        2 * (star (b_star - θ_bar) ⬝ᵥ d).re + μ * (star (b_star - θ_d) ⬝ᵥ d).re +
          (star lam ⬝ᵥ d).re + 2 * ∑ j : Fin J, w j * (star d.ofLp ⬝ᵥ
            (Matrix.vecMulVec (H_sj j *ᵥ v_s) (star (H_sj j *ᵥ v_s)) *ᵥ b_star.ofLp)).re = 0 := by
      have hzero : (star d.ofLp ⬝ᵥ
          (Y *ᵥ b_star.ofLp - ((2 : ℂ) • θ_bar + (μ : ℂ) • θ_d - lam).ofLp)).re = 0 := by
        rw [hYb, sub_self]; simp [dotProduct]
      have hdecomp :
          star d.ofLp ⬝ᵥ (Y *ᵥ b_star.ofLp - ((2 : ℂ) • θ_bar + (μ : ℂ) • θ_d - lam).ofLp) =
            (2 : ℂ) * (star d ⬝ᵥ (b_star - θ_bar)) + (μ : ℂ) * (star d ⬝ᵥ (b_star - θ_d)) +
              (star d ⬝ᵥ lam) + (2 : ℂ) * ∑ j : Fin J, (w j : ℂ) * (star d.ofLp ⬝ᵥ
                (Matrix.vecMulVec (H_sj j *ᵥ v_s) (star (H_sj j *ᵥ v_s)) *ᵥ b_star.ofLp)) := by
        have hpen_swap :
            (2 : ℂ) * ∑ j : Fin J, (w j : ℂ) * (star d.ofLp ⬝ᵥ (Matrix.vecMulVec (H_sj j *ᵥ v_s)
              (star (H_sj j *ᵥ v_s)) *ᵥ b_star.ofLp)) = ∑ n : Fin N, star (d.ofLp n) *
              ((2 : ℂ) * (∑ j : Fin J, (w j : ℂ) • Matrix.vecMulVec (H_sj j *ᵥ v_s)
                (star (H_sj j *ᵥ v_s)) *ᵥ b_star.ofLp) n) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hpen_swap]
        simp only [Y, npspQuadMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.sum_mulVec, smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
          dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.star_apply, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [Complex.ofReal_add, Complex.ofReal_ofNat]
        ring
      rw [hdecomp] at hzero
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.re_sum] at hzero
      rw [re_dotProduct_conj_symm (b_star - θ_bar) d, re_dotProduct_conj_symm (b_star - θ_d) d,
        re_dotProduct_conj_symm lam d]
      simp only [WithLp.ofLp_sub]
      linarith
    have hlam_re : (star lam ⬝ᵥ (b - θ_d)).re =
        (star lam ⬝ᵥ (b_star - θ_d)).re + (star lam ⬝ᵥ d).re := by
      rw [show b.ofLp - θ_d.ofLp = (b_star.ofLp - θ_d.ofLp) + d.ofLp from congrArg WithLp.ofLp h2]
      simp only [dotProduct, Pi.add_apply, Pi.star_apply, mul_add,
        Finset.sum_add_distrib, Complex.add_re]
    have hd_eq : d.ofLp = b.ofLp - b_star.ofLp := rfl
    rw [npspSplitLagrangian_def, npspSplitLagrangian_def, h1, h2, euclid_norm_sq_add,
      euclid_norm_sq_add, hlam_re, hpen_exp, ← hd_eq, hquad_d]
    linarith
  rw [hid]
  refine ⟨?_, ?_⟩
  · have hnonneg := (Complex.nonneg_iff.mp
      (hY.posSemidef.dotProduct_mulVec_nonneg (b.ofLp - b_star.ofLp))).1
    linarith
  · constructor
    · intro heq
      have hre0 : (star (b.ofLp - b_star.ofLp) ⬝ᵥ (Y *ᵥ (b.ofLp - b_star.ofLp))).re = 0 := by
        linarith
      by_contra hne
      have hd_ne : b.ofLp - b_star.ofLp ≠ 0 :=
        fun hzero ↦ hne (WithLp.ofLp_injective 2 (sub_eq_zero.mp hzero))
      have hpos := (Complex.pos_iff.mp (hY.dotProduct_mulVec_pos hd_ne)).1
      linarith
    · rintro rfl
      simp

/-- Counterexample witness for the augmented-Lagrangian continuous update:
with `N = 1, J = 1, M = 1, \mu = 1, \bar{\bm{\theta}} = 0, \bm{\theta}_d = 0, \bm{\lambda} = 1,
\mathbf{w} = 0`, we have `\mathbf{Y} = 3\mathbf{I}_1`, so the true minimizer is
`\mathbf{b}^* = \mathbf{Y}^{-1}(2\bar{\bm{\theta}} + \mu\bm{\theta}_d - \bm{\lambda}) = -1/3`
with Lagrangian value `-1/6`, whereas using `+\bm{\lambda}` (`1/3`, value `1/2`) or
`+\bm{\lambda}^{(k+1)}` (`4/9`, value `20/27`) strictly fails to minimize either
`npspLagrangian` or `npspSplitLagrangian`. -/
theorem npsp_eq19_erratum_witness :
    let μ : ℝ := 1
    let θ_bar : EuclideanSpace ℂ (Fin 1) := 0
    let θ_d : EuclideanSpace ℂ (Fin 1) := 0
    let H_sj : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 0
    let Γ_bar : Fin 1 → ℝ := fun _ ↦ 0
    let v_s : EuclideanSpace ℂ (Fin 1) := 0
    let lam : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let w : Fin 1 → ℝ := fun _ ↦ 0
    let Y := npspQuadMatrix μ H_sj v_s w
    let b_star : EuclideanSpace ℂ (Fin 1) :=
      WithLp.toLp 2 (Y⁻¹ *ᵥ ((2 : ℂ) • θ_bar + (μ : ℂ) • θ_d - lam).ofLp)
    let b_plus : EuclideanSpace ℂ (Fin 1) :=
      WithLp.toLp 2 (Y⁻¹ *ᵥ ((2 : ℂ) • θ_bar + (μ : ℂ) • θ_d + lam).ofLp)
    let lam_next : EuclideanSpace ℂ (Fin 1) := lam + (μ : ℂ) • (b_plus - θ_d)
    let b_eq19 : EuclideanSpace ℂ (Fin 1) :=
      WithLp.toLp 2 (Y⁻¹ *ᵥ ((2 : ℂ) • θ_bar + (μ : ℂ) • θ_d + lam_next).ofLp)
    npspLagrangian μ θ_bar H_sj Γ_bar v_s b_star θ_d lam w <
      npspLagrangian μ θ_bar H_sj Γ_bar v_s b_plus θ_d lam w ∧
    npspLagrangian μ θ_bar H_sj Γ_bar v_s b_star θ_d lam w <
      npspLagrangian μ θ_bar H_sj Γ_bar v_s b_eq19 θ_d lam w ∧
    npspSplitLagrangian μ θ_bar H_sj Γ_bar v_s b_star θ_d lam w <
      npspSplitLagrangian μ θ_bar H_sj Γ_bar v_s b_plus θ_d lam w ∧
    npspSplitLagrangian μ θ_bar H_sj Γ_bar v_s b_star θ_d lam w <
      npspSplitLagrangian μ θ_bar H_sj Γ_bar v_s b_eq19 θ_d lam w := by
  intro μ θ_bar θ_d H_sj Γ_bar v_s lam w Y b_star b_plus lam_next b_eq19
  have hY_eq : Y = (3 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i k; fin_cases i; fin_cases k
    simp only [Y, npspQuadMatrix_def, μ, H_sj, v_s, w]; norm_num
  have hY_inv : Y⁻¹ = ((3 : ℂ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [hY_eq]; ext i k; fin_cases i; fin_cases k; simp
  have hb_star_val : b_star 0 = -(3 : ℂ)⁻¹ := by
    simp [b_star, hY_inv, θ_bar, θ_d, lam, μ, Matrix.mulVec, dotProduct]
  have hb_plus_val : b_plus 0 = (3 : ℂ)⁻¹ := by
    simp [b_plus, hY_inv, θ_bar, θ_d, lam, μ, Matrix.mulVec, dotProduct]
  have hb_eq19_val : b_eq19 0 = (4 : ℂ) / 9 := by
    have hlam_next_0 : lam_next 0 = (4 : ℂ) / 3 := by
      simp only [lam_next, hb_plus_val, θ_d, lam, μ, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_zero, Complex.ofReal_one, one_mul]
      norm_num
    simp only [b_eq19, hY_inv, θ_bar, θ_d, μ, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_zero, zero_add, smul_eq_mul, hlam_next_0]
    norm_num
  have hlag_eval : ∀ x : EuclideanSpace ℂ (Fin 1),
      npspLagrangian μ θ_bar H_sj Γ_bar v_s x θ_d lam w =
        (3 / 2 : ℝ) * ‖x 0‖ ^ 2 + (x 0).re ∧
      npspSplitLagrangian μ θ_bar H_sj Γ_bar v_s x θ_d lam w =
        (3 / 2 : ℝ) * ‖x 0‖ ^ 2 + (x 0).re := by
    intro x
    simp only [npspLagrangian_def, npspSplitLagrangian_def, μ, θ_bar, θ_d, H_sj, Γ_bar, v_s,
      lam, w, WithLp.ofLp_zero, Pi.sub_apply, Pi.zero_apply, sub_zero, zero_mul,
      Finset.sum_const_zero, add_zero, EuclideanSpace.norm_sq_eq, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, dotProduct, Pi.star_apply,
      star_one, one_mul]
    constructor <;> ring
  obtain ⟨h1a, h1b⟩ := hlag_eval b_star
  obtain ⟨h2a, h2b⟩ := hlag_eval b_plus
  obtain ⟨h3a, h3b⟩ := hlag_eval b_eq19
  rw [hb_star_val] at h1a h1b
  rw [hb_plus_val] at h2a h2b
  rw [hb_eq19_val] at h3a h3b
  simp only [norm_neg, norm_inv, norm_div, Complex.norm_ofNat, Complex.neg_re, Complex.inv_re,
    Complex.re_ofNat, Complex.normSq_ofNat, Complex.div_ofNat_re] at h1a h1b h2a h2b h3a h3b
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### Nearest Point Searching with Penalty (NPSP) Algorithm 2 -/

/-- State of the Nearest Point Searching with Penalty (NPSP) algorithm:
continuous splitting variable `\mathbf{b}`, complex equality multiplier `\bm{\lambda}`,
nonnegative interference penalty weights `\mathbf{w}`, best feasible P5 objective value
`F_{\mathrm{obj}}^{(k)} \in \mathbb{R} \cup \{+\infty\}`, and incumbent feasible discrete
phase vector `\bm{\theta}_o`. -/
@[ext]
structure NpspState (J N : ℕ) where
  /-- Continuous splitting iterate `\mathbf{b}^{(k)} \in \mathbb{C}^N`. -/
  b : EuclideanSpace ℂ (Fin N)
  /-- Complex equality multiplier `\bm{\lambda}^{(k)} \in \mathbb{C}^N`. -/
  lam : EuclideanSpace ℂ (Fin N)
  /-- Nonnegative interference penalty multipliers `\mathbf{w}^{(k)} \in \mathbb{R}^J`. -/
  w : Fin J → ℝ
  /-- Best feasible P5 objective value `F_{\mathrm{obj}}^{(k)} \in \mathbb{R} \cup \{+\infty\}`. -/
  bestObj : WithTop ℝ
  /-- Incumbent feasible discrete phase vector `\bm{\theta}_o \in \mathbb{C}^N`. -/
  bestTheta : EuclideanSpace ℂ (Fin N)

/-- Initial state of the NPSP algorithm with `F_{\mathrm{obj}}^{(0)} = +\infty` (`\top`). -/
noncomputable def npspInit {J N : ℕ}
    (b₀ lam₀ : EuclideanSpace ℂ (Fin N)) (w₀ : Fin J → ℝ)
    (θ₀ : EuclideanSpace ℂ (Fin N)) : NpspState J N where
  b := b₀
  lam := lam₀
  w := w₀
  bestObj := ⊤
  bestTheta := θ₀

theorem npspInit_def {J N : ℕ}
    (b₀ lam₀ : EuclideanSpace ℂ (Fin N)) (w₀ : Fin J → ℝ)
    (θ₀ : EuclideanSpace ℂ (Fin N)) :
    npspInit b₀ lam₀ w₀ θ₀ =
      { b := b₀, lam := lam₀, w := w₀, bestObj := ⊤, bestTheta := θ₀ } := by
  exact rfl

/-- Canonical phase selection `\phi^* \in \Phi` maximizing
`\cos(\phi - \arg(z))` over a nonempty finite codebook `\Phi`. -/
noncomputable def npspBestAngle (Φ : Finset ℝ) (hΦ : Φ.Nonempty) (z : ℂ) : ℝ :=
  Classical.choose
    (Finset.exists_max_image Φ (fun φ ↦ Real.cos (φ - Complex.arg z)) hΦ)

theorem npspBestAngle_mem (Φ : Finset ℝ) (hΦ : Φ.Nonempty) (z : ℂ) :
    npspBestAngle Φ hΦ z ∈ Φ :=
  (Classical.choose_spec
    (Finset.exists_max_image Φ (fun φ ↦ Real.cos (φ - Complex.arg z)) hΦ)).1

theorem npspBestAngle_spec (Φ : Finset ℝ) (hΦ : Φ.Nonempty) (z : ℂ) {φ : ℝ} (hφ : φ ∈ Φ) :
    Real.cos (φ - Complex.arg z) ≤ Real.cos (npspBestAngle Φ hΦ z - Complex.arg z) :=
  (Classical.choose_spec
    (Finset.exists_max_image Φ (fun φ ↦ Real.cos (φ - Complex.arg z)) hΦ)).2 φ hφ

/-- Discrete phase update `\bm{\theta}_d^{(k+1)}`. -/
noncomputable def npspThetaUpdate {N : ℕ} (μ : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) (hΦ : Φ.Nonempty)
    (b lam : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n ↦
    (‖θ_bar n‖ : ℂ) * Complex.exp (Complex.I *
      (npspBestAngle Φ hΦ (b n + lam n / (μ : ℂ)) : ℂ))

theorem npspThetaUpdate_def {N : ℕ} (μ : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) (hΦ : Φ.Nonempty)
    (b lam : EuclideanSpace ℂ (Fin N)) :
    npspThetaUpdate μ θ_bar Φ hΦ b lam =
      WithLp.toLp 2 fun n ↦
        (‖θ_bar n‖ : ℂ) * Complex.exp (Complex.I *
          (npspBestAngle Φ hΦ (b n + lam n / (μ : ℂ)) : ℂ)) := by
  exact rfl

/-- Every iterate produced by `npspThetaUpdate` lies in `discretePhaseCandidateSet θ_bar Φ`. -/
theorem npspThetaUpdate_mem_discretePhaseCandidateSet {N : ℕ} (μ : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) (hΦ : Φ.Nonempty)
    (b lam : EuclideanSpace ℂ (Fin N)) :
    npspThetaUpdate μ θ_bar Φ hΦ b lam ∈ discretePhaseCandidateSet θ_bar Φ := by
  intro n
  exact ⟨npspBestAngle Φ hΦ (b n + lam n / (μ : ℂ)), npspBestAngle_mem Φ hΦ _, rfl⟩

/-- `npspThetaUpdate` globally minimizes the `\bm{\theta}_d`-subproblem over
`discretePhaseCandidateSet θ_bar Φ` for any `\mu > 0`. -/
theorem npspThetaUpdate_minimizer {N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) (hΦ : Φ.Nonempty)
    (b lam : EuclideanSpace ℂ (Fin N)) :
    ∀ θ_d ∈ discretePhaseCandidateSet θ_bar Φ,
      (μ / 2) * ‖b - npspThetaUpdate μ θ_bar Φ hΦ b lam‖ ^ 2 +
        (star lam ⬝ᵥ (b - npspThetaUpdate μ θ_bar Φ hΦ b lam)).re ≤
      (μ / 2) * ‖b - θ_d‖ ^ 2 + (star lam ⬝ᵥ (b - θ_d)).re := by
  have hmin := npsp_theta_subproblem_minimizer hμ θ_bar b lam Φ
    (fun n ↦ npspBestAngle Φ hΦ (b n + lam n / (μ : ℂ)))
    (fun n ↦ npspBestAngle_mem Φ hΦ _)
    (fun n _ hφ ↦ npspBestAngle_spec Φ hΦ _ hφ)
  exact hmin.2

/-- `npspThetaUpdate` globally minimizes the interference-split augmented Lagrangian
`npspSplitLagrangian` over `discretePhaseCandidateSet θ_bar Φ` for any `\mu > 0`. -/
theorem npspThetaUpdate_splitLagrangian_minimizer {J N M : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) (hΦ : Φ.Nonempty)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) (b lam : EuclideanSpace ℂ (Fin N)) (w : Fin J → ℝ) :
    ∀ θ_d ∈ discretePhaseCandidateSet θ_bar Φ,
      npspSplitLagrangian μ θ_bar H_sj Γ_bar v_s b
          (npspThetaUpdate μ θ_bar Φ hΦ b lam) lam w ≤
        npspSplitLagrangian μ θ_bar H_sj Γ_bar v_s b θ_d lam w := by
  intro θ_d hθ_d
  simp only [npspSplitLagrangian_def]
  have hmin := npspThetaUpdate_minimizer hμ θ_bar Φ hΦ b lam θ_d hθ_d
  linarith

/-- Counterexample witness for unsplit interference in the discrete-phase update: with
`N = 2, J = 1, M = 1, \mu = 1, \Phi = \{0, \pi\}, w_0 = 10`, `npspThetaUpdate` returns
`(1, 1)` with `npspLagrangian = 40`, whereas `(1, -1) \in discretePhaseCandidateSet` achieves
`npspLagrangian = 2 < 40` whenever `w > 0`. -/
theorem npsp_theta_unsplit_erratum_witness :
    let μ : ℝ := 1
    let θ_bar : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
    let Φ : Finset ℝ := {0, Real.pi}
    let H_sj : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ := fun _ ↦ Matrix.of (fun _ _ ↦ 1)
    let Γ_bar : Fin 1 → ℝ := fun _ ↦ 0
    let v_s : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let b : EuclideanSpace ℂ (Fin 2) := θ_bar
    let lam : EuclideanSpace ℂ (Fin 2) := 0
    let w : Fin 1 → ℝ := fun _ ↦ 10
    let θ_upd := npspThetaUpdate μ θ_bar Φ ⟨0, Finset.mem_insert_self _ _⟩ b lam
    let θ_alt : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 (fun i ↦ if i = 0 then (1 : ℂ) else -1)
    θ_alt ∈ discretePhaseCandidateSet θ_bar Φ ∧
      θ_upd = θ_bar ∧
      npspLagrangian μ θ_bar H_sj Γ_bar v_s b θ_upd lam w = 40 ∧
      npspLagrangian μ θ_bar H_sj Γ_bar v_s b θ_alt lam w = 2 ∧
      npspLagrangian μ θ_bar H_sj Γ_bar v_s b θ_alt lam w <
        npspLagrangian μ θ_bar H_sj Γ_bar v_s b θ_upd lam w := by
  intro μ θ_bar Φ H_sj Γ_bar v_s b lam w θ_upd θ_alt
  have hθ_alt_mem : θ_alt ∈ discretePhaseCandidateSet θ_bar Φ := by
    intro n
    fin_cases n
    · exact ⟨0, by simp [Φ], by simp [θ_bar, θ_alt]⟩
    · exact ⟨Real.pi, by simp [Φ], by
        simp [θ_bar, θ_alt, mul_comm Complex.I, Complex.exp_pi_mul_I]⟩
  have hθ_upd_eq : θ_upd = θ_bar := by
    have hθ_bar_cand : θ_bar ∈ discretePhaseCandidateSet θ_bar Φ :=
      fun _ ↦ ⟨0, Finset.mem_insert_self _ _, by simp [θ_bar]⟩
    have hle := npspThetaUpdate_minimizer (μ := 1) (by norm_num) θ_bar Φ
      ⟨0, Finset.mem_insert_self _ _⟩ b lam θ_bar hθ_bar_cand
    simp only [b, lam, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, WithLp.ofLp_zero, star_zero, zero_dotProduct, Complex.zero_re,
      add_zero] at hle
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖θ_bar - θ_upd‖ ^ 2 := by positivity
    have hzero : ‖θ_bar - θ_upd‖ ^ 2 = 0 := by linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm
  have hlag_upd : npspLagrangian μ θ_bar H_sj Γ_bar v_s b θ_upd lam w = 40 := by
    rw [hθ_upd_eq]
    simp [npspLagrangian_def, b, θ_bar, H_sj, Γ_bar, v_s, lam, w, μ, dotProduct, Matrix.mulVec]
    norm_num
  have hlag_alt : npspLagrangian μ θ_bar H_sj Γ_bar v_s b θ_alt lam w = 2 := by
    have hnorm : ‖b - θ_alt‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [b, θ_bar, θ_alt]
      norm_num
    have hinterf : star θ_alt ⬝ᵥ (H_sj 0 *ᵥ v_s) = 0 := by
      simp [θ_alt, H_sj, v_s, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    simp only [npspLagrangian_def, μ, hnorm, hinterf, norm_zero, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, w, Γ_bar]
    simp [b, θ_bar, lam]
    norm_num
  exact ⟨hθ_alt_mem, hθ_upd_eq, hlag_upd, hlag_alt, by linarith⟩

/-- Branch-cut counterexample witness for Euclidean angle quantization:
on the 2-bit codebook `\Phi = \{0, \pi/2, \pi, 3\pi/2\}` and `z = \exp(-0.9\pi i)` with
`\arg(z) = -0.9\pi`, `0` strictly minimizes Euclidean angle distance `|\varphi - \arg(z)|`
over `\Phi`, yet `3\pi/2` yields strictly larger cosine (`\cos(2.4\pi) > \cos(0.9\pi)`) and
strictly lower augmented Lagrangian cost. -/
theorem npsp_euclid_angle_erratum_witness :
    let Φ : Finset ℝ := {0, Real.pi / 2, Real.pi, 3 * Real.pi / 2}
    let z : ℂ := Complex.exp (Complex.I * ((-9 * Real.pi / 10 : ℝ) : ℂ))
    let θ_bar : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let b : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ z)
    let lam : EuclideanSpace ℂ (Fin 1) := 0
    let H_sj : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 0
    let Γ_bar : Fin 1 → ℝ := fun _ ↦ 0
    let v_s : EuclideanSpace ℂ (Fin 1) := 0
    let w : Fin 1 → ℝ := fun _ ↦ 0
    let θ_euclid : EuclideanSpace ℂ (Fin 1) :=
      WithLp.toLp 2 (fun _ ↦ (‖θ_bar 0‖ : ℂ) * Complex.exp (Complex.I * (0 : ℂ)))
    let θ_circ : EuclideanSpace ℂ (Fin 1) :=
      WithLp.toLp 2 (fun _ ↦
        (‖θ_bar 0‖ : ℂ) * Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)))
    Complex.arg z = -9 * Real.pi / 10 ∧
      (∀ φ ∈ Φ, φ ≠ 0 → |0 - Complex.arg z| < |φ - Complex.arg z|) ∧
      Real.cos (0 - Complex.arg z) < Real.cos (3 * Real.pi / 2 - Complex.arg z) ∧
      θ_euclid ∈ discretePhaseCandidateSet θ_bar Φ ∧
      θ_circ ∈ discretePhaseCandidateSet θ_bar Φ ∧
      npspLagrangian 1 θ_bar H_sj Γ_bar v_s b θ_circ lam w <
        npspLagrangian 1 θ_bar H_sj Γ_bar v_s b θ_euclid lam w ∧
      npspSplitLagrangian 1 θ_bar H_sj Γ_bar v_s b θ_circ lam w <
        npspSplitLagrangian 1 θ_bar H_sj Γ_bar v_s b θ_euclid lam w := by
  intro Φ z θ_bar b lam H_sj Γ_bar v_s w θ_euclid θ_circ
  have harg : Complex.arg z = -9 * Real.pi / 10 := by
    have hz : z = Complex.cos ((-9 * Real.pi / 10 : ℝ) : ℂ) +
        Complex.sin ((-9 * Real.pi / 10 : ℝ) : ℂ) * Complex.I := by
      dsimp [z]
      rw [mul_comm Complex.I, Complex.exp_mul_I]
    rw [hz, Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
  have heuclid : ∀ φ ∈ Φ, φ ≠ 0 → |0 - Complex.arg z| < |φ - Complex.arg z| := by
    intro φ hφ hne
    rw [harg]
    rcases by simpa [Φ] using hφ with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    all_goals
      rw [abs_of_pos (by linarith [Real.pi_pos]), abs_of_pos (by linarith [Real.pi_pos])]
      linarith [Real.pi_pos]
  have hcos : Real.cos (0 - Complex.arg z) < Real.cos (3 * Real.pi / 2 - Complex.arg z) := by
    rw [harg]
    have hcos_neg : Real.cos (0 - (-9 * Real.pi / 10)) < 0 := by
      rw [show (0 : ℝ) - (-9 * Real.pi / 10) = 9 * Real.pi / 10 by ring]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hcos_pos : 0 < Real.cos (3 * Real.pi / 2 - (-9 * Real.pi / 10)) := by
      rw [show 3 * Real.pi / 2 - (-9 * Real.pi / 10) = 2 * Real.pi / 5 + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact lt_trans hcos_neg hcos_pos
  have hmem_e : θ_euclid ∈ discretePhaseCandidateSet θ_bar Φ :=
    fun n ↦ by fin_cases n; exact ⟨0, by simp [Φ], by simp [θ_euclid]⟩
  have hmem_c : θ_circ ∈ discretePhaseCandidateSet θ_bar Φ :=
    fun n ↦ by fin_cases n; exact ⟨3 * Real.pi / 2, by simp [Φ], by rfl⟩
  have hz_norm : ‖z‖ = 1 := by
    have hz : z = Complex.exp (((-9 * Real.pi / 10 : ℝ) : ℂ) * Complex.I) := by
      simp [z, mul_comm]
    rw [hz, Complex.norm_exp_ofReal_mul_I]
  have hid_e := npsp_theta_subproblem_coord_identity 1 one_ne_zero θ_bar b θ_euclid lam
    (fun _ ↦ 0) (fun n ↦ by fin_cases n; simp [θ_euclid])
  have hid_c := npsp_theta_subproblem_coord_identity 1 one_ne_zero θ_bar b θ_circ lam
    (fun _ ↦ 3 * Real.pi / 2) (fun n ↦ by fin_cases n; rfl)
  have hsub_lt :
      (1 / 2 : ℝ) * ‖b - θ_circ‖ ^ 2 + (star lam ⬝ᵥ (b - θ_circ)).re <
        (1 / 2 : ℝ) * ‖b - θ_euclid‖ ^ 2 + (star lam ⬝ᵥ (b - θ_euclid)).re := by
    rw [hid_c, hid_e]
    simp only [zero_sub, Real.cos_neg] at hcos
    simpa [b, lam, θ_bar, hz_norm] using hcos
  have hlag :
      npspLagrangian 1 θ_bar H_sj Γ_bar v_s b θ_circ lam w <
        npspLagrangian 1 θ_bar H_sj Γ_bar v_s b θ_euclid lam w := by
    simp only [npspLagrangian_def, H_sj, v_s, w, Γ_bar, zero_mul, Finset.sum_const_zero,
      add_zero]
    linarith
  have hsplit :
      npspSplitLagrangian 1 θ_bar H_sj Γ_bar v_s b θ_circ lam w <
        npspSplitLagrangian 1 θ_bar H_sj Γ_bar v_s b θ_euclid lam w := by
    simp only [npspSplitLagrangian_def, H_sj, v_s, w, Γ_bar, zero_mul, Finset.sum_const_zero,
      add_zero]
    linarith
  exact ⟨harg, heuclid, hcos, hmem_e, hmem_c, hlag, hsplit⟩

/-- Continuous splitting variable update
`\mathbf{b}^{(k+1)} = \mathbf{Y}^{-1}(2\bar{\bm{\theta}} + \mu\bm{\theta}_d^{(k+1)} -`
`\bm{\lambda}^{(k)})` (`npsp_b_penalized_minimizer`). -/
noncomputable def npspBUpdate {J N M : ℕ} (μ : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N))
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (v_s : EuclideanSpace ℂ (Fin M))
    (θ_d lam : EuclideanSpace ℂ (Fin N)) (w : Fin J → ℝ) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 ((npspQuadMatrix μ H_sj v_s w)⁻¹ *ᵥ
    ((2 : ℂ) • θ_bar + (μ : ℂ) • θ_d - lam).ofLp)

theorem npspBUpdate_def {J N M : ℕ} (μ : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N))
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (v_s : EuclideanSpace ℂ (Fin M))
    (θ_d lam : EuclideanSpace ℂ (Fin N)) (w : Fin J → ℝ) :
    npspBUpdate μ θ_bar H_sj v_s θ_d lam w =
      WithLp.toLp 2 ((npspQuadMatrix μ H_sj v_s w)⁻¹ *ᵥ
        ((2 : ℂ) • θ_bar + (μ : ℂ) • θ_d - lam).ofLp) := by exact rfl

/-- Single iteration of the NPSP algorithm: freezes once
`F_{\mathrm{obj}}^{(k)} \le \varsigma`; otherwise updates `\bm{\theta}_d^{(k+1)}`,
`\mathbf{b}^{(k+1)}`, records the incumbent feasible solution if improved, and updates
`\bm{\lambda}^{(k+1)}` and `\mathbf{w}^{(k+1)}`. -/
noncomputable def npspStep {J N M : ℕ} (μ threshold : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) (hΦ : Φ.Nonempty)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) (st : NpspState J N) : NpspState J N :=
  if st.bestObj ≤ (threshold : WithTop ℝ) then
    st
  else
    let θ_d_next := npspThetaUpdate μ θ_bar Φ hΦ st.b st.lam
    let b_next := npspBUpdate μ θ_bar H_sj v_s θ_d_next st.lam st.w
    let lam_next := st.lam + (μ : ℂ) • (b_next - θ_d_next)
    let w_next := fun j ↦
      st.w j + μ * max (‖star θ_d_next ⬝ᵥ (H_sj j *ᵥ v_s)‖ ^ 2 - Γ_bar j) 0
    let obj := p5Objective θ_bar θ_d_next
    if (∀ j : Fin J, ‖star θ_d_next ⬝ᵥ (H_sj j *ᵥ v_s)‖ ^ 2 ≤ Γ_bar j) ∧
        (obj : WithTop ℝ) < st.bestObj then
      { b := b_next, lam := lam_next, w := w_next,
        bestObj := (obj : WithTop ℝ), bestTheta := θ_d_next }
    else
      { b := b_next, lam := lam_next, w := w_next,
        bestObj := st.bestObj, bestTheta := st.bestTheta }

theorem npspStep_def {J N M : ℕ} (μ threshold : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) (hΦ : Φ.Nonempty)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) (st : NpspState J N) :
    npspStep μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s st =
      if st.bestObj ≤ (threshold : WithTop ℝ) then st else
        let θ_d_next := npspThetaUpdate μ θ_bar Φ hΦ st.b st.lam
        let b_next := npspBUpdate μ θ_bar H_sj v_s θ_d_next st.lam st.w
        let lam_next := st.lam + (μ : ℂ) • (b_next - θ_d_next)
        let w_next := fun j ↦
          st.w j + μ * max (‖star θ_d_next ⬝ᵥ (H_sj j *ᵥ v_s)‖ ^ 2 - Γ_bar j) 0
        let obj := p5Objective θ_bar θ_d_next
        if (∀ j : Fin J, ‖star θ_d_next ⬝ᵥ (H_sj j *ᵥ v_s)‖ ^ 2 ≤ Γ_bar j) ∧
            (obj : WithTop ℝ) < st.bestObj then
          { b := b_next, lam := lam_next, w := w_next,
            bestObj := (obj : WithTop ℝ), bestTheta := θ_d_next }
        else
          { b := b_next, lam := lam_next, w := w_next,
            bestObj := st.bestObj, bestTheta := st.bestTheta } := by exact rfl

/-- `k`-step trajectory of the NPSP algorithm. -/
noncomputable def npspRun {J N M : ℕ} (μ threshold : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) (hΦ : Φ.Nonempty)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) (st₀ : NpspState J N) : ℕ → NpspState J N
  | 0 => st₀
  | k + 1 => npspStep μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s
      (npspRun μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s st₀ k)

@[simp]
theorem npspRun_zero {J N M : ℕ} (μ threshold : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) (hΦ : Φ.Nonempty)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) (st₀ : NpspState J N) :
    npspRun μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s st₀ 0 = st₀ := by exact rfl

@[simp]
theorem npspRun_succ {J N M : ℕ} (μ threshold : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) (hΦ : Φ.Nonempty)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) (st₀ : NpspState J N) (k : ℕ) :
    npspRun μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s st₀ (k + 1) =
      npspStep μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s
        (npspRun μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s st₀ k) := by exact rfl

/-- Nonnegativity of the interference multipliers `\mathbf{w} \succeq 0` is preserved by every
NPSP step when `0 \le \mu`. -/
theorem npspStep_w_nonneg {J N M : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (threshold : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) (hΦ : Φ.Nonempty)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) {st : NpspState J N} (hw : ∀ j, 0 ≤ st.w j) :
    ∀ j, 0 ≤ (npspStep μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s st).w j := by
  intro j
  rw [npspStep_def]
  split_ifs with hstop
  · exact hw j
  · dsimp only
    split_ifs with hfeas
    · exact add_nonneg (hw j) (mul_nonneg hμ (le_max_right _ 0))
    · exact add_nonneg (hw j) (mul_nonneg hμ (le_max_right _ 0))

/-- Nonnegativity of `\mathbf{w}` is preserved throughout `npspRun`. -/
theorem npspRun_w_nonneg {J N M : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (threshold : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) (hΦ : Φ.Nonempty)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) {st₀ : NpspState J N} (hw₀ : ∀ j, 0 ≤ st₀.w j) (k : ℕ) :
    ∀ j, 0 ≤ (npspRun μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s st₀ k).w j := by
  induction k with
  | zero => exact hw₀
  | succ k ih => exact npspStep_w_nonneg hμ threshold θ_bar Φ hΦ H_sj Γ_bar v_s ih

private lemma npspStep_bestObj_le {J N M : ℕ} (μ threshold : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) (hΦ : Φ.Nonempty)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) (st : NpspState J N) :
    (npspStep μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s st).bestObj ≤ st.bestObj := by
  rw [npspStep_def]
  split_ifs with hstop
  · exact le_rfl
  · dsimp only
    split_ifs with hfeas
    · exact le_of_lt hfeas.2
    · exact le_rfl

private lemma npspStep_feasible_of_lt_top {J N M : ℕ} (μ threshold : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) (hΦ : Φ.Nonempty)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) {st : NpspState J N}
    (hinv : st.bestObj < ⊤ →
      st.bestTheta ∈ p5FeasibleSet θ_bar Φ H_sj Γ_bar v_s ∧
        st.bestObj = (p5Objective θ_bar st.bestTheta : WithTop ℝ)) :
    (npspStep μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s st).bestObj < ⊤ →
      (npspStep μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s st).bestTheta ∈
          p5FeasibleSet θ_bar Φ H_sj Γ_bar v_s ∧
        (npspStep μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s st).bestObj =
          (p5Objective θ_bar
            (npspStep μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s st).bestTheta : WithTop ℝ) := by
  rw [npspStep_def]
  split_ifs with hstop
  · exact hinv
  · dsimp only
    split_ifs with hfeas
    · intro _
      dsimp only
      exact ⟨⟨npspThetaUpdate_mem_discretePhaseCandidateSet μ θ_bar Φ hΦ st.b st.lam,
        hfeas.1⟩, rfl⟩
    · exact hinv

/-- Feasibility and objective consistency invariant of the NPSP algorithm:
whenever `F_{\mathrm{obj}}^{(k)} < +\infty` (starting from a valid initial state such as
`npspInit` with `F_{\mathrm{obj}}^{(0)} = +\infty`), the recorded solution `\bm{\theta}_o`
belongs to `p5FeasibleSet` and
`F_{\mathrm{obj}}^{(k)} = \|\bar{\bm{\theta}} - \bm{\theta}_o\|^2`. -/
theorem npspRun_feasible_of_lt_top {J N M : ℕ} (μ threshold : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) (hΦ : Φ.Nonempty)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) {st₀ : NpspState J N}
    (hst₀ : st₀.bestObj < ⊤ →
      st₀.bestTheta ∈ p5FeasibleSet θ_bar Φ H_sj Γ_bar v_s ∧
        st₀.bestObj = (p5Objective θ_bar st₀.bestTheta : WithTop ℝ))
    (k : ℕ) :
    (npspRun μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s st₀ k).bestObj < ⊤ →
      (npspRun μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s st₀ k).bestTheta ∈
          p5FeasibleSet θ_bar Φ H_sj Γ_bar v_s ∧
        (npspRun μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s st₀ k).bestObj =
          (p5Objective θ_bar
            (npspRun μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s st₀ k).bestTheta : WithTop ℝ) := by
  induction k with
  | zero => exact hst₀
  | succ k ih => exact npspStep_feasible_of_lt_top μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s ih

/-- Monotonicity of the best feasible P5 objective `F_{\mathrm{obj}}^{(k)}` along NPSP
iterations: `F_{\mathrm{obj}}^{(k')} \le F_{\mathrm{obj}}^{(k)}` for
`k \le k'`. -/
theorem npspRun_monotone {J N M : ℕ} (μ threshold : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) (hΦ : Φ.Nonempty)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) (st₀ : NpspState J N) {k k' : ℕ} (hkk' : k ≤ k') :
    (npspRun μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s st₀ k').bestObj ≤
      (npspRun μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s st₀ k).bestObj := by
  induction hkk' with
  | refl => exact le_rfl
  | step _ ih =>
    exact le_trans (npspStep_bestObj_le μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s _) ih

/-- Threshold termination certificate for the NPSP algorithm: if at iteration
`k` (starting from `npspInit`) the recorded objective satisfies
`F_{\mathrm{obj}}^{(k)} \le \varsigma`, then the output `\bm{\theta}_o` is feasible for P5 and
achieves `\|\bar{\bm{\theta}} - \bm{\theta}_o\|^2 \le \varsigma`. -/
theorem npspRun_threshold {J N M : ℕ} (μ threshold : ℝ)
    (θ_bar : EuclideanSpace ℂ (Fin N)) (Φ : Finset ℝ) (hΦ : Φ.Nonempty)
    (H_sj : Fin J → Matrix (Fin N) (Fin M) ℂ) (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (b₀ lam₀ : EuclideanSpace ℂ (Fin N)) (w₀ : Fin J → ℝ)
    (θ₀ : EuclideanSpace ℂ (Fin N)) (k : ℕ)
    (hthr : (npspRun μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s
      (npspInit b₀ lam₀ w₀ θ₀) k).bestObj ≤ (threshold : WithTop ℝ)) :
    let st := npspRun μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s (npspInit b₀ lam₀ w₀ θ₀) k
    st.bestTheta ∈ p5FeasibleSet θ_bar Φ H_sj Γ_bar v_s ∧
      p5Objective θ_bar st.bestTheta ≤ threshold := by
  intro st
  have hlt_top : st.bestObj < ⊤ :=
    lt_of_le_of_lt hthr (WithTop.coe_lt_top threshold)
  have hinit : (npspInit b₀ lam₀ w₀ θ₀).bestObj < ⊤ →
      (npspInit b₀ lam₀ w₀ θ₀).bestTheta ∈ p5FeasibleSet θ_bar Φ H_sj Γ_bar v_s ∧
        (npspInit b₀ lam₀ w₀ θ₀).bestObj =
          (p5Objective θ_bar (npspInit b₀ lam₀ w₀ θ₀).bestTheta : WithTop ℝ) := by
    simp [npspInit_def]
  obtain ⟨hfeas, hobj⟩ :=
    npspRun_feasible_of_lt_top μ threshold θ_bar Φ hΦ H_sj Γ_bar v_s hinit k hlt_top
  refine ⟨hfeas, ?_⟩
  rw [hobj] at hthr
  exact WithTop.coe_le_coe.mp hthr

/-- Intended-domain inhabitation and non-vacuity witness on a `J = 2` primary-network,
`N = 2` RIS-element, `M = 2` transmit-antenna configuration with 1-bit codebook `{0, π}`:
starting from `npspInit`, one step of `npspRun` reaches a finite objective below threshold `1`,
producing a concrete feasible discrete-phase RIS vector in `p5FeasibleSet`. -/
theorem exists_nondegenerate_npspRun_witness :
    ∃ (θ_bar : EuclideanSpace ℂ (Fin 2)) (Φ : Finset ℝ) (hΦ : Φ.Nonempty)
      (H_sj : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (Γ_bar : Fin 2 → ℝ)
      (v_s : EuclideanSpace ℂ (Fin 2)),
      (∀ n, ‖θ_bar n‖ = 1) ∧ v_s ≠ 0 ∧ H_sj 0 *ᵥ v_s ≠ 0 ∧ (∀ j, 0 < Γ_bar j) ∧
      let st₁ := npspRun 1 1 θ_bar Φ hΦ H_sj Γ_bar v_s (npspInit θ_bar 0 (fun _ ↦ 1) 0) 1
      st₁.bestObj ≤ (1 : WithTop ℝ) ∧
        st₁.bestTheta ∈ p5FeasibleSet θ_bar Φ H_sj Γ_bar v_s ∧
        p5Objective θ_bar st₁.bestTheta ≤ 1 := by
  let θ_bar : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
  let Φ : Finset ℝ := {0, Real.pi}
  have hΦ : Φ.Nonempty := ⟨0, by simp [Φ]⟩
  let H_sj : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ (1 / 2 : ℂ) • 1
  let Γ_bar : Fin 2 → ℝ := fun _ ↦ 4
  let v_s : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
  refine ⟨θ_bar, Φ, hΦ, H_sj, Γ_bar, v_s, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    simp [θ_bar]
  · intro hv
    have h0 : v_s 0 = 0 := by rw [hv]; simp
    simp [v_s] at h0
  · intro hzero
    have h0 : (H_sj 0 *ᵥ v_s) 0 = 0 := congrFun hzero 0
    simp [H_sj, v_s, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  · intro j
    simp [Γ_bar]
  · dsimp only
    set θ₁ := npspThetaUpdate 1 θ_bar Φ hΦ θ_bar 0
    have hθ₁_cand : θ₁ ∈ discretePhaseCandidateSet θ_bar Φ :=
      npspThetaUpdate_mem_discretePhaseCandidateSet 1 θ_bar Φ hΦ θ_bar 0
    have hθ₁_eq : θ₁ = θ_bar := by
      have hmin := npspThetaUpdate_minimizer (μ := 1) (by norm_num) θ_bar Φ hΦ θ_bar 0
      have hθ_bar_cand : θ_bar ∈ discretePhaseCandidateSet θ_bar Φ := by
        intro n
        exact ⟨0, by simp [Φ], by simp [θ_bar]⟩
      have hle := hmin θ_bar hθ_bar_cand
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, WithLp.ofLp_zero, star_zero, zero_dotProduct, Complex.zero_re, add_zero] at hle
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖θ_bar - θ₁‖ ^ 2 := by positivity
      have hzero : ‖θ_bar - θ₁‖ ^ 2 = 0 := by linarith
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm
    have hfeas₁ : ∀ j : Fin 2, ‖star θ₁ ⬝ᵥ (H_sj j *ᵥ v_s)‖ ^ 2 ≤ Γ_bar j := by
      intro j
      rw [hθ₁_eq]
      simp [θ_bar, H_sj, v_s, Γ_bar, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      norm_num
    have hobj₁ : p5Objective θ_bar θ₁ = 0 := by
      rw [hθ₁_eq, p5Objective_def, sub_self, norm_zero, sq]
      ring
    have hstep_obj :
        (npspRun 1 1 θ_bar Φ hΦ H_sj Γ_bar v_s (npspInit θ_bar 0 (fun _ ↦ 1) 0) 1).bestObj ≤
          ((1 : ℝ) : WithTop ℝ) := by
      simp only [npspRun_succ, npspRun_zero, npspStep_def, npspInit_def]
      split_ifs with hstop hcond
      · exact absurd hstop (by simp)
      · dsimp only
        rw [show npspThetaUpdate 1 θ_bar Φ hΦ θ_bar 0 = θ₁ from rfl, hobj₁]
        exact WithTop.coe_le_coe.mpr (by norm_num)
      · exfalso
        exact hcond ⟨hfeas₁, WithTop.coe_lt_top _⟩
    have hthr := npspRun_threshold 1 1 θ_bar Φ hΦ H_sj Γ_bar v_s θ_bar 0 (fun _ ↦ 1) 0 1 hstep_obj
    exact ⟨hstep_obj, hthr.1, hthr.2⟩

end

end Papers.arxiv_2203_00508
