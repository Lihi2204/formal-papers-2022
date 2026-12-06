module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Götz, "Analysis of an SIR--model
   with global and local infections", arXiv:2202.00322 (v1), https://arxiv.org/abs/2202.00322.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00322.ModelAndJacobian
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic
import PaperLib.Analysis.ODE.FirstInstability
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Global (`p = 1`) and Local (`p = 0`) Equilibria and Stability

This module formalizes Subsections 3.1 and 3.2 of Thomas Götz, *"Analysis of an SIR--model with
global and local infections"*, analyzing the two extremal regimes of the pair-approximation SIR
system:

1. **Global model (`p = 1`, `q = 0`)**: reduction of the `(S, I)` subsystem to the classical
   Kermack–McKendrick ODE system, the endemic equilibrium `(S₁*, I₁*, X₁*, Y₁*)` above the
   epidemic threshold `β > \tilde{\beta}_1 = γ + μ`, uniqueness among states with `S ≠ 1`,
   Hurwitz stability of the `4 × 4` Jacobian, and nonlinear local asymptotic stability of the
   endemic equilibrium via the Poincaré–Lyapunov theorem.
2. **Local model (`p = 0`, `q = 1`)**: reduction of the endemic equilibrium condition to the
   quadratic polynomial `P₀(S) = (12 + C₀) S² + (3 C₀ - 3 μ / β) S - 9 μ / β`, existence and
   uniqueness of the positive root `S₀*` for `β > \bar{\beta}`, critical threshold
   `\tilde{\beta}_0 = 2 (γ + 2 μ)(γ + μ) / (γ + 3 μ)`, existence in `(0, 1)` iff
   `β > \tilde{\beta}_0`, numerical benchmark at `(γ, μ) = (1, 1/2)`, complete equilibrium
   classification on `S ∈ (0, 1]`, high-transmission asymptotics as `β → +∞`, and exact spectrum
   and linear stability threshold of the disease-free Jacobian `J₀⁰`.

## Main declarations

- `Papers.arxiv_2202_00322.kermackMcKendrickRHS`,
  `Papers.arxiv_2202_00322.pairModelRHS_one_proj`: classical Kermack–McKendrick subsystem
  for `p = 1`.
- `Papers.arxiv_2202_00322.globalThreshold`, `Papers.arxiv_2202_00322.globalEqS`,
  `Papers.arxiv_2202_00322.globalEqI`, `Papers.arxiv_2202_00322.globalEqX`,
  `Papers.arxiv_2202_00322.globalEqY`: endemic equilibrium and threshold `\tilde{\beta}_1`.
- `Papers.arxiv_2202_00322.pairModelRHS_globalEq`, `Papers.arxiv_2202_00322.globalEq_unique`,
  `Papers.arxiv_2202_00322.globalEq_linearlyStable`,
  `Papers.arxiv_2202_00322.globalEq_asymptoticallyStable`: existence, uniqueness, linear
  stability, and nonlinear local asymptotic stability of the global endemic equilibrium.
- `Papers.arxiv_2202_00322.localQuadP0`, `Papers.arxiv_2202_00322.localLeadPosThreshold`,
  `Papers.arxiv_2202_00322.localThreshold`, `Papers.arxiv_2202_00322.localEqS`: local
  equilibrium polynomial `P₀(S)`, thresholds `\bar{\beta}` and `\tilde{\beta}_0`, and endemic root
  `S₀*`.
- `Papers.arxiv_2202_00322.localEqS_mem_Ioo_iff`,
  `Papers.arxiv_2202_00322.pairModelRHS_zero_eq_zero_iff`: threshold equivalence and complete
  equilibrium classification for `p = 0`.
- `Papers.arxiv_2202_00322.tendsto_localEqS_atTop_of_gt`,
  `Papers.arxiv_2202_00322.tendsto_localEqS_atTop_of_le`,
  `Papers.arxiv_2202_00322.tendsto_localEqI_atTop_of_gt`,
  `Papers.arxiv_2202_00322.tendsto_localEqI_atTop_of_le`: `β → +∞` limits.
- `Papers.arxiv_2202_00322.localDiseaseFreeJacobian`,
  `Papers.arxiv_2202_00322.spectrum_localDiseaseFreeJacobian`,
  `Papers.arxiv_2202_00322.localDiseaseFree_linearlyStable_iff`: eigenvalues and linear stability
  of the disease-free equilibrium in the local model.

## Source correspondence

- `goetz_sir_globallocal.tex` (`arXiv:2202.00322v1`), Section 3,
  Subsection 3.1 (lines 124–140) and Subsection 3.2 (lines 143–228,
  endemic root `S₀*` at lines 165–169).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_00322

private lemma vec2_apply_zero (S I : ℝ) : (![S, I] : Fin 2 → ℝ) 0 = S := rfl
private lemma vec2_apply_one (S I : ℝ) : (![S, I] : Fin 2 → ℝ) 1 = I := rfl

private lemma vec4_apply_zero (S I X Y : ℝ) : (![S, I, X, Y] : Fin 4 → ℝ) 0 = S := rfl
private lemma vec4_apply_one (S I X Y : ℝ) : (![S, I, X, Y] : Fin 4 → ℝ) 1 = I := rfl
private lemma vec4_apply_two (S I X Y : ℝ) : (![S, I, X, Y] : Fin 4 → ℝ) 2 = X := rfl
private lemma vec4_apply_three (S I X Y : ℝ) : (![S, I, X, Y] : Fin 4 → ℝ) 3 = Y := rfl

private lemma vec2_eq_zero_iff (v : Fin 2 → ℝ) :
    v = 0 ↔ v 0 = 0 ∧ v 1 = 0 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

private lemma vec4_eq_zero_iff (v : Fin 4 → ℝ) :
    v = 0 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

/-! ### Subsection 3.1: Global Model (`p = 1`) -/

/-- Classical Kermack–McKendrick two-compartment SIR vector field for `(S, I)`. -/
noncomputable def kermackMcKendrickRHS (β γ μ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![μ * (1 - x 0) - β * x 0 * x 1, β * x 0 * x 1 - (γ + μ) * x 1]

/-- Unfolding lemma for `kermackMcKendrickRHS`. -/
theorem kermackMcKendrickRHS_def (β γ μ : ℝ) (x : Fin 2 → ℝ) :
    kermackMcKendrickRHS β γ μ x =
      ![μ * (1 - x 0) - β * x 0 * x 1, β * x 0 * x 1 - (γ + μ) * x 1] := by
  unfold kermackMcKendrickRHS; rfl

@[simp]
theorem kermackMcKendrickRHS_zero (β γ μ : ℝ) (x : Fin 2 → ℝ) :
    kermackMcKendrickRHS β γ μ x 0 = μ * (1 - x 0) - β * x 0 * x 1 := by
  unfold kermackMcKendrickRHS; rfl

@[simp]
theorem kermackMcKendrickRHS_one (β γ μ : ℝ) (x : Fin 2 → ℝ) :
    kermackMcKendrickRHS β γ μ x 1 = β * x 0 * x 1 - (γ + μ) * x 1 := by
  unfold kermackMcKendrickRHS; rfl

/-- For `p = 1`, the first two components of `pairModelRHS` coincide with the classical
Kermack–McKendrick SIR vector field. -/
theorem pairModelRHS_one_proj (β γ μ : ℝ) (x : Fin 4 → ℝ) :
    ![pairModelRHS β γ μ 1 x 0, pairModelRHS β γ μ 1 x 1] =
      kermackMcKendrickRHS β γ μ ![x 0, x 1] := by
  ext i
  fin_cases i <;>
    simp [pairModelRHS_zero, pairModelRHS_one, kermackMcKendrickRHS_zero,
      kermackMcKendrickRHS_one]

/-- Factored equilibrium function `G₁(S) = β * S / (γ + μ) - 1` for `p = 1`. -/
noncomputable def eqFactorG1 (β γ μ S : ℝ) : ℝ :=
  β * S / (γ + μ) - 1

/-- Unfolding lemma for `eqFactorG1`. -/
theorem eqFactorG1_def (β γ μ S : ℝ) :
    eqFactorG1 β γ μ S = β * S / (γ + μ) - 1 := by
  unfold eqFactorG1; rfl

/-- Equilibrium residual `F₁(S) = μ * (1 - S) * G₁(S)` for `p = 1`. -/
noncomputable def eqResidualF1 (β γ μ S : ℝ) : ℝ :=
  μ * (1 - S) * eqFactorG1 β γ μ S

/-- Unfolding lemma for `eqResidualF1`. -/
theorem eqResidualF1_def (β γ μ S : ℝ) :
    eqResidualF1 β γ μ S = μ * (1 - S) * eqFactorG1 β γ μ S := by
  unfold eqResidualF1; rfl

/-- Stationary points of the Kermack–McKendrick subsystem are determined by
`I = eqInfected γ μ S` and `F₁(S) = 0`. -/
theorem kermackMcKendrickRHS_eq_zero_iff {β γ μ S I : ℝ} (hγμ : γ + μ ≠ 0) :
    kermackMcKendrickRHS β γ μ ![S, I] = 0 ↔
      I = eqInfected γ μ S ∧ eqResidualF1 β γ μ S = 0 := by
  rw [vec2_eq_zero_iff]
  simp only [kermackMcKendrickRHS_zero, kermackMcKendrickRHS_one,
    vec2_apply_zero, vec2_apply_one]
  constructor
  · rintro ⟨h0, h1⟩
    have hI : I = eqInfected γ μ S := by
      simp only [eqInfected_def]
      have hsum : μ * (1 - S) - (γ + μ) * I = 0 := by linarith
      field_simp [hγμ]
      linarith
    refine ⟨hI, ?_⟩
    rw [hI] at h1
    simp only [eqResidualF1_def, eqFactorG1_def, eqInfected_def] at h1 ⊢
    field_simp [hγμ] at h1 ⊢
    linarith
  · rintro ⟨rfl, hF⟩
    simp only [eqResidualF1_def, eqFactorG1_def, eqInfected_def] at hF ⊢
    field_simp [hγμ] at hF ⊢
    constructor <;> linarith

/-- Critical transmission threshold `\tilde{\beta}_1 = γ + μ` for the global model `p = 1`. -/
noncomputable def globalThreshold (γ μ : ℝ) : ℝ :=
  γ + μ

/-- Unfolding lemma for `globalThreshold`. -/
theorem globalThreshold_def (γ μ : ℝ) :
    globalThreshold γ μ = γ + μ := by
  unfold globalThreshold; rfl

/-- Endemic susceptible equilibrium `S₁* = (γ + μ) / β` for `p = 1`. -/
noncomputable def globalEqS (β γ μ : ℝ) : ℝ :=
  (γ + μ) / β

/-- Unfolding lemma for `globalEqS`. -/
theorem globalEqS_def (β γ μ : ℝ) :
    globalEqS β γ μ = (γ + μ) / β := by
  unfold globalEqS; rfl

/-- Endemic infected equilibrium `I₁* = μ / (γ + μ) - μ / β` for `p = 1`. -/
noncomputable def globalEqI (β γ μ : ℝ) : ℝ :=
  μ / (γ + μ) - μ / β

/-- Unfolding lemma for `globalEqI`. -/
theorem globalEqI_def (β γ μ : ℝ) :
    globalEqI β γ μ = μ / (γ + μ) - μ / β := by
  unfold globalEqI; rfl

/-- Endemic `SS`-pair equilibrium `X₁* = 2 (S₁*)²` for `p = 1`. -/
noncomputable def globalEqX (β γ μ : ℝ) : ℝ :=
  2 * (globalEqS β γ μ) ^ 2

/-- Unfolding lemma for `globalEqX`. -/
theorem globalEqX_def (β γ μ : ℝ) :
    globalEqX β γ μ = 2 * (globalEqS β γ μ) ^ 2 := by
  unfold globalEqX; rfl

/-- Endemic `SI`-pair equilibrium `Y₁* = 4 S₁* I₁*` for `p = 1`. -/
noncomputable def globalEqY (β γ μ : ℝ) : ℝ :=
  4 * globalEqS β γ μ * globalEqI β γ μ

/-- Unfolding lemma for `globalEqY`. -/
theorem globalEqY_def (β γ μ : ℝ) :
    globalEqY β γ μ = 4 * globalEqS β γ μ * globalEqI β γ μ := by
  unfold globalEqY; rfl

/-- Equivalence between the rational expression `(4 μ + 2 β X₁*) / (γ + 2 μ + β I₁*) * I₁*`
and `Y₁* = 4 S₁* I₁*`. -/
theorem globalEqY_eq_fraction {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    (4 * μ + 2 * β * globalEqX β γ μ) / (γ + 2 * μ + β * globalEqI β γ μ) *
      globalEqI β γ μ = globalEqY β γ μ := by
  have hβ0 : β ≠ 0 := hβ.ne'
  have hγμ : γ + μ ≠ 0 := by linarith
  have hrew : γ + 2 * μ + β * (μ / (γ + μ) - μ / β) =
      ((γ + μ) ^ 2 + β * μ) / (γ + μ) := by
    field_simp [hβ0, hγμ]; ring
  have hden : (γ + μ) ^ 2 + β * μ ≠ 0 := by positivity
  simp only [globalEqY_def, globalEqX_def, globalEqS_def, globalEqI_def]
  rw [hrew]
  field_simp [hβ0, hγμ, hden]
  ring

/-- The global endemic state `(S₁*, I₁*, X₁*, Y₁*)` is an equilibrium of the 4D system
at `p = 1`. -/
theorem pairModelRHS_globalEq {β γ μ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    pairModelRHS β γ μ 1
      ![globalEqS β γ μ, globalEqI β γ μ, globalEqX β γ μ, globalEqY β γ μ] = 0 := by
  have hβ0 : β ≠ 0 := hβ.ne'
  have hγμ : γ + μ ≠ 0 := by linarith
  rw [vec4_eq_zero_iff]
  simp only [pairModelRHS_zero, pairModelRHS_one, pairModelRHS_two, pairModelRHS_three,
    vec4_apply_zero, vec4_apply_one, vec4_apply_two, vec4_apply_three,
    globalEqY_def, globalEqX_def, globalEqS_def, globalEqI_def]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (field_simp [hβ0, hγμ]; ring)

/-- For `β > \tilde{\beta}_1 = γ + μ` with `γ, μ > 0`, the global endemic equilibrium satisfies
`0 < S₁* < 1`, `0 < I₁*`, `0 < X₁*`, and `0 < Y₁*`. -/
theorem globalEq_pos_and_lt_one {β γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hβ : globalThreshold γ μ < β) :
    0 < globalEqS β γ μ ∧ globalEqS β γ μ < 1 ∧ 0 < globalEqI β γ μ ∧
      0 < globalEqX β γ μ ∧ 0 < globalEqY β γ μ := by
  rw [globalThreshold_def] at hβ
  have hγμ_pos : 0 < γ + μ := by linarith
  have hβ_pos : 0 < β := by linarith
  have hS_pos : 0 < globalEqS β γ μ := div_pos hγμ_pos hβ_pos
  have hS_lt : globalEqS β γ μ < 1 := (div_lt_one hβ_pos).mpr hβ
  have hI_pos : 0 < globalEqI β γ μ := by
    simp only [globalEqI_def, sub_pos]
    exact div_lt_div_of_pos_left hμ hγμ_pos hβ
  have hX_pos : 0 < globalEqX β γ μ := by
    simp only [globalEqX_def]
    positivity
  have hY_pos : 0 < globalEqY β γ μ := by
    simp only [globalEqY_def]
    positivity
  exact ⟨hS_pos, hS_lt, hI_pos, hX_pos, hY_pos⟩

/-- Any equilibrium `(S, I, X, Y)` of the `p = 1` model with `S ≠ 1` coincides with
`(S₁*, I₁*, X₁*, Y₁*)`. -/
theorem globalEq_unique {β γ μ S I X Y : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    (hRHS : pairModelRHS β γ μ 1 ![S, I, X, Y] = 0) (hS : S ≠ 1) :
    S = globalEqS β γ μ ∧ I = globalEqI β γ μ ∧
      X = globalEqX β γ μ ∧ Y = globalEqY β γ μ := by
  have hβ0 : β ≠ 0 := hβ.ne'
  have hγμ : γ + μ ≠ 0 := by linarith
  rw [vec4_eq_zero_iff] at hRHS
  rcases hRHS with ⟨h0, h1, h2, h3⟩
  simp only [pairModelRHS_zero, pairModelRHS_one, pairModelRHS_two, pairModelRHS_three,
    vec4_apply_zero, vec4_apply_one, vec4_apply_two, vec4_apply_three] at h0 h1 h2 h3
  have hI_form : I = eqInfected γ μ S := by
    simp only [eqInfected_def]
    have hsum : μ * (1 - S) - (γ + μ) * I = 0 := by linarith
    field_simp [hγμ]
    linarith
  have hI_ne : I ≠ 0 := by
    rw [hI_form, eqInfected_def]
    have h1S : 1 - S ≠ 0 := sub_ne_zero.mpr (Ne.symm hS)
    exact mul_ne_zero (div_ne_zero hμ.ne' hγμ) h1S
  have hSeq : S = globalEqS β γ μ := by
    simp only [globalEqS_def]
    have hfac : (β * S - (γ + μ)) * I = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hlin | hIz
    · field_simp [hβ0]
      linarith
    · exact absurd hIz hI_ne
  have hIeq : I = globalEqI β γ μ := by
    rw [hI_form, hSeq, eqInfected_def, globalEqI_def, globalEqS_def]
    field_simp [hβ0, hγμ]
  have hXeq : X = globalEqX β γ μ := by
    rw [hSeq, hIeq] at h2
    simp only [globalEqX_def, globalEqS_def, globalEqI_def] at h2 ⊢
    field_simp [hβ0, hγμ] at h2 ⊢
    have hmul : μ * (β ^ 2 * X - 2 * (γ + μ) ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hμ0 | hX0
    · exact absurd hμ0 hμ.ne'
    · linarith
  have hYeq : Y = globalEqY β γ μ := by
    rw [hIeq, hXeq] at h3
    have hden : γ + 2 * μ + β * globalEqI β γ μ ≠ 0 := by
      simp only [globalEqI_def]
      intro hzero
      field_simp [hβ0, hγμ] at hzero
      nlinarith
    have hYlin : (γ + 2 * μ + β * globalEqI β γ μ) * Y =
        (4 * μ + 2 * β * globalEqX β γ μ) * globalEqI β γ μ := by
      linarith
    have hYdiv : Y = (4 * μ + 2 * β * globalEqX β γ μ) /
        (γ + 2 * μ + β * globalEqI β γ μ) * globalEqI β γ μ := by
      rw [div_mul_eq_mul_div, eq_div_iff hden]
      linarith
    rw [hYdiv, globalEqY_eq_fraction hβ hγ hμ]
  exact ⟨hSeq, hIeq, hXeq, hYeq⟩

private lemma quadratic_re_neg_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {w : ℂ}
    (hw : w ^ 2 + (a : ℂ) * w + (b : ℂ) = 0) : w.re < 0 := by
  have hre : w.re ^ 2 - w.im ^ 2 + a * w.re + b = 0 := by
    have h := congrArg Complex.re hw
    simp only [sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at h
    linarith
  have him : (2 * w.re + a) * w.im = 0 := by
    have h := congrArg Complex.im hw
    simp only [sq, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.zero_im] at h
    linarith
  rcases mul_eq_zero.mp him with hlin | him0
  · linarith
  · rw [him0] at hre
    nlinarith

/-- For `β > \tilde{\beta}_1 = γ + μ` with `γ, μ > 0`, every complex eigenvalue of the Jacobian
at `(S₁*, I₁*, X₁*, Y₁*)` has strictly negative real part, so the global endemic equilibrium
is linearly asymptotically stable. -/
theorem globalEq_linearlyStable {β γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hβ : globalThreshold γ μ < β) :
    ∀ w ∈ spectrum ℂ
      ((jacobianMatrix β γ μ 1
        ![globalEqS β γ μ, globalEqI β γ μ, globalEqX β γ μ, globalEqY β γ μ]).map
        Complex.ofReal), w.re < 0 := by
  have ⟨_, _, hI_pos, _, _⟩ := globalEq_pos_and_lt_one hγ hμ hβ
  rw [globalThreshold_def] at hβ
  have hβ_pos : 0 < β := by linarith
  have hβ0 : β ≠ 0 := hβ_pos.ne'
  set xStar : Fin 4 → ℝ :=
    ![globalEqS β γ μ, globalEqI β γ μ, globalEqX β γ μ, globalEqY β γ μ]
  set J : Matrix (Fin 4) (Fin 4) ℝ := jacobianMatrix β γ μ 1 xStar
  intro w hw
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hw
  set M : Matrix (Fin 4) (Fin 4) ℂ :=
    algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) w - J.map Complex.ofReal
  have hdet : M.det =
      ((w + (μ + β * globalEqI β γ μ : ℝ)) * w + ((γ + μ) * β * globalEqI β γ μ : ℝ)) *
        (w + (2 * μ + 2 * β * globalEqI β γ μ : ℝ)) *
        (w + (γ + 2 * μ + β * globalEqI β γ μ : ℝ)) := by
    have hM (i j : Fin 4) :
        M i j = (if i = j then w else 0) - ((J i j : ℝ) : ℂ) := by
      simp [M, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
    have h00 : M 0 0 = w + (μ + β * globalEqI β γ μ : ℝ) := by
      rw [hM]; dsimp only [J, xStar]; rw [jacobianMatrix_0_0, vec4_apply_one]; push_cast; ring
    have h01 : M 0 1 = (γ + μ : ℝ) := by
      rw [hM]; dsimp only [J, xStar]; rw [jacobianMatrix_0_1, vec4_apply_zero, globalEqS_def]
      norm_num; norm_cast; exact mul_div_cancel₀ (γ + μ) hβ0
    have h02 : M 0 2 = 0 := by
      rw [hM]; dsimp only [J]; rw [jacobianMatrix_0_2]; norm_num
    have h03 : M 0 3 = 0 := by
      rw [hM]; dsimp only [J]; rw [jacobianMatrix_0_3]; norm_num
    have h10 : M 1 0 = -(β * globalEqI β γ μ : ℝ) := by
      rw [hM]; dsimp only [J, xStar]; rw [jacobianMatrix_1_0, vec4_apply_one]; push_cast; ring
    have h11 : M 1 1 = w := by
      rw [hM]; dsimp only [J, xStar]; rw [jacobianMatrix_1_1, vec4_apply_zero, globalEqS_def]
      simp only [↓reduceIte, sub_eq_self, Complex.ofReal_eq_zero]; field_simp [hβ0]; ring
    have h12 : M 1 2 = 0 := by
      rw [hM]; dsimp only [J]; rw [jacobianMatrix_1_2]; norm_num
    have h13 : M 1 3 = 0 := by
      rw [hM]; dsimp only [J]; rw [jacobianMatrix_1_3]; norm_num
    have h22 : M 2 2 = w + (2 * μ + 2 * β * globalEqI β γ μ : ℝ) := by
      rw [hM]; dsimp only [J, xStar]; rw [jacobianMatrix_2_2, vec4_apply_one]; push_cast; ring
    have h23 : M 2 3 = 0 := by
      rw [hM]; dsimp only [J]; rw [jacobianMatrix_2_3]; norm_num
    have h33 : M 3 3 = w + (γ + 2 * μ + β * globalEqI β γ μ : ℝ) := by
      rw [hM]; dsimp only [J, xStar]; rw [jacobianMatrix_3_3, vec4_apply_one]; push_cast; ring
    rw [Matrix.det_fin_four, h00, h01, h02, h03, h10, h11, h12, h13, h22, h23, h33]
    push_cast
    ring
  rw [hdet] at hw
  rcases mul_eq_zero.mp hw with h12 | h3
  · rcases mul_eq_zero.mp h12 with hquad | h2
    · have ha : 0 < μ + β * globalEqI β γ μ := by positivity
      have hb : 0 < (γ + μ) * β * globalEqI β γ μ := by positivity
      refine quadratic_re_neg_of_pos ha hb ?_
      convert hquad using 1
      push_cast
      ring
    · have hw2 : w = -((2 * μ + 2 * β * globalEqI β γ μ : ℝ) : ℂ) :=
        eq_neg_of_add_eq_zero_left h2
      rw [hw2, Complex.neg_re, Complex.ofReal_re]
      linarith [mul_pos hβ_pos hI_pos]
  · have hw3 : w = -((γ + 2 * μ + β * globalEqI β γ μ : ℝ) : ℂ) :=
      eq_neg_of_add_eq_zero_left h3
    rw [hw3, Complex.neg_re, Complex.ofReal_re]
    linarith [mul_pos hβ_pos hI_pos]

private lemma globalEq_isHurwitzStable {β γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hβ : globalThreshold γ μ < β) :
    (jacobianMatrix β γ μ 1
      ![globalEqS β γ μ, globalEqI β γ μ, globalEqX β γ μ, globalEqY β γ μ]).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  set J : Matrix (Fin 4) (Fin 4) ℝ :=
    jacobianMatrix β γ μ 1
      ![globalEqS β γ μ, globalEqI β γ μ, globalEqX β γ μ, globalEqY β γ μ]
  have hm : J.map Complex.ofReal = J.map (algebraMap ℝ ℂ) := rfl
  have hdet : (algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) z - J.map Complex.ofReal).det = 0 := by
    have heq : algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) z - J.map Complex.ofReal =
        Matrix.scalar (Fin 4) z - J.map (algebraMap ℝ ℂ) := by
      ext i j
      simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Matrix.scalar_apply, hm]
    rw [heq, ← Matrix.eval_charpoly (J.map (algebraMap ℝ ℂ)) z, Matrix.charpoly_map,
      Polynomial.eval_map_algebraMap, hz]
  have hspec : z ∈ spectrum ℂ (J.map Complex.ofReal) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    exact hdet
  exact globalEq_linearlyStable hγ hμ hβ z hspec

/-- For `β > \tilde{\beta}_1 = γ + μ` with `γ, μ > 0`, the global endemic equilibrium
`(S₁*, I₁*, X₁*, Y₁*)` of the 4D nonlinear ODE system (`p = 1`) is locally asymptotically stable
(both Lyapunov stable and locally attractive for forward ODE trajectories). -/
theorem globalEq_asymptoticallyStable {β γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hβ : globalThreshold γ μ < β) :
    ODE.IsLocallyAsymptoticallyStable (pairModelRHS β γ μ 1)
      ![globalEqS β γ μ, globalEqI β γ μ, globalEqX β γ μ, globalEqY β γ μ] := by
  have ⟨hS_pos, _, _, _, _⟩ := globalEq_pos_and_lt_one hγ hμ hβ
  have hβ_pos : 0 < β := lt_trans (by rw [globalThreshold_def]; positivity) hβ
  have hf0 : pairModelRHS β γ μ 1
      ![globalEqS β γ μ, globalEqI β γ μ, globalEqX β γ μ, globalEqY β γ μ] = 0 :=
    pairModelRHS_globalEq hβ_pos hγ hμ
  have hfderiv : HasFDerivAt (pairModelRHS β γ μ 1)
      (LinearMap.toContinuousLinearMap
        (jacobianMatrix β γ μ 1
          ![globalEqS β γ μ, globalEqI β γ μ, globalEqX β γ μ, globalEqY β γ μ]).mulVecLin)
      ![globalEqS β γ μ, globalEqI β γ μ, globalEqX β γ μ, globalEqY β γ μ] :=
    hasFDerivAt_pairModelRHS β γ μ 1 hS_pos.ne'
  exact PaperLib.ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    hf0 hfderiv (globalEq_isHurwitzStable hγ hμ hβ)

/-! ### Subsection 3.2: Local Model (`p = 0`) -/

/-- Stationary `SI`-pair density `Y₀(S) = 4 μ / β * (1 - S)` in the purely local model `p = 0`. -/
noncomputable def localEqY (β μ S : ℝ) : ℝ :=
  4 * μ / β * (1 - S)

/-- Unfolding lemma for `localEqY`. -/
theorem localEqY_def (β μ S : ℝ) :
    localEqY β μ S = 4 * μ / β * (1 - S) := by
  unfold localEqY; rfl

/-- Stationary `SS`-pair density `X₀(S) = 8 S² / (S + 3)` in the purely local model `p = 0`. -/
noncomputable def localEqX (S : ℝ) : ℝ :=
  8 * S ^ 2 / (S + 3)

/-- Unfolding lemma for `localEqX`. -/
theorem localEqX_def (S : ℝ) :
    localEqX S = 8 * S ^ 2 / (S + 3) := by
  unfold localEqX; rfl

/-- Agreement of `localEqY` with `eqActivePairs` at `p = 0`. -/
theorem localEqY_eq_eqActivePairs (β γ μ S : ℝ) :
    localEqY β μ S = eqActivePairs β γ μ 0 S := by
  simp [localEqY_def, eqActivePairs_def]

/-- Agreement of `localEqX` with `eqSusceptiblePairs` at `p = 0`. -/
theorem localEqX_eq_eqSusceptiblePairs (β γ μ S : ℝ) :
    localEqX S = eqSusceptiblePairs β γ μ 0 S := by
  simp [localEqX_def, eqSusceptiblePairs_def, eqSusceptibleDenom_def]

/-- Constant `C₀ = 4 μ / (γ + μ) - (4 γ + 5 μ) / β - 1` appearing in `G₀(S)` and `P₀(S)`. -/
noncomputable def localConstC0 (β γ μ : ℝ) : ℝ :=
  4 * μ / (γ + μ) - (4 * γ + 5 * μ) / β - 1

/-- Unfolding lemma for `localConstC0`. -/
theorem localConstC0_def (β γ μ : ℝ) :
    localConstC0 β γ μ = 4 * μ / (γ + μ) - (4 * γ + 5 * μ) / β - 1 := by
  unfold localConstC0; rfl

/-- Factored equilibrium function `G₀(S) = 12 S / (S + 3) - 3 μ / (β S) + C₀` for `p = 0`. -/
noncomputable def localFactorG0 (β γ μ S : ℝ) : ℝ :=
  12 * S / (S + 3) - 3 * μ / (β * S) + localConstC0 β γ μ

/-- Unfolding lemma for `localFactorG0`. -/
theorem localFactorG0_def (β γ μ S : ℝ) :
    localFactorG0 β γ μ S = 12 * S / (S + 3) - 3 * μ / (β * S) + localConstC0 β γ μ := by
  unfold localFactorG0; rfl

/-- Agreement of `localFactorG0` with `eqFactorG` at `p = 0`. -/
theorem localFactorG0_eq_eqFactorG_zero {β γ μ S : ℝ}
    (hβ : β ≠ 0) (hγμ : γ + μ ≠ 0) (hS : S ≠ 0) (hS3 : S + 3 ≠ 0) :
    localFactorG0 β γ μ S = eqFactorG β γ μ 0 S := by
  simp only [localFactorG0_def, localConstC0_def, eqFactorG_def,
    eqSusceptiblePairs_def, eqSusceptibleDenom_def, eqActivePairs_def]
  field_simp [hβ, hγμ, hS, hS3]
  ring

/-- Quadratic polynomial `P₀(S) = (12 + C₀) S² + (3 C₀ - 3 μ / β) S - 9 μ / β`
whose roots determine the endemic equilibria of the local model `p = 0`. -/
noncomputable def localQuadP0 (β γ μ : ℝ) : Polynomial ℝ :=
  Polynomial.C (12 + localConstC0 β γ μ) * Polynomial.X ^ 2 +
    Polynomial.C (3 * localConstC0 β γ μ - 3 * μ / β) * Polynomial.X -
    Polynomial.C (9 * μ / β)

/-- Unfolding lemma for `localQuadP0`. -/
theorem localQuadP0_def (β γ μ : ℝ) :
    localQuadP0 β γ μ =
      Polynomial.C (12 + localConstC0 β γ μ) * Polynomial.X ^ 2 +
        Polynomial.C (3 * localConstC0 β γ μ - 3 * μ / β) * Polynomial.X -
        Polynomial.C (9 * μ / β) := by
  unfold localQuadP0; rfl

/-- Evaluation formula for `localQuadP0`. -/
theorem localQuadP0_eval (β γ μ S : ℝ) :
    (localQuadP0 β γ μ).eval S =
      (12 + localConstC0 β γ μ) * S ^ 2 +
        (3 * localConstC0 β γ μ - 3 * μ / β) * S - 9 * μ / β := by
  simp [localQuadP0_def, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]

/-- Identity `P₀(S) = S (S + 3) G₀(S)`. -/
theorem localQuadP0_eval_eq_mul_localFactorG0 {β γ μ S : ℝ}
    (hβ : β ≠ 0) (hS : S ≠ 0) (hS3 : S + 3 ≠ 0) :
    (localQuadP0 β γ μ).eval S = S * (S + 3) * localFactorG0 β γ μ S := by
  simp only [localQuadP0_eval, localFactorG0_def]
  field_simp [hβ, hS, hS3]
  ring

/-- Value `P₀(0) = -9 μ / β`. -/
theorem localQuadP0_eval_zero (β γ μ : ℝ) :
    (localQuadP0 β γ μ).eval 0 = -9 * μ / β := by
  simp only [localQuadP0_eval]
  ring

/-- Strict negativity `P₀(0) < 0` for `β, μ > 0`. -/
theorem localQuadP0_eval_zero_neg {β γ μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) :
    (localQuadP0 β γ μ).eval 0 < 0 := by
  rw [localQuadP0_eval_zero]
  exact div_neg_of_neg_of_pos (by linarith) hβ

/-- Value `P₀(1) = 12 + 4 C₀ - 12 μ / β`. -/
theorem localQuadP0_eval_one (β γ μ : ℝ) :
    (localQuadP0 β γ μ).eval 1 = 12 + 4 * localConstC0 β γ μ - 12 * μ / β := by
  simp only [localQuadP0_eval]
  ring

/-- Threshold `\bar{\beta} = (4 γ + 5 μ) / (11 γ + 15 μ) * (γ + μ)` above which
the leading coefficient `12 + C₀` of `P₀` is strictly positive. -/
noncomputable def localLeadPosThreshold (γ μ : ℝ) : ℝ :=
  (4 * γ + 5 * μ) / (11 * γ + 15 * μ) * (γ + μ)

/-- Unfolding lemma for `localLeadPosThreshold`. -/
theorem localLeadPosThreshold_def (γ μ : ℝ) :
    localLeadPosThreshold γ μ = (4 * γ + 5 * μ) / (11 * γ + 15 * μ) * (γ + μ) := by
  unfold localLeadPosThreshold; rfl

/-- Critical transmission threshold `\tilde{\beta}_0 = 2 (γ + 2 μ)(γ + μ) / (γ + 3 μ)`
for the endemic equilibrium of the local model `p = 0`. -/
noncomputable def localThreshold (γ μ : ℝ) : ℝ :=
  2 * (γ + 2 * μ) * (γ + μ) / (γ + 3 * μ)

/-- Unfolding lemma for `localThreshold`. -/
theorem localThreshold_def (γ μ : ℝ) :
    localThreshold γ μ = 2 * (γ + 2 * μ) * (γ + μ) / (γ + 3 * μ) := by
  unfold localThreshold; rfl

/-- Positive root `S₀*` of `P₀(S)` in the local model `p = 0`
(Subsection 3.2, lines 165–169). -/
noncomputable def localEqS (β γ μ : ℝ) : ℝ :=
  3 / (2 * (12 + localConstC0 β γ μ)) *
    (μ / β - localConstC0 β γ μ +
      √((localConstC0 β γ μ - μ / β) ^ 2 + 4 * μ / β * (12 + localConstC0 β γ μ)))

/-- Unfolding lemma for `localEqS`. -/
theorem localEqS_def (β γ μ : ℝ) :
    localEqS β γ μ =
      3 / (2 * (12 + localConstC0 β γ μ)) *
        (μ / β - localConstC0 β γ μ +
          √((localConstC0 β γ μ - μ / β) ^ 2 + 4 * μ / β * (12 + localConstC0 β γ μ))) := by
  unfold localEqS; rfl

/-- Endemic infected compartment `I₀* = μ / (γ + μ) * (1 - S₀*)` in the local model `p = 0`. -/
noncomputable def localEqI (β γ μ : ℝ) : ℝ :=
  eqInfected γ μ (localEqS β γ μ)

/-- Unfolding lemma for `localEqI`. -/
theorem localEqI_def (β γ μ : ℝ) :
    localEqI β γ μ = eqInfected γ μ (localEqS β γ μ) := by
  unfold localEqI; rfl

/-- Endemic `SS`-pair density `X₀* = 8 (S₀*)² / (S₀* + 3)` in the local model `p = 0`. -/
noncomputable def localEqXStar (β γ μ : ℝ) : ℝ :=
  localEqX (localEqS β γ μ)

/-- Unfolding lemma for `localEqXStar`. -/
theorem localEqXStar_def (β γ μ : ℝ) :
    localEqXStar β γ μ = localEqX (localEqS β γ μ) := by
  unfold localEqXStar; rfl

/-- Endemic `SI`-pair density `Y₀* = 4 μ / β * (1 - S₀*)` in the local model `p = 0`. -/
noncomputable def localEqYStar (β γ μ : ℝ) : ℝ :=
  localEqY β μ (localEqS β γ μ)

/-- Unfolding lemma for `localEqYStar`. -/
theorem localEqYStar_def (β γ μ : ℝ) :
    localEqYStar β γ μ = localEqY β μ (localEqS β γ μ) := by
  unfold localEqYStar; rfl

/-- Strict ordering `\bar{\beta} < \tilde{\beta}_0` for `γ, μ > 0`. -/
theorem localLeadPosThreshold_lt_localThreshold {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) :
    localLeadPosThreshold γ μ < localThreshold γ μ := by
  simp only [localLeadPosThreshold_def, localThreshold_def]
  have h1 : 0 < 11 * γ + 15 * μ := by linarith
  have h2 : 0 < γ + 3 * μ := by linarith
  rw [div_mul_eq_mul_div, div_lt_div_iff₀ h1 h2, ← sub_pos]
  have hid : 2 * (γ + 2 * μ) * (γ + μ) * (11 * γ + 15 * μ) -
      (4 * γ + 5 * μ) * (γ + μ) * (γ + 3 * μ) =
      18 * γ ^ 3 + 75 * γ ^ 2 * μ + 102 * γ * μ ^ 2 + 45 * μ ^ 3 := by ring
  rw [hid]
  positivity

private lemma localLeadPosThreshold_pos {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) :
    0 < localLeadPosThreshold γ μ := by
  simp only [localLeadPosThreshold_def]
  positivity

private lemma localLeadCoeff_pos_of_gt {β γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hβ : localLeadPosThreshold γ μ < β) :
    0 < 12 + localConstC0 β γ μ := by
  have hβ_pos : 0 < β := lt_trans (localLeadPosThreshold_pos hγ hμ) hβ
  have hγμ : 0 < γ + μ := by linarith
  have h11 : 0 < 11 * γ + 15 * μ := by linarith
  simp only [localLeadPosThreshold_def] at hβ
  rw [div_mul_eq_mul_div, div_lt_iff₀ h11] at hβ
  simp only [localConstC0_def]
  have hrew : 12 + (4 * μ / (γ + μ) - (4 * γ + 5 * μ) / β - 1) =
      ((11 * γ + 15 * μ) * β - (4 * γ + 5 * μ) * (γ + μ)) / ((γ + μ) * β) := by
    field_simp [hγμ.ne', hβ_pos.ne']
    ring
  rw [hrew]
  exact div_pos (by linarith) (mul_pos hγμ hβ_pos)

private lemma localDiscriminant_pos {β γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hβ : localLeadPosThreshold γ μ < β) :
    0 < (localConstC0 β γ μ - μ / β) ^ 2 + 4 * μ / β * (12 + localConstC0 β γ μ) := by
  have hβ_pos : 0 < β := lt_trans (localLeadPosThreshold_pos hγ hμ) hβ
  have ha : 0 < 12 + localConstC0 β γ μ := localLeadCoeff_pos_of_gt hγ hμ hβ
  have hsq : 0 ≤ (localConstC0 β γ μ - μ / β) ^ 2 := sq_nonneg _
  have hterm : 0 < 4 * μ / β * (12 + localConstC0 β γ μ) := by positivity
  linarith

/-- For `β > \bar{\beta}` with `γ, μ > 0`, `S₀*` is strictly positive. -/
theorem localEqS_pos {β γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hβ : localLeadPosThreshold γ μ < β) :
    0 < localEqS β γ μ := by
  have hβ_pos : 0 < β := lt_trans (localLeadPosThreshold_pos hγ hμ) hβ
  have ha : 0 < 12 + localConstC0 β γ μ := localLeadCoeff_pos_of_gt hγ hμ hβ
  set c := μ / β - localConstC0 β γ μ
  set D := (localConstC0 β γ μ - μ / β) ^ 2 + 4 * μ / β * (12 + localConstC0 β γ μ)
  have hc2 : c ^ 2 < D := by
    simp only [c, D]
    have hterm : 0 < 4 * μ / β * (12 + localConstC0 β γ μ) := by positivity
    nlinarith
  have habs : |c| < √D := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg c) hc2
  have hnum : 0 < c + √D := by
    linarith [neg_abs_le c]
  simp only [localEqS_def]
  exact mul_pos (div_pos (by norm_num) (by linarith)) hnum

/-- `S₀*` is a root of the quadratic polynomial `P₀(S)` whenever `β > \bar{\beta}`. -/
theorem localEqS_isRoot {β γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hβ : localLeadPosThreshold γ μ < β) :
    (localQuadP0 β γ μ).eval (localEqS β γ μ) = 0 := by
  have ha : 12 + localConstC0 β γ μ ≠ 0 := (localLeadCoeff_pos_of_gt hγ hμ hβ).ne'
  have hD : 0 ≤ (localConstC0 β γ μ - μ / β) ^ 2 + 4 * μ / β * (12 + localConstC0 β γ μ) :=
    (localDiscriminant_pos hγ hμ hβ).le
  simp only [localQuadP0_eval, localEqS_def]
  set r := √((localConstC0 β γ μ - μ / β) ^ 2 + 4 * μ / β * (12 + localConstC0 β γ μ))
  have hr2 : r ^ 2 = (localConstC0 β γ μ - μ / β) ^ 2 + 4 * μ / β * (12 + localConstC0 β γ μ) :=
    Real.sq_sqrt hD
  field_simp [ha]
  linear_combination 9 * hr2

/-- For `β > \bar{\beta}` with `γ, μ > 0`, `S₀*` is the unique strictly positive root of `P₀`. -/
theorem localEqS_unique_pos_root {β γ μ S : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hβ : localLeadPosThreshold γ μ < β)
    (hS : 0 < S) (hroot : (localQuadP0 β γ μ).eval S = 0) :
    S = localEqS β γ μ := by
  have hβ_pos : 0 < β := lt_trans (localLeadPosThreshold_pos hγ hμ) hβ
  have ha : 0 < 12 + localConstC0 β γ μ := localLeadCoeff_pos_of_gt hγ hμ hβ
  have hD : 0 < (localConstC0 β γ μ - μ / β) ^ 2 + 4 * μ / β * (12 + localConstC0 β γ μ) :=
    localDiscriminant_pos hγ hμ hβ
  have hroot0 := localEqS_isRoot hγ hμ hβ
  set a := 12 + localConstC0 β γ μ
  set b := 3 * localConstC0 β γ μ - 3 * μ / β
  set S0 := localEqS β γ μ
  have hdiff : (localQuadP0 β γ μ).eval S - (localQuadP0 β γ μ).eval S0 =
      (S - S0) * (a * (S + S0) + b) := by
    simp only [localQuadP0_eval, a, b]
    ring
  rw [hroot, hroot0, sub_zero] at hdiff
  have hsum_pos : 0 < a * (S + S0) + b := by
    have ha0 : 12 + localConstC0 β γ μ ≠ 0 := ha.ne'
    set c := localConstC0 β γ μ - μ / β
    set D := c ^ 2 + 4 * μ / β * a
    set r := √D
    have hS0_rel : a * S0 + b = 3 / 2 * (c + r) := by
      simp only [S0, localEqS_def, a, b]
      change (12 + localConstC0 β γ μ) *
          (3 / (2 * (12 + localConstC0 β γ μ)) * (μ / β - localConstC0 β γ μ + r)) +
        (3 * localConstC0 β γ μ - 3 * μ / β) = 3 / 2 * (c + r)
      simp only [c]
      field_simp [ha0]
      ring
    have hc2 : c ^ 2 < D := by
      simp only [D]
      have hterm : 0 < 4 * μ / β * a := by positivity
      linarith
    have habs : |c| < r := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg c) hc2
    have hpos2 : 0 < c + r := by linarith [neg_abs_le c]
    have haS : 0 < a * S := mul_pos ha hS
    have hrew : a * (S + S0) + b = a * S + (a * S0 + b) := by ring
    rw [hrew, hS0_rel]
    linarith
  rcases mul_eq_zero.mp hdiff.symm with hsub | hsum0
  · exact sub_eq_zero.mp hsub
  · linarith

private lemma localQuadP0_eval_one_factor {β γ μ : ℝ} (hβ : β ≠ 0) (hγμ : γ + μ ≠ 0) :
    (localQuadP0 β γ μ).eval 1 =
      8 * ((γ + 3 * μ) / (γ + μ) - 2 * (γ + 2 * μ) / β) := by
  simp only [localQuadP0_eval_one, localConstC0_def]
  field_simp [hβ, hγμ]
  ring

/-- `P₀(1) = 0` if and only if `β = \tilde{\beta}_0` (for `β, γ, μ > 0`). -/
theorem localQuadP0_eval_one_eq_zero_iff {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    (localQuadP0 β γ μ).eval 1 = 0 ↔ β = localThreshold γ μ := by
  have hγμ : 0 < γ + μ := by linarith
  have hγ3μ : 0 < γ + 3 * μ := by linarith
  rw [localQuadP0_eval_one_factor hβ.ne' hγμ.ne', localThreshold_def]
  constructor
  · intro h
    have heq : (γ + 3 * μ) / (γ + μ) = 2 * (γ + 2 * μ) / β := by linarith
    rw [div_eq_div_iff hγμ.ne' hβ.ne'] at heq
    rw [eq_div_iff hγ3μ.ne']
    linarith
  · intro h
    rw [h]
    field_simp [hγμ.ne', hγ3μ.ne']
    ring

/-- `P₀(1) > 0` if and only if `β > \tilde{\beta}_0` (for `β, γ, μ > 0`). -/
theorem localQuadP0_eval_one_pos_iff {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    0 < (localQuadP0 β γ μ).eval 1 ↔ localThreshold γ μ < β := by
  have hγμ : 0 < γ + μ := by linarith
  have hγ3μ : 0 < γ + 3 * μ := by linarith
  rw [localQuadP0_eval_one_factor hβ.ne' hγμ.ne', localThreshold_def]
  constructor
  · intro h
    have hlt : 2 * (γ + 2 * μ) / β < (γ + 3 * μ) / (γ + μ) := by linarith
    rw [div_lt_div_iff₀ hβ hγμ] at hlt
    rw [div_lt_iff₀ hγ3μ]
    linarith
  · intro h
    rw [div_lt_iff₀ hγ3μ] at h
    have hlt : 2 * (γ + 2 * μ) / β < (γ + 3 * μ) / (γ + μ) := by
      rw [div_lt_div_iff₀ hβ hγμ]
      linarith
    linarith

/-- For `β > \bar{\beta}` with `γ, μ > 0`, the positive root `S₀*` lies in `(0, 1)`
if and only if `β > \tilde{\beta}_0`. -/
theorem localEqS_mem_Ioo_iff {β γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hβ : localLeadPosThreshold γ μ < β) :
    localEqS β γ μ ∈ Set.Ioo 0 1 ↔ localThreshold γ μ < β := by
  have hβ_pos : 0 < β := lt_trans (localLeadPosThreshold_pos hγ hμ) hβ
  have ha : 0 < 12 + localConstC0 β γ μ := localLeadCoeff_pos_of_gt hγ hμ hβ
  have ha0 : 12 + localConstC0 β γ μ ≠ 0 := ha.ne'
  have hD : 0 ≤ (localConstC0 β γ μ - μ / β) ^ 2 + 4 * μ / β * (12 + localConstC0 β γ μ) :=
    (localDiscriminant_pos hγ hμ hβ).le
  have hS0_pos : 0 < localEqS β γ μ := localEqS_pos hγ hμ hβ
  rw [← localQuadP0_eval_one_pos_iff hβ_pos hγ hμ]
  set a := 12 + localConstC0 β γ μ
  set r := √((localConstC0 β γ μ - μ / β) ^ 2 + 4 * μ / β * a)
  set S_neg := 3 / (2 * a) * (μ / β - localConstC0 β γ μ - r)
  have hS_neg : S_neg < 0 := by
    have hc2 : (μ / β - localConstC0 β γ μ) ^ 2 <
        (localConstC0 β γ μ - μ / β) ^ 2 + 4 * μ / β * a := by
      have hterm : 0 < 4 * μ / β * a := by positivity
      nlinarith
    have habs : |μ / β - localConstC0 β γ μ| < r := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hc2
    have hnum : μ / β - localConstC0 β γ μ - r < 0 := by
      linarith [le_abs_self (μ / β - localConstC0 β γ μ)]
    exact mul_neg_of_pos_of_neg (div_pos (by norm_num) (by linarith)) hnum
  have hfac1 : (localQuadP0 β γ μ).eval 1 = a * (1 - localEqS β γ μ) * (1 - S_neg) := by
    have hr2 : r ^ 2 = (localConstC0 β γ μ - μ / β) ^ 2 + 4 * μ / β * a := Real.sq_sqrt hD
    have ha0' : a ≠ 0 := ha.ne'
    simp only [localQuadP0_eval_one, localEqS_def, S_neg]
    change 12 + 4 * localConstC0 β γ μ - 12 * μ / β =
      a * (1 - 3 / (2 * a) * (μ / β - localConstC0 β γ μ + r)) *
        (1 - 3 / (2 * a) * (μ / β - localConstC0 β γ μ - r))
    field_simp [ha0']
    have hsq :
        (β * a * 2 - 3 * (μ - localConstC0 β γ μ * β + β * r)) *
          (β * a * 2 - 3 * (μ - localConstC0 β γ μ * β - β * r)) =
        (β * a * 2 - 3 * (μ - localConstC0 β γ μ * β)) ^ 2 - 9 * β ^ 2 * r ^ 2 := by ring
    rw [hsq, hr2]
    simp only [a]
    field_simp [hβ_pos.ne']
    ring
  simp only [Set.mem_Ioo, hS0_pos, true_and]
  rw [hfac1]
  have hpos_prod : 0 < a * (1 - S_neg) := mul_pos ha (by linarith)
  constructor
  · intro hlt
    have h1 : 0 < 1 - localEqS β γ μ := by linarith
    calc 0 < (a * (1 - S_neg)) * (1 - localEqS β γ μ) := mul_pos hpos_prod h1
      _ = a * (1 - localEqS β γ μ) * (1 - S_neg) := by ring
  · intro hpos
    by_contra hle
    push Not at hle
    have h1 : 1 - localEqS β γ μ ≤ 0 := by linarith
    have h2 : a * (1 - localEqS β γ μ) * (1 - S_neg) ≤ 0 := by
      calc a * (1 - localEqS β γ μ) * (1 - S_neg)
          = (a * (1 - S_neg)) * (1 - localEqS β γ μ) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos_prod.le h1
    linarith

private lemma localQuadP0_at_threshold_factor {γ μ S : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) :
    (localQuadP0 (localThreshold γ μ) γ μ).eval S =
      (S - 1) * (((18 * γ ^ 2 + 57 * γ * μ + 45 * μ ^ 2) /
        (2 * (γ + μ) * (γ + 2 * μ))) * S + 9 * μ / localThreshold γ μ) := by
  have hγμ : 0 < γ + μ := by linarith
  have hγ2μ : 0 < γ + 2 * μ := by linarith
  have hγ3μ : 0 < γ + 3 * μ := by linarith
  simp only [localQuadP0_eval, localConstC0_def, localThreshold_def]
  field_simp [hγμ.ne', hγ2μ.ne', hγ3μ.ne']
  ring

/-- For `0 < β < \tilde{\beta}_0` with `γ, μ > 0`, `P₀(S)` is strictly negative on `(0, 1]`,
so no root exists in `Set.Ioc 0 1`. -/
theorem localQuadP0_neg_on_Ioc_of_lt {β γ μ S : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hβ_lt : β < localThreshold γ μ)
    (hS : S ∈ Set.Ioc 0 1) :
    (localQuadP0 β γ μ).eval S < 0 := by
  rcases hS with ⟨hS_pos, hS_le⟩
  set βc := localThreshold γ μ
  have hβc_pos : 0 < βc := lt_trans hβ hβ_lt
  have hcrit_le : (localQuadP0 βc γ μ).eval S ≤ 0 := by
    rw [localQuadP0_at_threshold_factor hγ hμ]
    have hpos : 0 < ((18 * γ ^ 2 + 57 * γ * μ + 45 * μ ^ 2) /
        (2 * (γ + μ) * (γ + 2 * μ))) * S + 9 * μ / βc := by
      positivity
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
  have hdiff_neg : (localQuadP0 β γ μ).eval S - (localQuadP0 βc γ μ).eval S < 0 := by
    have hdiff : (localQuadP0 β γ μ).eval S - (localQuadP0 βc γ μ).eval S =
        (1 / βc - 1 / β) * ((4 * γ + 5 * μ) * S ^ 2 + (12 * γ + 18 * μ) * S + 9 * μ) := by
      simp only [localQuadP0_eval, localConstC0_def]
      field_simp [hβ.ne', hβc_pos.ne']
      ring
    have hinv_neg : 1 / βc - 1 / β < 0 := by
      rw [sub_neg]
      exact one_div_lt_one_div_of_lt hβ hβ_lt
    have hquad_pos : 0 < (4 * γ + 5 * μ) * S ^ 2 + (12 * γ + 18 * μ) * S + 9 * μ := by
      positivity
    rw [hdiff]
    exact mul_neg_of_neg_of_pos hinv_neg hquad_pos
  linarith

/-- For `0 < β ≤ \tilde{\beta}_0` with `γ, μ > 0`, `P₀(S)` has no root in the open interval
`(0, 1)`. -/
theorem localQuadP0_no_root_Ioo_of_le {β γ μ S : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hβ_le : β ≤ localThreshold γ μ)
    (hS : S ∈ Set.Ioo 0 1) :
    (localQuadP0 β γ μ).eval S ≠ 0 := by
  rcases lt_or_eq_of_le hβ_le with hlt | rfl
  · exact (localQuadP0_neg_on_Ioc_of_lt hβ hγ hμ hlt ⟨hS.1, hS.2.le⟩).ne
  · rw [localQuadP0_at_threshold_factor hγ hμ]
    have hpos : 0 < ((18 * γ ^ 2 + 57 * γ * μ + 45 * μ ^ 2) /
        (2 * (γ + μ) * (γ + 2 * μ))) * S + 9 * μ / localThreshold γ μ := by
      have ht : 0 < localThreshold γ μ := by
        simp only [localThreshold_def]; positivity
      have hS_pos := hS.1
      positivity
    exact mul_ne_zero (by linarith [hS.2]) hpos.ne'

/-- Numerical benchmark from Subsection 3.2: for `γ = 1` and `μ = 1/2`, the critical local
transmission threshold equals `\tilde{\beta}_0 = 12 / 5`. -/
theorem localThreshold_benchmark :
    localThreshold 1 (1 / 2) = 12 / 5 := by
  norm_num [localThreshold_def]

/-- Benchmark at `(γ, μ) = (1, 1/2)` and `β = 2 < 12/5`: no root of `P₀` exists in `(0, 1]`. -/
theorem localBenchmark_no_root_at_two {S : ℝ} (hS : S ∈ Set.Ioc 0 1) :
    (localQuadP0 2 1 (1 / 2)).eval S ≠ 0 := by
  refine (localQuadP0_neg_on_Ioc_of_lt (by norm_num) (by norm_num) (by norm_num) ?_ hS).ne
  rw [localThreshold_benchmark]
  norm_num

/-- Benchmark at `(γ, μ) = (1, 1/2)` and `β = 3 > 12/5`: the endemic root `S₀*` exists in
`(0, 1)`. -/
theorem localBenchmark_root_mem_Ioo_at_three :
    localEqS 3 1 (1 / 2) ∈ Set.Ioo 0 1 := by
  rw [localEqS_mem_Ioo_iff (by norm_num) (by norm_num)]
  · rw [localThreshold_benchmark]
    norm_num
  · norm_num [localLeadPosThreshold_def]

/-- Complete equilibrium classification for the local model `p = 0` on `S ∈ (0, 1]`:
the disease-free equilibrium `(1, 0, 2, 0)` always exists, and an endemic equilibrium
`(S₀*, I₀*, X₀*, Y₀*)` with `S₀* ∈ (0, 1)` exists if and only if `β > \tilde{\beta}_0`. -/
theorem pairModelRHS_zero_eq_zero_iff {β γ μ S I X Y : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hS : S ∈ Set.Ioc 0 1) :
    pairModelRHS β γ μ 0 ![S, I, X, Y] = 0 ↔
      (S = 1 ∧ I = 0 ∧ X = 2 ∧ Y = 0) ∨
        (localThreshold γ μ < β ∧ S = localEqS β γ μ ∧ I = localEqI β γ μ ∧
          X = localEqXStar β γ μ ∧ Y = localEqYStar β γ μ) := by
  rcases hS with ⟨hS_pos, hS_le⟩
  have hS0 : S ≠ 0 := hS_pos.ne'
  have hS3 : S + 3 ≠ 0 := by linarith
  have hγμ : γ + μ ≠ 0 := by linarith
  have hQ : eqSusceptibleDenom β γ μ 0 S ≠ 0 := by
    simp only [eqSusceptibleDenom_def, zero_mul, zero_div, add_zero]
    linarith
  rw [pairModelRHS_eq_zero_iff hβ.ne' hμ.ne' hγμ (by norm_num) hS0 hQ]
  rw [eqResidualF_eq_mul_eqFactorG hβ.ne' hγμ (by norm_num) hS0]
  rw [← localFactorG0_eq_eqFactorG_zero hβ.ne' hγμ hS0 hS3]
  have hG0_iff : localFactorG0 β γ μ S = 0 ↔ (localQuadP0 β γ μ).eval S = 0 := by
    rw [localQuadP0_eval_eq_mul_localFactorG0 hβ.ne' hS0 hS3]
    exact ⟨fun h ↦ by simp [h], fun h ↦ by
      rcases mul_eq_zero.mp h with h1 | h2
      · exfalso
        exact mul_ne_zero hS0 hS3 h1
      · exact h2⟩
  constructor
  · rintro ⟨rfl, rfl, rfl, hmul⟩
    rcases mul_eq_zero.mp hmul with h1S | hG0
    · have hS1 : S = 1 := by
        rcases mul_eq_zero.mp h1S with hμ0 | h1S0
        · exact absurd hμ0 hμ.ne'
        · linarith
      subst hS1
      left
      refine ⟨rfl, eqInfected_one γ μ, ?_, ?_⟩
      · simp [eqSusceptiblePairs_one]
      · simp [eqActivePairs_one]
    · have hP0 : (localQuadP0 β γ μ).eval S = 0 := hG0_iff.mp hG0
      rcases eq_or_lt_of_le hS_le with rfl | hS_lt1
      · left
        refine ⟨rfl, eqInfected_one γ μ, ?_, ?_⟩
        · simp [eqSusceptiblePairs_one]
        · simp [eqActivePairs_one]
      · right
        have hβ_gt : localThreshold γ μ < β := by
          by_contra hle
          push Not at hle
          exact localQuadP0_no_root_Ioo_of_le hβ hγ hμ hle ⟨hS_pos, hS_lt1⟩ hP0
        have hβ_lead : localLeadPosThreshold γ μ < β :=
          lt_trans (localLeadPosThreshold_lt_localThreshold hγ hμ) hβ_gt
        have hSeq : S = localEqS β γ μ := localEqS_unique_pos_root hγ hμ hβ_lead hS_pos hP0
        subst hSeq
        refine ⟨hβ_gt, rfl, ?_, ?_, ?_⟩
        · simp [localEqI_def]
        · rw [← localEqX_eq_eqSusceptiblePairs, localEqXStar_def]
        · rw [← localEqY_eq_eqActivePairs, localEqYStar_def]
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl, rfl⟩)
    · refine ⟨(eqInfected_one γ μ).symm, (eqActivePairs_one β γ μ 0).symm,
        (eqSusceptiblePairs_one β γ μ 0).symm, ?_⟩
      ring
    · have hβ_lead : localLeadPosThreshold γ μ < β := by
        rename_i hβ_gt
        exact lt_trans (localLeadPosThreshold_lt_localThreshold hγ hμ) hβ_gt
      refine ⟨rfl, localEqY_eq_eqActivePairs β γ μ _, localEqX_eq_eqSusceptiblePairs β γ μ _, ?_⟩
      rw [hG0_iff.mpr (localEqS_isRoot hγ hμ hβ_lead)]
      ring

/-! ### High-Transmission Asymptotics (`β → +∞`) -/

/-- In the global model `p = 1`, `I₁*(β) → μ / (γ + μ)` as `β → +∞`. -/
theorem tendsto_globalEqI_atTop {γ μ : ℝ} :
    Filter.Tendsto (fun β ↦ globalEqI β γ μ) Filter.atTop (nhds (μ / (γ + μ))) := by
  have hlim : Filter.Tendsto (fun β : ℝ ↦ μ / (γ + μ) - μ * β⁻¹) Filter.atTop
      (nhds (μ / (γ + μ) - μ * 0)) :=
    (tendsto_const_nhds (x := μ / (γ + μ))).sub
      ((tendsto_const_nhds (x := μ)).mul tendsto_inv_atTop_zero)
  simp only [mul_zero, sub_zero] at hlim
  refine hlim.congr fun β ↦ ?_
  simp only [globalEqI_def, div_eq_mul_inv]

private lemma tendsto_localConstC0_atTop {γ μ : ℝ} (hγμ : γ + μ ≠ 0) :
    Filter.Tendsto (fun β ↦ localConstC0 β γ μ) Filter.atTop
      (nhds ((3 * μ - γ) / (γ + μ))) := by
  have hlim : Filter.Tendsto (fun β : ℝ ↦ 4 * μ / (γ + μ) - (4 * γ + 5 * μ) * β⁻¹ - 1)
      Filter.atTop (nhds (4 * μ / (γ + μ) - (4 * γ + 5 * μ) * 0 - 1)) :=
    ((tendsto_const_nhds (x := 4 * μ / (γ + μ))).sub
      ((tendsto_const_nhds (x := 4 * γ + 5 * μ)).mul tendsto_inv_atTop_zero)).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hval : 4 * μ / (γ + μ) - (4 * γ + 5 * μ) * 0 - 1 = (3 * μ - γ) / (γ + μ) := by
    field_simp [hγμ]
    ring
  rw [hval] at hlim
  refine hlim.congr fun β ↦ ?_
  simp only [localConstC0_def, div_eq_mul_inv]

private lemma tendsto_mul_inv_atTop (c : ℝ) :
    Filter.Tendsto (fun β : ℝ ↦ c / β) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun β : ℝ ↦ c * β⁻¹) Filter.atTop (nhds (c * 0)) :=
    (tendsto_const_nhds (x := c)).mul tendsto_inv_atTop_zero
  rw [mul_zero] at hlim
  refine hlim.congr fun β ↦ ?_
  simp only [div_eq_mul_inv]

/-- High-transmission limit of `S₀*(β)` as `β → +∞` when `γ > 3 μ`:
`S₀*(β) → 3 (γ - 3 μ) / (11 γ + 15 μ)`. -/
theorem tendsto_localEqS_atTop_of_gt {γ μ : ℝ}
    (hμ : 0 < μ) (hgt : 3 * μ < γ) :
    Filter.Tendsto (fun β ↦ localEqS β γ μ) Filter.atTop
      (nhds (3 * (γ - 3 * μ) / (11 * γ + 15 * μ))) := by
  have hγμ : γ + μ ≠ 0 := by linarith
  have h11 : 11 * γ + 15 * μ ≠ 0 := by linarith
  have hC0 := tendsto_localConstC0_atTop hγμ
  have hinv := tendsto_mul_inv_atTop μ
  have hinv4 := tendsto_mul_inv_atTop (4 * μ)
  have ha : Filter.Tendsto (fun β ↦ 2 * (12 + localConstC0 β γ μ)) Filter.atTop
      (nhds (2 * (12 + (3 * μ - γ) / (γ + μ)))) :=
    (tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := (12 : ℝ))).add hC0)
  have ha_ne : 2 * (12 + (3 * μ - γ) / (γ + μ)) ≠ 0 := by
    have hrew : 2 * (12 + (3 * μ - γ) / (γ + μ)) = 2 * (11 * γ + 15 * μ) / (γ + μ) := by
      field_simp [hγμ]; ring
    rw [hrew]
    exact div_ne_zero (mul_ne_zero two_ne_zero h11) hγμ
  have hdiff : Filter.Tendsto (fun β ↦ μ / β - localConstC0 β γ μ) Filter.atTop
      (nhds (0 - (3 * μ - γ) / (γ + μ))) := hinv.sub hC0
  have hdisc : Filter.Tendsto
      (fun β ↦ (localConstC0 β γ μ - μ / β) ^ 2 + 4 * μ / β * (12 + localConstC0 β γ μ))
      Filter.atTop
      (nhds (((3 * μ - γ) / (γ + μ) - 0) ^ 2 + 0 * (12 + (3 * μ - γ) / (γ + μ)))) :=
    ((hC0.sub hinv).pow 2).add (hinv4.mul ((tendsto_const_nhds (x := (12 : ℝ))).add hC0))
  have hsqrt : Filter.Tendsto
      (fun β ↦ √((localConstC0 β γ μ - μ / β) ^ 2 + 4 * μ / β * (12 + localConstC0 β γ μ)))
      Filter.atTop
      (nhds (√(((3 * μ - γ) / (γ + μ) - 0) ^ 2 + 0 * (12 + (3 * μ - γ) / (γ + μ))))) :=
    hdisc.sqrt
  have hsqrt_val :
      √(((3 * μ - γ) / (γ + μ) - 0) ^ 2 + 0 * (12 + (3 * μ - γ) / (γ + μ))) =
        (γ - 3 * μ) / (γ + μ) := by
    have harg : ((3 * μ - γ) / (γ + μ) - 0) ^ 2 + 0 * (12 + (3 * μ - γ) / (γ + μ)) =
        ((γ - 3 * μ) / (γ + μ)) ^ 2 := by ring
    rw [harg]
    exact Real.sqrt_sq (div_nonneg (by linarith) (by linarith))
  rw [hsqrt_val] at hsqrt
  have htot := ((tendsto_const_nhds (x := (3 : ℝ))).div ha ha_ne).mul (hdiff.add hsqrt)
  have hlim_eq : 3 / (2 * (12 + (3 * μ - γ) / (γ + μ))) *
      (0 - (3 * μ - γ) / (γ + μ) + (γ - 3 * μ) / (γ + μ)) =
      3 * (γ - 3 * μ) / (11 * γ + 15 * μ) := by
    have hrew : 12 + (3 * μ - γ) / (γ + μ) = (11 * γ + 15 * μ) / (γ + μ) := by
      field_simp [hγμ]; ring
    rw [hrew]
    field_simp [hγμ, h11]
    ring
  rw [hlim_eq] at htot
  refine htot.congr fun β ↦ ?_
  simp only [localEqS_def, Pi.div_apply]

/-- High-transmission limit of `S₀*(β)` as `β → +∞` when `γ ≤ 3 μ`:
`S₀*(β) → 0`. -/
theorem tendsto_localEqS_atTop_of_le {γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hle : γ ≤ 3 * μ) :
    Filter.Tendsto (fun β ↦ localEqS β γ μ) Filter.atTop (nhds 0) := by
  have hγμ : γ + μ ≠ 0 := by linarith
  have h11 : 11 * γ + 15 * μ ≠ 0 := by linarith
  have hC0 := tendsto_localConstC0_atTop hγμ
  have hinv := tendsto_mul_inv_atTop μ
  have hinv4 := tendsto_mul_inv_atTop (4 * μ)
  have ha : Filter.Tendsto (fun β ↦ 2 * (12 + localConstC0 β γ μ)) Filter.atTop
      (nhds (2 * (12 + (3 * μ - γ) / (γ + μ)))) :=
    (tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := (12 : ℝ))).add hC0)
  have ha_ne : 2 * (12 + (3 * μ - γ) / (γ + μ)) ≠ 0 := by
    have hrew : 2 * (12 + (3 * μ - γ) / (γ + μ)) = 2 * (11 * γ + 15 * μ) / (γ + μ) := by
      field_simp [hγμ]; ring
    rw [hrew]
    exact div_ne_zero (mul_ne_zero two_ne_zero h11) hγμ
  have hdiff : Filter.Tendsto (fun β ↦ μ / β - localConstC0 β γ μ) Filter.atTop
      (nhds (0 - (3 * μ - γ) / (γ + μ))) := hinv.sub hC0
  have hdisc : Filter.Tendsto
      (fun β ↦ (localConstC0 β γ μ - μ / β) ^ 2 + 4 * μ / β * (12 + localConstC0 β γ μ))
      Filter.atTop
      (nhds (((3 * μ - γ) / (γ + μ) - 0) ^ 2 + 0 * (12 + (3 * μ - γ) / (γ + μ)))) :=
    ((hC0.sub hinv).pow 2).add (hinv4.mul ((tendsto_const_nhds (x := (12 : ℝ))).add hC0))
  have hsqrt : Filter.Tendsto
      (fun β ↦ √((localConstC0 β γ μ - μ / β) ^ 2 + 4 * μ / β * (12 + localConstC0 β γ μ)))
      Filter.atTop
      (nhds (√(((3 * μ - γ) / (γ + μ) - 0) ^ 2 + 0 * (12 + (3 * μ - γ) / (γ + μ))))) :=
    hdisc.sqrt
  have hsqrt_val :
      √(((3 * μ - γ) / (γ + μ) - 0) ^ 2 + 0 * (12 + (3 * μ - γ) / (γ + μ))) =
        (3 * μ - γ) / (γ + μ) := by
    have harg : ((3 * μ - γ) / (γ + μ) - 0) ^ 2 + 0 * (12 + (3 * μ - γ) / (γ + μ)) =
        ((3 * μ - γ) / (γ + μ)) ^ 2 := by ring
    rw [harg]
    exact Real.sqrt_sq (div_nonneg (by linarith) (by linarith))
  rw [hsqrt_val] at hsqrt
  have htot := ((tendsto_const_nhds (x := (3 : ℝ))).div ha ha_ne).mul (hdiff.add hsqrt)
  have hlim_eq : 3 / (2 * (12 + (3 * μ - γ) / (γ + μ))) *
      (0 - (3 * μ - γ) / (γ + μ) + (3 * μ - γ) / (γ + μ)) = 0 := by
    ring
  rw [hlim_eq] at htot
  refine htot.congr fun β ↦ ?_
  simp only [localEqS_def, Pi.div_apply]

/-- High-transmission limit of `I₀*(β)` as `β → +∞` when `γ > 3 μ`:
`I₀*(β) → 8 μ (γ + 3 μ) / ((γ + μ)(11 γ + 15 μ))`. -/
theorem tendsto_localEqI_atTop_of_gt {γ μ : ℝ}
    (hμ : 0 < μ) (hgt : 3 * μ < γ) :
    Filter.Tendsto (fun β ↦ localEqI β γ μ) Filter.atTop
      (nhds (8 * μ * (γ + 3 * μ) / ((γ + μ) * (11 * γ + 15 * μ)))) := by
  have hγ : 0 < γ := by linarith
  have hγμ : γ + μ ≠ 0 := by linarith
  have h11 : 11 * γ + 15 * μ ≠ 0 := by linarith
  have hS := tendsto_localEqS_atTop_of_gt hμ hgt
  have htot := (tendsto_const_nhds (x := μ / (γ + μ))).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hS)
  have hlim_eq : μ / (γ + μ) * (1 - 3 * (γ - 3 * μ) / (11 * γ + 15 * μ)) =
      8 * μ * (γ + 3 * μ) / ((γ + μ) * (11 * γ + 15 * μ)) := by
    field_simp [hγμ, h11]
    ring
  rw [hlim_eq] at htot
  refine htot.congr fun β ↦ ?_
  simp only [localEqI_def, eqInfected_def]

/-- High-transmission limit of `I₀*(β)` as `β → +∞` when `γ ≤ 3 μ`:
`I₀*(β) → μ / (γ + μ)`. -/
theorem tendsto_localEqI_atTop_of_le {γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hle : γ ≤ 3 * μ) :
    Filter.Tendsto (fun β ↦ localEqI β γ μ) Filter.atTop (nhds (μ / (γ + μ))) := by
  have hS := tendsto_localEqS_atTop_of_le hγ hμ hle
  have htot := (tendsto_const_nhds (x := μ / (γ + μ))).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hS)
  have hlim_eq : μ / (γ + μ) * (1 - 0) = μ / (γ + μ) := by ring
  rw [hlim_eq] at htot
  refine htot.congr fun β ↦ ?_
  simp only [localEqI_def, eqInfected_def]

/-! ### Disease-Free Jacobian and Linear Stability in the Local Model (`p = 0`) -/

/-- Disease-free Jacobian `J₀⁰ = J_{p=0}(1, 0, 2, 0)` in the local model. -/
noncomputable def localDiseaseFreeJacobian (β γ μ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  jacobianMatrix β γ μ 0 ![1, 0, 2, 0]

/-- Explicit matrix entries of `localDiseaseFreeJacobian`. -/
theorem localDiseaseFreeJacobian_def (β γ μ : ℝ) :
    localDiseaseFreeJacobian β γ μ =
      ![![-μ, 0, 0, -β / 4],
        ![0, -(γ + μ), 0, β / 4],
        ![4 * μ, 0, -2 * μ, -3 * β / 4],
        ![0, 4 * μ, 0, -(γ + 2 * μ) + β / 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [localDiseaseFreeJacobian, jacobianMatrix_0_0, jacobianMatrix_0_1,
      jacobianMatrix_0_2, jacobianMatrix_0_3, jacobianMatrix_1_0, jacobianMatrix_1_1,
      jacobianMatrix_1_2, jacobianMatrix_1_3, jacobianMatrix_2_0, jacobianMatrix_2_1,
      jacobianMatrix_2_2, jacobianMatrix_2_3, jacobianMatrix_3_0, jacobianMatrix_3_1,
      jacobianMatrix_3_2, jacobianMatrix_3_3] <;>
    ring

/-- Third eigenvalue `λ₃ = β / 4 - γ - 3 μ / 2 + (1 / 4) √(β² + 12 β μ + 4 μ²)`
of `localDiseaseFreeJacobian`. -/
noncomputable def localDiseaseFreeEig3 (β γ μ : ℝ) : ℝ :=
  β / 4 - γ - 3 * μ / 2 + 1 / 4 * √(β ^ 2 + 12 * β * μ + 4 * μ ^ 2)

/-- Unfolding lemma for `localDiseaseFreeEig3`. -/
theorem localDiseaseFreeEig3_def (β γ μ : ℝ) :
    localDiseaseFreeEig3 β γ μ =
      β / 4 - γ - 3 * μ / 2 + 1 / 4 * √(β ^ 2 + 12 * β * μ + 4 * μ ^ 2) := by
  unfold localDiseaseFreeEig3; rfl

/-- Fourth eigenvalue `λ₄ = β / 4 - γ - 3 μ / 2 - (1 / 4) √(β² + 12 β μ + 4 μ²)`
of `localDiseaseFreeJacobian`. -/
noncomputable def localDiseaseFreeEig4 (β γ μ : ℝ) : ℝ :=
  β / 4 - γ - 3 * μ / 2 - 1 / 4 * √(β ^ 2 + 12 * β * μ + 4 * μ ^ 2)

/-- Unfolding lemma for `localDiseaseFreeEig4`. -/
theorem localDiseaseFreeEig4_def (β γ μ : ℝ) :
    localDiseaseFreeEig4 β γ μ =
      β / 4 - γ - 3 * μ / 2 - 1 / 4 * √(β ^ 2 + 12 * β * μ + 4 * μ ^ 2) := by
  unfold localDiseaseFreeEig4; rfl

/-- Exact complex spectrum `{-μ, -2 μ, λ₃, λ₄}` of `localDiseaseFreeJacobian`. -/
theorem spectrum_localDiseaseFreeJacobian {β γ μ : ℝ} (hβ : 0 ≤ β) (hμ : 0 ≤ μ) :
    spectrum ℂ ((localDiseaseFreeJacobian β γ μ).map Complex.ofReal) =
      {((-μ : ℝ) : ℂ), ((-2 * μ : ℝ) : ℂ),
        (localDiseaseFreeEig3 β γ μ : ℂ), (localDiseaseFreeEig4 β γ μ : ℂ)} := by
  have hD : 0 ≤ β ^ 2 + 12 * β * μ + 4 * μ ^ 2 := by positivity
  set r := √(β ^ 2 + 12 * β * μ + 4 * μ ^ 2)
  have hr2 : r ^ 2 = β ^ 2 + 12 * β * μ + 4 * μ ^ 2 := Real.sq_sqrt hD
  ext w
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  set M : Matrix (Fin 4) (Fin 4) ℂ :=
    algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) w -
      (localDiseaseFreeJacobian β γ μ).map Complex.ofReal
  have hdet : M.det =
      (w - ((-μ : ℝ) : ℂ)) * (w - ((-2 * μ : ℝ) : ℂ)) *
        ((w - (localDiseaseFreeEig3 β γ μ : ℂ)) * (w - (localDiseaseFreeEig4 β γ μ : ℂ))) := by
    have hM (i j : Fin 4) :
        M i j = (if i = j then w else 0) - ((localDiseaseFreeJacobian β γ μ i j : ℝ) : ℂ) := by
      simp [M, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
    have h00 : M 0 0 = w + (μ : ℂ) := by
      rw [hM, localDiseaseFreeJacobian_def]; norm_num
    have h01 : M 0 1 = 0 := by
      rw [hM, localDiseaseFreeJacobian_def]; norm_num
    have h02 : M 0 2 = 0 := by
      rw [hM, localDiseaseFreeJacobian_def]; norm_num
    have h03 : M 0 3 = (β : ℂ) / 4 := by
      rw [hM, localDiseaseFreeJacobian_def]; norm_num; ring
    have h10 : M 1 0 = 0 := by
      rw [hM, localDiseaseFreeJacobian_def]; norm_num
    have h11 : M 1 1 = w + (γ : ℂ) + (μ : ℂ) := by
      rw [hM, localDiseaseFreeJacobian_def]; norm_num; ring
    have h12 : M 1 2 = 0 := by
      rw [hM, localDiseaseFreeJacobian_def]; norm_num
    have h13 : M 1 3 = -(β : ℂ) / 4 := by
      rw [hM, localDiseaseFreeJacobian_def]; norm_num; ring
    have h20 : M 2 0 = -4 * (μ : ℂ) := by
      rw [hM, localDiseaseFreeJacobian_def]; norm_num
    have h21 : M 2 1 = 0 := by
      rw [hM, localDiseaseFreeJacobian_def]; norm_num
    have h22 : M 2 2 = w + 2 * (μ : ℂ) := by
      rw [hM, localDiseaseFreeJacobian_def]; norm_num
    have h23 : M 2 3 = 3 * (β : ℂ) / 4 := by
      rw [hM, localDiseaseFreeJacobian_def]; norm_num; ring
    have h30 : M 3 0 = 0 := by
      rw [hM, localDiseaseFreeJacobian_def]; norm_num
    have h31 : M 3 1 = -4 * (μ : ℂ) := by
      rw [hM, localDiseaseFreeJacobian_def]; norm_num
    have h32 : M 3 2 = 0 := by
      rw [hM, localDiseaseFreeJacobian_def]; norm_num
    have h33 : M 3 3 = w + (γ : ℂ) + 2 * (μ : ℂ) - (β : ℂ) / 2 := by
      rw [hM, localDiseaseFreeJacobian_def]; norm_num; ring
    have hquad : (w - (localDiseaseFreeEig3 β γ μ : ℂ)) * (w - (localDiseaseFreeEig4 β γ μ : ℂ)) =
        (w + (γ : ℂ) + (μ : ℂ)) * (w + (γ : ℂ) + 2 * (μ : ℂ) - (β : ℂ) / 2) -
          (β : ℂ) * (μ : ℂ) := by
      simp only [localDiseaseFreeEig3_def, localDiseaseFreeEig4_def]
      change (w - ((β / 4 - γ - 3 * μ / 2 + 1 / 4 * r : ℝ) : ℂ)) *
        (w - ((β / 4 - γ - 3 * μ / 2 - 1 / 4 * r : ℝ) : ℂ)) = _
      have hr2C : (r : ℂ) ^ 2 = (β : ℂ) ^ 2 + 12 * (β : ℂ) * (μ : ℂ) + 4 * (μ : ℂ) ^ 2 := by
        exact_mod_cast hr2
      push_cast
      linear_combination -(1 / 16 : ℂ) * hr2C
    rw [Matrix.det_fin_four, h00, h01, h02, h03, h10, h11, h12, h13,
      h20, h21, h22, h23, h30, h31, h32, h33, hquad]
    push_cast
    ring
  rw [hdet]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mul_eq_zero, sub_eq_zero]
  tauto

/-- The dominant eigenvalue `λ₃` is strictly positive if and only if `β > \tilde{\beta}_0`. -/
theorem localDiseaseFreeEig3_pos_iff {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    0 < localDiseaseFreeEig3 β γ μ ↔ localThreshold γ μ < β := by
  have hD_pos : 0 < β ^ 2 + 12 * β * μ + 4 * μ ^ 2 := by positivity
  have hγ3μ : 0 < γ + 3 * μ := by linarith
  simp only [localDiseaseFreeEig3_def, localThreshold_def]
  rw [div_lt_iff₀ hγ3μ]
  set r := √(β ^ 2 + 12 * β * μ + 4 * μ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hD_pos
  have hr2 : r ^ 2 = β ^ 2 + 12 * β * μ + 4 * μ ^ 2 := Real.sq_sqrt hD_pos.le
  constructor
  · intro h
    by_cases hsign : 4 * γ + 6 * μ - β ≤ 0
    · nlinarith
    · push Not at hsign
      have hlt : 4 * γ + 6 * μ - β < r := by linarith
      have hsq : (4 * γ + 6 * μ - β) ^ 2 < r ^ 2 := sq_lt_sq' (by linarith) hlt
      rw [hr2] at hsq
      nlinarith
  · intro h
    by_cases hsign : 4 * γ + 6 * μ - β ≤ 0
    · linarith
    · push Not at hsign
      have hsq : (4 * γ + 6 * μ - β) ^ 2 < β ^ 2 + 12 * β * μ + 4 * μ ^ 2 := by nlinarith
      have hlt : 4 * γ + 6 * μ - β < r := by
        rw [← Real.sqrt_sq hsign.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      linarith

/-- The fourth eigenvalue `λ₄` is always strictly negative for `β, γ, μ > 0`. -/
theorem localDiseaseFreeEig4_neg {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    localDiseaseFreeEig4 β γ μ < 0 := by
  simp only [localDiseaseFreeEig4_def]
  have hlt : β < √(β ^ 2 + 12 * β * μ + 4 * μ ^ 2) := by
    calc β = √(β ^ 2) := (Real.sqrt_sq hβ.le).symm
      _ < √(β ^ 2 + 12 * β * μ + 4 * μ ^ 2) :=
          Real.sqrt_lt_sqrt (sq_nonneg β) (by nlinarith)
  linarith

/-- For `β, γ, μ > 0`, the disease-free equilibrium `(1, 0, 2, 0)` of the local model `p = 0`
is linearly asymptotically stable if and only if `β < \tilde{\beta}_0`. -/
theorem localDiseaseFree_linearlyStable_iff {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    (∀ w ∈ spectrum ℂ ((localDiseaseFreeJacobian β γ μ).map Complex.ofReal), w.re < 0) ↔
      β < localThreshold γ μ := by
  rw [spectrum_localDiseaseFreeJacobian hβ.le hμ.le]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Complex.ofReal_re]
  have h1 : -μ < 0 := by linarith
  have h2 : -2 * μ < 0 := by linarith
  have h4 : localDiseaseFreeEig4 β γ μ < 0 := localDiseaseFreeEig4_neg hβ hγ hμ
  simp only [h1, h2, h4, true_and, and_true]
  constructor
  · intro h3
    by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with hgt | rfl
    · exact absurd h3 (not_lt.mpr ((localDiseaseFreeEig3_pos_iff hβ hγ hμ).mpr hgt).le)
    · have h0 : localDiseaseFreeEig3 (localThreshold γ μ) γ μ = 0 := by
        have hγ3μ : 0 < γ + 3 * μ := by linarith
        have harg : (localThreshold γ μ) ^ 2 + 12 * (localThreshold γ μ) * μ + 4 * μ ^ 2 =
            ((2 * γ ^ 2 + 12 * γ * μ + 14 * μ ^ 2) / (γ + 3 * μ)) ^ 2 := by
          simp only [localThreshold_def]
          field_simp [hγ3μ.ne']
          ring
        simp only [localDiseaseFreeEig3_def, harg]
        rw [Real.sqrt_sq (by positivity)]
        simp only [localThreshold_def]
        field_simp [hγ3μ.ne']
        ring
      linarith
  · intro hlt
    by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with hpos | heq0
    · exact absurd ((localDiseaseFreeEig3_pos_iff hβ hγ hμ).mp hpos) (not_lt.mpr hlt.le)
    · have h0 : localDiseaseFreeEig3 β γ μ = 0 := heq0.symm
      have hD_pos : 0 < β ^ 2 + 12 * β * μ + 4 * μ ^ 2 := by positivity
      have hγ3μ : 0 < γ + 3 * μ := by linarith
      set r := √(β ^ 2 + 12 * β * μ + 4 * μ ^ 2)
      have hr2 : r ^ 2 = β ^ 2 + 12 * β * μ + 4 * μ ^ 2 := Real.sq_sqrt hD_pos.le
      simp only [localDiseaseFreeEig3_def] at h0
      have hr_eq : r = 4 * γ + 6 * μ - β := by linarith
      have hsq : (4 * γ + 6 * μ - β) ^ 2 = β ^ 2 + 12 * β * μ + 4 * μ ^ 2 := by
        rw [← hr_eq, hr2]
      have hβeq : β = localThreshold γ μ := by
        simp only [localThreshold_def]
        rw [eq_div_iff hγ3μ.ne']
        nlinarith
      linarith

end Papers.arxiv_2202_00322
