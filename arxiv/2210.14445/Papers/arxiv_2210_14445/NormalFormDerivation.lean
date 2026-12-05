module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammed Olawale Fatoyinbo, David J. W.
   Simpson, "A synopsis of the non-invertible, two-dimensional, border-collision normal form
   with applications to power converters", arXiv:2210.14445 (v1),
   https://arxiv.org/abs/2210.14445, DOI: https://doi.org/10.1142/S0218127423300197. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14445.Defs
public import PaperLib.Analysis.Bifurcation.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Derivation, Symmetries, and Benchmark Dynamics of the Border-Collision Normal Form

This module formalizes Section 2 (`\S 2`) of `arXiv:2210.14445v1` under standard Lean axioms:

1. Piecewise-linear leading-order map `generalLinearizedMap` (`\eqref{eq:fGeneral}`), continuity
   across `u = 0`, and quadratic-remainder predicate `IsGeneralBCBMap`.
2. Transversality coefficient `transversalityCoeff` (`\eqref{eq:xi}`), fixed-point branches
   `leftPieceFixedPt` (`\eqref{eq:xLyL}`) and `rightPieceFixedPt` (`\eqref{eq:xRyR}`), and
   admissibility conditions `u^L ≤ 0` and `u^R ≥ 0`.
3. Trace-determinant invariants (`\eqref{eq:tauLdeltaL}`, `\eqref{eq:tauRdeltaR}`) and normalizing
   affine conjugacy `normalizingCoordChangeEquiv` (`\eqref{eq:coordinateChange}`).
4. Scaling conjugacy (`μ < 0` to `μ = -1`, `μ > 0` to `μ = 1`), `Bifurcation.IsBifurcationPoint`
   at `μ = 0`, sign-reversal involution `(x, y, μ) ↦ (-x, -y, -μ)` reducing `δ_L δ_R < 0` to
   `Q_4`, and upper half-plane invariance (`\S 2.2`).
5. Benchmark transition (`\eqref{eq:paramEx1}`, `\S 2.3`): stable `LRR`-cycle for `μ = -1`,
   stable `LRRR`-cycle for `μ = 1`, and linear contraction to `(0, 0)` as `μ → 0`.

## Source correspondence

- `NoninvertibleBCNF1.tex`: Section 2, `\eqref{eq:fGeneral}`–`\eqref{eq:paramEx1}` (lines 176–373).
-/

noncomputable section

public section

namespace Papers.arxiv_2210_14445

open Filter Topology Asymptotics

/-! ### 1. General Piecewise-Linearized Map (`\eqref{eq:fGeneral}`) -/

/-- Leading-order coefficients `(a^L_{11}, a^L_{21}, a^R_{11}, a^R_{21}, a_{12}, a_{22}, b_1, b_2)`
of a continuous piecewise-`C^2` map at a border-collision bifurcation (`\eqref{eq:fGeneral}`). -/
@[ext]
structure GeneralBCBLinearPart where
  /-- Left `(1, 1)` Jacobian entry `a^L_{11}`. -/
  aL11 : ℝ
  /-- Left `(2, 1)` Jacobian entry `a^L_{21}`. -/
  aL21 : ℝ
  /-- Right `(1, 1)` Jacobian entry `a^R_{11}`. -/
  aR11 : ℝ
  /-- Right `(2, 1)` Jacobian entry `a^R_{21}`. -/
  aR21 : ℝ
  /-- Shared `(1, 2)` Jacobian entry `a_{12}`. -/
  a12 : ℝ
  /-- Shared `(2, 2)` Jacobian entry `a_{22}`. -/
  a22 : ℝ
  /-- Parameter perturbation sensitivity `b_1`. -/
  b1 : ℝ
  /-- Parameter perturbation sensitivity `b_2`. -/
  b2 : ℝ

/-- Left affine piece (`u ≤ 0`) of the leading-order map in `\eqref{eq:fGeneral}`. -/
def generalLinearizedLeftPiece (p : GeneralBCBLinearPart) (η : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (p.aL11 * z.1 + p.a12 * z.2 + p.b1 * η, p.aL21 * z.1 + p.a22 * z.2 + p.b2 * η)

lemma generalLinearizedLeftPiece_def (p : GeneralBCBLinearPart) (η : ℝ) (z : ℝ × ℝ) :
    generalLinearizedLeftPiece p η z =
      (p.aL11 * z.1 + p.a12 * z.2 + p.b1 * η, p.aL21 * z.1 + p.a22 * z.2 + p.b2 * η) := by
  delta generalLinearizedLeftPiece; rfl

/-- Right affine piece (`u ≥ 0`) of the leading-order map in `\eqref{eq:fGeneral}`. -/
def generalLinearizedRightPiece (p : GeneralBCBLinearPart) (η : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (p.aR11 * z.1 + p.a12 * z.2 + p.b1 * η, p.aR21 * z.1 + p.a22 * z.2 + p.b2 * η)

lemma generalLinearizedRightPiece_def (p : GeneralBCBLinearPart) (η : ℝ) (z : ℝ × ℝ) :
    generalLinearizedRightPiece p η z =
      (p.aR11 * z.1 + p.a12 * z.2 + p.b1 * η, p.aR21 * z.1 + p.a22 * z.2 + p.b2 * η) := by
  delta generalLinearizedRightPiece; rfl

/-- Piecewise-linear leading-order truncation of `\eqref{eq:fGeneral}` switched on `u = 0`. -/
def generalLinearizedMap (p : GeneralBCBLinearPart) (η : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if z.1 ≤ 0 then generalLinearizedLeftPiece p η z else generalLinearizedRightPiece p η z

lemma generalLinearizedMap_def (p : GeneralBCBLinearPart) (η : ℝ) :
    generalLinearizedMap p η = fun z ↦
      if z.1 ≤ 0 then generalLinearizedLeftPiece p η z else generalLinearizedRightPiece p η z := by
  delta generalLinearizedMap; rfl

@[simp]
lemma generalLinearizedMap_of_nonpos (p : GeneralBCBLinearPart) (η : ℝ) {u v : ℝ} (hu : u ≤ 0) :
    generalLinearizedMap p η (u, v) =
      (p.aL11 * u + p.a12 * v + p.b1 * η, p.aL21 * u + p.a22 * v + p.b2 * η) := by
  simp [generalLinearizedMap_def, generalLinearizedLeftPiece_def, hu]

@[simp]
lemma generalLinearizedMap_of_pos (p : GeneralBCBLinearPart) (η : ℝ) {u v : ℝ} (hu : 0 < u) :
    generalLinearizedMap p η (u, v) =
      (p.aR11 * u + p.a12 * v + p.b1 * η, p.aR21 * u + p.a22 * v + p.b2 * η) := by
  simp [generalLinearizedMap_def, generalLinearizedRightPiece_def, not_le.mpr hu]

lemma generalLinearizedMap_of_nonneg (p : GeneralBCBLinearPart) (η : ℝ) {u v : ℝ} (hu : 0 ≤ u) :
    generalLinearizedMap p η (u, v) =
      (p.aR11 * u + p.a12 * v + p.b1 * η, p.aR21 * u + p.a22 * v + p.b2 * η) := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · exact generalLinearizedMap_of_pos p η hpos

/-- Continuity of `generalLinearizedMap` across the switching manifold `u = 0` and on `ℝ × ℝ`. -/
theorem continuous_generalLinearizedMap (p : GeneralBCBLinearPart) (η : ℝ) :
    Continuous (generalLinearizedMap p η) := by
  rw [generalLinearizedMap_def]
  have hL : Continuous (generalLinearizedLeftPiece p η) := by
    rw [funext (generalLinearizedLeftPiece_def p η)]; fun_prop
  have hR : Continuous (generalLinearizedRightPiece p η) := by
    rw [funext (generalLinearizedRightPiece_def p η)]; fun_prop
  refine Continuous.if_le hL hR continuous_fst continuous_const ?_
  intro z hz
  simp [generalLinearizedLeftPiece_def, generalLinearizedRightPiece_def, hz]

/-- Asymptotic form `\eqref{eq:fGeneral}`: `f η z` agrees with `generalLinearizedMap p η z` up to
`O(‖(η, z)‖^2)` near `(0, (0, 0))`. -/
def IsGeneralBCBMap (p : GeneralBCBLinearPart) (f : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) : Prop :=
  (fun q : ℝ × (ℝ × ℝ) ↦ f q.1 q.2 - generalLinearizedMap p q.1 q.2) =O[𝓝 (0, (0, 0))]
    fun q : ℝ × (ℝ × ℝ) ↦ ‖q‖ ^ 2

lemma isGeneralBCBMap_def (p : GeneralBCBLinearPart) (f : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) :
    IsGeneralBCBMap p f =
      ((fun q : ℝ × (ℝ × ℝ) ↦ f q.1 q.2 - generalLinearizedMap p q.1 q.2) =O[𝓝 (0, (0, 0))]
        fun q : ℝ × (ℝ × ℝ) ↦ ‖q‖ ^ 2) := by
  delta IsGeneralBCBMap; rfl

lemma isGeneralBCBMap_iff (p : GeneralBCBLinearPart) (f : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) :
    IsGeneralBCBMap p f ↔
      (fun q : ℝ × (ℝ × ℝ) ↦ f q.1 q.2 - generalLinearizedMap p q.1 q.2) =O[𝓝 (0, (0, 0))]
        fun q : ℝ × (ℝ × ℝ) ↦ ‖q‖ ^ 2 := by
  rw [isGeneralBCBMap_def]

/-- The piecewise-linear truncation `generalLinearizedMap p` satisfies `IsGeneralBCBMap p`. -/
theorem isGeneralBCBMap_generalLinearizedMap (p : GeneralBCBLinearPart) :
    IsGeneralBCBMap p (generalLinearizedMap p) := by
  rw [isGeneralBCBMap_iff]
  simp only [sub_self]
  exact Asymptotics.isBigO_zero _ _

/-- Adding a quadratic perturbation `(α u^2 + β v^2 + γ η^2, δ u η + ε v^2)` to
`generalLinearizedMap p` yields a map satisfying `IsGeneralBCBMap p`. -/
theorem isGeneralBCBMap_add_quadratic (p : GeneralBCBLinearPart) (α β γ δ ε : ℝ) :
    IsGeneralBCBMap p fun η z ↦
      generalLinearizedMap p η z +
        (α * z.1 ^ 2 + β * z.2 ^ 2 + γ * η ^ 2, δ * z.1 * η + ε * z.2 ^ 2) := by
  rw [isGeneralBCBMap_iff]
  refine Asymptotics.IsBigO.of_bound
      (|α| + |β| + |γ| + |δ| + |ε|) (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [add_sub_cancel_left, Real.norm_eq_abs, abs_pow, sq_abs]
  have hη : |q.1| ≤ ‖q‖ := by simpa [Real.norm_eq_abs] using norm_fst_le q
  have hu : |q.2.1| ≤ ‖q‖ := by
    have hu2 : |q.2.1| ≤ ‖q.2‖ := by simpa [Real.norm_eq_abs] using norm_fst_le q.2
    exact hu2.trans (norm_snd_le q)
  have hv : |q.2.2| ≤ ‖q‖ := by
    have hv2 : |q.2.2| ≤ ‖q.2‖ := by simpa [Real.norm_eq_abs] using norm_snd_le q.2
    exact hv2.trans (norm_snd_le q)
  have h1 : |α * q.2.1 ^ 2 + β * q.2.2 ^ 2 + γ * q.1 ^ 2| ≤
      (|α| + |β| + |γ| + |δ| + |ε|) * ‖q‖ ^ 2 := by
    have hα : |α| * |q.2.1| ^ 2 ≤ |α| * ‖q‖ ^ 2 := by gcongr
    have hβ : |β| * |q.2.2| ^ 2 ≤ |β| * ‖q‖ ^ 2 := by gcongr
    have hγ : |γ| * |q.1| ^ 2 ≤ |γ| * ‖q‖ ^ 2 := by gcongr
    have htri : |α * q.2.1 ^ 2 + β * q.2.2 ^ 2 + γ * q.1 ^ 2| ≤
        |α| * |q.2.1| ^ 2 + |β| * |q.2.2| ^ 2 + |γ| * |q.1| ^ 2 := by
      calc |α * q.2.1 ^ 2 + β * q.2.2 ^ 2 + γ * q.1 ^ 2|
          ≤ |α * q.2.1 ^ 2 + β * q.2.2 ^ 2| + |γ * q.1 ^ 2| := abs_add_le _ _
        _ ≤ |α * q.2.1 ^ 2| + |β * q.2.2 ^ 2| + |γ * q.1 ^ 2| := by gcongr; exact abs_add_le _ _
        _ = |α| * |q.2.1| ^ 2 + |β| * |q.2.2| ^ 2 + |γ| * |q.1| ^ 2 := by simp [abs_mul, abs_pow]
    have hpos : 0 ≤ (|δ| + |ε|) * ‖q‖ ^ 2 := by positivity
    nlinarith
  have h2 : |δ * q.2.1 * q.1 + ε * q.2.2 ^ 2| ≤
      (|α| + |β| + |γ| + |δ| + |ε|) * ‖q‖ ^ 2 := by
    have hδ : |δ| * (|q.2.1| * |q.1|) ≤ |δ| * (‖q‖ * ‖q‖) := by gcongr
    have hε : |ε| * |q.2.2| ^ 2 ≤ |ε| * ‖q‖ ^ 2 := by gcongr
    have htri : |δ * q.2.1 * q.1 + ε * q.2.2 ^ 2| ≤
        |δ| * (|q.2.1| * |q.1|) + |ε| * |q.2.2| ^ 2 := by
      calc |δ * q.2.1 * q.1 + ε * q.2.2 ^ 2|
          ≤ |δ * q.2.1 * q.1| + |ε * q.2.2 ^ 2| := abs_add_le _ _
        _ = |δ| * (|q.2.1| * |q.1|) + |ε| * |q.2.2| ^ 2 := by simp [abs_mul, abs_pow, mul_assoc]
    have hpos : 0 ≤ (|α| + |β| + |γ|) * ‖q‖ ^ 2 := by positivity
    nlinarith [show ‖q‖ * ‖q‖ = ‖q‖ ^ 2 by ring]
  rw [Prod.norm_def, max_le_iff]
  exact ⟨h1, h2⟩

/-! ### 2. Transversality and Fixed-Point Branches (`\eqref{eq:xi}`–`\eqref{eq:xRyR}`) -/

/-- Transversality coefficient `c = (1 - a_{22}) b_1 + a_{12} b_2` (`\eqref{eq:xi}`). -/
def transversalityCoeff (p : GeneralBCBLinearPart) : ℝ :=
  (1 - p.a22) * p.b1 + p.a12 * p.b2

lemma transversalityCoeff_def (p : GeneralBCBLinearPart) :
    transversalityCoeff p = (1 - p.a22) * p.b1 + p.a12 * p.b2 := by
  delta transversalityCoeff; rfl

/-- Left fixed-point denominator `(1 - a^L_{11})(1 - a_{22}) - a_{12} a^L_{21}`
(`\eqref{eq:xLyL}`). -/
def leftFixedPtDenom (p : GeneralBCBLinearPart) : ℝ :=
  (1 - p.aL11) * (1 - p.a22) - p.a12 * p.aL21

lemma leftFixedPtDenom_def (p : GeneralBCBLinearPart) :
    leftFixedPtDenom p = (1 - p.aL11) * (1 - p.a22) - p.a12 * p.aL21 := by
  delta leftFixedPtDenom; rfl

/-- Right fixed-point denominator `(1 - a^R_{11})(1 - a_{22}) - a_{12} a^R_{21}`
(`\eqref{eq:xRyR}`). -/
def rightFixedPtDenom (p : GeneralBCBLinearPart) : ℝ :=
  (1 - p.aR11) * (1 - p.a22) - p.a12 * p.aR21

lemma rightFixedPtDenom_def (p : GeneralBCBLinearPart) :
    rightFixedPtDenom p = (1 - p.aR11) * (1 - p.a22) - p.a12 * p.aR21 := by
  delta rightFixedPtDenom; rfl

/-- Leading-order fixed point `(u^L(η), v^L(η))` (`\eqref{eq:xLyL}`) of the left affine piece. -/
def leftPieceFixedPt (p : GeneralBCBLinearPart) (η : ℝ) : ℝ × ℝ :=
  (transversalityCoeff p * η / leftFixedPtDenom p,
    (p.aL21 * p.b1 + (1 - p.aL11) * p.b2) * η / leftFixedPtDenom p)

lemma leftPieceFixedPt_def (p : GeneralBCBLinearPart) (η : ℝ) :
    leftPieceFixedPt p η =
      (transversalityCoeff p * η / leftFixedPtDenom p,
        (p.aL21 * p.b1 + (1 - p.aL11) * p.b2) * η / leftFixedPtDenom p) := by
  delta leftPieceFixedPt; rfl

/-- Leading-order fixed point `(u^R(η), v^R(η))` (`\eqref{eq:xRyR}`) of the right affine piece. -/
def rightPieceFixedPt (p : GeneralBCBLinearPart) (η : ℝ) : ℝ × ℝ :=
  (transversalityCoeff p * η / rightFixedPtDenom p,
    (p.aR21 * p.b1 + (1 - p.aR11) * p.b2) * η / rightFixedPtDenom p)

lemma rightPieceFixedPt_def (p : GeneralBCBLinearPart) (η : ℝ) :
    rightPieceFixedPt p η =
      (transversalityCoeff p * η / rightFixedPtDenom p,
        (p.aR21 * p.b1 + (1 - p.aR11) * p.b2) * η / rightFixedPtDenom p) := by
  delta rightPieceFixedPt; rfl

/-- First coordinate `u^L(η) = (c / Δ_L) η`. -/
theorem leftPieceFixedPt_fst (p : GeneralBCBLinearPart) (η : ℝ) :
    (leftPieceFixedPt p η).1 = (transversalityCoeff p / leftFixedPtDenom p) * η := by
  rw [leftPieceFixedPt_def]; ring

/-- First coordinate `u^R(η) = (c / Δ_R) η`. -/
theorem rightPieceFixedPt_fst (p : GeneralBCBLinearPart) (η : ℝ) :
    (rightPieceFixedPt p η).1 = (transversalityCoeff p / rightFixedPtDenom p) * η := by
  rw [rightPieceFixedPt_def]; ring

/-- Exact fixed-point property of `leftPieceFixedPt p η` when `leftFixedPtDenom p ≠ 0`. -/
theorem generalLinearizedLeftPiece_leftPieceFixedPt {p : GeneralBCBLinearPart}
    (hΔ : leftFixedPtDenom p ≠ 0) (η : ℝ) :
    generalLinearizedLeftPiece p η (leftPieceFixedPt p η) = leftPieceFixedPt p η := by
  rw [generalLinearizedLeftPiece_def, leftPieceFixedPt_def, transversalityCoeff_def]
  ext <;> dsimp only <;> field_simp [hΔ] <;>
    rw [leftFixedPtDenom_def] at hΔ ⊢ <;> field_simp [hΔ] <;> ring

/-- Exact fixed-point property of `rightPieceFixedPt p η` when `rightFixedPtDenom p ≠ 0`. -/
theorem generalLinearizedRightPiece_rightPieceFixedPt {p : GeneralBCBLinearPart}
    (hΔ : rightFixedPtDenom p ≠ 0) (η : ℝ) :
    generalLinearizedRightPiece p η (rightPieceFixedPt p η) = rightPieceFixedPt p η := by
  rw [generalLinearizedRightPiece_def, rightPieceFixedPt_def, transversalityCoeff_def]
  ext <;> dsimp only <;> field_simp [hΔ] <;>
    rw [rightFixedPtDenom_def] at hΔ ⊢ <;> field_simp [hΔ] <;> ring

/-- Uniqueness of the fixed point of `generalLinearizedLeftPiece p η` when
`leftFixedPtDenom p ≠ 0`. -/
theorem generalLinearizedLeftPiece_eq_self_iff {p : GeneralBCBLinearPart}
    (hΔ : leftFixedPtDenom p ≠ 0) (η : ℝ) (z : ℝ × ℝ) :
    generalLinearizedLeftPiece p η z = z ↔ z = leftPieceFixedPt p η := by
  constructor
  · intro hz
    have h1 : (1 - p.aL11) * z.1 - p.a12 * z.2 = p.b1 * η := by
      have := congrArg Prod.fst hz; rw [generalLinearizedLeftPiece_def] at this; linarith
    have h2 : -p.aL21 * z.1 + (1 - p.a22) * z.2 = p.b2 * η := by
      have := congrArg Prod.snd hz; rw [generalLinearizedLeftPiece_def] at this; linarith
    have hΔ' : (1 - p.aL11) * (1 - p.a22) - p.a12 * p.aL21 ≠ 0 := by rwa [← leftFixedPtDenom_def]
    rw [leftPieceFixedPt_def, transversalityCoeff_def, leftFixedPtDenom_def]
    ext
    · dsimp only; rw [eq_div_iff hΔ']; linear_combination (1 - p.a22) * h1 + p.a12 * h2
    · dsimp only; rw [eq_div_iff hΔ']; linear_combination p.aL21 * h1 + (1 - p.aL11) * h2
  · rintro rfl; exact generalLinearizedLeftPiece_leftPieceFixedPt hΔ η

/-- Uniqueness of the fixed point of `generalLinearizedRightPiece p η` when
`rightFixedPtDenom p ≠ 0`. -/
theorem generalLinearizedRightPiece_eq_self_iff {p : GeneralBCBLinearPart}
    (hΔ : rightFixedPtDenom p ≠ 0) (η : ℝ) (z : ℝ × ℝ) :
    generalLinearizedRightPiece p η z = z ↔ z = rightPieceFixedPt p η := by
  constructor
  · intro hz
    have h1 : (1 - p.aR11) * z.1 - p.a12 * z.2 = p.b1 * η := by
      have := congrArg Prod.fst hz; rw [generalLinearizedRightPiece_def] at this; linarith
    have h2 : -p.aR21 * z.1 + (1 - p.a22) * z.2 = p.b2 * η := by
      have := congrArg Prod.snd hz; rw [generalLinearizedRightPiece_def] at this; linarith
    have hΔ' : (1 - p.aR11) * (1 - p.a22) - p.a12 * p.aR21 ≠ 0 := by rwa [← rightFixedPtDenom_def]
    rw [rightPieceFixedPt_def, transversalityCoeff_def, rightFixedPtDenom_def]
    ext
    · dsimp only; rw [eq_div_iff hΔ']; linear_combination (1 - p.a22) * h1 + p.a12 * h2
    · dsimp only; rw [eq_div_iff hΔ']; linear_combination p.aR21 * h1 + (1 - p.aR11) * h2
  · rintro rfl; exact generalLinearizedRightPiece_rightPieceFixedPt hΔ η

/-- Admissibility of `(u^L(η), v^L(η))` when `u^L(η) ≤ 0`. -/
theorem generalLinearizedMap_leftPieceFixedPt {p : GeneralBCBLinearPart}
    (hΔ : leftFixedPtDenom p ≠ 0) {η : ℝ} (hadm : (leftPieceFixedPt p η).1 ≤ 0) :
    generalLinearizedMap p η (leftPieceFixedPt p η) = leftPieceFixedPt p η := by
  have hfix := generalLinearizedLeftPiece_leftPieceFixedPt hΔ η
  rw [generalLinearizedLeftPiece_def] at hfix
  simpa [generalLinearizedMap_of_nonpos p η hadm] using hfix

/-- Admissibility of `(u^R(η), v^R(η))` when `0 ≤ u^R(η)`. -/
theorem generalLinearizedMap_rightPieceFixedPt {p : GeneralBCBLinearPart}
    (hΔ : rightFixedPtDenom p ≠ 0) {η : ℝ} (hadm : 0 ≤ (rightPieceFixedPt p η).1) :
    generalLinearizedMap p η (rightPieceFixedPt p η) = rightPieceFixedPt p η := by
  have hfix := generalLinearizedRightPiece_rightPieceFixedPt hΔ η
  rw [generalLinearizedRightPiece_def] at hfix
  simpa [generalLinearizedMap_of_nonneg p η hadm] using hfix

/-- For `η ≠ 0` and `Δ_L ≠ 0`, `u^L(η) ≠ 0` iff the transversality condition `c ≠ 0` holds. -/
theorem leftPieceFixedPt_fst_ne_zero_iff {p : GeneralBCBLinearPart}
    (hΔ : leftFixedPtDenom p ≠ 0) {η : ℝ} (hη : η ≠ 0) :
    (leftPieceFixedPt p η).1 ≠ 0 ↔ transversalityCoeff p ≠ 0 := by
  rw [leftPieceFixedPt_fst]; simp [hΔ, hη]

/-- For `η ≠ 0` and `Δ_R ≠ 0`, `u^R(η) ≠ 0` iff the transversality condition `c ≠ 0` holds. -/
theorem rightPieceFixedPt_fst_ne_zero_iff {p : GeneralBCBLinearPart}
    (hΔ : rightFixedPtDenom p ≠ 0) {η : ℝ} (hη : η ≠ 0) :
    (rightPieceFixedPt p η).1 ≠ 0 ↔ transversalityCoeff p ≠ 0 := by
  rw [rightPieceFixedPt_fst]; simp [hΔ, hη]

/-! ### 3. Trace-Determinant Invariants and Normalizing Coordinate Change -/

/-- Left Jacobian trace `τ_L = a^L_{11} + a_{22}` (`\eqref{eq:tauLdeltaL}`). -/
def derivedTraceLeft (p : GeneralBCBLinearPart) : ℝ := p.aL11 + p.a22

lemma derivedTraceLeft_def (p : GeneralBCBLinearPart) :
    derivedTraceLeft p = p.aL11 + p.a22 := by
  delta derivedTraceLeft; rfl

/-- Left Jacobian determinant `δ_L = a^L_{11} a_{22} - a_{12} a^L_{21}`
(`\eqref{eq:tauLdeltaL}`). -/
def derivedDetLeft (p : GeneralBCBLinearPart) : ℝ := p.aL11 * p.a22 - p.a12 * p.aL21

lemma derivedDetLeft_def (p : GeneralBCBLinearPart) :
    derivedDetLeft p = p.aL11 * p.a22 - p.a12 * p.aL21 := by
  delta derivedDetLeft; rfl

/-- Right Jacobian trace `τ_R = a^R_{11} + a_{22}` (`\eqref{eq:tauRdeltaR}`). -/
def derivedTraceRight (p : GeneralBCBLinearPart) : ℝ := p.aR11 + p.a22

lemma derivedTraceRight_def (p : GeneralBCBLinearPart) :
    derivedTraceRight p = p.aR11 + p.a22 := by
  delta derivedTraceRight; rfl

/-- Right Jacobian determinant `δ_R = a^R_{11} a_{22} - a_{12} a^R_{21}`
(`\eqref{eq:tauRdeltaR}`). -/
def derivedDetRight (p : GeneralBCBLinearPart) : ℝ := p.aR11 * p.a22 - p.a12 * p.aR21

lemma derivedDetRight_def (p : GeneralBCBLinearPart) :
    derivedDetRight p = p.aR11 * p.a22 - p.a12 * p.aR21 := by
  delta derivedDetRight; rfl

/-- The left fixed-point denominator equals `1 - τ_L + δ_L`. -/
theorem leftFixedPtDenom_eq_one_sub_trace_add_det (p : GeneralBCBLinearPart) :
    leftFixedPtDenom p = 1 - derivedTraceLeft p + derivedDetLeft p := by
  rw [leftFixedPtDenom_def, derivedTraceLeft_def, derivedDetLeft_def]; ring

/-- The right fixed-point denominator equals `1 - τ_R + δ_R`. -/
theorem rightFixedPtDenom_eq_one_sub_trace_add_det (p : GeneralBCBLinearPart) :
    rightFixedPtDenom p = 1 - derivedTraceRight p + derivedDetRight p := by
  rw [rightFixedPtDenom_def, derivedTraceRight_def, derivedDetRight_def]; ring

/-- Normalizing affine state transformation `(u, v) ↦ (x, y)` (`\eqref{eq:coordinateChange}`). -/
def normalizingCoordChange (p : GeneralBCBLinearPart) (η : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, -p.a22 * z.1 + p.a12 * z.2 + (p.a22 * p.b1 - p.a12 * p.b2) * η)

lemma normalizingCoordChange_def (p : GeneralBCBLinearPart) (η : ℝ) (z : ℝ × ℝ) :
    normalizingCoordChange p η z =
      (z.1, -p.a22 * z.1 + p.a12 * z.2 + (p.a22 * p.b1 - p.a12 * p.b2) * η) := by
  delta normalizingCoordChange; rfl

@[simp]
lemma normalizingCoordChange_fst (p : GeneralBCBLinearPart) (η : ℝ) (z : ℝ × ℝ) :
    (normalizingCoordChange p η z).1 = z.1 := by
  rw [normalizingCoordChange_def]

/-- Inverse of `normalizingCoordChange` when `a_{12} ≠ 0`. -/
def normalizingCoordChangeInv (p : GeneralBCBLinearPart) (η : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.1, (w.2 + p.a22 * w.1 - (p.a22 * p.b1 - p.a12 * p.b2) * η) / p.a12)

lemma normalizingCoordChangeInv_def (p : GeneralBCBLinearPart) (η : ℝ) (w : ℝ × ℝ) :
    normalizingCoordChangeInv p η w =
      (w.1, (w.2 + p.a22 * w.1 - (p.a22 * p.b1 - p.a12 * p.b2) * η) / p.a12) := by
  delta normalizingCoordChangeInv; rfl

/-- Equivalence `(ℝ × ℝ) ≃ (ℝ × ℝ)` induced by `\eqref{eq:coordinateChange}` when `a_{12} ≠ 0`. -/
def normalizingCoordChangeEquiv (p : GeneralBCBLinearPart) (ha12 : p.a12 ≠ 0) (η : ℝ) :
    (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun := normalizingCoordChange p η
  invFun := normalizingCoordChangeInv p η
  left_inv z := by
    rw [normalizingCoordChange_def, normalizingCoordChangeInv_def]
    ext
    · rfl
    · dsimp only; field_simp [ha12]; ring
  right_inv w := by
    rw [normalizingCoordChange_def, normalizingCoordChangeInv_def]
    ext
    · rfl
    · dsimp only; field_simp [ha12]; ring

@[simp]
lemma normalizingCoordChangeEquiv_apply (p : GeneralBCBLinearPart) (ha12 : p.a12 ≠ 0) (η : ℝ)
    (z : ℝ × ℝ) :
    normalizingCoordChangeEquiv p ha12 η z = normalizingCoordChange p η z := by
  delta normalizingCoordChangeEquiv; rfl

@[simp]
lemma normalizingCoordChangeEquiv_symm_apply (p : GeneralBCBLinearPart) (ha12 : p.a12 ≠ 0)
    (η : ℝ) (w : ℝ × ℝ) :
    (normalizingCoordChangeEquiv p ha12 η).symm w = normalizingCoordChangeInv p η w := by
  delta normalizingCoordChangeEquiv; rfl

/-- **Normal Form Conjugacy Theorem (`\eqref{eq:coordinateChange}` → `\eqref{eq:bcnf}`)**:
`normalizingCoordChange p η` semi-conjugates `generalLinearizedMap p η` to `bcnfMap` with
parameters `(τ_L, δ_L, τ_R, δ_R)` and `μ = c η`. -/
theorem normalizingCoordChange_semiconj_generalLinearizedMap (p : GeneralBCBLinearPart)
    (η : ℝ) (z : ℝ × ℝ) :
    normalizingCoordChange p η (generalLinearizedMap p η z) =
      bcnfMap (derivedTraceLeft p) (derivedDetLeft p)
        (derivedTraceRight p) (derivedDetRight p)
        (transversalityCoeff p * η) (normalizingCoordChange p η z) := by
  by_cases hz : z.1 ≤ 0
  · have hx : (normalizingCoordChange p η z).1 ≤ 0 := by simpa using hz
    rw [generalLinearizedMap_of_nonpos p η hz, bcnfMap_of_nonpos _ _ _ _ _ hx,
      normalizingCoordChange_def, normalizingCoordChange_def,
      derivedTraceLeft_def, derivedDetLeft_def, transversalityCoeff_def]
    ext <;> dsimp only <;> ring
  · push Not at hz
    have hx : 0 < (normalizingCoordChange p η z).1 := by simpa using hz
    rw [generalLinearizedMap_of_pos p η hz, bcnfMap_of_pos _ _ _ _ _ hx,
      normalizingCoordChange_def, normalizingCoordChange_def,
      derivedTraceRight_def, derivedDetRight_def, transversalityCoeff_def]
    ext <;> dsimp only <;> ring

/-- Invertible conjugacy between `generalLinearizedMap p η` and `bcnfMap` when `a_{12} ≠ 0`. -/
theorem generalLinearizedMap_conj_bcnfMap (p : GeneralBCBLinearPart) (ha12 : p.a12 ≠ 0)
    (η : ℝ) (z : ℝ × ℝ) :
    generalLinearizedMap p η z =
      (normalizingCoordChangeEquiv p ha12 η).symm
        (bcnfMap (derivedTraceLeft p) (derivedDetLeft p)
          (derivedTraceRight p) (derivedDetRight p)
          (transversalityCoeff p * η) (normalizingCoordChangeEquiv p ha12 η z)) := by
  rw [normalizingCoordChangeEquiv_apply, normalizingCoordChangeEquiv_symm_apply,
    ← normalizingCoordChange_semiconj_generalLinearizedMap]
  rw [normalizingCoordChange_def, normalizingCoordChangeInv_def]
  ext
  · rfl
  · dsimp only; field_simp [ha12]; ring

/-! ### 4. Scaling, Symmetry, Folding, and Bifurcation at `μ = 0` (`\S 2.2`) -/

/-- Positive scaling homogeneity / conjugacy (`\S 2.2`, lines 301–308): for `0 ≤ s`,
`bcnfMap τL δL τR δR (s * μ) (s • z) = s • bcnfMap τL δL τR δR μ z`. -/
theorem bcnfMap_smul_nonneg (τL δL τR δR μ : ℝ) {s : ℝ} (hs : 0 ≤ s) (z : ℝ × ℝ) :
    bcnfMap τL δL τR δR (s * μ) (s • z) = s • bcnfMap τL δL τR δR μ z := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp [Prod.zero_eq_mk]
  · by_cases hx : z.1 ≤ 0
    · have hsx : (s • z).1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) hx
      rw [bcnfMap_of_nonpos _ _ _ _ _ hsx, bcnfMap_of_nonpos _ _ _ _ _ hx]
      ext <;> simp [Prod.smul_fst, Prod.smul_snd] <;> ring
    · push Not at hx
      have hsx : 0 < (s • z).1 := mul_pos hpos hx
      rw [bcnfMap_of_pos _ _ _ _ _ hsx, bcnfMap_of_pos _ _ _ _ _ hx]
      ext <;> simp [Prod.smul_fst, Prod.smul_snd] <;> ring

/-- Iteration of positive scaling conjugacy for `0 ≤ s`. -/
theorem bcnfMap_iterate_smul_nonneg (τL δL τR δR μ : ℝ) {s : ℝ} (hs : 0 ≤ s) (n : ℕ)
    (z : ℝ × ℝ) :
    (bcnfMap τL δL τR δR (s * μ))^[n] (s • z) = s • (bcnfMap τL δL τR δR μ)^[n] z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply]; rw [bcnfMap_smul_nonneg _ _ _ _ _ hs, ih]

/-- Scaling reduction of `μ < 0` to `μ = -1`. -/
theorem isPeriodicPt_bcnfMap_neg_iff (τL δL τR δR : ℝ) {μ : ℝ} (hμ : μ < 0) (n : ℕ)
    (z : ℝ × ℝ) :
    Function.IsPeriodicPt (bcnfMap τL δL τR δR μ) n z ↔
      Function.IsPeriodicPt (bcnfMap τL δL τR δR (-1)) n ((-1 / μ) • z) := by
  have hs : 0 < -1 / μ := div_pos_of_neg_of_neg (by norm_num) hμ
  have hsmul : (-1 / μ) * μ = -1 := by field_simp [ne_of_lt hμ]
  have hiter := bcnfMap_iterate_smul_nonneg τL δL τR δR μ (le_of_lt hs) n z
  rw [hsmul] at hiter
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter]
  exact (MulAction.injective₀ (ne_of_gt hs)).eq_iff.symm

/-- Scaling reduction of `μ > 0` to `μ = 1`. -/
theorem isPeriodicPt_bcnfMap_pos_iff (τL δL τR δR : ℝ) {μ : ℝ} (hμ : 0 < μ) (n : ℕ)
    (z : ℝ × ℝ) :
    Function.IsPeriodicPt (bcnfMap τL δL τR δR μ) n z ↔
      Function.IsPeriodicPt (bcnfMap τL δL τR δR 1) n ((1 / μ) • z) := by
  have hs : 0 < 1 / μ := one_div_pos.mpr hμ
  have hsmul : (1 / μ) * μ = 1 := by field_simp [ne_of_gt hμ]
  have hiter := bcnfMap_iterate_smul_nonneg τL δL τR δR μ (le_of_lt hs) n z
  rw [hsmul] at hiter
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter]
  exact (MulAction.injective₀ (ne_of_gt hs)).eq_iff.symm

/-- At `μ = 0`, the origin `(0, 0)` is a fixed point of `bcnfMap` (`\S 2.2`, line 309). -/
theorem bcnfMap_zero_zero (τL δL τR δR : ℝ) : bcnfMap τL δL τR δR 0 (0, 0) = (0, 0) := by
  simp

/-- At `μ = 0`, `bcnfMap` is positively homogeneous of degree 1 (`0 ≤ s`). -/
theorem bcnfMap_zero_smul_nonneg (τL δL τR δR : ℝ) {s : ℝ} (hs : 0 ≤ s) (z : ℝ × ℝ) :
    bcnfMap τL δL τR δR 0 (s • z) = s • bcnfMap τL δL τR δR 0 z := by
  simpa using bcnfMap_smul_nonneg τL δL τR δR 0 hs z

/-- Whenever `1 - τ_L + δ_L ≠ 0` or `1 - τ_R + δ_R ≠ 0`, `μ = 0` is a bifurcation point
(`Bifurcation.IsBifurcationPoint`) of `bcnfMap(μ, z) - z = 0`. -/
theorem isBifurcationPoint_bcnfMap_zero {τL δL τR δR : ℝ}
    (h : 1 - τL + δL ≠ 0 ∨ 1 - τR + δR ≠ 0) :
    Bifurcation.IsBifurcationPoint
      (fun p : ℝ × (ℝ × ℝ) ↦ bcnfMap τL δL τR δR p.1 p.2 - p.2) 0 := by
  rw [Bifurcation.isBifurcationPoint_iff_exists_seq]
  refine ⟨by simp [Prod.zero_eq_mk], ?_⟩
  have hstep : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rcases h with hL | hR
  · let s : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) + 1))
    refine ⟨fun n ↦ (1 - τL + δL) * s n, fun n ↦ (s n, -δL * s n), ?_, ?_, ?_⟩
    · simpa [s] using (tendsto_const_nhds (x := 1 - τL + δL)).mul hstep.neg
    · simpa [s, Prod.zero_eq_mk] using
        hstep.neg.prodMk_nhds ((tendsto_const_nhds (x := -δL)).mul hstep.neg)
    · intro n
      have hsn_neg : s n < 0 := by
        dsimp only [s]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      refine ⟨?_, ?_⟩
      · rw [bcnfMap_of_nonpos _ _ _ _ _ (le_of_lt hsn_neg)]
        ext <;> simp [s]; ring
      · intro h0
        exact ne_of_lt hsn_neg (congrArg Prod.fst h0)
  · let s : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    refine ⟨fun n ↦ (1 - τR + δR) * s n, fun n ↦ (s n, -δR * s n), ?_, ?_, ?_⟩
    · simpa [s] using (tendsto_const_nhds (x := 1 - τR + δR)).mul hstep
    · simpa [s, Prod.zero_eq_mk] using
        hstep.prodMk_nhds ((tendsto_const_nhds (x := -δR)).mul hstep)
    · intro n
      have hsn_pos : 0 < s n := by dsimp only [s]; positivity
      refine ⟨?_, ?_⟩
      · rw [bcnfMap_of_pos _ _ _ _ _ hsn_pos]
        ext <;> simp [s]; ring
      · intro h0
        exact ne_of_gt hsn_pos (congrArg Prod.fst h0)

/-- Sign-reversal involution (`\S 2.2`, lines 317–319): `(x, y, μ) ↦ (-x, -y, -μ)` conjugates
`bcnfMap τL δL τR δR μ` to `bcnfMap τR δR τL δL (-μ)` on all of `ℝ × ℝ`, including `x = 0`. -/
theorem bcnfMap_neg (τL δL τR δR μ : ℝ) (z : ℝ × ℝ) :
    bcnfMap τL δL τR δR μ (-z) = -bcnfMap τR δR τL δL (-μ) z := by
  rcases lt_trichotomy z.1 0 with hneg | hzero | hpos
  · have hpos' : 0 < (-z).1 := by simp [hneg]
    rw [bcnfMap_of_pos _ _ _ _ _ hpos', bcnfMap_of_nonpos _ _ _ _ _ (le_of_lt hneg)]
    ext <;> simp; ring
  · have hzero' : (-z).1 = 0 := by simp [hzero]
    rw [bcnfMap_of_nonpos _ _ _ _ _ (le_of_eq hzero'),
      bcnfMap_of_nonpos _ _ _ _ _ (le_of_eq hzero)]
    ext <;> simp [hzero, add_comm]
  · have hneg' : (-z).1 ≤ 0 := by simp [le_of_lt hpos]
    rw [bcnfMap_of_nonpos _ _ _ _ _ hneg', bcnfMap_of_pos _ _ _ _ _ hpos]
    ext <;> simp; ring

/-- Iteration of the sign-reversal involution. -/
theorem bcnfMap_iterate_neg (τL δL τR δR μ : ℝ) (n : ℕ) (z : ℝ × ℝ) :
    (bcnfMap τL δL τR δR μ)^[n] (-z) = -(bcnfMap τR δR τL δL (-μ))^[n] z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply]; rw [bcnfMap_neg, ih]

/-- Periodic points under parameter swap `(τ_L, δ_L, τ_R, δ_R, μ) ↔ (τ_R, δ_R, τ_L, δ_L, -μ)`. -/
theorem isPeriodicPt_bcnfMap_neg_params_iff (τL δL τR δR μ : ℝ) (n : ℕ) (z : ℝ × ℝ) :
    Function.IsPeriodicPt (bcnfMap τL δL τR δR μ) n (-z) ↔
      Function.IsPeriodicPt (bcnfMap τR δR τL δL (-μ)) n z := by
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, bcnfMap_iterate_neg, neg_inj]

/-- In the non-invertible regime `δ_L δ_R < 0`, either `(δ_L, δ_R)` or `(δ_R, δ_L)` lies in the
open fourth quadrant `Q_4 = {δ_L > 0, δ_R < 0}` (`\S 2.2`, lines 317–320). -/
theorem noninvertible_wlog_fourthQuadrant {δL δR : ℝ} (h : δL * δR < 0) :
    (δL, δR) ∈ fourthQuadrant ∨ (δR, δL) ∈ fourthQuadrant := by
  rw [mem_fourthQuadrant_iff, mem_fourthQuadrant_iff]
  rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩

/-- Every positive iterate of `bcnfMap` lies in `{y ≥ 0}` when `0 ≤ δ_L` and `δ_R ≤ 0`. -/
theorem bcnfMap_iterate_snd_nonneg {τL δL τR δR μ : ℝ} (hδL : 0 ≤ δL) (hδR : δR ≤ 0)
    {n : ℕ} (hn : 1 ≤ n) (z : ℝ × ℝ) :
    0 ≤ ((bcnfMap τL δL τR δR μ)^[n] z).2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [Function.iterate_succ_apply']
  exact bcnfMap_snd_nonneg hδL hδR _

/-- Every periodic point of positive period lies in `{y ≥ 0}` when `0 ≤ δ_L` and `δ_R ≤ 0`. -/
theorem isPeriodicPt_bcnfMap_snd_nonneg {τL δL τR δR μ : ℝ} (hδL : 0 ≤ δL) (hδR : δR ≤ 0)
    {n : ℕ} (hn : 1 ≤ n) {z : ℝ × ℝ}
    (hz : Function.IsPeriodicPt (bcnfMap τL δL τR δR μ) n z) :
    0 ≤ z.2 := by
  rw [← hz]; exact bcnfMap_iterate_snd_nonneg hδL hδR hn z

/-- Every forward-covered invariant set (`S ⊆ f '' S`) lies in `{y ≥ 0}` when `0 ≤ δ_L` and
`δ_R ≤ 0` (`\S 2.2`, lines 320–321; `\S 2.3`, lines 336–337). -/
theorem invariantSet_bcnfMap_subset_upperHalfPlane {τL δL τR δR μ : ℝ}
    (hδL : 0 ≤ δL) (hδR : δR ≤ 0) {S : Set (ℝ × ℝ)}
    (hS : S ⊆ bcnfMap τL δL τR δR μ '' S) :
    S ⊆ {z : ℝ × ℝ | 0 ≤ z.2} := by
  intro z hz
  rcases hS hz with ⟨w, _, rfl⟩
  exact bcnfMap_snd_nonneg hδL hδR w

/-! ### 5. Benchmark Border-Collision Transition (`\eqref{eq:paramEx1}`, `\S 2.3`) -/

/-- At `(τ_L, δ_L, τ_R, δ_R) = (-1, 2, -1, -1/5)` and `μ = -1`, `(-1/4, 1/2)` is an admissible
unstable left fixed point (`\S 2.3`, Fig. 1). -/
theorem benchmark_neg_leftFixedPt_admissible_unstable :
    let zL : ℝ × ℝ := (-1 / 4, 1 / 2)
    zL.1 < 0 ∧
      bcnfMap (-1) 2 (-1) (-1 / 5) (-1) zL = zL ∧
      ¬ IsSchurMatrix2 (leftPieceMatrix (-1) 2) := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [bcnfMap_of_nonpos _ _ _ _ _ (by norm_num)]; ext <;> norm_num
  · rw [isSchurMatrix2_iff_trace_det, det_leftPieceMatrix]; norm_num

/-- At `(τ_L, δ_L, τ_R, δ_R) = (-1, 2, -1, -1/5)` and `μ = -1`,
`(-3, 1/2) ↦ (5/2, 6) ↦ (5/2, 1/2) ↦ (-3, 1/2)` is an admissible (`L, R, R`) and Schur-stable
period-3 `LRR`-cycle (`\eqref{eq:paramEx1}`, `\S 2.3`). -/
theorem benchmark_neg_lrrCycle_admissible_stable :
    let f := bcnfMap (-1) 2 (-1) (-1 / 5) (-1)
    let z0 : ℝ × ℝ := (-3, 1 / 2)
    let z1 : ℝ × ℝ := (5 / 2, 6)
    let z2 : ℝ × ℝ := (5 / 2, 1 / 2)
    z0.1 < 0 ∧ 0 < z1.1 ∧ 0 < z2.1 ∧
      f z0 = z1 ∧ f z1 = z2 ∧ f z2 = z0 ∧
      Function.IsPeriodicPt f 3 z0 ∧
      IsSchurMatrix2 (rightPieceMatrix (-1) (-1 / 5) ^ 2 * leftPieceMatrix (-1) 2) := by
  dsimp only
  have h01 : bcnfMap (-1) 2 (-1) (-1 / 5) (-1) (-3, 1 / 2) = (5 / 2, 6) := by
    rw [bcnfMap_of_nonpos _ _ _ _ _ (by norm_num)]; ext <;> norm_num
  have h12 : bcnfMap (-1) 2 (-1) (-1 / 5) (-1) (5 / 2, 6) = (5 / 2, 1 / 2) := by
    rw [bcnfMap_of_pos _ _ _ _ _ (by norm_num)]; ext <;> norm_num
  have h20 : bcnfMap (-1) 2 (-1) (-1 / 5) (-1) (5 / 2, 1 / 2) = (-3, 1 / 2) := by
    rw [bcnfMap_of_pos _ _ _ _ _ (by norm_num)]; ext <;> norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, h01, h12, h20, ?_, ?_⟩
  · simp only [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply',
      Function.iterate_zero_apply, h01, h12, h20]
  · rw [isSchurMatrix2_iff_trace_det]
    simp only [sq, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.det_fin_two,
      Matrix.mul_apply, leftPieceMatrix_apply, rightPieceMatrix_apply]
    norm_num

/-- At `(τ_L, δ_L, τ_R, δ_R) = (-1, 2, -1, -1/5)` and `μ = 1`,
`(-61/218, 28/109) ↦ (335/218, 61/109) ↦ (5/218, 67/218) ↦ (140/109, 1/218) ↦ (-61/218, 28/109)`
is an admissible (`L, R, R, R`) and Schur-stable period-4 `LRRR`-cycle (`\eqref{eq:paramEx1}`,
`\S 2.3`). -/
theorem benchmark_pos_lrrrCycle_admissible_stable :
    let f := bcnfMap (-1) 2 (-1) (-1 / 5) 1
    let w0 : ℝ × ℝ := (-61 / 218, 28 / 109)
    let w1 : ℝ × ℝ := (335 / 218, 61 / 109)
    let w2 : ℝ × ℝ := (5 / 218, 67 / 218)
    let w3 : ℝ × ℝ := (140 / 109, 1 / 218)
    w0.1 < 0 ∧ 0 < w1.1 ∧ 0 < w2.1 ∧ 0 < w3.1 ∧
      f w0 = w1 ∧ f w1 = w2 ∧ f w2 = w3 ∧ f w3 = w0 ∧
      Function.IsPeriodicPt f 4 w0 ∧
      IsSchurMatrix2 (rightPieceMatrix (-1) (-1 / 5) ^ 3 * leftPieceMatrix (-1) 2) := by
  dsimp only
  have h01 : bcnfMap (-1) 2 (-1) (-1 / 5) 1 (-61 / 218, 28 / 109) = (335 / 218, 61 / 109) := by
    rw [bcnfMap_of_nonpos _ _ _ _ _ (by norm_num)]; ext <;> norm_num
  have h12 : bcnfMap (-1) 2 (-1) (-1 / 5) 1 (335 / 218, 61 / 109) = (5 / 218, 67 / 218) := by
    rw [bcnfMap_of_pos _ _ _ _ _ (by norm_num)]; ext <;> norm_num
  have h23 : bcnfMap (-1) 2 (-1) (-1 / 5) 1 (5 / 218, 67 / 218) = (140 / 109, 1 / 218) := by
    rw [bcnfMap_of_pos _ _ _ _ _ (by norm_num)]; ext <;> norm_num
  have h30 : bcnfMap (-1) 2 (-1) (-1 / 5) 1 (140 / 109, 1 / 218) = (-61 / 218, 28 / 109) := by
    rw [bcnfMap_of_pos _ _ _ _ _ (by norm_num)]; ext <;> norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, h01, h12, h23, h30, ?_, ?_⟩
  · simp only [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply',
      Function.iterate_zero_apply, h01, h12, h23, h30]
  · rw [isSchurMatrix2_iff_trace_det]
    have hpow : rightPieceMatrix (-1) (-1 / 5) ^ 3 =
        rightPieceMatrix (-1) (-1 / 5) *
          (rightPieceMatrix (-1) (-1 / 5) * rightPieceMatrix (-1) (-1 / 5)) := by
      rw [pow_succ', pow_two]
    rw [hpow]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.det_fin_two,
      Matrix.mul_apply, leftPieceMatrix_apply, rightPieceMatrix_apply]
    norm_num

/-- Linear scaling and contraction of the `LRR`-cycle (`μ < 0`) and `LRRR`-cycle (`μ > 0`) to
the origin `(0, 0)` as `μ → 0` (`\S 2.3`, lines 344–346). -/
theorem benchmark_cycles_linear_contraction :
    (∀ {μ : ℝ}, μ < 0 →
      Function.IsPeriodicPt (bcnfMap (-1) 2 (-1) (-1 / 5) μ) 3
        ((-μ) • ((-3 : ℝ), (1 / 2 : ℝ)))) ∧
    (∀ {μ : ℝ}, 0 < μ →
      Function.IsPeriodicPt (bcnfMap (-1) 2 (-1) (-1 / 5) μ) 4
        (μ • ((-61 / 218 : ℝ), (28 / 109 : ℝ)))) ∧
    Tendsto (fun μ : ℝ ↦ (-μ) • ((-3 : ℝ), (1 / 2 : ℝ))) (𝓝[<] 0) (𝓝 (0, 0)) ∧
    Tendsto (fun μ : ℝ ↦ μ • ((-61 / 218 : ℝ), (28 / 109 : ℝ))) (𝓝[>] 0) (𝓝 (0, 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ hμ
    have hper := benchmark_neg_lrrCycle_admissible_stable.2.2.2.2.2.2.1
    have h := bcnfMap_iterate_smul_nonneg (-1) 2 (-1) (-1 / 5) (-1)
      (le_of_lt (neg_pos.mpr hμ)) 3 ((-3 : ℝ), (1 / 2 : ℝ))
    have hmul : (-μ) * (-1 : ℝ) = μ := by ring
    rw [hmul] at h
    simp only [Function.IsPeriodicPt, Function.IsFixedPt] at hper ⊢
    rw [h, hper]
  · intro μ hμ
    have hper := benchmark_pos_lrrrCycle_admissible_stable.2.2.2.2.2.2.2.2.1
    have h := bcnfMap_iterate_smul_nonneg (-1) 2 (-1) (-1 / 5) 1 (le_of_lt hμ) 4
      ((-61 / 218 : ℝ), (28 / 109 : ℝ))
    have hmul : μ * (1 : ℝ) = μ := mul_one μ
    rw [hmul] at h
    simp only [Function.IsPeriodicPt, Function.IsFixedPt] at hper ⊢
    rw [h, hper]
  · have hcont : Continuous (fun μ : ℝ ↦ (-μ) • ((-3 : ℝ), (1 / 2 : ℝ))) := by fun_prop
    have h0 : (- (0 : ℝ)) • ((-3 : ℝ), (1 / 2 : ℝ)) = (0, 0) := by ext <;> simp
    have htend := (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 0))
    rwa [h0] at htend
  · have hcont : Continuous (fun μ : ℝ ↦ μ • ((-61 / 218 : ℝ), (28 / 109 : ℝ))) := by fun_prop
    have h0 : (0 : ℝ) • ((-61 / 218 : ℝ), (28 / 109 : ℝ)) = (0, 0) := by ext <;> simp
    have htend := (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [h0] at htend

end Papers.arxiv_2210_14445
