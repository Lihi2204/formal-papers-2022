module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Tayyebi, Florian Dörfler, "Hybrid Angle
   Control and Almost Global Stability of Non-synchronous Hybrid AC/DC Power Grids",
   arXiv:2203.12256 (v1), https://arxiv.org/abs/2203.12256. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Non-Synchronous Hybrid AC/DC Power Grid Model and Hybrid Angle Control Dynamics

Formalization of Sections II and III.A–B (Eqs. (1)–(8)) of
A. Tayyebi and F. Dörfler, *Hybrid Angle Control and Almost Global Stability of Non-synchronous
Hybrid AC/DC Power Grids* (`arXiv:2203.12256v1`):

1. **Grid parameters (`HybridGrid`)**: physical and control parameters for $n$
   non-synchronous AC grids (aggregated center-of-inertia models, turbines, governors, AC lines),
   $n$ interlinking converters (DC sources, DC-link capacitances/conductances, LC output filters,
   modulation magnitudes $\mu_j \in [0, 1/2]$, hybrid angle control gains $\eta_j, \gamma_j > 0$,
   reference angles $\delta_{\mathrm{r}, j}$), and $m$ DC transmission lines ($L_{\mathrm{dc}},
   R_{\mathrm{dc}} \succ 0$, signed incidence matrix $B \in \mathbb{R}^{n \times m}$).
2. **State space carriers (`FullState`, `StateManifold`)**: canonical
   Euclidean carrier $\mathbb{R}^{11n + m}$ (`EuclideanSpace ℝ (FullIdx n m)`) separating
   relative angles $\delta \in \mathbb{R}^n$ from non-angle coordinates
   $y = (i_{\mathrm{dc,n}}, i_{\mathrm{dc,g}}, v_{\mathrm{dc}}, i, v, i_{\mathrm{g}},
   \omega_{\mathrm{g}}, T_{\mathrm{m}}) \in \mathbb{R}^{10n + m}$, together with the quotient
   angle manifold $\mathbb{M}^n \times \mathbb{R}^{10n + m}$ (`AddCircle (4 * Real.pi)` per
   converter), covering projection `projectState`, and $4\pi$-lattice shifts
   `shiftAngle`.
3. **Closed-loop vector field (`HybridGrid.f`, `HybridGrid.vectorField`)**: the exact right-hand
   side $K^{-1} f(x)$ of Eq. (8), three-phase Park $dq$-transformation identities for
   Eqs. (6)–(7), $4\pi$-periodicity in $\delta$, and
   $C^\infty$ smoothness (`ContDiff ℝ ⊤`).
4. **Two-grid example (`HybridGrid.sampleTwoGrid`)**: concrete non-synchronous
   two-grid system ($n = 2, m = 1$, $\omega_{\mathrm{r}} = (50, 60)$, $B = (1, -1)^\top$).

## Main declarations

* `NonAngleIdx`, `FullIdx`
* `NonAngleState`, `FullState`, `AngleManifold`, `StateManifold`
* `projectState`, `shiftAngle`, `vec2SqNorm`, `sum_nonAngleIdx_eq`, `norm_sq_nonAngleState`
* `HybridGrid`, `J2`, `rotVec`, `modVec`, `psiVec`
* `abcToDq`, `dqToAbc`, `coiThreePhase_voltage_dq`, `coiThreePhase_torque_dq`
* `HybridGrid.f`, `HybridGrid.KInvCLM`, `HybridGrid.vectorField`
* `HybridGrid.contDiff_vectorField`, `HybridGrid.f_periodic_delta`,
  `HybridGrid.vectorField_periodic_delta`
* `HybridGrid.sampleTwoGrid`

## Source correspondence

* `main.tex` (`arXiv:2203.12256v1`):
  - Section II (Eqs. (1)–(4)): `HybridGrid`, `J2`, `rotVec`, `modVec`.
  - Section III.A–B (Eqs. (5)–(8)):
    `HybridGrid.f`, `HybridGrid.KInvCLM`, `HybridGrid.vectorField`,
    `coiThreePhase_voltage_dq`, `coiThreePhase_torque_dq`, `HybridGrid.contDiff_vectorField`.
-/

@[expose] public section

open Metric Real
open scoped Matrix

namespace Papers.arxiv_2203_12256

/-! ### 1. State Space Index Types and Carriers -/

/-- The circle circumference `4π` is strictly positive, equipping `AddCircle (4 * Real.pi)` with
its canonical metric, compact, Haar-measurable, and proper structures. -/
scoped instance instFactFourPiPos : Fact (0 < 4 * Real.pi) := ⟨by positivity⟩

/-- Coordinate index type for the non-angle state vector `y ∈ ℝ^{10n + m}`:
`y = (i_dc_n, i_dc_g, v_dc, i, v, i_g, ω_g, T_m)`. -/
inductive NonAngleIdx (n m : ℕ) : Type
  | iDcN (k : Fin m)
  | iDcG (j : Fin n)
  | vDc (j : Fin n)
  | iFilt (j : Fin n) (a : Fin 2)
  | vFilt (j : Fin n) (a : Fin 2)
  | iGrid (j : Fin n) (a : Fin 2)
  | omegaG (j : Fin n)
  | Tm (j : Fin n)
  deriving DecidableEq, Fintype

/-- Coordinate index type for the full lifted Euclidean state `x = (δ, y) ∈ ℝ^{11n + m}`. -/
abbrev FullIdx (n m : ℕ) : Type := Fin n ⊕ NonAngleIdx n m

/-- Euclidean space for the non-angle state `y ∈ ℝ^{10n + m}`. -/
abbrev NonAngleState (n m : ℕ) : Type := EuclideanSpace ℝ (NonAngleIdx n m)

/-- Euclidean space for the lifted state `x = (δ, y) ∈ ℝ^{11n + m}`. -/
abbrev FullState (n m : ℕ) : Type := EuclideanSpace ℝ (FullIdx n m)

/-- The `n`-dimensional boundary-of-Möbius-strip angle manifold `𝕄^n = (ℝ / 4πℤ)^n`. -/
abbrev AngleManifold (n : ℕ) : Type := Fin n → AddCircle (4 * Real.pi)

/-- The hybrid AC/DC state manifold `𝕏 = 𝕄^n × ℝ^{10n + m}`. -/
abbrev StateManifold (n m : ℕ) : Type := AngleManifold n × NonAngleState n m

/-- Squared Euclidean norm of `v : Fin 2 → ℝ`: `v 0 ^ 2 + v 1 ^ 2`. -/
def vec2SqNorm (v : Fin 2 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2

@[simp] lemma vec2SqNorm_apply (v : Fin 2 → ℝ) : vec2SqNorm v = v 0 ^ 2 + v 1 ^ 2 := rfl

lemma vec2SqNorm_nonneg (v : Fin 2 → ℝ) : 0 ≤ vec2SqNorm v := by
  simp only [vec2SqNorm_apply]; positivity

section StateAccessors

variable {n m : ℕ}

/-- Relative converter–COI angle coordinates `δ : Fin n → ℝ` of `x : FullState n m`. -/
def deltaOf (x : FullState n m) (j : Fin n) : ℝ := x (Sum.inl j)

/-- DC transmission line current coordinates `i_{dc,n} : Fin m → ℝ` of `y : NonAngleState n m`. -/
def iDcNOf (y : NonAngleState n m) (k : Fin m) : ℝ := y (.iDcN k)

/-- DC source current coordinates `i_{dc,g} : Fin n → ℝ` of `y : NonAngleState n m`. -/
def iDcGOf (y : NonAngleState n m) (j : Fin n) : ℝ := y (.iDcG j)

/-- DC-link capacitor voltage coordinates `v_{dc} : Fin n → ℝ` of `y : NonAngleState n m`. -/
def vDcOf (y : NonAngleState n m) (j : Fin n) : ℝ := y (.vDc j)

/-- ILC LC-filter inductor current `i_j ∈ ℝ^2` of `y : NonAngleState n m`. -/
def iFiltOf (y : NonAngleState n m) (j : Fin n) (a : Fin 2) : ℝ := y (.iFilt j a)

/-- ILC LC-filter capacitor voltage `v_j ∈ ℝ^2` of `y : NonAngleState n m`. -/
def vFiltOf (y : NonAngleState n m) (j : Fin n) (a : Fin 2) : ℝ := y (.vFilt j a)

/-- AC transmission line current `i_{g,j} ∈ ℝ^2` of `y : NonAngleState n m`. -/
def iGridOf (y : NonAngleState n m) (j : Fin n) (a : Fin 2) : ℝ := y (.iGrid j a)

/-- COI angular frequency `ω_g : Fin n → ℝ` of `y : NonAngleState n m`. -/
def omegaGOf (y : NonAngleState n m) (j : Fin n) : ℝ := y (.omegaG j)

/-- COI mechanical torque `T_m : Fin n → ℝ` of `y : NonAngleState n m`. -/
def TmOf (y : NonAngleState n m) (j : Fin n) : ℝ := y (.Tm j)

/-- Non-angle part `y : NonAngleState n m` of a full state `x : FullState n m`. -/
def nonAnglePart (x : FullState n m) : NonAngleState n m :=
  WithLp.toLp 2 fun idx ↦ x (Sum.inr idx)

/-- Assemble a full state `(δ, y) : FullState n m` from `δ` and `y`. -/
def toFullState (δ : Fin n → ℝ) (y : NonAngleState n m) : FullState n m :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl j => δ j
    | Sum.inr idx => y idx

/-- Assemble a `NonAngleState n m` from its eight component blocks. -/
def mkNonAngle (iDcN : Fin m → ℝ) (iDcG vDc : Fin n → ℝ)
    (iFilt vFilt iGrid : Fin n → Fin 2 → ℝ) (omegaG Tm : Fin n → ℝ) : NonAngleState n m :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | .iDcN k => iDcN k
    | .iDcG j => iDcG j
    | .vDc j => vDc j
    | .iFilt j a => iFilt j a
    | .vFilt j a => vFilt j a
    | .iGrid j a => iGrid j a
    | .omegaG j => omegaG j
    | .Tm j => Tm j

lemma deltaOf_eq (x : FullState n m) (j : Fin n) : deltaOf x j = x (Sum.inl j) := rfl

lemma nonAnglePart_apply (x : FullState n m) (idx : NonAngleIdx n m) :
    nonAnglePart x idx = x (Sum.inr idx) := rfl

lemma iDcNOf_eq (y : NonAngleState n m) (k : Fin m) : iDcNOf y k = y (.iDcN k) := rfl
lemma iDcGOf_eq (y : NonAngleState n m) (j : Fin n) : iDcGOf y j = y (.iDcG j) := rfl
lemma vDcOf_eq (y : NonAngleState n m) (j : Fin n) : vDcOf y j = y (.vDc j) := rfl
lemma iFiltOf_eq (y : NonAngleState n m) (j : Fin n) (a : Fin 2) :
    iFiltOf y j a = y (.iFilt j a) := rfl
lemma vFiltOf_eq (y : NonAngleState n m) (j : Fin n) (a : Fin 2) :
    vFiltOf y j a = y (.vFilt j a) := rfl
lemma iGridOf_eq (y : NonAngleState n m) (j : Fin n) (a : Fin 2) :
    iGridOf y j a = y (.iGrid j a) := rfl
lemma omegaGOf_eq (y : NonAngleState n m) (j : Fin n) : omegaGOf y j = y (.omegaG j) := rfl
lemma TmOf_eq (y : NonAngleState n m) (j : Fin n) : TmOf y j = y (.Tm j) := rfl

@[simp] lemma deltaOf_toFullState (δ : Fin n → ℝ) (y : NonAngleState n m) (j : Fin n) :
    deltaOf (toFullState δ y) j = δ j := rfl

@[simp] lemma nonAnglePart_toFullState (δ : Fin n → ℝ) (y : NonAngleState n m) :
    nonAnglePart (toFullState δ y) = y := by
  ext idx; rfl

@[simp] lemma toFullState_deltaOf_nonAnglePart (x : FullState n m) :
    toFullState (deltaOf x) (nonAnglePart x) = x := by
  ext idx; rcases idx with j | idx <;> rfl

@[simp] lemma toFullState_apply_inl (δ : Fin n → ℝ) (y : NonAngleState n m) (j : Fin n) :
    toFullState δ y (Sum.inl j) = δ j := rfl

@[simp] lemma toFullState_apply_inr (δ : Fin n → ℝ) (y : NonAngleState n m)
    (idx : NonAngleIdx n m) :
    toFullState δ y (Sum.inr idx) = y idx := rfl

@[simp] lemma toFullState_zero :
    toFullState (0 : Fin n → ℝ) (0 : NonAngleState n m) = 0 := by
  ext idx; rcases idx with j | idx <;> rfl

@[simp] lemma toFullState_add (δ₁ δ₂ : Fin n → ℝ) (y₁ y₂ : NonAngleState n m) :
    toFullState (δ₁ + δ₂) (y₁ + y₂) = toFullState δ₁ y₁ + toFullState δ₂ y₂ := by
  ext idx; rcases idx with j | idx <;> rfl

@[simp] lemma toFullState_sub (δ₁ δ₂ : Fin n → ℝ) (y₁ y₂ : NonAngleState n m) :
    toFullState (δ₁ - δ₂) (y₁ - y₂) = toFullState δ₁ y₁ - toFullState δ₂ y₂ := by
  ext idx; rcases idx with j | idx <;> rfl

@[simp] lemma toFullState_smul (r : ℝ) (δ : Fin n → ℝ) (y : NonAngleState n m) :
    toFullState (r • δ) (r • y) = r • toFullState δ y := by
  ext idx; rcases idx with j | idx <;> rfl

@[simp] lemma deltaOf_zero : deltaOf (0 : FullState n m) = 0 := rfl
@[simp] lemma deltaOf_add (x₁ x₂ : FullState n m) (j : Fin n) :
    deltaOf (x₁ + x₂) j = deltaOf x₁ j + deltaOf x₂ j := rfl
@[simp] lemma deltaOf_sub (x₁ x₂ : FullState n m) (j : Fin n) :
    deltaOf (x₁ - x₂) j = deltaOf x₁ j - deltaOf x₂ j := rfl
@[simp] lemma deltaOf_smul (r : ℝ) (x : FullState n m) (j : Fin n) :
    deltaOf (r • x) j = r * deltaOf x j := rfl

@[simp] lemma nonAnglePart_zero : nonAnglePart (0 : FullState n m) = 0 := by ext idx; rfl
@[simp] lemma nonAnglePart_add (x₁ x₂ : FullState n m) :
    nonAnglePart (x₁ + x₂) = nonAnglePart x₁ + nonAnglePart x₂ := by ext idx; rfl
@[simp] lemma nonAnglePart_sub (x₁ x₂ : FullState n m) :
    nonAnglePart (x₁ - x₂) = nonAnglePart x₁ - nonAnglePart x₂ := by ext idx; rfl
@[simp] lemma nonAnglePart_smul (r : ℝ) (x : FullState n m) :
    nonAnglePart (r • x) = r • nonAnglePart x := by ext idx; rfl

@[simp] lemma iDcNOf_add (y₁ y₂ : NonAngleState n m) (k : Fin m) :
    iDcNOf (y₁ + y₂) k = iDcNOf y₁ k + iDcNOf y₂ k := rfl
@[simp] lemma iDcNOf_sub (y₁ y₂ : NonAngleState n m) (k : Fin m) :
    iDcNOf (y₁ - y₂) k = iDcNOf y₁ k - iDcNOf y₂ k := rfl
@[simp] lemma iDcGOf_add (y₁ y₂ : NonAngleState n m) (j : Fin n) :
    iDcGOf (y₁ + y₂) j = iDcGOf y₁ j + iDcGOf y₂ j := rfl
@[simp] lemma iDcGOf_sub (y₁ y₂ : NonAngleState n m) (j : Fin n) :
    iDcGOf (y₁ - y₂) j = iDcGOf y₁ j - iDcGOf y₂ j := rfl
@[simp] lemma vDcOf_add (y₁ y₂ : NonAngleState n m) (j : Fin n) :
    vDcOf (y₁ + y₂) j = vDcOf y₁ j + vDcOf y₂ j := rfl
@[simp] lemma vDcOf_sub (y₁ y₂ : NonAngleState n m) (j : Fin n) :
    vDcOf (y₁ - y₂) j = vDcOf y₁ j - vDcOf y₂ j := rfl
@[simp] lemma iFiltOf_add (y₁ y₂ : NonAngleState n m) (j : Fin n) (a : Fin 2) :
    iFiltOf (y₁ + y₂) j a = iFiltOf y₁ j a + iFiltOf y₂ j a := rfl
@[simp] lemma iFiltOf_sub (y₁ y₂ : NonAngleState n m) (j : Fin n) (a : Fin 2) :
    iFiltOf (y₁ - y₂) j a = iFiltOf y₁ j a - iFiltOf y₂ j a := rfl
@[simp] lemma vFiltOf_add (y₁ y₂ : NonAngleState n m) (j : Fin n) (a : Fin 2) :
    vFiltOf (y₁ + y₂) j a = vFiltOf y₁ j a + vFiltOf y₂ j a := rfl
@[simp] lemma vFiltOf_sub (y₁ y₂ : NonAngleState n m) (j : Fin n) (a : Fin 2) :
    vFiltOf (y₁ - y₂) j a = vFiltOf y₁ j a - vFiltOf y₂ j a := rfl
@[simp] lemma iGridOf_add (y₁ y₂ : NonAngleState n m) (j : Fin n) (a : Fin 2) :
    iGridOf (y₁ + y₂) j a = iGridOf y₁ j a + iGridOf y₂ j a := rfl
@[simp] lemma iGridOf_sub (y₁ y₂ : NonAngleState n m) (j : Fin n) (a : Fin 2) :
    iGridOf (y₁ - y₂) j a = iGridOf y₁ j a - iGridOf y₂ j a := rfl
@[simp] lemma omegaGOf_add (y₁ y₂ : NonAngleState n m) (j : Fin n) :
    omegaGOf (y₁ + y₂) j = omegaGOf y₁ j + omegaGOf y₂ j := rfl
@[simp] lemma omegaGOf_sub (y₁ y₂ : NonAngleState n m) (j : Fin n) :
    omegaGOf (y₁ - y₂) j = omegaGOf y₁ j - omegaGOf y₂ j := rfl
@[simp] lemma TmOf_add (y₁ y₂ : NonAngleState n m) (j : Fin n) :
    TmOf (y₁ + y₂) j = TmOf y₁ j + TmOf y₂ j := rfl
@[simp] lemma TmOf_sub (y₁ y₂ : NonAngleState n m) (j : Fin n) :
    TmOf (y₁ - y₂) j = TmOf y₁ j - TmOf y₂ j := rfl

@[simp] lemma iDcNOf_mkNonAngle (iDcN : Fin m → ℝ) (iDcG vDc : Fin n → ℝ)
    (iFilt vFilt iGrid : Fin n → Fin 2 → ℝ) (omegaG Tm : Fin n → ℝ) (k : Fin m) :
    iDcNOf (mkNonAngle iDcN iDcG vDc iFilt vFilt iGrid omegaG Tm) k = iDcN k := rfl

@[simp] lemma iDcGOf_mkNonAngle (iDcN : Fin m → ℝ) (iDcG vDc : Fin n → ℝ)
    (iFilt vFilt iGrid : Fin n → Fin 2 → ℝ) (omegaG Tm : Fin n → ℝ) (j : Fin n) :
    iDcGOf (mkNonAngle iDcN iDcG vDc iFilt vFilt iGrid omegaG Tm) j = iDcG j := rfl

@[simp] lemma vDcOf_mkNonAngle (iDcN : Fin m → ℝ) (iDcG vDc : Fin n → ℝ)
    (iFilt vFilt iGrid : Fin n → Fin 2 → ℝ) (omegaG Tm : Fin n → ℝ) (j : Fin n) :
    vDcOf (mkNonAngle iDcN iDcG vDc iFilt vFilt iGrid omegaG Tm) j = vDc j := rfl

@[simp] lemma iFiltOf_mkNonAngle (iDcN : Fin m → ℝ) (iDcG vDc : Fin n → ℝ)
    (iFilt vFilt iGrid : Fin n → Fin 2 → ℝ) (omegaG Tm : Fin n → ℝ) (j : Fin n) (a : Fin 2) :
    iFiltOf (mkNonAngle iDcN iDcG vDc iFilt vFilt iGrid omegaG Tm) j a = iFilt j a := rfl

@[simp] lemma vFiltOf_mkNonAngle (iDcN : Fin m → ℝ) (iDcG vDc : Fin n → ℝ)
    (iFilt vFilt iGrid : Fin n → Fin 2 → ℝ) (omegaG Tm : Fin n → ℝ) (j : Fin n) (a : Fin 2) :
    vFiltOf (mkNonAngle iDcN iDcG vDc iFilt vFilt iGrid omegaG Tm) j a = vFilt j a := rfl

@[simp] lemma iGridOf_mkNonAngle (iDcN : Fin m → ℝ) (iDcG vDc : Fin n → ℝ)
    (iFilt vFilt iGrid : Fin n → Fin 2 → ℝ) (omegaG Tm : Fin n → ℝ) (j : Fin n) (a : Fin 2) :
    iGridOf (mkNonAngle iDcN iDcG vDc iFilt vFilt iGrid omegaG Tm) j a = iGrid j a := rfl

@[simp] lemma omegaGOf_mkNonAngle (iDcN : Fin m → ℝ) (iDcG vDc : Fin n → ℝ)
    (iFilt vFilt iGrid : Fin n → Fin 2 → ℝ) (omegaG Tm : Fin n → ℝ) (j : Fin n) :
    omegaGOf (mkNonAngle iDcN iDcG vDc iFilt vFilt iGrid omegaG Tm) j = omegaG j := rfl

@[simp] lemma TmOf_mkNonAngle (iDcN : Fin m → ℝ) (iDcG vDc : Fin n → ℝ)
    (iFilt vFilt iGrid : Fin n → Fin 2 → ℝ) (omegaG Tm : Fin n → ℝ) (j : Fin n) :
    TmOf (mkNonAngle iDcN iDcG vDc iFilt vFilt iGrid omegaG Tm) j = Tm j := rfl

/-- Decomposition of any finite sum over `NonAngleIdx n m` into its eight block sums. -/
theorem sum_nonAngleIdx_eq (g : NonAngleIdx n m → ℝ) :
    (∑ idx : NonAngleIdx n m, g idx) =
      (∑ k : Fin m, g (.iDcN k)) +
      (∑ j : Fin n, g (.iDcG j)) +
      (∑ j : Fin n, g (.vDc j)) +
      (∑ j : Fin n, ∑ a : Fin 2, g (.iFilt j a)) +
      (∑ j : Fin n, ∑ a : Fin 2, g (.vFilt j a)) +
      (∑ j : Fin n, ∑ a : Fin 2, g (.iGrid j a)) +
      (∑ j : Fin n, g (.omegaG j)) +
      (∑ j : Fin n, g (.Tm j)) := by
  let e : NonAngleIdx n m ≃ Fin m ⊕ Fin n ⊕ Fin n ⊕ (Fin n × Fin 2) ⊕
      (Fin n × Fin 2) ⊕ (Fin n × Fin 2) ⊕ Fin n ⊕ Fin n :=
    { toFun := fun idx ↦ match idx with
        | .iDcN k => Sum.inl k
        | .iDcG j => Sum.inr (Sum.inl j)
        | .vDc j => Sum.inr (Sum.inr (Sum.inl j))
        | .iFilt j a => Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, a))))
        | .vFilt j a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, a)))))
        | .iGrid j a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, a))))))
        | .omegaG j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))))
        | .Tm j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))))
      invFun := fun s ↦ match s with
        | Sum.inl k => .iDcN k
        | Sum.inr (Sum.inl j) => .iDcG j
        | Sum.inr (Sum.inr (Sum.inl j)) => .vDc j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => .iFilt q.1 q.2
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))) => .vFilt q.1 q.2
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))) => .iGrid q.1 q.2
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) => .omegaG j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))))) => .Tm j
      left_inv := fun idx ↦ by cases idx <;> rfl
      right_inv := fun s ↦ by
        rcases s with k | s; · rfl
        rcases s with j | s; · rfl
        rcases s with j | s; · rfl
        rcases s with ⟨j, a⟩ | s; · rfl
        rcases s with ⟨j, a⟩ | s; · rfl
        rcases s with ⟨j, a⟩ | s; · rfl
        rcases s with j | j <;> rfl }
  rw [Fintype.sum_equiv e g (fun s ↦ match s with
    | Sum.inl k => g (.iDcN k)
    | Sum.inr (Sum.inl j) => g (.iDcG j)
    | Sum.inr (Sum.inr (Sum.inl j)) => g (.vDc j)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => g (.iFilt q.1 q.2)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))) => g (.vFilt q.1 q.2)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))) => g (.iGrid q.1 q.2)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) => g (.omegaG j)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))))) => g (.Tm j))
    (fun idx ↦ by cases idx <;> rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  ring

/-- Block-by-block squared Euclidean norm of `y : NonAngleState n m`. -/
theorem norm_sq_nonAngleState (y : NonAngleState n m) :
    ‖y‖ ^ 2 =
      (∑ k : Fin m, (iDcNOf y k) ^ 2) +
      (∑ j : Fin n, (iDcGOf y j) ^ 2) +
      (∑ j : Fin n, (vDcOf y j) ^ 2) +
      (∑ j : Fin n, vec2SqNorm (iFiltOf y j)) +
      (∑ j : Fin n, vec2SqNorm (vFiltOf y j)) +
      (∑ j : Fin n, vec2SqNorm (iGridOf y j)) +
      (∑ j : Fin n, (omegaGOf y j) ^ 2) +
      (∑ j : Fin n, (TmOf y j) ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [sum_nonAngleIdx_eq fun idx ↦ (y idx) ^ 2]
  simp only [Fin.sum_univ_two, vec2SqNorm_apply]
  rfl

/-- Quotient projection `π : ℝ^{11n + m} → 𝕄^n × ℝ^{10n + m}` mapping each relative angle
`δ_j` modulo `4π` onto the Möbius-strip boundary circle `AddCircle (4π)`. -/
noncomputable def projectState (x : FullState n m) : StateManifold n m :=
  (fun j ↦ (deltaOf x j : AddCircle (4 * Real.pi)), nonAnglePart x)

lemma projectState_def (x : FullState n m) :
    projectState x = (fun j ↦ (deltaOf x j : AddCircle (4 * Real.pi)), nonAnglePart x) := rfl

/-- Continuous linear map extracting `nonAnglePart x` from `x : FullState n m`. -/
noncomputable def nonAnglePartCLM (n m : ℕ) : FullState n m →L[ℝ] NonAngleState n m :=
  LinearMap.toContinuousLinearMap
    { toFun := nonAnglePart
      map_add' := nonAnglePart_add
      map_smul' := fun r x ↦ nonAnglePart_smul r x }

lemma continuous_deltaOf : Continuous (fun x : FullState n m ↦ deltaOf x) :=
  continuous_pi fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FullIdx n m ↦ ℝ) (Sum.inl j)).comp
      ((WithLp.linearEquiv 2 ℝ (FullIdx n m → ℝ)).toContinuousLinearEquiv :
        FullState n m →L[ℝ] (FullIdx n m → ℝ))).continuous

lemma continuous_nonAnglePart : Continuous (fun x : FullState n m ↦ nonAnglePart x) :=
  (nonAnglePartCLM n m).continuous

lemma continuous_toFullState_uncurry :
    Continuous (fun p : (Fin n → ℝ) × NonAngleState n m ↦ toFullState p.1 p.2) := by
  let e3 : (FullIdx n m → ℝ) ≃L[ℝ] FullState n m :=
    (WithLp.linearEquiv 2 ℝ (FullIdx n m → ℝ)).symm.toContinuousLinearEquiv
  refine e3.continuous.comp (continuous_pi fun idx ↦ ?_)
  rcases idx with j | idx
  · exact (continuous_apply j).comp continuous_fst
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : NonAngleIdx n m ↦ ℝ) idx).comp
      ((WithLp.linearEquiv 2 ℝ (NonAngleIdx n m → ℝ)).toContinuousLinearEquiv :
        NonAngleState n m →L[ℝ] (NonAngleIdx n m → ℝ))).continuous.comp continuous_snd

/-- `projectState : FullState n m → StateManifold n m` is `1`-Lipschitz. -/
theorem dist_projectState_le (x₁ x₂ : FullState n m) :
    dist (projectState x₁) (projectState x₂) ≤ dist x₁ x₂ := by
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · rw [dist_pi_le_iff dist_nonneg]
    intro j
    calc dist (deltaOf x₁ j : AddCircle (4 * Real.pi))
          (deltaOf x₂ j : AddCircle (4 * Real.pi))
        = ‖((deltaOf x₁ j - deltaOf x₂ j : ℝ) : AddCircle (4 * Real.pi))‖ := by
            rw [dist_eq_norm, QuotientAddGroup.mk_sub]
      _ ≤ ‖deltaOf x₁ j - deltaOf x₂ j‖ := QuotientAddGroup.norm_mk_le_norm
      _ ≤ dist x₁ x₂ := by
          rw [Real.norm_eq_abs, dist_eq_norm]
          refine le_of_sq_le_sq ?_ (norm_nonneg _)
          rw [PiLp.norm_sq_eq_of_L2]
          have hterm : |deltaOf x₁ j - deltaOf x₂ j| ^ 2 = ‖(x₁ - x₂) (Sum.inl j)‖ ^ 2 := by
            rw [Real.norm_eq_abs, PiLp.sub_apply, deltaOf_eq, deltaOf_eq]
          rw [hterm]
          exact Finset.single_le_sum (f := fun idx : FullIdx n m ↦ ‖(x₁ - x₂) idx‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (Sum.inl j))
  · rw [dist_eq_norm, dist_eq_norm]
    change ‖nonAnglePart x₁ - nonAnglePart x₂‖ ≤ ‖x₁ - x₂‖
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2 (x := nonAnglePart x₁ - nonAnglePart x₂),
      PiLp.norm_sq_eq_of_L2 (x := x₁ - x₂), Fintype.sum_sum_type]
    have hsum : (∑ idx : NonAngleIdx n m, ‖(nonAnglePart x₁ - nonAnglePart x₂) idx‖ ^ 2) =
        ∑ idx : NonAngleIdx n m, ‖(x₁ - x₂) (Sum.inr idx)‖ ^ 2 :=
      Finset.sum_congr rfl fun idx _ ↦ rfl
    rw [hsum]
    exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) le_rfl

/-- `projectState` is continuous on `FullState n m`. -/
theorem continuous_projectState : Continuous (projectState (n := n) (m := m)) :=
  (continuous_pi fun j ↦
    (continuous_quotient_mk' : Continuous (fun t : ℝ ↦ (t : AddCircle (4 * Real.pi)))).comp
      ((continuous_apply j).comp continuous_deltaOf)).prodMk continuous_nonAnglePart

/-- Shift relative angles by integer multiples `k_j * 4π` leaving `nonAnglePart` fixed. -/
noncomputable def shiftAngle (k : Fin n → ℤ) (x : FullState n m) : FullState n m :=
  toFullState (fun j ↦ deltaOf x j + (k j : ℝ) * (4 * Real.pi)) (nonAnglePart x)

lemma shiftAngle_def (k : Fin n → ℤ) (x : FullState n m) :
    shiftAngle k x =
      toFullState (fun j ↦ deltaOf x j + (k j : ℝ) * (4 * Real.pi)) (nonAnglePart x) := rfl

@[simp] lemma deltaOf_shiftAngle (k : Fin n → ℤ) (x : FullState n m) (j : Fin n) :
    deltaOf (shiftAngle k x) j = deltaOf x j + (k j : ℝ) * (4 * Real.pi) := rfl

@[simp] lemma nonAnglePart_shiftAngle (k : Fin n → ℤ) (x : FullState n m) :
    nonAnglePart (shiftAngle k x) = nonAnglePart x := rfl

@[simp] lemma shiftAngle_zero (x : FullState n m) : shiftAngle 0 x = x := by
  ext idx
  rcases idx with j | idx
  · change deltaOf x j + ((0 : ℤ) : ℝ) * (4 * Real.pi) = x (Sum.inl j)
    simp [deltaOf_eq]
  · rfl

lemma shiftAngle_add (k₁ k₂ : Fin n → ℤ) (x : FullState n m) :
    shiftAngle k₁ (shiftAngle k₂ x) = shiftAngle (k₁ + k₂) x := by
  ext idx
  rcases idx with j | idx
  · change (deltaOf x j + (k₂ j : ℝ) * (4 * Real.pi)) + (k₁ j : ℝ) * (4 * Real.pi) =
      deltaOf x j + (((k₁ + k₂) j : ℤ) : ℝ) * (4 * Real.pi)
    simp [Pi.add_apply]; ring
  · rfl

@[simp] lemma projectState_shiftAngle (k : Fin n → ℤ) (x : FullState n m) :
    projectState (shiftAngle k x) = projectState x := by
  simp only [projectState, nonAnglePart_shiftAngle, deltaOf_shiftAngle, Prod.mk.injEq,
    and_true]
  ext j
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k j, by simp [zsmul_eq_mul]⟩

lemma dist_shiftAngle_shiftAngle (k : Fin n → ℤ) (x₁ x₂ : FullState n m) :
    dist (shiftAngle k x₁) (shiftAngle k x₂) = dist x₁ x₂ := by
  simp only [dist_eq_norm, PiLp.norm_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rcases idx with j | idx
  · change ‖(deltaOf x₁ j + (k j : ℝ) * (4 * Real.pi)) -
        (deltaOf x₂ j + (k j : ℝ) * (4 * Real.pi))‖ ^ 2 =
      ‖x₁ (Sum.inl j) - x₂ (Sum.inl j)‖ ^ 2
    rw [deltaOf_eq, deltaOf_eq, add_sub_add_right_eq_sub]
  · rfl

lemma hasDerivWithinAt_shiftAngle (k : Fin n → ℤ) {γ : ℝ → FullState n m} {v : FullState n m}
    {s : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ v s t) :
    HasDerivWithinAt (fun r ↦ shiftAngle k (γ r)) v s t := by
  have heq : (fun r ↦ shiftAngle k (γ r)) =
      fun r ↦ γ r + toFullState (fun j ↦ (k j : ℝ) * (4 * Real.pi)) 0 := by
    ext r idx
    rcases idx with j | idx
    · simp [shiftAngle, deltaOf_eq]
    · simp [shiftAngle, nonAnglePart_apply]
  rw [heq]
  simpa using hγ.add_const (toFullState (fun j ↦ (k j : ℝ) * (4 * Real.pi)) 0)

lemma hasDerivAt_shiftAngle (k : Fin n → ℤ) {γ : ℝ → FullState n m} {v : FullState n m} {t : ℝ}
    (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun r ↦ shiftAngle k (γ r)) v t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_shiftAngle k hγ.hasDerivWithinAt

/-- Two lifted states project to the same manifold state iff their non-angle parts agree and their
angles differ by integer multiples of `4π`. -/
theorem projectState_eq_iff (x₁ x₂ : FullState n m) :
    projectState x₁ = projectState x₂ ↔
      nonAnglePart x₁ = nonAnglePart x₂ ∧
        ∀ j : Fin n, ∃ k : ℤ, deltaOf x₁ j - deltaOf x₂ j = (k : ℝ) * (4 * Real.pi) := by
  simp only [projectState, Prod.mk.injEq]
  constructor
  · rintro ⟨hδ, hy⟩
    refine ⟨hy, fun j ↦ ?_⟩
    have hj : (deltaOf x₁ j : AddCircle (4 * Real.pi)) = (deltaOf x₂ j : AddCircle (4 * Real.pi)) :=
      congrFun hδ j
    rw [QuotientAddGroup.eq_iff_sub_mem] at hj
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hj
    exact ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩
  · rintro ⟨hy, hδ⟩
    refine ⟨funext fun j ↦ ?_, hy⟩
    obtain ⟨k, hk⟩ := hδ j
    rw [QuotientAddGroup.eq_iff_sub_mem]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩

theorem projectState_eq_iff_exists_shiftAngle (x₁ x₂ : FullState n m) :
    projectState x₁ = projectState x₂ ↔ ∃ k : Fin n → ℤ, x₁ = shiftAngle k x₂ := by
  rw [projectState_eq_iff]
  constructor
  · rintro ⟨hy, hδ⟩
    choose k hk using hδ
    refine ⟨k, ?_⟩
    ext idx
    rcases idx with j | idx
    · change deltaOf x₁ j = deltaOf x₂ j + (k j : ℝ) * (4 * Real.pi)
      linarith [hk j]
    · exact congrFun (congrArg WithLp.ofLp hy) idx
  · rintro ⟨k, rfl⟩
    exact ⟨rfl, fun j ↦ ⟨k j, by simp [deltaOf_shiftAngle]⟩⟩

end StateAccessors

/-! ### 2. Grid Parameters and Building Blocks -/

/-- Complete physical and hybrid-angle-control parameters for a hybrid AC/DC power grid with
`n` non-synchronous AC grids / interlinking converters and `m` DC transmission lines. -/
structure HybridGrid (n m : ℕ) where
  /-- COI moment of inertia constants `J_j > 0`. -/
  J : Fin n → ℝ
  hJ : ∀ j, 0 < J j
  /-- COI friction damping constants `D_{f,j} > 0`. -/
  Df : Fin n → ℝ
  hDf : ∀ j, 0 < Df j
  /-- COI damper winding damping constants `D_{d,j} > 0`. -/
  Dd : Fin n → ℝ
  hDd : ∀ j, 0 < Dd j
  /-- Aggregated turbine time constants `τ_{g,j} > 0`. -/
  tauG : Fin n → ℝ
  htauG : ∀ j, 0 < tauG j
  /-- Governor proportional control gains `κ_{g,j} > 0`. -/
  kappaG : Fin n → ℝ
  hkappaG : ∀ j, 0 < kappaG j
  /-- Reference mechanical torque inputs `T_{r,j}`. -/
  Tr : Fin n → ℝ
  /-- Nominal angular frequencies `ω_{r,j} > 0` of the AC grids. -/
  omegaR : Fin n → ℝ
  homegaR : ∀ j, 0 < omegaR j
  /-- Stiff COI voltage constants `b_j > 0`. -/
  b : Fin n → ℝ
  hb : ∀ j, 0 < b j
  /-- AC transmission line inductances `L_{g,j} > 0`. -/
  Lg : Fin n → ℝ
  hLg : ∀ j, 0 < Lg j
  /-- AC transmission line resistances `R_{g,j} > 0`. -/
  Rg : Fin n → ℝ
  hRg : ∀ j, 0 < Rg j
  /-- First-order DC generation time constants `τ_{dc,j} > 0`. -/
  tauDc : Fin n → ℝ
  htauDc : ∀ j, 0 < tauDc j
  /-- Proportional DC voltage control gains `κ_{dc,j} > 0`. -/
  kappaDc : Fin n → ℝ
  hkappaDc : ∀ j, 0 < kappaDc j
  /-- Reference DC currents `i_{dc,r,j}`. -/
  iDcR : Fin n → ℝ
  /-- Reference DC voltages `v_{dc,r,j}`. -/
  vDcR : Fin n → ℝ
  /-- DC-link capacitances `C_{dc,j} > 0`. -/
  Cdc : Fin n → ℝ
  hCdc : ∀ j, 0 < Cdc j
  /-- Nodal DC conductances `G_{dc,j} > 0`. -/
  Gdc : Fin n → ℝ
  hGdc : ∀ j, 0 < Gdc j
  /-- ILC modulation signal magnitudes `μ_j ∈ [0, 1/2]`. -/
  mu : Fin n → ℝ
  hmu_nonneg : ∀ j, 0 ≤ mu j
  hmu_le : ∀ j, mu j ≤ 1 / 2
  /-- ILC output filter inductances `L_j > 0`. -/
  L : Fin n → ℝ
  hL : ∀ j, 0 < L j
  /-- ILC output filter resistances `R_j > 0`. -/
  R : Fin n → ℝ
  hR : ∀ j, 0 < R j
  /-- ILC output filter capacitances `C_j > 0`. -/
  C : Fin n → ℝ
  hC : ∀ j, 0 < C j
  /-- ILC output filter conductances `G_j > 0`. -/
  G : Fin n → ℝ
  hG : ∀ j, 0 < G j
  /-- DC transmission line inductances `L_{dc,k} > 0`. -/
  Ldc : Fin m → ℝ
  hLdc : ∀ k, 0 < Ldc k
  /-- DC transmission line resistances `R_{dc,k} > 0`. -/
  Rdc : Fin m → ℝ
  hRdc : ∀ k, 0 < Rdc k
  /-- Signed incidence matrix `B ∈ ℝ^{n × m}` of the directed DC network graph. -/
  B : Matrix (Fin n) (Fin m) ℝ
  /-- HAC DC voltage gains `η_j > 0`. -/
  eta : Fin n → ℝ
  heta : ∀ j, 0 < eta j
  /-- HAC AC angle gains `γ_j > 0`. -/
  gamma : Fin n → ℝ
  hgamma : ∀ j, 0 < gamma j
  /-- Reference relative ILC–COI angles `δ_{r,j}`. -/
  deltaR : Fin n → ℝ

namespace HybridGrid

variable {n m : ℕ} (p : HybridGrid n m)

/-- Combined COI damping constant `D_j = D_{f,j} + D_{d,j}`. -/
def D (j : Fin n) : ℝ := p.Df j + p.Dd j

lemma D_def (j : Fin n) : p.D j = p.Df j + p.Dd j := rfl

lemma D_pos (j : Fin n) : 0 < p.D j := add_pos (p.hDf j) (p.hDd j)

end HybridGrid

/-- The `π/2` 2D rotation matrix `J_2 = [[0, -1], [1, 0]]`. -/
def J2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | 0, 1 => -1
    | 1, 0 => 1
    | _, _ => 0

@[simp] lemma J2_zero_zero : J2 0 0 = 0 := rfl
@[simp] lemma J2_zero_one : J2 0 1 = -1 := rfl
@[simp] lemma J2_one_zero : J2 1 0 = 1 := rfl
@[simp] lemma J2_one_one : J2 1 1 = 0 := rfl

@[simp] lemma J2_mulVec_zero (v : Fin 2 → ℝ) : (J2 *ᵥ v) 0 = -v 1 := by
  simp [J2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] lemma J2_mulVec_one (v : Fin 2 → ℝ) : (J2 *ᵥ v) 1 = v 0 := by
  simp [J2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] lemma J2_apply_fin (a b : Fin 2) :
    J2 a b = if a = 0 then (if b = 0 then 0 else -1) else (if b = 0 then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Skew-symmetry of `J_2`: `vᵀ (J_2 v) = 0`. -/
lemma dotProduct_J2_mulVec (v : Fin 2 → ℝ) : v ⬝ᵥ (J2 *ᵥ v) = 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Unit rotation vector `r(θ) = (cos θ, sin θ)`. -/
noncomputable def rotVec (θ : ℝ) : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]

lemma rotVec_def (θ : ℝ) : rotVec θ = ![Real.cos θ, Real.sin θ] := rfl

@[simp] lemma rotVec_zero_idx (θ : ℝ) : rotVec θ 0 = Real.cos θ := rfl
@[simp] lemma rotVec_one_idx (θ : ℝ) : rotVec θ 1 = Real.sin θ := rfl

@[simp] lemma rotVec_zero : rotVec 0 = ![1, 0] := by
  ext a; fin_cases a <;> simp [rotVec]

@[simp] lemma rotVec_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    rotVec (θ + (k : ℝ) * (2 * Real.pi)) = rotVec θ := by
  ext a; fin_cases a <;> simp [rotVec, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

@[simp] lemma rotVec_add_two_pi (θ : ℝ) : rotVec (θ + 2 * Real.pi) = rotVec θ := by
  simpa using rotVec_add_int_mul_two_pi θ 1

@[simp] lemma rotVec_add_four_pi (θ : ℝ) : rotVec (θ + 4 * Real.pi) = rotVec θ := by
  rw [show θ + 4 * Real.pi = (θ + 2 * Real.pi) + 2 * Real.pi by ring,
    rotVec_add_two_pi, rotVec_add_two_pi]

lemma dotProduct_rotVec_self (θ : ℝ) : rotVec θ ⬝ᵥ rotVec θ = 1 := by
  simp [rotVec, dotProduct, Fin.sum_univ_two]
  simpa [sq] using Real.cos_sq_add_sin_sq θ

/-- Converter `j` modulation vector `m_j(δ_j) = μ_j r(δ_j) ∈ ℝ^2`. -/
noncomputable def modVec {n m : ℕ} (p : HybridGrid n m) (j : Fin n) (θ : ℝ) : Fin 2 → ℝ :=
  fun a ↦ p.mu j * rotVec θ a

lemma modVec_def {n m : ℕ} (p : HybridGrid n m) (j : Fin n) (θ : ℝ) :
    modVec p j θ = fun a ↦ p.mu j * rotVec θ a := rfl

@[simp] lemma modVec_apply {n m : ℕ} (p : HybridGrid n m) (j : Fin n) (θ : ℝ) (a : Fin 2) :
    modVec p j θ a = p.mu j * rotVec θ a := rfl

@[simp] lemma modVec_add_int_mul_two_pi {n m : ℕ} (p : HybridGrid n m) (j : Fin n) (θ : ℝ)
    (k : ℤ) : modVec p j (θ + (k : ℝ) * (2 * Real.pi)) = modVec p j θ := by
  ext a; simp [modVec]

@[simp] lemma modVec_add_two_pi {n m : ℕ} (p : HybridGrid n m) (j : Fin n) (θ : ℝ) :
    modVec p j (θ + 2 * Real.pi) = modVec p j θ := by
  ext a; simp [modVec]

/-- Grid `j` Park-transformed voltage vector `ψ_j = b_j r(0) = (b_j, 0) ∈ ℝ^2`. -/
def psiVec {n m : ℕ} (p : HybridGrid n m) (j : Fin n) : Fin 2 → ℝ :=
  ![p.b j, 0]

lemma psiVec_def {n m : ℕ} (p : HybridGrid n m) (j : Fin n) :
    psiVec p j = ![p.b j, 0] := rfl

@[simp] lemma psiVec_zero {n m : ℕ} (p : HybridGrid n m) (j : Fin n) : psiVec p j 0 = p.b j := rfl
@[simp] lemma psiVec_one {n m : ℕ} (p : HybridGrid n m) (j : Fin n) : psiVec p j 1 = 0 := rfl

/-! ### 3. Three-Phase Park Transformation Identity (eqs (5)–(6)) -/

/-- Three-phase Park-to-`dq` transformation (amplitude-invariant scaling `2 / 3`): maps balanced
three-phase vector `(x_a, x_b, x_c)` aligned with angle `θ` to `dq`-vector `(x_d, x_q)`. -/
noncomputable def abcToDq (θ : ℝ) (v : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![ (2 / 3) * (v 0 * Real.sin θ + v 1 * Real.sin (θ - 2 * Real.pi / 3) +
        v 2 * Real.sin (θ - 4 * Real.pi / 3)),
     (2 / 3) * (v 0 * Real.cos θ + v 1 * Real.cos (θ - 2 * Real.pi / 3) +
        v 2 * Real.cos (θ - 4 * Real.pi / 3)) ]

/-- Stiff three-phase COI voltage `v_{g,abc,j}` from Eq. (6). -/
noncomputable def coiThreePhaseVoltage {n m : ℕ} (p : HybridGrid n m) (j : Fin n) (θ ω : ℝ) :
    Fin 3 → ℝ :=
  fun k ↦ match k with
    | 0 => p.b j * ω * Real.sin θ
    | 1 => p.b j * ω * Real.sin (θ - 2 * Real.pi / 3)
    | 2 => p.b j * ω * Real.sin (θ - 4 * Real.pi / 3)

private lemma three_phase_trig_sums (θ : ℝ) :
    (Real.sin θ ^ 2 + Real.sin (θ - 2 * Real.pi / 3) ^ 2 +
        Real.sin (θ - 4 * Real.pi / 3) ^ 2 = 3 / 2) ∧
    (Real.cos θ ^ 2 + Real.cos (θ - 2 * Real.pi / 3) ^ 2 +
        Real.cos (θ - 4 * Real.pi / 3) ^ 2 = 3 / 2) ∧
    (Real.sin θ * Real.cos θ +
        Real.sin (θ - 2 * Real.pi / 3) * Real.cos (θ - 2 * Real.pi / 3) +
        Real.sin (θ - 4 * Real.pi / 3) * Real.cos (θ - 4 * Real.pi / 3) = 0) := by
  have hc43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = (Real.pi / 3) + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]; ring
  have hs43 : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
    rw [show 4 * Real.pi / 3 = (Real.pi / 3) + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]; ring
  have hc83 : Real.cos (8 * Real.pi / 3) = -1 / 2 := by
    rw [show 8 * Real.pi / 3 = (2 * Real.pi / 3) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hs83 : Real.sin (8 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 8 * Real.pi / 3 = (2 * Real.pi / 3) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hsin2 : Real.sin θ ^ 2 + Real.sin (θ - 2 * Real.pi / 3) ^ 2 +
      Real.sin (θ - 4 * Real.pi / 3) ^ 2 = 3 / 2 := by
    have h1 : Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
      have := Real.cos_two_mul θ; have := Real.cos_sq_add_sin_sq θ; linarith
    have h2 : Real.sin (θ - 2 * Real.pi / 3) ^ 2 =
        (1 - Real.cos (2 * (θ - 2 * Real.pi / 3))) / 2 := by
      have := Real.cos_two_mul (θ - 2 * Real.pi / 3)
      have := Real.cos_sq_add_sin_sq (θ - 2 * Real.pi / 3); linarith
    have h3 : Real.sin (θ - 4 * Real.pi / 3) ^ 2 =
        (1 - Real.cos (2 * (θ - 4 * Real.pi / 3))) / 2 := by
      have := Real.cos_two_mul (θ - 4 * Real.pi / 3)
      have := Real.cos_sq_add_sin_sq (θ - 4 * Real.pi / 3); linarith
    have hcos_sum : Real.cos (2 * θ) + Real.cos (2 * (θ - 2 * Real.pi / 3)) +
        Real.cos (2 * (θ - 4 * Real.pi / 3)) = 0 := by
      have ha : 2 * (θ - 2 * Real.pi / 3) = 2 * θ - 4 * Real.pi / 3 := by ring
      have hb : 2 * (θ - 4 * Real.pi / 3) = 2 * θ - 8 * Real.pi / 3 := by ring
      rw [ha, hb, Real.cos_sub, Real.cos_sub, hc43, hs43, hc83, hs83]
      ring
    linarith
  have hcos2 : Real.cos θ ^ 2 + Real.cos (θ - 2 * Real.pi / 3) ^ 2 +
      Real.cos (θ - 4 * Real.pi / 3) ^ 2 = 3 / 2 := by
    have h1 := Real.cos_sq_add_sin_sq θ
    have h2 := Real.cos_sq_add_sin_sq (θ - 2 * Real.pi / 3)
    have h3 := Real.cos_sq_add_sin_sq (θ - 4 * Real.pi / 3)
    linarith
  have hsincos : Real.sin θ * Real.cos θ +
      Real.sin (θ - 2 * Real.pi / 3) * Real.cos (θ - 2 * Real.pi / 3) +
      Real.sin (θ - 4 * Real.pi / 3) * Real.cos (θ - 4 * Real.pi / 3) = 0 := by
    have hsin_sum : Real.sin (2 * θ) + Real.sin (2 * (θ - 2 * Real.pi / 3)) +
        Real.sin (2 * (θ - 4 * Real.pi / 3)) = 0 := by
      have ha : 2 * (θ - 2 * Real.pi / 3) = 2 * θ - 4 * Real.pi / 3 := by ring
      have hb : 2 * (θ - 4 * Real.pi / 3) = 2 * θ - 8 * Real.pi / 3 := by ring
      rw [ha, hb, Real.sin_sub, Real.sin_sub, hc43, hs43, hc83, hs83]
      ring
    have h1 := Real.sin_two_mul θ
    have h2 := Real.sin_two_mul (θ - 2 * Real.pi / 3)
    have h3 := Real.sin_two_mul (θ - 4 * Real.pi / 3)
    linarith
  exact ⟨hsin2, hcos2, hsincos⟩

/-- Inverse balanced `dq`-to-`abc` three-phase transformation matching `abcToDq`. -/
noncomputable def dqToAbc (θ : ℝ) (v : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![ v 0 * Real.sin θ + v 1 * Real.cos θ,
     v 0 * Real.sin (θ - 2 * Real.pi / 3) + v 1 * Real.cos (θ - 2 * Real.pi / 3),
     v 0 * Real.sin (θ - 4 * Real.pi / 3) + v 1 * Real.cos (θ - 4 * Real.pi / 3) ]

/-- `abcToDq θ` is left inverse to `dqToAbc θ`. -/
theorem abcToDq_dqToAbc (θ : ℝ) (v : Fin 2 → ℝ) :
    abcToDq θ (dqToAbc θ v) = v := by
  obtain ⟨hsin2, hcos2, hsincos⟩ := three_phase_trig_sums θ
  ext a
  fin_cases a
  · dsimp [abcToDq, dqToAbc]
    linear_combination (2 / 3) * v 0 * hsin2 + (2 / 3) * v 1 * hsincos
  · dsimp [abcToDq, dqToAbc]
    linear_combination (2 / 3) * v 1 * hcos2 + (2 / 3) * v 0 * hsincos

/-- Under Eq. (6), transforming the balanced three-phase COI voltage
`v_{g,abc,j}` to the `dq`-frame aligned with `θ` produces `b_j ω (1, 0) = ψ_j ω`. -/
theorem coiThreePhase_voltage_dq {n m : ℕ} (p : HybridGrid n m) (j : Fin n) (θ ω : ℝ) :
    abcToDq θ (coiThreePhaseVoltage p j θ ω) = fun a ↦ p.b j * ω * rotVec 0 a := by
  obtain ⟨hsin2, -, hsincos⟩ := three_phase_trig_sums θ
  ext a
  fin_cases a
  · dsimp [abcToDq, coiThreePhaseVoltage, rotVec]
    rw [Real.cos_zero]
    linear_combination (2 / 3) * p.b j * ω * hsin2
  · dsimp [abcToDq, coiThreePhaseVoltage, rotVec]
    rw [Real.sin_zero]
    linear_combination (2 / 3) * p.b j * ω * hsincos

/-- Under Eq. (6) and Eq. (7), the amplitude-invariant
`(2 / 3)` inner product of the stiff COI three-phase voltage and balanced phase current
`dqToAbc θ i_{g,j}` equals `ω (ψ_j ⬝ᵥ i_{g,j})`. -/
theorem coiThreePhase_torque_dq {n m : ℕ} (p : HybridGrid n m) (j : Fin n) (θ ω : ℝ)
    (iGrid : Fin 2 → ℝ) :
    (2 / 3 : ℝ) * (coiThreePhaseVoltage p j θ ω ⬝ᵥ dqToAbc θ iGrid) =
      ω * (psiVec p j ⬝ᵥ iGrid) := by
  obtain ⟨hsin2, -, hsincos⟩ := three_phase_trig_sums θ
  simp only [dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, coiThreePhaseVoltage, dqToAbc,
    psiVec_zero, psiVec_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (2 / 3) * p.b j * ω * iGrid 0 * hsin2 +
    (2 / 3) * p.b j * ω * iGrid 1 * hsincos

/-! ### 4. Closed-Loop Vector Field `f(x)` and `K^{-1} f(x)` (eq (7)) -/

namespace HybridGrid

section VectorField

variable {n m : ℕ}

/-- Unscaled closed-loop right-hand side `f(x)` from Eq. (8). -/
noncomputable def f (p : HybridGrid n m) (x : FullState n m) : FullState n m :=
  let δ := deltaOf x
  let y := nonAnglePart x
  let iDcN := iDcNOf y
  let iDcG := iDcGOf y
  let vDc := vDcOf y
  let iFilt := iFiltOf y
  let vFilt := vFiltOf y
  let iGrid := iGridOf y
  let ω := omegaGOf y
  let Tm := TmOf y
  toFullState
    (fun j ↦ p.omegaR j + p.eta j * (vDc j - p.vDcR j) -
        p.gamma j * Real.sin ((δ j - p.deltaR j) / 2) - ω j)
    (mkNonAngle
      (fun k ↦ -((p.Bᵀ *ᵥ vDc) k) - p.Rdc k * iDcN k)
      (fun j ↦ p.iDcR j - p.kappaDc j * (vDc j - p.vDcR j) - iDcG j)
      (fun j ↦ iDcG j + (p.B *ᵥ iDcN) j - p.Gdc j * vDc j -
        (modVec p j (δ j) ⬝ᵥ iFilt j))
      (fun j a ↦ modVec p j (δ j) a * vDc j -
        (p.R j * iFilt j a - p.L j * ω j * (J2 *ᵥ iFilt j) a) - vFilt j a)
      (fun j a ↦ iFilt j a -
        (p.G j * vFilt j a - p.C j * ω j * (J2 *ᵥ vFilt j) a) - iGrid j a)
      (fun j a ↦ vFilt j a -
        (p.Rg j * iGrid j a - p.Lg j * ω j * (J2 *ᵥ iGrid j) a) - psiVec p j a * ω j)
      (fun j ↦ Tm j - p.Df j * ω j - p.Dd j * (ω j - p.omegaR j) +
        (psiVec p j ⬝ᵥ iGrid j))
      (fun j ↦ p.Tr j - p.kappaG j * (ω j - p.omegaR j) - Tm j))

/-- Diagonal inverse inertia/capacitance operator `K^{-1}` from Eq. (8) as a
continuous linear map on `FullState n m`. -/
noncomputable def KInvCLM (p : HybridGrid n m) : FullState n m →L[ℝ] FullState n m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ toFullState (deltaOf x)
        (mkNonAngle
          (fun k ↦ (p.Ldc k)⁻¹ * iDcNOf (nonAnglePart x) k)
          (fun j ↦ (p.tauDc j)⁻¹ * iDcGOf (nonAnglePart x) j)
          (fun j ↦ (p.Cdc j)⁻¹ * vDcOf (nonAnglePart x) j)
          (fun j a ↦ (p.L j)⁻¹ * iFiltOf (nonAnglePart x) j a)
          (fun j a ↦ (p.C j)⁻¹ * vFiltOf (nonAnglePart x) j a)
          (fun j a ↦ (p.Lg j)⁻¹ * iGridOf (nonAnglePart x) j a)
          (fun j ↦ (p.J j)⁻¹ * omegaGOf (nonAnglePart x) j)
          (fun j ↦ (p.tauG j)⁻¹ * TmOf (nonAnglePart x) j))
      map_add' := fun x₁ x₂ ↦ by
        ext idx
        rcases idx with j | idx
        · rfl
        · cases idx <;> simp [toFullState, mkNonAngle, deltaOf, nonAnglePart,
            iDcNOf, iDcGOf, vDcOf, iFiltOf, vFiltOf, iGridOf, omegaGOf, TmOf] <;> ring
      map_smul' := fun r x ↦ by
        ext idx
        rcases idx with j | idx
        · rfl
        · cases idx <;> simp [toFullState, mkNonAngle, deltaOf, nonAnglePart,
            iDcNOf, iDcGOf, vDcOf, iFiltOf, vFiltOf, iGridOf, omegaGOf, TmOf] <;> ring }

/-- Closed-loop ODE vector field `K^{-1} f(x)` from Eq. (8). -/
noncomputable def vectorField (p : HybridGrid n m) (x : FullState n m) : FullState n m :=
  p.KInvCLM (p.f x)

lemma vectorField_def (p : HybridGrid n m) (x : FullState n m) :
    p.vectorField x = p.KInvCLM (p.f x) := rfl

lemma f_apply_inl (p : HybridGrid n m) (x : FullState n m) (j : Fin n) :
    p.f x (Sum.inl j) = p.omegaR j + p.eta j * (vDcOf (nonAnglePart x) j - p.vDcR j) -
      p.gamma j * Real.sin ((deltaOf x j - p.deltaR j) / 2) - omegaGOf (nonAnglePart x) j := rfl

lemma f_apply_iDcN (p : HybridGrid n m) (x : FullState n m) (k : Fin m) :
    p.f x (Sum.inr (.iDcN k)) =
      -((p.Bᵀ *ᵥ vDcOf (nonAnglePart x)) k) - p.Rdc k * iDcNOf (nonAnglePart x) k := rfl

lemma f_apply_iDcG (p : HybridGrid n m) (x : FullState n m) (j : Fin n) :
    p.f x (Sum.inr (.iDcG j)) =
      p.iDcR j - p.kappaDc j * (vDcOf (nonAnglePart x) j - p.vDcR j) -
        iDcGOf (nonAnglePart x) j := rfl

lemma f_apply_vDc (p : HybridGrid n m) (x : FullState n m) (j : Fin n) :
    p.f x (Sum.inr (.vDc j)) =
      iDcGOf (nonAnglePart x) j + (p.B *ᵥ iDcNOf (nonAnglePart x)) j -
        p.Gdc j * vDcOf (nonAnglePart x) j -
        (modVec p j (deltaOf x j) ⬝ᵥ iFiltOf (nonAnglePart x) j) := rfl

lemma f_apply_iFilt (p : HybridGrid n m) (x : FullState n m) (j : Fin n) (a : Fin 2) :
    p.f x (Sum.inr (.iFilt j a)) =
      modVec p j (deltaOf x j) a * vDcOf (nonAnglePart x) j -
        (p.R j * iFiltOf (nonAnglePart x) j a -
          p.L j * omegaGOf (nonAnglePart x) j * (J2 *ᵥ iFiltOf (nonAnglePart x) j) a) -
        vFiltOf (nonAnglePart x) j a := rfl

lemma f_apply_vFilt (p : HybridGrid n m) (x : FullState n m) (j : Fin n) (a : Fin 2) :
    p.f x (Sum.inr (.vFilt j a)) =
      iFiltOf (nonAnglePart x) j a -
        (p.G j * vFiltOf (nonAnglePart x) j a -
          p.C j * omegaGOf (nonAnglePart x) j * (J2 *ᵥ vFiltOf (nonAnglePart x) j) a) -
        iGridOf (nonAnglePart x) j a := rfl

lemma f_apply_iGrid (p : HybridGrid n m) (x : FullState n m) (j : Fin n) (a : Fin 2) :
    p.f x (Sum.inr (.iGrid j a)) =
      vFiltOf (nonAnglePart x) j a -
        (p.Rg j * iGridOf (nonAnglePart x) j a -
          p.Lg j * omegaGOf (nonAnglePart x) j * (J2 *ᵥ iGridOf (nonAnglePart x) j) a) -
        psiVec p j a * omegaGOf (nonAnglePart x) j := rfl

lemma f_apply_omegaG (p : HybridGrid n m) (x : FullState n m) (j : Fin n) :
    p.f x (Sum.inr (.omegaG j)) =
      TmOf (nonAnglePart x) j - p.Df j * omegaGOf (nonAnglePart x) j -
        p.Dd j * (omegaGOf (nonAnglePart x) j - p.omegaR j) +
        (psiVec p j ⬝ᵥ iGridOf (nonAnglePart x) j) := rfl

lemma f_apply_Tm (p : HybridGrid n m) (x : FullState n m) (j : Fin n) :
    p.f x (Sum.inr (.Tm j)) =
      p.Tr j - p.kappaG j * (omegaGOf (nonAnglePart x) j - p.omegaR j) -
        TmOf (nonAnglePart x) j := rfl

lemma KInvCLM_apply_inl (p : HybridGrid n m) (x : FullState n m) (j : Fin n) :
    p.KInvCLM x (Sum.inl j) = x (Sum.inl j) := rfl

lemma KInvCLM_apply_iDcN (p : HybridGrid n m) (x : FullState n m) (k : Fin m) :
    p.KInvCLM x (Sum.inr (.iDcN k)) = (p.Ldc k)⁻¹ * x (Sum.inr (.iDcN k)) := rfl

lemma KInvCLM_apply_iDcG (p : HybridGrid n m) (x : FullState n m) (j : Fin n) :
    p.KInvCLM x (Sum.inr (.iDcG j)) = (p.tauDc j)⁻¹ * x (Sum.inr (.iDcG j)) := rfl

lemma KInvCLM_apply_vDc (p : HybridGrid n m) (x : FullState n m) (j : Fin n) :
    p.KInvCLM x (Sum.inr (.vDc j)) = (p.Cdc j)⁻¹ * x (Sum.inr (.vDc j)) := rfl

lemma KInvCLM_apply_iFilt (p : HybridGrid n m) (x : FullState n m) (j : Fin n) (a : Fin 2) :
    p.KInvCLM x (Sum.inr (.iFilt j a)) = (p.L j)⁻¹ * x (Sum.inr (.iFilt j a)) := rfl

lemma KInvCLM_apply_vFilt (p : HybridGrid n m) (x : FullState n m) (j : Fin n) (a : Fin 2) :
    p.KInvCLM x (Sum.inr (.vFilt j a)) = (p.C j)⁻¹ * x (Sum.inr (.vFilt j a)) := rfl

lemma KInvCLM_apply_iGrid (p : HybridGrid n m) (x : FullState n m) (j : Fin n) (a : Fin 2) :
    p.KInvCLM x (Sum.inr (.iGrid j a)) = (p.Lg j)⁻¹ * x (Sum.inr (.iGrid j a)) := rfl

lemma KInvCLM_apply_omegaG (p : HybridGrid n m) (x : FullState n m) (j : Fin n) :
    p.KInvCLM x (Sum.inr (.omegaG j)) = (p.J j)⁻¹ * x (Sum.inr (.omegaG j)) := rfl

lemma KInvCLM_apply_Tm (p : HybridGrid n m) (x : FullState n m) (j : Fin n) :
    p.KInvCLM x (Sum.inr (.Tm j)) = (p.tauG j)⁻¹ * x (Sum.inr (.Tm j)) := rfl

lemma vectorField_apply_inl (p : HybridGrid n m) (x : FullState n m) (j : Fin n) :
    p.vectorField x (Sum.inl j) = p.f x (Sum.inl j) := rfl

lemma vectorField_apply_iDcN (p : HybridGrid n m) (x : FullState n m) (k : Fin m) :
    p.vectorField x (Sum.inr (.iDcN k)) = (p.Ldc k)⁻¹ * p.f x (Sum.inr (.iDcN k)) := rfl

lemma vectorField_apply_iDcG (p : HybridGrid n m) (x : FullState n m) (j : Fin n) :
    p.vectorField x (Sum.inr (.iDcG j)) = (p.tauDc j)⁻¹ * p.f x (Sum.inr (.iDcG j)) := rfl

lemma vectorField_apply_vDc (p : HybridGrid n m) (x : FullState n m) (j : Fin n) :
    p.vectorField x (Sum.inr (.vDc j)) = (p.Cdc j)⁻¹ * p.f x (Sum.inr (.vDc j)) := rfl

lemma vectorField_apply_iFilt (p : HybridGrid n m) (x : FullState n m) (j : Fin n) (a : Fin 2) :
    p.vectorField x (Sum.inr (.iFilt j a)) = (p.L j)⁻¹ * p.f x (Sum.inr (.iFilt j a)) := rfl

lemma vectorField_apply_vFilt (p : HybridGrid n m) (x : FullState n m) (j : Fin n) (a : Fin 2) :
    p.vectorField x (Sum.inr (.vFilt j a)) = (p.C j)⁻¹ * p.f x (Sum.inr (.vFilt j a)) := rfl

lemma vectorField_apply_iGrid (p : HybridGrid n m) (x : FullState n m) (j : Fin n) (a : Fin 2) :
    p.vectorField x (Sum.inr (.iGrid j a)) = (p.Lg j)⁻¹ * p.f x (Sum.inr (.iGrid j a)) := rfl

lemma vectorField_apply_omegaG (p : HybridGrid n m) (x : FullState n m) (j : Fin n) :
    p.vectorField x (Sum.inr (.omegaG j)) = (p.J j)⁻¹ * p.f x (Sum.inr (.omegaG j)) := rfl

lemma vectorField_apply_Tm (p : HybridGrid n m) (x : FullState n m) (j : Fin n) :
    p.vectorField x (Sum.inr (.Tm j)) = (p.tauG j)⁻¹ * p.f x (Sum.inr (.Tm j)) := rfl

theorem KInvCLM_injective (p : HybridGrid n m) : Function.Injective p.KInvCLM := by
  intro x₁ x₂ h
  ext idx
  have hidx := congrFun (congrArg WithLp.ofLp h) idx
  rcases idx with j | idx
  · exact hidx
  · cases idx with
    | iDcN k => exact mul_left_cancel₀ (inv_ne_zero (p.hLdc k).ne') hidx
    | iDcG j => exact mul_left_cancel₀ (inv_ne_zero (p.htauDc j).ne') hidx
    | vDc j => exact mul_left_cancel₀ (inv_ne_zero (p.hCdc j).ne') hidx
    | iFilt j a => exact mul_left_cancel₀ (inv_ne_zero (p.hL j).ne') hidx
    | vFilt j a => exact mul_left_cancel₀ (inv_ne_zero (p.hC j).ne') hidx
    | iGrid j a => exact mul_left_cancel₀ (inv_ne_zero (p.hLg j).ne') hidx
    | omegaG j => exact mul_left_cancel₀ (inv_ne_zero (p.hJ j).ne') hidx
    | Tm j => exact mul_left_cancel₀ (inv_ne_zero (p.htauG j).ne') hidx

/-- An equilibrium `K^{-1} f(x) = 0` is equivalent to `f(x) = 0`. -/
@[simp] theorem vectorField_eq_zero_iff (p : HybridGrid n m) (x : FullState n m) :
    p.vectorField x = 0 ↔ p.f x = 0 := by
  refine ⟨fun h ↦ p.KInvCLM_injective (h.trans (map_zero p.KInvCLM).symm),
    fun h ↦ by simp [vectorField, h]⟩

/-- The vector field `f` (and hence `K^{-1} f`) is `4π`-periodic in every relative angle `δ_j`. -/
theorem f_periodic_delta (p : HybridGrid n m) (x : FullState n m) (k : Fin n → ℤ) :
    p.f (toFullState (fun j ↦ deltaOf x j + (k j : ℝ) * (4 * Real.pi)) (nonAnglePart x)) =
      p.f x := by
  have hsin : ∀ j : Fin n, Real.sin ((deltaOf x j + (k j : ℝ) * (4 * Real.pi) - p.deltaR j) / 2) =
      Real.sin ((deltaOf x j - p.deltaR j) / 2) := fun j ↦ by
    have hshift : (deltaOf x j + (k j : ℝ) * (4 * Real.pi) - p.deltaR j) / 2 =
        (deltaOf x j - p.deltaR j) / 2 + (k j : ℝ) * (2 * Real.pi) := by ring
    rw [hshift]
    simpa [Int.cast_mul, zsmul_eq_mul, mul_comm] using
      Real.sin_add_int_mul_two_pi ((deltaOf x j - p.deltaR j) / 2) (k j)
  have hrot : ∀ j : Fin n, rotVec (deltaOf x j + (k j : ℝ) * (4 * Real.pi)) =
      rotVec (deltaOf x j) := fun j ↦ by
    have hshift : deltaOf x j + (k j : ℝ) * (4 * Real.pi) =
        deltaOf x j + ((2 * k j : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [hshift]
    ext a; fin_cases a
    · exact Real.cos_add_int_mul_two_pi (deltaOf x j) (2 * k j)
    · exact Real.sin_add_int_mul_two_pi (deltaOf x j) (2 * k j)
  have hmod : ∀ j : Fin n, modVec p j (deltaOf x j + (k j : ℝ) * (4 * Real.pi)) =
      modVec p j (deltaOf x j) := fun j ↦ by
    ext a; simp [modVec, hrot j]
  ext idx
  rcases idx with j | idx
  · change p.omegaR j + p.eta j * (vDcOf (nonAnglePart x) j - p.vDcR j) -
        p.gamma j * Real.sin ((deltaOf x j + (k j : ℝ) * (4 * Real.pi) - p.deltaR j) / 2) -
        omegaGOf (nonAnglePart x) j =
      p.omegaR j + p.eta j * (vDcOf (nonAnglePart x) j - p.vDcR j) -
        p.gamma j * Real.sin ((deltaOf x j - p.deltaR j) / 2) -
        omegaGOf (nonAnglePart x) j
    rw [hsin j]
  · cases idx with
    | iDcN _ => rfl
    | iDcG _ => rfl
    | vDc j =>
      change iDcGOf (nonAnglePart x) j + (p.B *ᵥ iDcNOf (nonAnglePart x)) j -
          p.Gdc j * vDcOf (nonAnglePart x) j -
          (modVec p j (deltaOf x j + (k j : ℝ) * (4 * Real.pi)) ⬝ᵥ iFiltOf (nonAnglePart x) j) =
        iDcGOf (nonAnglePart x) j + (p.B *ᵥ iDcNOf (nonAnglePart x)) j -
          p.Gdc j * vDcOf (nonAnglePart x) j -
          (modVec p j (deltaOf x j) ⬝ᵥ iFiltOf (nonAnglePart x) j)
      rw [hmod j]
    | iFilt j a =>
      change modVec p j (deltaOf x j + (k j : ℝ) * (4 * Real.pi)) a * vDcOf (nonAnglePart x) j -
          (p.R j * iFiltOf (nonAnglePart x) j a -
            p.L j * omegaGOf (nonAnglePart x) j * (J2 *ᵥ iFiltOf (nonAnglePart x) j) a) -
          vFiltOf (nonAnglePart x) j a =
        modVec p j (deltaOf x j) a * vDcOf (nonAnglePart x) j -
          (p.R j * iFiltOf (nonAnglePart x) j a -
            p.L j * omegaGOf (nonAnglePart x) j * (J2 *ᵥ iFiltOf (nonAnglePart x) j) a) -
          vFiltOf (nonAnglePart x) j a
      rw [hmod j]
    | vFilt _ _ => rfl
    | iGrid _ _ => rfl
    | omegaG _ => rfl
    | Tm _ => rfl

/-- The closed-loop vector field `K^{-1} f` is `4π`-periodic in every relative angle `δ_j`. -/
theorem vectorField_periodic_delta (p : HybridGrid n m) (x : FullState n m) (k : Fin n → ℤ) :
    p.vectorField (toFullState (fun j ↦ deltaOf x j + (k j : ℝ) * (4 * Real.pi))
        (nonAnglePart x)) =
      p.vectorField x := by
  simp only [vectorField]
  rw [p.f_periodic_delta x k]

@[simp] lemma vectorField_shiftAngle (p : HybridGrid n m) (k : Fin n → ℤ) (x : FullState n m) :
    p.vectorField (shiftAngle k x) = p.vectorField x :=
  p.vectorField_periodic_delta x k

/-- The closed-loop vector field `K^{-1} f` is `C^∞` smooth on `FullState n m`. -/
theorem contDiff_vectorField (p : HybridGrid n m) (r : WithTop ℕ∞) :
    ContDiff ℝ r p.vectorField := by
  have hx : ∀ i : FullIdx n m, ContDiff ℝ r (fun x : FullState n m ↦ x i) := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FullIdx n m ↦ ℝ) i).comp
      ((WithLp.linearEquiv 2 ℝ (FullIdx n m → ℝ)).toContinuousLinearEquiv :
        FullState n m →L[ℝ] (FullIdx n m → ℝ))).contDiff
  have hcoord : ∀ idx : FullIdx n m, ContDiff ℝ r (fun x : FullState n m ↦ p.f x idx) := by
    intro idx
    rcases idx with j | idx
    · change ContDiff ℝ r (fun x : FullState n m ↦
        p.omegaR j + p.eta j * (x (Sum.inr (.vDc j)) - p.vDcR j) -
          p.gamma j * Real.sin ((x (Sum.inl j) - p.deltaR j) / 2) -
          x (Sum.inr (.omegaG j)))
      fun_prop
    · cases idx with
      | iDcN k =>
        change ContDiff ℝ r (fun x : FullState n m ↦
          -(∑ i : Fin n, p.Bᵀ k i * x (Sum.inr (.vDc i))) -
            p.Rdc k * x (Sum.inr (.iDcN k)))
        fun_prop
      | iDcG j =>
        change ContDiff ℝ r (fun x : FullState n m ↦
          p.iDcR j - p.kappaDc j * (x (Sum.inr (.vDc j)) - p.vDcR j) -
            x (Sum.inr (.iDcG j)))
        fun_prop
      | vDc j =>
        have hsub : (fun x : FullState n m ↦ p.f x (Sum.inr (.vDc j))) =
            fun x : FullState n m ↦
              x (Sum.inr (.iDcG j)) + (∑ k : Fin m, p.B j k * x (Sum.inr (.iDcN k))) -
                p.Gdc j * x (Sum.inr (.vDc j)) -
                (p.mu j * Real.cos (x (Sum.inl j)) * x (Sum.inr (.iFilt j 0)) +
                  p.mu j * Real.sin (x (Sum.inl j)) * x (Sum.inr (.iFilt j 1))) := by
          funext x
          simp [f, toFullState, mkNonAngle, deltaOf, nonAnglePart, iDcNOf, iDcGOf, vDcOf,
            iFiltOf, modVec, rotVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hsub]
        fun_prop
      | iFilt j a =>
        have hsub : (fun x : FullState n m ↦ p.f x (Sum.inr (.iFilt j a))) =
            fun x : FullState n m ↦
              p.mu j * rotVec (x (Sum.inl j)) a * x (Sum.inr (.vDc j)) -
                (p.R j * x (Sum.inr (.iFilt j a)) -
                  p.L j * x (Sum.inr (.omegaG j)) *
                    (J2 a 0 * x (Sum.inr (.iFilt j 0)) +
                      J2 a 1 * x (Sum.inr (.iFilt j 1)))) -
                x (Sum.inr (.vFilt j a)) := by
          funext x
          fin_cases a <;> simp [f, toFullState, mkNonAngle, deltaOf, nonAnglePart, vDcOf, iFiltOf,
            vFiltOf, omegaGOf, modVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hsub]
        fin_cases a
        · change ContDiff ℝ r (fun x : FullState n m ↦
            p.mu j * Real.cos (x (Sum.inl j)) * x (Sum.inr (.vDc j)) -
              (p.R j * x (Sum.inr (.iFilt j 0)) -
                p.L j * x (Sum.inr (.omegaG j)) *
                  (J2 0 0 * x (Sum.inr (.iFilt j 0)) +
                    J2 0 1 * x (Sum.inr (.iFilt j 1)))) -
              x (Sum.inr (.vFilt j 0)))
          fun_prop
        · change ContDiff ℝ r (fun x : FullState n m ↦
            p.mu j * Real.sin (x (Sum.inl j)) * x (Sum.inr (.vDc j)) -
              (p.R j * x (Sum.inr (.iFilt j 1)) -
                p.L j * x (Sum.inr (.omegaG j)) *
                  (J2 1 0 * x (Sum.inr (.iFilt j 0)) +
                    J2 1 1 * x (Sum.inr (.iFilt j 1)))) -
              x (Sum.inr (.vFilt j 1)))
          fun_prop
      | vFilt j a =>
        have hsub : (fun x : FullState n m ↦ p.f x (Sum.inr (.vFilt j a))) =
            fun x : FullState n m ↦
              x (Sum.inr (.iFilt j a)) -
                (p.G j * x (Sum.inr (.vFilt j a)) -
                  p.C j * x (Sum.inr (.omegaG j)) *
                    (J2 a 0 * x (Sum.inr (.vFilt j 0)) +
                      J2 a 1 * x (Sum.inr (.vFilt j 1)))) -
                x (Sum.inr (.iGrid j a)) := by
          funext x
          fin_cases a <;> simp [f, toFullState, mkNonAngle, nonAnglePart, iFiltOf, vFiltOf, iGridOf,
            omegaGOf, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hsub]
        fun_prop
      | iGrid j a =>
        have hsub : (fun x : FullState n m ↦ p.f x (Sum.inr (.iGrid j a))) =
            fun x : FullState n m ↦
              x (Sum.inr (.vFilt j a)) -
                (p.Rg j * x (Sum.inr (.iGrid j a)) -
                  p.Lg j * x (Sum.inr (.omegaG j)) *
                    (J2 a 0 * x (Sum.inr (.iGrid j 0)) +
                      J2 a 1 * x (Sum.inr (.iGrid j 1)))) -
                psiVec p j a * x (Sum.inr (.omegaG j)) := by
          funext x
          fin_cases a <;> simp [f, toFullState, mkNonAngle, nonAnglePart, vFiltOf, iGridOf,
            omegaGOf, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hsub]
        fun_prop
      | omegaG j =>
        have hsub : (fun x : FullState n m ↦ p.f x (Sum.inr (.omegaG j))) =
            fun x : FullState n m ↦
              x (Sum.inr (.Tm j)) - p.Df j * x (Sum.inr (.omegaG j)) -
                p.Dd j * (x (Sum.inr (.omegaG j)) - p.omegaR j) +
                (psiVec p j 0 * x (Sum.inr (.iGrid j 0)) +
                  psiVec p j 1 * x (Sum.inr (.iGrid j 1))) := by
          funext x
          simp [f, toFullState, mkNonAngle, nonAnglePart, iGridOf, omegaGOf, TmOf,
            dotProduct, Fin.sum_univ_two]
        rw [hsub]
        fun_prop
      | Tm j =>
        change ContDiff ℝ r (fun x : FullState n m ↦
          p.Tr j - p.kappaG j * (x (Sum.inr (.omegaG j)) - p.omegaR j) -
            x (Sum.inr (.Tm j)))
        fun_prop
  have hf : ContDiff ℝ r p.f := by
    let e : (FullIdx n m → ℝ) ≃L[ℝ] FullState n m :=
      (WithLp.linearEquiv 2 ℝ (FullIdx n m → ℝ)).symm.toContinuousLinearEquiv
    rw [show p.f = e ∘ fun x idx ↦ p.f x idx from rfl]
    exact e.contDiff.comp (contDiff_pi.mpr hcoord)
  exact p.KInvCLM.contDiff.comp hf

end VectorField

end HybridGrid

/-! ### 5. Concrete Intended-Domain Non-Synchronous Multi-Grid Witness -/

/-- Concrete non-synchronous hybrid AC/DC grid parameters (`n = 2` AC grids with
distinct nominal frequencies `50` and `60`, interconnected by `m = 1` DC line with incidence matrix
`B = ![![1], ![-1]]`). -/
noncomputable def HybridGrid.sampleTwoGrid : HybridGrid 2 1 where
  J := ![2, 3]
  hJ := fun j ↦ by fin_cases j <;> norm_num
  Df := ![20, 20]
  hDf := fun j ↦ by fin_cases j <;> norm_num
  Dd := ![10, 10]
  hDd := fun j ↦ by fin_cases j <;> norm_num
  tauG := ![1, 1]
  htauG := fun j ↦ by fin_cases j <;> norm_num
  kappaG := ![1, 1]
  hkappaG := fun j ↦ by fin_cases j <;> norm_num
  Tr := ![0, 0]
  omegaR := ![50, 60]
  homegaR := fun j ↦ by fin_cases j <;> norm_num
  b := ![1, 1]
  hb := fun j ↦ by fin_cases j <;> norm_num
  Lg := ![1 / 10, 1 / 10]
  hLg := fun j ↦ by fin_cases j <;> norm_num
  Rg := ![1, 1]
  hRg := fun j ↦ by fin_cases j <;> norm_num
  tauDc := ![1, 1]
  htauDc := fun j ↦ by fin_cases j <;> norm_num
  kappaDc := ![1, 1]
  hkappaDc := fun j ↦ by fin_cases j <;> norm_num
  iDcR := ![0, 0]
  vDcR := ![10, 10]
  Cdc := ![1, 1]
  hCdc := fun j ↦ by fin_cases j <;> norm_num
  Gdc := ![1, 1]
  hGdc := fun j ↦ by fin_cases j <;> norm_num
  mu := ![1 / 2, 1 / 2]
  hmu_nonneg := fun j ↦ by fin_cases j <;> norm_num
  hmu_le := fun j ↦ by fin_cases j <;> norm_num
  L := ![1 / 10, 1 / 10]
  hL := fun j ↦ by fin_cases j <;> norm_num
  R := ![1, 1]
  hR := fun j ↦ by fin_cases j <;> norm_num
  C := ![1 / 10, 1 / 10]
  hC := fun j ↦ by fin_cases j <;> norm_num
  G := ![1, 1]
  hG := fun j ↦ by fin_cases j <;> norm_num
  Ldc := ![1]
  hLdc := fun k ↦ by fin_cases k; norm_num
  Rdc := ![1]
  hRdc := fun k ↦ by fin_cases k; norm_num
  B := Matrix.of ![![1], ![-1]]
  eta := ![1, 1]
  heta := fun j ↦ by fin_cases j <;> norm_num
  gamma := ![50, 50]
  hgamma := fun j ↦ by fin_cases j <;> norm_num
  deltaR := ![0, 0]

namespace HybridGrid

@[simp] lemma sampleTwoGrid_J : sampleTwoGrid.J = ![2, 3] := rfl
@[simp] lemma sampleTwoGrid_Df : sampleTwoGrid.Df = ![20, 20] := rfl
@[simp] lemma sampleTwoGrid_Dd : sampleTwoGrid.Dd = ![10, 10] := rfl
@[simp] lemma sampleTwoGrid_tauG : sampleTwoGrid.tauG = ![1, 1] := rfl
@[simp] lemma sampleTwoGrid_kappaG : sampleTwoGrid.kappaG = ![1, 1] := rfl
@[simp] lemma sampleTwoGrid_Tr : sampleTwoGrid.Tr = ![0, 0] := rfl
@[simp] lemma sampleTwoGrid_omegaR : sampleTwoGrid.omegaR = ![50, 60] := rfl
@[simp] lemma sampleTwoGrid_b : sampleTwoGrid.b = ![1, 1] := rfl
@[simp] lemma sampleTwoGrid_Lg : sampleTwoGrid.Lg = ![1 / 10, 1 / 10] := rfl
@[simp] lemma sampleTwoGrid_Rg : sampleTwoGrid.Rg = ![1, 1] := rfl
@[simp] lemma sampleTwoGrid_tauDc : sampleTwoGrid.tauDc = ![1, 1] := rfl
@[simp] lemma sampleTwoGrid_kappaDc : sampleTwoGrid.kappaDc = ![1, 1] := rfl
@[simp] lemma sampleTwoGrid_iDcR : sampleTwoGrid.iDcR = ![0, 0] := rfl
@[simp] lemma sampleTwoGrid_vDcR : sampleTwoGrid.vDcR = ![10, 10] := rfl
@[simp] lemma sampleTwoGrid_Cdc : sampleTwoGrid.Cdc = ![1, 1] := rfl
@[simp] lemma sampleTwoGrid_Gdc : sampleTwoGrid.Gdc = ![1, 1] := rfl
@[simp] lemma sampleTwoGrid_mu : sampleTwoGrid.mu = ![1 / 2, 1 / 2] := rfl
@[simp] lemma sampleTwoGrid_L : sampleTwoGrid.L = ![1 / 10, 1 / 10] := rfl
@[simp] lemma sampleTwoGrid_R : sampleTwoGrid.R = ![1, 1] := rfl
@[simp] lemma sampleTwoGrid_C : sampleTwoGrid.C = ![1 / 10, 1 / 10] := rfl
@[simp] lemma sampleTwoGrid_G : sampleTwoGrid.G = ![1, 1] := rfl
@[simp] lemma sampleTwoGrid_Ldc : sampleTwoGrid.Ldc = ![1] := rfl
@[simp] lemma sampleTwoGrid_Rdc : sampleTwoGrid.Rdc = ![1] := rfl
@[simp] lemma sampleTwoGrid_B : sampleTwoGrid.B = Matrix.of ![![1], ![-1]] := rfl
@[simp] lemma sampleTwoGrid_eta : sampleTwoGrid.eta = ![1, 1] := rfl
@[simp] lemma sampleTwoGrid_gamma : sampleTwoGrid.gamma = ![50, 50] := rfl
@[simp] lemma sampleTwoGrid_deltaR : sampleTwoGrid.deltaR = ![0, 0] := rfl

end HybridGrid

end Papers.arxiv_2203_12256
