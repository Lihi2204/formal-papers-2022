module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Liptaj, "Approximation by Power
   Series of Functions", arXiv:2211.13256 (v1), https://arxiv.org/abs/2211.13256. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Combinatorics.Enumerative.ExponentialBell

/-!
# Core Definitions for Power Series Built from Functions

This module defines the derivative-matching relation, general `g`-power-series expansion
coefficients and partial sums, and all nineteen expansion kernels from Andrej Liptaj,
*Approximation by Power Series of Functions* (`arXiv:2211.13256v1`).

All declarations live in `namespace Papers.«arxiv-2211.13256»` and use canonical `Mathlib` and
`PaperLib` carriers (`iteratedDeriv`, `Combinatorics.incompleteBellPoly`, `Real.lambertW`,
`Real.arsinh`, `Real.arcsin`, `Real.arccos`, `Real.log`, `Real.exp`, `Real.sqrt`).
-/

namespace Papers.arxiv_2211_13256

public section

/-- Derivative matching to all orders at a point `x₀` (Eq. (1), `eq:derMatching`,
`gPowers.tex:40-46`). -/
def MatchesDerivsAt (f h : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∀ n : ℕ, iteratedDeriv n f x₀ = iteratedDeriv n h x₀

/-- Derivative matching up to order `N` at a point `x₀`, corresponding to the truncated `N`-term
expansion (Eq. (6), `eq:mainSeries`, `gPowers.tex:109`). -/
def MatchesDerivsUpTo (N : ℕ) (f h : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ N → iteratedDeriv n f x₀ = iteratedDeriv n h x₀

/-- One-sided / set-restricted derivative matching up to order `N` on `s` at `x₀` (used for the
right-neighborhood expansion `A₁₁` on `Ici 0` and left-neighborhood expansion `A₁₂` on `Iic 0`). -/
def MatchesDerivsWithinUpTo (N : ℕ) (s : Set ℝ) (f h : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ N → iteratedDerivWithin n f s x₀ = iteratedDerivWithin n h s x₀

/-- Taylor coefficient `a_n = (1 / n!) (d^n / dx^n) (f ∘ g⁻¹)(0)` of `f ∘ g⁻¹` at `0`
(Eq. (4), `eq:LukasovVzorec`, `gPowers.tex:65`). -/
noncomputable def gSeriesCoeff (f gInv : ℝ → ℝ) (n : ℕ) : ℝ :=
  ((n.factorial : ℝ)⁻¹) * iteratedDeriv n (f ∘ gInv) 0

/-- Faà di Bruno / Bell polynomial expansion coefficient
`(1 / n!) ∑_{k=0}^n f^{(k)}(0) B_{n,k}((g⁻¹)'(0), …)` (Eq. (5), `eq:koeficentyVzorec`,
`gPowers.tex:70`). -/
noncomputable def bellCoeff (f gInv : ℝ → ℝ) (n : ℕ) : ℝ :=
  ((n.factorial : ℝ)⁻¹) *
    ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 *
        Combinatorics.incompleteBellPoly n k (fun j ↦ iteratedDeriv j gInv 0)

/-- Truncated `N`-term expansion `A^f(x)` built from powers of `g(x)`, isolating the constant
term `f(0)` as in Eq. (6) (`eq:mainSeries`, `gPowers.tex:109`). -/
noncomputable def gSeriesPartialSum (f g gInv : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  f 0 + ∑ n ∈ Finset.Icc 1 N,
    (((n.factorial : ℝ)⁻¹) *
      ∑ k ∈ Finset.Icc 1 n,
        iteratedDeriv k f 0 *
          Combinatorics.incompleteBellPoly n k (fun j ↦ iteratedDeriv j gInv 0)) *
      (g x) ^ n

/-- Infinite power series `∑_{n=0}^∞ a_n [g(x)]^n` built from powers of `g(x)`
(Eq. (2), `eq:xLikeExpansion`, `gPowers.tex:54`). -/
noncomputable def gSeriesInfinite (f g gInv : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, gSeriesCoeff f gInv n * (g x) ^ n

/-- Expansion `A₁`: `g(x) = ln(x + 1)` (`eq:app1`, `gPowers.tex:126`). -/
noncomputable def g1 (x : ℝ) : ℝ := Real.log (x + 1)

/-- Inverse for `A₁`: `g⁻¹(x) = exp(x) - 1` (`eq:app1`, `gPowers.tex:126`). -/
noncomputable def g1Inv (x : ℝ) : ℝ := Real.exp x - 1

/-- Expansion `A₂`: `g(x) = 1 - exp(-x)` (`eq:app2`, `gPowers.tex:136`). -/
noncomputable def g2 (x : ℝ) : ℝ := 1 - Real.exp (-x)

/-- Inverse for `A₂`: `g⁻¹(x) = -ln(1 - x)` (`eq:app2`, `gPowers.tex:136`). -/
noncomputable def g2Inv (x : ℝ) : ℝ := -Real.log (1 - x)

/-- Expansion `A₃`: `g(x) = arsinh(x)` (`eq:app3`, `gPowers.tex:146`). -/
noncomputable def g3 (x : ℝ) : ℝ := Real.arsinh x

/-- Inverse for `A₃`: `g⁻¹(x) = sinh(x)` (`eq:app3`, `gPowers.tex:146`). -/
noncomputable def g3Inv (x : ℝ) : ℝ := Real.sinh x

/-- Expansion `A₄`: `g(x) = arcsin(x)` (`eq:app4`, `gPowers.tex:153`). -/
noncomputable def g4 (x : ℝ) : ℝ := Real.arcsin x

/-- Inverse for `A₄`: `g⁻¹(x) = sin(x)` (`eq:app4`, `gPowers.tex:153`). -/
noncomputable def g4Inv (x : ℝ) : ℝ := Real.sin x

/-- Expansion `A₅`: `g(x) = (x + 1)^(1/α) - 1` (`eq:app5`, `gPowers.tex:160`). -/
noncomputable def g5 (α x : ℝ) : ℝ := (x + 1) ^ (1 / α) - 1

/-- Inverse for `A₅`: `g⁻¹(x) = (1 + x)^α - 1` (`eq:app5`, `gPowers.tex:160`). -/
noncomputable def g5Inv (α x : ℝ) : ℝ := (1 + x) ^ α - 1

/-- Expansion `A₆`: `g(x) = √(2x + w²) - w` (`eq:app6`, `gPowers.tex:169`). -/
noncomputable def g6 (w x : ℝ) : ℝ := Real.sqrt (2 * x + w ^ 2) - w

/-- Inverse for `A₆`: `g⁻¹(x) = (1/2) x² + w x` (`eq:app6`, `gPowers.tex:169`). -/
noncomputable def g6Inv (w x : ℝ) : ℝ := (1 / 2 : ℝ) * x ^ 2 + w * x

/-- Expansion `A₇`: `g(x) = (x² + 2 √α x) / β` (`eq:app7`, `gPowers.tex:176`). -/
noncomputable def g7 (α β x : ℝ) : ℝ := (x ^ 2 + 2 * Real.sqrt α * x) / β

/-- Inverse for `A₇`: `g⁻¹(x) = √(α + β x) - √α` (`eq:app7`, `gPowers.tex:176`). -/
noncomputable def g7Inv (α β x : ℝ) : ℝ := Real.sqrt (α + β * x) - Real.sqrt α

/-- Expansion `A₈`: `g(x) = 1 - 1 / √(x + 1)` (`eq:app8`, `gPowers.tex:187`). -/
noncomputable def g8 (x : ℝ) : ℝ := 1 - 1 / Real.sqrt (x + 1)

/-- Inverse for `A₈`: `g⁻¹(x) = 1 / (x - 1)² - 1` (`eq:app8`, `gPowers.tex:187`). -/
noncomputable def g8Inv (x : ℝ) : ℝ := 1 / (x - 1) ^ 2 - 1

/-- Expansion `A₉`: `g(x) ≐ (-1 + √(4x² + 1)) / (2x)` extended by its limit `0` at `x = 0`
(`eq:app9`, `gPowers.tex:194`). -/
noncomputable def g9 (x : ℝ) : ℝ :=
  if x = 0 then 0 else (-1 + Real.sqrt (4 * x ^ 2 + 1)) / (2 * x)

/-- Inverse for `A₉`: `g⁻¹(x) = x / (1 - x²)` (`eq:app9`, `gPowers.tex:194`). -/
noncomputable def g9Inv (x : ℝ) : ℝ := x / (1 - x ^ 2)

/-- Expansion `A₁₀`: `g(x) = W(exp(w - 1) (w + x - 1)) + 1 - w` (`eq:app10`,
`gPowers.tex:201`). -/
noncomputable def g10 (w x : ℝ) : ℝ :=
  Real.lambertW (Real.exp (w - 1) * (w + x - 1)) + 1 - w

/-- Inverse for `A₁₀`: `g⁻¹(x) = (w + x - 1) exp(x) + 1 - w` (`eq:app10`,
`gPowers.tex:202`). -/
noncomputable def g10Inv (w x : ℝ) : ℝ := (w + x - 1) * Real.exp x + 1 - w

/-- Expansion `A₁₁`: `g(x) = W(-exp(-(x + 1)) (x + 1)) / (x + 1) + 1` (`eq:app11`,
`gPowers.tex:213`). -/
noncomputable def g11 (x : ℝ) : ℝ :=
  Real.lambertW (-Real.exp (-(x + 1)) * (x + 1)) / (x + 1) + 1

/-- Inverse for `A₁₁`: `g⁻¹(x) ≐ -ln(1 - x) / x - 1` extended by its limit `0` at `x = 0`
(`eq:app11`, `gPowers.tex:213`). -/
noncomputable def g11Inv (x : ℝ) : ℝ :=
  if x = 0 then 0 else -Real.log (1 - x) / x - 1

/-- Expansion `A₁₂`: `g(x) = -(W(u) + x W(u) + 1) / (1 + x)` with
`u = -exp(-1 / (1 + x)) / (1 + x)` (`eq:app12`, `gPowers.tex:226`). -/
noncomputable def g12 (x : ℝ) : ℝ :=
  -(Real.lambertW (-Real.exp (-(1 / (1 + x))) / (1 + x)) +
    x * Real.lambertW (-Real.exp (-(1 / (1 + x))) / (1 + x)) + 1) / (1 + x)

/-- Inverse for `A₁₂`: `g⁻¹(x) ≐ (exp(x) - 1) / x - 1` extended by its limit `0` at `x = 0`
(`eq:app12`, `gPowers.tex:227`). -/
noncomputable def g12Inv (x : ℝ) : ℝ :=
  if x = 0 then 0 else (Real.exp x - 1) / x - 1

/-- Expansion `A₁₃`: `g(x) = sin(x)` (`eq:app13`, `gPowers.tex:239`). -/
noncomputable def g13 (x : ℝ) : ℝ := Real.sin x

/-- Inverse for `A₁₃`: `g⁻¹(x) = arcsin(x)` (`eq:app13`, `gPowers.tex:240`). -/
noncomputable def g13Inv (x : ℝ) : ℝ := Real.arcsin x

/-- Section 2.2 Case 1: `g⁻¹(x) = (w - 1 + exp(x)) x` (`eq:app14`, `gPowers.tex:262`). -/
noncomputable def g14Inv (w x : ℝ) : ℝ := (w - 1 + Real.exp x) * x

/-- Section 2.2 Case 2: `g⁻¹(x) = exp(x) (x - 2) - x + 2` (`eq:app15`, `gPowers.tex:269`). -/
noncomputable def g15Inv (x : ℝ) : ℝ := Real.exp x * (x - 2) - x + 2

/-- Section 2.2 Case 3: `g⁻¹(x) ≐ (2 exp(x) - x² - 2x - 2) / (2 x²)` extended by its limit `0`
at `x = 0` (`eq:app16`, `gPowers.tex:279`). -/
noncomputable def g16Inv (x : ℝ) : ℝ :=
  if x = 0 then 0 else (2 * Real.exp x - x ^ 2 - 2 * x - 2) / (2 * x ^ 2)

/-- Section 2.2 Case 4: `g⁻¹(x) ≐ (6x exp(x) - 12 exp(x) - x³ + 6x + 12) / (6 x³)` extended by
its limit `0` at `x = 0` (`eq:app17`, `gPowers.tex:285`). -/
noncomputable def g17Inv (x : ℝ) : ℝ :=
  if x = 0 then 0
  else (6 * x * Real.exp x - 12 * Real.exp x - x ^ 3 + 6 * x + 12) / (6 * x ^ 3)

/-- Section 2.2 Case 5: `g⁻¹(x) = α + (α + a₁ - 1) x + (1/2) (α + a₂ - 2) x² + (x - α) exp(x)`
(`eq:app18`, `gPowers.tex:291`). -/
noncomputable def g18Inv (α a₁ a₂ x : ℝ) : ℝ :=
  α + (α + a₁ - 1) * x + (1 / 2 : ℝ) * (α + a₂ - 2) * x ^ 2 + (x - α) * Real.exp x

/-- Section 2.2 Case 6: `g⁻¹(x) ≐ -(arccos(x + 1))² / (2x) - 1` extended by its limit `0` at
`x = 0` (`eq:app19`, `gPowers.tex:300`). -/
noncomputable def g19Inv (x : ℝ) : ℝ :=
  if x = 0 then 0 else -(Real.arccos (x + 1)) ^ 2 / (2 * x) - 1

/-! ### Definitional unfolding lemmas -/

theorem matchesDerivsAt_iff (f h : ℝ → ℝ) (x₀ : ℝ) :
    MatchesDerivsAt f h x₀ ↔ ∀ n : ℕ, iteratedDeriv n f x₀ = iteratedDeriv n h x₀ := by
  rfl

theorem matchesDerivsUpTo_iff (N : ℕ) (f h : ℝ → ℝ) (x₀ : ℝ) :
    MatchesDerivsUpTo N f h x₀ ↔
      ∀ n : ℕ, n ≤ N → iteratedDeriv n f x₀ = iteratedDeriv n h x₀ := by
  rfl

theorem matchesDerivsWithinUpTo_iff (N : ℕ) (s : Set ℝ) (f h : ℝ → ℝ) (x₀ : ℝ) :
    MatchesDerivsWithinUpTo N s f h x₀ ↔
      ∀ n : ℕ, n ≤ N → iteratedDerivWithin n f s x₀ = iteratedDerivWithin n h s x₀ := by
  rfl

theorem gSeriesCoeff_def (f gInv : ℝ → ℝ) (n : ℕ) :
    gSeriesCoeff f gInv n = ((n.factorial : ℝ)⁻¹) * iteratedDeriv n (f ∘ gInv) 0 := by
  rfl

theorem bellCoeff_def (f gInv : ℝ → ℝ) (n : ℕ) :
    bellCoeff f gInv n =
      ((n.factorial : ℝ)⁻¹) *
        ∑ k ∈ Finset.range (n + 1),
          iteratedDeriv k f 0 *
            Combinatorics.incompleteBellPoly n k (fun j ↦ iteratedDeriv j gInv 0) := by
  rfl

theorem gSeriesPartialSum_def (f g gInv : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    gSeriesPartialSum f g gInv N x =
      f 0 + ∑ n ∈ Finset.Icc 1 N,
        (((n.factorial : ℝ)⁻¹) *
          ∑ k ∈ Finset.Icc 1 n,
            iteratedDeriv k f 0 *
              Combinatorics.incompleteBellPoly n k (fun j ↦ iteratedDeriv j gInv 0)) *
          (g x) ^ n := by
  rfl

theorem gSeriesInfinite_def (f g gInv : ℝ → ℝ) (x : ℝ) :
    gSeriesInfinite f g gInv x = ∑' n : ℕ, gSeriesCoeff f gInv n * (g x) ^ n := by
  rfl

@[simp] theorem g1_apply (x : ℝ) : g1 x = Real.log (x + 1) := by rfl
@[simp] theorem g1Inv_apply (x : ℝ) : g1Inv x = Real.exp x - 1 := by rfl
@[simp] theorem g2_apply (x : ℝ) : g2 x = 1 - Real.exp (-x) := by rfl
@[simp] theorem g2Inv_apply (x : ℝ) : g2Inv x = -Real.log (1 - x) := by rfl
@[simp] theorem g3_apply (x : ℝ) : g3 x = Real.arsinh x := by rfl
@[simp] theorem g3Inv_apply (x : ℝ) : g3Inv x = Real.sinh x := by rfl
@[simp] theorem g4_apply (x : ℝ) : g4 x = Real.arcsin x := by rfl
@[simp] theorem g4Inv_apply (x : ℝ) : g4Inv x = Real.sin x := by rfl
@[simp] theorem g5_apply (α x : ℝ) : g5 α x = (x + 1) ^ (1 / α) - 1 := by rfl
@[simp] theorem g5Inv_apply (α x : ℝ) : g5Inv α x = (1 + x) ^ α - 1 := by rfl
@[simp] theorem g6_apply (w x : ℝ) : g6 w x = Real.sqrt (2 * x + w ^ 2) - w := by rfl
@[simp] theorem g6Inv_apply (w x : ℝ) : g6Inv w x = (1 / 2 : ℝ) * x ^ 2 + w * x := by rfl
@[simp] theorem g7_apply (α β x : ℝ) : g7 α β x = (x ^ 2 + 2 * Real.sqrt α * x) / β := by rfl
@[simp] theorem g7Inv_apply (α β x : ℝ) :
    g7Inv α β x = Real.sqrt (α + β * x) - Real.sqrt α := by rfl
@[simp] theorem g8_apply (x : ℝ) : g8 x = 1 - 1 / Real.sqrt (x + 1) := by rfl
@[simp] theorem g8Inv_apply (x : ℝ) : g8Inv x = 1 / (x - 1) ^ 2 - 1 := by rfl
theorem g9_def (x : ℝ) :
    g9 x = if x = 0 then 0 else (-1 + Real.sqrt (4 * x ^ 2 + 1)) / (2 * x) := by rfl
@[simp] theorem g9_zero : g9 0 = 0 := by simp [g9_def]
@[simp] theorem g9Inv_apply (x : ℝ) : g9Inv x = x / (1 - x ^ 2) := by rfl
@[simp] theorem g10_apply (w x : ℝ) :
    g10 w x = Real.lambertW (Real.exp (w - 1) * (w + x - 1)) + 1 - w := by rfl
@[simp] theorem g10Inv_apply (w x : ℝ) :
    g10Inv w x = (w + x - 1) * Real.exp x + 1 - w := by rfl
@[simp] theorem g11_apply (x : ℝ) :
    g11 x = Real.lambertW (-Real.exp (-(x + 1)) * (x + 1)) / (x + 1) + 1 := by rfl
theorem g11Inv_def (x : ℝ) :
    g11Inv x = if x = 0 then 0 else -Real.log (1 - x) / x - 1 := by rfl
@[simp] theorem g11Inv_zero : g11Inv 0 = 0 := by simp [g11Inv_def]
@[simp] theorem g12_apply (x : ℝ) :
    g12 x = -(Real.lambertW (-Real.exp (-(1 / (1 + x))) / (1 + x)) +
      x * Real.lambertW (-Real.exp (-(1 / (1 + x))) / (1 + x)) + 1) / (1 + x) := by rfl
theorem g12Inv_def (x : ℝ) :
    g12Inv x = if x = 0 then 0 else (Real.exp x - 1) / x - 1 := by rfl
@[simp] theorem g12Inv_zero : g12Inv 0 = 0 := by simp [g12Inv_def]
@[simp] theorem g13_apply (x : ℝ) : g13 x = Real.sin x := by rfl
@[simp] theorem g13Inv_apply (x : ℝ) : g13Inv x = Real.arcsin x := by rfl
@[simp] theorem g14Inv_apply (w x : ℝ) : g14Inv w x = (w - 1 + Real.exp x) * x := by rfl
@[simp] theorem g15Inv_apply (x : ℝ) : g15Inv x = Real.exp x * (x - 2) - x + 2 := by rfl
theorem g16Inv_def (x : ℝ) :
    g16Inv x = if x = 0 then 0 else (2 * Real.exp x - x ^ 2 - 2 * x - 2) / (2 * x ^ 2) := by rfl
@[simp] theorem g16Inv_zero : g16Inv 0 = 0 := by simp [g16Inv_def]
theorem g17Inv_def (x : ℝ) :
    g17Inv x = if x = 0 then 0
      else (6 * x * Real.exp x - 12 * Real.exp x - x ^ 3 + 6 * x + 12) / (6 * x ^ 3) := by rfl
@[simp] theorem g17Inv_zero : g17Inv 0 = 0 := by simp [g17Inv_def]
@[simp] theorem g18Inv_apply (α a₁ a₂ x : ℝ) :
    g18Inv α a₁ a₂ x =
      α + (α + a₁ - 1) * x + (1 / 2 : ℝ) * (α + a₂ - 2) * x ^ 2 + (x - α) * Real.exp x := by rfl
theorem g19Inv_def (x : ℝ) :
    g19Inv x = if x = 0 then 0 else -(Real.arccos (x + 1)) ^ 2 / (2 * x) - 1 := by rfl
@[simp] theorem g19Inv_zero : g19Inv 0 = 0 := by simp [g19Inv_def]

end

end Papers.arxiv_2211_13256
