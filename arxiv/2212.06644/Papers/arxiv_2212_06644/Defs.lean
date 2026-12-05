module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noble Mushtak, Daniel Lemire, "Fast Number
   Parsing Without Fallback", arXiv:2212.06644 (v1), https://arxiv.org/abs/2212.06644, DOI:
   https://doi.org/10.1002/spe.3198. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.RationalConvergent
public import PaperLib.NumericalAnalysis.FloatingPoint.BinaryDecimalConversion

/-!
# Shared Definitions and Upstream Recalls (`arXiv:2212.06644`)

Paper-local namespace `Papers.arxiv_2212_06644` exporting canonical `PaperLib` carriers,
Algorithm 1 definitions, 128-bit lookup tables, and the executable continued-fraction convergent
checker for Noble Mushtak and Daniel Lemire, *Fast Number Parsing Without Fallback*
(`arXiv:2212.06644`, `shortfastfloat.tex`).
-/

public section

namespace Papers.arxiv_2212_06644

/-! ### Canonical IEEE-754 & Algorithm 1 Definitions (`FloatingPoint`) -/

/-- Canonical IEEE-754 binary64 format (`expBits = 11`, `fracBits = 52`, `precision = 53`). -/
public abbrev binary64Format := FloatingPoint.binary64Format

/-- Canonical IEEE-754 binary32 format (`expBits = 8`, `fracBits = 23`, `precision = 24`). -/
public abbrev binary32Format := FloatingPoint.binary32Format

/-- Number of leading zero bits of `w` as an unsigned 64-bit integer. -/
public abbrev leadingZeros64 := PaperLib.FloatingPoint.leadingZeros64

/-- Normalized 64-bit significand `2 ^ leadingZeros64 w * w`. -/
public abbrev normalizeSignificand64 := PaperLib.FloatingPoint.normalizeSignificand64

/-- 128-bit truncated product `(t * v) / 2 ^ 64`. -/
public abbrev truncatedProduct128 := PaperLib.FloatingPoint.truncatedProduct128

/-- 55-bit binary significand `z / 2 ^ 73` extracted for binary64 parsing. -/
public abbrev binarySignificand64 := PaperLib.FloatingPoint.binarySignificand64

/-- 26-bit binary significand `z / 2 ^ 102` extracted for binary32 parsing. -/
public abbrev binarySignificand32 := PaperLib.FloatingPoint.binarySignificand32

/-- 64-bit fallback predicate (`z % 2 ^ 73 = 2 ^ 73 - 1` and `q ∉ [-27, 55]`). -/
public abbrev needsFallback64 := PaperLib.FloatingPoint.needsFallback64

/-- 32-bit fallback predicate (`z % 2 ^ 102 = 2 ^ 102 - 1` and `q ∉ [-27, 55]`). -/
public abbrev needsFallback32 := PaperLib.FloatingPoint.needsFallback32

/-- 64-bit binary significand computation with fallback branch. -/
public abbrev computeSignificandWithFallback64 :=
  PaperLib.FloatingPoint.computeSignificandWithFallback64

/-- 64-bit binary significand computation without fallback branch. -/
public abbrev computeSignificandNoFallback64 :=
  PaperLib.FloatingPoint.computeSignificandNoFallback64

/-- 32-bit binary significand computation with fallback branch. -/
public abbrev computeSignificandWithFallback32 :=
  PaperLib.FloatingPoint.computeSignificandWithFallback32

/-- 32-bit binary significand computation without fallback branch. -/
public abbrev computeSignificandNoFallback32 :=
  PaperLib.FloatingPoint.computeSignificandNoFallback32

/-- Most significant 128 bits of `5 ^ n`. -/
public abbrev powerFiveTop128 := PaperLib.FloatingPoint.powerFiveTop128

/-- Lemire's 128-bit power-of-five / rounded reciprocal lookup table over `ℕ`. -/
public abbrev lemireTableNat := PaperLib.FloatingPoint.lemireTableNat

/-- Lemire's 128-bit lookup table over `ℤ`. -/
public abbrev lemireTable := PaperLib.FloatingPoint.lemireTable

/-- Unrounded 128-bit floor-truncated power-of-five / reciprocal table over `ℕ`. -/
public abbrev truncatedPowerFiveTableNat :=
  PaperLib.FloatingPoint.truncatedPowerFiveTableNat

/-- Unrounded 128-bit floor-truncated power-of-five / reciprocal table over `ℤ`. -/
public abbrev truncatedPowerFiveTable :=
  PaperLib.FloatingPoint.truncatedPowerFiveTable

/-! ### Executable Euclidean Convergent Checker (`Section 4`) -/

/-- Tail-recursive Euclidean loop enumerating convergent denominators of `n / d` while testing
whether `(t * qCurr) % b ≥ b - 2 ^ 64` for any convergent denominator `qCurr < 2 ^ 64`. -/
@[expose] def noFallbackConvergentLoop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, t, b, n, d, qPrev, qCurr =>
    if 2 ^ 64 ≤ qCurr then true
    else if b - 2 ^ 64 ≤ (t * qCurr) % b then false
    else if n % d = 0 then true
    else noFallbackConvergentLoop fuel t b d (n % d) qCurr ((d / (n % d)) * qCurr + qPrev)

/-- Definition equation for `noFallbackConvergentLoop`. -/
theorem noFallbackConvergentLoop_def (fuel t b n d qPrev qCurr : ℕ) :
    noFallbackConvergentLoop fuel t b n d qPrev qCurr =
      match fuel with
      | 0 => false
      | fuel + 1 =>
        if 2 ^ 64 ≤ qCurr then true
        else if b - 2 ^ 64 ≤ (t * qCurr) % b then false
        else if n % d = 0 then true
        else noFallbackConvergentLoop fuel t b d (n % d) qCurr ((d / (n % d)) * qCurr + qPrev) := by
  cases fuel <;> rfl

/-- Base equation for `noFallbackConvergentLoop` at zero fuel. -/
@[simp, grind =]
theorem noFallbackConvergentLoop_zero (t b n d qPrev qCurr : ℕ) :
    noFallbackConvergentLoop 0 t b n d qPrev qCurr = false := rfl

/-- Step equation for `noFallbackConvergentLoop` at nonzero fuel. -/
theorem noFallbackConvergentLoop_succ (fuel t b n d qPrev qCurr : ℕ) :
    noFallbackConvergentLoop (fuel + 1) t b n d qPrev qCurr =
      if 2 ^ 64 ≤ qCurr then true
      else if b - 2 ^ 64 ≤ (t * qCurr) % b then false
      else if n % d = 0 then true
      else noFallbackConvergentLoop fuel t b d (n % d) qCurr ((d / (n % d)) * qCurr + qPrev) :=
  rfl

/-- Termination of `noFallbackConvergentLoop` once `qCurr ≥ 2 ^ 64`. -/
@[grind =]
theorem noFallbackConvergentLoop_of_le (fuel t b n d qPrev qCurr : ℕ) (hq : 2 ^ 64 ≤ qCurr) :
    noFallbackConvergentLoop (fuel + 1) t b n d qPrev qCurr = true := by
  simp only [noFallbackConvergentLoop_succ, hq, ↓reduceIte]

/-- Executable continued-fraction checker testing whether all convergents of `(t : ℚ) / 2 ^ 137`
with denominator `< 2 ^ 64` avoid the fallback residue interval `[2 ^ 137 - 2 ^ 64, 2 ^ 137)`. -/
@[expose] def noFallbackConvergentCheck (t : ℕ) : Bool :=
  noFallbackConvergentLoop 140 t (2 ^ 137) t (2 ^ 137) 0 1

/-- Definition equation for `noFallbackConvergentCheck`. -/
theorem noFallbackConvergentCheck_def (t : ℕ) :
    noFallbackConvergentCheck t = noFallbackConvergentLoop 140 t (2 ^ 137) t (2 ^ 137) 0 1 :=
  rfl

end Papers.arxiv_2212_06644
