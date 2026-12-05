module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saulius Norvidas, "A note on n-divisible
   positive definite functions", arXiv:2210.03503, https://arxiv.org/abs/2210.03503. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import TauCeti.Analysis.Bochner.BochnerTheorem
public import TauCeti.MeasureTheory.Group.Convolution.Power

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Analysis.Bochner.Operations

/-!
# N-Divisible Positive-Definite Functions: Definitions and Root Cardinality Bound

This module develops the foundational definitions, essential-support component theory, and sharp
upper bound on the cardinality of $n$-th positive-definite root families from Saulius Norvidas,
*A note on n-divisible positive definite functions* (`arXiv:2210.03503v1`).

For a continuous nontrivial positive-definite function $f : \mathbb{R} \to \mathbb{C}$ in
$PD(\mathbb{R})$, its essential support $S_f = \{x \in \mathbb{R} \mid f(x) \ne 0\}$ is an open
origin-symmetric subset containing $0$. Consequently, the connected components of $S_f$ decompose
into the central component around $0$ together with reflection-paired positive and negative open
intervals, forcing the component count $\mathrm{comp}(S_f) \in \mathbb{N}_\infty$ to be either an
odd positive integer $2k - 1$ or $\infty$. When $f$ is $n$-divisible ($n \ge 2$) and
$\mathrm{comp}(S_f) = 2k - 1$, every $g \in D_n(f) = \{g \in PD(\mathbb{R}) \mid g^n = f\}$ differs
from a fixed reference root $g_0 \in D_n(f)$ on each connected component by a constant $n$-th root
of unity, which equals $1$ on the central component and is conjugate-paired across negative and
positive components, yielding $|D_n(f)| \le n^{k - 1}$.

## Main declarations

* `Papers.arxiv_2210_03503.IsNontrivialContPosDef`,
  `Papers.arxiv_2210_03503.posDefFamily`: continuous nontrivial positive-definite functions
  $PD(\mathbb{R})$ and their origin, symmetry, boundedness, Bochner-mass, and power APIs,
  together with `Papers.arxiv_2210_03503.isPositiveDefiniteSub_pow` and
  `Papers.arxiv_2210_03503.bochnerMeasure_pow`.
* `Papers.arxiv_2210_03503.posDefRoots`, `Papers.arxiv_2210_03503.IsNDivisiblePosDef`,
  `Papers.arxiv_2210_03503.nDivisiblePosDefFamily`,
  `Papers.arxiv_2210_03503.IsInfDivisiblePosDef`,
  `Papers.arxiv_2210_03503.infDivisiblePosDefFamily`: root sets $D_n(f)$, $n$-divisible
  positive-definite functions $PD_n(\mathbb{R})$, and infinitely divisible positive-definite
  functions $PD_\infty(\mathbb{R})$.
* `Papers.arxiv_2210_03503.zeroLocus`, `Papers.arxiv_2210_03503.essentialSupport`,
  `Papers.arxiv_2210_03503.openComponents`, `Papers.arxiv_2210_03503.openComponentsEquiv`,
  `Papers.arxiv_2210_03503.posOpenComponents`, `Papers.arxiv_2210_03503.negOpenComponents`,
  `Papers.arxiv_2210_03503.posOpenComponentsNegEquiv`, `Papers.arxiv_2210_03503.compCount`:
  zero sets $N_f$, essential supports $S_f$, connected-component decomposition, and component count
  $\mathrm{comp}(E) \in \mathbb{N}_\infty$.
* `Papers.arxiv_2210_03503.compCount_eq_one_add_two_mul_posOpenComponents`,
  `Papers.arxiv_2210_03503.compCount_dichotomy_of_symm`,
  `Papers.arxiv_2210_03503.IsNontrivialContPosDef.compCount_essentialSupport_dichotomy`,
  `Papers.arxiv_2210_03503.encard_posOpenComponents_of_compCount_eq`: odd-or-infinite parity
  dichotomy for the number of connected components of symmetric open sets containing $0$.
* `Papers.arxiv_2210_03503.unitPhase`,
  `Papers.arxiv_2210_03503.isPositiveDefiniteSub_two_mul_add_unit_shift`,
  `Papers.arxiv_2210_03503.connectedComponentIn_eq_of_isConnected_of_disjoint_frontier`,
  `Papers.arxiv_2210_03503.openComponents_iUnion_of_disjoint_frontier`,
  `Papers.arxiv_2210_03503.compCount_iUnion_of_disjoint_frontier`: $n$-th roots of unity phases,
  three-term Hermitian shift closure for positive-definite functions, and frontier-disjoint
  component characterization.
* `Papers.arxiv_2210_03503.card_posDefRoots_le`: the cardinality bound
  $\mathrm{card}(D_n(f)) \le n^{k - 1}$ when $\mathrm{comp}(S_f) = 2k - 1$.

## Source correspondence

* Section 1, Equations (1)–(2) and Section 2, Equations (20)–(21):
  `Papers.arxiv_2210_03503.IsNontrivialContPosDef`, `Papers.arxiv_2210_03503.posDefFamily`,
  `Papers.arxiv_2210_03503.IsNontrivialContPosDef.map_neg`,
  `Papers.arxiv_2210_03503.IsNontrivialContPosDef.norm_apply_le_map_zero_re`,
  `Papers.arxiv_2210_03503.IsNontrivialContPosDef.bochnerMeasure_real_univ`,
  `Papers.arxiv_2210_03503.bochnerMeasure_pow`.
* Section 1, Equations (3)–(4): `Papers.arxiv_2210_03503.posDefRoots`,
  `Papers.arxiv_2210_03503.IsNDivisiblePosDef`,
  `Papers.arxiv_2210_03503.nDivisiblePosDefFamily`,
  `Papers.arxiv_2210_03503.IsInfDivisiblePosDef`,
  `Papers.arxiv_2210_03503.infDivisiblePosDefFamily`.
* Section 1, Equation (5) and component parity discussion: `Papers.arxiv_2210_03503.zeroLocus`,
  `Papers.arxiv_2210_03503.essentialSupport`, `Papers.arxiv_2210_03503.openComponents`,
  `Papers.arxiv_2210_03503.compCount`,
  `Papers.arxiv_2210_03503.compCount_dichotomy_of_symm`,
  `Papers.arxiv_2210_03503.IsNontrivialContPosDef.compCount_essentialSupport_dichotomy`.
* Section 1, Theorem 1 (Equations (6)–(7)) and Section 2, Proof of Theorem 1 (Equations (22)–(28)):
  `Papers.arxiv_2210_03503.card_posDefRoots_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_03503

open ComplexConjugate MeasureTheory TauCeti
open scoped ComplexOrder MeasureTheory Pointwise Topology

/-! ### Continuous nontrivial positive-definite functions -/

/-- Pointwise natural powers preserve subtraction-form positive definiteness on any additive
commutative group. -/
theorem isPositiveDefiniteSub_pow {G : Type*} [AddCommGroup G] {F : G → ℂ}
    (hF : IsPositiveDefiniteSub F) (n : ℕ) : IsPositiveDefiniteSub (F ^ n) := by
  induction n with
  | zero =>
    change IsPositiveDefiniteSub (fun _ : G ↦ (1 : ℂ))
    exact isPositiveDefiniteSub_const zero_le_one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hF

/-- A function `f : ℝ → ℂ` belongs to the class $PD(\mathbb{R})$ of continuous nontrivial
positive-definite functions when `f` is continuous, not identically zero, and subtraction-form
positive definite. -/
def IsNontrivialContPosDef (f : ℝ → ℂ) : Prop :=
  Continuous f ∧ f ≠ 0 ∧ IsPositiveDefiniteSub f

/-- Definitional expansion of `Papers.arxiv_2210_03503.IsNontrivialContPosDef`. -/
theorem isNontrivialContPosDef_def (f : ℝ → ℂ) :
    IsNontrivialContPosDef f = (Continuous f ∧ f ≠ 0 ∧ IsPositiveDefiniteSub f) := by
  rfl

@[simp, grind =]
theorem isNontrivialContPosDef_iff {f : ℝ → ℂ} :
    IsNontrivialContPosDef f ↔ Continuous f ∧ f ≠ 0 ∧ IsPositiveDefiniteSub f := by
  rfl

/-- The family $PD(\mathbb{R})$ of continuous nontrivial positive-definite functions on `ℝ`. -/
def posDefFamily : Set (ℝ → ℂ) :=
  {f | IsNontrivialContPosDef f}

/-- Definitional expansion of `Papers.arxiv_2210_03503.posDefFamily`. -/
theorem posDefFamily_def : posDefFamily = {f | IsNontrivialContPosDef f} := by
  rfl

@[simp, grind =]
theorem mem_posDefFamily_iff {f : ℝ → ℂ} :
    f ∈ posDefFamily ↔ IsNontrivialContPosDef f := by
  rfl

namespace IsNontrivialContPosDef

section Basic

variable {f : ℝ → ℂ}

/-- Continuity of a function in $PD(\mathbb{R})$. -/
theorem continuous (hf : IsNontrivialContPosDef f) : Continuous f :=
  hf.1

/-- Nonvanishing (not identically zero) of a function in $PD(\mathbb{R})$. -/
theorem ne_zero (hf : IsNontrivialContPosDef f) : f ≠ 0 :=
  hf.2.1

/-- Subtraction-form positive definiteness of a function in $PD(\mathbb{R})$. -/
theorem isPositiveDefiniteSub (hf : IsNontrivialContPosDef f) : IsPositiveDefiniteSub f :=
  hf.2.2

/-- Every function in $PD(\mathbb{R})$ is uniformly continuous on `ℝ`. -/
theorem uniformContinuous (hf : IsNontrivialContPosDef f) : UniformContinuous f :=
  hf.isPositiveDefiniteSub.uniformContinuous_of_continuousAt_zero hf.continuous.continuousAt

/-- Every nontrivial positive-definite function is nonzero at the origin. -/
theorem map_zero_ne_zero (hf : IsNontrivialContPosDef f) : f 0 ≠ 0 := by
  intro h0
  have hre : (f 0).re = 0 := by simp [h0]
  exact hf.ne_zero (funext <| hf.isPositiveDefiniteSub.apply_eq_zero_of_map_zero_re_eq_zero hre)

/-- The real part at the origin of a function in $PD(\mathbb{R})$ is strictly positive. -/
theorem map_zero_re_pos (hf : IsNontrivialContPosDef f) : 0 < (f 0).re :=
  hf.isPositiveDefiniteSub.map_zero_re_pos_of_ne_zero hf.map_zero_ne_zero

/-- The value at the origin of `f` in $PD(\mathbb{R})$ equals its real part coerced to `ℂ`. -/
theorem map_zero_eq_ofReal_re (hf : IsNontrivialContPosDef f) : f 0 = ((f 0).re : ℂ) :=
  hf.isPositiveDefiniteSub.map_zero_eq_ofReal_re

/-- The imaginary part at the origin of a function in $PD(\mathbb{R})$ vanishes. -/
theorem map_zero_im (hf : IsNontrivialContPosDef f) : (f 0).im = 0 :=
  hf.isPositiveDefiniteSub.map_zero_im

/-- Hermitian symmetry `f (-x) = conj (f x)` for functions in $PD(\mathbb{R})$. -/
theorem map_neg (hf : IsNontrivialContPosDef f) (x : ℝ) : f (-x) = conj (f x) :=
  hf.isPositiveDefiniteSub.map_neg x

/-- Every function in $PD(\mathbb{R})$ is bounded in norm by its real value at the origin. -/
theorem norm_apply_le_map_zero_re (hf : IsNontrivialContPosDef f) (x : ℝ) :
    ‖f x‖ ≤ (f 0).re :=
  hf.isPositiveDefiniteSub.norm_apply_le_map_zero_re x

/-- For `f` in $PD(\mathbb{R})$, the total mass of its Bochner measure equals `(f 0).re`. -/
theorem bochnerMeasure_real_univ (hf : IsNontrivialContPosDef f) :
    (bochnerMeasure f).real Set.univ = (f 0).re :=
  TauCeti.bochnerMeasure_real_univ hf.continuous hf.isPositiveDefiniteSub

/-- Pointwise natural powers preserve $PD(\mathbb{R})$. -/
theorem pow (hf : IsNontrivialContPosDef f) (n : ℕ) : IsNontrivialContPosDef (f ^ n) := by
  refine ⟨hf.continuous.pow n, ?_, isPositiveDefiniteSub_pow hf.isPositiveDefiniteSub n⟩
  intro hzero
  have h0 : f 0 ^ n = 0 := by simpa using congr_fun hzero 0
  exact hf.map_zero_ne_zero (eq_zero_of_pow_eq_zero h0)

end Basic

end IsNontrivialContPosDef

/-- The constant function `1` belongs to $PD(\mathbb{R})$. -/
theorem isNontrivialContPosDef_const_one : IsNontrivialContPosDef (fun _ : ℝ ↦ (1 : ℂ)) :=
  ⟨continuous_const, fun h ↦ one_ne_zero (congr_fun h 0), isPositiveDefiniteSub_const zero_le_one⟩

/-- The Bochner measure of the `n`-th pointwise power of a continuous positive-definite function on
`ℝ` is the `n`-th convolution power of its Bochner measure. -/
theorem bochnerMeasure_pow {f : ℝ → ℂ} (hcont : Continuous f) (hpd : IsPositiveDefiniteSub f)
    (n : ℕ) : bochnerMeasure (f ^ n) = (bochnerMeasure f).convolutionPower n := by
  induction n with
  | zero =>
    change bochnerMeasure (fun _ : ℝ ↦ (1 : ℂ)) = (bochnerMeasure f).convolutionPower 0
    rw [bochnerMeasure_one, Measure.convolutionPower_zero]
  | succ n ih =>
    rw [pow_succ]
    change bochnerMeasure (fun x : ℝ ↦ (f ^ n) x * f x) = _
    rw [bochnerMeasure_mul (hcont.pow n) (isPositiveDefiniteSub_pow hpd n) hcont hpd, ih,
      Measure.convolutionPower_succ]

/-! ### Divisibility, root families, and infinite divisibility -/

/-- For `n : ℕ` and `f : ℝ → ℂ`, `posDefRoots n f` is the set $D_n(f)$ of continuous nontrivial
positive-definite functions `g` satisfying `g ^ n = f`. -/
def posDefRoots (n : ℕ) (f : ℝ → ℂ) : Set (ℝ → ℂ) :=
  {g | IsNontrivialContPosDef g ∧ g ^ n = f}

/-- Definitional expansion of `Papers.arxiv_2210_03503.posDefRoots`. -/
theorem posDefRoots_def (n : ℕ) (f : ℝ → ℂ) :
    posDefRoots n f = {g | IsNontrivialContPosDef g ∧ g ^ n = f} := by
  rfl

@[simp, grind =]
theorem mem_posDefRoots_iff {n : ℕ} {f g : ℝ → ℂ} :
    g ∈ posDefRoots n f ↔ IsNontrivialContPosDef g ∧ g ^ n = f := by
  rfl

/-- A function `f : ℝ → ℂ` is `n`-divisible in $PD(\mathbb{R})$ when `f` belongs to
$PD(\mathbb{R})$ and `posDefRoots n f` is nonempty. -/
def IsNDivisiblePosDef (n : ℕ) (f : ℝ → ℂ) : Prop :=
  IsNontrivialContPosDef f ∧ (posDefRoots n f).Nonempty

/-- Definitional expansion of `Papers.arxiv_2210_03503.IsNDivisiblePosDef`. -/
theorem isNDivisiblePosDef_def (n : ℕ) (f : ℝ → ℂ) :
    IsNDivisiblePosDef n f = (IsNontrivialContPosDef f ∧ (posDefRoots n f).Nonempty) := by
  rfl

@[simp, grind =]
theorem isNDivisiblePosDef_iff {n : ℕ} {f : ℝ → ℂ} :
    IsNDivisiblePosDef n f ↔ IsNontrivialContPosDef f ∧ (posDefRoots n f).Nonempty := by
  rfl

/-- `f` is `n`-divisible in $PD(\mathbb{R})$ if and only if it is the `n`-th power of some function
`g` in $PD(\mathbb{R})$. -/
theorem isNDivisiblePosDef_iff_exists {n : ℕ} {f : ℝ → ℂ} :
    IsNDivisiblePosDef n f ↔ ∃ g, IsNontrivialContPosDef g ∧ g ^ n = f := by
  constructor
  · rintro ⟨-, g, hg⟩
    exact ⟨g, hg⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨hg.pow n, g, hg, rfl⟩

namespace IsNDivisiblePosDef

/-- Every `n`-divisible positive-definite function belongs to $PD(\mathbb{R})$. -/
theorem isNontrivialContPosDef {n : ℕ} {f : ℝ → ℂ} (hf : IsNDivisiblePosDef n f) :
    IsNontrivialContPosDef f :=
  hf.1

/-- The `n`-th positive-definite root set of an `n`-divisible function is nonempty. -/
theorem posDefRoots_nonempty {n : ℕ} {f : ℝ → ℂ} (hf : IsNDivisiblePosDef n f) :
    (posDefRoots n f).Nonempty :=
  hf.2

end IsNDivisiblePosDef

/-- The family $PD_n(\mathbb{R})$ of `n`-divisible continuous nontrivial positive-definite
functions on `ℝ`. -/
def nDivisiblePosDefFamily (n : ℕ) : Set (ℝ → ℂ) :=
  {f | IsNDivisiblePosDef n f}

/-- Definitional expansion of `Papers.arxiv_2210_03503.nDivisiblePosDefFamily`. -/
theorem nDivisiblePosDefFamily_def (n : ℕ) :
    nDivisiblePosDefFamily n = {f | IsNDivisiblePosDef n f} := by
  rfl

@[simp, grind =]
theorem mem_nDivisiblePosDefFamily_iff {n : ℕ} {f : ℝ → ℂ} :
    f ∈ nDivisiblePosDefFamily n ↔ IsNDivisiblePosDef n f := by
  rfl

/-- A function `f : ℝ → ℂ` is infinitely divisible in $PD(\mathbb{R})$ when `f` belongs to
$PD(\mathbb{R})$ and is `n`-divisible for every integer `n ≥ 2`. -/
def IsInfDivisiblePosDef (f : ℝ → ℂ) : Prop :=
  IsNontrivialContPosDef f ∧ ∀ n : ℕ, 2 ≤ n → IsNDivisiblePosDef n f

/-- Definitional expansion of `Papers.arxiv_2210_03503.IsInfDivisiblePosDef`. -/
theorem isInfDivisiblePosDef_def (f : ℝ → ℂ) :
    IsInfDivisiblePosDef f =
      (IsNontrivialContPosDef f ∧ ∀ n : ℕ, 2 ≤ n → IsNDivisiblePosDef n f) := by
  rfl

@[simp, grind =]
theorem isInfDivisiblePosDef_iff {f : ℝ → ℂ} :
    IsInfDivisiblePosDef f ↔
      IsNontrivialContPosDef f ∧ ∀ n : ℕ, 2 ≤ n → IsNDivisiblePosDef n f := by
  rfl

namespace IsInfDivisiblePosDef

/-- Every infinitely divisible positive-definite function belongs to $PD(\mathbb{R})$. -/
theorem isNontrivialContPosDef {f : ℝ → ℂ} (hf : IsInfDivisiblePosDef f) :
    IsNontrivialContPosDef f :=
  hf.1

/-- An infinitely divisible positive-definite function is `n`-divisible for every `n ≥ 2`. -/
theorem isNDivisiblePosDef {f : ℝ → ℂ} (hf : IsInfDivisiblePosDef f) {n : ℕ} (hn : 2 ≤ n) :
    IsNDivisiblePosDef n f :=
  hf.2 n hn

end IsInfDivisiblePosDef

/-- The family $PD_\infty(\mathbb{R})$ of infinitely divisible continuous nontrivial
positive-definite functions on `ℝ`. -/
def infDivisiblePosDefFamily : Set (ℝ → ℂ) :=
  {f | IsInfDivisiblePosDef f}

/-- Definitional expansion of `Papers.arxiv_2210_03503.infDivisiblePosDefFamily`. -/
theorem infDivisiblePosDefFamily_def :
    infDivisiblePosDefFamily = {f | IsInfDivisiblePosDef f} := by
  rfl

@[simp, grind =]
theorem mem_infDivisiblePosDefFamily_iff {f : ℝ → ℂ} :
    f ∈ infDivisiblePosDefFamily ↔ IsInfDivisiblePosDef f := by
  rfl

/-! ### Zero locus and essential support -/

/-- The zero set $N_f = \{x \in \mathbb{R} \mid f(x) = 0\}$ of a function `f : ℝ → ℂ`. -/
def zeroLocus (f : ℝ → ℂ) : Set ℝ :=
  {x : ℝ | f x = 0}

/-- Definitional expansion of `Papers.arxiv_2210_03503.zeroLocus`. -/
theorem zeroLocus_def (f : ℝ → ℂ) : zeroLocus f = {x : ℝ | f x = 0} := by
  rfl

@[simp, grind =]
theorem mem_zeroLocus_iff {f : ℝ → ℂ} {x : ℝ} :
    x ∈ zeroLocus f ↔ f x = 0 := by
  rfl

/-- The essential support $S_f = \mathbb{R} \setminus N_f = \{x \in \mathbb{R} \mid f(x) \ne 0\}$
of a function `f : ℝ → ℂ` (denoted $S_f$ in Norvidas's notation, i.e., the strict nonvanishing
locus rather than its closure). -/
def essentialSupport (f : ℝ → ℂ) : Set ℝ :=
  {x : ℝ | f x ≠ 0}

/-- Definitional expansion of `Papers.arxiv_2210_03503.essentialSupport`. -/
theorem essentialSupport_def (f : ℝ → ℂ) : essentialSupport f = {x : ℝ | f x ≠ 0} := by
  rfl

@[simp, grind =]
theorem mem_essentialSupport_iff {f : ℝ → ℂ} {x : ℝ} :
    x ∈ essentialSupport f ↔ f x ≠ 0 := by
  rfl

/-- The essential support is the complement of the zero locus. -/
theorem essentialSupport_eq_compl_zeroLocus (f : ℝ → ℂ) :
    essentialSupport f = (zeroLocus f)ᶜ := by
  rfl

/-- `Papers.arxiv_2210_03503.essentialSupport` agrees with `Function.support`. -/
theorem essentialSupport_eq_support (f : ℝ → ℂ) :
    essentialSupport f = Function.support f := by
  rfl

/-- Raising a function to any nonzero natural power preserves its essential support. -/
theorem essentialSupport_pow {f : ℝ → ℂ} {n : ℕ} (hn : n ≠ 0) :
    essentialSupport (f ^ n) = essentialSupport f := by
  ext x
  simp [pow_ne_zero_iff hn]

/-- Every `n`-th positive-definite root (`n ≠ 0`) has the same essential support as `f`. -/
theorem essentialSupport_eq_of_mem_posDefRoots {n : ℕ} (hn : n ≠ 0) {f g : ℝ → ℂ}
    (hg : g ∈ posDefRoots n f) : essentialSupport g = essentialSupport f := by
  rw [← hg.2, essentialSupport_pow hn]

namespace IsNontrivialContPosDef

/-- For `f` in $PD(\mathbb{R})$, `0` lies in the essential support of `f`. -/
theorem zero_mem_essentialSupport {f : ℝ → ℂ} (hf : IsNontrivialContPosDef f) :
    0 ∈ essentialSupport f :=
  hf.map_zero_ne_zero

/-- For `f` in $PD(\mathbb{R})$, the essential support is symmetric under negation. -/
theorem neg_essentialSupport {f : ℝ → ℂ} (hf : IsNontrivialContPosDef f) :
    -essentialSupport f = essentialSupport f := by
  ext x
  simp [Set.mem_neg, hf.map_neg]

/-- For `f` in $PD(\mathbb{R})$, the essential support is an open subset of `ℝ`. -/
theorem isOpen_essentialSupport {f : ℝ → ℂ} (hf : IsNontrivialContPosDef f) :
    IsOpen (essentialSupport f) :=
  isOpen_ne_fun hf.continuous continuous_const

end IsNontrivialContPosDef

/-! ### Connected components of subsets of `ℝ` and parity dichotomy -/

/-- The family of connected components of a subset `E ⊆ ℝ`. When `E` is open, each member of
`openComponents E` is an open connected interval of `ℝ`. -/
def openComponents (E : Set ℝ) : Set (Set ℝ) :=
  {C : Set ℝ | ∃ x ∈ E, C = connectedComponentIn E x}

/-- Definitional expansion of `Papers.arxiv_2210_03503.openComponents`. -/
theorem openComponents_def (E : Set ℝ) :
    openComponents E = {C : Set ℝ | ∃ x ∈ E, C = connectedComponentIn E x} := by
  rfl

@[simp, grind =]
theorem mem_openComponents_iff {E C : Set ℝ} :
    C ∈ openComponents E ↔ ∃ x ∈ E, C = connectedComponentIn E x := by
  rfl

/-- For every `x ∈ E`, `connectedComponentIn E x` belongs to `openComponents E`. -/
theorem connectedComponentIn_mem_openComponents {E : Set ℝ} {x : ℝ} (hx : x ∈ E) :
    connectedComponentIn E x ∈ openComponents E :=
  ⟨x, hx, rfl⟩

/-- Every connected component of an open subset `E ⊆ ℝ` is open. -/
theorem isOpen_of_mem_openComponents {E C : Set ℝ} (hE : IsOpen E)
    (hC : C ∈ openComponents E) : IsOpen C := by
  obtain ⟨x, -, rfl⟩ := hC
  exact hE.connectedComponentIn

/-- Every member of `openComponents E` is connected. -/
theorem isConnected_of_mem_openComponents {E C : Set ℝ} (hC : C ∈ openComponents E) :
    IsConnected C := by
  obtain ⟨x, hx, rfl⟩ := hC
  exact isConnected_connectedComponentIn_iff.mpr hx

/-- Every member of `openComponents E` is nonempty. -/
theorem nonempty_of_mem_openComponents {E C : Set ℝ} (hC : C ∈ openComponents E) :
    C.Nonempty :=
  (isConnected_of_mem_openComponents hC).nonempty

/-- Every member of `openComponents E` is contained in `E`. -/
theorem subset_of_mem_openComponents {E C : Set ℝ} (hC : C ∈ openComponents E) :
    C ⊆ E := by
  obtain ⟨x, -, rfl⟩ := hC
  exact connectedComponentIn_subset E x

/-- If `C ∈ openComponents E` contains `x`, then `C = connectedComponentIn E x`. -/
theorem eq_connectedComponentIn_of_mem {E C : Set ℝ} (hC : C ∈ openComponents E) {x : ℝ}
    (hx : x ∈ C) : C = connectedComponentIn E x := by
  obtain ⟨y, -, rfl⟩ := hC
  exact connectedComponentIn_eq hx

/-- Distinct connected components of `E` are disjoint. -/
theorem pairwiseDisjoint_openComponents (E : Set ℝ) :
    (openComponents E).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
  rw [eq_connectedComponentIn_of_mem hC₁ hz₁, eq_connectedComponentIn_of_mem hC₂ hz₂]

/-- The union of all connected components of `E` equals `E`. -/
@[simp]
theorem sUnion_openComponents (E : Set ℝ) : ⋃₀ openComponents E = E := by
  refine Set.Subset.antisymm (Set.sUnion_subset fun C hC ↦ subset_of_mem_openComponents hC) ?_
  intro x hx
  exact Set.mem_sUnion.mpr ⟨connectedComponentIn E x, connectedComponentIn_mem_openComponents hx,
    mem_connectedComponentIn hx⟩

private lemma connectedComponentIn_coe_eq_iff {E : Set ℝ} {x y : E} :
    connectedComponentIn E x = connectedComponentIn E y ↔
      connectedComponent x = connectedComponent y := by
  rw [connectedComponentIn_eq_image x.2, connectedComponentIn_eq_image y.2, Set.image_val_inj]

/-- Canonical equivalence between the set of connected components `openComponents E` in `ℝ` and the
quotient `ConnectedComponents E` of the subtype `E`. -/
noncomputable def openComponentsEquiv (E : Set ℝ) :
    openComponents E ≃ ConnectedComponents E := by
  refine (Equiv.ofBijective
    (fun q : ConnectedComponents E ↦
      Quotient.lift
        (fun x : E ↦
          (⟨connectedComponentIn E x.1, x.1, x.2, rfl⟩ : openComponents E))
        (fun x y (hxy : connectedComponent x = connectedComponent y) ↦
          Subtype.ext (connectedComponentIn_coe_eq_iff.mpr hxy))
        q)
    ⟨?_, ?_⟩).symm
  · intro q₁ q₂ hq
    obtain ⟨x₁, rfl⟩ := ConnectedComponents.surjective_coe q₁
    obtain ⟨x₂, rfl⟩ := ConnectedComponents.surjective_coe q₂
    exact ConnectedComponents.coe_eq_coe.mpr
      (connectedComponentIn_coe_eq_iff.mp (Subtype.ext_iff.mp hq))
  · rintro ⟨C, x, hx, rfl⟩
    exact ⟨ConnectedComponents.mk ⟨x, hx⟩, rfl⟩

@[simp]
theorem openComponentsEquiv_symm_mk (E : Set ℝ) (x : E) :
    ((openComponentsEquiv E).symm (ConnectedComponents.mk x) : Set ℝ) =
      connectedComponentIn E x := by
  rfl

@[simp]
theorem openComponentsEquiv_connectedComponentIn (E : Set ℝ) {x : ℝ} (hx : x ∈ E) :
    openComponentsEquiv E ⟨connectedComponentIn E x, connectedComponentIn_mem_openComponents hx⟩ =
      ConnectedComponents.mk ⟨x, hx⟩ := by
  apply (openComponentsEquiv E).symm.injective
  ext1
  simp

/-- The strictly positive connected components of `E ⊆ ℝ`. -/
def posOpenComponents (E : Set ℝ) : Set (Set ℝ) :=
  {C ∈ openComponents E | C ⊆ Set.Ioi 0}

/-- Definitional expansion of `Papers.arxiv_2210_03503.posOpenComponents`. -/
theorem posOpenComponents_def (E : Set ℝ) :
    posOpenComponents E = {C ∈ openComponents E | C ⊆ Set.Ioi 0} := by
  rfl

@[simp, grind =]
theorem mem_posOpenComponents_iff {E C : Set ℝ} :
    C ∈ posOpenComponents E ↔ C ∈ openComponents E ∧ C ⊆ Set.Ioi 0 := by
  rfl

/-- The strictly negative connected components of `E ⊆ ℝ`. -/
def negOpenComponents (E : Set ℝ) : Set (Set ℝ) :=
  {C ∈ openComponents E | C ⊆ Set.Iio 0}

/-- Definitional expansion of `Papers.arxiv_2210_03503.negOpenComponents`. -/
theorem negOpenComponents_def (E : Set ℝ) :
    negOpenComponents E = {C ∈ openComponents E | C ⊆ Set.Iio 0} := by
  rfl

@[simp, grind =]
theorem mem_negOpenComponents_iff {E C : Set ℝ} :
    C ∈ negOpenComponents E ↔ C ∈ openComponents E ∧ C ⊆ Set.Iio 0 := by
  rfl

/-- The extended-natural cardinality $\mathrm{comp}(E) \in \mathbb{N}_\infty$ of connected
components of `E ⊆ ℝ`. -/
noncomputable def compCount (E : Set ℝ) : ℕ∞ :=
  (openComponents E).encard

/-- Definitional expansion of `Papers.arxiv_2210_03503.compCount`. -/
theorem compCount_def (E : Set ℝ) : compCount E = (openComponents E).encard := by
  rfl

/-- `compCount E` coincides with `ENat.card (ConnectedComponents E)`. -/
theorem compCount_eq_enatCard_connectedComponents (E : Set ℝ) :
    compCount E = ENat.card (ConnectedComponents E) := by
  rw [compCount_def, ← ENat.card_coe_set_eq, ENat.card_congr (openComponentsEquiv E)]

section SymmetryAndDichotomy

private lemma neg_connectedComponentIn_subset {E : Set ℝ} (hsym : -E = E) {x : ℝ} (hx : x ∈ E) :
    -connectedComponentIn E x ⊆ connectedComponentIn E (-x) := by
  have himg : (fun y : ℝ ↦ -y) '' connectedComponentIn E x = -connectedComponentIn E x :=
    Set.image_neg_eq_neg
  have hpre : IsPreconnected (-connectedComponentIn E x) := by
    rw [← himg]
    exact isPreconnected_connectedComponentIn.image _ continuous_neg.continuousOn
  have hmem : -x ∈ -connectedComponentIn E x := by
    simp [mem_connectedComponentIn hx]
  have hsub : -connectedComponentIn E x ⊆ E := by
    calc
      -connectedComponentIn E x ⊆ -E := Set.neg_subset_neg.mpr (connectedComponentIn_subset E x)
      _ = E := hsym
  exact hpre.subset_connectedComponentIn hmem hsub

/-- When `E ⊆ ℝ` is symmetric under negation, negating the connected component of `x ∈ E` yields
the connected component of `-x`. -/
theorem neg_connectedComponentIn {E : Set ℝ} (hsym : -E = E) {x : ℝ} (hx : x ∈ E) :
    -connectedComponentIn E x = connectedComponentIn E (-x) := by
  refine Set.Subset.antisymm (neg_connectedComponentIn_subset hsym hx) ?_
  have hnx : -x ∈ E := by
    rw [← hsym]
    exact Set.neg_mem_neg.mpr hx
  simpa [neg_neg] using Set.neg_subset_neg.mpr (neg_connectedComponentIn_subset hsym hnx)

/-- Negation permutes `openComponents E` whenever `-E = E`. -/
theorem neg_mem_openComponents {E C : Set ℝ} (hsym : -E = E) (hC : C ∈ openComponents E) :
    -C ∈ openComponents E := by
  obtain ⟨x, hx, rfl⟩ := hC
  have hnx : -x ∈ E := by
    rw [← hsym]
    exact Set.neg_mem_neg.mpr hx
  exact ⟨-x, hnx, neg_connectedComponentIn hsym hx⟩

/-- For a symmetric subset `E ⊆ ℝ` containing `0`, a connected component `C` of `E` satisfies
`-C = C` if and only if `C` is the central component `connectedComponentIn E 0`. -/
theorem neg_eq_self_iff_eq_connectedComponentIn_zero {E C : Set ℝ} (h0 : 0 ∈ E)
    (hsym : -E = E) (hC : C ∈ openComponents E) :
    -C = C ↔ C = connectedComponentIn E 0 := by
  constructor
  · intro hneg
    obtain ⟨x, hx⟩ := nonempty_of_mem_openComponents hC
    have hnx : -x ∈ C := by
      rw [← hneg]
      exact Set.neg_mem_neg.mpr hx
    have hpre : IsPreconnected C := (isConnected_of_mem_openComponents hC).isPreconnected
    have h0C : (0 : ℝ) ∈ C := by
      rcases le_total 0 x with hx0 | hx0
      · exact hpre.Icc_subset hnx hx ⟨by linarith, hx0⟩
      · exact hpre.Icc_subset hx hnx ⟨hx0, by linarith⟩
    exact eq_connectedComponentIn_of_mem hC h0C
  · rintro rfl
    simpa using neg_connectedComponentIn hsym h0

/-- Every connected component of `E ⊆ ℝ` either equals `connectedComponentIn E 0`, is strictly
positive, or is strictly negative. -/
theorem mem_openComponents_trichotomy {E C : Set ℝ} (hC : C ∈ openComponents E) :
    C = connectedComponentIn E 0 ∨ C ∈ posOpenComponents E ∨ C ∈ negOpenComponents E := by
  by_cases h0C : (0 : ℝ) ∈ C
  · exact Or.inl (eq_connectedComponentIn_of_mem hC h0C)
  · obtain ⟨x, hx⟩ := nonempty_of_mem_openComponents hC
    have hpre : IsPreconnected C := (isConnected_of_mem_openComponents hC).isPreconnected
    have hx0 : x ≠ 0 := fun h ↦ h0C (h ▸ hx)
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · refine Or.inr (Or.inr ⟨hC, fun y hy ↦ ?_⟩)
      by_contra hy0
      exact h0C (hpre.Icc_subset hx hy ⟨hlt.le, not_lt.mp hy0⟩)
    · refine Or.inr (Or.inl ⟨hC, fun y hy ↦ ?_⟩)
      by_contra hy0
      exact h0C (hpre.Icc_subset hy hx ⟨not_lt.mp hy0, hgt.le⟩)

/-- The central component `connectedComponentIn E 0` (when `0 ∈ E`) does not belong to
`posOpenComponents E`. -/
theorem connectedComponentIn_zero_notMem_posOpenComponents {E : Set ℝ} (h0 : 0 ∈ E) :
    connectedComponentIn E 0 ∉ posOpenComponents E := by
  intro hpos
  have hmem : (0 : ℝ) ∈ Set.Ioi 0 := hpos.2 (mem_connectedComponentIn h0)
  exact lt_irrefl 0 hmem

/-- The central component `connectedComponentIn E 0` (when `0 ∈ E`) does not belong to
`negOpenComponents E`. -/
theorem connectedComponentIn_zero_notMem_negOpenComponents {E : Set ℝ} (h0 : 0 ∈ E) :
    connectedComponentIn E 0 ∉ negOpenComponents E := by
  intro hneg
  have hmem : (0 : ℝ) ∈ Set.Iio 0 := hneg.2 (mem_connectedComponentIn h0)
  exact lt_irrefl 0 hmem

/-- `posOpenComponents E` and `negOpenComponents E` are disjoint. -/
theorem disjoint_posOpenComponents_negOpenComponents (E : Set ℝ) :
    Disjoint (posOpenComponents E) (negOpenComponents E) := by
  refine Set.disjoint_left.mpr fun C hpos hneg ↦ ?_
  obtain ⟨x, hx⟩ := nonempty_of_mem_openComponents hpos.1
  exact lt_asymm (hpos.2 hx) (hneg.2 hx)

/-- Partition of `openComponents E` into the central component around `0`, the positive components,
and the negative components when `0 ∈ E`. -/
theorem openComponents_eq_insert_union {E : Set ℝ} (h0 : 0 ∈ E) :
    openComponents E =
      {connectedComponentIn E 0} ∪ (posOpenComponents E ∪ negOpenComponents E) := by
  ext C
  constructor
  · intro hC
    rcases mem_openComponents_trichotomy hC with rfl | hpos | hneg
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hpos)
    · exact Or.inr (Or.inr hneg)
  · rintro (rfl | hpos | hneg)
    · exact connectedComponentIn_mem_openComponents h0
    · exact hpos.1
    · exact hneg.1

/-- Negation `C ↦ -C` establishes a bijection between the strictly positive and strictly negative
connected components of a negation-symmetric set `E ⊆ ℝ`. -/
def posOpenComponentsNegEquiv {E : Set ℝ} (hsym : -E = E) :
    posOpenComponents E ≃ negOpenComponents E where
  toFun C := ⟨-C.1, neg_mem_openComponents hsym C.2.1, fun x hx ↦ by
    have hnx : 0 < -x := C.2.2 (Set.mem_neg.mp hx)
    exact Set.mem_Iio.mpr (by linarith)⟩
  invFun C := ⟨-C.1, neg_mem_openComponents hsym C.2.1, fun x hx ↦ by
    have hnx : -x < 0 := C.2.2 (Set.mem_neg.mp hx)
    exact Set.mem_Ioi.mpr (by linarith)⟩
  left_inv C := Subtype.ext (neg_neg C.1)
  right_inv C := Subtype.ext (neg_neg C.1)

@[simp]
theorem coe_posOpenComponentsNegEquiv_apply {E : Set ℝ} (hsym : -E = E)
    (C : posOpenComponents E) : (posOpenComponentsNegEquiv hsym C : Set ℝ) = -C.1 := by
  rfl

@[simp]
theorem coe_posOpenComponentsNegEquiv_symm_apply {E : Set ℝ} (hsym : -E = E)
    (C : negOpenComponents E) : ((posOpenComponentsNegEquiv hsym).symm C : Set ℝ) = -C.1 := by
  rfl

/-- For any negation-symmetric set `E ⊆ ℝ` containing `0`, the component count equals
`1 + 2 * (posOpenComponents E).encard`. -/
theorem compCount_eq_one_add_two_mul_posOpenComponents {E : Set ℝ} (h0 : 0 ∈ E)
    (hsym : -E = E) : compCount E = 1 + 2 * (posOpenComponents E).encard := by
  have hdisj₀ : Disjoint ({connectedComponentIn E 0} : Set (Set ℝ))
      (posOpenComponents E ∪ negOpenComponents E) := by
    rw [Set.disjoint_singleton_left, Set.mem_union, not_or]
    exact ⟨connectedComponentIn_zero_notMem_posOpenComponents h0,
      connectedComponentIn_zero_notMem_negOpenComponents h0⟩
  rw [compCount_def, openComponents_eq_insert_union h0, Set.encard_union_eq hdisj₀,
    Set.encard_singleton, Set.encard_union_eq (disjoint_posOpenComponents_negOpenComponents E),
    ← Set.encard_congr (posOpenComponentsNegEquiv hsym), two_mul]

/-- Parity dichotomy for symmetric subsets of `ℝ` containing `0`: either the number of connected
components is an odd positive integer `2 * k - 1` (`1 ≤ k`) or it is infinite (`⊤`). -/
theorem compCount_dichotomy_of_symm {E : Set ℝ} (h0 : 0 ∈ E) (hsym : -E = E) :
    (∃ k : ℕ, 1 ≤ k ∧ compCount E = ((2 * k - 1 : ℕ) : ℕ∞)) ∨ compCount E = ⊤ := by
  rw [compCount_eq_one_add_two_mul_posOpenComponents h0 hsym]
  cases hm : (posOpenComponents E).encard with
  | top =>
    exact Or.inr rfl
  | coe m =>
    refine Or.inl ⟨m + 1, Nat.le_add_left 1 m, ?_⟩
    have hnat : 1 + 2 * m = 2 * (m + 1) - 1 := by omega
    exact_mod_cast hnat

/-- For any function `f` in $PD(\mathbb{R})$, the number of connected components of its essential
support is either an odd positive integer `2 * k - 1` (`1 ≤ k`) or `⊤`. -/
theorem IsNontrivialContPosDef.compCount_essentialSupport_dichotomy {f : ℝ → ℂ}
    (hf : IsNontrivialContPosDef f) :
    (∃ k : ℕ, 1 ≤ k ∧ compCount (essentialSupport f) = ((2 * k - 1 : ℕ) : ℕ∞)) ∨
      compCount (essentialSupport f) = ⊤ :=
  compCount_dichotomy_of_symm hf.zero_mem_essentialSupport hf.neg_essentialSupport

/-- When `0 ∈ E`, `-E = E`, and `compCount E = 2 * k - 1` for `1 ≤ k`, the number of strictly
positive connected components of `E` is `k - 1`. -/
theorem encard_posOpenComponents_of_compCount_eq {E : Set ℝ} {k : ℕ} (hk : 1 ≤ k)
    (h0 : 0 ∈ E) (hsym : -E = E)
    (hcomp : compCount E = ((2 * k - 1 : ℕ) : ℕ∞)) :
    (posOpenComponents E).encard = (k - 1 : ℕ) := by
  have hk_eq : 2 * k - 1 = 1 + 2 * (k - 1) := by omega
  rw [compCount_eq_one_add_two_mul_posOpenComponents h0 hsym, hk_eq] at hcomp
  cases hm : (posOpenComponents E).encard with
  | top =>
    rw [hm, two_mul, top_add, add_top] at hcomp
    exact absurd hcomp.symm (ENat.natCast_ne_top _)
  | coe m =>
    rw [hm] at hcomp
    have hnat : 1 + 2 * m = 1 + 2 * (k - 1) := by exact_mod_cast hcomp
    have hmk : m = k - 1 := by omega
    simp [hmk]

end SymmetryAndDichotomy

/-! ### Phase factors, shift positive-definiteness, and frontier-disjoint components -/

/-- The `n`-th root of unity phase `exp (2 * π * I * p.val / n)` indexed by `p : ZMod n`. -/
noncomputable def unitPhase (n : ℕ) (p : ZMod n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (p.val : ℝ) / (n : ℝ))

/-- Definitional expansion of `Papers.arxiv_2210_03503.unitPhase`. -/
theorem unitPhase_def (n : ℕ) (p : ZMod n) :
    unitPhase n p = Complex.exp (2 * Real.pi * Complex.I * (p.val : ℝ) / (n : ℝ)) := by
  rfl

/-- Every `unitPhase n p` has unit complex norm. -/
@[simp]
theorem norm_unitPhase (n : ℕ) (p : ZMod n) : ‖unitPhase n p‖ = 1 := by
  rw [unitPhase_def]
  have hexp : (2 * Real.pi * Complex.I * (p.val : ℝ) / (n : ℝ) : ℂ) =
      (((2 * Real.pi * (p.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Complex conjugation negates the angle in `unitPhase n p`. -/
theorem conj_unitPhase (n : ℕ) (p : ZMod n) :
    conj (unitPhase n p) = Complex.exp (-2 * Real.pi * Complex.I * (p.val : ℝ) / (n : ℝ)) := by
  rw [unitPhase_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

/-- Raising `unitPhase n p` to the `n`-th power (`n ≠ 0`) yields `1`. -/
theorem unitPhase_pow {n : ℕ} (hn : n ≠ 0) (p : ZMod n) : unitPhase n p ^ n = 1 := by
  rw [unitPhase_def, ← Complex.exp_nat_mul]
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (p.val : ℝ) / (n : ℝ)) =
      ((p.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hnc]
  rw [harg]
  exact Complex.exp_eq_one_iff.mpr ⟨p.val, rfl⟩

private lemma unitPhase_eq_toCircle (n : ℕ) [NeZero n] (p : ZMod n) :
    unitPhase n p = (ZMod.toCircle p : ℂ) := by
  rw [unitPhase_def, ZMod.toCircle_apply]
  push_cast
  rfl

/-- At `0 : ZMod n`, `unitPhase n 0 = 1`. -/
@[simp]
theorem unitPhase_zero (n : ℕ) [NeZero n] : unitPhase n 0 = 1 := by
  rw [unitPhase_eq_toCircle]
  simp

/-- For `n ≠ 0`, `unitPhase n : ZMod n → ℂ` is injective. -/
theorem unitPhase_injective {n : ℕ} [NeZero n] : Function.Injective (unitPhase n) := by
  intro p q hpq
  apply ZMod.injective_toCircle
  ext
  simpa only [unitPhase_eq_toCircle] using hpq

private lemma exists_unitPhase_of_pow_eq_one {n : ℕ} [NeZero n] {z : ℂ} (hz : z ^ n = 1) :
    ∃ p : ZMod n, unitPhase n p = z := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact zero_ne_one ((zero_pow (NeZero.ne n)).symm.trans hz)
  let u : rootsOfUnity n ℂ := ⟨Units.mk0 z hz0, (mem_rootsOfUnity' n _).mpr hz⟩
  obtain ⟨p, hp⟩ := surjective_rootsOfUnityCircleEquiv_comp_rootsOfUnityAddChar n u
  refine ⟨p, ?_⟩
  have hval : ((rootsOfUnityCircleEquiv n (ZMod.rootsOfUnityAddChar n p)).val : ℂ) = z :=
    congrArg (fun w : rootsOfUnity n ℂ ↦ (w.val : ℂ)) hp
  simpa only [Function.comp_apply, rootsOfUnityCircleEquiv_apply, ZMod.rootsOfUnityAddChar_val,
    ← unitPhase_eq_toCircle] using hval

/-- Three-term positive-definite shift closure: for any positive-definite function `φ : G → ℂ` on an
additive commutative group `G`, shift `τ : G`, and unit complex scalar `‖z‖ = 1`, the combination
`x ↦ 2 * φ x + z * φ (x - τ) + conj z * φ (x + τ)` is positive definite. -/
theorem isPositiveDefiniteSub_two_mul_add_unit_shift {G : Type*} [AddCommGroup G]
    {φ : G → ℂ} (hφ : IsPositiveDefiniteSub φ) (τ : G) {z : ℂ} (hz : ‖z‖ = 1) :
    IsPositiveDefiniteSub (fun x ↦ 2 * φ x + z * φ (x - τ) + conj z * φ (x + τ)) := by
  rw [isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro m c v
  let d : Fin m ⊕ Fin m → ℂ := Sum.elim c (fun i ↦ conj z * c i)
  let w : Fin m ⊕ Fin m → G := Sum.elim v (fun i ↦ v i + τ)
  have hzz : z * conj z = 1 := by
    rw [Complex.mul_conj', hz, Complex.ofReal_one, one_pow]
  have hsum : (∑ a : Fin m ⊕ Fin m, ∑ b : Fin m ⊕ Fin m, d a * conj (d b) * φ (w a - w b)) =
      ∑ i : Fin m, ∑ j : Fin m,
        c i * conj (c j) *
          (2 * φ (v i - v j) + z * φ (v i - v j - τ) + conj z * φ (v i - v j + τ)) := by
    have hsplit : ∀ i j : Fin m,
        c i * conj (c j) *
            (2 * φ (v i - v j) + z * φ (v i - v j - τ) + conj z * φ (v i - v j + τ)) =
          (c i * conj (c j) * φ (v i - v j) + c i * (z * conj (c j)) * φ (v i - v j - τ)) +
            (conj z * c i * conj (c j) * φ (v i - v j + τ) +
              conj z * c i * (z * conj (c j)) * φ (v i - v j)) :=
      fun i j ↦ by linear_combination (c i * conj (c j) * φ (v i - v j)) * hzz.symm
    simp only [Fintype.sum_sum_type, d, w, Sum.elim_inl, Sum.elim_inr, map_mul, Complex.conj_conj,
      sub_add_eq_sub_sub, add_sub_right_comm, sub_add_cancel, hsplit, Finset.sum_add_distrib]
    ring
  rw [← hsum]
  exact hφ.sum_nonneg d w

/-- If `I ⊆ E` is a connected open subset of `ℝ` whose frontier is disjoint from `E`, then `I` is
the full connected component in `E` of each of its points. -/
theorem connectedComponentIn_eq_of_isConnected_of_disjoint_frontier {E I : Set ℝ}
    (hIE : I ⊆ E) (hI_conn : IsConnected I) (hI_open : IsOpen I)
    (hfront : Disjoint (frontier I) E) {x : ℝ} (hx : x ∈ I) :
    connectedComponentIn E x = I := by
  refine Set.Subset.antisymm ?_ (hI_conn.isPreconnected.subset_connectedComponentIn hx hIE)
  have hclopen : IsClopen ((Subtype.val : E → ℝ) ⁻¹' I) := by
    refine ⟨?_, hI_open.preimage continuous_subtype_val⟩
    have hpre_eq : ((Subtype.val : E → ℝ) ⁻¹' I) = (Subtype.val : E → ℝ) ⁻¹' closure I := by
      ext y
      simp only [Set.mem_preimage]
      refine ⟨fun hy ↦ subset_closure hy, fun hycl ↦ ?_⟩
      rw [closure_eq_self_union_frontier] at hycl
      exact hycl.resolve_right fun hyf ↦ Set.disjoint_left.mp hfront hyf y.2
    rw [hpre_eq]
    exact isClosed_closure.preimage continuous_subtype_val
  rw [connectedComponentIn_eq_image (hIE hx)]
  rintro _ ⟨y, hy, rfl⟩
  exact hclopen.connectedComponent_subset hx hy

/-- When `{I i}` is a family of open connected subsets of `ℝ` such that the frontier of each `I i`
is disjoint from `⋃ j, I j`, the connected components of `⋃ i, I i` are precisely `Set.range I`. -/
theorem openComponents_iUnion_of_disjoint_frontier {ι : Type*} {I : ι → Set ℝ}
    (hconn : ∀ i, IsConnected (I i)) (hopen : ∀ i, IsOpen (I i))
    (hfront : ∀ i, Disjoint (frontier (I i)) (⋃ j, I j)) :
    openComponents (⋃ i, I i) = Set.range I := by
  ext C
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, (connectedComponentIn_eq_of_isConnected_of_disjoint_frontier
      (Set.subset_iUnion I i) (hconn i) (hopen i) (hfront i) hxi).symm⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨x, hxi⟩ := (hconn i).nonempty
    exact ⟨x, Set.mem_iUnion_of_mem i hxi,
      (connectedComponentIn_eq_of_isConnected_of_disjoint_frontier
        (Set.subset_iUnion I i) (hconn i) (hopen i) (hfront i) hxi).symm⟩

/-- For a pairwise disjoint family `{I i}` of open connected subsets of `ℝ` whose frontiers are
disjoint from `⋃ j, I j`, the component count of `⋃ i, I i` equals `ENat.card ι`. -/
theorem compCount_iUnion_of_disjoint_frontier {ι : Type*} {I : ι → Set ℝ}
    (hconn : ∀ i, IsConnected (I i)) (hopen : ∀ i, IsOpen (I i))
    (hdisj : Pairwise fun i j ↦ Disjoint (I i) (I j))
    (hfront : ∀ i, Disjoint (frontier (I i)) (⋃ j, I j)) :
    compCount (⋃ i, I i) = ENat.card ι := by
  have hinj : Function.Injective I := by
    intro i j hij
    by_contra hne
    obtain ⟨x, hxi⟩ := (hconn i).nonempty
    exact Set.disjoint_left.mp (hdisj hne) hxi (hij ▸ hxi)
  rw [compCount_def, openComponents_iUnion_of_disjoint_frontier hconn hopen hfront,
    hinj.encard_range]

/-! ### Upper bound on the cardinality of $n$-th positive-definite roots -/

private lemma subsingleton_image_of_isPreconnected_of_pow_eq_one {n : ℕ} [NeZero n]
    {C : Set ℝ} (hC : IsPreconnected C) {φ : ℝ → ℂ} (hφ : ContinuousOn φ C)
    (hpow : ∀ x ∈ C, φ x ^ n = 1) : (φ '' C).Subsingleton := by
  have hconn : IsPreconnected (φ '' C) := hC.image φ hφ
  have hsub : φ '' C ⊆ Set.range (unitPhase n) := by
    rintro _ ⟨x, hx, rfl⟩
    exact exists_unitPhase_of_pow_eq_one (hpow x hx)
  have hfin : (φ '' C).Finite := (Set.finite_range (unitPhase n)).subset hsub
  intro a ha b hb
  by_contra hab
  have hU_open : IsOpen (({a} : Set ℂ)ᶜ) := isClosed_singleton.isOpen_compl
  have hV_open : IsOpen ((φ '' C \ {a})ᶜ) := hfin.sdiff.isClosed.isOpen_compl
  have hcov : φ '' C ⊆ ({a} : Set ℂ)ᶜ ∪ (φ '' C \ {a})ᶜ := by
    intro z hz
    by_cases hza : z = a
    · exact Or.inr fun h ↦ h.2 hza
    · exact Or.inl hza
  have hSU : (φ '' C ∩ ({a} : Set ℂ)ᶜ).Nonempty := ⟨b, hb, Ne.symm hab⟩
  have hSV : (φ '' C ∩ (φ '' C \ {a})ᶜ).Nonempty := ⟨a, ha, fun h ↦ h.2 rfl⟩
  obtain ⟨z, hzC, hza, hznot⟩ := hconn _ _ hU_open hV_open hcov hSU hSV
  exact hznot ⟨hzC, hza⟩

private lemma apply_ne_zero_of_mem_posDefRoots {n : ℕ} (hn : n ≠ 0) {f g : ℝ → ℂ}
    (hg : g ∈ posDefRoots n f) {x : ℝ} (hx : x ∈ essentialSupport f) : g x ≠ 0 := by
  have hx' : x ∈ essentialSupport g := by
    rwa [essentialSupport_eq_of_mem_posDefRoots hn hg]
  exact hx'

private lemma div_eq_on_openComponent_of_mem_posDefRoots {n : ℕ} [NeZero n] {f g₀ g : ℝ → ℂ}
    (hg₀ : g₀ ∈ posDefRoots n f) (hg : g ∈ posDefRoots n f)
    {C : Set ℝ} (hC : C ∈ openComponents (essentialSupport f))
    {x y : ℝ} (hx : x ∈ C) (hy : y ∈ C) :
    g x / g₀ x = g y / g₀ y := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hsub : C ⊆ essentialSupport f := subset_of_mem_openComponents hC
  have hg₀_ne : ∀ z ∈ C, g₀ z ≠ 0 :=
    fun z hz ↦ apply_ne_zero_of_mem_posDefRoots hn0 hg₀ (hsub hz)
  have hcont : ContinuousOn (fun z ↦ g z / g₀ z) C :=
    hg.1.continuous.continuousOn.div hg₀.1.continuous.continuousOn hg₀_ne
  have hpow : ∀ z ∈ C, (g z / g₀ z) ^ n = 1 := by
    intro z hz
    rw [div_pow]
    have hg_pow : g z ^ n = f z := congr_fun hg.2 z
    have hg₀_pow : g₀ z ^ n = f z := congr_fun hg₀.2 z
    rw [hg_pow, hg₀_pow]
    exact div_self (hsub hz)
  have hss := subsingleton_image_of_isPreconnected_of_pow_eq_one
    (isConnected_of_mem_openComponents hC).isPreconnected hcont hpow
  exact hss ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

private lemma map_zero_eq_of_mem_posDefRoots {n : ℕ} (hn : n ≠ 0) {f g₀ g : ℝ → ℂ}
    (hg₀ : g₀ ∈ posDefRoots n f) (hg : g ∈ posDefRoots n f) :
    g 0 = g₀ 0 := by
  have hp : g 0 ^ n = g₀ 0 ^ n := by
    have h1 : g 0 ^ n = f 0 := congr_fun hg.2 0
    have h2 : g₀ 0 ^ n = f 0 := congr_fun hg₀.2 0
    exact h1.trans h2.symm
  rw [hg.1.map_zero_eq_ofReal_re, hg₀.1.map_zero_eq_ofReal_re] at hp ⊢
  have hre : (g 0).re ^ n = (g₀ 0).re ^ n := by exact_mod_cast hp
  congr 1
  exact (pow_left_inj₀ hg.1.map_zero_re_pos.le hg₀.1.map_zero_re_pos.le hn).mp hre

/-- For any integer `n ≥ 2` and any `n`-divisible function `f` in $PD_n(\mathbb{R})$ whose essential
support has `2 * k - 1` connected components (`1 ≤ k`), the family `posDefRoots n f` of `n`-th
positive-definite roots of `f` has cardinality at most `n ^ (k - 1)`. -/
theorem card_posDefRoots_le {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) {f : ℝ → ℂ}
    (hf : IsNDivisiblePosDef n f)
    (hcomp : compCount (essentialSupport f) = ((2 * k - 1 : ℕ) : ℕ∞)) :
    (posDefRoots n f).encard ≤ (n : ℕ∞) ^ (k - 1) := by
  classical
  have hn0 : n ≠ 0 := by omega
  let _ : NeZero n := ⟨hn0⟩
  obtain ⟨g₀, hg₀⟩ := hf.posDefRoots_nonempty
  have h0S : 0 ∈ essentialSupport f := hf.isNontrivialContPosDef.zero_mem_essentialSupport
  have hsymS : -essentialSupport f = essentialSupport f :=
    hf.isNontrivialContPosDef.neg_essentialSupport
  have hencard_pos : (posOpenComponents (essentialSupport f)).encard = (k - 1 : ℕ) :=
    encard_posOpenComponents_of_compCount_eq hk h0S hsymS hcomp
  have hfin_pos : (posOpenComponents (essentialSupport f)).Finite :=
    Set.finite_of_encard_eq_coe hencard_pos
  let _ : Fintype (posOpenComponents (essentialSupport f)) := hfin_pos.fintype
  have hcard_pos : Fintype.card (posOpenComponents (essentialSupport f)) = k - 1 := by
    have hcoe : ((Fintype.card (posOpenComponents (essentialSupport f)) : ℕ) : ℕ∞) =
        ((k - 1 : ℕ) : ℕ∞) := by
      rw [Set.coe_fintypeCard, hencard_pos]
    exact Nat.cast_inj.mp hcoe
  have hratio_pow : ∀ (g : posDefRoots n f) (C : posOpenComponents (essentialSupport f)),
      (g.1 (nonempty_of_mem_openComponents C.2.1).some /
        g₀ (nonempty_of_mem_openComponents C.2.1).some) ^ n = 1 := by
    intro g C
    set xC := (nonempty_of_mem_openComponents C.2.1).some
    have hxS : xC ∈ essentialSupport f :=
      subset_of_mem_openComponents C.2.1 (nonempty_of_mem_openComponents C.2.1).some_mem
    have hg_pow : g.1 xC ^ n = f xC := congr_fun g.2.2 xC
    have hg₀_pow : g₀ xC ^ n = f xC := congr_fun hg₀.2 xC
    rw [div_pow, hg_pow, hg₀_pow, div_self hxS]
  let Φ : posDefRoots n f → (posOpenComponents (essentialSupport f) → ZMod n) :=
    fun g C ↦ (exists_unitPhase_of_pow_eq_one (hratio_pow g C)).choose
  have hΦ_spec : ∀ (g : posDefRoots n f) (C : posOpenComponents (essentialSupport f)),
      unitPhase n (Φ g C) =
        g.1 (nonempty_of_mem_openComponents C.2.1).some /
          g₀ (nonempty_of_mem_openComponents C.2.1).some :=
    fun g C ↦ (exists_unitPhase_of_pow_eq_one (hratio_pow g C)).choose_spec
  have hΦ_inj : Function.Injective Φ := by
    intro g₁ g₂ hΦeq
    ext x
    by_cases hxS : x ∈ essentialSupport f
    · have hg₀x : g₀ x ≠ 0 := apply_ne_zero_of_mem_posDefRoots hn0 hg₀ hxS
      have hpos_eq : ∀ {C : Set ℝ} (hC : C ∈ posOpenComponents (essentialSupport f))
          {y : ℝ} (hy : y ∈ C), g₁.1 y = g₂.1 y := by
        intro C hC y hy
        have hg₀y : g₀ y ≠ 0 :=
          apply_ne_zero_of_mem_posDefRoots hn0 hg₀ (subset_of_mem_openComponents hC.1 hy)
        let Csub : posOpenComponents (essentialSupport f) := ⟨C, hC⟩
        set xC := (nonempty_of_mem_openComponents Csub.2.1).some
        have hxC_mem : xC ∈ C := (nonempty_of_mem_openComponents Csub.2.1).some_mem
        have hr₁ := div_eq_on_openComponent_of_mem_posDefRoots hg₀ g₁.2 hC.1 hy hxC_mem
        have hr₂ := div_eq_on_openComponent_of_mem_posDefRoots hg₀ g₂.2 hC.1 hy hxC_mem
        have hmid : g₁.1 xC / g₀ xC = g₂.1 xC / g₀ xC := by
          rw [← hΦ_spec g₁ Csub, ← hΦ_spec g₂ Csub, congr_fun hΦeq Csub]
        exact (div_left_inj₀ hg₀y).mp (hr₁.trans (hmid.trans hr₂.symm))
      have hCx : connectedComponentIn (essentialSupport f) x ∈
          openComponents (essentialSupport f) :=
        connectedComponentIn_mem_openComponents hxS
      have hx_mem : x ∈ connectedComponentIn (essentialSupport f) x :=
        mem_connectedComponentIn hxS
      rcases mem_openComponents_trichotomy hCx with hC0 | hCpos | hCneg
      · have h0_mem : (0 : ℝ) ∈ connectedComponentIn (essentialSupport f) x := by
          rw [hC0]
          exact mem_connectedComponentIn h0S
        have hr₁ := div_eq_on_openComponent_of_mem_posDefRoots hg₀ g₁.2 hCx hx_mem h0_mem
        have hr₂ := div_eq_on_openComponent_of_mem_posDefRoots hg₀ g₂.2 hCx hx_mem h0_mem
        have h0eq : g₁.1 0 / g₀ 0 = g₂.1 0 / g₀ 0 := by
          rw [map_zero_eq_of_mem_posDefRoots hn0 hg₀ g₁.2,
            map_zero_eq_of_mem_posDefRoots hn0 hg₀ g₂.2]
        exact (div_left_inj₀ hg₀x).mp (hr₁.trans (h0eq.trans hr₂.symm))
      · exact hpos_eq hCpos hx_mem
      · have hnCpos : -connectedComponentIn (essentialSupport f) x ∈
            posOpenComponents (essentialSupport f) :=
          (posOpenComponentsNegEquiv hsymS).symm ⟨_, hCneg⟩ |>.2
        have hnx_mem : -x ∈ -connectedComponentIn (essentialSupport f) x :=
          Set.neg_mem_neg.mpr hx_mem
        have hneg_val : g₁.1 (-x) = g₂.1 (-x) := hpos_eq hnCpos hnx_mem
        rw [g₁.2.1.map_neg, g₂.2.1.map_neg] at hneg_val
        exact star_inj.mp hneg_val
    · have hx₁ : x ∉ essentialSupport g₁.1 := by
        rwa [essentialSupport_eq_of_mem_posDefRoots hn0 g₁.2]
      have hx₂ : x ∉ essentialSupport g₂.1 := by
        rwa [essentialSupport_eq_of_mem_posDefRoots hn0 g₂.2]
      rw [mem_essentialSupport_iff, not_not] at hx₁ hx₂
      rw [hx₁, hx₂]
  have hcard_le : ENat.card (posDefRoots n f) ≤
      ENat.card (posOpenComponents (essentialSupport f) → ZMod n) :=
    ENat.card_le_card_of_injective hΦ_inj
  rw [ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card, Fintype.card_fun, ZMod.card,
    hcard_pos, Nat.cast_pow] at hcard_le
  exact hcard_le

end Papers.arxiv_2210_03503
