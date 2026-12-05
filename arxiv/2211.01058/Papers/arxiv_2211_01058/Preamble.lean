module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Brier, David Naccache, Ofer
   Yifrach-Stav, "A Note on the Ramanujan Machine", arXiv:2211.01058,
   https://arxiv.org/abs/2211.01058. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Equivalence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.ConvergentsEquiv
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.Algebra.ContinuedFractions.TerminatedStable
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theoretical Preamble and Matrix Recurrence for Ramanujan-Machine Continued Fractions

This file formalizes the algebraic continued-fraction framework, denominator-clearing gauge
transformations, quartic numerator reductions, and `4 × 4` transfer-matrix state recurrence from
Brier, Naccache, and Yifrach-Stav, *A Note on the Ramanujan Machine* (`arXiv:2211.01058`), under
standard Lean axioms.

Given two sequences `f g : ℤ → K` over a field `K`, one associates the partial numerators
`aₙ = -f(n)²` (`n ≥ 1`, stored at `0`-based stream index `n - 1` via `partNumCoeff`) and partial
denominators `bₙ = (f(n + 1) g(n + 1) + f(n) g(n - 1)) / g(n)` (`partDenCoeff`). When the initial
head term satisfies either `g(0) = 1` with `b₀ = f(1) g(1)` (`ramanujanPreambleGCF`) or `f(0) = 0`
with `b₀ = (f(1) g(1) + f(0) g(-1)) / g(0)` (`ramanujanGCF`), the numerator continuants admit a
multiplicative closed form while the continuant determinant reduces to the squared prefix product
`prefixProd f n ^ 2`. Consequently, the reciprocal convergents `dens n / nums n` telescope into
finite sums of `1 / (f(i + 1) g(i) g(i + 1))` (scaled by `g(0)²` for general `g(0) ≠ 0`), bridging
continued-fraction limits (`convs` and `convs'`) to infinite series over `ℝ`.

## Main declarations

* `Papers.«arxiv-2211.01058».partNumCoeff`, `Papers.«arxiv-2211.01058».partDenCoeff`,
  `Papers.«arxiv-2211.01058».ramanujanBaseGCF`, `Papers.«arxiv-2211.01058».ramanujanPreambleGCF`,
  `Papers.«arxiv-2211.01058».ramanujanGCF`, `Papers.«arxiv-2211.01058».prefixProd`,
  `Papers.«arxiv-2211.01058».prefixProdInt`: generalized continued-fraction constructions and prefix
  products together with initial conditions and two-step continuant recurrences.
* `Papers.«arxiv-2211.01058».errata_preamble_nums_counterexample`: rational counterexample (`f(z) =
  z²`, `g(z) = z + 2`) showing that without `g(0) = 1` or dividing `b₀` by `g(0)`, the literal
  initial condition `b₀ = f(1) g(1)` breaks `p₋₁ = F₋₁ g(0)`, `p₁ = F₁ g(2)`, and the finite
  telescoping sum.
* `Papers.«arxiv-2211.01058».nums_ramanujanPreambleGCF`,
  `Papers.«arxiv-2211.01058».nums_ramanujanGCF`,
  `Papers.«arxiv-2211.01058».det_ramanujanBaseGCF_step`,
  `Papers.«arxiv-2211.01058».det_ramanujanBaseGCF`,
  `Papers.«arxiv-2211.01058».dens_div_nums_ramanujanPreambleGCF`,
  `Papers.«arxiv-2211.01058».dens_div_nums_ramanujanGCF`,
  `Papers.«arxiv-2211.01058».convs_eq_convs'_of_tail_ne_zero`: closed-form numerators,
  anti-recurrence and product determinant identities, finite telescoping sums, and unconditional
  `convs = convs'` agreement whenever truncated tail evaluations are nonzero.
* `Papers.«arxiv-2211.01058».ramanujanTerm`, `Papers.«arxiv-2211.01058».ramanujanLimit`,
  `Papers.«arxiv-2211.01058».ramanujanRealGCF`,
  `Papers.«arxiv-2211.01058».hasSum_ramanujanTerm_bridge`,
  `Papers.«arxiv-2211.01058».tendsto_convs_ramanujanRealGCF`,
  `Papers.«arxiv-2211.01058».tendsto_convs'_ramanujanRealGCF`,
  `Papers.«arxiv-2211.01058».tendsto_convs_ramanujanPreambleGCF`: real infinite-series interface and
  convergence bridges for both recursive and direct continued-fraction convergents.
* `Papers.«arxiv-2211.01058».pythagorasB`, `Papers.«arxiv-2211.01058».pythagoras_ident`,
  `Papers.«arxiv-2211.01058».forall_pythagoras_ident_eq_zero_iff`: polynomial identification for the
  quartic example `bₙ = n⁴ + (n + 1)⁴ + 2(n² + (n + 1)²)`.
* `Papers.«arxiv-2211.01058».ramanujanTailClearedGCF`,
  `Papers.«arxiv-2211.01058».ramanujanClearedGCF`,
  `Papers.«arxiv-2211.01058».convs_ramanujanTailClearedGCF`,
  `Papers.«arxiv-2211.01058».convs'_ramanujanTailClearedGCF`,
  `Papers.«arxiv-2211.01058».convs_ramanujanClearedGCF`,
  `Papers.«arxiv-2211.01058».convs'_ramanujanClearedGCF`: denominator-clearing equivalence
  transformations and `g(0)`-scaled polynomialized continued fractions.
* `Papers.«arxiv-2211.01058».quarticNum`, `Papers.«arxiv-2211.01058».step5GLiteral`,
  `Papers.«arxiv-2211.01058».errata_step5_quartic_counterexample`,
  `Papers.«arxiv-2211.01058».step5G`, `Papers.«arxiv-2211.01058».quarticNum_div_eq_step5G`: quartic
  change-of-variable chain, counterexample to the literal `+\beta_1` declaration, and repaired
  `+\gamma_1` factorization.
* `Papers.«arxiv-2211.01058».cfStateStep`, `Papers.«arxiv-2211.01058».cfStateVec`,
  `Papers.«arxiv-2211.01058».cfStateVec_eq`,
  `Papers.«arxiv-2211.01058».cfStateVec_div_eq_dens_div_nums`: `4 × 4` transfer-matrix recurrence
  computing `(pₙ₋₁, qₙ₋₁, pₙ, qₙ)` and its ratio `qₙ / pₙ`.

## Source correspondence

* Section 2, continued-fraction recurrences, prefix products, closed-form numerators, determinant
  identity, and telescoping convergent sums (`main.tex`, lines 143–239): `partNumCoeff`,
  `partDenCoeff`, `ramanujanBaseGCF`, `ramanujanPreambleGCF`, `prefixProd`, `prefixProdInt`,
  `nums_ramanujanPreambleGCF`, `det_ramanujanBaseGCF_step`, `det_ramanujanBaseGCF`,
  `dens_div_nums_ramanujanPreambleGCF`, `tendsto_convs_ramanujanPreambleGCF`.
* Section 2, Example 2.1 (`main.tex`, lines 241–249): `pythagorasB`, `pythagoras_ident`,
  `forall_pythagoras_ident_eq_zero_iff`, `pythagorasB_solution_two_one`, `pythagorasB_zero`.
* Section 2, Step 1 denominator clearing (`main.tex`, lines 253–274): `ramanujanGCF`,
  `ramanujanTailClearedGCF`, `ramanujanClearedGCF`, `convs_ramanujanTailClearedGCF`,
  `convs'_ramanujanTailClearedGCF`, `convs_ramanujanClearedGCF`, `convs'_ramanujanClearedGCF`.
* Section 2, Steps 2–9 quartic reduction (`main.tex`, lines 275–309): `quarticNum`,
  `quarticNum_step3`, `quarticNum_step4`, `quarticNum_step5_scale`, `quarticNum_step6`,
  `step5GLiteral`, `step5G`, `step5G_sub_one`, `quarticNum_div_eq_step5G`.
* Section 3, `f(0) = 0` specialization, infinite-sum formula, and `4 × 4` matrix loop (`main.tex`,
  lines 312–348): `nums_ramanujanGCF`, `dens_div_nums_ramanujanGCF`, `ramanujanTerm`,
  `ramanujanLimit`, `ramanujanRealGCF`, `hasSum_ramanujanTerm_bridge`, `cfStateStep`, `cfStateVec`,
  `cfStateVec_eq`, `cfStateVec_div_eq_dens_div_nums`.
-/

@[expose] public section

namespace Papers.arxiv_2211_01058

/-! ### 1. Continued-Fraction Constructions and Prefix Products -/

section Constructions

variable {K : Type*} [Field K]

/-- The `n`-th (`0`-indexed) partial numerator `-f(n + 1)²` of the Ramanujan-Machine generalized
continued fraction associated to `f : ℤ → K`, corresponding to `a_{n+1} = -f(n + 1)²`. -/
def partNumCoeff (f : ℤ → K) (n : ℕ) : K :=
  -f ((n : ℤ) + 1) ^ 2

/-- Explicit formula for `partNumCoeff`. -/
theorem partNumCoeff_def (f : ℤ → K) (n : ℕ) :
    partNumCoeff f n = -f ((n : ℤ) + 1) ^ 2 :=
  rfl

@[simp, grind =]
theorem partNumCoeff_zero (f : ℤ → K) :
    partNumCoeff f 0 = -f 1 ^ 2 := by
  simp [partNumCoeff]

/-- The `n`-th (`0`-indexed) partial denominator
`(f(n + 2) g(n + 2) + f(n + 1) g(n)) / g(n + 1)` associated to `f g : ℤ → K`, corresponding to
`b_{n+1}` for `n ≥ 0`. -/
def partDenCoeff (f g : ℤ → K) (n : ℕ) : K :=
  (f ((n : ℤ) + 2) * g ((n : ℤ) + 2) + f ((n : ℤ) + 1) * g n) / g ((n : ℤ) + 1)

/-- Explicit formula for `partDenCoeff`. -/
theorem partDenCoeff_def (f g : ℤ → K) (n : ℕ) :
    partDenCoeff f g n =
      (f ((n : ℤ) + 2) * g ((n : ℤ) + 2) + f ((n : ℤ) + 1) * g n) / g ((n : ℤ) + 1) :=
  rfl

@[simp, grind =]
theorem partDenCoeff_zero (f g : ℤ → K) :
    partDenCoeff f g 0 = (f 2 * g 2 + f 1 * g 0) / g 1 := by
  simp [partDenCoeff]

/-- Generalized continued fraction over `K` with prescribed head term `b₀` and infinite partial
pair stream `n ↦ ⟨partNumCoeff f n, partDenCoeff f g n⟩`. -/
def ramanujanBaseGCF (b₀ : K) (f g : ℤ → K) : GenContFract K where
  h := b₀
  s := Stream'.Seq.ofStream fun n : ℕ ↦ ⟨partNumCoeff f n, partDenCoeff f g n⟩

/-- Explicit constructor formula for `ramanujanBaseGCF`. -/
theorem ramanujanBaseGCF_def (b₀ : K) (f g : ℤ → K) :
    ramanujanBaseGCF b₀ f g =
      ⟨b₀, Stream'.Seq.ofStream fun n : ℕ ↦ ⟨partNumCoeff f n, partDenCoeff f g n⟩⟩ :=
  rfl

@[simp, grind =]
theorem ramanujanBaseGCF_h (b₀ : K) (f g : ℤ → K) :
    (ramanujanBaseGCF b₀ f g).h = b₀ :=
  rfl

@[simp, grind =]
theorem ramanujanBaseGCF_s_get? (b₀ : K) (f g : ℤ → K) (n : ℕ) :
    (ramanujanBaseGCF b₀ f g).s.get? n = some ⟨partNumCoeff f n, partDenCoeff f g n⟩ :=
  rfl

@[simp, grind =]
theorem ramanujanBaseGCF_partNums_get? (b₀ : K) (f g : ℤ → K) (n : ℕ) :
    (ramanujanBaseGCF b₀ f g).partNums.get? n = some (partNumCoeff f n) :=
  rfl

@[simp, grind =]
theorem ramanujanBaseGCF_partDens_get? (b₀ : K) (f g : ℤ → K) (n : ℕ) :
    (ramanujanBaseGCF b₀ f g).partDens.get? n = some (partDenCoeff f g n) :=
  rfl

@[simp]
theorem not_terminatedAt_ramanujanBaseGCF (b₀ : K) (f g : ℤ → K) (n : ℕ) :
    ¬(ramanujanBaseGCF b₀ f g).TerminatedAt n := by
  simp [GenContFract.TerminatedAt, Stream'.Seq.TerminatedAt]

/-- Generalized continued fraction with the initial head term `b₀ = f(1) g(1)` corresponding to the
normalization `g(0) = 1`. -/
def ramanujanPreambleGCF (f g : ℤ → K) : GenContFract K :=
  ramanujanBaseGCF (f 1 * g 1) f g

/-- Explicit definition of `ramanujanPreambleGCF`. -/
theorem ramanujanPreambleGCF_def (f g : ℤ → K) :
    ramanujanPreambleGCF f g = ramanujanBaseGCF (f 1 * g 1) f g :=
  rfl

@[simp, grind =]
theorem ramanujanPreambleGCF_h (f g : ℤ → K) :
    (ramanujanPreambleGCF f g).h = f 1 * g 1 :=
  rfl

@[simp, grind =]
theorem ramanujanPreambleGCF_s_get? (f g : ℤ → K) (n : ℕ) :
    (ramanujanPreambleGCF f g).s.get? n = some ⟨partNumCoeff f n, partDenCoeff f g n⟩ :=
  rfl

/-- Generalized continued fraction with general initial head term
`b₀ = (f(1) g(1) + f(0) g(-1)) / g(0)`, used in the denominator-clearing reduction and the
implementation recurrence. -/
def ramanujanGCF (f g : ℤ → K) : GenContFract K :=
  ramanujanBaseGCF ((f 1 * g 1 + f 0 * g (-1)) / g 0) f g

/-- Explicit definition of `ramanujanGCF`. -/
theorem ramanujanGCF_def (f g : ℤ → K) :
    ramanujanGCF f g = ramanujanBaseGCF ((f 1 * g 1 + f 0 * g (-1)) / g 0) f g :=
  rfl

@[simp, grind =]
theorem ramanujanGCF_h (f g : ℤ → K) :
    (ramanujanGCF f g).h = (f 1 * g 1 + f 0 * g (-1)) / g 0 :=
  rfl

@[simp, grind =]
theorem ramanujanGCF_s_get? (f g : ℤ → K) (n : ℕ) :
    (ramanujanGCF f g).s.get? n = some ⟨partNumCoeff f n, partDenCoeff f g n⟩ :=
  rfl

theorem ramanujanGCF_h_of_f_zero (f g : ℤ → K) (hf0 : f 0 = 0) :
    (ramanujanGCF f g).h = f 1 * g 1 / g 0 := by
  simp [ramanujanGCF_h, hf0]

theorem ramanujanGCF_eq_preamble (f g : ℤ → K) (hf0 : f 0 = 0) (hg0 : g 0 = 1) :
    ramanujanGCF f g = ramanujanPreambleGCF f g := by
  simp [ramanujanGCF_def, ramanujanPreambleGCF_def, hf0, hg0]

/-- Prefix product `Fₙ = ∏_{i=1}^{n+1} f(i)` indexed by `n : ℕ` (`i = 0, …, n` shifted by `+ 1`). -/
def prefixProd (f : ℤ → K) (n : ℕ) : K :=
  ∏ i ∈ Finset.range (n + 1), f ((i : ℤ) + 1)

/-- Explicit formula for `prefixProd`. -/
theorem prefixProd_def (f : ℤ → K) (n : ℕ) :
    prefixProd f n = ∏ i ∈ Finset.range (n + 1), f ((i : ℤ) + 1) :=
  rfl

@[simp, grind =]
theorem prefixProd_zero (f : ℤ → K) :
    prefixProd f 0 = f 1 := by
  simp [prefixProd]

@[simp, grind =]
theorem prefixProd_succ (f : ℤ → K) (n : ℕ) :
    prefixProd f (n + 1) = prefixProd f n * f ((n : ℤ) + 2) := by
  rw [prefixProd, Finset.prod_range_succ, ← prefixProd]
  have hc : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by omega
  rw [hc]

theorem prefixProd_ne_zero {f : ℤ → K} (hf : ∀ n : ℕ, f ((n : ℤ) + 1) ≠ 0) (n : ℕ) :
    prefixProd f n ≠ 0 := by
  induction n with
  | zero => simpa using hf 0
  | succ n ih =>
    rw [prefixProd_succ]
    exact mul_ne_zero ih (by simpa [add_assoc] using hf (n + 1))

/-- Integer-indexed extension of the prefix product satisfying `F_{-1} = 1` and
`F_n = prefixProd f n` for all `n : ℕ` (with `1` on all negative indices). -/
def prefixProdInt (f : ℤ → K) : ℤ → K
  | Int.ofNat n => prefixProd f n
  | Int.negSucc _ => 1

/-- Explicit definition of `prefixProdInt`. -/
theorem prefixProdInt_def (f : ℤ → K) (z : ℤ) :
    prefixProdInt f z =
      match z with
      | Int.ofNat n => prefixProd f n
      | Int.negSucc _ => 1 :=
  rfl

@[simp, grind =]
theorem prefixProdInt_neg_one (f : ℤ → K) :
    prefixProdInt f (-1) = 1 :=
  rfl

@[simp, grind =]
theorem prefixProdInt_natCast (f : ℤ → K) (n : ℕ) :
    prefixProdInt f n = prefixProd f n :=
  rfl

@[simp]
theorem prefixProdInt_zero (f : ℤ → K) :
    prefixProdInt f 0 = f 1 :=
  prefixProd_zero f

/-! #### Continuant initial conditions and two-step recurrences -/

@[simp]
theorem contsAux_ramanujanBaseGCF_zero (b₀ : K) (f g : ℤ → K) :
    (ramanujanBaseGCF b₀ f g).contsAux 0 = ⟨1, 0⟩ :=
  rfl

@[simp]
theorem contsAux_ramanujanBaseGCF_one (b₀ : K) (f g : ℤ → K) :
    (ramanujanBaseGCF b₀ f g).contsAux 1 = ⟨b₀, 1⟩ :=
  rfl

@[simp]
theorem nums_ramanujanBaseGCF_zero (b₀ : K) (f g : ℤ → K) :
    (ramanujanBaseGCF b₀ f g).nums 0 = b₀ :=
  rfl

@[simp]
theorem dens_ramanujanBaseGCF_zero (b₀ : K) (f g : ℤ → K) :
    (ramanujanBaseGCF b₀ f g).dens 0 = 1 :=
  rfl

theorem nums_ramanujanBaseGCF_one (b₀ : K) (f g : ℤ → K) :
    (ramanujanBaseGCF b₀ f g).nums 1 = partDenCoeff f g 0 * b₀ + partNumCoeff f 0 :=
  GenContFract.first_num_eq (ramanujanBaseGCF_s_get? b₀ f g 0)

theorem dens_ramanujanBaseGCF_one (b₀ : K) (f g : ℤ → K) :
    (ramanujanBaseGCF b₀ f g).dens 1 = partDenCoeff f g 0 :=
  GenContFract.first_den_eq (ramanujanBaseGCF_s_get? b₀ f g 0)

theorem nums_ramanujanBaseGCF_add_two (b₀ : K) (f g : ℤ → K) (n : ℕ) :
    (ramanujanBaseGCF b₀ f g).nums (n + 2) =
      partDenCoeff f g (n + 1) * (ramanujanBaseGCF b₀ f g).nums (n + 1) +
        partNumCoeff f (n + 1) * (ramanujanBaseGCF b₀ f g).nums n :=
  GenContFract.nums_recurrence (ramanujanBaseGCF_s_get? b₀ f g (n + 1)) rfl rfl

theorem dens_ramanujanBaseGCF_add_two (b₀ : K) (f g : ℤ → K) (n : ℕ) :
    (ramanujanBaseGCF b₀ f g).dens (n + 2) =
      partDenCoeff f g (n + 1) * (ramanujanBaseGCF b₀ f g).dens (n + 1) +
        partNumCoeff f (n + 1) * (ramanujanBaseGCF b₀ f g).dens n :=
  GenContFract.dens_recurrence (ramanujanBaseGCF_s_get? b₀ f g (n + 1)) rfl rfl

theorem contsAux_ramanujanBaseGCF_add_two (b₀ : K) (f g : ℤ → K) (n : ℕ) :
    (ramanujanBaseGCF b₀ f g).contsAux (n + 2) =
      ⟨partDenCoeff f g n * ((ramanujanBaseGCF b₀ f g).contsAux (n + 1)).a +
          partNumCoeff f n * ((ramanujanBaseGCF b₀ f g).contsAux n).a,
        partDenCoeff f g n * ((ramanujanBaseGCF b₀ f g).contsAux (n + 1)).b +
          partNumCoeff f n * ((ramanujanBaseGCF b₀ f g).contsAux n).b⟩ :=
  GenContFract.contsAux_recurrence (ramanujanBaseGCF_s_get? b₀ f g n) rfl rfl

end Constructions

/-! ### 2. Closed Form for `pₙ`, Determinant Identity, Telescoping Sum & Counterexample -/

section ClosedFormsAndTelescoping

/-- Concrete rational counterexample `f(z) = z²`, `g(z) = z + 2`: both `f` and `g` are nonzero on
all positive integers, yet under the unnormalized head `b₀ = f(1) g(1)` (`ramanujanPreambleGCF`),
`p₋₁ ≠ F₋₁ g(0)`, `p₁ ≠ F₁ g(2)`, and `q₁ / p₁` disagrees with the unscaled telescoping sum. -/
theorem errata_preamble_nums_counterexample :
    let f : ℤ → ℚ := fun z ↦ (z : ℚ) ^ 2
    let g : ℤ → ℚ := fun z ↦ (z : ℚ) + 2
    (∀ n : ℕ, f ((n : ℤ) + 1) ≠ 0) ∧
      (∀ n : ℕ, g ((n : ℤ) + 1) ≠ 0) ∧
      ((ramanujanPreambleGCF f g).contsAux 0).a ≠ prefixProdInt f (-1) * g 0 ∧
      (ramanujanPreambleGCF f g).nums 1 ≠ prefixProd f 1 * g 2 ∧
      (ramanujanPreambleGCF f g).dens 1 / (ramanujanPreambleGCF f g).nums 1 ≠
        ∑ i ∈ Finset.range 2, 1 / (f ((i : ℤ) + 1) * g i * g ((i : ℤ) + 1)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hpos : (0 : ℚ) < ((n : ℤ) + 1 : ℤ) := by positivity
    exact pow_ne_zero 2 hpos.ne'
  · intro n
    have hpos : (0 : ℚ) < (((n : ℤ) + 1 : ℤ) : ℚ) + 2 := by positivity
    exact hpos.ne'
  · norm_num [ramanujanPreambleGCF, prefixProdInt_neg_one]
  · rw [ramanujanPreambleGCF, nums_ramanujanBaseGCF_one]
    norm_num [partDenCoeff, partNumCoeff, prefixProd, Finset.prod_range_succ]
  · rw [ramanujanPreambleGCF, nums_ramanujanBaseGCF_one, dens_ramanujanBaseGCF_one]
    norm_num [partDenCoeff, partNumCoeff, Finset.sum_range_succ]

section FieldIdentities

variable {K : Type*} [Field K]

/-- Sharp repair under `g(0) = 1`: at index `n = -1`, `p₋₁ = 1 = F₋₁ g(0)`. -/
theorem contsAux_zero_a_ramanujanPreambleGCF {f g : ℤ → K} (hg0 : g 0 = 1) :
    ((ramanujanPreambleGCF f g).contsAux 0).a = prefixProdInt f (-1) * g 0 := by
  simp [ramanujanPreambleGCF, hg0]

/-- Sharp repair under `g(0) = 1`: if `g(n + 1) ≠ 0` for all `n : ℕ`, then the numerators of
`ramanujanPreambleGCF f g` satisfy `pₙ = Fₙ g(n + 1)` for all `n : ℕ`. -/
theorem nums_ramanujanPreambleGCF {f g : ℤ → K} (hg0 : g 0 = 1)
    (hg : ∀ n : ℕ, g ((n : ℤ) + 1) ≠ 0) (n : ℕ) :
    (ramanujanPreambleGCF f g).nums n = prefixProd f n * g ((n : ℤ) + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [ramanujanPreambleGCF, prefixProd]
    | 1 =>
      rw [ramanujanPreambleGCF, nums_ramanujanBaseGCF_one, partDenCoeff_zero, partNumCoeff_zero,
        prefixProd_succ, prefixProd_zero, hg0]
      have hc0 : ((0 : ℕ) : ℤ) + 2 = 2 := by omega
      have hc1 : ((1 : ℕ) : ℤ) + 1 = 2 := by omega
      rw [hc0, hc1]
      have hg1 : g 1 ≠ 0 := by simpa using hg 0
      field_simp [hg1]
      ring
    | m + 2 =>
      have ihm : (ramanujanPreambleGCF f g).nums m = prefixProd f m * g ((m : ℤ) + 1) :=
        ih m (by omega)
      have ihm1 : (ramanujanPreambleGCF f g).nums (m + 1) =
          prefixProd f (m + 1) * g ((m : ℤ) + 2) := by
        simpa [add_assoc] using ih (m + 1) (by omega)
      rw [ramanujanPreambleGCF, nums_ramanujanBaseGCF_add_two]
      change partDenCoeff f g (m + 1) * (ramanujanPreambleGCF f g).nums (m + 1) +
          partNumCoeff f (m + 1) * (ramanujanPreambleGCF f g).nums m =
        prefixProd f (m + 2) * g (((m + 2 : ℕ) : ℤ) + 1)
      rw [ihm1, ihm, partDenCoeff_def, partNumCoeff_def, prefixProd_succ f (m + 1),
        prefixProd_succ f m]
      have hgm2 : g ((m : ℤ) + 2) ≠ 0 := by simpa [add_assoc] using hg (m + 1)
      have hc1 : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by omega
      have hc2 : ((m + 1 : ℕ) : ℤ) + 2 = (m : ℤ) + 3 := by omega
      have hc3 : ((m + 2 : ℕ) : ℤ) + 1 = (m : ℤ) + 3 := by omega
      have hc4 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
      rw [hc1, hc2, hc3, hc4]
      field_simp [hgm2]
      ring

/-- Sharp repair for general `g(0) ≠ 0` under `f(0) = 0`: on `ramanujanGCF f g`, the numerators
satisfy `pₙ = Fₙ g(n + 1) / g(0)` for all `n : ℕ` (and `p₋₁ = 1 = F₋₁ g(0) / g(0)`). -/
theorem nums_ramanujanGCF {f g : ℤ → K} (hf0 : f 0 = 0)
    (hg : ∀ z : ℤ, 0 ≤ z → g z ≠ 0) (n : ℕ) :
    (ramanujanGCF f g).nums n = prefixProd f n * g ((n : ℤ) + 1) / g 0 := by
  have hg0 : g 0 ≠ 0 := hg 0 le_rfl
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [ramanujanGCF, hf0]
    | 1 =>
      rw [ramanujanGCF, nums_ramanujanBaseGCF_one, partDenCoeff_zero, partNumCoeff_zero,
        prefixProd_succ, prefixProd_zero, hf0]
      have hc0 : ((0 : ℕ) : ℤ) + 2 = 2 := by omega
      have hc1 : ((1 : ℕ) : ℤ) + 1 = 2 := by omega
      rw [hc0, hc1]
      have hg1 : g 1 ≠ 0 := hg 1 (by omega)
      field_simp [hg0, hg1]
      ring
    | m + 2 =>
      have ihm : (ramanujanGCF f g).nums m = prefixProd f m * g ((m : ℤ) + 1) / g 0 :=
        ih m (by omega)
      have ihm1 : (ramanujanGCF f g).nums (m + 1) =
          prefixProd f (m + 1) * g ((m : ℤ) + 2) / g 0 := by
        simpa [add_assoc] using ih (m + 1) (by omega)
      rw [ramanujanGCF, nums_ramanujanBaseGCF_add_two]
      change partDenCoeff f g (m + 1) * (ramanujanGCF f g).nums (m + 1) +
          partNumCoeff f (m + 1) * (ramanujanGCF f g).nums m =
        prefixProd f (m + 2) * g (((m + 2 : ℕ) : ℤ) + 1) / g 0
      rw [ihm1, ihm, partDenCoeff_def, partNumCoeff_def, prefixProd_succ f (m + 1),
        prefixProd_succ f m]
      have hgm2 : g ((m : ℤ) + 2) ≠ 0 := hg ((m : ℤ) + 2) (by positivity)
      have hc1 : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by omega
      have hc2 : ((m + 1 : ℕ) : ℤ) + 2 = (m : ℤ) + 3 := by omega
      have hc3 : ((m + 2 : ℕ) : ℤ) + 1 = (m : ℤ) + 3 := by omega
      have hc4 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
      rw [hc1, hc2, hc3, hc4]
      field_simp [hg0, hgm2]
      ring

/-- Convenience variant of `nums_ramanujanGCF` assuming `∀ n : ℕ, g n ≠ 0` (`n : ℕ` coerced to
`ℤ`). -/
theorem nums_ramanujanGCF_of_nat {f g : ℤ → K} (hf0 : f 0 = 0)
    (hg : ∀ n : ℕ, g n ≠ 0) (n : ℕ) :
    (ramanujanGCF f g).nums n = prefixProd f n * g ((n : ℤ) + 1) / g 0 := by
  refine nums_ramanujanGCF hf0 ?_ n
  intro z hz
  lift z to ℕ using hz
  exact hg z

theorem nums_ramanujanPreambleGCF_ne_zero {f g : ℤ → K} (hg0 : g 0 = 1)
    (hf : ∀ n : ℕ, f ((n : ℤ) + 1) ≠ 0) (hg : ∀ n : ℕ, g ((n : ℤ) + 1) ≠ 0) (n : ℕ) :
    (ramanujanPreambleGCF f g).nums n ≠ 0 := by
  rw [nums_ramanujanPreambleGCF hg0 hg n]
  exact mul_ne_zero (prefixProd_ne_zero hf n) (hg n)

theorem nums_ramanujanGCF_ne_zero {f g : ℤ → K} (hf0 : f 0 = 0)
    (hf : ∀ n : ℕ, f ((n : ℤ) + 1) ≠ 0) (hg : ∀ n : ℕ, g n ≠ 0) (n : ℕ) :
    (ramanujanGCF f g).nums n ≠ 0 := by
  rw [nums_ramanujanGCF_of_nat hf0 hg n]
  have hg_succ : g ((n : ℤ) + 1) ≠ 0 := by simpa using hg (n + 1)
  exact div_ne_zero (mul_ne_zero (prefixProd_ne_zero hf n) hg_succ) (by simpa using hg 0)

/-- One-step determinant anti-recurrence
`q_{n+2} p_{n+1} - q_{n+1} p_{n+2} = -a_{n+2} (q_{n+1} p_n - q_n p_{n+1})` for any `b₀ : K`. -/
theorem det_ramanujanBaseGCF_step (b₀ : K) (f g : ℤ → K) (n : ℕ) :
    (ramanujanBaseGCF b₀ f g).dens (n + 2) * (ramanujanBaseGCF b₀ f g).nums (n + 1) -
      (ramanujanBaseGCF b₀ f g).dens (n + 1) * (ramanujanBaseGCF b₀ f g).nums (n + 2) =
      -partNumCoeff f (n + 1) *
        ((ramanujanBaseGCF b₀ f g).dens (n + 1) * (ramanujanBaseGCF b₀ f g).nums n -
          (ramanujanBaseGCF b₀ f g).dens n * (ramanujanBaseGCF b₀ f g).nums (n + 1)) := by
  rw [nums_ramanujanBaseGCF_add_two, dens_ramanujanBaseGCF_add_two]
  ring

/-- Auxiliary `contsAux`-indexed one-step determinant anti-recurrence covering `n = 0` (`p₋₁, q₋₁`
to `p₀, q₀`) uniformly. -/
theorem det_contsAux_ramanujanBaseGCF_step (b₀ : K) (f g : ℤ → K) (n : ℕ) :
    ((ramanujanBaseGCF b₀ f g).contsAux (n + 2)).b *
        ((ramanujanBaseGCF b₀ f g).contsAux (n + 1)).a -
      ((ramanujanBaseGCF b₀ f g).contsAux (n + 1)).b *
        ((ramanujanBaseGCF b₀ f g).contsAux (n + 2)).a =
      -partNumCoeff f n *
        (((ramanujanBaseGCF b₀ f g).contsAux (n + 1)).b *
            ((ramanujanBaseGCF b₀ f g).contsAux n).a -
          ((ramanujanBaseGCF b₀ f g).contsAux n).b *
            ((ramanujanBaseGCF b₀ f g).contsAux (n + 1)).a) := by
  rw [contsAux_ramanujanBaseGCF_add_two]
  dsimp only
  ring

/-- Closed product formula for the continuant determinant:
`q_{n+1} p_n - q_n p_{n+1} = (F_n)²` for every head `b₀ : K` and all `n : ℕ`. -/
theorem det_ramanujanBaseGCF (b₀ : K) (f g : ℤ → K) (n : ℕ) :
    (ramanujanBaseGCF b₀ f g).dens (n + 1) * (ramanujanBaseGCF b₀ f g).nums n -
      (ramanujanBaseGCF b₀ f g).dens n * (ramanujanBaseGCF b₀ f g).nums (n + 1) =
      prefixProd f n ^ 2 := by
  have hdet := (ramanujanBaseGCF b₀ f g).determinant (n := n)
  have hswap :
      (ramanujanBaseGCF b₀ f g).dens (n + 1) * (ramanujanBaseGCF b₀ f g).nums n -
        (ramanujanBaseGCF b₀ f g).dens n * (ramanujanBaseGCF b₀ f g).nums (n + 1) =
      (ramanujanBaseGCF b₀ f g).nums n * (ramanujanBaseGCF b₀ f g).dens (n + 1) -
        (ramanujanBaseGCF b₀ f g).dens n * (ramanujanBaseGCF b₀ f g).nums (n + 1) := by
    ring
  rw [hswap, hdet, prefixProd_def, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [partNumCoeff]

/-- Single telescoping step for `q_{n+1} / p_{n+1} - q_n / p_n` under `g(0) = 1`. -/
theorem dens_div_nums_sub_ramanujanPreambleGCF {f g : ℤ → K} (hg0 : g 0 = 1)
    (hf : ∀ n : ℕ, f ((n : ℤ) + 1) ≠ 0) (hg : ∀ n : ℕ, g ((n : ℤ) + 1) ≠ 0) (n : ℕ) :
    (ramanujanPreambleGCF f g).dens (n + 1) / (ramanujanPreambleGCF f g).nums (n + 1) -
      (ramanujanPreambleGCF f g).dens n / (ramanujanPreambleGCF f g).nums n =
      1 / (f ((n : ℤ) + 2) * g ((n : ℤ) + 1) * g ((n : ℤ) + 2)) := by
  have hp_n : (ramanujanPreambleGCF f g).nums n ≠ 0 :=
    nums_ramanujanPreambleGCF_ne_zero hg0 hf hg n
  have hp_n1 : (ramanujanPreambleGCF f g).nums (n + 1) ≠ 0 :=
    nums_ramanujanPreambleGCF_ne_zero hg0 hf hg (n + 1)
  have hFn : prefixProd f n ≠ 0 := prefixProd_ne_zero hf n
  have hfn2 : f ((n : ℤ) + 2) ≠ 0 := by simpa [add_assoc] using hf (n + 1)
  have hgn1 : g ((n : ℤ) + 1) ≠ 0 := hg n
  have hgn2 : g ((n : ℤ) + 2) ≠ 0 := by simpa [add_assoc] using hg (n + 1)
  rw [div_sub_div _ _ hp_n1 hp_n]
  have hnum :
      (ramanujanPreambleGCF f g).dens (n + 1) * (ramanujanPreambleGCF f g).nums n -
        (ramanujanPreambleGCF f g).nums (n + 1) * (ramanujanPreambleGCF f g).dens n =
      prefixProd f n ^ 2 := by
    simpa [ramanujanPreambleGCF, mul_comm] using det_ramanujanBaseGCF (f 1 * g 1) f g n
  rw [hnum, nums_ramanujanPreambleGCF hg0 hg n, nums_ramanujanPreambleGCF hg0 hg (n + 1),
    prefixProd_succ]
  have hg_cast : g (((n + 1 : ℕ) : ℤ) + 1) = g ((n : ℤ) + 2) := by
    have hc : (((n + 1 : ℕ) : ℤ) + 1) = (n : ℤ) + 2 := by omega
    rw [hc]
  rw [hg_cast]
  field_simp [hFn, hfn2, hgn1, hgn2]

/-- Finite telescoping convergent formula under `g(0) = 1`:
`q_n / p_n = ∑_{i=0}^n 1 / (f(i + 1) g(i) g(i + 1))`. -/
theorem dens_div_nums_ramanujanPreambleGCF {f g : ℤ → K} (hg0 : g 0 = 1)
    (hf : ∀ n : ℕ, f ((n : ℤ) + 1) ≠ 0) (hg : ∀ n : ℕ, g ((n : ℤ) + 1) ≠ 0) (n : ℕ) :
    (ramanujanPreambleGCF f g).dens n / (ramanujanPreambleGCF f g).nums n =
      ∑ i ∈ Finset.range (n + 1), 1 / (f ((i : ℤ) + 1) * g i * g ((i : ℤ) + 1)) := by
  induction n with
  | zero =>
    simp [ramanujanPreambleGCF, hg0]
  | succ n ih =>
    have hstep := dens_div_nums_sub_ramanujanPreambleGCF hg0 hf hg n
    rw [Finset.sum_range_succ, ← ih]
    have hcast :
        1 / (f (((n + 1 : ℕ) : ℤ) + 1) * g (n + 1 : ℕ) * g (((n + 1 : ℕ) : ℤ) + 1)) =
          1 / (f ((n : ℤ) + 2) * g ((n : ℤ) + 1) * g ((n : ℤ) + 2)) := by
      have hc1 : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by omega
      have hc2 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      rw [hc1, hc2]
    rw [hcast, ← hstep]
    ring

/-- Single telescoping step for `ramanujanGCF f g` under `f(0) = 0` and general `g(n) ≠ 0`:
`q_{n+1} / p_{n+1} - q_n / p_n = g(0)² / (f(n + 2) g(n + 1) g(n + 2))`. -/
theorem dens_div_nums_sub_ramanujanGCF {f g : ℤ → K} (hf0 : f 0 = 0)
    (hf : ∀ n : ℕ, f ((n : ℤ) + 1) ≠ 0) (hg : ∀ n : ℕ, g n ≠ 0) (n : ℕ) :
    (ramanujanGCF f g).dens (n + 1) / (ramanujanGCF f g).nums (n + 1) -
      (ramanujanGCF f g).dens n / (ramanujanGCF f g).nums n =
      g 0 ^ 2 / (f ((n : ℤ) + 2) * g ((n : ℤ) + 1) * g ((n : ℤ) + 2)) := by
  have hp_n : (ramanujanGCF f g).nums n ≠ 0 := nums_ramanujanGCF_ne_zero hf0 hf hg n
  have hp_n1 : (ramanujanGCF f g).nums (n + 1) ≠ 0 := nums_ramanujanGCF_ne_zero hf0 hf hg (n + 1)
  have hg0 : g 0 ≠ 0 := by simpa using hg 0
  have hFn : prefixProd f n ≠ 0 := prefixProd_ne_zero hf n
  have hfn2 : f ((n : ℤ) + 2) ≠ 0 := by simpa [add_assoc] using hf (n + 1)
  have hgn1 : g ((n : ℤ) + 1) ≠ 0 := by simpa using hg (n + 1)
  have hgn2 : g ((n : ℤ) + 2) ≠ 0 := by simpa [add_assoc] using hg (n + 2)
  rw [div_sub_div _ _ hp_n1 hp_n]
  have hnum :
      (ramanujanGCF f g).dens (n + 1) * (ramanujanGCF f g).nums n -
        (ramanujanGCF f g).nums (n + 1) * (ramanujanGCF f g).dens n =
      prefixProd f n ^ 2 := by
    simpa [ramanujanGCF, mul_comm] using
      det_ramanujanBaseGCF ((f 1 * g 1 + f 0 * g (-1)) / g 0) f g n
  rw [hnum, nums_ramanujanGCF_of_nat hf0 hg n, nums_ramanujanGCF_of_nat hf0 hg (n + 1),
    prefixProd_succ]
  have hg_cast : g (((n + 1 : ℕ) : ℤ) + 1) = g ((n : ℤ) + 2) := by
    have hc : (((n + 1 : ℕ) : ℤ) + 1) = (n : ℤ) + 2 := by omega
    rw [hc]
  rw [hg_cast]
  field_simp [hg0, hFn, hfn2, hgn1, hgn2]

/-- Finite telescoping convergent formula for `ramanujanGCF f g` under `f(0) = 0` (termwise
`g(0)²` form). -/
theorem dens_div_nums_ramanujanGCF_sum {f g : ℤ → K} (hf0 : f 0 = 0)
    (hf : ∀ n : ℕ, f ((n : ℤ) + 1) ≠ 0) (hg : ∀ n : ℕ, g n ≠ 0) (n : ℕ) :
    (ramanujanGCF f g).dens n / (ramanujanGCF f g).nums n =
      ∑ i ∈ Finset.range (n + 1), g 0 ^ 2 / (f ((i : ℤ) + 1) * g i * g ((i : ℤ) + 1)) := by
  induction n with
  | zero =>
    have hg0 : g 0 ≠ 0 := by simpa using hg 0
    have hf1 : f 1 ≠ 0 := by simpa using hf 0
    have hg1 : g 1 ≠ 0 := by simpa using hg 1
    rw [Finset.sum_range_one, nums_ramanujanGCF_of_nat hf0 hg 0, ramanujanGCF_def,
      dens_ramanujanBaseGCF_zero, prefixProd_zero]
    push_cast
    field_simp [hg0, hf1, hg1]
  | succ n ih =>
    have hstep := dens_div_nums_sub_ramanujanGCF hf0 hf hg n
    rw [Finset.sum_range_succ, ← ih]
    have hcast :
        g 0 ^ 2 / (f (((n + 1 : ℕ) : ℤ) + 1) * g (n + 1 : ℕ) * g (((n + 1 : ℕ) : ℤ) + 1)) =
          g 0 ^ 2 / (f ((n : ℤ) + 2) * g ((n : ℤ) + 1) * g ((n : ℤ) + 2)) := by
      have hc1 : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by omega
      have hc2 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      rw [hc1, hc2]
    rw [hcast, ← hstep]
    ring

/-- Finite telescoping convergent formula for `ramanujanGCF f g` under `f(0) = 0` (factored
`g(0)² * ∑ …` form). -/
theorem dens_div_nums_ramanujanGCF {f g : ℤ → K} (hf0 : f 0 = 0)
    (hf : ∀ n : ℕ, f ((n : ℤ) + 1) ≠ 0) (hg : ∀ n : ℕ, g n ≠ 0) (n : ℕ) :
    (ramanujanGCF f g).dens n / (ramanujanGCF f g).nums n =
      g 0 ^ 2 * ∑ i ∈ Finset.range (n + 1), 1 / (f ((i : ℤ) + 1) * g i * g ((i : ℤ) + 1)) := by
  rw [dens_div_nums_ramanujanGCF_sum hf0 hf hg n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma seq_drop_tail {α : Type*} (s : Stream'.Seq α) (k : ℕ) :
    s.tail.drop k = s.drop (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Stream'.Seq.tail ih

private lemma nums_dens_tail_shift {G : GenContFract K} {gp0 : GenContFract.Pair K}
    (hs0 : G.s.get? 0 = some gp0) (k : ℕ) :
    let G' : GenContFract K := ⟨gp0.b, G.s.tail⟩
    G.nums (k + 1) = G.h * G'.nums k + gp0.a * G'.dens k ∧ G.dens (k + 1) = G'.nums k := by
  intro G'
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      simp [G', GenContFract.first_num_eq hs0, GenContFract.first_den_eq hs0, mul_comm]
    | 1 =>
      rcases h1 : G'.s.get? 0 with _ | gp1
      · have hG1 : G.TerminatedAt 1 := by
          change G.s.get? 1 = none
          simpa [G', Stream'.Seq.get?_tail] using h1
        have hG't : G'.TerminatedAt 0 := h1
        rw [GenContFract.nums_stable_of_terminated (Nat.le_succ 1) hG1,
          GenContFract.dens_stable_of_terminated (Nat.le_succ 1) hG1,
          GenContFract.nums_stable_of_terminated (Nat.zero_le 1) hG't,
          GenContFract.dens_stable_of_terminated (Nat.zero_le 1) hG't]
        simp [G', GenContFract.first_num_eq hs0, GenContFract.first_den_eq hs0, mul_comm]
      · have hG1 : G.s.get? 1 = some gp1 := by simpa [G', Stream'.Seq.get?_tail] using h1
        rw [GenContFract.nums_recurrence hG1 rfl rfl, GenContFract.dens_recurrence hG1 rfl rfl,
          GenContFract.first_num_eq hs0, GenContFract.first_den_eq hs0,
          GenContFract.first_num_eq h1, GenContFract.first_den_eq h1,
          GenContFract.zeroth_num_eq_h, GenContFract.zeroth_den_eq_one]
        dsimp only [G']
        constructor <;> ring
    | m + 2 =>
      rcases hm2 : G'.s.get? (m + 1) with _ | gpm
      · have hGm : G.TerminatedAt (m + 2) := by
          change G.s.get? (m + 2) = none
          simpa [G', Stream'.Seq.get?_tail] using hm2
        have hG't : G'.TerminatedAt (m + 1) := hm2
        rw [GenContFract.nums_stable_of_terminated (Nat.le_succ (m + 2)) hGm,
          GenContFract.dens_stable_of_terminated (Nat.le_succ (m + 2)) hGm,
          GenContFract.nums_stable_of_terminated (Nat.le_succ (m + 1)) hG't,
          GenContFract.dens_stable_of_terminated (Nat.le_succ (m + 1)) hG't]
        exact ih (m + 1) (by omega)
      · have hGm : G.s.get? (m + 2) = some gpm := by
          simpa [G', Stream'.Seq.get?_tail] using hm2
        have ihm := ih m (by omega)
        have ihm1 := ih (m + 1) (by omega)
        rw [GenContFract.nums_recurrence hGm rfl rfl, GenContFract.dens_recurrence hGm rfl rfl,
          GenContFract.nums_recurrence hm2 rfl rfl, GenContFract.dens_recurrence hm2 rfl rfl,
          ihm.1, ihm.2, ihm1.1, ihm1.2]
        constructor <;> ring

/-- Tail-inductive direct-vs-recursive convergent identity over any field `K`: whenever every
truncated tail evaluation `b_k + convs'Aux s_{k+1} m` is nonzero for `k + m < n`, both
`G.convs n` and `G.convs' n` coincide unconditionally (without requiring `a_k > 0`). -/
theorem convs_eq_convs'_of_tail_ne_zero {G : GenContFract K} {n : ℕ}
    (hden : ∀ k m : ℕ, k + m < n →
      ∀ gp : GenContFract.Pair K, (G.s.drop k).head = some gp →
        gp.b + GenContFract.convs'Aux (G.s.drop k).tail m ≠ 0) :
    G.convs n = G.convs' n := by
  induction n generalizing G with
  | zero => simp
  | succ n ih =>
    rcases Decidable.em (G.TerminatedAt 0) with ht0 | hnt0
    · rw [GenContFract.convs_stable_of_terminated (Nat.zero_le (n + 1)) ht0,
        GenContFract.convs'_stable_of_terminated (Nat.zero_le (n + 1)) ht0]
      simp
    · obtain ⟨gp0, hs0⟩ := Option.ne_none_iff_exists'.mp hnt0
      have hhead0 : G.s.head = some gp0 := hs0
      let G' : GenContFract K := ⟨gp0.b, G.s.tail⟩
      have hG'n : G'.convs n = G'.convs' n := by
        apply ih
        intro k m hkm gp hdrop
        have hdrop_eq : G'.s.drop k = G.s.drop (k + 1) := seq_drop_tail G.s k
        rw [hdrop_eq] at hdrop ⊢
        exact hden (k + 1) m (by omega) gp hdrop
      have hG'c_ne : G'.convs n ≠ 0 := by
        rw [hG'n, GenContFract.convs']
        exact hden 0 n (by omega) gp0 hhead0
      have hG'num_ne : G'.nums n ≠ 0 := fun h0 ↦ by
        rw [GenContFract.conv_eq_num_div_den, h0, zero_div] at hG'c_ne
        exact hG'c_ne rfl
      have hG'den_ne : G'.dens n ≠ 0 := fun h0 ↦ by
        rw [GenContFract.conv_eq_num_div_den, h0, div_zero] at hG'c_ne
        exact hG'c_ne rfl
      obtain ⟨hnum_eq, hden_eq⟩ := nums_dens_tail_shift hs0 n
      have hrec : G.convs (n + 1) = G.h + gp0.a / G'.convs n := by
        rw [GenContFract.conv_eq_num_div_den, hnum_eq, hden_eq, GenContFract.conv_eq_num_div_den]
        change (G.h * G'.nums n + gp0.a * G'.dens n) / G'.nums n =
          G.h + gp0.a / (G'.nums n / G'.dens n)
        field_simp [hG'num_ne, hG'den_ne]
      rw [hrec, hG'n, GenContFract.convs', GenContFract.convs',
        GenContFract.convs'Aux_succ_some hhead0 n]

end FieldIdentities

end ClosedFormsAndTelescoping

/-! ### 3. Infinite Continued-Fraction Limit & Real Helper Interface -/

section RealLimitBridge

open Filter
open scoped Topology

/-- The `n`-th series summand `g(0)² / (f(n + 1) g(n) g(n + 1))` associated to functions
`f g : ℝ → ℝ` in Section 3. -/
noncomputable def ramanujanTerm (f g : ℝ → ℝ) (n : ℕ) : ℝ :=
  g 0 ^ 2 / (f ((n : ℝ) + 1) * g n * g ((n : ℝ) + 1))

theorem ramanujanTerm_def (f g : ℝ → ℝ) (n : ℕ) :
    ramanujanTerm f g n = g 0 ^ 2 / (f ((n : ℝ) + 1) * g n * g ((n : ℝ) + 1)) :=
  rfl

/-- Target infinite series sum `∑' n : ℕ, ramanujanTerm f g n` corresponding to `L` in Section 3. -/
noncomputable def ramanujanLimit (f g : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, ramanujanTerm f g n

theorem ramanujanLimit_def (f g : ℝ → ℝ) :
    ramanujanLimit f g = ∑' n : ℕ, ramanujanTerm f g n :=
  rfl

/-- Factoring `g(0)²` out of `ramanujanLimit f g`. -/
theorem ramanujanLimit_eq_mul_tsum (f g : ℝ → ℝ) :
    ramanujanLimit f g = g 0 ^ 2 * ∑' n : ℕ, 1 / (f ((n : ℝ) + 1) * g n * g ((n : ℝ) + 1)) := by
  rw [ramanujanLimit_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [ramanujanTerm_def]
  ring

/-- Real generalized continued fraction `ramanujanGCF` obtained by restricting `f g : ℝ → ℝ` to
`ℤ`. -/
noncomputable def ramanujanRealGCF (f g : ℝ → ℝ) : GenContFract ℝ :=
  ramanujanGCF (fun z : ℤ ↦ f z) (fun z : ℤ ↦ g z)

theorem ramanujanRealGCF_def (f g : ℝ → ℝ) :
    ramanujanRealGCF f g = ramanujanGCF (fun z : ℤ ↦ f z) (fun z : ℤ ↦ g z) :=
  rfl

@[simp]
theorem ramanujanRealGCF_h (f g : ℝ → ℝ) :
    (ramanujanRealGCF f g).h = (f 1 * g 1 + f 0 * g (-1)) / g 0 := by
  simp [ramanujanRealGCF]

theorem ramanujanRealGCF_h_of_f_zero (f g : ℝ → ℝ) (hf0 : f 0 = 0) :
    (ramanujanRealGCF f g).h = f 1 * g 1 / g 0 := by
  simp [ramanujanRealGCF, hf0]

@[simp]
theorem ramanujanRealGCF_s_get? (f g : ℝ → ℝ) (n : ℕ) :
    (ramanujanRealGCF f g).s.get? n =
      some ⟨partNumCoeff (fun z : ℤ ↦ f z) n,
        partDenCoeff (fun z : ℤ ↦ f z) (fun z : ℤ ↦ g z) n⟩ :=
  rfl

/-- Master convergence bridge for Section 3: if `f 0 = 0`, `f (n + 1) ≠ 0`, `g n ≠ 0` for all
`n : ℕ`, and `HasSum (ramanujanTerm f g) L`, then:
1. `ramanujanLimit f g = L`,
2. the reciprocal convergents `(ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n`
   converge to `L`, and
3. if `L ≠ 0`, `(ramanujanRealGCF f g).convs` converges to `L⁻¹`. -/
theorem hasSum_ramanujanTerm_bridge {f g : ℝ → ℝ} {L : ℝ} (hf0 : f 0 = 0)
    (hf : ∀ n : ℕ, f ((n : ℝ) + 1) ≠ 0) (hg : ∀ n : ℕ, g n ≠ 0)
    (hS : HasSum (ramanujanTerm f g) L) :
    ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      (L ≠ 0 → Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹)) := by
  have hf_int : ∀ n : ℕ, (fun z : ℤ ↦ f z) ((n : ℤ) + 1) ≠ 0 := fun n ↦ by
    simpa [Int.cast_add, Int.cast_natCast, Int.cast_one] using hf n
  have hg_int : ∀ n : ℕ, (fun z : ℤ ↦ g z) n ≠ 0 := fun n ↦ by
    simpa [Int.cast_natCast] using hg n
  have hsum_tendsto :
      Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1), ramanujanTerm f g i) atTop (nhds L) :=
    hS.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hrec_eq :
      (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n) =
        fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1), ramanujanTerm f g i := by
    ext n
    rw [ramanujanRealGCF_def, dens_div_nums_ramanujanGCF_sum (f := fun z : ℤ ↦ f z)
      (g := fun z : ℤ ↦ g z) (by simpa using hf0) hf_int hg_int n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ramanujanTerm_def]
  have htend_rec :
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) := by
    rwa [hrec_eq]
  refine ⟨hS.tsum_eq, htend_rec, fun hL ↦ ?_⟩
  have hinv := htend_rec.inv₀ hL
  have hconv_eq :
      (fun n : ℕ ↦ (ramanujanRealGCF f g).convs n) =
        fun n : ℕ ↦ ((ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)⁻¹ := by
    ext n
    rw [GenContFract.conv_eq_num_div_den, inv_div]
  change Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).convs n) atTop (nhds L⁻¹)
  rwa [hconv_eq]

/-- Direct corollary giving `ramanujanLimit f g = L`. -/
theorem ramanujanLimit_eq_of_hasSum {f g : ℝ → ℝ} {L : ℝ} (hS : HasSum (ramanujanTerm f g) L) :
    ramanujanLimit f g = L :=
  hS.tsum_eq

/-- Convergence of the recursive continued-fraction convergents `(ramanujanRealGCF f g).convs` to
`L⁻¹` under `HasSum (ramanujanTerm f g) L` and `L ≠ 0`. -/
theorem tendsto_convs_ramanujanRealGCF {f g : ℝ → ℝ} {L : ℝ} (hf0 : f 0 = 0)
    (hf : ∀ n : ℕ, f ((n : ℝ) + 1) ≠ 0) (hg : ∀ n : ℕ, g n ≠ 0)
    (hS : HasSum (ramanujanTerm f g) L) (hL : L ≠ 0) :
    Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) :=
  (hasSum_ramanujanTerm_bridge hf0 hf hg hS).2.2 hL

/-- Direct continued-fraction convergents `(ramanujanRealGCF f g).convs'` converge to `L⁻¹`
whenever `HasSum (ramanujanTerm f g) L`, `L ≠ 0`, and `convs'` matches `convs`. -/
theorem tendsto_convs'_ramanujanRealGCF {f g : ℝ → ℝ} {L : ℝ} (hf0 : f 0 = 0)
    (hf : ∀ n : ℕ, f ((n : ℝ) + 1) ≠ 0) (hg : ∀ n : ℕ, g n ≠ 0)
    (hS : HasSum (ramanujanTerm f g) L) (hL : L ≠ 0)
    (hconvs : ∀ᶠ n in atTop, (ramanujanRealGCF f g).convs' n = (ramanujanRealGCF f g).convs n) :
    Tendsto (ramanujanRealGCF f g).convs' atTop (nhds L⁻¹) :=
  (tendsto_convs_ramanujanRealGCF hf0 hf hg hS hL).congr' (hconvs.mono fun _ h ↦ h.symm)

/-- Convergence of `convs'` via the tail-nonvanishing criterion `convs_eq_convs'_of_tail_ne_zero`.
-/
theorem tendsto_convs'_ramanujanRealGCF_of_tail_ne_zero {f g : ℝ → ℝ} {L : ℝ} (hf0 : f 0 = 0)
    (hf : ∀ n : ℕ, f ((n : ℝ) + 1) ≠ 0) (hg : ∀ n : ℕ, g n ≠ 0)
    (hS : HasSum (ramanujanTerm f g) L) (hL : L ≠ 0)
    (hden : ∀ n k m : ℕ, k + m < n →
      ∀ gp : GenContFract.Pair ℝ, ((ramanujanRealGCF f g).s.drop k).head = some gp →
        gp.b + GenContFract.convs'Aux ((ramanujanRealGCF f g).s.drop k).tail m ≠ 0) :
    Tendsto (ramanujanRealGCF f g).convs' atTop (nhds L⁻¹) :=
  tendsto_convs'_ramanujanRealGCF hf0 hf hg hS hL
    (Filter.Eventually.of_forall fun n ↦ (convs_eq_convs'_of_tail_ne_zero (hden n)).symm)

/-- Section 2 limit specialization when `g(0) = 1`: for `ramanujanPreambleGCF`, `qₙ / pₙ` converges
to `S` and `convs` converges to `S⁻¹` (`1 / L_CF = S`). -/
theorem tendsto_convs_ramanujanPreambleGCF {f g : ℝ → ℝ} {S : ℝ} (hg0 : g 0 = 1)
    (hf : ∀ n : ℕ, f ((n : ℝ) + 1) ≠ 0) (hg : ∀ n : ℕ, g ((n : ℝ) + 1) ≠ 0)
    (hS : HasSum (fun n : ℕ ↦ 1 / (f ((n : ℝ) + 1) * g n * g ((n : ℝ) + 1))) S) :
    Tendsto (fun n : ℕ ↦
      (ramanujanPreambleGCF (fun z : ℤ ↦ f z) (fun z : ℤ ↦ g z)).dens n /
        (ramanujanPreambleGCF (fun z : ℤ ↦ f z) (fun z : ℤ ↦ g z)).nums n) atTop (nhds S) ∧
      (S ≠ 0 →
        Tendsto (ramanujanPreambleGCF (fun z : ℤ ↦ f z) (fun z : ℤ ↦ g z)).convs
          atTop (nhds S⁻¹)) := by
  let fZ : ℤ → ℝ := fun z ↦ f z
  let gZ : ℤ → ℝ := fun z ↦ g z
  have hsum_tendsto :
      Tendsto (fun n : ℕ ↦
        ∑ i ∈ Finset.range (n + 1), 1 / (f ((i : ℝ) + 1) * g i * g ((i : ℝ) + 1)))
        atTop (nhds S) :=
    hS.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hrec_eq :
      (fun n : ℕ ↦ (ramanujanPreambleGCF fZ gZ).dens n / (ramanujanPreambleGCF fZ gZ).nums n) =
        fun n : ℕ ↦
          ∑ i ∈ Finset.range (n + 1), 1 / (f ((i : ℝ) + 1) * g i * g ((i : ℝ) + 1)) := by
    ext n
    rw [dens_div_nums_ramanujanPreambleGCF (by simpa [gZ] using hg0)
      (fun k ↦ by simpa [fZ] using hf k) (fun k ↦ by simpa [gZ] using hg k) n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [fZ, gZ]
  have htend_rec :
      Tendsto
        (fun n : ℕ ↦ (ramanujanPreambleGCF fZ gZ).dens n / (ramanujanPreambleGCF fZ gZ).nums n)
        atTop (nhds S) := by
    rwa [hrec_eq]
  refine ⟨htend_rec, fun hSnz ↦ ?_⟩
  have hinv := htend_rec.inv₀ hSnz
  have hconv_eq :
      (fun n : ℕ ↦ (ramanujanPreambleGCF fZ gZ).convs n) =
        fun n : ℕ ↦
          ((ramanujanPreambleGCF fZ gZ).dens n / (ramanujanPreambleGCF fZ gZ).nums n)⁻¹ := by
    ext n
    rw [GenContFract.conv_eq_num_div_den, inv_div]
  change Tendsto (fun n : ℕ ↦ (ramanujanPreambleGCF fZ gZ).convs n) atTop (nhds S⁻¹)
  rwa [hconv_eq]

end RealLimitBridge

/-! ### 4. Example 2.1 Polynomial Identification (`thm:pythagoras`) -/

section PythagorasExample

/-- Partial denominator polynomial `bₙ = n⁴ + (n + 1)⁴ + 2 (n² + (n + 1)²)` of Example 2.1. -/
def pythagorasB {R : Type*} [CommRing R] (n : R) : R :=
  n ^ 4 + (n + 1) ^ 4 + 2 * (n ^ 2 + (n + 1) ^ 2)

/-- Explicit polynomial formula for `pythagorasB`. -/
theorem pythagorasB_def {R : Type*} [CommRing R] (n : R) :
    pythagorasB n = n ^ 4 + (n + 1) ^ 4 + 2 * (n ^ 2 + (n + 1) ^ 2) :=
  rfl

@[simp]
theorem pythagorasB_zero {R : Type*} [CommRing R] :
    pythagorasB (0 : R) = 3 := by
  simp [pythagorasB]
  ring

/-- Exact polynomial identity of Example 2.1 over any commutative ring `R`: for `g(x) = η₁ x + η₀`,
`bₙ g(n) - ((n + 1)⁴ g(n + 1) + n⁴ g(n - 1)) = (1 + 2 n + 2 n²) (2 η₀ - η₁)`. -/
theorem pythagoras_ident {R : Type*} [CommRing R] (η₁ η₀ n : R) :
    let g : R → R := fun x ↦ η₁ * x + η₀
    pythagorasB n * g n - ((n + 1) ^ 4 * g (n + 1) + n ^ 4 * g (n - 1)) =
      (1 + 2 * n + 2 * n ^ 2) * (2 * η₀ - η₁) := by
  dsimp only [pythagorasB]
  ring

/-- Characterization of the affine solution `(η₁, η₀)` over any commutative ring `R`: the
identification residual vanishes for all `n : ℤ` if and only if `η₁ = 2 * η₀`. -/
theorem forall_pythagoras_ident_eq_zero_iff {R : Type*} [CommRing R] (η₁ η₀ : R) :
    (∀ n : ℤ,
      pythagorasB (n : R) * (η₁ * (n : R) + η₀) -
        (((n : R) + 1) ^ 4 * (η₁ * ((n : R) + 1) + η₀) +
          (n : R) ^ 4 * (η₁ * ((n : R) - 1) + η₀)) = 0) ↔
      η₁ = 2 * η₀ := by
  constructor
  · intro h
    have h0 := h 0
    rw [pythagoras_ident] at h0
    norm_num at h0
    exact sub_eq_zero.mp h0 |>.symm
  · intro hη n
    rw [pythagoras_ident, hη, sub_self, mul_zero]

/-- Explicit parameter solution `(η₁, η₀) = (2, 1)` giving `g(x) = 2 x + 1` and
`bₙ = ((n + 1)⁴ (2 n + 3) + n⁴ (2 n - 1)) / (2 n + 1)` over any field `K` whenever `2 n + 1 ≠ 0`,
with `b₀ = 3 = 1⁴ · (2 · 1 + 1)`. -/
theorem pythagorasB_solution_two_one {K : Type*} [Field K] {n : K} (hn : 2 * n + 1 ≠ 0) :
    pythagorasB n =
      ((n + 1) ^ 4 * (2 * (n + 1) + 1) + n ^ 4 * (2 * (n - 1) + 1)) / (2 * n + 1) := by
  have hid := pythagoras_ident (2 : K) 1 n
  have hzero : (1 + 2 * n + 2 * n ^ 2) * (2 * (1 : K) - 2) = 0 := by ring
  rw [hzero, sub_eq_zero] at hid
  rw [← hid]
  field_simp [hn]

end PythagorasExample

/-! ### 5. Step 1 Denominator-Clearing Continued-Fraction Equivalences -/

section StepOneEquivalence

variable {K : Type*} [Field K]

/-- Step 1 tail-cleared continued fraction obtained by applying the gauge transformation
`c(n) = g(n + 1)` from `PaperLib.Algebra.ContinuedFractions.Equivalence` to
`ramanujanGCF f g`, clearing denominators in all partial pairs while keeping head
`h = (f 1 * g 1 + f 0 * g (-1)) / g 0`. -/
def ramanujanTailClearedGCF (f g : ℤ → K) : GenContFract K :=
  (ramanujanGCF f g).equivTransform fun n : ℕ ↦ g ((n : ℤ) + 1)

/-- Explicit definition of `ramanujanTailClearedGCF`. -/
theorem ramanujanTailClearedGCF_def (f g : ℤ → K) :
    ramanujanTailClearedGCF f g =
      (ramanujanGCF f g).equivTransform fun n : ℕ ↦ g ((n : ℤ) + 1) :=
  rfl

@[simp, grind =]
theorem ramanujanTailClearedGCF_h (f g : ℤ → K) :
    (ramanujanTailClearedGCF f g).h = (f 1 * g 1 + f 0 * g (-1)) / g 0 := by
  rw [ramanujanTailClearedGCF_def, GenContFract.equivTransform_h, ramanujanGCF_h]

@[simp, grind =]
theorem ramanujanTailClearedGCF_s_zero {f g : ℤ → K} (hg1 : g 1 ≠ 0) :
    (ramanujanTailClearedGCF f g).s.get? 0 =
      some ⟨-g 1 * f 1 ^ 2, f 2 * g 2 + f 1 * g 0⟩ := by
  rw [ramanujanTailClearedGCF_def, GenContFract.equivTransform_s_zero, ramanujanGCF_s_get?]
  simp only [Option.map_some, partNumCoeff_zero, partDenCoeff_zero]
  refine congrArg some ?_
  have hc : ((0 : ℕ) : ℤ) + 1 = 1 := by omega
  rw [hc]
  have h1 : g 1 * -f 1 ^ 2 = -g 1 * f 1 ^ 2 := by ring
  have h2 : g 1 * ((f 2 * g 2 + f 1 * g 0) / g 1) = f 2 * g 2 + f 1 * g 0 := by
    field_simp [hg1]
  rw [h1, h2]

@[simp, grind =]
theorem ramanujanTailClearedGCF_s_succ {f g : ℤ → K} (n : ℕ) (hgn2 : g ((n : ℤ) + 2) ≠ 0) :
    (ramanujanTailClearedGCF f g).s.get? (n + 1) =
      some ⟨-g ((n : ℤ) + 2) * g ((n : ℤ) + 1) * f ((n : ℤ) + 2) ^ 2,
        f ((n : ℤ) + 3) * g ((n : ℤ) + 3) + f ((n : ℤ) + 2) * g ((n : ℤ) + 1)⟩ := by
  rw [ramanujanTailClearedGCF_def, GenContFract.equivTransform_s_succ, ramanujanGCF_s_get?]
  simp only [Option.map_some, partNumCoeff_def, partDenCoeff_def]
  have hc1 : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by omega
  have hc2 : ((n + 1 : ℕ) : ℤ) + 2 = (n : ℤ) + 3 := by omega
  have hc3 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
  rw [hc1, hc2, hc3]
  refine congrArg some ?_
  have h1 : g ((n : ℤ) + 2) * (g ((n : ℤ) + 1) * -f ((n : ℤ) + 2) ^ 2) =
      -g ((n : ℤ) + 2) * g ((n : ℤ) + 1) * f ((n : ℤ) + 2) ^ 2 := by ring
  have h2 :
      g ((n : ℤ) + 2) *
          ((f ((n : ℤ) + 3) * g ((n : ℤ) + 3) + f ((n : ℤ) + 2) * g ((n : ℤ) + 1)) /
            g ((n : ℤ) + 2)) =
        f ((n : ℤ) + 3) * g ((n : ℤ) + 3) + f ((n : ℤ) + 2) * g ((n : ℤ) + 1) := by
    field_simp [hgn2]
  rw [h1, h2]

/-- Invariance of recursive convergents under tail clearing whenever `g(k + 1) ≠ 0`. -/
theorem convs_ramanujanTailClearedGCF {f g : ℤ → K} (hg : ∀ k : ℕ, g ((k : ℤ) + 1) ≠ 0)
    (n : ℕ) :
    (ramanujanTailClearedGCF f g).convs n = (ramanujanGCF f g).convs n :=
  GenContFract.convs_equivTransform (c := fun k : ℕ ↦ g ((k : ℤ) + 1)) fun i _ ↦ hg i

/-- Invariance of direct convergents under tail clearing whenever `g(k + 1) ≠ 0`. -/
theorem convs'_ramanujanTailClearedGCF {f g : ℤ → K} (hg : ∀ k : ℕ, g ((k : ℤ) + 1) ≠ 0)
    (n : ℕ) :
    (ramanujanTailClearedGCF f g).convs' n = (ramanujanGCF f g).convs' n :=
  GenContFract.convs'_equivTransform (c := fun k : ℕ ↦ g ((k : ℤ) + 1)) fun i _ ↦ hg i

/-- Fully denominator-cleared continued fraction matching Step 1 (`g(0) / L` formula):
`h = f(1) g(1) + f(0) g(-1)` and `n`-th pair
`⟨-g(n + 1) g(n) f(n + 1)², f(n + 2) g(n + 2) + f(n + 1) g(n)⟩`. -/
def ramanujanClearedGCF (f g : ℤ → K) : GenContFract K where
  h := f 1 * g 1 + f 0 * g (-1)
  s := Stream'.Seq.ofStream fun n : ℕ ↦
    ⟨-g ((n : ℤ) + 1) * g n * f ((n : ℤ) + 1) ^ 2,
      f ((n : ℤ) + 2) * g ((n : ℤ) + 2) + f ((n : ℤ) + 1) * g n⟩

theorem ramanujanClearedGCF_def (f g : ℤ → K) :
    ramanujanClearedGCF f g =
      ⟨f 1 * g 1 + f 0 * g (-1),
        Stream'.Seq.ofStream fun n : ℕ ↦
          ⟨-g ((n : ℤ) + 1) * g n * f ((n : ℤ) + 1) ^ 2,
            f ((n : ℤ) + 2) * g ((n : ℤ) + 2) + f ((n : ℤ) + 1) * g n⟩⟩ :=
  rfl

@[simp, grind =]
theorem ramanujanClearedGCF_h (f g : ℤ → K) :
    (ramanujanClearedGCF f g).h = f 1 * g 1 + f 0 * g (-1) :=
  rfl

@[simp, grind =]
theorem ramanujanClearedGCF_s_get? (f g : ℤ → K) (n : ℕ) :
    (ramanujanClearedGCF f g).s.get? n =
      some ⟨-g ((n : ℤ) + 1) * g n * f ((n : ℤ) + 1) ^ 2,
        f ((n : ℤ) + 2) * g ((n : ℤ) + 2) + f ((n : ℤ) + 1) * g n⟩ :=
  rfl

@[simp]
theorem not_terminatedAt_ramanujanClearedGCF (f g : ℤ → K) (n : ℕ) :
    ¬(ramanujanClearedGCF f g).TerminatedAt n := by
  simp [GenContFract.TerminatedAt, Stream'.Seq.TerminatedAt]

private lemma cleared_nums_dens_rel {f g : ℤ → K} (hg0 : g 0 ≠ 0)
    (hg : ∀ k : ℕ, g ((k : ℤ) + 1) ≠ 0) (n : ℕ) :
    (ramanujanClearedGCF f g).nums n =
        g 0 * (∏ i ∈ Finset.range n, g ((i : ℤ) + 1)) * (ramanujanGCF f g).nums n ∧
      (ramanujanClearedGCF f g).dens n =
        (∏ i ∈ Finset.range n, g ((i : ℤ) + 1)) * (ramanujanGCF f g).dens n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [Finset.prod_range_zero, mul_one, ramanujanClearedGCF_h,
        GenContFract.zeroth_num_eq_h, GenContFract.zeroth_den_eq_one, ramanujanGCF_h]
      exact ⟨by field_simp [hg0], by simp⟩
    | 1 =>
      rw [Finset.prod_range_one, GenContFract.first_num_eq (ramanujanClearedGCF_s_get? f g 0),
        GenContFract.first_den_eq (ramanujanClearedGCF_s_get? f g 0),
        GenContFract.first_num_eq (ramanujanGCF_s_get? f g 0),
        GenContFract.first_den_eq (ramanujanGCF_s_get? f g 0),
        ramanujanClearedGCF_h, ramanujanGCF_h, partDenCoeff_zero, partNumCoeff_zero]
      have hg1 : g 1 ≠ 0 := by simpa using hg 0
      have hc0 : ((0 : ℕ) : ℤ) + 1 = 1 := by omega
      have hc1 : ((0 : ℕ) : ℤ) + 2 = 2 := by omega
      have hc2 : ((0 : ℕ) : ℤ) = 0 := by omega
      rw [hc0, hc1, hc2]
      exact ⟨by field_simp [hg0, hg1], by field_simp [hg1]⟩
    | m + 2 =>
      have ihm := ih m (by omega)
      have ihm1 := ih (m + 1) (by omega)
      rw [GenContFract.nums_recurrence (ramanujanClearedGCF_s_get? f g (m + 1)) rfl rfl,
        GenContFract.dens_recurrence (ramanujanClearedGCF_s_get? f g (m + 1)) rfl rfl,
        GenContFract.nums_recurrence (ramanujanGCF_s_get? f g (m + 1)) rfl rfl,
        GenContFract.dens_recurrence (ramanujanGCF_s_get? f g (m + 1)) rfl rfl,
        ihm.1, ihm.2, ihm1.1, ihm1.2, partDenCoeff_def, partNumCoeff_def,
        Finset.prod_range_succ _ (m + 1), Finset.prod_range_succ _ m]
      have hgm2 : g ((m : ℤ) + 2) ≠ 0 := by simpa [add_assoc] using hg (m + 1)
      have hcast1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
      have hcast4 : (m : ℤ) + 1 + 1 = (m : ℤ) + 2 := by omega
      have hcast5 : (m : ℤ) + 1 + 2 = (m : ℤ) + 3 := by omega
      rw [hcast1, hcast4, hcast5]
      constructor <;> field_simp [hgm2]

/-- Step 1 recursive convergent identity: clearing denominators scales every convergent of
`ramanujanGCF f g` by `g(0)`:
`(ramanujanClearedGCF f g).convs n = g(0) * (ramanujanGCF f g).convs n`. -/
theorem convs_ramanujanClearedGCF {f g : ℤ → K} (hg0 : g 0 ≠ 0)
    (hg : ∀ k : ℕ, g ((k : ℤ) + 1) ≠ 0) (n : ℕ) :
    (ramanujanClearedGCF f g).convs n = g 0 * (ramanujanGCF f g).convs n := by
  have hprod : ∏ i ∈ Finset.range n, g ((i : ℤ) + 1) ≠ 0 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]
      exact mul_ne_zero ih (hg k)
  obtain ⟨hnum, hden⟩ := cleared_nums_dens_rel hg0 hg n
  rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den, hnum, hden]
  field_simp [hprod]

private lemma seq_get?_drop {α : Type*} (s : Stream'.Seq α) (k n : ℕ) :
    (s.drop k).get? n = s.get? (n + k) := by
  induction k generalizing n with
  | zero => simp [Stream'.Seq.drop]
  | succ k ih =>
    change (s.drop k).tail.get? n = s.get? (n + (k + 1))
    rw [Stream'.Seq.get?_tail, ih (n + 1)]
    congr 1
    omega

private lemma convs'Aux_cleared_eq {f g : ℤ → K} (hg : ∀ k : ℕ, g ((k : ℤ) + 1) ≠ 0) :
    ∀ (m k : ℕ),
      GenContFract.convs'Aux ((ramanujanClearedGCF f g).s.drop k) m =
        g k * GenContFract.convs'Aux ((ramanujanGCF f g).s.drop k) m
  | 0, _ => by simp
  | m + 1, k => by
    have hhead_c :
        ((ramanujanClearedGCF f g).s.drop k).head =
          some ⟨-g ((k : ℤ) + 1) * g k * f ((k : ℤ) + 1) ^ 2,
            f ((k : ℤ) + 2) * g ((k : ℤ) + 2) + f ((k : ℤ) + 1) * g k⟩ := by
      change ((ramanujanClearedGCF f g).s.drop k).get? 0 = _
      rw [seq_get?_drop, zero_add, ramanujanClearedGCF_s_get?]
    have hhead_b :
        ((ramanujanGCF f g).s.drop k).head =
          some ⟨partNumCoeff f k, partDenCoeff f g k⟩ := by
      change ((ramanujanGCF f g).s.drop k).get? 0 = _
      rw [seq_get?_drop, zero_add, ramanujanGCF_s_get?]
    have htail_c :
        ((ramanujanClearedGCF f g).s.drop k).tail =
          (ramanujanClearedGCF f g).s.drop (k + 1) := rfl
    have htail_b :
        ((ramanujanGCF f g).s.drop k).tail =
          (ramanujanGCF f g).s.drop (k + 1) := rfl
    rw [GenContFract.convs'Aux_succ_some hhead_c m, GenContFract.convs'Aux_succ_some hhead_b m,
      htail_c, htail_b, convs'Aux_cleared_eq hg m (k + 1)]
    dsimp only
    rw [partNumCoeff_def, partDenCoeff_def]
    have hgk1 : g ((k : ℤ) + 1) ≠ 0 := hg k
    have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    rw [hcast]
    field_simp [hgk1]

/-- Step 1 direct convergent identity: clearing denominators scales every direct convergent
`convs'` of `ramanujanGCF f g` by `g(0)`:
`(ramanujanClearedGCF f g).convs' n = g(0) * (ramanujanGCF f g).convs' n`. -/
theorem convs'_ramanujanClearedGCF {f g : ℤ → K} (hg0 : g 0 ≠ 0)
    (hg : ∀ k : ℕ, g ((k : ℤ) + 1) ≠ 0) (n : ℕ) :
    (ramanujanClearedGCF f g).convs' n = g 0 * (ramanujanGCF f g).convs' n := by
  rw [GenContFract.convs', GenContFract.convs', ramanujanClearedGCF_h, ramanujanGCF_h]
  have h0 : ((ramanujanClearedGCF f g).s.drop 0) = (ramanujanClearedGCF f g).s := rfl
  have h0' : ((ramanujanGCF f g).s.drop 0) = (ramanujanGCF f g).s := rfl
  have haux := convs'Aux_cleared_eq (f := f) (g := g) hg n 0
  rw [h0, h0'] at haux
  push_cast at haux
  rw [haux]
  field_simp [hg0]

end StepOneEquivalence

/-! ### 6. Steps 2–9 Quartic Polynomial Reduction & Counterexample -/

section QuarticReduction

/-- Quartic partial-numerator form `Q(n) = (n + α)² (n + β) (n + γ)` from Step 2. -/
def quarticNum {R : Type*} [CommRing R] (α β γ n : R) : R :=
  (n + α) ^ 2 * (n + β) * (n + γ)

theorem quarticNum_def {R : Type*} [CommRing R] (α β γ n : R) :
    quarticNum α β γ n = (n + α) ^ 2 * (n + β) * (n + γ) := rfl

/-- Step 3 substitution `n₀ = n + α`:
`Q(n) = n₀² (n₀ - α + β) (n₀ - α + γ)`. -/
theorem quarticNum_step3 {R : Type*} [CommRing R] (α β γ n : R) :
    let n₀ := n + α
    quarticNum α β γ n = n₀ ^ 2 * (n₀ - α + β) * (n₀ - α + γ) := by
  dsimp only [quarticNum]; ring

/-- Step 4 parameter shift `β₁ = -α + β`, `γ₁ = -α + γ`:
`Q(n) = n₀² (n₀ + β₁) (n₀ + γ₁)`. -/
theorem quarticNum_step4 {R : Type*} [CommRing R] (α β γ n : R) :
    let n₀ := n + α
    let β₁ := -α + β
    let γ₁ := -α + γ
    quarticNum α β γ n = n₀ ^ 2 * (n₀ + β₁) * (n₀ + γ₁) := by
  dsimp only [quarticNum]; ring

/-- Step 5 scaling relation `n₀ = n₁ (γ₁ - β₁)`:
`Q(n) = (n₁ (γ₁ - β₁))² (n₁ (γ₁ - β₁) + β₁) (n₁ (γ₁ - β₁) + γ₁)`. -/
theorem quarticNum_step5_scale {R : Type*} [CommRing R] (α β γ n n₁ : R)
    (hscale : n + α = n₁ * ((-α + γ) - (-α + β))) :
    let β₁ := -α + β
    let γ₁ := -α + γ
    quarticNum α β γ n = (n₁ * (γ₁ - β₁)) ^ 2 * (n₁ * (γ₁ - β₁) + β₁) * (n₁ * (γ₁ - β₁) + γ₁) := by
  dsimp only [quarticNum]
  have hb : n + β = (n + α) + (-α + β) := by ring
  have hc : n + γ = (n + α) + (-α + γ) := by ring
  rw [hb, hc, hscale]

/-- Step 6 division over any field `K` (`γ₁ ≠ β₁`):
`Q(n) / (γ₁ - β₁)² = n₁² (n₁ (γ₁ - β₁) + β₁) (n₁ (γ₁ - β₁) + γ₁)`. -/
theorem quarticNum_step6 {K : Type*} [Field K] (α β γ n n₁ : K)
    (hdiff : (-α + γ) - (-α + β) ≠ 0)
    (hscale : n + α = n₁ * ((-α + γ) - (-α + β))) :
    let β₁ := -α + β
    let γ₁ := -α + γ
    quarticNum α β γ n / (γ₁ - β₁) ^ 2 =
      n₁ ^ 2 * (n₁ * (γ₁ - β₁) + β₁) * (n₁ * (γ₁ - β₁) + γ₁) := by
  dsimp only
  rw [quarticNum_step5_scale α β γ n n₁ hscale]
  field_simp [hdiff]

/-- Literal affine function `g(x) = x (γ₁ - β₁) + β₁` from the Step 5 declaration (`main.tex`
line 289). -/
def step5GLiteral {R : Type*} [CommRing R] (β₁ γ₁ x : R) : R :=
  x * (γ₁ - β₁) + β₁

theorem step5GLiteral_def {R : Type*} [CommRing R] (β₁ γ₁ x : R) :
    step5GLiteral β₁ γ₁ x = x * (γ₁ - β₁) + β₁ := rfl

/-- Concrete rational counterexample to the literal Step 5 declaration (`main.tex` lines 289–300).
-/
theorem errata_step5_quartic_counterexample :
    let β₁ : ℚ := -0 + 1
    let γ₁ : ℚ := -0 + 3
    let n₁ : ℚ := 2
    γ₁ - β₁ ≠ 0 ∧
      step5GLiteral β₁ γ₁ (n₁ - 1) ≠ (γ₁ - β₁) * n₁ + β₁ ∧
      n₁ ^ 2 * step5GLiteral β₁ γ₁ n₁ * step5GLiteral β₁ γ₁ (n₁ - 1) ≠
        n₁ ^ 2 * (n₁ * (γ₁ - β₁) + β₁) * (n₁ * (γ₁ - β₁) + γ₁) := by
  norm_num [step5GLiteral]

/-- Repaired Step 5 affine function `g(x) = x (γ₁ - β₁) + γ₁` (`+ γ₁` instead of `+ β₁`), matching
Step 7 (`main.tex` line 295). -/
def step5G {R : Type*} [CommRing R] (β₁ γ₁ x : R) : R :=
  x * (γ₁ - β₁) + γ₁

theorem step5G_def {R : Type*} [CommRing R] (β₁ γ₁ x : R) :
    step5G β₁ γ₁ x = x * (γ₁ - β₁) + γ₁ := rfl

/-- Step 7 shift identity (`main.tex` line 295): for `g = step5G β₁ γ₁`,
`g(n₁ - 1) = (n₁ - 1)(γ₁ - β₁) + γ₁ = (γ₁ - β₁) n₁ + β₁`. -/
theorem step5G_sub_one {R : Type*} [CommRing R] (β₁ γ₁ n₁ : R) :
    step5G β₁ γ₁ (n₁ - 1) = (γ₁ - β₁) * n₁ + β₁ := by
  dsimp only [step5G]; ring

/-- Repaired Step 7 factorization (`main.tex` line 300). -/
theorem step5G_factor_eq {R : Type*} [CommRing R] (β₁ γ₁ n₁ : R) :
    n₁ ^ 2 * step5G β₁ γ₁ n₁ * step5G β₁ γ₁ (n₁ - 1) =
      n₁ ^ 2 * (n₁ * (γ₁ - β₁) + β₁) * (n₁ * (γ₁ - β₁) + γ₁) := by
  dsimp only [step5G]; ring

/-- Combined Steps 3–7 quartic reduction theorem over any field `K`. -/
theorem quarticNum_div_eq_step5G {K : Type*} [Field K] (α β γ n n₁ : K)
    (hdiff : (-α + γ) - (-α + β) ≠ 0)
    (hscale : n + α = n₁ * ((-α + γ) - (-α + β))) :
    let β₁ := -α + β
    let γ₁ := -α + γ
    quarticNum α β γ n / (γ₁ - β₁) ^ 2 =
      n₁ ^ 2 * step5G β₁ γ₁ n₁ * step5G β₁ γ₁ (n₁ - 1) := by
  dsimp only
  rw [quarticNum_step6 α β γ n n₁ hdiff hscale, step5G_factor_eq]

end QuarticReduction

/-! ### 7. Section 3 `4 × 4` Transfer Matrix Recurrence (`lines 337–345`) -/

section TransferMatrix

open Matrix

variable {K : Type*} [Field K]

/-- One-step `4 × 4` continued-fraction transfer matrix
`[[0, 0, 1, 0], [0, 0, 0, 1], [a, 0, b, 0], [0, a, 0, b]]` updating state vector
`[p_{n-1}, q_{n-1}, p_n, q_n]ᵀ` to `[p_n, q_n, b p_n + a p_{n-1}, b q_n + a q_{n-1}]ᵀ`. -/
def cfStateStep (a b : K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 2 => 1
    | 1, 3 => 1
    | 2, 0 => a
    | 2, 2 => b
    | 3, 1 => a
    | 3, 3 => b
    | _, _ => 0

theorem cfStateStep_def (a b : K) :
    cfStateStep a b = Matrix.of fun i j ↦
      match i, j with
      | 0, 2 => 1
      | 1, 3 => 1
      | 2, 0 => a
      | 2, 2 => b
      | 3, 1 => a
      | 3, 3 => b
      | _, _ => 0 := rfl

@[simp, grind =]
theorem cfStateStep_mulVec (a b : K) (v : Fin 4 → K) :
    cfStateStep a b *ᵥ v = ![v 2, v 3, b * v 2 + a * v 0, b * v 3 + a * v 1] := by
  ext i
  fin_cases i <;>
    simp [cfStateStep, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Section 3 `4`-dimensional state vector `st_n` initialized at `![1, 0, b₀, 1]` and updated via
`cfStateStep (partNumCoeff f n) (partDenCoeff f g n)`. -/
def cfStateVec (b₀ : K) (f g : ℤ → K) : ℕ → Fin 4 → K
  | 0 => ![1, 0, b₀, 1]
  | n + 1 => cfStateStep (partNumCoeff f n) (partDenCoeff f g n) *ᵥ cfStateVec b₀ f g n

theorem cfStateVec_def (b₀ : K) (f g : ℤ → K) (n : ℕ) :
    cfStateVec b₀ f g n =
      match n with
      | 0 => ![1, 0, b₀, 1]
      | k + 1 => cfStateStep (partNumCoeff f k) (partDenCoeff f g k) *ᵥ cfStateVec b₀ f g k := by
  cases n <;> rfl

@[simp, grind =]
theorem cfStateVec_zero (b₀ : K) (f g : ℤ → K) :
    cfStateVec b₀ f g 0 = ![1, 0, b₀, 1] := rfl

@[simp, grind =]
theorem cfStateVec_succ (b₀ : K) (f g : ℤ → K) (n : ℕ) :
    cfStateVec b₀ f g (n + 1) =
      cfStateStep (partNumCoeff f n) (partDenCoeff f g n) *ᵥ cfStateVec b₀ f g n := rfl

/-- Exact correspondence between the `4 × 4` state vector `cfStateVec b₀ f g n` and the continuants
of `ramanujanBaseGCF b₀ f g`. -/
theorem cfStateVec_eq (b₀ : K) (f g : ℤ → K) (n : ℕ) :
    cfStateVec b₀ f g n =
      ![((ramanujanBaseGCF b₀ f g).contsAux n).a,
        ((ramanujanBaseGCF b₀ f g).contsAux n).b,
        (ramanujanBaseGCF b₀ f g).nums n,
        (ramanujanBaseGCF b₀ f g).dens n] := by
  induction n with
  | zero =>
    ext i
    fin_cases i <;> simp
  | succ k ih =>
    rw [cfStateVec_succ, ih, cfStateStep_mulVec]
    have hrec := contsAux_ramanujanBaseGCF_add_two b₀ f g k
    ext i
    fin_cases i
    · rfl
    · rfl
    · change partDenCoeff f g k * (ramanujanBaseGCF b₀ f g).nums k +
        partNumCoeff f k * ((ramanujanBaseGCF b₀ f g).contsAux k).a =
        ((ramanujanBaseGCF b₀ f g).contsAux (k + 2)).a
      rw [hrec]; rfl
    · change partDenCoeff f g k * (ramanujanBaseGCF b₀ f g).dens k +
        partNumCoeff f k * ((ramanujanBaseGCF b₀ f g).contsAux k).b =
        ((ramanujanBaseGCF b₀ f g).contsAux (k + 2)).b
      rw [hrec]; rfl

@[simp]
theorem cfStateVec_zero_comp (b₀ : K) (f g : ℤ → K) (n : ℕ) :
    cfStateVec b₀ f g n 0 = ((ramanujanBaseGCF b₀ f g).contsAux n).a := by
  rw [cfStateVec_eq]; rfl

@[simp]
theorem cfStateVec_one_comp (b₀ : K) (f g : ℤ → K) (n : ℕ) :
    cfStateVec b₀ f g n 1 = ((ramanujanBaseGCF b₀ f g).contsAux n).b := by
  rw [cfStateVec_eq]; rfl

@[simp]
theorem cfStateVec_two_comp (b₀ : K) (f g : ℤ → K) (n : ℕ) :
    cfStateVec b₀ f g n 2 = (ramanujanBaseGCF b₀ f g).nums n := by
  rw [cfStateVec_eq]; rfl

@[simp]
theorem cfStateVec_three_comp (b₀ : K) (f g : ℤ → K) (n : ℕ) :
    cfStateVec b₀ f g n 3 = (ramanujanBaseGCF b₀ f g).dens n := by
  rw [cfStateVec_eq]; rfl

/-- Section 3 `approxform` ratio (`st[[4]] / st[[3]] = qₙ / pₙ`) matches the reciprocal convergent
of `ramanujanBaseGCF b₀ f g` at every step `n`. -/
theorem cfStateVec_div_eq_dens_div_nums (b₀ : K) (f g : ℤ → K) (n : ℕ) :
    cfStateVec b₀ f g n 3 / cfStateVec b₀ f g n 2 =
      (ramanujanBaseGCF b₀ f g).dens n / (ramanujanBaseGCF b₀ f g).nums n := by
  simp

/-- Specialization of `cfStateVec_div_eq_dens_div_nums` at the Section 3 initial head
`b₀ = (f 1 * g 1 + f 0 * g (-1)) / g 0`. -/
theorem cfStateVec_div_eq_ramanujanGCF (f g : ℤ → K) (n : ℕ) :
    cfStateVec ((f 1 * g 1 + f 0 * g (-1)) / g 0) f g n 3 /
        cfStateVec ((f 1 * g 1 + f 0 * g (-1)) / g 0) f g n 2 =
      (ramanujanGCF f g).dens n / (ramanujanGCF f g).nums n :=
  cfStateVec_div_eq_dens_div_nums ((f 1 * g 1 + f 0 * g (-1)) / g 0) f g n

end TransferMatrix

end Papers.arxiv_2211_01058
