module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Stucky, "Certain floor function sums
   over powers", arXiv:2208.05589, https://arxiv.org/abs/2208.05589. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin
public import PaperLib.NumberTheory.ArithmeticFunction.PowerFloorSum
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Core Definitions for Floor Function Sums Supported on Powers

Formalization of the core arithmetic definitions, Section 3.1 decomposition sums, sawtooth error
sums, and the main power-supported floor-sum conjecture from Joshua Stucky, *Certain floor
function sums over powers* (`arXiv:2208.05589`), in Lean with standard Lean axioms. Canonical
reusable definitions (`powerSupported`, `floorSum`, `floorMainConst`, `PowerFloorSumConjectureAt`,
`PowerFloorSumConjecture`) live in `PaperLib.NumberTheory.ArithmeticFunction.PowerFloorSum`
under `PaperLib.NumberTheory.ArithmeticFunction` and are recalled 1:1 below.

## Main declarations

- `eta`, `eta_def`, `eta_even`, `eta_odd`
- `powerSupported`, `powerSupported_def`, `powerSupported_zero`, `powerSupported_pow`,
  `powerSupported_eq_zero_of_not_exists`, `norm_powerSupported_le`
- `floorSum`, `floorSum_def`, `floorTruncSum`, `floorTruncSum_def`, `floorClosedTruncSum`,
  `floorClosedTruncSum_def`, `floorMainConst`, `floorMainConst_def`
- `summable_floorMainConst_of_rpow`, `floorMainConst_powerSupported`,
  `summable_floorMainConst_powerSupported`
- `floorFlatSum`, `floorFlatSum_def`, `floorSharpSum`, `floorSharpSum_def`
- `sawtoothFlat`, `sawtoothFlat_def`, `sawtoothSharp`, `sawtoothSharp_def`,
  `sawtoothErr`, `sawtoothErr_def`, `sawtoothErr_nonneg`
- `PowerFloorSumConjectureAt`, `powerFloorSumConjectureAt_def`, `powerFloorSumConjectureAt_iff`,
  `PowerFloorSumConjecture`, `powerFloorSumConjecture_def`, `powerFloorSumConjecture_iff`
- `isBigO_rpow_iff_exists_bound`

## Source correspondence

- `Fractional_Sums_over_Powers.tex`: `\eqref{eq:CfDef}`
  (`floorMainConst`), `\eqref{eq:fOnPowers}` (`powerSupported`), `\eqref{eq:ColefDef}`
  (`floorTruncSum`), `\eqref{eq:etaDef}` (`eta`), `\label{conj:Trivial}`
  (`PowerFloorSumConjectureAt`, `PowerFloorSumConjecture`), Section 3.1 decomposition sums
  (`floorClosedTruncSum`, `floorFlatSum`, `floorSharpSum`), `\eqref{eq:ColeFlatDef}`
  (`sawtoothFlat`), `\eqref{eq:ColeSharpDef}` (`sawtoothSharp`), `\eqref{eq:ColeDef}`
  (`sawtoothErr`).
-/

public section

namespace Papers.arxiv_2208_05589

open PaperLib
open scoped Asymptotics

section CoreDefinitions

/-- Parity indicator $\eta(r) = 1$ if $r$ is odd and $0$ if $r$ is even. -/
def eta (r : ℕ) : ℝ := if r % 2 = 1 then 1 else 0

/-- Unfolding lemma for `eta`. -/
lemma eta_def (r : ℕ) : eta r = if r % 2 = 1 then 1 else 0 := by rfl

/-- For even $r$, `eta r = 0`. -/
@[simp, grind =] lemma eta_even {r : ℕ} (hr : Even r) : eta r = 0 := by
  rw [eta_def, Nat.even_iff.mp hr]; norm_num

/-- For odd $r$, `eta r = 1`. -/
@[simp, grind =] lemma eta_odd {r : ℕ} (hr : Odd r) : eta r = 1 := by
  rw [eta_def, Nat.odd_iff.mp hr]; norm_num

/-- Arithmetic function supported on positive $r$th powers via $f(d^r) = h(d)$ for $d \ge 1$. -/
abbrev powerSupported (r : ℕ) (h : ℕ → ℂ) (n : ℕ) : ℂ :=
  NumberTheory.ArithmeticFunction.powerSupported r h n

/-- Unfolding lemma for `powerSupported`. -/
lemma powerSupported_def (r : ℕ) (h : ℕ → ℂ) (n : ℕ) :
    powerSupported r h n = ∑ d ∈ Finset.Icc 1 n, if d ^ r = n then h d else 0 := by rfl

/-- At $n = 0$, `powerSupported r h 0 = 0`. -/
lemma powerSupported_zero (r : ℕ) (h : ℕ → ℂ) : powerSupported r h 0 = 0 :=
  NumberTheory.ArithmeticFunction.powerSupported_zero r h

/-- For $1 \le r$ and $1 \le d$, evaluating `powerSupported r h` at $d^r$ recovers $h(d)$. -/
lemma powerSupported_pow {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (h : ℕ → ℂ) :
    powerSupported r h (d ^ r) = h d :=
  NumberTheory.ArithmeticFunction.powerSupported_pow hr hd h

/-- If $n$ is not a positive $r$th power, `powerSupported r h n = 0`. -/
lemma powerSupported_eq_zero_of_not_exists (r : ℕ) (h : ℕ → ℂ) {n : ℕ}
    (hn : ¬ ∃ d : ℕ, 1 ≤ d ∧ d ^ r = n) : powerSupported r h n = 0 :=
  NumberTheory.ArithmeticFunction.powerSupported_eq_zero_of_not_exists r h hn

/-- Pointwise norm bound for `powerSupported r h` from a growth bound on $h$. -/
lemma norm_powerSupported_le {r : ℕ} (hr : 1 ≤ r) {C α : ℝ} (h : ℕ → ℂ)
    (hh : ∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) (n : ℕ) :
    ‖powerSupported r h n‖ ≤ C * (n : ℝ) ^ (α / (r : ℝ)) :=
  NumberTheory.ArithmeticFunction.norm_powerSupported_le hr h hh n

/-- The full floor sum $S_f(x) = \sum_{1 \le n \le x} f(\lfloor x / n \rfloor)$. -/
noncomputable abbrev floorSum (f : ℕ → ℂ) (x : ℝ) : ℂ :=
  NumberTheory.ArithmeticFunction.floorSum f x

/-- Unfolding lemma for `floorSum`. -/
lemma floorSum_def (f : ℕ → ℂ) (x : ℝ) :
    floorSum f x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f ⌊x / (n : ℝ)⌋₊ := by rfl

/-- Open truncated floor sum $S_f^\dagger(x; A) = \sum_{1 \le n < A} f(\lfloor x / n \rfloor)$. -/
noncomputable def floorTruncSum (f : ℕ → ℂ) (x A : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 ⌈A⌉₊, f ⌊x / (n : ℝ)⌋₊

/-- Unfolding lemma for `floorTruncSum`. -/
lemma floorTruncSum_def (f : ℕ → ℂ) (x A : ℝ) :
    floorTruncSum f x A = ∑ n ∈ Finset.Ico 1 ⌈A⌉₊, f ⌊x / (n : ℝ)⌋₊ := by rfl

/-- The closed truncated floor sum $\sum_{1 \le n \le B} f(\lfloor x / n \rfloor)$. -/
noncomputable def floorClosedTruncSum (f : ℕ → ℂ) (x B : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊B⌋₊, f ⌊x / (n : ℝ)⌋₊

/-- Unfolding lemma for `floorClosedTruncSum`. -/
lemma floorClosedTruncSum_def (f : ℕ → ℂ) (x B : ℝ) :
    floorClosedTruncSum f x B = ∑ n ∈ Finset.Icc 1 ⌊B⌋₊, f ⌊x / (n : ℝ)⌋₊ := by rfl

/-- The asymptotic main-term constant $C_f = \sum_{n=1}^\infty \frac{f(n)}{n(n+1)}$. -/
noncomputable abbrev floorMainConst (f : ℕ → ℂ) : ℂ :=
  NumberTheory.ArithmeticFunction.floorMainConst f

/-- Unfolding lemma for `floorMainConst`. -/
lemma floorMainConst_def (f : ℕ → ℂ) :
    floorMainConst f = ∑' n : ℕ, f (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)) := by rfl

/-- Absolute summability of the series defining `floorMainConst f` when
$\|f(n)\| \le C n^\beta$ for $\beta < 1$. -/
lemma summable_floorMainConst_of_rpow {f : ℕ → ℂ} {C β : ℝ} (hβ : β < 1)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ β) :
    Summable fun n : ℕ ↦ f (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)) :=
  NumberTheory.ArithmeticFunction.summable_floorMainConst_of_rpow hβ hf

/-- Reindexing of `floorMainConst` for $r$th-power-supported functions ($r \ge 1$). -/
lemma floorMainConst_powerSupported {r : ℕ} (hr : 1 ≤ r) (h : ℕ → ℂ) :
    floorMainConst (powerSupported r h) =
      ∑' d : ℕ, h (d + 1) /
        ((((d + 1 : ℕ) ^ r : ℕ) : ℂ) * ((((d + 1 : ℕ) ^ r + 1 : ℕ) : ℂ))) :=
  NumberTheory.ArithmeticFunction.floorMainConst_powerSupported hr h

/-- Summability of `floorMainConst (powerSupported r h)` throughout $\alpha < 2r - 1$. -/
lemma summable_floorMainConst_powerSupported {r : ℕ} (hr : 1 ≤ r) {α C : ℝ}
    (hα : α < 2 * (r : ℝ) - 1) (h : ℕ → ℂ)
    (hh : ∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) :
    Summable fun n : ℕ ↦
      powerSupported r h (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)) :=
  NumberTheory.ArithmeticFunction.summable_floorMainConst_powerSupported hr hα h hh

end CoreDefinitions

section DecompositionAndConjecture

/-- Middle-range power-supported sum
$S_f^\flat(x; A; B) = \sum_{(x/A)^{1/r} < d < (x/B)^{1/r}}
h(d)(\lfloor x/d^r \rfloor - \lfloor x/(d^r+1) \rfloor)$. -/
noncomputable def floorFlatSum (r : ℕ) (h : ℕ → ℂ) (x A B : ℝ) : ℂ :=
  ∑ d ∈ Finset.Ioo ⌊(x / A) ^ (1 / (r : ℝ))⌋₊ ⌈(x / B) ^ (1 / (r : ℝ))⌉₊,
    h d * ((⌊x / (d : ℝ) ^ r⌋₊ : ℂ) - (⌊x / ((d : ℝ) ^ r + 1)⌋₊ : ℂ))

/-- Unfolding lemma for `floorFlatSum`. -/
lemma floorFlatSum_def (r : ℕ) (h : ℕ → ℂ) (x A B : ℝ) :
    floorFlatSum r h x A B =
      ∑ d ∈ Finset.Ioo ⌊(x / A) ^ (1 / (r : ℝ))⌋₊ ⌈(x / B) ^ (1 / (r : ℝ))⌉₊,
        h d * ((⌊x / (d : ℝ) ^ r⌋₊ : ℂ) - (⌊x / ((d : ℝ) ^ r + 1)⌋₊ : ℂ)) := by rfl

/-- Small-$d$ power-supported sum
$S_f^\sharp(x; A) = \sum_{1 \le d \le (x/A)^{1/r}}
h(d)(\lfloor x/d^r \rfloor - \lfloor x/(d^r+1) \rfloor)$. -/
noncomputable def floorSharpSum (r : ℕ) (h : ℕ → ℂ) (x A : ℝ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 ⌊(x / A) ^ (1 / (r : ℝ))⌋₊,
    h d * ((⌊x / (d : ℝ) ^ r⌋₊ : ℂ) - (⌊x / ((d : ℝ) ^ r + 1)⌋₊ : ℂ))

/-- Unfolding lemma for `floorSharpSum`. -/
lemma floorSharpSum_def (r : ℕ) (h : ℕ → ℂ) (x A : ℝ) :
    floorSharpSum r h x A =
      ∑ d ∈ Finset.Icc 1 ⌊(x / A) ^ (1 / (r : ℝ))⌋₊,
        h d * ((⌊x / (d : ℝ) ^ r⌋₊ : ℂ) - (⌊x / ((d : ℝ) ^ r + 1)⌋₊ : ℂ)) := by rfl

/-- Middle-range sawtooth sum
$\mathcal{E}_\delta^\flat(x; A, B) = \sum_{(x/A)^{1/r} < d < (x/B)^{1/r}}
d^\alpha \psi(x / (d^r + \delta))$, where $\psi(t) = B_1(\{t\}) = \{t\} - 1/2$. -/
noncomputable def sawtoothFlat (r : ℕ) (α δ x A B : ℝ) : ℝ :=
  ∑ d ∈ Finset.Ioo ⌊(x / A) ^ (1 / (r : ℝ))⌋₊ ⌈(x / B) ^ (1 / (r : ℝ))⌉₊,
    (d : ℝ) ^ α * Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + δ))

/-- Unfolding lemma for `sawtoothFlat`. -/
lemma sawtoothFlat_def (r : ℕ) (α δ x A B : ℝ) :
    sawtoothFlat r α δ x A B =
      ∑ d ∈ Finset.Ioo ⌊(x / A) ^ (1 / (r : ℝ))⌋₊ ⌈(x / B) ^ (1 / (r : ℝ))⌉₊,
        (d : ℝ) ^ α * Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + δ)) := by rfl

/-- Small-$d$ sawtooth sum
$\mathcal{E}_\delta^\sharp(x; A) = \sum_{1 \le d \le (x/A)^{1/r}}
h(d)\psi(x / (d^r + \delta))$, where $\psi(t) = B_1(\{t\}) = \{t\} - 1/2$. -/
noncomputable def sawtoothSharp (r : ℕ) (h : ℕ → ℂ) (δ x A : ℝ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 ⌊(x / A) ^ (1 / (r : ℝ))⌋₊,
    h d * (Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + δ)) : ℂ)

/-- Unfolding lemma for `sawtoothSharp`. -/
lemma sawtoothSharp_def (r : ℕ) (h : ℕ → ℂ) (δ x A : ℝ) :
    sawtoothSharp r h δ x A =
      ∑ d ∈ Finset.Icc 1 ⌊(x / A) ^ (1 / (r : ℝ))⌋₊,
        h d * (Asymptotics.periodicBernoulli 1 (x / ((d : ℝ) ^ r + δ)) : ℂ) := by rfl

/-- Combined sawtooth error term
$\mathcal{E}(x; A, B) = |\mathcal{E}_0^\flat(x; A, B)| + |\mathcal{E}_1^\flat(x; A, B)|
+ \|\mathcal{E}_0^\sharp(x; A)\| + \|\mathcal{E}_1^\sharp(x; A)\|$. -/
noncomputable def sawtoothErr (r : ℕ) (h : ℕ → ℂ) (α x A B : ℝ) : ℝ :=
  |sawtoothFlat r α 0 x A B| + |sawtoothFlat r α 1 x A B| +
    ‖sawtoothSharp r h 0 x A‖ + ‖sawtoothSharp r h 1 x A‖

/-- Unfolding lemma for `sawtoothErr`. -/
lemma sawtoothErr_def (r : ℕ) (h : ℕ → ℂ) (α x A B : ℝ) :
    sawtoothErr r h α x A B =
      |sawtoothFlat r α 0 x A B| + |sawtoothFlat r α 1 x A B| +
        ‖sawtoothSharp r h 0 x A‖ + ‖sawtoothSharp r h 1 x A‖ := by rfl

/-- Nonnegativity of `sawtoothErr`. -/
lemma sawtoothErr_nonneg (r : ℕ) (h : ℕ → ℂ) (α x A B : ℝ) :
    0 ≤ sawtoothErr r h α x A B := by
  rw [sawtoothErr_def]; positivity

/-- Fixed-exponent form of the power-supported floor-sum conjecture at exponent $r$: for every
$\alpha \in [0, 1 / (2r - 1)]$ and every arithmetic function $h : \mathbb{N} \to \mathbb{C}$ with
$h(d) = O(d^\alpha)$, $S_f(x) = C_f x + O(x^{(1 + \alpha) / (2r)})$ for $f$ supported on $r$th
powers via $h$. -/
abbrev PowerFloorSumConjectureAt (r : ℕ) : Prop :=
  NumberTheory.ArithmeticFunction.PowerFloorSumConjectureAt r

/-- Definitional equality for `PowerFloorSumConjectureAt`. -/
lemma powerFloorSumConjectureAt_def (r : ℕ) :
    PowerFloorSumConjectureAt r =
      (∀ (α : ℝ), 0 ≤ α → α ≤ 1 / (2 * (r : ℝ) - 1) →
        ∀ (h : ℕ → ℂ), h =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ α) →
          (fun x : ℝ ↦
            floorSum (powerSupported r h) x - floorMainConst (powerSupported r h) * (x : ℂ))
            =O[Filter.atTop] (fun x : ℝ ↦ x ^ ((1 + α) / (2 * (r : ℝ))))) := by rfl

/-- Equivalence characterization for `PowerFloorSumConjectureAt`. -/
lemma powerFloorSumConjectureAt_iff (r : ℕ) :
    PowerFloorSumConjectureAt r ↔
      ∀ (α : ℝ), 0 ≤ α → α ≤ 1 / (2 * (r : ℝ) - 1) →
        ∀ (h : ℕ → ℂ), h =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ α) →
          (fun x : ℝ ↦
            floorSum (powerSupported r h) x - floorMainConst (powerSupported r h) * (x : ℂ))
            =O[Filter.atTop] (fun x : ℝ ↦ x ^ ((1 + α) / (2 * (r : ℝ)))) := Iff.rfl

/-- Full power-supported floor-sum conjecture: `PowerFloorSumConjectureAt r` holds for every
integer $r \ge 2$. -/
abbrev PowerFloorSumConjecture : Prop :=
  NumberTheory.ArithmeticFunction.PowerFloorSumConjecture

/-- Definitional equality for `PowerFloorSumConjecture`. -/
lemma powerFloorSumConjecture_def :
    PowerFloorSumConjecture = (∀ r : ℕ, 2 ≤ r → PowerFloorSumConjectureAt r) := by rfl

/-- Equivalence characterization for `PowerFloorSumConjecture`. -/
lemma powerFloorSumConjecture_iff :
    PowerFloorSumConjecture ↔ ∀ r : ℕ, 2 ≤ r → PowerFloorSumConjectureAt r := Iff.rfl

/-- Equivalence between $h(d) = O(d^\alpha)$ as $d \to \infty$ and the existence of a uniform
constant $C \ge 0$ such that $\|h(d)\| \le C d^\alpha$ for all $d \ge 1$. -/
lemma isBigO_rpow_iff_exists_bound {h : ℕ → ℂ} {α : ℝ} :
    h =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ α) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α := by
  constructor
  · intro hO
    rw [Asymptotics.isBigO_iff] at hO
    obtain ⟨C₀, hEv⟩ := hO
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEv
    let S : ℝ := ∑ k ∈ Finset.Ico 1 N, ‖h k‖ / (k : ℝ) ^ α
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦
      div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) α)
    refine ⟨max 0 C₀ + S, add_nonneg (le_max_left 0 C₀) hS_nn, fun d hd1 ↦ ?_⟩
    by_cases hdN : N ≤ d
    · have hbd := hN d hdN
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) α)] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_right
        ((le_max_right 0 C₀).trans (le_add_of_nonneg_right hS_nn))
        (Real.rpow_nonneg (Nat.cast_nonneg d) α))
    · have hmem : d ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨hd1, by omega⟩
      have hd_pos : 0 < (d : ℝ) ^ α :=
        Real.rpow_pos_of_pos (by exact_mod_cast hd1 : (0 : ℝ) < d) α
      have hterm : ‖h d‖ / (d : ℝ) ^ α ≤ S :=
        Finset.single_le_sum
          (fun k _ ↦ div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) α)) hmem
      have hle : ‖h d‖ / (d : ℝ) ^ α ≤ max 0 C₀ + S :=
        hterm.trans (le_add_of_nonneg_left (le_max_left 0 C₀))
      exact (div_le_iff₀ hd_pos).mp hle
  · rintro ⟨C, _, hbd⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) α)]
    exact hbd d hd

end DecompositionAndConjecture

end Papers.arxiv_2208_05589
