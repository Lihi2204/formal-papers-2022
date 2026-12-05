module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Briggs, Pavel Panchekha, "Synthesizing
   Mathematical Identities with E-Graphs", arXiv:2206.07086, https://arxiv.org/abs/2206.07086.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
public import Papers.arxiv_2206_07086.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Range-Reduction Identities, Compound Examples, and Rewrite-Rule Soundness

Formalizes the motivating range-reduction identities, compound-function identities, and
partial-domain rewrite-rule soundness analyses of Ian Briggs and Pavel Panchekha,
*Synthesizing Mathematical Identities with E-Graphs* (`arXiv:2206.07086`,
`main.tex`, §§2–3.1, §4, §6):

- **Table 1 (`tbl:reductionTable`, `main.tex:370-378`)**: all four range-reduction and
  reconstruction identities for `Real.sin`, plus their end-to-end reduction of every `x : ℝ`
  to `[0, π / 2]` (`sin_full_range_reduction`).
- **Compound function identities (`main.tex:387-389, 504-507, 607-614, 883-908`)**:
  `tan x - sin x`, `(1 - tan x * tan x) / (1 + tan x * tan x)`, `(1 - cos x) / sin x`,
  `log (x + 1) - log x`, and `√(a^2 + b^2)`.
- **Rewrite-rule domain preservation and unsoundness counterexamples (`§3.1`,
  `main.tex:429-480`)**: proofs of domain-preserving soundness for algebraic and trigonometric
  rules (including `a / (b * c) ⇝ (a / b) / c`), disproof of domain preservation for
  `a / b ⇝ 1 / (b / a)` at `a = 0, b = 1`, and the syntactic derivation of `0 ≡ 1` via
  `0 * (1 / 0)` when `rgt-mult-inverse` and `mul0-lft` are applied to wholly undefined terms.
-/

public section

namespace Papers.arxiv_2206_07086

/-! ### Table 1: Range Reduction and Reconstruction for `sin(x)` (§2) -/

/-- Table 1, Row 1 (`main.tex:372`): oddness `sin x = -sin (-x)`, `s y = -y`, `t x = -x`. -/
def sinNegReduction : RangeReduction where
  s := fun y ↦ -y
  t := fun x ↦ -x

@[simp]
theorem sinNegReduction_s (y : ℝ) : sinNegReduction.s y = -y := by
  rw [sinNegReduction]

@[simp]
theorem sinNegReduction_t (x : ℝ) : sinNegReduction.t x = -x := by
  rw [sinNegReduction]

/-- Periodicity reduction `sin x = sin (x - 2πn)` for `n : ℤ` (`main.tex:338, 373`). -/
noncomputable def sinPeriodReduction (n : ℤ) : RangeReduction where
  s := fun y ↦ y
  t := fun x ↦ x - 2 * Real.pi * n

@[simp]
theorem sinPeriodReduction_s (n : ℤ) (y : ℝ) : (sinPeriodReduction n).s y = y := by
  rw [sinPeriodReduction]

@[simp]
theorem sinPeriodReduction_t (n : ℤ) (x : ℝ) :
    (sinPeriodReduction n).t x = x - 2 * Real.pi * n := by
  rw [sinPeriodReduction]

/-- Table 1, Row 2 (`main.tex:373`): modular reduction `t x = x - 2π ⌊x / (2π)⌋`, `s y = y`. -/
noncomputable def sinModTwoPiReduction : RangeReduction where
  s := fun y ↦ y
  t := fun x ↦ x - 2 * Real.pi * (⌊x / (2 * Real.pi)⌋ : ℝ)

@[simp]
theorem sinModTwoPiReduction_s (y : ℝ) : sinModTwoPiReduction.s y = y := by
  rw [sinModTwoPiReduction]

@[simp]
theorem sinModTwoPiReduction_t (x : ℝ) :
    sinModTwoPiReduction.t x = x - 2 * Real.pi * (⌊x / (2 * Real.pi)⌋ : ℝ) := by
  rw [sinModTwoPiReduction]

/-- Table 1, Row 3 (`main.tex:374`): half-period shift `sin x = -sin (x - π)`, `s y = -y`,
`t x = x - π`. -/
noncomputable def sinSubPiReduction : RangeReduction where
  s := fun y ↦ -y
  t := fun x ↦ x - Real.pi

@[simp]
theorem sinSubPiReduction_s (y : ℝ) : sinSubPiReduction.s y = -y := by
  rw [sinSubPiReduction]

@[simp]
theorem sinSubPiReduction_t (x : ℝ) : sinSubPiReduction.t x = x - Real.pi := by
  rw [sinSubPiReduction]

/-- Table 1, Row 4 (`main.tex:375`): horizontal reflection `sin x = sin (π - x)`, `s y = y`,
`t x = π - x`. -/
noncomputable def sinPiSubReduction : RangeReduction where
  s := fun y ↦ y
  t := fun x ↦ Real.pi - x

@[simp]
theorem sinPiSubReduction_s (y : ℝ) : sinPiSubReduction.s y = y := by
  rw [sinPiSubReduction]

@[simp]
theorem sinPiSubReduction_t (x : ℝ) : sinPiSubReduction.t x = Real.pi - x := by
  rw [sinPiSubReduction]

/-- `sin x = -sin (-x)` holds for all `x : ℝ` (Table 1, Row 1, `main.tex:372`). -/
theorem sinNegReduction_satisfies :
    sinNegReduction.SatisfiesOn Real.sin Set.univ := by
  rw [RangeReduction.satisfiesOn_iff]
  intro x _
  simp only [sinNegReduction_s, sinNegReduction_t, Real.sin_neg, neg_neg]

/-- Negation maps `(-∞, 0]` into `[0, ∞)` (Table 1, Row 1, `main.tex:372`). -/
theorem sinNegReduction_reduces :
    sinNegReduction.ReducesDomain (Set.Iic 0) (Set.Ici 0) := by
  rw [RangeReduction.reducesDomain_iff]
  intro x hx
  simp only [Set.mem_Iic] at hx
  simp only [sinNegReduction_t, Set.mem_Ici]
  linarith

/-- `sin x = sin (x - 2πn)` holds for every `n : ℤ` and `x : ℝ` (`main.tex:338, 373`). -/
theorem sinPeriodReduction_satisfies (n : ℤ) :
    (sinPeriodReduction n).SatisfiesOn Real.sin Set.univ := by
  rw [RangeReduction.satisfiesOn_iff]
  intro x _
  simp only [sinPeriodReduction_s, sinPeriodReduction_t]
  have h : x - 2 * Real.pi * (n : ℝ) = x + ((-n : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h, Real.sin_add_int_mul_two_pi]

/-- `sin x = sin (x - 2π ⌊x / (2π)⌋)` holds for all `x : ℝ` (Table 1, Row 2,
`main.tex:373`). -/
theorem sinModTwoPiReduction_satisfies :
    sinModTwoPiReduction.SatisfiesOn Real.sin Set.univ := by
  rw [RangeReduction.satisfiesOn_iff]
  intro x _
  exact (sinPeriodReduction_satisfies ⌊x / (2 * Real.pi)⌋).apply trivial

/-- The modular reduction `t x = x - 2π ⌊x / (2π)⌋` maps all of `ℝ` into `[0, 2π)`
(and hence `[0, 2π]`, Table 1, Row 2, `main.tex:373`). -/
theorem sinModTwoPiReduction_reduces :
    sinModTwoPiReduction.ReducesDomain Set.univ (Set.Ico 0 (2 * Real.pi)) := by
  rw [RangeReduction.reducesDomain_iff]
  intro x _
  have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hlo : (⌊x / (2 * Real.pi)⌋ : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
  have hhi : x / (2 * Real.pi) < (⌊x / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo' : 2 * Real.pi * (⌊x / (2 * Real.pi)⌋ : ℝ) ≤ x := by
    have := (le_div_iff₀ h2pi).mp hlo
    linarith
  have hhi' : x < 2 * Real.pi * ((⌊x / (2 * Real.pi)⌋ : ℝ) + 1) := by
    have := (div_lt_iff₀ h2pi).mp hhi
    linarith
  simp only [sinModTwoPiReduction_t, Set.mem_Ico]
  constructor <;> linarith

/-- `sin x = -sin (x - π)` holds for all `x : ℝ` (Table 1, Row 3, `main.tex:374`). -/
theorem sinSubPiReduction_satisfies :
    sinSubPiReduction.SatisfiesOn Real.sin Set.univ := by
  rw [RangeReduction.satisfiesOn_iff]
  intro x _
  simp only [sinSubPiReduction_s, sinSubPiReduction_t, Real.sin_sub_pi, neg_neg]

/-- Subtracting `π` maps `[π, 2π]` into `[0, π]` (Table 1, Row 3, `main.tex:374`). -/
theorem sinSubPiReduction_reduces :
    sinSubPiReduction.ReducesDomain (Set.Icc Real.pi (2 * Real.pi)) (Set.Icc 0 Real.pi) := by
  rw [RangeReduction.reducesDomain_iff]
  intro x hx
  simp only [Set.mem_Icc] at hx
  simp only [sinSubPiReduction_t, Set.mem_Icc]
  constructor <;> linarith

/-- `sin x = sin (π - x)` holds for all `x : ℝ` (Table 1, Row 4, `main.tex:375`). -/
theorem sinPiSubReduction_satisfies :
    sinPiSubReduction.SatisfiesOn Real.sin Set.univ := by
  rw [RangeReduction.satisfiesOn_iff]
  intro x _
  simp only [sinPiSubReduction_s, sinPiSubReduction_t, Real.sin_pi_sub]

/-- Reflecting across `π / 2` maps `[π / 2, π]` into `[0, π / 2]` (Table 1, Row 4,
`main.tex:375`). -/
theorem sinPiSubReduction_reduces :
    sinPiSubReduction.ReducesDomain (Set.Icc (Real.pi / 2) Real.pi) (Set.Icc 0 (Real.pi / 2)) := by
  rw [RangeReduction.reducesDomain_iff]
  intro x hx
  simp only [Set.mem_Icc] at hx
  simp only [sinPiSubReduction_t, Set.mem_Icc]
  constructor <;> linarith

/-- Complete range reduction for `sin` (`§2`, `main.tex:288-344`, Table 1): every real input
`x` reduces via the four Table 1 identities to an argument `x' ∈ [0, π / 2]` with
`sin x = σ * sin x'` for a sign `σ ∈ {1, -1}`. -/
theorem sin_full_range_reduction (x : ℝ) :
    ∃ (σ : ℝ) (x' : ℝ),
      (σ = 1 ∨ σ = -1) ∧ x' ∈ Set.Icc 0 (Real.pi / 2) ∧ Real.sin x = σ * Real.sin x' := by
  -- Step 1: reduce x into [0, 2π) via Row 2.
  set y := sinModTwoPiReduction.t x
  have hy_mem : y ∈ Set.Ico 0 (2 * Real.pi) := sinModTwoPiReduction_reduces.apply trivial
  have hxy : Real.sin x = Real.sin y := sinModTwoPiReduction_satisfies.apply trivial
  -- Step 2: reduce [0, 2π) into [0, π] via Row 3 (possibly negating).
  have hstep2 : ∃ (σ : ℝ) (z : ℝ),
      (σ = 1 ∨ σ = -1) ∧ z ∈ Set.Icc 0 Real.pi ∧ Real.sin y = σ * Real.sin z := by
    by_cases hle : y ≤ Real.pi
    · exact ⟨1, y, Or.inl rfl, ⟨hy_mem.1, hle⟩, by ring⟩
    · have hgt : Real.pi < y := lt_of_not_ge hle
      have hz : sinSubPiReduction.t y ∈ Set.Icc 0 Real.pi :=
        sinSubPiReduction_reduces.apply ⟨le_of_lt hgt, le_of_lt hy_mem.2⟩
      have hsy : Real.sin y = -Real.sin (sinSubPiReduction.t y) :=
        sinSubPiReduction_satisfies.apply trivial
      exact ⟨-1, sinSubPiReduction.t y, Or.inr rfl, hz, by linarith⟩
  rcases hstep2 with ⟨σ, z, hσ, hz_mem, hyz⟩
  -- Step 3: reduce [0, π] into [0, π / 2] via Row 4.
  by_cases hhalf : z ≤ Real.pi / 2
  · exact ⟨σ, z, hσ, ⟨hz_mem.1, hhalf⟩, by rw [hxy, hyz]⟩
  · have hgt : Real.pi / 2 < z := lt_of_not_ge hhalf
    have hx' : sinPiSubReduction.t z ∈ Set.Icc 0 (Real.pi / 2) :=
      sinPiSubReduction_reduces.apply ⟨le_of_lt hgt, hz_mem.2⟩
    have hsz : Real.sin z = Real.sin (sinPiSubReduction.t z) :=
      sinPiSubReduction_satisfies.apply trivial
    exact ⟨σ, sinPiSubReduction.t z, hσ, hx', by rw [hxy, hyz, hsz]⟩

/-! ### Compound Function Identities (§2, §3.2, §4, §6) -/

/-- The running compound benchmark `f(x) = tan(x) - sin(x)` (`main.tex:504, 607`). -/
noncomputable def tanSubSin (x : ℝ) : ℝ :=
  Real.tan x - Real.sin x

/-- `tan(x) - sin(x) = -(tan(-x) - sin(-x))` (`main.tex:504-507`). -/
theorem tanSubSin_odd : sinNegReduction.SatisfiesOn tanSubSin Set.univ := by
  rw [RangeReduction.satisfiesOn_iff]
  intro x _
  simp only [tanSubSin, sinNegReduction_s, sinNegReduction_t, Real.tan_neg, Real.sin_neg]
  ring

/-- `tan(x) - sin(x)` is `2π`-periodic (`main.tex:608-614`). -/
theorem tanSubSin_add_int_two_pi (n : ℤ) (x : ℝ) :
    tanSubSin (x + 2 * Real.pi * n) = tanSubSin x := by
  have h1 : x + 2 * Real.pi * (n : ℝ) = x + (n : ℝ) * (2 * Real.pi) := by ring
  have h2 : x + 2 * Real.pi * (n : ℝ) = x + ((2 * n : ℤ) : ℝ) * Real.pi := by
    push_cast; ring
  simp only [tanSubSin]
  rw [h1, Real.sin_add_int_mul_two_pi, ← h1, h2, Real.tan_add_int_mul_pi]

/-- Period-`2π` shift reduction `t x = x + 2π`, `s y = y` (`main.tex:608`). -/
noncomputable def shiftTwoPiReduction : RangeReduction where
  s := fun y ↦ y
  t := fun x ↦ x + 2 * Real.pi

@[simp]
theorem shiftTwoPiReduction_s (y : ℝ) : shiftTwoPiReduction.s y = y := by
  rw [shiftTwoPiReduction]

@[simp]
theorem shiftTwoPiReduction_t (x : ℝ) : shiftTwoPiReduction.t x = x + 2 * Real.pi := by
  rw [shiftTwoPiReduction]

/-- Period-`4π` shift reduction `t x = x + 4π`, `s y = y` (`main.tex:608`). -/
noncomputable def shiftFourPiReduction : RangeReduction where
  s := fun y ↦ y
  t := fun x ↦ x + 4 * Real.pi

@[simp]
theorem shiftFourPiReduction_s (y : ℝ) : shiftFourPiReduction.s y = y := by
  rw [shiftFourPiReduction]

@[simp]
theorem shiftFourPiReduction_t (x : ℝ) : shiftFourPiReduction.t x = x + 4 * Real.pi := by
  rw [shiftFourPiReduction]

/-- `tan(x) - sin(x)` satisfies `f(x) = f(x + 2π)` (`main.tex:608`). -/
theorem tanSubSin_shiftTwoPi :
    shiftTwoPiReduction.SatisfiesOn tanSubSin Set.univ := by
  rw [RangeReduction.satisfiesOn_iff]
  intro x _
  have h := tanSubSin_add_int_two_pi 1 x
  simp only [Int.cast_one, mul_one] at h
  simp only [shiftTwoPiReduction_s, shiftTwoPiReduction_t]
  exact h.symm

/-- `tan(x) - sin(x)` satisfies `f(x) = f(x + 4π)` (`main.tex:608`). -/
theorem tanSubSin_shiftFourPi :
    shiftFourPiReduction.SatisfiesOn tanSubSin Set.univ := by
  rw [RangeReduction.satisfiesOn_iff]
  intro x _
  have h := tanSubSin_add_int_two_pi 2 x
  have h4 : x + 2 * Real.pi * ((2 : ℤ) : ℝ) = x + 4 * Real.pi := by push_cast; ring
  rw [h4] at h
  simp only [shiftFourPiReduction_s, shiftFourPiReduction_t]
  exact h.symm

/-- Composing `f(x) = f(x + 2π)` with itself yields `f(x) = f(x + 4π)` (`main.tex:612-613`). -/
theorem shiftTwoPi_comp_self :
    shiftTwoPiReduction.comp shiftTwoPiReduction = shiftFourPiReduction := by
  ext x
  · simp only [RangeReduction.comp_s, shiftTwoPiReduction_s, shiftFourPiReduction_s]
  · simp only [RangeReduction.comp_t, shiftTwoPiReduction_t, shiftFourPiReduction_t]
    ring

/-- The compound benchmark `(1 - tan(x) * tan(x)) / (1 + tan(x) * tan(x))` (`main.tex:388`). -/
noncomputable def cosDoubleViaTan (x : ℝ) : ℝ :=
  (1 - Real.tan x * Real.tan x) / (1 + Real.tan x * Real.tan x)

/-- Away from poles of `tan`, `(1 - tan^2 x) / (1 + tan^2 x) = cos(2x)` (`main.tex:388`). -/
theorem cosDoubleViaTan_eq_cos_two_mul {x : ℝ} (hcos : Real.cos x ≠ 0) :
    cosDoubleViaTan x = Real.cos (2 * x) := by
  have hsq : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := Real.cos_sq_add_sin_sq x
  rw [cosDoubleViaTan, Real.tan_eq_sin_div_cos, Real.cos_two_mul]
  field_simp [hcos]
  rw [hsq]
  linarith

/-- `(1 - tan(x) * tan(x)) / (1 + tan(x) * tan(x))` is even and `π`-periodic (`main.tex:388`). -/
theorem cosDoubleViaTan_even_and_periodic (x : ℝ) :
    cosDoubleViaTan x = cosDoubleViaTan (-x) ∧
    cosDoubleViaTan x = cosDoubleViaTan (x + Real.pi) := by
  constructor <;> simp [cosDoubleViaTan, Real.tan_neg, Real.tan_add_pi]

/-- The compound benchmark `(1 - cos(x)) / sin(x)` (`main.tex:389`). -/
noncomputable def oneSubCosDivSin (x : ℝ) : ℝ :=
  (1 - Real.cos x) / Real.sin x

/-- `(1 - cos(x)) / sin(x)` is odd and `2π`-periodic (`main.tex:389`). -/
theorem oneSubCosDivSin_odd_and_periodic (x : ℝ) :
    oneSubCosDivSin x = -oneSubCosDivSin (-x) ∧
    oneSubCosDivSin x = oneSubCosDivSin (x + 2 * Real.pi) := by
  constructor
  · simp only [oneSubCosDivSin, Real.cos_neg, Real.sin_neg, div_neg, neg_neg]
  · simp only [oneSubCosDivSin, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- For `x > 0`, `log(x + 1) - log(x) = log(1 + 1 / x)` (`main.tex:387`). -/
theorem log_add_one_sub_log_eq {x : ℝ} (hx : 0 < x) :
    Real.log (x + 1) - Real.log x = Real.log (1 + 1 / x) := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hx1 : x + 1 ≠ 0 := by linarith
  rw [← Real.log_div hx1 hx0]
  congr 1
  field_simp [hx0]

/-- The two-variable hypotenuse function `f(a, b) = √(a^2 + b^2)` (`main.tex:883-908`) is
symmetric in `(a, b)` and even in each argument separately. -/
theorem hypot_symm_and_even (a b : ℝ) :
    Real.sqrt (a ^ 2 + b ^ 2) = Real.sqrt (b ^ 2 + a ^ 2) ∧
    Real.sqrt ((-a) ^ 2 + b ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) ∧
    Real.sqrt (a ^ 2 + (-b) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [add_comm]
  · rw [neg_sq]
  · rw [neg_sq]

/-! ### Rewrite-Rule Soundness and Unsoundness Counterexamples (§3.1) -/

/-- `mul0-lft`: `0 * a ⇝ 0` (`main.tex:432-434`). -/
def ruleMul0Lft : RewriteRule where
  lhs := .binary .mul (.const 0) (.pvar 0)
  rhs := .const 0

/-- `rgt-mult-inverse`: `a * (1 / a) ⇝ 1` (`main.tex:429-431`). -/
def ruleRgtMultInv : RewriteRule where
  lhs := .binary .mul (.pvar 0) (.binary .div (.const 1) (.pvar 0))
  rhs := .const 1

/-- Unsafe reciprocal-division rule `a / b ⇝ 1 / (b / a)` (`main.tex:455-461`). -/
def ruleDivRecip : RewriteRule where
  lhs := .binary .div (.pvar 0) (.pvar 1)
  rhs := .binary .div (.const 1) (.binary .div (.pvar 1) (.pvar 0))

/-- Safe nested-division rule `a / (b * c) ⇝ (a / b) / c` (`main.tex:470-477`). -/
def ruleDivMul : RewriteRule where
  lhs := .binary .div (.pvar 0) (.binary .mul (.pvar 1) (.pvar 2))
  rhs := .binary .div (.binary .div (.pvar 0) (.pvar 1)) (.pvar 2)

/-- Additive commutativity `a + b ⇝ b + a` (`main.tex:423`). -/
def ruleAddComm : RewriteRule where
  lhs := .binary .add (.pvar 0) (.pvar 1)
  rhs := .binary .add (.pvar 1) (.pvar 0)

/-- Left additive identity `0 + a ⇝ a` (`main.tex:571`). -/
def ruleAddZeroLft : RewriteRule where
  lhs := .binary .add (.const 0) (.pvar 0)
  rhs := .pvar 0

/-- Double negation `-(-a) ⇝ a` (`main.tex:741`). -/
def ruleNegNeg : RewriteRule where
  lhs := .unary .neg (.unary .neg (.pvar 0))
  rhs := .pvar 0

/-- Evenness of cosine `cos(-a) ⇝ cos(a)` (`main.tex:423`). -/
def ruleCosNeg : RewriteRule where
  lhs := .unary .cos (.unary .neg (.pvar 0))
  rhs := .unary .cos (.pvar 0)

/-- Oddness of sine `sin(-a) ⇝ -sin(a)` (`main.tex:225`). -/
def ruleSinNeg : RewriteRule where
  lhs := .unary .sin (.unary .neg (.pvar 0))
  rhs := .unary .neg (.unary .sin (.pvar 0))

/-- Oddness of tangent `tan(-a) ⇝ -tan(a)` (`main.tex:504-507`). -/
def ruleTanNeg : RewriteRule where
  lhs := .unary .tan (.unary .neg (.pvar 0))
  rhs := .unary .neg (.unary .tan (.pvar 0))

/-- `2π`-periodicity of sine `sin(a + 2π) ⇝ sin(a)` (`main.tex:225`). -/
noncomputable def ruleSinAddTwoPi : RewriteRule where
  lhs := .unary .sin (.binary .add (.pvar 0) (.const (2 * Real.pi)))
  rhs := .unary .sin (.pvar 0)

/-- `2π`-periodicity of tangent `tan(a + 2π) ⇝ tan(a)` (`main.tex:608`). -/
noncomputable def ruleTanAddTwoPi : RewriteRule where
  lhs := .unary .tan (.binary .add (.pvar 0) (.const (2 * Real.pi)))
  rhs := .unary .tan (.pvar 0)

/-- `mul0-lft` (`0 * a ⇝ 0`) is universally domain-preserving and sound (whenever `a` is
defined, `0 * a = 0`). -/
theorem ruleMul0Lft_isDomainPreserving : ruleMul0Lft.IsDomainPreserving := by
  rw [RewriteRule.isDomainPreserving_iff]
  intro f
  rw [RewriteRule.isDomainPreservingFor_iff]
  intro x ρ v hlhs
  simp only [ruleMul0Lft, Pat.evalPartial_binary, Pat.evalPartial_const, Pat.evalPartial_pvar,
    Option.bind_some, Option.bind_eq_some_iff, BinaryOp.evalPartial_mul,
    Option.some.injEq] at hlhs ⊢
  rcases hlhs with ⟨a, _, hv⟩
  linarith

/-- `rgt-mult-inverse` (`a * (1 / a) ⇝ 1`) is universally domain-preserving and sound:
the left-hand side is defined only when `a ≠ 0`, where `a * (1 / a) = 1`. -/
theorem ruleRgtMultInv_isDomainPreserving : ruleRgtMultInv.IsDomainPreserving := by
  rw [RewriteRule.isDomainPreserving_iff]
  intro f
  rw [RewriteRule.isDomainPreservingFor_iff]
  intro x ρ v hlhs
  simp only [ruleRgtMultInv, Pat.evalPartial_binary, Pat.evalPartial_const, Pat.evalPartial_pvar,
    Option.bind_some, Option.bind_eq_some_iff, BinaryOp.evalPartial_mul,
    Option.some.injEq] at hlhs ⊢
  rcases hlhs with ⟨a, ha, b, ⟨a', ha', hdiv⟩, hv⟩
  have haa' : a' = a := Option.some.inj (ha'.symm.trans ha)
  rw [haa', BinaryOp.evalPartial_div_eq_some_iff] at hdiv
  rcases hdiv with ⟨hne, hb⟩
  rw [← hv, ← hb]
  field_simp [hne]

/-- `a / b ⇝ 1 / (b / a)` fails domain preservation (`main.tex:455-461`): at `a = 0, b = 1`,
the left-hand side evaluates to `some 0` while the right-hand side `1 / (1 / 0)` is undefined
(`none`). -/
theorem ruleDivRecip_not_isDomainPreserving : ¬ ruleDivRecip.IsDomainPreserving := by
  intro h
  have hlhs : ruleDivRecip.lhs.evalPartial (fun _ ↦ none) 0
      (fun n ↦ if n = 0 then some 0 else some 1) = some 0 := by
    simp only [ruleDivRecip, Pat.evalPartial_binary, Pat.evalPartial_pvar, ↓reduceIte,
      Nat.one_ne_zero, Option.bind_some]
    rw [BinaryOp.evalPartial_div_of_ne_zero one_ne_zero]
    simp
  have hrhs := (h.for_interp (fun _ ↦ none)).apply hlhs
  simp only [ruleDivRecip, Pat.evalPartial_binary, Pat.evalPartial_const, Pat.evalPartial_pvar,
    ↓reduceIte, Nat.one_ne_zero, Option.bind_some, BinaryOp.evalPartial_div_zero,
    Option.bind_none, reduceCtorEq] at hrhs

/-- `a / (b * c) ⇝ (a / b) / c` is universally domain-preserving and sound (`main.tex:470-477`):
if `b * c ≠ 0`, then both `b ≠ 0` and `c ≠ 0`, and `a / (b * c) = (a / b) / c`. -/
theorem ruleDivMul_isDomainPreserving : ruleDivMul.IsDomainPreserving := by
  rw [RewriteRule.isDomainPreserving_iff]
  intro f
  rw [RewriteRule.isDomainPreservingFor_iff]
  intro x ρ v hlhs
  simp only [ruleDivMul, Pat.evalPartial_binary, Pat.evalPartial_pvar,
    Option.bind_eq_some_iff, BinaryOp.evalPartial_mul, Option.some.injEq] at hlhs ⊢
  rcases hlhs with ⟨a, ha, bc, ⟨b, hb, c, hc, rfl⟩, hdiv⟩
  rw [BinaryOp.evalPartial_div_eq_some_iff] at hdiv
  rcases hdiv with ⟨hbc, hv⟩
  have hb0 : b ≠ 0 := left_ne_zero_of_mul hbc
  have hc0 : c ≠ 0 := right_ne_zero_of_mul hbc
  refine ⟨a / b, ⟨a, ha, b, hb, BinaryOp.evalPartial_div_of_ne_zero hb0⟩, c, hc, ?_⟩
  rw [BinaryOp.evalPartial_div_of_ne_zero hc0, ← hv, div_div]

/-- Additive commutativity `a + b ⇝ b + a` is universally domain-preserving and sound. -/
theorem ruleAddComm_isDomainPreserving : ruleAddComm.IsDomainPreserving := by
  rw [RewriteRule.isDomainPreserving_iff]
  intro f
  rw [RewriteRule.isDomainPreservingFor_iff]
  intro x ρ v hlhs
  simp only [ruleAddComm, Pat.evalPartial_binary, Pat.evalPartial_pvar,
    Option.bind_eq_some_iff, BinaryOp.evalPartial_add, Option.some.injEq] at hlhs ⊢
  rcases hlhs with ⟨a, ha, b, hb, hv⟩
  exact ⟨b, hb, a, ha, by linarith⟩

/-- Left additive identity `0 + a ⇝ a` is universally domain-preserving and sound. -/
theorem ruleAddZeroLft_isDomainPreserving : ruleAddZeroLft.IsDomainPreserving := by
  rw [RewriteRule.isDomainPreserving_iff]
  intro f
  rw [RewriteRule.isDomainPreservingFor_iff]
  intro x ρ v hlhs
  simp only [ruleAddZeroLft, Pat.evalPartial_binary, Pat.evalPartial_const, Pat.evalPartial_pvar,
    Option.bind_some, Option.bind_eq_some_iff, BinaryOp.evalPartial_add,
    Option.some.injEq] at hlhs ⊢
  rcases hlhs with ⟨a, ha, hv⟩
  rw [ha]
  congr 1
  linarith

/-- Double negation `-(-a) ⇝ a` is universally domain-preserving and sound. -/
theorem ruleNegNeg_isDomainPreserving : ruleNegNeg.IsDomainPreserving := by
  rw [RewriteRule.isDomainPreserving_iff]
  intro f
  rw [RewriteRule.isDomainPreservingFor_iff]
  intro x ρ v hlhs
  simp only [ruleNegNeg, Pat.evalPartial_unary, Pat.evalPartial_pvar,
    Option.bind_eq_some_iff, UnaryOp.evalPartial_neg, Option.some.injEq] at hlhs ⊢
  rcases hlhs with ⟨_, ⟨a, ha, rfl⟩, hv⟩
  rw [ha]
  congr 1
  linarith

/-- Evenness `cos(-a) ⇝ cos(a)` is universally domain-preserving and sound. -/
theorem ruleCosNeg_isDomainPreserving : ruleCosNeg.IsDomainPreserving := by
  rw [RewriteRule.isDomainPreserving_iff]
  intro f
  rw [RewriteRule.isDomainPreservingFor_iff]
  intro x ρ v hlhs
  simp only [ruleCosNeg, Pat.evalPartial_unary, Pat.evalPartial_pvar,
    Option.bind_eq_some_iff, UnaryOp.evalPartial_neg, UnaryOp.evalPartial_cos,
    Option.some.injEq] at hlhs ⊢
  rcases hlhs with ⟨_, ⟨a, ha, rfl⟩, hv⟩
  exact ⟨a, ha, by rw [← hv, Real.cos_neg]⟩

/-- Oddness `sin(-a) ⇝ -sin(a)` is universally domain-preserving and sound. -/
theorem ruleSinNeg_isDomainPreserving : ruleSinNeg.IsDomainPreserving := by
  rw [RewriteRule.isDomainPreserving_iff]
  intro f
  rw [RewriteRule.isDomainPreservingFor_iff]
  intro x ρ v hlhs
  simp only [ruleSinNeg, Pat.evalPartial_unary, Pat.evalPartial_pvar,
    Option.bind_eq_some_iff, UnaryOp.evalPartial_neg, UnaryOp.evalPartial_sin,
    Option.some.injEq] at hlhs ⊢
  rcases hlhs with ⟨_, ⟨a, ha, rfl⟩, hv⟩
  exact ⟨Real.sin a, ⟨a, ha, rfl⟩, by rw [← hv, Real.sin_neg]⟩

/-- Oddness `tan(-a) ⇝ -tan(a)` is universally domain-preserving and sound. -/
theorem ruleTanNeg_isDomainPreserving : ruleTanNeg.IsDomainPreserving := by
  rw [RewriteRule.isDomainPreserving_iff]
  intro f
  rw [RewriteRule.isDomainPreservingFor_iff]
  intro x ρ v hlhs
  simp only [ruleTanNeg, Pat.evalPartial_unary, Pat.evalPartial_pvar,
    Option.bind_eq_some_iff, UnaryOp.evalPartial_neg, Option.some.injEq] at hlhs ⊢
  rcases hlhs with ⟨_, ⟨a, ha, rfl⟩, htan⟩
  rw [UnaryOp.evalPartial_tan_eq_some_iff] at htan
  rcases htan with ⟨hcos, hv⟩
  rw [Real.cos_neg] at hcos
  refine ⟨Real.tan a, ⟨a, ha, ?_⟩, ?_⟩
  · rw [UnaryOp.evalPartial_tan_eq_some_iff]; exact ⟨hcos, rfl⟩
  · rw [← hv, Real.tan_neg]

/-- Periodicity `sin(a + 2π) ⇝ sin(a)` is universally domain-preserving and sound. -/
theorem ruleSinAddTwoPi_isDomainPreserving : ruleSinAddTwoPi.IsDomainPreserving := by
  rw [RewriteRule.isDomainPreserving_iff]
  intro f
  rw [RewriteRule.isDomainPreservingFor_iff]
  intro x ρ v hlhs
  simp only [ruleSinAddTwoPi, Pat.evalPartial_unary, Pat.evalPartial_binary,
    Pat.evalPartial_pvar, Pat.evalPartial_const, Option.bind_some, Option.bind_eq_some_iff,
    BinaryOp.evalPartial_add, UnaryOp.evalPartial_sin, Option.some.injEq] at hlhs ⊢
  rcases hlhs with ⟨_, ⟨a, ha, rfl⟩, hv⟩
  exact ⟨a, ha, by rw [← hv, Real.sin_add_two_pi]⟩

/-- Periodicity `tan(a + 2π) ⇝ tan(a)` is universally domain-preserving and sound. -/
theorem ruleTanAddTwoPi_isDomainPreserving : ruleTanAddTwoPi.IsDomainPreserving := by
  rw [RewriteRule.isDomainPreserving_iff]
  intro f
  rw [RewriteRule.isDomainPreservingFor_iff]
  intro x ρ v hlhs
  simp only [ruleTanAddTwoPi, Pat.evalPartial_unary, Pat.evalPartial_binary,
    Pat.evalPartial_pvar, Pat.evalPartial_const, Option.bind_some, Option.bind_eq_some_iff,
    BinaryOp.evalPartial_add, Option.some.injEq] at hlhs ⊢
  rcases hlhs with ⟨_, ⟨a, ha, rfl⟩, htan⟩
  rw [UnaryOp.evalPartial_tan_eq_some_iff] at htan
  rcases htan with ⟨hcos, hv⟩
  rw [Real.cos_add_two_pi] at hcos
  refine ⟨a, ha, ?_⟩
  rw [UnaryOp.evalPartial_tan_eq_some_iff]
  refine ⟨hcos, ?_⟩
  have htan2 : Real.tan (a + 2 * Real.pi) = Real.tan a := by
    have h := Real.tan_add_int_mul_pi a 2
    have h2 : a + ((2 : ℤ) : ℝ) * Real.pi = a + 2 * Real.pi := by push_cast; ring
    rw [h2] at h
    exact h
  rw [← hv, htan2]

/-- Single-step unconstrained syntactic rewrite application `r.lhs.subst σ ⇝ r.rhs.subst σ`
without checking definedness (`main.tex:429-437`). -/
def SyntacticStep (R : Set RewriteRule) (e₁ e₂ : Expr) : Prop :=
  ∃ r ∈ R, ∃ σ : ℕ → Expr, e₁ = r.lhs.subst σ ∧ e₂ = r.rhs.subst σ

/-- Unconstrained syntactic equational equivalence generated by a rule set `R`
(`main.tex:429-437`). -/
def SyntacticEquiv (R : Set RewriteRule) : Expr → Expr → Prop :=
  Relation.EqvGen (SyntacticStep R)

/-- Unsoundness of unconstrained rewriting on undefined expressions (`main.tex:429-437, 449-450`):
the expression `0 * (1 / 0)` has empty domain under every `f`, yet applying `rgt-mult-inverse`
and `mul0-lft` syntactically derives `0 ≡ 1`. -/
theorem unsound_syntactic_zero_eq_one :
    (∀ f : ℝ → Option ℝ,
      (Expr.binary .mul (.const 0) (.binary .div (.const 1) (.const 0))).dom f = ∅) ∧
    SyntacticEquiv {ruleRgtMultInv, ruleMul0Lft} (.const 0) (.const 1) := by
  let bad : Expr := .binary .mul (.const 0) (.binary .div (.const 1) (.const 0))
  refine ⟨?_, ?_⟩
  · intro f
    ext x
    simp only [Expr.mem_dom_iff, Set.mem_empty_iff_false,
      Expr.evalPartial_binary, Expr.evalPartial_const, Option.bind_some,
      BinaryOp.evalPartial_div_zero, Option.bind_none, reduceCtorEq, exists_false]
  · have h0 : SyntacticStep {ruleRgtMultInv, ruleMul0Lft} bad (.const 0) :=
      ⟨ruleMul0Lft, Set.mem_insert_of_mem _ rfl,
        fun _ ↦ .binary .div (.const 1) (.const 0),
        by simp [bad, ruleMul0Lft], by simp [ruleMul0Lft]⟩
    have h1 : SyntacticStep {ruleRgtMultInv, ruleMul0Lft} bad (.const 1) :=
      ⟨ruleRgtMultInv, Set.mem_insert _ _, fun _ ↦ .const 0,
        by simp [bad, ruleRgtMultInv], by simp [ruleRgtMultInv]⟩
    exact Relation.EqvGen.trans _ bad _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h0))
      (Relation.EqvGen.rel _ _ h1)

end Papers.arxiv_2206_07086
