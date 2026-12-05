module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Kopteva, Martin Stynes, "A
   Posteriori Error Analysis for Variable-Coefficient Multiterm Time-Fractional Subdiffusion
   Equations", arXiv:2202.13357, https://arxiv.org/abs/2202.13357, DOI:
   https://doi.org/10.1007/s10915-022-01936-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MarchaudCaputo
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Multiterm Time-Fractional Subdiffusion A Posteriori Analysis

Formalizes the shared definitions, operators, residuals, and temporal regularity conditions from
Section 1.1 and Section 2.1 of Kopteva and Stynes (`arXiv:2202.13357`, DOI
`10.1007/s10915-022-01936-2`):

1. **Temporal derivative operator** `timeFracDeriv` unifying the Marchaud Caputo derivative
   `MeasureTheory.marchaudCaputoZeroDeriv` ($\alpha < 1$) and the left derivative
   `derivWithin · (Set.Iic t) t` ($\alpha = 1$), together with the multiterm operator
   `multitermCaputoDeriv` ($D_t^{\bar\alpha} := \sum_{i=1}^\ell q_i(t) D_t^{\alpha_i}$).
2. **Temporal regularity classes** `TimeBoundedLipOn`, `TimeLimZeroLipOn`, and `TimeContLipOn`
   matching $L_\infty(0, T; E) \cap W^{1, \infty}(\varepsilon, T; E)$, initial-discontinuity
   regularity, and $C[0, T] \cap W^{1, \infty}(\varepsilon, t; E)$, each equipped with an
   explicit left-continuous weak-derivative guard when $\alpha_1 = 1$ (avoiding totalized
   `derivWithin` artifacts) and proving `HasDerivWithinAt y (y' t) (Set.Iic t) t`.
3. **PDE residual & second-order elliptic operator**: `pdeResidual` and `ellipticOp` (with the
   repaired elliptic sign $-\sum_{k=1}^d a_k \partial_{x_k}^2 + \sum_{k=1}^d b_k \partial_{x_k}
   + c$).

## Main declarations

- `Papers.«arxiv-2202.13357».posPart`
- `Papers.«arxiv-2202.13357».timeFracDeriv`, `Papers.«arxiv-2202.13357».multitermCaputoDeriv`
- `Papers.«arxiv-2202.13357».TimeBoundedLipOn`,
  `Papers.«arxiv-2202.13357».TimeLimZeroLipOn`,
  `Papers.«arxiv-2202.13357».TimeContLipOn`
- `Papers.«arxiv-2202.13357».pdeResidual`, `Papers.«arxiv-2202.13357».ellipticOp`

## Source correspondence

* `MultitermL1_apostR3.tex` (`arXiv:2202.13357v2`, Section 1.1 and Section 2.1): Eq. (1.4)
  (`timeFracDeriv`), Eq. (1.6) (`multitermCaputoDeriv`), Eq. (2.1)
  (`MeasureTheory.marchaudCaputoZeroDeriv`), Eq. (2.2) (`TimeContLipOn`), Remark 2.2
  (`TimeLimZeroLipOn`), Lemma 3.1 (`TimeBoundedLipOn`), residual (`pdeResidual`), and Section 4
  (`ellipticOp`).
* In Section 4 (`MultitermL1_apostR3.tex:581`), the elliptic operator is written with
  `+\sum a_k \partial_{x_k}^2`; `ellipticOp` uses the subdiffusion sign `-\sum a_k \partial_{x_k}^2`
  consistent with coercivity and the comparison principle.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2202_13357

/-! ### Positive Part and Temporal Caputo / Multiterm Operators -/

/-- Positive part `v⁺(t) = max 0 (v t)` of a real-valued function. -/
@[expose] def posPart (v : ℝ → ℝ) (t : ℝ) : ℝ := max 0 (v t)

/-- Definitional unfolding of `posPart`. -/
lemma posPart_def (v : ℝ → ℝ) : posPart v = fun t ↦ max 0 (v t) := rfl

@[simp, grind =] theorem posPart_apply (v : ℝ → ℝ) (t : ℝ) :
    posPart v t = max 0 (v t) := rfl

/-- Pointwise nonnegativity of `posPart`. -/
theorem posPart_nonneg (v : ℝ → ℝ) (t : ℝ) : 0 ≤ posPart v t := le_max_left _ _

/-- Pointwise dominance `v t ≤ posPart v t`. -/
theorem le_posPart (v : ℝ → ℝ) (t : ℝ) : v t ≤ posPart v t := le_max_right _ _

section FracDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unified temporal fractional/first-order derivative $D_t^\alpha y(t)$: for $\alpha = 1$,
the left-hand derivative `derivWithin y (Set.Iic t) t`; for $\alpha \ne 1$, the Marchaud
Caputo derivative `MeasureTheory.marchaudCaputoZeroDeriv α y t`. -/
@[expose] noncomputable def timeFracDeriv (α : ℝ) (y : ℝ → E) (t : ℝ) : E :=
  if α = 1 then derivWithin y (Set.Iic t) t else MeasureTheory.marchaudCaputoZeroDeriv α y t

/-- Definitional unfolding of `timeFracDeriv`. -/
lemma timeFracDeriv_def (α : ℝ) (y : ℝ → E) (t : ℝ) :
    timeFracDeriv α y t =
      if α = 1 then derivWithin y (Set.Iic t) t else MeasureTheory.marchaudCaputoZeroDeriv α y t :=
  rfl

@[simp, grind =] theorem timeFracDeriv_one (y : ℝ → E) (t : ℝ) :
    timeFracDeriv 1 y t = derivWithin y (Set.Iic t) t := by
  simp [timeFracDeriv_def]

@[simp, grind =] theorem timeFracDeriv_of_ne_one {α : ℝ} (hα : α ≠ 1) (y : ℝ → E) (t : ℝ) :
    timeFracDeriv α y t = MeasureTheory.marchaudCaputoZeroDeriv α y t := by
  simp [timeFracDeriv_def, hα]

@[simp, grind =] theorem timeFracDeriv_zero (α : ℝ) (t : ℝ) :
    timeFracDeriv α (0 : ℝ → E) t = 0 := by
  by_cases hα : α = 1
  · subst hα; simp
  · simp [hα]

/-- `timeFracDeriv` vanishes identically on constant functions. -/
@[simp] theorem timeFracDeriv_const (α : ℝ) (c : E) (t : ℝ) :
    timeFracDeriv α (fun _ ↦ c) t = 0 := by
  by_cases hα : α = 1
  · subst hα; simp
  · simp [hα]

/-- `timeFracDeriv` commutes with pointwise negation. -/
theorem timeFracDeriv_neg (α : ℝ) (y : ℝ → E) (t : ℝ) :
    timeFracDeriv α (-y) t = -timeFracDeriv α y t := by
  by_cases hα : α = 1
  · subst hα
    simp only [timeFracDeriv_one]
    by_cases hd : DifferentiableWithinAt ℝ y (Set.Iic t) t
    · rw [(hd.hasDerivWithinAt.neg).derivWithin (uniqueDiffWithinAt_Iic t),
        hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t)]
    · have hnd : ¬DifferentiableWithinAt ℝ (-y) (Set.Iic t) t := fun h ↦
        hd (by simpa using h.neg)
      rw [derivWithin_zero_of_not_differentiableWithinAt hnd,
        derivWithin_zero_of_not_differentiableWithinAt hd, neg_zero]
  · simp [hα]

/-- `timeFracDeriv` commutes with scalar multiplication. -/
theorem timeFracDeriv_smul (α c : ℝ) (y : ℝ → E) (t : ℝ) :
    timeFracDeriv α (c • y) t = c • timeFracDeriv α y t := by
  by_cases hα : α = 1
  · subst hα
    simp only [timeFracDeriv_one]
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · by_cases hd : DifferentiableWithinAt ℝ y (Set.Iic t) t
      · exact derivWithin_const_smul c hd
      · have hnd : ¬DifferentiableWithinAt ℝ (c • y) (Set.Iic t) t := fun h ↦
          hd (by simpa [hc] using h.const_smul c⁻¹)
        rw [derivWithin_zero_of_not_differentiableWithinAt hnd,
          derivWithin_zero_of_not_differentiableWithinAt hd, smul_zero]
  · simp [hα]

/-- Additivity of `timeFracDeriv` when the left derivative exists at `t` (for $\alpha = 1$) or
`MarchaudCaputoZeroIntegrable α · t` holds (for $\alpha \ne 1$). -/
theorem timeFracDeriv_add {α t : ℝ} {y₁ y₂ : ℝ → E}
    (h1 : α = 1 → DifferentiableWithinAt ℝ y₁ (Set.Iic t) t)
    (h2 : α = 1 → DifferentiableWithinAt ℝ y₂ (Set.Iic t) t)
    (hi1 : α ≠ 1 → MarchaudCaputoZeroIntegrable α y₁ t)
    (hi2 : α ≠ 1 → MarchaudCaputoZeroIntegrable α y₂ t) :
    timeFracDeriv α (y₁ + y₂) t = timeFracDeriv α y₁ t + timeFracDeriv α y₂ t := by
  by_cases hα : α = 1
  · subst hα
    simpa [timeFracDeriv_one] using derivWithin_add (h1 rfl) (h2 rfl)
  · simp only [timeFracDeriv_of_ne_one hα]
    exact marchaudCaputoZeroDeriv_add (hi1 hα) (hi2 hα)

/-- Subtractivity of `timeFracDeriv` when the left derivative exists at `t` (for $\alpha = 1$) or
`MarchaudCaputoZeroIntegrable α · t` holds (for $\alpha \ne 1$). -/
theorem timeFracDeriv_sub {α t : ℝ} {y₁ y₂ : ℝ → E}
    (h1 : α = 1 → DifferentiableWithinAt ℝ y₁ (Set.Iic t) t)
    (h2 : α = 1 → DifferentiableWithinAt ℝ y₂ (Set.Iic t) t)
    (hi1 : α ≠ 1 → MarchaudCaputoZeroIntegrable α y₁ t)
    (hi2 : α ≠ 1 → MarchaudCaputoZeroIntegrable α y₂ t) :
    timeFracDeriv α (y₁ - y₂) t = timeFracDeriv α y₁ t - timeFracDeriv α y₂ t := by
  by_cases hα : α = 1
  · subst hα
    simpa [timeFracDeriv_one] using derivWithin_sub (h1 rfl) (h2 rfl)
  · simp only [timeFracDeriv_of_ne_one hα]
    exact marchaudCaputoZeroDeriv_sub (hi1 hα) (hi2 hα)

/-- Congruence of `timeFracDeriv α y t` under agreement at `0` and on `(0, t]` (for `0 < t`). -/
theorem timeFracDeriv_congr {α t : ℝ} (ht : 0 < t) {y y' : ℝ → E}
    (h0 : y 0 = y' 0) (ht_eq : y t = y' t) (h : EqOn y y' (Set.Ioo 0 t)) :
    timeFracDeriv α y t = timeFracDeriv α y' t := by
  by_cases hα : α = 1
  · subst hα
    simp only [timeFracDeriv_one]
    have heq : y =ᶠ[𝓝[Set.Iic t] t] y' := by
      filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht))
        self_mem_nhdsWithin] with s ⟨hs0, hst⟩
      rcases hst.eq_or_lt with rfl | hlt
      · exact ht_eq
      · exact h ⟨hs0, hlt⟩
    exact heq.derivWithin_eq ht_eq
  · simp only [timeFracDeriv_of_ne_one hα]
    exact marchaudCaputoZeroDeriv_congr h0 ht_eq h

/-- Exact evaluation of `timeFracDeriv` on `indicator (Ioi 0) (fun _ ↦ c)` for `0 < α ≤ 1`
and `t > 0`. -/
theorem timeFracDeriv_indicator_Ioi_const {α t : ℝ} (hα : α ≤ 1) (ht : 0 < t) (c : E) :
    timeFracDeriv α (Set.indicator (Set.Ioi 0) (fun _ ↦ c)) t =
      if α = 1 then 0 else (t ^ (-α) / Real.Gamma (1 - α)) • c := by
  split_ifs with h1
  · subst h1
    rw [timeFracDeriv_one]
    have hconst : (Set.indicator (Set.Ioi 0) (fun _ ↦ c)) =ᶠ[𝓝[Set.Iic t] t] fun _ ↦ c := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with s hs
      exact indicator_of_mem hs _
    exact (hasDerivWithinAt_const t (Set.Iic t) c).congr_of_eventuallyEq hconst
      (indicator_of_mem ht _) |>.derivWithin (uniqueDiffWithinAt_Iic t)
  · rw [timeFracDeriv_of_ne_one h1]
    exact marchaudCaputoZeroDeriv_indicator_Ioi_const (lt_of_le_of_ne hα h1) ht c

/-- Power rule for `timeFracDeriv`: for `0 < α ≤ 1`, `α < β`, and `t > 0`,
`timeFracDeriv α (fun s ↦ (max s 0) ^ β) t = Gamma (β + 1) / Gamma (β + 1 - α) * t ^ (β - α)`. -/
theorem timeFracDeriv_max_rpow {α β t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hαβ : α < β)
    (ht : 0 < t) :
    timeFracDeriv α (fun s : ℝ ↦ (max s 0) ^ β) t =
      Real.Gamma (β + 1) / Real.Gamma (β + 1 - α) * t ^ (β - α) := by
  by_cases h1 : α = 1
  · subst h1
    rw [timeFracDeriv_one]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ β) (β * t ^ (β - 1)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_deriv (by ring)
    have heq : (fun s : ℝ ↦ (max s 0) ^ β) =ᶠ[𝓝 t] fun s ↦ s ^ β := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [max_eq_left (mem_Ioi.mp hs).le]
    rw [((hd.congr_of_eventuallyEq heq).hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Iic t)]
    have hG : Real.Gamma (β + 1 - 1) ≠ 0 := by
      simpa using (Real.Gamma_pos_of_pos (by linarith : 0 < β)).ne'
    have hGb : Real.Gamma (β + 1) = β * Real.Gamma β := Real.Gamma_add_one (by linarith)
    rw [show β + 1 - 1 = β by ring, hGb]
    field_simp [hG]
  · rw [timeFracDeriv_of_ne_one h1]
    exact marchaudCaputoZeroDeriv_max_rpow hα0 (lt_of_le_of_ne hα1 h1) hαβ ht

/-- Multiterm Caputo temporal differential operator
`D_t^{\bar\alpha} y(t) := \sum_{i=1}^\ell q_i(t) D_t^{\alpha_i} y(t)`. -/
@[expose] noncomputable def multitermCaputoDeriv {m : ℕ} (α : Fin m → ℝ) (q : Fin m → ℝ → ℝ)
    (y : ℝ → E) (t : ℝ) : E :=
  ∑ i : Fin m, q i t • timeFracDeriv (α i) y t

/-- Definitional unfolding of `multitermCaputoDeriv`. -/
lemma multitermCaputoDeriv_def {m : ℕ} (α : Fin m → ℝ) (q : Fin m → ℝ → ℝ) (y : ℝ → E) :
    multitermCaputoDeriv α q y = fun t ↦ ∑ i : Fin m, q i t • timeFracDeriv (α i) y t := rfl

@[simp, grind =] theorem multitermCaputoDeriv_apply {m : ℕ} (α : Fin m → ℝ) (q : Fin m → ℝ → ℝ)
    (y : ℝ → E) (t : ℝ) :
    multitermCaputoDeriv α q y t = ∑ i : Fin m, q i t • timeFracDeriv (α i) y t := rfl

/-- `multitermCaputoDeriv` vanishes on the zero function. -/
theorem multitermCaputoDeriv_zero {m : ℕ} (α : Fin m → ℝ) (q : Fin m → ℝ → ℝ) (t : ℝ) :
    multitermCaputoDeriv α q (0 : ℝ → E) t = 0 := by
  simp [multitermCaputoDeriv_apply]

/-- `multitermCaputoDeriv` vanishes identically on constant functions. -/
theorem multitermCaputoDeriv_const {m : ℕ} (α : Fin m → ℝ) (q : Fin m → ℝ → ℝ)
    (c : E) (t : ℝ) : multitermCaputoDeriv α q (fun _ ↦ c) t = 0 := by
  simp [multitermCaputoDeriv_apply]

/-- `multitermCaputoDeriv` commutes with pointwise negation. -/
theorem multitermCaputoDeriv_neg {m : ℕ} (α : Fin m → ℝ) (q : Fin m → ℝ → ℝ)
    (y : ℝ → E) (t : ℝ) :
    multitermCaputoDeriv α q (-y) t = -multitermCaputoDeriv α q y t := by
  simp [multitermCaputoDeriv_apply, timeFracDeriv_neg, Finset.sum_neg_distrib]

/-- `multitermCaputoDeriv` commutes with scalar multiplication. -/
theorem multitermCaputoDeriv_smul {m : ℕ} (α : Fin m → ℝ) (q : Fin m → ℝ → ℝ)
    (c : ℝ) (y : ℝ → E) (t : ℝ) :
    multitermCaputoDeriv α q (c • y) t = c • multitermCaputoDeriv α q y t := by
  simp only [multitermCaputoDeriv_apply, timeFracDeriv_smul, Finset.smul_sum, smul_comm c]

/-- Additivity of `multitermCaputoDeriv`. -/
theorem multitermCaputoDeriv_add {m : ℕ} {α : Fin m → ℝ} (q : Fin m → ℝ → ℝ)
    {t : ℝ} {y₁ y₂ : ℝ → E}
    (h1 : ∀ i, α i = 1 → DifferentiableWithinAt ℝ y₁ (Set.Iic t) t)
    (h2 : ∀ i, α i = 1 → DifferentiableWithinAt ℝ y₂ (Set.Iic t) t)
    (hi1 : ∀ i, α i ≠ 1 → MarchaudCaputoZeroIntegrable (α i) y₁ t)
    (hi2 : ∀ i, α i ≠ 1 → MarchaudCaputoZeroIntegrable (α i) y₂ t) :
    multitermCaputoDeriv α q (y₁ + y₂) t =
      multitermCaputoDeriv α q y₁ t + multitermCaputoDeriv α q y₂ t := by
  simp only [multitermCaputoDeriv_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [timeFracDeriv_add (h1 i) (h2 i) (hi1 i) (hi2 i), smul_add]

/-- Subtractivity of `multitermCaputoDeriv`. -/
theorem multitermCaputoDeriv_sub {m : ℕ} {α : Fin m → ℝ} (q : Fin m → ℝ → ℝ)
    {t : ℝ} {y₁ y₂ : ℝ → E}
    (h1 : ∀ i, α i = 1 → DifferentiableWithinAt ℝ y₁ (Set.Iic t) t)
    (h2 : ∀ i, α i = 1 → DifferentiableWithinAt ℝ y₂ (Set.Iic t) t)
    (hi1 : ∀ i, α i ≠ 1 → MarchaudCaputoZeroIntegrable (α i) y₁ t)
    (hi2 : ∀ i, α i ≠ 1 → MarchaudCaputoZeroIntegrable (α i) y₂ t) :
    multitermCaputoDeriv α q (y₁ - y₂) t =
      multitermCaputoDeriv α q y₁ t - multitermCaputoDeriv α q y₂ t := by
  simp only [multitermCaputoDeriv_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [timeFracDeriv_sub (h1 i) (h2 i) (hi1 i) (hi2 i), smul_sub]

end FracDeriv

/-! ### Temporal Regularity Conditions and Left-Derivative Guard -/

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper guard for $\alpha_1 = 1$: `y` admits a weak derivative `y'` on every `(ε, t) ⊆ (0, T]`
that is left-continuous at every `t ∈ (0, T]`. -/
def HasLeftContWeakDerivOn (T : ℝ) (y y' : ℝ → E) : Prop :=
  (∀ ε t, 0 < ε → ε < t → t ≤ T →
    TauCeti.HasWeakLineDerivOn MeasureTheory.volume ⟨Set.Ioo ε t, isOpen_Ioo⟩ y y' 1) ∧
  (∀ t ∈ Set.Ioc 0 T, ContinuousWithinAt y' (Set.Iic t) t)

/-- Definitional unfolding of `HasLeftContWeakDerivOn`. -/
lemma hasLeftContWeakDerivOn_iff {T : ℝ} {y y' : ℝ → E} :
    HasLeftContWeakDerivOn T y y' ↔
      (∀ ε t, 0 < ε → ε < t → t ≤ T →
        TauCeti.HasWeakLineDerivOn MeasureTheory.volume ⟨Set.Ioo ε t, isOpen_Ioo⟩ y y' 1) ∧
      (∀ t ∈ Set.Ioc 0 T, ContinuousWithinAt y' (Set.Iic t) t) := Iff.rfl

/-- Temporal regularity $y \in L_\infty(0, T; E) \cap W^{1, \infty}(\varepsilon, T; E)$ for all
$\varepsilon \in (0, T]$, with a left-continuous weak derivative guard when $\alpha_1 = 1$. -/
def TimeBoundedLipOn (T α₁ : ℝ) (y : ℝ → E) : Prop :=
  BddAbove ((fun s ↦ ‖y s‖) '' Set.Ioc 0 T) ∧
  (∀ ε t, 0 < ε → ε < t → t ≤ T → ∃ K : ℝ≥0, LipschitzOnWith K y (Set.Icc ε t)) ∧
  (α₁ = 1 → ∃ y' : ℝ → E, HasLeftContWeakDerivOn T y y')

/-- Definitional unfolding of `TimeBoundedLipOn`. -/
lemma timeBoundedLipOn_iff {T α₁ : ℝ} {y : ℝ → E} :
    TimeBoundedLipOn T α₁ y ↔
      BddAbove ((fun s ↦ ‖y s‖) '' Set.Ioc 0 T) ∧
      (∀ ε t, 0 < ε → ε < t → t ≤ T → ∃ K : ℝ≥0, LipschitzOnWith K y (Set.Icc ε t)) ∧
      (α₁ = 1 → ∃ y' : ℝ → E, HasLeftContWeakDerivOn T y y') := Iff.rfl

/-- Weakened temporal regularity with a right limit $\lim_{t \to 0^+} y(t)$ and local Lipschitz
regularity on $[\varepsilon, t] \subseteq (0, T]$ (with left-continuous derivative guard when
$\alpha_1 = 1$). -/
def TimeLimZeroLipOn (T α₁ : ℝ) (y : ℝ → E) : Prop :=
  (∃ L : E, Filter.Tendsto y (𝓝[>] 0) (𝓝 L)) ∧
  (∀ ε t, 0 < ε → ε < t → t ≤ T → ∃ K : ℝ≥0, LipschitzOnWith K y (Set.Icc ε t)) ∧
  (α₁ = 1 → ∃ y' : ℝ → E, HasLeftContWeakDerivOn T y y')

/-- Definitional unfolding of `TimeLimZeroLipOn`. -/
lemma timeLimZeroLipOn_iff {T α₁ : ℝ} {y : ℝ → E} :
    TimeLimZeroLipOn T α₁ y ↔
      (∃ L : E, Filter.Tendsto y (𝓝[>] 0) (𝓝 L)) ∧
      (∀ ε t, 0 < ε → ε < t → t ≤ T → ∃ K : ℝ≥0, LipschitzOnWith K y (Set.Icc ε t)) ∧
      (α₁ = 1 → ∃ y' : ℝ → E, HasLeftContWeakDerivOn T y y') := Iff.rfl

/-- Paper regularity hypothesis: $y \in C([0, T]; E) \cap W^{1, \infty}(\varepsilon, t; E)$ for all
$0 < \varepsilon < t \le T$ (with left-continuous weak derivative guard when $\alpha_1 = 1$). -/
def TimeContLipOn (T α₁ : ℝ) (y : ℝ → E) : Prop :=
  ContinuousOn y (Set.Icc 0 T) ∧
  (∀ ε t, 0 < ε → ε < t → t ≤ T → ∃ K : ℝ≥0, LipschitzOnWith K y (Set.Icc ε t)) ∧
  (α₁ = 1 → ∃ y' : ℝ → E, HasLeftContWeakDerivOn T y y')

/-- Definitional unfolding of `TimeContLipOn`. -/
lemma timeContLipOn_iff {T α₁ : ℝ} {y : ℝ → E} :
    TimeContLipOn T α₁ y ↔
      ContinuousOn y (Set.Icc 0 T) ∧
      (∀ ε t, 0 < ε → ε < t → t ≤ T → ∃ K : ℝ≥0, LipschitzOnWith K y (Set.Icc ε t)) ∧
      (α₁ = 1 → ∃ y' : ℝ → E, HasLeftContWeakDerivOn T y y') := Iff.rfl

omit [NormedSpace ℝ E] in
/-- Local Lipschitz regularity on `(0, T]` implies continuity on `(0, T]`. -/
theorem continuousOn_Ioc_of_locally_lipschitz {T : ℝ} {y : ℝ → E}
    (hlip : ∀ ε t, 0 < ε → ε < t → t ≤ T → ∃ K : ℝ≥0, LipschitzOnWith K y (Set.Icc ε t)) :
    ContinuousOn y (Set.Ioc 0 T) := fun t₀ ht₀ ↦ by
  obtain ⟨_, hK⟩ := hlip (t₀ / 2) T (half_pos ht₀.1) (by linarith [ht₀.1, ht₀.2]) le_rfl
  exact (hK.continuousOn.continuousWithinAt ⟨by linarith [ht₀.1], ht₀.2⟩).mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith [ht₀.1])))
      self_mem_nhdsWithin) fun _ hs ↦ ⟨hs.1.le, hs.2.2⟩)

/-- `TimeContLipOn` implies `TimeLimZeroLipOn` when `0 < T`. -/
theorem TimeContLipOn.toTimeLimZeroLipOn {T α₁ : ℝ} {y : ℝ → E} (hT : 0 < T)
    (hy : TimeContLipOn T α₁ y) : TimeLimZeroLipOn T α₁ y := by
  rw [timeContLipOn_iff] at hy
  rw [timeLimZeroLipOn_iff]
  refine ⟨⟨y 0, (hy.1 0 ⟨le_rfl, hT.le⟩).mono_left (nhdsWithin_le_iff.mpr
    (mem_of_superset (Ioc_mem_nhdsGT hT) Ioc_subset_Icc_self))⟩, hy.2.1, hy.2.2⟩

/-- `TimeLimZeroLipOn` implies `TimeBoundedLipOn` when `0 < T`. -/
theorem TimeLimZeroLipOn.toTimeBoundedLipOn {T α₁ : ℝ} {y : ℝ → E} (hT : 0 < T)
    (hy : TimeLimZeroLipOn T α₁ y) : TimeBoundedLipOn T α₁ y := by
  rw [timeLimZeroLipOn_iff] at hy
  rcases hy with ⟨⟨L, hL⟩, hlip, hd⟩
  rw [timeBoundedLipOn_iff]
  refine ⟨?_, hlip, hd⟩
  have hcont_Ioc : ContinuousOn y (Set.Ioc 0 T) := continuousOn_Ioc_of_locally_lipschitz hlip
  let yExt : ℝ → E := Function.update y 0 L
  have hyExt_cont : ContinuousOn yExt (Set.Icc 0 T) := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [show Set.Icc 0 T = insert 0 (Set.Ioc 0 T) from (insert_left_Ioc hT.le).symm,
        continuousWithinAt_insert_self, ContinuousWithinAt, nhdsWithin_Ioc_eq_nhdsGT hT]
      dsimp only [yExt]; rw [Function.update_self]
      exact hL.congr' (eventuallyEq_of_mem (Ioc_mem_nhdsGT hT) fun z hz ↦
        (Function.update_of_ne hz.1.ne' _ _).symm)
    · have hmem : Set.Ioc 0 T ∈ 𝓝[Set.Icc 0 T] s := mem_of_superset
        (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs0)) self_mem_nhdsWithin)
        fun _ hz ↦ ⟨hz.1, hz.2.2⟩
      exact ((hcont_Ioc s ⟨hs0, hs.2⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        (eventuallyEq_of_mem hmem fun z hz ↦ Function.update_of_ne hz.1.ne' _ _)
        (Function.update_of_ne hs0.ne' _ _)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hyExt_cont
  refine ⟨M, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hval := hM s (Ioo_subset_Icc_self ⟨hs.1, lt_of_le_of_lt hs.2 (lt_add_one T)⟩ |>.imp
    (fun h ↦ h) (fun _ ↦ hs.2))
  dsimp only [yExt] at hval; rwa [Function.update_of_ne hs.1.ne'] at hval

/-- `TimeContLipOn` implies `TimeBoundedLipOn` when `0 < T`. -/
theorem TimeContLipOn.toTimeBoundedLipOn {T α₁ : ℝ} {y : ℝ → E} (hT : 0 < T)
    (hy : TimeContLipOn T α₁ y) : TimeBoundedLipOn T α₁ y :=
  (hy.toTimeLimZeroLipOn hT).toTimeBoundedLipOn hT

/-- Under `TimeBoundedLipOn`, `y` is `MarchaudCaputoZeroIntegrable α y t` for `0 < α < 1` and
`t ∈ (0, T]`. -/
theorem TimeBoundedLipOn.marchaudCaputoZeroIntegrable {T α₁ α t : ℝ} {y : ℝ → E}
    (hy : TimeBoundedLipOn T α₁ y) (hα0 : 0 < α) (hα1 : α < 1) (ht : t ∈ Set.Ioc 0 T) :
    MarchaudCaputoZeroIntegrable α y t := by
  rw [timeBoundedLipOn_iff] at hy
  rcases hy with ⟨⟨M, hM⟩, hlip, _⟩
  obtain ⟨K, hK⟩ := hlip (t / 2) t (half_pos ht.1) (half_lt_self ht.1) ht.2
  have hcont := continuousOn_Ioc_of_locally_lipschitz hlip
  have hmeas : AEStronglyMeasurable y (volume.restrict (Set.Ioo 0 (t / 2))) :=
    (hcont.mono (Ioo_subset_Ioc_self.trans
      (Ioc_subset_Ioc_right (by linarith [ht.1, ht.2])))).aestronglyMeasurable
      measurableSet_Ioo
  refine marchaudCaputoZeroIntegrable_of_bddAbove_of_lipschitzOnWith hα0 hα1 ht.1 hmeas ⟨M, ?_⟩ hK
  rintro _ ⟨s, hs, rfl⟩
  exact hM ⟨s, ⟨hs.1, hs.2.le.trans (by linarith [ht.1, ht.2])⟩, rfl⟩

/-- `TimeContLipOn` implies `MarchaudCaputoZeroIntegrable α y t` for `0 < α < 1` and
`t ∈ (0, T]`. -/
theorem TimeContLipOn.marchaudCaputoZeroIntegrable {T α₁ α t : ℝ} {y : ℝ → E} (hT : 0 < T)
    (hy : TimeContLipOn T α₁ y) (hα0 : 0 < α) (hα1 : α < 1) (ht : t ∈ Set.Ioc 0 T) :
    MarchaudCaputoZeroIntegrable α y t :=
  (hy.toTimeBoundedLipOn hT).marchaudCaputoZeroIntegrable hα0 hα1 ht

/-- `TimeLimZeroLipOn` implies `MarchaudCaputoZeroIntegrable α y t` for `0 < α < 1` and
`t ∈ (0, T]`. -/
theorem TimeLimZeroLipOn.marchaudCaputoZeroIntegrable {T α₁ α t : ℝ} {y : ℝ → E} (hT : 0 < T)
    (hy : TimeLimZeroLipOn T α₁ y) (hα0 : 0 < α) (hα1 : α < 1) (ht : t ∈ Set.Ioc 0 T) :
    MarchaudCaputoZeroIntegrable α y t :=
  (hy.toTimeBoundedLipOn hT).marchaudCaputoZeroIntegrable hα0 hα1 ht

/-- Left-hand derivative recovery from `HasLeftContWeakDerivOn` and local Lipschitz regularity:
at every `t ∈ (0, T]`, `y` has left derivative `y' t` on `Set.Iic t`, and
`derivWithin y (Set.Iic t) t = y' t`. -/
theorem hasDerivWithinAt_Iic_of_hasLeftContWeakDerivOn {T : ℝ} {y y' : ℝ → E}
    (hlip : ∀ ε t, 0 < ε → ε < t → t ≤ T → ∃ K : ℝ≥0, LipschitzOnWith K y (Set.Icc ε t))
    (hw : HasLeftContWeakDerivOn T y y') {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    HasDerivWithinAt y (y' t) (Set.Iic t) t ∧ derivWithin y (Set.Iic t) t = y' t := by
  rw [hasLeftContWeakDerivOn_iff] at hw
  rcases hw with ⟨hw_weak, hy'_cont⟩
  have hy'_t : ContinuousWithinAt y' (Set.Iic t) t := hy'_cont t ht
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousWithinAt_iff.mp hy'_t 1 zero_lt_one
  let a : ℝ := max (2 * t / 3) (t - δ₁ / 2)
  have ht2_lt_a : t / 2 < a := lt_of_lt_of_le (by linarith [ht.1]) (le_max_left _ _)
  have ha_pos : 0 < a := lt_trans (half_pos ht.1) ht2_lt_a
  have ha_lt_t : a < t := max_lt (by linarith [ht.1]) (by linarith)
  have hw_half := hw_weak (t / 2) t (half_pos ht.1) (half_lt_self ht.1) ht.2
  have := hw_half.completeSpace
  have hw_a := hw_weak a t ha_pos ha_lt_t ht.2
  have hy'_meas : AEStronglyMeasurable y' (volume.restrict (Set.Ioo a t)) := by
    let s : ℕ → ℝ := fun n ↦ t - (t - a) / ((n : ℝ) + 2)
    have hs_mem : ∀ n : ℕ, Set.Icc a (s n) ⊆ Set.Ioo (t / 2) t := fun n u hu ↦ by
      have hpos : 0 < (t - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ha_lt_t) (by positivity)
      have hle : (t - a) / ((n : ℝ) + 2) ≤ (t - a) / 2 :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr ha_lt_t.le) zero_lt_two
          (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨ht2_lt_a.trans_le hu.1, hu.2.trans_lt (by dsimp only [s]; linarith)⟩
    have hsub_int : ∀ n : ℕ, AEStronglyMeasurable y' (volume.restrict (Set.Ioo a (s n))) :=
      fun n ↦ (hw_half.locallyIntegrableOn_deriv.integrableOn_compact_subset
        (hs_mem n) isCompact_Icc).mono_set Ioo_subset_Icc_self |>.aestronglyMeasurable
    have hUnion : (⋃ n : ℕ, Set.Ioo a (s n)) = Set.Ioo a t := by
      refine Set.Subset.antisymm (iUnion_subset fun n u hu ↦ ⟨hu.1, hu.2.trans ?_⟩) ?_
      · dsimp only [s]; linarith [div_pos (sub_pos.mpr ha_lt_t) (by positivity : (0 : ℝ) < n + 2)]
      · intro u hu
        obtain ⟨n, hn⟩ := exists_nat_gt ((t - a) / (t - u))
        refine mem_iUnion.mpr ⟨n, hu.1, ?_⟩
        dsimp only [s]
        have htu : 0 < t - u := sub_pos.mpr hu.2
        have hn2 : (t - a) / (t - u) < (n : ℝ) + 2 := hn.trans (by linarith)
        have hdiv : (t - a) / ((n : ℝ) + 2) < t - u := (div_lt_comm₀ htu (by positivity)).mp hn2
        linarith
    rw [← hUnion]
    exact aestronglyMeasurable_iUnion_iff.mpr hsub_int
  have hy'_int : IntegrableOn y' (Set.Ioo a t) := by
    refine (integrableOn_const (C := ‖y' t‖ + 1) measure_Ioo_lt_top.ne).mono' hy'_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hdist : dist r t < δ₁ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2)]
      have : t - δ₁ / 2 ≤ a := le_max_right _ _
      linarith [hr.1]
    have hlt1 : ‖y' r - y' t‖ < 1 := by
      simpa [dist_eq_norm] using hball₁ hr.2.le hdist
    calc ‖y' r‖ = ‖(y' r - y' t) + y' t‖ := by rw [sub_add_cancel]
      _ ≤ ‖y' r - y' t‖ + ‖y' t‖ := norm_add_le _ _
      _ ≤ ‖y' t‖ + 1 := by linarith
  obtain ⟨_, hK⟩ := hlip a t ha_pos ha_lt_t ht.2
  have hint_eq : ∀ r ∈ Set.Icc a t, ∫ u in r..t, y' u = y t - y r := fun r hr ↦
    hw_a.integral_eq_sub hy'_int hK.continuousOn EventuallyEq.rfl hr (right_mem_Icc.mpr ha_lt_t.le)
  have hd : HasDerivWithinAt y (y' t) (Set.Iic t) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hy'_t (ε / 2) (half_pos hε)
    refine ⟨min δ (t - a), lt_min hδ (sub_pos.mpr ha_lt_t), fun r hr hr_dist ↦ ?_⟩
    have hr_lt : r < t := lt_of_le_of_ne hr.1 hr.2
    have hr_mem : r ∈ Set.Ioo a t := by
      have hrt : t - r < t - a := by
        have h1 : |r - t| < min δ (t - a) := by simpa [Real.dist_eq] using hr_dist
        have h2 := lt_of_lt_of_le h1 (min_le_right _ _)
        rwa [abs_of_neg (sub_neg.mpr hr_lt), neg_sub] at h2
      exact ⟨by linarith, hr_lt⟩
    have h_int_u : IntervalIntegrable y' volume r t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hr_lt.le).mpr
        (hy'_int.mono_set (Ioo_subset_Ioo_left hr_mem.1.le))
    have h_eq : slope y t r - y' t = (t - r)⁻¹ • ∫ u in r..t, (y' u - y' t) := by
      have hy_sub := hint_eq r (Ioo_subset_Icc_self hr_mem)
      rw [slope_def_module, intervalIntegral.integral_sub h_int_u intervalIntegrable_const,
        hy_sub, intervalIntegral.integral_const,
        smul_sub (t - r)⁻¹ (y t - y r) ((t - r) • y' t),
        smul_smul, inv_mul_cancel₀ (sub_pos.mpr hr_lt).ne', one_smul,
        show r - t = -(t - r) by ring, inv_neg, neg_smul, ← smul_neg, neg_sub]
    have h_norm_int : ‖∫ u in r..t, (y' u - y' t)‖ ≤ (t - r) * (ε / 2) := by
      calc ‖∫ u in r..t, (y' u - y' t)‖
          ≤ ∫ u in r..t, ‖y' u - y' t‖ := intervalIntegral.norm_integral_le_integral_norm hr_lt.le
        _ ≤ ∫ _ in r..t, (ε / 2) := by
            refine intervalIntegral.integral_mono_on hr_lt.le
              (h_int_u.sub intervalIntegrable_const).norm intervalIntegrable_const fun u hu ↦ ?_
            have hu_dist : dist u t < δ := by
              have h1 : |r - t| < min δ (t - a) := by simpa [Real.dist_eq] using hr_dist
              have h2 : t - r < δ := by
                have := lt_of_lt_of_le h1 (min_le_left _ _)
                rwa [abs_of_neg (sub_neg.mpr hr_lt), neg_sub] at this
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2), neg_sub]
              linarith [hu.1]
            exact (by simpa [dist_eq_norm] using hball hu.2 hu_dist : ‖y' u - y' t‖ < ε / 2).le
        _ = (t - r) * (ε / 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [dist_eq_norm, h_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hr_lt).le)]
    calc (t - r)⁻¹ * ‖∫ u in r..t, (y' u - y' t)‖
        ≤ (t - r)⁻¹ * ((t - r) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left h_norm_int (inv_nonneg.mpr (sub_pos.mpr hr_lt).le)
      _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hr_lt).ne', one_mul]
      _ < ε := half_lt_self hε
  exact ⟨hd, hd.derivWithin (uniqueDiffWithinAt_Iic t)⟩

/-- From `TimeBoundedLipOn T 1 y`, recover a single derivative witness `y'` that is the true
left derivative of `y` at every `t ∈ (0, T]`, left-continuous on `(0, T]`, and weak derivative
on every `(ε, t) ⊆ (0, T]`. -/
theorem TimeBoundedLipOn.exists_hasDerivWithinAt_Iic {T : ℝ} {y : ℝ → E}
    (hy : TimeBoundedLipOn T 1 y) :
    ∃ y' : ℝ → E, HasLeftContWeakDerivOn T y y' ∧
      ∀ t ∈ Set.Ioc 0 T,
        HasDerivWithinAt y (y' t) (Set.Iic t) t ∧ derivWithin y (Set.Iic t) t = y' t := by
  rw [timeBoundedLipOn_iff] at hy
  obtain ⟨_, hlip, hd⟩ := hy
  obtain ⟨y', hy'⟩ := hd rfl
  exact ⟨y', hy', fun t ht ↦ hasDerivWithinAt_Iic_of_hasLeftContWeakDerivOn hlip hy' ht⟩

/-- Constant functions satisfy `TimeContLipOn`. -/
theorem timeContLipOn_const (T α₁ : ℝ) (c : E) [CompleteSpace E] :
    TimeContLipOn T α₁ (fun _ ↦ c) := by
  rw [timeContLipOn_iff]
  refine ⟨continuousOn_const, fun _ _ _ _ _ ↦ ⟨0, fun _ _ _ _ ↦ by simp⟩, fun _ ↦ ?_⟩
  refine ⟨0, ?_⟩
  rw [hasLeftContWeakDerivOn_iff]
  exact ⟨fun ε t _ _ _ ↦ TauCeti.hasWeakLineDerivOn_const c, fun _ _ ↦ continuousWithinAt_const⟩

/-- Closure of `TimeBoundedLipOn` under pointwise negation. -/
theorem TimeBoundedLipOn.neg {T α₁ : ℝ} {y : ℝ → E} (hy : TimeBoundedLipOn T α₁ y) :
    TimeBoundedLipOn T α₁ (-y) := by
  rw [timeBoundedLipOn_iff] at hy ⊢
  rcases hy with ⟨hbdd, hlip, hd⟩
  refine ⟨by simpa only [Pi.neg_apply, norm_neg] using hbdd, fun ε t hε hεt htT ↦ ?_,
    fun h1 ↦ ?_⟩
  · obtain ⟨K, hK⟩ := hlip ε t hε hεt htT
    exact ⟨K, fun s hs r hr ↦ by simpa using hK hs hr⟩
  · obtain ⟨y', hw⟩ := hd h1
    rw [hasLeftContWeakDerivOn_iff] at hw
    exact ⟨-y', (hw.1 · · · · · |>.neg), fun t ht ↦ (hw.2 t ht).neg⟩

/-- Closure of `TimeBoundedLipOn` under real scalar multiplication. -/
theorem TimeBoundedLipOn.smul {T α₁ : ℝ} (c : ℝ) {y : ℝ → E} (hy : TimeBoundedLipOn T α₁ y) :
    TimeBoundedLipOn T α₁ (c • y) := by
  rw [timeBoundedLipOn_iff] at hy ⊢
  rcases hy with ⟨⟨M, hM⟩, hlip, hd⟩
  refine ⟨⟨|c| * max M 0, ?_⟩, fun ε t hε hεt htT ↦ ?_, fun h1 ↦ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hM ⟨s, hs, rfl⟩).trans (le_max_left _ _)) (abs_nonneg _)
  · obtain ⟨K, hK⟩ := hlip ε t hε hεt htT
    refine ⟨‖c‖₊ * K, fun s hs r hr ↦ ?_⟩
    dsimp only [Pi.smul_apply]
    calc edist (c • y s) (c • y r)
        = (‖c‖₊ : ENNReal) * edist (y s) (y r) := by
          rw [edist_smul₀, ENNReal.smul_def, smul_eq_mul]
      _ ≤ (‖c‖₊ : ENNReal) * (K * edist s r) :=
          mul_le_mul_of_nonneg_left (hK hs hr) bot_le
      _ = ↑(‖c‖₊ * K) * edist s r := by rw [ENNReal.coe_mul, mul_assoc]
  · obtain ⟨y', hw⟩ := hd h1
    rw [hasLeftContWeakDerivOn_iff] at hw
    exact ⟨c • y', (hw.1 · · · · · |>.const_smul c), fun t ht ↦ (hw.2 t ht).const_smul c⟩

/-- Under `TimeContLipOn` with `ContDiffOn ℝ 1` on `(0, T]`, build `TimeContLipOn` directly. -/
theorem timeContLipOn_of_continuousOn_of_contDiffOn {T α₁ : ℝ} {y : ℝ → E} [CompleteSpace E]
    (hcont : ContinuousOn y (Set.Icc 0 T)) (hcd : ContDiffOn ℝ 1 y (Set.Ioc 0 T)) :
    TimeContLipOn T α₁ y := by
  rw [timeContLipOn_iff]
  have hlip : ∀ ε t, 0 < ε → ε < t → t ≤ T → ∃ K : ℝ≥0, LipschitzOnWith K y (Set.Icc ε t) := by
    intro ε t hε _ htT
    have hsub : Set.Icc ε t ⊆ Set.Ioc 0 T := fun _ hx ↦ ⟨hε.trans_le hx.1, hx.2.trans htT⟩
    exact (hcd.mono hsub).exists_lipschitzOnWith one_ne_zero (convex_Icc ε t) isCompact_Icc
  refine ⟨hcont, hlip, fun _ ↦ ⟨derivWithin y (Set.Ioc 0 T), ?_⟩⟩
  rw [hasLeftContWeakDerivOn_iff]
  have hcd_Ioc : ContinuousOn (derivWithin y (Set.Ioc 0 T)) (Set.Ioc 0 T) :=
    hcd.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 T) le_rfl
  refine ⟨fun ε t hε _ htT ↦ ?_, fun t ht ↦ ?_⟩
  · have hsub : Set.Ioo ε t ⊆ Set.Ioc 0 T := fun s hs ↦ ⟨hε.trans hs.1, hs.2.le.trans htT⟩
    have hcd_sub : ContDiffOn ℝ 1 y (Set.Ioo ε t) := hcd.mono hsub
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((hcont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hε.le htT))).locallyIntegrableOn
        measurableSet_Ioo)
      ((hcd_Ioc.mono hsub).locallyIntegrableOn measurableSet_Ioo)
      fun s hs ↦ ?_
    have hd_at : HasDerivAt y (deriv y s) s :=
      (hcd_sub.differentiableOn one_ne_zero s hs |>.differentiableAt
        (isOpen_Ioo.mem_nhds hs)).hasDerivAt
    have hd_eq : derivWithin y (Set.Ioc 0 T) s = deriv y s :=
      derivWithin_of_mem_nhds (Ioc_mem_nhds (hε.trans hs.1) (hs.2.trans_le htT))
    rw [hd_eq]
    simpa using (hasDerivAt_iff_hasFDerivAt.mp hd_at).hasLineDerivAt 1
  · exact (hcd_Ioc t ht).mono_of_mem_nhdsWithin (mem_of_superset (inter_mem
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (half_lt_self ht.1))) self_mem_nhdsWithin)
      fun _ hs ↦ ⟨(half_pos ht.1).trans hs.1, hs.2.trans ht.2⟩)

end Regularity

/-! ### PDE Residual and Second-Order Elliptic Operator -/

section ResidualAndElliptic

/-- Semi-discrete / continuous PDE residual
`R_h(t) := D_t^{\bar\alpha} u_h(t) + L u_h(t) - f(t)`. -/
noncomputable def pdeResidual {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : Fin m → ℝ) (q : Fin m → ℝ → ℝ) (u_h Lu_h f : ℝ → E) (t : ℝ) : E :=
  multitermCaputoDeriv α q u_h t + Lu_h t - f t

/-- Definitional unfolding of `pdeResidual`. -/
lemma pdeResidual_def {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : Fin m → ℝ) (q : Fin m → ℝ → ℝ) (u_h Lu_h f : ℝ → E) :
    pdeResidual α q u_h Lu_h f = fun t ↦ multitermCaputoDeriv α q u_h t + Lu_h t - f t := by
  unfold pdeResidual; rfl

@[simp, grind =] theorem pdeResidual_apply {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α : Fin m → ℝ) (q : Fin m → ℝ → ℝ) (u_h Lu_h f : ℝ → E) (t : ℝ) :
    pdeResidual α q u_h Lu_h f t = multitermCaputoDeriv α q u_h t + Lu_h t - f t := by
  unfold pdeResidual; rfl

/-- Second-order linear elliptic differential operator on `EuclideanSpace ℝ (Fin d)`:
`L u(x) = -\sum_{k=1}^d a_k(x) \partial_{x_k}^2 u(x) + \sum_{k=1}^d b_k(x) \partial_{x_k} u(x)
+ c(x) u(x)`. -/
noncomputable def ellipticOp {d : ℕ} (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -∑ k : Fin d, a k x *
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) +
    ∑ k : Fin d, b k x * fderiv ℝ u x (EuclideanSpace.single k 1) +
    c x * u x

/-- Definitional unfolding of `ellipticOp`. -/
lemma ellipticOp_def {d : ℕ} (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    ellipticOp a b c u = fun x ↦
      -∑ k : Fin d, a k x *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) +
        ∑ k : Fin d, b k x * fderiv ℝ u x (EuclideanSpace.single k 1) +
        c x * u x := by
  unfold ellipticOp; rfl

@[simp, grind =] theorem ellipticOp_apply {d : ℕ} (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticOp a b c u x =
      -∑ k : Fin d, a k x *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) +
        ∑ k : Fin d, b k x * fderiv ℝ u x (EuclideanSpace.single k 1) +
        c x * u x := by
  unfold ellipticOp; rfl

/-- Action of `ellipticOp` on a spatially constant function. -/
theorem ellipticOp_const {d : ℕ} (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticOp a b c (fun _ ↦ r) x = c x * r := by
  simp [ellipticOp_apply]

/-- Negation of `ellipticOp`. -/
theorem ellipticOp_neg {d : ℕ} (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    ellipticOp a b c (-u) x = -ellipticOp a b c u x := by
  have hf1 : fderiv ℝ (-u) = -(fderiv ℝ u) := by
    ext y v
    simp only [Pi.neg_apply, neg_apply]
    change fderiv ℝ (fun z ↦ -u z) y v = -(fderiv ℝ u y v)
    rw [fderiv_fun_neg]; rfl
  simp only [ellipticOp_apply, Pi.neg_apply, hf1, fderiv_neg, neg_apply,
    mul_neg, Finset.sum_neg_distrib, neg_neg]
  ring

/-- Scalar homogeneity of `ellipticOp` for a `C^2` function at `x`. -/
theorem ellipticOp_smul {d : ℕ} (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    ellipticOp a b c (r • u) x = r * ellipticOp a b c u x := by
  have hu_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    hu.eventually (by decide) |>.mono fun _ h ↦ h.differentiableAt (by decide)
  have hf1 : fderiv ℝ (r • u) =ᶠ[𝓝 x] r • fderiv ℝ u := by
    filter_upwards [hu_diff] with y hy
    ext v
    change fderiv ℝ (fun z ↦ r • u z) y v = r * fderiv ℝ u y v
    rw [fderiv_fun_const_smul hy]; rfl
  have hf2 : fderiv ℝ (fderiv ℝ (r • u)) x = r • fderiv ℝ (fderiv ℝ u) x := by
    rw [hf1.fderiv_eq, fderiv_const_smul
      ((hu.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))]
  have hf1x : fderiv ℝ (r • u) x = r • fderiv ℝ u x :=
    fderiv_const_smul (hu.differentiableAt (by decide)) r
  simp only [ellipticOp_apply, hf2, hf1x, Pi.smul_apply, smul_eq_mul, smul_apply]
  have hs1 : (∑ k : Fin d, a k x * (r * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1)
      (EuclideanSpace.single k 1))) = r * ∑ k : Fin d, a k x *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs2 : (∑ k : Fin d, b k x * (r * fderiv ℝ u x (EuclideanSpace.single k 1))) =
      r * ∑ k : Fin d, b k x * fderiv ℝ u x (EuclideanSpace.single k 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs1, hs2]; ring

/-- Additivity of `ellipticOp` for `C^2` functions at `x`. -/
theorem ellipticOp_add {d : ℕ} (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h1 : ContDiffAt ℝ 2 u₁ x) (h2 : ContDiffAt ℝ 2 u₂ x) :
    ellipticOp a b c (u₁ + u₂) x = ellipticOp a b c u₁ x + ellipticOp a b c u₂ x := by
  have hd1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u₁ y :=
    h1.eventually (by decide) |>.mono fun _ h ↦ h.differentiableAt (by decide)
  have hd2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u₂ y :=
    h2.eventually (by decide) |>.mono fun _ h ↦ h.differentiableAt (by decide)
  have hf1 : fderiv ℝ (u₁ + u₂) =ᶠ[𝓝 x] fderiv ℝ u₁ + fderiv ℝ u₂ := by
    filter_upwards [hd1, hd2] with y hy1 hy2
    exact fderiv_add hy1 hy2
  have hf2 : fderiv ℝ (fderiv ℝ (u₁ + u₂)) x =
      fderiv ℝ (fderiv ℝ u₁) x + fderiv ℝ (fderiv ℝ u₂) x := by
    rw [hf1.fderiv_eq, fderiv_add
      ((h1.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
      ((h2.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))]
  have hf1x : fderiv ℝ (u₁ + u₂) x = fderiv ℝ u₁ x + fderiv ℝ u₂ x :=
    fderiv_add (h1.differentiableAt (by decide)) (h2.differentiableAt (by decide))
  simp only [ellipticOp_apply, hf2, hf1x, Pi.add_apply, add_apply, mul_add,
    Finset.sum_add_distrib]
  ring

/-- Subtractivity of `ellipticOp` for `C^2` functions at `x`. -/
theorem ellipticOp_sub {d : ℕ} (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h1 : ContDiffAt ℝ 2 u₁ x) (h2 : ContDiffAt ℝ 2 u₂ x) :
    ellipticOp a b c (u₁ - u₂) x = ellipticOp a b c u₁ x - ellipticOp a b c u₂ x := by
  have h2neg : ContDiffAt ℝ 2 (-u₂) x := h2.neg
  rw [sub_eq_add_neg, ellipticOp_add a b c h1 h2neg, ellipticOp_neg, sub_eq_add_neg]

end ResidualAndElliptic

end Papers.arxiv_2202_13357
