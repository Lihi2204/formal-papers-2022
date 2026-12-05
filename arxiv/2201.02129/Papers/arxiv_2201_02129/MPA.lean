module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kusuma Priya P., Pavan Reddy M., Abhinav
   Kumar, "Spectral and Energy Efficient User Pairing for RIS-assisted Uplink NOMA Systems with
   Imperfect Phase Compensation", arXiv:2201.02129 (v1), https://arxiv.org/abs/2201.02129.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Sinc
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2201_02129.SystemModel

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Maximum Sum-Rate Power Allocation (MPA) and User Pairing

Formalization of Section 3.1 of `arXiv:2201.02129v1`:

1. Feasible uplink NOMA power allocation predicate `IsFeasiblePowerAlloc` with box constraints
   `0 ≤ α₁ ≤ 1`, `0 ≤ α₂ ≤ 1` and minimum rate constraints `R₁^NOMA ≥ R̄₁`, `R₂^NOMA ≥ R̄₂`.
2. Linearized parameters `mpaEta` (`η`), `mpaKappa` (`κ`), weak-user power lower bound
   `alpha2LB` (`α₂^lb`), and strong-user-rate upper bound `alpha2UB` (`α₂^ub`), together with the
   exact reformulation `isFeasiblePowerAlloc_iff_bounds` of the feasible set.
3. User-pairing feasibility threshold `mpaThresholdRHS` (`2^{R̄₂}(2^{R̄₁} - 1) / γ₁^CSI`) and
   maximum tolerable phase-error bound `mpaDeltaUB` (`δ_ub^MPA ∈ [0, π]`) constructed via the
   intermediate value theorem (`Real.sinc (mpaDeltaUB ...) ^ 2 = mpaThresholdRHS ...`), with the
   equivalence `δ ≤ mpaDeltaUB ... ↔ alpha2LB ≤ alpha2UB`.
4. MPA optimal power allocation `alpha1MPA = 1`, `alpha2MPA = min α₂^ub 1`, and **Lemma 1**
   (`lemma1_mpa_optimal`) establishing feasibility, global optimality (`IsMaxOn`), and strict
   uniqueness of `(alpha1MPA, alpha2MPA)` over all feasible power allocations.
5. Specialization to OMA rate targets `R̄ᵢ = Rᵢ^OMA` (`lemma1_mpa_optimal_oma`) proving that
   `α₂^lb < 1` and `0 < mpaThresholdRHS < 1` hold unconditionally for `0 < γ₂ < γ₁`, and a
   concrete numerical witness (`mpa_eight_five_zero_witness`) at `[8, 5]` dB and `δ = 0`.

## Main declarations

* `IsFeasiblePowerAlloc`, `isFeasiblePowerAlloc_def`, `isFeasiblePowerAlloc_iff`,
  `isFeasiblePowerAlloc_iff_bounds`: feasible power allocation set and linearized characterization.
* `mpaEta`, `mpaKappa`, `alpha2LB`, `alpha2UB`, `alpha2UB_eq_one_sub_eta_div_kappa`,
  `rateNOMA1_ge_iff_linear`, `rateNOMA2_ge_iff_alpha2LB`: linearized parameters and rate bounds.
* `mpaThresholdRHS`, `alpha2LB_le_alpha2UB_iff`, `mpaDeltaUB`, `mpaDeltaUB_mem_Icc`,
  `sinc_sq_mpaDeltaUB`, `delta_le_mpaDeltaUB_iff`: user-pairing criterion and phase-error bound.
* `alpha1MPA`, `alpha2MPA`, `isFeasiblePowerAlloc_mpa`, `lemma1_mpa_optimal`,
  `isMaxOn_asrNOMA_mpa`: MPA closed-form power allocation and global optimality (Lemma 1).
* `alpha2LB_lt_one_of_rateOMA`, `mpaThresholdRHS_pos_of_rateOMA`,
  `mpaThresholdRHS_lt_one_of_rateOMA`, `lemma1_mpa_optimal_oma`,
  `mpa_eight_five_zero_witness`: OMA rate-target specialization and `[8, 5]` dB witness.

## Source correspondence

* `main.tex`:
  - Eq. `\eqref{eqn:r1constraint}`–`\eqref{eqn:1constr}`: `IsFeasiblePowerAlloc`,
    `isFeasiblePowerAlloc_def`, `isFeasiblePowerAlloc_iff`.
  - Eq. `\eqref{eqn:alpha2lb}`, `\eqref{eqn:alpha2ub}`: `alpha2LB`, `alpha2UB`,
    `rateNOMA2_ge_iff_alpha2LB`, `rateNOMA1_ge_iff_linear`.
  - Eq. `\eqref{eqn:delubmpa}`: `mpaThresholdRHS`, `alpha2LB_le_alpha2UB_iff`, `mpaDeltaUB`,
    `mpaDeltaUB_mem_Icc`, `sinc_sq_mpaDeltaUB`, `delta_le_mpaDeltaUB_iff`.
  - Eq. `\eqref{eqn:alpha1mpa}`, `\eqref{eqn:alpha2mpa}`, `\eqref{eqn:eta}`–`\eqref{eqn:Lemm1}`,
    Lemma 1: `alpha1MPA`, `alpha2MPA`, `mpaEta`, `mpaKappa`,
    `alpha2UB_eq_one_sub_eta_div_kappa`, `isFeasiblePowerAlloc_iff_bounds`,
    `isFeasiblePowerAlloc_mpa`, `lemma1_mpa_optimal`, `isMaxOn_asrNOMA_mpa`.
  - OMA target specialization (`R̄ᵢ = Rᵢ^OMA`): `alpha2LB_lt_one_of_rateOMA`,
    `mpaThresholdRHS_pos_of_rateOMA`, `mpaThresholdRHS_lt_one_of_rateOMA`,
    `lemma1_mpa_optimal_oma`, `mpa_eight_five_zero_witness`.

## Formalization Notes

None (in the KKT case analysis on line 437 of `main.tex`, the proof writes `(1, α₂^ub)` without
explicitly repeating the `min{α₂^ub, 1}` cap from `\eqref{eqn:alpha2mpa}` when `α₂^ub > 1`;
`lemma1_mpa_optimal` proves optimality for the capped formula `alpha2MPA = min α₂^ub 1` across
both `α₂^ub ≤ 1` and `1 < α₂^ub`).
-/

public section

noncomputable section

open Real Set
open scoped Topology

namespace Papers.arxiv_2201_02129

/-! ### 1. Feasible Power Allocation Set -/

/-- Feasible uplink NOMA power allocation `(α₁, α₂)` for strong/weak user CSIs `(γ₁, γ₂)`, phase
error bound `δ`, and target minimum rates `(r₁Bar, r₂Bar)`: box bounds `0 ≤ α₁ ≤ 1`, `0 ≤ α₂ ≤ 1`
and rate constraints `r₁Bar ≤ rateNOMA1 γ₁ γ₂ δ α₁ α₂`, `r₂Bar ≤ rateNOMA2 γ₂ δ α₂`. -/
def IsFeasiblePowerAlloc (γ₁ γ₂ δ r₁Bar r₂Bar α₁ α₂ : ℝ) : Prop :=
  0 ≤ α₁ ∧ α₁ ≤ 1 ∧ 0 ≤ α₂ ∧ α₂ ≤ 1 ∧
    r₁Bar ≤ rateNOMA1 γ₁ γ₂ δ α₁ α₂ ∧ r₂Bar ≤ rateNOMA2 γ₂ δ α₂

/-- Definitional equality for `IsFeasiblePowerAlloc`. -/
theorem isFeasiblePowerAlloc_def (γ₁ γ₂ δ r₁Bar r₂Bar α₁ α₂ : ℝ) :
    IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar α₁ α₂ =
      (0 ≤ α₁ ∧ α₁ ≤ 1 ∧ 0 ≤ α₂ ∧ α₂ ≤ 1 ∧
        r₁Bar ≤ rateNOMA1 γ₁ γ₂ δ α₁ α₂ ∧ r₂Bar ≤ rateNOMA2 γ₂ δ α₂) := by
  rfl

/-- Unfolding equivalence for `IsFeasiblePowerAlloc`. -/
@[simp]
theorem isFeasiblePowerAlloc_iff (γ₁ γ₂ δ r₁Bar r₂Bar α₁ α₂ : ℝ) :
    IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar α₁ α₂ ↔
      0 ≤ α₁ ∧ α₁ ≤ 1 ∧ 0 ≤ α₂ ∧ α₂ ≤ 1 ∧
        r₁Bar ≤ rateNOMA1 γ₁ γ₂ δ α₁ α₂ ∧ r₂Bar ≤ rateNOMA2 γ₂ δ α₂ :=
  Iff.rfl

/-! ### 2. Linearized Parameters and Rate-Constraint Bounds -/

/-- Linearized strong-user rate intercept `η = (2^{R̄₁} - 1) / (γ₁ sinc(δ)^2)`. -/
def mpaEta (γ₁ δ r₁Bar : ℝ) : ℝ :=
  (2 ^ r₁Bar - 1) / (γ₁ * Real.sinc δ ^ 2)

/-- Definitional equality for `mpaEta`. -/
theorem mpaEta_def (γ₁ δ r₁Bar : ℝ) :
    mpaEta γ₁ δ r₁Bar = (2 ^ r₁Bar - 1) / (γ₁ * Real.sinc δ ^ 2) := by
  rfl

/-- Linearized strong-user rate slope `κ = (2^{R̄₁} - 1) γ₂ / γ₁`. -/
def mpaKappa (γ₁ γ₂ r₁Bar : ℝ) : ℝ :=
  ((2 ^ r₁Bar - 1) * γ₂) / γ₁

/-- Definitional equality for `mpaKappa`. -/
theorem mpaKappa_def (γ₁ γ₂ r₁Bar : ℝ) :
    mpaKappa γ₁ γ₂ r₁Bar = ((2 ^ r₁Bar - 1) * γ₂) / γ₁ := by
  rfl

/-- Minimum weak-user power allocation factor `α₂^lb = (2^{R̄₂} - 1) / (γ₂ sinc(δ)^2)`. -/
def alpha2LB (γ₂ δ r₂Bar : ℝ) : ℝ :=
  (2 ^ r₂Bar - 1) / (γ₂ * Real.sinc δ ^ 2)

/-- Definitional equality for `alpha2LB`. -/
theorem alpha2LB_def (γ₂ δ r₂Bar : ℝ) :
    alpha2LB γ₂ δ r₂Bar = (2 ^ r₂Bar - 1) / (γ₂ * Real.sinc δ ^ 2) := by
  rfl

/-- Maximum weak-user power allocation factor preserving `R₁^NOMA ≥ R̄₁` at `α₁ = 1`:
`α₂^ub = (γ₁ sinc(δ)^2 + 1 - 2^{R̄₁}) / (γ₂ sinc(δ)^2 (2^{R̄₁} - 1))`. -/
def alpha2UB (γ₁ γ₂ δ r₁Bar : ℝ) : ℝ :=
  (γ₁ * Real.sinc δ ^ 2 + 1 - 2 ^ r₁Bar) / (γ₂ * Real.sinc δ ^ 2 * (2 ^ r₁Bar - 1))

/-- Definitional equality for `alpha2UB`. -/
theorem alpha2UB_def (γ₁ γ₂ δ r₁Bar : ℝ) :
    alpha2UB γ₁ γ₂ δ r₁Bar =
      (γ₁ * Real.sinc δ ^ 2 + 1 - 2 ^ r₁Bar) / (γ₂ * Real.sinc δ ^ 2 * (2 ^ r₁Bar - 1)) := by
  rfl

/-- Algebraic identity `α₂^ub = (1 - η) / κ`. -/
theorem alpha2UB_eq_one_sub_eta_div_kappa {γ₁ γ₂ δ r₁Bar : ℝ} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (hs : Real.sinc δ ^ 2 ≠ 0) (hr₁ : (2 : ℝ) ^ r₁Bar - 1 ≠ 0) :
    alpha2UB γ₁ γ₂ δ r₁Bar = (1 - mpaEta γ₁ δ r₁Bar) / mpaKappa γ₁ γ₂ r₁Bar := by
  set s := Real.sinc δ ^ 2
  rw [alpha2UB_def, mpaEta_def, mpaKappa_def]
  change (γ₁ * s + 1 - 2 ^ r₁Bar) / (γ₂ * s * (2 ^ r₁Bar - 1)) =
    (1 - (2 ^ r₁Bar - 1) / (γ₁ * s)) / (((2 ^ r₁Bar - 1) * γ₂) / γ₁)
  field_simp [hγ₁, hγ₂, hs, hr₁]
  ring

/-- Linearized characterization of the strong-user minimum rate constraint:
`R̄₁ ≤ R₁^NOMA ↔ -α₁ + α₂ κ + η ≤ 0`. -/
theorem rateNOMA1_ge_iff_linear {γ₁ γ₂ δ r₁Bar α₁ α₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 ≤ γ₂)
    (hs : 0 < Real.sinc δ ^ 2) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    r₁Bar ≤ rateNOMA1 γ₁ γ₂ δ α₁ α₂ ↔
      -α₁ + α₂ * mpaKappa γ₁ γ₂ r₁Bar + mpaEta γ₁ δ r₁Bar ≤ 0 := by
  set s := Real.sinc δ ^ 2
  have hden : 0 < 1 + α₂ * γ₂ * s := by positivity
  have harg : 0 < 1 + sinrNOMA1 γ₁ γ₂ δ α₁ α₂ := by
    rw [sinrNOMA1_def]
    positivity
  have hgs : 0 < γ₁ * s := mul_pos hγ₁ hs
  rw [rateNOMA1_def, Real.le_logb_iff_rpow_le one_lt_two harg, sinrNOMA1_def, mpaKappa_def,
    mpaEta_def]
  change (2 : ℝ) ^ r₁Bar ≤ 1 + α₁ * γ₁ * s / (1 + α₂ * γ₂ * s) ↔
    -α₁ + α₂ * (((2 : ℝ) ^ r₁Bar - 1) * γ₂ / γ₁) + (2 ^ r₁Bar - 1) / (γ₁ * s) ≤ 0
  have h1 : (2 : ℝ) ^ r₁Bar ≤ 1 + α₁ * γ₁ * s / (1 + α₂ * γ₂ * s) ↔
      (2 : ℝ) ^ r₁Bar - 1 ≤ α₁ * γ₁ * s / (1 + α₂ * γ₂ * s) := by
    constructor <;> intro h <;> linarith
  rw [h1, le_div_iff₀ hden]
  have h2 : ((2 : ℝ) ^ r₁Bar - 1) * (1 + α₂ * γ₂ * s) ≤ α₁ * γ₁ * s ↔
      ((2 : ℝ) ^ r₁Bar - 1 + α₂ * ((2 : ℝ) ^ r₁Bar - 1) * γ₂ * s) / (γ₁ * s) ≤ α₁ := by
    rw [div_le_iff₀ hgs]
    constructor <;> intro h <;> linarith
  rw [h2]
  have halg : ((2 : ℝ) ^ r₁Bar - 1 + α₂ * ((2 : ℝ) ^ r₁Bar - 1) * γ₂ * s) / (γ₁ * s) =
      α₂ * (((2 : ℝ) ^ r₁Bar - 1) * γ₂ / γ₁) + (2 ^ r₁Bar - 1) / (γ₁ * s) := by
    field_simp [hγ₁.ne', hs.ne']
    ring
  rw [halg]
  constructor <;> intro h <;> linarith

/-- Lower-bound characterization of the weak-user minimum rate constraint:
`R̄₂ ≤ R₂^NOMA ↔ α₂^lb ≤ α₂`. -/
theorem rateNOMA2_ge_iff_alpha2LB {γ₂ δ r₂Bar α₂ : ℝ} (hγ₂ : 0 < γ₂)
    (hs : 0 < Real.sinc δ ^ 2) (hα₂ : 0 ≤ α₂) :
    r₂Bar ≤ rateNOMA2 γ₂ δ α₂ ↔ alpha2LB γ₂ δ r₂Bar ≤ α₂ := by
  have harg : 0 < 1 + sinrNOMA2 γ₂ δ α₂ := by
    rw [sinrNOMA2_def]
    positivity
  have hgs : 0 < γ₂ * Real.sinc δ ^ 2 := mul_pos hγ₂ hs
  rw [rateNOMA2_def, Real.le_logb_iff_rpow_le one_lt_two harg, sinrNOMA2_def, alpha2LB_def,
    div_le_iff₀ hgs]
  constructor <;> intro h <;> linarith

/-- Under positive target rates (`0 < r₁Bar`, `0 ≤ r₂Bar`), `0 ≤ α₂` and `0 ≤ α₁` are automatic
from `alpha2LB ≤ α₂` and `α₂ * mpaKappa + mpaEta ≤ α₁`, yielding the simplified feasible set
characterization `\eqref{eqn:Lemm3}`–`\eqref{eqn:Lemm1}`. -/
theorem isFeasiblePowerAlloc_iff_bounds {γ₁ γ₂ δ r₁Bar r₂Bar α₁ α₂ : ℝ} (hγ₁ : 0 < γ₁)
    (hγ₂ : 0 < γ₂) (hs : 0 < Real.sinc δ ^ 2) (hr₁ : 0 < r₁Bar) (hr₂ : 0 ≤ r₂Bar) :
    IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar α₁ α₂ ↔
      α₁ ≤ 1 ∧ α₂ ≤ 1 ∧ alpha2LB γ₂ δ r₂Bar ≤ α₂ ∧
        α₂ * mpaKappa γ₁ γ₂ r₁Bar + mpaEta γ₁ δ r₁Bar ≤ α₁ := by
  have hpow₁ : 0 < (2 : ℝ) ^ r₁Bar - 1 := sub_pos.mpr (one_lt_rpow one_lt_two hr₁)
  have hpow₂ : 0 ≤ (2 : ℝ) ^ r₂Bar - 1 := sub_nonneg.mpr (one_le_rpow one_le_two hr₂)
  have hlb_nn : 0 ≤ alpha2LB γ₂ δ r₂Bar := by
    rw [alpha2LB_def]
    positivity
  have heta_pos : 0 < mpaEta γ₁ δ r₁Bar := by
    rw [mpaEta_def]
    positivity
  have hkap_pos : 0 < mpaKappa γ₁ γ₂ r₁Bar := by
    rw [mpaKappa_def]
    positivity
  constructor
  · rintro ⟨hα₁_nn, hα₁_le, hα₂_nn, hα₂_le, hR₁, hR₂⟩
    have hlin := (rateNOMA1_ge_iff_linear hγ₁ hγ₂.le hs hα₁_nn hα₂_nn).mp hR₁
    have hlb := (rateNOMA2_ge_iff_alpha2LB hγ₂ hs hα₂_nn).mp hR₂
    exact ⟨hα₁_le, hα₂_le, hlb, by linarith⟩
  · rintro ⟨hα₁_le, hα₂_le, hlb, hlin⟩
    have hα₂_nn : 0 ≤ α₂ := hlb_nn.trans hlb
    have hkap_mul : 0 ≤ α₂ * mpaKappa γ₁ γ₂ r₁Bar := mul_nonneg hα₂_nn hkap_pos.le
    have hα₁_nn : 0 ≤ α₁ := by linarith
    have hR₁ := (rateNOMA1_ge_iff_linear hγ₁ hγ₂.le hs hα₁_nn hα₂_nn).mpr (by linarith)
    have hR₂ := (rateNOMA2_ge_iff_alpha2LB hγ₂ hs hα₂_nn).mpr hlb
    exact ⟨hα₁_nn, hα₁_le, hα₂_nn, hα₂_le, hR₁, hR₂⟩

private lemma mul_kappa_add_eta_le_one_iff {γ₁ γ₂ δ r₁Bar α₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hs : 0 < Real.sinc δ ^ 2) (hr₁ : 0 < r₁Bar) :
    α₂ * mpaKappa γ₁ γ₂ r₁Bar + mpaEta γ₁ δ r₁Bar ≤ 1 ↔ α₂ ≤ alpha2UB γ₁ γ₂ δ r₁Bar := by
  have hpow₁ : 0 < (2 : ℝ) ^ r₁Bar - 1 := sub_pos.mpr (one_lt_rpow one_lt_two hr₁)
  have hkap_pos : 0 < mpaKappa γ₁ γ₂ r₁Bar := by
    rw [mpaKappa_def]
    positivity
  rw [alpha2UB_eq_one_sub_eta_div_kappa hγ₁.ne' hγ₂.ne' hs.ne' hpow₁.ne', le_div_iff₀ hkap_pos]
  constructor <;> intro h <;> linarith

/-! ### 3. MPA User-Pairing Criterion and Maximum Phase Error `δ_ub^MPA` -/

/-- Right-hand side of the MPA user-pairing threshold `\eqref{eqn:delubmpa}`:
`2^{R̄₂} (2^{R̄₁} - 1) / γ₁^CSI`. -/
def mpaThresholdRHS (γ₁ r₁Bar r₂Bar : ℝ) : ℝ :=
  2 ^ r₂Bar * (2 ^ r₁Bar - 1) / γ₁

/-- Definitional equality for `mpaThresholdRHS`. -/
theorem mpaThresholdRHS_def (γ₁ r₁Bar r₂Bar : ℝ) :
    mpaThresholdRHS γ₁ r₁Bar r₂Bar = 2 ^ r₂Bar * (2 ^ r₁Bar - 1) / γ₁ := by
  rfl

/-- Equivalence between `α₂^lb ≤ α₂^ub` and the phase-error threshold
`2^{R̄₂} (2^{R̄₁} - 1) / γ₁ ≤ sinc(δ)^2` (`\eqref{eqn:delubmpa}`). -/
theorem alpha2LB_le_alpha2UB_iff {γ₁ γ₂ δ r₁Bar r₂Bar : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hs : 0 < Real.sinc δ ^ 2) (hr₁ : 0 < r₁Bar) :
    alpha2LB γ₂ δ r₂Bar ≤ alpha2UB γ₁ γ₂ δ r₁Bar ↔
      mpaThresholdRHS γ₁ r₁Bar r₂Bar ≤ Real.sinc δ ^ 2 := by
  have hpow₁ : 0 < (2 : ℝ) ^ r₁Bar - 1 := sub_pos.mpr (one_lt_rpow one_lt_two hr₁)
  have hden₁ : 0 < γ₂ * Real.sinc δ ^ 2 := mul_pos hγ₂ hs
  have hden₂ : 0 < γ₂ * Real.sinc δ ^ 2 * (2 ^ r₁Bar - 1) := mul_pos hden₁ hpow₁
  rw [alpha2LB_def, alpha2UB_def, mpaThresholdRHS_def, div_le_div_iff₀ hden₁ hden₂, div_le_iff₀ hγ₁]
  have hid₁ : (2 ^ r₂Bar - 1) * (γ₂ * Real.sinc δ ^ 2 * (2 ^ r₁Bar - 1)) ≤
      (γ₁ * Real.sinc δ ^ 2 + 1 - 2 ^ r₁Bar) * (γ₂ * Real.sinc δ ^ 2) ↔
      (γ₂ * Real.sinc δ ^ 2) * (2 ^ r₂Bar * (2 ^ r₁Bar - 1)) ≤
      (γ₂ * Real.sinc δ ^ 2) * (γ₁ * Real.sinc δ ^ 2) := by
    constructor <;> intro h <;> nlinarith
  rw [hid₁, mul_le_mul_iff_right₀ hden₁, mul_comm (Real.sinc δ ^ 2) γ₁]

private lemma exists_sinc_sq_eq_of_mem_Icc {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∃ x ∈ Set.Icc (0 : ℝ) π, Real.sinc x ^ 2 = y := by
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.sinc x ^ 2) (Set.Icc 0 π) :=
    (Real.continuous_sinc.pow 2).continuousOn
  have hy : y ∈ Set.Icc ((fun x : ℝ ↦ Real.sinc x ^ 2) π) ((fun x : ℝ ↦ Real.sinc x ^ 2) 0) := by
    simpa [Real.sinc_pi, Real.sinc_zero] using And.intro hy0 hy1
  exact intermediate_value_Icc' pi_pos.le hcont hy

/-- Maximum tolerable phase-error bound `δ_ub^MPA ∈ [0, π]` solving
`sinc(δ_ub^MPA)^2 = 2^{R̄₂} (2^{R̄₁} - 1) / γ₁` whenever the right-hand side lies in `(0, 1]`
(clamped to `[0, 1]` outside the feasible domain). -/
def mpaDeltaUB (γ₁ r₁Bar r₂Bar : ℝ) : ℝ :=
  (exists_sinc_sq_eq_of_mem_Icc
    (le_max_left (0 : ℝ) (min (1 : ℝ) (mpaThresholdRHS γ₁ r₁Bar r₂Bar)))
    (max_le zero_le_one (min_le_left (1 : ℝ) (mpaThresholdRHS γ₁ r₁Bar r₂Bar)))).choose

/-- `mpaDeltaUB` always lies in `[0, π]`. -/
theorem mpaDeltaUB_mem_Icc (γ₁ r₁Bar r₂Bar : ℝ) :
    mpaDeltaUB γ₁ r₁Bar r₂Bar ∈ Set.Icc 0 π :=
  (exists_sinc_sq_eq_of_mem_Icc
    (le_max_left (0 : ℝ) (min (1 : ℝ) (mpaThresholdRHS γ₁ r₁Bar r₂Bar)))
    (max_le zero_le_one (min_le_left (1 : ℝ) (mpaThresholdRHS γ₁ r₁Bar r₂Bar)))).choose_spec.1

/-- Defining equation `sinc(δ_ub^MPA)^2 = 2^{R̄₂} (2^{R̄₁} - 1) / γ₁` when the pairing threshold
lies in `(0, 1]`. -/
theorem sinc_sq_mpaDeltaUB {γ₁ r₁Bar r₂Bar : ℝ} (hpos : 0 < mpaThresholdRHS γ₁ r₁Bar r₂Bar)
    (hle : mpaThresholdRHS γ₁ r₁Bar r₂Bar ≤ 1) :
    Real.sinc (mpaDeltaUB γ₁ r₁Bar r₂Bar) ^ 2 = mpaThresholdRHS γ₁ r₁Bar r₂Bar := by
  have hspec := (exists_sinc_sq_eq_of_mem_Icc
    (le_max_left (0 : ℝ) (min (1 : ℝ) (mpaThresholdRHS γ₁ r₁Bar r₂Bar)))
    (max_le zero_le_one (min_le_left (1 : ℝ) (mpaThresholdRHS γ₁ r₁Bar r₂Bar)))).choose_spec.2
  have hy : max (0 : ℝ) (min (1 : ℝ) (mpaThresholdRHS γ₁ r₁Bar r₂Bar)) =
      mpaThresholdRHS γ₁ r₁Bar r₂Bar := by
    rw [min_eq_right hle, max_eq_right hpos.le]
  exact hspec.trans hy

/-- Equivalence between the angular condition `δ ≤ δ_ub^MPA` and `mpaThresholdRHS ≤ sinc(δ)^2`
for `δ ∈ [0, π]` and `0 < mpaThresholdRHS ≤ 1`. -/
theorem delta_le_mpaDeltaUB_iff {γ₁ r₁Bar r₂Bar δ : ℝ} (hδ : δ ∈ Set.Icc 0 π)
    (hpos : 0 < mpaThresholdRHS γ₁ r₁Bar r₂Bar) (hle : mpaThresholdRHS γ₁ r₁Bar r₂Bar ≤ 1) :
    δ ≤ mpaDeltaUB γ₁ r₁Bar r₂Bar ↔ mpaThresholdRHS γ₁ r₁Bar r₂Bar ≤ Real.sinc δ ^ 2 := by
  have hub_mem : mpaDeltaUB γ₁ r₁Bar r₂Bar ∈ Set.Icc 0 π := mpaDeltaUB_mem_Icc γ₁ r₁Bar r₂Bar
  have hs_δ : 0 ≤ Real.sinc δ :=
    Real.sinc_nonneg_of_abs_le_pi (abs_le.mpr ⟨by linarith [hδ.1, pi_pos], hδ.2⟩)
  have hs_ub : 0 ≤ Real.sinc (mpaDeltaUB γ₁ r₁Bar r₂Bar) :=
    Real.sinc_nonneg_of_abs_le_pi (abs_le.mpr ⟨by linarith [hub_mem.1, pi_pos], hub_mem.2⟩)
  rw [← sinc_sq_mpaDeltaUB hpos hle]
  have hsq : Real.sinc (mpaDeltaUB γ₁ r₁Bar r₂Bar) ^ 2 ≤ Real.sinc δ ^ 2 ↔
      Real.sinc (mpaDeltaUB γ₁ r₁Bar r₂Bar) ≤ Real.sinc δ := by
    constructor
    · intro h
      nlinarith
    · intro h
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hs_ub, abs_of_nonneg hs_δ])
  rw [hsq]
  exact (Real.strictAntiOn_sinc_Icc.le_iff_ge hub_mem hδ).symm

/-! ### 4. MPA Power Allocation and Lemma 1 (Global Optimality & Uniqueness) -/

/-- Strong-user MPA power allocation factor `α₁^MPA = 1` (`\eqref{eqn:alpha1mpa}`). -/
def alpha1MPA : ℝ :=
  1

/-- Definitional equality for `alpha1MPA`. -/
theorem alpha1MPA_def : alpha1MPA = 1 := by
  rfl

/-- Weak-user MPA power allocation factor `α₂^MPA = min{α₂^ub, 1}` (`\eqref{eqn:alpha2mpa}`). -/
def alpha2MPA (γ₁ γ₂ δ r₁Bar : ℝ) : ℝ :=
  min (alpha2UB γ₁ γ₂ δ r₁Bar) 1

/-- Definitional equality for `alpha2MPA`. -/
theorem alpha2MPA_def (γ₁ γ₂ δ r₁Bar : ℝ) :
    alpha2MPA γ₁ γ₂ δ r₁Bar = min (alpha2UB γ₁ γ₂ δ r₁Bar) 1 := by
  rfl

/-- Feasibility of the MPA power allocation `(alpha1MPA, alpha2MPA)` whenever `α₂^lb ≤ α₂^ub`
and `α₂^lb ≤ 1`. -/
theorem isFeasiblePowerAlloc_mpa {γ₁ γ₂ δ r₁Bar r₂Bar : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hs : 0 < Real.sinc δ ^ 2) (hr₁ : 0 < r₁Bar) (hr₂ : 0 ≤ r₂Bar)
    (hlb_ub : alpha2LB γ₂ δ r₂Bar ≤ alpha2UB γ₁ γ₂ δ r₁Bar)
    (hlb_one : alpha2LB γ₂ δ r₂Bar ≤ 1) :
    IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar alpha1MPA (alpha2MPA γ₁ γ₂ δ r₁Bar) := by
  rw [isFeasiblePowerAlloc_iff_bounds hγ₁ hγ₂ hs hr₁ hr₂, alpha1MPA_def, alpha2MPA_def]
  refine ⟨le_rfl, min_le_right _ _, le_min hlb_ub hlb_one, ?_⟩
  exact (mul_kappa_add_eta_le_one_iff hγ₁ hγ₂ hs hr₁).mpr (min_le_left _ _)

/-- **Lemma 1** (, Lemma 1): Under `α₂^lb ≤ α₂^ub` and `α₂^lb ≤ 1`,
`(alpha1MPA, alpha2MPA γ₁ γ₂ δ r₁Bar)` achieves the unique global maximum of `asrNOMA` over all
feasible power allocations `(α₁, α₂)`. -/
theorem lemma1_mpa_optimal {γ₁ γ₂ δ r₁Bar r₂Bar α₁ α₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hs : 0 < Real.sinc δ ^ 2) (hr₁ : 0 < r₁Bar) (hr₂ : 0 ≤ r₂Bar)
    (hlb_ub : alpha2LB γ₂ δ r₂Bar ≤ alpha2UB γ₁ γ₂ δ r₁Bar)
    (hlb_one : alpha2LB γ₂ δ r₂Bar ≤ 1)
    (hfeas : IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar α₁ α₂) :
    asrNOMA γ₁ γ₂ δ α₁ α₂ ≤ asrNOMA γ₁ γ₂ δ alpha1MPA (alpha2MPA γ₁ γ₂ δ r₁Bar) ∧
      ((α₁, α₂) ≠ (alpha1MPA, alpha2MPA γ₁ γ₂ δ r₁Bar) →
        asrNOMA γ₁ γ₂ δ α₁ α₂ < asrNOMA γ₁ γ₂ δ alpha1MPA (alpha2MPA γ₁ γ₂ δ r₁Bar)) := by
  have hmpa_feas := isFeasiblePowerAlloc_mpa hγ₁ hγ₂ hs hr₁ hr₂ hlb_ub hlb_one
  rcases (isFeasiblePowerAlloc_iff _ _ _ _ _ _ _).mp hfeas with ⟨hα₁_nn, _, hα₂_nn, _, _, _⟩
  rcases (isFeasiblePowerAlloc_iff _ _ _ _ _ _ _).mp hmpa_feas with
    ⟨hmpa₁_nn, _, hmpa₂_nn, _, _, _⟩
  rcases (isFeasiblePowerAlloc_iff_bounds hγ₁ hγ₂ hs hr₁ hr₂).mp hfeas with
    ⟨hα₁_le, hα₂_le, _, hlin⟩
  have hsub : α₂ * mpaKappa γ₁ γ₂ r₁Bar + mpaEta γ₁ δ r₁Bar ≤ 1 := hlin.trans hα₁_le
  have hα₂_ub : α₂ ≤ alpha2UB γ₁ γ₂ δ r₁Bar :=
    (mul_kappa_add_eta_le_one_iff hγ₁ hγ₂ hs hr₁).mp hsub
  have hα₂_mpa : α₂ ≤ alpha2MPA γ₁ γ₂ δ r₁Bar := by
    rw [alpha2MPA_def]
    exact le_min hα₂_ub hα₂_le
  have hα₁_mpa : α₁ ≤ alpha1MPA := by
    rw [alpha1MPA_def]
    exact hα₁_le
  have harg₁ : 0 < 1 + (α₁ * γ₁ + α₂ * γ₂) * Real.sinc δ ^ 2 := by positivity
  have harg₂ : 0 < 1 + (alpha1MPA * γ₁ + alpha2MPA γ₁ γ₂ δ r₁Bar * γ₂) * Real.sinc δ ^ 2 := by
    positivity
  rw [asrNOMA_eq_logb hγ₁.le hγ₂.le hα₁_nn hα₂_nn,
    asrNOMA_eq_logb hγ₁.le hγ₂.le hmpa₁_nn hmpa₂_nn]
  refine ⟨Real.logb_le_logb_of_le one_lt_two harg₁ ?_, fun hne ↦ ?_⟩
  · gcongr
  · refine Real.logb_lt_logb one_lt_two harg₁ ?_
    have hstrict : α₁ * γ₁ + α₂ * γ₂ < alpha1MPA * γ₁ + alpha2MPA γ₁ γ₂ δ r₁Bar * γ₂ := by
      rcases eq_or_lt_of_le hα₁_mpa with h1 | h1
      · have h2 : α₂ < alpha2MPA γ₁ γ₂ δ r₁Bar := by
          refine lt_of_le_of_ne hα₂_mpa fun heq ↦ hne ?_
          exact Prod.ext h1 heq
        nlinarith
      · nlinarith
    exact add_lt_add_right (mul_lt_mul_of_pos_right hstrict hs) 1

/-- Order-theoretic formulation of Lemma 1: `(alpha1MPA, alpha2MPA γ₁ γ₂ δ r₁Bar)` maximizes
`asrNOMA` on the set of feasible power allocations. -/
theorem isMaxOn_asrNOMA_mpa {γ₁ γ₂ δ r₁Bar r₂Bar : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hs : 0 < Real.sinc δ ^ 2) (hr₁ : 0 < r₁Bar) (hr₂ : 0 ≤ r₂Bar)
    (hlb_ub : alpha2LB γ₂ δ r₂Bar ≤ alpha2UB γ₁ γ₂ δ r₁Bar)
    (hlb_one : alpha2LB γ₂ δ r₂Bar ≤ 1) :
    IsMaxOn (fun p : ℝ × ℝ ↦ asrNOMA γ₁ γ₂ δ p.1 p.2)
      {p : ℝ × ℝ | IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar p.1 p.2}
      (alpha1MPA, alpha2MPA γ₁ γ₂ δ r₁Bar) :=
  fun _ hp ↦ (lemma1_mpa_optimal hγ₁ hγ₂ hs hr₁ hr₂ hlb_ub hlb_one hp).1

/-! ### 5. Specialization to OMA Rate Targets `R̄ᵢ = Rᵢ^OMA` -/

private lemma two_rpow_rateOMA {γ δ : ℝ} (hγ : 0 ≤ γ) :
    (2 : ℝ) ^ rateOMA γ δ = Real.sqrt (1 + γ * Real.sinc δ ^ 2) := by
  have hs : 0 ≤ Real.sinc δ ^ 2 := sq_nonneg _
  have hpos : 0 < 1 + γ * Real.sinc δ ^ 2 := by positivity
  rw [rateOMA_def, sinrOMA_def, mul_comm (1 / 2 : ℝ), Real.rpow_mul two_pos.le,
    Real.rpow_logb two_pos one_lt_two.ne' hpos, ← Real.sqrt_eq_rpow]

/-- Strict positivity of `rateOMA γ δ` when `0 < γ` and `0 < sinc(δ)^2`. -/
theorem rateOMA_pos {γ δ : ℝ} (hγ : 0 < γ) (hs : 0 < Real.sinc δ ^ 2) :
    0 < rateOMA γ δ := by
  rw [rateOMA_def, sinrOMA_def]
  have h1 : 1 < 1 + γ * Real.sinc δ ^ 2 := by nlinarith [mul_pos hγ hs]
  have hlog : 0 < Real.logb 2 (1 + γ * Real.sinc δ ^ 2) := Real.logb_pos one_lt_two h1
  linarith

/-- For the OMA weak-user rate target `R̄₂ = R₂^OMA`, the lower bound `α₂^lb < 1` holds
unconditionally whenever `0 < γ₂` and `0 < sinc(δ)^2` (since `√(1 + x) - 1 < x` for `x > 0`). -/
theorem alpha2LB_lt_one_of_rateOMA {γ₂ δ : ℝ} (hγ₂ : 0 < γ₂) (hs : 0 < Real.sinc δ ^ 2) :
    alpha2LB γ₂ δ (rateOMA γ₂ δ) < 1 := by
  have hgs : 0 < γ₂ * Real.sinc δ ^ 2 := mul_pos hγ₂ hs
  rw [alpha2LB_def, two_rpow_rateOMA hγ₂.le, div_lt_one hgs]
  have hsq : Real.sqrt (1 + γ₂ * Real.sinc δ ^ 2) < 1 + γ₂ * Real.sinc δ ^ 2 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  linarith

/-- Strict positivity of `mpaThresholdRHS` for positive OMA rate targets. -/
theorem mpaThresholdRHS_pos_of_rateOMA {γ₁ γ₂ δ : ℝ} (hγ₁ : 0 < γ₁)
    (hs : 0 < Real.sinc δ ^ 2) :
    0 < mpaThresholdRHS γ₁ (rateOMA γ₁ δ) (rateOMA γ₂ δ) := by
  have hr₁ : 0 < rateOMA γ₁ δ := rateOMA_pos hγ₁ hs
  have hpow₁ : 0 < (2 : ℝ) ^ rateOMA γ₁ δ - 1 := sub_pos.mpr (one_lt_rpow one_lt_two hr₁)
  rw [mpaThresholdRHS_def]
  positivity

/-- For OMA rate targets `R̄ᵢ = Rᵢ^OMA` with `0 < γ₂ < γ₁` and `0 < sinc(δ)^2`, the pairing
threshold satisfies `mpaThresholdRHS γ₁ (rateOMA γ₁ δ) (rateOMA γ₂ δ) < 1`. -/
theorem mpaThresholdRHS_lt_one_of_rateOMA {γ₁ γ₂ δ : ℝ} (hγ₂ : 0 < γ₂) (hγ : γ₂ < γ₁)
    (hs : 0 < Real.sinc δ ^ 2) :
    mpaThresholdRHS γ₁ (rateOMA γ₁ δ) (rateOMA γ₂ δ) < 1 := by
  have hγ₁ : 0 < γ₁ := hγ₂.trans hγ
  have hs_le : Real.sinc δ ^ 2 ≤ 1 := by
    have habs : |Real.sinc δ| ≤ 1 := Real.abs_sinc_le_one δ
    nlinarith [abs_nonneg (Real.sinc δ), sq_abs (Real.sinc δ)]
  rw [mpaThresholdRHS_def, two_rpow_rateOMA hγ₂.le, two_rpow_rateOMA hγ₁.le, div_lt_one hγ₁]
  set s := Real.sinc δ ^ 2
  have ha_nn : 0 ≤ Real.sqrt (1 + γ₂ * s) := Real.sqrt_nonneg _
  have hb_nn : 0 ≤ Real.sqrt (1 + γ₁ * s) := Real.sqrt_nonneg _
  have hb_gt : 1 < Real.sqrt (1 + γ₁ * s) := by
    rw [Real.lt_sqrt zero_le_one]
    nlinarith [mul_pos hγ₁ hs]
  have h1 : Real.sqrt (1 + γ₂ * s) ≤ Real.sqrt (1 + γ₁ * s) := by
    refine Real.sqrt_le_sqrt ?_
    nlinarith
  have hprod : Real.sqrt (1 + γ₂ * s) * (Real.sqrt (1 + γ₁ * s) - 1) ≤
      Real.sqrt (1 + γ₁ * s) * (Real.sqrt (1 + γ₁ * s) - 1) :=
    mul_le_mul_of_nonneg_right h1 (by linarith)
  have hsq : Real.sqrt (1 + γ₁ * s) * Real.sqrt (1 + γ₁ * s) = 1 + γ₁ * s :=
    Real.mul_self_sqrt (by positivity)
  have hgs_le : γ₁ * s ≤ γ₁ := by nlinarith
  linarith

/-- Full MPA optimality and user-pairing theorem for OMA rate targets `R̄ᵢ = Rᵢ^OMA`:
for `0 < γ₂ < γ₁` and `δ ∈ [0, π]` with `0 < sinc(δ)^2`, whenever `δ ≤ δ_ub^MPA`,
`(alpha1MPA, alpha2MPA γ₁ γ₂ δ (rateOMA γ₁ δ))` is feasible, achieves both users' OMA rates,
and uniquely maximizes `asrNOMA` over all feasible power allocations. -/
theorem lemma1_mpa_optimal_oma {γ₁ γ₂ δ : ℝ} (hγ₂ : 0 < γ₂) (hγ : γ₂ < γ₁)
    (hδ : δ ∈ Set.Icc 0 π) (hs : 0 < Real.sinc δ ^ 2)
    (hpair : δ ≤ mpaDeltaUB γ₁ (rateOMA γ₁ δ) (rateOMA γ₂ δ)) :
    let r₁Bar := rateOMA γ₁ δ
    let r₂Bar := rateOMA γ₂ δ
    IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar alpha1MPA (alpha2MPA γ₁ γ₂ δ r₁Bar) ∧
      rateOMA γ₁ δ ≤ rateNOMA1 γ₁ γ₂ δ alpha1MPA (alpha2MPA γ₁ γ₂ δ r₁Bar) ∧
      rateOMA γ₂ δ ≤ rateNOMA2 γ₂ δ (alpha2MPA γ₁ γ₂ δ r₁Bar) ∧
      ∀ α₁ α₂ : ℝ, IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar α₁ α₂ →
        asrNOMA γ₁ γ₂ δ α₁ α₂ ≤ asrNOMA γ₁ γ₂ δ alpha1MPA (alpha2MPA γ₁ γ₂ δ r₁Bar) ∧
          ((α₁, α₂) ≠ (alpha1MPA, alpha2MPA γ₁ γ₂ δ r₁Bar) →
            asrNOMA γ₁ γ₂ δ α₁ α₂ < asrNOMA γ₁ γ₂ δ alpha1MPA (alpha2MPA γ₁ γ₂ δ r₁Bar)) := by
  have hγ₁ : 0 < γ₁ := hγ₂.trans hγ
  have hr₁ : 0 < rateOMA γ₁ δ := rateOMA_pos hγ₁ hs
  have hr₂ : 0 ≤ rateOMA γ₂ δ := (rateOMA_pos hγ₂ hs).le
  have hthr_pos : 0 < mpaThresholdRHS γ₁ (rateOMA γ₁ δ) (rateOMA γ₂ δ) :=
    mpaThresholdRHS_pos_of_rateOMA hγ₁ hs
  have hthr_lt : mpaThresholdRHS γ₁ (rateOMA γ₁ δ) (rateOMA γ₂ δ) < 1 :=
    mpaThresholdRHS_lt_one_of_rateOMA hγ₂ hγ hs
  have hthr_le : mpaThresholdRHS γ₁ (rateOMA γ₁ δ) (rateOMA γ₂ δ) ≤ Real.sinc δ ^ 2 :=
    (delta_le_mpaDeltaUB_iff hδ hthr_pos hthr_lt.le).mp hpair
  have hlb_ub : alpha2LB γ₂ δ (rateOMA γ₂ δ) ≤ alpha2UB γ₁ γ₂ δ (rateOMA γ₁ δ) :=
    (alpha2LB_le_alpha2UB_iff hγ₁ hγ₂ hs hr₁).mpr hthr_le
  have hlb_one : alpha2LB γ₂ δ (rateOMA γ₂ δ) ≤ 1 :=
    (alpha2LB_lt_one_of_rateOMA hγ₂ hs).le
  have hfeas := isFeasiblePowerAlloc_mpa hγ₁ hγ₂ hs hr₁ hr₂ hlb_ub hlb_one
  rcases (isFeasiblePowerAlloc_iff _ _ _ _ _ _ _).mp hfeas with ⟨_, _, _, _, hR₁, hR₂⟩
  exact ⟨hfeas, hR₁, hR₂, fun α₁ α₂ hf ↦
    lemma1_mpa_optimal hγ₁ hγ₂ hs hr₁ hr₂ hlb_ub hlb_one hf⟩

/-- Concrete non-vacuity witness for `[8, 5]` dB (`γ₁ = 10^{8/10}`, `γ₂ = 10^{5/10}`) at ideal
phase compensation `δ = 0`: MPA is feasible and strictly improves sum rate over OMA. -/
theorem mpa_eight_five_zero_witness :
    let γ₁ : ℝ := (10 : ℝ) ^ (8 / 10 : ℝ)
    let γ₂ : ℝ := (10 : ℝ) ^ (5 / 10 : ℝ)
    let r₁Bar : ℝ := rateOMA γ₁ 0
    let r₂Bar : ℝ := rateOMA γ₂ 0
    IsFeasiblePowerAlloc γ₁ γ₂ 0 r₁Bar r₂Bar alpha1MPA (alpha2MPA γ₁ γ₂ 0 r₁Bar) ∧
      rateOMA γ₁ 0 + rateOMA γ₂ 0 < asrNOMA γ₁ γ₂ 0 alpha1MPA (alpha2MPA γ₁ γ₂ 0 r₁Bar) := by
  intro γ₁ γ₂ r₁Bar r₂Bar
  have hγ₂ : 0 < γ₂ := rpow_pos_of_pos (by norm_num) _
  have hγ : γ₂ < γ₁ := rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hγ₁ : 0 < γ₁ := hγ₂.trans hγ
  have hδ : (0 : ℝ) ∈ Set.Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have hs : 0 < Real.sinc 0 ^ 2 := by simp
  have hthr_pos : 0 < mpaThresholdRHS γ₁ r₁Bar r₂Bar :=
    mpaThresholdRHS_pos_of_rateOMA hγ₁ hs
  have hthr_lt : mpaThresholdRHS γ₁ r₁Bar r₂Bar < 1 :=
    mpaThresholdRHS_lt_one_of_rateOMA hγ₂ hγ hs
  have hpair : (0 : ℝ) ≤ mpaDeltaUB γ₁ r₁Bar r₂Bar :=
    (delta_le_mpaDeltaUB_iff hδ hthr_pos hthr_lt.le).mpr (by simpa using hthr_lt.le)
  have hopt := lemma1_mpa_optimal_oma hγ₂ hγ hδ hs hpair
  refine ⟨hopt.1, ?_⟩
  rcases (isFeasiblePowerAlloc_iff _ _ _ _ _ _ _).mp hopt.1 with
    ⟨hα₁_nn, _, hα₂_nn, _, _, _⟩
  have hlb_pos : 0 < alpha2LB γ₂ 0 r₂Bar := by
    have hr₂_pos : 0 < r₂Bar := rateOMA_pos hγ₂ hs
    have hpow₂ : 0 < (2 : ℝ) ^ r₂Bar - 1 := sub_pos.mpr (one_lt_rpow one_lt_two hr₂_pos)
    rw [alpha2LB_def]
    positivity
  have hα₂_pos : 0 < alpha2MPA γ₁ γ₂ 0 r₁Bar := by
    have hlb_le : alpha2LB γ₂ 0 r₂Bar ≤ alpha2MPA γ₁ γ₂ 0 r₁Bar :=
      (rateNOMA2_ge_iff_alpha2LB hγ₂ hs hα₂_nn).mp hopt.2.2.1
    exact hlb_pos.trans_le hlb_le
  rw [asrNOMA_eq_logb hγ₁.le hγ₂.le hα₁_nn hα₂_nn, alpha1MPA_def, Real.sinc_zero, one_pow,
    mul_one, rateOMA_def, rateOMA_def, sinrOMA_def, sinrOMA_def, Real.sinc_zero, one_pow,
    mul_one, mul_one]
  have hpos1 : 0 < 1 + γ₁ := by positivity
  have hpos2 : 0 < 1 + γ₂ := by positivity
  have hpos12 : 0 < (1 + γ₁) * (1 + γ₂) := mul_pos hpos1 hpos2
  have hpos_noma : 0 < 1 + γ₁ + alpha2MPA γ₁ γ₂ 0 r₁Bar * γ₂ := by positivity
  have hhalf :
      (1 / 2 : ℝ) * Real.logb 2 (1 + γ₁) + (1 / 2 : ℝ) * Real.logb 2 (1 + γ₂) =
        Real.logb 2 (((1 + γ₁) * (1 + γ₂)) ^ (1 / 2 : ℝ)) := by
    rw [← mul_add, ← Real.logb_mul hpos1.ne' hpos2.ne',
      Real.logb_rpow_eq_mul_logb_of_pos hpos12]
  rw [hhalf, one_mul, ← add_assoc]
  refine Real.logb_lt_logb one_lt_two (rpow_pos_of_pos hpos12 _) ?_
  have hr₁_eq : r₁Bar = (1 / 2 : ℝ) * Real.logb 2 (1 + γ₁) := by
    simp [r₁Bar, rateOMA_def, sinrOMA_def]
  have hsq : ((1 + γ₁) * (1 + γ₂)) ^ (1 / 2 : ℝ) < 1 + γ₁ + alpha2MPA γ₁ γ₂ 0 r₁Bar * γ₂ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' hpos_noma]
    nlinarith [mul_pos hα₂_pos hγ₂]
  rwa [← hr₁_eq]

end Papers.arxiv_2201_02129

end
