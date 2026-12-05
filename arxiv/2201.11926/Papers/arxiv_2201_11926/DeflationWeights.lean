module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Tarek, Yijiang Huang, "Simplifying
   deflation for non-convex optimization with applications in Bayesian inference and topology
   optimization", arXiv:2201.11926 (arXiv:2201.11926v1), https://arxiv.org/abs/2201.11926. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.BigOperators

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power-Law Deflation Weights, Nonlinear-System Deflation, and Distance Constraints

Formalization of Sections 3.2, 4.4, 4.5, and 4.7 of Mohamed Tarek and Yijiang Huang,
"Simplifying deflation for non-convex optimization with applications in Bayesian inference and
topology optimization", `arXiv:2201.11926v1`
(`arxiv_version.tex`):

1. **Power-law deflation weights**: single-point `powerDeflation` (`‖x - x₁‖ ^ (-p) + σ`) and its
   extended-real version `powerDeflationExt` (taking the value `⊤` at `x = x₁`), real coercion
   and local eventual equality away from `x₁`, multi-point additive weights `sumPowerDeflation`
   and `sumPowerDeflationExt` with finite-bound characterization for arbitrary shift `σ : ℝ`,
   positivity, blow-up as `x → x₁`, and $C^\infty$ smoothness, Fréchet derivative, and gradient on
   real inner product spaces.
2. **Nonlinear-system deflation operators**: scalar-multiple identity matrix `deflationMatrix`,
   single-root (`deflatedResidual`), multiplicative multi-root (`multiProdDeflatedResidual`), and
   additive multi-root (`multiSumDeflatedResidual`) deflated residuals, exact zero-set
   preservation away from deflated roots, root avoidance under a positive lower bound near `x₁`,
   and a concrete one-dimensional higher-multiplicity failure witness when the power `p` is too
   small.
3. **Minimum-distance constraint equivalences and slack blow-up**: equivalence of
   `powerDeflationExt p σ x₁ x ≤ (y : EReal)` (and strict inequality) with lower bounds on
   `‖x - x₁‖ ^ p` and `‖x - x₁‖`, asymptotic divergence `y n → +∞` when feasible iterates approach
   the deflated root `x₁`, and a concrete `EuclideanSpace ℝ (Fin 2)` non-vacuity witness.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2201_11926.powerDeflation`, `Papers.arxiv_2201_11926.powerDeflationExt`,
  `Papers.arxiv_2201_11926.toReal_powerDeflationExt_of_ne`,
  `Papers.arxiv_2201_11926.eventuallyEq_toReal_powerDeflationExt`,
  `Papers.arxiv_2201_11926.tendsto_powerDeflation_atTop`.
- `Papers.arxiv_2201_11926.sumPowerDeflation`,
  `Papers.arxiv_2201_11926.sumPowerDeflationExt`,
  `Papers.arxiv_2201_11926.coe_le_sumPowerDeflationExt`,
  `Papers.arxiv_2201_11926.sumPowerDeflationExt_le_coe_iff`,
  `Papers.arxiv_2201_11926.eventuallyEq_toReal_sumPowerDeflationExt`.
- `Papers.arxiv_2201_11926.hasFDerivAt_norm_sub`,
  `Papers.arxiv_2201_11926.contDiffOn_powerDeflation`,
  `Papers.arxiv_2201_11926.contDiffOn_sumPowerDeflation`,
  `Papers.arxiv_2201_11926.hasFDerivAt_powerDeflation`,
  `Papers.arxiv_2201_11926.hasGradientAt_powerDeflation`.
- `Papers.arxiv_2201_11926.deflationMatrix`,
  `Papers.arxiv_2201_11926.deflationMatrix_mulVec`,
  `Papers.arxiv_2201_11926.deflatedResidual`,
  `Papers.arxiv_2201_11926.multiProdDeflatedResidual`,
  `Papers.arxiv_2201_11926.multiSumDeflatedResidual`,
  `Papers.arxiv_2201_11926.deflatedResidual_eq_zero_iff`,
  `Papers.arxiv_2201_11926.multiProdDeflatedResidual_eq_zero_iff`,
  `Papers.arxiv_2201_11926.multiSumDeflatedResidual_eq_zero_iff`,
  `Papers.arxiv_2201_11926.not_tendsto_zero_of_eventually_deflatedResidual_norm_ge`,
  `Papers.arxiv_2201_11926.not_tendsto_zero_of_tendsto_deflatedResidual_norm_pos`,
  `Papers.arxiv_2201_11926.tendsto_deflatedResidual_zero_of_insufficient_power`.
- `Papers.arxiv_2201_11926.powerDeflationExt_le_iff_pow_ge`,
  `Papers.arxiv_2201_11926.powerDeflationExt_lt_iff_pow_gt`,
  `Papers.arxiv_2201_11926.powerDeflationExt_le_iff_dist_ge`,
  `Papers.arxiv_2201_11926.tendsto_slack_atTop_of_tendsto_root`,
  `Papers.arxiv_2201_11926.witness_powerDeflationExt_fin2`.

## Source correspondence

Anchored to `arxiv_version.tex`:

- Section 3.2: `powerDeflation`,
  `powerDeflationExt`, `deflationMatrix`, `deflationMatrix_mulVec`, `deflatedResidual`,
  `multiProdDeflatedResidual`, `multiSumDeflatedResidual`, `deflatedResidual_eq_zero_iff`,
  `multiProdDeflatedResidual_eq_zero_iff`, `multiSumDeflatedResidual_eq_zero_iff`,
  `not_tendsto_zero_of_eventually_deflatedResidual_norm_ge`,
  `not_tendsto_zero_of_tendsto_deflatedResidual_norm_pos`.
- Section 4.4: `sumPowerDeflation`, `sumPowerDeflationExt`,
  `coe_le_sumPowerDeflationExt`, `sumPowerDeflationExt_le_coe_iff`,
  `eventuallyEq_toReal_sumPowerDeflationExt`, `contDiffOn_sumPowerDeflation`.
- Section 4.5: `powerDeflationExt_le_iff_pow_ge`,
  `powerDeflationExt_lt_iff_pow_gt`, `powerDeflationExt_le_iff_dist_ge`,
  `tendsto_slack_atTop_of_tendsto_root`.
- Section 4.7 (, Items 1 and 4):
  `tendsto_deflatedResidual_zero_of_insufficient_power`, `tendsto_slack_atTop_of_tendsto_root`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2201_11926

/-! ### 1. Power-Law Deflation Weights and Calculus -/

section PowerDeflation

variable {E : Type*} [NormedAddCommGroup E]

/-- Real-valued power-law deflation scalar `m(x; x₁) = ‖x - x₁‖ ^ (-p) + σ`. -/
def powerDeflation (p σ : ℝ) (x₁ x : E) : ℝ :=
  ‖x - x₁‖ ^ (-p) + σ

/-- Definitional expansion of `powerDeflation`. -/
lemma powerDeflation_def (p σ : ℝ) (x₁ x : E) :
    powerDeflation p σ x₁ x = ‖x - x₁‖ ^ (-p) + σ := by rfl

/-- Evaluation formula for `powerDeflation`. -/
@[simp, grind =] lemma powerDeflation_apply (p σ : ℝ) (x₁ x : E) :
    powerDeflation p σ x₁ x = ‖x - x₁‖ ^ (-p) + σ := by rfl

/-- Extended-real power-law deflation scalar, equal to `⊤` at `x = x₁` (`‖x - x₁‖ = 0`) and
`↑(‖x - x₁‖ ^ (-p) + σ)` for `x ≠ x₁`. -/
def powerDeflationExt (p σ : ℝ) (x₁ x : E) : EReal :=
  if ‖x - x₁‖ = 0 then ⊤ else (powerDeflation p σ x₁ x : EReal)

/-- Definitional expansion of `powerDeflationExt`. -/
lemma powerDeflationExt_def (p σ : ℝ) (x₁ x : E) :
    powerDeflationExt p σ x₁ x =
      if ‖x - x₁‖ = 0 then ⊤ else (powerDeflation p σ x₁ x : EReal) := by
  rfl

/-- At `x = x₁`, `powerDeflationExt p σ x₁ x₁` equals `⊤`. -/
@[simp, grind =] lemma powerDeflationExt_self (p σ : ℝ) (x₁ : E) :
    powerDeflationExt p σ x₁ x₁ = ⊤ := by
  simp [powerDeflationExt_def]

/-- Away from `x₁`, `powerDeflationExt p σ x₁ x` is the coerced real weight
`powerDeflation p σ x₁ x`. -/
@[grind =] lemma powerDeflationExt_apply_ne (p σ : ℝ) {x₁ x : E} (hx : x ≠ x₁) :
    powerDeflationExt p σ x₁ x = (powerDeflation p σ x₁ x : EReal) := by
  simp [powerDeflationExt_def, sub_eq_zero, hx]

/-- The extended-real power-law deflation scalar equals `⊤` if and only if `x = x₁`. -/
@[simp, grind =] lemma powerDeflationExt_eq_top_iff (p σ : ℝ) (x₁ x : E) :
    powerDeflationExt p σ x₁ x = ⊤ ↔ x = x₁ := by
  by_cases hx : x = x₁
  · exact ⟨fun _ ↦ hx, fun h ↦ h ▸ powerDeflationExt_self p σ x₁⟩
  · rw [powerDeflationExt_apply_ne p σ hx]
    exact ⟨fun h ↦ False.elim (EReal.coe_ne_top _ h), fun h ↦ False.elim (hx h)⟩

/-- Characterization of a finite upper bound on `powerDeflationExt`. -/
lemma powerDeflationExt_le_coe_iff (p σ y : ℝ) (x₁ x : E) :
    powerDeflationExt p σ x₁ x ≤ (y : EReal) ↔ x ≠ x₁ ∧ powerDeflation p σ x₁ x ≤ y := by
  by_cases hx : x = x₁
  · subst hx
    rw [powerDeflationExt_self]
    exact ⟨fun h ↦ False.elim (EReal.coe_ne_top y (top_unique h)), fun h ↦ False.elim (h.1 rfl)⟩
  · rw [powerDeflationExt_apply_ne p σ hx, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

/-- Characterization of a strict finite upper bound on `powerDeflationExt`. -/
lemma powerDeflationExt_lt_coe_iff (p σ y : ℝ) (x₁ x : E) :
    powerDeflationExt p σ x₁ x < (y : EReal) ↔ x ≠ x₁ ∧ powerDeflation p σ x₁ x < y := by
  by_cases hx : x = x₁
  · subst hx
    rw [powerDeflationExt_self]
    exact ⟨fun h ↦ False.elim (not_top_lt h), fun h ↦ False.elim (h.1 rfl)⟩
  · rw [powerDeflationExt_apply_ne p σ hx, EReal.coe_lt_coe_iff]
    exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

/-- Away from `x₁`, converting `powerDeflationExt p σ x₁ x` to `ℝ` recovers
`powerDeflation p σ x₁ x`. -/
theorem toReal_powerDeflationExt_of_ne (p σ : ℝ) {x₁ x : E} (hx : x ≠ x₁) :
    (powerDeflationExt p σ x₁ x).toReal = powerDeflation p σ x₁ x := by
  rw [powerDeflationExt_apply_ne p σ hx, EReal.toReal_coe]

/-- Around any `x ≠ x₁`, `z ↦ (powerDeflationExt p σ x₁ z).toReal` agrees locally with
`powerDeflation p σ x₁`. -/
theorem eventuallyEq_toReal_powerDeflationExt (p σ : ℝ) {x₁ x : E} (hx : x ≠ x₁) :
    (fun z ↦ (powerDeflationExt p σ x₁ z).toReal) =ᶠ[𝓝 x] powerDeflation p σ x₁ := by
  filter_upwards [isOpen_ne.mem_nhds hx] with z hz
  exact toReal_powerDeflationExt_of_ne p σ hz

/-- The power-law deflation scalar is bounded below by the shift `σ`. -/
theorem le_powerDeflation (p σ : ℝ) (x₁ x : E) : σ ≤ powerDeflation p σ x₁ x := by
  rw [powerDeflation_def]
  linarith [Real.rpow_nonneg (norm_nonneg (x - x₁)) (-p)]

/-- The extended-real power-law deflation scalar is bounded below by `(σ : EReal)`. -/
theorem coe_le_powerDeflationExt (p σ : ℝ) (x₁ x : E) :
    (σ : EReal) ≤ powerDeflationExt p σ x₁ x := by
  by_cases hx : x = x₁
  · subst hx; rw [powerDeflationExt_self]; exact le_top
  · rw [powerDeflationExt_apply_ne p σ hx, EReal.coe_le_coe_iff]
    exact le_powerDeflation p σ x₁ x

/-- For a nonnegative shift `σ ≥ 0`, the power-law deflation scalar is strictly positive away
from `x₁`. -/
theorem powerDeflation_pos {p σ : ℝ} (hσ : 0 ≤ σ) {x₁ x : E} (hx : x ≠ x₁) :
    0 < powerDeflation p σ x₁ x := by
  rw [powerDeflation_def]
  have hnorm : 0 < ‖x - x₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  linarith [Real.rpow_pos_of_pos hnorm (-p)]

/-- As `x → x₁` with `x ≠ x₁`, the real-valued power-law deflation scalar with exponent `p > 0`
diverges to `+∞`. -/
theorem tendsto_powerDeflation_nhdsWithin_atTop {p : ℝ} (hp : 0 < p) (σ : ℝ) (x₁ : E) :
    Tendsto (powerDeflation p σ x₁) (𝓝[≠] x₁) atTop := by
  have hnorm_nhds : Tendsto (fun x : E ↦ ‖x - x₁‖) (𝓝[≠] x₁) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun x : E ↦ ‖x - x₁‖) :=
        continuous_norm.comp (continuous_id.sub continuous_const)
      have h0 : Tendsto (fun x : E ↦ ‖x - x₁‖) (𝓝 x₁) (𝓝 0) := by
        simpa using hcont.tendsto x₁
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hrpow : Tendsto (fun x : E ↦ ‖x - x₁‖ ^ (-p)) (𝓝[≠] x₁) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hp)).comp hnorm_nhds
  exact hrpow.atTop_add tendsto_const_nhds

/-- As `x → x₁` with `x ≠ x₁`, the power-law deflation scalar with exponent `p > 0` tends to `⊤`
in `EReal`. -/
theorem tendsto_powerDeflation_atTop {p : ℝ} (hp : 0 < p) (σ : ℝ) (x₁ : E) :
    Tendsto (fun x ↦ (powerDeflation p σ x₁ x : EReal)) (𝓝[≠] x₁) (𝓝 ⊤) :=
  EReal.tendsto_coe_atTop.comp (tendsto_powerDeflation_nhdsWithin_atTop hp σ x₁)

/-- Real-valued sum of power-law deflation weights over `k` deflated points. -/
def sumPowerDeflation {k : ℕ} (p σ : ℝ) (xs : Fin k → E) (x : E) : ℝ :=
  ∑ j, powerDeflation p σ (xs j) x

/-- Definitional expansion of `sumPowerDeflation`. -/
lemma sumPowerDeflation_def {k : ℕ} (p σ : ℝ) (xs : Fin k → E) (x : E) :
    sumPowerDeflation p σ xs x = ∑ j, powerDeflation p σ (xs j) x := by rfl

/-- Evaluation formula for `sumPowerDeflation`. -/
@[grind =] lemma sumPowerDeflation_apply {k : ℕ} (p σ : ℝ) (xs : Fin k → E) (x : E) :
    sumPowerDeflation p σ xs x = ∑ j, powerDeflation p σ (xs j) x := by rfl

/-- Extended-real sum of power-law deflation weights over `k` deflated points. -/
def sumPowerDeflationExt {k : ℕ} (p σ : ℝ) (xs : Fin k → E) (x : E) : EReal :=
  ∑ j, powerDeflationExt p σ (xs j) x

/-- Definitional expansion of `sumPowerDeflationExt`. -/
lemma sumPowerDeflationExt_def {k : ℕ} (p σ : ℝ) (xs : Fin k → E) (x : E) :
    sumPowerDeflationExt p σ xs x = ∑ j, powerDeflationExt p σ (xs j) x := by rfl

/-- Evaluation formula for `sumPowerDeflationExt`. -/
@[simp, grind =] lemma sumPowerDeflationExt_apply {k : ℕ} (p σ : ℝ) (xs : Fin k → E) (x : E) :
    sumPowerDeflationExt p σ xs x = ∑ j, powerDeflationExt p σ (xs j) x := by rfl

/-- The summed real power-law deflation weight is bounded below by `k * σ`. -/
theorem le_sumPowerDeflation {k : ℕ} (p σ : ℝ) (xs : Fin k → E) (x : E) :
    (k : ℝ) * σ ≤ sumPowerDeflation p σ xs x := by
  rw [sumPowerDeflation_def]
  have hle : ∑ _ : Fin k, σ ≤ ∑ j : Fin k, powerDeflation p σ (xs j) x :=
    Finset.sum_le_sum fun j _ ↦ le_powerDeflation p σ (xs j) x
  simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using hle

/-- The summed extended-real power-law deflation weight is bounded below by
`((k : ℝ) * σ : EReal)`. -/
theorem coe_le_sumPowerDeflationExt {k : ℕ} (p σ : ℝ) (xs : Fin k → E) (x : E) :
    (((k : ℝ) * σ : ℝ) : EReal) ≤ sumPowerDeflationExt p σ xs x := by
  rw [sumPowerDeflationExt_def]
  have hle : ∑ _ : Fin k, (σ : EReal) ≤ ∑ j : Fin k, powerDeflationExt p σ (xs j) x :=
    Finset.sum_le_sum fun j _ ↦ coe_le_powerDeflationExt p σ (xs j) x
  rwa [← EReal.coe_finsetSum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hle

private lemma finset_sum_eq_top_of_coe_le {ι : Type*} (s : Finset ι) {f : ι → EReal} {c : ℝ}
    (hf : ∀ i ∈ s, (c : EReal) ≤ f i) {j : ι} (hj : j ∈ s) (hjt : f j = ⊤) :
    ∑ i ∈ s, f i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f hj, hjt]
  have hlb : ∑ _ ∈ s.erase j, (c : EReal) ≤ ∑ i ∈ s.erase j, f i :=
    Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_of_mem_erase hi)
  rw [← EReal.coe_finsetSum] at hlb
  refine EReal.top_add_of_ne_bot fun hbot ↦ ?_
  rw [hbot] at hlb
  exact EReal.coe_ne_bot _ (eq_bot_iff.mpr hlb)

/-- Characterization of a finite upper bound on `sumPowerDeflationExt` for any shift `σ : ℝ`:
`sumPowerDeflationExt p σ xs x ≤ y` holds if and only if `x` avoids every deflated point `xs j`
and `sumPowerDeflation p σ xs x ≤ y`. -/
theorem sumPowerDeflationExt_le_coe_iff {k : ℕ} (p σ y : ℝ) (xs : Fin k → E) (x : E) :
    sumPowerDeflationExt p σ xs x ≤ (y : EReal) ↔
      (∀ j, x ≠ xs j) ∧ sumPowerDeflation p σ xs x ≤ y := by
  constructor
  · intro hle
    have hall : ∀ j, x ≠ xs j := fun j hxj ↦ by
      have htop : sumPowerDeflationExt p σ xs x = ⊤ := by
        rw [sumPowerDeflationExt_def]
        exact finset_sum_eq_top_of_coe_le Finset.univ
          (fun i _ ↦ coe_le_powerDeflationExt p σ (xs i) x)
          (Finset.mem_univ j) (hxj ▸ powerDeflationExt_self p σ x)
      rw [htop] at hle
      exact EReal.coe_ne_top y (top_unique hle)
    refine ⟨hall, ?_⟩
    have hsum_eq : sumPowerDeflationExt p σ xs x = (sumPowerDeflation p σ xs x : EReal) := by
      rw [sumPowerDeflationExt_def, sumPowerDeflation_def, EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun j _ ↦ powerDeflationExt_apply_ne p σ (hall j)
    rwa [hsum_eq, EReal.coe_le_coe_iff] at hle
  · rintro ⟨hall, hle⟩
    have hsum_eq : sumPowerDeflationExt p σ xs x = (sumPowerDeflation p σ xs x : EReal) := by
      rw [sumPowerDeflationExt_def, sumPowerDeflation_def, EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun j _ ↦ powerDeflationExt_apply_ne p σ (hall j)
    rw [hsum_eq]
    exact EReal.coe_le_coe_iff.mpr hle

/-- Away from all deflated points `xs j`, converting `sumPowerDeflationExt p σ xs x` to `ℝ`
recovers `sumPowerDeflation p σ xs x`. -/
theorem toReal_sumPowerDeflationExt_of_ne {k : ℕ} (p σ : ℝ) {xs : Fin k → E} {x : E}
    (hx : ∀ j, x ≠ xs j) :
    (sumPowerDeflationExt p σ xs x).toReal = sumPowerDeflation p σ xs x := by
  have hsum_eq : sumPowerDeflationExt p σ xs x = (sumPowerDeflation p σ xs x : EReal) := by
    rw [sumPowerDeflationExt_def, sumPowerDeflation_def, EReal.coe_finsetSum]
    exact Finset.sum_congr rfl fun j _ ↦ powerDeflationExt_apply_ne p σ (hx j)
  rw [hsum_eq, EReal.toReal_coe]

/-- Around any `x` distinct from every `xs j`, `z ↦ (sumPowerDeflationExt p σ xs z).toReal`
agrees locally with `sumPowerDeflation p σ xs`. -/
theorem eventuallyEq_toReal_sumPowerDeflationExt {k : ℕ} (p σ : ℝ) {xs : Fin k → E} {x : E}
    (hx : ∀ j, x ≠ xs j) :
    (fun z ↦ (sumPowerDeflationExt p σ xs z).toReal) =ᶠ[𝓝 x] sumPowerDeflation p σ xs := by
  filter_upwards [Filter.eventually_all.mpr fun j ↦ isOpen_ne.mem_nhds (hx j)] with z hz
  exact toReal_sumPowerDeflationExt_of_ne p σ hz

end PowerDeflation

section PowerDeflationCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a real inner product space, the power-law deflation scalar `x ↦ ‖x - x₁‖ ^ (-p) + σ` is
smooth (and real-analytic, order `⊤`) on `{x | x ≠ x₁}`. -/
theorem contDiffOn_powerDeflation (p σ : ℝ) (x₁ : E) :
    ContDiffOn ℝ ⊤ (powerDeflation p σ x₁) {x | x ≠ x₁} := by
  have hsub : ContDiffOn ℝ ⊤ (fun x : E ↦ x - x₁) {x | x ≠ x₁} :=
    (contDiff_id.sub contDiff_const).contDiffOn
  have hnorm : ContDiffOn ℝ ⊤ (fun x : E ↦ ‖x - x₁‖) {x | x ≠ x₁} :=
    hsub.norm ℝ fun x hx ↦ sub_ne_zero.mpr hx
  have hrpow : ContDiffOn ℝ ⊤ (fun x : E ↦ ‖x - x₁‖ ^ (-p)) {x | x ≠ x₁} :=
    hnorm.rpow_const_of_ne fun x hx ↦ (norm_pos_iff.mpr (sub_ne_zero.mpr hx)).ne'
  exact hrpow.add contDiffOn_const

/-- On a real inner product space, the summed power-law deflation weight
`sumPowerDeflation p σ xs` is smooth (order `⊤`) on `{x | ∀ j, x ≠ xs j}`. -/
theorem contDiffOn_sumPowerDeflation {k : ℕ} (p σ : ℝ) (xs : Fin k → E) :
    ContDiffOn ℝ ⊤ (sumPowerDeflation p σ xs) {x | ∀ j, x ≠ xs j} := by
  have hfun : sumPowerDeflation p σ xs = fun x ↦ ∑ j, powerDeflation p σ (xs j) x := rfl
  rw [hfun]
  exact ContDiffOn.sum fun j _ ↦ (contDiffOn_powerDeflation p σ (xs j)).mono fun _ hx ↦ hx j

/-- Fréchet derivative of the shifted Euclidean norm `y ↦ ‖y - x₁‖` at `x ≠ x₁` in a real inner
product space. -/
theorem hasFDerivAt_norm_sub {x₁ x : E} (hx : x ≠ x₁) :
    HasFDerivAt (fun y : E ↦ ‖y - x₁‖) ((‖x - x₁‖⁻¹) • innerSL ℝ (x - x₁)) x := by
  have hnorm_pos : 0 < ‖x - x₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hsq_pos : 0 < ‖x - x₁‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hsub : HasFDerivAt (fun y : E ↦ y - x₁) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x₁
  have hsq : HasFDerivAt (fun y : E ↦ ‖y - x₁‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - x₁)) x := by
    simpa [ContinuousLinearMap.comp_id, two_smul] using hsub.norm_sq
  have hrpow : HasFDerivAt (fun y : E ↦ (‖y - x₁‖ ^ 2) ^ ((1 : ℝ) / 2))
      ((((1 : ℝ) / 2) * (‖x - x₁‖ ^ 2) ^ (((1 : ℝ) / 2) - 1)) •
        ((2 : ℝ) • innerSL ℝ (x - x₁))) x :=
    hsq.rpow_const (Or.inl hsq_pos.ne')
  have heq : (fun y : E ↦ (‖y - x₁‖ ^ 2) ^ ((1 : ℝ) / 2)) = (fun y : E ↦ ‖y - x₁‖) := by
    ext y; rw [← Real.rpow_natCast_mul (norm_nonneg (y - x₁))]; norm_num
  rw [heq] at hrpow
  convert hrpow using 1
  rw [smul_smul]; congr 1
  have hpow : (‖x - x₁‖ ^ 2) ^ (((1 : ℝ) / 2) - 1) = ‖x - x₁‖⁻¹ := by
    rw [← Real.rpow_natCast_mul (norm_nonneg (x - x₁))]; norm_num; rw [Real.rpow_neg_one]
  rw [hpow]; ring

/-- Exact Fréchet derivative of `powerDeflation p σ x₁` at any `x ≠ x₁` in a real inner product
space. -/
theorem hasFDerivAt_powerDeflation (p σ : ℝ) {x₁ x : E} (hx : x ≠ x₁) :
    HasFDerivAt (powerDeflation p σ x₁)
      ((-p * ‖x - x₁‖ ^ (-p - 2)) • innerSL ℝ (x - x₁)) x := by
  have hnorm_pos : 0 < ‖x - x₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hrpow : HasFDerivAt (fun y : E ↦ ‖y - x₁‖ ^ (-p))
      ((-p * ‖x - x₁‖ ^ (-p - 1)) • ((‖x - x₁‖⁻¹) • innerSL ℝ (x - x₁))) x :=
    (hasFDerivAt_norm_sub hx).rpow_const (Or.inl hnorm_pos.ne')
  have hadd : HasFDerivAt (powerDeflation p σ x₁)
      ((-p * ‖x - x₁‖ ^ (-p - 1)) • ((‖x - x₁‖⁻¹) • innerSL ℝ (x - x₁))) x :=
    hrpow.add_const σ
  convert hadd using 1
  rw [smul_smul]; congr 1
  have hinv : ‖x - x₁‖ ^ (-p - 1) * ‖x - x₁‖⁻¹ = ‖x - x₁‖ ^ (-p - 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hnorm_pos]; congr 1; ring
  rw [mul_assoc, hinv]

/-- Exact gradient of `powerDeflation p σ x₁` at any `x ≠ x₁` in a real Hilbert space. -/
theorem hasGradientAt_powerDeflation [CompleteSpace E] (p σ : ℝ) {x₁ x : E} (hx : x ≠ x₁) :
    HasGradientAt (powerDeflation p σ x₁) ((-p * ‖x - x₁‖ ^ (-p - 2)) • (x - x₁)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ E ((-p * ‖x - x₁‖ ^ (-p - 2)) • (x - x₁)) =
      (-p * ‖x - x₁‖ ^ (-p - 2)) • innerSL ℝ (x - x₁) := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  rw [hdual]
  exact hasFDerivAt_powerDeflation p σ hx

end PowerDeflationCalculus

/-! ### 2. Nonlinear-System Deflation Operators -/

section NonlinearSystemDeflation

section GeneralNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single-root deflated nonlinear residual `M(x; x₁) F(x) = m(x; x₁) • F(x)`. -/
def deflatedResidual (p σ : ℝ) (x₁ : E) (F : E → E) (x : E) : E :=
  powerDeflation p σ x₁ x • F x

/-- Definitional expansion of `deflatedResidual`. -/
lemma deflatedResidual_def (p σ : ℝ) (x₁ : E) (F : E → E) (x : E) :
    deflatedResidual p σ x₁ F x = powerDeflation p σ x₁ x • F x := by rfl

/-- Evaluation formula for `deflatedResidual`. -/
@[grind =] lemma deflatedResidual_apply (p σ : ℝ) (x₁ : E) (F : E → E) (x : E) :
    deflatedResidual p σ x₁ F x = powerDeflation p σ x₁ x • F x := by rfl

/-- Multiplicative multi-root deflated nonlinear residual `(∏ j, m(x; xs j)) • F(x)`. -/
def multiProdDeflatedResidual {k : ℕ} (p σ : ℝ) (xs : Fin k → E) (F : E → E) (x : E) : E :=
  (∏ j, powerDeflation p σ (xs j) x) • F x

/-- Definitional expansion of `multiProdDeflatedResidual`. -/
lemma multiProdDeflatedResidual_def {k : ℕ} (p σ : ℝ) (xs : Fin k → E) (F : E → E) (x : E) :
    multiProdDeflatedResidual p σ xs F x = (∏ j, powerDeflation p σ (xs j) x) • F x := by rfl

/-- Evaluation formula for `multiProdDeflatedResidual`. -/
@[grind =] lemma multiProdDeflatedResidual_apply {k : ℕ} (p σ : ℝ) (xs : Fin k → E)
    (F : E → E) (x : E) :
    multiProdDeflatedResidual p σ xs F x = (∏ j, powerDeflation p σ (xs j) x) • F x := by rfl

/-- Additive multi-root deflated nonlinear residual `(∑ j, m(x; xs j)) • F(x)`. -/
def multiSumDeflatedResidual {k : ℕ} (p σ : ℝ) (xs : Fin k → E) (F : E → E) (x : E) : E :=
  (∑ j, powerDeflation p σ (xs j) x) • F x

/-- Definitional expansion of `multiSumDeflatedResidual`. -/
lemma multiSumDeflatedResidual_def {k : ℕ} (p σ : ℝ) (xs : Fin k → E) (F : E → E) (x : E) :
    multiSumDeflatedResidual p σ xs F x = (∑ j, powerDeflation p σ (xs j) x) • F x := by rfl

/-- Evaluation formula for `multiSumDeflatedResidual`. -/
@[grind =] lemma multiSumDeflatedResidual_apply {k : ℕ} (p σ : ℝ) (xs : Fin k → E)
    (F : E → E) (x : E) :
    multiSumDeflatedResidual p σ xs F x = (∑ j, powerDeflation p σ (xs j) x) • F x := by rfl

/-- Away from `x₁` and with `σ ≥ 0`, the single-root deflated residual vanishes iff `F x = 0`. -/
theorem deflatedResidual_eq_zero_iff {p σ : ℝ} (hσ : 0 ≤ σ) {x₁ x : E} (hx : x ≠ x₁)
    (F : E → E) :
    deflatedResidual p σ x₁ F x = 0 ↔ F x = 0 := by
  rw [deflatedResidual_def, smul_eq_zero]
  exact or_iff_right (powerDeflation_pos hσ hx).ne'

/-- Away from every deflated root `xs j` and with `σ ≥ 0`, the multiplicative multi-root deflated
residual vanishes iff `F x = 0`. -/
theorem multiProdDeflatedResidual_eq_zero_iff {k : ℕ} {p σ : ℝ} (hσ : 0 ≤ σ)
    {xs : Fin k → E} {x : E} (hx : ∀ j, x ≠ xs j) (F : E → E) :
    multiProdDeflatedResidual p σ xs F x = 0 ↔ F x = 0 := by
  rw [multiProdDeflatedResidual_def, smul_eq_zero]
  exact or_iff_right (Finset.prod_pos fun j _ ↦ powerDeflation_pos hσ (hx j)).ne'

/-- Away from every deflated root `xs j`, with `0 < k` and `σ ≥ 0`, the additive multi-root
deflated residual vanishes iff `F x = 0`. -/
theorem multiSumDeflatedResidual_eq_zero_iff {k : ℕ} (hk : 0 < k) {p σ : ℝ} (hσ : 0 ≤ σ)
    {xs : Fin k → E} {x : E} (hx : ∀ j, x ≠ xs j) (F : E → E) :
    multiSumDeflatedResidual p σ xs F x = 0 ↔ F x = 0 := by
  rw [multiSumDeflatedResidual_def, smul_eq_zero]
  have hne_set : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  exact or_iff_right (Finset.sum_pos (fun j _ ↦ powerDeflation_pos hσ (hx j)) hne_set).ne'

/-- Root avoidance under a positive eventual lower bound on the deflated residual norm near `x₁`:
no sequence `s n → x₁` with `s n ≠ x₁` can drive `‖deflatedResidual p σ x₁ F (s n)‖` to `0`. -/
theorem not_tendsto_zero_of_eventually_deflatedResidual_norm_ge {p σ : ℝ} {x₁ : E} {F : E → E}
    (hbound : ∃ c > 0, ∀ᶠ x in 𝓝[≠] x₁, c ≤ ‖deflatedResidual p σ x₁ F x‖)
    {s : ℕ → E} (hs_tend : Tendsto s atTop (𝓝 x₁)) (hs_ne : ∀ n, s n ≠ x₁) :
    ¬ Tendsto (fun n ↦ ‖deflatedResidual p σ x₁ F (s n)‖) atTop (𝓝 0) := by
  rcases hbound with ⟨c, hc, hev⟩
  intro hzero
  have hs_within : Tendsto s atTop (𝓝[≠] x₁) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_tend
      (Filter.Eventually.of_forall hs_ne)
  obtain ⟨n, hge_n, hlt_n⟩ :=
    ((hs_within.eventually hev).and (hzero.eventually (Iio_mem_nhds hc))).exists
  linarith

/-- Root avoidance under the positive-limit deflation assumption
`lim_{x → x₁, x ≠ x₁} ‖M(x; x₁) F(x)‖ = L > 0`. -/
theorem not_tendsto_zero_of_tendsto_deflatedResidual_norm_pos {p σ L : ℝ} (hL : 0 < L)
    {x₁ : E} {F : E → E}
    (hlim : Tendsto (fun x ↦ ‖deflatedResidual p σ x₁ F x‖) (𝓝[≠] x₁) (𝓝 L))
    {s : ℕ → E} (hs_tend : Tendsto s atTop (𝓝 x₁)) (hs_ne : ∀ n, s n ≠ x₁) :
    ¬ Tendsto (fun n ↦ ‖deflatedResidual p σ x₁ F (s n)‖) atTop (𝓝 0) := by
  refine not_tendsto_zero_of_eventually_deflatedResidual_norm_ge
    ⟨L / 2, half_pos hL, ?_⟩ hs_tend hs_ne
  exact (hlim.eventually (Ioi_mem_nhds (half_lt_self hL))).mono fun _ hx ↦ le_of_lt hx

end GeneralNormed

/-- Scalar-multiple identity matrix deflation operator `M(x; x₁) = m(x; x₁) • 1` on
`EuclideanSpace ℝ (Fin n)`. -/
def deflationMatrix {n : ℕ} (p σ : ℝ) (x₁ x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  powerDeflation p σ x₁ x • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional expansion of `deflationMatrix`. -/
lemma deflationMatrix_def {n : ℕ} (p σ : ℝ) (x₁ x : EuclideanSpace ℝ (Fin n)) :
    deflationMatrix p σ x₁ x = powerDeflation p σ x₁ x • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Evaluation formula for `deflationMatrix`. -/
@[grind =] lemma deflationMatrix_apply {n : ℕ} (p σ : ℝ) (x₁ x : EuclideanSpace ℝ (Fin n)) :
    deflationMatrix p σ x₁ x = powerDeflation p σ x₁ x • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Matrix-vector multiplication by `deflationMatrix p σ x₁ x` recovers the coordinate vector of
`deflatedResidual p σ x₁ F x`. -/
@[simp] theorem deflationMatrix_mulVec {n : ℕ} (p σ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    deflationMatrix p σ x₁ x *ᵥ (F x).ofLp = (deflatedResidual p σ x₁ F x).ofLp := by
  rw [deflationMatrix_def, deflatedResidual_def, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

/-- Concrete one-dimensional failure of positive-limit root avoidance when the deflation exponent
`p = 1` is smaller than the multiplicity of the double root `x₁ = 0` of `F(y) = y ^ 2`: the
deflated residual norm still tends to `0` along `𝓝[≠] 0`. -/
theorem tendsto_deflatedResidual_zero_of_insufficient_power :
    Tendsto (fun x : ℝ ↦ ‖deflatedResidual 1 1 0 (fun y : ℝ ↦ y ^ 2) x‖) (𝓝[≠] 0) (𝓝 0) := by
  have hev : (fun x : ℝ ↦ ‖‖x‖ + ‖x‖ ^ 2‖) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun x : ℝ ↦ ‖deflatedResidual 1 1 0 (fun y : ℝ ↦ y ^ 2) x‖ := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hsq : x ^ 2 = ‖x‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    rw [deflatedResidual_def, powerDeflation_def, sub_zero, smul_eq_mul, Real.rpow_neg_one, hsq]
    congr 1
    field_simp
  have hcont : Continuous (fun x : ℝ ↦ ‖‖x‖ + ‖x‖ ^ 2‖) :=
    (continuous_norm.add (continuous_norm.pow 2)).norm
  have hlim0 : Tendsto (fun x : ℝ ↦ ‖‖x‖ + ‖x‖ ^ 2‖) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using hcont.tendsto 0
  exact (hlim0.mono_left nhdsWithin_le_nhds).congr' hev

end NonlinearSystemDeflation

/-! ### 3. Minimum-Distance Constraint Equivalences and Slack Divergence -/

section DistanceConstraint

variable {E : Type*} [NormedAddCommGroup E]

/-- For `p > 0` and `σ < y`, the extended-real deflation constraint `m(x; x₁) ≤ y` is equivalent
to the power minimum-distance bound `(y - σ)⁻¹ ≤ ‖x - x₁‖ ^ p`. -/
theorem powerDeflationExt_le_iff_pow_ge {p σ y : ℝ} (hp : 0 < p) (hσy : σ < y) (x₁ x : E) :
    powerDeflationExt p σ x₁ x ≤ (y : EReal) ↔ (y - σ)⁻¹ ≤ ‖x - x₁‖ ^ p := by
  have hyσ : 0 < y - σ := sub_pos.mpr hσy
  rw [powerDeflationExt_le_coe_iff]
  constructor
  · rintro ⟨hx, hle⟩
    rw [powerDeflation_def] at hle
    have hnorm : 0 < ‖x - x₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have hle' : (‖x - x₁‖ ^ p)⁻¹ ≤ y - σ := by rw [← Real.rpow_neg hnorm.le]; linarith
    exact (inv_le_comm₀ hyσ (Real.rpow_pos_of_pos hnorm p)).mpr hle'
  · intro hge
    have hpow_pos : 0 < ‖x - x₁‖ ^ p := lt_of_lt_of_le (inv_pos.mpr hyσ) hge
    have hnorm_pos : 0 < ‖x - x₁‖ := by
      by_contra h; push Not at h
      have h0 : ‖x - x₁‖ = 0 := le_antisymm h (norm_nonneg _)
      rw [h0, Real.zero_rpow hp.ne'] at hpow_pos
      exact lt_irrefl 0 hpow_pos
    refine ⟨sub_ne_zero.mp (norm_pos_iff.mp hnorm_pos), ?_⟩
    rw [powerDeflation_def, Real.rpow_neg hnorm_pos.le]
    linarith [(inv_le_comm₀ hyσ hpow_pos).mp hge]

/-- For `p > 0` and `σ < M`, the strict deflation constraint `m(x; x₁) < M` is equivalent to the
strict power minimum-distance bound `(M - σ)⁻¹ < ‖x - x₁‖ ^ p`. -/
theorem powerDeflationExt_lt_iff_pow_gt {p σ M : ℝ} (hp : 0 < p) (hσM : σ < M) (x₁ x : E) :
    powerDeflationExt p σ x₁ x < (M : EReal) ↔ (M - σ)⁻¹ < ‖x - x₁‖ ^ p := by
  have hMσ : 0 < M - σ := sub_pos.mpr hσM
  rw [powerDeflationExt_lt_coe_iff]
  constructor
  · rintro ⟨hx, hlt⟩
    rw [powerDeflation_def] at hlt
    have hnorm : 0 < ‖x - x₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have hlt' : (‖x - x₁‖ ^ p)⁻¹ < M - σ := by rw [← Real.rpow_neg hnorm.le]; linarith
    exact (inv_lt_comm₀ hMσ (Real.rpow_pos_of_pos hnorm p)).mpr hlt'
  · intro hgt
    have hpow_pos : 0 < ‖x - x₁‖ ^ p := lt_trans (inv_pos.mpr hMσ) hgt
    have hnorm_pos : 0 < ‖x - x₁‖ := by
      by_contra h; push Not at h
      have h0 : ‖x - x₁‖ = 0 := le_antisymm h (norm_nonneg _)
      rw [h0, Real.zero_rpow hp.ne'] at hpow_pos
      exact lt_irrefl 0 hpow_pos
    refine ⟨sub_ne_zero.mp (norm_pos_iff.mp hnorm_pos), ?_⟩
    rw [powerDeflation_def, Real.rpow_neg hnorm_pos.le]
    linarith [(inv_lt_comm₀ hMσ hpow_pos).mp hgt]

/-- For `p > 0` and `σ < y`, the extended-real deflation constraint `m(x; x₁) ≤ y` is equivalent
to the direct minimum-distance bound `(y - σ) ^ (-p⁻¹) ≤ ‖x - x₁‖`. -/
theorem powerDeflationExt_le_iff_dist_ge {p σ y : ℝ} (hp : 0 < p) (hσy : σ < y) (x₁ x : E) :
    powerDeflationExt p σ x₁ x ≤ (y : EReal) ↔ (y - σ) ^ (-p⁻¹) ≤ ‖x - x₁‖ := by
  have hyσ : 0 < y - σ := sub_pos.mpr hσy
  rw [powerDeflationExt_le_iff_pow_ge hp hσy]
  have hrhs : (y - σ) ^ (-p⁻¹) = ((y - σ)⁻¹) ^ p⁻¹ := by
    rw [Real.rpow_neg hyσ.le, Real.inv_rpow hyσ.le]
  rw [hrhs]
  exact (Real.rpow_inv_le_iff_of_pos (inv_nonneg.mpr hyσ.le) (norm_nonneg (x - x₁)) hp).symm

/-- If a sequence of iterates `s n` converges to the deflated root `x₁` while remaining feasible
for the extended-real deflation constraint `powerDeflationExt p σ x₁ (s n) ≤ y n` with `p > 0`,
then the slack sequence `y n` diverges to `+∞`. -/
theorem tendsto_slack_atTop_of_tendsto_root {p σ : ℝ} (hp : 0 < p) {x₁ : E}
    {s : ℕ → E} {y : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 x₁))
    (hfeas : ∀ n, powerDeflationExt p σ x₁ (s n) ≤ (y n : EReal)) :
    Tendsto y atTop atTop := by
  have hs_ne : ∀ n, s n ≠ x₁ := fun n ↦
    ((powerDeflationExt_le_coe_iff p σ (y n) x₁ (s n)).mp (hfeas n)).1
  have hs_le : ∀ n, powerDeflation p σ x₁ (s n) ≤ y n := fun n ↦
    ((powerDeflationExt_le_coe_iff p σ (y n) x₁ (s n)).mp (hfeas n)).2
  have hs_within : Tendsto s atTop (𝓝[≠] x₁) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs
      (Filter.Eventually.of_forall hs_ne)
  exact tendsto_atTop_mono hs_le
    ((tendsto_powerDeflation_nhdsWithin_atTop hp σ x₁).comp hs_within)

end DistanceConstraint

/-! ### 4. Concrete `EuclideanSpace ℝ (Fin 2)` Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness for `powerDeflationExt`: for `x₁ = (0, 0)`,
`x = (3, 4)` (norm `5`), `p = 2`, `σ = 1`, we have `powerDeflationExt 2 1 x₁ x = ↑(26 / 25)`
while `powerDeflationExt 2 1 x₁ x₁ = ⊤`. -/
theorem witness_powerDeflationExt_fin2 :
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    powerDeflationExt 2 1 x₁ x₁ = ⊤ ∧
      powerDeflationExt 2 1 x₁ x = ((26 / 25 : ℝ) : EReal) ∧
      powerDeflationExt 2 1 x₁ x ≤ ((2 : ℝ) : EReal) := by
  intro x₁ x
  have hnorm : ‖x - x₁‖ = 5 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖(x - x₁) i‖ ^ 2 = 25 := by
      simp [x, x₁, Fin.sum_univ_two]; norm_num
    rw [hsum, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hne : x ≠ x₁ := fun h ↦ by rw [h, sub_self, norm_zero] at hnorm; norm_num at hnorm
  have hval : powerDeflation 2 1 x₁ x = 26 / 25 := by rw [powerDeflation_def, hnorm]; norm_num
  refine ⟨powerDeflationExt_self 2 1 x₁, ?_, ?_⟩
  · rw [powerDeflationExt_apply_ne 2 1 hne, hval]
  · rw [powerDeflationExt_apply_ne 2 1 hne, hval, EReal.coe_le_coe_iff]; norm_num

end NonVacuityWitness

end Papers.arxiv_2201_11926
