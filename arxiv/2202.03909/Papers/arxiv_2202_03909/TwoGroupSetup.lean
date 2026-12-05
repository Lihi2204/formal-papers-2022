module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Gavish, Guy Katriel, "Optimal
   vaccination at high reproductive numbers: sharp transitions and counter-intuitive
   allocations", arXiv:2202.03909 (v1), https://arxiv.org/abs/2202.03909, DOI:
   https://doi.org/10.1098/rspb.2022.1525. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Group SIR Vaccination Setup, Final Size Theory, and Auxiliary Root Analysis

This module formalizes the two-group leaky-vaccine SIR ODE system, the basic and
post-vaccination reproduction numbers $R_0$, $R_{\mathrm{vac}}$, and $R_0^{\mathrm{crit}}$, the
ODE-to-final-size reduction, the two-group final size operator and fixed-point existence and
uniqueness theory, and the auxiliary power-difference function
$g(x) = x - x^\sigma - x^\varepsilon + x^{\sigma\varepsilon}$ with its unique root
$\alpha \in (0, 1)$, from Section 3 and Appendix B of Nir Gavish and Guy Katriel, *"Optimal
vaccination at high reproductive numbers: sharp transitions and counter-intuitive allocations"*
(`arXiv:2202.03909v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2202.03909».SatisfiesTwoGroupSIR`,
  `Papers.«arxiv-2202.03909».twoGroupSIR_conservation`,
  `Papers.«arxiv-2202.03909».twoGroupSIR_finalSize_eq`: two-group leaky-vaccine SIR differential
  system, exact conservation law, and derivation of the final size equation.
- `Papers.«arxiv-2202.03909».twoGroupR0`, `Papers.«arxiv-2202.03909».twoGroupRvac`,
  `Papers.«arxiv-2202.03909».twoGroupR0Crit`: basic reproduction number $R_0$, post-vaccination
  reproduction number $R_{\mathrm{vac}}$, and herd-immunity threshold $R_0^{\mathrm{crit}}$.
- `Papers.«arxiv-2202.03909».twoGroupFSEMap`, `Papers.«arxiv-2202.03909».twoGroupF1`,
  `Papers.«arxiv-2202.03909».twoGroupF2`, `Papers.«arxiv-2202.03909».twoGroupFSEDeriv`:
  two-group final size operator, single-group specializations $f_1, f_2$, and derivative.
- `Papers.«arxiv-2202.03909».twoGroupR1`, `Papers.«arxiv-2202.03909».twoGroupR2`,
  `Papers.«arxiv-2202.03909».twoGroupRCrit`, `Papers.«arxiv-2202.03909».twoGroupFinalSize`,
  `Papers.«arxiv-2202.03909».twoGroupZ1`, `Papers.«arxiv-2202.03909».twoGroupZ2`: epidemic
  threshold parameters and unique positive final sizes in $(0, 1)$.
- `Papers.«arxiv-2202.03909».twoGroup_lemma_bp_i`,
  `Papers.«arxiv-2202.03909».twoGroup_lemma_bp_ii`,
  `Papers.«arxiv-2202.03909».twoGroup_lemma_bp_iii_f1`,
  `Papers.«arxiv-2202.03909».twoGroup_lemma_bp_iii_f2`,
  `Papers.«arxiv-2202.03909».twoGroup_lemma_bp_iv`: fixed-point characterization, sub/super
  comparisons, and threshold ordering $r_1 < r_2$.
- `Papers.«arxiv-2202.03909».twoGroupAuxG`, `Papers.«arxiv-2202.03909».twoGroupAlpha`,
  `Papers.«arxiv-2202.03909».twoGroupKappa`, `Papers.«arxiv-2202.03909».twoGroup_lemma_c2_lt`,
  `Papers.«arxiv-2202.03909».twoGroup_lemma_c2_gt`: auxiliary function $g(x)$, unique root
  $\alpha \in (0, 1)$, $\kappa = \ln(1/\alpha)$, and comparison between $f_1(Z)$ and $f_2(Z)$.

## Source correspondence

- `\label{two-group}`, `\label{s1}`, `\label{SIs1}`: `SatisfiesTwoGroupSIR`,
  `twoGroupSIR_conservation`, `twoGroupSIR_finalSize_eq`
- `\label{dr1}`, `\label{crit}`: `twoGroupR0`, `twoGroupRvac`, `twoGroupR0Crit`,
  `twoGroupRvac_eq_twoGroupR0_mul`, `twoGroupRvac_zero_v_le_one_iff`
- `\label{fsz}`, `\label{SIfsz}`, `\label{f1}`, `\label{f2}`: `twoGroupFSEMap`, `twoGroupF1`,
  `twoGroupF2`
- `\label{bp}`, `\label{ine}`: `twoGroup_lemma_bp_i`, `twoGroup_lemma_bp_ii`,
  `twoGroup_lemma_bp_iii_f1`, `twoGroup_lemma_bp_iii_f2`, `twoGroup_lemma_bp_iv`
- `\label{c2}`, `\label{defg}`, `\label{xse}`, `\label{pg}`: `twoGroupAuxG`, `twoGroupAlpha`,
  `twoGroupKappa`, `twoGroupAlpha_mem_Ioo`, `twoGroupAuxG_twoGroupAlpha`,
  `twoGroupAlpha_unique`, `twoGroupAuxG_neg_of_lt_alpha`, `twoGroupAuxG_pos_of_alpha_lt`,
  `twoGroup_lemma_c2_lt`, `twoGroup_lemma_c2_gt`
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2202_03909

/-! ### Section 1: Two-group SIR ODE system and reproduction numbers -/

/-- The two-group leaky-vaccine SIR differential system with relative susceptibility `σ` for
group 2, transmission rate `β`, recovery rate `γ`, and residual susceptibility factor `ε` for
vaccinated individuals. -/
def SatisfiesTwoGroupSIR (σ β γ ε : ℝ) (S₁ V₁ S₂ V₂ I : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt S₁ (-β * S₁ t * I t) t ∧
    HasDerivAt V₁ (-β * ε * V₁ t * I t) t ∧
    HasDerivAt S₂ (-σ * β * S₂ t * I t) t ∧
    HasDerivAt V₂ (-σ * β * ε * V₂ t * I t) t ∧
    HasDerivAt I (β * (S₁ t + σ * S₂ t + ε * V₁ t + σ * ε * V₂ t) * I t - γ * I t) t

/-- Definitional unfolding lemma for `SatisfiesTwoGroupSIR`. -/
theorem SatisfiesTwoGroupSIR_def (σ β γ ε : ℝ) (S₁ V₁ S₂ V₂ I : ℝ → ℝ) :
    SatisfiesTwoGroupSIR σ β γ ε S₁ V₁ S₂ V₂ I =
      ∀ t : ℝ,
        HasDerivAt S₁ (-β * S₁ t * I t) t ∧
        HasDerivAt V₁ (-β * ε * V₁ t * I t) t ∧
        HasDerivAt S₂ (-σ * β * S₂ t * I t) t ∧
        HasDerivAt V₂ (-σ * β * ε * V₂ t * I t) t ∧
        HasDerivAt I (β * (S₁ t + σ * S₂ t + ε * V₁ t + σ * ε * V₂ t) * I t - γ * I t) t := by
  rfl

theorem SatisfiesTwoGroupSIR_iff (σ β γ ε : ℝ) (S₁ V₁ S₂ V₂ I : ℝ → ℝ) :
    SatisfiesTwoGroupSIR σ β γ ε S₁ V₁ S₂ V₂ I ↔
      ∀ t : ℝ,
        HasDerivAt S₁ (-β * S₁ t * I t) t ∧
        HasDerivAt V₁ (-β * ε * V₁ t * I t) t ∧
        HasDerivAt S₂ (-σ * β * S₂ t * I t) t ∧
        HasDerivAt V₂ (-σ * β * ε * V₂ t * I t) t ∧
        HasDerivAt I (β * (S₁ t + σ * S₂ t + ε * V₁ t + σ * ε * V₂ t) * I t - γ * I t) t :=
  Iff.rfl

/-- The basic reproduction number `R₀ = r * (N₁ + σ * N₂)` of the two-group model in the absence
of vaccination, where `r = β / γ`. -/
def twoGroupR0 (N₁ N₂ σ r : ℝ) : ℝ :=
  r * (N₁ + σ * N₂)

theorem twoGroupR0_def (N₁ N₂ σ r : ℝ) :
    twoGroupR0 N₁ N₂ σ r = r * (N₁ + σ * N₂) := by
  rfl

/-- The post-vaccination reproduction number
`R_vac = r * ((N₁ - v₁) + (N₂ - v₂) * σ + v₁ * ε + v₂ * σ * ε)` of the two-group model under
vaccine allocation `(v₁, v₂)`. -/
def twoGroupRvac (N₁ N₂ σ ε r v₁ v₂ : ℝ) : ℝ :=
  r * ((N₁ - v₁) + (N₂ - v₂) * σ + v₁ * ε + v₂ * σ * ε)

theorem twoGroupRvac_def (N₁ N₂ σ ε r v₁ v₂ : ℝ) :
    twoGroupRvac N₁ N₂ σ ε r v₁ v₂ =
      r * ((N₁ - v₁) + (N₂ - v₂) * σ + v₁ * ε + v₂ * σ * ε) := by
  rfl

/-- The post-vaccination reproduction number factors through the basic reproduction number `R₀`
as `R_vac = R₀ * (1 - (v₁ + v₂ * σ) * (1 - ε) / (N₁ + σ * N₂))`. -/
theorem twoGroupRvac_eq_twoGroupR0_mul {N₁ N₂ σ : ℝ} (hN : N₁ + σ * N₂ ≠ 0)
    (ε r v₁ v₂ : ℝ) :
    twoGroupRvac N₁ N₂ σ ε r v₁ v₂ =
      twoGroupR0 N₁ N₂ σ r * (1 - (v₁ + v₂ * σ) * (1 - ε) / (N₁ + σ * N₂)) := by
  rw [twoGroupRvac_def, twoGroupR0_def]
  calc r * ((N₁ - v₁) + (N₂ - v₂) * σ + v₁ * ε + v₂ * σ * ε)
      = r * ((N₁ + σ * N₂) - (v₁ + v₂ * σ) * (1 - ε)) := by ring
    _ = r * ((N₁ + σ * N₂) * (1 - (v₁ + v₂ * σ) * (1 - ε) / (N₁ + σ * N₂))) := by
        congr 1
        symm
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hN]
    _ = r * (N₁ + σ * N₂) * (1 - (v₁ + v₂ * σ) * (1 - ε) / (N₁ + σ * N₂)) := by ring

/-- For any allocation `(v₁, v₂)` with `v₁ + v₂ = v`, the difference between `R_vac(v₁, v₂)` and
`R_vac(0, v)` equals `r * v₁ * (σ - 1) * (1 - ε)`. -/
theorem twoGroupRvac_sub_twoGroupRvac_zero_v {N₁ N₂ σ ε r v₁ v₂ v : ℝ} (hv : v₁ + v₂ = v) :
    twoGroupRvac N₁ N₂ σ ε r v₁ v₂ - twoGroupRvac N₁ N₂ σ ε r 0 v =
      r * v₁ * (σ - 1) * (1 - ε) := by
  rw [twoGroupRvac_def, twoGroupRvac_def, ← hv]
  ring

/-- Allocating all vaccine to the more susceptible group `(0, v)` minimizes `R_vac` over all
nonnegative allocations `(v₁, v₂)` with `v₁ + v₂ = v` when `r ≥ 0`, `σ ≥ 1`, and `ε ≤ 1`. -/
theorem twoGroupRvac_zero_v_le {N₁ N₂ σ ε r v₁ v₂ v : ℝ}
    (hr : 0 ≤ r) (hσ : 1 ≤ σ) (hε : ε ≤ 1) (hv₁ : 0 ≤ v₁) (hv : v₁ + v₂ = v) :
    twoGroupRvac N₁ N₂ σ ε r 0 v ≤ twoGroupRvac N₁ N₂ σ ε r v₁ v₂ := by
  rw [← sub_nonneg, twoGroupRvac_sub_twoGroupRvac_zero_v hv]
  have hσ' : 0 ≤ σ - 1 := sub_nonneg.mpr hσ
  have hε' : 0 ≤ 1 - ε := sub_nonneg.mpr hε
  positivity

/-- Allocating all vaccine to the more susceptible group `(0, v)` strictly minimizes `R_vac` over
all feasible allocations `(v₁, v₂) ≠ (0, v)` when `r > 0`, `σ > 1`, and `ε < 1`. -/
theorem twoGroupRvac_zero_v_lt {N₁ N₂ σ ε r v₁ v₂ v : ℝ}
    (hr : 0 < r) (hσ : 1 < σ) (hε : ε < 1) (hv₁ : 0 < v₁) (hv : v₁ + v₂ = v) :
    twoGroupRvac N₁ N₂ σ ε r 0 v < twoGroupRvac N₁ N₂ σ ε r v₁ v₂ := by
  rw [← sub_pos, twoGroupRvac_sub_twoGroupRvac_zero_v hv]
  have hσ' : 0 < σ - 1 := sub_pos.mpr hσ
  have hε' : 0 < 1 - ε := sub_pos.mpr hε
  positivity

/-- The critical basic reproduction number
`R₀^crit = (1 - v * σ * (1 - ε) / (N₁ + N₂ * σ))⁻¹` up to which herd immunity can be achieved by
vaccinating group 2. -/
noncomputable def twoGroupR0Crit (N₁ N₂ σ ε v : ℝ) : ℝ :=
  (1 - v * σ * (1 - ε) / (N₁ + N₂ * σ))⁻¹

theorem twoGroupR0Crit_def (N₁ N₂ σ ε v : ℝ) :
    twoGroupR0Crit N₁ N₂ σ ε v = (1 - v * σ * (1 - ε) / (N₁ + N₂ * σ))⁻¹ := by
  rfl

/-- Herd immunity can be achieved by allocating all vaccine to group 2 (`R_vac(0, v) ≤ 1`) if and
only if `R₀ ≤ R₀^crit`. -/
theorem twoGroupRvac_zero_v_le_one_iff {N₁ N₂ σ ε r v : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (_hv₀ : 0 ≤ v) (hv₂ : v ≤ N₂)
    (hσ : 1 < σ) (hε₀ : 0 < ε) :
    twoGroupRvac N₁ N₂ σ ε r 0 v ≤ 1 ↔
      twoGroupR0 N₁ N₂ σ r ≤ twoGroupR0Crit N₁ N₂ σ ε v := by
  have hNσ : 0 < N₁ + N₂ * σ := by positivity
  have hNσ' : N₁ + σ * N₂ ≠ 0 := by linarith
  have hnum : 0 < N₁ + (N₂ - v) * σ + v * σ * ε := by
    have : 0 ≤ N₂ - v := sub_nonneg.mpr hv₂
    positivity
  have hfac : 0 < 1 - v * σ * (1 - ε) / (N₁ + N₂ * σ) := by
    have heq : 1 - v * σ * (1 - ε) / (N₁ + N₂ * σ) =
        (N₁ + (N₂ - v) * σ + v * σ * ε) / (N₁ + N₂ * σ) := by
      field_simp [hNσ.ne']
      ring
    rw [heq]
    exact div_pos hnum hNσ
  have hrv : twoGroupRvac N₁ N₂ σ ε r 0 v =
      twoGroupR0 N₁ N₂ σ r * (1 - v * σ * (1 - ε) / (N₁ + N₂ * σ)) := by
    rw [twoGroupRvac_eq_twoGroupR0_mul hNσ']
    ring_nf
  rw [hrv, twoGroupR0Crit_def, ← one_div, le_div_iff₀ hfac]

/-- Exact mass-conservation and exponential compartment-ratio identities for a solution of the
two-group leaky-vaccine SIR system (`SatisfiesTwoGroupSIR`) with initial values at `t = 0`:
if `R(t)` has derivative `γ * I t` (`R(0) = 0`), then `S₁ t + V₁ t + S₂ t + V₂ t + I t + R t` is
constant, and each susceptible/vaccinated compartment satisfies `X t = X 0 * exp(-c * R t / γ)`. -/
theorem twoGroupSIR_conservation {σ β γ ε : ℝ} (hγ : γ ≠ 0)
    {S₁ V₁ S₂ V₂ I R : ℝ → ℝ}
    (hODE : SatisfiesTwoGroupSIR σ β γ ε S₁ V₁ S₂ V₂ I)
    (hR0 : R 0 = 0) (hRderiv : ∀ t : ℝ, HasDerivAt R (γ * I t) t) (t : ℝ) :
    S₁ t + V₁ t + S₂ t + V₂ t + I t + R t =
      S₁ 0 + V₁ 0 + S₂ 0 + V₂ 0 + I 0 ∧
    S₁ t = S₁ 0 * Real.exp (-(β / γ) * R t) ∧
    V₁ t = V₁ 0 * Real.exp (-ε * (β / γ) * R t) ∧
    S₂ t = S₂ 0 * Real.exp (-σ * (β / γ) * R t) ∧
    V₂ t = V₂ 0 * Real.exp (-σ * ε * (β / γ) * R t) := by
  have hcons : ∀ τ : ℝ, HasDerivAt (fun s => S₁ s + V₁ s + S₂ s + V₂ s + I s + R s) 0 τ := by
    intro τ
    obtain ⟨dS₁, dV₁, dS₂, dV₂, dI⟩ := hODE τ
    have dR := hRderiv τ
    convert ((((dS₁.add dV₁).add dS₂).add dV₂).add dI).add dR using 1
    ring
  have htot : S₁ t + V₁ t + S₂ t + V₂ t + I t + R t =
      S₁ 0 + V₁ 0 + S₂ 0 + V₂ 0 + I 0 := by
    have hconst := is_const_of_deriv_eq_zero
      (fun τ => (hcons τ).differentiableAt)
      (fun τ => (hcons τ).deriv) t 0
    simpa [hR0] using hconst
  have hexp : ∀ (X : ℝ → ℝ) (c : ℝ),
      (∀ τ : ℝ, HasDerivAt X (-c * (β / γ) * γ * X τ * I τ) τ) →
      X t = X 0 * Real.exp (-c * (β / γ) * R t) := by
    intro X c hX
    let φ : ℝ → ℝ := fun τ => X τ * Real.exp (c * (β / γ) * R τ)
    have hφ : ∀ τ : ℝ, HasDerivAt φ 0 τ := by
      intro τ
      have d1 := hX τ
      have d2 : HasDerivAt (fun s => Real.exp (c * (β / γ) * R s))
          (Real.exp (c * (β / γ) * R τ) * (c * (β / γ) * (γ * I τ))) τ := by
        have := ((hRderiv τ).const_mul (c * (β / γ))).exp
        simpa [mul_assoc] using this
      convert d1.mul d2 using 1
      field_simp [hγ]
      ring
    have hconst := is_const_of_deriv_eq_zero
      (fun τ => (hφ τ).differentiableAt)
      (fun τ => (hφ τ).deriv) t 0
    have heq : X t * Real.exp (c * (β / γ) * R t) = X 0 := by
      simpa [φ, hR0] using hconst
    calc X t = (X t * Real.exp (c * (β / γ) * R t)) * Real.exp (-c * (β / γ) * R t) := by
          rw [mul_assoc, ← Real.exp_add]
          simp
      _ = X 0 * Real.exp (-c * (β / γ) * R t) := by rw [heq]
  refine ⟨htot, ?_, ?_, ?_, ?_⟩
  · simpa [neg_mul] using hexp S₁ 1 fun τ => by
      convert (hODE τ).1 using 1
      field_simp [hγ]
  · refine hexp V₁ ε fun τ => ?_
    convert (hODE τ).2.1 using 1
    field_simp [hγ]
  · refine hexp S₂ σ fun τ => ?_
    convert (hODE τ).2.2.1 using 1
    field_simp [hγ]
  · simpa [neg_mul, mul_assoc] using hexp V₂ (σ * ε) fun τ => by
      convert (hODE τ).2.2.2.1 using 1
      field_simp [hγ]

/-! ### Section 2: Final size equation, single-group maps, and general fixed-point theory -/

/-- The left-hand side of the two-group final size equation:
`1 - (N₁ - v₁) e^{-r Z} - (N₂ - v₂) e^{-σ r Z} - v₁ e^{-ε r Z} - v₂ e^{-σ ε r Z}`. -/
noncomputable def twoGroupFSEMap (N₁ N₂ σ ε r v₁ v₂ Z : ℝ) : ℝ :=
  1 - (N₁ - v₁) * Real.exp (-r * Z) - (N₂ - v₂) * Real.exp (-σ * r * Z) -
    v₁ * Real.exp (-ε * r * Z) - v₂ * Real.exp (-σ * ε * r * Z)

theorem twoGroupFSEMap_def (N₁ N₂ σ ε r v₁ v₂ Z : ℝ) :
    twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ Z =
      1 - (N₁ - v₁) * Real.exp (-r * Z) - (N₂ - v₂) * Real.exp (-σ * r * Z) -
        v₁ * Real.exp (-ε * r * Z) - v₂ * Real.exp (-σ * ε * r * Z) := by
  rfl

/-- ODE-to-final-size reduction in the small-seed limit `I₁₀, I₂₀ → 0`: for any family of
normalized two-group SIR trajectories (`N₁ + N₂ = 1`, `S₁ m 0 = N₁ - v₁ - I₁₀ m`, `V₁ m 0 = v₁`,
`S₂ m 0 = N₂ - v₂ - I₂₀ m`, `V₂ m 0 = v₂`, `I m 0 = I₁₀ m + I₂₀ m`, `R m 0 = 0`) along a
nontrivial filter `l` with `I m t → 0` and `R m t → Z_seq m` as `t → ∞`, `I₁₀ m → 0`,
`I₂₀ m → 0`, and `Z_seq m → Z` along `l`, the limiting epidemic final size `Z` satisfies
`twoGroupFSEMap N₁ N₂ σ ε (β / γ) v₁ v₂ Z = Z`. -/
theorem twoGroupSIR_finalSize_eq {N₁ N₂ σ β γ ε v₁ v₂ Z : ℝ}
    {ι : Type*} {l : Filter ι} [l.NeBot]
    (hγ : γ ≠ 0) (hN : N₁ + N₂ = 1)
    {S₁ V₁ S₂ V₂ I R : ι → ℝ → ℝ} {I₁₀ I₂₀ Z_seq : ι → ℝ}
    (hODE : ∀ᶠ m in l, SatisfiesTwoGroupSIR σ β γ ε (S₁ m) (V₁ m) (S₂ m) (V₂ m) (I m))
    (hS₁0 : ∀ᶠ m in l, S₁ m 0 = N₁ - v₁ - I₁₀ m)
    (hV₁0 : ∀ᶠ m in l, V₁ m 0 = v₁)
    (hS₂0 : ∀ᶠ m in l, S₂ m 0 = N₂ - v₂ - I₂₀ m)
    (hV₂0 : ∀ᶠ m in l, V₂ m 0 = v₂)
    (hI0 : ∀ᶠ m in l, I m 0 = I₁₀ m + I₂₀ m)
    (hR0 : ∀ᶠ m in l, R m 0 = 0)
    (hRderiv : ∀ᶠ m in l, ∀ t : ℝ, HasDerivAt (R m) (γ * I m t) t)
    (hI_lim : ∀ᶠ m in l, Tendsto (I m) atTop (𝓝 0))
    (hR_lim : ∀ᶠ m in l, Tendsto (R m) atTop (𝓝 (Z_seq m)))
    (hI₁0_lim : Tendsto I₁₀ l (𝓝 0))
    (hI₂0_lim : Tendsto I₂₀ l (𝓝 0))
    (hZ_lim : Tendsto Z_seq l (𝓝 Z)) :
    twoGroupFSEMap N₁ N₂ σ ε (β / γ) v₁ v₂ Z = Z := by
  have hcont : Continuous (twoGroupFSEMap N₁ N₂ σ ε (β / γ) v₁ v₂) := by
    unfold twoGroupFSEMap
    fun_prop
  have hseq : ∀ᶠ m in l,
      Z_seq m = twoGroupFSEMap N₁ N₂ σ ε (β / γ) v₁ v₂ (Z_seq m) +
        I₁₀ m * Real.exp (-(β / γ) * Z_seq m) +
        I₂₀ m * Real.exp (-σ * (β / γ) * Z_seq m) := by
    filter_upwards [hODE, hS₁0, hV₁0, hS₂0, hV₂0, hI0, hR0, hRderiv, hI_lim, hR_lim] with
      m hmODE hmS₁ hmV₁ hmS₂ hmV₂ hmI hmR0 hmRderiv hmI_lim hmR_lim
    have hcons : ∀ t : ℝ,
        R m t = twoGroupFSEMap N₁ N₂ σ ε (β / γ) v₁ v₂ (R m t) +
          I₁₀ m * Real.exp (-(β / γ) * R m t) +
          I₂₀ m * Real.exp (-σ * (β / γ) * R m t) - I m t := by
      intro t
      obtain ⟨htot, eS₁, eV₁, eS₂, eV₂⟩ := twoGroupSIR_conservation hγ hmODE hmR0 hmRderiv t
      rw [hmS₁, sub_mul] at eS₁
      rw [hmV₁] at eV₁
      rw [hmS₂, sub_mul] at eS₂
      rw [hmV₂] at eV₂
      rw [hmS₁, hmV₁, hmS₂, hmV₂, hmI] at htot
      rw [twoGroupFSEMap_def]
      linarith
    have hrhs : Tendsto (fun t =>
        twoGroupFSEMap N₁ N₂ σ ε (β / γ) v₁ v₂ (R m t) +
          I₁₀ m * Real.exp (-(β / γ) * R m t) +
          I₂₀ m * Real.exp (-σ * (β / γ) * R m t) - I m t)
        atTop (𝓝 (twoGroupFSEMap N₁ N₂ σ ε (β / γ) v₁ v₂ (Z_seq m) +
          I₁₀ m * Real.exp (-(β / γ) * Z_seq m) +
          I₂₀ m * Real.exp (-σ * (β / γ) * Z_seq m))) := by
      have hc : Continuous (fun z =>
          twoGroupFSEMap N₁ N₂ σ ε (β / γ) v₁ v₂ z +
            I₁₀ m * Real.exp (-(β / γ) * z) + I₂₀ m * Real.exp (-σ * (β / γ) * z)) := by
        unfold twoGroupFSEMap
        fun_prop
      simpa [sub_zero] using ((hc.tendsto _).comp hmR_lim).sub hmI_lim
    exact tendsto_nhds_unique (hmR_lim.congr hcons) hrhs
  have hlim_rhs : Tendsto (fun m =>
      twoGroupFSEMap N₁ N₂ σ ε (β / γ) v₁ v₂ (Z_seq m) +
        I₁₀ m * Real.exp (-(β / γ) * Z_seq m) +
        I₂₀ m * Real.exp (-σ * (β / γ) * Z_seq m))
      l (𝓝 (twoGroupFSEMap N₁ N₂ σ ε (β / γ) v₁ v₂ Z)) := by
    have e1 := (Real.continuous_exp.tendsto _).comp
      (tendsto_const_nhds (x := -(β / γ)) |>.mul hZ_lim)
    have e2 := (Real.continuous_exp.tendsto _).comp
      (tendsto_const_nhds (x := -σ * (β / γ)) |>.mul hZ_lim)
    simpa [zero_mul, add_zero] using
      (((hcont.tendsto _).comp hZ_lim).add (hI₁0_lim.mul e1)).add (hI₂0_lim.mul e2)
  exact (tendsto_nhds_unique hZ_lim (hlim_rhs.congr' (hseq.mono fun _ h => h.symm))).symm

/-- The single-group final size function `f₁(Z)` when all vaccine `v` is allocated to group 1
(`v₁ = v, v₂ = 0`). -/
noncomputable def twoGroupF1 (N₁ N₂ σ ε v r Z : ℝ) : ℝ :=
  1 - (N₁ - v) * Real.exp (-r * Z) - N₂ * Real.exp (-σ * r * Z) -
    v * Real.exp (-ε * r * Z)

theorem twoGroupF1_def (N₁ N₂ σ ε v r Z : ℝ) :
    twoGroupF1 N₁ N₂ σ ε v r Z =
      1 - (N₁ - v) * Real.exp (-r * Z) - N₂ * Real.exp (-σ * r * Z) -
        v * Real.exp (-ε * r * Z) := by
  rfl

/-- The single-group final size function `f₂(Z)` when all vaccine `v` is allocated to group 2
(`v₁ = 0, v₂ = v`). -/
noncomputable def twoGroupF2 (N₁ N₂ σ ε v r Z : ℝ) : ℝ :=
  1 - N₁ * Real.exp (-r * Z) - (N₂ - v) * Real.exp (-σ * r * Z) -
    v * Real.exp (-σ * ε * r * Z)

theorem twoGroupF2_def (N₁ N₂ σ ε v r Z : ℝ) :
    twoGroupF2 N₁ N₂ σ ε v r Z =
      1 - N₁ * Real.exp (-r * Z) - (N₂ - v) * Real.exp (-σ * r * Z) -
        v * Real.exp (-σ * ε * r * Z) := by
  rfl

@[simp]
theorem twoGroupFSEMap_v_zero (N₁ N₂ σ ε r v Z : ℝ) :
    twoGroupFSEMap N₁ N₂ σ ε r v 0 Z = twoGroupF1 N₁ N₂ σ ε v r Z := by
  simp [twoGroupFSEMap_def, twoGroupF1_def]

@[simp]
theorem twoGroupFSEMap_zero_v (N₁ N₂ σ ε r v Z : ℝ) :
    twoGroupFSEMap N₁ N₂ σ ε r 0 v Z = twoGroupF2 N₁ N₂ σ ε v r Z := by
  simp [twoGroupFSEMap_def, twoGroupF2_def]

/-- Critical parameter `r₁ = ((N₁ - v) + σ * N₂ + ε * v)⁻¹` above which `f₁(Z) = Z` has a unique
solution in `(0, 1)`. -/
noncomputable def twoGroupR1 (N₁ N₂ σ ε v : ℝ) : ℝ :=
  ((N₁ - v) + σ * N₂ + ε * v)⁻¹

theorem twoGroupR1_def (N₁ N₂ σ ε v : ℝ) :
    twoGroupR1 N₁ N₂ σ ε v = ((N₁ - v) + σ * N₂ + ε * v)⁻¹ := by
  rfl

/-- Critical parameter `r₂ = (N₁ + σ * (N₂ - v) + σ * ε * v)⁻¹` above which `f₂(Z) = Z` has a
unique solution in `(0, 1)`. -/
noncomputable def twoGroupR2 (N₁ N₂ σ ε v : ℝ) : ℝ :=
  (N₁ + σ * (N₂ - v) + σ * ε * v)⁻¹

theorem twoGroupR2_def (N₁ N₂ σ ε v : ℝ) :
    twoGroupR2 N₁ N₂ σ ε v = (N₁ + σ * (N₂ - v) + σ * ε * v)⁻¹ := by
  rfl

/-- General critical parameter
`r_crit(v₁, v₂) = ((N₁ - v₁) + σ * (N₂ - v₂) + ε * v₁ + σ * ε * v₂)⁻¹`
above which the two-group final size equation has a unique solution in `(0, 1)`. -/
noncomputable def twoGroupRCrit (N₁ N₂ σ ε v₁ v₂ : ℝ) : ℝ :=
  ((N₁ - v₁) + σ * (N₂ - v₂) + ε * v₁ + σ * ε * v₂)⁻¹

theorem twoGroupRCrit_def (N₁ N₂ σ ε v₁ v₂ : ℝ) :
    twoGroupRCrit N₁ N₂ σ ε v₁ v₂ =
      ((N₁ - v₁) + σ * (N₂ - v₂) + ε * v₁ + σ * ε * v₂)⁻¹ := by
  rfl

@[simp]
theorem twoGroupRCrit_v_zero (N₁ N₂ σ ε v : ℝ) :
    twoGroupRCrit N₁ N₂ σ ε v 0 = twoGroupR1 N₁ N₂ σ ε v := by
  simp [twoGroupRCrit_def, twoGroupR1_def]

@[simp]
theorem twoGroupRCrit_zero_v (N₁ N₂ σ ε v : ℝ) :
    twoGroupRCrit N₁ N₂ σ ε 0 v = twoGroupR2 N₁ N₂ σ ε v := by
  simp [twoGroupRCrit_def, twoGroupR2_def]

/-- Relation between `R₀^crit` and `r₂`: `R₀^crit = (N₁ + σ * N₂) * r₂`. -/
theorem twoGroupR0Crit_eq_mul_twoGroupR2 {N₁ N₂ σ : ℝ} (hN : N₁ + σ * N₂ ≠ 0) (ε v : ℝ) :
    twoGroupR0Crit N₁ N₂ σ ε v = (N₁ + σ * N₂) * twoGroupR2 N₁ N₂ σ ε v := by
  rw [twoGroupR0Crit_def, twoGroupR2_def]
  have hN' : N₁ + N₂ * σ ≠ 0 := by
    rw [mul_comm]
    exact hN
  have heq : 1 - v * σ * (1 - ε) / (N₁ + N₂ * σ) =
      (N₁ + σ * (N₂ - v) + σ * ε * v) / (N₁ + σ * N₂) := by
    field_simp [hN, hN']
    ring
  rw [heq, inv_div, div_eq_mul_inv]

/-- Equivalence between `R₀ > R₀^crit` and `r > r₂` when `N₁ + σ * N₂ > 0`. -/
theorem twoGroupR0Crit_lt_twoGroupR0_iff {N₁ N₂ σ : ℝ} (hN : 0 < N₁ + σ * N₂) (ε v r : ℝ) :
    twoGroupR0Crit N₁ N₂ σ ε v < twoGroupR0 N₁ N₂ σ r ↔
      twoGroupR2 N₁ N₂ σ ε v < r := by
  rw [twoGroupR0Crit_eq_mul_twoGroupR2 hN.ne', twoGroupR0_def, mul_comm r,
    mul_lt_mul_iff_right₀ hN]

/-- The Z-derivative of `twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂`. -/
noncomputable def twoGroupFSEDeriv (N₁ N₂ σ ε r v₁ v₂ Z : ℝ) : ℝ :=
  (N₁ - v₁) * r * Real.exp (-r * Z) + (N₂ - v₂) * (σ * r) * Real.exp (-σ * r * Z) +
    v₁ * (ε * r) * Real.exp (-ε * r * Z) + v₂ * (σ * ε * r) * Real.exp (-σ * ε * r * Z)

theorem twoGroupFSEDeriv_def (N₁ N₂ σ ε r v₁ v₂ Z : ℝ) :
    twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂ Z =
      (N₁ - v₁) * r * Real.exp (-r * Z) + (N₂ - v₂) * (σ * r) * Real.exp (-σ * r * Z) +
        v₁ * (ε * r) * Real.exp (-ε * r * Z) + v₂ * (σ * ε * r) * Real.exp (-σ * ε * r * Z) := by
  rfl

/-- Derivative of `twoGroupFSEMap` with respect to `Z`. -/
theorem hasDerivAt_twoGroupFSEMap (N₁ N₂ σ ε r v₁ v₂ Z : ℝ) :
    HasDerivAt (twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂)
      (twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂ Z) Z := by
  have h1 : HasDerivAt (fun z : ℝ => (N₁ - v₁) * Real.exp (-r * z))
      ((N₁ - v₁) * (Real.exp (-r * Z) * (-r))) Z := by
    have := (((hasDerivAt_id Z).const_mul (-r)).exp).const_mul (N₁ - v₁)
    simpa [id_eq, mul_one] using this
  have h2 : HasDerivAt (fun z : ℝ => (N₂ - v₂) * Real.exp (-σ * r * z))
      ((N₂ - v₂) * (Real.exp (-σ * r * Z) * (-σ * r))) Z := by
    have := (((hasDerivAt_id Z).const_mul (-σ * r)).exp).const_mul (N₂ - v₂)
    simpa [id_eq, mul_one] using this
  have h3 : HasDerivAt (fun z : ℝ => v₁ * Real.exp (-ε * r * z))
      (v₁ * (Real.exp (-ε * r * Z) * (-ε * r))) Z := by
    have := (((hasDerivAt_id Z).const_mul (-ε * r)).exp).const_mul v₁
    simpa [id_eq, mul_one] using this
  have h4 : HasDerivAt (fun z : ℝ => v₂ * Real.exp (-σ * ε * r * z))
      (v₂ * (Real.exp (-σ * ε * r * Z) * (-σ * ε * r))) Z := by
    have := (((hasDerivAt_id Z).const_mul (-σ * ε * r)).exp).const_mul v₂
    simpa [id_eq, mul_one] using this
  have htot := ((((hasDerivAt_const Z (1 : ℝ)).sub h1).sub h2).sub h3).sub h4
  convert htot using 1
  · ext z
    simp [twoGroupFSEMap_def]
  · unfold twoGroupFSEDeriv
    ring

private theorem strictAnti_twoGroupFSEDeriv {N₁ N₂ σ ε r v₁ v₂ : ℝ}
    (hN : N₁ + N₂ = 1) (hv₁0 : 0 ≤ v₁) (hv₁N : v₁ ≤ N₁) (hv₂0 : 0 ≤ v₂) (hv₂N : v₂ ≤ N₂)
    (hσ : 1 < σ) (hε : 0 < ε) (hr : 0 < r) :
    StrictAnti (twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂) := by
  intro z₁ z₂ hz
  unfold twoGroupFSEDeriv
  have ha₁ : 0 ≤ N₁ - v₁ := sub_nonneg.mpr hv₁N
  have ha₂ : 0 ≤ N₂ - v₂ := sub_nonneg.mpr hv₂N
  have hc₂ : 0 < σ * r := by positivity
  have hc₃ : 0 < ε * r := by positivity
  have hc₄ : 0 < σ * ε * r := by positivity
  have he₁ : Real.exp (-r * z₂) < Real.exp (-r * z₁) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have he₂ : Real.exp (-σ * r * z₂) < Real.exp (-σ * r * z₁) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have he₃ : Real.exp (-ε * r * z₂) < Real.exp (-ε * r * z₁) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have he₄ : Real.exp (-σ * ε * r * z₂) < Real.exp (-σ * ε * r * z₁) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hle₁ : (N₁ - v₁) * r * Real.exp (-r * z₂) ≤ (N₁ - v₁) * r * Real.exp (-r * z₁) :=
    mul_le_mul_of_nonneg_left he₁.le (by positivity)
  have hle₂ : (N₂ - v₂) * (σ * r) * Real.exp (-σ * r * z₂) ≤
      (N₂ - v₂) * (σ * r) * Real.exp (-σ * r * z₁) :=
    mul_le_mul_of_nonneg_left he₂.le (by positivity)
  have hle₃ : v₁ * (ε * r) * Real.exp (-ε * r * z₂) ≤
      v₁ * (ε * r) * Real.exp (-ε * r * z₁) :=
    mul_le_mul_of_nonneg_left he₃.le (by positivity)
  have hle₄ : v₂ * (σ * ε * r) * Real.exp (-σ * ε * r * z₂) ≤
      v₂ * (σ * ε * r) * Real.exp (-σ * ε * r * z₁) :=
    mul_le_mul_of_nonneg_left he₄.le (by positivity)
  rcases lt_or_eq_of_le ha₁ with ha₁' | ha₁'
  · have hlt₁ : (N₁ - v₁) * r * Real.exp (-r * z₂) < (N₁ - v₁) * r * Real.exp (-r * z₁) :=
      mul_lt_mul_of_pos_left he₁ (by positivity)
    linarith
  · rcases lt_or_eq_of_le ha₂ with ha₂' | ha₂'
    · have hlt₂ : (N₂ - v₂) * (σ * r) * Real.exp (-σ * r * z₂) <
          (N₂ - v₂) * (σ * r) * Real.exp (-σ * r * z₁) :=
        mul_lt_mul_of_pos_left he₂ (by positivity)
      linarith
    · rcases lt_or_eq_of_le hv₁0 with hv₁' | hv₁'
      · have hlt₃ : v₁ * (ε * r) * Real.exp (-ε * r * z₂) <
            v₁ * (ε * r) * Real.exp (-ε * r * z₁) :=
          mul_lt_mul_of_pos_left he₃ (by positivity)
        linarith
      · have hv₂' : 0 < v₂ := by linarith
        have hlt₄ : v₂ * (σ * ε * r) * Real.exp (-σ * ε * r * z₂) <
            v₂ * (σ * ε * r) * Real.exp (-σ * ε * r * z₁) :=
          mul_lt_mul_of_pos_left he₄ (by positivity)
        linarith

private theorem twoGroupRCrit_inv_pos {N₁ N₂ σ ε v₁ v₂ : ℝ}
    (hN : N₁ + N₂ = 1) (hv₁0 : 0 ≤ v₁) (hv₁N : v₁ ≤ N₁) (hv₂0 : 0 ≤ v₂) (hv₂N : v₂ ≤ N₂)
    (hσ : 1 < σ) (hε : 0 < ε) :
    0 < (N₁ - v₁) + σ * (N₂ - v₂) + ε * v₁ + σ * ε * v₂ := by
  have ha₁ : 0 ≤ N₁ - v₁ := sub_nonneg.mpr hv₁N
  have ha₂ : 0 ≤ N₂ - v₂ := sub_nonneg.mpr hv₂N
  rcases lt_or_eq_of_le ha₁ with ha₁' | ha₁'
  · positivity
  · rcases lt_or_eq_of_le ha₂ with ha₂' | ha₂'
    · positivity
    · rcases lt_or_eq_of_le hv₁0 with hv₁' | hv₁'
      · positivity
      · have : 0 < v₂ := by linarith
        positivity

private theorem twoGroupFSEDeriv_zero (N₁ N₂ σ ε r v₁ v₂ : ℝ) :
    twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂ 0 =
      r * ((N₁ - v₁) + σ * (N₂ - v₂) + ε * v₁ + σ * ε * v₂) := by
  unfold twoGroupFSEDeriv
  simp
  ring

private theorem twoGroupFSEMap_zero {N₁ N₂ : ℝ} (hN : N₁ + N₂ = 1) (σ ε r v₁ v₂ : ℝ) :
    twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ 0 = 0 := by
  rw [twoGroupFSEMap_def]
  simp
  linarith

private theorem twoGroupFSEMap_one_lt_one {N₁ N₂ σ ε r v₁ v₂ : ℝ}
    (hN : N₁ + N₂ = 1) (hv₁0 : 0 ≤ v₁) (hv₁N : v₁ ≤ N₁) (hv₂0 : 0 ≤ v₂) (hv₂N : v₂ ≤ N₂) :
    twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ 1 < 1 := by
  rw [twoGroupFSEMap_def]
  have ha₁ : 0 ≤ N₁ - v₁ := sub_nonneg.mpr hv₁N
  have ha₂ : 0 ≤ N₂ - v₂ := sub_nonneg.mpr hv₂N
  have he₁ : 0 < Real.exp (-r * 1) := Real.exp_pos _
  have he₂ : 0 < Real.exp (-σ * r * 1) := Real.exp_pos _
  have he₃ : 0 < Real.exp (-ε * r * 1) := Real.exp_pos _
  have he₄ : 0 < Real.exp (-σ * ε * r * 1) := Real.exp_pos _
  have hpos : 0 < (N₁ - v₁) * Real.exp (-r * 1) + (N₂ - v₂) * Real.exp (-σ * r * 1) +
      v₁ * Real.exp (-ε * r * 1) + v₂ * Real.exp (-σ * ε * r * 1) := by
    rcases lt_or_eq_of_le ha₁ with ha₁' | ha₁'
    · positivity
    · rcases lt_or_eq_of_le ha₂ with ha₂' | ha₂'
      · positivity
      · rcases lt_or_eq_of_le hv₁0 with hv₁' | hv₁'
        · positivity
        · have : 0 < v₂ := by linarith
          positivity
  linarith

private theorem twoGroupFSEMap_deriv_lt_slope_lt_deriv_zero {N₁ N₂ σ ε r v₁ v₂ Z : ℝ}
    (hN : N₁ + N₂ = 1) (hv₁0 : 0 ≤ v₁) (hv₁N : v₁ ≤ N₁) (hv₂0 : 0 ≤ v₂) (hv₂N : v₂ ≤ N₂)
    (hσ : 1 < σ) (hε : 0 < ε) (hr : 0 < r) (hZ : 0 < Z) :
    twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂ Z - 1 <
        (twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ Z - Z) / Z ∧
      (twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ Z - Z) / Z <
        twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂ 0 - 1 := by
  let h : ℝ → ℝ := fun z => twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ z - z
  let h' : ℝ → ℝ := fun z => twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂ z - 1
  have hh : ∀ z, HasDerivAt h (h' z) z := fun z =>
    (hasDerivAt_twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ z).sub (hasDerivAt_id z)
  have hcont : ContinuousOn h (Icc 0 Z) :=
    fun z _ => (hh z).continuousAt.continuousWithinAt
  have hdiff : ∀ z ∈ Ioo 0 Z, HasDerivAt h (h' z) z := fun z _ => hh z
  obtain ⟨ξ, ⟨hξ₀, hξZ⟩, hMVT⟩ := exists_hasDerivAt_eq_slope h h' hZ hcont hdiff
  have hh0 : h 0 = 0 := by
    dsimp [h]
    simp only [twoGroupFSEMap_def, mul_zero, Real.exp_zero, mul_one, sub_zero]
    linarith
  rw [hh0, sub_zero, sub_zero] at hMVT
  have hanti := strictAnti_twoGroupFSEDeriv hN hv₁0 hv₁N hv₂0 hv₂N hσ hε hr
  have hlt1 : h' Z < h' ξ := sub_lt_sub_right (hanti hξZ) 1
  have hlt2 : h' ξ < h' 0 := sub_lt_sub_right (hanti hξ₀) 1
  rw [hMVT] at hlt1 hlt2
  exact ⟨hlt1, hlt2⟩

private theorem twoGroupFSEMap_lt_self_of_le_rCrit {N₁ N₂ σ ε r v₁ v₂ Z : ℝ}
    (hN : N₁ + N₂ = 1) (hv₁0 : 0 ≤ v₁) (hv₁N : v₁ ≤ N₁) (hv₂0 : 0 ≤ v₂) (hv₂N : v₂ ≤ N₂)
    (hσ : 1 < σ) (hε : 0 < ε) (hr₀ : 0 < r)
    (hr : r ≤ twoGroupRCrit N₁ N₂ σ ε v₁ v₂) (hZ : 0 < Z) :
    twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ Z < Z := by
  have hden := twoGroupRCrit_inv_pos hN hv₁0 hv₁N hv₂0 hv₂N hσ hε
  rw [twoGroupRCrit_def, ← one_div, le_div_iff₀ hden] at hr
  have hd0 : twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂ 0 - 1 ≤ 0 := by
    rw [twoGroupFSEDeriv_zero]
    linarith
  have hsl := (twoGroupFSEMap_deriv_lt_slope_lt_deriv_zero
    hN hv₁0 hv₁N hv₂0 hv₂N hσ hε hr₀ hZ).2
  have hneg : (twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ Z - Z) / Z < 0 := hsl.trans_le hd0
  have hsub : twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ Z - Z < 0 := by
    rw [div_lt_iff₀ hZ, zero_mul] at hneg
    exact hneg
  linarith

/-- Sign and derivative bound for a positive fixed point `Zstar` of `twoGroupFSEMap`. -/
theorem twoGroupFSEMap_sign_of_fixed_point {N₁ N₂ σ ε r v₁ v₂ Zstar : ℝ}
    (hN : N₁ + N₂ = 1) (hv₁0 : 0 ≤ v₁) (hv₁N : v₁ ≤ N₁) (hv₂0 : 0 ≤ v₂) (hv₂N : v₂ ≤ N₂)
    (hσ : 1 < σ) (hε : 0 < ε) (hr₀ : 0 < r)
    (hZstar : 0 < Zstar) (hfix : twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ Zstar = Zstar) :
    twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂ Zstar < 1 ∧
      (∀ Z, 0 < Z → Z < Zstar → Z < twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ Z) ∧
      (∀ Z, Zstar < Z → twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ Z < Z) := by
  let h : ℝ → ℝ := fun z => twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ z - z
  let h' : ℝ → ℝ := fun z => twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂ z - 1
  have hh : ∀ z, HasDerivAt h (h' z) z := fun z =>
    (hasDerivAt_twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ z).sub (hasDerivAt_id z)
  have hanti := strictAnti_twoGroupFSEDeriv hN hv₁0 hv₁N hv₂0 hv₂N hσ hε hr₀
  have hZstar_zero : h Zstar = 0 := sub_eq_zero.mpr hfix
  have hd_lt : twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂ Zstar < 1 := by
    have hsl := (twoGroupFSEMap_deriv_lt_slope_lt_deriv_zero
      hN hv₁0 hv₁N hv₂0 hv₂N hσ hε hr₀ hZstar).1
    rw [hfix, sub_self, zero_div] at hsl
    linarith
  refine ⟨hd_lt, ?_, ?_⟩
  · intro Z hZ₀ hZZstar
    by_contra hle
    push Not at hle
    have hhZ : h Z ≤ 0 := sub_nonpos.mpr hle
    have hsl1 := (twoGroupFSEMap_deriv_lt_slope_lt_deriv_zero
      hN hv₁0 hv₁N hv₂0 hv₂N hσ hε hr₀ hZ₀).1
    have hdZ : h' Z < 0 := by
      have hdiv : h Z / Z ≤ 0 := div_nonpos_of_nonpos_of_nonneg hhZ hZ₀.le
      exact lt_of_lt_of_le hsl1 hdiv
    obtain ⟨ξ, ⟨hξ₁, hξ₂⟩, hMVT⟩ := exists_hasDerivAt_eq_slope h h' hZZstar
      (fun z _ => (hh z).continuousAt.continuousWithinAt) (fun z _ => hh z)
    rw [hZstar_zero, zero_sub] at hMVT
    have hξ_neg : h' ξ < 0 := lt_trans (sub_lt_sub_right (hanti hξ₁) 1) hdZ
    have hquo_nonneg : 0 ≤ -h Z / (Zstar - Z) :=
      div_nonneg (neg_nonneg.mpr hhZ) (sub_nonneg.mpr hZZstar.le)
    linarith
  · intro Z hZstarZ
    obtain ⟨ξ, ⟨hξ₁, _hξ₂⟩, hMVT⟩ := exists_hasDerivAt_eq_slope h h' hZstarZ
      (fun z _ => (hh z).continuousAt.continuousWithinAt) (fun z _ => hh z)
    rw [hZstar_zero, sub_zero] at hMVT
    have hξ_neg : h' ξ < 0 :=
      lt_trans (sub_lt_sub_right (hanti hξ₁) 1) (sub_neg.mpr hd_lt)
    have hdiv_neg : h Z / (Z - Zstar) < 0 := hMVT ▸ hξ_neg
    have hpos_den : 0 < Z - Zstar := sub_pos.mpr hZstarZ
    rw [div_lt_iff₀ hpos_den, zero_mul] at hdiv_neg
    exact sub_neg.mp hdiv_neg

private theorem exists_twoGroupFSEMap_fixed_point_of_rCrit_lt {N₁ N₂ σ ε r v₁ v₂ : ℝ}
    (hN : N₁ + N₂ = 1) (hv₁0 : 0 ≤ v₁) (hv₁N : v₁ ≤ N₁) (hv₂0 : 0 ≤ v₂) (hv₂N : v₂ ≤ N₂)
    (hσ : 1 < σ) (hε : 0 < ε) (hr : twoGroupRCrit N₁ N₂ σ ε v₁ v₂ < r) :
    ∃ Zstar ∈ Ioo (0 : ℝ) 1, twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ Zstar = Zstar := by
  have hden := twoGroupRCrit_inv_pos hN hv₁0 hv₁N hv₂0 hv₂N hσ hε
  have hr₀ : 0 < r := lt_trans (inv_pos.mpr hden) hr
  rw [twoGroupRCrit_def, ← one_div, div_lt_iff₀ hden] at hr
  have hd0 : 0 < twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂ 0 - 1 := by
    rw [twoGroupFSEDeriv_zero]
    linarith
  have ha₁ : 0 ≤ N₁ - v₁ := sub_nonneg.mpr hv₁N
  have ha₂ : 0 ≤ N₂ - v₂ := sub_nonneg.mpr hv₂N
  let C₂ : ℝ := (N₁ - v₁) * r ^ 2 + (N₂ - v₂) * (σ * r) ^ 2 +
    v₁ * (ε * r) ^ 2 + v₂ * (σ * ε * r) ^ 2
  have hC₂ : 0 < C₂ := by
    rcases lt_or_eq_of_le ha₁ with ha₁' | ha₁'
    · positivity
    · rcases lt_or_eq_of_le ha₂ with ha₂' | ha₂'
      · positivity
      · rcases lt_or_eq_of_le hv₁0 with hv₁' | hv₁'
        · positivity
        · have : 0 < v₂ := by linarith
          positivity
  let δ : ℝ := min (1 / 2) ((twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂ 0 - 1) / (2 * C₂))
  have hδ₀ : 0 < δ := lt_min (by norm_num) (div_pos hd0 (by positivity))
  have hδ₁ : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_bound : δ * C₂ ≤ (twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂ 0 - 1) / 2 := by
    have hle : δ ≤ (twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂ 0 - 1) / (2 * C₂) := min_le_right _ _
    have := mul_le_mul_of_nonneg_right hle hC₂.le
    calc δ * C₂ ≤ (twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂ 0 - 1) / (2 * C₂) * C₂ := this
      _ = (twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂ 0 - 1) / 2 := by
        field_simp [hC₂.ne']
  have hdδ : 0 < twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂ δ - 1 := by
    have he₁ : 1 - r * δ ≤ Real.exp (-r * δ) := by
      linarith [Real.add_one_le_exp (-r * δ)]
    have he₂ : 1 - σ * r * δ ≤ Real.exp (-σ * r * δ) := by
      linarith [Real.add_one_le_exp (-σ * r * δ)]
    have he₃ : 1 - ε * r * δ ≤ Real.exp (-ε * r * δ) := by
      linarith [Real.add_one_le_exp (-ε * r * δ)]
    have he₄ : 1 - σ * ε * r * δ ≤ Real.exp (-σ * ε * r * δ) := by
      linarith [Real.add_one_le_exp (-σ * ε * r * δ)]
    have hm₁ := mul_le_mul_of_nonneg_left he₁ (show 0 ≤ (N₁ - v₁) * r by positivity)
    have hm₂ := mul_le_mul_of_nonneg_left he₂ (show 0 ≤ (N₂ - v₂) * (σ * r) by positivity)
    have hm₃ := mul_le_mul_of_nonneg_left he₃ (show 0 ≤ v₁ * (ε * r) by positivity)
    have hm₄ := mul_le_mul_of_nonneg_left he₄ (show 0 ≤ v₂ * (σ * ε * r) by positivity)
    have hlow : twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂ 0 - δ * C₂ ≤
        twoGroupFSEDeriv N₁ N₂ σ ε r v₁ v₂ δ := by
      unfold twoGroupFSEDeriv C₂
      simp only [mul_zero, Real.exp_zero]
      linarith
    linarith
  have hslδ := (twoGroupFSEMap_deriv_lt_slope_lt_deriv_zero
    hN hv₁0 hv₁N hv₂0 hv₂N hσ hε hr₀ hδ₀).1
  have hquopos : 0 < (twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ δ - δ) / δ := lt_trans hdδ hslδ
  have hhδ : 0 < twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ δ - δ := by
    rwa [lt_div_iff₀ hδ₀, zero_mul] at hquopos
  have hh1 : twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ 1 - 1 < 0 :=
    sub_neg.mpr (twoGroupFSEMap_one_lt_one hN hv₁0 hv₁N hv₂0 hv₂N)
  let h : ℝ → ℝ := fun z => twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ z - z
  have hcont : ContinuousOn h (Icc δ 1) :=
    fun z _ => ((hasDerivAt_twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ z).sub
      (hasDerivAt_id z)).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Icc (h 1) (h δ) := ⟨hh1.le, hhδ.le⟩
  obtain ⟨Zstar, hZstar_mem, hZstar_eq⟩ := intermediate_value_Icc' hδ₁.le hcont h0_mem
  have hZstar_ne_1 : Zstar ≠ 1 := by
    rintro rfl
    exact hh1.ne hZstar_eq
  refine ⟨Zstar, ⟨lt_of_lt_of_le hδ₀ hZstar_mem.1, lt_of_le_of_ne hZstar_mem.2 hZstar_ne_1⟩,
    sub_eq_zero.mp hZstar_eq⟩

/-- The epidemic final size `Z(v₁, v₂)` for the two-group model: when a solution `Z ∈ (0, 1)` to
`twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ Z = Z` exists, it is that unique root in `(0, 1)`; otherwise
it is `0`. -/
noncomputable def twoGroupFinalSize (N₁ N₂ σ ε r v₁ v₂ : ℝ) : ℝ :=
  @dite ℝ (∃ Z ∈ Ioo (0 : ℝ) 1, twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ Z = Z)
    (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => 0)

/-- Definitional unfolding lemma for `twoGroupFinalSize`. -/
theorem twoGroupFinalSize_def (N₁ N₂ σ ε r v₁ v₂ : ℝ) :
    twoGroupFinalSize N₁ N₂ σ ε r v₁ v₂ =
      @dite ℝ (∃ Z ∈ Ioo (0 : ℝ) 1, twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ Z = Z)
        (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => 0) := by
  rfl

/-- The epidemic final size possesses a unique root in `(0, 1)` (namely `twoGroupFinalSize`) when
`r > r_crit(v₁, v₂)`. -/
theorem twoGroupFinalSize_spec_of_rCrit_lt {N₁ N₂ σ ε r v₁ v₂ : ℝ}
    (hN : N₁ + N₂ = 1) (hv₁0 : 0 ≤ v₁) (hv₁N : v₁ ≤ N₁) (hv₂0 : 0 ≤ v₂) (hv₂N : v₂ ≤ N₂)
    (hσ : 1 < σ) (hε : 0 < ε) (hr : twoGroupRCrit N₁ N₂ σ ε v₁ v₂ < r) :
    twoGroupFinalSize N₁ N₂ σ ε r v₁ v₂ ∈ Ioo (0 : ℝ) 1 ∧
      twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ (twoGroupFinalSize N₁ N₂ σ ε r v₁ v₂) =
        twoGroupFinalSize N₁ N₂ σ ε r v₁ v₂ := by
  have hex := exists_twoGroupFSEMap_fixed_point_of_rCrit_lt hN hv₁0 hv₁N hv₂0 hv₂N hσ hε hr
  rw [twoGroupFinalSize_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

/-- Below or at the critical threshold `r ≤ r_crit(v₁, v₂)`, the epidemic final size is `0`. -/
theorem twoGroupFinalSize_eq_zero_of_le_rCrit {N₁ N₂ σ ε r v₁ v₂ : ℝ}
    (hN : N₁ + N₂ = 1) (hv₁0 : 0 ≤ v₁) (hv₁N : v₁ ≤ N₁) (hv₂0 : 0 ≤ v₂) (hv₂N : v₂ ≤ N₂)
    (hσ : 1 < σ) (hε : 0 < ε) (hr₀ : 0 < r)
    (hr : r ≤ twoGroupRCrit N₁ N₂ σ ε v₁ v₂) :
    twoGroupFinalSize N₁ N₂ σ ε r v₁ v₂ = 0 := by
  have hno : ¬∃ Z ∈ Ioo (0 : ℝ) 1, twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ Z = Z := by
    rintro ⟨Z, hZ, hfix⟩
    exact (twoGroupFSEMap_lt_self_of_le_rCrit hN hv₁0 hv₁N hv₂0 hv₂N hσ hε hr₀ hr hZ.1).ne hfix
  rw [twoGroupFinalSize_def, dite_eq_right_of_eq_false (eq_false hno)]

/-- The epidemic final size `twoGroupFinalSize N₁ N₂ σ ε r v₁ v₂` is always nonnegative. -/
theorem twoGroupFinalSize_nonneg (N₁ N₂ σ ε r v₁ v₂ : ℝ) :
    0 ≤ twoGroupFinalSize N₁ N₂ σ ε r v₁ v₂ := by
  rw [twoGroupFinalSize_def]
  by_cases h : ∃ Z ∈ Ioo (0 : ℝ) 1, twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ Z = Z
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact (Classical.choose_spec h).1.1.le
  · rw [dite_eq_right_of_eq_false (eq_false h)]

/-- Uniqueness of the positive fixed point of `twoGroupFSEMap` in `(0, 1)`. -/
theorem twoGroupFinalSize_unique {N₁ N₂ σ ε r v₁ v₂ Z : ℝ}
    (hN : N₁ + N₂ = 1) (hv₁0 : 0 ≤ v₁) (hv₁N : v₁ ≤ N₁) (hv₂0 : 0 ≤ v₂) (hv₂N : v₂ ≤ N₂)
    (hσ : 1 < σ) (hε : 0 < ε) (hr₀ : 0 < r)
    (hZ : 0 < Z) (hfix : twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ Z = Z) :
    twoGroupRCrit N₁ N₂ σ ε v₁ v₂ < r ∧
      Z = twoGroupFinalSize N₁ N₂ σ ε r v₁ v₂ := by
  have hr : twoGroupRCrit N₁ N₂ σ ε v₁ v₂ < r := by
    by_contra hle
    push Not at hle
    exact (twoGroupFSEMap_lt_self_of_le_rCrit hN hv₁0 hv₁N hv₂0 hv₂N hσ hε hr₀ hle hZ).ne hfix
  refine ⟨hr, ?_⟩
  obtain ⟨hmem, hfix_star⟩ :=
    twoGroupFinalSize_spec_of_rCrit_lt hN hv₁0 hv₁N hv₂0 hv₂N hσ hε hr
  obtain ⟨_, hlt_star, hgt_star⟩ :=
    twoGroupFSEMap_sign_of_fixed_point hN hv₁0 hv₁N hv₂0 hv₂N hσ hε hr₀ hmem.1 hfix_star
  rcases lt_trichotomy Z (twoGroupFinalSize N₁ N₂ σ ε r v₁ v₂) with hlt | heq | hgt
  · exact False.elim ((hlt_star Z hZ hlt).ne' hfix)
  · exact heq
  · exact False.elim ((hgt_star Z hgt).ne hfix)

/-- Sub/supersolution comparison for `twoGroupFSEMap` when `r > r_crit(v₁, v₂)`: for `Z > 0`,
`Z < twoGroupFinalSize ... ↔ Z < twoGroupFSEMap ... Z` and
`twoGroupFinalSize ... < Z ↔ twoGroupFSEMap ... Z < Z`. -/
theorem twoGroupFinalSize_lt_iff {N₁ N₂ σ ε r v₁ v₂ Z : ℝ}
    (hN : N₁ + N₂ = 1) (hv₁0 : 0 ≤ v₁) (hv₁N : v₁ ≤ N₁) (hv₂0 : 0 ≤ v₂) (hv₂N : v₂ ≤ N₂)
    (hσ : 1 < σ) (hε : 0 < ε) (hr : twoGroupRCrit N₁ N₂ σ ε v₁ v₂ < r) (hZ : 0 < Z) :
    (Z < twoGroupFinalSize N₁ N₂ σ ε r v₁ v₂ ↔
        Z < twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ Z) ∧
      (twoGroupFinalSize N₁ N₂ σ ε r v₁ v₂ < Z ↔
        twoGroupFSEMap N₁ N₂ σ ε r v₁ v₂ Z < Z) := by
  have hden := twoGroupRCrit_inv_pos hN hv₁0 hv₁N hv₂0 hv₂N hσ hε
  have hr₀ : 0 < r := lt_trans (inv_pos.mpr hden) hr
  obtain ⟨hmem, hfix_star⟩ :=
    twoGroupFinalSize_spec_of_rCrit_lt hN hv₁0 hv₁N hv₂0 hv₂N hσ hε hr
  obtain ⟨_, hlt_star, hgt_star⟩ :=
    twoGroupFSEMap_sign_of_fixed_point hN hv₁0 hv₁N hv₂0 hv₂N hσ hε hr₀ hmem.1 hfix_star
  refine ⟨⟨hlt_star Z hZ, fun h => ?_⟩, ⟨hgt_star Z, fun h => ?_⟩⟩
  · rcases lt_trichotomy Z (twoGroupFinalSize N₁ N₂ σ ε r v₁ v₂) with hlt | rfl | hgt
    · exact hlt
    · exact False.elim (h.ne' hfix_star)
    · exact False.elim ((lt_trans h (hgt_star Z hgt)).false)
  · rcases lt_trichotomy Z (twoGroupFinalSize N₁ N₂ σ ε r v₁ v₂) with hlt | rfl | hgt
    · exact False.elim ((lt_trans h (hlt_star Z hZ hlt)).false)
    · exact False.elim (h.ne hfix_star)
    · exact hgt

/-- Single-group final size `Z₁(r)` when all vaccine `v` is allocated to group 1 (`(v, 0)`). -/
@[expose] noncomputable def twoGroupZ1 (N₁ N₂ σ ε v r : ℝ) : ℝ :=
  twoGroupFinalSize N₁ N₂ σ ε r v 0

theorem twoGroupZ1_def (N₁ N₂ σ ε v r : ℝ) :
    twoGroupZ1 N₁ N₂ σ ε v r = twoGroupFinalSize N₁ N₂ σ ε r v 0 := by
  rfl

/-- Single-group final size `Z₂(r)` when all vaccine `v` is allocated to group 2 (`(0, v)`). -/
@[expose] noncomputable def twoGroupZ2 (N₁ N₂ σ ε v r : ℝ) : ℝ :=
  twoGroupFinalSize N₁ N₂ σ ε r 0 v

theorem twoGroupZ2_def (N₁ N₂ σ ε v r : ℝ) :
    twoGroupZ2 N₁ N₂ σ ε v r = twoGroupFinalSize N₁ N₂ σ ε r 0 v := by
  rfl

/-- The equation `f₁(Z) = Z` has a unique solution in `(0, 1)` (namely `Z₁(r)`) if and only if
`r > r₁`. -/
theorem twoGroup_lemma_bp_i {N₁ N₂ σ ε v r : ℝ}
    (_hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : N₁ + N₂ = 1)
    (hv₀ : 0 ≤ v) (hv₁ : v ≤ N₁) (hσ : 1 < σ) (hε : 0 < ε) (hr₀ : 0 < r) :
    (∃! Z, Z ∈ Ioo (0 : ℝ) 1 ∧ twoGroupF1 N₁ N₂ σ ε v r Z = Z) ↔
      twoGroupR1 N₁ N₂ σ ε v < r := by
  constructor
  · rintro ⟨Z, ⟨hZmem, hZfix⟩, _⟩
    rw [← twoGroupFSEMap_v_zero] at hZfix
    have := (twoGroupFinalSize_unique hN hv₀ hv₁ le_rfl hN₂.le hσ hε hr₀ hZmem.1 hZfix).1
    simpa [twoGroupRCrit_v_zero] using this
  · intro hr
    have hr' : twoGroupRCrit N₁ N₂ σ ε v 0 < r := by simpa [twoGroupRCrit_v_zero] using hr
    obtain ⟨hmem, hfix⟩ :=
      twoGroupFinalSize_spec_of_rCrit_lt hN hv₀ hv₁ le_rfl hN₂.le hσ hε hr'
    rw [twoGroupFSEMap_v_zero] at hfix
    refine ⟨twoGroupZ1 N₁ N₂ σ ε v r, ⟨hmem, hfix⟩, ?_⟩
    rintro Z ⟨hZmem, hZfix⟩
    rw [← twoGroupFSEMap_v_zero] at hZfix
    exact (twoGroupFinalSize_unique hN hv₀ hv₁ le_rfl hN₂.le hσ hε hr₀ hZmem.1 hZfix).2

/-- The equation `f₂(Z) = Z` has a unique solution in `(0, 1)` (namely `Z₂(r)`) if and only if
`r > r₂`. -/
theorem twoGroup_lemma_bp_ii {N₁ N₂ σ ε v r : ℝ}
    (hN₁ : 0 < N₁) (_hN₂ : 0 < N₂) (hN : N₁ + N₂ = 1)
    (hv₀ : 0 ≤ v) (hv₂ : v ≤ N₂) (hσ : 1 < σ) (hε : 0 < ε) (hr₀ : 0 < r) :
    (∃! Z, Z ∈ Ioo (0 : ℝ) 1 ∧ twoGroupF2 N₁ N₂ σ ε v r Z = Z) ↔
      twoGroupR2 N₁ N₂ σ ε v < r := by
  constructor
  · rintro ⟨Z, ⟨hZmem, hZfix⟩, _⟩
    rw [← twoGroupFSEMap_zero_v] at hZfix
    have := (twoGroupFinalSize_unique hN le_rfl hN₁.le hv₀ hv₂ hσ hε hr₀ hZmem.1 hZfix).1
    simpa [twoGroupRCrit_zero_v] using this
  · intro hr
    have hr' : twoGroupRCrit N₁ N₂ σ ε 0 v < r := by simpa [twoGroupRCrit_zero_v] using hr
    obtain ⟨hmem, hfix⟩ :=
      twoGroupFinalSize_spec_of_rCrit_lt hN le_rfl hN₁.le hv₀ hv₂ hσ hε hr'
    rw [twoGroupFSEMap_zero_v] at hfix
    refine ⟨twoGroupZ2 N₁ N₂ σ ε v r, ⟨hmem, hfix⟩, ?_⟩
    rintro Z ⟨hZmem, hZfix⟩
    rw [← twoGroupFSEMap_zero_v] at hZfix
    exact (twoGroupFinalSize_unique hN le_rfl hN₁.le hv₀ hv₂ hσ hε hr₀ hZmem.1 hZfix).2

/-- Sub/supersolution comparison for `f₁` and `Z₁(r)` when `r > r₁`. -/
theorem twoGroup_lemma_bp_iii_f1 {N₁ N₂ σ ε v r Z : ℝ}
    (hN₂ : 0 < N₂) (hN : N₁ + N₂ = 1) (hv₀ : 0 ≤ v) (hv₁ : v ≤ N₁)
    (hσ : 1 < σ) (hε : 0 < ε) (hr : twoGroupR1 N₁ N₂ σ ε v < r) (hZ : 0 < Z) :
    (Z < twoGroupZ1 N₁ N₂ σ ε v r ↔ Z < twoGroupF1 N₁ N₂ σ ε v r Z) ∧
      (twoGroupZ1 N₁ N₂ σ ε v r < Z ↔ twoGroupF1 N₁ N₂ σ ε v r Z < Z) := by
  have hr' : twoGroupRCrit N₁ N₂ σ ε v 0 < r := by simpa [twoGroupRCrit_v_zero] using hr
  simpa [twoGroupZ1_def, twoGroupFSEMap_v_zero] using
    twoGroupFinalSize_lt_iff hN hv₀ hv₁ le_rfl hN₂.le hσ hε hr' hZ

/-- Sub/supersolution comparison for `f₂` and `Z₂(r)` when `r > r₂`. -/
theorem twoGroup_lemma_bp_iii_f2 {N₁ N₂ σ ε v r Z : ℝ}
    (hN₁ : 0 < N₁) (hN : N₁ + N₂ = 1) (hv₀ : 0 ≤ v) (hv₂ : v ≤ N₂)
    (hσ : 1 < σ) (hε : 0 < ε) (hr : twoGroupR2 N₁ N₂ σ ε v < r) (hZ : 0 < Z) :
    (Z < twoGroupZ2 N₁ N₂ σ ε v r ↔ Z < twoGroupF2 N₁ N₂ σ ε v r Z) ∧
      (twoGroupZ2 N₁ N₂ σ ε v r < Z ↔ twoGroupF2 N₁ N₂ σ ε v r Z < Z) := by
  have hr' : twoGroupRCrit N₁ N₂ σ ε 0 v < r := by simpa [twoGroupRCrit_zero_v] using hr
  simpa [twoGroupZ2_def, twoGroupFSEMap_zero_v] using
    twoGroupFinalSize_lt_iff hN le_rfl hN₁.le hv₀ hv₂ hσ hε hr' hZ

/-- The single-group critical threshold for vaccinating group 1 is strictly smaller than that for
vaccinating group 2 (`r₁ < r₂`). -/
theorem twoGroup_lemma_bp_iv {N₁ N₂ σ ε v : ℝ}
    (hN₁ : 0 < N₁) (_hN₂ : 0 < N₂) (hv₀ : 0 < v) (hv₂ : v ≤ N₂)
    (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    twoGroupR1 N₁ N₂ σ ε v < twoGroupR2 N₁ N₂ σ ε v := by
  rw [twoGroupR1_def, twoGroupR2_def]
  have hd₂ : 0 < N₁ + σ * (N₂ - v) + σ * ε * v := by
    have : 0 ≤ N₂ - v := sub_nonneg.mpr hv₂
    positivity
  have hdiff : ((N₁ - v) + σ * N₂ + ε * v) - (N₁ + σ * (N₂ - v) + σ * ε * v) =
      v * (σ - 1) * (1 - ε) := by ring
  have hgt : N₁ + σ * (N₂ - v) + σ * ε * v < (N₁ - v) + σ * N₂ + ε * v := by
    rw [← sub_pos, hdiff]
    have : 0 < σ - 1 := sub_pos.mpr hσ
    have : 0 < 1 - ε := sub_pos.mpr hε₁
    positivity
  exact inv_strictAnti₀ hd₂ hgt

/-! ### Section 3: Auxiliary function `g(x) = x - x^σ - x^ε + x^{σ ε}` and root `α ∈ (0, 1)` -/

/-- The auxiliary function `g(x) = x - x^σ - x^ε + x^{σ ε}` governing the difference between
single-group and mixed-group final size maps. -/
noncomputable def twoGroupAuxG (σ ε x : ℝ) : ℝ :=
  x - x ^ σ - x ^ ε + x ^ (σ * ε)

theorem twoGroupAuxG_def (σ ε x : ℝ) :
    twoGroupAuxG σ ε x = x - x ^ σ - x ^ ε + x ^ (σ * ε) := by
  rfl

@[simp]
theorem twoGroupAuxG_one (σ ε : ℝ) : twoGroupAuxG σ ε 1 = 0 := by
  simp [twoGroupAuxG_def]

private noncomputable def twoGroupAuxH (σ ε x : ℝ) : ℝ :=
  x ^ (σ - 1) + x ^ (ε - 1) - x ^ (σ * ε - 1)

private noncomputable def twoGroupAuxK (σ ε x : ℝ) : ℝ :=
  (σ - 1) + (ε - 1) * x ^ (ε - σ) - (σ * ε - 1) * x ^ (σ * (ε - 1))

private theorem twoGroupAuxG_eq_mul_one_sub_H {σ ε x : ℝ} (hx : 0 < x) :
    twoGroupAuxG σ ε x = x * (1 - twoGroupAuxH σ ε x) := by
  unfold twoGroupAuxG twoGroupAuxH
  have h1 : x * x ^ (σ - 1) = x ^ σ := by
    conv_lhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    ring_nf
  have h2 : x * x ^ (ε - 1) = x ^ ε := by
    conv_lhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    ring_nf
  have h3 : x * x ^ (σ * ε - 1) = x ^ (σ * ε) := by
    conv_lhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    ring_nf
  linarith

private theorem hasDerivAt_twoGroupAuxH {σ ε x : ℝ} (hx : 0 < x) :
    HasDerivAt (twoGroupAuxH σ ε) (x ^ (σ - 2) * twoGroupAuxK σ ε x) x := by
  unfold twoGroupAuxH twoGroupAuxK
  have h1 : HasDerivAt (fun t : ℝ => t ^ (σ - 1)) ((σ - 1) * x ^ (σ - 1 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h2 : HasDerivAt (fun t : ℝ => t ^ (ε - 1)) ((ε - 1) * x ^ (ε - 1 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h3 : HasDerivAt (fun t : ℝ => t ^ (σ * ε - 1)) ((σ * ε - 1) * x ^ (σ * ε - 1 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  convert (h1.add h2).sub h3 using 1
  have hp1 : x ^ (σ - 2) * x ^ (ε - σ) = x ^ (ε - 1 - 1) := by
    rw [← Real.rpow_add hx]
    ring_nf
  have hp2 : x ^ (σ - 2) * x ^ (σ * (ε - 1)) = x ^ (σ * ε - 1 - 1) := by
    rw [← Real.rpow_add hx]
    ring_nf
  have hp0 : x ^ (σ - 2) = x ^ (σ - 1 - 1) := by ring_nf
  rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, mul_comm (x ^ (σ - 2)) (ε - 1), mul_assoc,
    hp1, mul_comm (x ^ (σ - 2)) (σ * ε - 1), mul_assoc, hp2, hp0]
  ring

private theorem hasDerivAt_twoGroupAuxK {σ ε x : ℝ} (hx : 0 < x) :
    HasDerivAt (twoGroupAuxK σ ε)
      ((1 - ε) * x ^ (σ * (ε - 1) - 1) *
        ((σ - ε) * x ^ (-(σ - 1) * ε) - (1 - σ * ε) * σ)) x := by
  unfold twoGroupAuxK
  have h1 : HasDerivAt (fun t : ℝ => (ε - 1) * t ^ (ε - σ))
      ((ε - 1) * ((ε - σ) * x ^ (ε - σ - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (ε - 1)
  have h2 : HasDerivAt (fun t : ℝ => (σ * ε - 1) * t ^ (σ * (ε - 1)))
      ((σ * ε - 1) * (σ * (ε - 1) * x ^ (σ * (ε - 1) - 1))) x :=
    (Real.hasDerivAt_rpow_const (p := σ * (ε - 1)) (Or.inl hx.ne')).const_mul (σ * ε - 1)
  convert ((hasDerivAt_const x (σ - 1)).add h1).sub h2 using 1
  have hp : x ^ (σ * (ε - 1) - 1) * x ^ (-(σ - 1) * ε) = x ^ (ε - σ - 1) := by
    rw [← Real.rpow_add hx]
    ring_nf
  calc (1 - ε) * x ^ (σ * (ε - 1) - 1) *
        ((σ - ε) * x ^ (-(σ - 1) * ε) - (1 - σ * ε) * σ)
      = (1 - ε) * (σ - ε) * (x ^ (σ * (ε - 1) - 1) * x ^ (-(σ - 1) * ε)) -
          (1 - ε) * (1 - σ * ε) * σ * x ^ (σ * (ε - 1) - 1) := by ring
    _ = 0 + (ε - 1) * ((ε - σ) * x ^ (ε - σ - 1)) -
          (σ * ε - 1) * (σ * (ε - 1) * x ^ (σ * (ε - 1) - 1)) := by
      rw [hp]
      ring

private theorem strictMonoOn_twoGroupAuxK {σ ε : ℝ}
    (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    StrictMonoOn (twoGroupAuxK σ ε) (Ioc 0 1) := by
  intro x hx y hy hxy
  have hcont : ContinuousOn (twoGroupAuxK σ ε) (Icc x y) := by
    intro z hz
    exact (hasDerivAt_twoGroupAuxK (lt_of_lt_of_le hx.1 hz.1)).continuousAt.continuousWithinAt
  have hdiff : ∀ z ∈ Ioo x y, HasDerivAt (twoGroupAuxK σ ε)
      ((1 - ε) * z ^ (σ * (ε - 1) - 1) *
        ((σ - ε) * z ^ (-(σ - 1) * ε) - (1 - σ * ε) * σ)) z :=
    fun z hz => hasDerivAt_twoGroupAuxK (lt_trans hx.1 hz.1)
  obtain ⟨ξ, ⟨hξx, hξy⟩, hMVT⟩ :=
    exists_hasDerivAt_eq_slope (twoGroupAuxK σ ε) _ hxy hcont hdiff
  have hξ₀ : 0 < ξ := lt_trans hx.1 hξx
  have hξ₁ : ξ < 1 := lt_of_lt_of_le hξy hy.2
  have hexp_neg : -(σ - 1) * ε < 0 := by nlinarith
  have hrpow_gt : 1 < ξ ^ (-(σ - 1) * ε) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hξ₀ hξ₁ hexp_neg
  have hσε : 0 < σ - ε := by linarith
  have hfactor : 0 < (σ - ε) * ξ ^ (-(σ - 1) * ε) - (1 - σ * ε) * σ := by
    have h1 : σ - ε < (σ - ε) * ξ ^ (-(σ - 1) * ε) := lt_mul_of_one_lt_right hσε hrpow_gt
    have h2 : (1 - σ * ε) * σ < σ - ε := by
      have : (σ - ε) - (1 - σ * ε) * σ = ε * (σ - 1) * (σ + 1) := by ring
      have : 0 < ε * (σ - 1) * (σ + 1) := by
        have : 0 < σ - 1 := sub_pos.mpr hσ
        positivity
      linarith
    linarith
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  have hrpow_pos : 0 < ξ ^ (σ * (ε - 1) - 1) := Real.rpow_pos_of_pos hξ₀ _
  have hderiv_pos : 0 < (1 - ε) * ξ ^ (σ * (ε - 1) - 1) *
      ((σ - ε) * ξ ^ (-(σ - 1) * ε) - (1 - σ * ε) * σ) := by positivity
  have hquo_pos : 0 < (twoGroupAuxK σ ε y - twoGroupAuxK σ ε x) / (y - x) := hMVT ▸ hderiv_pos
  have hyx_pos : 0 < y - x := sub_pos.mpr hxy
  rw [lt_div_iff₀ hyx_pos, zero_mul] at hquo_pos
  linarith

private theorem twoGroupAuxH_lt_one_of_auxK_nonneg {σ ε x : ℝ}
    (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hKx : 0 ≤ twoGroupAuxK σ ε x) :
    twoGroupAuxH σ ε x < 1 := by
  have hcont : ContinuousOn (twoGroupAuxH σ ε) (Icc x 1) :=
    fun z hz => (hasDerivAt_twoGroupAuxH (lt_of_lt_of_le hx₀ hz.1)).continuousAt.continuousWithinAt
  have hdiff : ∀ z ∈ Ioo x 1, HasDerivAt (twoGroupAuxH σ ε)
      (z ^ (σ - 2) * twoGroupAuxK σ ε z) z :=
    fun z hz => hasDerivAt_twoGroupAuxH (lt_trans hx₀ hz.1)
  obtain ⟨ξ, ⟨hξx, hξ1⟩, hMVT⟩ :=
    exists_hasDerivAt_eq_slope (twoGroupAuxH σ ε) _ hx₁ hcont hdiff
  have hKξ : 0 < twoGroupAuxK σ ε ξ :=
    lt_of_le_of_lt hKx
      (strictMonoOn_twoGroupAuxK hσ hε₀ hε₁ ⟨hx₀, hx₁.le⟩ ⟨lt_trans hx₀ hξx, hξ1.le⟩ hξx)
  have hξ_pos : 0 < ξ ^ (σ - 2) * twoGroupAuxK σ ε ξ :=
    mul_pos (Real.rpow_pos_of_pos (lt_trans hx₀ hξx) _) hKξ
  have hH1 : twoGroupAuxH σ ε 1 = 1 := by simp [twoGroupAuxH]
  rw [hH1] at hMVT
  have hquo_pos : 0 < (1 - twoGroupAuxH σ ε x) / (1 - x) := hMVT ▸ hξ_pos
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx₁
  rw [lt_div_iff₀ h1x_pos, zero_mul] at hquo_pos
  linarith

private theorem twoGroupAuxH_lt_one_of_le {σ ε x₁ x₂ : ℝ}
    (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < 1)
    (hH : twoGroupAuxH σ ε x₁ ≤ twoGroupAuxH σ ε x₂) :
    twoGroupAuxH σ ε x₂ < 1 := by
  have hcont : ContinuousOn (twoGroupAuxH σ ε) (Icc x₁ x₂) :=
    fun z hz => (hasDerivAt_twoGroupAuxH (lt_of_lt_of_le hx₁ hz.1)).continuousAt.continuousWithinAt
  have hdiff : ∀ z ∈ Ioo x₁ x₂, HasDerivAt (twoGroupAuxH σ ε)
      (z ^ (σ - 2) * twoGroupAuxK σ ε z) z :=
    fun z hz => hasDerivAt_twoGroupAuxH (lt_trans hx₁ hz.1)
  obtain ⟨ξ, ⟨hξ1, hξ2⟩, hMVT⟩ :=
    exists_hasDerivAt_eq_slope (twoGroupAuxH σ ε) _ hx₁₂ hcont hdiff
  have hquo_nonneg : 0 ≤ (twoGroupAuxH σ ε x₂ - twoGroupAuxH σ ε x₁) / (x₂ - x₁) :=
    div_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hx₁₂.le)
  have hderiv_nonneg : 0 ≤ ξ ^ (σ - 2) * twoGroupAuxK σ ε ξ := hMVT.symm ▸ hquo_nonneg
  have hξ_pos : 0 < ξ ^ (σ - 2) := Real.rpow_pos_of_pos (lt_trans hx₁ hξ1) _
  have hKξ : 0 ≤ twoGroupAuxK σ ε ξ := nonneg_of_mul_nonneg_right hderiv_nonneg hξ_pos
  have hKx₂ : 0 ≤ twoGroupAuxK σ ε x₂ :=
    le_trans hKξ
      (strictMonoOn_twoGroupAuxK hσ hε₀ hε₁
        ⟨lt_trans hx₁ hξ1, (lt_trans hξ2 hx₂).le⟩ ⟨lt_trans hx₁ hx₁₂, hx₂.le⟩ hξ2).le
  exact twoGroupAuxH_lt_one_of_auxK_nonneg hσ hε₀ hε₁ (lt_trans hx₁ hx₁₂) hx₂ hKx₂

private theorem exists_twoGroupAuxG_root {σ ε : ℝ}
    (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ α ∈ Ioo (0 : ℝ) 1, twoGroupAuxG σ ε α = 0 := by
  have hK1 : twoGroupAuxK σ ε 1 = (σ - 1) * (1 - ε) := by
    unfold twoGroupAuxK
    simp
    ring
  have hK1_pos : 0 < twoGroupAuxK σ ε 1 := by
    rw [hK1]
    have : 0 < σ - 1 := sub_pos.mpr hσ
    have : 0 < 1 - ε := sub_pos.mpr hε₁
    positivity
  have hK_cont : ContinuousAt (twoGroupAuxK σ ε) 1 :=
    (hasDerivAt_twoGroupAuxK zero_lt_one).continuousAt
  have hK_ev : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < twoGroupAuxK σ ε x :=
    hK_cont.eventually (lt_mem_nhds hK1_pos)
  rw [Metric.eventually_nhds_iff] at hK_ev
  obtain ⟨δ, _hδ_pos, hδ_spec⟩ := hK_ev
  let x_hi : ℝ := max (1 / 2) (1 - δ / 2)
  have hx_hi_pos : 0 < x_hi := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hx_hi_lt : x_hi < 1 := max_lt (by norm_num) (by linarith)
  have hx_hi_dist : dist x_hi 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_hi_lt)]
    have : 1 - δ / 2 ≤ x_hi := le_max_right _ _
    linarith
  have hH_hi : twoGroupAuxH σ ε x_hi < 1 :=
    twoGroupAuxH_lt_one_of_auxK_nonneg hσ hε₀ hε₁ hx_hi_pos hx_hi_lt
      (hδ_spec hx_hi_dist).le
  have hσε_pos : 0 < (σ - 1) * ε := mul_pos (sub_pos.mpr hσ) hε₀
  have hhalf_lt : (1 / 2 : ℝ) ^ ((σ - 1) * ε) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hσε_pos
  let c₀ : ℝ := 1 - (1 / 2 : ℝ) ^ ((σ - 1) * ε)
  have hc₀_pos : 0 < c₀ := sub_pos.mpr hhalf_lt
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε₁
  let x_lo : ℝ := min (x_hi / 2) (min (1 / 2) (c₀ ^ (1 / (1 - ε))))
  have hx_lo_pos : 0 < x_lo :=
    lt_min (half_pos hx_hi_pos) (lt_min (by norm_num) (Real.rpow_pos_of_pos hc₀_pos _))
  have hx_lo_lt_hi : x_lo < x_hi :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hx_hi_pos)
  have hx_lo_le_half : x_lo ≤ 1 / 2 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hx_lo_le_c0 : x_lo ≤ c₀ ^ (1 / (1 - ε)) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hH_lo : 1 < twoGroupAuxH σ ε x_lo := by
    have hpow_le : x_lo ^ ((σ - 1) * ε) ≤ (1 / 2 : ℝ) ^ ((σ - 1) * ε) :=
      Real.rpow_le_rpow hx_lo_pos.le hx_lo_le_half hσε_pos.le
    have h1_sub : c₀ ≤ 1 - x_lo ^ ((σ - 1) * ε) := by
      unfold c₀
      linarith
    have hpow_c0 : x_lo ^ (1 - ε) ≤ c₀ := by
      calc x_lo ^ (1 - ε) ≤ (c₀ ^ (1 / (1 - ε))) ^ (1 - ε) :=
          Real.rpow_le_rpow hx_lo_pos.le hx_lo_le_c0 h1ε_pos.le
        _ = c₀ ^ (1 / (1 - ε) * (1 - ε)) := (Real.rpow_mul hc₀_pos.le _ _).symm
        _ = c₀ := by
          rw [one_div_mul_cancel h1ε_pos.ne', Real.rpow_one]
    have hpow_inv : c₀⁻¹ ≤ x_lo ^ (ε - 1) := by
      have heq : x_lo ^ (ε - 1) = (x_lo ^ (1 - ε))⁻¹ := by
        rw [show ε - 1 = -(1 - ε) by ring, Real.rpow_neg hx_lo_pos.le]
      rw [heq]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx_lo_pos _) hpow_c0
    have hprod : 1 ≤ x_lo ^ (ε - 1) * (1 - x_lo ^ ((σ - 1) * ε)) := by
      calc (1 : ℝ) = c₀⁻¹ * c₀ := (inv_mul_cancel₀ hc₀_pos.ne').symm
        _ ≤ x_lo ^ (ε - 1) * (1 - x_lo ^ ((σ - 1) * ε)) :=
          mul_le_mul hpow_inv h1_sub hc₀_pos.le (Real.rpow_nonneg hx_lo_pos.le _)
    have hH_eq : twoGroupAuxH σ ε x_lo =
        x_lo ^ (σ - 1) + x_lo ^ (ε - 1) * (1 - x_lo ^ ((σ - 1) * ε)) := by
      unfold twoGroupAuxH
      have : x_lo ^ (ε - 1) * x_lo ^ ((σ - 1) * ε) = x_lo ^ (σ * ε - 1) := by
        rw [← Real.rpow_add hx_lo_pos]
        ring_nf
      linarith
    have hσ_pos : 0 < x_lo ^ (σ - 1) := Real.rpow_pos_of_pos hx_lo_pos _
    linarith
  have hH_cont : ContinuousOn (twoGroupAuxH σ ε) (Icc x_lo x_hi) :=
    fun z hz =>
      (hasDerivAt_twoGroupAuxH (lt_of_lt_of_le hx_lo_pos hz.1)).continuousAt.continuousWithinAt
  obtain ⟨α, hα_mem, hα_eq⟩ :=
    intermediate_value_Icc' hx_lo_lt_hi.le hH_cont ⟨hH_hi.le, hH_lo.le⟩
  have hα_pos : 0 < α := lt_of_lt_of_le hx_lo_pos hα_mem.1
  have hα_lt : α < 1 := lt_of_le_of_lt hα_mem.2 hx_hi_lt
  refine ⟨α, ⟨hα_pos, hα_lt⟩, ?_⟩
  rw [twoGroupAuxG_eq_mul_one_sub_H hα_pos, hα_eq, sub_self, mul_zero]

/-- The unique root `α ∈ (0, 1)` of `g(α) = α - α^σ - α^ε + α^{σ ε} = 0` when `σ > 1` and
`ε ∈ (0, 1)` (and `1 / 2` outside that parameter domain). -/
noncomputable def twoGroupAlpha (σ ε : ℝ) : ℝ :=
  @dite ℝ (∃ α ∈ Ioo (0 : ℝ) 1, twoGroupAuxG σ ε α = 0)
    (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => 1 / 2)

/-- Definitional unfolding lemma for `twoGroupAlpha`. -/
theorem twoGroupAlpha_def (σ ε : ℝ) :
    twoGroupAlpha σ ε =
      @dite ℝ (∃ α ∈ Ioo (0 : ℝ) 1, twoGroupAuxG σ ε α = 0)
        (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => 1 / 2) := by
  rfl

/-- For `σ > 1` and `ε ∈ (0, 1)`, `twoGroupAlpha σ ε ∈ (0, 1)`. -/
theorem twoGroupAlpha_mem_Ioo {σ ε : ℝ} (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    twoGroupAlpha σ ε ∈ Ioo (0 : ℝ) 1 := by
  have hex := exists_twoGroupAuxG_root hσ hε₀ hε₁
  rw [twoGroupAlpha_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).1

/-- For `σ > 1` and `ε ∈ (0, 1)`, `twoGroupAuxG σ ε (twoGroupAlpha σ ε) = 0`. -/
@[simp]
theorem twoGroupAuxG_twoGroupAlpha {σ ε : ℝ} (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    twoGroupAuxG σ ε (twoGroupAlpha σ ε) = 0 := by
  have hex := exists_twoGroupAuxG_root hσ hε₀ hε₁
  rw [twoGroupAlpha_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).2

/-- On `(0, α)`, the auxiliary function `g(x) = x - x^σ - x^ε + x^{σ ε}` is strictly negative. -/
theorem twoGroupAuxG_neg_of_lt_alpha {σ ε x : ℝ}
    (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hx₀ : 0 < x) (hxα : x < twoGroupAlpha σ ε) :
    twoGroupAuxG σ ε x < 0 := by
  have hα_mem := twoGroupAlpha_mem_Ioo hσ hε₀ hε₁
  have hα_zero := twoGroupAuxG_twoGroupAlpha hσ hε₀ hε₁
  rw [twoGroupAuxG_eq_mul_one_sub_H hα_mem.1, mul_eq_zero] at hα_zero
  have hHα : twoGroupAuxH σ ε (twoGroupAlpha σ ε) = 1 :=
    (sub_eq_zero.mp (hα_zero.resolve_left hα_mem.1.ne')).symm
  have hHx_gt : 1 < twoGroupAuxH σ ε x := by
    by_contra hle
    push Not at hle
    have hlt := twoGroupAuxH_lt_one_of_le hσ hε₀ hε₁ hx₀ hxα hα_mem.2 (hHα.symm ▸ hle)
    exact hlt.ne hHα
  rw [twoGroupAuxG_eq_mul_one_sub_H hx₀]
  exact mul_neg_of_pos_of_neg hx₀ (sub_neg.mpr hHx_gt)

/-- On `(α, 1)`, the auxiliary function `g(x) = x - x^σ - x^ε + x^{σ ε}` is strictly positive. -/
theorem twoGroupAuxG_pos_of_alpha_lt {σ ε x : ℝ}
    (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hαx : twoGroupAlpha σ ε < x) (hx₁ : x < 1) :
    0 < twoGroupAuxG σ ε x := by
  have hα_mem := twoGroupAlpha_mem_Ioo hσ hε₀ hε₁
  have hx₀ : 0 < x := lt_trans hα_mem.1 hαx
  have hα_zero := twoGroupAuxG_twoGroupAlpha hσ hε₀ hε₁
  rw [twoGroupAuxG_eq_mul_one_sub_H hα_mem.1, mul_eq_zero] at hα_zero
  have hHα : twoGroupAuxH σ ε (twoGroupAlpha σ ε) = 1 :=
    (sub_eq_zero.mp (hα_zero.resolve_left hα_mem.1.ne')).symm
  have hHx_lt : twoGroupAuxH σ ε x < 1 := by
    by_contra hge
    push Not at hge
    exact (twoGroupAuxH_lt_one_of_le hσ hε₀ hε₁ hα_mem.1 hαx hx₁ (hHα ▸ hge)).not_ge hge
  rw [twoGroupAuxG_eq_mul_one_sub_H hx₀]
  exact mul_pos hx₀ (sub_pos.mpr hHx_lt)

/-- Uniqueness of the root `α ∈ (0, 1)` of `twoGroupAuxG σ ε x = 0`. -/
theorem twoGroupAlpha_unique {σ ε x : ℝ}
    (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hzero : twoGroupAuxG σ ε x = 0) :
    x = twoGroupAlpha σ ε := by
  rcases lt_trichotomy x (twoGroupAlpha σ ε) with hlt | heq | hgt
  · exact False.elim ((twoGroupAuxG_neg_of_lt_alpha hσ hε₀ hε₁ hx.1 hlt).ne hzero)
  · exact heq
  · exact False.elim ((twoGroupAuxG_pos_of_alpha_lt hσ hε₀ hε₁ hgt hx.2).ne' hzero)

/-- The logarithmic constant `κ(σ, ε) = ln(1 / α)`. -/
noncomputable def twoGroupKappa (σ ε : ℝ) : ℝ :=
  Real.log (1 / twoGroupAlpha σ ε)

theorem twoGroupKappa_def (σ ε : ℝ) :
    twoGroupKappa σ ε = Real.log (1 / twoGroupAlpha σ ε) := by
  rfl

/-- Logarithmic identity `κ(σ, ε) = -log(α(σ, ε))`. -/
theorem twoGroupKappa_eq_neg_log (σ ε : ℝ) :
    twoGroupKappa σ ε = -Real.log (twoGroupAlpha σ ε) := by
  rw [twoGroupKappa_def, one_div, Real.log_inv]

/-- For `σ > 1` and `ε ∈ (0, 1)`, `twoGroupKappa σ ε > 0`. -/
theorem twoGroupKappa_pos {σ ε : ℝ} (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    0 < twoGroupKappa σ ε := by
  have hα := twoGroupAlpha_mem_Ioo hσ hε₀ hε₁
  rw [twoGroupKappa_eq_neg_log, neg_pos]
  exact Real.log_neg hα.1 hα.2

/-- Exponential identity `exp(-κ(σ, ε)) = α(σ, ε)`. -/
@[simp]
theorem exp_neg_twoGroupKappa {σ ε : ℝ} (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Real.exp (-twoGroupKappa σ ε) = twoGroupAlpha σ ε := by
  have hα := twoGroupAlpha_mem_Ioo hσ hε₀ hε₁
  rw [twoGroupKappa_eq_neg_log, neg_neg, Real.exp_log hα.1]

/-- Exponential power identity `exp(-c * κ(σ, ε)) = (α(σ, ε))^c`. -/
theorem exp_neg_mul_twoGroupKappa {σ ε : ℝ} (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1) (c : ℝ) :
    Real.exp (-c * twoGroupKappa σ ε) = (twoGroupAlpha σ ε) ^ c := by
  have hα := twoGroupAlpha_mem_Ioo hσ hε₀ hε₁
  rw [Real.rpow_def_of_pos hα.1, twoGroupKappa_eq_neg_log]
  ring_nf

/-- Difference between the single-group final size functions `f₁(Z)` and `f₂(Z)` in terms of
`twoGroupAuxG`: `f₁(Z) - f₂(Z) = v * g(e^{-r Z})`. -/
theorem twoGroupF1_sub_twoGroupF2 (N₁ N₂ σ ε v r Z : ℝ) :
    twoGroupF1 N₁ N₂ σ ε v r Z - twoGroupF2 N₁ N₂ σ ε v r Z =
      v * twoGroupAuxG σ ε (Real.exp (-r * Z)) := by
  rw [twoGroupF1_def, twoGroupF2_def, twoGroupAuxG_def]
  have hpos : 0 < Real.exp (-r * Z) := Real.exp_pos _
  have h1 : (Real.exp (-r * Z)) ^ σ = Real.exp (-σ * r * Z) := by
    rw [Real.rpow_def_of_pos hpos, Real.log_exp]
    ring_nf
  have h2 : (Real.exp (-r * Z)) ^ ε = Real.exp (-ε * r * Z) := by
    rw [Real.rpow_def_of_pos hpos, Real.log_exp]
    ring_nf
  have h3 : (Real.exp (-r * Z)) ^ (σ * ε) = Real.exp (-σ * ε * r * Z) := by
    rw [Real.rpow_def_of_pos hpos, Real.log_exp]
    ring_nf
  rw [h1, h2, h3]
  ring

/-- For `0 < Z < κ / r`, `f₂(Z) < f₁(Z)`. -/
theorem twoGroup_lemma_c2_lt {N₁ N₂ σ ε v r Z : ℝ}
    (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hv : 0 < v) (hr : 0 < r)
    (hZ₀ : 0 < Z) (hZκ : Z < twoGroupKappa σ ε / r) :
    twoGroupF2 N₁ N₂ σ ε v r Z < twoGroupF1 N₁ N₂ σ ε v r Z := by
  rw [← sub_pos, twoGroupF1_sub_twoGroupF2]
  have hrZ : r * Z < twoGroupKappa σ ε := by
    rwa [lt_div_iff₀ hr, mul_comm] at hZκ
  have hexp_gt : twoGroupAlpha σ ε < Real.exp (-r * Z) := by
    rw [← exp_neg_twoGroupKappa hσ hε₀ hε₁]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hexp_lt : Real.exp (-r * Z) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  exact mul_pos hv (twoGroupAuxG_pos_of_alpha_lt hσ hε₀ hε₁ hexp_gt hexp_lt)

/-- For `Z > κ / r`, `f₁(Z) < f₂(Z)`. -/
theorem twoGroup_lemma_c2_gt {N₁ N₂ σ ε v r Z : ℝ}
    (hσ : 1 < σ) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hv : 0 < v) (hr : 0 < r)
    (hZκ : twoGroupKappa σ ε / r < Z) :
    twoGroupF1 N₁ N₂ σ ε v r Z < twoGroupF2 N₁ N₂ σ ε v r Z := by
  rw [← sub_neg, twoGroupF1_sub_twoGroupF2]
  have hrZ : twoGroupKappa σ ε < r * Z := by
    rwa [div_lt_iff₀ hr, mul_comm] at hZκ
  have hexp_lt : Real.exp (-r * Z) < twoGroupAlpha σ ε := by
    rw [← exp_neg_twoGroupKappa hσ hε₀ hε₁]
    exact Real.exp_lt_exp.mpr (by linarith)
  exact mul_neg_of_pos_of_neg hv
    (twoGroupAuxG_neg_of_lt_alpha hσ hε₀ hε₁ (Real.exp_pos _) hexp_lt)


end Papers.arxiv_2202_03909
