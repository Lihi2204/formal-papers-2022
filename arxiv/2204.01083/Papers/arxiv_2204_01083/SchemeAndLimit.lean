module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Petrella, Remi Abgrall, Siddhartha
   Mishra, "On the discrete equation model for compressible multiphase fluid flows",
   arXiv:2204.01083, https://arxiv.org/abs/2204.01083, DOI:
   https://doi.org/10.1016/j.jcp.2023.111974. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_01083.ProbabilityConvexity
public import Papers.arxiv_2204_01083.RiemannEquilibrium
public import Mathlib.Basic.Real.Sign

/-!
# Semi-Discrete One-Parameter DEM Scheme and Forward Euler Convexity Bounds

Semi-discrete spatial discretization, forward Euler hyperbolic update, and regime-interpolation
bounds for one-dimensional two-phase compressible fluid flows, following Sections 3 and 4.2 of Marco
Petrella, Rémi Abgrall, and Siddhartha Mishra, *On the discrete equation model for compressible
multiphase fluid flows* (`arXiv:2204.01083v1`). Continuous-limit derivations, Appendix B.3
asymptotics, and the Section 5.4 piecewise-constant regime profile live in
`Papers.«arxiv-2204.01083».ContinuousLimit`.

## Main declarations

All declarations live in `Papers.«arxiv-2204.01083»` (each core symbol also exports `_def` and
`@[simp]`/algebraic API lemmas):
- **Flux indicators and positive/negative parts**: `posPart` (`posPart_def`, `posPart_of_nonneg`,
  `posPart_of_nonpos`, `posPart_nonneg`, `posPart_eq_half_add_abs`, `posPart_add_negPart`,
  `posPart_sub_negPart`, `posPart_neg`), `negPart` (`negPart_def`, `negPart_of_nonpos`,
  `negPart_of_nonneg`, `negPart_nonpos`, `negPart_eq_half_sub_abs`, `negPart_neg`),
  `contactFluxIndicator` (`contactFluxIndicator_def`, `contactFluxIndicator_of_nonneg`,
  `contactFluxIndicator_of_neg`, `posPart_contactFluxIndicator`, `posPart_neg_contactFluxIndicator`,
  `posPart_contactFluxIndicator_eq_div_abs`, `posPart_neg_contactFluxIndicator_eq_div_abs`), and
  `godunovRightInterfacePhaseInd` (`godunovRightInterfacePhaseInd_def`,
  `godunovRightInterfacePhaseInd_of_nonneg`, `godunovRightInterfacePhaseInd_of_neg`,
  `godunovRightInterfacePhaseInd_eq_posPart_neg_contactFluxIndicator`,
  `godunovRightInterfacePhaseInd_add_posPart_contactFluxIndicator`).
- **Semi-discrete DEM fluxes, residual, and forward Euler step**: `demConsNumFlux`
  (`demConsNumFlux_def`, `demConsNumFlux_zero_prob`, `demConsNumFlux_add_prob`,
  `demConsNumFlux_sub_prob`, `demConsNumFlux_smul_prob`, `demConsNumFlux_zero_flux`),
  `demRightNonConsFlux` (`demRightNonConsFlux_def`, `demRightNonConsFlux_zero_prob`,
  `demRightNonConsFlux_add_prob`, `demRightNonConsFlux_sub_prob`, `demRightNonConsFlux_smul_prob`,
  `demRightNonConsFlux_swap`), `demLeftNonConsFlux` (`demLeftNonConsFlux_def`,
  `demLeftNonConsFlux_zero_prob`, `demLeftNonConsFlux_add_prob`, `demLeftNonConsFlux_sub_prob`,
  `demLeftNonConsFlux_smul_prob`, `demLeftNonConsFlux_swap`), `demBoundaryLagFlux`
  (`demBoundaryLagFlux_def`, `demBoundaryLagFlux_swap`, `demBoundaryLagFlux_sum_fin_two`,
  `demBoundaryLagFlux_topological_sum_fin_two`), `demHyperbolicFluxDiff`
  (`demHyperbolicFluxDiff_def`, `demHyperbolicFluxDiff_topological_sum_fin_two`),
  `demForwardEulerStep` (`demForwardEulerStep_def`), `demOneParamSemiDiscreteResidual`
  (`demOneParamSemiDiscreteResidual_def`,
  `demOneParamSemiDiscreteResidual_eq_hyperbolic_sub_relax`).
- **One-parameter scheme convexity, non-vacuity, and Proposition 4 refutation**:
  `demOneParamFEStep` (`demOneParamFEStep_def`),
  `demOneParamSemiDiscreteResidual_feStep_eq_zero`, `demOneParamFEStep_eq_affine`,
  `demOneParamFEStep_diag_eq_convex`, `demOneParamFEStep_diag_mem_Icc`,
  `demOneParamFEStep_eq_fourCorner`, `demOneParamFEStep_mem_Icc_fourCorner`,
  `demOneParamFEStep_mem_Icc_of_mul_nonneg`, `demOneParamFEStep_nonvacuity_witness`,
  `exists_not_mem_Icc_demOneParamFEStep`, `exists_not_mem_Icc_demOneParamFEStep_hllc`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.01083v1`, all symbols in
`Papers.«arxiv-2204.01083»`):
- `\label{beta}`, `\label{Fig:RP}`, lines 446–538, 1810–1817: `posPart*`, `negPart*`,
  `contactFluxIndicator*`, `posPart_contactFluxIndicator*`, `posPart_neg_contactFluxIndicator*`,
  `godunovRightInterfacePhaseInd*`.
- `\label{Cons_terms_Est}`, `\label{RNC_terms_Est}`, `\label{LNC_terms_Est}`,
  `\label{ensamble_semi-discrete_prob}`, `\label{semi-discrete_form}`, `\label{eq:7EM}`,
  `\label{eq:HypStep}`, `\label{eq:HypStep-FEapprox}`, lines 458–576, 842–854, 910–943:
  `demConsNumFlux*`, `demRightNonConsFlux*`, `demLeftNonConsFlux*`, `demBoundaryLagFlux*`,
  `demHyperbolicFluxDiff*`, `demForwardEulerStep*`, `demOneParamSemiDiscreteResidual*`,
  `demOneParamSemiDiscreteResidual_feStep_eq_zero`.
- `\label{prop:r}`, lines 945–1032: `demOneParamFEStep*`, `demOneParamFEStep_eq_affine`,
  `demOneParamFEStep_diag_eq_convex`, `demOneParamFEStep_diag_mem_Icc`,
  `demOneParamFEStep_eq_fourCorner`, `demOneParamFEStep_mem_Icc_fourCorner`,
  `demOneParamFEStep_mem_Icc_of_mul_nonneg`, `demOneParamFEStep_nonvacuity_witness`,
  `exists_not_mem_Icc_demOneParamFEStep`, `exists_not_mem_Icc_demOneParamFEStep_hllc`.

## Formalization notes

- Display discrepancies in `arXiv:2204.01083v1`, Section 3 (`\label{beta}`, line 448):
  `\beta_{i+1/2}^{(p,q)}` prints `U_{i+1}^{(l)}` in place of `U_{i+1}^{(q)}` and lists
  overlapping branches `\sigma \ge 0` (`1`) and `\sigma \le 0` (`-1`) at `\sigma = 0` (resolved
  here by taking `if 0 ≤ σLR then 1 else -1`).
- Statement discrepancy in `arXiv:2204.01083v1`, Section 4.2 (`\label{prop:r}`, lines 945–1032):
  for a spatially constant parameter `rL = rR = r ∈ [0, 1]`, the forward Euler update lies
  between `U(0, 0)` and `U(1, 1)` (`demOneParamFEStep_diag_mem_Icc`), and for `(rL, rR) ∈ [0, 1]^2`
  it lies in the four-corner hull of `{U(0,0), U(1,0), U(0,1), U(1,1)}`
  (`demOneParamFEStep_mem_Icc_fourCorner`) and between `U(0, 0)` and `U(1, 1)` when the two
  cell-interface sensitivities share the same sign (`demOneParamFEStep_mem_Icc_of_mul_nonneg`,
  witnessed by `demOneParamFEStep_nonvacuity_witness`). However, for spatially varying
  `(rL, rR) ∈ [0, 1]^2` (`rL ≠ rR`), the update can exit `[min(U(0,0), U(1,1)), max(U(0,0),
  U(1,1))]` even when all conservative and Lagrangian fluxes are strictly positive with contact
  indicators `β = contactFluxIndicator ∘ σ` (`exists_not_mem_Icc_demOneParamFEStep`), and
  likewise in a physical 3-component stiffened-gas Euler/HLLC state configuration
  (`exists_not_mem_Icc_demOneParamFEStep_hllc`), because line 1024 treats the concatenated 6-vector
  `\mathcal{P}_i^{(k)}(rL, rR)` as lying on `[\mathcal{P}_i^{(k)}(0), \mathcal{P}_i^{(k)}(1)]`.
-/

namespace Papers.arxiv_2204_01083

open CompressibleEuler

@[expose] public section

noncomputable section

/-! ### 1. Positive/Negative Parts, Flux Indicators, and Godunov Right-Interface Phase -/

/-- Positive part $a^+ := \max(a, 0)$ of a real number. -/
def posPart (a : ℝ) : ℝ := max a 0
theorem posPart_def (a : ℝ) : posPart a = max a 0 := rfl
@[simp, grind =] theorem posPart_of_nonneg {a : ℝ} (ha : 0 ≤ a) : posPart a = a := max_eq_left ha
@[simp, grind =] theorem posPart_of_nonpos {a : ℝ} (ha : a ≤ 0) : posPart a = 0 := max_eq_right ha
theorem posPart_nonneg (a : ℝ) : 0 ≤ posPart a := le_max_right a 0

/-- Negative part $a^- := \min(a, 0)$ of a real number. -/
def negPart (a : ℝ) : ℝ := min a 0
theorem negPart_def (a : ℝ) : negPart a = min a 0 := rfl
@[simp, grind =] theorem negPart_of_nonpos {a : ℝ} (ha : a ≤ 0) : negPart a = a := min_eq_left ha
@[simp, grind =] theorem negPart_of_nonneg {a : ℝ} (ha : 0 ≤ a) : negPart a = 0 := min_eq_right ha
theorem negPart_nonpos (a : ℝ) : negPart a ≤ 0 := min_le_right a 0

/-- Identity $a^+ = (a + |a|) / 2$. -/
theorem posPart_eq_half_add_abs (a : ℝ) : posPart a = (a + |a|) / 2 := by
  rcases le_total 0 a with ha | ha
  · rw [posPart_of_nonneg ha, abs_of_nonneg ha]; ring
  · rw [posPart_of_nonpos ha, abs_of_nonpos ha]; ring

/-- Identity $a^- = (a - |a|) / 2$. -/
theorem negPart_eq_half_sub_abs (a : ℝ) : negPart a = (a - |a|) / 2 := by
  rcases le_total 0 a with ha | ha
  · rw [negPart_of_nonneg ha, abs_of_nonneg ha]; ring
  · rw [negPart_of_nonpos ha, abs_of_nonpos ha]; ring

/-- Decomposition $a^+ + a^- = a$. -/
theorem posPart_add_negPart (a : ℝ) : posPart a + negPart a = a := by
  rw [posPart_eq_half_add_abs, negPart_eq_half_sub_abs]; ring

/-- Absolute-value decomposition $a^+ - a^- = |a|$. -/
theorem posPart_sub_negPart (a : ℝ) : posPart a - negPart a = |a| := by
  rw [posPart_eq_half_add_abs, negPart_eq_half_sub_abs]; ring

/-- Negation identity $(-a)^+ = -a^-$. -/
theorem posPart_neg (a : ℝ) : posPart (-a) = -negPart a := by
  rcases le_total 0 a with ha | ha
  · rw [posPart_of_nonpos (neg_nonpos.mpr ha), negPart_of_nonneg ha, neg_zero]
  · rw [posPart_of_nonneg (neg_nonneg.mpr ha), negPart_of_nonpos ha]

/-- Negation identity $(-a)^- = -a^+$. -/
theorem negPart_neg (a : ℝ) : negPart (-a) = -posPart a := by
  have h := posPart_neg (-a); rw [neg_neg] at h; linarith

/-- Contact-wave upwind flux indicator $\beta_{i+1/2}^{(p,q)} \in \{1, -1\}$ (`\label{beta}`). -/
def contactFluxIndicator (σLR : ℝ) : ℝ := if 0 ≤ σLR then 1 else -1
theorem contactFluxIndicator_def (σLR : ℝ) :
    contactFluxIndicator σLR = if 0 ≤ σLR then 1 else -1 := rfl
@[simp, grind =] theorem contactFluxIndicator_of_nonneg {σLR : ℝ} (h : 0 ≤ σLR) :
    contactFluxIndicator σLR = 1 := by rw [contactFluxIndicator_def]; split_ifs; rfl
@[simp, grind =] theorem contactFluxIndicator_of_neg {σLR : ℝ} (h : σLR < 0) :
    contactFluxIndicator σLR = -1 := by
  rw [contactFluxIndicator_def]; split_ifs with h0; exacts [(not_le.mpr h h0).elim, rfl]

/-- Positive upwind weight $(\beta_{i+1/2}^{(p,q)})^+ \in \{1, 0\}$. -/
theorem posPart_contactFluxIndicator (σLR : ℝ) :
    posPart (contactFluxIndicator σLR) = if 0 ≤ σLR then 1 else 0 := by
  split_ifs with h
  · rw [contactFluxIndicator_of_nonneg h, posPart_of_nonneg zero_le_one]
  · rw [contactFluxIndicator_of_neg (not_le.mp h), posPart_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]

/-- Opposite-direction upwind weight $(-\beta_{i+1/2}^{(p,q)})^+ \in \{0, 1\}$. -/
theorem posPart_neg_contactFluxIndicator (σLR : ℝ) :
    posPart (-contactFluxIndicator σLR) = if 0 ≤ σLR then 0 else 1 := by
  split_ifs with h
  · rw [contactFluxIndicator_of_nonneg h, posPart_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
  · rw [contactFluxIndicator_of_neg (not_le.mp h), neg_neg, posPart_of_nonneg zero_le_one]

/-- Quotient identity $(\beta)^+ = \sigma^+ / |\sigma|$ for $\sigma \ne 0$ (Appendix B.3). -/
theorem posPart_contactFluxIndicator_eq_div_abs {σ : ℝ} (hσ : σ ≠ 0) :
    posPart (contactFluxIndicator σ) = posPart σ / |σ| := by
  rw [posPart_contactFluxIndicator]; split_ifs with h
  · rw [posPart_of_nonneg h, abs_of_pos (lt_of_le_of_ne h hσ.symm), div_self hσ]
  · rw [posPart_of_nonpos (not_le.mp h).le, zero_div]

/-- Quotient identity $(-\beta)^+ = -\sigma^- / |\sigma|$ for $\sigma \ne 0$ (Appendix B.3). -/
theorem posPart_neg_contactFluxIndicator_eq_div_abs {σ : ℝ} (hσ : σ ≠ 0) :
    posPart (-contactFluxIndicator σ) = -negPart σ / |σ| := by
  rw [posPart_neg_contactFluxIndicator]; split_ifs with h
  · rw [negPart_of_nonneg h, neg_zero, zero_div]
  · have hn : σ < 0 := not_le.mp h
    rw [negPart_of_nonpos hn.le, abs_of_neg hn, div_self (neg_ne_zero.mpr hσ)]

/-- Godunov right-interface phase indicator $X^{(k)}(x_{i+1/2}, t) \in \{0, 1\}$ along $x / t = 0$
for a $(\Sigma_l, \Sigma_k)$ Riemann problem with contact speed $\sigma_{i+1/2}$ (`\label{Fig:RP}`).
-/
def godunovRightInterfacePhaseInd (σLR : ℝ) : ℝ := if 0 ≤ σLR then 0 else 1
theorem godunovRightInterfacePhaseInd_def (σLR : ℝ) :
    godunovRightInterfacePhaseInd σLR = if 0 ≤ σLR then 0 else 1 := rfl
@[simp, grind =] theorem godunovRightInterfacePhaseInd_of_nonneg {σLR : ℝ} (h : 0 ≤ σLR) :
    godunovRightInterfacePhaseInd σLR = 0 := by
  rw [godunovRightInterfacePhaseInd_def]; split_ifs; rfl
@[simp, grind =] theorem godunovRightInterfacePhaseInd_of_neg {σLR : ℝ} (h : σLR < 0) :
    godunovRightInterfacePhaseInd σLR = 1 := by
  rw [godunovRightInterfacePhaseInd_def]; split_ifs with h0; exacts [(not_le.mpr h h0).elim, rfl]

/-- Equivalence between the Godunov interface indicator (`\label{Fig:RP}`) and $(-\beta)^+$. -/
theorem godunovRightInterfacePhaseInd_eq_posPart_neg_contactFluxIndicator (σLR : ℝ) :
    godunovRightInterfacePhaseInd σLR = posPart (-contactFluxIndicator σLR) := by
  rw [godunovRightInterfacePhaseInd_def, posPart_neg_contactFluxIndicator]

/-- Partition-of-unity identity $X^{(k)}(x_{i+1/2}, t) + (\beta)^+ = 1$ (`\label{Fig:RP}`). -/
theorem godunovRightInterfacePhaseInd_add_posPart_contactFluxIndicator (σLR : ℝ) :
    godunovRightInterfacePhaseInd σLR + posPart (contactFluxIndicator σLR) = 1 := by
  rw [godunovRightInterfacePhaseInd_def, posPart_contactFluxIndicator]; split_ifs <;> ring

/-! ### 2. Semi-Discrete One-Parameter DEM Fluxes and Forward Euler Step -/

section SemiDiscrete

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Conservative numerical interface flux $\mathcal{E}_{i+1/2}[X^{(k)} F]$
(`\label{Cons_terms_Est}`, `\label{semi-discrete_form}`). -/
def demConsNumFlux (P : Fin 2 → Fin 2 → ℝ) (F : Fin 2 → Fin 2 → V)
    (β : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) : V :=
  P k k • F k k + posPart (β k l) • (P k l • F k l) + posPart (-β l k) • (P l k • F l k)
theorem demConsNumFlux_def (P : Fin 2 → Fin 2 → ℝ) (F : Fin 2 → Fin 2 → V)
    (β : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demConsNumFlux P F β k l =
      P k k • F k k + posPart (β k l) • (P k l • F k l) + posPart (-β l k) • (P l k • F l k) := rfl

theorem demConsNumFlux_zero_prob (F : Fin 2 → Fin 2 → V) (β : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demConsNumFlux (fun _ _ ↦ 0) F β k l = 0 := by simp [demConsNumFlux_def]

theorem demConsNumFlux_add_prob (P Q : Fin 2 → Fin 2 → ℝ) (F : Fin 2 → Fin 2 → V)
    (β : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demConsNumFlux (fun p q ↦ P p q + Q p q) F β k l =
      demConsNumFlux P F β k l + demConsNumFlux Q F β k l := by
  simp only [demConsNumFlux_def, add_smul, smul_add]; abel

theorem demConsNumFlux_sub_prob (P Q : Fin 2 → Fin 2 → ℝ) (F : Fin 2 → Fin 2 → V)
    (β : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demConsNumFlux (fun p q ↦ P p q - Q p q) F β k l =
      demConsNumFlux P F β k l - demConsNumFlux Q F β k l := by
  simp only [demConsNumFlux_def, sub_smul, smul_sub]; abel

theorem demConsNumFlux_smul_prob (c : ℝ) (P : Fin 2 → Fin 2 → ℝ) (F : Fin 2 → Fin 2 → V)
    (β : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demConsNumFlux (fun p q ↦ c * P p q) F β k l = c • demConsNumFlux P F β k l := by
  simp only [demConsNumFlux_def, mul_smul, smul_add, smul_comm c]

/-- Topological volume-fraction specialization ($F \equiv 0$): `demConsNumFlux` vanishes. -/
theorem demConsNumFlux_zero_flux (P : Fin 2 → Fin 2 → ℝ) (β : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demConsNumFlux P (fun _ _ ↦ (0 : V)) β k l = 0 := by simp [demConsNumFlux_def]

/-- Right cell-boundary non-conservative Lagrangian flux (`\label{RNC_terms_Est}`). -/
def demRightNonConsFlux (P : Fin 2 → Fin 2 → ℝ) (Flag : Fin 2 → Fin 2 → V)
    (β : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) : V :=
  posPart (-β l k) • (P l k • Flag l k) - posPart (-β k l) • (P k l • Flag k l)
theorem demRightNonConsFlux_def (P : Fin 2 → Fin 2 → ℝ) (Flag : Fin 2 → Fin 2 → V)
    (β : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demRightNonConsFlux P Flag β k l =
      posPart (-β l k) • (P l k • Flag l k) - posPart (-β k l) • (P k l • Flag k l) := rfl

theorem demRightNonConsFlux_zero_prob (Flag : Fin 2 → Fin 2 → V) (β : Fin 2 → Fin 2 → ℝ)
    (k l : Fin 2) :
    demRightNonConsFlux (fun _ _ ↦ 0) Flag β k l = 0 := by simp [demRightNonConsFlux_def]

theorem demRightNonConsFlux_add_prob (P Q : Fin 2 → Fin 2 → ℝ) (Flag : Fin 2 → Fin 2 → V)
    (β : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demRightNonConsFlux (fun p q ↦ P p q + Q p q) Flag β k l =
      demRightNonConsFlux P Flag β k l + demRightNonConsFlux Q Flag β k l := by
  simp only [demRightNonConsFlux_def, add_smul, smul_add]; abel

theorem demRightNonConsFlux_sub_prob (P Q : Fin 2 → Fin 2 → ℝ) (Flag : Fin 2 → Fin 2 → V)
    (β : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demRightNonConsFlux (fun p q ↦ P p q - Q p q) Flag β k l =
      demRightNonConsFlux P Flag β k l - demRightNonConsFlux Q Flag β k l := by
  simp only [demRightNonConsFlux_def, sub_smul, smul_sub]; abel

theorem demRightNonConsFlux_smul_prob (c : ℝ) (P : Fin 2 → Fin 2 → ℝ)
    (Flag : Fin 2 → Fin 2 → V) (β : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demRightNonConsFlux (fun p q ↦ c * P p q) Flag β k l =
      c • demRightNonConsFlux P Flag β k l := by
  simp only [demRightNonConsFlux_def, mul_smul, smul_sub, smul_comm c]

theorem demRightNonConsFlux_swap (P : Fin 2 → Fin 2 → ℝ) (Flag : Fin 2 → Fin 2 → V)
    (β : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demRightNonConsFlux P Flag β l k = -demRightNonConsFlux P Flag β k l := by
  rw [demRightNonConsFlux_def, demRightNonConsFlux_def, neg_sub]

/-- Left cell-boundary non-conservative Lagrangian flux (`\label{LNC_terms_Est}`). -/
def demLeftNonConsFlux (P : Fin 2 → Fin 2 → ℝ) (Flag : Fin 2 → Fin 2 → V)
    (β : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) : V :=
  posPart (β l k) • (P l k • Flag l k) - posPart (β k l) • (P k l • Flag k l)
theorem demLeftNonConsFlux_def (P : Fin 2 → Fin 2 → ℝ) (Flag : Fin 2 → Fin 2 → V)
    (β : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demLeftNonConsFlux P Flag β k l =
      posPart (β l k) • (P l k • Flag l k) - posPart (β k l) • (P k l • Flag k l) := rfl

theorem demLeftNonConsFlux_zero_prob (Flag : Fin 2 → Fin 2 → V) (β : Fin 2 → Fin 2 → ℝ)
    (k l : Fin 2) :
    demLeftNonConsFlux (fun _ _ ↦ 0) Flag β k l = 0 := by simp [demLeftNonConsFlux_def]

theorem demLeftNonConsFlux_add_prob (P Q : Fin 2 → Fin 2 → ℝ) (Flag : Fin 2 → Fin 2 → V)
    (β : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demLeftNonConsFlux (fun p q ↦ P p q + Q p q) Flag β k l =
      demLeftNonConsFlux P Flag β k l + demLeftNonConsFlux Q Flag β k l := by
  simp only [demLeftNonConsFlux_def, add_smul, smul_add]; abel

theorem demLeftNonConsFlux_sub_prob (P Q : Fin 2 → Fin 2 → ℝ) (Flag : Fin 2 → Fin 2 → V)
    (β : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demLeftNonConsFlux (fun p q ↦ P p q - Q p q) Flag β k l =
      demLeftNonConsFlux P Flag β k l - demLeftNonConsFlux Q Flag β k l := by
  simp only [demLeftNonConsFlux_def, sub_smul, smul_sub]; abel

theorem demLeftNonConsFlux_smul_prob (c : ℝ) (P : Fin 2 → Fin 2 → ℝ)
    (Flag : Fin 2 → Fin 2 → V) (β : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demLeftNonConsFlux (fun p q ↦ c * P p q) Flag β k l = c • demLeftNonConsFlux P Flag β k l := by
  simp only [demLeftNonConsFlux_def, mul_smul, smul_sub, smul_comm c]

theorem demLeftNonConsFlux_swap (P : Fin 2 → Fin 2 → ℝ) (Flag : Fin 2 → Fin 2 → V)
    (β : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demLeftNonConsFlux P Flag β l k = -demLeftNonConsFlux P Flag β k l := by
  rw [demLeftNonConsFlux_def, demLeftNonConsFlux_def, neg_sub]

/-- Total cell-boundary non-conservative Lagrangian flux $\mathcal{E}_{boundary}[F^{lag}]_i$
(`\label{semi-discrete_form}`). -/
def demBoundaryLagFlux (PL PR : Fin 2 → Fin 2 → ℝ) (FlagL FlagR : Fin 2 → Fin 2 → V)
    (βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) : V :=
  demLeftNonConsFlux PL FlagL βL k l + demRightNonConsFlux PR FlagR βR k l
theorem demBoundaryLagFlux_def (PL PR : Fin 2 → Fin 2 → ℝ) (FlagL FlagR : Fin 2 → Fin 2 → V)
    (βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demBoundaryLagFlux PL PR FlagL FlagR βL βR k l =
      demLeftNonConsFlux PL FlagL βL k l + demRightNonConsFlux PR FlagR βR k l := rfl

/-- Phase-swap antisymmetry of $\mathcal{E}_{boundary}[F^{lag}]_i$. -/
theorem demBoundaryLagFlux_swap (PL PR : Fin 2 → Fin 2 → ℝ) (FlagL FlagR : Fin 2 → Fin 2 → V)
    (βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demBoundaryLagFlux PL PR FlagL FlagR βL βR l k =
      -demBoundaryLagFlux PL PR FlagL FlagR βL βR k l := by
  rw [demBoundaryLagFlux_def, demBoundaryLagFlux_def, demLeftNonConsFlux_swap,
    demRightNonConsFlux_swap, neg_add]

/-- Two-phase summation cancellation of `demBoundaryLagFlux` across phases `0` and `1`. -/
theorem demBoundaryLagFlux_sum_fin_two (PL PR : Fin 2 → Fin 2 → ℝ)
    (FlagL FlagR : Fin 2 → Fin 2 → V) (βL βR : Fin 2 → Fin 2 → ℝ) :
    demBoundaryLagFlux PL PR FlagL FlagR βL βR 0 1 +
      demBoundaryLagFlux PL PR FlagL FlagR βL βR 1 0 = 0 := by
  rw [demBoundaryLagFlux_swap PL PR FlagL FlagR βL βR 0 1, add_neg_cancel]

/-- Hyperbolic spatial discretization operator $G_i(\mathbf{U}_i)$ (`\label{eq:7EM}`). -/
def demHyperbolicFluxDiff (PL PR : Fin 2 → Fin 2 → ℝ) (FL FR FlagL FlagR : Fin 2 → Fin 2 → V)
    (βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) : V :=
  demConsNumFlux PR FR βR k l - demConsNumFlux PL FL βL k l -
    demBoundaryLagFlux PL PR FlagL FlagR βL βR k l
theorem demHyperbolicFluxDiff_def (PL PR : Fin 2 → Fin 2 → ℝ)
    (FL FR FlagL FlagR : Fin 2 → Fin 2 → V) (βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demHyperbolicFluxDiff PL PR FL FR FlagL FlagR βL βR k l =
      demConsNumFlux PR FR βR k l - demConsNumFlux PL FL βL k l -
        demBoundaryLagFlux PL PR FlagL FlagR βL βR k l := rfl

/-- Forward Euler hyperbolic step $(\alpha_k \mathbf{U}_k)_i^{n+1}$
(`\label{eq:HypStep-FEapprox}`). -/
def demForwardEulerStep (Un : V) (dt dx : ℝ) (PL PR : Fin 2 → Fin 2 → ℝ)
    (FL FR FlagL FlagR : Fin 2 → Fin 2 → V) (βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) : V :=
  Un - (dt / dx) • demHyperbolicFluxDiff PL PR FL FR FlagL FlagR βL βR k l
theorem demForwardEulerStep_def (Un : V) (dt dx : ℝ) (PL PR : Fin 2 → Fin 2 → ℝ)
    (FL FR FlagL FlagR : Fin 2 → Fin 2 → V) (βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demForwardEulerStep Un dt dx PL PR FL FR FlagL FlagR βL βR k l =
      Un - (dt / dx) • demHyperbolicFluxDiff PL PR FL FR FlagL FlagR βL βR k l := rfl

/-- Full semi-discrete one-parameter DEM scheme residual (`LHS - RHS`) for phase `k`
(`\label{semi-discrete_form}`, `main.tex:843`). -/
def demOneParamSemiDiscreteResidual (dt_αkUk : V) (dx nIntDensity : ℝ)
    (αIm αI αIp : Fin 2 → ℝ) (FL FR FlagL FlagR FlagI : Fin 2 → Fin 2 → V)
    (βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) (rL rR : ℝ) : V :=
  dt_αkUk + (1 / dx) •
    (demConsNumFlux (oneParamProb rR αI αIp) FR βR k l -
      demConsNumFlux (oneParamProb rL αIm αI) FL βL k l) -
    (1 / dx) •
      demBoundaryLagFlux (oneParamProb rL αIm αI) (oneParamProb rR αI αIp)
        FlagL FlagR βL βR k l -
    nIntDensity • (FlagI l k - FlagI k l)

theorem demOneParamSemiDiscreteResidual_def (dt_αkUk : V) (dx nIntDensity : ℝ)
    (αIm αI αIp : Fin 2 → ℝ) (FL FR FlagL FlagR FlagI : Fin 2 → Fin 2 → V)
    (βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) (rL rR : ℝ) :
    demOneParamSemiDiscreteResidual dt_αkUk dx nIntDensity αIm αI αIp FL FR FlagL FlagR FlagI
        βL βR k l rL rR =
      dt_αkUk + (1 / dx) •
        (demConsNumFlux (oneParamProb rR αI αIp) FR βR k l -
          demConsNumFlux (oneParamProb rL αIm αI) FL βL k l) -
        (1 / dx) •
          demBoundaryLagFlux (oneParamProb rL αIm αI) (oneParamProb rR αI αIp)
            FlagL FlagR βL βR k l -
        nIntDensity • (FlagI l k - FlagI k l) := rfl

/-- Operator-splitting form of `demOneParamSemiDiscreteResidual` via `demHyperbolicFluxDiff`
(`\label{eq:7EM}`, `main.tex:911`). -/
theorem demOneParamSemiDiscreteResidual_eq_hyperbolic_sub_relax (dt_αkUk : V) (dx nIntDensity : ℝ)
    (αIm αI αIp : Fin 2 → ℝ) (FL FR FlagL FlagR FlagI : Fin 2 → Fin 2 → V)
    (βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) (rL rR : ℝ) :
    demOneParamSemiDiscreteResidual dt_αkUk dx nIntDensity αIm αI αIp FL FR FlagL FlagR FlagI
        βL βR k l rL rR =
      dt_αkUk + (1 / dx) •
        demHyperbolicFluxDiff (oneParamProb rL αIm αI) (oneParamProb rR αI αIp)
          FL FR FlagL FlagR βL βR k l -
        nIntDensity • (FlagI l k - FlagI k l) := by
  rw [demOneParamSemiDiscreteResidual_def, demHyperbolicFluxDiff_def]; module

end SemiDiscrete

/-- Topological volume-fraction specialization ($F \equiv 0$, $F^{\mathrm{lag}} = -\sigma$):
the two phase volume-fraction boundary fluxes sum to zero. -/
theorem demBoundaryLagFlux_topological_sum_fin_two (PL PR : Fin 2 → Fin 2 → ℝ)
    (σL σR : Fin 2 → Fin 2 → ℝ) (βL βR : Fin 2 → Fin 2 → ℝ) :
    demBoundaryLagFlux PL PR (fun p q ↦ lagrangianFlux (0 : ℝ) 1 (σL p q))
        (fun p q ↦ lagrangianFlux (0 : ℝ) 1 (σR p q)) βL βR 0 1 +
      demBoundaryLagFlux PL PR (fun p q ↦ lagrangianFlux (0 : ℝ) 1 (σL p q))
        (fun p q ↦ lagrangianFlux (0 : ℝ) 1 (σR p q)) βL βR 1 0 = 0 :=
  demBoundaryLagFlux_sum_fin_two PL PR _ _ βL βR

/-- Saturation conservation of the topological volume-fraction hyperbolic operator ($F \equiv 0$,
$F^{\mathrm{lag}} = -\sigma$). -/
theorem demHyperbolicFluxDiff_topological_sum_fin_two (PL PR : Fin 2 → Fin 2 → ℝ)
    (σL σR : Fin 2 → Fin 2 → ℝ) (βL βR : Fin 2 → Fin 2 → ℝ) :
    demHyperbolicFluxDiff PL PR (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ 0)
        (fun p q ↦ lagrangianFlux (0 : ℝ) 1 (σL p q))
        (fun p q ↦ lagrangianFlux (0 : ℝ) 1 (σR p q)) βL βR 0 1 +
      demHyperbolicFluxDiff PL PR (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ 0)
        (fun p q ↦ lagrangianFlux (0 : ℝ) 1 (σL p q))
        (fun p q ↦ lagrangianFlux (0 : ℝ) 1 (σR p q)) βL βR 1 0 = 0 := by
  simp only [demHyperbolicFluxDiff_def, demConsNumFlux_zero_flux, sub_self, zero_sub,
    ← neg_add, demBoundaryLagFlux_topological_sum_fin_two, neg_zero]

/-! ### 3. Proposition 4 (`\label{prop:r}`): Convexity Bounds & Spatially Varying Counterexample -/

section PropR

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- One-parameter forward Euler hyperbolic update $(\alpha_k \mathbf{U}_k)_i^{n+1}(r_L, r_R)$
obtained by substituting `oneParamProb rL αIm αI` and `oneParamProb rR αI αIp` into
`demForwardEulerStep` (`\label{eq:HypStep-FEapprox}`). -/
def demOneParamFEStep (Un : V) (dt dx : ℝ) (αIm αI αIp : Fin 2 → ℝ)
    (FL FR FlagL FlagR : Fin 2 → Fin 2 → V) (βL βR : Fin 2 → Fin 2 → ℝ)
    (k l : Fin 2) (rL rR : ℝ) : V :=
  demForwardEulerStep Un dt dx (oneParamProb rL αIm αI) (oneParamProb rR αI αIp)
    FL FR FlagL FlagR βL βR k l
theorem demOneParamFEStep_def (Un : V) (dt dx : ℝ) (αIm αI αIp : Fin 2 → ℝ)
    (FL FR FlagL FlagR : Fin 2 → Fin 2 → V) (βL βR : Fin 2 → Fin 2 → ℝ)
    (k l : Fin 2) (rL rR : ℝ) :
    demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l rL rR =
      demForwardEulerStep Un dt dx (oneParamProb rL αIm αI) (oneParamProb rR αI αIp)
        FL FR FlagL FlagR βL βR k l := rfl

/-- Forward Euler hyperbolic update `demOneParamFEStep` solves the relaxation-free
(`nIntDensity = 0`) semi-discrete residual equation (`\label{eq:HypStep-FEapprox}`). -/
theorem demOneParamSemiDiscreteResidual_feStep_eq_zero (Un : V) {dt : ℝ} (hdt : dt ≠ 0) (dx : ℝ)
    (αIm αI αIp : Fin 2 → ℝ) (FL FR FlagL FlagR FlagI : Fin 2 → Fin 2 → V)
    (βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) (rL rR : ℝ) :
    demOneParamSemiDiscreteResidual
      ((1 / dt) • (demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l rL rR - Un))
      dx 0 αIm αI αIp FL FR FlagL FlagR FlagI βL βR k l rL rR = 0 := by
  rw [demOneParamSemiDiscreteResidual_eq_hyperbolic_sub_relax, zero_smul, sub_zero,
    demOneParamFEStep_def, demForwardEulerStep_def, sub_sub_cancel_left, smul_neg,
    ← neg_smul, ← mul_smul, show -(1 / dt) * (dt / dx) = -(1 / dx) by field_simp [hdt],
    neg_smul, neg_add_cancel]

private lemma oneParamProb_eq_add_sub (r : ℝ) (αL αR : Fin 2 → ℝ) (p q : Fin 2) :
    oneParamProb r αL αR p q =
      stratifiedProb αL αR p q + r * (dispersedProb αL αR p q - stratifiedProb αL αR p q) := by
  rw [oneParamProb_def]; ring

/-- Affine decomposition of `demOneParamFEStep` in `(rL, rR)` (`\label{prop:r}`). -/
theorem demOneParamFEStep_eq_affine (Un : V) (dt dx : ℝ) (αIm αI αIp : Fin 2 → ℝ)
    (FL FR FlagL FlagR : Fin 2 → Fin 2 → V) (βL βR : Fin 2 → Fin 2 → ℝ)
    (k l : Fin 2) (rL rR : ℝ) :
    demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l rL rR =
      demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 0 +
      rL • (demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 1 0 -
        demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 0) +
      rR • (demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 1 -
        demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 0) := by
  have hP : ∀ (r : ℝ) (αL αR : Fin 2 → ℝ),
      oneParamProb r αL αR = fun p q ↦
        stratifiedProb αL αR p q + r * (dispersedProb αL αR p q - stratifiedProb αL αR p q) :=
    fun r αL αR ↦ funext fun p ↦ funext fun q ↦ oneParamProb_eq_add_sub r αL αR p q
  simp only [demOneParamFEStep_def, hP, demForwardEulerStep_def, demHyperbolicFluxDiff_def,
    demBoundaryLagFlux_def, demConsNumFlux_add_prob, demConsNumFlux_sub_prob,
    demConsNumFlux_smul_prob, demLeftNonConsFlux_add_prob, demLeftNonConsFlux_sub_prob,
    demLeftNonConsFlux_smul_prob, demRightNonConsFlux_add_prob, demRightNonConsFlux_sub_prob,
    demRightNonConsFlux_smul_prob, smul_add, smul_sub, smul_comm (dt / dx),
    zero_smul, one_smul]
  abel

private lemma demOneParamFEStep_diag_diff_eq (Un : V) (dt dx : ℝ) (αIm αI αIp : Fin 2 → ℝ)
    (FL FR FlagL FlagR : Fin 2 → Fin 2 → V) (βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 1 1 -
        demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 0 =
      (demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 1 0 -
        demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 0) +
      (demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 1 -
        demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 0) := by
  have h := demOneParamFEStep_eq_affine Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 1 1
  simp only [one_smul] at h; rw [h]; abel

/-- Uniform-`r` convex combination identity `U(r, r) = (1 - r) • U(0, 0) + r • U(1, 1)`. -/
theorem demOneParamFEStep_diag_eq_convex (Un : V) (dt dx : ℝ) (αIm αI αIp : Fin 2 → ℝ)
    (FL FR FlagL FlagR : Fin 2 → Fin 2 → V) (βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) (r : ℝ) :
    demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l r r =
      (1 - r) • demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 0 +
      r • demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 1 1 := by
  rw [demOneParamFEStep_eq_affine, add_assoc, ← smul_add, ← demOneParamFEStep_diag_diff_eq,
    sub_smul, one_smul, smul_sub]
  abel

/-- Four-corner bilinear convex hull expansion of `demOneParamFEStep ... rL rR`. -/
theorem demOneParamFEStep_eq_fourCorner (Un : V) (dt dx : ℝ) (αIm αI αIp : Fin 2 → ℝ)
    (FL FR FlagL FlagR : Fin 2 → Fin 2 → V) (βL βR : Fin 2 → Fin 2 → ℝ)
    (k l : Fin 2) (rL rR : ℝ) :
    demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l rL rR =
      ((1 - rL) * (1 - rR)) •
        demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 0 +
      (rL * (1 - rR)) •
        demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 1 0 +
      ((1 - rL) * rR) •
        demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 1 +
      (rL * rR) •
        demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 1 1 := by
  have h := demOneParamFEStep_eq_affine Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 1 1
  simp only [one_smul] at h
  rw [demOneParamFEStep_eq_affine Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l rL rR, h]
  simp only [sub_mul, one_mul, mul_sub, mul_one, sub_smul, smul_add, smul_sub, one_smul]
  abel

end PropR

private lemma convex_two_mem_Icc {r a b : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (1 - r) * a + r * b ∈ Set.Icc (min a b) (max a b) := by
  have hr1 : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
  refine ⟨?_, ?_⟩
  · linarith [mul_nonneg hr1 (sub_nonneg.mpr (min_le_left a b)),
      mul_nonneg hr.1 (sub_nonneg.mpr (min_le_right a b))]
  · linarith [mul_nonneg hr1 (sub_nonneg.mpr (le_max_left a b)),
      mul_nonneg hr.1 (sub_nonneg.mpr (le_max_right a b))]

private lemma convex_four_mem_Icc {rL rR a b c d : ℝ}
    (hrL : rL ∈ Set.Icc (0 : ℝ) 1) (hrR : rR ∈ Set.Icc (0 : ℝ) 1) :
    (1 - rL) * (1 - rR) * a + rL * (1 - rR) * b + (1 - rL) * rR * c + rL * rR * d ∈
      Set.Icc (min (min a b) (min c d)) (max (max a b) (max c d)) := by
  have h1 := convex_two_mem_Icc (a := a) (b := b) hrL
  have h2 := convex_two_mem_Icc (a := c) (b := d) hrL
  have h3 := convex_two_mem_Icc (a := (1 - rL) * a + rL * b) (b := (1 - rL) * c + rL * d) hrR
  rw [show (1 - rL) * (1 - rR) * a + rL * (1 - rR) * b + (1 - rL) * rR * c + rL * rR * d =
    (1 - rR) * ((1 - rL) * a + rL * b) + rR * ((1 - rL) * c + rL * d) by ring]
  exact ⟨(min_le_min h1.1 h2.1).trans h3.1, h3.2.trans (max_le_max h1.2 h2.2)⟩

/-- Unconditional uniform-`r` monotonicity enclosure (`rL = rR = r ∈ [0, 1]`) for Proposition 4
(`\label{prop:r}`). -/
theorem demOneParamFEStep_diag_mem_Icc {m : ℕ} (Un : Fin m → ℝ) (dt dx : ℝ)
    (αIm αI αIp : Fin 2 → ℝ) (FL FR FlagL FlagR : Fin 2 → Fin 2 → Fin m → ℝ)
    (βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (j : Fin m) :
    demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l r r j ∈
      Set.Icc
        (min (demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 0 j)
          (demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 1 1 j))
        (max (demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 0 j)
          (demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 1 1 j)) := by
  have hev := congr_fun (demOneParamFEStep_diag_eq_convex Un dt dx αIm αI αIp FL FR FlagL FlagR
    βL βR k l r) j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hev
  exact hev ▸ convex_two_mem_Icc hr

/-- Unconditional four-corner hull enclosure for independent `(rL, rR) ∈ [0, 1]^2`. -/
theorem demOneParamFEStep_mem_Icc_fourCorner {m : ℕ} (Un : Fin m → ℝ) (dt dx : ℝ)
    (αIm αI αIp : Fin 2 → ℝ) (FL FR FlagL FlagR : Fin 2 → Fin 2 → Fin m → ℝ)
    (βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) {rL rR : ℝ}
    (hrL : rL ∈ Set.Icc (0 : ℝ) 1) (hrR : rR ∈ Set.Icc (0 : ℝ) 1) (j : Fin m) :
    let U00 := demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 0 j
    let U10 := demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 1 0 j
    let U01 := demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 1 j
    let U11 := demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 1 1 j
    demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l rL rR j ∈
      Set.Icc (min (min U00 U10) (min U01 U11)) (max (max U00 U10) (max U01 U11)) := by
  dsimp only
  have hev := congr_fun (demOneParamFEStep_eq_fourCorner Un dt dx αIm αI αIp FL FR FlagL FlagR
    βL βR k l rL rR) j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hev
  exact hev ▸ convex_four_mem_Icc hrL hrR

/-- Sufficient same-sign sensitivity condition for `U(rL, rR) j ∈ [min(U00, U11), max(U00, U11)]`.
-/
theorem demOneParamFEStep_mem_Icc_of_mul_nonneg {m : ℕ} (Un : Fin m → ℝ) (dt dx : ℝ)
    (αIm αI αIp : Fin 2 → ℝ) (FL FR FlagL FlagR : Fin 2 → Fin 2 → Fin m → ℝ)
    (βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) {rL rR : ℝ}
    (hrL : rL ∈ Set.Icc (0 : ℝ) 1) (hrR : rR ∈ Set.Icc (0 : ℝ) 1) (j : Fin m)
    (hsame : 0 ≤
      (demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 1 0 j -
        demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 0 j) *
      (demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 1 j -
        demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 0 j)) :
    demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l rL rR j ∈
      Set.Icc
        (min (demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 0 j)
          (demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 1 1 j))
        (max (demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 0 0 j)
          (demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l 1 1 j)) := by
  have hev := congr_fun (demOneParamFEStep_eq_affine Un dt dx αIm αI αIp FL FR FlagL FlagR
    βL βR k l rL rR) j
  have h11 := congr_fun (demOneParamFEStep_diag_diff_eq Un dt dx αIm αI αIp FL FR FlagL FlagR
    βL βR k l) j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hev h11
  rw [hev]
  rcases mul_nonneg_iff.mp hsame with ⟨hdL, hdR⟩ | ⟨hdL, hdR⟩
  · exact ⟨(min_le_left _ _).trans (by nlinarith [hrL.1, hrR.1]),
      le_trans (by nlinarith [hrL.2, hrR.2, h11]) (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (by nlinarith [hrL.2, hrR.2, h11]),
      le_trans (by nlinarith [hrL.1, hrR.1]) (le_max_left _ _)⟩

private lemma forall_fin_two_sl {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (p : Fin 2) : P p := by
  fin_cases p; exacts [h0, h1]

private lemma forall_fin_three_sl {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (m : Fin 3) : P m := by fin_cases m; exacts [h0, h1, h2]

private lemma isSaturatedVolFrac_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsSaturatedVolFrac ![a, b] :=
  IsSaturatedVolFrac.of_nonneg_of_add_eq_one (forall_fin_two_sl ha hb) hab

/-- Standing-hypothesis non-vacuity witness for `demOneParamFEStep_diag_mem_Icc`,
`demOneParamFEStep_mem_Icc_fourCorner`, and `demOneParamFEStep_mem_Icc_of_mul_nonneg`: saturated
volume fractions in `(0, 1)`, strictly positive conservative and Lagrangian fluxes, contact-speed
indicators `β = contactFluxIndicator ∘ σ`, `U(0, 0) ≠ U(1, 1)`, and `U(1/2, 1/2)` strictly inside
the interval `(min(U(0, 0), U(1, 1)), max(U(0, 0), U(1, 1)))`. -/
theorem demOneParamFEStep_nonvacuity_witness :
    ∃ (Un : Fin 1 → ℝ) (dt dx : ℝ) (αIm αI αIp : Fin 2 → ℝ)
      (FL FR FlagL FlagR : Fin 2 → Fin 2 → Fin 1 → ℝ)
      (σL σR βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) (rL rR : ℝ),
      let U := demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l
      0 < dt ∧ 0 < dx ∧ (∀ j, 0 < Un j) ∧
      IsSaturatedVolFrac αIm ∧ IsSaturatedVolFrac αI ∧ IsSaturatedVolFrac αIp ∧
      (∀ p, αIm p ∈ Set.Ioo (0 : ℝ) 1 ∧ αI p ∈ Set.Ioo (0 : ℝ) 1 ∧
        αIp p ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ p q j, 0 < FL p q j ∧ 0 < FR p q j ∧ 0 < FlagL p q j ∧ 0 < FlagR p q j) ∧
      βL = (fun p q ↦ contactFluxIndicator (σL p q)) ∧
      βR = (fun p q ↦ contactFluxIndicator (σR p q)) ∧
      k ≠ l ∧ rL = 1 / 2 ∧ rR = 1 / 2 ∧
      rL ∈ Set.Icc (0 : ℝ) 1 ∧ rR ∈ Set.Icc (0 : ℝ) 1 ∧
      0 < (U 1 0 0 - U 0 0 0) * (U 0 1 0 - U 0 0 0) ∧ U 0 0 0 ≠ U 1 1 0 ∧
      U rL rR 0 ∈ Set.Ioo (min (U 0 0 0) (U 1 1 0)) (max (U 0 0 0) (U 1 1 0)) ∧
      U rL rR 0 ∈ Set.Icc (min (U 0 0 0) (U 1 1 0)) (max (U 0 0 0) (U 1 1 0)) ∧
      U rL rR 0 ∈ Set.Icc (min (min (U 0 0 0) (U 1 0 0)) (min (U 0 1 0) (U 1 1 0)))
        (max (max (U 0 0 0) (U 1 0 0)) (max (U 0 1 0) (U 1 1 0))) := by
  let Un : Fin 1 → ℝ := fun _ ↦ 1
  let αIm : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let αI : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let αIp : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let F : Fin 2 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let FlagL : Fin 2 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1 / 2
  let FlagR : Fin 2 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 2
  let σ : Fin 2 → Fin 2 → ℝ := fun p q ↦ if p = 0 ∧ q = 1 then 1 else -1
  let β : Fin 2 → Fin 2 → ℝ := fun p q ↦ contactFluxIndicator (σ p q)
  have heval : ∀ rL rR : ℝ,
      demOneParamFEStep Un 1 1 αIm αI αIp F F FlagL FlagR β β 0 1 rL rR 0 =
        5 / 4 + rL / 8 + rR / 4 := fun rL rR ↦ by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [demOneParamFEStep_def, demForwardEulerStep_def, demHyperbolicFluxDiff_def,
      demBoundaryLagFlux_def, demLeftNonConsFlux_def, demRightNonConsFlux_def,
      demConsNumFlux_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Un, F, FlagL,
      FlagR, β, σ, oneParamProb_diag_of_ne _ _ _ h01, oneParamProb_of_ne _ _ _ h01,
      oneParamProb_of_ne _ _ _ h01.symm]
    simp only [αIm, αI, αIp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num [contactFluxIndicator_def]; ring
  have hr_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  refine ⟨Un, 1, 1, αIm, αI, αIp, F, F, FlagL, FlagR, σ, σ, β, β, 0, 1, 1 / 2, 1 / 2,
    zero_lt_one, zero_lt_one, fun _ ↦ zero_lt_one,
    isSaturatedVolFrac_pair (by norm_num) (by norm_num) (by norm_num),
    isSaturatedVolFrac_pair (by norm_num) (by norm_num) (by norm_num),
    isSaturatedVolFrac_pair (by norm_num) (by norm_num) (by norm_num),
    forall_fin_two_sl (by norm_num [αIm, αI, αIp]) (by norm_num [αIm, αI, αIp]),
    fun _ _ _ ↦ ⟨zero_lt_one, zero_lt_one, by norm_num [FlagL], by norm_num [FlagR]⟩,
    rfl, rfl, by decide, rfl, rfl, hr_mem, hr_mem,
    by rw [heval 1 0, heval 0 0, heval 0 1]; norm_num,
    by rw [heval 0 0, heval 1 1]; norm_num,
    by rw [heval 0 0, heval 1 1, heval (1 / 2) (1 / 2)]; norm_num,
    demOneParamFEStep_diag_mem_Icc Un 1 1 αIm αI αIp F F FlagL FlagR β β 0 1 hr_mem 0,
    demOneParamFEStep_mem_Icc_fourCorner Un 1 1 αIm αI αIp F F FlagL FlagR β β 0 1
      hr_mem hr_mem 0⟩

/-- Genuine counterexample for spatially varying `(rL, rR) ∈ [0, 1]^2` (`\label{prop:r}`):
with saturated volume fractions `![1/4, 3/4]`, `![1/2, 1/2]`, `![3/4, 1/4]`, strictly positive
conservative and Lagrangian fluxes `F ≡ 1`, `Flag ≡ 1 / 2`, contact indicators
`β = contactFluxIndicator ∘ σ` for `σ p q = if p = 0 ∧ q = 1 then 1 else -1`, `Un = 9 / 8`,
`dt = dx = 1`, and `(rL, rR) = (1, 0)`, one gets `U(0, 0) = U(1, 1) = 1` whereas
`U(1, 0) = 9 / 8 ∉ [1, 1]`. -/
theorem exists_not_mem_Icc_demOneParamFEStep :
    ∃ (Un dt dx : ℝ) (αIm αI αIp : Fin 2 → ℝ) (FL FR FlagL FlagR : Fin 2 → Fin 2 → ℝ)
      (σL σR βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) (rL rR : ℝ),
      let U := demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l
      0 < Un ∧ 0 < dt ∧ 0 < dx ∧
      IsSaturatedVolFrac αIm ∧ IsSaturatedVolFrac αI ∧ IsSaturatedVolFrac αIp ∧
      (∀ p q, 0 < FL p q) ∧ (∀ p q, 0 < FR p q) ∧
      (∀ p q, 0 < FlagL p q) ∧ (∀ p q, 0 < FlagR p q) ∧
      βL = (fun p q ↦ contactFluxIndicator (σL p q)) ∧
      βR = (fun p q ↦ contactFluxIndicator (σR p q)) ∧
      k ≠ l ∧ rL ∈ Set.Icc (0 : ℝ) 1 ∧ rR ∈ Set.Icc (0 : ℝ) 1 ∧
      U 0 0 = 1 ∧ U 1 1 = 1 ∧ U rL rR = 9 / 8 ∧
      U rL rR ∉ Set.Icc (min (U 0 0) (U 1 1)) (max (U 0 0) (U 1 1)) := by
  let αIm : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let αI : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let αIp : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let F : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let Flag : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let σ : Fin 2 → Fin 2 → ℝ := fun p q ↦ if p = 0 ∧ q = 1 then 1 else -1
  let β : Fin 2 → Fin 2 → ℝ := fun p q ↦ contactFluxIndicator (σ p q)
  have heval : ∀ rL rR : ℝ,
      demOneParamFEStep (9 / 8) 1 1 αIm αI αIp F F Flag Flag β β 0 1 rL rR =
        1 + (rL - rR) / 8 := fun rL rR ↦ by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [demOneParamFEStep_def, demForwardEulerStep_def, demHyperbolicFluxDiff_def,
      demBoundaryLagFlux_def, demLeftNonConsFlux_def, demRightNonConsFlux_def,
      demConsNumFlux_def, Flag, F, β, σ, smul_eq_mul, mul_one,
      oneParamProb_diag_of_ne _ _ _ h01, oneParamProb_of_ne _ _ _ h01,
      oneParamProb_of_ne _ _ _ h01.symm]
    simp only [αIm, αI, αIp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num [contactFluxIndicator_def]; ring
  refine ⟨9 / 8, 1, 1, αIm, αI, αIp, F, F, Flag, Flag, σ, σ, β, β, 0, 1, 1, 0,
    by norm_num, zero_lt_one, zero_lt_one,
    isSaturatedVolFrac_pair (by norm_num) (by norm_num) (by norm_num),
    isSaturatedVolFrac_pair (by norm_num) (by norm_num) (by norm_num),
    isSaturatedVolFrac_pair (by norm_num) (by norm_num) (by norm_num),
    fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one,
    fun _ _ ↦ by norm_num [Flag], fun _ _ ↦ by norm_num [Flag],
    rfl, rfl, by decide, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩,
    by rw [heval]; norm_num, by rw [heval]; norm_num, by rw [heval]; norm_num,
    by rw [heval 0 0, heval 1 1, heval 1 0]; norm_num⟩

/-- Genuine three-component physical 1D Euler / Toro HLLC counterexample to Proposition 4
(`\label{prop:r}`, `main.tex:945-1032`) using stiffened-gas states (`stiffenedGasPrimState`),
`hllcFlux`, `hllcLagFlux`, and `contactFluxIndicator (hllcContactSpeed ...)`: all three components
of `FL` and `FR` are strictly positive, all components of `FlagL` and `FlagR` are nonnegative with
strictly positive momentum and energy components, yet component `0` (phasic mass) at `(rL, rR) =
(1, 0)` exits `[min(U00 0, U11 0), max(U00 0, U11 0)]`. -/
theorem exists_not_mem_Icc_demOneParamFEStep_hllc :
    ∃ (Un : Fin 3 → ℝ) (dt dx : ℝ) (αIm αI αIp : Fin 2 → ℝ)
      (VIm VI VIp : Fin 2 → EulerPrimState) (γ π₀ : Fin 2 → ℝ)
      (FL FR FlagL FlagR : Fin 2 → Fin 2 → Fin 3 → ℝ)
      (βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) (rL rR : ℝ),
      let U := demOneParamFEStep Un dt dx αIm αI αIp FL FR FlagL FlagR βL βR k l
      0 < dt ∧ 0 < dx ∧ (∀ m, 0 < Un m) ∧
      IsSaturatedVolFrac αIm ∧ IsSaturatedVolFrac αI ∧ IsSaturatedVolFrac αIp ∧
      (∀ p, 1 < γ p ∧ 0 ≤ π₀ p ∧ 0 < (VIm p).ρ ∧ 0 < (VI p).ρ ∧ 0 < (VIp p).ρ ∧
        0 < (VIm p).p + π₀ p ∧ 0 < (VI p).p + π₀ p ∧ 0 < (VIp p).p + π₀ p ∧
        VIm p = stiffenedGasPrimState (γ p) (π₀ p) (VIm p).ρ (VIm p).u (VIm p).p ∧
        VI p = stiffenedGasPrimState (γ p) (π₀ p) (VI p).ρ (VI p).u (VI p).p ∧
        VIp p = stiffenedGasPrimState (γ p) (π₀ p) (VIp p).ρ (VIp p).u (VIp p).p) ∧
      FL = (fun p q ↦ hllcFlux (VIm p) (VI q)) ∧
      FR = (fun p q ↦ hllcFlux (VI p) (VIp q)) ∧
      FlagL = (fun p q ↦ hllcLagFlux (VIm p) (VI q)) ∧
      FlagR = (fun p q ↦ hllcLagFlux (VI p) (VIp q)) ∧
      βL = (fun p q ↦ contactFluxIndicator (hllcContactSpeed (VIm p) (VI q))) ∧
      βR = (fun p q ↦ contactFluxIndicator (hllcContactSpeed (VI p) (VIp q))) ∧
      (∀ p q m, 0 < FL p q m) ∧ (∀ p q m, 0 < FR p q m) ∧
      (∀ p q m, 0 ≤ FlagL p q m) ∧ (∀ p q m, 0 ≤ FlagR p q m) ∧
      (∀ p q, 0 < FlagL p q 1 ∧ 0 < FlagL p q 2) ∧
      (∀ p q, 0 < FlagR p q 1 ∧ 0 < FlagR p q 2) ∧
      k ≠ l ∧ rL ∈ Set.Icc (0 : ℝ) 1 ∧ rR ∈ Set.Icc (0 : ℝ) 1 ∧
      U rL rR 0 ∉ Set.Icc (min (U 0 0 0) (U 1 1 0)) (max (U 0 0 0) (U 1 1 0)) := by
  let γ : Fin 2 → ℝ := fun p ↦ if p = 0 then 7 / 5 else 22 / 5
  let π₀ : Fin 2 → ℝ := fun _ ↦ 0
  let V₀ : EulerPrimState := stiffenedGasPrimState (7 / 5) 0 7 1 20
  let V₁ : EulerPrimState := stiffenedGasPrimState (22 / 5) 0 22 2 80
  let V : Fin 2 → EulerPrimState := fun p ↦ if p = 0 then V₀ else V₁
  have ha0 : V₀.a = 2 := by
    rw [stiffenedGasPrimState_a, stiffenedGasSoundSpeed_def, stiffenedGasSoundSpeedSq_def,
      show (7 / 5 : ℝ) * (20 + 0) / 7 = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have ha1 : V₁.a = 4 := by
    rw [stiffenedGasPrimState_a, stiffenedGasSoundSpeed_def, stiffenedGasSoundSpeedSq_def,
      show (22 / 5 : ℝ) * (80 + 0) / 22 = 4 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have hE0 : V₀.totalEnergy = 107 / 14 := by
    rw [EulerPrimState.totalEnergy_def, specificTotalEnergy_def, stiffenedGasPrimState_e,
      stiffenedGasInternalEnergy_def]; norm_num [V₀]
  have hE1 : V₁.totalEnergy = 574 / 187 := by
    rw [EulerPrimState.totalEnergy_def, specificTotalEnergy_def, stiffenedGasPrimState_e,
      stiffenedGasInternalEnergy_def]; norm_num [V₁]
  have hSL01 : hllcLeftSpeed V₀ V₁ = -2 := by rw [hllcLeftSpeed_def, ha0, ha1]; norm_num [V₀, V₁]
  have hSR01 : hllcRightSpeed V₀ V₁ = 6 := by rw [hllcRightSpeed_def, ha0, ha1]; norm_num [V₀, V₁]
  have hSL10 : hllcLeftSpeed V₁ V₀ = -2 := by rw [hllcLeftSpeed_def, ha0, ha1]; norm_num [V₀, V₁]
  have hSR10 : hllcRightSpeed V₁ V₀ = 6 := by rw [hllcRightSpeed_def, ha0, ha1]; norm_num [V₀, V₁]
  have hSc01 : hllcContactSpeed V₀ V₁ = 137 / 109 := by
    rw [hllcContactSpeed_def, hSL01, hSR01]; norm_num [V₀, V₁]
  have hSc10 : hllcContactSpeed V₁ V₀ = 271 / 123 := by
    rw [hllcContactSpeed_def, hSL10, hSR10]; norm_num [V₀, V₁]
  have hp01 : hllcStarPressure V₀ V₁ = 1592 / 109 := by
    rw [hllcStarPressure_def, hSL01, hSc01]; norm_num [V₀, V₁]
  have hp10 : hllcStarPressure V₁ V₀ = 7640 / 123 := by
    rw [hllcStarPressure_def, hSL10, hSc10]; norm_num [V₀, V₁]
  have hSc_pos : ∀ p q : Fin 2, 0 < hllcContactSpeed (V p) (V q) := forall_fin_two_sl
    (forall_fin_two_sl (show 0 < hllcContactSpeed V₀ V₀ from by
      rw [hllcContactSpeed_self (by norm_num [V₀]) (ha0 ▸ zero_lt_two)]; norm_num [V₀])
      (hSc01 ▸ by norm_num))
    (forall_fin_two_sl (hSc10 ▸ by norm_num) (show 0 < hllcContactSpeed V₁ V₁ from by
      rw [hllcContactSpeed_self (by norm_num [V₁]) (ha1 ▸ by norm_num)]; norm_num [V₁]))
  have hp_pos : ∀ p q : Fin 2, 0 < hllcStarPressure (V p) (V q) := forall_fin_two_sl
    (forall_fin_two_sl (show 0 < hllcStarPressure V₀ V₀ from by
      rw [hllcStarPressure_self (by norm_num [V₀]) (ha0 ▸ zero_lt_two)]; norm_num [V₀])
      (hp01 ▸ by norm_num))
    (forall_fin_two_sl (hp10 ▸ by norm_num) (show 0 < hllcStarPressure V₁ V₁ from by
      rw [hllcStarPressure_self (by norm_num [V₁]) (ha1 ▸ by norm_num)]; norm_num [V₁]))
  let FL : Fin 2 → Fin 2 → Fin 3 → ℝ := fun p q ↦ hllcFlux (V p) (V q)
  let FlagL : Fin 2 → Fin 2 → Fin 3 → ℝ := fun p q ↦ hllcLagFlux (V p) (V q)
  let βL : Fin 2 → Fin 2 → ℝ := fun p q ↦ contactFluxIndicator (hllcContactSpeed (V p) (V q))
  have hFlag_split : ∀ p q : Fin 2,
      FlagL p q = hllcStarPressure (V p) (V q) • eulerPressureDir (hllcContactSpeed (V p) (V q)) :=
    forall_fin_two_sl
      (forall_fin_two_sl
        (show hllcLagFlux V₀ V₀ = _ from hllcLagFlux_eq_splitting_of_subsonic
          (by rw [hllcLeftSpeed_self, ha0]; norm_num [V₀])
          (by rw [hllcRightSpeed_self, ha0]; norm_num [V₀])
          (by norm_num [V₀]) (by norm_num [V₀]) (ha0 ▸ zero_lt_two) (ha0 ▸ zero_lt_two))
        (show hllcLagFlux V₀ V₁ = _ from hllcLagFlux_eq_splitting_of_subsonic
          (hSL01 ▸ by norm_num) (hSR01 ▸ by norm_num)
          (by norm_num [V₀]) (by norm_num [V₁]) (ha0 ▸ zero_lt_two) (ha1 ▸ by norm_num)))
      (forall_fin_two_sl
        (show hllcLagFlux V₁ V₀ = _ from hllcLagFlux_eq_splitting_of_subsonic
          (hSL10 ▸ by norm_num) (hSR10 ▸ by norm_num)
          (by norm_num [V₁]) (by norm_num [V₀]) (ha1 ▸ by norm_num) (ha0 ▸ zero_lt_two))
        (show hllcLagFlux V₁ V₁ = _ from hllcLagFlux_eq_splitting_of_subsonic
          (by rw [hllcLeftSpeed_self, ha1]; norm_num [V₁])
          (by rw [hllcRightSpeed_self, ha1]; norm_num [V₁])
          (by norm_num [V₁]) (by norm_num [V₁]) (ha1 ▸ by norm_num) (ha1 ▸ by norm_num)))
  have hF00 : FL 0 0 = V₀.physFlux := by
    change hllcFlux V₀ V₀ = _; exact hllcFlux_self (by norm_num [V₀]) (ha0 ▸ zero_lt_two)
  have hF11 : FL 1 1 = V₁.physFlux := by
    change hllcFlux V₁ V₁ = _; exact hllcFlux_self (by norm_num [V₁]) (ha1 ▸ by norm_num)
  have hF01 : FL 0 1 = hllcStarFluxSide V₀ (-2) (137 / 109) := by
    change hllcFlux V₀ V₁ = _; rw [hllcFlux_def, hSL01, hSc01]; norm_num
  have hF10 : FL 1 0 = hllcStarFluxSide V₁ (-2) (271 / 123) := by
    change hllcFlux V₁ V₀ = _; rw [hllcFlux_def, hSL10, hSc10]; norm_num
  have hF_pos : ∀ p q m, 0 < FL p q m := forall_fin_two_sl
    (forall_fin_two_sl
      (forall_fin_three_sl (by rw [hF00]; norm_num [V₀]) (by rw [hF00]; norm_num [V₀])
        (by rw [hF00, EulerPrimState.physFlux_two, hE0]; norm_num [V₀]))
      (forall_fin_three_sl (by rw [hF01, hllcStarFluxSide_def]; norm_num [V₀])
        (by rw [hF01, hllcStarFluxSide_def]; norm_num [V₀])
        (by rw [hF01, hllcStarFluxSide_def]; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
            smul_eq_mul, EulerPrimState.physFlux_two, hllcStarStateSide_two,
            EulerPrimState.consState_two, hE0]; norm_num [V₀])))
    (forall_fin_two_sl
      (forall_fin_three_sl (by rw [hF10, hllcStarFluxSide_def]; norm_num [V₁])
        (by rw [hF10, hllcStarFluxSide_def]; norm_num [V₁])
        (by rw [hF10, hllcStarFluxSide_def]; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
            smul_eq_mul, EulerPrimState.physFlux_two, hllcStarStateSide_two,
            EulerPrimState.consState_two, hE1]; norm_num [V₁]))
      (forall_fin_three_sl (by rw [hF11]; norm_num [V₁]) (by rw [hF11]; norm_num [V₁])
        (by rw [hF11, EulerPrimState.physFlux_two, hE1]; norm_num [V₁])))
  let αIm : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let αI : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let αIp : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let Un : Fin 3 → ℝ := αI 0 • V₀.consState
  have heval0 : ∀ rL rR : ℝ,
      demOneParamFEStep Un (1 / 10) 1 αIm αI αIp FL FL FlagL FlagL βL βL 0 1 rL rR 0 =
        133 / 40 + (rL - rR) * (49 / 1775) := fun rL rR ↦ by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hFlag0 : ∀ p q : Fin 2, FlagL p q 0 = 0 := fun p q ↦ by
      rw [hFlag_split p q]; simp [eulerPressureDir_zero]
    have hF00_0 : FL 0 0 0 = 7 := by rw [hF00]; norm_num [V₀]
    have hF01_0 : FL 0 1 0 = 2877 / 355 := by rw [hF01, hllcStarFluxSide_def]; norm_num [V₀]
    have hβ_one : ∀ p q : Fin 2, βL p q = 1 := fun p q ↦
      contactFluxIndicator_of_nonneg (hSc_pos p q).le
    simp only [demOneParamFEStep_def, demForwardEulerStep_def, demHyperbolicFluxDiff_def,
      demBoundaryLagFlux_def, demLeftNonConsFlux_def, demRightNonConsFlux_def,
      demConsNumFlux_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hFlag0,
      mul_zero, sub_self, hβ_one, posPart_of_nonneg zero_le_one,
      posPart_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), zero_mul, one_mul, add_zero, sub_zero,
      hF00_0, hF01_0, oneParamProb_diag_of_ne _ _ _ h01, oneParamProb_of_ne _ _ _ h01]
    simp only [Un, αIm, αI, αIp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num [V₀]; ring
  have hFlag_nonneg : ∀ p q m, 0 ≤ FlagL p q m := fun p q ↦ by
    rw [hFlag_split p q]; exact forall_fin_three_sl (by simp) (by simp [(hp_pos p q).le])
      (by simp [mul_nonneg (hp_pos p q).le (hSc_pos p q).le])
  have hFlag_pos12 : ∀ p q, 0 < FlagL p q 1 ∧ 0 < FlagL p q 2 := fun p q ↦ by
    rw [hFlag_split p q]; simp [hp_pos p q, mul_pos (hp_pos p q) (hSc_pos p q)]
  refine ⟨Un, 1 / 10, 1, αIm, αI, αIp, V, V, V, γ, π₀, FL, FL, FlagL, FlagL, βL, βL, 0, 1, 1, 0,
    by norm_num, zero_lt_one,
    forall_fin_three_sl (by simp [Un, αI, V₀]) (by simp [Un, αI, V₀])
      (by simp only [Un, αI, Pi.smul_apply, smul_eq_mul, EulerPrimState.consState_two, hE0]
          norm_num [V₀]),
    isSaturatedVolFrac_pair (by norm_num) (by norm_num) (by norm_num),
    isSaturatedVolFrac_pair (by norm_num) (by norm_num) (by norm_num),
    isSaturatedVolFrac_pair (by norm_num) (by norm_num) (by norm_num),
    forall_fin_two_sl
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩ <;> norm_num [γ, π₀, V, V₀])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩ <;> norm_num [γ, π₀, V, V₁]),
    rfl, rfl, rfl, rfl, rfl, rfl, hF_pos, hF_pos, hFlag_nonneg, hFlag_nonneg,
    hFlag_pos12, hFlag_pos12, by decide, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩,
    by rw [heval0 0 0, heval0 1 1, heval0 1 0]; norm_num⟩

end

end

end Papers.arxiv_2204_01083
