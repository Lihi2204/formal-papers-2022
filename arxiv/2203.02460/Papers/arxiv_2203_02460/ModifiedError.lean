module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02460.EulerRate

import PaperLib.Probability.StochasticCalculus.StableMartingaleTransfer
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.TimeMeasure

/-!
# Error Decomposition, Modified Error Terms, and `\eqref{A1}`

Defines the truncated discrepancy kernel $\psi_{n,1}(s, t) \mathbf{1}_{\{s < t\}}$, the
decomposition terms $A^n_t$, $C^n_t$, $Z^n_t$, $Y^{n,1}_t$, $\widetilde{A}^n_t$,
$\widetilde{C}^n_t$, $\widetilde{Z}^n_t$ from Section 4.1 (`main.tex:130–135, 270–313`) of
Nualart–Saikia (`arXiv:2203.02460v2`), and the secant derivative average `psiDerivMean`. Proves
the almost-sure decompositions `\eqref{decom}` (`errorRemY1_eq_termC_add_termZ_ae`,
`normalizedError_eq_termA_add_errorRemY1_ae`) and Proposition `clean` equation `\eqref{A1}`
(`tendsto_sup_integral_sq_termA_sub_tildeA`). Equations `\eqref{C11}`, `\eqref{Z1}`, uniform
$L^{2k}(P)$ bounds, and strongly predictable modifications are formalized in
`ModifiedErrorBounds`.

## Main declarations

* `Papers.«arxiv-2203.02460».psi1Kernel`: truncated discrepancy kernel
  $\psi_{n,1}(s, t) \mathbf{1}_{\{s < t\}}$.
* `Papers.«arxiv-2203.02460».termA`, `Papers.«arxiv-2203.02460».termC`,
  `Papers.«arxiv-2203.02460».termZ`, `Papers.«arxiv-2203.02460».errorRemY1`: terms of the
  normalized error decomposition `\eqref{decom}`, `\eqref{A}`, `\eqref{C}`, `\eqref{Z}`.
* `Papers.«arxiv-2203.02460».tildeA`, `Papers.«arxiv-2203.02460».tildeC`,
  `Papers.«arxiv-2203.02460».tildeZ`: simplified modified error terms `\eqref{A2}`, `\eqref{C2}`,
  `\eqref{Z2}`.
* `Papers.«arxiv-2203.02460».psiDerivMean`, `Papers.«arxiv-2203.02460».sub_eq_psiDerivMean_mul_sub`:
  fundamental-theorem-of-calculus secant slope integral.
* `Papers.«arxiv-2203.02460».errorRemY1_eq_termC_add_termZ_ae`,
  `Papers.«arxiv-2203.02460».normalizedError_eq_termA_add_errorRemY1_ae`: `P`-a.e. error
  decompositions.
* `Papers.«arxiv-2203.02460».tendsto_sup_integral_sq_termA_sub_tildeA`: Proposition `clean`
  equation `\eqref{A1}`.

## Source correspondence

* `main.tex` (`arXiv:2203.02460v2`):
  - Section 1 & Section 4 (`\eqref{decom}`, `\eqref{A}`, `\eqref{C}`, `\eqref{Z}`, `L130–135`,
    `L270–284`): `termA`, `termC`, `termZ`, `errorRemY1`,
    `errorRemY1_eq_termC_add_termZ_ae`, `normalizedError_eq_termA_add_errorRemY1_ae`.
  - Section 4.1 `Proposition clean` (`\eqref{A1}`, `\eqref{A2}`, `\eqref{C2}`, `\eqref{Z2}`,
    `L290–378`): `tildeA`, `tildeC`, `tildeZ`, `psiDerivMean`, and
    `tendsto_sup_integral_sq_termA_sub_tildeA`.
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Truncated kernel, decomposition terms, and algebraic identities -/

/-- Truncated discrepancy kernel $\psi_{n,1}(s, t) \mathbf{1}_{\{s < t\}}$ supported on
$s < t$. -/
def psi1Kernel (n : ℕ) (α t s : ℝ) : ℝ :=
  if s < t then psi1 n α s t else 0

theorem psi1Kernel_def (n : ℕ) (α t s : ℝ) :
    psi1Kernel n α t s = if s < t then psi1 n α s t else 0 := by rfl

theorem psi1Kernel_eq_of_lt {n : ℕ} {α t s : ℝ} (hs : s < t) :
    psi1Kernel n α t s = psi1 n α s t := by
  simp [psi1Kernel_def, hs]

theorem psi1Kernel_eq_zero_of_le {n : ℕ} {α t s : ℝ} (hs : t ≤ s) :
    psi1Kernel n α t s = 0 := by
  simp [psi1Kernel_def, not_lt.mpr hs]

theorem measurable_psi1Kernel (n : ℕ) (α t : ℝ) : Measurable (psi1Kernel n α t) := by
  rw [show psi1Kernel n α t = fun s ↦ if s < t then psi1 n α s t else 0 from
    funext fun s ↦ psi1Kernel_def n α t s]
  exact (measurable_psi1 n α t).ite measurableSet_Iio measurable_const

theorem intervalIntegrable_psi1Kernel_sq {n : ℕ} (hn : 0 < n) {α t : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ psi1Kernel n α t s ^ 2) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
    (intervalIntegrable_psi1_sq hn hα_lo ht)).congr_fun ?_ measurableSet_Ioo
  intro s hs
  dsimp only
  rw [psi1Kernel_eq_of_lt hs.2]

theorem eulerVolterraKernel_sub_volterraKernel (n : ℕ) (α t s : ℝ) :
    eulerVolterraKernel n α t s - volterraKernel α t s = psi1Kernel n α t s := by
  rw [eulerVolterraKernel_def, volterraKernel_def, psi1Kernel_def]
  split_ifs with hs
  · rw [psi1_def]
  · ring

/-- Normalized discrepancy kernel term $A^n_t$ (`\eqref{A}`, `main.tex:276`). -/
def termA {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (σ : ℝ → ℝ) (X_n : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (n : ℝ) ^ (α + 1 / 2) *
    hW.itoIntegral (fun s ω' ↦ psi1Kernel n α (t : ℝ) (s : ℝ) * σ (X_n (etaLeft n s) ω')) t ω

theorem termA_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (σ : ℝ → ℝ) (X_n : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    termA hW n α σ X_n t ω = (n : ℝ) ^ (α + 1 / 2) *
      hW.itoIntegral
        (fun s ω' ↦ psi1Kernel n α (t : ℝ) (s : ℝ) * σ (X_n (etaLeft n s) ω')) t ω := by
  rfl

/-- Normalized grid-increment term $C^n_t$ (`\eqref{C}`, `main.tex:279`). -/
def termC {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (σ : ℝ → ℝ) (X_n : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (n : ℝ) ^ (α + 1 / 2) *
    hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
      (σ (X_n (etaLeft n s) ω') - σ (X_n s ω'))) t ω

theorem termC_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (σ : ℝ → ℝ) (X_n : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    termC hW n α σ X_n t ω = (n : ℝ) ^ (α + 1 / 2) *
      hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
        (σ (X_n (etaLeft n s) ω') - σ (X_n s ω'))) t ω := by
  rfl

/-- Normalized approximation difference term $Z^n_t$ (`\eqref{Z}`, `main.tex:283`). -/
def termZ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (σ : ℝ → ℝ) (X_n X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (n : ℝ) ^ (α + 1 / 2) *
    hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
      (σ (X_n s ω') - σ (X s ω'))) t ω

theorem termZ_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (σ : ℝ → ℝ) (X_n X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    termZ hW n α σ X_n X t ω = (n : ℝ) ^ (α + 1 / 2) *
      hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
        (σ (X_n s ω') - σ (X s ω'))) t ω := by
  rfl

/-- Remainder error process $Y^{n,1}_t$ (`\eqref{decom}`, `main.tex:133–134`). -/
def errorRemY1 {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (σ : ℝ → ℝ) (X_n X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (n : ℝ) ^ (α + 1 / 2) *
    hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
      (σ (X_n (etaLeft n s) ω') - σ (X s ω'))) t ω

theorem errorRemY1_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (σ : ℝ → ℝ) (X_n X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    errorRemY1 hW n α σ X_n X t ω = (n : ℝ) ^ (α + 1 / 2) *
      hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
        (σ (X_n (etaLeft n s) ω') - σ (X s ω'))) t ω := by
  rfl

/-- Modified discrepancy term $\widetilde{A}^n_t$ (`\eqref{A2}`, `main.tex:304`). -/
def tildeA {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (σ : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (n : ℝ) ^ (α + 1 / 2) * σ (X t ω) *
    hW.itoIntegral (fun s _ ↦ psi1Kernel n α (t : ℝ) (s : ℝ)) t ω

theorem tildeA_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (σ : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    tildeA hW n α σ X t ω = (n : ℝ) ^ (α + 1 / 2) * σ (X t ω) *
      hW.itoIntegral (fun s _ ↦ psi1Kernel n α (t : ℝ) (s : ℝ)) t ω := by
  rfl

/-- Modified grid-increment term $\widetilde{C}^n_t$ (`\eqref{C2}`, `main.tex:307`). -/
def tildeC {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (σ' : ℝ → ℝ) (X_n X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (n : ℝ) ^ (α + 1 / 2) *
    hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
      (σ' (X s ω') * (X_n (etaLeft n s) ω' - X_n s ω'))) t ω

theorem tildeC_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (σ' : ℝ → ℝ) (X_n X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    tildeC hW n α σ' X_n X t ω = (n : ℝ) ^ (α + 1 / 2) *
      hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
        (σ' (X s ω') * (X_n (etaLeft n s) ω' - X_n s ω'))) t ω := by
  rfl

/-- Modified approximation difference term $\widetilde{Z}^n_t$ (`\eqref{Z2}`, `main.tex:311`). -/
def tildeZ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (σ' : ℝ → ℝ) (X_n X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (n : ℝ) ^ (α + 1 / 2) *
    hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
      (σ' (X s ω') * (X_n s ω' - X s ω'))) t ω

theorem tildeZ_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (n : ℕ) (α : ℝ) (σ' : ℝ → ℝ) (X_n X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    tildeZ hW n α σ' X_n X t ω = (n : ℝ) ^ (α + 1 / 2) *
      hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
        (σ' (X s ω') * (X_n s ω' - X s ω'))) t ω := by
  rfl

/-- Averaged derivative integral $\int_0^1 \sigma'(\theta x + (1 - \theta) y)\,d\theta$
(`main.tex:387`). -/
def psiDerivMean (σ' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, σ' (θ * x + (1 - θ) * y)

theorem psiDerivMean_def (σ' : ℝ → ℝ) (x y : ℝ) :
    psiDerivMean σ' x y = ∫ θ in (0 : ℝ)..1, σ' (θ * x + (1 - θ) * y) := by
  rfl

/-- Fundamental theorem of calculus secant representation:
$\sigma(x) - \sigma(y) = \left(\int_0^1 \sigma'(\theta x + (1-\theta)y)\,d\theta\right)(x - y)$.
-/
theorem sub_eq_psiDerivMean_mul_sub {σ σ' : ℝ → ℝ}
    (hσ' : ∀ z : ℝ, HasDerivAt σ (σ' z) z) (hσ'_cont : Continuous σ') (x y : ℝ) :
    σ x - σ y = psiDerivMean σ' x y * (x - y) := by
  let g : ℝ → ℝ := fun θ ↦ σ (θ * x + (1 - θ) * y)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt g (σ' (θ * x + (1 - θ) * y) * (x - y)) θ := by
    intro θ _
    have ha : HasDerivAt (fun t : ℝ ↦ t * x + (1 - t) * y) (x - y) θ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * x) (1 * x) θ := (hasDerivAt_id θ).mul_const x
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * y) ((0 - 1) * y) θ :=
        ((hasDerivAt_const θ 1).sub (hasDerivAt_id θ)).mul_const y
      convert h1.add h2 using 1
      ring
    exact (hσ' (θ * x + (1 - θ) * y)).comp θ ha
  have hint : IntervalIntegrable (fun θ ↦ σ' (θ * x + (1 - θ) * y) * (x - y)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hg1 : g 1 = σ x := by simp [g]
  have hg0 : g 0 = σ y := by simp [g]
  rw [hg1, hg0, intervalIntegral.integral_mul_const, ← psiDerivMean_def] at hftc
  exact hftc.symm

private lemma volterra_kernel_zero_ge {α : ℝ} (t : ℝ≥0) (s : ℝ) (hs : (t : ℝ) ≤ s) :
    volterraKernel α (t : ℝ) s = 0 := by
  simp [volterraKernel_def, not_lt.mpr hs]

private lemma psi1Kernel_zero_ge {n : ℕ} {α : ℝ} (t : ℝ≥0) (s : ℝ) (hs : (t : ℝ) ≤ s) :
    psi1Kernel n α (t : ℝ) s = 0 :=
  psi1Kernel_eq_zero_of_le hs

/-- Almost-sure decomposition $Y^{n,1}_t = C^n_t + Z^n_t$ (`\eqref{decom}`, `main.tex:272`). -/
theorem errorRemY1_eq_termC_add_termZ_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X_n X : ℝ≥0 → Ω → ℝ}
    (hX_n : IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n)
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {t : ℝ≥0} (ht : t ≤ T) :
    errorRemY1 hW n α σ X_n X t =ᵐ[P] fun ω ↦
      termC hW n α σ X_n t ω + termZ hW n α σ X_n X t ω := by
  obtain ⟨M_E, hM_E_nn, hM_E⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ (k := 1) le_rfl
  obtain ⟨hX_n_lp, hX_n_le⟩ := hM_E hn hX_n
  obtain ⟨hX_lp, M_X, hM_X_nn, hX_le⟩ :=
    memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX 1
  have hZ_E := isStronglyPredictable_etaLeft_comp hX_n.stronglyPredictable.stronglyAdapted n
  have hσ_E := isStronglyPredictable_comp_of_continuous hσ.continuous hZ_E
  have hσ_En := isStronglyPredictable_comp_of_continuous hσ.continuous hX_n.stronglyPredictable
  have hσ_X := isStronglyPredictable_comp_of_continuous hσ.continuous hX.stronglyPredictable
  have hMσE : ∀ s ≤ T, MemLp (fun ω ↦ σ (X_n (etaLeft n s) ω)) (2 * 1 : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ (X_n (etaLeft n s) ω)) (2 * 1 : ℕ) P).toReal ≤
        |σ 0| + (L : ℝ) * M_E := fun s hs ↦ by
    have he := memLp_sigma_comp_and_le hσ (k := 1) le_rfl hZ_E
      (hX_n_lp _ ((etaLeft_le n s).trans hs))
    exact ⟨he.1, he.2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hX_n_le _ ((etaLeft_le n s).trans hs)) L.coe_nonneg))⟩
  have hMσEn : ∀ s ≤ T, MemLp (fun ω ↦ σ (X_n s ω)) (2 * 1 : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ (X_n s ω)) (2 * 1 : ℕ) P).toReal ≤
        |σ 0| + (L : ℝ) * M_E := fun s hs ↦ by
    have he := memLp_sigma_comp_and_le hσ (k := 1) le_rfl hX_n.stronglyPredictable (hX_n_lp s hs)
    exact ⟨he.1, he.2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hX_n_le s hs) L.coe_nonneg))⟩
  have hMσX : ∀ s ≤ T, MemLp (fun ω ↦ σ (X s ω)) (2 * 1 : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ (X s ω)) (2 * 1 : ℕ) P).toReal ≤
        |σ 0| + (L : ℝ) * M_X := fun s hs ↦ by
    have he := memLp_sigma_comp_and_le hσ (k := 1) le_rfl hX.stronglyPredictable (hX_lp s hs)
    exact ⟨he.1, he.2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hX_le s hs) L.coe_nonneg))⟩
  have h1_le_2 : (1 : ℝ≥0∞) ≤ (2 * 1 : ℕ) := by norm_num
  have hbi_C : BrownianIntegrable ℱ P (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
      (σ (X_n (etaLeft n s) ω') - σ (X_n s ω'))) :=
    brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
      (volterra_kernel_zero_ge t) (hσ_E.sub hσ_En) (k := 1) le_rfl
      (fun s hs ↦ (hMσE s (hs.2.trans ht)).1.sub (hMσEn s (hs.2.trans ht)).1)
      (fun s hs ↦ (eLpNorm_sub_toReal_le h1_le_2
        (hMσE s (hs.2.trans ht)).1 (hMσEn s (hs.2.trans ht)).1).trans
        (add_le_add (hMσE s (hs.2.trans ht)).2 (hMσEn s (hs.2.trans ht)).2))
      (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
  have hbi_Z : BrownianIntegrable ℱ P (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
      (σ (X_n s ω') - σ (X s ω'))) :=
    brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
      (volterra_kernel_zero_ge t) (hσ_En.sub hσ_X) (k := 1) le_rfl
      (fun s hs ↦ (hMσEn s (hs.2.trans ht)).1.sub (hMσX s (hs.2.trans ht)).1)
      (fun s hs ↦ (eLpNorm_sub_toReal_le h1_le_2
        (hMσEn s (hs.2.trans ht)).1 (hMσX s (hs.2.trans ht)).1).trans
        (add_le_add (hMσEn s (hs.2.trans ht)).2 (hMσX s (hs.2.trans ht)).2))
      (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
  have hsum_fn : (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
      (σ (X_n (etaLeft n s) ω') - σ (X s ω'))) =
      (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
        (σ (X_n (etaLeft n s) ω') - σ (X_n s ω'))) +
      (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
        (σ (X_n s ω') - σ (X s ω'))) := by
    ext s ω'; dsimp only [Pi.add_apply]; ring
  have hae := (hW.itoIntegral_add_indist hc hbi_C hbi_Z).ae_eq_eval t
  rw [← hsum_fn] at hae
  filter_upwards [hae] with ω hω
  rw [errorRemY1_def, termC_def, termZ_def, hω]
  dsimp only [Pi.add_apply]
  ring

/-- Almost-sure decomposition $Y^n_t = A^n_t + Y^{n,1}_t$ (`\eqref{decom}`, `main.tex:131–134`). -/
theorem normalizedError_eq_termA_add_errorRemY1_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X_n X : ℝ≥0 → Ω → ℝ}
    (hX_n : IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n)
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {t : ℝ≥0} (ht : t ≤ T) :
    normalizedError n α X_n X t =ᵐ[P] fun ω ↦
      termA hW n α σ X_n t ω + errorRemY1 hW n α σ X_n X t ω := by
  obtain ⟨M_E, _, hM_E⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ (k := 1) le_rfl
  obtain ⟨hX_n_lp, hX_n_le⟩ := hM_E hn hX_n
  obtain ⟨hX_lp, M_X, _, hX_le⟩ :=
    memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX 1
  have hZ_E := isStronglyPredictable_etaLeft_comp hX_n.stronglyPredictable.stronglyAdapted n
  have hσ_E := isStronglyPredictable_comp_of_continuous hσ.continuous hZ_E
  have hσ_X := isStronglyPredictable_comp_of_continuous hσ.continuous hX.stronglyPredictable
  have hMσE : ∀ s ≤ T, MemLp (fun ω ↦ σ (X_n (etaLeft n s) ω)) (2 * 1 : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ (X_n (etaLeft n s) ω)) (2 * 1 : ℕ) P).toReal ≤
        |σ 0| + (L : ℝ) * M_E := fun s hs ↦ by
    have he := memLp_sigma_comp_and_le hσ (k := 1) le_rfl hZ_E
      (hX_n_lp _ ((etaLeft_le n s).trans hs))
    exact ⟨he.1, he.2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hX_n_le _ ((etaLeft_le n s).trans hs)) L.coe_nonneg))⟩
  have hMσX : ∀ s ≤ T, MemLp (fun ω ↦ σ (X s ω)) (2 * 1 : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ (X s ω)) (2 * 1 : ℕ) P).toReal ≤
        |σ 0| + (L : ℝ) * M_X := fun s hs ↦ by
    have he := memLp_sigma_comp_and_le hσ (k := 1) le_rfl hX.stronglyPredictable (hX_lp s hs)
    exact ⟨he.1, he.2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hX_le s hs) L.coe_nonneg))⟩
  have h1_le_2 : (1 : ℝ≥0∞) ≤ (2 * 1 : ℕ) := by norm_num
  have hbi_E := brownianIntegrable_euler_of_memLp hn hα_lo hσ hX_n.stronglyPredictable (k := 1)
    le_rfl hX_n_lp hX_n_le ht
  have hbi_V := brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
    (volterra_kernel_zero_ge t) hσ_X (k := 1) le_rfl
    (fun s hs ↦ (hMσX s (hs.2.trans ht)).1) (fun s hs ↦ (hMσX s (hs.2.trans ht)).2)
    (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
  have hbi_A := brownianIntegrable_kernel_mul_const (measurable_psi1Kernel n α (t : ℝ))
    (psi1Kernel_zero_ge t) hσ_E (k := 1) le_rfl
    (fun s hs ↦ (hMσE s (hs.2.trans ht)).1) (fun s hs ↦ (hMσE s (hs.2.trans ht)).2)
    (intervalIntegrable_psi1Kernel_sq hn hα_lo t.coe_nonneg)
  have hbi_Y1 : BrownianIntegrable ℱ P (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
      (σ (X_n (etaLeft n s) ω') - σ (X s ω'))) :=
    brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
      (volterra_kernel_zero_ge t) (hσ_E.sub hσ_X) (k := 1) le_rfl
      (fun s hs ↦ (hMσE s (hs.2.trans ht)).1.sub (hMσX s (hs.2.trans ht)).1)
      (fun s hs ↦ (eLpNorm_sub_toReal_le h1_le_2
        (hMσE s (hs.2.trans ht)).1 (hMσX s (hs.2.trans ht)).1).trans
        (add_le_add (hMσE s (hs.2.trans ht)).2 (hMσX s (hs.2.trans ht)).2))
      (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
  have hsplit : (fun (s : ℝ≥0) ω' ↦
        eulerVolterraKernel n α (t : ℝ) (s : ℝ) * σ (X_n (etaLeft n s) ω')) -
      (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * σ (X s ω')) =
      (fun (s : ℝ≥0) ω' ↦
        psi1Kernel n α (t : ℝ) (s : ℝ) * σ (X_n (etaLeft n s) ω')) +
      (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
        (σ (X_n (etaLeft n s) ω') - σ (X s ω'))) := by
    ext s ω'
    dsimp only [Pi.sub_apply, Pi.add_apply]
    have hk := eulerVolterraKernel_sub_volterraKernel n α (t : ℝ) (s : ℝ)
    calc eulerVolterraKernel n α (t : ℝ) (s : ℝ) * σ (X_n (etaLeft n s) ω') -
          volterraKernel α (t : ℝ) (s : ℝ) * σ (X s ω')
        = (eulerVolterraKernel n α (t : ℝ) (s : ℝ) - volterraKernel α (t : ℝ) (s : ℝ)) *
            σ (X_n (etaLeft n s) ω') +
          volterraKernel α (t : ℝ) (s : ℝ) * (σ (X_n (etaLeft n s) ω') - σ (X s ω')) := by ring
      _ = psi1Kernel n α (t : ℝ) (s : ℝ) * σ (X_n (etaLeft n s) ω') +
          volterraKernel α (t : ℝ) (s : ℝ) * (σ (X_n (etaLeft n s) ω') - σ (X s ω')) := by
          rw [hk]
  have hsub := (hW.itoIntegral_sub_indist hc hbi_E hbi_V).ae_eq_eval t
  have hadd := (hW.itoIntegral_add_indist hc hbi_A hbi_Y1).ae_eq_eval t
  rw [hsplit] at hsub
  filter_upwards [hX_n.eq_ae t ht, hX.eq_ae t ht, hsub, hadd] with ω hE hV hs ha
  have hs' : hW.itoIntegral _ t ω = hW.itoIntegral _ t ω - hW.itoIntegral _ t ω := hs
  have ha' : hW.itoIntegral _ t ω = hW.itoIntegral _ t ω + hW.itoIntegral _ t ω := ha
  have hdiff : X_n t ω - X t ω =
      hW.itoIntegral (fun s ω' ↦ psi1Kernel n α (t : ℝ) (s : ℝ) * σ (X_n (etaLeft n s) ω')) t ω +
      hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
        (σ (X_n (etaLeft n s) ω') - σ (X s ω'))) t ω := by
    linarith [hE, hV, hs', ha']
  rw [normalizedError_apply, termA_def, errorRemY1_def, hdiff]
  ring

/-! ### 2. Proposition `clean` (`\eqref{A1}`, `\eqref{C11}`, `\eqref{Z1}`) -/

theorem integral_sq_itoIntegral_kernel_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {t : ℝ≥0} {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {G : ℝ≥0 → Ω → ℝ}
    (hbi : BrownianIntegrable ℱ P (fun s ω ↦ f (s : ℝ) * G s ω))
    (hG_le : ∀ s ∈ Ioc 0 t, ∫ ω, G s ω ^ 2 ∂P ≤ g (s : ℝ))
    (hfg_int : IntervalIntegrable (fun s ↦ f s ^ 2 * g s) volume 0 (t : ℝ)) :
    ∫ ω, hW.itoIntegral (fun s ω ↦ f (s : ℝ) * G s ω) t ω ^ 2 ∂P ≤
      ∫ s in (0 : ℝ)..(t : ℝ), f s ^ 2 * g s := by
  have htm : timeMeasure t = nnvolume.restrict (Ioc 0 t) := by
    rw [timeMeasure_def, ← nnvolume_def]
  have hint_sq : Integrable (fun p : ℝ≥0 × Ω ↦ (f (p.1 : ℝ) * G p.1 p.2) ^ 2)
      ((timeMeasure t).prod P) := by
    have hm := hbi.memLp t
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def, ← htm] at hm
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  have hprod : ∫ p : ℝ≥0 × Ω, (f (p.1 : ℝ) * G p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) =
      ∫ s : ℝ≥0, (∫ ω, (f (s : ℝ) * G s ω) ^ 2 ∂P) ∂(timeMeasure t) :=
    integral_prod (fun p : ℝ≥0 × Ω ↦ (f (p.1 : ℝ) * G p.1 p.2) ^ 2) hint_sq
  have hint_lhs : IntegrableOn (fun s : ℝ≥0 ↦ ∫ ω, (f (s : ℝ) * G s ω) ^ 2 ∂P)
      (Ioc 0 t) nnvolume := by
    have hl := hint_sq.integral_prod_left
    rwa [htm] at hl
  have hint_rhs : IntegrableOn (fun s : ℝ≥0 ↦ f (s : ℝ) ^ 2 * g (s : ℝ)) (Ioc 0 t) nnvolume :=
    (integrableOn_Ioc_nnvolume_iff t ((hf.pow_const 2).mul hg)).mpr hfg_int
  have hmono : ∫ s in Ioc 0 t, (∫ ω, (f (s : ℝ) * G s ω) ^ 2 ∂P) ∂nnvolume ≤
      ∫ s in Ioc 0 t, f (s : ℝ) ^ 2 * g (s : ℝ) ∂nnvolume := by
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have heq : ∫ ω, (f (s : ℝ) * G s ω) ^ 2 ∂P = f (s : ℝ) ^ 2 * ∫ ω, G s ω ^ 2 ∂P := by
      simp_rw [mul_pow, integral_const_mul]
    rw [heq]
    exact mul_le_mul_of_nonneg_left (hG_le s hs) (sq_nonneg _)
  calc ∫ ω, hW.itoIntegral (fun s ω ↦ f (s : ℝ) * G s ω) t ω ^ 2 ∂P
      = ∫ p : ℝ≥0 × Ω, (f (p.1 : ℝ) * G p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) :=
        hW.integral_sq_itoIntegral hc hbi t
    _ = ∫ s in Ioc 0 t, (∫ ω, (f (s : ℝ) * G s ω) ^ 2 ∂P) ∂nnvolume := by rw [hprod, htm]
    _ ≤ ∫ s in Ioc 0 t, f (s : ℝ) ^ 2 * g (s : ℝ) ∂nnvolume := hmono
    _ = ∫ s in (0 : ℝ)..(t : ℝ), f s ^ 2 * g s :=
        setIntegral_Ioc_nnvolume_eq_interval t ((hf.pow_const 2).mul hg)

theorem continuous_of_holder {σ' : ℝ → ℝ} {H β : ℝ} (hβ0 : 0 < β)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β) :
    Continuous σ' := by
  have hH_nn : 0 ≤ H := (abs_nonneg (σ' 1 - σ' 0)).trans (by simpa using hσ'_hol 1 0)
  rw [Metric.continuous_iff]
  intro x ε hε
  by_cases hH0 : H = 0
  · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
    rw [Real.dist_eq]
    have h0 := hσ'_hol y x
    rw [hH0, zero_mul] at h0
    exact h0.trans_lt hε
  · have hH_pos : 0 < H := lt_of_le_of_ne hH_nn (Ne.symm hH0)
    refine ⟨(ε / (2 * H)) ^ (1 / β), Real.rpow_pos_of_pos (by positivity) _, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hp := Real.rpow_le_rpow (abs_nonneg _) hy.le hβ0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one] at hp
    calc |σ' y - σ' x|
        ≤ H * |y - x| ^ β := hσ'_hol y x
      _ ≤ H * (ε / (2 * H)) := mul_le_mul_of_nonneg_left hp hH_nn
      _ = ε / 2 := by field_simp [hH_pos.ne']
      _ < ε := half_lt_self hε

theorem abs_psiDerivMean_le {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) (hσ'_cont : Continuous σ') (x y : ℝ) :
    |psiDerivMean σ' x y| ≤ (L : ℝ) := by
  by_cases hxy : x = y
  · subst hxy
    have heq : psiDerivMean σ' x x = σ' x := by
      rw [psiDerivMean_def]
      have hfn : (fun θ : ℝ ↦ σ' (θ * x + (1 - θ) * x)) = fun _ ↦ σ' x := by
        ext θ; congr 1; ring
      rw [hfn, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [heq]
    exact abs_deriv_le_of_lipschitz hσ (hσ' x)
  · have hsub := sub_eq_psiDerivMean_mul_sub hσ' hσ'_cont x y
    have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hdiv : psiDerivMean σ' x y = (σ x - σ y) / (x - y) := by
      rw [hsub, mul_div_cancel_right₀ _ hxy0]
    rw [hdiv, abs_div]
    exact div_le_of_le_mul₀ (abs_nonneg _) L.coe_nonneg
      (by simpa only [Real.dist_eq] using hσ.dist_le_mul x y)

theorem abs_psiDerivMean_sub_le {σ' : ℝ → ℝ} {H β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    (hσ'_cont : Continuous σ') (x y z : ℝ) :
    |psiDerivMean σ' x y - σ' z| ≤ H * (|x - y| ^ β + |y - z| ^ β) := by
  have hH_nn : 0 ≤ H := (abs_nonneg (σ' 1 - σ' 0)).trans (by simpa using hσ'_hol 1 0)
  have haff : Continuous (fun θ : ℝ ↦ θ * x + (1 - θ) * y) :=
    (continuous_id.mul continuous_const).add
      ((continuous_const.sub continuous_id).mul continuous_const)
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ σ' (θ * x + (1 - θ) * y)) volume 0 1 :=
    (hσ'_cont.comp haff).intervalIntegrable 0 1
  have hsub : psiDerivMean σ' x y - σ' z =
      ∫ θ in (0 : ℝ)..1, (σ' (θ * x + (1 - θ) * y) - σ' z) := by
    calc psiDerivMean σ' x y - σ' z
        = (∫ θ in (0 : ℝ)..1, σ' (θ * x + (1 - θ) * y)) - ∫ _ in (0 : ℝ)..1, σ' z := by
          simp [psiDerivMean_def]
      _ = ∫ θ in (0 : ℝ)..1, (σ' (θ * x + (1 - θ) * y) - σ' z) :=
          (intervalIntegral.integral_sub hint1 intervalIntegrable_const).symm
  rw [hsub]
  have hint : IntervalIntegrable (fun θ : ℝ ↦ |σ' (θ * x + (1 - θ) * y) - σ' z|) volume 0 1 :=
    ((hσ'_cont.comp haff).sub continuous_const).abs.intervalIntegrable 0 1
  have habs : |∫ θ in (0 : ℝ)..1, (σ' (θ * x + (1 - θ) * y) - σ' z)| ≤
      ∫ θ in (0 : ℝ)..1, |σ' (θ * x + (1 - θ) * y) - σ' z| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1)
        (f := fun θ ↦ σ' (θ * x + (1 - θ) * y) - σ' z) zero_le_one
  refine habs.trans ?_
  have hmono := intervalIntegral_mono_Ioo zero_le_one hint
    (intervalIntegrable_const (c := H * (|x - y| ^ β + |y - z| ^ β))) ?_
  · rw [intervalIntegral.integral_const, sub_zero, one_smul] at hmono
    exact hmono
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hθ0 : 0 ≤ θ := hθ.1.le
    have hθ1 : θ ≤ 1 := hθ.2.le
    have harg : |(θ * x + (1 - θ) * y) - z| ≤ |x - y| + |y - z| := by
      have heq : θ * x + (1 - θ) * y - z = θ * (x - y) + (y - z) := by ring
      rw [heq]
      calc |θ * (x - y) + (y - z)|
          ≤ |θ * (x - y)| + |y - z| := abs_add_le _ _
        _ = θ * |x - y| + |y - z| := by rw [abs_mul, abs_of_nonneg hθ0]
        _ ≤ 1 * |x - y| + |y - z| := add_le_add
            (mul_le_mul_of_nonneg_right hθ1 (abs_nonneg _)) le_rfl
        _ = |x - y| + |y - z| := by ring
    have hp1 : |(θ * x + (1 - θ) * y) - z| ^ β ≤ (|x - y| + |y - z|) ^ β :=
      Real.rpow_le_rpow (abs_nonneg _) harg hβ0.le
    have hp2 := rpow_add_le_add_rpow hβ0.le hβ1 (abs_nonneg (x - y)) (abs_nonneg (y - z))
    exact (hσ'_hol _ z).trans (mul_le_mul_of_nonneg_left (hp1.trans hp2) hH_nn)

theorem psiDerivMean_eq_ite {σ σ' : ℝ → ℝ} (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    (hσ'_cont : Continuous σ') (x y : ℝ) :
    psiDerivMean σ' x y = if x = y then σ' x else (σ x - σ y) / (x - y) := by
  split_ifs with hxy
  · subst hxy
    rw [psiDerivMean_def]
    have hfn : (fun θ : ℝ ↦ σ' (θ * x + (1 - θ) * x)) = fun _ ↦ σ' x := by
      ext θ; congr 1; ring
    rw [hfn, intervalIntegral.integral_const, sub_zero, one_smul]
  · have hsub := sub_eq_psiDerivMean_mul_sub hσ' hσ'_cont x y
    rw [hsub, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hxy)]

theorem measurable_psiDerivMean {σ σ' : ℝ → ℝ} (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    (hσ'_cont : Continuous σ') (hσ_cont : Continuous σ) :
    Measurable (fun p : ℝ × ℝ ↦ psiDerivMean σ' p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ psiDerivMean σ' p.1 p.2) =
      fun p : ℝ × ℝ ↦ if p.1 = p.2 then σ' p.1 else (σ p.1 - σ p.2) / (p.1 - p.2) :=
    funext fun p ↦ psiDerivMean_eq_ite hσ' hσ'_cont p.1 p.2
  rw [heq]
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
    (hσ'_cont.measurable.comp measurable_fst) ?_
  exact ((hσ_cont.measurable.comp measurable_fst).sub
    (hσ_cont.measurable.comp measurable_snd)).div (measurable_fst.sub measurable_snd)

private lemma isStronglyPredictable_indicator_Ioc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {a b : ℝ≥0} {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ a] ξ) :
    IsStronglyPredictable ℱ (fun s ω ↦ if a < s ∧ s ≤ b then ξ ω else 0) := by
  have heq : (fun s ω ↦ if a < s ∧ s ≤ b then ξ ω else 0) =
      simpleHolding (fun j ↦ if j = 0 then a else b) 1 (fun _ ↦ ξ) := by
    ext s ω; simp [simpleHolding_def, Set.indicator, Set.mem_Ioc]
  rw [heq]
  exact isStronglyPredictable_simpleHolding fun j hj ↦ by
    obtain rfl := Nat.lt_one_iff.mp hj; simpa using hξ

theorem memLp_two_of_memLp_four {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : MemLp f (2 * 2 : ℕ) P) :
    MemLp f 2 P :=
  hf.mono_exponent (by norm_num)

theorem eLpNorm_two_toReal_le_sqrt_of_integral_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g : Ω → ℝ} (hg : MemLp g 2 P) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∫ ω, g ω ^ 2 ∂P ≤ B) : (eLpNorm g 2 P).toReal ≤ Real.sqrt B := by
  have hL2 : eLpNorm g 2 P ^ (2 : ℝ) = ENNReal.ofReal (∫ ω, g ω ^ 2 ∂P) := by
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2)
      ENNReal.ofNat_ne_top hg.aestronglyMeasurable
    rw [ENNReal.toReal_ofNat, one_div] at he
    rw [he, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
    have hcongr : (fun ω ↦ ‖g ω‖ₑ ^ (2 : ℝ)) = fun ω ↦ ENNReal.ofReal (g ω ^ 2) := by
      ext ω
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
        sq_abs]
    rw [hcongr,
      ofReal_integral_eq_lintegral_ofReal hg.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
  have hp : eLpNorm g 2 P ^ (2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt B) ^ (2 : ℝ) := by
    rw [hL2, ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt hB]
    exact ENNReal.ofReal_le_ofReal hle
  exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _)
    ((ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hp)

private lemma memLp_sq_two_of_memLp_four {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f (2 * 2 : ℕ) P) :
    MemLp (fun ω ↦ f ω ^ 2) 2 P := by
  have h442 : ENNReal.HolderTriple ((2 * 2 : ℕ) : ℝ≥0∞) ((2 * 2 : ℕ) : ℝ≥0∞) 2 :=
    .of_toReal (by norm_num [Real.holderTriple_iff])
  simpa only [sq] using hf.fun_mul hf

theorem sq_integral_mul_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f (2 * 2 : ℕ) P) (hg : MemLp g (2 * 2 : ℕ) P) :
    (∫ ω, f ω ^ 2 * g ω ^ 2 ∂P) ≤
      Real.sqrt (∫ ω, f ω ^ 4 ∂P) * Real.sqrt (∫ ω, g ω ^ 4 ∂P) := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_sq_two_of_memLp_four hf) (memLp_sq_two_of_memLp_four hg)
  have hf4 : (fun ω ↦ (f ω ^ 2) ^ 2) = fun ω ↦ f ω ^ 4 := by ext ω; ring
  have hg4 : (fun ω ↦ (g ω ^ 2) ^ 2) = fun ω ↦ g ω ^ 4 := by ext ω; ring
  rw [hf4, hg4] at hcs
  have hint_nn : 0 ≤ ∫ ω, f ω ^ 2 * g ω ^ 2 ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hf_nn : 0 ≤ ∫ ω, f ω ^ 4 ∂P := integral_nonneg fun ω ↦ by positivity
  have hg_nn : 0 ≤ ∫ ω, g ω ^ 4 ∂P := integral_nonneg fun ω ↦ by positivity
  rw [← Real.sqrt_sq hint_nn, ← Real.sqrt_mul hf_nn]
  exact Real.sqrt_le_sqrt hcs

/-- Proposition `clean`, equation `\eqref{A1}` (`main.tex:293, 321–378`):
$\lim_{n \to \infty} \sup_{t \in [0, T]} \mathbb{E}[|A^n_t - \widetilde{A}^n_t|^2] = 0$. -/
theorem tendsto_sup_integral_sq_termA_sub_tildeA {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    Tendsto (fun n : ℕ ↦ ⨆ t : Set.Iic T,
        ∫ ω, (termA hW n α σ (X_n n) t.1 ω - tildeA hW n α σ X t.1 ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  obtain ⟨M_E, hM_E_nn, hM_E⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ (T := T) (k := 1)
      le_rfl
  obtain ⟨hX_lp4, M_X4, hM_X4_nn, hX_le4⟩ :=
    memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX 2
  obtain ⟨C₁, hC₁_pos, h_ineq1⟩ := alpha1_ineq1 hα_lo hα_hi
  obtain ⟨C₂, hC₂_pos, h_ineq2⟩ := alpha1_ineq2 hα_lo hα_hi
  obtain ⟨C_cr, hC_cr_pos, h_cross⟩ :=
    eulerVolterraSolution_cross_increment_moment_le hW hc hα_lo hα_hi X₀ hσ (T := T) (p := 2)
      le_rfl
  obtain ⟨C_inc4, hC_inc4_pos, h_inc4⟩ :=
    volterraSolution_increment_moment_le hW hc hα_lo hα_hi hσ hX (p := 4) (by norm_num)
  let M_σE : ℝ := |σ 0| + (L : ℝ) * M_E
  let M_σX4 : ℝ := |σ 0| + (L : ℝ) * M_X4
  have hM_σE_nn : 0 ≤ M_σE := by positivity
  have hM_σX4_nn : 0 ≤ M_σX4 := by positivity
  let c4 : ℝ := Real.sqrt (2 * (2 * 2 - 1))
  let c4_sq : ℝ := c4 ^ 2
  let K_tail : ℝ := 4 * ((L : ℝ) ^ 2 * (2 * C_cr) * C₁ +
    (L : ℝ) ^ 2 * Real.sqrt C_inc4 * c4_sq * C₁)
  let K_head : ℝ := 4 * (M_σE ^ 2 * C₂ + M_σX4 ^ 2 * c4_sq * C₂)
  have hK_tail_nn : 0 ≤ K_tail := by positivity
  have hK_head_nn : 0 ≤ K_head := by positivity
  have h2α1 : 0 < 2 * α + 1 := by linarith
  have h2αm1 : 2 * α - 1 < 0 := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_small⟩ : ∃ δ : ℝ, 0 < δ ∧ K_tail * δ ^ (2 * α + 1) ≤ ε / 3 := by
    by_cases hKt0 : K_tail = 0
    · refine ⟨1, zero_lt_one, ?_⟩
      rw [hKt0, zero_mul]
      positivity
    · have hKt_pos : 0 < K_tail := lt_of_le_of_ne hK_tail_nn (Ne.symm hKt0)
      refine ⟨(ε / (3 * K_tail)) ^ (1 / (2 * α + 1)),
        Real.rpow_pos_of_pos (by positivity) _, ?_⟩
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2α1.ne', Real.rpow_one]
      have heq : K_tail * (ε / (3 * K_tail)) = ε / 3 := by field_simp [hKt_pos.ne']
      exact heq.le
  have h_ev : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ ≤ δ ∧ K_head * δ ^ (2 * α - 1) * (n : ℝ) ^ (2 * α - 1) ≤ ε / 3 := by
    have hinv : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ ≤ δ := by
      have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      exact hlim.eventually (ge_mem_nhds hδ_pos)
    have hrpow : ∀ᶠ n : ℕ in atTop,
        K_head * δ ^ (2 * α - 1) * (n : ℝ) ^ (2 * α - 1) ≤ ε / 3 := by
      have hneg : 2 * α - 1 = -(1 - 2 * α) := by ring
      have hlim0 : Tendsto (fun x : ℝ ↦ x ^ (-(1 - 2 * α))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have hlim : Tendsto (fun n : ℕ ↦ K_head * δ ^ (2 * α - 1) * (n : ℝ) ^ (2 * α - 1))
          atTop (𝓝 0) := by
        have hlim' := (hlim0.comp tendsto_natCast_atTop_atTop).const_mul (K_head * δ ^ (2 * α - 1))
        rw [mul_zero] at hlim'
        refine hlim'.congr fun n ↦ ?_
        dsimp only [Function.comp_apply]
        rw [hneg]
      exact hlim.eventually (ge_mem_nhds (by positivity : 0 < ε / 3))
    exact hinv.and hrpow
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h_ev
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right N₀ 1) hn)
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  obtain ⟨hinv_δ, hhead_small⟩ := hN₀ n (le_trans (le_max_left N₀ 1) hn)
  have hsup_nn : 0 ≤ ⨆ t : Set.Iic T,
      ∫ ω, (termA hW n α σ (X_n n) t.1 ω - tildeA hW n α σ X t.1 ω) ^ 2 ∂P :=
    Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  refine (ciSup_le fun t_mem ↦ ?_).trans_lt (by linarith : ε / 3 + ε / 3 < ε)
  rcases t_mem with ⟨t, ht⟩
  obtain ⟨hX_n_lp, hX_n_le⟩ := hM_E hn_pos (hX_n hn_pos)
  let δnn : ℝ≥0 := ⟨δ, hδ_pos.le⟩
  let t₀ : ℝ≥0 := t - δnn
  have ht₀_le : t₀ ≤ t := tsub_le_self
  have ht₀_T : t₀ ≤ T := ht₀_le.trans ht
  have ht₀_real : (t₀ : ℝ) = max 0 ((t : ℝ) - δ) := by
    dsimp only [t₀]
    rcases le_or_gt (t : ℝ) δ with htd | hdt
    · have hle : t ≤ δnn := by exact_mod_cast htd
      rw [tsub_eq_zero_of_le hle, NNReal.coe_zero, max_eq_left (sub_nonpos.mpr htd)]
    · have hlt : δnn < t := by exact_mod_cast hdt
      have hcoe : (δnn : ℝ) = δ := rfl
      rw [NNReal.coe_sub hlt.le, hcoe, max_eq_right (sub_nonneg.mpr hdt.le)]
  have hdt_le : (t : ℝ) - (t₀ : ℝ) ≤ δ := by
    rw [ht₀_real]
    linarith [le_max_right (0 : ℝ) ((t : ℝ) - δ)]
  let f : ℝ → ℝ := psi1Kernel n α (t : ℝ)
  let f₁ : ℝ → ℝ := fun s ↦ if s ≤ (t₀ : ℝ) then f s else 0
  let f₂ : ℝ → ℝ := fun s ↦ if (t₀ : ℝ) < s then f s else 0
  have hf_meas : Measurable f := measurable_psi1Kernel n α (t : ℝ)
  have hf₁_meas : Measurable f₁ := hf_meas.ite measurableSet_Iic measurable_const
  have hf₂_meas : Measurable f₂ := hf_meas.ite measurableSet_Ioi measurable_const
  have hf_zero : ∀ s : ℝ, (t : ℝ) ≤ s → f s = 0 := psi1Kernel_zero_ge t
  have hf₁_zero : ∀ s : ℝ, (t : ℝ) ≤ s → f₁ s = 0 := fun s hs ↦ by
    dsimp only [f₁]; split_ifs <;> [exact hf_zero s hs; rfl]
  have hf₂_zero : ∀ s : ℝ, (t : ℝ) ≤ s → f₂ s = 0 := fun s hs ↦ by
    dsimp only [f₂]; split_ifs <;> [exact hf_zero s hs; rfl]
  have hf_int := intervalIntegrable_psi1Kernel_sq hn_pos hα_lo t.coe_nonneg
  have hf₁_int : IntervalIntegrable (fun s ↦ f₁ s ^ 2) volume 0 (t : ℝ) := by
    refine hf_int.mono_fun' ((hf₁_meas.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards with s
    dsimp only [f₁]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    split_ifs <;> [exact le_rfl; simp [sq_nonneg]]
  have hf₂_int : IntervalIntegrable (fun s ↦ f₂ s ^ 2) volume 0 (t : ℝ) := by
    refine hf_int.mono_fun' ((hf₂_meas.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards with s
    dsimp only [f₂]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    split_ifs <;> [exact le_rfl; simp [sq_nonneg]]
  have hf₁_sq_int : ∫ s in (0 : ℝ)..(t : ℝ), f₁ s ^ 2 ≤
      C₂ * (n : ℝ) ^ (-(2 : ℝ)) * δ ^ (2 * α - 1) := by
    have hsplit : ∫ s in (0 : ℝ)..(t : ℝ), f₁ s ^ 2 =
        (∫ s in (0 : ℝ)..(t₀ : ℝ), f₁ s ^ 2) + ∫ s in (t₀ : ℝ)..(t : ℝ), f₁ s ^ 2 := by
      have ht₀_mem : (t₀ : ℝ) ∈ Set.uIcc 0 (t : ℝ) :=
        Set.mem_uIcc.mpr (Or.inl ⟨t₀.coe_nonneg, by exact_mod_cast ht₀_le⟩)
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hf₁_int.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc ht₀_mem))
        (hf₁_int.mono_set (uIcc_subset_uIcc ht₀_mem Set.right_mem_uIcc))).symm
    have htail0 : ∫ s in (t₀ : ℝ)..(t : ℝ), f₁ s ^ 2 = 0 := by
      rw [intervalIntegral.integral_of_le (by exact_mod_cast ht₀_le),
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have h0 : Set.EqOn (fun s ↦ f₁ s ^ 2) (fun _ ↦ (0 : ℝ)) (Ioo (t₀ : ℝ) (t : ℝ)) := by
        intro s hs; simp [f₁, not_le.mpr hs.1]
      rw [setIntegral_congr_fun measurableSet_Ioo h0, integral_zero]
    have hhead : ∫ s in (0 : ℝ)..(t₀ : ℝ), f₁ s ^ 2 =
        ∫ s in (0 : ℝ)..(t₀ : ℝ), psi1 n α s (t : ℝ) ^ 2 := by
      rw [intervalIntegral.integral_of_le t₀.coe_nonneg,
        intervalIntegral.integral_of_le t₀.coe_nonneg,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hst : s < (t : ℝ) := hs.2.trans_le (by exact_mod_cast ht₀_le)
      simp [f₁, hs.2.le, f, psi1Kernel_eq_of_lt hst]
    rw [hsplit, htail0, add_zero, hhead, ht₀_real]
    exact h_ineq2 n hn_pos δ hδ_pos (t : ℝ) t.coe_nonneg
  have hf₂_sq_int : ∫ s in (0 : ℝ)..(t : ℝ), f₂ s ^ 2 ≤ C₁ * (n : ℝ) ^ (-(2 * α + 1)) := by
    have h1 : ∫ s in (0 : ℝ)..(t : ℝ), f₂ s ^ 2 ≤ ∫ s in (0 : ℝ)..(t : ℝ), f s ^ 2 := by
      refine intervalIntegral_mono_Ioo t.coe_nonneg hf₂_int hf_int ?_
      filter_upwards with s
      dsimp only [f₂]; split_ifs <;> [exact le_rfl; simp [sq_nonneg]]
    have h2 : ∫ s in (0 : ℝ)..(t : ℝ), f s ^ 2 =
        ∫ s in (0 : ℝ)..(t : ℝ), psi1 n α s (t : ℝ) ^ 2 := by
      rw [intervalIntegral.integral_of_le t.coe_nonneg,
        intervalIntegral.integral_of_le t.coe_nonneg,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      simp [f, psi1Kernel_eq_of_lt hs.2]
    exact h1.trans (h2 ▸ h_ineq1 n hn_pos (t : ℝ) t.coe_nonneg)
  have hZ_E :=
    isStronglyPredictable_etaLeft_comp (hX_n hn_pos).stronglyPredictable.stronglyAdapted n
  have hσ_E := isStronglyPredictable_comp_of_continuous hσ.continuous hZ_E
  have hσ_E_lp : ∀ s ≤ T, MemLp (fun ω ↦ σ (X_n n (etaLeft n s) ω)) (2 * 1 : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ (X_n n (etaLeft n s) ω)) (2 * 1 : ℕ) P).toReal ≤ M_σE := fun s hs ↦ by
    have he := memLp_sigma_comp_and_le hσ (k := 1) le_rfl hZ_E
      (hX_n_lp _ ((etaLeft_le n s).trans hs))
    exact ⟨he.1, he.2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hX_n_le _ ((etaLeft_le n s).trans hs)) L.coe_nonneg))⟩
  have hσ_Xt_lp : MemLp (fun ω ↦ σ (X t ω)) (2 * 2 : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ (X t ω)) (2 * 2 : ℕ) P).toReal ≤ M_σX4 := by
    have he := memLp_sigma_comp_and_le hσ (k := 2) (by norm_num)
      hX.stronglyPredictable (hX_lp4 t ht)
    exact ⟨he.1, he.2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hX_le4 t ht) L.coe_nonneg))⟩
  have hσ_Xt₀_lp : MemLp (fun ω ↦ σ (X t₀ ω)) (2 * 2 : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ (X t₀ ω)) (2 * 2 : ℕ) P).toReal ≤ M_σX4 := by
    have he := memLp_sigma_comp_and_le hσ (k := 2) (by norm_num)
      hX.stronglyPredictable (hX_lp4 t₀ ht₀_T)
    exact ⟨he.1, he.2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hX_le4 t₀ ht₀_T) L.coe_nonneg))⟩
  have hσ_Xt₀_sm : StronglyMeasurable[ℱ t₀] (fun ω ↦ σ (X t₀ ω)) :=
    hσ.continuous.comp_stronglyMeasurable
      (hX.stronglyPredictable.stronglyAdapted t₀)
  let G₃ : ℝ≥0 → Ω → ℝ := fun s ω ↦
    if t₀ < s ∧ s ≤ t then σ (X_n n (etaLeft n s) ω) - σ (X t₀ ω) else 0
  let G₄ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if t₀ < s ∧ s ≤ t then σ (X t₀ ω) else 0
  have h1_ind_pred :
      IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ if t₀ < s ∧ s ≤ t then (1 : ℝ) else 0) :=
    isStronglyPredictable_indicator_Ioc stronglyMeasurable_const
  have hG₄_pred : IsStronglyPredictable ℱ G₄ := isStronglyPredictable_indicator_Ioc hσ_Xt₀_sm
  have hG₃_pred : IsStronglyPredictable ℱ G₃ := by
    have heq : G₃ = (fun s ω ↦ (if t₀ < s ∧ s ≤ t then (1 : ℝ) else 0) *
        σ (X_n n (etaLeft n s) ω)) - G₄ := by
      ext s ω; dsimp only [G₃, G₄, Pi.sub_apply]; split_ifs <;> ring
    rw [heq]
    exact (h1_ind_pred.mul hσ_E).sub hG₄_pred
  have hG₃_lp : ∀ s ∈ Ioc 0 t, MemLp (G₃ s) (2 * 1 : ℕ) P := fun s hs ↦ by
    dsimp only [G₃]
    split_ifs
    · exact (hσ_E_lp s (hs.2.trans ht)).1.sub (memLp_two_of_memLp_four hσ_Xt₀_lp.1)
    · exact MemLp.zero
  have hG₃_bd : ∀ s ∈ Ioc 0 t, ∫ ω, G₃ s ω ^ 2 ∂P ≤
      (L : ℝ) ^ 2 * (2 * C_cr) * δ ^ (2 * α + 1) := fun s hs ↦ by
    dsimp only [G₃]
    split_ifs with hst
    · have heta_s : |(etaLeft n s : ℝ) - (t₀ : ℝ)| ≤ δ := by
        rw [abs_le]
        constructor
        · have hsub := (abs_le.mp (self_sub_etaLeft_le_inv hn_pos s)).2
          have ht₀s : (t₀ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hst.1.le
          linarith
        · have heta_le_s : (etaLeft n s : ℝ) ≤ (s : ℝ) := by exact_mod_cast etaLeft_le n s
          have hs_le_t : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst.2
          linarith
      have hlip : ∀ ω, (σ (X_n n (etaLeft n s) ω) - σ (X t₀ ω)) ^ 2 ≤
          (L : ℝ) ^ 2 * |X_n n (etaLeft n s) ω - X t₀ ω| ^ 2 := fun ω ↦ by
        have hd : |σ (X_n n (etaLeft n s) ω) - σ (X t₀ ω)| ≤
            (L : ℝ) * |X_n n (etaLeft n s) ω - X t₀ ω| := by
          simpa only [Real.dist_eq] using hσ.dist_le_mul _ _
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
        rwa [sq_abs, mul_pow] at hsq
      have heta_T : etaLeft n s ≤ T := (etaLeft_le n s).trans (hs.2.trans ht)
      have hint_r : Integrable (fun ω ↦ (L : ℝ) ^ 2 * |X_n n (etaLeft n s) ω - X t₀ ω| ^ 2) P :=
        (((hX_n_lp _ heta_T).sub (memLp_two_of_memLp_four (hX_lp4 t₀ ht₀_T))).integrable_sq.congr
          (.of_forall fun ω ↦ by simp [sq_abs])).const_mul _
      have hint_l : Integrable (fun ω ↦ (σ (X_n n (etaLeft n s) ω) - σ (X t₀ ω)) ^ 2) P :=
        (hσ_E_lp s (hs.2.trans ht)).1.sub (memLp_two_of_memLp_four hσ_Xt₀_lp.1) |>.integrable_sq
      have hi1 := integral_mono hint_l hint_r hlip
      rw [integral_const_mul] at hi1
      have hcr : ∫ ω, |X_n n (etaLeft n s) ω - X t₀ ω| ^ 2 ∂P ≤
          C_cr * (|(etaLeft n s : ℝ) - (t₀ : ℝ)| ^ (2 * (α + 1 / 2)) +
            (n : ℝ) ^ (-(2 * (α + 1 / 2)))) := by
        simpa only [Real.rpow_two] using
          h_cross hn_pos (hX_n hn_pos) hX t₀ ht₀_T (etaLeft n s) heta_T
      have hpow1 : |(etaLeft n s : ℝ) - (t₀ : ℝ)| ^ (2 * (α + 1 / 2)) ≤ δ ^ (2 * α + 1) := by
        rw [show 2 * (α + 1 / 2) = 2 * α + 1 by ring]
        exact Real.rpow_le_rpow (abs_nonneg _) heta_s h2α1.le
      have hpow2 : (n : ℝ) ^ (-(2 * (α + 1 / 2))) ≤ δ ^ (2 * α + 1) := by
        rw [show 2 * (α + 1 / 2) = 2 * α + 1 by ring,
          show (n : ℝ) ^ (-(2 * α + 1)) = ((n : ℝ)⁻¹) ^ (2 * α + 1) by
            rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_mul hn_r.le, neg_one_mul]]
        exact Real.rpow_le_rpow (inv_nonneg.mpr hn_r.le) hinv_δ h2α1.le
      calc ∫ ω, (σ (X_n n (etaLeft n s) ω) - σ (X t₀ ω)) ^ 2 ∂P
          ≤ (L : ℝ) ^ 2 * ∫ ω, |X_n n (etaLeft n s) ω - X t₀ ω| ^ 2 ∂P := hi1
        _ ≤ (L : ℝ) ^ 2 * (C_cr * (|(etaLeft n s : ℝ) - (t₀ : ℝ)| ^ (2 * (α + 1 / 2)) +
              (n : ℝ) ^ (-(2 * (α + 1 / 2))))) :=
            mul_le_mul_of_nonneg_left hcr (sq_nonneg _)
        _ ≤ (L : ℝ) ^ 2 * (C_cr * (δ ^ (2 * α + 1) + δ ^ (2 * α + 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (add_le_add hpow1 hpow2) hC_cr_pos.le) (sq_nonneg _)
        _ = (L : ℝ) ^ 2 * (2 * C_cr) * δ ^ (2 * α + 1) := by ring
    · simp only [zero_pow two_ne_zero, integral_zero]
      positivity
  have hG₃_eLp : ∀ s ∈ Ioc 0 t,
      (eLpNorm (G₃ s) (2 * 1 : ℕ) P).toReal ≤
        Real.sqrt ((L : ℝ) ^ 2 * (2 * C_cr) * δ ^ (2 * α + 1)) := fun s hs ↦ by
    have hl : MemLp (G₃ s) 2 P := by simpa using hG₃_lp s hs
    exact eLpNorm_two_toReal_le_sqrt_of_integral_sq_le hl (by positivity) (hG₃_bd s hs)
  have hG₄_lp : ∀ s ∈ Ioc 0 t, MemLp (G₄ s) (2 * 1 : ℕ) P := fun s _ ↦ by
    dsimp only [G₄]
    split_ifs
    · exact memLp_two_of_memLp_four hσ_Xt₀_lp.1
    · exact MemLp.zero
  have hG₄_eLp : ∀ s ∈ Ioc 0 t, (eLpNorm (G₄ s) (2 * 1 : ℕ) P).toReal ≤ M_σX4 := fun s _ ↦ by
    dsimp only [G₄]
    split_ifs
    · have h24 : ((2 * 1 : ℕ) : ℝ≥0∞) ≤ (2 * 2 : ℕ) := by norm_num
      exact (ENNReal.toReal_mono hσ_Xt₀_lp.1.eLpNorm_ne_top
        (eLpNorm_le_eLpNorm_of_exponent_le h24)).trans hσ_Xt₀_lp.2
    · simp [hM_σX4_nn]
  let H_full : ℝ≥0 → Ω → ℝ := fun s ω ↦ f (s : ℝ) * σ (X_n n (etaLeft n s) ω)
  let H₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ f₁ (s : ℝ) * σ (X_n n (etaLeft n s) ω)
  let H₃ : ℝ≥0 → Ω → ℝ := fun s ω ↦ f (s : ℝ) * G₃ s ω
  let H₄ : ℝ≥0 → Ω → ℝ := fun s ω ↦ f (s : ℝ) * G₄ s ω
  let F_full : ℝ≥0 → Ω → ℝ := fun s _ ↦ f (s : ℝ) * 1
  let F₁ : ℝ≥0 → Ω → ℝ := fun s _ ↦ f₁ (s : ℝ) * 1
  let F₂ : ℝ≥0 → Ω → ℝ := fun s _ ↦ f₂ (s : ℝ) * 1
  have hbi_Hfull : BrownianIntegrable ℱ P H_full :=
    brownianIntegrable_kernel_mul_const hf_meas hf_zero hσ_E (k := 1) le_rfl
      (fun s hs ↦ (hσ_E_lp s (hs.2.trans ht)).1) (fun s hs ↦ (hσ_E_lp s (hs.2.trans ht)).2)
      hf_int
  have hbi_H₁ : BrownianIntegrable ℱ P H₁ :=
    brownianIntegrable_kernel_mul_const hf₁_meas hf₁_zero hσ_E (k := 1) le_rfl
      (fun s hs ↦ (hσ_E_lp s (hs.2.trans ht)).1) (fun s hs ↦ (hσ_E_lp s (hs.2.trans ht)).2)
      hf₁_int
  have hbi_H₃ : BrownianIntegrable ℱ P H₃ :=
    brownianIntegrable_kernel_mul_const hf_meas hf_zero hG₃_pred (k := 1) le_rfl hG₃_lp
      hG₃_eLp hf_int
  have hbi_H₄ : BrownianIntegrable ℱ P H₄ :=
    brownianIntegrable_kernel_mul_const hf_meas hf_zero hG₄_pred (k := 1) le_rfl hG₄_lp
      hG₄_eLp hf_int
  have h1_pred : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) :=
    stronglyMeasurable_const
  have h1_lp2 : ∀ s ∈ Ioc 0 t, MemLp (fun _ : Ω ↦ (1 : ℝ)) (2 * 2 : ℕ) P := fun _ _ ↦ memLp_const 1
  have h1_le2 : ∀ s ∈ Ioc 0 t, (eLpNorm (fun _ : Ω ↦ (1 : ℝ)) (2 * 2 : ℕ) P).toReal ≤ 1 :=
    fun _ _ ↦ by
      rw [eLpNorm_const (1 : ℝ) (by norm_num) (IsProbabilityMeasure.ne_zero P)]
      simp [measure_univ]
  have hbi_Ffull : BrownianIntegrable ℱ P F_full :=
    brownianIntegrable_kernel_mul_const hf_meas hf_zero h1_pred (k := 2) (by norm_num)
      h1_lp2 h1_le2 hf_int
  have hbi_F₁ : BrownianIntegrable ℱ P F₁ :=
    brownianIntegrable_kernel_mul_const hf₁_meas hf₁_zero h1_pred (k := 2) (by norm_num)
      h1_lp2 h1_le2 hf₁_int
  have hbi_F₂ : BrownianIntegrable ℱ P F₂ :=
    brownianIntegrable_kernel_mul_const hf₂_meas hf₂_zero h1_pred (k := 2) (by norm_num)
      h1_lp2 h1_le2 hf₂_int
  have hH_split : H_full = H₁ + (H₃ + H₄) := by
    ext s ω
    dsimp only [H_full, H₁, H₃, H₄, Pi.add_apply, f₁, f₂, G₃, G₄]
    by_cases hs_le : (s : ℝ) ≤ (t₀ : ℝ)
    · have hs_not : ¬ t₀ < s := not_lt.mpr (by exact_mod_cast hs_le)
      simp [hs_le, hs_not]
    · have hs_lt : (t₀ : ℝ) < (s : ℝ) := lt_of_not_ge hs_le
      have hs_gt : t₀ < s := by exact_mod_cast hs_lt
      by_cases hst : s ≤ t
      · simp [hs_le, hs_gt, hst]
        ring
      · have hts : (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast (lt_of_not_ge hst).le
        simp [f, hf_zero (s : ℝ) hts]
  have hF_split : F_full = F₁ + F₂ := by
    ext s ω
    dsimp only [F_full, F₁, F₂, Pi.add_apply, f₁, f₂]
    by_cases hs : (s : ℝ) ≤ (t₀ : ℝ)
    · simp [hs, not_lt.mpr hs]
    · simp [hs, lt_of_not_ge hs]
  have hH₄_loc :=
    hW.localItoIntegral_mul_indicator_Ioc_indist hc hbi_Ffull.locallyBrownianIntegrable
      ht₀_le hσ_Xt₀_sm
  have hH₄_eq_ind : H₄ = fun s ω ↦ if t₀ < s ∧ s ≤ t then σ (X t₀ ω) * F_full s ω else 0 := by
    ext s ω; dsimp only [H₄, G₄, F_full]; split_ifs <;> ring
  have hH₄_ae : hW.itoIntegral H₄ t =ᵐ[P] fun ω ↦
      σ (X t₀ ω) * hW.itoIntegral F₂ t ω := by
    have hstop : hW.itoIntegral F₁ t =ᵐ[P] hW.itoIntegral F_full t₀ := by
      have hind := (hW.itoIntegral_indicator_Iic_indist hc hbi_Ffull t₀).ae_eq_eval t
      have hcut : (fun s ω ↦ if s ≤ t₀ then F_full s ω else 0) = F₁ := by
        ext s ω; dsimp only [F_full, F₁, f₁]
        by_cases hs : s ≤ t₀
        · have hs' : (s : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast hs
          simp [hs, hs']
        · have hs' : ¬ (s : ℝ) ≤ (t₀ : ℝ) := fun h ↦ hs (by exact_mod_cast h)
          simp [hs, hs']
      rw [hcut, min_eq_right ht₀_le] at hind
      exact hind
    have hF_add := (hW.itoIntegral_add_indist hc hbi_F₁ hbi_F₂).ae_eq_eval t
    change hW.itoIntegral (F₁ + F₂) t =ᵐ[P] (hW.itoIntegral F₁ + hW.itoIntegral F₂) t at hF_add
    rw [← hF_split] at hF_add
    have hl1 := (hW.localItoIntegral_eq_itoIntegral_indist hc hbi_H₄).ae_eq_eval t
    have hl2 := (hW.localItoIntegral_eq_itoIntegral_indist hc hbi_Ffull).ae_eq_eval t
    have hl3 := (hW.localItoIntegral_eq_itoIntegral_indist hc hbi_Ffull).ae_eq_eval t₀
    have hl_m := hH₄_loc.ae_eq_eval t
    rw [← hH₄_eq_ind, min_self t, min_eq_right ht₀_le] at hl_m
    filter_upwards [hl1, hl2, hl3, hl_m, hstop, hF_add] with ω e1 e2 e3 em hs ha
    dsimp only [Pi.add_apply] at ha
    rw [← e1, em, e2, e3, ha, hs]
    ring
  have hH_add1 := (hW.itoIntegral_add_indist hc hbi_H₁ (hbi_H₃.add hbi_H₄)).ae_eq_eval t
  have hH_add2 := (hW.itoIntegral_add_indist hc hbi_H₃ hbi_H₄).ae_eq_eval t
  have hF_add := (hW.itoIntegral_add_indist hc hbi_F₁ hbi_F₂).ae_eq_eval t
  change hW.itoIntegral (H₁ + (H₃ + H₄)) t =ᵐ[P] _ at hH_add1
  rw [← hH_split] at hH_add1
  change hW.itoIntegral (F₁ + F₂) t =ᵐ[P] _ at hF_add
  rw [← hF_split] at hF_add
  have hF_eq : F_full = fun (s : ℝ≥0) _ ↦ psi1Kernel n α (t : ℝ) (s : ℝ) := by
    ext s _; dsimp only [F_full, f]; ring
  let T₁ : Ω → ℝ := hW.itoIntegral H₁ t
  let T₂ : Ω → ℝ := fun ω ↦ σ (X t ω) * hW.itoIntegral F₁ t ω
  let T₃ : Ω → ℝ := hW.itoIntegral H₃ t
  let T₄ : Ω → ℝ := fun ω ↦ (σ (X t₀ ω) - σ (X t ω)) * hW.itoIntegral F₂ t ω
  have hdiff_ae : (fun ω ↦ (termA hW n α σ (X_n n) t ω - tildeA hW n α σ X t ω) ^ 2) =ᵐ[P]
      fun ω ↦ (n : ℝ) ^ (2 * α + 1) * (T₁ ω - T₂ ω + T₃ ω + T₄ ω) ^ 2 := by
    filter_upwards [hH_add1, hH_add2, hF_add, hH₄_ae] with ω ha1 ha2 hf he4
    rw [termA_def, tildeA_def]
    dsimp only [Pi.add_apply] at ha1 ha2 hf
    have ha2' : hW.itoIntegral (fun t ω ↦ H₃ t ω + H₄ t ω) t ω =
        hW.itoIntegral H₃ t ω + hW.itoIntegral H₄ t ω := ha2
    have hsub_eq : hW.itoIntegral H_full t ω - σ (X t ω) * hW.itoIntegral F_full t ω =
        T₁ ω - T₂ ω + T₃ ω + T₄ ω := by
      dsimp only [T₁, T₂, T₃, T₄]
      rw [ha1, ha2', hf, he4]
      ring
    have hnp : ((n : ℝ) ^ (α + 1 / 2)) ^ 2 = (n : ℝ) ^ (2 * α + 1) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hn_r.le]; congr 1; ring
    rw [← hF_eq]
    calc ((n : ℝ) ^ (α + 1 / 2) * hW.itoIntegral H_full t ω -
            (n : ℝ) ^ (α + 1 / 2) * σ (X t ω) * hW.itoIntegral F_full t ω) ^ 2
        = ((n : ℝ) ^ (α + 1 / 2)) ^ 2 *
            (hW.itoIntegral H_full t ω - σ (X t ω) * hW.itoIntegral F_full t ω) ^ 2 := by ring
      _ = (n : ℝ) ^ (2 * α + 1) * (T₁ ω - T₂ ω + T₃ ω + T₄ ω) ^ 2 := by rw [hnp, hsub_eq]
  have hT₁_lp := hW.memLp_itoIntegral hc hbi_H₁ t
  have hT₃_lp := hW.memLp_itoIntegral hc hbi_H₃ t
  have hF₁_lp4 := memLp_kernel_itoIntegral_two_mul_of_le (t := t) hW hc (k := 2) (by norm_num)
    hf₁_meas hf₁_zero h1_pred h1_lp2 measurable_const h1_le2
    (by simpa using hf₁_int)
  have hF₂_lp4 := memLp_kernel_itoIntegral_two_mul_of_le (t := t) hW hc (k := 2) (by norm_num)
    hf₂_meas hf₂_zero h1_pred h1_lp2 measurable_const h1_le2
    (by simpa using hf₂_int)
  have h442 : ENNReal.HolderTriple ((2 * 2 : ℕ) : ℝ≥0∞) ((2 * 2 : ℕ) : ℝ≥0∞) 2 :=
    .of_toReal (by norm_num [Real.holderTriple_iff])
  have hT₂_lp : MemLp T₂ 2 P := hσ_Xt_lp.1.fun_mul hF₁_lp4
  have hT₄_lp : MemLp T₄ 2 P := (hσ_Xt₀_lp.1.sub hσ_Xt_lp.1).fun_mul hF₂_lp4
  have hsum_bd : ∫ ω, (T₁ ω - T₂ ω + T₃ ω + T₄ ω) ^ 2 ∂P ≤
      4 * ∫ ω, T₁ ω ^ 2 ∂P + 4 * ∫ ω, T₂ ω ^ 2 ∂P +
      4 * ∫ ω, T₃ ω ^ 2 ∂P + 4 * ∫ ω, T₄ ω ^ 2 ∂P := by
    have hpt : ∀ ω, (T₁ ω - T₂ ω + T₃ ω + T₄ ω) ^ 2 ≤
        4 * T₁ ω ^ 2 + 4 * T₂ ω ^ 2 + 4 * T₃ ω ^ 2 + 4 * T₄ ω ^ 2 := fun ω ↦ by
      nlinarith [sq_nonneg (T₁ ω + T₂ ω), sq_nonneg (T₃ ω - T₄ ω),
        sq_nonneg ((T₁ ω - T₂ ω) - (T₃ ω + T₄ ω))]
    have hint_l : Integrable (fun ω ↦ (T₁ ω - T₂ ω + T₃ ω + T₄ ω) ^ 2) P :=
      (((hT₁_lp.sub hT₂_lp).add hT₃_lp).add hT₄_lp).integrable_sq
    have hint1 : Integrable (fun ω ↦ 4 * T₁ ω ^ 2) P := hT₁_lp.integrable_sq.const_mul 4
    have hint2 : Integrable (fun ω ↦ 4 * T₂ ω ^ 2) P := hT₂_lp.integrable_sq.const_mul 4
    have hint3 : Integrable (fun ω ↦ 4 * T₃ ω ^ 2) P := hT₃_lp.integrable_sq.const_mul 4
    have hint4 : Integrable (fun ω ↦ 4 * T₄ ω ^ 2) P := hT₄_lp.integrable_sq.const_mul 4
    have hint12 : Integrable (fun ω ↦ 4 * T₁ ω ^ 2 + 4 * T₂ ω ^ 2) P := hint1.add hint2
    have hint123 : Integrable (fun ω ↦ 4 * T₁ ω ^ 2 + 4 * T₂ ω ^ 2 + 4 * T₃ ω ^ 2) P :=
      hint12.add hint3
    have hint_r : Integrable (fun ω ↦
        4 * T₁ ω ^ 2 + 4 * T₂ ω ^ 2 + 4 * T₃ ω ^ 2 + 4 * T₄ ω ^ 2) P :=
      hint123.add hint4
    refine (integral_mono hint_l hint_r hpt).trans_eq ?_
    rw [integral_add hint123 hint4, integral_add hint12 hint3, integral_add hint1 hint2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have hT₁_bd : ∫ ω, T₁ ω ^ 2 ∂P ≤ M_σE ^ 2 * (C₂ * (n : ℝ) ^ (-(2 : ℝ)) * δ ^ (2 * α - 1)) := by
    have hσE_bd : ∀ s ∈ Ioc 0 t, ∫ ω, σ (X_n n (etaLeft n s) ω) ^ 2 ∂P ≤ M_σE ^ 2 := fun s hs ↦ by
      have h2 := integral_rpow_abs_le_of_eLpNorm_le (hσ_E_lp s (hs.2.trans ht)).1 (p := 2)
        zero_lt_two le_rfl hM_σE_nn (hσ_E_lp s (hs.2.trans ht)).2
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num] at h2
      simpa only [Real.rpow_natCast, sq_abs] using h2
    have hi := integral_sq_itoIntegral_kernel_mul_le hW hc hf₁_meas measurable_const hbi_H₁
      hσE_bd (hf₁_int.mul_const (M_σE ^ 2))
    rw [intervalIntegral.integral_mul_const] at hi
    calc ∫ ω, T₁ ω ^ 2 ∂P
        ≤ (∫ s in (0 : ℝ)..(t : ℝ), f₁ s ^ 2) * M_σE ^ 2 := hi
      _ ≤ (C₂ * (n : ℝ) ^ (-(2 : ℝ)) * δ ^ (2 * α - 1)) * M_σE ^ 2 :=
          mul_le_mul_of_nonneg_right hf₁_sq_int (sq_nonneg _)
      _ = M_σE ^ 2 * (C₂ * (n : ℝ) ^ (-(2 : ℝ)) * δ ^ (2 * α - 1)) := by ring
  have hF₁_4_bd : Real.sqrt (∫ ω, hW.itoIntegral F₁ t ω ^ 4 ∂P) ≤
      c4_sq * (C₂ * (n : ℝ) ^ (-(2 : ℝ)) * δ ^ (2 * α - 1)) := by
    have he := eLpNorm_kernel_itoIntegral_two_mul_le_const (t := t) hW hc (k := 2) (by norm_num)
      hf₁_meas hf₁_zero h1_pred h1_lp2 zero_le_one h1_le2 hf₁_int
    rw [mul_one] at he
    have hi := integral_rpow_abs_le_of_eLpNorm_le hF₁_lp4 (p := 4) (by norm_num) le_rfl
      (by positivity) he
    have hr4 : ∀ x : ℝ, x ^ (4 : ℝ) = (x ^ 2) ^ 2 := fun x ↦ by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hl : (fun ω ↦ |hW.itoIntegral F₁ t ω| ^ (4 : ℝ)) = fun ω ↦ hW.itoIntegral F₁ t ω ^ 4 := by
      ext ω; rw [hr4, sq_abs]; ring
    have hsq_nn1 : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), f₁ s ^ 2 :=
      intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ sq_nonneg _
    rw [hl, hr4, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hsq_nn1,
      Nat.cast_ofNat, mul_pow] at hi
    have hc4_val : c4_sq = 2 * (2 * 2 - 1) := by
      dsimp only [c4_sq, c4]; exact Real.sq_sqrt (by norm_num)
    have hint4 : ∫ ω, hW.itoIntegral F₁ t ω ^ 4 ∂P ≤
        c4_sq ^ 2 * (∫ s in (0 : ℝ)..(t : ℝ), f₁ s ^ 2) ^ 2 := by
      rw [hc4_val]; exact hi
    calc Real.sqrt (∫ ω, hW.itoIntegral F₁ t ω ^ 4 ∂P)
        ≤ Real.sqrt (c4_sq ^ 2 * (∫ s in (0 : ℝ)..(t : ℝ), f₁ s ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt hint4
      _ = c4_sq * ∫ s in (0 : ℝ)..(t : ℝ), f₁ s ^ 2 := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hsq_nn1]
      _ ≤ c4_sq * (C₂ * (n : ℝ) ^ (-(2 : ℝ)) * δ ^ (2 * α - 1)) :=
          mul_le_mul_of_nonneg_left hf₁_sq_int (sq_nonneg _)
  have hT₂_bd : ∫ ω, T₂ ω ^ 2 ∂P ≤
      M_σX4 ^ 2 * c4_sq * (C₂ * (n : ℝ) ^ (-(2 : ℝ)) * δ ^ (2 * α - 1)) := by
    have hcs := sq_integral_mul_sq_le hσ_Xt_lp.1 hF₁_lp4
    have hσ4 : Real.sqrt (∫ ω, σ (X t ω) ^ 4 ∂P) ≤ M_σX4 ^ 2 := by
      have hi := integral_rpow_abs_le_of_eLpNorm_le hσ_Xt_lp.1 (p := 4) (by norm_num) le_rfl
        hM_σX4_nn hσ_Xt_lp.2
      have hr4 : ∀ x : ℝ, x ^ (4 : ℝ) = (x ^ 2) ^ 2 := fun x ↦ by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      have heq4 : (fun ω ↦ |σ (X t ω)| ^ (4 : ℝ)) = fun ω ↦ σ (X t ω) ^ 4 := by
        ext ω; rw [hr4, sq_abs]; ring
      rw [heq4, hr4] at hi
      exact (Real.sqrt_le_sqrt hi).trans_eq (Real.sqrt_sq (sq_nonneg _))
    have hmul_eq : (fun ω ↦ T₂ ω ^ 2) = fun ω ↦ σ (X t ω) ^ 2 * hW.itoIntegral F₁ t ω ^ 2 := by
      ext ω; dsimp only [T₂]; ring
    rw [hmul_eq]
    calc ∫ ω, σ (X t ω) ^ 2 * hW.itoIntegral F₁ t ω ^ 2 ∂P
        ≤ Real.sqrt (∫ ω, σ (X t ω) ^ 4 ∂P) * Real.sqrt (∫ ω, hW.itoIntegral F₁ t ω ^ 4 ∂P) := hcs
      _ ≤ M_σX4 ^ 2 * (c4_sq * (C₂ * (n : ℝ) ^ (-(2 : ℝ)) * δ ^ (2 * α - 1))) :=
          mul_le_mul hσ4 hF₁_4_bd (Real.sqrt_nonneg _) (sq_nonneg _)
      _ = M_σX4 ^ 2 * c4_sq * (C₂ * (n : ℝ) ^ (-(2 : ℝ)) * δ ^ (2 * α - 1)) := by ring
  have hT₃_bd : ∫ ω, T₃ ω ^ 2 ∂P ≤
      (L : ℝ) ^ 2 * (2 * C_cr) * δ ^ (2 * α + 1) * (C₁ * (n : ℝ) ^ (-(2 * α + 1))) := by
    have hi := integral_sq_itoIntegral_kernel_mul_le hW hc hf_meas measurable_const hbi_H₃
      hG₃_bd (hf_int.mul_const _)
    rw [intervalIntegral.integral_mul_const] at hi
    have hf_sq : ∫ s in (0 : ℝ)..(t : ℝ), f s ^ 2 ≤ C₁ * (n : ℝ) ^ (-(2 * α + 1)) := by
      have h2 : ∫ s in (0 : ℝ)..(t : ℝ), f s ^ 2 =
          ∫ s in (0 : ℝ)..(t : ℝ), psi1 n α s (t : ℝ) ^ 2 := by
        rw [intervalIntegral.integral_of_le t.coe_nonneg,
          intervalIntegral.integral_of_le t.coe_nonneg,
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        simp [f, psi1Kernel_eq_of_lt hs.2]
      exact h2 ▸ h_ineq1 n hn_pos (t : ℝ) t.coe_nonneg
    calc ∫ ω, T₃ ω ^ 2 ∂P
        ≤ (∫ s in (0 : ℝ)..(t : ℝ), f s ^ 2) * ((L : ℝ) ^ 2 * (2 * C_cr) * δ ^ (2 * α + 1)) := hi
      _ ≤ (C₁ * (n : ℝ) ^ (-(2 * α + 1))) * ((L : ℝ) ^ 2 * (2 * C_cr) * δ ^ (2 * α + 1)) :=
          mul_le_mul_of_nonneg_right hf_sq (by positivity)
      _ = (L : ℝ) ^ 2 * (2 * C_cr) * δ ^ (2 * α + 1) * (C₁ * (n : ℝ) ^ (-(2 * α + 1))) := by ring
  have hF₂_4_bd : Real.sqrt (∫ ω, hW.itoIntegral F₂ t ω ^ 4 ∂P) ≤
      c4_sq * (C₁ * (n : ℝ) ^ (-(2 * α + 1))) := by
    have he := eLpNorm_kernel_itoIntegral_two_mul_le_const (t := t) hW hc (k := 2) (by norm_num)
      hf₂_meas hf₂_zero h1_pred h1_lp2 zero_le_one h1_le2 hf₂_int
    rw [mul_one] at he
    have hi := integral_rpow_abs_le_of_eLpNorm_le hF₂_lp4 (p := 4) (by norm_num) le_rfl
      (by positivity) he
    have hr4 : ∀ x : ℝ, x ^ (4 : ℝ) = (x ^ 2) ^ 2 := fun x ↦ by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hl : (fun ω ↦ |hW.itoIntegral F₂ t ω| ^ (4 : ℝ)) = fun ω ↦ hW.itoIntegral F₂ t ω ^ 4 := by
      ext ω; rw [hr4, sq_abs]; ring
    have hsq_nn2 : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), f₂ s ^ 2 :=
      intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ sq_nonneg _
    rw [hl, hr4, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hsq_nn2,
      Nat.cast_ofNat, mul_pow] at hi
    have hc4_val : c4_sq = 2 * (2 * 2 - 1) := by
      dsimp only [c4_sq, c4]; exact Real.sq_sqrt (by norm_num)
    have hint4 : ∫ ω, hW.itoIntegral F₂ t ω ^ 4 ∂P ≤
        c4_sq ^ 2 * (∫ s in (0 : ℝ)..(t : ℝ), f₂ s ^ 2) ^ 2 := by
      rw [hc4_val]; exact hi
    calc Real.sqrt (∫ ω, hW.itoIntegral F₂ t ω ^ 4 ∂P)
        ≤ Real.sqrt (c4_sq ^ 2 * (∫ s in (0 : ℝ)..(t : ℝ), f₂ s ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt hint4
      _ = c4_sq * ∫ s in (0 : ℝ)..(t : ℝ), f₂ s ^ 2 := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hsq_nn2]
      _ ≤ c4_sq * (C₁ * (n : ℝ) ^ (-(2 * α + 1))) :=
          mul_le_mul_of_nonneg_left hf₂_sq_int (sq_nonneg _)
  have hT₄_bd : ∫ ω, T₄ ω ^ 2 ∂P ≤
      (L : ℝ) ^ 2 * Real.sqrt C_inc4 * δ ^ (2 * α + 1) *
        (c4_sq * (C₁ * (n : ℝ) ^ (-(2 * α + 1)))) := by
    have hcs := sq_integral_mul_sq_le (hσ_Xt₀_lp.1.sub hσ_Xt_lp.1) hF₂_lp4
    have hlip4 : ∫ ω, (σ (X t₀ ω) - σ (X t ω)) ^ 4 ∂P ≤
        (L : ℝ) ^ 4 * (C_inc4 * δ ^ (4 * (α + 1 / 2))) := by
      have hint_r : Integrable (fun ω ↦ (L : ℝ) ^ 4 * |X t ω - X t₀ ω| ^ 4) P := by
        have hsq := (memLp_sq_two_of_memLp_four ((hX_lp4 t ht).sub (hX_lp4 t₀ ht₀_T))).integrable_sq
        exact (hsq.congr (.of_forall fun ω ↦ by
          dsimp only [Pi.sub_apply]; rw [← sq_abs (X t ω - X t₀ ω)]; ring)).const_mul _
      have hint_l : Integrable (fun ω ↦ (σ (X t₀ ω) - σ (X t ω)) ^ 4) P := by
        have hsq := (memLp_sq_two_of_memLp_four (hσ_Xt₀_lp.1.sub hσ_Xt_lp.1)).integrable_sq
        exact hsq.congr (.of_forall fun ω ↦ by dsimp only [Pi.sub_apply]; ring)
      have hi1 := integral_mono hint_l hint_r fun ω ↦ by
        have hd : |σ (X t₀ ω) - σ (X t ω)| ≤ (L : ℝ) * |X t ω - X t₀ ω| := by
          rw [abs_sub_comm (X t ω)]
          simpa only [Real.dist_eq] using hσ.dist_le_mul _ _
        have h4 := pow_le_pow_left₀ (abs_nonneg _) hd 4
        have habs4 : |σ (X t₀ ω) - σ (X t ω)| ^ 4 = (σ (X t₀ ω) - σ (X t ω)) ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
        rwa [habs4, mul_pow] at h4
      rw [integral_const_mul] at hi1
      have hinc := h_inc4 t₀ ht₀_T t ht
      have hr4 : ∀ x : ℝ, x ^ (4 : ℝ) = x ^ (4 : ℕ) := fun x ↦ by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simp_rw [hr4] at hinc
      have hdt_abs : |(t : ℝ) - (t₀ : ℝ)| ≤ δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast ht₀_le))]
        exact hdt_le
      have hpow4 : |(t : ℝ) - (t₀ : ℝ)| ^ (4 * (α + 1 / 2)) ≤ δ ^ (4 * (α + 1 / 2)) :=
        Real.rpow_le_rpow (abs_nonneg _) hdt_abs (by linarith)
      exact hi1.trans (mul_le_mul_of_nonneg_left
        (hinc.trans (mul_le_mul_of_nonneg_left hpow4 hC_inc4_pos.le)) (by positivity))
    have hsqrt_lip : Real.sqrt (∫ ω, (σ (X t₀ ω) - σ (X t ω)) ^ 4 ∂P) ≤
        (L : ℝ) ^ 2 * Real.sqrt C_inc4 * δ ^ (2 * α + 1) := by
      refine (Real.sqrt_le_sqrt hlip4).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC_inc4_pos.le,
        show (L : ℝ) ^ 4 = ((L : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _),
        Real.sqrt_eq_rpow (δ ^ (4 * (α + 1 / 2))), ← Real.rpow_mul hδ_pos.le,
        show 4 * (α + 1 / 2) * (1 / 2 : ℝ) = 2 * α + 1 by ring, mul_assoc]
    have hmul_eq : (fun ω ↦ T₄ ω ^ 2) =
        fun ω ↦ (σ (X t₀ ω) - σ (X t ω)) ^ 2 * hW.itoIntegral F₂ t ω ^ 2 := by
      ext ω; dsimp only [T₄]; ring
    rw [hmul_eq]
    calc ∫ ω, (σ (X t₀ ω) - σ (X t ω)) ^ 2 * hW.itoIntegral F₂ t ω ^ 2 ∂P
        ≤ Real.sqrt (∫ ω, (σ (X t₀ ω) - σ (X t ω)) ^ 4 ∂P) *
            Real.sqrt (∫ ω, hW.itoIntegral F₂ t ω ^ 4 ∂P) := hcs
      _ ≤ ((L : ℝ) ^ 2 * Real.sqrt C_inc4 * δ ^ (2 * α + 1)) *
            (c4_sq * (C₁ * (n : ℝ) ^ (-(2 * α + 1)))) :=
          mul_le_mul hsqrt_lip hF₂_4_bd (Real.sqrt_nonneg _) (by positivity)
  have hn_cancel1 : (n : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (-(2 : ℝ)) = (n : ℝ) ^ (2 * α - 1) := by
    rw [← Real.rpow_add hn_r]; congr 1; ring
  have hn_cancel2 : (n : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (-(2 * α + 1)) = 1 := by
    rw [← Real.rpow_add hn_r, add_neg_cancel, Real.rpow_zero]
  rw [integral_congr_ae hdiff_ae, integral_const_mul]
  calc (n : ℝ) ^ (2 * α + 1) * ∫ ω, (T₁ ω - T₂ ω + T₃ ω + T₄ ω) ^ 2 ∂P
      ≤ (n : ℝ) ^ (2 * α + 1) * (4 * ∫ ω, T₁ ω ^ 2 ∂P + 4 * ∫ ω, T₂ ω ^ 2 ∂P +
          4 * ∫ ω, T₃ ω ^ 2 ∂P + 4 * ∫ ω, T₄ ω ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_left hsum_bd (Real.rpow_nonneg hn_r.le _)
    _ ≤ (n : ℝ) ^ (2 * α + 1) *
          (4 * (M_σE ^ 2 * (C₂ * (n : ℝ) ^ (-(2 : ℝ)) * δ ^ (2 * α - 1))) +
           4 * (M_σX4 ^ 2 * c4_sq * (C₂ * (n : ℝ) ^ (-(2 : ℝ)) * δ ^ (2 * α - 1))) +
           4 * ((L : ℝ) ^ 2 * (2 * C_cr) * δ ^ (2 * α + 1) * (C₁ * (n : ℝ) ^ (-(2 * α + 1)))) +
           4 * ((L : ℝ) ^ 2 * Real.sqrt C_inc4 * δ ^ (2 * α + 1) *
             (c4_sq * (C₁ * (n : ℝ) ^ (-(2 * α + 1)))))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hT₁_bd (by norm_num))
          (mul_le_mul_of_nonneg_left hT₂_bd (by norm_num)))
          (mul_le_mul_of_nonneg_left hT₃_bd (by norm_num)))
          (mul_le_mul_of_nonneg_left hT₄_bd (by norm_num))) (Real.rpow_nonneg hn_r.le _)
    _ = K_head * δ ^ (2 * α - 1) * ((n : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (-(2 : ℝ))) +
          K_tail * δ ^ (2 * α + 1) * ((n : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (-(2 * α + 1))) := by
        dsimp only [K_head, K_tail]; ring
    _ = K_head * δ ^ (2 * α - 1) * (n : ℝ) ^ (2 * α - 1) + K_tail * δ ^ (2 * α + 1) := by
        rw [hn_cancel1, hn_cancel2, mul_one]
    _ ≤ ε / 3 + ε / 3 := add_le_add hhead_small hδ_small

end

end

end Papers.arxiv_2203_02460
