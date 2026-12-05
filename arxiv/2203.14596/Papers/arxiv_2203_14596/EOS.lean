module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Bourgeois, Pascal Tremblin, Samuel
   Kokh, Thomas Padioleau, "Recasting an operator splitting solver into a standard finite volume
   flux-based algorithm. The case of a Lagrange-Projection-type method for gas dynamics",
   arXiv:2203.14596v2, https://arxiv.org/abs/2203.14596v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equation of State, Weyl Thermodynamic Axioms, and Admissible State Convexity

Formalization of Section 2 (flow model, Weyl equation of state, Callen extensive entropy,
admissible state set $\Omega$) and Appendix A (`\label{Omega is convex}`, parts (a)–(d), plus
ray non-strict-concavity witnesses for $S$ and $\eta$) of Bourgeois–Tremblin–Kokh–Padioleau,
*Recasting an operator splitting solver into a standard finite volume flux-based algorithm. The case
of a Lagrange-Projection-type method for gas dynamics* (`arXiv:2203.14596`).

## Main declarations

* `Papers.«arxiv-2203.14596».WeylEOS`: equation-of-state bundle encoding $e^{\mathrm{EOS}}$,
  its inverse $s^{\mathrm{EOS}}$, $p^{\mathrm{EOS}}$, $T^{\mathrm{EOS}}$, higher derivatives,
  the seven `HasDerivAt` relations, positivity of $e^{\mathrm{EOS}}$, the six Weyl thermodynamic
  inequalities, thermodynamic inversion laws, and strict concavity of $s^{\mathrm{EOS}}$ on
  $(0, \infty) \times (0, \infty)$.
* `Papers.«arxiv-2203.14596».WeylEOS.soundSpeed`,
  `Papers.«arxiv-2203.14596».WeylEOS.eEOS_strictMono_s`,
  `Papers.«arxiv-2203.14596».WeylEOS.sEOS_strictMono_e`,
  `Papers.«arxiv-2203.14596».WeylEOS.pEOS_strictAnti_tau`,
  `Papers.«arxiv-2203.14596».WeylEOS.totalEntropy`,
  `Papers.«arxiv-2203.14596».WeylEOS.totalEntropy_posHom`,
  `Papers.«arxiv-2203.14596».WeylEOS.totalEntropy_strictMono_E`,
  `Papers.«arxiv-2203.14596».WeylEOS.totalEntropy_concaveOn`: sound speed, thermodynamic
  monotonicities, and Callen extensive entropy concavity on $(0, \infty)^3$.
* `Papers.«arxiv-2203.14596».idealGasEOS`: ideal gas realization with adiabatic index $\gamma > 1$.
* `Papers.«arxiv-2203.14596».internalEnergyDensity`, `Papers.«arxiv-2203.14596».admissibleSet`,
  `Papers.«arxiv-2203.14596».concaveOn_internalEnergyDensity`,
  `Papers.«arxiv-2203.14596».convex_admissibleSet`,
  `Papers.«arxiv-2203.14596».specificEntropyConservative`,
  `Papers.«arxiv-2203.14596».strictConcaveOn_specificEntropyConservative`,
  `Papers.«arxiv-2203.14596».entropyFunctional`,
  `Papers.«arxiv-2203.14596».concaveOn_entropyFunctional`,
  `Papers.«arxiv-2203.14596».not_strictConcaveOn_totalEntropy`,
  `Papers.«arxiv-2203.14596».not_strictConcaveOn_entropyFunctional`: Appendix A convexity and
  concavity results together with ray counterexamples to strict concavity of $S$ and $\eta$.

## Source correspondence

Corresponds to `main.tex`:
* Section 2 ("Flow model", `\label{Def omega}`, `\label{weyl}`,
  `\label{eq: specific entropy to entropy}`): `WeylEOS`, `WeylEOS.soundSpeed`,
  `WeylEOS.totalEntropy`, `admissibleSet`.
* Section 8 ("Numerical experiments", perfect gas EOS): `idealGasEOS`.
* Appendix A (`\label{Omega is convex}`):
  * (a): `internalEnergyDensity`, `internalEnergyDensity_convexCombo_sub`,
    `concaveOn_internalEnergyDensity`.
  * (b): `admissibleSet`, `convex_admissibleSet`.
  * (c): `specificEntropyConservative`, `strictConcaveOn_specificEntropyConservative`.
  * (d): `entropyFunctional`, `entropyFunctional_eq_totalEntropy`, `entropyFunctional_posHom`,
    `concaveOn_entropyFunctional`, and ray witnesses `not_strictConcaveOn_totalEntropy`,
    `not_strictConcaveOn_entropyFunctional`.

## Formalization notes

* In Section 2 and Appendix A (`\label{Omega is convex}`(d)), the extensive entropy
  $S(\mathscr{M}, \mathscr{V}, \mathscr{E})$ and conservative entropy
  $\eta(\rho, \rho\mathcal{T}, \rho u, \rho E)$ are described as *strictly concave*. Because both
  functions are positively homogeneous of degree $1$, they are linear along every positive ray
  and therefore concave (`WeylEOS.totalEntropy_concaveOn`, `concaveOn_entropyFunctional`) but not
  strictly concave (`not_strictConcaveOn_totalEntropy`, `not_strictConcaveOn_entropyFunctional`).
* In the proof of Appendix A (`\label{Omega is convex}`(a)), the displayed difference
  $\Lambda(\sum_{k=1,2} \theta_k \mathbf{U}_k) - \sum_{k=1,2} \theta_k \Lambda(\mathbf{U}_k)$
  includes a typographical extra term $\sum_{k=1,2} \theta_k (\rho E)_k$ and omits the factor
  $1/2$ in the denominator; the exact identity is proved in `internalEnergyDensity_convexCombo_sub`.
-/

@[expose] public section

namespace Papers.arxiv_2203_14596

open Set

/-! ### Private arithmetic and ray helpers -/

private lemma pos_convexCombo {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : 0 < a * x + b * y := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢
    rw [hab, one_mul]
    exact hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)

private lemma kineticDiff_convexCombo_sub (u₁ E₁ u₂ E₂ a b : ℝ) (hab : a + b = 1) :
    (a * E₁ + b * E₂ - (a * u₁ + b * u₂) ^ 2 / 2) -
        (a * (E₁ - u₁ ^ 2 / 2) + b * (E₂ - u₂ ^ 2 / 2)) =
      a * b / 2 * (u₁ - u₂) ^ 2 := by
  have hb : b = 1 - a := by linarith
  subst hb
  ring

private lemma not_strictConcaveOn_of_posHom {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {D : Set E} {f : E → ℝ} {x₁ : E}
    (hx₁ : x₁ ∈ D) (hx₂ : (2 : ℝ) • x₁ ∈ D) (hne : x₁ ≠ (2 : ℝ) • x₁)
    (hf₂ : f ((2 : ℝ) • x₁) = 2 * f x₁)
    (hf₃ : f ((3 / 2 : ℝ) • x₁) = (3 / 2 : ℝ) * f x₁) :
    ¬ StrictConcaveOn ℝ D f := by
  intro hsc
  have hlt := hsc.2 hx₁ hx₂ hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hcomb : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • ((2 : ℝ) • x₁) = (3 / 2 : ℝ) • x₁ := by
    rw [smul_smul, ← add_smul]
    norm_num
  have hrhs : (1 / 2 : ℝ) • f x₁ + (1 / 2 : ℝ) • f ((2 : ℝ) • x₁) = (3 / 2 : ℝ) * f x₁ := by
    simp only [smul_eq_mul, hf₂]
    ring
  rw [hcomb, hf₃, hrhs] at hlt
  exact lt_irrefl _ hlt

/-! ### 1. Weyl equation of state and Callen extensive entropy (Section 2) -/

/-- A thermodynamic equation of state $( \tau, s ) \mapsto e^{\mathrm{EOS}}(\tau, s)$ with
thermodynamic inverse $( \tau, e ) \mapsto s^{\mathrm{EOS}}(\tau, e)$ on $\tau > 0$, $e > 0$,
satisfying the classical Weyl differential inequalities and strict concavity of $s^{\mathrm{EOS}}$.
-/
structure WeylEOS where
  /-- Specific internal energy $e^{\mathrm{EOS}}(\tau, s)$ for specific volume $\tau > 0$ and
  specific entropy $s \in \mathbb{R}$. -/
  eEOS : ℝ → ℝ → ℝ
  /-- Specific entropy $s^{\mathrm{EOS}}(\tau, e)$ for specific volume $\tau > 0$ and
  specific internal energy $e > 0$. -/
  sEOS : ℝ → ℝ → ℝ
  /-- Thermodynamic pressure $p^{\mathrm{EOS}}(\tau, s) = -\partial_\tau e^{\mathrm{EOS}}(\tau, s)$.
  -/
  pEOS : ℝ → ℝ → ℝ
  /-- Thermodynamic temperature $T^{\mathrm{EOS}}(\tau, s) = \partial_s e^{\mathrm{EOS}}(\tau, s)$.
  -/
  TEOS : ℝ → ℝ → ℝ
  /-- Specific-volume derivative of pressure
  $\partial_\tau p^{\mathrm{EOS}}(\tau, s) = -\partial_{\tau\tau} e^{\mathrm{EOS}}(\tau, s)$. -/
  dpdTau : ℝ → ℝ → ℝ
  /-- Second entropy derivative of specific internal energy
  $\partial_{ss} e^{\mathrm{EOS}}(\tau, s)$. -/
  d2eDs2 : ℝ → ℝ → ℝ
  /-- Mixed second derivative $\partial_s \partial_\tau e^{\mathrm{EOS}}(\tau, s)$. -/
  d2eDsdTau : ℝ → ℝ → ℝ
  /-- Third specific-volume derivative $\partial_{\tau\tau\tau} e^{\mathrm{EOS}}(\tau, s)$. -/
  d3eDTau3 : ℝ → ℝ → ℝ
  /-- $\partial_\tau e^{\mathrm{EOS}}(\tau, s) = -p^{\mathrm{EOS}}(\tau, s)$ for $\tau > 0$. -/
  hasDerivAt_eEOS_tau : ∀ (τ s : ℝ), 0 < τ →
    HasDerivAt (fun x ↦ eEOS x s) (-pEOS τ s) τ
  /-- $\partial_s e^{\mathrm{EOS}}(\tau, s) = T^{\mathrm{EOS}}(\tau, s)$ for $\tau > 0$. -/
  hasDerivAt_eEOS_s : ∀ (τ s : ℝ), 0 < τ →
    HasDerivAt (fun x ↦ eEOS τ x) (TEOS τ s) s
  /-- $\partial_\tau p^{\mathrm{EOS}}(\tau, s) = \mathrm{dpdTau}(\tau, s)$ for $\tau > 0$. -/
  hasDerivAt_pEOS_tau : ∀ (τ s : ℝ), 0 < τ →
    HasDerivAt (fun x ↦ pEOS x s) (dpdTau τ s) τ
  /-- $\partial_s p^{\mathrm{EOS}}(\tau, s) = -\partial_s \partial_\tau e^{\mathrm{EOS}}(\tau, s)$
  for $\tau > 0$. -/
  hasDerivAt_pEOS_s : ∀ (τ s : ℝ), 0 < τ →
    HasDerivAt (fun x ↦ pEOS τ x) (-d2eDsdTau τ s) s
  /-- $\partial_\tau T^{\mathrm{EOS}}(\tau, s) = \partial_s \partial_\tau e^{\mathrm{EOS}}(\tau, s)$
  for $\tau > 0$. -/
  hasDerivAt_TEOS_tau : ∀ (τ s : ℝ), 0 < τ →
    HasDerivAt (fun x ↦ TEOS x s) (d2eDsdTau τ s) τ
  /-- $\partial_s T^{\mathrm{EOS}}(\tau, s) = \partial_{ss} e^{\mathrm{EOS}}(\tau, s)$
  for $\tau > 0$. -/
  hasDerivAt_TEOS_s : ∀ (τ s : ℝ), 0 < τ →
    HasDerivAt (fun x ↦ TEOS τ x) (d2eDs2 τ s) s
  /-- $\partial_\tau (\partial_\tau p^{\mathrm{EOS}})(\tau, s) =
  -\partial_{\tau\tau\tau} e^{\mathrm{EOS}}(\tau, s)$ for $\tau > 0$. -/
  hasDerivAt_dpdTau_tau : ∀ (τ s : ℝ), 0 < τ →
    HasDerivAt (fun x ↦ dpdTau x s) (-d3eDTau3 τ s) τ
  /-- Positivity of specific internal energy: $e^{\mathrm{EOS}}(\tau, s) > 0$ for $\tau > 0$. -/
  eEOS_pos : ∀ (τ s : ℝ), 0 < τ → 0 < eEOS τ s
  /-- Positivity of pressure: $p^{\mathrm{EOS}}(\tau, s) > 0$ for $\tau > 0$. -/
  pEOS_pos : ∀ (τ s : ℝ), 0 < τ → 0 < pEOS τ s
  /-- Positivity of temperature: $T^{\mathrm{EOS}}(\tau, s) > 0$ for $\tau > 0$. -/
  TEOS_pos : ∀ (τ s : ℝ), 0 < τ → 0 < TEOS τ s
  /-- Negative pressure derivative $\partial_\tau p^{\mathrm{EOS}}(\tau, s) < 0$ for
  $\tau > 0$. -/
  dpdTau_neg : ∀ (τ s : ℝ), 0 < τ → dpdTau τ s < 0
  /-- Strict convexity in $s$: $\partial_{ss} e^{\mathrm{EOS}}(\tau, s) > 0$ for $\tau > 0$. -/
  d2eDs2_pos : ∀ (τ s : ℝ), 0 < τ → 0 < d2eDs2 τ s
  /-- Strict joint Hessian positivity:
  $(\partial_s \partial_\tau e^{\mathrm{EOS}})^2 <
  (-\partial_\tau p^{\mathrm{EOS}}) \, \partial_{ss} e^{\mathrm{EOS}}$ for $\tau > 0$. -/
  hessian_pos : ∀ (τ s : ℝ), 0 < τ → (d2eDsdTau τ s) ^ 2 < (-dpdTau τ s) * d2eDs2 τ s
  /-- Negative third specific-volume derivative
  $\partial_{\tau\tau\tau} e^{\mathrm{EOS}}(\tau, s) < 0$ for $\tau > 0$. -/
  d3eDTau3_neg : ∀ (τ s : ℝ), 0 < τ → d3eDTau3 τ s < 0
  /-- Right inverse relation $e^{\mathrm{EOS}}(\tau, s^{\mathrm{EOS}}(\tau, e)) = e$ for
  $\tau > 0$ and $e > 0$. -/
  eEOS_sEOS : ∀ (τ e : ℝ), 0 < τ → 0 < e → eEOS τ (sEOS τ e) = e
  /-- Left inverse relation $s^{\mathrm{EOS}}(\tau, e^{\mathrm{EOS}}(\tau, s)) = s$ for
  $\tau > 0$. -/
  sEOS_eEOS : ∀ (τ s : ℝ), 0 < τ → sEOS τ (eEOS τ s) = s
  /-- Strict concavity of specific entropy $(\tau, e) \mapsto s^{\mathrm{EOS}}(\tau, e)$ on
  $(0, \infty) \times (0, \infty)$. -/
  sEOS_strictConcave : StrictConcaveOn ℝ (Set.Ioi 0 ×ˢ Set.Ioi 0) (fun p ↦ sEOS p.1 p.2)

namespace WeylEOS

/-- Acoustic sound speed $c(\tau, s) = \tau \sqrt{-\partial_\tau p^{\mathrm{EOS}}(\tau, s)}$. -/
noncomputable def soundSpeed (eos : WeylEOS) (τ s : ℝ) : ℝ :=
  τ * Real.sqrt (-eos.dpdTau τ s)

/-- Definitional unfolding of `WeylEOS.soundSpeed`. -/
theorem soundSpeed_def (eos : WeylEOS) (τ s : ℝ) :
    eos.soundSpeed τ s = τ * Real.sqrt (-eos.dpdTau τ s) := rfl

/-- The acoustic sound speed $c(\tau, s)$ is strictly positive for $\tau > 0$. -/
theorem soundSpeed_pos (eos : WeylEOS) {τ : ℝ} (s : ℝ) (hτ : 0 < τ) :
    0 < eos.soundSpeed τ s :=
  mul_pos hτ (Real.sqrt_pos.mpr (neg_pos.mpr (eos.dpdTau_neg τ s hτ)))

/-- Squared sound speed identity $c(\tau, s)^2 = \tau^2 (-\partial_\tau p^{\mathrm{EOS}}(\tau, s))$
for $\tau > 0$. -/
theorem soundSpeed_sq (eos : WeylEOS) {τ : ℝ} (s : ℝ) (hτ : 0 < τ) :
    eos.soundSpeed τ s ^ 2 = τ ^ 2 * (-eos.dpdTau τ s) := by
  rw [soundSpeed_def, mul_pow, Real.sq_sqrt (neg_nonneg.mpr (eos.dpdTau_neg τ s hτ).le)]

/-- For fixed $\tau > 0$, $s \mapsto e^{\mathrm{EOS}}(\tau, s)$ is strictly increasing on
$\mathbb{R}$. -/
theorem eEOS_strictMono_s (eos : WeylEOS) {τ : ℝ} (hτ : 0 < τ) :
    StrictMono (fun s ↦ eos.eEOS τ s) :=
  strictMono_of_hasDerivAt_pos (fun s ↦ eos.hasDerivAt_eEOS_s τ s hτ)
    (fun s ↦ eos.TEOS_pos τ s hτ)

/-- For fixed $\tau > 0$, $e \mapsto s^{\mathrm{EOS}}(\tau, e)$ is strictly increasing on
$(0, \infty)$. -/
theorem sEOS_strictMono_e (eos : WeylEOS) {τ : ℝ} (hτ : 0 < τ) :
    StrictMonoOn (fun e ↦ eos.sEOS τ e) (Set.Ioi 0) := by
  intro e₁ he₁ e₂ he₂ hlt
  by_contra hle
  push Not at hle
  have hmono := (eos.eEOS_strictMono_s hτ).monotone hle
  rw [eos.eEOS_sEOS τ e₂ hτ he₂, eos.eEOS_sEOS τ e₁ hτ he₁] at hmono
  linarith

/-- For fixed $s \in \mathbb{R}$, $\tau \mapsto p^{\mathrm{EOS}}(\tau, s)$ is strictly decreasing
on $(0, \infty)$. -/
theorem pEOS_strictAnti_tau (eos : WeylEOS) (s : ℝ) :
    StrictAntiOn (fun τ ↦ eos.pEOS τ s) (Set.Ioi 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun τ ↦ eos.dpdTau τ s) (convex_Ioi 0)
    ?_ ?_ ?_
  · intro τ hτ
    exact (eos.hasDerivAt_pEOS_tau τ s hτ).continuousAt.continuousWithinAt
  · intro τ hτ
    rw [interior_Ioi] at hτ
    exact (eos.hasDerivAt_pEOS_tau τ s hτ).hasDerivWithinAt
  · intro τ hτ
    rw [interior_Ioi] at hτ
    exact eos.dpdTau_neg τ s hτ

/-- Callen extensive total entropy $S(M, V, E) = M \, s^{\mathrm{EOS}}(V / M, E / M)$. -/
noncomputable def totalEntropy (eos : WeylEOS) (M V E : ℝ) : ℝ :=
  M * eos.sEOS (V / M) (E / M)

/-- Definitional unfolding of `WeylEOS.totalEntropy`. -/
theorem totalEntropy_def (eos : WeylEOS) (M V E : ℝ) :
    eos.totalEntropy M V E = M * eos.sEOS (V / M) (E / M) := rfl

/-- Callen extensive entropy $S(M, V, E)$ is positively homogeneous of degree $1$. -/
theorem totalEntropy_posHom (eos : WeylEOS) {c : ℝ} (hc : 0 < c) (M V E : ℝ) :
    eos.totalEntropy (c * M) (c * V) (c * E) = c * eos.totalEntropy M V E := by
  simp only [totalEntropy_def, mul_div_mul_left _ _ hc.ne', mul_assoc]

/-- For fixed $M > 0$ and $V > 0$, $E \mapsto S(M, V, E)$ is strictly increasing on $(0, \infty)$.
-/
theorem totalEntropy_strictMono_E (eos : WeylEOS) {M V : ℝ} (hM : 0 < M) (hV : 0 < V) :
    StrictMonoOn (fun E ↦ eos.totalEntropy M V E) (Set.Ioi 0) := by
  intro E₁ hE₁ E₂ hE₂ hlt
  simp only [totalEntropy_def]
  exact mul_lt_mul_of_pos_left
    (eos.sEOS_strictMono_e (div_pos hV hM) (div_pos hE₁ hM) (div_pos hE₂ hM)
      (div_lt_div_of_pos_right hlt hM)) hM

/-- Callen extensive entropy $(M, V, E) \mapsto S(M, V, E)$ is concave on $(0, \infty)^3$. -/
theorem totalEntropy_concaveOn (eos : WeylEOS) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun p ↦ eos.totalEntropy p.1 p.2.1 p.2.2) := by
  refine ⟨(convex_Ioi 0).prod ((convex_Ioi 0).prod (convex_Ioi 0)), ?_⟩
  rintro ⟨M₁, V₁, E₁⟩ h₁ ⟨M₂, V₂, E₂⟩ h₂ a b ha hb hab
  rcases h₁ with ⟨hM₁, hV₁, hE₁⟩
  rcases h₂ with ⟨hM₂, hV₂, hE₂⟩
  simp only [mem_Ioi] at hM₁ hV₁ hE₁ hM₂ hV₂ hE₂
  simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, totalEntropy_def]
  have hM : 0 < a * M₁ + b * M₂ := pos_convexCombo hM₁ hM₂ ha hb hab
  let α : ℝ := a * M₁ / (a * M₁ + b * M₂)
  let β : ℝ := b * M₂ / (a * M₁ + b * M₂)
  have hα : 0 ≤ α := div_nonneg (mul_nonneg ha hM₁.le) hM.le
  have hβ : 0 ≤ β := div_nonneg (mul_nonneg hb hM₂.le) hM.le
  have hαβ : α + β = 1 := by
    dsimp [α, β]
    rw [← add_div, div_self hM.ne']
  have hV_eq : α * (V₁ / M₁) + β * (V₂ / M₂) = (a * V₁ + b * V₂) / (a * M₁ + b * M₂) := by
    dsimp [α, β]
    field_simp [hM₁.ne', hM₂.ne', hM.ne']
  have hE_eq : α * (E₁ / M₁) + β * (E₂ / M₂) = (a * E₁ + b * E₂) / (a * M₁ + b * M₂) := by
    dsimp [α, β]
    field_simp [hM₁.ne', hM₂.ne', hM.ne']
  have hmem₁ : (V₁ / M₁, E₁ / M₁) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    ⟨mem_Ioi.mpr (div_pos hV₁ hM₁), mem_Ioi.mpr (div_pos hE₁ hM₁)⟩
  have hmem₂ : (V₂ / M₂, E₂ / M₂) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    ⟨mem_Ioi.mpr (div_pos hV₂ hM₂), mem_Ioi.mpr (div_pos hE₂ hM₂)⟩
  have hs := eos.sEOS_strictConcave.concaveOn.2 hmem₁ hmem₂ hα hβ hαβ
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hs
  rw [hV_eq, hE_eq] at hs
  calc
    a * (M₁ * eos.sEOS (V₁ / M₁) (E₁ / M₁)) + b * (M₂ * eos.sEOS (V₂ / M₂) (E₂ / M₂))
      = (a * M₁ + b * M₂) *
          (α * eos.sEOS (V₁ / M₁) (E₁ / M₁) + β * eos.sEOS (V₂ / M₂) (E₂ / M₂)) := by
          dsimp [α, β]
          field_simp [hM.ne']
    _ ≤ (a * M₁ + b * M₂) *
          eos.sEOS ((a * V₁ + b * V₂) / (a * M₁ + b * M₂))
            ((a * E₁ + b * E₂) / (a * M₁ + b * M₂)) :=
          mul_le_mul_of_nonneg_left hs hM.le

end WeylEOS

/-! ### 2. Ideal gas equation of state -/

private lemma idealGas_hasDerivAt_mul_rpow (c p τ : ℝ) (hτ : 0 < τ) :
    HasDerivAt (fun x ↦ c * x ^ p) (c * p * τ ^ (p - 1)) τ := by
  have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hτ.ne')).const_mul c
  simpa [mul_assoc] using hd

/-- The ideal gas equation of state with adiabatic index $\gamma > 1$, given by
$e^{\mathrm{EOS}}(\tau, s) = \tau^{1 - \gamma} \exp(s)$ and
$s^{\mathrm{EOS}}(\tau, e) = \log(e) + (\gamma - 1) \log(\tau)$. -/
noncomputable def idealGasEOS (γ : ℝ) (hγ : 1 < γ) : WeylEOS where
  eEOS := fun τ s ↦ τ ^ (1 - γ) * Real.exp s
  sEOS := fun τ e ↦ Real.log e + (γ - 1) * Real.log τ
  pEOS := fun τ s ↦ (γ - 1) * τ ^ (-γ) * Real.exp s
  TEOS := fun τ s ↦ τ ^ (1 - γ) * Real.exp s
  dpdTau := fun τ s ↦ -γ * (γ - 1) * τ ^ (-γ - 1) * Real.exp s
  d2eDs2 := fun τ s ↦ τ ^ (1 - γ) * Real.exp s
  d2eDsdTau := fun τ s ↦ -(γ - 1) * τ ^ (-γ) * Real.exp s
  d3eDTau3 := fun τ s ↦ -γ * (γ + 1) * (γ - 1) * τ ^ (-γ - 2) * Real.exp s
  hasDerivAt_eEOS_tau := by
    intro τ s hτ
    have hd : HasDerivAt (fun x ↦ Real.exp s * x ^ (1 - γ))
        (-((γ - 1) * τ ^ (-γ) * Real.exp s)) τ := by
      refine (idealGas_hasDerivAt_mul_rpow (Real.exp s) (1 - γ) τ hτ).congr_deriv ?_
      rw [show (1 - γ) - 1 = -γ by ring]
      ring
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  hasDerivAt_eEOS_s := by
    intro τ s _
    simpa using (Real.hasDerivAt_exp s).const_mul (τ ^ (1 - γ))
  hasDerivAt_pEOS_tau := by
    intro τ s hτ
    have hd : HasDerivAt (fun x ↦ (γ - 1) * Real.exp s * x ^ (-γ))
        (-γ * (γ - 1) * τ ^ (-γ - 1) * Real.exp s) τ := by
      refine (idealGas_hasDerivAt_mul_rpow ((γ - 1) * Real.exp s) (-γ) τ hτ).congr_deriv ?_
      ring
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by ring)
  hasDerivAt_pEOS_s := by
    intro τ s _
    have hd : HasDerivAt (fun x ↦ (γ - 1) * τ ^ (-γ) * Real.exp x)
        (-(-(γ - 1) * τ ^ (-γ) * Real.exp s)) s := by
      refine ((Real.hasDerivAt_exp s).const_mul ((γ - 1) * τ ^ (-γ))).congr_deriv ?_
      ring
    exact hd
  hasDerivAt_TEOS_tau := by
    intro τ s hτ
    have hd : HasDerivAt (fun x ↦ Real.exp s * x ^ (1 - γ))
        (-(γ - 1) * τ ^ (-γ) * Real.exp s) τ := by
      refine (idealGas_hasDerivAt_mul_rpow (Real.exp s) (1 - γ) τ hτ).congr_deriv ?_
      rw [show (1 - γ) - 1 = -γ by ring]
      ring
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  hasDerivAt_TEOS_s := by
    intro τ s _
    simpa using (Real.hasDerivAt_exp s).const_mul (τ ^ (1 - γ))
  hasDerivAt_dpdTau_tau := by
    intro τ s hτ
    have hd : HasDerivAt (fun x ↦ -γ * (γ - 1) * Real.exp s * x ^ (-γ - 1))
        (-(-γ * (γ + 1) * (γ - 1) * τ ^ (-γ - 2) * Real.exp s)) τ := by
      refine (idealGas_hasDerivAt_mul_rpow (-γ * (γ - 1) * Real.exp s) (-γ - 1) τ hτ).congr_deriv
        ?_
      rw [show -γ - 1 - 1 = -γ - 2 by ring]
      ring
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by ring)
  eEOS_pos := fun τ s hτ ↦ mul_pos (Real.rpow_pos_of_pos hτ _) (Real.exp_pos s)
  pEOS_pos := fun τ s hτ ↦
    mul_pos (mul_pos (sub_pos.mpr hγ) (Real.rpow_pos_of_pos hτ _)) (Real.exp_pos s)
  TEOS_pos := fun τ s hτ ↦ mul_pos (Real.rpow_pos_of_pos hτ _) (Real.exp_pos s)
  dpdTau_neg := by
    intro τ s hτ
    have hγ0 : 0 < γ := zero_lt_one.trans hγ
    have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
    have hτp : 0 < τ ^ (-γ - 1) := Real.rpow_pos_of_pos hτ _
    have hexp : 0 < Real.exp s := Real.exp_pos s
    nlinarith [mul_pos hγ0 hγ1, mul_pos hτp hexp]
  d2eDs2_pos := fun τ s hτ ↦ mul_pos (Real.rpow_pos_of_pos hτ _) (Real.exp_pos s)
  hessian_pos := by
    intro τ s hτ
    have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
    have hexp2 : 0 < Real.exp s ^ 2 := sq_pos_of_pos (Real.exp_pos s)
    have hrpow : τ ^ (-γ - 1) * τ ^ (1 - γ) = (τ ^ (-γ)) ^ 2 := by
      rw [← Real.rpow_add hτ, sq, ← Real.rpow_add hτ]
      congr 1
      ring
    have hlhs : (-(γ - 1) * τ ^ (-γ) * Real.exp s) ^ 2 =
        (γ - 1) ^ 2 * (τ ^ (-γ)) ^ 2 * Real.exp s ^ 2 := by ring
    have hrhs : (-(-γ * (γ - 1) * τ ^ (-γ - 1) * Real.exp s)) * (τ ^ (1 - γ) * Real.exp s) =
        γ * (γ - 1) * (τ ^ (-γ)) ^ 2 * Real.exp s ^ 2 := by
      calc
        (-(-γ * (γ - 1) * τ ^ (-γ - 1) * Real.exp s)) * (τ ^ (1 - γ) * Real.exp s)
          = γ * (γ - 1) * (τ ^ (-γ - 1) * τ ^ (1 - γ)) * Real.exp s ^ 2 := by ring
        _ = γ * (γ - 1) * (τ ^ (-γ)) ^ 2 * Real.exp s ^ 2 := by rw [hrpow]
    rw [hlhs, hrhs]
    have hcoeff : (γ - 1) ^ 2 < γ * (γ - 1) := by nlinarith
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right hcoeff (sq_pos_of_pos (Real.rpow_pos_of_pos hτ _))) hexp2
  d3eDTau3_neg := by
    intro τ s hτ
    have hγ0 : 0 < γ := zero_lt_one.trans hγ
    have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
    have hγp : 0 < γ + 1 := by linarith
    have hpos : 0 < γ * (γ + 1) * (γ - 1) * τ ^ (-γ - 2) * Real.exp s :=
      mul_pos (mul_pos (mul_pos (mul_pos hγ0 hγp) hγ1) (Real.rpow_pos_of_pos hτ _))
        (Real.exp_pos s)
    linarith
  eEOS_sEOS := by
    intro τ e hτ he
    rw [Real.exp_add, Real.exp_log he, mul_comm (γ - 1), Real.exp_mul, Real.exp_log hτ,
      mul_left_comm, ← Real.rpow_add hτ, show (1 - γ) + (γ - 1) = 0 by ring,
      Real.rpow_zero, mul_one]
  sEOS_eEOS := by
    intro τ s hτ
    rw [Real.log_mul (Real.rpow_pos_of_pos hτ _).ne' (Real.exp_pos s).ne', Real.log_exp,
      Real.log_rpow hτ]
    ring
  sEOS_strictConcave := by
    refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), ?_⟩
    rintro ⟨τ₁, e₁⟩ ⟨hτ₁, he₁⟩ ⟨τ₂, e₂⟩ ⟨hτ₂, he₂⟩ hne a b ha hb hab
    simp only [mem_Ioi] at hτ₁ he₁ hτ₂ he₂
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
    have hlog_e_le := strictConcaveOn_log_Ioi.concaveOn.2 he₁ he₂ ha.le hb.le hab
    have hlog_tau_le := strictConcaveOn_log_Ioi.concaveOn.2 hτ₁ hτ₂ ha.le hb.le hab
    simp only [smul_eq_mul] at hlog_e_le hlog_tau_le
    by_cases hτ_eq : τ₁ = τ₂
    · have he_ne : e₁ ≠ e₂ := by
        intro he_eq
        exact hne (Prod.ext hτ_eq he_eq)
      have hlog_e_lt := strictConcaveOn_log_Ioi.2 he₁ he₂ he_ne ha hb hab
      simp only [smul_eq_mul] at hlog_e_lt
      have htau_mul : (γ - 1) * (a * Real.log τ₁ + b * Real.log τ₂) ≤
          (γ - 1) * Real.log (a * τ₁ + b * τ₂) :=
        mul_le_mul_of_nonneg_left hlog_tau_le hγ1.le
      linarith
    · have hlog_tau_lt := strictConcaveOn_log_Ioi.2 hτ₁ hτ₂ hτ_eq ha hb hab
      simp only [smul_eq_mul] at hlog_tau_lt
      have htau_mul : (γ - 1) * (a * Real.log τ₁ + b * Real.log τ₂) <
          (γ - 1) * Real.log (a * τ₁ + b * τ₂) :=
        mul_lt_mul_of_pos_left hlog_tau_lt hγ1
      linarith

/-- Evaluation of `(idealGasEOS γ hγ).eEOS`. -/
@[simp, grind =] theorem idealGasEOS_eEOS_apply (γ : ℝ) (hγ : 1 < γ) (τ s : ℝ) :
    (idealGasEOS γ hγ).eEOS τ s = τ ^ (1 - γ) * Real.exp s := rfl

/-- Evaluation of `(idealGasEOS γ hγ).sEOS`. -/
@[simp, grind =] theorem idealGasEOS_sEOS_apply (γ : ℝ) (hγ : 1 < γ) (τ e : ℝ) :
    (idealGasEOS γ hγ).sEOS τ e = Real.log e + (γ - 1) * Real.log τ := rfl

/-- Evaluation of `(idealGasEOS γ hγ).dpdTau`. -/
@[simp, grind =] theorem idealGasEOS_dpdTau_apply (γ : ℝ) (hγ : 1 < γ) (τ s : ℝ) :
    (idealGasEOS γ hγ).dpdTau τ s = -γ * (γ - 1) * τ ^ (-γ - 1) * Real.exp s := rfl

/-- Ideal gas pressure relation $p^{\mathrm{EOS}}(\tau, s) = (\gamma - 1) e^{\mathrm{EOS}}(\tau, s)
/ \tau$ for $\tau > 0$. -/
theorem idealGasEOS_pEOS_apply (γ : ℝ) (hγ : 1 < γ) {τ : ℝ} (s : ℝ) (hτ : 0 < τ) :
    (idealGasEOS γ hγ).pEOS τ s = (γ - 1) * (idealGasEOS γ hγ).eEOS τ s / τ := by
  change (γ - 1) * τ ^ (-γ) * Real.exp s = (γ - 1) * (τ ^ (1 - γ) * Real.exp s) / τ
  have hpow : τ ^ (1 - γ) / τ = τ ^ (-γ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one τ, ← Real.rpow_add hτ]
    congr 1
    ring
  calc
    (γ - 1) * τ ^ (-γ) * Real.exp s = (γ - 1) * (τ ^ (1 - γ) / τ) * Real.exp s := by rw [hpow]
    _ = (γ - 1) * (τ ^ (1 - γ) * Real.exp s) / τ := by ring

/-- Ideal gas squared sound speed relation $c(\tau, s)^2 = \gamma (\gamma - 1)
e^{\mathrm{EOS}}(\tau, s)$ for $\tau > 0$. -/
theorem idealGasEOS_soundSpeed_sq (γ : ℝ) (hγ : 1 < γ) {τ : ℝ} (s : ℝ) (hτ : 0 < τ) :
    (idealGasEOS γ hγ).soundSpeed τ s ^ 2 = γ * (γ - 1) * (idealGasEOS γ hγ).eEOS τ s := by
  rw [(idealGasEOS γ hγ).soundSpeed_sq s hτ, idealGasEOS_dpdTau_apply, idealGasEOS_eEOS_apply]
  have hpow : τ ^ 2 * τ ^ (-γ - 1) = τ ^ (1 - γ) := by
    have h2 : τ ^ (2 : ℝ) = τ ^ 2 := by norm_cast
    rw [← h2, ← Real.rpow_add hτ]
    congr 1
    ring
  calc
    τ ^ 2 * -(-γ * (γ - 1) * τ ^ (-γ - 1) * Real.exp s)
      = γ * (γ - 1) * (τ ^ 2 * τ ^ (-γ - 1)) * Real.exp s := by ring
    _ = γ * (γ - 1) * (τ ^ (1 - γ) * Real.exp s) := by rw [hpow]; ring

/-! ### 3. Admissible states and Appendix A convexity / concavity properties -/

/-- Internal energy density $\Lambda(\rho, \rho u, \rho E) = \rho E - (\rho u)^2 / (2\rho)$ on
conservative states `U : ℝ × ℝ × ℝ`. -/
noncomputable def internalEnergyDensity (U : ℝ × ℝ × ℝ) : ℝ :=
  U.2.2 - U.2.1 ^ 2 / (2 * U.1)

/-- Definitional unfolding of `internalEnergyDensity`. -/
theorem internalEnergyDensity_def (U : ℝ × ℝ × ℝ) :
    internalEnergyDensity U = U.2.2 - U.2.1 ^ 2 / (2 * U.1) := rfl

@[simp, grind =] theorem internalEnergyDensity_mk (ρ m E : ℝ) :
    internalEnergyDensity (ρ, m, E) = E - m ^ 2 / (2 * ρ) := rfl

private lemma internalEnergyDensity_smul (c : ℝ) (U : ℝ × ℝ × ℝ) :
    internalEnergyDensity (c • U) = c * internalEnergyDensity U := by
  rcases U with ⟨ρ, m, E⟩
  simp only [Prod.smul_mk, smul_eq_mul, internalEnergyDensity_mk]
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hρ : ρ = 0
    · subst hρ; simp
    · field_simp [hc, hρ]

/-- Set of admissible conservative states
$\Omega = \{(\rho, \rho u, \rho E) \in \mathbb{R}^3 \mid \rho > 0,\ \Lambda(\mathbf{U}) > 0\}$.
-/
def admissibleSet : Set (ℝ × ℝ × ℝ) :=
  {U | 0 < U.1 ∧ 0 < internalEnergyDensity U}

/-- Characterization of membership in `admissibleSet`. -/
@[simp, grind =] theorem mem_admissibleSet_iff (U : ℝ × ℝ × ℝ) :
    U ∈ admissibleSet ↔ 0 < U.1 ∧ 0 < internalEnergyDensity U := Iff.rfl

/-- Exact Jensen remainder identity for `internalEnergyDensity`:
$\Lambda(\theta_1 \mathbf{U}_1 + \theta_2 \mathbf{U}_2) -
(\theta_1 \Lambda(\mathbf{U}_1) + \theta_2 \Lambda(\mathbf{U}_2)) =
\frac{\theta_1 \theta_2}{2(\theta_1 \rho_1 + \theta_2 \rho_2)}
\left((\rho u)_1 \sqrt{\rho_2 / \rho_1} - (\rho u)_2 \sqrt{\rho_1 / \rho_2}\right)^2$. -/
theorem internalEnergyDensity_convexCombo_sub
    {U₁ U₂ : ℝ × ℝ × ℝ} (h₁ : 0 < U₁.1) (h₂ : 0 < U₂.1)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ * U₁.1 + θ₂ * U₂.1 ≠ 0) :
    internalEnergyDensity (θ₁ • U₁ + θ₂ • U₂) -
        (θ₁ * internalEnergyDensity U₁ + θ₂ * internalEnergyDensity U₂) =
      θ₁ * θ₂ / (2 * (θ₁ * U₁.1 + θ₂ * U₂.1)) *
        (U₁.2.1 * Real.sqrt (U₂.1 / U₁.1) - U₂.2.1 * Real.sqrt (U₁.1 / U₂.1)) ^ 2 := by
  rcases U₁ with ⟨ρ₁, m₁, E₁⟩
  rcases U₂ with ⟨ρ₂, m₂, E₂⟩
  simp only at h₁ h₂ hθ ⊢
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, internalEnergyDensity_mk]
  have hs1 : Real.sqrt (ρ₂ / ρ₁) ^ 2 = ρ₂ / ρ₁ := Real.sq_sqrt (div_pos h₂ h₁).le
  have hs2 : Real.sqrt (ρ₁ / ρ₂) ^ 2 = ρ₁ / ρ₂ := Real.sq_sqrt (div_pos h₁ h₂).le
  have hs12 : Real.sqrt (ρ₂ / ρ₁) * Real.sqrt (ρ₁ / ρ₂) = 1 := by
    rw [← Real.sqrt_mul (div_pos h₂ h₁).le]
    have hmul : ρ₂ / ρ₁ * (ρ₁ / ρ₂) = 1 := by field_simp [h₁.ne', h₂.ne']
    rw [hmul, Real.sqrt_one]
  calc
    (θ₁ * E₁ + θ₂ * E₂ - (θ₁ * m₁ + θ₂ * m₂) ^ 2 / (2 * (θ₁ * ρ₁ + θ₂ * ρ₂))) -
        (θ₁ * (E₁ - m₁ ^ 2 / (2 * ρ₁)) + θ₂ * (E₂ - m₂ ^ 2 / (2 * ρ₂)))
      = θ₁ * θ₂ / (2 * (θ₁ * ρ₁ + θ₂ * ρ₂)) *
          (m₁ ^ 2 * (ρ₂ / ρ₁) + m₂ ^ 2 * (ρ₁ / ρ₂) - 2 * m₁ * m₂) := by
          field_simp [h₁.ne', h₂.ne', hθ]
          ring
    _ = θ₁ * θ₂ / (2 * (θ₁ * ρ₁ + θ₂ * ρ₂)) *
          (m₁ ^ 2 * Real.sqrt (ρ₂ / ρ₁) ^ 2 + m₂ ^ 2 * Real.sqrt (ρ₁ / ρ₂) ^ 2 -
            2 * m₁ * m₂ * (Real.sqrt (ρ₂ / ρ₁) * Real.sqrt (ρ₁ / ρ₂))) := by
          rw [hs1, hs2, hs12, mul_one]
    _ = θ₁ * θ₂ / (2 * (θ₁ * ρ₁ + θ₂ * ρ₂)) *
          (m₁ * Real.sqrt (ρ₂ / ρ₁) - m₂ * Real.sqrt (ρ₁ / ρ₂)) ^ 2 := by ring

/-- The internal energy density $\Lambda$ is concave on $(0, \infty) \times \mathbb{R}^2$. -/
theorem concaveOn_internalEnergyDensity :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (ℝ × ℝ))) internalEnergyDensity := by
  refine ⟨(convex_Ioi 0).prod convex_univ, ?_⟩
  rintro U₁ ⟨h₁, -⟩ U₂ ⟨h₂, -⟩ θ₁ θ₂ hθ₁ hθ₂ hθ
  simp only [mem_Ioi] at h₁ h₂
  have hden : 0 < θ₁ * U₁.1 + θ₂ * U₂.1 := pos_convexCombo h₁ h₂ hθ₁ hθ₂ hθ
  have hdiff := internalEnergyDensity_convexCombo_sub h₁ h₂ hden.ne'
  have hnonneg : 0 ≤ θ₁ * θ₂ / (2 * (θ₁ * U₁.1 + θ₂ * U₂.1)) *
      (U₁.2.1 * Real.sqrt (U₂.1 / U₁.1) - U₂.2.1 * Real.sqrt (U₁.1 / U₂.1)) ^ 2 := by
    positivity
  simp only [smul_eq_mul]
  linarith

/-- The set of admissible states $\Omega$ is convex. -/
theorem convex_admissibleSet : Convex ℝ admissibleSet := by
  have hset : admissibleSet =
      {U ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (ℝ × ℝ)) | 0 < internalEnergyDensity U} := by
    ext U
    simp [mem_admissibleSet_iff]
  rw [hset]
  exact concaveOn_internalEnergyDensity.convex_gt 0

/-- Specific entropy written in $(\mathcal{T}, u, E)$ coordinates:
$\mathcal{U}(\mathcal{T}, u, E) = s^{\mathrm{EOS}}(\mathcal{T}, E - u^2 / 2)$. -/
noncomputable def specificEntropyConservative (eos : WeylEOS) (W : ℝ × ℝ × ℝ) : ℝ :=
  eos.sEOS W.1 (W.2.2 - W.2.1 ^ 2 / 2)

/-- Definitional unfolding of `specificEntropyConservative`. -/
theorem specificEntropyConservative_def (eos : WeylEOS) (W : ℝ × ℝ × ℝ) :
    specificEntropyConservative eos W = eos.sEOS W.1 (W.2.2 - W.2.1 ^ 2 / 2) := rfl

@[simp, grind =] theorem specificEntropyConservative_mk (eos : WeylEOS) (τ u E : ℝ) :
    specificEntropyConservative eos (τ, u, E) = eos.sEOS τ (E - u ^ 2 / 2) := rfl

private lemma convex_specificEntropyConservativeDomain :
    Convex ℝ {W : ℝ × ℝ × ℝ | 0 < W.1 ∧ 0 < W.2.2 - W.2.1 ^ 2 / 2} := by
  rintro ⟨τ₁, u₁, E₁⟩ ⟨hτ₁, he₁⟩ ⟨τ₂, u₂, E₂⟩ ⟨hτ₂, he₂⟩ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hτ₁ he₁ hτ₂ he₂ ⊢
  refine ⟨pos_convexCombo hτ₁ hτ₂ ha hb hab, ?_⟩
  have hk := kineticDiff_convexCombo_sub u₁ E₁ u₂ E₂ a b hab
  have hnonneg : 0 ≤ a * b / 2 * (u₁ - u₂) ^ 2 := by positivity
  have hcomb : 0 < a * (E₁ - u₁ ^ 2 / 2) + b * (E₂ - u₂ ^ 2 / 2) :=
    pos_convexCombo he₁ he₂ ha hb hab
  linarith

/-- The conservative specific entropy $(\mathcal{T}, u, E) \mapsto \mathcal{U}(\mathcal{T}, u, E)$
is strictly concave on $\{\mathcal{T} > 0,\ E - u^2/2 > 0\}$. -/
theorem strictConcaveOn_specificEntropyConservative (eos : WeylEOS) :
    StrictConcaveOn ℝ {W : ℝ × ℝ × ℝ | 0 < W.1 ∧ 0 < W.2.2 - W.2.1 ^ 2 / 2}
      (specificEntropyConservative eos) := by
  refine ⟨convex_specificEntropyConservativeDomain, ?_⟩
  rintro ⟨τ₁, u₁, E₁⟩ ⟨hτ₁, he₁⟩ ⟨τ₂, u₂, E₂⟩ ⟨hτ₂, he₂⟩ hne a b ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, specificEntropyConservative_mk]
  have hτ : 0 < a * τ₁ + b * τ₂ := pos_convexCombo hτ₁ hτ₂ ha.le hb.le hab
  have he_comb : 0 < a * (E₁ - u₁ ^ 2 / 2) + b * (E₂ - u₂ ^ 2 / 2) :=
    pos_convexCombo he₁ he₂ ha.le hb.le hab
  have hk := kineticDiff_convexCombo_sub u₁ E₁ u₂ E₂ a b hab
  have he_lt_base : a * (E₁ - u₁ ^ 2 / 2) + b * (E₂ - u₂ ^ 2 / 2) ≤
      a * E₁ + b * E₂ - (a * u₁ + b * u₂) ^ 2 / 2 := by
    have hnonneg : 0 ≤ a * b / 2 * (u₁ - u₂) ^ 2 := by positivity
    linarith
  have he : 0 < a * E₁ + b * E₂ - (a * u₁ + b * u₂) ^ 2 / 2 := lt_of_lt_of_le he_comb he_lt_base
  have hmem₁ : (τ₁, E₁ - u₁ ^ 2 / 2) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    ⟨mem_Ioi.mpr hτ₁, mem_Ioi.mpr he₁⟩
  have hmem₂ : (τ₂, E₂ - u₂ ^ 2 / 2) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    ⟨mem_Ioi.mpr hτ₂, mem_Ioi.mpr he₂⟩
  have hs_le := eos.sEOS_strictConcave.concaveOn.2 hmem₁ hmem₂ ha.le hb.le hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hs_le
  by_cases hu : u₁ = u₂
  · have hpair_ne : (τ₁, E₁ - u₁ ^ 2 / 2) ≠ (τ₂, E₂ - u₂ ^ 2 / 2) := by
      intro hp
      apply hne
      have hτ_eq : τ₁ = τ₂ := congrArg Prod.fst hp
      have he_eq : E₁ - u₁ ^ 2 / 2 = E₂ - u₂ ^ 2 / 2 := congrArg Prod.snd hp
      have hE_eq : E₁ = E₂ := by rw [hu] at he_eq; linarith
      simp [hτ_eq, hu, hE_eq]
    have hs_lt := eos.sEOS_strictConcave.2 hmem₁ hmem₂ hpair_ne ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hs_lt
    have hmono := (eos.sEOS_strictMono_e hτ).monotoneOn he_comb he he_lt_base
    exact lt_of_lt_of_le hs_lt hmono
  · have he_lt : a * (E₁ - u₁ ^ 2 / 2) + b * (E₂ - u₂ ^ 2 / 2) <
        a * E₁ + b * E₂ - (a * u₁ + b * u₂) ^ 2 / 2 := by
      have hpos : 0 < a * b / 2 * (u₁ - u₂) ^ 2 :=
        mul_pos (div_pos (mul_pos ha hb) two_pos) (sq_pos_of_ne_zero (sub_ne_zero.mpr hu))
      linarith
    have hmono := eos.sEOS_strictMono_e hτ he_comb he he_lt
    exact lt_of_le_of_lt hs_le hmono

/-- Conservative mathematical entropy $\eta(\rho, \rho\mathcal{T}, \rho u, \rho E) =
\rho \, s^{\mathrm{EOS}}(\rho\mathcal{T} / \rho, \Lambda(\rho, \rho u, \rho E) / \rho)$. -/
noncomputable def entropyFunctional (eos : WeylEOS) (Z : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  Z.1 * eos.sEOS (Z.2.1 / Z.1) (internalEnergyDensity (Z.1, Z.2.2.1, Z.2.2.2) / Z.1)

/-- Definitional unfolding of `entropyFunctional`. -/
theorem entropyFunctional_def (eos : WeylEOS) (Z : ℝ × ℝ × ℝ × ℝ) :
    entropyFunctional eos Z =
      Z.1 * eos.sEOS (Z.2.1 / Z.1) (internalEnergyDensity (Z.1, Z.2.2.1, Z.2.2.2) / Z.1) := rfl

@[simp, grind =] theorem entropyFunctional_mk (eos : WeylEOS) (ρ V m E : ℝ) :
    entropyFunctional eos (ρ, V, m, E) =
      ρ * eos.sEOS (V / ρ) (internalEnergyDensity (ρ, m, E) / ρ) := rfl

/-- Identification $\eta(\rho, \rho\mathcal{T}, \rho u, \rho E) =
S(\rho, \rho\mathcal{T}, \Lambda(\rho, \rho u, \rho E))$ via Callen's extensive entropy. -/
theorem entropyFunctional_eq_totalEntropy (eos : WeylEOS) (Z : ℝ × ℝ × ℝ × ℝ) :
    entropyFunctional eos Z =
      eos.totalEntropy Z.1 Z.2.1 (internalEnergyDensity (Z.1, Z.2.2.1, Z.2.2.2)) := rfl

/-- The conservative entropy functional $\eta$ is positively homogeneous of degree $1$. -/
theorem entropyFunctional_posHom (eos : WeylEOS) {c : ℝ} (hc : 0 < c) (Z : ℝ × ℝ × ℝ × ℝ) :
    entropyFunctional eos (c • Z) = c * entropyFunctional eos Z := by
  rcases Z with ⟨ρ, V, m, E⟩
  rw [entropyFunctional_eq_totalEntropy, entropyFunctional_eq_totalEntropy]
  simp only [Prod.smul_mk, smul_eq_mul]
  have hsmul : internalEnergyDensity (c * ρ, c * m, c * E) =
      c * internalEnergyDensity (ρ, m, E) := by
    simpa [Prod.smul_mk, smul_eq_mul] using internalEnergyDensity_smul c (ρ, m, E)
  rw [hsmul]
  exact eos.totalEntropy_posHom hc ρ V (internalEnergyDensity (ρ, m, E))

private lemma convex_entropyFunctionalDomain :
    Convex ℝ {Z : ℝ × ℝ × ℝ × ℝ |
      0 < Z.1 ∧ 0 < Z.2.1 ∧ 0 < internalEnergyDensity (Z.1, Z.2.2.1, Z.2.2.2)} := by
  rintro ⟨ρ₁, V₁, m₁, E₁⟩ ⟨hρ₁, hV₁, hΛ₁⟩ ⟨ρ₂, V₂, m₂, E₂⟩ ⟨hρ₂, hV₂, hΛ₂⟩ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    at hρ₁ hV₁ hΛ₁ hρ₂ hV₂ hΛ₂ ⊢
  refine ⟨pos_convexCombo hρ₁ hρ₂ ha hb hab, pos_convexCombo hV₁ hV₂ ha hb hab, ?_⟩
  have hconc := concaveOn_internalEnergyDensity.2
    (show (ρ₁, m₁, E₁) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ from ⟨hρ₁, Set.mem_univ _⟩)
    (show (ρ₂, m₂, E₂) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ from ⟨hρ₂, Set.mem_univ _⟩)
    ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconc
  exact lt_of_lt_of_le (pos_convexCombo hΛ₁ hΛ₂ ha hb hab) hconc

/-- The conservative entropy functional
$(\rho, \rho\mathcal{T}, \rho u, \rho E) \mapsto \eta(\rho, \rho\mathcal{T}, \rho u, \rho E)$
is concave on $\{\rho > 0,\ \rho\mathcal{T} > 0,\ \Lambda(\rho, \rho u, \rho E) > 0\}$. -/
theorem concaveOn_entropyFunctional (eos : WeylEOS) :
    ConcaveOn ℝ
      {Z : ℝ × ℝ × ℝ × ℝ |
        0 < Z.1 ∧ 0 < Z.2.1 ∧ 0 < internalEnergyDensity (Z.1, Z.2.2.1, Z.2.2.2)}
      (entropyFunctional eos) := by
  refine ⟨convex_entropyFunctionalDomain, ?_⟩
  rintro ⟨ρ₁, V₁, m₁, E₁⟩ ⟨hρ₁, hV₁, hΛ₁⟩ ⟨ρ₂, V₂, m₂, E₂⟩ ⟨hρ₂, hV₂, hΛ₂⟩ a b ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, entropyFunctional_eq_totalEntropy]
  have hρ : 0 < a * ρ₁ + b * ρ₂ := pos_convexCombo hρ₁ hρ₂ ha hb hab
  have hV : 0 < a * V₁ + b * V₂ := pos_convexCombo hV₁ hV₂ ha hb hab
  have hΛ_le := concaveOn_internalEnergyDensity.2
    (show (ρ₁, m₁, E₁) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ from ⟨hρ₁, Set.mem_univ _⟩)
    (show (ρ₂, m₂, E₂) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ from ⟨hρ₂, Set.mem_univ _⟩)
    ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hΛ_le
  have hΛ_comb : 0 < a * internalEnergyDensity (ρ₁, m₁, E₁) +
      b * internalEnergyDensity (ρ₂, m₂, E₂) :=
    pos_convexCombo hΛ₁ hΛ₂ ha hb hab
  have hΛ : 0 < internalEnergyDensity (a * ρ₁ + b * ρ₂, a * m₁ + b * m₂, a * E₁ + b * E₂) :=
    lt_of_lt_of_le hΛ_comb hΛ_le
  have hmono := (eos.totalEntropy_strictMono_E hρ hV).monotoneOn hΛ_comb hΛ hΛ_le
  have hmem₁ : (ρ₁, V₁, internalEnergyDensity (ρ₁, m₁, E₁)) ∈
      Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    ⟨mem_Ioi.mpr hρ₁, mem_Ioi.mpr hV₁, mem_Ioi.mpr hΛ₁⟩
  have hmem₂ : (ρ₂, V₂, internalEnergyDensity (ρ₂, m₂, E₂)) ∈
      Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    ⟨mem_Ioi.mpr hρ₂, mem_Ioi.mpr hV₂, mem_Ioi.mpr hΛ₂⟩
  have hS := eos.totalEntropy_concaveOn.2 hmem₁ hmem₂ ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hS
  exact le_trans hS hmono

/-- Counterexample showing that the extensive entropy $S(M, V, E)$ of an ideal gas with
$\gamma = 5/3$ is not strictly concave on $(0, \infty)^3$, because it is linear along the ray
through $(1, 1, 1)$ and $(2, 2, 2)$. -/
theorem not_strictConcaveOn_totalEntropy :
    ¬ StrictConcaveOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun p ↦ (idealGasEOS (5 / 3) (by norm_num)).totalEntropy p.1 p.2.1 p.2.2) := by
  let eos := idealGasEOS (5 / 3) (by norm_num)
  refine not_strictConcaveOn_of_posHom (x₁ := ((1 : ℝ), (1 : ℝ), (1 : ℝ)))
    ⟨mem_Ioi.mpr (by norm_num), mem_Ioi.mpr (by norm_num), mem_Ioi.mpr (by norm_num)⟩
    ⟨mem_Ioi.mpr (by norm_num), mem_Ioi.mpr (by norm_num), mem_Ioi.mpr (by norm_num)⟩
    (by norm_num) ?_ ?_
  · simpa [Prod.smul_mk, smul_eq_mul] using
      eos.totalEntropy_posHom (by norm_num : (0 : ℝ) < 2) 1 1 1
  · simpa [Prod.smul_mk, smul_eq_mul] using
      eos.totalEntropy_posHom (by norm_num : (0 : ℝ) < 3 / 2) 1 1 1

/-- Counterexample showing that the conservative entropy functional
$\eta(\rho, \rho\mathcal{T}, \rho u, \rho E)$ of an ideal gas with $\gamma = 5/3$ is not strictly
concave on its admissible domain, because it is linear along the ray through $(1, 1, 0, 1)$ and
$(2, 2, 0, 2)$. -/
theorem not_strictConcaveOn_entropyFunctional :
    ¬ StrictConcaveOn ℝ
      {Z : ℝ × ℝ × ℝ × ℝ |
        0 < Z.1 ∧ 0 < Z.2.1 ∧ 0 < internalEnergyDensity (Z.1, Z.2.2.1, Z.2.2.2)}
      (entropyFunctional (idealGasEOS (5 / 3) (by norm_num))) := by
  let eos := idealGasEOS (5 / 3) (by norm_num)
  refine not_strictConcaveOn_of_posHom (x₁ := ((1 : ℝ), (1 : ℝ), (0 : ℝ), (1 : ℝ)))
    ⟨by norm_num, by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num, by norm_num⟩
    (by norm_num) ?_ ?_
  · exact entropyFunctional_posHom eos (by norm_num : (0 : ℝ) < 2) (1, 1, 0, 1)
  · exact entropyFunctional_posHom eos (by norm_num : (0 : ℝ) < 3 / 2) (1, 1, 0, 1)

end Papers.arxiv_2203_14596
