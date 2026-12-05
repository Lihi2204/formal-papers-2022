module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Mathieu Desroches, G.
   Bard Ermentrout, "Cross-scale excitability in networks of synaptically-coupled quadratic
   integrate-and-fire neurons", arXiv:2203.08634 (v1), https://arxiv.org/abs/2203.08634, DOI:
   https://doi.org/10.1371/journal.pcbi.1010569. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Cauchy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Microscopic QIF Networks, MPR Mean-Field Equations, and Slow-Fast Reductions

Formalizes the dynamical systems and critical manifold definitions from Sections 2 and 3 of
Avitabile, Desroches, and Ermentrout (`arXiv:2203.08634v1`):
- the all-to-all coupled quadratic integrate-and-fire (QIF) network ODE (`eq:newNetw`),
  instantaneous spike-reset update, Cauchy background current distribution, and exact equivalence
  with the theta-neuron network under `V_i = tan (θ_i / 2)`;
- the Montbrió–Pazó–Roxin (MPR) mean-field ODE system with first-order synaptic dynamics
  (`eq:oas`), parameterized by the quadratic firing-rate coefficient `c_r` (`π^2` in canonical MPR
  form and `π` as printed in `eq:oas`–`eq:PsiDef`);
- the autonomous fast-time and slow-time (`τ = ε * t`) extended slow-fast systems (`eq:forcing`,
  `eq:meanFieldExt`);
- the critical manifold `S_0` (`eq:PsiDef`), reduced differential-algebraic slow subsystem
  (`eq:slowsub`), differentiated reduced ODE (`eq:slowSubs`), and desingularised reduced system
  (`eq:DRS`).

## Main declarations

- `Papers.«arxiv-2203.08634».slowForcing`: slow sinusoidal external current
  `I(t) = A * sin (ε * t)`.
- `Papers.«arxiv-2203.08634».lorentzianDensity`: Cauchy background current density via
  `ProbabilityTheory.cauchyPDFReal`.
- `Papers.«arxiv-2203.08634».IsQIFNetworkSol`: microscopic `N`-neuron QIF network ODE
  (`eq:newNetw`).
- `Papers.«arxiv-2203.08634».qifSpikeReset`: instantaneous reset and global synaptic increment.
- `Papers.«arxiv-2203.08634».IsThetaNetworkSol` and
  `Papers.«arxiv-2203.08634».isQIFNetworkSol_of_theta`: equivalence with the theta-neuron ODE.
- `Papers.«arxiv-2203.08634».IsMPRMeanFieldSol`: macroscopic MPR mean-field ODE (`eq:oas`).
- `Papers.«arxiv-2203.08634».IsFastExtendedMPRSol` and
  `Papers.«arxiv-2203.08634».IsSlowExtendedMPRSol`: autonomous fast and slow-time systems
  (`eq:meanFieldExt`).
- `Papers.«arxiv-2203.08634».mprPsi` and `Papers.«arxiv-2203.08634».InMPRCriticalManifold`: critical
  manifold `S_0` (`eq:PsiDef`).
- `Papers.«arxiv-2203.08634».IsReducedSlowDAESol`, `Papers.«arxiv-2203.08634».IsReducedSlowODESol`,
  and `Papers.«arxiv-2203.08634».IsDesingularisedReducedSol`: reduced slow and desingularised
  systems (`eq:slowsub`, `eq:slowSubs`, `eq:DRS`).

## Source correspondence

- `ade_excitability.tex` lines 310–340 (`eq:newNetw`, footnote 1): QIF network, spike reset, and
  theta-neuron transform.
- `ade_excitability.tex` lines 489–508 (`eq:oas`): Cauchy background distribution and MPR mean-field
  equations.
- `ade_excitability.tex` lines 643–760 (`eq:forcing`, `eq:meanFieldExt`, `eq:PsiDef`, `eq:slowsub`,
  `eq:slowSubs`, `eq:DRS`): autonomous slow-fast extension, critical manifold, and desingularised
  reduced system.

## Formalization notes

None in this module (see `CriticalManifold.lean` and `ErrataCounterexamples.lean` for algebraic
discrepancies in `ade_excitability.tex`).
-/

namespace Papers.arxiv_2203_08634

open Real

public section

noncomputable section

/-- Slow sinusoidal external forcing current `I(t) = A * sin (ε * t)` (`ade_excitability.tex`,
line 313). -/
@[expose] def slowForcing (A ε t : ℝ) : ℝ :=
  A * Real.sin (ε * t)

/-- Unfolding lemma for `slowForcing`. -/
theorem slowForcing_def (A ε : ℝ) :
    slowForcing A ε = fun t ↦ A * Real.sin (ε * t) :=
  rfl

/-- Evaluation lemma for `slowForcing`. -/
@[simp]
theorem slowForcing_apply (A ε t : ℝ) :
    slowForcing A ε t = A * Real.sin (ε * t) :=
  rfl

/-- Derivative of the slow sinusoidal forcing `I(t) = A * sin (ε * t)`. -/
theorem hasDerivAt_slowForcing (A ε t : ℝ) :
    HasDerivAt (slowForcing A ε) (A * ε * Real.cos (ε * t)) t := by
  have h1 : HasDerivAt (fun s ↦ ε * s) ε t := by
    simpa using (hasDerivAt_id t).const_mul ε
  have h2 : HasDerivAt (fun s ↦ Real.sin (ε * s)) (Real.cos (ε * t) * ε) t :=
    (Real.hasDerivAt_sin (ε * t)).comp t h1
  simpa [slowForcing_def, mul_assoc, mul_left_comm, mul_comm] using h2.const_mul A

/-- Lorentzian (Cauchy) probability density function `g(η)` with location `ηBar` and
half-width at half-maximum `Δ`, expressed via `ProbabilityTheory.cauchyPDFReal`. -/
@[expose] def lorentzianDensity (ηBar : ℝ) (Δ : NNReal) (η : ℝ) : ℝ :=
  ProbabilityTheory.cauchyPDFReal ηBar Δ η

/-- Unfolding lemma for `lorentzianDensity`. -/
theorem lorentzianDensity_def (ηBar : ℝ) (Δ : NNReal) :
    lorentzianDensity ηBar Δ = ProbabilityTheory.cauchyPDFReal ηBar Δ :=
  rfl

/-- Evaluation lemma for `lorentzianDensity`. -/
@[simp]
theorem lorentzianDensity_apply (ηBar : ℝ) (Δ : NNReal) (η : ℝ) :
    lorentzianDensity ηBar Δ η = ProbabilityTheory.cauchyPDFReal ηBar Δ η :=
  rfl

/-- Closed-form rational formula `g(η) = Δ / (π * (η - ηBar)^2 + π * Δ^2)` from
`ade_excitability.tex`, line 492, for positive scale `Δ > 0`. -/
theorem lorentzianDensity_eq (ηBar : ℝ) (Δ : NNReal) (hΔ : 0 < (Δ : ℝ)) (η : ℝ) :
    lorentzianDensity ηBar Δ η =
      (Δ : ℝ) / (Real.pi * (η - ηBar) ^ 2 + Real.pi * (Δ : ℝ) ^ 2) := by
  rw [lorentzianDensity_apply, ProbabilityTheory.cauchyPDFReal_def]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden1 : (η - ηBar) ^ 2 + (Δ : ℝ) ^ 2 ≠ 0 := by positivity
  have hden2 : Real.pi * (η - ηBar) ^ 2 + Real.pi * (Δ : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp [hpi_ne, hden1, hden2]

/-- Solution predicate on a time set `S` for the all-to-all coupled network of `N` QIF neurons
(`eq:newNetw`, `ade_excitability.tex`, lines 316–320) between spike-reset times. -/
def IsQIFNetworkSol {N : ℕ} (J τ_s A ε : ℝ) (η : Fin N → ℝ)
    (V s : Fin N → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ i : Fin N,
    HasDerivAt (V i)
      ((V i t) ^ 2 + η i + slowForcing A ε t + (J / (N : ℝ)) * ∑ j : Fin N, s j t) t ∧
    HasDerivAt (s i) (-(s i t) / τ_s) t

/-- Unfolding lemma for `IsQIFNetworkSol`. -/
theorem isQIFNetworkSol_iff {N : ℕ} (J τ_s A ε : ℝ) (η : Fin N → ℝ)
    (V s : Fin N → ℝ → ℝ) (S : Set ℝ) :
    IsQIFNetworkSol J τ_s A ε η V s S ↔
      ∀ t ∈ S, ∀ i : Fin N,
        HasDerivAt (V i)
          ((V i t) ^ 2 + η i + slowForcing A ε t + (J / (N : ℝ)) * ∑ j : Fin N, s j t) t ∧
        HasDerivAt (s i) (-(s i t) / τ_s) t :=
  Iff.rfl

/-- Instantaneous spike-reset transition (`ade_excitability.tex`, lines 334–338) when neuron `i₀`
reaches firing threshold: `V i₀` is reset to `V_r`, all other voltages remain unchanged, and every
synaptic variable `s j` is incremented by `1 / N`. -/
@[expose] def qifSpikeReset {N : ℕ} [DecidableEq (Fin N)] (V_r : ℝ) (i₀ : Fin N)
    (V s : Fin N → ℝ) : (Fin N → ℝ) × (Fin N → ℝ) :=
  (fun i ↦ if i = i₀ then V_r else V i, fun j ↦ s j + 1 / (N : ℝ))

/-- Unfolding lemma for `qifSpikeReset`. -/
theorem qifSpikeReset_def {N : ℕ} [DecidableEq (Fin N)] (V_r : ℝ) (i₀ : Fin N)
    (V s : Fin N → ℝ) :
    qifSpikeReset V_r i₀ V s =
      (fun i ↦ if i = i₀ then V_r else V i, fun j ↦ s j + 1 / (N : ℝ)) :=
  rfl

/-- Evaluation of the post-reset voltage vector in `qifSpikeReset`. -/
@[simp]
theorem qifSpikeReset_fst {N : ℕ} [DecidableEq (Fin N)] (V_r : ℝ) (i₀ : Fin N)
    (V s : Fin N → ℝ) (i : Fin N) :
    (qifSpikeReset V_r i₀ V s).1 i = if i = i₀ then V_r else V i :=
  rfl

/-- Evaluation of the post-reset synaptic vector in `qifSpikeReset`. -/
@[simp]
theorem qifSpikeReset_snd {N : ℕ} [DecidableEq (Fin N)] (V_r : ℝ) (i₀ : Fin N)
    (V s : Fin N → ℝ) (j : Fin N) :
    (qifSpikeReset V_r i₀ V s).2 j = s j + 1 / (N : ℝ) :=
  rfl

/-- A single firing event increments the total synaptic sum `∑ j, s j` by `1` for `N ≥ 1`. -/
theorem sum_qifSpikeReset_snd {N : ℕ} [DecidableEq (Fin N)] (hN : 0 < N) (V_r : ℝ)
    (i₀ : Fin N) (V s : Fin N → ℝ) :
    ∑ j : Fin N, (qifSpikeReset V_r i₀ V s).2 j = (∑ j : Fin N, s j) + 1 := by
  simp only [qifSpikeReset_snd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN_ne]

/-- Solution predicate on a time set `S` for the equivalent theta-neuron network
(`ade_excitability.tex`, footnote 1, lines 326–327). -/
def IsThetaNetworkSol {N : ℕ} (J τ_s A ε : ℝ) (η : Fin N → ℝ)
    (θ s : Fin N → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ i : Fin N,
    HasDerivAt (θ i)
      (1 - Real.cos (θ i t) + (1 + Real.cos (θ i t)) *
        (slowForcing A ε t + η i + (J / (N : ℝ)) * ∑ j : Fin N, s j t)) t ∧
    HasDerivAt (s i) (-(s i t) / τ_s) t

/-- Unfolding lemma for `IsThetaNetworkSol`. -/
theorem isThetaNetworkSol_iff {N : ℕ} (J τ_s A ε : ℝ) (η : Fin N → ℝ)
    (θ s : Fin N → ℝ → ℝ) (S : Set ℝ) :
    IsThetaNetworkSol J τ_s A ε η θ s S ↔
      ∀ t ∈ S, ∀ i : Fin N,
        HasDerivAt (θ i)
          (1 - Real.cos (θ i t) + (1 + Real.cos (θ i t)) *
            (slowForcing A ε t + η i + (J / (N : ℝ)) * ∑ j : Fin N, s j t)) t ∧
        HasDerivAt (s i) (-(s i t) / τ_s) t :=
  Iff.rfl

/-- Exact ODE equivalence (`ade_excitability.tex`, footnote 1): if `(θ, s)` solves the
theta-neuron network ODE on `S` and `cos (θ i t / 2) ≠ 0` on `S`, then `V i t = tan (θ i t / 2)`
solves the QIF network ODE (`eq:newNetw`) on `S`. -/
theorem isQIFNetworkSol_of_theta {N : ℕ} {J τ_s A ε : ℝ} {η : Fin N → ℝ}
    {θ s : Fin N → ℝ → ℝ} {S : Set ℝ}
    (hθ : IsThetaNetworkSol J τ_s A ε η θ s S)
    (hcos : ∀ t ∈ S, ∀ i : Fin N, Real.cos (θ i t / 2) ≠ 0) :
    IsQIFNetworkSol J τ_s A ε η (fun i t ↦ Real.tan (θ i t / 2)) s S := by
  intro t ht i
  obtain ⟨hdθ, hds⟩ := hθ t ht i
  refine ⟨?_, hds⟩
  have hhalf : HasDerivAt (fun u ↦ θ i u / 2)
      ((1 - Real.cos (θ i t) + (1 + Real.cos (θ i t)) *
        (slowForcing A ε t + η i + (J / (N : ℝ)) * ∑ j : Fin N, s j t)) / 2) t := by
    simpa [div_eq_mul_inv] using hdθ.div_const 2
  have htan : HasDerivAt (fun u ↦ Real.tan (θ i u / 2))
      ((1 / Real.cos (θ i t / 2) ^ 2) *
        ((1 - Real.cos (θ i t) + (1 + Real.cos (θ i t)) *
          (slowForcing A ε t + η i + (J / (N : ℝ)) * ∑ j : Fin N, s j t)) / 2)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_tan (hcos t ht i)).comp t hhalf
  convert htan using 1
  dsimp only
  set α := θ i t / 2
  set U := slowForcing A ε t + η i + (J / (N : ℝ)) * ∑ j : Fin N, s j t
  have h2α : θ i t = 2 * α := by ring
  rw [h2α, Real.cos_two_mul', Real.tan_eq_sin_div_cos]
  have hc : Real.cos α ≠ 0 := hcos t ht i
  have hsin_cos : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  field_simp [hc]
  dsimp only [U]
  linear_combination (1 + (slowForcing A ε t + η i +
    (J / (N : ℝ)) * ∑ j : Fin N, s j t)) * hsin_cos

/-- Macroscopic MPR mean-field ODE system (`eq:oas`, `ade_excitability.tex`, lines 498–505),
parameterized by the quadratic firing-rate coefficient `c_r` (`π^2` in standard MPR form and `π` as
written in `eq:oas`–`eq:PsiDef`). -/
def IsMPRMeanFieldSol (c_r Δ J τ_s ηBar A ε : ℝ) (r v s : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S,
    HasDerivAt r (Δ / Real.pi + 2 * r t * v t) t ∧
    HasDerivAt v (v t ^ 2 - c_r * r t ^ 2 + J * s t + ηBar + slowForcing A ε t) t ∧
    HasDerivAt s ((-s t + r t) / τ_s) t

/-- Unfolding lemma for `IsMPRMeanFieldSol`. -/
theorem isMPRMeanFieldSol_iff (c_r Δ J τ_s ηBar A ε : ℝ) (r v s : ℝ → ℝ) (S : Set ℝ) :
    IsMPRMeanFieldSol c_r Δ J τ_s ηBar A ε r v s S ↔
      ∀ t ∈ S,
        HasDerivAt r (Δ / Real.pi + 2 * r t * v t) t ∧
        HasDerivAt v (v t ^ 2 - c_r * r t ^ 2 + J * s t + ηBar + slowForcing A ε t) t ∧
        HasDerivAt s ((-s t + r t) / τ_s) t :=
  Iff.rfl

/-- Autonomous 5D extended fast-time system (`eq:oas` coupled with `eq:forcing`,
`ade_excitability.tex`, lines 645–650). -/
def IsFastExtendedMPRSol (c_r Δ J τ_s ηBar ε : ℝ)
    (r v s K Q : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S,
    HasDerivAt r (Δ / Real.pi + 2 * r t * v t) t ∧
    HasDerivAt v (v t ^ 2 - c_r * r t ^ 2 + J * s t + K t) t ∧
    HasDerivAt s ((-s t + r t) / τ_s) t ∧
    HasDerivAt K (ε * Q t) t ∧
    HasDerivAt Q (-ε * (K t - ηBar)) t

/-- Unfolding lemma for `IsFastExtendedMPRSol`. -/
theorem isFastExtendedMPRSol_iff (c_r Δ J τ_s ηBar ε : ℝ)
    (r v s K Q : ℝ → ℝ) (S : Set ℝ) :
    IsFastExtendedMPRSol c_r Δ J τ_s ηBar ε r v s K Q S ↔
      ∀ t ∈ S,
        HasDerivAt r (Δ / Real.pi + 2 * r t * v t) t ∧
        HasDerivAt v (v t ^ 2 - c_r * r t ^ 2 + J * s t + K t) t ∧
        HasDerivAt s ((-s t + r t) / τ_s) t ∧
        HasDerivAt K (ε * Q t) t ∧
        HasDerivAt Q (-ε * (K t - ηBar)) t :=
  Iff.rfl

/-- Exact equivalence between the non-autonomous MPR system with `I(t) = A * sin (ε * t)` and the
autonomous 5D fast-time system along `K(t) = ηBar + A * sin (ε * t)`, `Q(t) = A * cos (ε * t)`. -/
theorem isFastExtendedMPRSol_of_nonautonomous {c_r Δ J τ_s ηBar A ε : ℝ}
    {r v s : ℝ → ℝ} {S : Set ℝ}
    (h : IsMPRMeanFieldSol c_r Δ J τ_s ηBar A ε r v s S) :
    IsFastExtendedMPRSol c_r Δ J τ_s ηBar ε
      r v s (fun t ↦ ηBar + slowForcing A ε t) (fun t ↦ A * Real.cos (ε * t)) S := by
  intro t ht
  obtain ⟨hdr, hdv, hds⟩ := h t ht
  refine ⟨hdr, ?_, hds, ?_, ?_⟩
  · simpa [add_assoc, add_left_comm, add_comm] using hdv
  · have hK : HasDerivAt (fun u ↦ ηBar + slowForcing A ε u) (A * ε * Real.cos (ε * t)) t :=
      (hasDerivAt_slowForcing A ε t).const_add ηBar
    convert hK using 1
    ring
  · have h1 : HasDerivAt (fun u ↦ ε * u) ε t := by
      simpa using (hasDerivAt_id t).const_mul ε
    have h2 : HasDerivAt (fun u ↦ Real.cos (ε * u)) (-Real.sin (ε * t) * ε) t :=
      (Real.hasDerivAt_cos (ε * t)).comp t h1
    have hQ : HasDerivAt (fun u ↦ A * Real.cos (ε * u)) (A * (-Real.sin (ε * t) * ε)) t :=
      h2.const_mul A
    convert hQ using 1
    simp only [slowForcing_apply]
    ring

/-- Slow-time rescaled 5D extended system (`eq:meanFieldExt`, `ade_excitability.tex`,
lines 659–667) in slow time `τ = ε * t`. -/
def IsSlowExtendedMPRSol (c_r Δ J τ_s ηBar ε : ℝ)
    (r v s K Q : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ τ ∈ S,
    HasDerivAt r ((Δ / Real.pi + 2 * r τ * v τ) / ε) τ ∧
    HasDerivAt v ((v τ ^ 2 - c_r * r τ ^ 2 + J * s τ + K τ) / ε) τ ∧
    HasDerivAt s (((-s τ + r τ) / τ_s) / ε) τ ∧
    HasDerivAt K (Q τ) τ ∧
    HasDerivAt Q (-(K τ - ηBar)) τ

/-- Unfolding lemma for `IsSlowExtendedMPRSol`. -/
theorem isSlowExtendedMPRSol_iff (c_r Δ J τ_s ηBar ε : ℝ)
    (r v s K Q : ℝ → ℝ) (S : Set ℝ) :
    IsSlowExtendedMPRSol c_r Δ J τ_s ηBar ε r v s K Q S ↔
      ∀ τ ∈ S,
        HasDerivAt r ((Δ / Real.pi + 2 * r τ * v τ) / ε) τ ∧
        HasDerivAt v ((v τ ^ 2 - c_r * r τ ^ 2 + J * s τ + K τ) / ε) τ ∧
        HasDerivAt s (((-s τ + r τ) / τ_s) / ε) τ ∧
        HasDerivAt K (Q τ) τ ∧
        HasDerivAt Q (-(K τ - ηBar)) τ :=
  Iff.rfl

/-- Slow-time rescaling (`τ = ε * t`, i.e., `t = τ / ε` for `ε ≠ 0`) transforms any global
fast-time solution into a solution of `eq:meanFieldExt`. -/
theorem isSlowExtendedMPRSol_of_fast {c_r Δ J τ_s ηBar ε : ℝ} (hε : ε ≠ 0)
    {r v s K Q : ℝ → ℝ}
    (h : IsFastExtendedMPRSol c_r Δ J τ_s ηBar ε r v s K Q Set.univ) :
    IsSlowExtendedMPRSol c_r Δ J τ_s ηBar ε
      (fun τ ↦ r (τ / ε)) (fun τ ↦ v (τ / ε)) (fun τ ↦ s (τ / ε))
      (fun τ ↦ K (τ / ε)) (fun τ ↦ Q (τ / ε)) Set.univ := by
  intro τ _
  obtain ⟨hdr, hdv, hds, hdK, hdQ⟩ := h (τ / ε) trivial
  have hlin : HasDerivAt (fun u ↦ u / ε) (1 / ε) τ := by
    simpa using (hasDerivAt_id τ).div_const ε
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hdr.comp τ hlin
  · simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hdv.comp τ hlin
  · simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hds.comp τ hlin
  · have hK : HasDerivAt (fun u ↦ K (u / ε)) ((ε * Q (τ / ε)) * (1 / ε)) τ :=
      hdK.comp τ hlin
    have hK_eq : (ε * Q (τ / ε)) * (1 / ε) = Q (τ / ε) := by field_simp [hε]
    rwa [hK_eq] at hK
  · have hQ : HasDerivAt (fun u ↦ Q (u / ε)) ((-ε * (K (τ / ε) - ηBar)) * (1 / ε)) τ :=
      hdQ.comp τ hlin
    have hQ_eq : (-ε * (K (τ / ε) - ηBar)) * (1 / ε) = -(K (τ / ε) - ηBar) := by
      field_simp [hε]
    rwa [hQ_eq] at hQ

/-- Critical manifold function `ψ(v) = v^2 - c_r * Δ^2 / (4 * π^2 * v^2) - J * Δ / (2 * π * v)`
(`eq:PsiDef`, `ade_excitability.tex`, line 685). -/
@[expose] def mprPsi (c_r Δ J v : ℝ) : ℝ :=
  v ^ 2 - c_r * Δ ^ 2 / (4 * Real.pi ^ 2 * v ^ 2) - J * Δ / (2 * Real.pi * v)

/-- Unfolding lemma for `mprPsi`. -/
theorem mprPsi_def (c_r Δ J : ℝ) :
    mprPsi c_r Δ J =
      fun v ↦ v ^ 2 - c_r * Δ ^ 2 / (4 * Real.pi ^ 2 * v ^ 2) - J * Δ / (2 * Real.pi * v) :=
  rfl

/-- Evaluation lemma for `mprPsi`. -/
@[simp]
theorem mprPsi_apply (c_r Δ J v : ℝ) :
    mprPsi c_r Δ J v =
      v ^ 2 - c_r * Δ ^ 2 / (4 * Real.pi ^ 2 * v ^ 2) - J * Δ / (2 * Real.pi * v) :=
  rfl

/-- Algebraic equivalence defining the critical manifold `S_0` (`ade_excitability.tex`,
lines 674–682) when setting `ε = 0` in `eq:meanFieldExt` for `v ≠ 0` and `τ_s ≠ 0`. -/
theorem mpr_critical_algebraic_iff {c_r Δ J τ_s r v s K : ℝ}
    (hτ : τ_s ≠ 0) (hv : v ≠ 0) :
    (Δ / Real.pi + 2 * r * v = 0 ∧
      v ^ 2 - c_r * r ^ 2 + J * s + K = 0 ∧
      (-s + r) / τ_s = 0) ↔
    (s = r ∧ r = -Δ / (2 * Real.pi * v) ∧ K + mprPsi c_r Δ J v = 0) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · rintro ⟨hr_eq, hv_eq, hs_eq⟩
    have hsr : s = r := by
      have hnum : -s + r = 0 := (div_eq_zero_iff.mp hs_eq).resolve_right hτ
      linarith
    have hr : r = -Δ / (2 * Real.pi * v) := by
      have h1 : 2 * r * v = -Δ / Real.pi := by
        calc
          2 * r * v = (Δ / Real.pi + 2 * r * v) - Δ / Real.pi := by ring
          _ = 0 - Δ / Real.pi := by rw [hr_eq]
          _ = -Δ / Real.pi := by ring
      calc
        r = (2 * r * v) / (2 * v) := by field_simp [hv]
        _ = (-Δ / Real.pi) / (2 * v) := by rw [h1]
        _ = -Δ / (2 * Real.pi * v) := by field_simp [hpi, hv]
    refine ⟨hsr, hr, ?_⟩
    rw [mprPsi_apply, ← hv_eq, hsr, hr]
    field_simp [hpi, hv]
    ring
  · rintro ⟨hsr, hr, hK⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hr]
      field_simp [hpi, hv]
      ring
    · rw [mprPsi_apply] at hK
      have hK' : K = -(v ^ 2 - c_r * Δ ^ 2 / (4 * Real.pi ^ 2 * v ^ 2) -
          J * Δ / (2 * Real.pi * v)) := by linarith
      rw [hsr, hr, hK']
      field_simp [hpi, hv]
      ring
    · rw [hsr]
      simp

/-- Membership of `(r, v, s, K, Q)` in the critical manifold `S_0` (`ade_excitability.tex`,
line 681). -/
def InMPRCriticalManifold (c_r Δ J r v s K : ℝ) : Prop :=
  v ≠ 0 ∧ s = r ∧ r = -Δ / (2 * Real.pi * v) ∧ K + mprPsi c_r Δ J v = 0

/-- Unfolding lemma for `InMPRCriticalManifold`. -/
theorem inMPRCriticalManifold_iff (c_r Δ J r v s K : ℝ) :
    InMPRCriticalManifold c_r Δ J r v s K ↔
      v ≠ 0 ∧ s = r ∧ r = -Δ / (2 * Real.pi * v) ∧ K + mprPsi c_r Δ J v = 0 :=
  Iff.rfl

/-- Reduced differential-algebraic slow subsystem on `S_0` (`eq:slowsub`, `ade_excitability.tex`,
lines 699–705). -/
def IsReducedSlowDAESol (c_r Δ J ηBar : ℝ) (v K Q : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ τ ∈ S,
    v τ ≠ 0 ∧
    K τ + mprPsi c_r Δ J (v τ) = 0 ∧
    HasDerivAt K (Q τ) τ ∧
    HasDerivAt Q (-(K τ - ηBar)) τ

/-- Unfolding lemma for `IsReducedSlowDAESol`. -/
theorem isReducedSlowDAESol_iff (c_r Δ J ηBar : ℝ) (v K Q : ℝ → ℝ) (S : Set ℝ) :
    IsReducedSlowDAESol c_r Δ J ηBar v K Q S ↔
      ∀ τ ∈ S,
        v τ ≠ 0 ∧
        K τ + mprPsi c_r Δ J (v τ) = 0 ∧
        HasDerivAt K (Q τ) τ ∧
        HasDerivAt Q (-(K τ - ηBar)) τ :=
  Iff.rfl

/-- Differentiated singular reduced ODE system (`eq:slowSubs`, `ade_excitability.tex`,
lines 710–715): `v ≠ 0`, `-ψ'(v) * v' = Q`, `Q' = ηBar + ψ(v)`. -/
def IsReducedSlowODESol (c_r Δ J ηBar : ℝ) (v Q : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ τ ∈ S,
    v τ ≠ 0 ∧
    ∃ v' : ℝ, HasDerivAt v v' τ ∧
      -(deriv (mprPsi c_r Δ J) (v τ)) * v' = Q τ ∧
      HasDerivAt Q (ηBar + mprPsi c_r Δ J (v τ)) τ

/-- Unfolding lemma for `IsReducedSlowODESol`. -/
theorem isReducedSlowODESol_iff (c_r Δ J ηBar : ℝ) (v Q : ℝ → ℝ) (S : Set ℝ) :
    IsReducedSlowODESol c_r Δ J ηBar v Q S ↔
      ∀ τ ∈ S,
        v τ ≠ 0 ∧
        ∃ v' : ℝ, HasDerivAt v v' τ ∧
          -(deriv (mprPsi c_r Δ J) (v τ)) * v' = Q τ ∧
          HasDerivAt Q (ηBar + mprPsi c_r Δ J (v τ)) τ :=
  Iff.rfl

/-- Desingularised reduced system (`eq:DRS`, `ade_excitability.tex`, lines 754–759):
`v ≠ 0`, `v' = Q`, `Q' = -ψ'(v) * (ηBar + ψ(v))`. -/
def IsDesingularisedReducedSol (c_r Δ J ηBar : ℝ) (v Q : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ σ ∈ S,
    v σ ≠ 0 ∧
    HasDerivAt v (Q σ) σ ∧
    HasDerivAt Q (-(deriv (mprPsi c_r Δ J) (v σ)) * (ηBar + mprPsi c_r Δ J (v σ))) σ

/-- Unfolding lemma for `IsDesingularisedReducedSol`. -/
theorem isDesingularisedReducedSol_iff (c_r Δ J ηBar : ℝ) (v Q : ℝ → ℝ) (S : Set ℝ) :
    IsDesingularisedReducedSol c_r Δ J ηBar v Q S ↔
      ∀ σ ∈ S,
        v σ ≠ 0 ∧
        HasDerivAt v (Q σ) σ ∧
        HasDerivAt Q (-(deriv (mprPsi c_r Δ J) (v σ)) * (ηBar + mprPsi c_r Δ J (v σ))) σ :=
  Iff.rfl

end

end

end Papers.arxiv_2203_08634
