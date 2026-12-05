module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jader E. Brasil, Elismar R. Oliveira,
   Rafael Rigão Souza, "Thermodynamic formalism for general iterated function systems with
   measures", arXiv:2211.04919, https://arxiv.org/abs/2211.04919. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Title: "Thermodynamic formalism for general iterated function systems with measures",
arXiv:2211.04919 (arXiv:2211.04919v1), https://arxiv.org/abs/2211.04919.
Copyright © 2022 Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties; see Section 5 (Disclaimer of Warranties and Limitation of
Liability) of CC BY 4.0. This Lean 4 module is an AI-generated formalization adapted from
the source preprint. No endorsement by the original authors is implied.
-/

public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# Iterated Function Systems with Measures (`IFSm`)

Foundational definitions and basic properties from Section 2 of Jader E. Brasil,
Elismar R. Oliveira, and Rafael Rigão Souza, *Thermodynamic formalism for general iterated function
systems with measures* (`arXiv:2211.04919v1`, https://arxiv.org/abs/2211.04919):

1. **Continuous iterated function systems and finite/infinite orbits**:
   joint continuity (`IsContinuousIFS`), finite-horizon forward orbits (`ifsOrbit`) satisfying
   $x_0 = x$ and $x_{j+1} = \tau_{\theta_j}(x_j)$, and infinite-horizon step orbits
   (`ifsStepOrbit`).
2. **Iterated function systems with measures (`IFSm`) and transition kernels**:
   supremum and infimum total masses (`supMass`, `infMass`), axioms $(\tau 1)$ and $(q1)$–$(q4)$
   (`IsMeasuredIFS`), weak$^*$-continuity characterizations via `MeasureTheory.FiniteMeasure` and
   $C(\Theta, \mathbb{R})$, transition kernel packaging (`IsMeasuredIFS.kernel`), and normalized
   probability-measure systems (`IsNormalizedMeasuredIFS`).
3. **Measurability of fiberwise set integrals**:
   Borel measurability of $x \mapsto \int_{\Theta_0} f(\tau_\theta(x)) \, dq_x(\theta)$ for
   measurable nonnegative $f$ (`IsMeasuredIFS.measurable_setIntegral_comp`).

## Main declarations

- `IsContinuousIFS`, `ifsOrbit`, `ifsStepOrbit`
- `supMass`, `infMass`, `IsMeasuredIFS`, `IsMeasuredIFS.kernel`, `IsNormalizedMeasuredIFS`,
  `isNormalizedMeasuredIFS_of_continuous_integral`, `isNormalizedMeasuredIFS_const`
- `IsMeasuredIFS.measurable_setIntegral_comp`, `IsMeasuredIFS.measurable_integral_comp`

## Source correspondence

- `arXiv:2211.04919v1`, Section 2:
  - Standing IFSm conditions `(q1)`–`(q4)`,
    `(τ1)`, and normalized IFSm:
    `supMass`, `infMass`, `IsContinuousIFS`, `IsMeasuredIFS`,
    `forall_continuous_integral_bcf_iff_continuous_finiteMeasure`,
    `forall_continuous_integral_bcf_iff_continuousMap`,
    `continuous_finiteMeasure_iff_forall_continuousMap`,
    `isMeasuredIFS_iff_continuous_finiteMeasure`, `isMeasuredIFS_iff_continuousMap`,
    `IsNormalizedMeasuredIFS`, `isNormalizedMeasuredIFS_of_continuous_integral`,
    `isNormalizedMeasuredIFS_const`.
  - Proposition 2.4: `IsMeasuredIFS.measurable_setIntegral_comp`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2211_04919

/-! ### 1. Continuous Iterated Function Systems and Orbits -/

section ContinuousIFS

/-- Joint continuity condition $(\tau 1)$ for an IFS $\tau : \Theta \to X \to X$:
the uncurried action $(\theta, x) \mapsto \tau_\theta(x)$ is continuous on $\Theta \times X$. -/
def IsContinuousIFS {Θ X : Type*} [TopologicalSpace Θ] [TopologicalSpace X]
    (τ : Θ → X → X) : Prop :=
  Continuous (Function.uncurry τ)

theorem isContinuousIFS_def {Θ X : Type*} [TopologicalSpace Θ] [TopologicalSpace X]
    (τ : Θ → X → X) :
    IsContinuousIFS τ = Continuous (Function.uncurry τ) := by
  rfl

@[simp, grind =]
theorem isContinuousIFS_iff {Θ X : Type*} [TopologicalSpace Θ] [TopologicalSpace X]
    {τ : Θ → X → X} :
    IsContinuousIFS τ ↔ Continuous (Function.uncurry τ) := by
  rfl

/-- Uncurried continuity $(\theta, x) \mapsto \tau_\theta(x)$ of a continuous IFS. -/
theorem IsContinuousIFS.continuous_uncurry {Θ X : Type*} [TopologicalSpace Θ] [TopologicalSpace X]
    {τ : Θ → X → X} (hτ : IsContinuousIFS τ) :
    Continuous (Function.uncurry τ) := hτ

/-- Each branch $x \mapsto \tau_\theta(x)$ of a continuous IFS is continuous. -/
theorem IsContinuousIFS.continuous_apply {Θ X : Type*} [TopologicalSpace Θ] [TopologicalSpace X]
    {τ : Θ → X → X} (hτ : IsContinuousIFS τ) (θ : Θ) :
    Continuous (τ θ) :=
  hτ.comp (continuous_const.prodMk continuous_id)

/-- For each state $x \in X$, the evaluation map $\theta \mapsto \tau_\theta(x)$ of a continuous
IFS is continuous. -/
theorem IsContinuousIFS.continuous_eval {Θ X : Type*} [TopologicalSpace Θ] [TopologicalSpace X]
    {τ : Θ → X → X} (hτ : IsContinuousIFS τ) (x : X) :
    Continuous (fun θ ↦ τ θ x) :=
  hτ.comp (continuous_id.prodMk continuous_const)

/-- Uncurried Borel measurability of $(\theta, x) \mapsto \tau_\theta(x)$ when $\Theta \times X$
has measurable open sets and $X$ carries its Borel $\sigma$-algebra. -/
theorem IsContinuousIFS.measurable_uncurry {Θ X : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace (Θ × X)] [BorelSpace X]
    {τ : Θ → X → X} (hτ : IsContinuousIFS τ) :
    Measurable (Function.uncurry τ) :=
  hτ.measurable

/-- Swapped uncurried Borel measurability of $(x, \theta) \mapsto \tau_\theta(x)$ when
$\Theta \times X$ has measurable open sets and $X$ carries its Borel $\sigma$-algebra. -/
theorem IsContinuousIFS.measurable_uncurry_swap {Θ X : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace (Θ × X)] [BorelSpace X]
    {τ : Θ → X → X} (hτ : IsContinuousIFS τ) :
    Measurable (fun p : X × Θ ↦ τ p.2 p.1) :=
  hτ.measurable_uncurry.comp measurable_swap

/-- Borel measurability of each branch $x \mapsto \tau_\theta(x)$ of a continuous IFS. -/
theorem IsContinuousIFS.measurable_apply {Θ X : Type*}
    [TopologicalSpace Θ] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {τ : Θ → X → X} (hτ : IsContinuousIFS τ) (θ : Θ) :
    Measurable (τ θ) :=
  (hτ.continuous_apply θ).measurable

/-- Borel measurability of $\theta \mapsto \tau_\theta(x)$ for a continuous IFS. -/
theorem IsContinuousIFS.measurable_eval {Θ X : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {τ : Θ → X → X} (hτ : IsContinuousIFS τ) (x : X) :
    Measurable (fun θ ↦ τ θ x) :=
  (hτ.continuous_eval x).measurable

/-- Finite-horizon forward IFS orbit $x_N$ starting at $x_0 = x$ driven by a finite word
$\omega = (\theta_0, \dots, \theta_{N-1}) \in \Theta^N$, satisfying
$x_{j+1} = \tau_{\theta_j}(x_j)$, so that $x_N = \tau_{\theta_{N-1}}(\cdots \tau_{\theta_0}(x))$. -/
def ifsOrbit {Θ X : Type*} (τ : Θ → X → X) (x : X) : ∀ {N : ℕ}, (Fin N → Θ) → X
  | 0, _ => x
  | _ + 1, ω => ifsOrbit τ (τ (ω 0) x) (Fin.tail ω)

@[simp, grind =]
theorem ifsOrbit_zero {Θ X : Type*} (τ : Θ → X → X) (x : X) (ω : Fin 0 → Θ) :
    ifsOrbit τ x ω = x := by
  rfl

@[simp, grind =]
theorem ifsOrbit_succ {Θ X : Type*} {N : ℕ} (τ : Θ → X → X) (x : X) (ω : Fin (N + 1) → Θ) :
    ifsOrbit τ x ω = ifsOrbit τ (τ (ω 0) x) (Fin.tail ω) := by
  rfl

/-- Prepending a first symbol $\theta_0$ advances the initial point to $\tau_{\theta_0}(x)$. -/
theorem ifsOrbit_cons {Θ X : Type*} {N : ℕ} (τ : Θ → X → X) (x : X) (θ₀ : Θ) (ω : Fin N → Θ) :
    ifsOrbit τ x (Fin.cons θ₀ ω) = ifsOrbit τ (τ θ₀ x) ω := by
  simp

/-- Single-step IFS orbit evaluation: $x_1 = \tau_{\omega_0}(x)$. -/
theorem ifsOrbit_one {Θ X : Type*} (τ : Θ → X → X) (x : X) (ω : Fin 1 → Θ) :
    ifsOrbit τ x ω = τ (ω 0) x := by
  simp

/-- Two-step IFS orbit evaluation: $x_2 = \tau_{\omega_1}(\tau_{\omega_0}(x))$. -/
theorem ifsOrbit_two {Θ X : Type*} (τ : Θ → X → X) (x : X) (ω : Fin 2 → Θ) :
    ifsOrbit τ x ω = τ (ω 1) (τ (ω 0) x) := by
  simp [Fin.tail]

/-- Appending a terminal symbol $\theta$ applies $\tau_\theta$ to the $N$-step orbit endpoint. -/
theorem ifsOrbit_snoc {Θ X : Type*} {N : ℕ} (τ : Θ → X → X) (x : X) (ω : Fin N → Θ) (θ : Θ) :
    ifsOrbit τ x (Fin.snoc ω θ) = τ θ (ifsOrbit τ x ω) := by
  induction N generalizing x with
  | zero => simp [Fin.snoc]
  | succ N ih =>
    have h0 : Fin.snoc (α := fun _ ↦ Θ) ω θ 0 = ω 0 := by simp [Fin.snoc]
    have htail : Fin.tail (Fin.snoc (α := fun _ ↦ Θ) ω θ) =
        Fin.snoc (α := fun _ ↦ Θ) (Fin.tail ω) θ := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.tail, Fin.succ_last]
      · intro j
        simp only [Fin.tail, Fin.snoc_castSucc]
        rw [Fin.succ_castSucc, Fin.snoc_castSucc]
    rw [ifsOrbit_succ, h0, htail, ih, ifsOrbit_succ]

/-- Joint continuity of $(x, \omega) \mapsto \mathrm{ifsOrbit}\,\tau\,x\,\omega$ on
$X \times \Theta^N$ for a continuous IFS. -/
theorem IsContinuousIFS.continuous_ifsOrbit {Θ X : Type*}
    [TopologicalSpace Θ] [TopologicalSpace X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (N : ℕ) :
    Continuous (fun p : X × (Fin N → Θ) ↦ ifsOrbit τ p.1 p.2) := by
  induction N with
  | zero => exact continuous_fst
  | succ N ih =>
    have hstep : Continuous (fun p : X × (Fin (N + 1) → Θ) ↦
        (Function.uncurry τ (p.2 0, p.1), Fin.tail p.2)) :=
      (hτ.comp (((_root_.continuous_apply 0).comp continuous_snd).prodMk continuous_fst)).prodMk
        (continuous_pi fun i ↦ (_root_.continuous_apply i.succ).comp continuous_snd)
    exact ih.comp hstep

/-- Infinite-horizon forward step orbit $j \mapsto x_j$ starting at $x_0$ along an infinite
sequence $\omega : \mathbb{N} \to \Theta$, defined by $x_0 = x_0$ and
$x_{j+1} = \tau_{\omega_j}(x_j)$. -/
def ifsStepOrbit {Θ X : Type*} (τ : Θ → X → X) (x₀ : X) (ω : ℕ → Θ) : ℕ → X
  | 0 => x₀
  | j + 1 => τ (ω j) (ifsStepOrbit τ x₀ ω j)

@[simp, grind =]
theorem ifsStepOrbit_zero {Θ X : Type*} (τ : Θ → X → X) (x₀ : X) (ω : ℕ → Θ) :
    ifsStepOrbit τ x₀ ω 0 = x₀ := by
  rfl

@[simp, grind =]
theorem ifsStepOrbit_succ {Θ X : Type*} (τ : Θ → X → X) (x₀ : X) (ω : ℕ → Θ) (j : ℕ) :
    ifsStepOrbit τ x₀ ω (j + 1) = τ (ω j) (ifsStepOrbit τ x₀ ω j) := by
  rfl

/-- Shifting the driving sequence by one step advances the initial point of `ifsStepOrbit` to
$\tau_{\omega_0}(x_0)$. -/
theorem ifsStepOrbit_succ_eq_shift {Θ X : Type*} (τ : Θ → X → X) (x₀ : X) (ω : ℕ → Θ) (j : ℕ) :
    ifsStepOrbit τ x₀ ω (j + 1) = ifsStepOrbit τ (τ (ω 0) x₀) (fun k ↦ ω (k + 1)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [ifsStepOrbit_succ, ih]
    rfl

/-- Agreement between the infinite-horizon step orbit at time $N$ and the finite-horizon orbit
driven by the length-$N$ prefix $(\omega_0, \dots, \omega_{N-1})$. -/
theorem ifsStepOrbit_eq_ifsOrbit {Θ X : Type*} (τ : Θ → X → X) (x₀ : X) (ω : ℕ → Θ) (N : ℕ) :
    ifsStepOrbit τ x₀ ω N = ifsOrbit τ x₀ (fun i : Fin N ↦ ω i) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hprefix : (fun i : Fin (N + 1) ↦ ω i) = Fin.snoc (fun i : Fin N ↦ ω i) (ω N) := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        simp
    rw [hprefix, ifsOrbit_snoc, ← ih, ifsStepOrbit_succ]

end ContinuousIFS

/-! ### 2. Measure Family Conditions `(q1)`–`(q4)`, `IsMeasuredIFS`, and Kernel Bridges -/

section MeasuredIFS

/-- Supremum total mass $\sup_{x \in X} q_x(\Theta)$ of a family $q : X \to \mathcal{M}(\Theta)$. -/
noncomputable def supMass {X Θ : Type*} [MeasurableSpace Θ] (q : X → Measure Θ) : ℝ :=
  sSup ((fun x : X ↦ (q x).real Set.univ) '' Set.univ)

theorem supMass_def {X Θ : Type*} [MeasurableSpace Θ] (q : X → Measure Θ) :
    supMass q = sSup ((fun x : X ↦ (q x).real Set.univ) '' Set.univ) := by
  rfl

/-- Infimum total mass $\inf_{x \in X} q_x(\Theta)$ of a family $q : X \to \mathcal{M}(\Theta)$. -/
noncomputable def infMass {X Θ : Type*} [MeasurableSpace Θ] (q : X → Measure Θ) : ℝ :=
  sInf ((fun x : X ↦ (q x).real Set.univ) '' Set.univ)

theorem infMass_def {X Θ : Type*} [MeasurableSpace Θ] (q : X → Measure Θ) :
    infMass q = sInf ((fun x : X ↦ (q x).real Set.univ) '' Set.univ) := by
  rfl

private lemma bddBelow_mass_range {X Θ : Type*} [MeasurableSpace Θ] (q : X → Measure Θ) :
    BddBelow ((fun x : X ↦ (q x).real Set.univ) '' Set.univ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, -, rfl⟩
  exact measureReal_nonneg

/-- An iterated function system with measures (`IFSm`), satisfying joint continuity $(\tau 1)$
together with the measure-family conditions $(q1)$–$(q4)$:
- $(\tau 1)$: $(\theta, x) \mapsto \tau_\theta(x)$ is continuous;
- $(q1)$: each $q_x$ is a finite measure and $\{q_x(\Theta) : x \in X\}$ is bounded above;
- $(q2)$: $X$ is nonempty and $\inf_{x \in X} q_x(\Theta) > 0$;
- $(q3)$: $x \mapsto q_x(A)$ is measurable for every measurable set $A \subseteq \Theta$;
- $(q4)$: $x \mapsto \int_\Theta g(\theta) \, dq_x(\theta)$ is continuous for every bounded
  continuous function $g : \Theta \to_b \mathbb{R}$. -/
def IsMeasuredIFS {Θ X : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
    [TopologicalSpace X] [MeasurableSpace X] (τ : Θ → X → X) (q : X → Measure Θ) : Prop :=
  IsContinuousIFS τ ∧
    ((∀ x : X, IsFiniteMeasure (q x)) ∧
      BddAbove ((fun x : X ↦ (q x).real Set.univ) '' Set.univ)) ∧
    ((Set.univ : Set X).Nonempty ∧ 0 < infMass q) ∧
    (∀ A : Set Θ, MeasurableSet A → Measurable (fun x : X ↦ q x A)) ∧
    (∀ g : Θ →ᵇ ℝ, Continuous (fun x : X ↦ ∫ θ, g θ ∂q x))

theorem isMeasuredIFS_def {Θ X : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
    [TopologicalSpace X] [MeasurableSpace X] (τ : Θ → X → X) (q : X → Measure Θ) :
    IsMeasuredIFS τ q =
      (IsContinuousIFS τ ∧
        ((∀ x : X, IsFiniteMeasure (q x)) ∧
          BddAbove ((fun x : X ↦ (q x).real Set.univ) '' Set.univ)) ∧
        ((Set.univ : Set X).Nonempty ∧ 0 < infMass q) ∧
        (∀ A : Set Θ, MeasurableSet A → Measurable (fun x : X ↦ q x A)) ∧
        (∀ g : Θ →ᵇ ℝ, Continuous (fun x : X ↦ ∫ θ, g θ ∂q x))) := by
  rfl

@[simp, grind =]
theorem isMeasuredIFS_iff {Θ X : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
    [TopologicalSpace X] [MeasurableSpace X] {τ : Θ → X → X} {q : X → Measure Θ} :
    IsMeasuredIFS τ q ↔
      IsContinuousIFS τ ∧
        ((∀ x : X, IsFiniteMeasure (q x)) ∧
          BddAbove ((fun x : X ↦ (q x).real Set.univ) '' Set.univ)) ∧
        ((Set.univ : Set X).Nonempty ∧ 0 < infMass q) ∧
        (∀ A : Set Θ, MeasurableSet A → Measurable (fun x : X ↦ q x A)) ∧
        (∀ g : Θ →ᵇ ℝ, Continuous (fun x : X ↦ ∫ θ, g θ ∂q x)) := by
  rfl

section BasicAPI

variable {Θ X : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
  [TopologicalSpace X] [MeasurableSpace X] {τ : Θ → X → X} {q : X → Measure Θ}

/-- Joint continuity $(\tau 1)$ extracted from `IsMeasuredIFS`. -/
theorem IsMeasuredIFS.isContinuousIFS (hR : IsMeasuredIFS τ q) : IsContinuousIFS τ := hR.1

/-- Pointwise finiteness of $q_x$ extracted from `IsMeasuredIFS`. -/
theorem IsMeasuredIFS.isFiniteMeasure (hR : IsMeasuredIFS τ q) (x : X) :
    IsFiniteMeasure (q x) := hR.2.1.1 x

/-- Upper boundedness of $\{q_x(\Theta) : x \in X\}$ extracted from `IsMeasuredIFS`. -/
theorem IsMeasuredIFS.bddAbove_mass (hR : IsMeasuredIFS τ q) :
    BddAbove ((fun x : X ↦ (q x).real Set.univ) '' Set.univ) := hR.2.1.2

/-- Nonemptiness of `Set.univ : Set X` extracted from `IsMeasuredIFS`. -/
theorem IsMeasuredIFS.univ_nonempty (hR : IsMeasuredIFS τ q) :
    (Set.univ : Set X).Nonempty := hR.2.2.1.1

/-- The state space $X$ of an `IFSm` is nonempty. -/
theorem IsMeasuredIFS.nonempty (hR : IsMeasuredIFS τ q) : Nonempty X :=
  Set.nonempty_iff_univ_nonempty.mpr hR.univ_nonempty

/-- Strict positivity $\inf_{x \in X} q_x(\Theta) > 0$ extracted from `IsMeasuredIFS`. -/
theorem IsMeasuredIFS.infMass_pos (hR : IsMeasuredIFS τ q) : 0 < infMass q := hR.2.2.1.2

/-- Nonnegativity of $\inf_{x \in X} q_x(\Theta)$ for an `IFSm`. -/
theorem IsMeasuredIFS.infMass_nonneg (hR : IsMeasuredIFS τ q) : 0 ≤ infMass q :=
  hR.infMass_pos.le

/-- Lower bound $\inf_{y \in X} q_y(\Theta) \le q_x(\Theta)$ at every point $x \in X$. -/
theorem IsMeasuredIFS.infMass_le_mass (_hR : IsMeasuredIFS τ q) (x : X) :
    infMass q ≤ (q x).real Set.univ :=
  csInf_le (bddBelow_mass_range q) ⟨x, Set.mem_univ x, rfl⟩

/-- Upper bound $q_x(\Theta) \le \sup_{y \in X} q_y(\Theta)$ at every point $x \in X$. -/
theorem IsMeasuredIFS.mass_le_supMass (hR : IsMeasuredIFS τ q) (x : X) :
    (q x).real Set.univ ≤ supMass q :=
  le_csSup hR.bddAbove_mass ⟨x, Set.mem_univ x, rfl⟩

/-- Every fiber measure $q_x$ of an `IFSm` has strictly positive real total mass. -/
theorem IsMeasuredIFS.mass_pos (hR : IsMeasuredIFS τ q) (x : X) :
    0 < (q x).real Set.univ :=
  hR.infMass_pos.trans_le (hR.infMass_le_mass x)

/-- Inequality $\inf_{x \in X} q_x(\Theta) \le \sup_{x \in X} q_x(\Theta)$ for an `IFSm`. -/
theorem IsMeasuredIFS.infMass_le_supMass (hR : IsMeasuredIFS τ q) :
    infMass q ≤ supMass q := by
  obtain ⟨x₀⟩ := hR.nonempty
  exact (hR.infMass_le_mass x₀).trans (hR.mass_le_supMass x₀)

/-- Strict positivity $\sup_{x \in X} q_x(\Theta) > 0$ for an `IFSm`. -/
theorem IsMeasuredIFS.supMass_pos (hR : IsMeasuredIFS τ q) : 0 < supMass q :=
  hR.infMass_pos.trans_le hR.infMass_le_supMass

/-- Nonnegativity of $\sup_{x \in X} q_x(\Theta)$ for an `IFSm`. -/
theorem IsMeasuredIFS.supMass_nonneg (hR : IsMeasuredIFS τ q) : 0 ≤ supMass q :=
  hR.supMass_pos.le

/-- Every fiber measure $q_x$ of an `IFSm` assigns nonzero `ℝ≥0∞` mass to `Set.univ`. -/
theorem IsMeasuredIFS.measure_univ_ne_zero (hR : IsMeasuredIFS τ q) (x : X) :
    q x Set.univ ≠ 0 := by
  intro h0
  have hpos := hR.mass_pos x
  simp [Measure.real, h0] at hpos

/-- The parameter space $\Theta$ of an `IFSm` is nonempty, since $q_{x_0}(\Theta) > 0$. -/
theorem IsMeasuredIFS.nonempty_theta (hR : IsMeasuredIFS τ q) : Nonempty Θ := by
  obtain ⟨x₀⟩ := hR.nonempty
  by_contra h
  have : IsEmpty Θ := not_nonempty_iff.mp h
  have huniv : (Set.univ : Set Θ) = ∅ := Set.eq_empty_of_isEmpty _
  have hpos := hR.mass_pos x₀
  simp [huniv] at hpos

/-- Condition $(q3)$: $x \mapsto q_x(A)$ is measurable for every measurable $A \subseteq \Theta$. -/
theorem IsMeasuredIFS.measurable_apply (hR : IsMeasuredIFS τ q) {A : Set Θ}
    (hA : MeasurableSet A) :
    Measurable (fun x : X ↦ q x A) :=
  hR.2.2.2.1 A hA

/-- Real-mass measurability: $x \mapsto (q_x).real(A)$ is measurable for measurable $A$. -/
theorem IsMeasuredIFS.measurable_measureReal (hR : IsMeasuredIFS τ q) {A : Set Θ}
    (hA : MeasurableSet A) :
    Measurable (fun x : X ↦ (q x).real A) :=
  (hR.measurable_apply hA).ennreal_toReal

/-- Condition $(q3)$ is equivalent to Giry measurability of $q : X \to \mathrm{Measure}\,\Theta$. -/
theorem IsMeasuredIFS.measurable_measure (hR : IsMeasuredIFS τ q) :
    Measurable q :=
  Measure.measurable_of_measurable_coe q fun _ hA ↦ hR.measurable_apply hA

/-- Condition $(q4)$: $x \mapsto \int_\Theta g(\theta) \, dq_x(\theta)$ is continuous for every
bounded continuous function $g : \Theta \to_b \mathbb{R}$. -/
theorem IsMeasuredIFS.continuous_integral_bcf (hR : IsMeasuredIFS τ q) (g : Θ →ᵇ ℝ) :
    Continuous (fun x : X ↦ ∫ θ, g θ ∂q x) :=
  hR.2.2.2.2 g

/-- Continuity of total mass $x \mapsto q_x(\Theta)$ deduced from weak$^*$-continuity $(q4)$ at
the constant function $1$. -/
theorem IsMeasuredIFS.continuous_mass (hR : IsMeasuredIFS τ q) :
    Continuous (fun x : X ↦ (q x).real Set.univ) := by
  simpa using hR.continuous_integral_bcf (BoundedContinuousFunction.const Θ (1 : ℝ))

/-- On a compact parameter space $\Theta$, condition $(q4)$ gives continuity of
$x \mapsto \int_\Theta g(\theta) \, dq_x(\theta)$ for every $g \in C(\Theta, \mathbb{R})$. -/
theorem IsMeasuredIFS.continuous_integral_continuousMap [CompactSpace Θ]
    (hR : IsMeasuredIFS τ q) (g : C(Θ, ℝ)) :
    Continuous (fun x : X ↦ ∫ θ, g θ ∂q x) :=
  hR.continuous_integral_bcf (ContinuousMap.equivBoundedOfCompact Θ ℝ g)

omit [MeasurableSpace X] in
/-- Equivalence of bounded-continuous-integral continuity $(q4)$ with continuity into
`MeasureTheory.FiniteMeasure Θ` when open subsets of $\Theta$ are measurable. -/
theorem forall_continuous_integral_bcf_iff_continuous_finiteMeasure [OpensMeasurableSpace Θ]
    (hfin : ∀ x : X, IsFiniteMeasure (q x)) :
    (∀ g : Θ →ᵇ ℝ, Continuous (fun x : X ↦ ∫ θ, g θ ∂q x)) ↔
      Continuous (Y := FiniteMeasure Θ) (fun x : X ↦ (⟨q x, hfin x⟩ : FiniteMeasure Θ)) :=
  (FiniteMeasure.continuous_iff_forall_continuous_integral
    (μs := fun x : X ↦ (⟨q x, hfin x⟩ : FiniteMeasure Θ))).symm

omit [MeasurableSpace X] in
/-- On a compact space $\Theta$, continuity of integrals against bounded continuous functions is
equivalent to continuity of integrals against all $g \in C(\Theta, \mathbb{R})$. -/
theorem forall_continuous_integral_bcf_iff_continuousMap [CompactSpace Θ] :
    (∀ g : Θ →ᵇ ℝ, Continuous (fun x : X ↦ ∫ θ, g θ ∂q x)) ↔
      ∀ g : C(Θ, ℝ), Continuous (fun x : X ↦ ∫ θ, g θ ∂q x) :=
  (ContinuousMap.equivBoundedOfCompact Θ ℝ).symm.forall_congr_left

omit [MeasurableSpace X] in
/-- On a compact space $\Theta$ with measurable open sets, continuity into `FiniteMeasure Θ` is
equivalent to continuity of $x \mapsto \int_\Theta g(\theta) \, dq_x(\theta)$ for all
$g \in C(\Theta, \mathbb{R})$. -/
theorem continuous_finiteMeasure_iff_forall_continuousMap [OpensMeasurableSpace Θ] [CompactSpace Θ]
    (hfin : ∀ x : X, IsFiniteMeasure (q x)) :
    Continuous (Y := FiniteMeasure Θ) (fun x : X ↦ (⟨q x, hfin x⟩ : FiniteMeasure Θ)) ↔
      ∀ g : C(Θ, ℝ), Continuous (fun x : X ↦ ∫ θ, g θ ∂q x) :=
  FiniteMeasure.continuous_iff_forall_continuousMap_continuous_integral
    (μs := fun x : X ↦ (⟨q x, hfin x⟩ : FiniteMeasure Θ))

/-- Weak$^*$-continuity of an `IFSm` as a continuous map $X \to \mathrm{FiniteMeasure}\,\Theta$. -/
theorem IsMeasuredIFS.continuous_finiteMeasure [OpensMeasurableSpace Θ]
    (hR : IsMeasuredIFS τ q) :
    Continuous (Y := FiniteMeasure Θ)
      (fun x : X ↦ (⟨q x, hR.isFiniteMeasure x⟩ : FiniteMeasure Θ)) :=
  (forall_continuous_integral_bcf_iff_continuous_finiteMeasure hR.isFiniteMeasure).mp
    hR.continuous_integral_bcf

/-- Characterization of `IsMeasuredIFS` replacing $(q4)$ by weak$^*$-continuity into
`MeasureTheory.FiniteMeasure Θ`. -/
theorem isMeasuredIFS_iff_continuous_finiteMeasure [OpensMeasurableSpace Θ] :
    IsMeasuredIFS τ q ↔
      IsContinuousIFS τ ∧
        (∃ hfin : ∀ x : X, IsFiniteMeasure (q x),
          BddAbove ((fun x : X ↦ (q x).real Set.univ) '' Set.univ) ∧
            Continuous (Y := FiniteMeasure Θ) (fun x : X ↦ (⟨q x, hfin x⟩ : FiniteMeasure Θ))) ∧
        ((Set.univ : Set X).Nonempty ∧ 0 < infMass q) ∧
        (∀ A : Set Θ, MeasurableSet A → Measurable (fun x : X ↦ q x A)) := by
  rw [isMeasuredIFS_iff]
  refine ⟨fun ⟨hτ, ⟨hfin, hbdd⟩, hinf, hmeas, hcont⟩ ↦
    ⟨hτ, ⟨hfin, hbdd, (forall_continuous_integral_bcf_iff_continuous_finiteMeasure hfin).mp hcont⟩,
      hinf, hmeas⟩,
    fun ⟨hτ, ⟨hfin, hbdd, hcont⟩, hinf, hmeas⟩ ↦
      ⟨hτ, ⟨hfin, hbdd⟩, hinf, hmeas,
        (forall_continuous_integral_bcf_iff_continuous_finiteMeasure hfin).mpr hcont⟩⟩

/-- On a compact parameter space $\Theta$, `IsMeasuredIFS` is characterized by continuity of
$x \mapsto \int_\Theta g(\theta) \, dq_x(\theta)$ for all $g \in C(\Theta, \mathbb{R})$. -/
theorem isMeasuredIFS_iff_continuousMap [CompactSpace Θ] :
    IsMeasuredIFS τ q ↔
      IsContinuousIFS τ ∧
        ((∀ x : X, IsFiniteMeasure (q x)) ∧
          BddAbove ((fun x : X ↦ (q x).real Set.univ) '' Set.univ)) ∧
        ((Set.univ : Set X).Nonempty ∧ 0 < infMass q) ∧
        (∀ A : Set Θ, MeasurableSet A → Measurable (fun x : X ↦ q x A)) ∧
        (∀ g : C(Θ, ℝ), Continuous (fun x : X ↦ ∫ θ, g θ ∂q x)) := by
  rw [isMeasuredIFS_iff, forall_continuous_integral_bcf_iff_continuousMap]

/-- Transition kernel $X \to \mathcal{M}(\Theta)$ packaged from an `IFSm` via $(q3)$. -/
noncomputable def IsMeasuredIFS.kernel (hR : IsMeasuredIFS τ q) : Kernel X Θ :=
  ⟨q, hR.measurable_measure⟩

theorem IsMeasuredIFS.kernel_def (hR : IsMeasuredIFS τ q) :
    hR.kernel = ⟨q, hR.measurable_measure⟩ := by
  rfl

@[simp, grind =]
theorem IsMeasuredIFS.kernel_apply (hR : IsMeasuredIFS τ q) (x : X) :
    hR.kernel x = q x := by
  rfl

/-- The transition kernel of an `IFSm` is a finite kernel, uniformly bounded by
`ENNReal.ofReal (supMass q)`. -/
instance instIsFiniteKernelIsMeasuredIFS (hR : IsMeasuredIFS τ q) :
    IsFiniteKernel hR.kernel := by
  refine ⟨⟨ENNReal.ofReal (supMass q), ENNReal.ofReal_lt_top, fun x ↦ ?_⟩⟩
  have hfin : IsFiniteMeasure (q x) := hR.isFiniteMeasure x
  rw [hR.kernel_apply, ← ENNReal.ofReal_toReal (measure_ne_top (q x) Set.univ)]
  exact ENNReal.ofReal_le_ofReal (hR.mass_le_supMass x)

end BasicAPI

/-! ### Normalized IFSm and Compact Metric Borel Constructors -/

section NormalizedIFS

/-- A normalized `IFSm` is an `IFSm` in which $q_x$ is a probability measure on $\Theta$ for every
$x \in X$. -/
def IsNormalizedMeasuredIFS {Θ X : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
    [TopologicalSpace X] [MeasurableSpace X] (τ : Θ → X → X) (q : X → Measure Θ) : Prop :=
  IsMeasuredIFS τ q ∧ ∀ x : X, IsProbabilityMeasure (q x)

theorem isNormalizedMeasuredIFS_def {Θ X : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
    [TopologicalSpace X] [MeasurableSpace X] (τ : Θ → X → X) (q : X → Measure Θ) :
    IsNormalizedMeasuredIFS τ q = (IsMeasuredIFS τ q ∧ ∀ x : X, IsProbabilityMeasure (q x)) := by
  rfl

@[simp, grind =]
theorem isNormalizedMeasuredIFS_iff {Θ X : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
    [TopologicalSpace X] [MeasurableSpace X] {τ : Θ → X → X} {q : X → Measure Θ} :
    IsNormalizedMeasuredIFS τ q ↔ IsMeasuredIFS τ q ∧ ∀ x : X, IsProbabilityMeasure (q x) := by
  rfl

section NormalizedAPI

variable {Θ X : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
  [TopologicalSpace X] [MeasurableSpace X] {τ : Θ → X → X} {q : X → Measure Θ}

/-- Underlying `IsMeasuredIFS` of a normalized `IFSm`. -/
theorem IsNormalizedMeasuredIFS.isMeasuredIFS (hR : IsNormalizedMeasuredIFS τ q) :
    IsMeasuredIFS τ q := hR.1

/-- Pointwise probability-measure property of a normalized `IFSm`. -/
theorem IsNormalizedMeasuredIFS.isProbabilityMeasure (hR : IsNormalizedMeasuredIFS τ q) (x : X) :
    IsProbabilityMeasure (q x) := hR.2 x

/-- Every fiber measure $q_x$ of a normalized `IFSm` has real total mass $1$. -/
theorem IsNormalizedMeasuredIFS.mass_eq_one (hR : IsNormalizedMeasuredIFS τ q) (x : X) :
    (q x).real Set.univ = 1 := by
  have := hR.isProbabilityMeasure x
  exact probReal_univ

/-- For a normalized `IFSm`, the supremum total mass equals $1$. -/
theorem IsNormalizedMeasuredIFS.supMass_eq_one (hR : IsNormalizedMeasuredIFS τ q) :
    supMass q = 1 := by
  have := hR.isMeasuredIFS.nonempty
  have himg : ((fun x : X ↦ (q x).real Set.univ) '' Set.univ) = {1} := by
    ext r
    simp [hR.mass_eq_one]
  rw [supMass, himg, csSup_singleton]

/-- For a normalized `IFSm`, the infimum total mass equals $1$. -/
theorem IsNormalizedMeasuredIFS.infMass_eq_one (hR : IsNormalizedMeasuredIFS τ q) :
    infMass q = 1 := by
  have := hR.isMeasuredIFS.nonempty
  have himg : ((fun x : X ↦ (q x).real Set.univ) '' Set.univ) = {1} := by
    ext r
    simp [hR.mass_eq_one]
  rw [infMass, himg, csInf_singleton]

/-- The transition kernel of a normalized `IFSm` is a Markov kernel. -/
theorem IsNormalizedMeasuredIFS.isMarkovKernel (hR : IsNormalizedMeasuredIFS τ q) :
    IsMarkovKernel hR.isMeasuredIFS.kernel :=
  ⟨fun x ↦ hR.isProbabilityMeasure x⟩

/-- Any continuous IFS paired with a constant probability measure $\mu$ on $\Theta$ over a nonempty
state space $X$ forms a normalized `IFSm`. -/
theorem isNormalizedMeasuredIFS_const [Nonempty X] (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) :
    IsNormalizedMeasuredIFS τ (fun _ : X ↦ (μ : Measure Θ)) := by
  have himg : ((fun _ : X ↦ (μ : Measure Θ).real Set.univ) '' Set.univ) = {1} := by
    ext r
    simp [probReal_univ]
  refine ⟨⟨hτ, ⟨fun _ ↦ inferInstance, ?_⟩, ⟨Set.univ_nonempty, ?_⟩,
    fun _ _ ↦ measurable_const, fun _ ↦ continuous_const⟩, fun _ ↦ μ.prop⟩
  · rw [himg]
    exact bddAbove_singleton
  · rw [infMass, himg, csInf_singleton]
    exact zero_lt_one

end NormalizedAPI

/-- On compact metric Borel spaces $X$ (nonempty) and $\Theta$, any continuous IFS equipped with a
family of Borel probability measures $q_x$ whose integrals against $C(\Theta, \mathbb{R})$ depend
continuously on $x$ automatically satisfies Borel measurability $(q3)$ and all `IFSm` axioms,
forming a normalized `IFSm`. -/
theorem isNormalizedMeasuredIFS_of_continuous_integral
    {Θ X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {τ : Θ → X → X} {q : X → Measure Θ}
    (hτ : IsContinuousIFS τ) (hprob : ∀ x : X, IsProbabilityMeasure (q x))
    (hcont : ∀ g : C(Θ, ℝ), Continuous (fun x : X ↦ ∫ θ, g θ ∂q x)) :
    IsNormalizedMeasuredIFS τ q := by
  have hfin : ∀ x : X, IsFiniteMeasure (q x) := fun x ↦ by
    have := hprob x
    infer_instance
  have himg : ((fun x : X ↦ (q x).real Set.univ) '' Set.univ) = {1} := by
    ext r
    refine ⟨?_, ?_⟩
    · rintro ⟨x, -, rfl⟩
      have := hprob x
      exact probReal_univ
    · rintro rfl
      obtain ⟨x₀⟩ := ‹Nonempty X›
      have := hprob x₀
      exact ⟨x₀, Set.mem_univ x₀, probReal_univ⟩
  let P : X → ProbabilityMeasure Θ := fun x ↦ ⟨q x, hprob x⟩
  have hP_cont : Continuous P :=
    ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr hcont
  have hP_meas : Measurable P := hP_cont.measurable_probabilityMeasure
  have hq_meas : Measurable q := hP_meas.subtype_val
  refine ⟨⟨hτ, ⟨hfin, ?_⟩, ⟨Set.univ_nonempty, ?_⟩,
    fun A hA ↦ (Measure.measurable_coe hA).comp hq_meas,
    forall_continuous_integral_bcf_iff_continuousMap.mpr hcont⟩, hprob⟩
  · rw [himg]
    exact bddAbove_singleton
  · rw [infMass, himg, csInf_singleton]
    exact zero_lt_one

end NormalizedIFS

end MeasuredIFS

/-! ### 3. Measurability of Fiberwise Set Integrals -/

section MeasurableSetIntegral

/-- For an `IFSm` $(\tau, q)$, any Borel measurable nonnegative function $f : X \to \mathbb{R}$,
and any measurable subset $\Theta_0 \subseteq \Theta$, the function
$x \mapsto \int_{\Theta_0} f(\tau_\theta(x)) \, dq_x(\theta)$ is measurable. -/
theorem IsMeasuredIFS.measurable_setIntegral_comp {Θ X : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace (Θ × X)] [BorelSpace X]
    {τ : Θ → X → X} {q : X → Measure Θ} (hR : IsMeasuredIFS τ q)
    {f : X → ℝ} (hf : Measurable f) (hf_nonneg : ∀ x : X, 0 ≤ f x)
    {Θ₀ : Set Θ} (hΘ₀ : MeasurableSet Θ₀) :
    Measurable (fun x : X ↦ ∫ θ in Θ₀, f (τ θ x) ∂q x) := by
  have hjoint : Measurable (fun p : X × Θ ↦ ENNReal.ofReal (f (τ p.2 p.1))) :=
    (hf.comp (hR.isContinuousIFS.measurable_uncurry.comp measurable_swap)).ennreal_ofReal
  have hind : Measurable (fun p : X × Θ ↦
      (Set.univ ×ˢ Θ₀).indicator (fun p' : X × Θ ↦ ENNReal.ofReal (f (τ p'.2 p'.1))) p) :=
    hjoint.indicator (MeasurableSet.univ.prod hΘ₀)
  have hlint : Measurable (fun x : X ↦
      ∫⁻ θ, (Set.univ ×ˢ Θ₀).indicator
        (fun p' : X × Θ ↦ ENNReal.ofReal (f (τ p'.2 p'.1))) (x, θ) ∂hR.kernel x) :=
    Measurable.lintegral_kernel_prod_right' hind
  have heq : (fun x : X ↦ ∫ θ in Θ₀, f (τ θ x) ∂q x) =
      fun x : X ↦ (∫⁻ θ, (Set.univ ×ˢ Θ₀).indicator
        (fun p' : X × Θ ↦ ENNReal.ofReal (f (τ p'.2 p'.1))) (x, θ) ∂hR.kernel x).toReal := by
    ext x
    have hθ_meas : Measurable (fun θ : Θ ↦ f (τ θ x)) :=
      hf.comp (hR.isContinuousIFS.measurable_uncurry.comp (measurable_id.prodMk measurable_const))
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun θ ↦ hf_nonneg (τ θ x))
      hθ_meas.aestronglyMeasurable, ← lintegral_indicator hΘ₀, hR.kernel_apply]
    congr 1
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ Θ₀ <;> simp [hθ]
  rw [heq]
  exact hlint.ennreal_toReal

/-- Full-fiber measurability specialization: for measurable nonnegative $f : X \to \mathbb{R}$,
$x \mapsto \int_\Theta f(\tau_\theta(x)) \, dq_x(\theta)$ is measurable. -/
theorem IsMeasuredIFS.measurable_integral_comp {Θ X : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace (Θ × X)] [BorelSpace X]
    {τ : Θ → X → X} {q : X → Measure Θ} (hR : IsMeasuredIFS τ q)
    {f : X → ℝ} (hf : Measurable f) (hf_nonneg : ∀ x : X, 0 ≤ f x) :
    Measurable (fun x : X ↦ ∫ θ, f (τ θ x) ∂q x) := by
  simpa using hR.measurable_setIntegral_comp hf hf_nonneg MeasurableSet.univ

end MeasurableSetIntegral

end Papers.arxiv_2211_04919
