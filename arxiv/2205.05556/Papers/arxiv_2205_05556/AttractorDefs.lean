module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Huy, Peter E. Kloeden, Christian
   Pötzsche, "Forward and Pullback Dynamics of Nonautonomous Integrodifference Equations: Basic
   Constructions", arXiv:2205.05556 (v1), https://arxiv.org/abs/2205.05556, DOI:
   https://doi.org/10.1007/s10884-020-09887-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05556.Defs

/-!
# Pullback and Forward Limit Set and Attractor Definitions

Definitions of pullback limit sets, pullback attractors, pullback absorbing sets, forward limit
sets ($\Omega_{\mathcal{A}}(\tau)$, $\omega_{\mathcal{A}}^-$, $\omega_{\mathcal{A}}^+$,
$\omega_{\mathcal{A}}^\star$), asymptotic positive and negative invariance, autonomous global
attractors, and forward attractors and absorbing sets from Sections 3 and 4 of
`arXiv:2205.05556v1`, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_05556.IsPullbackAsymptoticallyCompact`,
  `Papers.arxiv_2205_05556.pullbackLimitFibre`, `Papers.arxiv_2205_05556.pullbackLimitSet`,
  `Papers.arxiv_2205_05556.pullbackCoreFibre`, `Papers.arxiv_2205_05556.pullbackCore`:
  pullback asymptotic compactness, pullback limit sets $\omega_{\mathcal{A}}$, and maximal
  invariant sets $\mathcal{A}^\star$.
* `Papers.arxiv_2205_05556.PullbackAttracts`, `Papers.arxiv_2205_05556.IsPullbackAttractor`,
  `Papers.arxiv_2205_05556.IsPullbackAbsorbing`,
  `Papers.arxiv_2205_05556.IsUniformlyPullbackAbsorbing`,
  `Papers.arxiv_2205_05556.IsPullbackDissipative`,
  `Papers.arxiv_2205_05556.IsUniformlyPullbackDissipative`: pullback attraction, attractors, and
  dissipativity.
* `Papers.arxiv_2205_05556.ForwardAttractsFrom`,
  `Papers.arxiv_2205_05556.IsForwardAsymptoticallyCompactWith`,
  `Papers.arxiv_2205_05556.IsStronglyForwardAsymptoticallyCompactWith`,
  `Papers.arxiv_2205_05556.forwardFibreLimitSet`, `Papers.arxiv_2205_05556.forwardOmegaMinus`,
  `Papers.arxiv_2205_05556.forwardOmegaPlus`, `Papers.arxiv_2205_05556.forwardStarOmega`:
  forward asymptotic compactness and forward $\omega$-limit sets.
* `Papers.arxiv_2205_05556.IsAsymptoticallyPosInvariant`,
  `Papers.arxiv_2205_05556.IsAsymptoticallyNegInvariant`,
  `Papers.arxiv_2205_05556.IsAutonomousAbsorbingOn`,
  `Papers.arxiv_2205_05556.IsGlobalAttractorOn`,
  `Papers.arxiv_2205_05556.ForwardAttractsNonaut`,
  `Papers.arxiv_2205_05556.IsForwardAttractor`, `Papers.arxiv_2205_05556.IsForwardAbsorbing`,
  `Papers.arxiv_2205_05556.IsForwardDissipative`: asymptotic invariance and forward attractors.

## Source correspondence

* `ForwardPullbackDynamics.tex`:
  * Section 3 (`sec3`, L355–421): `IsPullbackAsymptoticallyCompact`, `pullbackLimitSet`,
    `PullbackAttracts`, `pullbackCore`,
    `IsPullbackAttractor`, `IsPullbackAbsorbing`, `IsPullbackDissipative`,
    `IsUniformlyPullbackDissipative`.
  * Section 4 (`sec4`, L464–1011): `IsForwardAsymptoticallyCompact`,
    `IsStronglyForwardAsymptoticallyCompact`, `forwardFibreLimitSet`,
    `forwardOmegaMinus`, `forwardOmegaPlus`, `forwardStarOmega`, `IsAsymptoticallyPosInvariant`,
    `IsAsymptoticallyNegInvariant`, `IsGlobalAttractorOn`,
    `IsForwardAttractor`, `IsForwardAbsorbing`,
    `IsForwardDissipative`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for downstream statement analyses.
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology
open scoped NNReal ENNReal

/-! ### Pullback convergence, limit sets, and attractors (Section 3) -/

section PullbackCoreDefs

variable {X : Type*}

/-- Pullback core fibre $\mathcal{A}^\star(\tau) :=
\bigcap_{s \ge 0} \varphi(\tau; \tau - s, \mathcal{A}(\tau - s))$. -/
def pullbackCoreFibre (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) (τ : ℤ) : Set X :=
  ⋂ s : ℕ, genSol F τ (τ - s) '' nonautFibre 𝒜 (τ - s)

lemma pullbackCoreFibre_def (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) (τ : ℤ) :
    pullbackCoreFibre F 𝒜 τ = ⋂ s : ℕ, genSol F τ (τ - s) '' nonautFibre 𝒜 (τ - s) := by rfl

/-- The nonautonomous set $\mathcal{A}^\star \subseteq \mathbb{I} \times X$ with fibres
`pullbackCoreFibre F 𝒜 τ` on $\mathbb{I}$. -/
def pullbackCore (I : Set ℤ) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) : Set (ℤ × X) :=
  {p : ℤ × X | p.1 ∈ I ∧ p.2 ∈ pullbackCoreFibre F 𝒜 p.1}

lemma pullbackCore_def (I : Set ℤ) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) :
    pullbackCore I F 𝒜 = {p : ℤ × X | p.1 ∈ I ∧ p.2 ∈ pullbackCoreFibre F 𝒜 p.1} := by rfl

@[simp]
lemma nonautFibre_pullbackCore {I : Set ℤ} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)}
    {τ : ℤ} (hτ : τ ∈ I) :
    nonautFibre (pullbackCore I F 𝒜) τ = pullbackCoreFibre F 𝒜 τ := by
  ext x; simp [pullbackCore, hτ]

end PullbackCoreDefs

section PullbackDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Pullback asymptotic compactness of $u_{t+1} = F_t(u_t)$ on $\mathcal{U}$: for every
$\tau \in \mathbb{I}$, every sequence $s_n \to \infty$ in $\mathbb{N}$, and every bounded sequence
$a_n \in U_{\tau - s_n}$, $(\varphi(\tau; \tau - s_n, a_n))_{n \in \mathbb{N}}$ has a convergent
subsequence in $X$. -/
def IsPullbackAsymptoticallyCompact (I : Set ℤ) (U : ℤ → Set X) (F : ℤ → X → X) : Prop :=
  ∀ τ ∈ I, ∀ s : ℕ → ℕ, Tendsto s atTop atTop →
    ∀ a : ℕ → X, IsBounded (range a) → (∀ n, a n ∈ U (τ - s n)) →
      ∃ y : X, ∃ k : ℕ → ℕ, StrictMono k ∧
        Tendsto (fun j ↦ genSol F τ (τ - s (k j)) (a (k j))) atTop (𝓝 y)

lemma isPullbackAsymptoticallyCompact_def (I : Set ℤ) (U : ℤ → Set X) (F : ℤ → X → X) :
    IsPullbackAsymptoticallyCompact I U F =
      ∀ τ ∈ I, ∀ s : ℕ → ℕ, Tendsto s atTop atTop →
        ∀ a : ℕ → X, IsBounded (range a) → (∀ n, a n ∈ U (τ - s n)) →
          ∃ y : X, ∃ k : ℕ → ℕ, StrictMono k ∧
            Tendsto (fun j ↦ genSol F τ (τ - s (k j)) (a (k j))) atTop (𝓝 y) := by rfl

@[simp]
lemma isPullbackAsymptoticallyCompact_iff {I : Set ℤ} {U : ℤ → Set X} {F : ℤ → X → X} :
    IsPullbackAsymptoticallyCompact I U F ↔
      ∀ τ ∈ I, ∀ s : ℕ → ℕ, Tendsto s atTop atTop →
        ∀ a : ℕ → X, IsBounded (range a) → (∀ n, a n ∈ U (τ - s n)) →
          ∃ y : X, ∃ k : ℕ → ℕ, StrictMono k ∧
            Tendsto (fun j ↦ genSol F τ (τ - s (k j)) (a (k j))) atTop (𝓝 y) := by rfl

/-- Fibre $\omega_{\mathcal{A}}(\tau) := \bigcap_{s \ge 0} \overline{\bigcup_{t \ge s}
\varphi(\tau; \tau - t, \mathcal{A}(\tau - t))}$ of the pullback limit set. -/
def pullbackLimitFibre (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) (τ : ℤ) : Set X :=
  ⋂ s : ℕ, closure (⋃ t ≥ s, genSol F τ (τ - (t : ℕ)) '' nonautFibre 𝒜 (τ - (t : ℕ)))

lemma pullbackLimitFibre_def (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) (τ : ℤ) :
    pullbackLimitFibre F 𝒜 τ =
      ⋂ s : ℕ, closure (⋃ t ≥ s, genSol F τ (τ - (t : ℕ)) '' nonautFibre 𝒜 (τ - (t : ℕ))) := by rfl

/-- The pullback limit set $\omega_{\mathcal{A}} \subseteq \mathbb{I} \times X$ with fibres
`pullbackLimitFibre F 𝒜 τ` on $\mathbb{I}$. -/
def pullbackLimitSet (I : Set ℤ) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) : Set (ℤ × X) :=
  {p : ℤ × X | p.1 ∈ I ∧ p.2 ∈ pullbackLimitFibre F 𝒜 p.1}

lemma pullbackLimitSet_def (I : Set ℤ) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) :
    pullbackLimitSet I F 𝒜 =
      {p : ℤ × X | p.1 ∈ I ∧ p.2 ∈ pullbackLimitFibre F 𝒜 p.1} := by rfl

@[simp]
lemma nonautFibre_pullbackLimitSet {I : Set ℤ} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)}
    {τ : ℤ} (hτ : τ ∈ I) :
    nonautFibre (pullbackLimitSet I F 𝒜) τ = pullbackLimitFibre F 𝒜 τ := by
  ext x; simp [pullbackLimitSet, hτ]

/-- $\mathcal{K}$ pullback attracts $\mathcal{B}$ on $\mathbb{I}$, formulated via
`Metric.hausdorffESemidist` so empty target fibres cannot vacuously attract nonempty sets. -/
def PullbackAttracts (I : Set ℤ) (F : ℤ → X → X) (𝒦 ℬ : Set (ℤ × X)) : Prop :=
  ∀ τ ∈ I, Tendsto (fun s : ℕ ↦
    Metric.hausdorffESemidist (genSol F τ (τ - s) '' nonautFibre ℬ (τ - s)) (nonautFibre 𝒦 τ))
    atTop (𝓝 0)

lemma pullbackAttracts_def (I : Set ℤ) (F : ℤ → X → X) (𝒦 ℬ : Set (ℤ × X)) :
    PullbackAttracts I F 𝒦 ℬ = ∀ τ ∈ I, Tendsto (fun s : ℕ ↦
      Metric.hausdorffESemidist (genSol F τ (τ - s) '' nonautFibre ℬ (τ - s)) (nonautFibre 𝒦 τ))
      atTop (𝓝 0) := by rfl

@[simp]
lemma pullbackAttracts_iff {I : Set ℤ} {F : ℤ → X → X} {𝒦 ℬ : Set (ℤ × X)} :
    PullbackAttracts I F 𝒦 ℬ ↔ ∀ τ ∈ I, Tendsto (fun s : ℕ ↦
      Metric.hausdorffESemidist (genSol F τ (τ - s) '' nonautFibre ℬ (τ - s)) (nonautFibre 𝒦 τ))
      atTop (𝓝 0) := by rfl

/-- Pullback attractor $\mathcal{A}^\ast \subseteq \mathcal{U}$: nonempty, compact, invariant
nonautonomous set pullback attracting all bounded nonautonomous subsets $\mathcal{B} \subseteq
\mathcal{U}$. -/
def IsPullbackAttractor (I : Set ℤ) (U : ℤ → Set X) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) : Prop :=
  𝒜 ⊆ extDomain I U ∧ IsFibreNonempty I 𝒜 ∧ IsFibreCompact I 𝒜 ∧ IsInvariant I F 𝒜 ∧
    ∀ ℬ ⊆ extDomain I U, IsBoundedNonaut I ℬ → PullbackAttracts I F 𝒜 ℬ

lemma isPullbackAttractor_def (I : Set ℤ) (U : ℤ → Set X) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) :
    IsPullbackAttractor I U F 𝒜 =
      (𝒜 ⊆ extDomain I U ∧ IsFibreNonempty I 𝒜 ∧ IsFibreCompact I 𝒜 ∧ IsInvariant I F 𝒜 ∧
        ∀ ℬ ⊆ extDomain I U, IsBoundedNonaut I ℬ → PullbackAttracts I F 𝒜 ℬ) := by rfl

@[simp]
lemma isPullbackAttractor_iff {I : Set ℤ} {U : ℤ → Set X} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} :
    IsPullbackAttractor I U F 𝒜 ↔
      𝒜 ⊆ extDomain I U ∧ IsFibreNonempty I 𝒜 ∧ IsFibreCompact I 𝒜 ∧ IsInvariant I F 𝒜 ∧
        ∀ ℬ ⊆ extDomain I U, IsBoundedNonaut I ℬ → PullbackAttracts I F 𝒜 ℬ := by rfl

/-- $\mathcal{A} \subseteq \mathcal{U}$ is a pullback absorbing set if it is bounded and absorbs
every bounded $\mathcal{B} \subseteq \mathcal{U}$ at every target time $\tau \in \mathbb{I}$ for
all $s \ge S(\tau, \mathcal{B})$ ($S \in \mathbb{N}$ positive). -/
def IsPullbackAbsorbing (I : Set ℤ) (U : ℤ → Set X) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) : Prop :=
  𝒜 ⊆ extDomain I U ∧ IsBoundedNonaut I 𝒜 ∧
    ∀ τ ∈ I, ∀ ℬ ⊆ extDomain I U, IsBoundedNonaut I ℬ →
      ∃ S : ℕ, 0 < S ∧ ∀ s ≥ S,
        genSol F τ (τ - s) '' nonautFibre ℬ (τ - s) ⊆ nonautFibre 𝒜 τ

lemma isPullbackAbsorbing_def (I : Set ℤ) (U : ℤ → Set X) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) :
    IsPullbackAbsorbing I U F 𝒜 =
      (𝒜 ⊆ extDomain I U ∧ IsBoundedNonaut I 𝒜 ∧
        ∀ τ ∈ I, ∀ ℬ ⊆ extDomain I U, IsBoundedNonaut I ℬ →
          ∃ S : ℕ, 0 < S ∧ ∀ s ≥ S,
            genSol F τ (τ - s) '' nonautFibre ℬ (τ - s) ⊆ nonautFibre 𝒜 τ) := by rfl

@[simp]
lemma isPullbackAbsorbing_iff {I : Set ℤ} {U : ℤ → Set X} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} :
    IsPullbackAbsorbing I U F 𝒜 ↔
      𝒜 ⊆ extDomain I U ∧ IsBoundedNonaut I 𝒜 ∧
        ∀ τ ∈ I, ∀ ℬ ⊆ extDomain I U, IsBoundedNonaut I ℬ →
          ∃ S : ℕ, 0 < S ∧ ∀ s ≥ S,
            genSol F τ (τ - s) '' nonautFibre ℬ (τ - s) ⊆ nonautFibre 𝒜 τ := by rfl

/-- Uniform pullback absorbing set: absorption time $S(\mathcal{B}) \in \mathbb{N}$ is independent
of $\tau \in \mathbb{I}$. -/
def IsUniformlyPullbackAbsorbing (I : Set ℤ) (U : ℤ → Set X) (F : ℤ → X → X)
    (𝒜 : Set (ℤ × X)) : Prop :=
  𝒜 ⊆ extDomain I U ∧ IsBoundedNonaut I 𝒜 ∧
    ∀ ℬ ⊆ extDomain I U, IsBoundedNonaut I ℬ →
      ∃ S : ℕ, 0 < S ∧ ∀ τ ∈ I, ∀ s ≥ S,
        genSol F τ (τ - s) '' nonautFibre ℬ (τ - s) ⊆ nonautFibre 𝒜 τ

lemma isUniformlyPullbackAbsorbing_def (I : Set ℤ) (U : ℤ → Set X) (F : ℤ → X → X)
    (𝒜 : Set (ℤ × X)) :
    IsUniformlyPullbackAbsorbing I U F 𝒜 =
      (𝒜 ⊆ extDomain I U ∧ IsBoundedNonaut I 𝒜 ∧
        ∀ ℬ ⊆ extDomain I U, IsBoundedNonaut I ℬ →
          ∃ S : ℕ, 0 < S ∧ ∀ τ ∈ I, ∀ s ≥ S,
            genSol F τ (τ - s) '' nonautFibre ℬ (τ - s) ⊆ nonautFibre 𝒜 τ) := by rfl

@[simp]
lemma isUniformlyPullbackAbsorbing_iff {I : Set ℤ} {U : ℤ → Set X} {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} :
    IsUniformlyPullbackAbsorbing I U F 𝒜 ↔
      𝒜 ⊆ extDomain I U ∧ IsBoundedNonaut I 𝒜 ∧
        ∀ ℬ ⊆ extDomain I U, IsBoundedNonaut I ℬ →
          ∃ S : ℕ, 0 < S ∧ ∀ τ ∈ I, ∀ s ≥ S,
            genSol F τ (τ - s) '' nonautFibre ℬ (τ - s) ⊆ nonautFibre 𝒜 τ := by rfl

/-- Pullback dissipativity: existence of a bounded pullback absorbing set. -/
def IsPullbackDissipative (I : Set ℤ) (U : ℤ → Set X) (F : ℤ → X → X) : Prop :=
  ∃ 𝒜 : Set (ℤ × X), IsPullbackAbsorbing I U F 𝒜

lemma isPullbackDissipative_def (I : Set ℤ) (U : ℤ → Set X) (F : ℤ → X → X) :
    IsPullbackDissipative I U F = ∃ 𝒜 : Set (ℤ × X), IsPullbackAbsorbing I U F 𝒜 := by rfl

@[simp]
lemma isPullbackDissipative_iff {I : Set ℤ} {U : ℤ → Set X} {F : ℤ → X → X} :
    IsPullbackDissipative I U F ↔ ∃ 𝒜 : Set (ℤ × X), IsPullbackAbsorbing I U F 𝒜 := by rfl

/-- Uniform pullback dissipativity: existence of a uniformly pullback absorbing set. -/
def IsUniformlyPullbackDissipative (I : Set ℤ) (U : ℤ → Set X) (F : ℤ → X → X) : Prop :=
  ∃ 𝒜 : Set (ℤ × X), IsUniformlyPullbackAbsorbing I U F 𝒜

lemma isUniformlyPullbackDissipative_def (I : Set ℤ) (U : ℤ → Set X) (F : ℤ → X → X) :
    IsUniformlyPullbackDissipative I U F =
      ∃ 𝒜 : Set (ℤ × X), IsUniformlyPullbackAbsorbing I U F 𝒜 := by rfl

@[simp]
lemma isUniformlyPullbackDissipative_iff {I : Set ℤ} {U : ℤ → Set X} {F : ℤ → X → X} :
    IsUniformlyPullbackDissipative I U F ↔
      ∃ 𝒜 : Set (ℤ × X), IsUniformlyPullbackAbsorbing I U F 𝒜 := by rfl

end PullbackDefs

/-! ### Forward convergence, limit sets, and attractors (Section 4) -/

section ForwardTopDefs

variable {X : Type*} [TopologicalSpace X]

/-- Forward limit set fibre $\Omega_{\mathcal{A}}(\tau) :=
\bigcap_{s \ge 0} \overline{\bigcup_{t \ge s} \varphi(\tau + t; \tau, \mathcal{A}(\tau))}$. -/
def forwardFibreLimitSet (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) (τ : ℤ) : Set X :=
  ⋂ s : ℕ, closure (⋃ t ≥ s, genSol F (τ + (t : ℕ)) τ '' nonautFibre 𝒜 τ)

lemma forwardFibreLimitSet_def (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) (τ : ℤ) :
    forwardFibreLimitSet F 𝒜 τ =
      ⋂ s : ℕ, closure (⋃ t ≥ s, genSol F (τ + (t : ℕ)) τ '' nonautFibre 𝒜 τ) := by rfl

/-- Intersection $\omega_{\mathcal{A}}^- :=
\bigcap_{\tau \in \mathbb{I}} \Omega_{\mathcal{A}}(\tau)$ of all forward limit fibres. -/
def forwardOmegaMinus (I : Set ℤ) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) : Set X :=
  ⋂ τ ∈ I, forwardFibreLimitSet F 𝒜 τ

lemma forwardOmegaMinus_def (I : Set ℤ) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) :
    forwardOmegaMinus I F 𝒜 = ⋂ τ ∈ I, forwardFibreLimitSet F 𝒜 τ := by rfl

/-- Forward $\omega$-limit set $\omega_{\mathcal{A}}^+ := \overline{\bigcup_{\tau \in \mathbb{I}}
\Omega_{\mathcal{A}}(\tau)}$. -/
def forwardOmegaPlus (I : Set ℤ) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) : Set X :=
  closure (⋃ τ ∈ I, forwardFibreLimitSet F 𝒜 τ)

lemma forwardOmegaPlus_def (I : Set ℤ) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) :
    forwardOmegaPlus I F 𝒜 = closure (⋃ τ ∈ I, forwardFibreLimitSet F 𝒜 τ) := by rfl

/-- Forward $\omega$-limit set $\omega_{\mathcal{A}}^\star := \bigcap_{\tau \in \mathbb{Z}}
\overline{\bigcup_{s \ge 0} \varphi(\tau + s; \tau, \mathcal{A}^\star(\tau))}$ starting in
$\mathcal{A}^\star$. -/
def forwardStarOmega (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) : Set X :=
  ⋂ τ : ℤ, closure (⋃ s : ℕ, genSol F (τ + s) τ '' pullbackCoreFibre F 𝒜 τ)

lemma forwardStarOmega_def (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) :
    forwardStarOmega F 𝒜 =
      ⋂ τ : ℤ, closure (⋃ s : ℕ, genSol F (τ + s) τ '' pullbackCoreFibre F 𝒜 τ) := by rfl

end ForwardTopDefs

section ForwardDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- $K \subseteq X$ forward attracts a fibre $D \subseteq X$ from initial time
$\tau \in \mathbb{Z}$, formulated via `Metric.hausdorffESemidist` so $K = \emptyset$ cannot
vacuously attract $D \neq \emptyset$. -/
def ForwardAttractsFrom (F : ℤ → X → X) (τ : ℤ) (D K : Set X) : Prop :=
  Tendsto (fun s : ℕ ↦ Metric.hausdorffESemidist (genSol F (τ + s) τ '' D) K) atTop (𝓝 0)

lemma forwardAttractsFrom_def (F : ℤ → X → X) (τ : ℤ) (D K : Set X) :
    ForwardAttractsFrom F τ D K =
      Tendsto (fun s : ℕ ↦ Metric.hausdorffESemidist (genSol F (τ + s) τ '' D) K)
        atTop (𝓝 0) := by rfl

@[simp]
lemma forwardAttractsFrom_iff {F : ℤ → X → X} {τ : ℤ} {D K : Set X} :
    ForwardAttractsFrom F τ D K ↔
      Tendsto (fun s : ℕ ↦ Metric.hausdorffESemidist (genSol F (τ + s) τ '' D) K)
        atTop (𝓝 0) := by rfl

/-- $\mathcal{A}$-asymptotic compactness with compact set $K \subseteq U$: $K$ is compact,
$K \subseteq U$, and $K$ forward attracts $\mathcal{A}(\tau)$ for every $\tau \in \mathbb{I}$. -/
def IsForwardAsymptoticallyCompactWith (I : Set ℤ) (U : Set X) (F : ℤ → X → X)
    (𝒜 : Set (ℤ × X)) (K : Set X) : Prop :=
  K ⊆ U ∧ IsCompact K ∧ ∀ τ ∈ I, ForwardAttractsFrom F τ (nonautFibre 𝒜 τ) K

lemma isForwardAsymptoticallyCompactWith_def (I : Set ℤ) (U : Set X) (F : ℤ → X → X)
    (𝒜 : Set (ℤ × X)) (K : Set X) :
    IsForwardAsymptoticallyCompactWith I U F 𝒜 K =
      (K ⊆ U ∧ IsCompact K ∧ ∀ τ ∈ I, ForwardAttractsFrom F τ (nonautFibre 𝒜 τ) K) := by rfl

@[simp]
lemma isForwardAsymptoticallyCompactWith_iff {I : Set ℤ} {U : Set X} {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} {K : Set X} :
    IsForwardAsymptoticallyCompactWith I U F 𝒜 K ↔
      K ⊆ U ∧ IsCompact K ∧ ∀ τ ∈ I, ForwardAttractsFrom F τ (nonautFibre 𝒜 τ) K := by rfl

/-- $\mathcal{A}$-asymptotic compactness: existence of a compact $K \subseteq U$ forward attracting
each fibre $\mathcal{A}(\tau)$. -/
def IsForwardAsymptoticallyCompact (I : Set ℤ) (U : Set X) (F : ℤ → X → X)
    (𝒜 : Set (ℤ × X)) : Prop :=
  ∃ K : Set X, IsForwardAsymptoticallyCompactWith I U F 𝒜 K

lemma isForwardAsymptoticallyCompact_def (I : Set ℤ) (U : Set X) (F : ℤ → X → X)
    (𝒜 : Set (ℤ × X)) :
    IsForwardAsymptoticallyCompact I U F 𝒜 =
      ∃ K : Set X, IsForwardAsymptoticallyCompactWith I U F 𝒜 K := by rfl

@[simp]
lemma isForwardAsymptoticallyCompact_iff {I : Set ℤ} {U : Set X} {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} :
    IsForwardAsymptoticallyCompact I U F 𝒜 ↔
      ∃ K : Set X, IsForwardAsymptoticallyCompactWith I U F 𝒜 K := by rfl

/-- Strong $\mathcal{A}$-asymptotic compactness with compact set $K \subseteq U$: for every
sequence $(s_n, \tau_n)$ in $\mathbb{N}_{>0} \times \mathbb{I}$ with $s_n \to \infty$ and
$\tau_n \to \infty$,
$\mathrm{dist}(\varphi(\tau_n + s_n; \tau_n, \mathcal{A}(\tau_n)), K) \to 0$. -/
def IsStronglyForwardAsymptoticallyCompactWith (I : Set ℤ) (U : Set X) (F : ℤ → X → X)
    (𝒜 : Set (ℤ × X)) (K : Set X) : Prop :=
  K ⊆ U ∧ IsCompact K ∧
    ∀ (s : ℕ → ℕ) (τ : ℕ → ℤ), (∀ n, 0 < s n) → (∀ n, τ n ∈ I) →
      Tendsto s atTop atTop → Tendsto τ atTop atTop →
        Tendsto (fun n ↦ Metric.hausdorffESemidist
          (genSol F (τ n + s n) (τ n) '' nonautFibre 𝒜 (τ n)) K) atTop (𝓝 0)

lemma isStronglyForwardAsymptoticallyCompactWith_def (I : Set ℤ) (U : Set X) (F : ℤ → X → X)
    (𝒜 : Set (ℤ × X)) (K : Set X) :
    IsStronglyForwardAsymptoticallyCompactWith I U F 𝒜 K =
      (K ⊆ U ∧ IsCompact K ∧
        ∀ (s : ℕ → ℕ) (τ : ℕ → ℤ), (∀ n, 0 < s n) → (∀ n, τ n ∈ I) →
          Tendsto s atTop atTop → Tendsto τ atTop atTop →
            Tendsto (fun n ↦ Metric.hausdorffESemidist
              (genSol F (τ n + s n) (τ n) '' nonautFibre 𝒜 (τ n)) K) atTop (𝓝 0)) := by rfl

@[simp]
lemma isStronglyForwardAsymptoticallyCompactWith_iff {I : Set ℤ} {U : Set X} {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} {K : Set X} :
    IsStronglyForwardAsymptoticallyCompactWith I U F 𝒜 K ↔
      K ⊆ U ∧ IsCompact K ∧
        ∀ (s : ℕ → ℕ) (τ : ℕ → ℤ), (∀ n, 0 < s n) → (∀ n, τ n ∈ I) →
          Tendsto s atTop atTop → Tendsto τ atTop atTop →
            Tendsto (fun n ↦ Metric.hausdorffESemidist
              (genSol F (τ n + s n) (τ n) '' nonautFibre 𝒜 (τ n)) K) atTop (𝓝 0) := by rfl

/-- Strong $\mathcal{A}$-asymptotic compactness: existence of a compact $K \subseteq U$ satisfying
`IsStronglyForwardAsymptoticallyCompactWith`. -/
def IsStronglyForwardAsymptoticallyCompact (I : Set ℤ) (U : Set X) (F : ℤ → X → X)
    (𝒜 : Set (ℤ × X)) : Prop :=
  ∃ K : Set X, IsStronglyForwardAsymptoticallyCompactWith I U F 𝒜 K

lemma isStronglyForwardAsymptoticallyCompact_def (I : Set ℤ) (U : Set X) (F : ℤ → X → X)
    (𝒜 : Set (ℤ × X)) :
    IsStronglyForwardAsymptoticallyCompact I U F 𝒜 =
      ∃ K : Set X, IsStronglyForwardAsymptoticallyCompactWith I U F 𝒜 K := by rfl

@[simp]
lemma isStronglyForwardAsymptoticallyCompact_iff {I : Set ℤ} {U : Set X} {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} :
    IsStronglyForwardAsymptoticallyCompact I U F 𝒜 ↔
      ∃ K : Set X, IsStronglyForwardAsymptoticallyCompactWith I U F 𝒜 K := by rfl

/-- Asymptotic positive invariance of a set $M \subseteq X$: for every strictly decreasing positive
sequence $\varepsilon_n \searrow 0$, there exists a strictly increasing sequence
$T_n \nearrow \infty$ in $\mathbb{I}$ such that
$\varphi(\tau + s; \tau, M) \subseteq B_{\varepsilon_n}(M)$ (`Metric.thickening (ε n) M`) for all
$\tau \in \mathbb{I}$ with $T_n \le \tau$ and all $s \in \mathbb{N}$. -/
def IsAsymptoticallyPosInvariant (I : Set ℤ) (F : ℤ → X → X) (M : Set X) : Prop :=
  ∀ ε : ℕ → ℝ, StrictAnti ε → (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
    ∃ T : ℕ → ℤ, StrictMono T ∧ (∀ n, T n ∈ I) ∧ Tendsto T atTop atTop ∧
      ∀ n, ∀ τ ∈ I, T n ≤ τ → ∀ s : ℕ,
        genSol F (τ + s) τ '' M ⊆ Metric.thickening (ε n) M

lemma isAsymptoticallyPosInvariant_def (I : Set ℤ) (F : ℤ → X → X) (M : Set X) :
    IsAsymptoticallyPosInvariant I F M =
      (∀ ε : ℕ → ℝ, StrictAnti ε → (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
        ∃ T : ℕ → ℤ, StrictMono T ∧ (∀ n, T n ∈ I) ∧ Tendsto T atTop atTop ∧
          ∀ n, ∀ τ ∈ I, T n ≤ τ → ∀ s : ℕ,
            genSol F (τ + s) τ '' M ⊆ Metric.thickening (ε n) M) := by rfl

@[simp]
lemma isAsymptoticallyPosInvariant_iff {I : Set ℤ} {F : ℤ → X → X} {M : Set X} :
    IsAsymptoticallyPosInvariant I F M ↔
      ∀ ε : ℕ → ℝ, StrictAnti ε → (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
        ∃ T : ℕ → ℤ, StrictMono T ∧ (∀ n, T n ∈ I) ∧ Tendsto T atTop atTop ∧
          ∀ n, ∀ τ ∈ I, T n ≤ τ → ∀ s : ℕ,
            genSol F (τ + s) τ '' M ⊆ Metric.thickening (ε n) M := by rfl

/-- Asymptotic negative invariance of a set $M \subseteq X$: for all $u \in M$, $\varepsilon > 0$,
$T \in \mathbb{N}_{>0}$, and $\tau \in \mathbb{I}$, there exist $s^\ast \in \mathbb{Z}$ with
$\tau + s^\ast \in \mathbb{I}$, $\tau + s^\ast - T \in \mathbb{I}$ and $u_\varepsilon^\ast \in M$
such that $d(\varphi(\tau + s^\ast; \tau + s^\ast - T, u_\varepsilon^\ast), u) < \varepsilon$. -/
def IsAsymptoticallyNegInvariant (I : Set ℤ) (F : ℤ → X → X) (M : Set X) : Prop :=
  ∀ u ∈ M, ∀ ε : ℝ, 0 < ε → ∀ T : ℕ, 0 < T → ∀ τ ∈ I,
    ∃ sStar : ℤ, τ + sStar ∈ I ∧ τ + sStar - T ∈ I ∧
      ∃ uStar ∈ M, dist (genSol F (τ + sStar) (τ + sStar - T) uStar) u < ε

lemma isAsymptoticallyNegInvariant_def (I : Set ℤ) (F : ℤ → X → X) (M : Set X) :
    IsAsymptoticallyNegInvariant I F M =
      (∀ u ∈ M, ∀ ε : ℝ, 0 < ε → ∀ T : ℕ, 0 < T → ∀ τ ∈ I,
        ∃ sStar : ℤ, τ + sStar ∈ I ∧ τ + sStar - T ∈ I ∧
          ∃ uStar ∈ M, dist (genSol F (τ + sStar) (τ + sStar - T) uStar) u < ε) := by rfl

@[simp]
lemma isAsymptoticallyNegInvariant_iff {I : Set ℤ} {F : ℤ → X → X} {M : Set X} :
    IsAsymptoticallyNegInvariant I F M ↔
      ∀ u ∈ M, ∀ ε : ℝ, 0 < ε → ∀ T : ℕ, 0 < T → ∀ τ ∈ I,
        ∃ sStar : ℤ, τ + sStar ∈ I ∧ τ + sStar - T ∈ I ∧
          ∃ uStar ∈ M, dist (genSol F (τ + sStar) (τ + sStar - T) uStar) u < ε := by rfl

/-- Autonomous bounded absorbing set $A \subseteq U$ for $u_{t+1} = f(u_t)$ on $U$. -/
def IsAutonomousAbsorbingOn (U : Set X) (f : X → X) (A : Set X) : Prop :=
  A ⊆ U ∧ IsBounded A ∧
    ∀ B ⊆ U, IsBounded B → ∃ S : ℕ, ∀ s ≥ S, f^[s] '' B ⊆ A

lemma isAutonomousAbsorbingOn_def (U : Set X) (f : X → X) (A : Set X) :
    IsAutonomousAbsorbingOn U f A =
      (A ⊆ U ∧ IsBounded A ∧
        ∀ B ⊆ U, IsBounded B → ∃ S : ℕ, ∀ s ≥ S, f^[s] '' B ⊆ A) := by rfl

@[simp]
lemma isAutonomousAbsorbingOn_iff {U : Set X} {f : X → X} {A : Set X} :
    IsAutonomousAbsorbingOn U f A ↔
      A ⊆ U ∧ IsBounded A ∧
        ∀ B ⊆ U, IsBounded B → ∃ S : ℕ, ∀ s ≥ S, f^[s] '' B ⊆ A := by rfl

/-- Global attractor $A^\ast \subseteq U$ of an autonomous difference equation $u_{t+1} = f(u_t)$
on $U$: nonempty, compact, invariant ($f(A^\ast) = A^\ast$), attracting all bounded subsets of
$U$. -/
def IsGlobalAttractorOn (U : Set X) (f : X → X) (Astar : Set X) : Prop :=
  Astar ⊆ U ∧ Astar.Nonempty ∧ IsCompact Astar ∧ f '' Astar = Astar ∧
    ∀ B ⊆ U, IsBounded B →
      Tendsto (fun s : ℕ ↦ Metric.hausdorffESemidist (f^[s] '' B) Astar) atTop (𝓝 0)

lemma isGlobalAttractorOn_def (U : Set X) (f : X → X) (Astar : Set X) :
    IsGlobalAttractorOn U f Astar =
      (Astar ⊆ U ∧ Astar.Nonempty ∧ IsCompact Astar ∧ f '' Astar = Astar ∧
        ∀ B ⊆ U, IsBounded B →
          Tendsto (fun s : ℕ ↦ Metric.hausdorffESemidist (f^[s] '' B) Astar) atTop (𝓝 0)) := by rfl

@[simp]
lemma isGlobalAttractorOn_iff {U : Set X} {f : X → X} {Astar : Set X} :
    IsGlobalAttractorOn U f Astar ↔
      Astar ⊆ U ∧ Astar.Nonempty ∧ IsCompact Astar ∧ f '' Astar = Astar ∧
        ∀ B ⊆ U, IsBounded B →
          Tendsto (fun s : ℕ ↦ Metric.hausdorffESemidist (f^[s] '' B) Astar) atTop (𝓝 0) := by rfl

/-- $\mathcal{K}$ forward attracts $\mathcal{B}$ on $\mathbb{I}$:
$\lim_{s \to \infty} \mathrm{dist}(\varphi(\tau + s; \tau, \mathcal{B}(\tau)),
\mathcal{K}(\tau + s)) = 0$ for all $\tau \in \mathbb{I}$. -/
def ForwardAttractsNonaut (I : Set ℤ) (F : ℤ → X → X) (𝒦 ℬ : Set (ℤ × X)) : Prop :=
  ∀ τ ∈ I, Tendsto (fun s : ℕ ↦
    Metric.hausdorffESemidist (genSol F (τ + s) τ '' nonautFibre ℬ τ) (nonautFibre 𝒦 (τ + s)))
    atTop (𝓝 0)

lemma forwardAttractsNonaut_def (I : Set ℤ) (F : ℤ → X → X) (𝒦 ℬ : Set (ℤ × X)) :
    ForwardAttractsNonaut I F 𝒦 ℬ = ∀ τ ∈ I, Tendsto (fun s : ℕ ↦
      Metric.hausdorffESemidist (genSol F (τ + s) τ '' nonautFibre ℬ τ) (nonautFibre 𝒦 (τ + s)))
      atTop (𝓝 0) := by rfl

@[simp]
lemma forwardAttractsNonaut_iff {I : Set ℤ} {F : ℤ → X → X} {𝒦 ℬ : Set (ℤ × X)} :
    ForwardAttractsNonaut I F 𝒦 ℬ ↔ ∀ τ ∈ I, Tendsto (fun s : ℕ ↦
      Metric.hausdorffESemidist (genSol F (τ + s) τ '' nonautFibre ℬ τ) (nonautFibre 𝒦 (τ + s)))
      atTop (𝓝 0) := by rfl

/-- Forward attractor $\mathcal{A}^+ \subseteq \mathbb{I} \times U$: nonempty, compact, invariant
nonautonomous set forward attracting every bounded subset
$\mathcal{B} \subseteq \mathbb{I} \times U$. -/
def IsForwardAttractor (I : Set ℤ) (U : Set X) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) : Prop :=
  𝒜 ⊆ I ×ˢ U ∧ IsFibreNonempty I 𝒜 ∧ IsFibreCompact I 𝒜 ∧ IsInvariant I F 𝒜 ∧
    ∀ ℬ ⊆ I ×ˢ U, IsBoundedNonaut I ℬ → ForwardAttractsNonaut I F 𝒜 ℬ

lemma isForwardAttractor_def (I : Set ℤ) (U : Set X) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) :
    IsForwardAttractor I U F 𝒜 =
      (𝒜 ⊆ I ×ˢ U ∧ IsFibreNonempty I 𝒜 ∧ IsFibreCompact I 𝒜 ∧ IsInvariant I F 𝒜 ∧
        ∀ ℬ ⊆ I ×ˢ U, IsBoundedNonaut I ℬ → ForwardAttractsNonaut I F 𝒜 ℬ) := by rfl

@[simp]
lemma isForwardAttractor_iff {I : Set ℤ} {U : Set X} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} :
    IsForwardAttractor I U F 𝒜 ↔
      𝒜 ⊆ I ×ˢ U ∧ IsFibreNonempty I 𝒜 ∧ IsFibreCompact I 𝒜 ∧ IsInvariant I F 𝒜 ∧
        ∀ ℬ ⊆ I ×ˢ U, IsBoundedNonaut I ℬ → ForwardAttractsNonaut I F 𝒜 ℬ := by rfl

/-- Forward absorbing set $\mathcal{A} \subseteq \mathbb{I} \times U$: bounded nonautonomous set
such that for every $\tau \in \mathbb{I}$ and bounded $\mathcal{B} \subseteq \mathbb{I} \times U$
there exists $S \in \mathbb{N}_{>0}$ with $\varphi(\tau + s; \tau, \mathcal{B}(\tau)) \subseteq
\mathcal{A}(\tau + s)$ for all $s \ge S$. -/
def IsForwardAbsorbing (I : Set ℤ) (U : Set X) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) : Prop :=
  𝒜 ⊆ I ×ˢ U ∧ IsBoundedNonaut I 𝒜 ∧
    ∀ τ ∈ I, ∀ ℬ ⊆ I ×ˢ U, IsBoundedNonaut I ℬ →
      ∃ S : ℕ, 0 < S ∧ ∀ s ≥ S,
        genSol F (τ + s) τ '' nonautFibre ℬ τ ⊆ nonautFibre 𝒜 (τ + s)

lemma isForwardAbsorbing_def (I : Set ℤ) (U : Set X) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) :
    IsForwardAbsorbing I U F 𝒜 =
      (𝒜 ⊆ I ×ˢ U ∧ IsBoundedNonaut I 𝒜 ∧
        ∀ τ ∈ I, ∀ ℬ ⊆ I ×ˢ U, IsBoundedNonaut I ℬ →
          ∃ S : ℕ, 0 < S ∧ ∀ s ≥ S,
            genSol F (τ + s) τ '' nonautFibre ℬ τ ⊆ nonautFibre 𝒜 (τ + s)) := by rfl

@[simp]
lemma isForwardAbsorbing_iff {I : Set ℤ} {U : Set X} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} :
    IsForwardAbsorbing I U F 𝒜 ↔
      𝒜 ⊆ I ×ˢ U ∧ IsBoundedNonaut I 𝒜 ∧
        ∀ τ ∈ I, ∀ ℬ ⊆ I ×ˢ U, IsBoundedNonaut I ℬ →
          ∃ S : ℕ, 0 < S ∧ ∀ s ≥ S,
            genSol F (τ + s) τ '' nonautFibre ℬ τ ⊆ nonautFibre 𝒜 (τ + s) := by rfl

/-- Forward dissipativity: existence of a bounded forward absorbing set. -/
def IsForwardDissipative (I : Set ℤ) (U : Set X) (F : ℤ → X → X) : Prop :=
  ∃ 𝒜 : Set (ℤ × X), IsForwardAbsorbing I U F 𝒜

lemma isForwardDissipative_def (I : Set ℤ) (U : Set X) (F : ℤ → X → X) :
    IsForwardDissipative I U F = ∃ 𝒜 : Set (ℤ × X), IsForwardAbsorbing I U F 𝒜 := by rfl

@[simp]
lemma isForwardDissipative_iff {I : Set ℤ} {U : Set X} {F : ℤ → X → X} :
    IsForwardDissipative I U F ↔ ∃ 𝒜 : Set (ℤ × X), IsForwardAbsorbing I U F 𝒜 := by rfl

end ForwardDefs

end Papers.arxiv_2205_05556

end
