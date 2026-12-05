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

public import PaperLib.Dynamics.InfiniteDimensional.KuratowskiMeasure
public import PaperLib.Dynamics.Semigroup.HausdorffSemidistance
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Core Process, Set-Contraction, and Nonautonomous Set Definitions

Foundational definitions and process identities for `arXiv:2205.05556v1` (*Forward and Pullback
Dynamics of Nonautonomous Integrodifference Equations: Basic Constructions*), formalized under
standard Lean axioms on canonical `Mathlib` and `PaperLib` metric and Kuratowski noncompactness
carriers.

## Main declarations

* `Papers.arxiv_2205_05556.IsDiscreteInterval`, `Papers.arxiv_2205_05556.stepSet`,
  `Papers.arxiv_2205_05556.IsUnboundedBelow`, `Papers.arxiv_2205_05556.IsUnboundedAbove`:
  discrete integer intervals $\mathbb{I} \subseteq \mathbb{Z}$ and step domains $\mathbb{I}'$.
* `Papers.arxiv_2205_05556.HasDarboWith`, `Papers.arxiv_2205_05556.HasDarboCondition`,
  `Papers.arxiv_2205_05556.darboConst`, `Papers.arxiv_2205_05556.IsCompletelyContinuousOn`:
  Darbo set-contraction constants on `Metric.kuratowskiMeasure` and completely continuous maps.
* `Papers.arxiv_2205_05556.extDomain`, `Papers.arxiv_2205_05556.nonautFibre`,
  `Papers.arxiv_2205_05556.IsFibreNonempty`, `Papers.arxiv_2205_05556.IsFibreClosed`,
  `Papers.arxiv_2205_05556.IsFibreCompact`, `Papers.arxiv_2205_05556.IsBoundedNonaut`:
  extended state spaces $\mathcal{U}$ and nonautonomous sets $\mathcal{A} \subseteq \mathcal{U}$.
* `Papers.arxiv_2205_05556.IsForwardSolution`, `Papers.arxiv_2205_05556.IsEntireSolution`,
  `Papers.arxiv_2205_05556.genSol`, `Papers.arxiv_2205_05556.genSol_process`,
  `Papers.arxiv_2205_05556.IsPosInvariant`, `Papers.arxiv_2205_05556.IsNegInvariant`,
  `Papers.arxiv_2205_05556.IsInvariant`: solutions, discrete process $\varphi(t; \tau, u)$, and
  invariance of nonautonomous sets.

## Source correspondence

* `ForwardPullbackDynamics.tex`:
  * Notation (L146–173) & Section 2 (`sec2`, L176–220): `IsDiscreteInterval`, `stepSet`,
    `HasDarboWith`, `darboConst`, `IsCompletelyContinuousOn`, `nonautFibre`, `IsBoundedNonaut`,
    `IsForwardSolution`, `IsEntireSolution`, `genSol`,
    `genSol_process`, `genSol_periodic`, `IsPosInvariant`,
    `IsNegInvariant`, `IsInvariant`, `IsPeriodicNonaut`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for downstream statement analyses.
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology
open scoped NNReal ENNReal

/-! ### Discrete intervals -/

/-- A discrete interval $\mathbb{I} \subseteq \mathbb{Z}$ is a nonempty order-connected subset of
the integers (the intersection of a nonempty real interval with $\mathbb{Z}$). -/
def IsDiscreteInterval (I : Set ℤ) : Prop :=
  I.Nonempty ∧ I.OrdConnected

lemma isDiscreteInterval_def (I : Set ℤ) :
    IsDiscreteInterval I = (I.Nonempty ∧ I.OrdConnected) := by rfl

@[simp]
lemma isDiscreteInterval_iff {I : Set ℤ} :
    IsDiscreteInterval I ↔ I.Nonempty ∧ I.OrdConnected := by rfl

/-- The step domain $\mathbb{I}' := \{t \in \mathbb{I} : t + 1 \in \mathbb{I}\}$. -/
def stepSet (I : Set ℤ) : Set ℤ :=
  {t ∈ I | t + 1 ∈ I}

lemma stepSet_def (I : Set ℤ) : stepSet I = {t ∈ I | t + 1 ∈ I} := by rfl

@[simp]
lemma mem_stepSet_iff {I : Set ℤ} {t : ℤ} : t ∈ stepSet I ↔ t ∈ I ∧ t + 1 ∈ I := by rfl

/-- A discrete interval $\mathbb{I}$ is unbounded below if it contains arbitrarily small
integers. -/
def IsUnboundedBelow (I : Set ℤ) : Prop :=
  ∀ m : ℤ, ∃ t ∈ I, t ≤ m

lemma isUnboundedBelow_def (I : Set ℤ) :
    IsUnboundedBelow I = ∀ m : ℤ, ∃ t ∈ I, t ≤ m := by rfl

@[simp]
lemma isUnboundedBelow_iff {I : Set ℤ} :
    IsUnboundedBelow I ↔ ∀ m : ℤ, ∃ t ∈ I, t ≤ m := by rfl

/-- A discrete interval $\mathbb{I}$ is unbounded above if it contains arbitrarily large
integers. -/
def IsUnboundedAbove (I : Set ℤ) : Prop :=
  ∀ m : ℤ, ∃ t ∈ I, m ≤ t

lemma isUnboundedAbove_def (I : Set ℤ) :
    IsUnboundedAbove I = ∀ m : ℤ, ∃ t ∈ I, m ≤ t := by rfl

@[simp]
lemma isUnboundedAbove_iff {I : Set ℤ} :
    IsUnboundedAbove I ↔ ∀ m : ℤ, ∃ t ∈ I, m ≤ t := by rfl

lemma IsDiscreteInterval.mem_of_le_of_le {I : Set ℤ} (hI : IsDiscreteInterval I) {a b c : ℤ}
    (ha : a ∈ I) (hc : c ∈ I) (hab : a ≤ b) (hbc : b ≤ c) : b ∈ I :=
  hI.2.out ha hc ⟨hab, hbc⟩

lemma IsDiscreteInterval.mem_stepSet_of_lt {I : Set ℤ} (hI : IsDiscreteInterval I) {a s b : ℤ}
    (ha : a ∈ I) (hb : b ∈ I) (has : a ≤ s) (hsb : s < b) : s ∈ stepSet I :=
  ⟨hI.mem_of_le_of_le ha hb has hsb.le, hI.mem_of_le_of_le ha hb (by omega) (by omega)⟩

lemma IsDiscreteInterval.sub_nat_mem {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {τ : ℤ} (hτ : τ ∈ I) (s : ℕ) : τ - s ∈ I := by
  obtain ⟨t₀, ht₀, hle⟩ := hbot (τ - s)
  exact hI.mem_of_le_of_le ht₀ hτ hle (by omega)

lemma IsDiscreteInterval.add_nat_mem {I : Set ℤ} (hI : IsDiscreteInterval I)
    (htop : IsUnboundedAbove I) {τ : ℤ} (hτ : τ ∈ I) (s : ℕ) : τ + s ∈ I := by
  obtain ⟨t₁, ht₁, hge⟩ := htop (τ + s)
  exact hI.mem_of_le_of_le hτ ht₁ (by omega) hge

/-- The standard non-negative integer interval $\mathbb{N}_0 := \{t \in \mathbb{Z} : 0 \le t\}$. -/
def natZeroInterval : Set ℤ := Set.Ici 0

lemma natZeroInterval_def : natZeroInterval = Set.Ici 0 := by rfl

@[simp]
lemma mem_natZeroInterval_iff {t : ℤ} : t ∈ natZeroInterval ↔ 0 ≤ t := by rfl

lemma isDiscreteInterval_natZeroInterval : IsDiscreteInterval natZeroInterval :=
  ⟨⟨0, by simp⟩, Set.ordConnected_Ici⟩

lemma isUnboundedAbove_natZeroInterval : IsUnboundedAbove natZeroInterval :=
  fun m ↦ ⟨max 0 m, by simp, le_max_right 0 m⟩

lemma isDiscreteInterval_univ : IsDiscreteInterval (Set.univ : Set ℤ) :=
  ⟨⟨0, trivial⟩, Set.ordConnected_univ⟩

lemma isUnboundedBelow_univ : IsUnboundedBelow (Set.univ : Set ℤ) :=
  fun m ↦ ⟨m, trivial, le_rfl⟩

lemma isUnboundedAbove_univ : IsUnboundedAbove (Set.univ : Set ℤ) :=
  fun m ↦ ⟨m, trivial, le_rfl⟩

/-! ### Darbo condition and complete continuity -/

section MetricDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- A mapping $F$ on a domain $D \subseteq X$ is bounded on $D$ if it maps bounded subsets of $D$
to bounded sets. -/
def MapsBoundedOn (F : X → X) (D : Set X) : Prop :=
  ∀ B ⊆ D, IsBounded B → IsBounded (F '' B)

lemma mapsBoundedOn_def (F : X → X) (D : Set X) :
    MapsBoundedOn F D = ∀ B ⊆ D, IsBounded B → IsBounded (F '' B) := by rfl

@[simp]
lemma mapsBoundedOn_iff {F : X → X} {D : Set X} :
    MapsBoundedOn F D ↔ ∀ B ⊆ D, IsBounded B → IsBounded (F '' B) := by rfl

/-- A mapping $F$ on $D \subseteq X$ is globally bounded on $D$ if $F(D)$ is bounded. -/
def IsGloballyBoundedOn (F : X → X) (D : Set X) : Prop :=
  IsBounded (F '' D)

lemma isGloballyBoundedOn_def (F : X → X) (D : Set X) :
    IsGloballyBoundedOn F D = IsBounded (F '' D) := by rfl

@[simp]
lemma isGloballyBoundedOn_iff {F : X → X} {D : Set X} :
    IsGloballyBoundedOn F D ↔ IsBounded (F '' D) := by rfl

/-- $F$ satisfies a Darbo condition with constant $k \ge 0$ on $D \subseteq X$ if $F$ maps bounded
subsets of $D$ to bounded sets and $\chi(F(B)) \le k \chi(B)$ for all bounded $B \subseteq D$. -/
def HasDarboWith (F : X → X) (D : Set X) (k : ℝ) : Prop :=
  MapsBoundedOn F D ∧ 0 ≤ k ∧
    ∀ B ⊆ D, IsBounded B → Metric.kuratowskiMeasure (F '' B) ≤ k * Metric.kuratowskiMeasure B

lemma hasDarboWith_def (F : X → X) (D : Set X) (k : ℝ) :
    HasDarboWith F D k = (MapsBoundedOn F D ∧ 0 ≤ k ∧
      ∀ B ⊆ D, IsBounded B →
        Metric.kuratowskiMeasure (F '' B) ≤ k * Metric.kuratowskiMeasure B) := by rfl

@[simp]
lemma hasDarboWith_iff {F : X → X} {D : Set X} {k : ℝ} :
    HasDarboWith F D k ↔ MapsBoundedOn F D ∧ 0 ≤ k ∧
      ∀ B ⊆ D, IsBounded B →
        Metric.kuratowskiMeasure (F '' B) ≤ k * Metric.kuratowskiMeasure B := by rfl

/-- $F$ satisfies a Darbo condition on $D \subseteq X$ if `HasDarboWith F D k` holds for some
$k$. -/
def HasDarboCondition (F : X → X) (D : Set X) : Prop :=
  ∃ k : ℝ, HasDarboWith F D k

lemma hasDarboCondition_def (F : X → X) (D : Set X) :
    HasDarboCondition F D = ∃ k : ℝ, HasDarboWith F D k := by rfl

@[simp]
lemma hasDarboCondition_iff {F : X → X} {D : Set X} :
    HasDarboCondition F D ↔ ∃ k : ℝ, HasDarboWith F D k := by rfl

/-- The Darbo constant $\mathrm{dar}(F) \in [0, \infty)$ of $F$ on $D \subseteq X$, defined as the
infimum of all valid Darbo constants $k \ge 0$ on $D$. -/
noncomputable def darboConst (F : X → X) (D : Set X) : ℝ :=
  sInf {k : ℝ | HasDarboWith F D k}

lemma darboConst_def (F : X → X) (D : Set X) :
    darboConst F D = sInf {k : ℝ | HasDarboWith F D k} := by rfl

lemma darboConst_nonneg (F : X → X) (D : Set X) : 0 ≤ darboConst F D :=
  Real.sInf_nonneg fun _ hk ↦ hk.2.1

/-- A mapping $F$ is completely continuous on $D \subseteq X$ if it is bounded on $D$, continuous
on $D$, and satisfies the Darbo condition with constant $0$ (equivalently $\mathrm{dar}(F) = 0$). -/
def IsCompletelyContinuousOn (F : X → X) (D : Set X) : Prop :=
  ContinuousOn F D ∧ HasDarboWith F D 0

lemma isCompletelyContinuousOn_def (F : X → X) (D : Set X) :
    IsCompletelyContinuousOn F D = (ContinuousOn F D ∧ HasDarboWith F D 0) := by rfl

@[simp]
lemma isCompletelyContinuousOn_iff {F : X → X} {D : Set X} :
    IsCompletelyContinuousOn F D ↔ ContinuousOn F D ∧ HasDarboWith F D 0 := by rfl

end MetricDefs

/-! ### Extended state space, nonautonomous sets, and general solution -/

section ProcessDefs

variable {X : Type*}

/-- Extended state space $\mathcal{U} := \{(t, u) \in \mathbb{I} \times X : u \in U_t\}$. -/
def extDomain (I : Set ℤ) (U : ℤ → Set X) : Set (ℤ × X) :=
  {p : ℤ × X | p.1 ∈ I ∧ p.2 ∈ U p.1}

lemma extDomain_def (I : Set ℤ) (U : ℤ → Set X) :
    extDomain I U = {p : ℤ × X | p.1 ∈ I ∧ p.2 ∈ U p.1} := by rfl

@[simp]
lemma mem_extDomain_iff {I : Set ℤ} {U : ℤ → Set X} {t : ℤ} {u : X} :
    (t, u) ∈ extDomain I U ↔ t ∈ I ∧ u ∈ U t := by rfl

/-- The $t$-fibre $\mathcal{A}(t) := \{x \in X : (t, x) \in \mathcal{A}\}$ of a nonautonomous set
$\mathcal{A} \subseteq \mathbb{Z} \times X$. -/
def nonautFibre (𝒜 : Set (ℤ × X)) (t : ℤ) : Set X :=
  {x : X | (t, x) ∈ 𝒜}

lemma nonautFibre_def (𝒜 : Set (ℤ × X)) (t : ℤ) :
    nonautFibre 𝒜 t = {x : X | (t, x) ∈ 𝒜} := by rfl

@[simp]
lemma mem_nonautFibre_iff {𝒜 : Set (ℤ × X)} {t : ℤ} {x : X} :
    x ∈ nonautFibre 𝒜 t ↔ (t, x) ∈ 𝒜 := by rfl

@[simp]
lemma nonautFibre_extDomain {I : Set ℤ} {U : ℤ → Set X} {t : ℤ} (ht : t ∈ I) :
    nonautFibre (extDomain I U) t = U t := by
  ext x; simp [ht]

@[simp]
lemma nonautFibre_prod {I : Set ℤ} {A : Set X} {t : ℤ} (ht : t ∈ I) :
    nonautFibre (I ×ˢ A) t = A := by
  ext x; simp [ht]

lemma nonautFibre_mono {𝒜 ℬ : Set (ℤ × X)} (h : 𝒜 ⊆ ℬ) (t : ℤ) :
    nonautFibre 𝒜 t ⊆ nonautFibre ℬ t :=
  fun _ hx ↦ h hx

lemma subset_extDomain_iff {I : Set ℤ} {U : ℤ → Set X} {𝒜 : Set (ℤ × X)} :
    𝒜 ⊆ extDomain I U ↔
      (∀ p ∈ 𝒜, p.1 ∈ I) ∧ ∀ t ∈ I, nonautFibre 𝒜 t ⊆ U t := by
  constructor
  · intro h
    exact ⟨fun p hp ↦ (h hp).1, fun t _ x hx ↦ (h hx).2⟩
  · rintro ⟨hI, hU⟩ ⟨t, x⟩ hp
    exact ⟨hI (t, x) hp, hU t (hI (t, x) hp) hp⟩

/-- A nonautonomous set $\mathcal{A}$ has nonempty fibres on $\mathbb{I}$. -/
def IsFibreNonempty (I : Set ℤ) (𝒜 : Set (ℤ × X)) : Prop :=
  ∀ t ∈ I, (nonautFibre 𝒜 t).Nonempty

lemma isFibreNonempty_def (I : Set ℤ) (𝒜 : Set (ℤ × X)) :
    IsFibreNonempty I 𝒜 = ∀ t ∈ I, (nonautFibre 𝒜 t).Nonempty := by rfl

@[simp]
lemma isFibreNonempty_iff {I : Set ℤ} {𝒜 : Set (ℤ × X)} :
    IsFibreNonempty I 𝒜 ↔ ∀ t ∈ I, (nonautFibre 𝒜 t).Nonempty := by rfl

/-- A nonautonomous set $\mathcal{A}$ is closed on $\mathbb{I}$ if all fibres $\mathcal{A}(t)$,
$t \in \mathbb{I}$, are closed in $X$. -/
def IsFibreClosed [TopologicalSpace X] (I : Set ℤ) (𝒜 : Set (ℤ × X)) : Prop :=
  ∀ t ∈ I, IsClosed (nonautFibre 𝒜 t)

lemma isFibreClosed_def [TopologicalSpace X] (I : Set ℤ) (𝒜 : Set (ℤ × X)) :
    IsFibreClosed I 𝒜 = ∀ t ∈ I, IsClosed (nonautFibre 𝒜 t) := by rfl

@[simp]
lemma isFibreClosed_iff [TopologicalSpace X] {I : Set ℤ} {𝒜 : Set (ℤ × X)} :
    IsFibreClosed I 𝒜 ↔ ∀ t ∈ I, IsClosed (nonautFibre 𝒜 t) := by rfl

/-- A nonautonomous set $\mathcal{A}$ is compact on $\mathbb{I}$ if all fibres $\mathcal{A}(t)$,
$t \in \mathbb{I}$, are compact in $X$. -/
def IsFibreCompact [TopologicalSpace X] (I : Set ℤ) (𝒜 : Set (ℤ × X)) : Prop :=
  ∀ t ∈ I, IsCompact (nonautFibre 𝒜 t)

lemma isFibreCompact_def [TopologicalSpace X] (I : Set ℤ) (𝒜 : Set (ℤ × X)) :
    IsFibreCompact I 𝒜 = ∀ t ∈ I, IsCompact (nonautFibre 𝒜 t) := by rfl

@[simp]
lemma isFibreCompact_iff [TopologicalSpace X] {I : Set ℤ} {𝒜 : Set (ℤ × X)} :
    IsFibreCompact I 𝒜 ↔ ∀ t ∈ I, IsCompact (nonautFibre 𝒜 t) := by rfl

/-- A nonautonomous set $\mathcal{A}$ is bounded on $\mathbb{I}$ if there exist $R > 0$ and
$x_0 \in X$ such that $\mathcal{A}(t) \subseteq B_R(x_0)$ for all $t \in \mathbb{I}$. -/
def IsBoundedNonaut [PseudoMetricSpace X] (I : Set ℤ) (𝒜 : Set (ℤ × X)) : Prop :=
  ∃ R : ℝ, ∃ x₀ : X, 0 < R ∧ ∀ t ∈ I, nonautFibre 𝒜 t ⊆ Metric.ball x₀ R

lemma isBoundedNonaut_def [PseudoMetricSpace X] (I : Set ℤ) (𝒜 : Set (ℤ × X)) :
    IsBoundedNonaut I 𝒜 =
      ∃ R : ℝ, ∃ x₀ : X, 0 < R ∧ ∀ t ∈ I, nonautFibre 𝒜 t ⊆ Metric.ball x₀ R := by rfl

@[simp]
lemma isBoundedNonaut_iff [PseudoMetricSpace X] {I : Set ℤ} {𝒜 : Set (ℤ × X)} :
    IsBoundedNonaut I 𝒜 ↔
      ∃ R : ℝ, ∃ x₀ : X, 0 < R ∧ ∀ t ∈ I, nonautFibre 𝒜 t ⊆ Metric.ball x₀ R := by rfl

lemma IsBoundedNonaut.isBounded_fibre [PseudoMetricSpace X] {I : Set ℤ} {𝒜 : Set (ℤ × X)}
    (h𝒜 : IsBoundedNonaut I 𝒜) {t : ℤ} (ht : t ∈ I) : IsBounded (nonautFibre 𝒜 t) := by
  rcases h𝒜 with ⟨R, x₀, _, hsub⟩
  exact Metric.isBounded_ball.subset (hsub t ht)

lemma IsBoundedNonaut.mono [PseudoMetricSpace X] {I : Set ℤ} {𝒜 ℬ : Set (ℤ × X)}
    (hℬ : IsBoundedNonaut I ℬ) (hsub : 𝒜 ⊆ ℬ) : IsBoundedNonaut I 𝒜 := by
  rcases hℬ with ⟨R, x₀, hR, h⟩
  exact ⟨R, x₀, hR, fun t ht ↦ (nonautFibre_mono hsub t).trans (h t ht)⟩

/-- A sequence $\phi : \mathbb{Z} \to X$ is a forward solution to $u_{t+1} = F_t(u_t)$ starting at
$\tau \in \mathbb{I}$ if $\phi_t \in U_t$ for $\tau \le t \in \mathbb{I}$ and
$\phi_{t+1} = F_t(\phi_t)$ for all $\tau \le t$ with $t \in \mathbb{I}'$. -/
def IsForwardSolution (I : Set ℤ) (U : ℤ → Set X) (F : ℤ → X → X) (τ : ℤ) (φ : ℤ → X) : Prop :=
  (∀ t ∈ I, τ ≤ t → φ t ∈ U t) ∧ ∀ t ∈ stepSet I, τ ≤ t → φ (t + 1) = F t (φ t)

lemma isForwardSolution_def (I : Set ℤ) (U : ℤ → Set X) (F : ℤ → X → X) (τ : ℤ) (φ : ℤ → X) :
    IsForwardSolution I U F τ φ =
      ((∀ t ∈ I, τ ≤ t → φ t ∈ U t) ∧ ∀ t ∈ stepSet I, τ ≤ t → φ (t + 1) = F t (φ t)) := by rfl

@[simp]
lemma isForwardSolution_iff {I : Set ℤ} {U : ℤ → Set X} {F : ℤ → X → X} {τ : ℤ} {φ : ℤ → X} :
    IsForwardSolution I U F τ φ ↔
      (∀ t ∈ I, τ ≤ t → φ t ∈ U t) ∧ ∀ t ∈ stepSet I, τ ≤ t → φ (t + 1) = F t (φ t) := by rfl

/-- A sequence $\phi : \mathbb{Z} \to X$ is an entire solution on $\mathbb{I}$ if $\phi_t \in U_t$
for all $t \in \mathbb{I}$ and $\phi_{t+1} = F_t(\phi_t)$ for all $t \in \mathbb{I}'$. -/
def IsEntireSolution (I : Set ℤ) (U : ℤ → Set X) (F : ℤ → X → X) (φ : ℤ → X) : Prop :=
  (∀ t ∈ I, φ t ∈ U t) ∧ ∀ t ∈ stepSet I, φ (t + 1) = F t (φ t)

lemma isEntireSolution_def (I : Set ℤ) (U : ℤ → Set X) (F : ℤ → X → X) (φ : ℤ → X) :
    IsEntireSolution I U F φ =
      ((∀ t ∈ I, φ t ∈ U t) ∧ ∀ t ∈ stepSet I, φ (t + 1) = F t (φ t)) := by rfl

@[simp]
lemma isEntireSolution_iff {I : Set ℤ} {U : ℤ → Set X} {F : ℤ → X → X} {φ : ℤ → X} :
    IsEntireSolution I U F φ ↔
      (∀ t ∈ I, φ t ∈ U t) ∧ ∀ t ∈ stepSet I, φ (t + 1) = F t (φ t) := by rfl

/-- Auxiliary $\mathbb{N}$-step evolution from initial time $\tau \in \mathbb{Z}$. -/
def genSolSteps (F : ℤ → X → X) (τ : ℤ) : ℕ → X → X
  | 0, u => u
  | n + 1, u => F (τ + n) (genSolSteps F τ n u)

@[simp]
lemma genSolSteps_zero (F : ℤ → X → X) (τ : ℤ) (u : X) :
    genSolSteps F τ 0 u = u := by rfl

@[simp]
lemma genSolSteps_succ (F : ℤ → X → X) (τ : ℤ) (n : ℕ) (u : X) :
    genSolSteps F τ (n + 1) u = F (τ + n) (genSolSteps F τ n u) := by rfl

lemma genSolSteps_add (F : ℤ → X → X) (τ : ℤ) (m n : ℕ) (u : X) :
    genSolSteps F τ (m + n) u = genSolSteps F (τ + m) n (genSolSteps F τ m u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, genSolSteps_succ, genSolSteps_succ, ih]
    congr 1; omega

/-- General solution (discrete process) $\varphi(t; \tau, u)$ of $u_{t+1} = F_t(u_t)$, defined as
$F_{t-1} \circ \dots \circ F_\tau(u)$ for $\tau < t$ and $u$ for $t \le \tau$. -/
def genSol (F : ℤ → X → X) (t τ : ℤ) (u : X) : X :=
  if τ ≤ t then genSolSteps F τ (t - τ).toNat u else u

lemma genSol_def (F : ℤ → X → X) (t τ : ℤ) (u : X) :
    genSol F t τ u = if τ ≤ t then genSolSteps F τ (t - τ).toNat u else u := by rfl

@[simp]
lemma genSol_self (F : ℤ → X → X) (τ : ℤ) (u : X) :
    genSol F τ τ u = u := by
  simp [genSol]

@[simp]
lemma genSol_add_nat (F : ℤ → X → X) (τ : ℤ) (n : ℕ) (u : X) :
    genSol F (τ + n) τ u = genSolSteps F τ n u := by
  have hle : τ ≤ τ + n := by omega
  simp [genSol, hle]

lemma genSol_succ_of_le (F : ℤ → X → X) {t τ : ℤ} (h : τ ≤ t) (u : X) :
    genSol F (t + 1) τ u = F t (genSol F t τ u) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = τ + n := ⟨(t - τ).toNat, by omega⟩
  rw [show τ + (n : ℤ) + 1 = τ + ((n + 1 : ℕ) : ℤ) by push_cast; ring]
  rw [genSol_add_nat, genSol_add_nat, genSolSteps_succ]

/-- The process (cocycle/semigroup) property
$\varphi(t; s, \varphi(s; \tau, u)) = \varphi(t; \tau, u)$ for all $\tau \le s \le t$. -/
theorem genSol_process (F : ℤ → X → X) {τ s t : ℤ} (hτs : τ ≤ s) (hst : s ≤ t) (u : X) :
    genSol F t s (genSol F s τ u) = genSol F t τ u := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, s = τ + m := ⟨(s - τ).toNat, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = (τ + m) + n := ⟨(t - (τ + m)).toNat, by omega⟩
  rw [genSol_add_nat, genSol_add_nat, ← genSolSteps_add]
  rw [show τ + (m : ℤ) + (n : ℤ) = τ + ((m + n : ℕ) : ℤ) by push_cast; ring, genSol_add_nat]

lemma genSol_mem {I : Set ℤ} (hI : IsDiscreteInterval I) {U : ℤ → Set X} {F : ℤ → X → X}
    (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1))) {τ t : ℤ}
    (hτ : τ ∈ I) (ht : t ∈ I) (hle : τ ≤ t) {u : X} (hu : u ∈ U τ) :
    genSol F t τ u ∈ U t := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = τ + n := ⟨(t - τ).toNat, by omega⟩
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    have hnI : τ + (n : ℤ) ∈ I := hI.mem_of_le_of_le hτ ht (by omega) (by omega)
    have hstep : τ + (n : ℤ) ∈ stepSet I := hI.mem_stepSet_of_lt hτ ht (by omega) (by omega)
    rw [show τ + ((n + 1 : ℕ) : ℤ) = τ + (n : ℤ) + 1 by push_cast; ring]
    rw [genSol_succ_of_le F (by omega)]
    exact hMaps _ hstep (ih hnI (by omega))

lemma continuousOn_genSol [TopologicalSpace X] {I : Set ℤ} (hI : IsDiscreteInterval I)
    {U : ℤ → Set X} {F : ℤ → X → X} (hCont : ∀ t ∈ stepSet I, ContinuousOn (F t) (U t))
    (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1))) {τ t : ℤ}
    (hτ : τ ∈ I) (ht : t ∈ I) (hle : τ ≤ t) :
    ContinuousOn (genSol F t τ) (U τ) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = τ + n := ⟨(t - τ).toNat, by omega⟩
  induction n with
  | zero =>
    have hEq0 : genSol F (τ + (0 : ℕ)) τ = (id : X → X) := by ext u; simp
    rw [hEq0]
    exact continuousOn_id
  | succ n ih =>
    have hnI : τ + (n : ℤ) ∈ I := hI.mem_of_le_of_le hτ ht (by omega) (by omega)
    have hstep : τ + (n : ℤ) ∈ stepSet I := hI.mem_stepSet_of_lt hτ ht (by omega) (by omega)
    have hEq : genSol F (τ + ((n + 1 : ℕ) : ℤ)) τ = F (τ + n) ∘ genSol F (τ + n) τ := by
      ext u
      rw [show τ + ((n + 1 : ℕ) : ℤ) = τ + (n : ℤ) + 1 by push_cast; ring]
      exact genSol_succ_of_le F (by omega) u
    rw [hEq]
    exact (hCont _ hstep).comp (ih hnI (by omega)) fun u hu ↦
      genSol_mem hI hMaps hτ hnI (by omega) hu

lemma genSol_autonomous (f : X → X) (τ : ℤ) (s : ℕ) (u : X) :
    genSol (fun _ ↦ f) (τ + s) τ u = f^[s] u := by
  rw [genSol_add_nat]
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [genSolSteps_succ, Function.iterate_succ_apply', ih]

/-- A difference equation on $\mathbb{I} = \mathbb{Z}$ is $\theta$-periodic
($\theta \in \mathbb{N}$) if $F_{t+\theta} = F_t$ and $U_{t+\theta} = U_t$ for all
$t \in \mathbb{Z}$. -/
def IsPeriodicSystem (θ : ℕ) (U : ℤ → Set X) (F : ℤ → X → X) : Prop :=
  0 < θ ∧ (∀ t : ℤ, U (t + θ) = U t) ∧ ∀ t : ℤ, F (t + θ) = F t

lemma isPeriodicSystem_def (θ : ℕ) (U : ℤ → Set X) (F : ℤ → X → X) :
    IsPeriodicSystem θ U F =
      (0 < θ ∧ (∀ t : ℤ, U (t + θ) = U t) ∧ ∀ t : ℤ, F (t + θ) = F t) := by rfl

@[simp]
lemma isPeriodicSystem_iff {θ : ℕ} {U : ℤ → Set X} {F : ℤ → X → X} :
    IsPeriodicSystem θ U F ↔
      0 < θ ∧ (∀ t : ℤ, U (t + θ) = U t) ∧ ∀ t : ℤ, F (t + θ) = F t := by rfl

/-- Periodicity of the general solution:
$\varphi(t + \theta; \tau + \theta, u) = \varphi(t; \tau, u)$ for $\tau \le t$. -/
theorem genSol_periodic {θ : ℕ} {U : ℤ → Set X} {F : ℤ → X → X}
    (hper : IsPeriodicSystem θ U F) {τ t : ℤ} (hle : τ ≤ t) (u : X) :
    genSol F (t + θ) (τ + θ) u = genSol F t τ u := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = τ + n := ⟨(t - τ).toNat, by omega⟩
  clear hle
  rw [show τ + (n : ℤ) + θ = (τ + θ) + n by ring, genSol_add_nat, genSol_add_nat]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [genSolSteps_succ, genSolSteps_succ, ih,
      show τ + (θ : ℤ) + n = (τ + n) + θ by ring, hper.2.2 (τ + n)]

/-- Positive invariance of $\mathcal{A} \subseteq \mathcal{U}$: $F_t(\mathcal{A}(t)) \subseteq
\mathcal{A}(t+1)$ for all $t \in \mathbb{I}'$. -/
def IsPosInvariant (I : Set ℤ) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) : Prop :=
  ∀ t ∈ stepSet I, F t '' nonautFibre 𝒜 t ⊆ nonautFibre 𝒜 (t + 1)

lemma isPosInvariant_def (I : Set ℤ) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) :
    IsPosInvariant I F 𝒜 =
      ∀ t ∈ stepSet I, F t '' nonautFibre 𝒜 t ⊆ nonautFibre 𝒜 (t + 1) := by rfl

@[simp]
lemma isPosInvariant_iff {I : Set ℤ} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} :
    IsPosInvariant I F 𝒜 ↔
      ∀ t ∈ stepSet I, F t '' nonautFibre 𝒜 t ⊆ nonautFibre 𝒜 (t + 1) := by rfl

/-- Negative invariance of $\mathcal{A} \subseteq \mathcal{U}$: $\mathcal{A}(t+1) \subseteq
F_t(\mathcal{A}(t))$ for all $t \in \mathbb{I}'$. -/
def IsNegInvariant (I : Set ℤ) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) : Prop :=
  ∀ t ∈ stepSet I, nonautFibre 𝒜 (t + 1) ⊆ F t '' nonautFibre 𝒜 t

lemma isNegInvariant_def (I : Set ℤ) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) :
    IsNegInvariant I F 𝒜 =
      ∀ t ∈ stepSet I, nonautFibre 𝒜 (t + 1) ⊆ F t '' nonautFibre 𝒜 t := by rfl

@[simp]
lemma isNegInvariant_iff {I : Set ℤ} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} :
    IsNegInvariant I F 𝒜 ↔
      ∀ t ∈ stepSet I, nonautFibre 𝒜 (t + 1) ⊆ F t '' nonautFibre 𝒜 t := by rfl

/-- Full invariance of $\mathcal{A} \subseteq \mathcal{U}$: $F_t(\mathcal{A}(t)) = \mathcal{A}(t+1)$
for all $t \in \mathbb{I}'$. -/
def IsInvariant (I : Set ℤ) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) : Prop :=
  ∀ t ∈ stepSet I, F t '' nonautFibre 𝒜 t = nonautFibre 𝒜 (t + 1)

lemma isInvariant_def (I : Set ℤ) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) :
    IsInvariant I F 𝒜 =
      ∀ t ∈ stepSet I, F t '' nonautFibre 𝒜 t = nonautFibre 𝒜 (t + 1) := by rfl

@[simp]
lemma isInvariant_iff {I : Set ℤ} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} :
    IsInvariant I F 𝒜 ↔
      ∀ t ∈ stepSet I, F t '' nonautFibre 𝒜 t = nonautFibre 𝒜 (t + 1) := by rfl

lemma isInvariant_iff_pos_and_neg {I : Set ℤ} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} :
    IsInvariant I F 𝒜 ↔ IsPosInvariant I F 𝒜 ∧ IsNegInvariant I F 𝒜 := by
  constructor
  · intro h
    exact ⟨fun t ht ↦ (h t ht).le, fun t ht ↦ (h t ht).ge⟩
  · rintro ⟨hp, hn⟩ t ht
    exact Subset.antisymm (hp t ht) (hn t ht)

lemma IsPosInvariant.image_genSol_subset {I : Set ℤ} (hI : IsDiscreteInterval I)
    {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} (hpos : IsPosInvariant I F 𝒜) {τ t : ℤ}
    (hτ : τ ∈ I) (ht : t ∈ I) (hle : τ ≤ t) :
    genSol F t τ '' nonautFibre 𝒜 τ ⊆ nonautFibre 𝒜 t := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = τ + n := ⟨(t - τ).toNat, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hnI : τ + (n : ℤ) ∈ I := hI.mem_of_le_of_le hτ ht (by omega) (by omega)
    have hstep : τ + (n : ℤ) ∈ stepSet I := hI.mem_stepSet_of_lt hτ ht (by omega) (by omega)
    rintro _ ⟨u, hu, rfl⟩
    rw [show τ + ((n + 1 : ℕ) : ℤ) = τ + (n : ℤ) + 1 by push_cast; ring,
      genSol_succ_of_le F (by omega)]
    exact hpos _ hstep ⟨_, ih hnI (by omega) ⟨u, hu, rfl⟩, rfl⟩

lemma IsInvariant.image_genSol_eq {I : Set ℤ} (hI : IsDiscreteInterval I)
    {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} (hinv : IsInvariant I F 𝒜) {τ t : ℤ}
    (hτ : τ ∈ I) (ht : t ∈ I) (hle : τ ≤ t) :
    genSol F t τ '' nonautFibre 𝒜 τ = nonautFibre 𝒜 t := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = τ + n := ⟨(t - τ).toNat, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hnI : τ + (n : ℤ) ∈ I := hI.mem_of_le_of_le hτ ht (by omega) (by omega)
    have hstep : τ + (n : ℤ) ∈ stepSet I := hI.mem_stepSet_of_lt hτ ht (by omega) (by omega)
    have hEq : genSol F (τ + ((n + 1 : ℕ) : ℤ)) τ = F (τ + n) ∘ genSol F (τ + n) τ := by
      ext u
      rw [show τ + ((n + 1 : ℕ) : ℤ) = τ + (n : ℤ) + 1 by push_cast; ring]
      exact genSol_succ_of_le F (by omega) u
    rw [hEq, Set.image_comp, ih hnI (by omega),
      show τ + ((n + 1 : ℕ) : ℤ) = τ + (n : ℤ) + 1 by push_cast; ring]
    exact hinv _ hstep

/-- A nonautonomous set $\mathcal{A}$ is $\theta$-periodic on $\mathbb{I}$ if
$\mathcal{A}(t) = \mathcal{A}(t + \theta)$ whenever $t \in \mathbb{I}$ and
$t + \theta \in \mathbb{I}$. -/
def IsPeriodicNonaut (I : Set ℤ) (θ : ℕ) (𝒜 : Set (ℤ × X)) : Prop :=
  ∀ t ∈ I, t + θ ∈ I → nonautFibre 𝒜 t = nonautFibre 𝒜 (t + θ)

lemma isPeriodicNonaut_def (I : Set ℤ) (θ : ℕ) (𝒜 : Set (ℤ × X)) :
    IsPeriodicNonaut I θ 𝒜 =
      ∀ t ∈ I, t + θ ∈ I → nonautFibre 𝒜 t = nonautFibre 𝒜 (t + θ) := by rfl

@[simp]
lemma isPeriodicNonaut_iff {I : Set ℤ} {θ : ℕ} {𝒜 : Set (ℤ × X)} :
    IsPeriodicNonaut I θ 𝒜 ↔
      ∀ t ∈ I, t + θ ∈ I → nonautFibre 𝒜 t = nonautFibre 𝒜 (t + θ) := by rfl

end ProcessDefs

end Papers.arxiv_2205_05556

end
