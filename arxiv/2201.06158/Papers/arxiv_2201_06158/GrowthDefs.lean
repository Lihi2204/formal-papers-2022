module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piernicola Bettiol, Carlo Mariconda,
   "Uniform boundedness for the optimal controls of a discontinuous, non-convex Bolza problem",
   arXiv:2201.06158, https://arxiv.org/abs/2201.06158. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.BolzaProblem
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Definitions for Uniform Boundedness of Optimal Controls in Discontinuous Bolza Problems

Paper-specific Section 2 and Section 3 definitions on $\mathbb{R}^n$ and $\mathbb{R}^m$
(`EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`), built directly on the shared
extended-real Bolza framework in `PaperLib.Optimization.Control.BolzaProblem` for P. Bettiol and
C. Mariconda,
*Uniform boundedness for the optimal controls of a discontinuous, non--convex Bolza problem*
(`arXiv:2201.06158v1`).

## Main declarations

* `Papers.arxiv_2201_06158.BasicAssumptions`: standing hypotheses on $[t_0, T]$, $\Lambda$, $b$,
  $\mathcal{S}$, $\mathcal{U}$, $g$, and linear growth from below (Section 2.1).
* `Papers.arxiv_2201_06158.ConditionG`, `Papers.arxiv_2201_06158.IsSuperlinear`: growth
  condition `(G)` and superlinearity `(G_\Theta)` (Section 3.2).
* `Papers.arxiv_2201_06158.domLambda`, `Papers.arxiv_2201_06158.IsStarShapedDom`,
  `Papers.arxiv_2201_06158.DistKind`, `Papers.arxiv_2201_06158.distChiPair`,
  `Papers.arxiv_2201_06158.distChi`, `Papers.arxiv_2201_06158.WellInsideDom`,
  `Papers.arxiv_2201_06158.IsBoundedOnWellInside`: effective-domain geometry (Section 3.3).
* `Papers.arxiv_2201_06158.cParam`, `Papers.arxiv_2201_06158.phiParam`,
  `Papers.arxiv_2201_06158.highPValues`, `Papers.arxiv_2201_06158.lowPValues`,
  `Papers.arxiv_2201_06158.ConditionHWitness`, `Papers.arxiv_2201_06158.ConditionH`:
  growth condition `(H_B^\delta(\chi))` (Section 3.4).

## Source correspondence

* Section 2.1 (Basic Assumptions and Notation): `BasicAssumptions`.
* Section 3.2 (Growth Condition `(G)` and Superlinearity `(G_\Theta)`): `ConditionG`,
  `IsSuperlinear`.
* Section 3.3 (Definitions 3.4, 3.6 and Remark 3.7): `domLambda`, `IsStarShapedDom`, `DistKind`,
  `distChiPair`, `distChi`, `WellInsideDom`, `IsBoundedOnWellInside`, `distChi_euclid_le_control`,
  `distChi_control_le_infty`.
* Section 3.4 (Definition 3.9 and Growth Condition `(H_B^\delta(\chi))`): `cParam`, `phiParam`,
  `highPValues`, `lowPValues`, `ConditionHWitness`, `ConditionH`,
  `ConditionHLiteralWitness`, `ConditionHLiteral`, `conditionHWitness_iff_literal_of_finite`,
  `conditionH_iff_literal_of_finite`.

## Formalization notes

* Section 2.2, Condition `(S)`: `ConditionH` uses the domain-propagating `ConditionSWitness`
  from `PaperLib.Optimization.Control.BolzaProblem`, while `ConditionHLiteral` records the
  literal variant without domain propagation; on finite-valued Lagrangians the two are equivalent
  (`conditionH_iff_literal_of_finite`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology OptimalControl
open scoped ENNReal NNReal

namespace Papers.arxiv_2201_06158

section StandingAssumptions

variable {n m : ℕ}

/-- Standing basic assumptions on $[t_0, T]$, $\Lambda$, $b$, $\mathcal{S}$, $\mathcal{U}$,
and $g$ for the Bolza optimal control problem, including non-empty admissible sets for every
$(t, x) \in [t_0, T] \times \mathcal{S}$. -/
def BasicAssumptions (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (S : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EReal)
    (θ α d : ℝ) : Prop :=
  t₀ < T ∧
    (∀ s y u, Λ s y u ≠ ⊥) ∧
    LebesgueBorelMeasurable Λ ∧
    Measurable b ∧
    0 ≤ θ ∧
    (∀ y : EuclideanSpace ℝ (Fin n), ‖b y‖ ≤ θ * (1 + ‖y‖)) ∧
    S.Nonempty ∧
    IsControlCone U ∧
    (∀ y : EuclideanSpace ℝ (Fin n), g y ≠ ⊥) ∧
    (∃ y : EuclideanSpace ℝ (Fin n), g y < ⊤) ∧
    HasLinearGrowthBelow t₀ T Λ U α d ∧
    (∀ t ∈ Icc t₀ T, ∀ x ∈ S,
      ∃ (y : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)),
        IsBolzaAdmissible t T Λ b U S g x y u)

@[simp, grind =]
theorem basicAssumptions_iff (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (S : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EReal)
    (θ α d : ℝ) :
    BasicAssumptions t₀ T Λ b U S g θ α d ↔
      t₀ < T ∧
        (∀ s y u, Λ s y u ≠ ⊥) ∧
        LebesgueBorelMeasurable Λ ∧
        Measurable b ∧
        0 ≤ θ ∧
        (∀ y : EuclideanSpace ℝ (Fin n), ‖b y‖ ≤ θ * (1 + ‖y‖)) ∧
        S.Nonempty ∧
        IsControlCone U ∧
        (∀ y : EuclideanSpace ℝ (Fin n), g y ≠ ⊥) ∧
        (∃ y : EuclideanSpace ℝ (Fin n), g y < ⊤) ∧
        HasLinearGrowthBelow t₀ T Λ U α d ∧
        (∀ t ∈ Icc t₀ T, ∀ x ∈ S,
          ∃ (y : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)),
            IsBolzaAdmissible t T Λ b U S g x y u) := by
  rfl

end StandingAssumptions

section EffectiveDomainAndGrowth

variable {n m : ℕ}

/-- Effective domain $\mathrm{Dom}(\Lambda) = \{(s, y, u) \in [t_0, T] \times \mathbb{R}^n
\times \mathbb{R}^m : \Lambda(s, y, u) < +\infty\}$. -/
def domLambda (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal) :
    Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  {ω | ω.1 ∈ Icc t₀ T ∧ Λ ω.1 ω.2.1 ω.2.2 < ⊤}

@[simp, grind =]
theorem mem_domLambda_iff (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    ω ∈ domLambda t₀ T Λ ↔ ω.1 ∈ Icc t₀ T ∧ Λ ω.1 ω.2.1 ω.2.2 < ⊤ := by
  rfl

/-- Strict star-shapedness of $\{u : (s, y, u) \in \mathrm{Dom}(\Lambda)\}$ w.r.t. the origin
for a.e. $s \in [t_0, T]$ and every $y \in \mathbb{R}^n$:
$\Lambda(s, y, u) < +\infty,\ 0 < r \le 1 \implies \Lambda(s, y, r u) < +\infty$. -/
def IsStarShapedDom (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal) : Prop :=
  ∀ᵐ s ∂volume.restrict (Icc t₀ T),
    ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
      Λ s y u < ⊤ → ∀ r : ℝ, 0 < r → r ≤ 1 → Λ s y (r • u) < ⊤

@[simp, grind =]
theorem isStarShapedDom_iff (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal) :
    IsStarShapedDom t₀ T Λ ↔
      ∀ᵐ s ∂volume.restrict (Icc t₀ T),
        ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
          Λ s y u < ⊤ → ∀ r : ℝ, 0 < r → r ≤ 1 → Λ s y (r • u) < ⊤ := by
  rfl

/-- Distance selector $\chi \in \{e, u, \infty\}$ for $\mathrm{Dom}(\Lambda)$
neighborhoods. -/
inductive DistKind
  | euclid
  | control
  | infty
  deriving DecidableEq

/-- Pairwise distance-like function $\mathrm{dist}_\chi(\omega_1, \omega_2) \in [0, +\infty]$ on
$\mathbb{R} \times \mathbb{R}^n \times \mathbb{R}^m$ for $\chi \in \{e, u, \infty\}$. -/
def distChiPair (χ : DistKind)
    (ω₁ ω₂ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  match χ with
  | .euclid =>
      ENNReal.ofReal
        (Real.sqrt ((ω₁.1 - ω₂.1) ^ 2 + ‖ω₁.2.1 - ω₂.2.1‖ ^ 2 + ‖ω₁.2.2 - ω₂.2.2‖ ^ 2))
  | .control =>
      if ω₁.1 = ω₂.1 ∧ ω₁.2.1 = ω₂.2.1 then ENNReal.ofReal ‖ω₁.2.2 - ω₂.2.2‖ else ⊤
  | .infty => if ω₁ = ω₂ then 0 else ⊤

theorem distChiPair_def (χ : DistKind)
    (ω₁ ω₂ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    distChiPair χ ω₁ ω₂ =
      match χ with
      | .euclid =>
          ENNReal.ofReal
            (Real.sqrt ((ω₁.1 - ω₂.1) ^ 2 + ‖ω₁.2.1 - ω₂.2.1‖ ^ 2 + ‖ω₁.2.2 - ω₂.2.2‖ ^ 2))
      | .control =>
          if ω₁.1 = ω₂.1 ∧ ω₁.2.1 = ω₂.2.1 then ENNReal.ofReal ‖ω₁.2.2 - ω₂.2.2‖ else ⊤
      | .infty => if ω₁ = ω₂ then 0 else ⊤ := by
  rfl

@[simp, grind =]
theorem distChiPair_euclid (ω₁ ω₂ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    distChiPair .euclid ω₁ ω₂ =
      ENNReal.ofReal
        (Real.sqrt ((ω₁.1 - ω₂.1) ^ 2 + ‖ω₁.2.1 - ω₂.2.1‖ ^ 2 + ‖ω₁.2.2 - ω₂.2.2‖ ^ 2)) := by
  rfl

@[simp, grind =]
theorem distChiPair_control (ω₁ ω₂ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    distChiPair .control ω₁ ω₂ =
      if ω₁.1 = ω₂.1 ∧ ω₁.2.1 = ω₂.2.1 then ENNReal.ofReal ‖ω₁.2.2 - ω₂.2.2‖ else ⊤ := by
  rfl

@[simp, grind =]
theorem distChiPair_infty (ω₁ ω₂ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    distChiPair .infty ω₁ ω₂ = if ω₁ = ω₂ then 0 else ⊤ := by
  rfl

/-- Pointwise inequality $\mathrm{dist}_e(\omega_1, \omega_2) \le
\mathrm{dist}_u(\omega_1, \omega_2)$. -/
theorem distChiPair_euclid_le_control
    (ω₁ ω₂ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    distChiPair .euclid ω₁ ω₂ ≤ distChiPair .control ω₁ ω₂ := by
  simp only [distChiPair_euclid, distChiPair_control]
  split_ifs with h
  · rw [h.1, h.2, sub_self, sub_self]
    simp [Real.sqrt_sq (norm_nonneg _)]
  · exact le_top

/-- Pointwise inequality $\mathrm{dist}_u(\omega_1, \omega_2) \le
\mathrm{dist}_\infty(\omega_1, \omega_2)$. -/
theorem distChiPair_control_le_infty
    (ω₁ ω₂ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    distChiPair .control ω₁ ω₂ ≤ distChiPair .infty ω₁ ω₂ := by
  simp only [distChiPair_control, distChiPair_infty]
  by_cases h₁ : ω₁.1 = ω₂.1 ∧ ω₁.2.1 = ω₂.2.1 <;> by_cases h₂ : ω₁ = ω₂
  · subst h₂; simp
  · simp [h₁, h₂]
  · subst h₂; simp at h₁
  · simp [h₁, h₂]

/-- Distance $\mathrm{dist}_\chi(\omega, \mathrm{Dom}(\Lambda)^c)$ from $\omega$ to the complement
of $\mathrm{Dom}(\Lambda)$ in $[t_0, T] \times \mathbb{R}^n \times \mathbb{R}^m$. -/
def distChi (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (t₀ T : ℝ) (χ : DistKind)
    (ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ ω' : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
    ω'.1 ∈ Icc t₀ T ∧ ω' ∉ domLambda t₀ T Λ ∧ r = distChiPair χ ω ω'}

theorem distChi_def (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (t₀ T : ℝ) (χ : DistKind)
    (ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    distChi Λ t₀ T χ ω =
      sInf {r : ℝ≥0∞ | ∃ ω' : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
        ω'.1 ∈ Icc t₀ T ∧ ω' ∉ domLambda t₀ T Λ ∧ r = distChiPair χ ω ω'} := by
  rfl

/-- Inequality $\mathrm{dist}_e(\omega, \mathrm{Dom}(\Lambda)^c) \le
\mathrm{dist}_u(\omega, \mathrm{Dom}(\Lambda)^c)$. -/
theorem distChi_euclid_le_control
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (t₀ T : ℝ) (ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    distChi Λ t₀ T .euclid ω ≤ distChi Λ t₀ T .control ω := by
  rw [distChi_def, distChi_def]
  refine le_sInf ?_
  rintro _ ⟨ω', hI, hdom, rfl⟩
  exact le_trans (sInf_le ⟨ω', hI, hdom, rfl⟩) (distChiPair_euclid_le_control ω ω')

/-- Inequality $\mathrm{dist}_u(\omega, \mathrm{Dom}(\Lambda)^c) \le
\mathrm{dist}_\infty(\omega, \mathrm{Dom}(\Lambda)^c)$. -/
theorem distChi_control_le_infty
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (t₀ T : ℝ) (ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    distChi Λ t₀ T .control ω ≤ distChi Λ t₀ T .infty ω := by
  rw [distChi_def, distChi_def]
  refine le_sInf ?_
  rintro _ ⟨ω', hI, hdom, rfl⟩
  exact le_trans (sInf_le ⟨ω', hI, hdom, rfl⟩) (distChiPair_control_le_infty ω ω')

/-- A subset $A \subseteq \mathrm{Dom}(\Lambda)$ is well-inside $\mathrm{Dom}(\Lambda)$ w.r.t.
$\mathrm{dist}_\chi$ if there is $\rho > 0$ such that every $\omega \in A$ satisfies
$\mathrm{dist}_\chi(\omega, \mathrm{Dom}(\Lambda)^c) \ge \rho$. -/
def WellInsideDom (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (χ : DistKind)
    (A : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) : Prop :=
  A ⊆ domLambda t₀ T Λ ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ω ∈ A, ENNReal.ofReal ρ ≤ distChi Λ t₀ T χ ω

@[simp, grind =]
theorem wellInsideDom_iff (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (χ : DistKind)
    (A : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    WellInsideDom t₀ T Λ χ A ↔
      A ⊆ domLambda t₀ T Λ ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ∀ ω ∈ A, ENNReal.ofReal ρ ≤ distChi Λ t₀ T χ ω := by
  rfl

/-- Boundedness of $\Lambda$ on bounded subsets well-inside $\mathrm{Dom}(\Lambda)$ w.r.t.
$\mathrm{dist}_\chi$. -/
def IsBoundedOnWellInside (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (χ : DistKind) : Prop :=
  ∀ (C ρ : ℝ), 0 ≤ C → 0 < ρ → ∃ M : ℝ, 0 ≤ M ∧
    ∀ s ∈ Icc t₀ T, ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
      ‖y‖ + ‖u‖ ≤ C →
      Λ s y u < ⊤ →
      ENNReal.ofReal ρ ≤ distChi Λ t₀ T χ (s, y, u) →
      |(Λ s y u).toReal| ≤ M

@[simp, grind =]
theorem isBoundedOnWellInside_iff (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (χ : DistKind) :
    IsBoundedOnWellInside t₀ T Λ χ ↔
      ∀ (C ρ : ℝ), 0 ≤ C → 0 < ρ → ∃ M : ℝ, 0 ≤ M ∧
        ∀ s ∈ Icc t₀ T, ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
          ‖y‖ + ‖u‖ ≤ C →
          Λ s y u < ⊤ →
          ENNReal.ofReal ρ ≤ distChi Λ t₀ T χ (s, y, u) →
          |(Λ s y u).toReal| ≤ M := by
  rfl

/-- Growth Condition `(G)`: for every $K \ge 0$ and $M \in \mathbb{R}$, there exists $R > 0$
such that every $p \in \partial_\mu(\Lambda(s, y, u/\mu)\mu)|_{\mu=1}$ satisfies $p \le M$
whenever $(s, y, u) \in \mathrm{Dom}(\Lambda)$, $|y| \le K$, $u \in \mathcal{U}$, and
$|u| \ge R$. -/
def ConditionG (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (U : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ K : ℝ, 0 ≤ K → ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
    ∀ s ∈ Icc t₀ T, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K,
      ∀ u ∈ U, R ≤ ‖u‖ → Λ s y u < ⊤ → ∀ p ∈ radialMuSubdiff Λ s y u, p ≤ M

@[simp, grind =]
theorem conditionG_iff (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (U : Set (EuclideanSpace ℝ (Fin m))) :
    ConditionG t₀ T Λ U ↔
      ∀ K : ℝ, 0 ≤ K → ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
        ∀ s ∈ Icc t₀ T, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K,
          ∀ u ∈ U, R ≤ ‖u‖ → Λ s y u < ⊤ → ∀ p ∈ radialMuSubdiff Λ s y u, p ≤ M := by
  rfl

/-- Superlinearity condition `(G_\Theta)`: $\Lambda(s, y, u) \ge \Theta(|u|)$ for a.e.
$s \in [t_0, T]$, every $y \in \mathbb{R}^n$, and every $u \in \mathcal{U}$, where
$\lim_{r \to +\infty} \Theta(r)/r = +\infty$. -/
def IsSuperlinear (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (U : Set (EuclideanSpace ℝ (Fin m))) (Θ : ℝ → ℝ) : Prop :=
  (∀ᵐ s ∂volume.restrict (Icc t₀ T),
    ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
      u ∈ U → (Θ ‖u‖ : EReal) ≤ Λ s y u) ∧
  Filter.Tendsto (fun r ↦ Θ r / r) Filter.atTop Filter.atTop

@[simp, grind =]
theorem isSuperlinear_iff (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (U : Set (EuclideanSpace ℝ (Fin m))) (Θ : ℝ → ℝ) :
    IsSuperlinear t₀ T Λ U Θ ↔
      (∀ᵐ s ∂volume.restrict (Icc t₀ T),
        ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
          u ∈ U → (Θ ‖u‖ : EReal) ≤ Λ s y u) ∧
      Filter.Tendsto (fun r ↦ Θ r / r) Filter.atTop Filter.atTop := by
  rfl

/-- Parameter $c_t(B) = \frac{B + d(T - t)}{\alpha(T - t)}$ for a running-cost upper bound $B$
and linear growth constants $(\alpha, d)$. -/
def cParam (t T α d B : ℝ) : ℝ :=
  (B + d * (T - t)) / (α * (T - t))

theorem cParam_def (t T α d B : ℝ) :
    cParam t T α d B = (B + d * (T - t)) / (α * (T - t)) := by
  rfl

@[simp, grind =]
theorem cParam_apply (t T α d B : ℝ) :
    cParam t T α d B = (B + d * (T - t)) / (α * (T - t)) := by
  rfl

/-- Monotonicity $c_t(B) \le c_\delta(B)$ for $t \le \delta < T$, $B \ge 0$, $\alpha > 0$. -/
theorem cParam_le_cParam {t δ T α d B : ℝ}
    (htδ : t ≤ δ) (hδT : δ < T) (hα : 0 < α) (hB : 0 ≤ B) :
    cParam t T α d B ≤ cParam δ T α d B := by
  have hTt : 0 < T - t := by linarith
  have hTδ : 0 < T - δ := by linarith
  simp only [cParam_apply]
  rw [div_le_div_iff₀ (mul_pos hα hTt) (mul_pos hα hTδ)]
  have hdiff : (T - t) - (T - δ) = δ - t := by ring
  nlinarith [mul_nonneg hB (sub_nonneg.mpr htδ)]

/-- Parameter $\Phi(B) = \kappa B + \frac{A}{\alpha}(B + d(T - t_0)) + \|\gamma\|_1$ for
Condition `(S)` constants $(\kappa, A, \gamma)$ and linear growth $(\alpha, d)$. -/
def phiParam (t₀ T κ A α d : ℝ) (γ : ℝ → ℝ) (B : ℝ) : ℝ :=
  κ * B + (A / α) * (B + d * (T - t₀)) + ∫ s in Icc t₀ T, |γ s| ∂volume

theorem phiParam_def (t₀ T κ A α d : ℝ) (γ : ℝ → ℝ) (B : ℝ) :
    phiParam t₀ T κ A α d γ B =
      κ * B + (A / α) * (B + d * (T - t₀)) + ∫ s in Icc t₀ T, |γ s| ∂volume := by
  rfl

@[simp, grind =]
theorem phiParam_apply (t₀ T κ A α d : ℝ) (γ : ℝ → ℝ) (B : ℝ) :
    phiParam t₀ T κ A α d γ B =
      κ * B + (A / α) * (B + d * (T - t₀)) + ∫ s in Icc t₀ T, |γ s| ∂volume := by
  rfl

/-- Nonnegativity of $\Phi(B)$ when $\kappa, A, d, B \ge 0$, $\alpha > 0$, $t_0 \le T$. -/
theorem phiParam_nonneg {t₀ T κ A α d : ℝ} {γ : ℝ → ℝ} {B : ℝ}
    (ht₀T : t₀ ≤ T) (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hα : 0 < α) (hd : 0 ≤ d) (hB : 0 ≤ B) :
    0 ≤ phiParam t₀ T κ A α d γ B := by
  rw [phiParam_def]
  have hint : 0 ≤ ∫ s in Icc t₀ T, |γ s| ∂volume :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
  have h1 : 0 ≤ κ * B := mul_nonneg hκ hB
  have h2 : 0 ≤ (A / α) * (B + d * (T - t₀)) :=
    mul_nonneg (div_nonneg hA hα.le) (add_nonneg hB (mul_nonneg hd (sub_nonneg.mpr ht₀T)))
  linarith

/-- For an autonomous Lagrangian ($\kappa = A = 0$, $\gamma \equiv 0$), $\Phi(B) = 0$. -/
theorem phiParam_autonomous (t₀ T α d B : ℝ) :
    phiParam t₀ T 0 0 α d (fun _ ↦ 0) B = 0 := by
  simp

/-- Set of subgradient values $p \in \partial_\mu(\Lambda(s, y, u/\mu)\mu)|_{\mu=1}$ for large
controls $|u| \ge \overline{\nu}$ with $s \in [t_0, T]$, $|y| \le K$, $u \in \mathcal{U}$,
and $(s, y, u) \in \mathrm{Dom}(\Lambda)$. -/
def highPValues (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (U : Set (EuclideanSpace ℝ (Fin m))) (K νbar : ℝ) : Set EReal :=
  {q : EReal | ∃ s ∈ Icc t₀ T, ∃ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K,
    ∃ u ∈ U, νbar ≤ ‖u‖ ∧ Λ s y u < ⊤ ∧ ∃ p ∈ radialMuSubdiff Λ s y u, q = (p : EReal)}

@[simp, grind =]
theorem mem_highPValues_iff (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (U : Set (EuclideanSpace ℝ (Fin m))) (K νbar : ℝ) (q : EReal) :
    q ∈ highPValues t₀ T Λ U K νbar ↔
      ∃ s ∈ Icc t₀ T, ∃ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K,
        ∃ u ∈ U, νbar ≤ ‖u‖ ∧ Λ s y u < ⊤ ∧ ∃ p ∈ radialMuSubdiff Λ s y u, q = (p : EReal) := by
  rfl

/-- Set of subgradient values $p \in \partial_\mu(\Lambda(s, y, u/\mu)\mu)|_{\mu=1}$ for small
controls $|u| < c$ well-inside $\mathrm{Dom}(\Lambda)$ at distance $\ge \rho$ w.r.t.
$\mathrm{dist}_\chi$. -/
def lowPValues (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (U : Set (EuclideanSpace ℝ (Fin m))) (χ : DistKind) (K c ρ : ℝ) : Set EReal :=
  {q : EReal | ∃ s ∈ Icc t₀ T, ∃ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K,
    ∃ u ∈ U, ‖u‖ < c ∧ Λ s y u < ⊤ ∧ ENNReal.ofReal ρ ≤ distChi Λ t₀ T χ (s, y, u) ∧
      ∃ p ∈ radialMuSubdiff Λ s y u, q = (p : EReal)}

@[simp, grind =]
theorem mem_lowPValues_iff (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (U : Set (EuclideanSpace ℝ (Fin m))) (χ : DistKind) (K c ρ : ℝ) (q : EReal) :
    q ∈ lowPValues t₀ T Λ U χ K c ρ ↔
      ∃ s ∈ Icc t₀ T, ∃ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K,
        ∃ u ∈ U, ‖u‖ < c ∧ Λ s y u < ⊤ ∧ ENNReal.ofReal ρ ≤ distChi Λ t₀ T χ (s, y, u) ∧
          ∃ p ∈ radialMuSubdiff Λ s y u, q = (p : EReal) := by
  rfl

/-- Growth Condition `(H_B^\delta(\chi))` witnessed by specific Condition `(S)` constants
$(\kappa, A, \gamma, \varepsilon_*)$. -/
def ConditionHWitness (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (U : Set (EuclideanSpace ℝ (Fin m))) (α d B δ : ℝ) (χ : DistKind)
    (κ A : ℝ) (γ : ℝ → ℝ) (ε_star : ℝ) : Prop :=
  ConditionSWitness t₀ T Λ κ A γ ε_star ∧
    ∀ K : ℝ, 0 ≤ K → ∃ νbar > 0, ∃ c > cParam δ T α d B, ∀ ρ > 0,
      sSup (highPValues t₀ T Λ U K νbar) + (phiParam t₀ T κ A α d γ B : EReal) <
        sInf (lowPValues t₀ T Λ U χ K c ρ)

@[simp, grind =]
theorem conditionHWitness_iff (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (U : Set (EuclideanSpace ℝ (Fin m))) (α d B δ : ℝ) (χ : DistKind)
    (κ A : ℝ) (γ : ℝ → ℝ) (ε_star : ℝ) :
    ConditionHWitness t₀ T Λ U α d B δ χ κ A γ ε_star ↔
      ConditionSWitness t₀ T Λ κ A γ ε_star ∧
        ∀ K : ℝ, 0 ≤ K → ∃ νbar > 0, ∃ c > cParam δ T α d B, ∀ ρ > 0,
          sSup (highPValues t₀ T Λ U K νbar) + (phiParam t₀ T κ A α d γ B : EReal) <
            sInf (lowPValues t₀ T Λ U χ K c ρ) := by
  rfl

/-- Growth Condition `(H_B^\delta(\chi))`. -/
def ConditionH (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (U : Set (EuclideanSpace ℝ (Fin m))) (α d B δ : ℝ) (χ : DistKind) : Prop :=
  ∃ (κ A : ℝ) (γ : ℝ → ℝ) (ε_star : ℝ),
    ConditionHWitness t₀ T Λ U α d B δ χ κ A γ ε_star

@[simp, grind =]
theorem conditionH_iff (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (U : Set (EuclideanSpace ℝ (Fin m))) (α d B δ : ℝ) (χ : DistKind) :
    ConditionH t₀ T Λ U α d B δ χ ↔
      ∃ (κ A : ℝ) (γ : ℝ → ℝ) (ε_star : ℝ),
        ConditionHWitness t₀ T Λ U α d B δ χ κ A γ ε_star := by
  rfl

/-- Literal-`(S)` variant of `(H_B^\delta(\chi))` for finite-valued Lagrangians. -/
def ConditionHLiteralWitness (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (U : Set (EuclideanSpace ℝ (Fin m))) (α d B δ : ℝ) (χ : DistKind)
    (κ A : ℝ) (γ : ℝ → ℝ) (ε_star : ℝ) : Prop :=
  ConditionSLiteralWitness t₀ T Λ κ A γ ε_star ∧
    ∀ K : ℝ, 0 ≤ K → ∃ νbar > 0, ∃ c > cParam δ T α d B, ∀ ρ > 0,
      sSup (highPValues t₀ T Λ U K νbar) + (phiParam t₀ T κ A α d γ B : EReal) <
        sInf (lowPValues t₀ T Λ U χ K c ρ)

@[simp, grind =]
theorem conditionHLiteralWitness_iff (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (U : Set (EuclideanSpace ℝ (Fin m))) (α d B δ : ℝ) (χ : DistKind)
    (κ A : ℝ) (γ : ℝ → ℝ) (ε_star : ℝ) :
    ConditionHLiteralWitness t₀ T Λ U α d B δ χ κ A γ ε_star ↔
      ConditionSLiteralWitness t₀ T Λ κ A γ ε_star ∧
        ∀ K : ℝ, 0 ≤ K → ∃ νbar > 0, ∃ c > cParam δ T α d B, ∀ ρ > 0,
          sSup (highPValues t₀ T Λ U K νbar) + (phiParam t₀ T κ A α d γ B : EReal) <
            sInf (lowPValues t₀ T Λ U χ K c ρ) := by
  rfl

/-- Literal-`(S)` variant of `(H_B^\delta(\chi))`. -/
def ConditionHLiteral (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (U : Set (EuclideanSpace ℝ (Fin m))) (α d B δ : ℝ) (χ : DistKind) : Prop :=
  ∃ (κ A : ℝ) (γ : ℝ → ℝ) (ε_star : ℝ),
    ConditionHLiteralWitness t₀ T Λ U α d B δ χ κ A γ ε_star

@[simp, grind =]
theorem conditionHLiteral_iff (t₀ T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal)
    (U : Set (EuclideanSpace ℝ (Fin m))) (α d B δ : ℝ) (χ : DistKind) :
    ConditionHLiteral t₀ T Λ U α d B δ χ ↔
      ∃ (κ A : ℝ) (γ : ℝ → ℝ) (ε_star : ℝ),
        ConditionHLiteralWitness t₀ T Λ U α d B δ χ κ A γ ε_star := by
  rfl

private lemma conditionH_gap_mono {t₀ T α d B δ : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {U : Set (EuclideanSpace ℝ (Fin m))} {χ₁ χ₂ : DistKind}
    {κ A : ℝ} {γ : ℝ → ℝ}
    (hχ : ∀ ω, distChi Λ t₀ T χ₂ ω ≤ distChi Λ t₀ T χ₁ ω)
    (hH : ∀ K : ℝ, 0 ≤ K → ∃ νbar > 0, ∃ c > cParam δ T α d B, ∀ ρ > 0,
      sSup (highPValues t₀ T Λ U K νbar) + (phiParam t₀ T κ A α d γ B : EReal) <
        sInf (lowPValues t₀ T Λ U χ₁ K c ρ)) :
    ∀ K : ℝ, 0 ≤ K → ∃ νbar > 0, ∃ c > cParam δ T α d B, ∀ ρ > 0,
      sSup (highPValues t₀ T Λ U K νbar) + (phiParam t₀ T κ A α d γ B : EReal) <
        sInf (lowPValues t₀ T Λ U χ₂ K c ρ) := by
  intro K hK
  rcases hH K hK with ⟨νbar, hν, c, hc, hgap⟩
  refine ⟨νbar, hν, c, hc, fun ρ hρ ↦ (hgap ρ hρ).trans_le (sInf_le_sInf ?_)⟩
  rintro q ⟨s, hs, y, hy, u, hu, huc, hfin, hd, p, hp, rfl⟩
  exact ⟨s, hs, y, hy, u, hu, huc, hfin, hd.trans (hχ _), p, hp, rfl⟩

/-- Implication `(H_B^\delta(\infty)) \implies (H_B^\delta(u))`. -/
theorem ConditionH.control_of_infty {t₀ T α d B δ : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (h : ConditionH t₀ T Λ U α d B δ .infty) :
    ConditionH t₀ T Λ U α d B δ .control := by
  rcases h with ⟨κ, A, γ, ε_star, hS, hH⟩
  exact ⟨κ, A, γ, ε_star, hS, conditionH_gap_mono (distChi_control_le_infty Λ t₀ T) hH⟩

/-- Implication `(H_B^\delta(u)) \implies (H_B^\delta(e))`. -/
theorem ConditionH.euclid_of_control {t₀ T α d B δ : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (h : ConditionH t₀ T Λ U α d B δ .control) :
    ConditionH t₀ T Λ U α d B δ .euclid := by
  rcases h with ⟨κ, A, γ, ε_star, hS, hH⟩
  exact ⟨κ, A, γ, ε_star, hS, conditionH_gap_mono (distChi_euclid_le_control Λ t₀ T) hH⟩

/-- On finite-valued Lagrangians over $[t_0, T]$, `ConditionHWitness` and
`ConditionHLiteralWitness` are equivalent. -/
theorem conditionHWitness_iff_literal_of_finite {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (U : Set (EuclideanSpace ℝ (Fin m))) (α d B δ : ℝ) (χ : DistKind)
    (κ A : ℝ) (γ : ℝ → ℝ) (ε_star : ℝ) :
    ConditionHWitness t₀ T Λ U α d B δ χ κ A γ ε_star ↔
      ConditionHLiteralWitness t₀ T Λ U α d B δ χ κ A γ ε_star :=
  and_congr (conditionSWitness_iff_literal_of_finite hfin κ A γ ε_star) Iff.rfl

/-- On finite-valued Lagrangians over $[t_0, T]$, `ConditionH` and `ConditionHLiteral` are
equivalent. -/
theorem conditionH_iff_literal_of_finite {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (U : Set (EuclideanSpace ℝ (Fin m))) (α d B δ : ℝ) (χ : DistKind) :
    ConditionH t₀ T Λ U α d B δ χ ↔ ConditionHLiteral t₀ T Λ U α d B δ χ :=
  exists₄_congr fun κ A γ ε_star ↦
    conditionHWitness_iff_literal_of_finite hfin U α d B δ χ κ A γ ε_star

/-- Literal-`(S)` implication `(H_B^\delta(\infty)) \implies (H_B^\delta(u))`. -/
theorem ConditionHLiteral.control_of_infty {t₀ T α d B δ : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (h : ConditionHLiteral t₀ T Λ U α d B δ .infty) :
    ConditionHLiteral t₀ T Λ U α d B δ .control := by
  rcases h with ⟨κ, A, γ, ε_star, hS, hH⟩
  exact ⟨κ, A, γ, ε_star, hS, conditionH_gap_mono (distChi_control_le_infty Λ t₀ T) hH⟩

/-- Literal-`(S)` implication `(H_B^\delta(u)) \implies (H_B^\delta(e))`. -/
theorem ConditionHLiteral.euclid_of_control {t₀ T α d B δ : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (h : ConditionHLiteral t₀ T Λ U α d B δ .control) :
    ConditionHLiteral t₀ T Λ U α d B δ .euclid := by
  rcases h with ⟨κ, A, γ, ε_star, hS, hH⟩
  exact ⟨κ, A, γ, ε_star, hS, conditionH_gap_mono (distChi_euclid_le_control Λ t₀ T) hH⟩

end EffectiveDomainAndGrowth

end Papers.arxiv_2201_06158

end
