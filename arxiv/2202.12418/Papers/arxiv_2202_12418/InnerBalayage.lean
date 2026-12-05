module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Zorii, "On the role of the point at
   infinity in Deny's principle of positivity of mass for Riesz potentials",
   arXiv:2202.12418 (v1), https://arxiv.org/abs/2202.12418. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12418.ExcessiveMonotone

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Inner Riesz Balayage and Its Basic Properties

This module builds on `Papers.arxiv_2202_12418.ExcessiveMonotone` to formalize the theory of inner
$\alpha$-Riesz balayage $\mu^A$ ($0 < \alpha \le 2$, $\alpha < n$) of an arbitrary admissible
measure $\mu \in \mathfrak{M}^+$ onto an arbitrary subset $A \subseteq \mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`) in Lean with standard axioms:
1. **Superharmonic balayage class $\Gamma_{A,\mu}$ and Definition 3.2**: nonemptiness, set and
   measure monotonicity, convexity of $\Gamma_{A,\mu}$, definition of `IsInnerRieszBalayage` as
   the potential-minimizing element of $\Gamma_{A,\mu}$, uniqueness, and `innerRieszBalayage`.
2. **Finite-energy balayage $\sigma^A \in \mathcal{E}'_A$**: identification of $\sigma^A$ for
   $\sigma \in \mathcal{E}^+_\alpha$ with the orthogonal projection onto $\mathcal{E}'_A$,
   variational energy relations, and uniqueness within $\mathcal{E}'_A$ of
   $\kappa_\alpha \nu = \kappa_\alpha \sigma$ n.e. on $A$.
3. **Theorem 3.3 (existence, uniqueness, and alternative characterizations)**: existence and
   uniqueness of $\mu^A$ for arbitrary $\mu \in \mathfrak{M}^+$ and $A \subseteq \mathbb{R}^n$,
   the boundary identity $\kappa_\alpha \mu^A = \kappa_\alpha \mu$ n.e. on $A$, global domination
   $\kappa_\alpha \mu^A \le \kappa_\alpha \mu$ on $\mathbb{R}^n$, monotonicity in $A$ and $\mu$,
   symmetry characterization `(a)` against $\mathcal{E}^+_\alpha$, and monotone finite-energy
   approximation characterization `(b)`.
4. **Corollaries 3.6 and 3.8**: minimum total mass of $\mu^A$ in $\Gamma_{A,\mu}$ (in particular
   $\mu^A(\mathbb{R}^n) \le \mu(\mathbb{R}^n)$) and full reciprocity
   $\kappa_\alpha(\mu^A, \nu) = \kappa_\alpha(\mu, \nu^A)$ for $\mu, \nu \in \mathfrak{M}^+$.
5. **Theorem 3.10 (compact exhaustion convergence)**: upward-directed convergence
   $\kappa_\alpha \mu^K \uparrow \kappa_\alpha \mu^A$ pointwise and $\mu^K \to \mu^A$ vaguely as
   compact $K \uparrow A$, plus strong convergence $\mu^K \to \mu^A$ in $\mathcal{E}^+_\alpha$ when
   $\mu \in \mathcal{E}^+_\alpha$.

## Main declarations
* `Papers.arxiv_2202_12418.BalayageSuperharmonicClass`,
  `Papers.arxiv_2202_12418.IsInnerRieszBalayage`,
  `Papers.arxiv_2202_12418.innerRieszBalayage`
* `Papers.arxiv_2202_12418.memStrongEnergyClosure_innerRieszBalayage_of_isFiniteRieszEnergy`,
  `Papers.arxiv_2202_12418.rieszEnergy_innerRieszBalayage_eq`,
  `Papers.arxiv_2202_12418.eq_innerRieszBalayage_of_memStrongEnergyClosure`
* `Papers.arxiv_2202_12418.existsUnique_isInnerRieszBalayage`,
  `Papers.arxiv_2202_12418.isInnerRieszBalayage_innerRieszBalayage`,
  `Papers.arxiv_2202_12418.nearlyEverywhereOn_rieszPotential_innerRieszBalayage_eq`,
  `Papers.arxiv_2202_12418.rieszPotential_innerRieszBalayage_le`,
  `Papers.arxiv_2202_12418.tendstoVaguely_innerRieszBalayage_of_monotone_seq`,
  `Papers.arxiv_2202_12418.tendsto_rieszPotential_innerRieszBalayage_of_monotone_seq`
* `Papers.arxiv_2202_12418.measure_univ_innerRieszBalayage_le_of_mem`,
  `Papers.arxiv_2202_12418.measure_univ_innerRieszBalayage_le`,
  `Papers.arxiv_2202_12418.rieszMutualEnergy_innerRieszBalayage_comm`
* `Papers.arxiv_2202_12418.iSup_rieszPotential_innerRieszBalayage_compact`,
  `Papers.arxiv_2202_12418.tendsto_rieszPotential_innerRieszBalayage_compact`,
  `Papers.arxiv_2202_12418.tendstoVaguely_innerRieszBalayage_compact`,
  `Papers.arxiv_2202_12418.tendstoStrongly_innerRieszBalayage_compact`

## Source correspondence
* Section 3, Eq. `\label{gamma}`:
  `BalayageSuperharmonicClass`, `self_mem_balayageSuperharmonicClass`,
  `balayageSuperharmonicClass_mono_set`, `balayageSuperharmonicClass_mono_measure`,
  `convex_balayageSuperharmonicClass`.
* Section 3, Definition 3.2, Eq. `\label{e-d}`:
  `IsInnerRieszBalayage`, `eq_of_isInnerRieszBalayage`, `innerRieszBalayage`.
* Section 3, Eq. `\label{pr-cl}`, Footnote `\label{Fo1}`:
  `memStrongEnergyClosure_innerRieszBalayage_of_isFiniteRieszEnergy`,
  `isFiniteRieszEnergy_innerRieszBalayage`, `rieszEnergy_innerRieszBalayage_eq`,
  `rieszMutualEnergy_le_innerRieszBalayage`, `eq_innerRieszBalayage_of_memStrongEnergyClosure`.
* Section 3, Theorem 3.3, Eqs. `\label{ineq1}`, `(a)`
  `\label{eq-sym}`, `(b)` `\label{eq-mon}`:
  `existsUnique_isInnerRieszBalayage`, `isInnerRieszBalayage_innerRieszBalayage`,
  `isRieszAdmissible_innerRieszBalayage`,
  `nearlyEverywhereOn_rieszPotential_innerRieszBalayage_eq`,
  `rieszPotential_innerRieszBalayage_le`, `rieszPotential_innerRieszBalayage_le_of_mem`,
  `innerRieszBalayage_mono_set`, `innerRieszBalayage_mono_measure`,
  `isInnerRieszBalayage_iff_forall_isFiniteRieszEnergy_rieszMutualEnergy_eq`,
  `tendstoVaguely_innerRieszBalayage_of_monotone_seq`,
  `tendsto_rieszPotential_innerRieszBalayage_of_monotone_seq`.
* Section 3, Corollary 3.6, Eq. `\label{eq-t-m}`:
  `measure_univ_innerRieszBalayage_le_of_mem`, `measure_univ_innerRieszBalayage_le`.
* Section 3, Corollary 3.8, Eq. `\label{alt}`:
  `rieszMutualEnergy_innerRieszBalayage_comm`.
* Section 3, Theorem 3.10:
  `iSup_rieszPotential_innerRieszBalayage_compact`,
  `tendsto_rieszPotential_innerRieszBalayage_compact`,
  `tendstoVaguely_innerRieszBalayage_compact`, `tendstoStrongly_innerRieszBalayage_compact`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_12418

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Superharmonic balayage class $\Gamma_{A, \mu}$ and Definition 3.2 -/

/-- The superharmonic balayage class
$\Gamma_{A, \mu} = \{\nu \in \mathfrak{M}^+ : \kappa_\alpha \nu \ge \kappa_\alpha \mu
\text{ n.e. on } A\}$. -/
@[expose] def BalayageSuperharmonicClass (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  {ν | IsRieszAdmissible n α ν ∧
    NearlyEverywhereOn n α A (fun x ↦ rieszPotential n α μ x ≤ rieszPotential n α ν x)}

theorem balayageSuperharmonicClass_def (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    BalayageSuperharmonicClass n α A μ = {ν | IsRieszAdmissible n α ν ∧
      NearlyEverywhereOn n α A (fun x ↦ rieszPotential n α μ x ≤ rieszPotential n α ν x)} :=
  rfl

@[simp, grind =] theorem mem_balayageSuperharmonicClass_iff {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {μ ν : Measure (EuclideanSpace ℝ (Fin n))} :
    ν ∈ BalayageSuperharmonicClass n α A μ ↔
      IsRieszAdmissible n α ν ∧
        NearlyEverywhereOn n α A (fun x ↦ rieszPotential n α μ x ≤ rieszPotential n α ν x) :=
  Iff.rfl

theorem self_mem_balayageSuperharmonicClass {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsRieszAdmissible n α μ) : μ ∈ BalayageSuperharmonicClass n α A μ :=
  ⟨hμ, by rw [nearlyEverywhereOn_iff]; simp⟩

theorem balayageSuperharmonicClass_mono_set {n : ℕ} {α : ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hAB : A ⊆ B)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    BalayageSuperharmonicClass n α B μ ⊆ BalayageSuperharmonicClass n α A μ :=
  fun _ hν ↦ ⟨hν.1, hν.2.mono hAB⟩

theorem balayageSuperharmonicClass_mono_measure {n : ℕ} {α : ℝ}
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (hle : ∀ x, rieszPotential n α μ₁ x ≤ rieszPotential n α μ₂ x) :
    BalayageSuperharmonicClass n α A μ₂ ⊆ BalayageSuperharmonicClass n α A μ₁ := by
  intro ν hν
  refine ⟨hν.1, nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hν.2)⟩
  intro x hx
  exact ⟨hx.1, fun h2 ↦ hx.2 ((hle x).trans h2)⟩

/-- Convexity of $\Gamma_{A, \mu}$ for $0 < \alpha < n$. -/
theorem convex_balayageSuperharmonicClass {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (hν₁ : ν₁ ∈ BalayageSuperharmonicClass n α A μ)
    (hν₂ : ν₂ ∈ BalayageSuperharmonicClass n α A μ)
    {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hab : a + b = 1) :
    a • ν₁ + b • ν₂ ∈ BalayageSuperharmonicClass n α A μ := by
  refine ⟨(hν₁.1.smul ha).add hα0 hαn (hν₂.1.smul hb), ?_⟩
  let P : EuclideanSpace ℝ (Fin n) → Prop :=
    fun x ↦ rieszPotential n α μ x ≤ rieszPotential n α ν₁ x
  let Q : EuclideanSpace ℝ (Fin n) → Prop :=
    fun x ↦ rieszPotential n α μ x ≤ rieszPotential n α ν₂ x
  have hPm : MeasurableSet {x | ¬ P x} := by
    have heq : {x | ¬ P x} = {x | rieszPotential n α ν₁ x < rieszPotential n α μ x} := by
      ext x; simp [P]
    rw [heq]
    exact measurableSet_lt (measurable_rieszPotential n α ν₁) (measurable_rieszPotential n α μ)
  have hand := hν₁.2.and_borel_left hα0 hαn hPm hν₂.2
  refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hand)
  intro x hx
  refine ⟨hx.1, fun hPQ ↦ hx.2 ?_⟩
  calc rieszPotential n α μ x
      = (a + b) * rieszPotential n α μ x := by rw [hab, one_mul]
    _ = a * rieszPotential n α μ x + b * rieszPotential n α μ x := add_mul a b _
    _ ≤ a * rieszPotential n α ν₁ x + b * rieszPotential n α ν₂ x :=
        add_le_add (mul_le_mul_right hPQ.1 a) (mul_le_mul_right hPQ.2 b)
    _ = rieszPotential n α (a • ν₁ + b • ν₂) x := by
        rw [rieszPotential_add, rieszPotential_smul, rieszPotential_smul]

/-- **Inner $\alpha$-Riesz balayage**: $\mathrm{bal} \in \Gamma_{A, \mu}$ is the inner
$\alpha$-Riesz balayage of $\mu \in \mathfrak{M}^+$ to $A \subseteq \mathbb{R}^n$ if it has
minimum potential in $\Gamma_{A, \mu}$, i.e.,
$\kappa_\alpha \mathrm{bal}(x) \le \kappa_\alpha \nu(x)$ for all $\nu \in \Gamma_{A, \mu}$ and
$x \in \mathbb{R}^n$. -/
@[expose] def IsInnerRieszBalayage (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (μ bal : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  bal ∈ BalayageSuperharmonicClass n α A μ ∧
    ∀ ν ∈ BalayageSuperharmonicClass n α A μ, ∀ x,
      rieszPotential n α bal x ≤ rieszPotential n α ν x

theorem isInnerRieszBalayage_def (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (μ bal : Measure (EuclideanSpace ℝ (Fin n))) :
    IsInnerRieszBalayage n α A μ bal =
      (bal ∈ BalayageSuperharmonicClass n α A μ ∧
        ∀ ν ∈ BalayageSuperharmonicClass n α A μ, ∀ x,
          rieszPotential n α bal x ≤ rieszPotential n α ν x) :=
  rfl

@[simp, grind =] theorem isInnerRieszBalayage_iff {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {μ bal : Measure (EuclideanSpace ℝ (Fin n))} :
    IsInnerRieszBalayage n α A μ bal ↔
      bal ∈ BalayageSuperharmonicClass n α A μ ∧
        ∀ ν ∈ BalayageSuperharmonicClass n α A μ, ∀ x,
          rieszPotential n α bal x ≤ rieszPotential n α ν x :=
  Iff.rfl

/-- Uniqueness of the inner $\alpha$-Riesz balayage ($0 < \alpha \le 2$, $\alpha < n$). -/
theorem eq_of_isInnerRieszBalayage {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} {μ bal₁ bal₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsInnerRieszBalayage n α A μ bal₁) (h₂ : IsInnerRieszBalayage n α A μ bal₂) :
    bal₁ = bal₂ :=
  eq_of_rieszPotential_eq hα0 hα2 hαn h₁.1.1 h₂.1.1 fun x ↦
    le_antisymm (h₁.2 bal₂ h₂.1 x) (h₂.2 bal₁ h₁.1 x)

/-- The inner $\alpha$-Riesz balayage $\mu^A$ of a measure $\mu$ to $A \subseteq \mathbb{R}^n$,
defined as the unique measure satisfying `IsInnerRieszBalayage n α A μ` when it exists, and `0`
otherwise. -/
noncomputable def innerRieszBalayage (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Measure (EuclideanSpace ℝ (Fin n)) := by
  classical
  exact if h : ∃ bal, IsInnerRieszBalayage n α A μ bal then h.choose else 0

theorem innerRieszBalayage_of_exists {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} {μ bal : Measure (EuclideanSpace ℝ (Fin n))}
    (hbal : IsInnerRieszBalayage n α A μ bal) :
    innerRieszBalayage n α A μ = bal := by
  classical
  have hex : ∃ b, IsInnerRieszBalayage n α A μ b := ⟨bal, hbal⟩
  rw [innerRieszBalayage, dite_eq_left hex]
  exact eq_of_isInnerRieszBalayage hα0 hα2 hαn hex.choose_spec hbal

/-! ### 2. Finite-energy balayage $\sigma^A \in \mathcal{E}'_A$ -/

private theorem abs_rieszMutualEnergy_toReal_sub_le {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {μ₁ μ₂ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ₁ : IsFiniteRieszEnergy n α μ₁) (hμ₂ : IsFiniteRieszEnergy n α μ₂)
    (hν : IsFiniteRieszEnergy n α ν) :
    |(rieszMutualEnergy n α μ₁ ν).toReal - (rieszMutualEnergy n α μ₂ ν).toReal| ≤
      √(rieszEnergyDistSq n α μ₁ μ₂) * √(rieszEnergy n α ν).toReal := by
  have hnorm_ν : ‖rieszLpFeature hαn hν‖ = √(rieszEnergy n α ν).toReal := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      inner_rieszLpFeature hαn hν hν, rieszEnergy_def]
  calc |(rieszMutualEnergy n α μ₁ ν).toReal - (rieszMutualEnergy n α μ₂ ν).toReal|
      = ‖⟪rieszLpFeature hαn hμ₁ - rieszLpFeature hαn hμ₂, rieszLpFeature hαn hν⟫_ℝ‖ := by
        rw [← inner_rieszLpFeature hαn hμ₁ hν, ← inner_rieszLpFeature hαn hμ₂ hν,
          ← inner_sub_left, Real.norm_eq_abs]
    _ ≤ ‖rieszLpFeature hαn hμ₁ - rieszLpFeature hαn hμ₂‖ * ‖rieszLpFeature hαn hν‖ :=
        norm_inner_le_norm _ _
    _ = √(rieszEnergyDistSq n α μ₁ μ₂) * √(rieszEnergy n α ν).toReal := by
        rw [← Real.sqrt_sq (norm_nonneg (rieszLpFeature hαn hμ₁ - rieszLpFeature hαn hμ₂)),
          ← rieszEnergyDistSq_eq_lp_norm_sub_sq hαn hμ₁ hμ₂, hnorm_ν]

private theorem tendsto_rieszMutualEnergy_left_of_tendstoStrongly {n : ℕ} {α : ℝ}
    (hαn : α < (n : ℝ))
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin n))} {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμs : ∀ k, IsFiniteRieszEnergy n α (μs k)) (hμ : IsFiniteRieszEnergy n α μ)
    (hν : IsFiniteRieszEnergy n α ν) (hstr : TendstoStrongly α atTop μs μ) :
    Tendsto (fun k ↦ rieszMutualEnergy n α (μs k) ν) atTop
      (𝓝 (rieszMutualEnergy n α μ ν)) := by
  have hreal : Tendsto (fun k ↦ (rieszMutualEnergy n α (μs k) ν).toReal) atTop
      (𝓝 (rieszMutualEnergy n α μ ν).toReal) := by
    rw [← sub_zero (rieszMutualEnergy n α μ ν).toReal]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun k ↦ by
        simpa only [sub_zero, Real.norm_eq_abs] using
          abs_rieszMutualEnergy_toReal_sub_le hαn (hμs k) hμ hν) ?_)
    have hsqrt : Tendsto (fun k ↦ √(rieszEnergyDistSq n α (μs k) μ)) atTop (𝓝 0) := by
      have h' := Real.continuous_sqrt.continuousAt.tendsto.comp hstr
      simpa only [Function.comp_def, Real.sqrt_zero] using h'
    simpa only [zero_mul] using hsqrt.mul_const (√(rieszEnergy n α ν).toReal)
  rw [← ENNReal.ofReal_toReal (rieszMutualEnergy_lt_top hμ hν).ne]
  exact ((ENNReal.continuous_ofReal.tendsto _).comp hreal).congr fun k ↦
    ENNReal.ofReal_toReal (rieszMutualEnergy_lt_top (hμs k) hν).ne

private theorem ae_of_nearlyEverywhereOn_of_isConcentratedOn {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {P : EuclideanSpace ℝ (Fin n) → Prop}
    (hPm : MeasurableSet {x | ¬ P x}) (hP : NearlyEverywhereOn n α A P)
    {ρ : Measure (EuclideanSpace ℝ (Fin n))} (hρ : IsFiniteRieszEnergy n α ρ)
    (hρA : IsConcentratedOn ρ A) :
    ∀ᵐ x ∂ρ, P x := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := {x | ¬ P x}
  have hnull_diff : ρ (B \ A) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) (isConcentratedOn_iff.mp hρA)
  have hAB_eq : {x ∈ A | ¬ P x} = B \ (B \ A) := by
    ext x; simp [B, and_comm]
  have hnm : NullMeasurableSet {x ∈ A | ¬ P x} ρ := by
    rw [hAB_eq]
    exact hPm.nullMeasurableSet.diff (NullMeasurableSet.of_null hnull_diff)
  have hae₁ := ae_of_nearlyEverywhereOn hP hρ hnm
  have hae₂ : ∀ᵐ x ∂ρ, x ∈ A := ae_iff.mpr (isConcentratedOn_iff.mp hρA)
  filter_upwards [hae₁, hae₂] with x h1 h2
  exact h1 h2

private theorem eq_of_memStrongEnergyClosure_of_rieszPotential_le_of_nearlyEverywhereOn_ge
    {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} {π τ : Measure (EuclideanSpace ℝ (Fin n))}
    (hπ : MemStrongEnergyClosure n α A π) (hτ : IsRieszAdmissible n α τ)
    (hle : ∀ x, rieszPotential n α τ x ≤ rieszPotential n α π x)
    (hge : NearlyEverywhereOn n α A (fun x ↦ rieszPotential n α π x ≤ rieszPotential n α τ x)) :
    τ = π := by
  have hτ_fin : IsFiniteRieszEnergy n α τ :=
    isFiniteRieszEnergy_of_rieszPotential_le hτ hπ.1 hle
  have := hπ.1.isLocallyFiniteMeasure; have := hτ_fin.isLocallyFiniteMeasure
  obtain ⟨hπ_fin, πs, hπs, hπ_str⟩ := hπ
  have hPm : MeasurableSet {x | ¬ (rieszPotential n α π x ≤ rieszPotential n α τ x)} := by
    have heq : {x | ¬ (rieszPotential n α π x ≤ rieszPotential n α τ x)} =
        {x | rieszPotential n α τ x < rieszPotential n α π x} := by ext x; simp
    rw [heq]
    exact measurableSet_lt (measurable_rieszPotential n α τ) (measurable_rieszPotential n α π)
  have hmut_k : ∀ k : ℕ, rieszMutualEnergy n α (πs k) τ = rieszMutualEnergy n α (πs k) π :=
    fun k ↦ by
      have hae := ae_of_nearlyEverywhereOn_of_isConcentratedOn hPm hge (hπs k).1 (hπs k).2
      exact lintegral_congr_ae (hae.mono fun x hx ↦ le_antisymm (hle x) hx)
  have hlim₁ := tendsto_rieszMutualEnergy_left_of_tendstoStrongly hαn
    (fun k ↦ (hπs k).1) hπ_fin hτ_fin hπ_str
  have hlim₂ := tendsto_rieszMutualEnergy_left_of_tendstoStrongly hαn
    (fun k ↦ (hπs k).1) hπ_fin hπ_fin hπ_str
  have hmut_eq : rieszMutualEnergy n α π τ = rieszEnergy n α π :=
    tendsto_nhds_unique hlim₁ (hlim₂.congr fun k ↦ (hmut_k k).symm)
  have hE_le : rieszEnergy n α τ ≤ rieszEnergy n α π :=
    rieszEnergy_le_of_rieszPotential_le hle
  have hdist_le : rieszEnergyDistSq n α π τ ≤ 0 := by
    rw [rieszEnergyDistSq_def, hmut_eq]
    linarith [ENNReal.toReal_mono hπ_fin.rieszEnergy_lt_top.ne hE_le]
  exact ((rieszEnergyDistSq_eq_zero_iff hα0 hαn hπ_fin hτ_fin).mp
    (le_antisymm hdist_le (rieszEnergyDistSq_nonneg hαn hπ_fin hτ_fin))).symm

private theorem nearlyEverywhereOn_of_memStrongEnergyClosure_projection {n : ℕ} {α : ℝ}
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {σ π : Measure (EuclideanSpace ℝ (Fin n))}
    (hσ : IsFiniteRieszEnergy n α σ) (hπ_mem : MemStrongEnergyClosure n α A π)
    (hπ_var : ∀ ν : Measure (EuclideanSpace ℝ (Fin n)), MemStrongEnergyClosure n α A ν →
      rieszMutualEnergy n α σ ν ≤ rieszMutualEnergy n α π ν) :
    NearlyEverywhereOn n α A (fun x ↦ rieszPotential n α σ x ≤ rieszPotential n α π x) := by
  have := hσ.isLocallyFiniteMeasure; have := hπ_mem.1.isLocallyFiniteMeasure
  let E_bad := {x ∈ A | ¬ (rieszPotential n α σ x ≤ rieszPotential n α π x)}
  rw [nearlyEverywhereOn_iff]
  by_contra hne0
  have hpos : 0 < innerRieszCapacity n α E_bad := pos_iff_ne_zero.mpr hne0
  rw [innerRieszCapacity_eq_iSup_isCompact] at hpos
  obtain ⟨K, hKc, hK_sub, hK_pos⟩ := by simpa only [lt_iSup_iff] using hpos
  obtain ⟨τ, hτ_fin, hτ_conc, hτ_1⟩ := innerRieszCapacity_pos_iff.mp hK_pos
  have := hτ_fin.isLocallyFiniteMeasure
  have hτ_A : IsConcentratedOn τ A := by
    rw [isConcentratedOn_iff]
    exact measure_mono_null (compl_subset_compl.mpr (hK_sub.trans fun _ hx ↦ hx.1)) hτ_conc
  have hvar := hπ_var τ (memStrongEnergyClosure_of_isConcentratedOn hτ_fin hτ_A)
  have hae_K : ∀ᵐ x ∂τ, x ∈ K := ae_iff.mpr (isConcentratedOn_iff.mp hτ_conc)
  have hae_lt : ∀ᵐ x ∂τ, rieszPotential n α π x < rieszPotential n α σ x :=
    hae_K.mono fun x hxK ↦ not_le.mp (hK_sub hxK).2
  have hlt_top : rieszMutualEnergy n α π τ < ⊤ := rieszMutualEnergy_lt_top hπ_mem.1 hτ_fin
  have hsum : rieszMutualEnergy n α σ τ =
      rieszMutualEnergy n α π τ +
        ∫⁻ x, (rieszPotential n α σ x - rieszPotential n α π x) ∂τ := by
    rw [rieszMutualEnergy_comm σ τ, rieszMutualEnergy_comm π τ,
      rieszMutualEnergy_def, rieszMutualEnergy_def,
      ← lintegral_add_left (measurable_rieszPotential n α π)]
    exact lintegral_congr_ae (hae_lt.mono fun x hx ↦
      (add_tsub_cancel_of_le hx.le).symm)
  have hdiff_ne0 : ∫⁻ x, (rieszPotential n α σ x - rieszPotential n α π x) ∂τ ≠ 0 := by
    intro h0
    have hmeas_diff : Measurable (fun x ↦ rieszPotential n α σ x - rieszPotential n α π x) :=
      (measurable_rieszPotential n α σ).sub (measurable_rieszPotential n α π)
    have hae0 := (lintegral_eq_zero_iff hmeas_diff).mp h0
    have : NeZero τ := ⟨fun hτ0 ↦ by simp [hτ0] at hτ_1⟩
    obtain ⟨x, hlt, heq0⟩ := (hae_lt.and hae0).exists
    exact (tsub_pos_of_lt hlt).ne' heq0
  have hstrict : rieszMutualEnergy n α π τ < rieszMutualEnergy n α σ τ := by
    rw [hsum]
    exact ENNReal.lt_add_right hlt_top.ne hdiff_ne0
  exact not_lt.mpr hvar hstrict

private theorem rieszPotential_le_of_isClosed_projection {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsClosed F)
    {σ π : Measure (EuclideanSpace ℝ (Fin n))}
    (hσ : IsFiniteRieszEnergy n α σ) (hπ_mem : MemStrongEnergyClosure n α F π)
    (hπ_eq : rieszEnergy n α π = rieszMutualEnergy n α σ π)
    (hπ_var : ∀ ν : Measure (EuclideanSpace ℝ (Fin n)), MemStrongEnergyClosure n α F ν →
      rieszMutualEnergy n α σ ν ≤ rieszMutualEnergy n α π ν) :
    ∀ x, rieszPotential n α π x ≤ rieszPotential n α σ x := by
  have := hσ.isLocallyFiniteMeasure; have := hπ_mem.1.isLocallyFiniteMeasure
  have hπ_conc : IsConcentratedOn π F :=
    ((memStrongEnergyClosure_iff_of_isClosed hα0 hαn hF).mp hπ_mem).2
  have hne_F := nearlyEverywhereOn_of_memStrongEnergyClosure_projection F hσ hπ_mem hπ_var
  have hPm : MeasurableSet {x | ¬ (rieszPotential n α σ x ≤ rieszPotential n α π x)} := by
    have heq : {x | ¬ (rieszPotential n α σ x ≤ rieszPotential n α π x)} =
        {x | rieszPotential n α π x < rieszPotential n α σ x} := by ext x; simp
    rw [heq]
    exact measurableSet_lt (measurable_rieszPotential n α π) (measurable_rieszPotential n α σ)
  have hae_ge : ∀ᵐ x ∂π, rieszPotential n α σ x ≤ rieszPotential n α π x :=
    ae_of_nearlyEverywhereOn_of_isConcentratedOn hPm hne_F hπ_mem.1 hπ_conc
  have hint_eq : ∫⁻ x, rieszPotential n α π x ∂π = ∫⁻ x, rieszPotential n α σ x ∂π := by
    rw [← rieszMutualEnergy_def, ← rieszEnergy_def, hπ_eq, rieszMutualEnergy_comm σ π,
      rieszMutualEnergy_def]
  have hadd : (∫⁻ x, rieszPotential n α σ x ∂π) +
      (∫⁻ x, (rieszPotential n α π x - rieszPotential n α σ x) ∂π) =
      (∫⁻ x, rieszPotential n α σ x ∂π) + 0 := by
    rw [← lintegral_add_left (measurable_rieszPotential n α σ),
      lintegral_congr_ae (hae_ge.mono fun x hx ↦ add_tsub_cancel_of_le hx),
      ← hint_eq, add_zero]
  have hdiff_zero : ∫⁻ x, (rieszPotential n α π x - rieszPotential n α σ x) ∂π = 0 :=
    (ENNReal.add_right_inj (hint_eq ▸ hπ_mem.1.rieszEnergy_lt_top.ne)).mp hadd
  have hae_le : ∀ᵐ x ∂π, rieszPotential n α π x ≤ rieszPotential n α σ x := by
    have hmeas_diff : Measurable (fun x ↦ rieszPotential n α π x - rieszPotential n α σ x) :=
      (measurable_rieszPotential n α π).sub (measurable_rieszPotential n α σ)
    exact ((lintegral_eq_zero_iff hmeas_diff).mp hdiff_zero).mono fun _ hx ↦
      tsub_eq_zero_iff_le.mp hx
  exact rieszPotential_le_of_ae_le hα0 hα2 hαn hπ_mem.1 hσ.isRieszAdmissible hae_le

private theorem rieszEnergyDistSq_restrict_eq {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {ρ : Measure (EuclideanSpace ℝ (Fin n))} (hρ : IsFiniteRieszEnergy n α ρ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSm : MeasurableSet S) :
    rieszEnergyDistSq n α (ρ.restrict S) ρ = (rieszEnergy n α (ρ.restrict Sᶜ)).toReal := by
  have hsplit : ρ.restrict S + ρ.restrict Sᶜ = ρ := Measure.restrict_add_restrict_compl hSm
  have hfeat : rieszLpFeature hαn (hρ.restrict S) - rieszLpFeature hαn hρ =
      -rieszLpFeature hαn (hρ.restrict Sᶜ) := by
    have hadd := rieszLpFeature_add hαn (hρ.restrict S) (hρ.restrict Sᶜ)
    have heq_f : rieszLpFeature hαn ((hρ.restrict S).add (hρ.restrict Sᶜ)) =
        rieszLpFeature hαn hρ := by
      congr 1
    rw [hadd] at heq_f
    rw [← heq_f]
    abel
  rw [rieszEnergyDistSq_eq_lp_norm_sub_sq hαn (hρ.restrict S) hρ, hfeat, norm_neg,
    ← real_inner_self_eq_norm_sq, inner_rieszLpFeature hαn (hρ.restrict Sᶜ) (hρ.restrict Sᶜ),
    rieszEnergy_def]

private theorem tendsto_rieszEnergyDistSq_restrict_of_monotone {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {ρ : Measure (EuclideanSpace ℝ (Fin n))} (hρ : IsFiniteRieszEnergy n α ρ)
    {S : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hSm : ∀ m, MeasurableSet (S m))
    (hS_mono : Monotone S) (hS_null : ρ (⋂ m : ℕ, (S m)ᶜ) = 0) :
    Tendsto (fun m ↦ rieszEnergyDistSq n α (ρ.restrict (S m)) ρ) atTop (𝓝 0) := by
  have := hρ.isLocallyFiniteMeasure
  have hf_meas : ∀ m, Measurable (((S m)ᶜ ×ˢ (S m)ᶜ).indicator
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        rieszKernel n α p.1 p.2)) := fun m ↦
    (measurable_rieszKernel n α).indicator ((hSm m).compl.prod (hSm m).compl)
  have hf_le : ∀ m, ∀ᵐ p ∂(ρ.prod ρ),
      ((S m)ᶜ ×ˢ (S m)ᶜ).indicator (fun q ↦ rieszKernel n α q.1 q.2) p ≤
        rieszKernel n α p.1 p.2 := fun m ↦
    Eventually.of_forall fun p ↦ indicator_le_self _ _ p
  have hf_lim : ∀ᵐ p ∂(ρ.prod ρ), Tendsto
      (fun m ↦ ((S m)ᶜ ×ˢ (S m)ᶜ).indicator (fun q ↦ rieszKernel n α q.1 q.2) p)
      atTop (𝓝 0) := by
    have hprod_null : (ρ.prod ρ)
        ((⋂ m : ℕ, (S m)ᶜ) ×ˢ univ ∪ univ ×ˢ (⋂ m : ℕ, (S m)ᶜ)) = 0 := by
      refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod, hS_null, zero_mul]
      · rw [Measure.prod_prod, hS_null, mul_zero]
    have hset_null : (ρ.prod ρ)
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          ¬ (p.1 ∉ (⋂ m : ℕ, (S m)ᶜ) ∧ p.2 ∉ (⋂ m : ℕ, (S m)ᶜ))} = 0 :=
      measure_mono_null (fun p hp ↦ by
        by_cases h1 : p.1 ∈ ⋂ m : ℕ, (S m)ᶜ
        · exact Or.inl ⟨h1, trivial⟩
        · exact Or.inr ⟨trivial, by push Not at hp; exact hp h1⟩) hprod_null
    filter_upwards [ae_iff.mpr hset_null] with p hp
    obtain ⟨m₁, hm₁⟩ := by simpa using hp.1
    refine tendsto_atTop_of_eventually_const (i₀ := m₁) fun m hm ↦ ?_
    have hnot_mem : p ∉ (S m)ᶜ ×ˢ (S m)ᶜ := fun hmem ↦ hmem.1 (hS_mono hm hm₁)
    exact indicator_of_notMem hnot_mem _
  have hbound_ne :
      (∫⁻ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        rieszKernel n α p.1 p.2 ∂(ρ.prod ρ)) ≠ ⊤ := by
    rw [← rieszMutualEnergy_eq_lintegral_prod, ← rieszEnergy_def]
    exact hρ.rieszEnergy_lt_top.ne
  have hdct := tendsto_lintegral_of_dominated_convergence
    (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ rieszKernel n α p.1 p.2)
    hf_meas hf_le hbound_ne hf_lim
  have hE_eq : ∀ m,
      (∫⁻ p, ((S m)ᶜ ×ˢ (S m)ᶜ).indicator (fun q ↦ rieszKernel n α q.1 q.2) p ∂(ρ.prod ρ)) =
        rieszEnergy n α (ρ.restrict (S m)ᶜ) := fun m ↦ by
    rw [rieszEnergy_def, rieszMutualEnergy_eq_lintegral_prod, Measure.prod_restrict,
      lintegral_indicator ((hSm m).compl.prod (hSm m).compl)]
  simp_rw [hE_eq, lintegral_zero] at hdct
  have hreal : Tendsto (fun m ↦ (rieszEnergy n α (ρ.restrict (S m)ᶜ)).toReal) atTop (𝓝 0) := by
    have h0 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hdct
    simpa only [Function.comp_def, ENNReal.toReal_zero] using h0
  exact hreal.congr fun m ↦ (rieszEnergyDistSq_restrict_eq hαn hρ (hSm m)).symm

private theorem exists_isCompact_subset_rieszEnergyDistSq_lt {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} {ρ : Measure (EuclideanSpace ℝ (Fin n))}
    (hρ : IsFiniteRieszEnergy n α ρ) (hρA : IsConcentratedOn ρ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ K ⊆ A ∧
      rieszEnergyDistSq n α (ρ.restrict K) ρ < ε := by
  let E := EuclideanSpace ℝ (Fin n)
  have := hρ.isLocallyFiniteMeasure
  have hreg : ρ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ρ
  have hball_lim : Tendsto
      (fun N : ℕ ↦ rieszEnergyDistSq n α (ρ.restrict (closedBall (0 : E) N)) ρ) atTop (𝓝 0) := by
    refine tendsto_rieszEnergyDistSq_restrict_of_monotone hαn hρ
      (fun _ ↦ measurableSet_closedBall)
      (fun _ _ h ↦ closedBall_subset_closedBall (Nat.cast_le.mpr h)) ?_
    have hemp : (⋂ N : ℕ, (closedBall (0 : E) N)ᶜ) = ∅ := by
      rw [← compl_iUnion, iUnion_closedBall_nat, compl_univ]
    rw [hemp, measure_empty]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hball_lim (ε / 4) (by positivity)
  have hN_lt : rieszEnergyDistSq n α (ρ.restrict (closedBall (0 : E) N)) ρ < ε / 4 := by
    have h0 := hN N le_rfl
    rw [Real.dist_0_eq_abs,
      abs_of_nonneg (rieszEnergyDistSq_nonneg hαn (hρ.restrict _) hρ)] at h0
    exact h0
  let BN : Set E := (toMeasurable ρ Aᶜ)ᶜ ∩ closedBall (0 : E) N
  have hBNm : MeasurableSet BN :=
    (measurableSet_toMeasurable ρ Aᶜ).compl.inter measurableSet_closedBall
  have hBNA : BN ⊆ A := inter_subset_left.trans (compl_subset_comm.mp (subset_toMeasurable ρ Aᶜ))
  have hBN_lt : ρ BN < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (isCompact_closedBall (0 : E) N).measure_lt_top
  have hex_C : ∀ m : ℕ, ∃ C : Set E, IsCompact C ∧ C ⊆ BN ∧
      ρ (BN \ C) ≤ 1 / ((m : ℝ≥0∞) + 2) := fun m ↦ by
    by_cases h0 : ρ BN = 0
    · exact ⟨∅, isCompact_empty, empty_subset _, by simp [h0]⟩
    · have hsup := hBNm.measure_eq_iSup_isCompact_of_ne_top hBN_lt.ne
      have hlt : ρ BN - 1 / ((m : ℝ≥0∞) + 2) < ρ BN :=
        ENNReal.sub_lt_self hBN_lt.ne h0 (by simp)
      have hlt' : ρ BN - 1 / ((m : ℝ≥0∞) + 2) <
          ⨆ (K : Set E) (_ : K ⊆ BN) (_ : IsCompact K), ρ K := hsup ▸ hlt
      obtain ⟨C, hCBN, hCc, hClt⟩ := by simpa only [lt_iSup_iff] using hlt'
      refine ⟨C, hCc, hCBN, ?_⟩
      rw [measure_sdiff hCBN hCc.measurableSet.nullMeasurableSet
        (measure_ne_top_of_subset hCBN hBN_lt.ne), tsub_le_iff_left, add_comm]
      exact tsub_le_iff_left.mp hClt.le
  choose C hCc hCBN hCdiff using hex_C
  let K : ℕ → Set E := fun m ↦ ⋃ i ≤ m, C i
  have hKc : ∀ m, IsCompact (K m) := fun m ↦
    (finite_le_nat m).isCompact_biUnion fun i _ ↦ hCc i
  have hKA : ∀ m, K m ⊆ A := fun m ↦ iUnion₂_subset fun i _ ↦ (hCBN i).trans hBNA
  have hK_mono : Monotone K := fun m₁ m₂ hm ↦
    iUnion₂_subset fun i hi ↦ subset_iUnion₂_of_subset i (hi.trans hm) Subset.rfl
  let ρN : Measure E := ρ.restrict (closedBall (0 : E) N)
  have hρN_fin : IsFiniteRieszEnergy n α ρN := hρ.restrict (closedBall (0 : E) N)
  have hρN_null : ρN (⋂ m : ℕ, (K m)ᶜ) = 0 := by
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ≥0∞) + 2)⁻¹) atTop (𝓝 0) :=
      ENNReal.inv_top ▸ _root_.tendsto_inv_iff.mpr (by
        simpa using
          (ENNReal.tendsto_nat_nhds_top.add (tendsto_const_nhds (x := (2 : ℝ≥0∞)))))
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto' hinv fun m ↦ ?_)
    have hsub : (⋂ j : ℕ, (K j)ᶜ) ∩ closedBall (0 : E) N ⊆
        toMeasurable ρ Aᶜ ∪ (BN \ C m) := by
      rintro x ⟨hx_inter, hx_ball⟩
      by_cases hx_meas : x ∈ toMeasurable ρ Aᶜ
      · exact Or.inl hx_meas
      · refine Or.inr ⟨⟨hx_meas, hx_ball⟩, fun hxC ↦ ?_⟩
        exact (mem_iInter.mp hx_inter m) (mem_iUnion₂.mpr ⟨m, le_rfl, hxC⟩)
    rw [Measure.restrict_apply (MeasurableSet.iInter fun j ↦ (hKc j).measurableSet.compl),
      ← one_div]
    calc ρ ((⋂ j : ℕ, (K j)ᶜ) ∩ closedBall (0 : E) N)
        ≤ ρ (toMeasurable ρ Aᶜ ∪ (BN \ C m)) := measure_mono hsub
      _ ≤ ρ (toMeasurable ρ Aᶜ) + ρ (BN \ C m) := measure_union_le _ _
      _ ≤ 1 / ((m : ℝ≥0∞) + 2) := by
          rw [measure_toMeasurable Aᶜ, isConcentratedOn_iff.mp hρA, zero_add]
          exact hCdiff m
  have hKm_lim := tendsto_rieszEnergyDistSq_restrict_of_monotone hαn hρN_fin
    (fun m ↦ (hKc m).measurableSet) hK_mono hρN_null
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hKm_lim (ε / 4) (by positivity)
  have hM_lt : rieszEnergyDistSq n α (ρN.restrict (K M)) ρN < ε / 4 := by
    have h0 := hM M le_rfl
    rw [Real.dist_0_eq_abs,
      abs_of_nonneg (rieszEnergyDistSq_nonneg hαn (hρN_fin.restrict _) hρN_fin)] at h0
    exact h0
  have hrest_eq : ρN.restrict (K M) = ρ.restrict (K M) := by
    dsimp only [ρN]
    rw [Measure.restrict_restrict (hKc M).measurableSet,
      inter_eq_left.mpr ((iUnion₂_subset fun i _ ↦ (hCBN i).trans inter_subset_right))]
  rw [hrest_eq] at hM_lt
  refine ⟨K M, hKc M, hKA M, ?_⟩
  have htri := sqrt_rieszEnergyDistSq_le_add hαn (hρ.restrict (K M)) hρN_fin hρ
  have hs1 : √(rieszEnergyDistSq n α (ρ.restrict (K M)) ρN) < √ε / 2 := by
    calc √(rieszEnergyDistSq n α (ρ.restrict (K M)) ρN)
        < √(ε / 4) := Real.sqrt_lt_sqrt (rieszEnergyDistSq_nonneg hαn (hρ.restrict _) hρN_fin) hM_lt
      _ = √ε / 2 := by
          rw [Real.sqrt_div hε.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hs2 : √(rieszEnergyDistSq n α ρN ρ) < √ε / 2 := by
    calc √(rieszEnergyDistSq n α ρN ρ)
        < √(ε / 4) := Real.sqrt_lt_sqrt (rieszEnergyDistSq_nonneg hαn hρN_fin hρ) hN_lt
      _ = √ε / 2 := by
          rw [Real.sqrt_div hε.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hlt_sqrt : √(rieszEnergyDistSq n α (ρ.restrict (K M)) ρ) < √ε := by linarith
  calc rieszEnergyDistSq n α (ρ.restrict (K M)) ρ
      = (√(rieszEnergyDistSq n α (ρ.restrict (K M)) ρ)) ^ 2 :=
        (Real.sq_sqrt (rieszEnergyDistSq_nonneg hαn (hρ.restrict _) hρ)).symm
    _ < (√ε) ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (rieszEnergyDistSq n α (ρ.restrict (K M)) ρ)])
          hlt_sqrt
    _ = ε := Real.sq_sqrt hε.le

private theorem isInnerRieszBalayage_of_isFiniteRieszEnergy_projection {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {σ π : Measure (EuclideanSpace ℝ (Fin n))}
    (hσ : IsFiniteRieszEnergy n α σ) (hπ_mem : MemStrongEnergyClosure n α A π)
    (hπ_min : ∀ ν : Measure (EuclideanSpace ℝ (Fin n)), MemStrongEnergyClosure n α A ν →
      rieszEnergyDistSq n α σ π ≤ rieszEnergyDistSq n α σ ν)
    (hπ_var : ∀ ν : Measure (EuclideanSpace ℝ (Fin n)), MemStrongEnergyClosure n α A ν →
      rieszMutualEnergy n α σ ν ≤ rieszMutualEnergy n α π ν) :
    IsInnerRieszBalayage n α A σ π := by
  let E := EuclideanSpace ℝ (Fin n)
  have := hσ.isLocallyFiniteMeasure; have := hπ_mem.1.isLocallyFiniteMeasure
  have hne_A := nearlyEverywhereOn_of_memStrongEnergyClosure_projection A hσ hπ_mem hπ_var
  have hπ_bal : π ∈ BalayageSuperharmonicClass n α A σ := ⟨hπ_mem.1.isRieszAdmissible, hne_A⟩
  have hπ_le_σ : ∀ x, rieszPotential n α π x ≤ rieszPotential n α σ x := by
    have hπ_mem₀ := hπ_mem
    obtain ⟨hπ_fin, ρs, hρs, hρ_str⟩ := hπ_mem
    have hex_F : ∀ m : ℕ, ∃ F : Set E, IsCompact F ∧ F ⊆ A ∧
        rieszEnergyDistSq n α ((ρs m).restrict F) (ρs m) < (1 / ((m : ℝ) + 1)) ^ 2 :=
      fun m ↦ exists_isCompact_subset_rieszEnergyDistSq_lt hαn (hρs m).1 (hρs m).2 (by positivity)
    choose F hFc hFA hF_dist using hex_F
    let K : ℕ → Set E := fun m ↦ ⋃ i ≤ m, F i
    have hKc : ∀ m, IsCompact (K m) := fun m ↦
      (finite_le_nat m).isCompact_biUnion fun i _ ↦ hFc i
    have hKA : ∀ m, K m ⊆ A := fun m ↦ iUnion₂_subset fun i _ ↦ hFA i
    let νs : ℕ → Measure E := fun m ↦ (ρs m).restrict (K m)
    have hνs_fin : ∀ m, IsFiniteRieszEnergy n α (νs m) := fun m ↦ (hρs m).1.restrict (K m)
    have hνs_conc : ∀ m, IsConcentratedOn (νs m) (K m) := fun m ↦ by
      rw [isConcentratedOn_iff, Measure.restrict_apply (hKc m).measurableSet.compl,
        compl_inter_self, measure_empty]
    have hνs_str : TendstoStrongly α atTop νs π := by
      rw [tendstoStrongly_iff]
      have htri : ∀ m : ℕ, √(rieszEnergyDistSq n α (νs m) π) ≤
          1 / ((m : ℝ) + 1) + √(rieszEnergyDistSq n α (ρs m) π) := fun m ↦ by
        have hsub_Km : F m ⊆ K m := subset_iUnion₂_of_subset m le_rfl Subset.rfl
        have hcomp_le : (K m)ᶜ ⊆ (F m)ᶜ := compl_subset_compl.mpr hsub_Km
        have hdist_le : rieszEnergyDistSq n α (νs m) (ρs m) ≤
            rieszEnergyDistSq n α ((ρs m).restrict (F m)) (ρs m) := by
          rw [rieszEnergyDistSq_restrict_eq hαn (hρs m).1 (hKc m).measurableSet,
            rieszEnergyDistSq_restrict_eq hαn (hρs m).1 (hFc m).measurableSet]
          exact ENNReal.toReal_mono ((hρs m).1.restrict _).rieszEnergy_lt_top.ne
            (rieszEnergy_mono (Measure.restrict_mono hcomp_le le_rfl))
        have h1 := sqrt_rieszEnergyDistSq_le_add hαn (hνs_fin m) (hρs m).1 hπ_fin
        have h2 : √(rieszEnergyDistSq n α (νs m) (ρs m)) ≤ 1 / ((m : ℝ) + 1) :=
          (Real.sqrt_le_sqrt (hdist_le.trans (hF_dist m).le)).trans_eq
            (Real.sqrt_sq (by positivity))
        linarith
      have h0_lim : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) + √(rieszEnergyDistSq n α (ρs m) π))
          atTop (𝓝 0) := by
        have h2 : Tendsto (fun m ↦ √(rieszEnergyDistSq n α (ρs m) π)) atTop (𝓝 0) := by
          have h' := Real.continuous_sqrt.continuousAt.tendsto.comp hρ_str
          simpa only [Function.comp_def, Real.sqrt_zero] using h'
        simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.add h2
      have hsq_lim : Tendsto (fun m ↦ √(rieszEnergyDistSq n α (νs m) π)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0_lim
          (fun _ ↦ Real.sqrt_nonneg _) htri
      simpa using (hsq_lim.pow 2).congr fun m ↦
        Real.sq_sqrt (rieszEnergyDistSq_nonneg hαn (hνs_fin m) hπ_fin)
    have hex_πm : ∀ m : ℕ, ∃ πm : Measure E,
        MemStrongEnergyClosure n α (K m) πm ∧
        rieszEnergyDistSq n α σ πm ≤ rieszEnergyDistSq n α σ (νs m) ∧
        ∀ x, rieszPotential n α πm x ≤ rieszPotential n α σ x := fun m ↦ by
      obtain ⟨πm, ⟨hπm_mem, hπm_min, hπm_eq, hπm_var⟩, _⟩ :=
        existsUnique_memStrongEnergyClosure_projection hα0 hαn (K m) hσ
      exact ⟨πm, hπm_mem,
        hπm_min (νs m) (memStrongEnergyClosure_of_isConcentratedOn (hνs_fin m) (hνs_conc m)),
        rieszPotential_le_of_isClosed_projection hα0 hα2 hαn (hKc m).isClosed hσ
          hπm_mem hπm_eq hπm_var⟩
    choose πs hπs_mem hπs_min hπs_le using hex_πm
    have hπs_str : TendstoStrongly α atTop πs π := by
      rw [tendstoStrongly_iff]
      have h_par_bd : ∀ m : ℕ, rieszEnergyDistSq n α (πs m) π ≤
          2 * (rieszEnergyDistSq n α σ (νs m) - rieszEnergyDistSq n α σ π) := fun m ↦ by
        have h_par := rieszEnergyDistSq_add_rieszEnergyDistSq hαn hσ hσ hπ_fin (hπs_mem m).1
        have hdiff0 : rieszEnergyDistSq n α (σ + πs m) (π + σ) =
            rieszEnergyDistSq n α π (πs m) := by
          rw [rieszEnergyDistSq_eq_lp_norm_sub_sq hαn (hσ.add (hπs_mem m).1) (hπ_fin.add hσ),
            rieszEnergyDistSq_eq_lp_norm_sub_sq hαn hπ_fin (hπs_mem m).1,
            rieszLpFeature_add hαn hσ (hπs_mem m).1, rieszLpFeature_add hαn hπ_fin hσ]
          have : (rieszLpFeature hαn hσ + rieszLpFeature hαn (hπs_mem m).1) -
              (rieszLpFeature hαn hπ_fin + rieszLpFeature hαn hσ) =
              -(rieszLpFeature hαn hπ_fin - rieszLpFeature hαn (hπs_mem m).1) := by abel
          rw [this, norm_neg]
        have hmid : MemStrongEnergyClosure n α A ((ENNReal.ofReal (1 / 2)) • (π + πs m)) :=
          (hπ_mem₀.add hαn ((hπs_mem m).mono (hKA m))).smul hαn ENNReal.ofReal_ne_top
        have hmid_eq : rieszEnergyDistSq n α σ ((ENNReal.ofReal (1 / 2)) • (π + πs m)) =
            (1 / 2 : ℝ) ^ 2 * rieszEnergyDistSq n α (σ + σ) (π + πs m) := by
          have heq_f : rieszLpFeature hαn hσ - rieszLpFeature hαn hmid.1 =
              (1 / 2 : ℝ) • (rieszLpFeature hαn (hσ.add hσ) -
                rieszLpFeature hαn (hπ_fin.add (hπs_mem m).1)) := by
            rw [rieszLpFeature_smul hαn (hπ_fin.add (hπs_mem m).1) ENNReal.ofReal_ne_top,
              rieszLpFeature_add hαn hσ hσ, ENNReal.toReal_ofReal (by norm_num)]
            module
          rw [rieszEnergyDistSq_eq_lp_norm_sub_sq hαn hσ hmid.1, heq_f, norm_smul,
            Real.norm_of_nonneg (by norm_num), mul_pow,
            ← rieszEnergyDistSq_eq_lp_norm_sub_sq hαn (hσ.add hσ) (hπ_fin.add (hπs_mem m).1)]
        have hmid_ge : rieszEnergyDistSq n α σ π ≤
            (1 / 2 : ℝ) ^ 2 * rieszEnergyDistSq n α (σ + σ) (π + πs m) :=
          hmid_eq ▸ hπ_min _ hmid
        have := (hπs_mem m).1.isLocallyFiniteMeasure
        rw [hdiff0, rieszEnergyDistSq_comm π (πs m)] at h_par
        linarith [hπs_min m]
      have hν_dist_lim : Tendsto (fun m ↦ rieszEnergyDistSq n α σ (νs m)) atTop
          (𝓝 (rieszEnergyDistSq n α σ π)) := by
        have hlim_lp : Tendsto
            (fun m ↦ ‖rieszLpFeature hαn hσ - rieszLpFeature hαn (hνs_fin m)‖ ^ 2)
            atTop (𝓝 (‖rieszLpFeature hαn hσ - rieszLpFeature hαn hπ_fin‖ ^ 2)) := by
          have hlp_ν : Tendsto (fun m ↦ rieszLpFeature hαn (hνs_fin m)) atTop
              (𝓝 (rieszLpFeature hαn hπ_fin)) := by
            rw [Metric.tendsto_atTop]; intro δ hδ
            obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendstoStrongly_iff.mp hνs_str)
              (δ ^ 2) (sq_pos_of_pos hδ)
            refine ⟨M, fun m hm ↦ ?_⟩
            rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
              ← rieszEnergyDistSq_eq_lp_norm_sub_sq hαn (hνs_fin m) hπ_fin]
            have h0 := hM m hm
            rw [Real.dist_0_eq_abs,
              abs_of_nonneg (rieszEnergyDistSq_nonneg hαn (hνs_fin m) hπ_fin)] at h0
            exact (Real.sqrt_lt_sqrt (rieszEnergyDistSq_nonneg hαn (hνs_fin m) hπ_fin) h0).trans_eq
              (Real.sqrt_sq hδ.le)
          exact ((tendsto_const_nhds.sub hlp_ν).norm).pow 2
        simpa only [← rieszEnergyDistSq_eq_lp_norm_sub_sq hαn hσ (hνs_fin _),
          ← rieszEnergyDistSq_eq_lp_norm_sub_sq hαn hσ hπ_fin] using hlim_lp
      have hrhs_lim : Tendsto
          (fun m ↦ 2 * (rieszEnergyDistSq n α σ (νs m) - rieszEnergyDistSq n α σ π))
          atTop (𝓝 0) := by
        have hrhs' :=
          (hν_dist_lim.sub (tendsto_const_nhds (x := rieszEnergyDistSq n α σ π))).const_mul 2
        rwa [sub_self, mul_zero] at hrhs'
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
        (fun m ↦ rieszEnergyDistSq_nonneg hαn (hπs_mem m).1 hπ_fin) h_par_bd
    have := fun m ↦ (hπs_mem m).1.isLocallyFiniteMeasure
    have hπs_vag := tendstoVaguely_of_tendstoStrongly hα0 hαn (fun m ↦ (hπs_mem m).1) hπ_fin hπs_str
    intro x
    exact (rieszPotential_le_liminf_of_tendstoVaguely hπs_vag x).trans <|
      (liminf_le_liminf (Eventually.of_forall fun m ↦ hπs_le m x)).trans_eq
        (liminf_const (f := atTop) _)
  refine ⟨hπ_bal, fun ν hν ↦ ?_⟩
  obtain ⟨τ₁, ⟨hτ₁_adm, hτ₁_eq⟩, _⟩ :=
    exists_rieszPotential_eq_min hα0 hα2 hαn hπ_mem.1.isRieszAdmissible hν.1
  have hτ₁_eq_π : τ₁ = π :=
    eq_of_memStrongEnergyClosure_of_rieszPotential_le_of_nearlyEverywhereOn_ge hα0 hαn hπ_mem
      hτ₁_adm (fun x ↦ (hτ₁_eq x).trans_le (min_le_left _ _)) <| by
        refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hν.2)
        intro x hx
        refine ⟨hx.1, fun hσν ↦ hx.2 ?_⟩
        dsimp only; rw [hτ₁_eq x]
        exact le_min le_rfl ((hπ_le_σ x).trans hσν)
  intro x
  rw [← hτ₁_eq_π, hτ₁_eq x]
  exact min_le_right _ _

/-- For $\sigma \in \mathcal{E}^+_\alpha$ ($0 < \alpha \le 2$, $\alpha < n$), the inner
$\alpha$-Riesz balayage $\sigma^A$ belongs to the strong energy closure $\mathcal{E}'_A$. -/
theorem memStrongEnergyClosure_innerRieszBalayage_of_isFiniteRieszEnergy {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {σ : Measure (EuclideanSpace ℝ (Fin n))} (hσ : IsFiniteRieszEnergy n α σ) :
    MemStrongEnergyClosure n α A (innerRieszBalayage n α A σ) := by
  obtain ⟨π, ⟨hπ_mem, hπ_min, _, hπ_var⟩, _⟩ :=
    existsUnique_memStrongEnergyClosure_projection hα0 hαn A hσ
  have hbal := isInnerRieszBalayage_of_isFiniteRieszEnergy_projection hα0 hα2 hαn A
    hσ hπ_mem hπ_min hπ_var
  rwa [innerRieszBalayage_of_exists hα0 hα2 hαn hbal]

/-- For $\sigma \in \mathcal{E}^+_\alpha$ ($0 < \alpha \le 2$, $\alpha < n$), $\sigma^A$ has
finite $\alpha$-Riesz energy. -/
theorem isFiniteRieszEnergy_innerRieszBalayage {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {σ : Measure (EuclideanSpace ℝ (Fin n))} (hσ : IsFiniteRieszEnergy n α σ) :
    IsFiniteRieszEnergy n α (innerRieszBalayage n α A σ) :=
  (memStrongEnergyClosure_innerRieszBalayage_of_isFiniteRieszEnergy hα0 hα2 hαn A hσ).1

/-- Orthogonal-projection energy identity $\kappa_\alpha(\sigma^A, \sigma^A) =
\kappa_\alpha(\sigma, \sigma^A)$ for $\sigma \in \mathcal{E}^+_\alpha$. -/
theorem rieszEnergy_innerRieszBalayage_eq {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {σ : Measure (EuclideanSpace ℝ (Fin n))} (hσ : IsFiniteRieszEnergy n α σ) :
    rieszEnergy n α (innerRieszBalayage n α A σ) =
      rieszMutualEnergy n α σ (innerRieszBalayage n α A σ) := by
  obtain ⟨π, ⟨hπ_mem, hπ_min, hπ_eq, hπ_var⟩, _⟩ :=
    existsUnique_memStrongEnergyClosure_projection hα0 hαn A hσ
  have hbal := isInnerRieszBalayage_of_isFiniteRieszEnergy_projection hα0 hα2 hαn A
    hσ hπ_mem hπ_min hπ_var
  rwa [innerRieszBalayage_of_exists hα0 hα2 hαn hbal]

/-- Variational inequality $\kappa_\alpha(\sigma, \nu) \le \kappa_\alpha(\sigma^A, \nu)$ for all
$\nu \in \mathcal{E}'_A$ when $\sigma \in \mathcal{E}^+_\alpha$. -/
theorem rieszMutualEnergy_le_innerRieszBalayage {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {σ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hσ : IsFiniteRieszEnergy n α σ) (hν : MemStrongEnergyClosure n α A ν) :
    rieszMutualEnergy n α σ ν ≤ rieszMutualEnergy n α (innerRieszBalayage n α A σ) ν := by
  obtain ⟨π, ⟨hπ_mem, hπ_min, _, hπ_var⟩, _⟩ :=
    existsUnique_memStrongEnergyClosure_projection hα0 hαn A hσ
  have hbal := isInnerRieszBalayage_of_isFiniteRieszEnergy_projection hα0 hα2 hαn A
    hσ hπ_mem hπ_min hπ_var
  rw [innerRieszBalayage_of_exists hα0 hα2 hαn hbal]
  exact hπ_var ν hν

/-- Uniqueness within $\mathcal{E}'_A$: for $\sigma \in \mathcal{E}^+_\alpha$, $\sigma^A$ is the
unique measure in $\mathcal{E}'_A$ whose potential equals $\kappa_\alpha \sigma$ n.e. on $A$. -/
theorem eq_innerRieszBalayage_of_memStrongEnergyClosure {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {σ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hσ : IsFiniteRieszEnergy n α σ) (hν : MemStrongEnergyClosure n α A ν)
    (heq : NearlyEverywhereOn n α A
      (fun x ↦ rieszPotential n α ν x = rieszPotential n α σ x)) :
    ν = innerRieszBalayage n α A σ := by
  obtain ⟨π, ⟨hπ_mem, hπ_min, _, hπ_var⟩, _⟩ :=
    existsUnique_memStrongEnergyClosure_projection hα0 hαn A hσ
  have hbal := isInnerRieszBalayage_of_isFiniteRieszEnergy_projection hα0 hα2 hαn A
    hσ hπ_mem hπ_min hπ_var
  rw [innerRieszBalayage_of_exists hα0 hα2 hαn hbal]
  obtain ⟨τ, ⟨hτ_adm, hτ_eq⟩, _⟩ :=
    exists_rieszPotential_eq_min hα0 hα2 hαn hπ_mem.1.isRieszAdmissible hν.1.isRieszAdmissible
  have hτ_eq_π : τ = π :=
    eq_of_memStrongEnergyClosure_of_rieszPotential_le_of_nearlyEverywhereOn_ge hα0 hαn hπ_mem
      hτ_adm (fun x ↦ (hτ_eq x).trans_le (min_le_left _ _)) <| by
        refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq heq)
        intro x hx
        refine ⟨hx.1, fun hνσ ↦ hx.2 ?_⟩
        dsimp only; rw [hτ_eq x, hνσ]
        exact le_min le_rfl (hbal.2 σ (self_mem_balayageSuperharmonicClass hσ.isRieszAdmissible) x)
  have hτ_eq_ν : τ = ν := by
    have hPm : MeasurableSet {x | ¬ (rieszPotential n α ν x = rieszPotential n α σ x)} := by
      have heq' : {x | ¬ (rieszPotential n α ν x = rieszPotential n α σ x)} =
          {x | rieszPotential n α ν x ≠ rieszPotential n α σ x} := rfl
      rw [heq']
      exact (measurableSet_eq_fun (measurable_rieszPotential n α ν)
        (measurable_rieszPotential n α σ)).compl
    have hand := heq.and_borel_left hα0 hαn hPm hbal.1.2
    refine eq_of_memStrongEnergyClosure_of_rieszPotential_le_of_nearlyEverywhereOn_ge hα0 hαn hν
      hτ_adm (fun x ↦ (hτ_eq x).trans_le (min_le_right _ _)) ?_
    refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hand)
    intro x hx
    refine ⟨hx.1, fun hboth ↦ hx.2 ?_⟩
    dsimp only; rw [hτ_eq x]
    exact le_min (hboth.1.trans_le hboth.2) le_rfl
  exact hτ_eq_ν.symm.trans hτ_eq_π

/-! ### 3. Theorem 3.3: Existence, uniqueness, and alternative characterizations -/

private theorem exists_isInnerRieszBalayage_of_monotone_seq {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ)
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin n))}
    (hμs : ∀ j, IsFiniteRieszEnergy n α (μs j))
    (hmono : ∀ ⦃j₁ j₂⦄, j₁ ≤ j₂ → ∀ x,
      rieszPotential n α (μs j₁) x ≤ rieszPotential n α (μs j₂) x)
    (hsup : ∀ x, (⨆ j, rieszPotential n α (μs j) x) = rieszPotential n α μ x) :
    ∃ bal : Measure (EuclideanSpace ℝ (Fin n)),
      IsInnerRieszBalayage n α A μ bal ∧
      (∀ x, rieszPotential n α bal x =
        ⨆ j, rieszPotential n α (innerRieszBalayage n α A (μs j)) x) ∧
      (∀ x, Tendsto (fun j ↦ rieszPotential n α (innerRieszBalayage n α A (μs j)) x) atTop
        (𝓝 (rieszPotential n α bal x))) ∧
      TendstoVaguely atTop (fun j ↦ innerRieszBalayage n α A (μs j)) bal := by
  let β : ℕ → Measure (EuclideanSpace ℝ (Fin n)) := fun j ↦ innerRieszBalayage n α A (μs j)
  have hβ_bal : ∀ j, IsInnerRieszBalayage n α A (μs j) (β j) := fun j ↦ by
    obtain ⟨π, ⟨hπ_mem, hπ_min, _, hπ_var⟩, _⟩ :=
      existsUnique_memStrongEnergyClosure_projection hα0 hαn A (hμs j)
    have hbal := isInnerRieszBalayage_of_isFiniteRieszEnergy_projection hα0 hα2 hαn A
      (hμs j) hπ_mem hπ_min hπ_var
    dsimp only [β]; rwa [innerRieszBalayage_of_exists hα0 hα2 hαn hbal]
  have hβ_mono : ∀ ⦃j₁ j₂⦄, j₁ ≤ j₂ → ∀ x,
      rieszPotential n α (β j₁) x ≤ rieszPotential n α (β j₂) x := fun j₁ j₂ hj x ↦
    (hβ_bal j₁).2 (β j₂)
      (balayageSuperharmonicClass_mono_measure A (hmono hj) (hβ_bal j₂).1) x
  have hβ_le : ∀ j x, rieszPotential n α (β j) x ≤ rieszPotential n α μ x := fun j x ↦
    ((hβ_bal j).2 (μs j) (self_mem_balayageSuperharmonicClass (hμs j).isRieszAdmissible) x).trans
      (hsup x ▸ le_iSup (fun k ↦ rieszPotential n α (μs k) x) j)
  obtain ⟨bal, ⟨hbal_adm, hbal_sup, hbal_lim, hbal_vag⟩, _⟩ :=
    exists_isRieszAdmissible_tendsto_of_monotone_net hα0 hα2 hαn
      (fun j ↦ (hβ_bal j).1.1) hβ_mono hμ hβ_le
  refine ⟨bal, ⟨⟨hbal_adm, ?_⟩, ?_⟩, hbal_sup, hbal_lim, hbal_vag⟩
  · let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
      fun j ↦ {x | ¬ (rieszPotential n α (μs j) x ≤ rieszPotential n α (β j) x)}
    have hB_meas : ∀ j, MeasurableSet (B j) := fun j ↦ by
      have heq : B j = {x | rieszPotential n α (β j) x < rieszPotential n α (μs j) x} := by
        ext x; simp [B]
      rw [heq]
      exact measurableSet_lt (measurable_rieszPotential n α (β j))
        (measurable_rieszPotential n α (μs j))
    have hcap_union : innerRieszCapacity n α (⋃ j : ℕ, A ∩ B j) = 0 :=
      innerRieszCapacity_iUnion_inter_borel_eq_zero hα0 hαn hB_meas fun j ↦ (hβ_bal j).1.2
    refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hcap_union)
    intro x hx
    by_contra hnot
    apply hx.2
    rw [← hsup x, hbal_sup x]
    refine iSup_le fun j ↦ ?_
    have hj_not : x ∉ B j := fun hxj ↦ hnot (mem_iUnion.mpr ⟨j, hx.1, hxj⟩)
    exact (not_not.mp hj_not).trans (le_iSup (fun k ↦ rieszPotential n α (β k) x) j)
  · intro ν hν x
    rw [hbal_sup x]
    refine iSup_le fun j ↦ ?_
    have hν_j : ν ∈ BalayageSuperharmonicClass n α A (μs j) :=
      balayageSuperharmonicClass_mono_measure A
        (fun y ↦ hsup y ▸ le_iSup (fun k ↦ rieszPotential n α (μs k) y) j) hν
    exact (hβ_bal j).2 ν hν_j x

/-- **Existence and uniqueness of inner $\alpha$-Riesz balayage** (Theorem 3.3): for
$0 < \alpha \le 2$, $\alpha < n$, every $\mu \in \mathfrak{M}^+$ and arbitrary
$A \subseteq \mathbb{R}^n$, there exists a unique inner $\alpha$-Riesz balayage $\mu^A$. -/
theorem existsUnique_isInnerRieszBalayage {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    ∃! bal : Measure (EuclideanSpace ℝ (Fin n)), IsInnerRieszBalayage n α A μ bal := by
  obtain ⟨μs, hμs_fin, hμs_mono, _, hμs_sup, _, _⟩ :=
    exists_seq_isFiniteRieszEnergy_rieszPotential_tendsto hα0 hα2 hαn hμ
  obtain ⟨bal, hbal, _, _, _⟩ :=
    exists_isInnerRieszBalayage_of_monotone_seq hα0 hα2 hαn A hμ hμs_fin hμs_mono hμs_sup
  exact ⟨bal, hbal, fun bal' hbal' ↦ eq_of_isInnerRieszBalayage hα0 hα2 hαn hbal' hbal⟩

theorem isInnerRieszBalayage_innerRieszBalayage {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    IsInnerRieszBalayage n α A μ (innerRieszBalayage n α A μ) := by
  obtain ⟨bal, hbal, _⟩ := existsUnique_isInnerRieszBalayage hα0 hα2 hαn A hμ
  rwa [innerRieszBalayage_of_exists hα0 hα2 hαn hbal]

theorem isRieszAdmissible_innerRieszBalayage {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    IsRieszAdmissible n α (innerRieszBalayage n α A μ) :=
  (isInnerRieszBalayage_innerRieszBalayage hα0 hα2 hαn A hμ).1.1

theorem innerRieszBalayage_mem_balayageSuperharmonicClass {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    innerRieszBalayage n α A μ ∈ BalayageSuperharmonicClass n α A μ :=
  (isInnerRieszBalayage_innerRieszBalayage hα0 hα2 hαn A hμ).1

theorem rieszPotential_innerRieszBalayage_le_of_mem {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ)
    (hν : ν ∈ BalayageSuperharmonicClass n α A μ) (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α (innerRieszBalayage n α A μ) x ≤ rieszPotential n α ν x :=
  (isInnerRieszBalayage_innerRieszBalayage hα0 hα2 hαn A hμ).2 ν hν x

/-- Global potential domination $\kappa_\alpha \mu^A \le \kappa_\alpha \mu$ everywhere on
$\mathbb{R}^n$ (Theorem 3.3, Eq. `\label{ineq2}`). -/
theorem rieszPotential_innerRieszBalayage_le {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α (innerRieszBalayage n α A μ) x ≤ rieszPotential n α μ x :=
  rieszPotential_innerRieszBalayage_le_of_mem hα0 hα2 hαn A hμ
    (self_mem_balayageSuperharmonicClass hμ) x

/-- Boundary potential equality $\kappa_\alpha \mu^A = \kappa_\alpha \mu$ n.e. on $A$
(Theorem 3.3, Eq. `\label{ineq1}`). -/
theorem nearlyEverywhereOn_rieszPotential_innerRieszBalayage_eq {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    NearlyEverywhereOn n α A
      (fun x ↦ rieszPotential n α (innerRieszBalayage n α A μ) x = rieszPotential n α μ x) := by
  have hge := (innerRieszBalayage_mem_balayageSuperharmonicClass hα0 hα2 hαn A hμ).2
  refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hge)
  intro x hx
  exact ⟨hx.1, fun hle ↦ hx.2
    (le_antisymm (rieszPotential_innerRieszBalayage_le hα0 hα2 hαn A hμ x) hle)⟩

/-- Monotonicity of inner balayage potentials with respect to the target set $A \subseteq B$. -/
theorem innerRieszBalayage_mono_set {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hAB : A ⊆ B)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α (innerRieszBalayage n α A μ) x ≤
      rieszPotential n α (innerRieszBalayage n α B μ) x :=
  rieszPotential_innerRieszBalayage_le_of_mem hα0 hα2 hαn A hμ
    (balayageSuperharmonicClass_mono_set hAB μ
      (innerRieszBalayage_mem_balayageSuperharmonicClass hα0 hα2 hαn B hμ)) x

/-- Monotonicity of inner balayage potentials with respect to potential domination of the
measure. -/
theorem innerRieszBalayage_mono_measure {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ₁ : IsRieszAdmissible n α μ₁) (hμ₂ : IsRieszAdmissible n α μ₂)
    (hle : ∀ x, rieszPotential n α μ₁ x ≤ rieszPotential n α μ₂ x)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α (innerRieszBalayage n α A μ₁) x ≤
      rieszPotential n α (innerRieszBalayage n α A μ₂) x :=
  rieszPotential_innerRieszBalayage_le_of_mem hα0 hα2 hαn A hμ₁
    (balayageSuperharmonicClass_mono_measure A hle
      (innerRieszBalayage_mem_balayageSuperharmonicClass hα0 hα2 hαn A hμ₂)) x

private theorem rieszMutualEnergy_innerRieszBalayage_of_isFiniteRieszEnergy {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {ρ σ : Measure (EuclideanSpace ℝ (Fin n))}
    (hρ : IsFiniteRieszEnergy n α ρ) (hσ : IsFiniteRieszEnergy n α σ) :
    rieszMutualEnergy n α (innerRieszBalayage n α A ρ) σ =
      rieszMutualEnergy n α (innerRieszBalayage n α A σ) ρ := by
  let ρA := innerRieszBalayage n α A ρ
  let σA := innerRieszBalayage n α A σ
  have hρA_mem := memStrongEnergyClosure_innerRieszBalayage_of_isFiniteRieszEnergy hα0 hα2 hαn A hρ
  have hσA_mem := memStrongEnergyClosure_innerRieszBalayage_of_isFiniteRieszEnergy hα0 hα2 hαn A hσ
  have := hρ.isLocallyFiniteMeasure; have := hσ.isLocallyFiniteMeasure
  have := hρA_mem.1.isLocallyFiniteMeasure; have := hσA_mem.1.isLocallyFiniteMeasure
  have hhalf : ∀ {μ τ : Measure (EuclideanSpace ℝ (Fin n))},
      IsFiniteRieszEnergy n α μ → IsFiniteRieszEnergy n α τ →
      rieszMutualEnergy n α (innerRieszBalayage n α A μ) (innerRieszBalayage n α A τ) =
        rieszMutualEnergy n α (innerRieszBalayage n α A μ) τ := fun {μ τ} hμ hτ ↦ by
    have hμA_mem :=
      memStrongEnergyClosure_innerRieszBalayage_of_isFiniteRieszEnergy hα0 hα2 hαn A hμ
    have hτA_fin := isFiniteRieszEnergy_innerRieszBalayage hα0 hα2 hαn A hτ
    have := hτ.isLocallyFiniteMeasure; have := hτA_fin.isLocallyFiniteMeasure
    obtain ⟨hμA_fin, μs, hμs, hμ_str⟩ := hμA_mem
    have hPm : MeasurableSet {x | ¬ (rieszPotential n α (innerRieszBalayage n α A τ) x =
        rieszPotential n α τ x)} := by
      have heq : {x | ¬ (rieszPotential n α (innerRieszBalayage n α A τ) x =
          rieszPotential n α τ x)} =
          {x | rieszPotential n α (innerRieszBalayage n α A τ) x ≠ rieszPotential n α τ x} := rfl
      rw [heq]
      exact (measurableSet_eq_fun (measurable_rieszPotential n α (innerRieszBalayage n α A τ))
        (measurable_rieszPotential n α τ)).compl
    have heq_k : ∀ k : ℕ,
        rieszMutualEnergy n α (μs k) (innerRieszBalayage n α A τ) =
          rieszMutualEnergy n α (μs k) τ := fun k ↦ by
      have hae := ae_of_nearlyEverywhereOn_of_isConcentratedOn hPm
        (nearlyEverywhereOn_rieszPotential_innerRieszBalayage_eq hα0 hα2 hαn A
          hτ.isRieszAdmissible)
        (hμs k).1 (hμs k).2
      exact lintegral_congr_ae hae
    have hlim₁ := tendsto_rieszMutualEnergy_left_of_tendstoStrongly hαn
      (fun k ↦ (hμs k).1) hμA_fin hτA_fin hμ_str
    have hlim₂ := tendsto_rieszMutualEnergy_left_of_tendstoStrongly hαn
      (fun k ↦ (hμs k).1) hμA_fin hτ hμ_str
    exact tendsto_nhds_unique hlim₁ (hlim₂.congr fun k ↦ (heq_k k).symm)
  calc rieszMutualEnergy n α ρA σ
      = rieszMutualEnergy n α ρA σA := (hhalf hρ hσ).symm
    _ = rieszMutualEnergy n α σA ρA := rieszMutualEnergy_comm ρA σA
    _ = rieszMutualEnergy n α σA ρ := hhalf hσ hρ

/-- **Theorem 3.3(a)**: an admissible measure `bal ∈ 𝔐⁺` is the inner $\alpha$-Riesz balayage of
$\mu \in \mathfrak{M}^+$ onto $A$ if and only if
$\kappa_\alpha(\mathrm{bal}, \sigma) = \kappa_\alpha(\sigma^A, \mu)$ for every
$\sigma \in \mathcal{E}^+_\alpha$. -/
theorem isInnerRieszBalayage_iff_forall_isFiniteRieszEnergy_rieszMutualEnergy_eq {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ bal : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsRieszAdmissible n α μ) (hbal : IsRieszAdmissible n α bal) :
    IsInnerRieszBalayage n α A μ bal ↔
      ∀ σ : Measure (EuclideanSpace ℝ (Fin n)), IsFiniteRieszEnergy n α σ →
        rieszMutualEnergy n α bal σ = rieszMutualEnergy n α (innerRieszBalayage n α A σ) μ := by
  have hsym_main : ∀ σ : Measure (EuclideanSpace ℝ (Fin n)), IsFiniteRieszEnergy n α σ →
      rieszMutualEnergy n α (innerRieszBalayage n α A μ) σ =
        rieszMutualEnergy n α (innerRieszBalayage n α A σ) μ := fun σ hσ ↦ by
    obtain ⟨μs, hμs_fin, hμs_mono, _, hμs_sup, _, _⟩ :=
      exists_seq_isFiniteRieszEnergy_rieszPotential_tendsto hα0 hα2 hαn hμ
    obtain ⟨bal₀, hbal₀, hbal₀_sup, _, _⟩ :=
      exists_isInnerRieszBalayage_of_monotone_seq hα0 hα2 hαn A hμ hμs_fin hμs_mono hμs_sup
    have heq_bal₀ : innerRieszBalayage n α A μ = bal₀ :=
      innerRieszBalayage_of_exists hα0 hα2 hαn hbal₀
    have hσA_fin := isFiniteRieszEnergy_innerRieszBalayage hα0 hα2 hαn A hσ
    have := hσ.isLocallyFiniteMeasure; have := hσA_fin.isLocallyFiniteMeasure
    have := hμ.isLocallyFiniteMeasure; have := hbal₀.1.1.isLocallyFiniteMeasure
    have := fun j ↦ (hμs_fin j).isLocallyFiniteMeasure
    have := fun j ↦ (isFiniteRieszEnergy_innerRieszBalayage hα0 hα2 hαn A (hμs_fin j))
      |>.isLocallyFiniteMeasure
    have hmono_β : Monotone (fun j x ↦ rieszPotential n α (innerRieszBalayage n α A (μs j)) x) :=
      fun j₁ j₂ hj x ↦ innerRieszBalayage_mono_measure hα0 hα2 hαn A (hμs_fin j₁).isRieszAdmissible
        (hμs_fin j₂).isRieszAdmissible (hμs_mono hj) x
    have hlhs : rieszMutualEnergy n α (innerRieszBalayage n α A μ) σ =
        ⨆ j : ℕ, rieszMutualEnergy n α (innerRieszBalayage n α A (μs j)) σ := by
      rw [heq_bal₀, rieszMutualEnergy_comm bal₀ σ, rieszMutualEnergy_def]
      simp_rw [hbal₀_sup]
      rw [lintegral_iSup
        (fun j ↦ measurable_rieszPotential n α (innerRieszBalayage n α A (μs j))) hmono_β]
      exact iSup_congr fun j ↦
        (rieszMutualEnergy_comm (innerRieszBalayage n α A (μs j)) σ).symm
    have hrhs : rieszMutualEnergy n α (innerRieszBalayage n α A σ) μ =
        ⨆ j : ℕ, rieszMutualEnergy n α (innerRieszBalayage n α A σ) (μs j) := by
      rw [rieszMutualEnergy_def]
      simp_rw [← hμs_sup]
      rw [lintegral_iSup (fun j ↦ measurable_rieszPotential n α (μs j))
        (fun j₁ j₂ hj x ↦ hμs_mono hj x)]
      rfl
    rw [hlhs, hrhs]
    exact iSup_congr fun j ↦
      rieszMutualEnergy_innerRieszBalayage_of_isFiniteRieszEnergy hα0 hα2 hαn A (hμs_fin j) hσ
  refine ⟨fun h ↦ ?_, fun hall ↦ ?_⟩
  · rw [← innerRieszBalayage_of_exists hα0 hα2 hαn h]
    exact hsym_main
  · have heq : bal = innerRieszBalayage n α A μ :=
      eq_of_rieszMutualEnergy_eq_forall_isFiniteRieszEnergy hα0 hα2 hαn hbal
        (isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn A hμ) fun σ hσ ↦
          (hall σ hσ).trans (hsym_main σ hσ).symm
    rw [heq]
    exact isInnerRieszBalayage_innerRieszBalayage hα0 hα2 hαn A hμ

/-- **Theorem 3.3(b)** (pointwise potential limit): if $(\mu_j)_{j \in \mathbb{N}}$ is a
sequence in $\mathcal{E}^+_\alpha$ with $\kappa_\alpha \mu_j \uparrow \kappa_\alpha \mu$
pointwise on $\mathbb{R}^n$, then $\kappa_\alpha \mu_j^A \uparrow \kappa_\alpha \mu^A$
pointwise on $\mathbb{R}^n$. -/
theorem tendsto_rieszPotential_innerRieszBalayage_of_monotone_seq {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ)
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin n))}
    (hμs : ∀ j, IsFiniteRieszEnergy n α (μs j))
    (hmono : ∀ ⦃j₁ j₂⦄, j₁ ≤ j₂ → ∀ x,
      rieszPotential n α (μs j₁) x ≤ rieszPotential n α (μs j₂) x)
    (hlim : ∀ x, Tendsto (fun j ↦ rieszPotential n α (μs j) x) atTop
      (𝓝 (rieszPotential n α μ x)))
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun j ↦ rieszPotential n α (innerRieszBalayage n α A (μs j)) x) atTop
      (𝓝 (rieszPotential n α (innerRieszBalayage n α A μ) x)) := by
  have hsup : ∀ y, (⨆ j, rieszPotential n α (μs j) y) = rieszPotential n α μ y := fun y ↦
    tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hj ↦ hmono hj y) (hlim y)
  obtain ⟨bal, hbal, _, hbal_lim, _⟩ :=
    exists_isInnerRieszBalayage_of_monotone_seq hα0 hα2 hαn A hμ hμs hmono hsup
  rw [innerRieszBalayage_of_exists hα0 hα2 hαn hbal]
  exact hbal_lim x

/-- **Theorem 3.3(b)** (vague limit): if $(\mu_j)_{j \in \mathbb{N}}$ is a sequence in
$\mathcal{E}^+_\alpha$ with $\kappa_\alpha \mu_j \uparrow \kappa_\alpha \mu$ pointwise on
$\mathbb{R}^n$, then $\mu_j^A \to \mu^A$ vaguely in $\mathfrak{M}^+$. -/
theorem tendstoVaguely_innerRieszBalayage_of_monotone_seq {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ)
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin n))}
    (hμs : ∀ j, IsFiniteRieszEnergy n α (μs j))
    (hmono : ∀ ⦃j₁ j₂⦄, j₁ ≤ j₂ → ∀ x,
      rieszPotential n α (μs j₁) x ≤ rieszPotential n α (μs j₂) x)
    (hlim : ∀ x, Tendsto (fun j ↦ rieszPotential n α (μs j) x) atTop
      (𝓝 (rieszPotential n α μ x))) :
    TendstoVaguely atTop (fun j ↦ innerRieszBalayage n α A (μs j))
      (innerRieszBalayage n α A μ) := by
  have hsup : ∀ y, (⨆ j, rieszPotential n α (μs j) y) = rieszPotential n α μ y := fun y ↦
    tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hj ↦ hmono hj y) (hlim y)
  obtain ⟨bal, hbal, _, _, hbal_vag⟩ :=
    exists_isInnerRieszBalayage_of_monotone_seq hα0 hα2 hαn A hμ hμs hmono hsup
  rw [innerRieszBalayage_of_exists hα0 hα2 hαn hbal]
  exact hbal_vag

/-! ### 4. Corollaries 3.6 and 3.8: Minimum total mass and full reciprocity -/

/-- **Corollary 3.6**: for any $\mu \in \mathfrak{M}^+$ and $A \subseteq \mathbb{R}^n$,
$\mu^A$ is of minimum total mass in $\Gamma_{A, \mu}$, i.e.,
$\mu^A(\mathbb{R}^n) \le \nu(\mathbb{R}^n)$ for all $\nu \in \Gamma_{A, \mu}$. -/
theorem measure_univ_innerRieszBalayage_le_of_mem {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ)
    (hν : ν ∈ BalayageSuperharmonicClass n α A μ) :
    innerRieszBalayage n α A μ univ ≤ ν univ := by
  have := (isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn A hμ).isLocallyFiniteMeasure
  have := hν.1.isLocallyFiniteMeasure
  exact measure_univ_le_of_rieszPotential_le hα0 hαn
    (rieszPotential_innerRieszBalayage_le_of_mem hα0 hα2 hαn A hμ hν)

/-- Total mass contraction $\mu^A(\mathbb{R}^n) \le \mu(\mathbb{R}^n)$ for all
$\mu \in \mathfrak{M}^+$ and $A \subseteq \mathbb{R}^n$. -/
theorem measure_univ_innerRieszBalayage_le {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    innerRieszBalayage n α A μ univ ≤ μ univ :=
  measure_univ_innerRieszBalayage_le_of_mem hα0 hα2 hαn A hμ
    (self_mem_balayageSuperharmonicClass hμ)

/-- **Corollary 3.8** (reciprocity of inner balayage): for any $\mu, \nu \in \mathfrak{M}^+$ and
$A \subseteq \mathbb{R}^n$ ($0 < \alpha \le 2$, $\alpha < n$),
$\kappa_\alpha(\mu^A, \nu) = \kappa_\alpha(\mu, \nu^A)$. -/
theorem rieszMutualEnergy_innerRieszBalayage_comm {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsRieszAdmissible n α μ) (hν : IsRieszAdmissible n α ν) :
    rieszMutualEnergy n α (innerRieszBalayage n α A μ) ν =
      rieszMutualEnergy n α μ (innerRieszBalayage n α A ν) := by
  obtain ⟨μs, hμs_fin, hμs_mono, _, hμs_sup, _, _⟩ :=
    exists_seq_isFiniteRieszEnergy_rieszPotential_tendsto hα0 hα2 hαn hμ
  obtain ⟨bal₀, hbal₀, hbal₀_sup, _, _⟩ :=
    exists_isInnerRieszBalayage_of_monotone_seq hα0 hα2 hαn A hμ hμs_fin hμs_mono hμs_sup
  have heq_bal₀ : innerRieszBalayage n α A μ = bal₀ :=
    innerRieszBalayage_of_exists hα0 hα2 hαn hbal₀
  have hνA_adm := isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn A hν
  have := hμ.isLocallyFiniteMeasure; have := hν.isLocallyFiniteMeasure
  have := hbal₀.1.1.isLocallyFiniteMeasure; have := hνA_adm.isLocallyFiniteMeasure
  have := fun j ↦ (hμs_fin j).isLocallyFiniteMeasure
  have := fun j ↦ (isFiniteRieszEnergy_innerRieszBalayage hα0 hα2 hαn A (hμs_fin j))
    |>.isLocallyFiniteMeasure
  have hmono_β : Monotone (fun j x ↦ rieszPotential n α (innerRieszBalayage n α A (μs j)) x) :=
    fun j₁ j₂ hj x ↦ innerRieszBalayage_mono_measure hα0 hα2 hαn A (hμs_fin j₁).isRieszAdmissible
      (hμs_fin j₂).isRieszAdmissible (hμs_mono hj) x
  have hlhs : rieszMutualEnergy n α (innerRieszBalayage n α A μ) ν =
      ⨆ j : ℕ, rieszMutualEnergy n α (innerRieszBalayage n α A (μs j)) ν := by
    rw [heq_bal₀, rieszMutualEnergy_comm bal₀ ν, rieszMutualEnergy_def]
    simp_rw [hbal₀_sup]
    rw [lintegral_iSup
      (fun j ↦ measurable_rieszPotential n α (innerRieszBalayage n α A (μs j))) hmono_β]
    exact iSup_congr fun j ↦
      (rieszMutualEnergy_comm (innerRieszBalayage n α A (μs j)) ν).symm
  have hrhs : rieszMutualEnergy n α μ (innerRieszBalayage n α A ν) =
      ⨆ j : ℕ, rieszMutualEnergy n α (μs j) (innerRieszBalayage n α A ν) := by
    rw [rieszMutualEnergy_comm μ (innerRieszBalayage n α A ν), rieszMutualEnergy_def]
    simp_rw [← hμs_sup]
    rw [lintegral_iSup (fun j ↦ measurable_rieszPotential n α (μs j))
      (fun j₁ j₂ hj x ↦ hμs_mono hj x)]
    exact iSup_congr fun j ↦
      (rieszMutualEnergy_comm (μs j) (innerRieszBalayage n α A ν)).symm
  rw [hlhs, hrhs]
  refine iSup_congr fun j ↦ ?_
  have hsym_j :=
    (isInnerRieszBalayage_iff_forall_isFiniteRieszEnergy_rieszMutualEnergy_eq
      hα0 hα2 hαn A hν hνA_adm).mp
      (isInnerRieszBalayage_innerRieszBalayage hα0 hα2 hαn A hν) (μs j) (hμs_fin j)
  rw [← hsym_j, rieszMutualEnergy_comm (innerRieszBalayage n α A ν) (μs j)]

/-! ### 5. Theorem 3.10: Compact exhaustion convergence as $K \uparrow A$ -/

private theorem exists_compact_exhaustion_balayage_limit {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    (∀ x, (⨆ K : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A},
        rieszPotential n α (innerRieszBalayage n α K.1 μ) x) =
      rieszPotential n α (innerRieszBalayage n α A μ) x) ∧
    (∀ x, Tendsto
      (fun K : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A} ↦
        rieszPotential n α (innerRieszBalayage n α K.1 μ) x)
      atTop (𝓝 (rieszPotential n α (innerRieszBalayage n α A μ) x))) ∧
    TendstoVaguely atTop
      (fun K : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A} ↦
        innerRieszBalayage n α K.1 μ)
      (innerRieszBalayage n α A μ) := by
  let ι := {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A}
  have : Nonempty ι := ⟨⟨∅, isCompact_empty, empty_subset A⟩⟩
  have : IsDirected ι (· ≤ ·) := ⟨fun K₁ K₂ ↦
    ⟨⟨K₁.1 ∪ K₂.1, K₁.2.1.union K₂.2.1, union_subset K₁.2.2 K₂.2.2⟩,
      subset_union_left, subset_union_right⟩⟩
  let β : ι → Measure (EuclideanSpace ℝ (Fin n)) := fun K ↦ innerRieszBalayage n α K.1 μ
  have hβ_adm : ∀ K : ι, IsRieszAdmissible n α (β K) := fun K ↦
    isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn K.1 hμ
  have hβ_mono : ∀ ⦃K₁ K₂ : ι⦄, K₁ ≤ K₂ → ∀ x,
      rieszPotential n α (β K₁) x ≤ rieszPotential n α (β K₂) x := fun K₁ K₂ hK x ↦
    innerRieszBalayage_mono_set hα0 hα2 hαn hK hμ x
  have hβ_le : ∀ (K : ι) x, rieszPotential n α (β K) x ≤ rieszPotential n α μ x := fun K x ↦
    rieszPotential_innerRieszBalayage_le hα0 hα2 hαn K.1 hμ x
  obtain ⟨bal₀, ⟨hbal₀_adm, hbal₀_sup, hbal₀_lim, hbal₀_vag⟩, _⟩ :=
    exists_isRieszAdmissible_tendsto_of_monotone_net hα0 hα2 hαn hβ_adm hβ_mono hμ hβ_le
  have hbal₀_is : IsInnerRieszBalayage n α A μ bal₀ := by
    refine ⟨⟨hbal₀_adm, ?_⟩, ?_⟩
    · let E_bad := {x ∈ A | ¬ (rieszPotential n α μ x ≤ rieszPotential n α bal₀ x)}
      rw [nearlyEverywhereOn_iff, innerRieszCapacity_eq_iSup_isCompact]
      refine nonpos_iff_eq_zero.mp (iSup_le fun F ↦ iSup_le fun hFc ↦ iSup_le fun hFE ↦ ?_)
      let K₀ : ι := ⟨F, hFc, hFE.trans fun _ hx ↦ hx.1⟩
      have hne_F := (innerRieszBalayage_mem_balayageSuperharmonicClass hα0 hα2 hαn F hμ).2
      refine (innerRieszCapacity_mono ?_).trans_eq hne_F
      intro x hxF
      refine ⟨hxF, fun hμK ↦ (hFE hxF).2 ?_⟩
      exact hμK.trans ((le_iSup (fun K : ι ↦ rieszPotential n α (β K) x) K₀).trans_eq
        (hbal₀_sup x).symm)
    · intro ν hν x
      rw [hbal₀_sup x]
      refine iSup_le fun K : ι ↦ ?_
      exact rieszPotential_innerRieszBalayage_le_of_mem hα0 hα2 hαn K.1 hμ
        (balayageSuperharmonicClass_mono_set K.2.2 μ hν) x
  have heq : innerRieszBalayage n α A μ = bal₀ :=
    innerRieszBalayage_of_exists hα0 hα2 hαn hbal₀_is
  rw [heq]
  exact ⟨fun x ↦ (hbal₀_sup x).symm, hbal₀_lim, hbal₀_vag⟩

/-- **Theorem 3.10** (pointwise supremum along compact exhaustion): for $\mu \in \mathfrak{M}^+$
and $A \subseteq \mathbb{R}^n$,
$\sup_{K \subseteq A\text{ compact}} \kappa_\alpha \mu^K(x) = \kappa_\alpha \mu^A(x)$ for all
$x \in \mathbb{R}^n$. -/
theorem iSup_rieszPotential_innerRieszBalayage_compact {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (⨆ K : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A},
      rieszPotential n α (innerRieszBalayage n α K.1 μ) x) =
      rieszPotential n α (innerRieszBalayage n α A μ) x :=
  (exists_compact_exhaustion_balayage_limit hα0 hα2 hαn A hμ).1 x

/-- **Theorem 3.10** (pointwise potential limit as $K \uparrow A$): for $\mu \in \mathfrak{M}^+$
and $A \subseteq \mathbb{R}^n$, $\kappa_\alpha \mu^K(x) \to \kappa_\alpha \mu^A(x)$ along
compact subsets $K \subseteq A$. -/
theorem tendsto_rieszPotential_innerRieszBalayage_compact {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto
      (fun K : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A} ↦
        rieszPotential n α (innerRieszBalayage n α K.1 μ) x)
      atTop (𝓝 (rieszPotential n α (innerRieszBalayage n α A μ) x)) :=
  (exists_compact_exhaustion_balayage_limit hα0 hα2 hαn A hμ).2.1 x

/-- **Theorem 3.10** (vague convergence as $K \uparrow A$): for $\mu \in \mathfrak{M}^+$ and
$A \subseteq \mathbb{R}^n$, $\mu^K \to \mu^A$ vaguely along the upward-directed family of
compact subsets $K \subseteq A$. -/
theorem tendstoVaguely_innerRieszBalayage_compact {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    TendstoVaguely atTop
      (fun K : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A} ↦
        innerRieszBalayage n α K.1 μ)
      (innerRieszBalayage n α A μ) :=
  (exists_compact_exhaustion_balayage_limit hα0 hα2 hαn A hμ).2.2

/-- **Theorem 3.10** (strong energy convergence as $K \uparrow A$): for
$\mu \in \mathcal{E}^+_\alpha$ and $A \subseteq \mathbb{R}^n$, $\mu^K \to \mu^A$ strongly in
$\mathcal{E}^+_\alpha$ along the upward-directed family of compact subsets $K \subseteq A$. -/
theorem tendstoStrongly_innerRieszBalayage_compact {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsFiniteRieszEnergy n α μ) :
    TendstoStrongly α atTop
      (fun K : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A} ↦
        innerRieszBalayage n α K.1 μ)
      (innerRieszBalayage n α A μ) := by
  let ι := {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A}
  have : Nonempty ι := ⟨⟨∅, isCompact_empty, empty_subset A⟩⟩
  have : IsDirected ι (· ≤ ·) := ⟨fun K₁ K₂ ↦
    ⟨⟨K₁.1 ∪ K₂.1, K₁.2.1.union K₂.2.1, union_subset K₁.2.2 K₂.2.2⟩,
      subset_union_left, subset_union_right⟩⟩
  let β : ι → Measure (EuclideanSpace ℝ (Fin n)) := fun K ↦ innerRieszBalayage n α K.1 μ
  let μA := innerRieszBalayage n α A μ
  have hμA_fin := isFiniteRieszEnergy_innerRieszBalayage hα0 hα2 hαn A hμ
  have hβ_fin : ∀ K : ι, IsFiniteRieszEnergy n α (β K) := fun K ↦
    isFiniteRieszEnergy_innerRieszBalayage hα0 hα2 hαn K.1 hμ
  have := hμ.isLocallyFiniteMeasure; have := hμA_fin.isLocallyFiniteMeasure
  have := fun K : ι ↦ (hβ_fin K).isLocallyFiniteMeasure
  have hmut_K : ∀ K : ι, rieszMutualEnergy n α (β K) μA = rieszEnergy n α (β K) := fun K ↦ by
    obtain ⟨_, ρs, hρs, hρ_str⟩ :=
      memStrongEnergyClosure_innerRieszBalayage_of_isFiniteRieszEnergy hα0 hα2 hαn K.1 hμ
    have hPm : MeasurableSet {x | ¬ (rieszPotential n α μA x = rieszPotential n α μ x)} := by
      have heq : {x | ¬ (rieszPotential n α μA x = rieszPotential n α μ x)} =
          {x | rieszPotential n α μA x ≠ rieszPotential n α μ x} := rfl
      rw [heq]
      exact (measurableSet_eq_fun (measurable_rieszPotential n α μA)
        (measurable_rieszPotential n α μ)).compl
    have hne_K : NearlyEverywhereOn n α K.1
        (fun x ↦ rieszPotential n α μA x = rieszPotential n α μ x) :=
      (nearlyEverywhereOn_rieszPotential_innerRieszBalayage_eq hα0 hα2 hαn A
        hμ.isRieszAdmissible).mono K.2.2
    have heq_m : ∀ m : ℕ,
        rieszMutualEnergy n α (ρs m) μA = rieszMutualEnergy n α (ρs m) μ := fun m ↦ by
      have hae := ae_of_nearlyEverywhereOn_of_isConcentratedOn hPm hne_K (hρs m).1 (hρs m).2
      exact lintegral_congr_ae hae
    have hlim₁ := tendsto_rieszMutualEnergy_left_of_tendstoStrongly hαn
      (fun m ↦ (hρs m).1) (hβ_fin K) hμA_fin hρ_str
    have hlim₂ := tendsto_rieszMutualEnergy_left_of_tendstoStrongly hαn
      (fun m ↦ (hρs m).1) (hβ_fin K) hμ hρ_str
    calc rieszMutualEnergy n α (β K) μA
        = rieszMutualEnergy n α (β K) μ :=
          tendsto_nhds_unique hlim₁ (hlim₂.congr fun m ↦ (heq_m m).symm)
      _ = rieszMutualEnergy n α μ (β K) := rieszMutualEnergy_comm (β K) μ
      _ = rieszEnergy n α (β K) :=
          (rieszEnergy_innerRieszBalayage_eq hα0 hα2 hαn K.1 hμ).symm
  have hdist_eq : ∀ K : ι,
      rieszEnergyDistSq n α (β K) μA =
        (rieszEnergy n α μA).toReal - (rieszEnergy n α (β K)).toReal := fun K ↦ by
    rw [rieszEnergyDistSq_def, hmut_K K]; ring
  have hE_le : ∀ K : ι, rieszEnergy n α (β K) ≤ rieszEnergy n α μA := fun K ↦
    rieszEnergy_le_of_rieszPotential_le
      (innerRieszBalayage_mono_set hα0 hα2 hαn K.2.2 hμ.isRieszAdmissible)
  have hvag := tendstoVaguely_innerRieszBalayage_compact hα0 hα2 hαn A hμ.isRieszAdmissible
  have hliminf := rieszEnergy_le_liminf_of_tendstoVaguely (α := α) hvag
  have hE_lim : Tendsto (fun K : ι ↦ rieszEnergy n α (β K)) atTop (𝓝 (rieszEnergy n α μA)) :=
    tendsto_of_le_liminf_of_limsup_le hliminf
      (limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun _ ↦ zero_le)
        (Eventually.of_forall hE_le))
  have hE_real_lim : Tendsto (fun K : ι ↦ (rieszEnergy n α (β K)).toReal) atTop
      (𝓝 (rieszEnergy n α μA).toReal) :=
    (ENNReal.continuousAt_toReal hμA_fin.rieszEnergy_lt_top.ne).tendsto.comp hE_lim
  have hsub_lim : Tendsto (fun K : ι ↦ (rieszEnergy n α μA).toReal - (rieszEnergy n α (β K)).toReal)
      atTop (𝓝 ((rieszEnergy n α μA).toReal - (rieszEnergy n α μA).toReal)) :=
    tendsto_const_nhds.sub hE_real_lim
  rw [sub_self] at hsub_lim
  rw [tendstoStrongly_iff]
  exact hsub_lim.congr fun K ↦ (hdist_eq K).symm

end Papers.arxiv_2202_12418
