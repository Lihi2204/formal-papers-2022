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

public import Papers.arxiv_2202_12418.KelloggEvans
public import Papers.arxiv_2202_12418.KelvinTransform

import PaperLib.MeasureTheory.Measure.VagueCompactness
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Inner Riesz Equilibrium Measures, $c_\alpha$-Absolute Continuity, and Thinness at Infinity

This module builds on `Papers.arxiv_2202_12418.KelloggEvans` and
`Papers.arxiv_2202_12418.KelvinTransform` to formalize Section 4 of Natalia
Zorii's paper on $\alpha$-Riesz potentials ($0 < \alpha \le 2$, $\alpha < n$) on $\mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`) in Lean with standard axioms:
1. **Equilibrium superharmonic class $\Gamma_A$ and Definition 4.1**: definition, monotonicity,
convexity of $\Gamma_A$, definition and
   uniqueness of the inner $\alpha$-Riesz equilibrium measure $\gamma_A$, global potential bound
   $\kappa_\alpha \gamma_A \le 1$, and identification $\gamma_A^A = \gamma_A$.
2. **$c_\alpha$-absolute continuity (`zorii.tex:247`)**: definition of
   `IsInnerRieszCapacityAbsCont`, implication from finite $\alpha$-Riesz energy, and implication
   from local boundedness of $\kappa_\alpha \mu$.
3. **Building blocks for Theorem 4.2 (`\label{th-th}`, Eq. `\label{har-eq}`)**:
   existence of points avoiding countable sets and atoms, equivalence between inner
   $\alpha$-irregularity of $y$ for $A_y^*$ and the Wiener sum at infinity,
   $c_\alpha$-absolute continuity of inner $\alpha$-harmonic measure $\varepsilon_y^B$, and the
   equilibrium property of $\mathcal{K}_y \varepsilon_y^{A_y^*}$.

## Main declarations
* `Papers.arxiv_2202_12418.EquilibriumSuperharmonicClass`,
  `Papers.arxiv_2202_12418.IsInnerRieszEquilibriumMeasure`,
  `Papers.arxiv_2202_12418.innerRieszEquilibriumMeasure`
* `Papers.arxiv_2202_12418.IsInnerRieszCapacityAbsCont`,
  `Papers.arxiv_2202_12418.IsFiniteRieszEnergy.isInnerRieszCapacityAbsCont`,
  `Papers.arxiv_2202_12418.isInnerRieszCapacityAbsCont_of_locallyBounded_rieszPotential`
* `Papers.arxiv_2202_12418.isInnerRieszCapacityAbsCont_innerHarmonicMeasure_iff`,
  `Papers.arxiv_2202_12418.kelvinTransform_innerHarmonicMeasure_isEquilibrium`

## Source correspondence
* Section 4, Eq. `\label{def-in}`, Definition 4.1:
  `EquilibriumSuperharmonicClass`, `IsInnerRieszEquilibriumMeasure`,
  `eq_of_isInnerRieszEquilibriumMeasure`, `innerRieszEquilibriumMeasure`.
* Section 1, line 247 ($c_\alpha$-absolute continuity):
  `IsInnerRieszCapacityAbsCont`, `IsFiniteRieszEnergy.isInnerRieszCapacityAbsCont`,
  `isInnerRieszCapacityAbsCont_of_locallyBounded_rieszPotential`.
* Section 4, Theorem 4.2 (`\label{th-th}`, Eq. `\label{har-eq}`):
  `not_isInnerRieszRegular_invertedSet_iff_summable`,
  `isInnerRieszCapacityAbsCont_innerHarmonicMeasure_iff`,
  `kelvinTransform_innerHarmonicMeasure_isEquilibrium`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_12418

open Filter Function MeasureTheory Metric Set Topology CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported InnerProductSpace

/-! ### 1. Equilibrium superharmonic class $\Gamma_A$ and Definition 4.1 -/

/-- The equilibrium superharmonic class
$\Gamma_A = \{\nu \in \mathfrak{M}^+ : \kappa_\alpha \nu \ge 1 \text{ n.e. on } A\}$
(Section 4, Eq. `\label{def-in}`). -/
def EquilibriumSuperharmonicClass (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  {ν | IsRieszAdmissible n α ν ∧ NearlyEverywhereOn n α A (fun x ↦ 1 ≤ rieszPotential n α ν x)}

@[simp, grind =] theorem mem_equilibriumSuperharmonicClass_iff {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {ν : Measure (EuclideanSpace ℝ (Fin n))} :
    ν ∈ EquilibriumSuperharmonicClass n α A ↔
      IsRieszAdmissible n α ν ∧ NearlyEverywhereOn n α A (fun x ↦ 1 ≤ rieszPotential n α ν x) :=
  Iff.rfl

theorem equilibriumSuperharmonicClass_mono_set {n : ℕ} {α : ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hAB : A ⊆ B) :
    EquilibriumSuperharmonicClass n α B ⊆ EquilibriumSuperharmonicClass n α A :=
  fun _ hν ↦ ⟨hν.1, hν.2.mono hAB⟩

/-- Convexity of $\Gamma_A$ for $0 < \alpha < n$. -/
theorem convex_equilibriumSuperharmonicClass {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (hν₁ : ν₁ ∈ EquilibriumSuperharmonicClass n α A)
    (hν₂ : ν₂ ∈ EquilibriumSuperharmonicClass n α A)
    {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hab : a + b = 1) :
    a • ν₁ + b • ν₂ ∈ EquilibriumSuperharmonicClass n α A := by
  refine ⟨(hν₁.1.smul ha).add hα0 hαn (hν₂.1.smul hb), ?_⟩
  let P : EuclideanSpace ℝ (Fin n) → Prop := fun x ↦ 1 ≤ rieszPotential n α ν₁ x
  let Q : EuclideanSpace ℝ (Fin n) → Prop := fun x ↦ 1 ≤ rieszPotential n α ν₂ x
  have hPm : MeasurableSet {x | ¬ P x} := by
    have heq : {x | ¬ P x} = {x | rieszPotential n α ν₁ x < 1} := by ext x; simp [P]
    rw [heq]
    exact measurableSet_lt (measurable_rieszPotential n α ν₁) measurable_const
  have hand := hν₁.2.and_borel_left hα0 hαn hPm hν₂.2
  refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hand)
  intro x hx
  refine ⟨hx.1, fun hPQ ↦ hx.2 ?_⟩
  calc (1 : ℝ≥0∞) = (a + b) * 1 := by rw [hab, one_mul]
    _ = a * 1 + b * 1 := add_mul a b 1
    _ ≤ a * rieszPotential n α ν₁ x + b * rieszPotential n α ν₂ x :=
        add_le_add (mul_le_mul_right hPQ.1 a) (mul_le_mul_right hPQ.2 b)
    _ = rieszPotential n α (a • ν₁ + b • ν₂) x := by
        rw [rieszPotential_add, rieszPotential_smul, rieszPotential_smul]

/-- **Inner $\alpha$-Riesz equilibrium measure** (Section 4, Definition 4.1 `\label{def-eq}`):
$\gamma \in \Gamma_A$ is an inner $\alpha$-Riesz equilibrium measure of $A \subseteq \mathbb{R}^n$
if it has minimum potential in $\Gamma_A$, i.e.,
$\kappa_\alpha \gamma(x) \le \kappa_\alpha \nu(x)$ for all $\nu \in \Gamma_A$ and
$x \in \mathbb{R}^n$. -/
def IsInnerRieszEquilibriumMeasure (n : ℕ) (α : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) (γ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  γ ∈ EquilibriumSuperharmonicClass n α A ∧
    ∀ ν ∈ EquilibriumSuperharmonicClass n α A, ∀ x,
      rieszPotential n α γ x ≤ rieszPotential n α ν x

@[simp, grind =] theorem isInnerRieszEquilibriumMeasure_iff {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {γ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsInnerRieszEquilibriumMeasure n α A γ ↔
      γ ∈ EquilibriumSuperharmonicClass n α A ∧
        ∀ ν ∈ EquilibriumSuperharmonicClass n α A, ∀ x,
          rieszPotential n α γ x ≤ rieszPotential n α ν x :=
  Iff.rfl

/-- Uniqueness of the inner $\alpha$-Riesz equilibrium measure ($0 < \alpha \le 2$,
$\alpha < n$). -/
theorem eq_of_isInnerRieszEquilibriumMeasure {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} {γ₁ γ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsInnerRieszEquilibriumMeasure n α A γ₁)
    (h₂ : IsInnerRieszEquilibriumMeasure n α A γ₂) :
    γ₁ = γ₂ :=
  eq_of_rieszPotential_eq hα0 hα2 hαn h₁.1.1 h₂.1.1 fun x ↦
    le_antisymm (h₁.2 γ₂ h₂.1 x) (h₂.2 γ₁ h₁.1 x)

/-- Any inner $\alpha$-Riesz equilibrium measure $\gamma_A$ satisfies
$\kappa_\alpha \gamma_A \le 1$ everywhere on $\mathbb{R}^n$. -/
theorem rieszPotential_le_one_of_isInnerRieszEquilibriumMeasure {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} {γ : Measure (EuclideanSpace ℝ (Fin n))}
    (hγ : IsInnerRieszEquilibriumMeasure n α A γ) (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α γ x ≤ 1 := by
  obtain ⟨ω, ⟨hω_adm, hω_eq⟩, _⟩ := exists_rieszPotential_eq_min_add_const hα0 hα2 hαn
    hγ.1.1 (isRieszAdmissible_zero n α) 1
  simp only [rieszPotential_zero, zero_add] at hω_eq
  have hω_mem : ω ∈ EquilibriumSuperharmonicClass n α A := by
    refine ⟨hω_adm, nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hγ.1.2)⟩
    intro z hz
    refine ⟨hz.1, fun hge ↦ hz.2 ?_⟩
    dsimp only at hge ⊢
    rw [hω_eq z]
    exact le_min hge le_rfl
  exact (hγ.2 ω hω_mem x).trans ((hω_eq x).trans_le (min_le_right _ _))

/-- Any inner $\alpha$-Riesz equilibrium measure $\gamma_A$ satisfies
$\kappa_\alpha \gamma_A = 1$ nearly everywhere on $A$. -/
theorem nearlyEverywhereOn_rieszPotential_eq_one_of_isInnerRieszEquilibriumMeasure {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} {γ : Measure (EuclideanSpace ℝ (Fin n))}
    (hγ : IsInnerRieszEquilibriumMeasure n α A γ) :
    NearlyEverywhereOn n α A (fun x ↦ rieszPotential n α γ x = 1) := by
  refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hγ.1.2)
  intro x hx
  exact ⟨hx.1, fun hge ↦ hx.2 (le_antisymm
    (rieszPotential_le_one_of_isInnerRieszEquilibriumMeasure hα0 hα2 hαn hγ x) hge)⟩

/-- Any inner $\alpha$-Riesz equilibrium measure $\gamma_A$ is its own inner balayage onto $A$:
$(\gamma_A)^A = \gamma_A$. -/
theorem eq_innerRieszBalayage_of_isInnerRieszEquilibriumMeasure {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} {γ : Measure (EuclideanSpace ℝ (Fin n))}
    (hγ : IsInnerRieszEquilibriumMeasure n α A γ) :
    γ = innerRieszBalayage n α A γ := by
  have hne := nearlyEverywhereOn_rieszPotential_eq_one_of_isInnerRieszEquilibriumMeasure
    hα0 hα2 hαn hγ
  have hPm : MeasurableSet {x | ¬ (rieszPotential n α γ x = 1)} := by
    have heq : {x | ¬ (rieszPotential n α γ x = 1)} = {x | rieszPotential n α γ x ≠ 1} := rfl
    rw [heq]
    exact (measurableSet_eq_fun (measurable_rieszPotential n α γ) measurable_const).compl
  have hclass : EquilibriumSuperharmonicClass n α A = BalayageSuperharmonicClass n α A γ := by
    ext ν
    simp only [mem_equilibriumSuperharmonicClass_iff, mem_balayageSuperharmonicClass_iff]
    refine ⟨fun ⟨hν, hge1⟩ ↦ ⟨hν, ?_⟩, fun ⟨hν, hgeγ⟩ ↦ ⟨hν, ?_⟩⟩
    · have hand := hne.and_borel_left hα0 hαn hPm hge1
      refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hand)
      intro x hx; exact ⟨hx.1, fun h12 ↦ hx.2 (h12.1.trans_le h12.2)⟩
    · have hand := hne.and_borel_left hα0 hαn hPm hgeγ
      refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hand)
      intro x hx; exact ⟨hx.1, fun h12 ↦ hx.2 (h12.1.symm.trans_le h12.2)⟩
  refine (innerRieszBalayage_of_exists hα0 hα2 hαn ?_).symm
  rw [isInnerRieszBalayage_iff, ← hclass]
  exact hγ

/-- The inner $\alpha$-Riesz equilibrium measure $\gamma_A$ of $A \subseteq \mathbb{R}^n$, defined
as the unique measure satisfying `IsInnerRieszEquilibriumMeasure n α A` when it exists, and `0`
otherwise. -/
noncomputable def innerRieszEquilibriumMeasure (n : ℕ) (α : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) : Measure (EuclideanSpace ℝ (Fin n)) := by
  classical
  exact if h : ∃ γ, IsInnerRieszEquilibriumMeasure n α A γ then h.choose else 0

theorem innerRieszEquilibriumMeasure_of_exists {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} {γ : Measure (EuclideanSpace ℝ (Fin n))}
    (hγ : IsInnerRieszEquilibriumMeasure n α A γ) :
    innerRieszEquilibriumMeasure n α A = γ := by
  classical
  rw [innerRieszEquilibriumMeasure]
  split_ifs with hex
  · exact eq_of_isInnerRieszEquilibriumMeasure hα0 hα2 hαn hex.choose_spec hγ
  · exact False.elim (hex ⟨γ, hγ⟩)

theorem isInnerRieszEquilibriumMeasure_innerRieszEquilibriumMeasure {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))}
    (hex : ∃ γ, IsInnerRieszEquilibriumMeasure n α A γ) :
    IsInnerRieszEquilibriumMeasure n α A (innerRieszEquilibriumMeasure n α A) := by
  classical
  rw [innerRieszEquilibriumMeasure]
  split_ifs
  exact hex.choose_spec

/-- Every bounded subset $B \subseteq \mathbb{R}^n$ admits an inner $\alpha$-Riesz equilibrium
measure belonging to $\mathcal{E}'_B$ with $\gamma_B(\mathbb{R}^n) = \kappa_\alpha(\gamma_B,
\gamma_B) = c_\alpha(B)$ (Section 2, Eqs. `\label{fcap1}`). -/
theorem isInnerRieszEquilibriumMeasure_of_isBounded {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : Bornology.IsBounded B) :
    ∃ γ : Measure (EuclideanSpace ℝ (Fin n)),
      IsInnerRieszEquilibriumMeasure n α B γ ∧
      MemStrongEnergyClosure n α B γ ∧
      γ univ = rieszEnergy n α γ ∧
      γ univ = innerRieszCapacity n α B := by
  obtain ⟨γ, hγ_mem, hγ_le1, hγ_ne1, hγ_E, hγ_cap⟩ :=
    exists_equilibriumMeasure_of_isBounded hα0 hα2 hαn hB
  have hγ_class : γ ∈ EquilibriumSuperharmonicClass n α B := by
    refine ⟨hγ_mem.1.isRieszAdmissible,
      nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hγ_ne1)⟩
    intro x hx; exact ⟨hx.1, fun h1 ↦ hx.2 h1.ge⟩
  have hγ_min : ∀ ν ∈ EquilibriumSuperharmonicClass n α B, ∀ x,
      rieszPotential n α γ x ≤ rieszPotential n α ν x := by
    intro ν hν x
    have hPm : MeasurableSet {z | ¬ (rieszPotential n α γ z = 1)} := by
      have heq : {z | ¬ (rieszPotential n α γ z = 1)} = {z | rieszPotential n α γ z ≠ 1} := rfl
      rw [heq]
      exact (measurableSet_eq_fun (measurable_rieszPotential n α γ) measurable_const).compl
    have hand := hγ_ne1.and_borel_left hα0 hαn hPm hν.2
    have hne_le : NearlyEverywhereOn n α B
        (fun z ↦ rieszPotential n α γ z ≤ rieszPotential n α ν z) := by
      refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hand)
      intro z hz; exact ⟨hz.1, fun h12 ↦ hz.2 (h12.1.trans_le h12.2)⟩
    have hγ_bal : γ = innerRieszBalayage n α B γ :=
      eq_innerRieszBalayage_of_memStrongEnergyClosure hα0 hα2 hαn B hγ_mem.1 hγ_mem (by simp)
    have hν_bal : ν ∈ BalayageSuperharmonicClass n α B γ := ⟨hν.1, hne_le⟩
    rw [hγ_bal]
    exact rieszPotential_innerRieszBalayage_le_of_mem hα0 hα2 hαn B hγ_mem.1.isRieszAdmissible
      hν_bal x
  exact ⟨γ, ⟨hγ_class, hγ_min⟩, hγ_mem, hγ_E, hγ_cap⟩

/-! ### 2. $c_\alpha$-absolute continuity (`zorii.tex:247`) -/

/-- A positive Borel measure $\mu$ on $\mathbb{R}^n$ is **$c_\alpha$-absolutely continuous** if
$\mu(K) = 0$ for every compact set $K \subseteq \mathbb{R}^n$ with $c_\alpha(K) = 0$
(Section 1, line 247). -/
def IsInnerRieszCapacityAbsCont (n : ℕ) (α : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → innerRieszCapacity n α K = 0 → μ K = 0

@[simp, grind =] theorem isInnerRieszCapacityAbsCont_iff {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsInnerRieszCapacityAbsCont n α μ ↔
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → innerRieszCapacity n α K = 0 → μ K = 0 :=
  Iff.rfl

theorem isInnerRieszCapacityAbsCont_zero (n : ℕ) (α : ℝ) :
    IsInnerRieszCapacityAbsCont n α (0 : Measure (EuclideanSpace ℝ (Fin n))) :=
  fun _ _ _ ↦ rfl

theorem IsInnerRieszCapacityAbsCont.mono {n : ℕ} {α : ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsInnerRieszCapacityAbsCont n α μ) (hνμ : ν ≤ μ) :
    IsInnerRieszCapacityAbsCont n α ν :=
  fun K hKc hK0 ↦ nonpos_iff_eq_zero.mp ((hνμ K).trans_eq (hμ K hKc hK0))

theorem IsInnerRieszCapacityAbsCont.add {n : ℕ} {α : ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsInnerRieszCapacityAbsCont n α μ) (hν : IsInnerRieszCapacityAbsCont n α ν) :
    IsInnerRieszCapacityAbsCont n α (μ + ν) := by
  intro K hKc hK0
  simp [hμ K hKc hK0, hν K hKc hK0]

theorem IsInnerRieszCapacityAbsCont.smul {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsInnerRieszCapacityAbsCont n α μ) (c : ℝ≥0∞) :
    IsInnerRieszCapacityAbsCont n α (c • μ) := by
  intro K hKc hK0
  simp [hμ K hKc hK0]

/-- Every $\mu$-measurable set of zero inner $\alpha$-Riesz capacity is $\mu$-negligible for any
locally finite $c_\alpha$-absolutely continuous measure $\mu$. -/
theorem IsInnerRieszCapacityAbsCont.measure_eq_zero_of_innerRieszCapacity_eq_zero {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    (hμ : IsInnerRieszCapacityAbsCont n α μ)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE0 : innerRieszCapacity n α E = 0)
    (hEm : NullMeasurableSet E μ) : μ E = 0 := by
  have hreg : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  rw [← measure_toMeasurable E]
  by_contra hpos
  have h_pos' : 0 < μ E := pos_iff_ne_zero.mpr (by rwa [← measure_toMeasurable E])
  have h_iUnion : E = ⋃ k : ℕ, E ∩ closedBall 0 k := by
    ext x; simp [exists_nat_ge ‖x‖]
  have hex_k : ∃ k : ℕ, 0 < μ (E ∩ closedBall 0 k) := by
    by_contra hno; push Not at hno
    have h0_k : ∀ k : ℕ, μ (E ∩ closedBall 0 k) = 0 := fun k ↦ nonpos_iff_eq_zero.mp (hno k)
    exact h_pos'.ne' (h_iUnion ▸ measure_iUnion_null h0_k)
  obtain ⟨k, hk⟩ := hex_k
  have hk_meas : NullMeasurableSet (E ∩ closedBall 0 k) μ :=
    hEm.inter measurableSet_closedBall.nullMeasurableSet
  have hk_lt : μ (E ∩ closedBall 0 k) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (isCompact_closedBall 0 k).measure_lt_top
  obtain ⟨B, hBE, hBm, hBdiff⟩ := hk_meas.exists_measurable_subset_ae_eq
  have hB_pos : 0 < μ B := by
    have hsub : μ (E ∩ closedBall 0 k) ≤ μ B := by rw [measure_congr hBdiff]
    exact hk.trans_le hsub
  have hB_lt : μ B < ⊤ := (measure_mono hBE).trans_lt hk_lt
  have hsup : μ B = ⨆ (K : Set (EuclideanSpace ℝ (Fin n))) (_ : K ⊆ B) (_ : IsCompact K), μ K :=
    hBm.measure_eq_iSup_isCompact_of_ne_top hB_lt.ne
  rw [hsup] at hB_pos
  obtain ⟨K, hKB, hKc, hK_pos⟩ := by simpa only [lt_iSup_iff] using hB_pos
  have hKE : K ⊆ E := hKB.trans (hBE.trans inter_subset_left)
  have hK0 : innerRieszCapacity n α K = 0 :=
    nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono hKE).trans_eq hE0)
  exact hK_pos.ne' (hμ K hKc hK0)

/-- Every measure $\mu \in \mathcal{E}^+_\alpha$ of finite $\alpha$-Riesz energy is
$c_\alpha$-absolutely continuous (Section 1, line 247). -/
theorem IsFiniteRieszEnergy.isInnerRieszCapacityAbsCont {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsFiniteRieszEnergy n α μ) :
    IsInnerRieszCapacityAbsCont n α μ :=
  fun _ hKc hK0 ↦ measure_eq_zero_of_innerRieszCapacity_eq_zero hK0 hμ
    hKc.measurableSet.nullMeasurableSet

/-- Every locally finite Borel measure $\mu$ whose $\alpha$-Riesz potential $\kappa_\alpha \mu$ is
locally bounded on $\mathbb{R}^n$ is $c_\alpha$-absolutely continuous (Section 1, line 247). -/
theorem isInnerRieszCapacityAbsCont_of_locallyBounded_rieszPotential {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    (hbdd : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ x ∈ K, rieszPotential n α μ x ≤ M) :
    IsInnerRieszCapacityAbsCont n α μ := by
  intro K hKc hK0
  obtain ⟨M, hM_lt, hM_le⟩ := hbdd K hKc
  let μK : Measure (EuclideanSpace ℝ (Fin n)) := μ.restrict K
  have hμK_fin_meas : IsFiniteMeasure μK :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  have hμK_adm : IsRieszAdmissible n α μK := isRieszAdmissible_of_isFiniteMeasure hα0 hαn μK
  have hμK_le_M_ae : ∀ᵐ x ∂μK, rieszPotential n α μK x ≤ M := by
    filter_upwards [ae_restrict_mem hKc.measurableSet] with x hxK
    exact (rieszPotential_mono Measure.restrict_le_self x).trans (hM_le x hxK)
  have hμK_energy : IsFiniteRieszEnergy n α μK := by
    refine ⟨inferInstance, ?_⟩
    rw [rieszEnergy_def, rieszMutualEnergy_def]
    refine (lintegral_mono_ae hμK_le_M_ae).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hM_lt (measure_lt_top μK univ)
  have hμK_conc : IsConcentratedOn μK K := by
    rw [isConcentratedOn_iff, Measure.restrict_apply hKc.measurableSet.compl,
      compl_inter_self, measure_empty]
  have hμK0 : μK = 0 := innerRieszCapacity_eq_zero_iff.mp hK0 μK hμK_energy hμK_conc
  simpa [μK, Measure.restrict_apply_univ] using congrArg (fun ρ : Measure _ ↦ ρ univ) hμK0

/-! ### 3. Building blocks for Theorem 4.2 -/

/-- For any countable set $S$ and locally finite measure $\nu$ on $\mathbb{R}^n$ ($n \ge 1$),
there exists $y \notin S$ with $\nu(\{y\}) = 0$. -/
theorem exists_not_mem_and_measure_singleton_eq_zero {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure ν]
    (S : Set (EuclideanSpace ℝ (Fin n))) (hS : S.Countable) :
    ∃ y : EuclideanSpace ℝ (Fin n), y ∉ S ∧ ν {y} = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα0.trans hαn))
  have hatoms : {y : E | ν {y} ≠ 0}.Countable := by
    have heq : {y : E | ν {y} ≠ 0} = {y : E | 0 < ν (id ⁻¹' {y})} := by
      ext y; exact pos_iff_ne_zero.symm
    rw [heq]
    exact Measure.countable_meas_level_set_pos (μ := ν) measurable_id
  let T : Set ℝ := (fun y : E ↦ y ⟨0, hn1⟩) '' (S ∪ {y : E | ν {y} ≠ 0})
  have hT : T.Countable := (hS.union hatoms).image _
  have hex_t : ∃ t : ℝ, t ∉ T := by
    by_contra hall
    push Not at hall
    have hsub : Icc (0 : ℝ) 1 ⊆ T := fun t _ ↦ hall t
    have h0 := (measure_mono hsub).trans_eq (hT.measure_zero volume)
    simp at h0
  obtain ⟨t, ht⟩ := hex_t
  refine ⟨EuclideanSpace.single ⟨0, hn1⟩ t, fun hyS ↦ ht ⟨_, Or.inl hyS, by simp⟩, ?_⟩
  by_contra hne
  exact ht ⟨_, Or.inr hne, by simp⟩

/-- Inner $\alpha$-irregularity of $y$ for the inverted set $A_y^*$ is equivalent to the Wiener
series at infinity $\sum_{j=0}^\infty c_\alpha(A_j) / q^{j(n-\alpha)} < \infty$ ($q > 1$). -/
theorem not_isInnerRieszRegular_invertedSet_iff_summable {n : ℕ} {α q : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ)) (hq : 1 < q)
    (y : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))) :
    ¬ IsInnerRieszRegular n α (invertedSet y A) y ↔
      Summable (fun j : ℕ ↦
        (innerRieszCapacity n α
          (A ∩ {x | q ^ j ≤ ‖x - y‖ ∧ ‖x - y‖ < q ^ (j + 1)})).toReal /
          q ^ ((j : ℝ) * ((n : ℝ) - α))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqinv : q⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hq0, inv_lt_one_of_one_lt₀ hq⟩
  rw [← mem_innerRieszRegularPoints_iff,
    notMem_innerRieszRegularPoints_iff_summable hα0 hα2 hαn hqinv (invertedSet y A) y]
  let a : ℕ → ℝ := fun j ↦
    (innerRieszCapacity n α
      (A ∩ {x | q ^ j ≤ ‖x - y‖ ∧ ‖x - y‖ < q ^ (j + 1)})).toReal /
      q ^ ((j : ℝ) * ((n : ℝ) - α))
  let b : ℕ → ℝ := fun j ↦
    (innerRieszCapacity n α
      (invertedSet y A ∩ {x | (q⁻¹) ^ (j + 1) < ‖x - y‖ ∧ ‖x - y‖ ≤ (q⁻¹) ^ j})).toReal /
      (q⁻¹) ^ ((j : ℝ) * ((n : ℝ) - α))
  change Summable b ↔ Summable a
  have ha_nn : ∀ j : ℕ, 0 ≤ a j := fun j ↦ div_nonneg ENNReal.toReal_nonneg (by positivity)
  have hb_nn : ∀ j : ℕ, 0 ≤ b j := fun j ↦ div_nonneg ENNReal.toReal_nonneg (by positivity)
  have hshell_eq : ∀ j : ℕ,
      invertedSet y (A ∩ {x | q ^ j ≤ ‖x - y‖ ∧ ‖x - y‖ < q ^ (j + 1)}) =
        invertedSet y A ∩ {x | (q⁻¹) ^ (j + 1) < ‖x - y‖ ∧ ‖x - y‖ ≤ (q⁻¹) ^ j} := fun j ↦ by
    rw [invertedSet_inter_Ico_norm_sub y A (pow_pos hq0 j)
      (pow_le_pow_right₀ hq.le (Nat.le_succ j)), ← inv_pow, ← inv_pow]
  have hcap_lt : ∀ j : ℕ,
      innerRieszCapacity n α (A ∩ {x | q ^ j ≤ ‖x - y‖ ∧ ‖x - y‖ < q ^ (j + 1)}) < ⊤ := fun j ↦
    innerRieszCapacity_lt_top_of_isBounded hαn
      ((Metric.isBounded_closedBall (x := y) (r := q ^ (j + 1))).subset fun _ hx ↦ by
        rw [mem_closedBall, dist_eq_norm]; exact hx.2.2.le)
  have hcap_lt_inv : ∀ j : ℕ,
      innerRieszCapacity n α
        (invertedSet y A ∩ {x | (q⁻¹) ^ (j + 1) < ‖x - y‖ ∧ ‖x - y‖ ≤ (q⁻¹) ^ j}) < ⊤ := fun j ↦
    innerRieszCapacity_lt_top_of_isBounded hαn
      ((Metric.isBounded_closedBall (x := y) (r := (q⁻¹) ^ j)).subset fun _ hx ↦ by
        rw [mem_closedBall, dist_eq_norm]; exact hx.2.2)
  have hrel : ∀ j : ℕ, q ^ (-2 * ((n : ℝ) - α)) * a j ≤ b j ∧ b j ≤ a j := by
    intro j
    obtain ⟨hlow, hhigh⟩ := innerRieszCapacity_invertedSet_exteriorShell_bounds hαn hq y A j
    rw [hshell_eq j] at hlow hhigh
    let cA : ℝ :=
      (innerRieszCapacity n α (A ∩ {x | q ^ j ≤ ‖x - y‖ ∧ ‖x - y‖ < q ^ (j + 1)})).toReal
    let cB : ℝ :=
      (innerRieszCapacity n α
        (invertedSet y A ∩ {x | (q⁻¹) ^ (j + 1) < ‖x - y‖ ∧ ‖x - y‖ ≤ (q⁻¹) ^ j})).toReal
    have hcA_nn : 0 ≤ cA := ENNReal.toReal_nonneg
    have hlow_r : q ^ (-(2 * (j : ℝ) + 2) * ((n : ℝ) - α)) * cA ≤ cB := by
      have hto := (ENNReal.toReal_le_toReal (hlow.trans_lt (hcap_lt_inv j)).ne
        (hcap_lt_inv j).ne).mpr hlow
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hto
    have hhigh_r : cB ≤ q ^ (-2 * (j : ℝ) * ((n : ℝ) - α)) * cA := by
      have hlt : ENNReal.ofReal (q ^ (-2 * (j : ℝ) * ((n : ℝ) - α))) *
          innerRieszCapacity n α (A ∩ {x | q ^ j ≤ ‖x - y‖ ∧ ‖x - y‖ < q ^ (j + 1)}) < ⊤ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hcap_lt j)
      have hto := (ENNReal.toReal_le_toReal (hcap_lt_inv j).ne hlt.ne).mpr hhigh
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hto
    have hden_b : (q⁻¹) ^ ((j : ℝ) * ((n : ℝ) - α)) = q ^ (-(j : ℝ) * ((n : ℝ) - α)) := by
      rw [Real.inv_rpow hq0.le, ← Real.rpow_neg hq0.le]; congr 1; ring
    have hb_eq : b j = q ^ ((j : ℝ) * ((n : ℝ) - α)) * cB := by
      dsimp only [b, cB]
      rw [hden_b, div_eq_mul_inv, ← Real.rpow_neg hq0.le, neg_mul, neg_neg, mul_comm]
    have ha_eq : a j = q ^ (-(j : ℝ) * ((n : ℝ) - α)) * cA := by
      dsimp only [a, cA]
      rw [div_eq_mul_inv, ← Real.rpow_neg hq0.le, neg_mul, mul_comm]
    refine ⟨?_, ?_⟩
    · rw [hb_eq, ha_eq, ← mul_assoc, ← Real.rpow_add hq0]
      calc q ^ (-2 * ((n : ℝ) - α) + -(j : ℝ) * ((n : ℝ) - α)) * cA
          = q ^ ((j : ℝ) * ((n : ℝ) - α)) *
              (q ^ (-(2 * (j : ℝ) + 2) * ((n : ℝ) - α)) * cA) := by
            rw [← mul_assoc, ← Real.rpow_add hq0]; congr 2; ring
        _ ≤ q ^ ((j : ℝ) * ((n : ℝ) - α)) * cB :=
            mul_le_mul_of_nonneg_left hlow_r (by positivity)
    · rw [hb_eq, ha_eq]
      calc q ^ ((j : ℝ) * ((n : ℝ) - α)) * cB
          ≤ q ^ ((j : ℝ) * ((n : ℝ) - α)) * (q ^ (-2 * (j : ℝ) * ((n : ℝ) - α)) * cA) :=
            mul_le_mul_of_nonneg_left hhigh_r (by positivity)
        _ = q ^ (-(j : ℝ) * ((n : ℝ) - α)) * cA := by
            rw [← mul_assoc, ← Real.rpow_add hq0]; congr 2; ring
  refine ⟨fun hb ↦ ?_, fun ha ↦ Summable.of_nonneg_of_le hb_nn (fun j ↦ (hrel j).2) ha⟩
  have hmul : Summable (fun j ↦ q ^ (-2 * ((n : ℝ) - α)) * a j) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (by positivity) (ha_nn j))
      (fun j ↦ (hrel j).1) hb
  have hpos_c : q ^ (-2 * ((n : ℝ) - α)) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
  have hmul' : Summable (fun j : ℕ ↦
      (innerRieszCapacity n α
        (A ∩ {x | q ^ j ≤ ‖x - y‖ ∧ ‖x - y‖ < q ^ (j + 1)})).toReal /
        q ^ ((j : ℝ) * ((n : ℝ) - α))) := by
    convert hmul.mul_left (q ^ (-2 * ((n : ℝ) - α)))⁻¹ using 1
    ext j; dsimp only [a]; field_simp [hpos_c]
  exact hmul'

/-- Independence of the inversion center $y \in \mathbb{R}^n$ for inner $\alpha$-irregularity of
$y$ with respect to $A_y^*$ (Section 4, Theorem 4.2(iv)--(v) and Definition 4.3). -/
theorem not_isInnerRieszRegular_invertedSet_iff_forall {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    ¬ IsInnerRieszRegular n α (invertedSet y A) y ↔
      ∀ y' : EuclideanSpace ℝ (Fin n), ¬ IsInnerRieszRegular n α (invertedSet y' A) y' := by
  refine ⟨fun hy y' ↦ ?_, fun hall ↦ hall y⟩
  have hq2 : (1 : ℝ) < 2 := by norm_num
  rw [not_isInnerRieszRegular_invertedSet_iff_summable hα0 hα2 hαn hq2 y A] at hy
  rw [not_isInnerRieszRegular_invertedSet_iff_summable hα0 hα2 hαn hq2 y' A]
  obtain ⟨N, hN⟩ := exists_nat_ge ‖y - y'‖
  let S : EuclideanSpace ℝ (Fin n) → ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun z j ↦
    {x | (2 : ℝ) ^ j ≤ ‖x - z‖ ∧ ‖x - z‖ < (2 : ℝ) ^ (j + 1)}
  have hS_meas : ∀ z j, MeasurableSet (S z j) := fun z j ↦
    (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
      |>.measurableSet.inter
      ((isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
        |>.measurableSet)
  let b : ℕ → ℝ := fun j ↦
    (innerRieszCapacity n α (A ∩ S y j)).toReal / (2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) - α))
  let a : ℕ → ℝ := fun j ↦
    (innerRieszCapacity n α (A ∩ S y' j)).toReal / (2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) - α))
  change Summable a
  have hshift_sum : ∀ m : ℕ, Summable (fun k : ℕ ↦ b (k + m)) := fun m ↦
    (summable_nat_add_iff m).mpr hy
  have htail : Summable (fun k : ℕ ↦ a (k + (N + 2))) := by
    let C : ℝ := (2 : ℝ) ^ ((n : ℝ) - α) + 1 + (2 : ℝ) ^ (-((n : ℝ) - α))
    have hdom : Summable (fun k : ℕ ↦
        C * (b (k + (N + 1)) + b (k + (N + 2)) + b (k + (N + 3)))) :=
      (((hshift_sum (N + 1)).add (hshift_sum (N + 2))).add (hshift_sum (N + 3))).mul_left C
    refine Summable.of_nonneg_of_le
      (fun _ ↦ div_nonneg ENNReal.toReal_nonneg (by positivity)) (fun k ↦ ?_) hdom
    let j : ℕ := k + (N + 2)
    let Bi : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦
      if i = 0 then S y (j - 1) else if i = 1 then S y j else if i = 2 then S y (j + 1) else ∅
    have hBi_meas : ∀ i : ℕ, MeasurableSet (Bi i) := fun i ↦ by
      dsimp only [Bi]; split_ifs
      · exact hS_meas y (j - 1)
      · exact hS_meas y j
      · exact hS_meas y (j + 1)
      · exact MeasurableSet.empty
    have hcov : A ∩ S y' j ⊆ ⋃ i : ℕ, (A ∩ S y' j) ∩ Bi i := by
      intro x ⟨hxA, hxj1, hxj2⟩
      have hj_ge2 : 2 ≤ j := by dsimp only [j]; omega
      have hdist_le : ‖y - y'‖ ≤ (2 : ℝ) ^ (j - 1) := by
        have hN_le : (N : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by dsimp only [j]; omega : N ≤ j - 1)
        have hpow_le : ((j - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j - 1) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := j - 1)).le
        exact hN.trans (hN_le.trans hpow_le)
      have hxy_low : (2 : ℝ) ^ (j - 1) ≤ ‖x - y‖ := by
        have htri : ‖x - y'‖ ≤ ‖x - y‖ + ‖y - y'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hpow_j : (2 : ℝ) ^ j = (2 : ℝ) ^ (j - 1) + (2 : ℝ) ^ (j - 1) := by
          have hj1 : j = (j - 1) + 1 := by omega
          conv_lhs => rw [hj1, pow_succ]
          ring
        linarith
      have hxy_high : ‖x - y‖ < (2 : ℝ) ^ (j + 2) := by
        have htri : ‖x - y‖ ≤ ‖x - y'‖ + ‖y - y'‖ := by
          have h1 : ‖x - y‖ ≤ ‖x - y'‖ + ‖y' - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          rwa [norm_sub_rev y' y] at h1
        have hpow_j2 : (2 : ℝ) ^ (j + 1) + (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ (j + 2) := by
          have hj_le : (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ (j + 1) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          rw [pow_succ _ (j + 1)]
          linarith
        linarith
      by_cases h1 : ‖x - y‖ < (2 : ℝ) ^ j
      · have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel (by omega)
        exact mem_iUnion.mpr ⟨0, ⟨hxA, hxj1, hxj2⟩, by simp [Bi, S, hj_eq, hxy_low, h1]⟩
      · push Not at h1
        by_cases h2 : ‖x - y‖ < (2 : ℝ) ^ (j + 1)
        · exact mem_iUnion.mpr ⟨1, ⟨hxA, hxj1, hxj2⟩, by simp [Bi, S, h1, h2]⟩
        · push Not at h2
          exact mem_iUnion.mpr ⟨2, ⟨hxA, hxj1, hxj2⟩, by simp [Bi, S, h2, hxy_high]⟩
    have hsubadd := innerRieszCapacity_iUnion_inter_borel_le_tsum hα0 hαn (A ∩ S y' j) Bi hBi_meas
    obtain ⟨capTerm, hcapTerm⟩ : ∃ capTerm : ℕ → ℝ≥0∞,
        capTerm = fun i ↦ innerRieszCapacity n α ((A ∩ S y' j) ∩ Bi i) := ⟨_, rfl⟩
    have hcap_le : innerRieszCapacity n α (A ∩ S y' j) ≤
        innerRieszCapacity n α (A ∩ S y (j - 1)) +
          innerRieszCapacity n α (A ∩ S y j) +
          innerRieszCapacity n α (A ∩ S y (j + 1)) := by
      refine ((innerRieszCapacity_mono hcov).trans hsubadd).trans ?_
      rw [← hcapTerm, tsum_eq_iSup_sum]
      refine iSup_le fun s ↦ ?_
      have hsum_le : ∑ i ∈ s, capTerm i ≤ ∑ i ∈ ({0, 1, 2} : Finset ℕ), capTerm i := by
        calc ∑ i ∈ s, capTerm i
            = ∑ i ∈ s, (if i ∈ ({0, 1, 2} : Finset ℕ) then capTerm i else 0) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                split_ifs with hi
                · rfl
                · have hbi : Bi i = ∅ := by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                    dsimp only [Bi]; split_ifs <;> tauto
                  rw [hcapTerm]; simp [hbi]
          _ = ∑ i ∈ s.filter (· ∈ ({0, 1, 2} : Finset ℕ)), capTerm i :=
                (Finset.sum_filter _ _).symm
          _ ≤ ∑ i ∈ ({0, 1, 2} : Finset ℕ), capTerm i :=
                Finset.sum_le_sum_of_subset fun i hi ↦ (Finset.mem_filter.mp hi).2
      refine hsum_le.trans ?_
      simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
        Finset.sum_singleton, ← add_assoc, hcapTerm]
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact innerRieszCapacity_mono (fun x ⟨⟨hxA, _⟩, hxB⟩ ↦ ⟨hxA, by simpa [Bi] using hxB⟩)
      · exact innerRieszCapacity_mono (fun x ⟨⟨hxA, _⟩, hxB⟩ ↦ ⟨hxA, by simpa [Bi] using hxB⟩)
      · exact innerRieszCapacity_mono (fun x ⟨⟨hxA, _⟩, hxB⟩ ↦ ⟨hxA, by simpa [Bi] using hxB⟩)
    have hlt_shell : ∀ z m, innerRieszCapacity n α (A ∩ S z m) < ⊤ := fun z m ↦
      innerRieszCapacity_lt_top_of_isBounded hαn
        ((Metric.isBounded_closedBall (x := z) (r := (2 : ℝ) ^ (m + 1))).subset fun _ hx ↦ by
          rw [mem_closedBall, dist_eq_norm]; exact hx.2.2.le)
    have hto_real := (ENNReal.toReal_le_toReal (hlt_shell y' j).ne
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨(hlt_shell y (j - 1)).ne, (hlt_shell y j).ne⟩, (hlt_shell y (j + 1)).ne⟩)).mpr hcap_le
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨(hlt_shell y (j - 1)).ne, (hlt_shell y j).ne⟩)
      (hlt_shell y (j + 1)).ne,
      ENNReal.toReal_add (hlt_shell y (j - 1)).ne (hlt_shell y j).ne] at hto_real
    have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
    have hjm1 : j - 1 = k + (N + 1) := by dsimp only [j]; omega
    have hjp1 : j + 1 = k + (N + 3) := by dsimp only [j]; omega
    have hterm1 : (innerRieszCapacity n α (A ∩ S y (j - 1))).toReal /
        (2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) - α)) ≤
          (2 : ℝ) ^ (-((n : ℝ) - α)) * b (k + (N + 1)) := by
      have hpow : (2 : ℝ) ^ (((j - 1 : ℕ) : ℝ) * ((n : ℝ) - α)) =
          (2 : ℝ) ^ (-((n : ℝ) - α)) * (2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) - α)) := by
        rw [← Real.rpow_add h2pos]; congr 1
        have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
          rw [Nat.cast_sub (by dsimp only [j]; omega), Nat.cast_one]
        rw [hcast]; ring
      refine le_of_eq ?_
      dsimp only [b]
      rw [← hjm1, hpow, mul_comm ((2 : ℝ) ^ (-((n : ℝ) - α))), ← div_div, div_right_comm, mul_comm]
      exact (div_mul_cancel₀ _ (by positivity)).symm
    have hterm2 : (innerRieszCapacity n α (A ∩ S y j)).toReal /
        (2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) - α)) ≤ 1 * b (k + (N + 2)) := by
      dsimp only [b, j]; rw [one_mul]
    have hterm3 : (innerRieszCapacity n α (A ∩ S y (j + 1))).toReal /
        (2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) - α)) ≤
          (2 : ℝ) ^ ((n : ℝ) - α) * b (k + (N + 3)) := by
      have hpow : (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * ((n : ℝ) - α)) =
          (2 : ℝ) ^ ((n : ℝ) - α) * (2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) - α)) := by
        rw [← Real.rpow_add h2pos]; congr 1; push_cast; ring
      refine le_of_eq ?_
      dsimp only [b]
      rw [← hjp1, hpow, mul_comm ((2 : ℝ) ^ ((n : ℝ) - α)), ← div_div, div_right_comm, mul_comm]
      exact (div_mul_cancel₀ _ (by positivity)).symm
    have hC_pos : 0 < C := by dsimp only [C]; positivity
    have hb_nonneg : ∀ m, 0 ≤ b m := fun _ ↦ div_nonneg ENNReal.toReal_nonneg (by positivity)
    calc a (k + (N + 2))
        = (innerRieszCapacity n α (A ∩ S y' j)).toReal / (2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) - α)) := rfl
      _ ≤ ((innerRieszCapacity n α (A ∩ S y (j - 1))).toReal +
            (innerRieszCapacity n α (A ∩ S y j)).toReal +
            (innerRieszCapacity n α (A ∩ S y (j + 1))).toReal) /
            (2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) - α)) :=
          div_le_div_of_nonneg_right hto_real (by positivity)
      _ = (innerRieszCapacity n α (A ∩ S y (j - 1))).toReal /
            (2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) - α)) +
          (innerRieszCapacity n α (A ∩ S y j)).toReal /
            (2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) - α)) +
          (innerRieszCapacity n α (A ∩ S y (j + 1))).toReal /
            (2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) - α)) := by
          rw [add_div, add_div]
      _ ≤ (2 : ℝ) ^ (-((n : ℝ) - α)) * b (k + (N + 1)) + 1 * b (k + (N + 2)) +
            (2 : ℝ) ^ ((n : ℝ) - α) * b (k + (N + 3)) :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
      _ ≤ C * (b (k + (N + 1)) + b (k + (N + 2)) + b (k + (N + 3))) := by
          dsimp only [C]
          nlinarith [hb_nonneg (k + (N + 1)), hb_nonneg (k + (N + 2)), hb_nonneg (k + (N + 3)),
            Real.rpow_pos_of_pos h2pos ((n : ℝ) - α), Real.rpow_pos_of_pos h2pos (-((n : ℝ) - α))]
  exact (summable_nat_add_iff (N + 2)).mp htail

private lemma measure_eq_zero_of_rieszPotential_le_rieszKernel {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]
    (y : EuclideanSpace ℝ (Fin n)) (hy0 : μ {y} = 0)
    (hle : ∀ z, rieszPotential n α μ z ≤ rieszKernel n α z y)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : IsCompact K)
    (hK0 : innerRieszCapacity n α K = 0) : μ K = 0 := by
  have hsplit : μ K = μ (K ∩ {y}) + μ (K \ {y}) :=
    (measure_inter_add_sdiff K (measurableSet_singleton y)).symm
  have h1 : μ (K ∩ {y}) = 0 := measure_mono_null inter_subset_right hy0
  have h2 : μ (K \ {y}) = 0 := by
    have hfin : μ (K \ {y}) < ⊤ := (measure_mono sdiff_subset).trans_lt hKc.measure_lt_top
    rw [← nonpos_iff_eq_zero,
      (hKc.measurableSet.diff (measurableSet_singleton y)).measure_eq_iSup_isCompact_of_ne_top
        hfin.ne]
    refine iSup₂_le fun L hLK ↦ iSup_le fun hLc ↦ ?_
    have hy_not_L : y ∈ Lᶜ := fun hyL ↦ (hLK hyL).2 (mem_singleton y)
    obtain ⟨r, hr_pos, hr_disj⟩ := Metric.isOpen_iff.mp hLc.isClosed.isOpen_compl y hy_not_L
    have hL_cap0 : innerRieszCapacity n α L = 0 :=
      nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono (hLK.trans sdiff_subset)).trans_eq hK0)
    obtain ⟨μL, hμL⟩ : ∃ μL : Measure (EuclideanSpace ℝ (Fin n)), μL = μ.restrict L := ⟨_, rfl⟩
    have hμL_le : μL ≤ μ := hμL ▸ Measure.restrict_le_self
    have hμL_fin : IsFiniteMeasure μL :=
      ⟨by rw [hμL, Measure.restrict_apply_univ]; exact hLc.measure_lt_top⟩
    have hμL_adm : IsRieszAdmissible n α μL := isRieszAdmissible_of_isFiniteMeasure hα0 hαn μL
    have hμL_ae : ∀ᵐ z ∂μL,
        rieszPotential n α μL z ≤ ENNReal.ofReal (r ^ (α - (n : ℝ))) := by
      rw [hμL]
      filter_upwards [ae_restrict_mem hLc.measurableSet] with z hzL
      have hdist : r ≤ ‖z - y‖ := by
        by_contra hlt; push Not at hlt
        rw [← dist_eq_norm] at hlt
        exact hr_disj hlt hzL
      have hne : z ≠ y := fun h ↦ by rw [h, sub_self, norm_zero] at hdist; linarith
      calc rieszPotential n α (μ.restrict L) z
          = rieszPotential n α μL z := by rw [hμL]
        _ ≤ rieszPotential n α μ z := rieszPotential_mono hμL_le z
        _ ≤ rieszKernel n α z y := hle z
        _ = ENNReal.ofReal (‖z - y‖ ^ (α - (n : ℝ))) := rieszKernel_of_ne hne
        _ ≤ ENNReal.ofReal (r ^ (α - (n : ℝ))) :=
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hr_pos hdist
              (sub_nonpos.mpr hαn.le))
    have hμL_energy : IsFiniteRieszEnergy n α μL := by
      refine ⟨inferInstance, ?_⟩
      rw [rieszEnergy_def, rieszMutualEnergy_def]
      refine (lintegral_mono_ae hμL_ae).trans_lt ?_
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μL univ)
    have hμL_conc : IsConcentratedOn μL L := by
      rw [isConcentratedOn_iff, hμL, Measure.restrict_apply hLc.measurableSet.compl,
        compl_inter_self, measure_empty]
    have hμL0 : μL = 0 := innerRieszCapacity_eq_zero_iff.mp hL_cap0 μL hμL_energy hμL_conc
    have hμL_univ : μL univ = 0 := congrArg (fun ρ : Measure _ ↦ ρ univ) hμL0
    rw [hμL, Measure.restrict_apply_univ] at hμL_univ
    exact hμL_univ.le
  rw [hsplit, h1, h2, add_zero]

/-- The inner $\alpha$-harmonic measure $\varepsilon_y^B$ is $c_\alpha$-absolutely continuous if
and only if $y$ is inner $\alpha$-irregular for $B$. -/
theorem isInnerRieszCapacityAbsCont_innerHarmonicMeasure_iff {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (B : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    IsInnerRieszCapacityAbsCont n α (innerHarmonicMeasure n α B y) ↔
      ¬ IsInnerRieszRegular n α B y := by
  have := (isRieszAdmissible_innerHarmonicMeasure hα0 hα2 hαn B y).isLocallyFiniteMeasure
  refine ⟨fun habs hreg ↦ ?_, fun hnreg K hKc hK0 ↦ ?_⟩
  · have hy0 : innerHarmonicMeasure n α B y {y} = 0 :=
      habs {y} isCompact_singleton (innerRieszCapacity_singleton hαn y)
    rw [isInnerRieszRegular_iff] at hreg
    rw [hreg, Measure.dirac_apply' _ (measurableSet_singleton y),
      indicator_of_mem (mem_singleton y)] at hy0
    exact one_ne_zero hy0
  · exact measure_eq_zero_of_rieszPotential_le_rieszKernel hα0 hαn
      (innerHarmonicMeasure n α B y) y
      (innerHarmonicMeasure_singleton_eq_zero_of_not_isInnerRieszRegular hα0 hα2 hαn B y hnreg)
      (rieszPotential_innerHarmonicMeasure_le hα0 hα2 hαn B y) hKc hK0

/-- If $y$ is inner $\alpha$-irregular for $A_y^*$, then $\mathcal{K}_y \varepsilon_y^{A_y^*}$ is
the inner $\alpha$-Riesz equilibrium measure of $A$ and is involutive under $\mathcal{K}_y$
(Section 4, Theorem 4.2 and Eq. `\label{har-eq}`). -/
theorem kelvinTransform_innerHarmonicMeasure_isEquilibrium {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n))
    (hy_nreg : ¬ IsInnerRieszRegular n α (invertedSet y A) y) :
    IsInnerRieszEquilibriumMeasure n α A
      (kelvinTransform α y (innerHarmonicMeasure n α (invertedSet y A) y)) ∧
    kelvinTransform α y (kelvinTransform α y (innerHarmonicMeasure n α (invertedSet y A) y)) =
      innerHarmonicMeasure n α (invertedSet y A) y := by
  let E := EuclideanSpace ℝ (Fin n)
  let εstar : Measure E := innerHarmonicMeasure n α (invertedSet y A) y
  have hε_adm := isRieszAdmissible_innerHarmonicMeasure hα0 hα2 hαn (invertedSet y A) y
  have hε_y : εstar {y} = 0 :=
    innerHarmonicMeasure_singleton_eq_zero_of_not_isInnerRieszRegular
      hα0 hα2 hαn (invertedSet y A) y hy_nreg
  let γ : Measure E := kelvinTransform α y εstar
  have hγ_adm : IsRieszAdmissible n α γ := hε_adm.kelvinTransform hα0 hαn y
  have hinv_eq : kelvinTransform α y γ = εstar :=
    kelvinTransform_kelvinTransform_of_singleton_eq_zero α y hε_y
  refine ⟨⟨⟨hγ_adm, ?_⟩, fun ν hν ↦ ?_⟩, hinv_eq⟩
  · rw [nearlyEverywhereOn_iff]
    have hε_ne := nearlyEverywhereOn_rieszPotential_innerHarmonicMeasure_eq
      hα0 hα2 hαn (invertedSet y A) y
    rw [nearlyEverywhereOn_invertedSet_iff hα0 hαn y A, nearlyEverywhereOn_iff] at hε_ne
    have hsub : {x ∈ A | ¬ (1 ≤ rieszPotential n α γ x)} ⊆
        {y} ∪ {x ∈ A | ¬ (rieszPotential n α εstar (sphereInversion y x) =
          rieszKernel n α (sphereInversion y x) y)} := by
      intro x ⟨hxA, hnot⟩
      rcases eq_or_ne x y with rfl | hxy
      · exact Or.inl rfl
      · refine Or.inr ⟨hxA, fun heq ↦ hnot ?_⟩
        change 1 ≤ rieszPotential n α (kelvinTransform α y εstar) x
        rw [rieszPotential_kelvinTransform_of_ne_of_singleton_eq_zero hαn hxy hε_y, heq,
          rieszKernel_of_ne (sphereInversion_ne_center_iff.mpr hxy)]
        have hx_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
        have hexp : α - (n : ℝ) + ((n : ℝ) - α) = 0 := by ring
        rw [← ofReal_norm, norm_sphereInversion_sub_center hxy,
          Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le, neg_sub,
          ENNReal.ofReal_rpow_of_pos hx_pos, ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add hx_pos, hexp, Real.rpow_zero, ENNReal.ofReal_one]
    refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono hsub).trans ?_)
    have hcap0 : innerRieszCapacity n α ({y} ∪
        {x ∈ A | ¬ (rieszPotential n α εstar (sphereInversion y x) =
          rieszKernel n α (sphereInversion y x) y)}) = 0 := by
      have h0 : innerRieszCapacity n α {y} = 0 := innerRieszCapacity_singleton hαn y
      have hcov2 : {y} ∪ {x ∈ A | ¬ (rieszPotential n α εstar (sphereInversion y x) =
          rieszKernel n α (sphereInversion y x) y)} ⊆
          ⋃ m : ℕ, ({y} ∪ {x ∈ A | ¬ (rieszPotential n α εstar (sphereInversion y x) =
            rieszKernel n α (sphereInversion y x) y)}) ∩
            (if m = 0 then {y} else ({y} : Set E)ᶜ) := by
        intro z hz
        by_cases hzy : z = y
        · exact mem_iUnion.mpr ⟨0, hz, by simp [hzy]⟩
        · exact mem_iUnion.mpr ⟨1, hz, by simp [hzy]⟩
      refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono hcov2).trans_eq
        (innerRieszCapacity_iUnion_inter_borel_eq_zero hα0 hαn
          (fun m ↦ by
            split_ifs
            · exact measurableSet_singleton y
            · exact (measurableSet_singleton y).compl)
          fun m ↦ by
            split_ifs
            · exact nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono inter_subset_right).trans_eq h0)
            · refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hε_ne)
              rintro z ⟨hz_u, hzy⟩
              rcases hz_u with rfl | hz2
              · exact False.elim (hzy rfl)
              · exact hz2))
    exact hcap0.le
  · have hstep_L : ∀ L : {L : Set E // IsCompact L ∧ L ⊆ invertedSet y A},
        ∀ x : E,
          (if x = y then (innerHarmonicMeasure n α L.1 y) univ
           else ‖x - y‖ₑ ^ (α - (n : ℝ)) *
             rieszPotential n α (innerHarmonicMeasure n α L.1 y) (sphereInversion y x)) ≤
            rieszPotential n α ν x := by
      intro L x
      have hy_not_L : L.1 ⊆ ({y} : Set E)ᶜ :=
        fun _ hzL ↦ invertedSet_subset_compl_center y A (L.2.2 hzL)
      let KL : Set E := sphereInversion y '' L.1
      have hKL_comp : IsCompact KL := (isCompact_image_sphereInversion L.2.1 hy_not_L).1
      have hKL_sub : KL ⊆ A := by
        rintro _ ⟨z, hzL, rfl⟩
        have hinv := L.2.2 hzL
        rw [mem_invertedSet_iff] at hinv
        simpa using hinv.2
      have hy_not_KL : y ∉ KL :=
        fun hyKL ↦ image_sphereInversion_subset_compl_center hy_not_L hyKL rfl
      obtain ⟨γKL, hγKL_eq, hγKL_mem, _, _⟩ :=
        isInnerRieszEquilibriumMeasure_of_isBounded hα0 hα2 hαn hKL_comp.isBounded
      have hγKL_conc : IsConcentratedOn γKL KL := by
        have hc := hγKL_mem.isConcentratedOn_closure hα0 hαn
        rwa [hKL_comp.isClosed.closure_eq] at hc
      have hγKL_y : γKL {y} = 0 :=
        measure_mono_null (singleton_subset_iff.mpr hy_not_KL) (isConcentratedOn_iff.mp hγKL_conc)
      have hν_KL : ν ∈ EquilibriumSuperharmonicClass n α KL :=
        ⟨hν.1, hν.2.mono hKL_sub⟩
      have hγKL_le_ν : ∀ u : E, rieszPotential n α γKL u ≤ rieszPotential n α ν u :=
        hγKL_eq.2 ν hν_KL
      let σKL : Measure E := kelvinTransform α y γKL
      have hσKL_adm : IsRieszAdmissible n α σKL := hγKL_eq.1.1.kelvinTransform hα0 hαn y
      have hKL_inv : invertedSet y KL = L.1 := by
        ext z
        simp only [KL, mem_invertedSet_iff, mem_image]
        refine ⟨?_, fun hzL ↦ ⟨hy_not_L hzL, z, hzL, rfl⟩⟩
        rintro ⟨_, u, huL, hinv⟩
        have hu := congrArg (sphereInversion y) hinv
        rw [sphereInversion_involutive, sphereInversion_involutive] at hu
        rwa [← hu]
      have hσKL_bal : σKL ∈ BalayageSuperharmonicClass n α L.1 (Measure.dirac y) := by
        refine ⟨hσKL_adm, ?_⟩
        rw [← hKL_inv, nearlyEverywhereOn_invertedSet_iff hα0 hαn y KL, nearlyEverywhereOn_iff]
        have hγKL_ne := hγKL_eq.1.2
        rw [nearlyEverywhereOn_iff] at hγKL_ne
        refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hγKL_ne)
        intro u ⟨huKL, hnot⟩
        refine ⟨huKL, fun h1 ↦ hnot ?_⟩
        have huy : u ≠ y := fun h ↦ hy_not_KL (h ▸ huKL)
        rw [rieszPotential_dirac,
          rieszKernel_of_ne (sphereInversion_ne_center_iff.mpr huy),
          rieszPotential_kelvinTransform_sphereInversion_of_singleton_eq_zero hαn huy hγKL_y]
        have hu_pos : 0 < ‖u - y‖ := norm_sub_pos_iff.mpr huy
        rw [← ofReal_norm, norm_sphereInversion_sub_center huy,
          Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le, neg_sub,
          ENNReal.ofReal_rpow_of_pos hu_pos]
        calc ENNReal.ofReal (‖u - y‖ ^ ((n : ℝ) - α))
            = ENNReal.ofReal (‖u - y‖ ^ ((n : ℝ) - α)) * 1 := (mul_one _).symm
          _ ≤ ENNReal.ofReal (‖u - y‖ ^ ((n : ℝ) - α)) * rieszPotential n α γKL u :=
              mul_le_mul_of_nonneg_left h1 zero_le
      have hεL_le_σKL : ∀ z : E,
          rieszPotential n α (innerHarmonicMeasure n α L.1 y) z ≤ rieszPotential n α σKL z :=
        rieszPotential_innerRieszBalayage_le_of_mem hα0 hα2 hαn L.1
          (isRieszAdmissible_dirac hα0 hαn y) hσKL_bal
      split_ifs with hxy
      · subst hxy
        have := (isRieszAdmissible_innerHarmonicMeasure hα0 hα2 hαn L.1 x).isLocallyFiniteMeasure
        have := hσKL_adm.isLocallyFiniteMeasure
        calc (innerHarmonicMeasure n α L.1 x) univ
            ≤ σKL univ := measure_univ_le_of_rieszPotential_le hα0 hαn hεL_le_σKL
          _ = rieszPotential n α (kelvinTransform α x σKL) x :=
              (rieszPotential_kelvinTransform_center_of_singleton_eq_zero α x
                (kelvinTransform_singleton_center α x γKL)).symm
          _ = rieszPotential n α γKL x := by
              dsimp only [σKL]
              rw [kelvinTransform_kelvinTransform_of_singleton_eq_zero α x hγKL_y]
          _ ≤ rieszPotential n α ν x := hγKL_le_ν x
      · calc ‖x - y‖ₑ ^ (α - (n : ℝ)) *
              rieszPotential n α (innerHarmonicMeasure n α L.1 y) (sphereInversion y x)
            ≤ ‖x - y‖ₑ ^ (α - (n : ℝ)) * rieszPotential n α σKL (sphereInversion y x) :=
              mul_le_mul_of_nonneg_left (hεL_le_σKL (sphereInversion y x)) zero_le
          _ = rieszPotential n α γKL x := by
              rw [rieszPotential_kelvinTransform_sphereInversion_of_singleton_eq_zero
                hαn hxy hγKL_y, ← mul_assoc]
              have hx_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hx_pos,
                ENNReal.ofReal_rpow_of_pos hx_pos, ← ENNReal.ofReal_mul (by positivity),
                ← Real.rpow_add hx_pos, sub_add_sub_cancel, sub_self, Real.rpow_zero,
                ENNReal.ofReal_one, one_mul]
          _ ≤ rieszPotential n α ν x := hγKL_le_ν x
    intro x
    rcases eq_or_ne x y with rfl | hxy
    · rw [rieszPotential_kelvinTransform_center_of_singleton_eq_zero α x hε_y]
      have hvag := tendstoVaguely_innerRieszBalayage_compact hα0 hα2 hαn (invertedSet x A)
        (isRieszAdmissible_dirac hα0 hαn x)
      have := (isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn (invertedSet x A)
        (isRieszAdmissible_dirac hα0 hαn x)).isLocallyFiniteMeasure
      have hne : Nonempty {L : Set E // IsCompact L ∧ L ⊆ invertedSet x A} :=
        ⟨⟨∅, isCompact_empty, empty_subset _⟩⟩
      have hdir : IsDirectedOrder {L : Set E // IsCompact L ∧ L ⊆ invertedSet x A} :=
        ⟨fun L₁ L₂ ↦ ⟨⟨L₁.1 ∪ L₂.1, L₁.2.1.union L₂.2.1, union_subset L₁.2.2 L₂.2.2⟩,
          subset_union_left, subset_union_right⟩⟩
      refine (measure_univ_le_liminf_of_tendstoVaguely hvag).trans ?_
      refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
      obtain ⟨L, hL⟩ := hb.exists
      refine hL.trans ?_
      have hLx := hstep_L L x
      split_ifs at hLx with hxx
      · exact hLx
      · exact False.elim (hxx rfl)
    · rw [rieszPotential_kelvinTransform_of_ne_of_singleton_eq_zero hαn hxy hε_y]
      change ‖x - y‖ₑ ^ (α - (n : ℝ)) *
        rieszPotential n α (innerRieszBalayage n α (invertedSet y A) (Measure.dirac y))
          (sphereInversion y x) ≤ rieszPotential n α ν x
      rw [← iSup_rieszPotential_innerRieszBalayage_compact hα0 hα2 hαn (invertedSet y A)
          (isRieszAdmissible_dirac hα0 hαn y) (sphereInversion y x),
        ENNReal.mul_iSup]
      refine iSup_le fun L ↦ ?_
      have hLx := hstep_L L x
      split_ifs at hLx
      · contradiction
      · exact hLx

end Papers.arxiv_2202_12418
