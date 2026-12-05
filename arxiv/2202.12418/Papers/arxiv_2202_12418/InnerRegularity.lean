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

public import Papers.arxiv_2202_12418.InnerBalayage

import PaperLib.MeasureTheory.Measure.VagueCompactness
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Inner $\alpha$-Harmonic Measure, Regularity Equivalence, and Bounded Equilibrium Measures

This module builds on `Papers.arxiv_2202_12418.InnerBalayage` to formalize the core regularity
and bounded-set equilibrium theory from Sections 2–3 of Natalia Zorii's paper on $\alpha$-Riesz
potentials ($0 < \alpha \le 2$, $\alpha < n$) on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) in
Lean with standard axioms:
1. **Inner $\alpha$-harmonic measure and regular/irregular points**:
   definitions of $\varepsilon_y^A = (\varepsilon_y)^A$,
   $A^r = \{y : \varepsilon_y^A = \varepsilon_y\}$, and $A_I = \overline{A} \setminus A^r$,
   concentration of $\mu^A$ on $\overline{A}$, inclusion $A^r \subseteq \overline{A}$, potential
   regularity equivalence
   $y \in A^r \iff \forall \mu \in \mathfrak{M}^+,\ \kappa_\alpha \mu^A(y) = \kappa_\alpha \mu(y)$,
   set monotonicity, and finite energy of $\varepsilon_y^A$ when
   $\kappa_\alpha \varepsilon_y^A(y) < \infty$.
2. **Finite-energy equilibrium measure of bounded sets**: existence of $\gamma_B \in \mathcal{E}'_B$
   with $\kappa_\alpha \gamma_B \le 1$ everywhere, $\kappa_\alpha \gamma_B = 1$ n.e. on $B$, and
   $\gamma_B(\mathbb{R}^n) = \kappa_\alpha(\gamma_B, \gamma_B) = c_\alpha(B)$ for bounded $B$.

## Main declarations
* `Papers.arxiv_2202_12418.innerHarmonicMeasure`,
  `Papers.arxiv_2202_12418.IsInnerRieszRegular`,
  `Papers.arxiv_2202_12418.innerRieszRegularPoints`,
  `Papers.arxiv_2202_12418.innerRieszIrregularPoints`
* `Papers.arxiv_2202_12418.innerRieszRegularPoints_subset_closure`,
  `Papers.arxiv_2202_12418.mem_innerRieszRegularPoints_iff_forall_rieszPotential_eq`,
  `Papers.arxiv_2202_12418.isInnerRieszRegular_mono_set`,
  `Papers.arxiv_2202_12418.exists_equilibriumMeasure_of_isBounded`

## Source correspondence
* Section 3, `\label{subseq1}` (definitions of $\varepsilon_y^A$, $A^r$, $A_I$ and
  $A^r \subseteq \overline{A}$): `innerHarmonicMeasure`, `IsInnerRieszRegular`,
  `innerRieszRegularPoints`, `innerRieszIrregularPoints`, `innerRieszRegularPoints_subset_closure`.
* Section 3, Eq. `\label{reg-pot}`: `mem_innerRieszRegularPoints_iff_forall_rieszPotential_eq`.
* Section 2, Eqs. `\label{fcap1}`, `\label{fcap2}`: `exists_equilibriumMeasure_of_isBounded`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_12418

open Filter Function MeasureTheory Metric Set Topology CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported InnerProductSpace

/-! ### 1. Inner $\alpha$-harmonic measure and inner $\alpha$-regular/irregular points -/

/-- The inner $\alpha$-harmonic measure $\varepsilon_y^A := (\varepsilon_y)^A$ of a subset
$A \subseteq \mathbb{R}^n$ at $y \in \mathbb{R}^n$, defined as the inner $\alpha$-Riesz balayage of
the unit Dirac measure at $y$ onto $A$. -/
@[expose] def innerHarmonicMeasure (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin n)) :=
  innerRieszBalayage n α A (Measure.dirac y)

theorem innerHarmonicMeasure_def (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    innerHarmonicMeasure n α A y = innerRieszBalayage n α A (Measure.dirac y) := rfl

/-- A point $y \in \mathbb{R}^n$ is **inner $\alpha$-regular** for $A \subseteq \mathbb{R}^n$ if
$\varepsilon_y^A = \varepsilon_y$. -/
@[expose] def IsInnerRieszRegular (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  innerHarmonicMeasure n α A y = Measure.dirac y

theorem isInnerRieszRegular_def (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    IsInnerRieszRegular n α A y = (innerHarmonicMeasure n α A y = Measure.dirac y) := rfl

@[simp, grind =] theorem isInnerRieszRegular_iff {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} :
    IsInnerRieszRegular n α A y ↔ innerHarmonicMeasure n α A y = Measure.dirac y := Iff.rfl

/-- The set $A^r$ of all inner $\alpha$-regular points for $A \subseteq \mathbb{R}^n$. -/
@[expose] def innerRieszRegularPoints (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | IsInnerRieszRegular n α A y}

theorem innerRieszRegularPoints_def (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    innerRieszRegularPoints n α A = {y | IsInnerRieszRegular n α A y} := rfl

@[simp, grind =] theorem mem_innerRieszRegularPoints_iff {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ innerRieszRegularPoints n α A ↔ IsInnerRieszRegular n α A y := Iff.rfl

/-- The set $A_I := \overline{A} \setminus A^r$ of all inner $\alpha$-irregular points for
$A \subseteq \mathbb{R}^n$. -/
@[expose] def innerRieszIrregularPoints (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  closure A \ innerRieszRegularPoints n α A

theorem innerRieszIrregularPoints_def (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    innerRieszIrregularPoints n α A = closure A \ innerRieszRegularPoints n α A := rfl

@[simp, grind =] theorem mem_innerRieszIrregularPoints_iff {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ innerRieszIrregularPoints n α A ↔ y ∈ closure A ∧ ¬ IsInnerRieszRegular n α A y := Iff.rfl

theorem isRieszAdmissible_innerHarmonicMeasure {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    IsRieszAdmissible n α (innerHarmonicMeasure n α A y) :=
  isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn A (isRieszAdmissible_dirac hα0 hαn y)

theorem innerHarmonicMeasure_mem_balayageSuperharmonicClass {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    innerHarmonicMeasure n α A y ∈ BalayageSuperharmonicClass n α A (Measure.dirac y) :=
  innerRieszBalayage_mem_balayageSuperharmonicClass hα0 hα2 hαn A
    (isRieszAdmissible_dirac hα0 hαn y)

theorem rieszPotential_innerHarmonicMeasure_le {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) (y x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α (innerHarmonicMeasure n α A y) x ≤ rieszKernel n α x y :=
  (rieszPotential_innerRieszBalayage_le hα0 hα2 hαn A
    (isRieszAdmissible_dirac hα0 hαn y) x).trans_eq (rieszPotential_dirac n α y x)

theorem nearlyEverywhereOn_rieszPotential_innerHarmonicMeasure_eq {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    NearlyEverywhereOn n α A
      (fun x ↦ rieszPotential n α (innerHarmonicMeasure n α A y) x = rieszKernel n α x y) := by
  simpa only [innerHarmonicMeasure_def, rieszPotential_dirac] using
    nearlyEverywhereOn_rieszPotential_innerRieszBalayage_eq hα0 hα2 hαn A
      (isRieszAdmissible_dirac hα0 hαn y)

theorem measure_univ_innerHarmonicMeasure_le {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    innerHarmonicMeasure n α A y univ ≤ 1 := by
  have h := measure_univ_innerRieszBalayage_le hα0 hα2 hαn A (isRieszAdmissible_dirac hα0 hαn y)
  simpa only [innerHarmonicMeasure_def, measure_univ] using h

private theorem isConcentratedOn_innerRieszBalayage_of_isClosed {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsClosed F)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    IsConcentratedOn (innerRieszBalayage n α F μ) F := by
  obtain ⟨μs, hμs_fin, hμs_mono, _, _, hμs_lim, _⟩ :=
    exists_seq_isFiniteRieszEnergy_rieszPotential_tendsto hα0 hα2 hαn hμ
  have hvag := tendstoVaguely_innerRieszBalayage_of_monotone_seq hα0 hα2 hαn F hμ
    hμs_fin hμs_mono hμs_lim
  have := (isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn F hμ).isLocallyFiniteMeasure
  have : ∀ j, IsLocallyFiniteMeasure (innerRieszBalayage n α F (μs j)) := fun j ↦
    (isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn F
      (hμs_fin j).isRieszAdmissible).isLocallyFiniteMeasure
  refine isConcentratedOn_of_tendstoVaguely_of_isClosed hF hvag fun j ↦ ?_
  exact ((memStrongEnergyClosure_iff_of_isClosed hα0 hαn hF).mp
    (memStrongEnergyClosure_innerRieszBalayage_of_isFiniteRieszEnergy hα0 hα2 hαn F (hμs_fin j))).2

private theorem isConcentratedOn_innerRieszBalayage_closure {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    IsConcentratedOn (innerRieszBalayage n α A μ) (closure A) := by
  let ι := {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A}
  have : Nonempty ι := ⟨⟨∅, isCompact_empty, empty_subset A⟩⟩
  have : IsDirected ι (· ≤ ·) := ⟨fun K₁ K₂ ↦
    ⟨⟨K₁.1 ∪ K₂.1, K₁.2.1.union K₂.2.1, union_subset K₁.2.2 K₂.2.2⟩,
      subset_union_left, subset_union_right⟩⟩
  have hvag := tendstoVaguely_innerRieszBalayage_compact hα0 hα2 hαn A hμ
  have := (isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn A hμ).isLocallyFiniteMeasure
  have : ∀ K : ι, IsLocallyFiniteMeasure (innerRieszBalayage n α K.1 μ) := fun K ↦
    (isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn K.1 hμ).isLocallyFiniteMeasure
  refine isConcentratedOn_of_tendstoVaguely_of_isClosed isClosed_closure hvag fun K ↦ ?_
  have hK_conc := isConcentratedOn_innerRieszBalayage_of_isClosed hα0 hα2 hαn K.2.1.isClosed hμ
  rw [isConcentratedOn_iff] at hK_conc ⊢
  exact measure_mono_null (compl_subset_compl.mpr (K.2.2.trans subset_closure)) hK_conc

theorem isConcentratedOn_innerHarmonicMeasure_closure {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    IsConcentratedOn (innerHarmonicMeasure n α A y) (closure A) :=
  isConcentratedOn_innerRieszBalayage_closure hα0 hα2 hαn A (isRieszAdmissible_dirac hα0 hαn y)

/-- Every inner $\alpha$-regular point for $A$ belongs to the closure $\overline{A}$
(Section 3, line 446). -/
theorem innerRieszRegularPoints_subset_closure {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    innerRieszRegularPoints n α A ⊆ closure A := by
  intro y hy
  by_contra hnot
  have hconc := isConcentratedOn_innerHarmonicMeasure_closure hα0 hα2 hαn A y
  rw [mem_innerRieszRegularPoints_iff, isInnerRieszRegular_iff] at hy
  rw [isConcentratedOn_iff, hy, Measure.dirac_apply_of_mem (mem_compl hnot)] at hconc
  exact one_ne_zero hconc

/-- **Potential regularity equivalence** (Section 3, Eq. `\label{reg-pot}`): $y \in A^r$ if and
only if $\kappa_\alpha \mu^A(y) = \kappa_\alpha \mu(y)$ for every $\mu \in \mathfrak{M}^+$. -/
theorem mem_innerRieszRegularPoints_iff_forall_rieszPotential_eq {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ innerRieszRegularPoints n α A ↔
      ∀ μ : Measure (EuclideanSpace ℝ (Fin n)), IsRieszAdmissible n α μ →
        rieszPotential n α (innerRieszBalayage n α A μ) y = rieszPotential n α μ y := by
  have hrec : ∀ μ : Measure (EuclideanSpace ℝ (Fin n)), IsRieszAdmissible n α μ →
      rieszPotential n α (innerRieszBalayage n α A μ) y =
        rieszMutualEnergy n α (innerHarmonicMeasure n α A y) μ := fun μ hμ ↦ by
    have hμA := isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn A hμ
    have hyA := isRieszAdmissible_innerHarmonicMeasure hα0 hα2 hαn A y
    have := hμ.isLocallyFiniteMeasure; have := hμA.isLocallyFiniteMeasure
    have := hyA.isLocallyFiniteMeasure
    calc rieszPotential n α (innerRieszBalayage n α A μ) y
        = rieszMutualEnergy n α (Measure.dirac y) (innerRieszBalayage n α A μ) := by
          rw [rieszMutualEnergy_def, lintegral_dirac' _ (measurable_rieszPotential n α _)]
      _ = rieszMutualEnergy n α (innerRieszBalayage n α A μ) (Measure.dirac y) :=
          rieszMutualEnergy_comm (Measure.dirac y) _
      _ = rieszMutualEnergy n α μ (innerHarmonicMeasure n α A y) :=
          rieszMutualEnergy_innerRieszBalayage_comm hα0 hα2 hαn A hμ
            (isRieszAdmissible_dirac hα0 hαn y)
      _ = rieszMutualEnergy n α (innerHarmonicMeasure n α A y) μ :=
          rieszMutualEnergy_comm μ _
  refine ⟨fun hy μ hμ ↦ ?_, fun hall ↦ ?_⟩
  · have := hμ.isLocallyFiniteMeasure
    rw [mem_innerRieszRegularPoints_iff, isInnerRieszRegular_iff] at hy
    rw [hrec μ hμ, hy, rieszMutualEnergy_def,
      lintegral_dirac' _ (measurable_rieszPotential n α μ)]
  · rw [mem_innerRieszRegularPoints_iff, isInnerRieszRegular_iff]
    refine eq_of_rieszMutualEnergy_eq_forall_isFiniteRieszEnergy hα0 hα2 hαn
      (isRieszAdmissible_innerHarmonicMeasure hα0 hα2 hαn A y)
      (isRieszAdmissible_dirac hα0 hαn y) fun σ hσ ↦ ?_
    have := hσ.isLocallyFiniteMeasure
    rw [← hrec σ hσ.isRieszAdmissible, hall σ hσ.isRieszAdmissible,
      rieszMutualEnergy_def, lintegral_dirac' _ (measurable_rieszPotential n α σ)]

/-- Monotonicity of inner $\alpha$-regularity with respect to enlarging the target set
$A \subseteq B$. -/
theorem isInnerRieszRegular_mono_set {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hAB : A ⊆ B)
    {y : EuclideanSpace ℝ (Fin n)} (hy : IsInnerRieszRegular n α A y) :
    IsInnerRieszRegular n α B y := by
  rw [isInnerRieszRegular_iff] at hy ⊢
  refine eq_of_rieszPotential_eq hα0 hα2 hαn
    (isRieszAdmissible_innerHarmonicMeasure hα0 hα2 hαn B y)
    (isRieszAdmissible_dirac hα0 hαn y) fun x ↦ le_antisymm ?_ ?_
  · exact (rieszPotential_innerHarmonicMeasure_le hα0 hα2 hαn B y x).trans_eq
      (rieszPotential_dirac n α y x).symm
  · calc rieszPotential n α (Measure.dirac y) x
        = rieszPotential n α (innerHarmonicMeasure n α A y) x := by rw [hy]
      _ ≤ rieszPotential n α (innerHarmonicMeasure n α B y) x :=
          innerRieszBalayage_mono_set hα0 hα2 hαn hAB (isRieszAdmissible_dirac hα0 hαn y) x

private theorem rieszEnergy_innerHarmonicMeasure_le_rieszPotential_self {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    rieszEnergy n α (innerHarmonicMeasure n α A y) ≤
      rieszPotential n α (innerHarmonicMeasure n α A y) y := by
  let δ := Measure.dirac y
  have hδ : IsRieszAdmissible n α δ := isRieszAdmissible_dirac hα0 hαn y
  obtain ⟨μs, hμs_fin, hμs_mono, hμs_le, _, hμs_lim, _⟩ :=
    exists_seq_isFiniteRieszEnergy_rieszPotential_tendsto hα0 hα2 hαn hδ
  have hvag := tendstoVaguely_innerRieszBalayage_of_monotone_seq hα0 hα2 hαn A hδ
    hμs_fin hμs_mono hμs_lim
  have hε_adm := isRieszAdmissible_innerHarmonicMeasure hα0 hα2 hαn A y
  have := hε_adm.isLocallyFiniteMeasure
  have := (isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn A hδ).isLocallyFiniteMeasure
  have := fun j ↦ (isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn A
    (hμs_fin j).isRieszAdmissible).isLocallyFiniteMeasure
  refine (rieszEnergy_le_liminf_of_tendstoVaguely hvag).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun j ↦ ?_))
  have := (hμs_fin j).isLocallyFiniteMeasure
  calc rieszEnergy n α (innerRieszBalayage n α A (μs j))
      = rieszMutualEnergy n α (μs j) (innerRieszBalayage n α A (μs j)) :=
        rieszEnergy_innerRieszBalayage_eq hα0 hα2 hαn A (hμs_fin j)
    _ ≤ rieszMutualEnergy n α (μs j) (innerHarmonicMeasure n α A y) :=
        lintegral_mono (innerRieszBalayage_mono_measure hα0 hα2 hαn A
          (hμs_fin j).isRieszAdmissible hδ (hμs_le j))
    _ = rieszMutualEnergy n α (innerHarmonicMeasure n α A y) (μs j) :=
        rieszMutualEnergy_comm (μs j) _
    _ ≤ rieszMutualEnergy n α (innerHarmonicMeasure n α A y) δ := lintegral_mono (hμs_le j)
    _ = rieszPotential n α (innerHarmonicMeasure n α A y) y := by
        rw [rieszMutualEnergy_comm, rieszMutualEnergy_def,
          lintegral_dirac' _ (measurable_rieszPotential n α _)]

theorem isFiniteRieszEnergy_innerHarmonicMeasure_of_rieszPotential_lt_top {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n))
    (hlt : rieszPotential n α (innerHarmonicMeasure n α A y) y < ⊤) :
    IsFiniteRieszEnergy n α (innerHarmonicMeasure n α A y) :=
  ⟨(isRieszAdmissible_innerHarmonicMeasure hα0 hα2 hαn A y).isLocallyFiniteMeasure,
    (rieszEnergy_innerHarmonicMeasure_le_rieszPotential_self hα0 hα2 hαn A y).trans_lt hlt⟩

/-! ### 2. Finite-energy equilibrium measure of a bounded set -/

theorem ae_of_nearlyEverywhereOn_of_isConcentratedOn {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {P : EuclideanSpace ℝ (Fin n) → Prop}
    (hPm : MeasurableSet {x | ¬ P x}) (hP : NearlyEverywhereOn n α A P)
    {ρ : Measure (EuclideanSpace ℝ (Fin n))} (hρ : IsFiniteRieszEnergy n α ρ)
    (hρA : IsConcentratedOn ρ A) :
    ∀ᵐ x ∂ρ, P x := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := {x | ¬ P x}
  have hnull_diff : ρ (B \ A) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) (isConcentratedOn_iff.mp hρA)
  have hAB_eq : {x ∈ A | ¬ P x} = B \ (B \ A) := by ext x; simp [B, and_comm]
  have hnm : NullMeasurableSet {x ∈ A | ¬ P x} ρ := by
    rw [hAB_eq]
    exact hPm.nullMeasurableSet.diff (NullMeasurableSet.of_null hnull_diff)
  have hae₁ := ae_of_nearlyEverywhereOn hP hρ hnm
  have hae₂ : ∀ᵐ x ∂ρ, x ∈ A := ae_iff.mpr (isConcentratedOn_iff.mp hρA)
  filter_upwards [hae₁, hae₂] with x h1 h2
  exact h1 h2

private theorem tendsto_rieszMutualEnergy_left_of_tendstoStrongly {n : ℕ} {α : ℝ}
    (hαn : α < (n : ℝ))
    {μs : ℕ → Measure (EuclideanSpace ℝ (Fin n))} {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμs : ∀ k, IsFiniteRieszEnergy n α (μs k)) (hμ : IsFiniteRieszEnergy n α μ)
    (hν : IsFiniteRieszEnergy n α ν) (hstr : TendstoStrongly α atTop μs μ) :
    Tendsto (fun k ↦ rieszMutualEnergy n α (μs k) ν) atTop
      (𝓝 (rieszMutualEnergy n α μ ν)) := by
  have hreal : Tendsto (fun k ↦ (rieszMutualEnergy n α (μs k) ν).toReal) atTop
      (𝓝 (rieszMutualEnergy n α μ ν).toReal) := by
    have hnorm_ν : ‖rieszLpFeature hαn hν‖ = √(rieszEnergy n α ν).toReal := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        inner_rieszLpFeature hαn hν hν, rieszEnergy_def]
    rw [← sub_zero (rieszMutualEnergy n α μ ν).toReal]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (g := fun k ↦ √(rieszEnergyDistSq n α (μs k) μ) * √(rieszEnergy n α ν).toReal)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun k ↦ ?_) ?_)
    · rw [sub_zero, Real.norm_eq_abs, ← inner_rieszLpFeature hαn (hμs k) hν,
        ← inner_rieszLpFeature hαn hμ hν, ← inner_sub_left]
      calc |⟪rieszLpFeature hαn (hμs k) - rieszLpFeature hαn hμ, rieszLpFeature hαn hν⟫_ℝ|
          ≤ ‖rieszLpFeature hαn (hμs k) - rieszLpFeature hαn hμ‖ * ‖rieszLpFeature hαn hν‖ :=
            abs_real_inner_le_norm _ _
        _ = √(rieszEnergyDistSq n α (μs k) μ) * √(rieszEnergy n α ν).toReal := by
            rw [← Real.sqrt_sq (norm_nonneg _),
              ← rieszEnergyDistSq_eq_lp_norm_sub_sq hαn (hμs k) hμ, hnorm_ν]
    · have hsqrt : Tendsto (fun k ↦ √(rieszEnergyDistSq n α (μs k) μ)) atTop (𝓝 0) := by
        have h' := Real.continuous_sqrt.continuousAt.tendsto.comp hstr
        simpa only [Function.comp_def, Real.sqrt_zero] using h'
      simpa only [zero_mul] using hsqrt.mul_const (√(rieszEnergy n α ν).toReal)
  rw [← ENNReal.ofReal_toReal (rieszMutualEnergy_lt_top hμ hν).ne]
  exact ((ENNReal.continuous_ofReal.tendsto _).comp hreal).congr fun k ↦
    ENNReal.ofReal_toReal (rieszMutualEnergy_lt_top (hμs k) hν).ne

theorem exists_equilibriumMeasure_of_isBounded {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : Bornology.IsBounded B) :
    ∃ γ : Measure (EuclideanSpace ℝ (Fin n)),
      MemStrongEnergyClosure n α B γ ∧
      (∀ x, rieszPotential n α γ x ≤ 1) ∧
      NearlyEverywhereOn n α B (fun x ↦ rieszPotential n α γ x = 1) ∧
      γ univ = rieszEnergy n α γ ∧
      γ univ = innerRieszCapacity n α B := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨R₀, hR₀⟩ := hB.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 1; have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right R₀ 1)
  have hBR : B ⊆ closedBall (0 : E) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1))
  let lam : Measure E := volume.restrict (closedBall (0 : E) R)
  have hlam_fin : IsFiniteRieszEnergy n α lam :=
    isFiniteRieszEnergy_volume_restrict_closedBall hα0 hαn 0 R
  have hv_pos : 0 < volume (closedBall (0 : E) R) := measure_closedBall_pos volume 0 hR_pos
  have hv_top : volume (closedBall (0 : E) R) < ⊤ := measure_closedBall_lt_top
  let c : ℝ≥0∞ := ENNReal.ofReal ((2 * R) ^ ((n : ℝ) - α)) * (volume (closedBall (0 : E) R))⁻¹
  have hc_top : c ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hv_pos.ne')
  let σ : Measure E := c • lam
  have hσ_fin : IsFiniteRieszEnergy n α σ := hlam_fin.smul hc_top
  have hσ_ge_one : ∀ x ∈ B, 1 ≤ rieszPotential n α σ x := fun x hxB ↦ by
    have hxR : x ∈ closedBall (0 : E) R := hBR hxB
    have hlow : ∀ z ∈ closedBall (0 : E) R,
        ENNReal.ofReal ((2 * R) ^ (α - (n : ℝ))) ≤ rieszKernel n α x z := fun z hzR ↦ by
      rcases eq_or_ne x z with rfl | hxz
      · rw [rieszKernel_diag_eq_top hαn]; exact le_top
      · rw [rieszKernel_of_ne hxz]
        have hdist : ‖x - z‖ ≤ 2 * R := by
          rw [← dist_eq_norm]
          exact (dist_triangle x 0 z).trans
            (by linarith [mem_closedBall.mp hxR, mem_closedBall'.mp hzR])
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
          (norm_sub_pos_iff.mpr hxz) hdist (sub_nonpos.mpr hαn.le))
    have hpot_lam : ENNReal.ofReal ((2 * R) ^ (α - (n : ℝ))) * volume (closedBall (0 : E) R) ≤
        rieszPotential n α lam x := by
      rw [rieszPotential_def, ← setLIntegral_const]
      exact setLIntegral_mono' measurableSet_closedBall hlow
    have hcancel : ENNReal.ofReal ((2 * R) ^ ((n : ℝ) - α)) *
        ENNReal.ofReal ((2 * R) ^ (α - (n : ℝ))) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity),
        sub_add_sub_cancel, sub_self, Real.rpow_zero, ENNReal.ofReal_one]
    rw [rieszPotential_smul]
    calc (1 : ℝ≥0∞) = (ENNReal.ofReal ((2 * R) ^ ((n : ℝ) - α)) *
            ENNReal.ofReal ((2 * R) ^ (α - (n : ℝ)))) *
          ((volume (closedBall (0 : E) R))⁻¹ * volume (closedBall (0 : E) R)) := by
          rw [hcancel, ENNReal.inv_mul_cancel hv_pos.ne' hv_top.ne, mul_one]
      _ = c * (ENNReal.ofReal ((2 * R) ^ (α - (n : ℝ))) * volume (closedBall (0 : E) R)) := by
          dsimp only [c]; ring
      _ ≤ c * rieszPotential n α lam x := mul_le_mul_right hpot_lam c
  let σB : Measure E := innerRieszBalayage n α B σ
  have hσB_mem : MemStrongEnergyClosure n α B σB :=
    memStrongEnergyClosure_innerRieszBalayage_of_isFiniteRieszEnergy hα0 hα2 hαn B hσ_fin
  have hσB_ne : NearlyEverywhereOn n α B (fun x ↦ 1 ≤ rieszPotential n α σB x) := by
    have heq := nearlyEverywhereOn_rieszPotential_innerRieszBalayage_eq hα0 hα2 hαn B
      hσ_fin.isRieszAdmissible
    refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq heq)
    intro x hx
    exact ⟨hx.1, fun hpot ↦ hx.2 ((hσ_ge_one x hx.1).trans_eq hpot.symm)⟩
  obtain ⟨τ, ⟨hτ_adm, hτ_eq⟩, _⟩ := exists_rieszPotential_eq_min_add_const hα0 hα2 hαn
    hσB_mem.1.isRieszAdmissible (isRieszAdmissible_zero n α) 1
  simp only [rieszPotential_zero, zero_add] at hτ_eq
  have hτ_fin : IsFiniteRieszEnergy n α τ :=
    isFiniteRieszEnergy_of_rieszPotential_le hτ_adm hσB_mem.1 fun x ↦
      (hτ_eq x).trans_le (min_le_left _ _)
  let γ : Measure E := innerRieszBalayage n α B τ
  have hγ_mem : MemStrongEnergyClosure n α B γ :=
    memStrongEnergyClosure_innerRieszBalayage_of_isFiniteRieszEnergy hα0 hα2 hαn B hτ_fin
  have hγ_le1 : ∀ x, rieszPotential n α γ x ≤ 1 := fun x ↦
    (rieszPotential_innerRieszBalayage_le hα0 hα2 hαn B hτ_adm x).trans
      ((hτ_eq x).trans_le (min_le_right _ _))
  have hγ_ne1 : NearlyEverywhereOn n α B (fun x ↦ rieszPotential n α γ x = 1) := by
    have h1 := nearlyEverywhereOn_rieszPotential_innerRieszBalayage_eq hα0 hα2 hαn B hτ_adm
    have hPm : MeasurableSet {x | ¬ (rieszPotential n α γ x = rieszPotential n α τ x)} := by
      have heq : {x | ¬ (rieszPotential n α γ x = rieszPotential n α τ x)} =
          {x | rieszPotential n α γ x ≠ rieszPotential n α τ x} := rfl
      rw [heq]
      exact (measurableSet_eq_fun (measurable_rieszPotential n α γ)
        (measurable_rieszPotential n α τ)).compl
    have hand := h1.and_borel_left hα0 hαn hPm hσB_ne
    refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hand)
    intro x hx
    refine ⟨hx.1, fun hboth ↦ hx.2 ?_⟩
    dsimp only at hboth ⊢
    rw [hboth.1, hτ_eq x, min_eq_right hboth.2]
  have := hγ_mem.1.isLocallyFiniteMeasure
  have hγ_univ_eq_E : γ univ = rieszEnergy n α γ := by
    refine le_antisymm ?_ ?_
    · obtain ⟨hγ_fin, ρs, hρs, hρ_str⟩ := hγ_mem
      have : ∀ k, IsLocallyFiniteMeasure (ρs k) := fun k ↦ (hρs k).1.isLocallyFiniteMeasure
      have hvag := tendstoVaguely_of_tendstoStrongly hα0 hαn (fun k ↦ (hρs k).1) hγ_fin hρ_str
      have hPm : MeasurableSet {x | ¬ (rieszPotential n α γ x = 1)} := by
        have heq : {x | ¬ (rieszPotential n α γ x = 1)} =
            {x | rieszPotential n α γ x ≠ 1} := rfl
        rw [heq]
        exact (measurableSet_eq_fun (measurable_rieszPotential n α γ) measurable_const).compl
      have hmut_k : ∀ k : ℕ, ρs k univ = rieszMutualEnergy n α (ρs k) γ := fun k ↦ by
        have hae := ae_of_nearlyEverywhereOn_of_isConcentratedOn hPm hγ_ne1 (hρs k).1 (hρs k).2
        rw [rieszMutualEnergy_def, ← lintegral_one]
        exact lintegral_congr_ae (hae.mono fun _ h ↦ h.symm)
      have hlim_mut : Tendsto (fun k ↦ rieszMutualEnergy n α (ρs k) γ) atTop
          (𝓝 (rieszEnergy n α γ)) := by
        have h1 := tendsto_rieszMutualEnergy_left_of_tendstoStrongly hαn
          (fun k ↦ (hρs k).1) hγ_fin hγ_fin hρ_str
        rwa [← rieszEnergy_def] at h1
      have hlim_univ : Tendsto (fun k ↦ ρs k univ) atTop (𝓝 (rieszEnergy n α γ)) :=
        hlim_mut.congr fun k ↦ (hmut_k k).symm
      exact (measure_univ_le_liminf_of_tendstoVaguely hvag).trans_eq hlim_univ.liminf_eq
    · rw [rieszEnergy_def, ← lintegral_one]
      exact lintegral_mono hγ_le1
  have hγ_top : γ univ ≠ ⊤ := (hγ_univ_eq_E.trans_lt hγ_mem.1.rieszEnergy_lt_top).ne
  have hγ_univ_eq_cap : γ univ = innerRieszCapacity n α B := by
    refine le_antisymm ?_ ?_
    · by_cases hγ0 : γ univ = 0
      · simp [hγ0]
      · have hγ_pos : 0 < γ univ := pos_iff_ne_zero.mpr hγ0
        obtain ⟨hγ_fin, ρs, hρs, hρ_str⟩ := hγ_mem
        have : ∀ k, IsLocallyFiniteMeasure (ρs k) := fun k ↦ (hρs k).1.isLocallyFiniteMeasure
        have hvag := tendstoVaguely_of_tendstoStrongly hα0 hαn (fun k ↦ (hρs k).1) hγ_fin hρ_str
        have hev_pos : ∀ᶠ k in atTop, 0 < ρs k univ := by
          by_contra hnot
          rw [Filter.not_eventually] at hnot
          have h0_inf : ∃ᶠ k in atTop, ρs k univ ≤ 0 :=
            hnot.mono fun _ hk ↦ not_lt.mp hk
          have hlim0 : liminf (fun k ↦ ρs k univ) atTop = 0 :=
            nonpos_iff_eq_zero.mp (liminf_le_of_frequently_le' h0_inf)
          exact hγ_pos.ne' (nonpos_iff_eq_zero.mp
            ((measure_univ_le_liminf_of_tendstoVaguely hvag).trans_eq hlim0))
        have hE_lim : Tendsto (fun k ↦ rieszEnergy n α (ρs k)) atTop (𝓝 (rieszEnergy n α γ)) := by
          have hlp : Tendsto (fun k ↦ ‖rieszLpFeature hαn (hρs k).1‖ ^ 2) atTop
              (𝓝 (‖rieszLpFeature hαn hγ_fin‖ ^ 2)) := by
            have hlp' : Tendsto (fun k ↦ rieszLpFeature hαn (hρs k).1) atTop
                (𝓝 (rieszLpFeature hαn hγ_fin)) := by
              rw [Metric.tendsto_atTop]; intro δ hδ
              obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendstoStrongly_iff.mp hρ_str)
                (δ ^ 2) (sq_pos_of_pos hδ)
              refine ⟨M, fun k hk ↦ ?_⟩
              rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
                ← rieszEnergyDistSq_eq_lp_norm_sub_sq hαn (hρs k).1 hγ_fin]
              have h0 := hM k hk
              rw [Real.dist_0_eq_abs,
                abs_of_nonneg (rieszEnergyDistSq_nonneg hαn (hρs k).1 hγ_fin)] at h0
              exact (Real.sqrt_lt_sqrt (rieszEnergyDistSq_nonneg hαn (hρs k).1 hγ_fin) h0).trans_eq
                (Real.sqrt_sq hδ.le)
            exact (hlp'.norm).pow 2
          have hreal : Tendsto (fun k ↦ (rieszEnergy n α (ρs k)).toReal) atTop
              (𝓝 (rieszEnergy n α γ).toReal) := by
            simpa only [← real_inner_self_eq_norm_sq, inner_rieszLpFeature hαn,
              rieszEnergy_def] using hlp
          rw [← ENNReal.ofReal_toReal hγ_fin.rieszEnergy_lt_top.ne]
          exact ((ENNReal.continuous_ofReal.tendsto _).comp hreal).congr fun k ↦
            ENNReal.ofReal_toReal (hρs k).1.rieszEnergy_lt_top.ne
        have hsq_le : ∀ᶠ k in atTop,
            (ρs k univ) ^ 2 ≤ innerRieszCapacity n α B * rieszEnergy n α (ρs k) := by
          filter_upwards [hev_pos] with k hk_pos
          have hk_top : ρs k univ ≠ ⊤ := by
            have hball_eq : ρs k univ = ρs k (closedBall (0 : E) R) := by
              have h0 : ρs k (closedBall (0 : E) R)ᶜ = 0 :=
                measure_mono_null (compl_subset_compl.mpr hBR) (hρs k).2
              have hsum := measure_add_measure_compl (μ := ρs k)
                (measurableSet_closedBall (x := (0 : E)) (ε := R))
              rw [← hsum, h0, add_zero]
            rw [hball_eq]; exact measure_closedBall_lt_top.ne
          let μk : Measure E := (ρs k univ)⁻¹ • ρs k
          have hμk_fin : IsFiniteRieszEnergy n α μk :=
            (hρs k).1.smul (ENNReal.inv_ne_top.mpr hk_pos.ne')
          have hμk_conc : IsConcentratedOn μk B := by
            rw [isConcentratedOn_iff, _root_.smul_apply, (hρs k).2, smul_eq_mul, mul_zero]
          have hμk_1 : μk univ = 1 := by
            rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hk_pos.ne' hk_top]
          have hcap_le : (rieszEnergy n α μk)⁻¹ ≤ innerRieszCapacity n α B :=
            le_iSup_of_le μk (le_iSup_of_le hμk_fin
              (le_iSup_of_le hμk_conc (le_iSup_of_le hμk_1 le_rfl)))
          have hEk : rieszEnergy n α μk = (ρs k univ)⁻¹ ^ 2 * rieszEnergy n α (ρs k) := by
            rw [rieszEnergy_def, rieszMutualEnergy_smul_left, rieszMutualEnergy_smul_right,
              ← rieszEnergy_def, sq, mul_assoc]
          have hEk_top : rieszEnergy n α (ρs k) ≠ ⊤ := (hρs k).1.rieszEnergy_lt_top.ne
          by_cases hEk0 : rieszEnergy n α (ρs k) = 0
          · exfalso
            have h0 : rieszEnergyDistSq n α (ρs k) 0 = 0 := by simp [rieszEnergyDistSq_def, hEk0]
            have hρ0 := (rieszEnergyDistSq_eq_zero_iff hα0 hαn (hρs k).1
              (isFiniteRieszEnergy_zero n α)).mp h0
            rw [hρ0] at hk_pos; simp at hk_pos
          have hinv_ne0 : (ρs k univ)⁻¹ ^ 2 ≠ 0 :=
            pow_ne_zero 2 (ENNReal.inv_ne_zero.mpr hk_top)
          have hinv_net : (ρs k univ)⁻¹ ^ 2 ≠ ⊤ :=
            ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hk_pos.ne')
          rw [hEk, ENNReal.mul_inv (Or.inl hinv_ne0) (Or.inl hinv_net), ENNReal.inv_pow,
            inv_inv, mul_comm] at hcap_le
          calc (ρs k univ) ^ 2
              = (ρs k univ) ^ 2 * (rieszEnergy n α (ρs k))⁻¹ * rieszEnergy n α (ρs k) := by
                rw [mul_assoc, ENNReal.inv_mul_cancel hEk0 hEk_top, mul_one]
            _ = rieszEnergy n α (ρs k) * ((rieszEnergy n α (ρs k))⁻¹ * (ρs k univ) ^ 2) := by ring
            _ ≤ rieszEnergy n α (ρs k) * innerRieszCapacity n α B := mul_le_mul_right hcap_le _
            _ = innerRieszCapacity n α B * rieszEnergy n α (ρs k) := mul_comm _ _
        have hlim_rhs : Tendsto (fun k ↦ innerRieszCapacity n α B * rieszEnergy n α (ρs k))
            atTop (𝓝 (innerRieszCapacity n α B * rieszEnergy n α γ)) :=
          ENNReal.Tendsto.const_mul hE_lim
            (Or.inr (innerRieszCapacity_lt_top_of_isBounded hαn hB).ne)
        have hliminf_sq : (γ univ) ^ 2 ≤ innerRieszCapacity n α B * rieszEnergy n α γ := by
          have h1 : (γ univ) ^ 2 ≤ (liminf (fun k ↦ ρs k univ) atTop) ^ 2 :=
            pow_le_pow_left' (measure_univ_le_liminf_of_tendstoVaguely hvag) 2
          have h2 : (liminf (fun k ↦ ρs k univ) atTop) ^ 2 ≤
              liminf (fun k ↦ (ρs k univ) ^ 2) atTop := by
            let L := liminf (fun k ↦ ρs k univ) atTop
            have hL_pos : 0 < L := hγ_pos.trans_le (measure_univ_le_liminf_of_tendstoVaguely hvag)
            have : (𝓝[<] L).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hL_pos⟩
            refine le_of_forall_lt fun r hr ↦ ?_
            have hcont : ContinuousAt (fun x : ℝ≥0∞ ↦ x ^ 2) L :=
              (ENNReal.continuous_pow 2).continuousAt
            have hmem : ∀ᶠ x in 𝓝[<] L, r < x ^ 2 :=
              (hcont.tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds hr)
            obtain ⟨a, ha_sq, ha_lt⟩ := (hmem.and self_mem_nhdsWithin).exists
            have hev_a : ∀ᶠ k in atTop, a < ρs k univ := eventually_lt_of_lt_liminf ha_lt
            exact ha_sq.trans_le (le_liminf_of_le (by isBoundedDefault)
              (hev_a.mono fun k hk ↦ (pow_le_pow_left' hk.le 2)))
          exact h1.trans (h2.trans ((liminf_le_liminf hsq_le).trans_eq hlim_rhs.liminf_eq))
        rw [← hγ_univ_eq_E, sq, mul_comm (innerRieszCapacity n α B)] at hliminf_sq
        exact (ENNReal.mul_le_mul_iff_right hγ_pos.ne' hγ_top).mp hliminf_sq
    · refine iSup_le fun μ ↦ iSup_le fun hμ ↦ iSup_le fun hμB ↦ iSup_le fun hμ1 ↦ ?_
      have := hμ.isLocallyFiniteMeasure
      have hPm : MeasurableSet {x | ¬ (rieszPotential n α γ x = 1)} := by
        have heq : {x | ¬ (rieszPotential n α γ x = 1)} =
            {x | rieszPotential n α γ x ≠ 1} := rfl
        rw [heq]
        exact (measurableSet_eq_fun (measurable_rieszPotential n α γ) measurable_const).compl
      have hae := ae_of_nearlyEverywhereOn_of_isConcentratedOn hPm hγ_ne1 hμ hμB
      have hmut1 : rieszMutualEnergy n α μ γ = 1 := by
        rw [rieszMutualEnergy_def, ← hμ1, ← lintegral_one]
        exact lintegral_congr_ae hae
      have hcs := rieszMutualEnergy_sq_le hαn hμ hγ_mem.1
      rw [hmut1, one_pow, ← hγ_univ_eq_E] at hcs
      by_cases hγ0 : γ univ = 0
      · rw [hγ0, mul_zero] at hcs; exact absurd hcs (not_le.mpr zero_lt_one)
      · have hE0 : rieszEnergy n α μ ≠ 0 := fun h0 ↦ by
          rw [h0, zero_mul] at hcs; exact absurd hcs (not_le.mpr zero_lt_one)
        rw [ENNReal.inv_le_iff_le_mul (fun _ ↦ hE0) (fun _ ↦ hγ0)]
        simpa only [mul_comm] using hcs
  exact ⟨γ, hγ_mem, hγ_le1, hγ_ne1, hγ_univ_eq_E, hγ_univ_eq_cap⟩


end Papers.arxiv_2202_12418
