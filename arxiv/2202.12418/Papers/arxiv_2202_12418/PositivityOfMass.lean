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

public import Papers.arxiv_2202_12418.ThinnessAtInfinity

/-!
# Strengthened Deny Principle of Positivity of Mass for Riesz Potentials

This module formalizes the main theorems, remarks, and corollaries of Section 1,
Remark 3.7, and the proofs in Section 5 of Natalia
Zorii's paper on $\alpha$-Riesz potentials ($0 < \alpha \le 2$, $\alpha < n$) on $\mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`) in Lean with standard axioms:
1. **Deny's classical principle of positivity of mass (Theorem 1.1 `\label{th-fz}` and its
   nearly-everywhere extension, `zorii.tex:205-214`)**:
   `measure_univ_le_of_rieszPotential_le_nearlyEverywhereOn` and
   `measure_univ_le_of_rieszPotential_le_of_isRieszAdmissible`.
2. **Strengthened Deny principle on sets not inner $\alpha$-thin at infinity (Theorem 1.2
   `\label{th1}`, Section 5.1)**:
   `measure_univ_le_of_not_isInnerRieszThinAtInfinity`.
3. **Non-uniqueness of minimum-mass measures in $\Gamma_{A, \mu}$ (Remark 3.7 `\label{t-m-nonun}`,
   Eqs. `\label{eq-t-m1}`)**:
   `innerRieszBalayage_ne_and_measure_univ_eq_of_isClosed_of_not_isInnerRieszThinAtInfinity` and
   `mem_balayageSuperharmonicClass_and_measure_univ_eq_convex_comb`.
4. **Sharpness of Theorem 1.2 on sets inner $\alpha$-thin at infinity (Theorem 1.4
   `\label{th-sharp}`, Section 5.2)**:
   `exists_rieszPotential_eq_nearlyEverywhereOn_and_measure_univ_gt_of_isInnerRieszThinAtInfinity`.
5. **Principle of positivity of mass for $c_\alpha$-absolutely continuous measures concentrated on
   arbitrary $A \subseteq \mathbb{R}^n$ (Theorem 1.5 `\label{th-any}`, Section 5.3) and when
   $A \cap A_I = \varnothing$ (Remark 1.6 `\label{rem-any}`)**:
   `measure_univ_le_of_isInnerRieszCapacityAbsCont_of_isConcentratedOn` and
   `measure_univ_le_of_disjoint_innerRieszIrregularPoints_of_isConcentratedOn`.
6. **Thinness at infinity of the non-positivity and zero sets of signed Riesz potentials
   (Corollaries 1.7 and 1.8, `zorii.tex:261-267`)**:
   `IsSignedRieszAdmissible`, `isInnerRieszThinAtInfinity_rieszPotential_not_pos`, and
   `isInnerRieszThinAtInfinity_rieszPotential_eq`.

## Main declarations
* `measure_univ_le_of_rieszPotential_le_nearlyEverywhereOn`,
  `measure_univ_le_of_rieszPotential_le_of_isRieszAdmissible`
* `measure_univ_le_of_not_isInnerRieszThinAtInfinity`
* `exists_rieszPotential_eq_nearlyEverywhereOn_and_measure_univ_gt_of_isInnerRieszThinAtInfinity`
* `measure_univ_le_of_isInnerRieszCapacityAbsCont_of_isConcentratedOn`,
  `measure_univ_le_of_disjoint_innerRieszIrregularPoints_of_isConcentratedOn`
* `IsSignedRieszAdmissible`,
  `isInnerRieszThinAtInfinity_rieszPotential_not_pos`,
  `isInnerRieszThinAtInfinity_rieszPotential_eq`

## Source correspondence
* Section 1, Theorem 1.1 (`\label{th-fz}`, Eq. `\label{FZ1}`) and line 213:
  `measure_univ_le_of_rieszPotential_le_nearlyEverywhereOn`,
  `measure_univ_le_of_rieszPotential_le_of_isRieszAdmissible`.
* Section 1, Theorem 1.2 and Section 5.1:
  `measure_univ_le_of_not_isInnerRieszThinAtInfinity`.
* Section 3, Remark 3.7 (`\label{t-m-nonun}`, Eqs. `\label{eq-t-m1}`):
  `innerRieszBalayage_ne_and_measure_univ_eq_of_isClosed_of_not_isInnerRieszThinAtInfinity`,
  `mem_balayageSuperharmonicClass_and_measure_univ_eq_convex_comb`.
* Section 1, Theorem 1.4 and Section 5.2:
  `exists_rieszPotential_eq_nearlyEverywhereOn_and_measure_univ_gt_of_isInnerRieszThinAtInfinity`.
* Section 1, Theorem 1.5, Remark 1.6, and Section 5.3:
  `measure_univ_le_of_isInnerRieszCapacityAbsCont_of_isConcentratedOn`,
  `measure_univ_le_of_disjoint_innerRieszIrregularPoints_of_isConcentratedOn`.
* Section 1, Corollaries 1.7 and 1.8 (`zorii.tex:261-267`):
  `IsSignedRieszAdmissible`, `isInnerRieszThinAtInfinity_rieszPotential_not_pos`,
  `isInnerRieszThinAtInfinity_rieszPotential_eq`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_12418

open Filter Function MeasureTheory Metric Set Topology CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported InnerProductSpace

/-! ### 1. Interior regularity and auxiliary $c_\alpha$-a.e. lemma -/

private lemma IsInnerRieszEquilibriumMeasure.isRieszAdmissible {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {γ : Measure (EuclideanSpace ℝ (Fin n))}
    (hγ : IsInnerRieszEquilibriumMeasure n α A γ) : IsRieszAdmissible n α γ :=
  (mem_equilibriumSuperharmonicClass_iff.mp (isInnerRieszEquilibriumMeasure_iff.mp hγ).1).1

/-- Every Euclidean interior point $y \in \mathrm{interior}(A)$ is inner $\alpha$-regular
for $A \subseteq \mathbb{R}^n$. -/
theorem isInnerRieszRegular_of_mem_interior {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior A) :
    IsInnerRieszRegular n α A y := by
  by_contra hnot
  have hfr := innerRieszIrregularPoints_subset_frontier hα0 hα2 hαn A
    ⟨interior_subset_closure hy, hnot⟩
  rw [frontier_eq_closure_inter_closure] at hfr
  rw [interior_eq_compl_closure_compl] at hy
  exact hy hfr.2

private lemma ae_of_nearlyEverywhereOn_of_isInnerRieszCapacityAbsCont_of_isConcentratedOn
    {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {P : EuclideanSpace ℝ (Fin n) → Prop}
    (hPm : MeasurableSet {x | ¬ P x}) (hP : NearlyEverywhereOn n α A P)
    {ρ : Measure (EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure ρ]
    (hρ_abs : IsInnerRieszCapacityAbsCont n α ρ) (hρA : IsConcentratedOn ρ A) :
    ∀ᵐ x ∂ρ, P x := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := {x | ¬ P x}
  have hnull_diff : ρ (B \ A) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) (isConcentratedOn_iff.mp hρA)
  have hAB_eq : {x ∈ A | ¬ P x} = B \ (B \ A) := by ext x; simp [B, and_comm]
  have hnm : NullMeasurableSet {x ∈ A | ¬ P x} ρ := by
    rw [hAB_eq]
    exact hPm.nullMeasurableSet.diff (NullMeasurableSet.of_null hnull_diff)
  have hnull_in : ρ {x ∈ A | ¬ P x} = 0 :=
    hρ_abs.measure_eq_zero_of_innerRieszCapacity_eq_zero (nearlyEverywhereOn_iff.mp hP) hnm
  rw [ae_iff]
  have hsub : B ⊆ {x ∈ A | ¬ P x} ∪ (B \ A) := fun x hx ↦
    by_cases (fun hxA : x ∈ A ↦ Or.inl ⟨hxA, hx⟩) (fun hxA ↦ Or.inr ⟨hx, hxA⟩)
  exact measure_mono_null hsub (measure_union_null hnull_in hnull_diff)

/-! ### 2. Deny's principle (Theorem 1.1 `\label{th-fz}`) and Theorem 1.2 -/

/-- **Strengthened Deny principle of positivity of mass** (Section 1, Theorem 1.2 `\label{th1}`;
proof in Section 5.1): given $\mu, \nu \in \mathfrak{M}^+$ and $A \subseteq \mathbb{R}^n$ that
is **not** inner $\alpha$-thin at infinity, if $\kappa_\alpha \mu \le \kappa_\alpha \nu$ nearly
everywhere on $A$, then $\mu(\mathbb{R}^n) \le \nu(\mathbb{R}^n)$. -/
theorem measure_univ_le_of_not_isInnerRieszThinAtInfinity {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : ¬ IsInnerRieszThinAtInfinity n α A)
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsRieszAdmissible n α μ) (hν : IsRieszAdmissible n α ν)
    (hle : NearlyEverywhereOn n α A (fun x ↦ rieszPotential n α μ x ≤ rieszPotential n α ν x)) :
    μ univ ≤ ν univ := by
  have := hμ.isLocallyFiniteMeasure
  have := hν.isLocallyFiniteMeasure
  have hμA_adm : IsRieszAdmissible n α (innerRieszBalayage n α A μ) :=
    isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn A hμ
  have := hμA_adm.isLocallyFiniteMeasure
  have hno_drop : ¬ (innerRieszBalayage n α A μ univ < μ univ) := by
    intro hlt
    exact hA (isInnerRieszThinAtInfinity_iff.mpr fun y ↦
      (isInnerRieszCapacityAbsCont_innerHarmonicMeasure_iff hα0 hα2 hαn _ y).mp
        ((((thinAtInfinity_tfae hα0 hα2 hαn A).out 3 5 rfl rfl).mp ⟨μ, hμ, hlt⟩) y))
  have hμA_univ : innerRieszBalayage n α A μ univ = μ univ :=
    le_antisymm (measure_univ_innerRieszBalayage_le hα0 hα2 hαn A hμ) (not_lt.mp hno_drop)
  have hν_bal : ν ∈ BalayageSuperharmonicClass n α A μ :=
    mem_balayageSuperharmonicClass_iff.mpr ⟨hν, hle⟩
  have hpot_le : ∀ x, rieszPotential n α (innerRieszBalayage n α A μ) x ≤ rieszPotential n α ν x :=
    rieszPotential_innerRieszBalayage_le_of_mem hα0 hα2 hαn A hμ hν_bal
  rw [← hμA_univ]
  exact measure_univ_le_of_rieszPotential_le hα0 hαn hpot_le

/-- **Deny's principle of positivity of mass (nearly-everywhere version)** (Section 1, line 213):
for any $\mu, \nu \in \mathfrak{M}^+$, if $\kappa_\alpha \mu \le \kappa_\alpha \nu$ nearly
everywhere on $\mathbb{R}^n$, then $\mu(\mathbb{R}^n) \le \nu(\mathbb{R}^n)$. -/
theorem measure_univ_le_of_rieszPotential_le_nearlyEverywhereOn {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsRieszAdmissible n α μ) (hν : IsRieszAdmissible n α ν)
    (hle : NearlyEverywhereOn n α univ
      (fun x ↦ rieszPotential n α μ x ≤ rieszPotential n α ν x)) :
    μ univ ≤ ν univ :=
  measure_univ_le_of_not_isInnerRieszThinAtInfinity hα0 hα2 hαn
    (not_isInnerRieszThinAtInfinity_of_isBounded_compl hα0 hα2 hαn (by simp)) hμ hν hle

/-- **Deny's classical principle of positivity of mass** (Section 1, Theorem 1.1 `\label{th-fz}`,
Eq. `\label{FZ1}`): for any $\mu, \nu \in \mathfrak{M}^+$ such that
$\kappa_\alpha \mu \le \kappa_\alpha \nu$ everywhere on $\mathbb{R}^n$, we have
$\mu(\mathbb{R}^n) \le \nu(\mathbb{R}^n)$. -/
theorem measure_univ_le_of_rieszPotential_le_of_isRieszAdmissible {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsRieszAdmissible n α μ) (hν : IsRieszAdmissible n α ν)
    (hle : ∀ x, rieszPotential n α μ x ≤ rieszPotential n α ν x) :
    μ univ ≤ ν univ := by
  have := hμ.isLocallyFiniteMeasure
  have := hν.isLocallyFiniteMeasure
  exact measure_univ_le_of_rieszPotential_le hα0 hαn hle

/-! ### 3. Remark 3.7 and Theorem 1.4 -/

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

/-- **Remark 3.7 (`\label{t-m-nonun}`, Eqs. `\label{eq-t-m1}`)**: If $A \subseteq \mathbb{R}^n$
is closed, not inner $\alpha$-thin at infinity, and $\mu \in \mathfrak{M}^+_{A^c}$ is nonzero,
then $\mu^A \ne \mu$ while $\mu^A(\mathbb{R}^n) = \mu(\mathbb{R}^n)$. -/
theorem innerRieszBalayage_ne_and_measure_univ_eq_of_isClosed_of_not_isInnerRieszThinAtInfinity
    {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAc : IsClosed A)
    (hA : ¬ IsInnerRieszThinAtInfinity n α A)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ)
    (hμAc : IsConcentratedOn μ Aᶜ) (hμ_ne0 : μ ≠ 0) :
    innerRieszBalayage n α A μ ≠ μ ∧ innerRieszBalayage n α A μ univ = μ univ := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hconcA : IsConcentratedOn (innerRieszBalayage n α A μ) A :=
      isConcentratedOn_innerRieszBalayage_of_isClosed hα0 hα2 hαn hAc hμ
    rw [heq, isConcentratedOn_iff] at hconcA
    rw [isConcentratedOn_iff, compl_compl] at hμAc
    have huniv0 : μ univ = 0 := by
      have hsum := measure_add_measure_compl (μ := μ) hAc.measurableSet
      rw [hμAc, hconcA, zero_add] at hsum
      exact hsum.symm
    exact hμ_ne0 (Measure.measure_univ_eq_zero.mp huniv0)
  · have hno_drop : ¬ (innerRieszBalayage n α A μ univ < μ univ) := by
      intro hlt
      exact hA (isInnerRieszThinAtInfinity_iff.mpr fun y ↦
        (isInnerRieszCapacityAbsCont_innerHarmonicMeasure_iff hα0 hα2 hαn _ y).mp
          ((((thinAtInfinity_tfae hα0 hα2 hαn A).out 3 5 rfl rfl).mp ⟨μ, hμ, hlt⟩) y))
    exact le_antisymm (measure_univ_innerRieszBalayage_le hα0 hα2 hαn A hμ) (not_lt.mp hno_drop)

/-- **Remark 3.7**: Every convex combination $a \mu + b \mu^A$
($a, b \in [0, 1]$, $a + b = 1$) belongs to $\Gamma_{A, \mu}$ and achieves the minimum total mass
$\mu^A(\mathbb{R}^n)$ whenever $\mu^A(\mathbb{R}^n) = \mu(\mathbb{R}^n)$. -/
theorem mem_balayageSuperharmonicClass_and_measure_univ_eq_convex_comb {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ)
    (hmass : innerRieszBalayage n α A μ univ = μ univ)
    {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hab : a + b = 1) :
    (a • μ + b • innerRieszBalayage n α A μ) ∈ BalayageSuperharmonicClass n α A μ ∧
      (a • μ + b • innerRieszBalayage n α A μ) univ = innerRieszBalayage n α A μ univ := by
  have hμA_adm : IsRieszAdmissible n α (innerRieszBalayage n α A μ) :=
    isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn A hμ
  refine ⟨mem_balayageSuperharmonicClass_iff.mpr
    ⟨(hμ.smul ha).add hα0 hαn (hμA_adm.smul hb), ?_⟩, ?_⟩
  · have hne_eq := nearlyEverywhereOn_rieszPotential_innerRieszBalayage_eq hα0 hα2 hαn A hμ
    rw [nearlyEverywhereOn_iff] at hne_eq ⊢
    refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hne_eq)
    intro x ⟨hxA, hnot⟩
    refine ⟨hxA, fun heq ↦ hnot ?_⟩
    rw [rieszPotential_add, rieszPotential_smul, rieszPotential_smul, ← heq, ← add_mul, hab,
      one_mul]
  · simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hmass, ← add_mul, hab, one_mul]

/-- **Sharpness of Theorem 1.2** (Section 1, Theorem 1.4 `\label{th-sharp}`; proof in
Section 5.2): if $A \subseteq \mathbb{R}^n$ is inner $\alpha$-thin at infinity, there exist
$\mu_0, \nu_0 \in \mathfrak{M}^+$ such that $\kappa_\alpha \mu_0 = \kappa_\alpha \nu_0$ nearly
everywhere on $A$, yet $\nu_0(\mathbb{R}^n) < \mu_0(\mathbb{R}^n)$. -/
theorem
    exists_rieszPotential_eq_nearlyEverywhereOn_and_measure_univ_gt_of_isInnerRieszThinAtInfinity
    {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsInnerRieszThinAtInfinity n α A) :
    ∃ μ₀ ν₀ : Measure (EuclideanSpace ℝ (Fin n)),
      IsRieszAdmissible n α μ₀ ∧ IsRieszAdmissible n α ν₀ ∧
      NearlyEverywhereOn n α A (fun x ↦ rieszPotential n α μ₀ x = rieszPotential n α ν₀ x) ∧
      ν₀ univ < μ₀ univ := by
  have h5 : ∀ y : EuclideanSpace ℝ (Fin n),
      IsInnerRieszCapacityAbsCont n α (innerHarmonicMeasure n α (invertedSet y A) y) :=
    fun y ↦ (isInnerRieszCapacityAbsCont_innerHarmonicMeasure_iff hα0 hα2 hαn _ y).mpr
      ((isInnerRieszThinAtInfinity_iff.mp hA) y)
  have htfae := thinAtInfinity_tfae hα0 hα2 hαn A
  obtain ⟨μ₀, hμ₀, hdrop⟩ := (htfae.out 5 3 rfl rfl).mp h5
  refine ⟨μ₀, innerRieszBalayage n α A μ₀, hμ₀,
    isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn A hμ₀, ?_, hdrop⟩
  have hne := nearlyEverywhereOn_rieszPotential_innerRieszBalayage_eq hα0 hα2 hαn A hμ₀
  simp_rw [eq_comm] at hne
  exact hne

/-! ### 4. Theorem 1.5 and Remark 1.6 -/

private lemma lintegral_rieszPotential_equilibrium_le {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsInnerRieszThinAtInfinity n α A)
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsRieszAdmissible n α μ) (hν : IsRieszAdmissible n α ν)
    (hle : NearlyEverywhereOn n α A (fun x ↦ rieszPotential n α μ x ≤ rieszPotential n α ν x)) :
    ∫⁻ x, rieszPotential n α (innerRieszEquilibriumMeasure n α A) x ∂μ ≤
      ∫⁻ x, rieszPotential n α (innerRieszEquilibriumMeasure n α A) x ∂ν := by
  have := hμ.isLocallyFiniteMeasure
  have := hν.isLocallyFiniteMeasure
  obtain ⟨γ₀, hγ₀⟩ :=
    (isInnerRieszThinAtInfinity_iff_exists_isInnerRieszEquilibriumMeasure hα0 hα2 hαn A).mp hA
  have hγA : IsInnerRieszEquilibriumMeasure n α A (innerRieszEquilibriumMeasure n α A) :=
    isInnerRieszEquilibriumMeasure_innerRieszEquilibriumMeasure ⟨γ₀, hγ₀⟩
  let Cpt := {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A}
  have hne : Nonempty Cpt := ⟨⟨∅, isCompact_empty, empty_subset A⟩⟩
  let f : Cpt → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun K ↦
    rieszPotential n α (innerRieszEquilibriumMeasure n α K.1)
  have hdir : Directed (· ≤ ·) f := by
    intro K₁ K₂
    let K₃ : Cpt := ⟨K₁.1 ∪ K₂.1, K₁.2.1.union K₂.2.1, union_subset K₁.2.2 K₂.2.2⟩
    refine ⟨K₃, fun x ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [f]
      rw [innerRieszEquilibriumMeasure_subset_eq_innerRieszBalayage hα0 hα2 hαn K₁.2.2 hγA,
        innerRieszEquilibriumMeasure_subset_eq_innerRieszBalayage hα0 hα2 hαn K₃.2.2 hγA]
      exact innerRieszBalayage_mono_set hα0 hα2 hαn subset_union_left hγA.isRieszAdmissible x
    · dsimp only [f]
      rw [innerRieszEquilibriumMeasure_subset_eq_innerRieszBalayage hα0 hα2 hαn K₂.2.2 hγA,
        innerRieszEquilibriumMeasure_subset_eq_innerRieszBalayage hα0 hα2 hαn K₃.2.2 hγA]
      exact innerRieszBalayage_mono_set hα0 hα2 hαn subset_union_right hγA.isRieszAdmissible x
  have hK_le : ∀ K : Cpt, ∫⁻ x, f K x ∂μ ≤ ∫⁻ x, f K x ∂ν := by
    intro K
    obtain ⟨γK, hγK_eq, hγK_mem, _, _⟩ :=
      isInnerRieszEquilibriumMeasure_of_isBounded hα0 hα2 hαn K.2.1.isBounded
    have hγK_eq' : IsInnerRieszEquilibriumMeasure n α K.1 (innerRieszEquilibriumMeasure n α K.1) :=
      isInnerRieszEquilibriumMeasure_innerRieszEquilibriumMeasure ⟨γK, hγK_eq⟩
    have := hγK_eq'.isRieszAdmissible.isLocallyFiniteMeasure
    have hγK_eq_self : γK = innerRieszEquilibriumMeasure n α K.1 :=
      (innerRieszEquilibriumMeasure_of_exists hα0 hα2 hαn hγK_eq).symm
    have hγK_fin : IsFiniteRieszEnergy n α (innerRieszEquilibriumMeasure n α K.1) := by
      rw [← hγK_eq_self]; exact hγK_mem.1
    have hγK_conc : IsConcentratedOn (innerRieszEquilibriumMeasure n α K.1) K.1 := by
      have hc := hγK_mem.isConcentratedOn_closure hα0 hαn
      rw [hγK_eq_self, K.2.1.isClosed.closure_eq] at hc
      exact hc
    have hPm : MeasurableSet {x | ¬ (rieszPotential n α μ x ≤ rieszPotential n α ν x)} := by
      have heq : {x | ¬ (rieszPotential n α μ x ≤ rieszPotential n α ν x)} =
          {x | rieszPotential n α ν x < rieszPotential n α μ x} := by ext x; simp
      rw [heq]
      exact measurableSet_lt (measurable_rieszPotential n α ν) (measurable_rieszPotential n α μ)
    have hae_K : ∀ᵐ x ∂(innerRieszEquilibriumMeasure n α K.1),
        rieszPotential n α μ x ≤ rieszPotential n α ν x :=
      ae_of_nearlyEverywhereOn_of_isConcentratedOn hPm (hle.mono K.2.2) hγK_fin hγK_conc
    calc ∫⁻ x, f K x ∂μ
        = rieszMutualEnergy n α μ (innerRieszEquilibriumMeasure n α K.1) :=
            (rieszMutualEnergy_def n α μ _).symm
      _ = rieszMutualEnergy n α (innerRieszEquilibriumMeasure n α K.1) μ :=
            rieszMutualEnergy_comm μ _
      _ = ∫⁻ x, rieszPotential n α μ x ∂(innerRieszEquilibriumMeasure n α K.1) :=
            rieszMutualEnergy_def n α _ μ
      _ ≤ ∫⁻ x, rieszPotential n α ν x ∂(innerRieszEquilibriumMeasure n α K.1) :=
            lintegral_mono_ae hae_K
      _ = rieszMutualEnergy n α (innerRieszEquilibriumMeasure n α K.1) ν :=
            (rieszMutualEnergy_def n α _ ν).symm
      _ = rieszMutualEnergy n α ν (innerRieszEquilibriumMeasure n α K.1) :=
            rieszMutualEnergy_comm _ ν
      _ = ∫⁻ x, f K x ∂ν := rieszMutualEnergy_def n α ν _
  have hsup_eq : ∀ x,
      rieszPotential n α (innerRieszEquilibriumMeasure n α A) x = ⨆ K : Cpt, f K x :=
    fun x ↦ (iSup_rieszPotential_innerRieszEquilibriumMeasure_compact hα0 hα2 hαn hγA x).symm
  simp_rw [hsup_eq]
  rw [lintegral_iSup_directed_of_lowerSemicontinuous hdir
      (fun K ↦ lowerSemicontinuous_rieszPotential n α _),
    lintegral_iSup_directed_of_lowerSemicontinuous hdir
      (fun K ↦ lowerSemicontinuous_rieszPotential n α _)]
  exact iSup_le fun K ↦ (hK_le K).trans (le_iSup (fun K' : Cpt ↦ ∫⁻ x, f K' x ∂ν) K)

/-- **Principle of positivity of mass for $c_\alpha$-absolutely continuous measures concentrated on
arbitrary $A \subseteq \mathbb{R}^n$** (Section 1, Theorem 1.5 `\label{th-any}`; proof in
Section 5.3): for any $A \subseteq \mathbb{R}^n$ and any $c_\alpha$-absolutely continuous
measures $\mu, \nu \in \mathfrak{M}^+_A$ such that $\kappa_\alpha \mu \le \kappa_\alpha \nu$
nearly everywhere on $A$, we have $\mu(\mathbb{R}^n) \le \nu(\mathbb{R}^n)$. -/
theorem measure_univ_le_of_isInnerRieszCapacityAbsCont_of_isConcentratedOn {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n)))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsRieszAdmissible n α μ) (hν : IsRieszAdmissible n α ν)
    (hμ_abs : IsInnerRieszCapacityAbsCont n α μ) (hν_abs : IsInnerRieszCapacityAbsCont n α ν)
    (hμA : IsConcentratedOn μ A) (hνA : IsConcentratedOn ν A)
    (hle : NearlyEverywhereOn n α A (fun x ↦ rieszPotential n α μ x ≤ rieszPotential n α ν x)) :
    μ univ ≤ ν univ := by
  by_cases hA_thin : IsInnerRieszThinAtInfinity n α A
  · have := hμ.isLocallyFiniteMeasure
    have := hν.isLocallyFiniteMeasure
    obtain ⟨γ₀, hγ₀⟩ :=
      (isInnerRieszThinAtInfinity_iff_exists_isInnerRieszEquilibriumMeasure hα0 hα2 hαn A).mp
        hA_thin
    have hγA : IsInnerRieszEquilibriumMeasure n α A (innerRieszEquilibriumMeasure n α A) :=
      isInnerRieszEquilibriumMeasure_innerRieszEquilibriumMeasure ⟨γ₀, hγ₀⟩
    have hne1 :=
      nearlyEverywhereOn_rieszPotential_eq_one_of_isInnerRieszEquilibriumMeasure hα0 hα2 hαn hγA
    have hPm : MeasurableSet
        {x | ¬ (rieszPotential n α (innerRieszEquilibriumMeasure n α A) x = 1)} :=
      (measurableSet_eq_fun (measurable_rieszPotential n α _) measurable_const).compl
    have hae_μ : ∀ᵐ x ∂μ, rieszPotential n α (innerRieszEquilibriumMeasure n α A) x = 1 :=
      ae_of_nearlyEverywhereOn_of_isInnerRieszCapacityAbsCont_of_isConcentratedOn
        hPm hne1 hμ_abs hμA
    have hae_ν : ∀ᵐ x ∂ν, rieszPotential n α (innerRieszEquilibriumMeasure n α A) x = 1 :=
      ae_of_nearlyEverywhereOn_of_isInnerRieszCapacityAbsCont_of_isConcentratedOn
        hPm hne1 hν_abs hνA
    calc μ univ
        = ∫⁻ _ : EuclideanSpace ℝ (Fin n), 1 ∂μ := by simp
      _ = ∫⁻ x, rieszPotential n α (innerRieszEquilibriumMeasure n α A) x ∂μ :=
            lintegral_congr_ae (Filter.EventuallyEq.symm hae_μ)
      _ ≤ ∫⁻ x, rieszPotential n α (innerRieszEquilibriumMeasure n α A) x ∂ν :=
            lintegral_rieszPotential_equilibrium_le hα0 hα2 hαn hA_thin hμ hν hle
      _ = ∫⁻ _ : EuclideanSpace ℝ (Fin n), 1 ∂ν := lintegral_congr_ae hae_ν
      _ = ν univ := by simp
  · exact measure_univ_le_of_not_isInnerRieszThinAtInfinity hα0 hα2 hαn hA_thin hμ hν hle

/-- **Remark 1.6 (`\label{rem-any}`, `zorii.tex:253-255`, `603`)**: If $A \cap A_I = \varnothing$,
then for any $\mu, \nu \in \mathfrak{M}^+_A$ (without $c_\alpha$-absolute continuity) satisfying
$\kappa_\alpha \mu \le \kappa_\alpha \nu$ nearly everywhere on $A$, we still have
$\mu(\mathbb{R}^n) \le \nu(\mathbb{R}^n)$. -/
theorem measure_univ_le_of_disjoint_innerRieszIrregularPoints_of_isConcentratedOn {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hdisj : Disjoint A (innerRieszIrregularPoints n α A))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsRieszAdmissible n α μ) (hν : IsRieszAdmissible n α ν)
    (hμA : IsConcentratedOn μ A) (hνA : IsConcentratedOn ν A)
    (hle : NearlyEverywhereOn n α A (fun x ↦ rieszPotential n α μ x ≤ rieszPotential n α ν x)) :
    μ univ ≤ ν univ := by
  by_cases hA_thin : IsInnerRieszThinAtInfinity n α A
  · obtain ⟨γ₀, hγ₀⟩ :=
      (isInnerRieszThinAtInfinity_iff_exists_isInnerRieszEquilibriumMeasure hα0 hα2 hαn A).mp
        hA_thin
    have hγA : IsInnerRieszEquilibriumMeasure n α A (innerRieszEquilibriumMeasure n α A) :=
      isInnerRieszEquilibriumMeasure_innerRieszEquilibriumMeasure ⟨γ₀, hγ₀⟩
    have hall1 : ∀ x ∈ A, rieszPotential n α (innerRieszEquilibriumMeasure n α A) x = 1 := by
      intro x hxA
      have hx_reg : IsInnerRieszRegular n α A x := by
        by_contra hnreg
        exact Set.disjoint_left.mp hdisj hxA ⟨subset_closure hxA, hnreg⟩
      exact rieszPotential_innerRieszEquilibriumMeasure_eq_one_of_isInnerRieszRegular
        hα0 hα2 hαn hγA hx_reg
    have hae_μ : ∀ᵐ x ∂μ, rieszPotential n α (innerRieszEquilibriumMeasure n α A) x = 1 := by
      filter_upwards [ae_iff.mpr (isConcentratedOn_iff.mp hμA)] with x hxA using hall1 x hxA
    have hae_ν : ∀ᵐ x ∂ν, rieszPotential n α (innerRieszEquilibriumMeasure n α A) x = 1 := by
      filter_upwards [ae_iff.mpr (isConcentratedOn_iff.mp hνA)] with x hxA using hall1 x hxA
    calc μ univ
        = ∫⁻ _ : EuclideanSpace ℝ (Fin n), 1 ∂μ := by simp
      _ = ∫⁻ x, rieszPotential n α (innerRieszEquilibriumMeasure n α A) x ∂μ :=
            lintegral_congr_ae (Filter.EventuallyEq.symm hae_μ)
      _ ≤ ∫⁻ x, rieszPotential n α (innerRieszEquilibriumMeasure n α A) x ∂ν :=
            lintegral_rieszPotential_equilibrium_le hα0 hα2 hαn hA_thin hμ hν hle
      _ = ∫⁻ _ : EuclideanSpace ℝ (Fin n), 1 ∂ν := lintegral_congr_ae hae_ν
      _ = ν univ := by simp
  · exact measure_univ_le_of_not_isInnerRieszThinAtInfinity hα0 hα2 hαn hA_thin hμ hν hle

/-! ### 5. Signed Riesz potentials and Corollaries 1.7 and 1.8 (`zorii.tex:257-267`) -/

/-- A signed Radon measure $\xi \in \mathfrak{M}$ belongs to the admissible Riesz class if its
total variation $|\xi| = \xi^+ + \xi^-$ satisfies Eq. `\label{main}`, equivalently
$\xi^+, \xi^- \in \mathfrak{M}^+$ (Section 1, line 257). -/
@[expose] def IsSignedRieszAdmissible (n : ℕ) (α : ℝ) (ξ : SignedRadonMeasure n) : Prop :=
  IsRieszAdmissible n α ξ.posPart ∧ IsRieszAdmissible n α ξ.negPart

theorem isSignedRieszAdmissible_def (n : ℕ) (α : ℝ) (ξ : SignedRadonMeasure n) :
    IsSignedRieszAdmissible n α ξ =
      (IsRieszAdmissible n α ξ.posPart ∧ IsRieszAdmissible n α ξ.negPart) := rfl

@[simp, grind =] theorem isSignedRieszAdmissible_iff {n : ℕ} {α : ℝ}
    {ξ : SignedRadonMeasure n} :
    IsSignedRieszAdmissible n α ξ ↔
      IsRieszAdmissible n α ξ.posPart ∧ IsRieszAdmissible n α ξ.negPart := Iff.rfl

/-- **Corollary 1.7 (`zorii.tex:261-263`)**: For any $\xi \in \mathfrak{M}$ with
$\xi^+(\mathbb{R}^n) > \xi^-(\mathbb{R}^n)$, the potential $\kappa_\alpha \xi$ is strictly
positive everywhere on $\mathbb{R}^n$ except on a subset $\{x : \kappa_\alpha \xi^+(x) \le
\kappa_\alpha \xi^-(x)\}$ that is inner $\alpha$-thin at infinity. -/
theorem isInnerRieszThinAtInfinity_rieszPotential_not_pos {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {ξ : SignedRadonMeasure n} (hξ : IsSignedRieszAdmissible n α ξ)
    (hmass : ξ.negPart univ < ξ.posPart univ) :
    IsInnerRieszThinAtInfinity n α
      {x : EuclideanSpace ℝ (Fin n) | rieszPotential n α ξ.posPart x ≤
        rieszPotential n α ξ.negPart x} := by
  by_contra hnot
  have hle : NearlyEverywhereOn n α
      {x | rieszPotential n α ξ.posPart x ≤ rieszPotential n α ξ.negPart x}
      (fun x ↦ rieszPotential n α ξ.posPart x ≤ rieszPotential n α ξ.negPart x) := by
    rw [nearlyEverywhereOn_iff]
    have hemp : {x ∈ {x | rieszPotential n α ξ.posPart x ≤ rieszPotential n α ξ.negPart x} |
        ¬ (rieszPotential n α ξ.posPart x ≤ rieszPotential n α ξ.negPart x)} = ∅ := by
      ext x; simp
    rw [hemp, innerRieszCapacity_empty]
  exact not_le_of_gt hmass
    (measure_univ_le_of_not_isInnerRieszThinAtInfinity hα0 hα2 hαn hnot hξ.1 hξ.2 hle)

/-- **Corollary 1.8 (`zorii.tex:265-267`)**: For any $\xi \in \mathfrak{M}$ with
$\xi^+(\mathbb{R}^n) \ne \xi^-(\mathbb{R}^n)$, the set $\{x : \kappa_\alpha \xi^+(x) =
\kappa_\alpha \xi^-(x)\}$ where $\kappa_\alpha \xi = 0$ is inner $\alpha$-thin at infinity. -/
theorem isInnerRieszThinAtInfinity_rieszPotential_eq {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {ξ : SignedRadonMeasure n} (hξ : IsSignedRieszAdmissible n α ξ)
    (hmass : ξ.posPart univ ≠ ξ.negPart univ) :
    IsInnerRieszThinAtInfinity n α
      {x : EuclideanSpace ℝ (Fin n) | rieszPotential n α ξ.posPart x =
        rieszPotential n α ξ.negPart x} := by
  rcases lt_or_gt_of_ne hmass with hlt | hgt
  · have hneg_adm : IsSignedRieszAdmissible n α (-ξ) := by
      rw [isSignedRieszAdmissible_iff, SignedRadonMeasure.posPart_neg,
        SignedRadonMeasure.negPart_neg]
      exact ⟨hξ.2, hξ.1⟩
    have hthin_neg := isInnerRieszThinAtInfinity_rieszPotential_not_pos hα0 hα2 hαn hneg_adm
      (by simpa only [SignedRadonMeasure.posPart_neg, SignedRadonMeasure.negPart_neg] using hlt)
    rw [SignedRadonMeasure.posPart_neg, SignedRadonMeasure.negPart_neg] at hthin_neg
    exact isInnerRieszThinAtInfinity_mono hα0 hα2 hαn
      (fun _ hx ↦ le_of_eq (Eq.symm hx)) hthin_neg
  · exact isInnerRieszThinAtInfinity_mono hα0 hα2 hαn
      (fun _ hx ↦ le_of_eq hx)
      (isInnerRieszThinAtInfinity_rieszPotential_not_pos hα0 hα2 hαn hξ hgt)

end Papers.arxiv_2202_12418
