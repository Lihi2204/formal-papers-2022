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

public import Papers.arxiv_2202_12418.EquilibriumThinness

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Inner $\alpha$-Thinness at Infinity, Finite-Energy Equilibrium Criterion, and Compact Exhaustion

This module builds on `Papers.arxiv_2202_12418.EquilibriumThinness` to formalize the remainder of
Section 4 of Natalia Zorii's paper on $\alpha$-Riesz potentials
($0 < \alpha \le 2$, $\alpha < n$) on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) in Lean with
standard axioms:
1. **Inner $\alpha$-thinness at infinity (Definition 4.3 `\label{def-th}`)**:
   `IsInnerRieszThinAtInfinity`, invariance under inversion center, set anti-monotonicity,
   thinness of bounded sets, and non-thinness of complements of bounded sets.
2. **Equivalence theorem for existence of $\gamma_A$ and thinness at infinity (Theorem 4.2
   `\label{th-th}`, Eq. `\label{har-eq}`)**:
   the Kelvin-transform identity $\varepsilon_y^{A_y^*} = (\gamma_A)^*$ and full TFAE among
   existence of $\gamma_A$, positive essential infimum of $\kappa_\alpha \nu$ n.e. on $A$,
   strict mass drop $\mu^A(\mathbb{R}^n) < \mu(\mathbb{R}^n)$, convergence of the Wiener series
   $\sum_{j} c_\alpha(A_j)/q^{j(n-\alpha)} < \infty$ at infinity, and $c_\alpha$-absolute
   continuity of $\varepsilon_y^{A_y^*}$.
3. **Finite-capacity and finite-energy criterion (Theorem 4.5 `\label{th-f-en}`) and Corollary
   4.6(a)**:
   equivalence of $c_\alpha(A) < \infty$, summability $\sum_j c_\alpha(A_j) < \infty$, and
   $\varepsilon_y^{A_y^*} \in \mathcal{E}^+_\alpha$, together with $c_\alpha(A) = \infty$ whenever
   $A$ is not inner $\alpha$-thin at infinity.
4. **Boundary and compact-exhaustion properties of $\gamma_A$ (Theorem 4.8 `\label{th-eqq}` and
   Remark 4.9 `\label{baleq}`)**:
   $\gamma_Q = (\gamma_A)^Q$ for $Q \subseteq A$, $\kappa_\alpha \gamma_A = 1$ on $A^r$,
   $\kappa_\alpha \gamma_A \le 1$ on $\mathbb{R}^n$, and upward-directed convergence
   $\gamma_K \to \gamma_A$ vaguely and $\kappa_\alpha \gamma_K \uparrow \kappa_\alpha \gamma_A$
   pointwise as compact $K \uparrow A$.

## Main declarations
* `Papers.arxiv_2202_12418.IsInnerRieszThinAtInfinity`,
  `Papers.arxiv_2202_12418.isInnerRieszThinAtInfinity_iff_exists_not_isInnerRieszRegular`,
  `Papers.arxiv_2202_12418.isInnerRieszThinAtInfinity_of_isBounded`,
  `Papers.arxiv_2202_12418.not_isInnerRieszThinAtInfinity_of_isBounded_compl`
* `Papers.arxiv_2202_12418.kelvinTransform_innerRieszEquilibriumMeasure`,
  `Papers.arxiv_2202_12418.innerRieszEquilibriumMeasure_eq_kelvinTransform`,
  `Papers.arxiv_2202_12418.thinAtInfinity_tfae`
* `Papers.arxiv_2202_12418.finiteCapacity_tfae`,
  `Papers.arxiv_2202_12418.innerRieszCapacity_eq_top_of_not_isInnerRieszThinAtInfinity`
* `innerRieszEquilibriumMeasure_subset_eq_innerRieszBalayage`,
  `rieszPotential_innerRieszEquilibriumMeasure_eq_one_of_isInnerRieszRegular`,
  `tendstoVaguely_innerRieszEquilibriumMeasure_compact`,
  `tendsto_rieszPotential_innerRieszEquilibriumMeasure_compact`

## Source correspondence
* Section 4, Definition 4.3: `IsInnerRieszThinAtInfinity`,
  `isInnerRieszThinAtInfinity_iff_exists_not_isInnerRieszRegular`,
  `isInnerRieszThinAtInfinity_mono`, `isInnerRieszThinAtInfinity_of_isBounded`,
  `not_isInnerRieszThinAtInfinity_of_isBounded_compl`.
* Section 4, Theorem 4.2 and Eq. `\label{har-eq}`:
  `kelvinTransform_innerRieszEquilibriumMeasure`, `innerRieszEquilibriumMeasure_eq_kelvinTransform`,
  `thinAtInfinity_tfae`.
* Section 4, Theorem 4.5 and Corollary 4.6(a):
  `finiteCapacity_tfae`, `innerRieszCapacity_eq_top_of_not_isInnerRieszThinAtInfinity`.
* Section 4, Theorem 4.8 (`\label{th-eqq}`, Eqs. `\label{onregu}`) and Remark 4.9:
  `innerRieszEquilibriumMeasure_subset_eq_innerRieszBalayage`,
  `rieszPotential_innerRieszEquilibriumMeasure_eq_one_of_isInnerRieszRegular`,
  `tendstoVaguely_innerRieszEquilibriumMeasure_compact`,
  `tendsto_rieszPotential_innerRieszEquilibriumMeasure_compact`,
  `iSup_rieszPotential_innerRieszEquilibriumMeasure_compact`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_12418

open Filter Function MeasureTheory Metric Set Topology CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported InnerProductSpace

/-! ### 1. Inner $\alpha$-thinness at infinity (Definition 4.3 `\label{def-th}`) -/

private lemma IsInnerRieszEquilibriumMeasure.isRieszAdmissible {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {γ : Measure (EuclideanSpace ℝ (Fin n))}
    (hγ : IsInnerRieszEquilibriumMeasure n α A γ) : IsRieszAdmissible n α γ :=
  (mem_equilibriumSuperharmonicClass_iff.mp (isInnerRieszEquilibriumMeasure_iff.mp hγ).1).1

private lemma IsInnerRieszEquilibriumMeasure.nearlyEverywhereOn {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {γ : Measure (EuclideanSpace ℝ (Fin n))}
    (hγ : IsInnerRieszEquilibriumMeasure n α A γ) :
    NearlyEverywhereOn n α A (fun x ↦ 1 ≤ rieszPotential n α γ x) :=
  (mem_equilibriumSuperharmonicClass_iff.mp (isInnerRieszEquilibriumMeasure_iff.mp hγ).1).2

private lemma rieszMutualEnergy_finset_sum_left {ι : Type*}
    (n : ℕ) (α : ℝ) (s : Finset ι)
    (μ : ι → Measure (EuclideanSpace ℝ (Fin n))) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    rieszMutualEnergy n α (∑ i ∈ s, μ i) ν = ∑ i ∈ s, rieszMutualEnergy n α (μ i) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rieszMutualEnergy_def]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, rieszMutualEnergy_add_left, Finset.sum_insert ha, ih]

private lemma rieszMutualEnergy_finset_sum_right {ι : Type*}
    (n : ℕ) (α : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) (s : Finset ι)
    (ν : ι → Measure (EuclideanSpace ℝ (Fin n))) :
    rieszMutualEnergy n α μ (∑ i ∈ s, ν i) = ∑ i ∈ s, rieszMutualEnergy n α μ (ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rieszMutualEnergy_def]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, rieszMutualEnergy_add_right, Finset.sum_insert ha, ih]

private lemma measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, _root_.add_apply, Finset.sum_insert ha, ih]

private lemma exists_unit_vector_euclidean {n : ℕ} (hn : 0 < n) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 := by
  let v : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ ↦ 1)
  have hv0 : v ≠ 0 := fun h ↦ by
    have := congr_fun (congr_arg (WithLp.equiv 2 (Fin n → ℝ)) h) ⟨0, hn⟩
    simp [v] at this
  exact ⟨‖v‖⁻¹ • v, by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]⟩

/-- A subset $A \subseteq \mathbb{R}^n$ is **inner $\alpha$-thin at infinity** if every
$y \in \mathbb{R}^n$ (equivalently, some $y \in \mathbb{R}^n$) is inner $\alpha$-irregular for the
unit-sphere inverse $A_y^* = J_y(A \setminus \{y\})$ (Section 4, Definition 4.3
`\label{def-th}`). -/
def IsInnerRieszThinAtInfinity (n : ℕ) (α : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ y : EuclideanSpace ℝ (Fin n), ¬ IsInnerRieszRegular n α (invertedSet y A) y

@[simp, grind =] theorem isInnerRieszThinAtInfinity_iff {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} :
    IsInnerRieszThinAtInfinity n α A ↔
      ∀ y : EuclideanSpace ℝ (Fin n), ¬ IsInnerRieszRegular n α (invertedSet y A) y :=
  Iff.rfl

theorem isInnerRieszThinAtInfinity_iff_exists_not_isInnerRieszRegular {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsInnerRieszThinAtInfinity n α A ↔
      ∃ y : EuclideanSpace ℝ (Fin n), ¬ IsInnerRieszRegular n α (invertedSet y A) y :=
  ⟨fun h ↦ ⟨0, h 0⟩, fun ⟨y, hy⟩ ↦
    (not_isInnerRieszRegular_invertedSet_iff_forall hα0 hα2 hαn A y).mp hy⟩

theorem isInnerRieszThinAtInfinity_mono {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hAB : A ⊆ B)
    (hB : IsInnerRieszThinAtInfinity n α B) :
    IsInnerRieszThinAtInfinity n α A := fun y hreg ↦
  hB y (isInnerRieszRegular_mono_set hα0 hα2 hαn
    (image_mono (sdiff_subset_sdiff_left hAB)) hreg)

/-- Every bounded subset $A \subseteq \mathbb{R}^n$ is inner $\alpha$-thin at infinity. -/
theorem isInnerRieszThinAtInfinity_of_isBounded {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) :
    IsInnerRieszThinAtInfinity n α A := by
  rw [isInnerRieszThinAtInfinity_iff_exists_not_isInnerRieszRegular hα0 hα2 hαn]
  refine ⟨0, fun hreg ↦ ?_⟩
  have hmem : (0 : EuclideanSpace ℝ (Fin n)) ∈ closure (invertedSet 0 A) :=
    innerRieszRegularPoints_subset_closure hα0 hα2 hαn (invertedSet 0 A) hreg
  rw [mem_closure_invertedSet_center_iff] at hmem
  exact hmem hA

/-- If $A^c$ is bounded (for instance, $A = Q^c$ with $Q$ bounded, Section 1 Remark 1.3), then
$A$ is not inner $\alpha$-thin at infinity. -/
theorem not_isInnerRieszThinAtInfinity_of_isBounded_compl {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAc : Bornology.IsBounded Aᶜ) :
    ¬ IsInnerRieszThinAtInfinity n α A := by
  intro hthin
  have hy := hthin 0
  rw [not_isInnerRieszRegular_invertedSet_iff_summable hα0 hα2 hαn (by norm_num : (1 : ℝ) < 2) 0 A]
    at hy
  obtain ⟨R, hR⟩ := hAc.subset_closedBall 0
  obtain ⟨J, hJ⟩ := exists_nat_ge (max R 1)
  let S0 : Set (EuclideanSpace ℝ (Fin n)) := {x | (1 : ℝ) ≤ ‖x‖ ∧ ‖x‖ < 2}
  have hS0_pos : 0 < (innerRieszCapacity n α S0).toReal := by
    have hn_pos : 0 < n := Nat.cast_pos.mp (hα0.trans hαn)
    obtain ⟨u, hu⟩ := exists_unit_vector_euclidean hn_pos
    let p : EuclideanSpace ℝ (Fin n) := (3 / 2 : ℝ) • u
    have hp_norm : ‖p‖ = 3 / 2 := by
      simp [p, norm_smul, hu]
    have hball_sub : Metric.ball p (1 / 4 : ℝ) ⊆ S0 := by
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx
      have htri1 : ‖p - 0‖ ≤ ‖p - x‖ + ‖x - 0‖ := norm_sub_le_norm_sub_add_norm_sub p x 0
      rw [sub_zero, sub_zero, norm_sub_rev] at htri1
      have htri2 : ‖x - 0‖ ≤ ‖x - p‖ + ‖p - 0‖ := norm_sub_le_norm_sub_add_norm_sub x p 0
      rw [sub_zero, sub_zero] at htri2
      refine ⟨by linarith, by linarith⟩
    have hcap_pos : 0 < innerRieszCapacity n α S0 :=
      (innerRieszCapacity_ball_pos hα0 hαn p (by norm_num)).trans_le
        (innerRieszCapacity_mono hball_sub)
    have hcap_lt : innerRieszCapacity n α S0 < ⊤ :=
      innerRieszCapacity_lt_top_of_isBounded hαn
        ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 2)).subset
          fun _ hx ↦ by rw [mem_closedBall, dist_zero_right]; exact hx.2.le)
    exact ENNReal.toReal_pos hcap_pos.ne' hcap_lt.ne
  have hconst : ∀ k : ℕ,
      (innerRieszCapacity n α
        (A ∩ {x | (2 : ℝ) ^ (k + J) ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (k + J + 1)})).toReal /
        (2 : ℝ) ^ (((k + J : ℕ) : ℝ) * ((n : ℝ) - α)) =
      (innerRieszCapacity n α S0).toReal := by
    intro k
    have hshell_sub : {x : EuclideanSpace ℝ (Fin n) |
        (2 : ℝ) ^ (k + J) ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (k + J + 1)} ⊆ A := by
      intro x hx
      by_contra hxA
      have hx_le := hR hxA
      rw [mem_closedBall, dist_zero_right] at hx_le
      dsimp only [mem_ofPred_eq] at hx
      rw [sub_zero] at hx
      have hR_lt : R < (2 : ℝ) ^ (k + J) := by
        have h1 : R ≤ (J : ℝ) := (le_max_left R 1).trans hJ
        have h2 : (J : ℝ) ≤ ((k + J : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left J k
        have h3 : ((k + J : ℕ) : ℝ) < (2 : ℝ) ^ (k + J) := by
          exact_mod_cast Nat.lt_two_pow_self (n := k + J)
        exact h1.trans_lt (h2.trans_lt h3)
      exact not_lt_of_ge hx.1 (hx_le.trans_lt hR_lt)
    have hinter : A ∩ {x | (2 : ℝ) ^ (k + J) ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (k + J + 1)} =
        (((2 : ℝ) ^ (k + J)) • ·) '' S0 := by
      rw [inter_eq_right.mpr hshell_sub]
      ext x
      simp only [sub_zero, mem_ofPred_eq, S0, mem_image]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + J) := by positivity
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨((2 : ℝ) ^ (k + J))⁻¹ • x, ?_, smul_inv_smul₀ hpos.ne' x⟩, ?_⟩
      · rw [pow_succ'] at h2
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div,
          one_le_div hpos, div_lt_iff₀ hpos]
        exact ⟨h1, h2⟩
      · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg hpos.le, pow_succ']
        exact ⟨le_mul_of_one_le_right hpos.le hz1,
          by linarith [mul_lt_mul_of_pos_left hz2 hpos]⟩
    rw [hinter, innerRieszCapacity_smul α (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + J)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_div_cancel_left₀ _ (by positivity)
  have hshift := (summable_nat_add_iff J).mpr hy
  simp_rw [hconst] at hshift
  have hsum_N : ∀ N : ℕ,
      (N : ℝ) * (innerRieszCapacity n α S0).toReal ≤
        ∑' k : ℕ, (innerRieszCapacity n α S0).toReal := fun N ↦ by
    calc (N : ℝ) * (innerRieszCapacity n α S0).toReal
        = ∑ _ ∈ Finset.range N, (innerRieszCapacity n α S0).toReal := by simp
      _ ≤ ∑' k : ℕ, (innerRieszCapacity n α S0).toReal :=
          hshift.sum_le_tsum (Finset.range N) (fun _ _ ↦ hS0_pos.le)
  obtain ⟨N, hN⟩ := exists_nat_gt
    ((∑' k : ℕ, (innerRieszCapacity n α S0).toReal) / (innerRieszCapacity n α S0).toReal)
  have hN_le := hsum_N N
  rw [div_lt_iff₀ hS0_pos] at hN
  linarith

/-! ### 2. Auxiliary annular potential decay and Kelvin identities for Theorem 4.2 -/

private lemma exists_ne_and_rieszPotential_lt_one {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : IsRieszAdmissible n α ν)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∃ x : EuclideanSpace ℝ (Fin n), x ≠ y ∧ rieszPotential n α ν x < 1 := by
  have ht := tendsto_annulus_avg_rieszPotential_atTop hα0 hαn hν
  have hev : ∀ᶠ R : ℝ in atTop,
      (volume {x : EuclideanSpace ℝ (Fin n) | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R})⁻¹ *
        (∫⁻ x in {x | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R}, rieszPotential n α ν x ∂volume) < 1 :=
    ht.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨R, hR_avg, hR_big⟩ :=
    (hev.and (eventually_ge_atTop (2 * ‖y‖ + 2))).exists
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R}
  have hR_pos : 0 < R := by linarith [norm_nonneg y]
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hS_lt : volume S < ⊤ :=
    (measure_mono (fun _ hx ↦ by rw [mem_closedBall, dist_zero_right]; exact hx.2)).trans_lt
      measure_closedBall_lt_top
  have hS_pos : 0 < volume S := by
    have hn_pos : 0 < n := Nat.cast_pos.mp (hα0.trans hαn)
    obtain ⟨u, hu⟩ := exists_unit_vector_euclidean hn_pos
    let p : EuclideanSpace ℝ (Fin n) := (3 * R / 4) • u
    have hp_norm : ‖p‖ = 3 * R / 4 := by
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
    have hball_sub : Metric.ball p (R / 8) ⊆ S := by
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx
      have htri1 : ‖p - 0‖ ≤ ‖p - x‖ + ‖x - 0‖ := norm_sub_le_norm_sub_add_norm_sub p x 0
      rw [sub_zero, sub_zero, norm_sub_rev] at htri1
      have htri2 : ‖x - 0‖ ≤ ‖x - p‖ + ‖p - 0‖ := norm_sub_le_norm_sub_add_norm_sub x p 0
      rw [sub_zero, sub_zero] at htri2
      refine ⟨by linarith, by linarith⟩
    exact (measure_ball_pos volume p (div_pos hR_pos (by norm_num : (0 : ℝ) < 8))).trans_le
      (measure_mono hball_sub)
  by_contra hno
  push Not at hno
  have hge1 : ∀ x ∈ S, (1 : ℝ≥0∞) ≤ rieszPotential n α ν x := by
    intro x hxS
    refine hno x fun hxy ↦ ?_
    have hx_norm : R / 2 ≤ ‖x‖ := hxS.1
    rw [hxy] at hx_norm
    linarith [norm_nonneg y]
  have hint_ge : volume S ≤ ∫⁻ x in S, rieszPotential n α ν x ∂volume := by
    have h1 := setLIntegral_mono' (μ := volume) hS_meas hge1
    simpa using h1
  have havg_ge : 1 ≤ (volume S)⁻¹ * ∫⁻ x in S, rieszPotential n α ν x ∂volume := by
    calc (1 : ℝ≥0∞) = (volume S)⁻¹ * volume S := (ENNReal.inv_mul_cancel hS_pos.ne' hS_lt.ne).symm
      _ ≤ (volume S)⁻¹ * ∫⁻ x in S, rieszPotential n α ν x ∂volume :=
          mul_le_mul_of_nonneg_left hint_ge zero_le
  exact not_lt_of_ge havg_ge hR_avg

private lemma measure_univ_innerHarmonicMeasure_le_rieszPotential_of_isEquilibrium {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} {γ : Measure (EuclideanSpace ℝ (Fin n))}
    (hγ : IsInnerRieszEquilibriumMeasure n α A γ) (y : EuclideanSpace ℝ (Fin n)) :
    innerHarmonicMeasure n α A y univ ≤ rieszPotential n α γ y := by
  have hdiff_bal : innerHarmonicMeasure n α A y = innerHarmonicMeasure n α (A \ {y}) y := by
    have hclass : BalayageSuperharmonicClass n α A (Measure.dirac y) =
        BalayageSuperharmonicClass n α (A \ {y}) (Measure.dirac y) := by
      ext ν
      simp only [mem_balayageSuperharmonicClass_iff]
      refine ⟨fun ⟨hν, hne⟩ ↦ ⟨hν, hne.mono sdiff_subset⟩, fun ⟨hν, hne⟩ ↦ ⟨hν, ?_⟩⟩
      rw [nearlyEverywhereOn_iff] at hne ⊢
      have hsub : {x ∈ A | ¬ (rieszPotential n α (Measure.dirac y) x ≤ rieszPotential n α ν x)} ⊆
          {y} ∪ {x ∈ A \ {y} |
            ¬ (rieszPotential n α (Measure.dirac y) x ≤ rieszPotential n α ν x)} := by
        intro x ⟨hxA, hnot⟩
        rcases eq_or_ne x y with rfl | hxy
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hxA, hxy⟩, hnot⟩
      have h0 : innerRieszCapacity n α {y} = 0 := innerRieszCapacity_singleton hαn y
      have hcov : {y} ∪ {x ∈ A \ {y} |
          ¬ (rieszPotential n α (Measure.dirac y) x ≤ rieszPotential n α ν x)} ⊆
          ⋃ m : ℕ, ({y} ∪ {x ∈ A \ {y} |
            ¬ (rieszPotential n α (Measure.dirac y) x ≤ rieszPotential n α ν x)}) ∩
            (if m = 0 then {y} else ({y} : Set (EuclideanSpace ℝ (Fin n)))ᶜ) := by
        intro z hz
        by_cases hzy : z = y
        · exact mem_iUnion.mpr ⟨0, hz, by simp [hzy]⟩
        · exact mem_iUnion.mpr ⟨1, hz, by simp [hzy]⟩
      refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono hsub).trans
        ((innerRieszCapacity_mono hcov).trans (le_of_eq
          (innerRieszCapacity_iUnion_inter_borel_eq_zero hα0 hαn
            (fun m ↦ by
              split_ifs
              · exact measurableSet_singleton y
              · exact (measurableSet_singleton y).compl)
            fun m ↦ by
              split_ifs
              · exact nonpos_iff_eq_zero.mp
                  ((innerRieszCapacity_mono inter_subset_right).trans_eq h0)
              · refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hne)
                rintro z ⟨hz_u, hzy⟩
                rcases hz_u with rfl | hz2
                · exact False.elim (hzy rfl)
                · exact hz2))))
    rw [innerHarmonicMeasure_def, innerHarmonicMeasure_def]
    have hbal : IsInnerRieszBalayage n α A (Measure.dirac y)
        (innerRieszBalayage n α A (Measure.dirac y)) :=
      isInnerRieszBalayage_innerRieszBalayage hα0 hα2 hαn A (isRieszAdmissible_dirac hα0 hαn y)
    have hbal' : IsInnerRieszBalayage n α (A \ {y}) (Measure.dirac y)
        (innerRieszBalayage n α A (Measure.dirac y)) := by
      rw [isInnerRieszBalayage_iff, ← hclass]
      exact isInnerRieszBalayage_iff.mp hbal
    exact (innerRieszBalayage_of_exists hα0 hα2 hαn hbal').symm
  rw [hdiff_bal, innerHarmonicMeasure_def]
  have hvag := tendstoVaguely_innerRieszBalayage_compact hα0 hα2 hαn (A \ {y})
    (isRieszAdmissible_dirac hα0 hαn y)
  have := (isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn (A \ {y})
    (isRieszAdmissible_dirac hα0 hαn y)).isLocallyFiniteMeasure
  have hne : Nonempty {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A \ {y}} :=
    ⟨⟨∅, isCompact_empty, empty_subset _⟩⟩
  have hdir : IsDirectedOrder
      {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A \ {y}} :=
    ⟨fun K₁ K₂ ↦ ⟨⟨K₁.1 ∪ K₂.1, K₁.2.1.union K₂.2.1, union_subset K₁.2.2 K₂.2.2⟩,
      subset_union_left, subset_union_right⟩⟩
  refine (measure_univ_le_liminf_of_tendstoVaguely hvag).trans ?_
  refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
  obtain ⟨K, hK⟩ := hb.exists
  refine hK.trans ?_
  have hy_not_K : y ∈ K.1ᶜ := fun hyK ↦ (K.2.2 hyK).2 rfl
  obtain ⟨r, hr_pos, hr_disj⟩ := Metric.isOpen_iff.mp K.2.1.isClosed.isOpen_compl y hy_not_K
  obtain ⟨εK, hεK⟩ : ∃ εK, εK = innerRieszBalayage n α K.1 (Measure.dirac y) := ⟨_, rfl⟩
  rw [← hεK]
  have hεK_adm : IsRieszAdmissible n α εK :=
    hεK ▸ isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn K.1 (isRieszAdmissible_dirac hα0 hαn y)
  have hεK_conc : IsConcentratedOn εK K.1 := by
    have hc := isConcentratedOn_innerHarmonicMeasure_closure hα0 hα2 hαn K.1 y
    rw [innerHarmonicMeasure_def, ← hεK, K.2.1.isClosed.closure_eq] at hc
    exact hc
  have hεK_fin : IsFiniteMeasure εK := by
    refine ⟨lt_of_le_of_lt ?_ (by simp : (Measure.dirac y) univ < ⊤)⟩
    rw [hεK]
    exact measure_univ_innerRieszBalayage_le hα0 hα2 hαn K.1 (isRieszAdmissible_dirac hα0 hαn y)
  have hεK_ae : ∀ᵐ z ∂εK, rieszPotential n α εK z ≤ ENNReal.ofReal (r ^ (α - (n : ℝ))) := by
    have hconc0 : εK K.1ᶜ = 0 := isConcentratedOn_iff.mp hεK_conc
    have hae_K : ∀ᵐ z ∂εK, z ∈ K.1 := ae_iff.mpr hconc0
    filter_upwards [hae_K] with z hzK
    have hdist : r ≤ ‖z - y‖ := by
      by_contra hlt; push Not at hlt
      rw [← dist_eq_norm] at hlt
      exact hr_disj hlt hzK
    have hne_zy : z ≠ y := fun h ↦ by rw [h, sub_self, norm_zero] at hdist; linarith
    calc rieszPotential n α εK z
        ≤ rieszPotential n α (Measure.dirac y) z := by
            rw [hεK]; exact rieszPotential_innerRieszBalayage_le hα0 hα2 hαn K.1
              (isRieszAdmissible_dirac hα0 hαn y) z
      _ = rieszKernel n α z y := rieszPotential_dirac n α y z
      _ = ENNReal.ofReal (‖z - y‖ ^ (α - (n : ℝ))) := rieszKernel_of_ne hne_zy
      _ ≤ ENNReal.ofReal (r ^ (α - (n : ℝ))) :=
          ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_nonpos hr_pos hdist (sub_nonpos.mpr hαn.le))
  have hεK_energy : IsFiniteRieszEnergy n α εK := by
    refine ⟨inferInstance, ?_⟩
    rw [rieszEnergy_def, rieszMutualEnergy_def]
    refine (lintegral_mono_ae hεK_ae).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top εK univ)
  obtain ⟨γK, hγK_eq, hγK_mem, _, _⟩ :=
    isInnerRieszEquilibriumMeasure_of_isBounded hα0 hα2 hαn K.2.1.isBounded
  have := hγK_eq.isRieszAdmissible.isLocallyFiniteMeasure
  have hγK_ne1 := nearlyEverywhereOn_rieszPotential_eq_one_of_isInnerRieszEquilibriumMeasure
    hα0 hα2 hαn hγK_eq
  have hPm_eq1 : MeasurableSet {z | ¬ (rieszPotential n α γK z = 1)} :=
    (measurableSet_eq_fun (measurable_rieszPotential n α γK) measurable_const).compl
  have hγK_ae1 : ∀ᵐ z ∂εK, rieszPotential n α γK z = 1 :=
    ae_of_nearlyEverywhereOn_of_isConcentratedOn hPm_eq1 hγK_ne1 hεK_energy hεK_conc
  have hγK_le_γ : ∀ z, rieszPotential n α γK z ≤ rieszPotential n α γ z :=
    (isInnerRieszEquilibriumMeasure_iff.mp hγK_eq).2 γ
      (mem_equilibriumSuperharmonicClass_iff.mpr
        ⟨hγ.isRieszAdmissible, hγ.nearlyEverywhereOn.mono (K.2.2.trans sdiff_subset)⟩)
  calc εK univ
      = ∫⁻ _ : EuclideanSpace ℝ (Fin n), 1 ∂εK := by simp
    _ = ∫⁻ z, rieszPotential n α γK z ∂εK :=
        lintegral_congr_ae (Filter.EventuallyEq.symm hγK_ae1)
    _ = rieszMutualEnergy n α εK γK := (rieszMutualEnergy_def n α εK γK).symm
    _ = rieszMutualEnergy n α (Measure.dirac y) (innerRieszBalayage n α K.1 γK) := by
        rw [hεK, rieszMutualEnergy_innerRieszBalayage_comm hα0 hα2 hαn K.1
          (isRieszAdmissible_dirac hα0 hαn y) hγK_eq.isRieszAdmissible]
    _ = rieszMutualEnergy n α (Measure.dirac y) γK := by
        rw [← eq_innerRieszBalayage_of_isInnerRieszEquilibriumMeasure hα0 hα2 hαn hγK_eq]
    _ = rieszPotential n α γK y := by
        rw [rieszMutualEnergy_comm, rieszMutualEnergy_def]
        simp_rw [rieszPotential_dirac n α y]
        rw [rieszPotential_def]
        simp_rw [rieszKernel_comm n α _ y]
    _ ≤ rieszPotential n α γ y := hγK_le_γ y

/-! ### 3. Theorem 4.2 (`\label{th-th}`, Eq. `\label{har-eq}`) -/

/-- **Kelvin-transform formula for the inner $\alpha$-harmonic measure** (Section 4, Theorem 4.2,
Eq. `\label{har-eq}`): if $A \subseteq \mathbb{R}^n$ is inner $\alpha$-thin at infinity, then for
every $y \in \mathbb{R}^n$, the Kelvin transform $\mathcal{K}_y \gamma_A$ of the inner
$\alpha$-Riesz equilibrium measure $\gamma_A$ equals the inner $\alpha$-harmonic measure
$\varepsilon_y^{A_y^*}$. -/
theorem kelvinTransform_innerRieszEquilibriumMeasure {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) (hA : IsInnerRieszThinAtInfinity n α A)
    (y : EuclideanSpace ℝ (Fin n)) :
    kelvinTransform α y (innerRieszEquilibriumMeasure n α A) =
      innerHarmonicMeasure n α (invertedSet y A) y := by
  obtain ⟨hγ_eq, hinv⟩ := kelvinTransform_innerHarmonicMeasure_isEquilibrium hα0 hα2 hαn A y (hA y)
  rw [innerRieszEquilibriumMeasure_of_exists hα0 hα2 hαn hγ_eq, hinv]

/-- **Equilibrium measure as Kelvin transform of inner harmonic measure** (Section 4, Theorem 4.2,
Eq. `\label{har-eq}`): if $A \subseteq \mathbb{R}^n$ is inner $\alpha$-thin at infinity, then for
every $y \in \mathbb{R}^n$, $\gamma_A = \mathcal{K}_y \varepsilon_y^{A_y^*}$. -/
theorem innerRieszEquilibriumMeasure_eq_kelvinTransform {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) (hA : IsInnerRieszThinAtInfinity n α A)
    (y : EuclideanSpace ℝ (Fin n)) :
    innerRieszEquilibriumMeasure n α A =
      kelvinTransform α y (innerHarmonicMeasure n α (invertedSet y A) y) :=
  innerRieszEquilibriumMeasure_of_exists hα0 hα2 hαn
    (kelvinTransform_innerHarmonicMeasure_isEquilibrium hα0 hα2 hαn A y (hA y)).1

/-- **Theorem 4.2**: For arbitrary $A \subseteq \mathbb{R}^n$
($0 < \alpha \le 2$, $\alpha < n$), the following five conditions are equivalent and characterize
inner $\alpha$-thinness at infinity (Definition 4.3):
- `(i)` Existence of the inner $\alpha$-Riesz equilibrium measure $\gamma_A$;
- `(ii)` Existence of $\nu \in \mathfrak{M}^+$ with positive essential infimum of
  $\kappa_\alpha \nu$ nearly everywhere on $A$;
- `(iii)` Existence of $\mu \in \mathfrak{M}^+$ with $\mu^A(\mathbb{R}^n) < \mu(\mathbb{R}^n)$;
- `(iv)` Convergence of the Wiener series $\sum_{j \in \mathbb{N}} c_\alpha(A_j) / q^{j(n-\alpha)}
  < \infty$ at infinity for every (equivalently, some) $y \in \mathbb{R}^n$ and $q > 1$;
- `(v)` $c_\alpha$-absolute continuity of $\varepsilon_y^{A_y^*}$ for every (equivalently, some)
  $y \in \mathbb{R}^n$. -/
theorem thinAtInfinity_tfae {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    List.TFAE [
      ∃ γ : Measure (EuclideanSpace ℝ (Fin n)), IsInnerRieszEquilibriumMeasure n α A γ,
      ∃ ν : Measure (EuclideanSpace ℝ (Fin n)), IsRieszAdmissible n α ν ∧
        ∃ c : ℝ≥0∞, 0 < c ∧ NearlyEverywhereOn n α A (fun x ↦ c ≤ rieszPotential n α ν x),
      ∃ μ : Measure (EuclideanSpace ℝ (Fin n)), IsRieszAdmissible n α μ ∧
        innerRieszBalayage n α A μ univ < μ univ,
      ∀ y : EuclideanSpace ℝ (Fin n), ∀ q : ℝ, 1 < q →
        Summable (fun j : ℕ ↦
          (innerRieszCapacity n α
            (A ∩ {x | q ^ j ≤ ‖x - y‖ ∧ ‖x - y‖ < q ^ (j + 1)})).toReal /
            q ^ ((j : ℝ) * ((n : ℝ) - α))),
      ∀ y : EuclideanSpace ℝ (Fin n),
        IsInnerRieszCapacityAbsCont n α (innerHarmonicMeasure n α (invertedSet y A) y)
    ] := by
  tfae_have 1 → 2 := fun ⟨γ, hγ⟩ ↦ ⟨γ, hγ.isRieszAdmissible, 1, zero_lt_one, hγ.nearlyEverywhereOn⟩
  tfae_have 2 → 5 := by
    rintro ⟨ν, hν, c, hc0, hne⟩ y
    rw [isInnerRieszCapacityAbsCont_innerHarmonicMeasure_iff hα0 hα2 hαn]
    have hσ_ex : ∃ σ : Measure (EuclideanSpace ℝ (Fin n)),
        σ ∈ EquilibriumSuperharmonicClass n α A := by
      simp only [mem_equilibriumSuperharmonicClass_iff]
      rcases eq_top_or_lt_top c with rfl | hctop
      · refine ⟨ν, hν, nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hne)⟩
        intro x hx; simp only [mem_ofPred_eq] at hx
        exact ⟨hx.1, fun htop ↦ hx.2 (le_top.trans htop)⟩
      · refine ⟨c⁻¹ • ν, hν.smul (ENNReal.inv_ne_top.mpr hc0.ne'),
          nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hne)⟩
        intro x hx
        simp only [mem_ofPred_eq] at hx
        refine ⟨hx.1, fun hc ↦ hx.2 ?_⟩
        rw [rieszPotential_smul]
        calc (1 : ℝ≥0∞) = c⁻¹ * c := (ENNReal.inv_mul_cancel hc0.ne' hctop.ne).symm
          _ ≤ c⁻¹ * rieszPotential n α ν x := mul_le_mul_of_nonneg_left hc zero_le
    simp only [mem_equilibriumSuperharmonicClass_iff] at hσ_ex
    obtain ⟨σ, hσ_adm, hσ_ne⟩ := hσ_ex
    suffices h0 : ¬ IsInnerRieszRegular n α (invertedSet 0 A) 0 by
      exact (not_isInnerRieszRegular_invertedSet_iff_forall hα0 hα2 hαn A 0).mp h0 y
    have := hσ_adm.isLocallyFiniteMeasure
    obtain ⟨z, _, hz0⟩ := exists_not_mem_and_measure_singleton_eq_zero hα0 hαn (ν := σ)
      (∅ : Set (EuclideanSpace ℝ (Fin n))) countable_empty
    suffices hz : ¬ IsInnerRieszRegular n α (invertedSet z A) z by
      exact (not_isInnerRieszRegular_invertedSet_iff_forall hα0 hα2 hαn A z).mp hz 0
    intro hreg_z
    let ρ : Measure (EuclideanSpace ℝ (Fin n)) := kelvinTransform α z σ
    have hρ_adm : IsRieszAdmissible n α ρ := hσ_adm.kelvinTransform hα0 hαn z
    have hρ_bal : ρ ∈ BalayageSuperharmonicClass n α (invertedSet z A) (Measure.dirac z) := by
      refine ⟨hρ_adm, ?_⟩
      rw [nearlyEverywhereOn_invertedSet_iff hα0 hαn z A, nearlyEverywhereOn_iff]
      rw [nearlyEverywhereOn_iff] at hσ_ne
      rw [← innerRieszCapacity_diff_singleton hαn _ z]
      refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hσ_ne)
      intro x ⟨⟨hxA, hnot⟩, hxz⟩
      refine ⟨hxA, fun h1 ↦ hnot ?_⟩
      rw [rieszPotential_dirac,
        rieszKernel_of_ne (sphereInversion_ne_center_iff.mpr hxz),
        rieszPotential_kelvinTransform_sphereInversion_of_singleton_eq_zero hαn hxz hz0]
      have hx_pos : 0 < ‖x - z‖ := norm_sub_pos_iff.mpr hxz
      rw [← ofReal_norm, norm_sphereInversion_sub_center hxz,
        Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le, neg_sub,
        ENNReal.ofReal_rpow_of_pos hx_pos]
      calc ENNReal.ofReal (‖x - z‖ ^ ((n : ℝ) - α))
          = ENNReal.ofReal (‖x - z‖ ^ ((n : ℝ) - α)) * 1 := (mul_one _).symm
        _ ≤ ENNReal.ofReal (‖x - z‖ ^ ((n : ℝ) - α)) * rieszPotential n α σ x :=
            mul_le_mul_of_nonneg_left h1 zero_le
    have hdir_le : ∀ w, rieszPotential n α (Measure.dirac z) w ≤ rieszPotential n α ρ w := by
      intro w
      have hbal_le := rieszPotential_innerRieszBalayage_le_of_mem hα0 hα2 hαn (invertedSet z A)
        (isRieszAdmissible_dirac hα0 hαn z) hρ_bal w
      rw [← innerHarmonicMeasure_def, isInnerRieszRegular_iff.mp hreg_z] at hbal_le
      exact hbal_le
    obtain ⟨x, hxz, hx_lt1⟩ := exists_ne_and_rieszPotential_lt_one hα0 hαn hσ_adm z
    have hx_pos : 0 < ‖x - z‖ := norm_sub_pos_iff.mpr hxz
    have h1_le : (1 : ℝ≥0∞) ≤ rieszPotential n α σ x := by
      have h_at := hdir_le (sphereInversion z x)
      rw [rieszPotential_dirac,
        rieszKernel_of_ne (sphereInversion_ne_center_iff.mpr hxz),
        rieszPotential_kelvinTransform_sphereInversion_of_singleton_eq_zero hαn hxz hz0,
        ← ofReal_norm, norm_sphereInversion_sub_center hxz,
        Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le, neg_sub,
        ENNReal.ofReal_rpow_of_pos hx_pos] at h_at
      have hmul_pos : 0 < ENNReal.ofReal (‖x - z‖ ^ ((n : ℝ) - α)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      have hmul_top : ENNReal.ofReal (‖x - z‖ ^ ((n : ℝ) - α)) ≠ ⊤ := ENNReal.ofReal_ne_top
      have h_div := mul_le_mul_of_nonneg_left h_at
        (zero_le : 0 ≤ (ENNReal.ofReal (‖x - z‖ ^ ((n : ℝ) - α)))⁻¹)
      rw [ENNReal.inv_mul_cancel hmul_pos.ne' hmul_top, ← mul_assoc,
        ENNReal.inv_mul_cancel hmul_pos.ne' hmul_top, one_mul] at h_div
      exact h_div
    exact not_lt_of_ge h1_le hx_lt1
  tfae_have 5 → 4 := by
    intro h5 y q hq
    have hnreg := (isInnerRieszCapacityAbsCont_innerHarmonicMeasure_iff hα0 hα2 hαn _ y).mp (h5 y)
    exact (not_isInnerRieszRegular_invertedSet_iff_summable hα0 hα2 hαn hq y A).mp hnreg
  tfae_have 4 → 5 := by
    intro h4 y
    rw [isInnerRieszCapacityAbsCont_innerHarmonicMeasure_iff hα0 hα2 hαn]
    exact (not_isInnerRieszRegular_invertedSet_iff_summable hα0 hα2 hαn
      (by norm_num : (1 : ℝ) < 2) y A).mpr (h4 y 2 (by norm_num))
  tfae_have 5 → 1 := by
    intro h5
    have hnreg := (isInnerRieszCapacityAbsCont_innerHarmonicMeasure_iff hα0 hα2 hαn _ 0).mp (h5 0)
    exact ⟨_, (kelvinTransform_innerHarmonicMeasure_isEquilibrium hα0 hα2 hαn A 0 hnreg).1⟩
  tfae_have 1 → 3 := by
    rintro ⟨γ, hγ⟩
    obtain ⟨y, _, hy_lt1⟩ := exists_ne_and_rieszPotential_lt_one hα0 hαn hγ.isRieszAdmissible 0
    refine ⟨Measure.dirac y, isRieszAdmissible_dirac hα0 hαn y, ?_⟩
    rw [← innerHarmonicMeasure_def, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_of_mem (mem_univ y)]
    exact (measure_univ_innerHarmonicMeasure_le_rieszPotential_of_isEquilibrium
      hα0 hα2 hαn hγ y).trans_lt hy_lt1
  tfae_have 3 → 5 := by
    rintro ⟨μ, hμ_adm, hμ_drop⟩ y
    rw [isInnerRieszCapacityAbsCont_innerHarmonicMeasure_iff hα0 hα2 hαn]
    have hμA_adm := isRieszAdmissible_innerRieszBalayage hα0 hα2 hαn A hμ_adm
    have := hμ_adm.isLocallyFiniteMeasure
    have := hμA_adm.isLocallyFiniteMeasure
    have hatoms : {z : EuclideanSpace ℝ (Fin n) | μ {z} ≠ 0}.Countable := by
      have heq : {z : EuclideanSpace ℝ (Fin n) | μ {z} ≠ 0} = {z | 0 < μ (id ⁻¹' {z})} := by
        ext z; exact pos_iff_ne_zero.symm
      rw [heq]
      exact Measure.countable_meas_level_set_pos (μ := μ) measurable_id
    obtain ⟨z, hz_μ, hz_μA⟩ :=
      exists_not_mem_and_measure_singleton_eq_zero hα0 hαn (ν := innerRieszBalayage n α A μ)
        _ hatoms
    have hz_μ0 : μ {z} = 0 := by
      by_contra hne; exact hz_μ hne
    suffices hz : ¬ IsInnerRieszRegular n α (invertedSet z A) z by
      exact (not_isInnerRieszRegular_invertedSet_iff_forall hα0 hα2 hαn A z).mp hz y
    intro hreg_z
    let ρ : Measure (EuclideanSpace ℝ (Fin n)) := kelvinTransform α z μ
    let ρ' : Measure (EuclideanSpace ℝ (Fin n)) :=
      kelvinTransform α z (innerRieszBalayage n α A μ)
    have hρ_adm : IsRieszAdmissible n α ρ := hμ_adm.kelvinTransform hα0 hαn z
    have hρ'_adm : IsRieszAdmissible n α ρ' := hμA_adm.kelvinTransform hα0 hαn z
    have hρ'_bal : ρ' ∈ BalayageSuperharmonicClass n α (invertedSet z A) ρ := by
      refine ⟨hρ'_adm, ?_⟩
      rw [nearlyEverywhereOn_invertedSet_iff hα0 hαn z A, nearlyEverywhereOn_iff]
      have hbal_ne := nearlyEverywhereOn_rieszPotential_innerRieszBalayage_eq
        hα0 hα2 hαn A hμ_adm
      rw [nearlyEverywhereOn_iff] at hbal_ne
      rw [← innerRieszCapacity_diff_singleton hαn _ z]
      refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hbal_ne)
      intro x ⟨⟨hxA, hnot⟩, hxz⟩
      refine ⟨hxA, fun heq ↦ hnot ?_⟩
      dsimp only [ρ, ρ']
      rw [rieszPotential_kelvinTransform_sphereInversion_of_singleton_eq_zero hαn hxz hz_μ0,
        rieszPotential_kelvinTransform_sphereInversion_of_singleton_eq_zero hαn hxz hz_μA, heq]
    have h_at_z : rieszPotential n α ρ z ≤ rieszPotential n α ρ' z := by
      have hbal_le := rieszPotential_innerRieszBalayage_le_of_mem hα0 hα2 hαn (invertedSet z A)
        hρ_adm hρ'_bal z
      have hreg_pot := (mem_innerRieszRegularPoints_iff_forall_rieszPotential_eq
        hα0 hα2 hαn (invertedSet z A) z).mp hreg_z ρ hρ_adm
      rwa [hreg_pot] at hbal_le
    dsimp only [ρ, ρ'] at h_at_z
    rw [rieszPotential_kelvinTransform_center_of_singleton_eq_zero α z hz_μ0,
      rieszPotential_kelvinTransform_center_of_singleton_eq_zero α z hz_μA] at h_at_z
    exact not_lt_of_ge h_at_z hμ_drop
  tfae_finish

/-- Equivalence between inner $\alpha$-thinness at infinity and existence of the inner
$\alpha$-Riesz equilibrium measure (Section 4, Theorem 4.2(i) and Definition 4.3). -/
theorem isInnerRieszThinAtInfinity_iff_exists_isInnerRieszEquilibriumMeasure {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsInnerRieszThinAtInfinity n α A ↔
      ∃ γ : Measure (EuclideanSpace ℝ (Fin n)), IsInnerRieszEquilibriumMeasure n α A γ := by
  have htfae := thinAtInfinity_tfae hα0 hα2 hαn A
  refine ⟨fun hthin ↦ ?_, fun hex ↦ fun y ↦ ?_⟩
  · exact (htfae.out 5 1 rfl rfl).mp fun y ↦
      (isInnerRieszCapacityAbsCont_innerHarmonicMeasure_iff hα0 hα2 hαn _ y).mpr (hthin y)
  · exact (isInnerRieszCapacityAbsCont_innerHarmonicMeasure_iff hα0 hα2 hαn _ y).mp
      (((htfae.out 1 5 rfl rfl).mp hex) y)

/-! ### 4. Boundary and compact-exhaustion properties of $\gamma_A$ (Theorem 4.8 and Remark 4.9) -/

/-- **Remark 4.9**: For any subset $Q \subseteq A$, if $\gamma_A$ is the inner
$\alpha$-Riesz equilibrium measure of $A$, then $\Gamma_Q = \Gamma_{Q, \gamma_A}$ and consequently
$\gamma_Q = (\gamma_A)^Q$. -/
theorem equilibriumSuperharmonicClass_eq_balayageSuperharmonicClass {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A Q : Set (EuclideanSpace ℝ (Fin n))} (hQA : Q ⊆ A)
    {γ : Measure (EuclideanSpace ℝ (Fin n))} (hγ : IsInnerRieszEquilibriumMeasure n α A γ) :
    EquilibriumSuperharmonicClass n α Q = BalayageSuperharmonicClass n α Q γ := by
  have hne := (nearlyEverywhereOn_rieszPotential_eq_one_of_isInnerRieszEquilibriumMeasure
    hα0 hα2 hαn hγ).mono hQA
  have hPm : MeasurableSet {x | ¬ (rieszPotential n α γ x = 1)} := by
    have heq : {x | ¬ (rieszPotential n α γ x = 1)} = {x | rieszPotential n α γ x ≠ 1} := rfl
    rw [heq]
    exact (measurableSet_eq_fun (measurable_rieszPotential n α γ) measurable_const).compl
  ext ν
  simp only [mem_equilibriumSuperharmonicClass_iff, mem_balayageSuperharmonicClass_iff]
  refine ⟨fun ⟨hν, hge1⟩ ↦ ⟨hν, ?_⟩, fun ⟨hν, hgeγ⟩ ↦ ⟨hν, ?_⟩⟩
  · have hand := hne.and_borel_left hα0 hαn hPm hge1
    refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hand)
    intro x hx; exact ⟨hx.1, fun h12 ↦ hx.2 (h12.1.trans_le h12.2)⟩
  · have hand := hne.and_borel_left hα0 hαn hPm hgeγ
    refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hand)
    intro x hx; exact ⟨hx.1, fun h12 ↦ hx.2 (h12.1.symm.trans_le h12.2)⟩

/-- **Remark 4.9**: For any subset $Q \subseteq A$,
$\gamma_Q = (\gamma_A)^Q$. -/
theorem innerRieszEquilibriumMeasure_subset_eq_innerRieszBalayage {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A Q : Set (EuclideanSpace ℝ (Fin n))} (hQA : Q ⊆ A)
    {γ : Measure (EuclideanSpace ℝ (Fin n))} (hγ : IsInnerRieszEquilibriumMeasure n α A γ) :
    innerRieszEquilibriumMeasure n α Q = innerRieszBalayage n α Q γ := by
  have hclass := equilibriumSuperharmonicClass_eq_balayageSuperharmonicClass hα0 hα2 hαn hQA hγ
  have hbal : IsInnerRieszBalayage n α Q γ (innerRieszBalayage n α Q γ) :=
    isInnerRieszBalayage_innerRieszBalayage hα0 hα2 hαn Q hγ.isRieszAdmissible
  rw [isInnerRieszBalayage_iff, ← hclass, ← isInnerRieszEquilibriumMeasure_iff] at hbal
  exact innerRieszEquilibriumMeasure_of_exists hα0 hα2 hαn hbal

/-- **Theorem 4.8 (`\label{th-eqq}`, Eq. `\label{onregu}`)**: If $\gamma_A$ is the inner
$\alpha$-Riesz equilibrium measure of $A \subseteq \mathbb{R}^n$, then
$\kappa_\alpha \gamma_A(y) = 1$ at every inner $\alpha$-regular point $y \in A^r$. -/
theorem rieszPotential_innerRieszEquilibriumMeasure_eq_one_of_isInnerRieszRegular {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} {γ : Measure (EuclideanSpace ℝ (Fin n))}
    (hγ : IsInnerRieszEquilibriumMeasure n α A γ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : IsInnerRieszRegular n α A y) :
    rieszPotential n α γ y = 1 := by
  refine le_antisymm (rieszPotential_le_one_of_isInnerRieszEquilibriumMeasure hα0 hα2 hαn hγ y) ?_
  have h1 : innerHarmonicMeasure n α A y univ = 1 := by
    rw [isInnerRieszRegular_iff.mp hy]
    simp
  rw [← h1]
  exact measure_univ_innerHarmonicMeasure_le_rieszPotential_of_isEquilibrium hα0 hα2 hαn hγ y

/-- **Theorem 4.8 (`\label{th-eqq}`, Eq. `\label{upar''}`)**: As compact $K \uparrow A$,
$\gamma_K \to \gamma_A$ vaguely in $\mathfrak{M}^+$. -/
theorem tendstoVaguely_innerRieszEquilibriumMeasure_compact {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} {γ : Measure (EuclideanSpace ℝ (Fin n))}
    (hγ : IsInnerRieszEquilibriumMeasure n α A γ) :
    TendstoVaguely atTop
      (fun K : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A} ↦
        innerRieszEquilibriumMeasure n α K.1)
      γ := by
  have hcongr :
      (fun K : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A} ↦
        innerRieszEquilibriumMeasure n α K.1) =
      (fun K : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A} ↦
        innerRieszBalayage n α K.1 γ) :=
    funext fun K ↦ innerRieszEquilibriumMeasure_subset_eq_innerRieszBalayage hα0 hα2 hαn K.2.2 hγ
  have htv := tendstoVaguely_innerRieszBalayage_compact hα0 hα2 hαn A hγ.isRieszAdmissible
  rw [← eq_innerRieszBalayage_of_isInnerRieszEquilibriumMeasure hα0 hα2 hαn hγ, ← hcongr] at htv
  exact htv

/-- **Theorem 4.8 (`\label{th-eqq}`, Eq. `\label{upar'}`)**: As compact $K \uparrow A$,
$\kappa_\alpha \gamma_K \uparrow \kappa_\alpha \gamma_A$ pointwise on $\mathbb{R}^n$. -/
theorem tendsto_rieszPotential_innerRieszEquilibriumMeasure_compact {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} {γ : Measure (EuclideanSpace ℝ (Fin n))}
    (hγ : IsInnerRieszEquilibriumMeasure n α A γ) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto
      (fun K : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A} ↦
        rieszPotential n α (innerRieszEquilibriumMeasure n α K.1) x)
      atTop (𝓝 (rieszPotential n α γ x)) := by
  have hcongr :
      (fun K : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A} ↦
        rieszPotential n α (innerRieszEquilibriumMeasure n α K.1) x) =
      (fun K : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A} ↦
        rieszPotential n α (innerRieszBalayage n α K.1 γ) x) :=
    funext fun K ↦ by
      rw [innerRieszEquilibriumMeasure_subset_eq_innerRieszBalayage hα0 hα2 hαn K.2.2 hγ]
  rw [hcongr]
  conv_rhs => rw [eq_innerRieszBalayage_of_isInnerRieszEquilibriumMeasure hα0 hα2 hαn hγ]
  exact tendsto_rieszPotential_innerRieszBalayage_compact hα0 hα2 hαn A hγ.isRieszAdmissible x

/-- Supremum form of Eq. `\label{upar'}`:
$\kappa_\alpha \gamma_A(x) = \sup_{K \subseteq A\text{ compact}} \kappa_\alpha \gamma_K(x)$. -/
theorem iSup_rieszPotential_innerRieszEquilibriumMeasure_compact {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} {γ : Measure (EuclideanSpace ℝ (Fin n))}
    (hγ : IsInnerRieszEquilibriumMeasure n α A γ) (x : EuclideanSpace ℝ (Fin n)) :
    (⨆ K : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A},
      rieszPotential n α (innerRieszEquilibriumMeasure n α K.1) x) =
      rieszPotential n α γ x := by
  have hcongr :
      (fun K : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A} ↦
        rieszPotential n α (innerRieszEquilibriumMeasure n α K.1) x) =
      (fun K : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A} ↦
        rieszPotential n α (innerRieszBalayage n α K.1 γ) x) :=
    funext fun K ↦ by
      rw [innerRieszEquilibriumMeasure_subset_eq_innerRieszBalayage hα0 hα2 hαn K.2.2 hγ]
  rw [hcongr]
  conv_rhs => rw [eq_innerRieszBalayage_of_isInnerRieszEquilibriumMeasure hα0 hα2 hαn hγ]
  exact iSup_rieszPotential_innerRieszBalayage_compact hα0 hα2 hαn A hγ.isRieszAdmissible x

/-! ### 5. Finite-capacity criterion (Theorem 4.5 `\label{th-f-en}`) and Corollary 4.6(a) -/

private lemma summable_shell_capacity_of_innerRieszCapacity_lt_top {n : ℕ} {α q : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ)) (hq : 1 < q)
    (y : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n)))
    (hA : innerRieszCapacity n α A < ⊤) :
    Summable (fun j : ℕ ↦
      (innerRieszCapacity n α
        (A ∩ {x | q ^ j ≤ ‖x - y‖ ∧ ‖x - y‖ < q ^ (j + 1)})).toReal) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  let S : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦
    A ∩ {x | q ^ j ≤ ‖x - y‖ ∧ ‖x - y‖ < q ^ (j + 1)}
  let c : ℕ → ℝ := fun j ↦ (innerRieszCapacity n α (S j)).toReal
  have hc_nn : ∀ j : ℕ, 0 ≤ c j := fun _ ↦ ENNReal.toReal_nonneg
  have hS_bdd : ∀ j : ℕ, Bornology.IsBounded (S j) := fun j ↦
    (Metric.isBounded_closedBall (x := y) (r := q ^ (j + 1))).subset fun _ hx ↦ by
      rw [mem_closedBall, dist_eq_norm]; exact hx.2.2.le
  let r : ℝ := q ^ (2 * (α - (n : ℝ)))
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq
    (mul_neg_of_pos_of_neg two_pos (sub_neg.mpr hαn))
  have hq2_sub_pos : 0 < q ^ 2 - q := by nlinarith
  let C0 : ℝ := ((q ^ 2 - q) ^ (α - (n : ℝ))) / (1 - r)
  have hC0_nn : 0 ≤ C0 := div_nonneg (by positivity) (sub_pos.mpr hr1).le
  let C1 : ℝ := C0 * ((innerRieszCapacity n α A).toReal + 1)
  have hC1_nn : 0 ≤ C1 := mul_nonneg hC0_nn (by positivity)
  have hcompact_bound : ∀ p : ℕ, ∀ M : ℕ,
      ∀ K : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n)),
      (∀ m : Fin (M + 1), IsCompact (K m) ∧ K m ⊆ S (2 * (m : ℕ) + p)) →
      ∑ m : Fin (M + 1), (innerRieszCapacity n α (K m)).toReal ≤
        (1 + 2 * C1) * (innerRieszCapacity n α A).toReal := by
    intro p M K hK
    let ck : Fin (M + 1) → ℝ := fun m ↦ (innerRieszCapacity n α (K m)).toReal
    have hck_nn : ∀ m : Fin (M + 1), 0 ≤ ck m := fun _ ↦ ENNReal.toReal_nonneg
    set SM : ℝ := ∑ m : Fin (M + 1), ck m
    have hSM_nn : 0 ≤ SM := Finset.sum_nonneg fun m _ ↦ hck_nn m
    rcases eq_or_lt_of_le hSM_nn with hSM0 | hSM_pos
    · rw [← hSM0]; exact mul_nonneg (by linarith) ENNReal.toReal_nonneg
    · choose γ hγ_eq hγ_mem hγ_E hγ_cap using fun m : Fin (M + 1) ↦
        isInnerRieszEquilibriumMeasure_of_isBounded hα0 hα2 hαn (hK m).1.isBounded
      have hγ_conc : ∀ m : Fin (M + 1), IsConcentratedOn (γ m) (K m) := fun m ↦ by
        have hc := (hγ_mem m).isConcentratedOn_closure hα0 hαn
        rwa [(hK m).1.isClosed.closure_eq] at hc
      have hγ_univ : ∀ m : Fin (M + 1), γ m univ = ENNReal.ofReal (ck m) := fun m ↦ by
        rw [hγ_cap m, ENNReal.ofReal_toReal (innerRieszCapacity_lt_top_of_isBounded hαn
          (hK m).1.isBounded).ne]
      let νM : Measure (EuclideanSpace ℝ (Fin n)) := ∑ m : Fin (M + 1), γ m
      have hνM_E : IsFiniteRieszEnergy n α νM := by
        have hsum_E : ∀ s : Finset (Fin (M + 1)), IsFiniteRieszEnergy n α (∑ m ∈ s, γ m) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using isFiniteRieszEnergy_zero n α
          | insert a s ha ih =>
              rw [Finset.sum_insert ha]
              exact (hγ_mem a).1.add ih
        exact hsum_E Finset.univ
      have hνM_conc : IsConcentratedOn νM A := by
        rw [isConcentratedOn_iff]
        simp only [νM, measure_finset_sum_apply]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hsub : Aᶜ ⊆ (K m)ᶜ := compl_subset_compl.mpr ((hK m).2.trans inter_subset_left)
        exact measure_mono_null hsub (isConcentratedOn_iff.mp (hγ_conc m))
      have hνM_univ : νM univ = ENNReal.ofReal SM := by
        simp only [νM, measure_finset_sum_apply, SM,
          ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ hck_nn m)]
        exact Finset.sum_congr rfl fun m _ ↦ hγ_univ m
      have hcross : ∀ k m : Fin (M + 1), k < m →
          rieszMutualEnergy n α (γ k) (γ m) ≤
            ENNReal.ofReal (((q ^ 2 - q) ^ (α - (n : ℝ))) * r ^ ((m : ℕ) - (k : ℕ) - 1) *
              ck k * ck m) := by
        intro k m hkm
        rw [rieszMutualEnergy_def]
        have hconc_k : ∀ᵐ x ∂γ k, x ∈ K k := ae_iff.mpr (isConcentratedOn_iff.mp (hγ_conc k))
        have hpot_m : ∀ x ∈ K k,
            rieszPotential n α (γ m) x ≤
              ENNReal.ofReal (((q ^ 2 - q) ^ (α - (n : ℝ))) *
                r ^ ((m : ℕ) - (k : ℕ) - 1) * ck m) := by
          intro x hxK
          have hx_norm : ‖x - y‖ ≤ q ^ (2 * (k : ℕ) + p + 1) := ((hK k).2 hxK).2.2.le
          rw [rieszPotential_def]
          have hconc_m : ∀ᵐ z ∂γ m, z ∈ K m := ae_iff.mpr (isConcentratedOn_iff.mp (hγ_conc m))
          have hker_le : ∀ᵐ z ∂γ m,
              rieszKernel n α x z ≤
                ENNReal.ofReal (((q ^ 2 - q) ^ (α - (n : ℝ))) * r ^ ((m : ℕ) - (k : ℕ) - 1)) := by
            filter_upwards [hconc_m] with z hzK
            have hz_norm : q ^ (2 * (m : ℕ) + p) ≤ ‖z - y‖ := ((hK m).2 hzK).2.1
            have hkm' : (k : ℕ) < (m : ℕ) := hkm
            have hgap_pos : 0 < q ^ (2 * (m : ℕ) + p) - q ^ (2 * (k : ℕ) + p + 1) := by
              have hexp : 2 * (k : ℕ) + p + 1 < 2 * (m : ℕ) + p := by omega
              linarith [pow_lt_pow_right₀ hq hexp]
            have hxz_ge : q ^ (2 * (m : ℕ) + p) - q ^ (2 * (k : ℕ) + p + 1) ≤ ‖x - z‖ := by
              have htri : ‖z - y‖ ≤ ‖z - x‖ + ‖x - y‖ := norm_sub_le_norm_sub_add_norm_sub z x y
              rw [norm_sub_rev z x] at htri
              linarith
            have hxz_ne : x ≠ z := fun h ↦ by rw [h, sub_self, norm_zero] at hxz_ge; linarith
            rw [rieszKernel_of_ne hxz_ne]
            refine ENNReal.ofReal_le_ofReal ?_
            have hstep1 : ‖x - z‖ ^ (α - (n : ℝ)) ≤
                (q ^ (2 * (m : ℕ) + p) - q ^ (2 * (k : ℕ) + p + 1)) ^ (α - (n : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hgap_pos hxz_ge (sub_nonpos.mpr hαn.le)
            have hstep2 : (q ^ 2 - q) * q ^ (2 * ((m : ℕ) - (k : ℕ) - 1)) ≤
                q ^ (2 * (m : ℕ) + p) - q ^ (2 * (k : ℕ) + p + 1) := by
              have hq_ge1 : (1 : ℝ) ≤ q ^ (2 * (k : ℕ) + p) := one_le_pow₀ hq.le
              have hexp_eq :
                  2 * ((m : ℕ) - (k : ℕ) - 1) + (2 * (k : ℕ) + p) = 2 * (m : ℕ) + p - 2 := by
                omega
              calc (q ^ 2 - q) * q ^ (2 * ((m : ℕ) - (k : ℕ) - 1))
                  ≤ (q ^ 2 - q) * q ^ (2 * ((m : ℕ) - (k : ℕ) - 1)) *
                      q ^ (2 * (k : ℕ) + p) :=
                      le_mul_of_one_le_right (by positivity) hq_ge1
                _ ≤ q ^ (2 * (m : ℕ) + p) - q ^ (2 * (k : ℕ) + p + 1) := by
                      have h1 : q ^ (2 * ((m : ℕ) - (k : ℕ) - 1)) * q ^ (2 * (k : ℕ) + p) =
                          q ^ (2 * (m : ℕ) + p - 2) := by
                        rw [← pow_add, hexp_eq]
                      have h2 : q ^ 2 * q ^ (2 * (m : ℕ) + p - 2) = q ^ (2 * (m : ℕ) + p) := by
                        rw [← pow_add]; congr 1; omega
                      have h3 : q * q ^ (2 * (m : ℕ) + p - 2) = q ^ (2 * (m : ℕ) + p - 1) := by
                        rw [← pow_succ']; congr 1; omega
                      have h4 : q ^ (2 * (k : ℕ) + p + 1) ≤ q ^ (2 * (m : ℕ) + p - 1) :=
                        pow_le_pow_right₀ hq.le (by omega)
                      nlinarith
            refine hstep1.trans ((Real.rpow_le_rpow_of_nonpos (by positivity) hstep2
              (sub_nonpos.mpr hαn.le)).trans_eq ?_)
            rw [Real.mul_rpow (by positivity) (by positivity)]
            congr 1
            dsimp only [r]
            rw [← Real.rpow_natCast q, ← Real.rpow_mul hq0.le,
              ← Real.rpow_natCast (q ^ (2 * (α - (n : ℝ)))), ← Real.rpow_mul hq0.le]
            congr 1; push_cast; ring
          calc (∫⁻ z, rieszKernel n α x z ∂γ m)
              ≤ ∫⁻ _, ENNReal.ofReal (((q ^ 2 - q) ^ (α - (n : ℝ))) *
                  r ^ ((m : ℕ) - (k : ℕ) - 1)) ∂γ m :=
                  lintegral_mono_ae hker_le
            _ = ENNReal.ofReal (((q ^ 2 - q) ^ (α - (n : ℝ))) *
                  r ^ ((m : ℕ) - (k : ℕ) - 1)) * γ m univ := by
                  rw [lintegral_const]
            _ = ENNReal.ofReal (((q ^ 2 - q) ^ (α - (n : ℝ))) *
                  r ^ ((m : ℕ) - (k : ℕ) - 1) * ck m) := by
                  rw [hγ_univ m, ← ENNReal.ofReal_mul (by positivity)]
        calc (∫⁻ x, rieszPotential n α (γ m) x ∂γ k)
            ≤ ∫⁻ _, ENNReal.ofReal (((q ^ 2 - q) ^ (α - (n : ℝ))) *
                r ^ ((m : ℕ) - (k : ℕ) - 1) * ck m) ∂γ k := by
                refine lintegral_mono_ae ?_
                filter_upwards [hconc_k] with x hxK
                exact hpot_m x hxK
          _ = ENNReal.ofReal (((q ^ 2 - q) ^ (α - (n : ℝ))) *
                r ^ ((m : ℕ) - (k : ℕ) - 1) * ck m) * γ k univ := by
                rw [lintegral_const]
          _ = ENNReal.ofReal (((q ^ 2 - q) ^ (α - (n : ℝ))) *
                r ^ ((m : ℕ) - (k : ℕ) - 1) * ck k * ck m) := by
                rw [hγ_univ k, ← ENNReal.ofReal_mul (by positivity)]
                congr 1; ring
      have hdiag : ∀ m : Fin (M + 1), rieszEnergy n α (γ m) = ENNReal.ofReal (ck m) := fun m ↦ by
        rw [← hγ_E m, hγ_univ m]
      have h_energy_le : rieszEnergy n α νM ≤ ENNReal.ofReal ((1 + 2 * C1) * SM) := by
        have h_expand : rieszEnergy n α νM =
            ∑ m : Fin (M + 1), ∑ l : Fin (M + 1), rieszMutualEnergy n α (γ m) (γ l) := by
          simp only [rieszEnergy_def, νM]
          rw [rieszMutualEnergy_finset_sum_left, Finset.sum_congr rfl]
          intro m _
          exact rieszMutualEnergy_finset_sum_right n α (γ m) Finset.univ γ
        rw [h_expand]
        have h_term_le : ∀ m : Fin (M + 1), ∀ l : Fin (M + 1),
            rieszMutualEnergy n α (γ m) (γ l) ≤
              ENNReal.ofReal (if m = l then ck m
                else if m < l then ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                  r ^ ((l : ℕ) - (m : ℕ) - 1) * ck m * ck l
                else ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                  r ^ ((m : ℕ) - (l : ℕ) - 1) * ck l * ck m) := by
          intro m l
          have := (hγ_mem m).1.isLocallyFiniteMeasure
          have := (hγ_mem l).1.isLocallyFiniteMeasure
          split_ifs with hml hlt
          · subst hml; rw [← rieszEnergy_def, hdiag m]
          · exact hcross m l hlt
          · rw [rieszMutualEnergy_comm]
            exact hcross l m (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hml))
        refine (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun l _ ↦ h_term_le m l).trans ?_
        have h_inner_ofReal : ∀ m : Fin (M + 1),
            ∑ l : Fin (M + 1),
              ENNReal.ofReal (if m = l then ck m
                else if m < l then ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                  r ^ ((l : ℕ) - (m : ℕ) - 1) * ck m * ck l
                else ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                  r ^ ((m : ℕ) - (l : ℕ) - 1) * ck l * ck m) =
            ENNReal.ofReal (∑ l : Fin (M + 1),
              (if m = l then ck m
                else if m < l then ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                  r ^ ((l : ℕ) - (m : ℕ) - 1) * ck m * ck l
                else ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                  r ^ ((m : ℕ) - (l : ℕ) - 1) * ck l * ck m)) := fun m ↦
          (ENNReal.ofReal_sum_of_nonneg fun l _ ↦ by split_ifs <;> positivity).symm
        simp_rw [h_inner_ofReal]
        rw [← ENNReal.ofReal_sum_of_nonneg]
        · refine ENNReal.ofReal_le_ofReal ?_
          have h_split :
              ∑ m : Fin (M + 1), ∑ l : Fin (M + 1),
                (if m = l then ck m
                  else if m < l then ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                    r ^ ((l : ℕ) - (m : ℕ) - 1) * ck m * ck l
                  else ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                    r ^ ((m : ℕ) - (l : ℕ) - 1) * ck l * ck m) =
              SM + 2 * ∑ m : Fin (M + 1),
                ∑ l ∈ Finset.univ.filter (m < ·),
                  ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                    r ^ ((l : ℕ) - (m : ℕ) - 1) * ck m * ck l := by
            have h1 : ∀ m : Fin (M + 1),
                ∑ l : Fin (M + 1),
                  (if m = l then ck m
                    else if m < l then ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                      r ^ ((l : ℕ) - (m : ℕ) - 1) * ck m * ck l
                    else ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                      r ^ ((m : ℕ) - (l : ℕ) - 1) * ck l * ck m) =
                ck m +
                  (∑ l ∈ Finset.univ.filter (m < ·),
                    ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                      r ^ ((l : ℕ) - (m : ℕ) - 1) * ck m * ck l) +
                  (∑ l ∈ Finset.univ.filter (· < m),
                    ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                      r ^ ((m : ℕ) - (l : ℕ) - 1) * ck l * ck m) := by
              intro m
              rw [← Finset.sum_filter_add_sum_filter_not
                (s := Finset.univ) (p := fun l : Fin (M + 1) ↦ m = l)]
              have hdiag_s : ∑ l ∈ Finset.univ.filter (fun l : Fin (M + 1) ↦ m = l),
                  (if m = l then ck m
                    else if m < l then ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                      r ^ ((l : ℕ) - (m : ℕ) - 1) * ck m * ck l
                    else ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                      r ^ ((m : ℕ) - (l : ℕ) - 1) * ck l * ck m) = ck m := by
                have hfeq : Finset.univ.filter (fun l : Fin (M + 1) ↦ m = l) = {m} := by
                  ext l; simp [eq_comm]
                rw [hfeq, Finset.sum_singleton]; simp only [↓reduceIte]
              rw [hdiag_s]
              have hne_s : ∑ l ∈ Finset.univ.filter (fun l : Fin (M + 1) ↦ ¬ (m = l)),
                  (if m = l then ck m
                    else if m < l then ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                      r ^ ((l : ℕ) - (m : ℕ) - 1) * ck m * ck l
                    else ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                      r ^ ((m : ℕ) - (l : ℕ) - 1) * ck l * ck m) =
                  (∑ l ∈ Finset.univ.filter (m < ·),
                    ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                      r ^ ((l : ℕ) - (m : ℕ) - 1) * ck m * ck l) +
                  (∑ l ∈ Finset.univ.filter (· < m),
                    ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                      r ^ ((m : ℕ) - (l : ℕ) - 1) * ck l * ck m) := by
                rw [← Finset.sum_filter_add_sum_filter_not
                  (s := Finset.univ.filter (fun l : Fin (M + 1) ↦ ¬ (m = l)))
                  (p := fun l ↦ m < l)]
                congr 1
                · have hfeq : (Finset.univ.filter (fun l : Fin (M + 1) ↦ ¬ (m = l))).filter
                      (m < ·) = Finset.univ.filter (m < ·) := by
                    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
                  rw [hfeq]
                  refine Finset.sum_congr rfl fun l hl ↦ ?_
                  have hml := (Finset.mem_filter.mp hl).2
                  simp only [hml.ne, hml, ↓reduceIte]
                · have hfeq : (Finset.univ.filter (fun l : Fin (M + 1) ↦ ¬ (m = l))).filter
                      (fun l ↦ ¬ (m < l)) = Finset.univ.filter (· < m) := by
                    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1),
                      fun h ↦ ⟨h.ne', not_lt.mpr h.le⟩⟩
                  rw [hfeq]
                  refine Finset.sum_congr rfl fun l hl ↦ ?_
                  have hlm := (Finset.mem_filter.mp hl).2
                  simp only [hlm.ne', not_lt.mpr hlm.le, ↓reduceIte]
              rw [hne_s, add_assoc]
            rw [Finset.sum_congr rfl fun m _ ↦ h1 m, Finset.sum_add_distrib, Finset.sum_add_distrib]
            have hswap :
                ∑ m : Fin (M + 1), ∑ l ∈ Finset.univ.filter (· < m),
                  ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                    r ^ ((m : ℕ) - (l : ℕ) - 1) * ck l * ck m =
                ∑ m : Fin (M + 1), ∑ l ∈ Finset.univ.filter (m < ·),
                  ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                    r ^ ((l : ℕ) - (m : ℕ) - 1) * ck m * ck l := by
              simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
            rw [hswap]; dsimp only [SM]; ring
          rw [h_split]
          have hinner_le : ∀ m : Fin (M + 1),
              ∑ l ∈ Finset.univ.filter (m < ·),
                ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                  r ^ ((l : ℕ) - (m : ℕ) - 1) * ck m * ck l ≤ C1 * ck m := by
            intro m
            have hcl_le : ∀ l : Fin (M + 1),
                ck l ≤ (innerRieszCapacity n α A).toReal + 1 := fun l ↦ by
              have hle_a : innerRieszCapacity n α (K l) ≤ innerRieszCapacity n α A :=
                innerRieszCapacity_mono ((hK l).2.trans inter_subset_left)
              calc ck l = (innerRieszCapacity n α (K l)).toReal := rfl
                _ ≤ (innerRieszCapacity n α A).toReal :=
                    (ENNReal.toReal_le_toReal
                      (innerRieszCapacity_lt_top_of_isBounded hαn (hK l).1.isBounded).ne
                      hA.ne).mpr hle_a
                _ ≤ (innerRieszCapacity n α A).toReal + 1 := le_add_of_nonneg_right zero_le_one
            have h_geom : ∑ l ∈ Finset.univ.filter (m < ·),
                ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                  r ^ ((l : ℕ) - (m : ℕ) - 1) * ck m ≤ C0 * ck m := by
              have h_reidx : ∑ l ∈ Finset.univ.filter (m < ·),
                  r ^ ((l : ℕ) - (m : ℕ) - 1) ≤ ∑ d ∈ Finset.range (M + 1), r ^ d := by
                rw [← Finset.sum_image]
                · refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_)
                    (fun _ _ _ ↦ by positivity)
                  rcases Finset.mem_image.mp hd with ⟨l, _, rfl⟩
                  exact Finset.mem_range.mpr (by omega)
                · intro l₁ hl₁ l₂ hl₂ heq
                  dsimp only at heq
                  have h1 : (m : ℕ) < (l₁ : ℕ) := (Finset.mem_filter.mp hl₁).2
                  have h2 : (m : ℕ) < (l₂ : ℕ) := (Finset.mem_filter.mp hl₂).2
                  exact Fin.ext (by omega)
              have h_geom_sum : ∑ d ∈ Finset.range (M + 1), r ^ d ≤ (1 - r)⁻¹ := by
                rw [geom_sum_eq hr1.ne]
                have hden : 0 < 1 - r := sub_pos.mpr hr1
                rw [div_le_iff_of_neg (sub_neg.mpr hr1)]
                have hneg : r - 1 = -(1 - r) := by ring
                rw [hneg, mul_neg, inv_mul_cancel₀ hden.ne']
                linarith [pow_nonneg hr0.le (M + 1)]
              calc ∑ l ∈ Finset.univ.filter (m < ·),
                    ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                      r ^ ((l : ℕ) - (m : ℕ) - 1) * ck m
                  = ((q ^ 2 - q) ^ (α - (n : ℝ))) * ck m *
                      ∑ l ∈ Finset.univ.filter (m < ·), r ^ ((l : ℕ) - (m : ℕ) - 1) := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
                _ ≤ ((q ^ 2 - q) ^ (α - (n : ℝ))) * ck m * (1 - r)⁻¹ :=
                      mul_le_mul_of_nonneg_left (h_reidx.trans h_geom_sum) (by positivity)
                _ = C0 * ck m := by dsimp only [C0]; rw [div_eq_mul_inv]; ring
            calc ∑ l ∈ Finset.univ.filter (m < ·),
                  ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                    r ^ ((l : ℕ) - (m : ℕ) - 1) * ck m * ck l
                ≤ ∑ l ∈ Finset.univ.filter (m < ·),
                    ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                      r ^ ((l : ℕ) - (m : ℕ) - 1) * ck m *
                      ((innerRieszCapacity n α A).toReal + 1) := by
                    refine Finset.sum_le_sum fun l _ ↦ ?_
                    exact mul_le_mul_of_nonneg_left (hcl_le l) (by positivity)
              _ ≤ C0 * ck m * ((innerRieszCapacity n α A).toReal + 1) := by
                    rw [← Finset.sum_mul]
                    exact mul_le_mul_of_nonneg_right h_geom (by positivity)
              _ = C1 * ck m := by dsimp only [C1]; ring
          have hsum_inner : ∑ m : Fin (M + 1),
              ∑ l ∈ Finset.univ.filter (m < ·),
                ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                  r ^ ((l : ℕ) - (m : ℕ) - 1) * ck m * ck l ≤ C1 * SM := by
            calc ∑ m : Fin (M + 1), ∑ l ∈ Finset.univ.filter (m < ·),
                  ((q ^ 2 - q) ^ (α - (n : ℝ))) *
                    r ^ ((l : ℕ) - (m : ℕ) - 1) * ck m * ck l
                ≤ ∑ m : Fin (M + 1), C1 * ck m := Finset.sum_le_sum fun m _ ↦ hinner_le m
              _ = C1 * SM := by rw [← Finset.mul_sum]
          nlinarith
        · intro m _; exact Finset.sum_nonneg fun l _ ↦ by split_ifs <;> positivity
      let aInv : ℝ≥0∞ := (ENNReal.ofReal SM)⁻¹
      have haInv_top : aInv ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hSM_pos).ne'
      let ν1 : Measure (EuclideanSpace ℝ (Fin n)) := aInv • νM
      have hν1_E : IsFiniteRieszEnergy n α ν1 := hνM_E.smul haInv_top
      have hν1_conc : IsConcentratedOn ν1 A := by
        rw [isConcentratedOn_iff] at hνM_conc ⊢
        simp [ν1, hνM_conc]
      have hν1_univ : ν1 univ = 1 := by
        simp only [ν1, _root_.smul_apply, smul_eq_mul, hνM_univ, aInv]
        exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hSM_pos).ne' ENNReal.ofReal_ne_top
      have hcap_ge : (rieszEnergy n α ν1)⁻¹ ≤ innerRieszCapacity n α A := by
        rw [innerRieszCapacity_def]
        exact le_iSup_of_le ν1 (le_iSup_of_le hν1_E (le_iSup_of_le hν1_conc
          (le_iSup_of_le hν1_univ le_rfl)))
      have hν1_E_le : rieszEnergy n α ν1 ≤ ENNReal.ofReal ((1 + 2 * C1) / SM) := by
        have h1 : rieszEnergy n α ν1 = (aInv * aInv) * rieszEnergy n α νM := by
          simp only [ν1, rieszEnergy_def, rieszMutualEnergy_smul_left,
            rieszMutualEnergy_smul_right, mul_assoc]
        rw [h1]
        calc (aInv * aInv) * rieszEnergy n α νM
            ≤ (aInv * aInv) * ENNReal.ofReal ((1 + 2 * C1) * SM) :=
                mul_le_mul_of_nonneg_left h_energy_le zero_le
          _ = ENNReal.ofReal ((1 + 2 * C1) / SM) := by
                have h_sm_pos : 0 < (1 + 2 * C1) * SM := mul_pos (by linarith) hSM_pos
                have h_id : (1 + 2 * C1) * SM = SM * (SM * ((1 + 2 * C1) / SM)) := by
                  field_simp [hSM_pos.ne']
                rw [h_id, ENNReal.ofReal_mul hSM_pos.le, ENNReal.ofReal_mul hSM_pos.le]
                dsimp only [aInv]
                rw [mul_assoc, ← mul_assoc (ENNReal.ofReal SM)⁻¹ (ENNReal.ofReal SM),
                  ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hSM_pos).ne' ENNReal.ofReal_ne_top,
                  one_mul, ← mul_assoc,
                  ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hSM_pos).ne' ENNReal.ofReal_ne_top,
                  one_mul]
      have h_le_cap : ENNReal.ofReal (SM / (1 + 2 * C1)) ≤ innerRieszCapacity n α A := by
        have hpos_den : 0 < 1 + 2 * C1 := by linarith
        have h_inv_eq : (ENNReal.ofReal ((1 + 2 * C1) / SM))⁻¹ =
            ENNReal.ofReal (SM / (1 + 2 * C1)) := by
          rw [← ENNReal.ofReal_inv_of_pos (div_pos hpos_den hSM_pos), inv_div]
        rw [← h_inv_eq]
        exact (ENNReal.inv_le_inv.mpr hν1_E_le).trans hcap_ge
      have h_real := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hA.ne).mpr h_le_cap
      rw [ENNReal.toReal_ofReal (div_nonneg hSM_pos.le (by linarith))] at h_real
      exact ((div_le_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * C1)).mp h_real).trans_eq (mul_comm _ _)
  have hparity_bound : ∀ p : ℕ, ∀ M : ℕ,
      ∑ m ∈ Finset.range (M + 1), c (2 * m + p) ≤
        (1 + 2 * C1) * (innerRieszCapacity n α A).toReal := by
    intro p M
    have h_fin_eq : ∑ m ∈ Finset.range (M + 1), c (2 * m + p) =
        ∑ m : Fin (M + 1), c (2 * (m : ℕ) + p) :=
      (Fin.sum_univ_eq_sum_range (fun m ↦ c (2 * m + p)) (M + 1)).symm
    rw [h_fin_eq]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := δ / ((M + 1 : ℕ) : ℝ)
    have hε : 0 < ε := div_pos hδ (by positivity)
    have hex_K : ∀ m : Fin (M + 1), ∃ Km : Set (EuclideanSpace ℝ (Fin n)),
        IsCompact Km ∧ Km ⊆ S (2 * (m : ℕ) + p) ∧
          c (2 * (m : ℕ) + p) - ε ≤ (innerRieszCapacity n α Km).toReal := by
      intro m
      rcases eq_or_lt_of_le (hc_nn (2 * (m : ℕ) + p)) with h0 | hpos
      · refine ⟨∅, isCompact_empty, empty_subset _, ?_⟩
        rw [← h0]
        simp only [zero_sub, innerRieszCapacity_empty, ENNReal.toReal_zero, Left.neg_nonpos_iff]
        exact hε.le
      · set ε' : ℝ := min (ε / 2) (c (2 * (m : ℕ) + p) / 2)
        have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos hpos)
        have hε'_lt : ε' < c (2 * (m : ℕ) + p) :=
          (min_le_right _ _).trans_lt (half_lt_self hpos)
        have h_lt_S : innerRieszCapacity n α (S (2 * (m : ℕ) + p)) < ⊤ :=
          innerRieszCapacity_lt_top_of_isBounded hαn (hS_bdd (2 * (m : ℕ) + p))
        have hlt_enn : ENNReal.ofReal (c (2 * (m : ℕ) + p) - ε') <
            innerRieszCapacity n α (S (2 * (m : ℕ) + p)) := by
          rw [← ENNReal.ofReal_toReal h_lt_S.ne]
          exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (sub_lt_self _ hε'_pos)
        rw [innerRieszCapacity_eq_iSup_isCompact (S (2 * (m : ℕ) + p))] at hlt_enn
        obtain ⟨Km, hKm_c, hKm_sub, hKm_gt⟩ := by simpa only [lt_iSup_iff] using hlt_enn
        have hKm_lt : innerRieszCapacity n α Km < ⊤ :=
          innerRieszCapacity_lt_top_of_isBounded hαn hKm_c.isBounded
        have h_real_le := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hKm_lt.ne).mpr hKm_gt.le
        rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hε'_lt.le)] at h_real_le
        refine ⟨Km, hKm_c, hKm_sub, ?_⟩
        have hε'_le : ε' ≤ ε := (min_le_left _ _).trans (half_le_self hε.le)
        linarith
    choose K hKc hKsub hKle using hex_K
    have hsum_le : ∑ m : Fin (M + 1), c (2 * (m : ℕ) + p) ≤
        (∑ m : Fin (M + 1), (innerRieszCapacity n α (K m)).toReal) + δ := by
      calc ∑ m : Fin (M + 1), c (2 * (m : ℕ) + p)
          ≤ ∑ m : Fin (M + 1), ((innerRieszCapacity n α (K m)).toReal + ε) :=
              Finset.sum_le_sum fun m _ ↦ by linarith [hKle m]
        _ = (∑ m : Fin (M + 1), (innerRieszCapacity n α (K m)).toReal) +
              ∑ _ : Fin (M + 1), ε := Finset.sum_add_distrib
        _ = (∑ m : Fin (M + 1), (innerRieszCapacity n α (K m)).toReal) + δ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ε]
              congr 1; field_simp
    exact hsum_le.trans (add_le_add_left (hcompact_bound p M K fun m ↦ ⟨hKc m, hKsub m⟩) δ)
  have h_even_odd : ∀ M : ℕ,
      ∑ j ∈ Finset.range (2 * M + 2), c j =
        (∑ m ∈ Finset.range (M + 1), c (2 * m)) +
          (∑ m ∈ Finset.range (M + 1), c (2 * m + 1)) := by
    intro M
    induction M with
    | zero => simp [Finset.sum_range_succ]
    | succ M ih =>
        have h2M : 2 * (M + 1) + 2 = (2 * M + 2) + 1 + 1 := by omega
        rw [h2M, Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ _ (M + 1), Finset.sum_range_succ _ (M + 1)]
        have he1 : 2 * M + 2 = 2 * (M + 1) := by omega
        have he2 : 2 * M + 2 + 1 = 2 * (M + 1) + 1 := by omega
        rw [he1, he2]; ring
  change Summable c
  refine summable_of_sum_range_le (c := 2 * (1 + 2 * C1) * (innerRieszCapacity n α A).toReal)
    hc_nn fun N ↦ ?_
  calc ∑ j ∈ Finset.range N, c j
      ≤ ∑ j ∈ Finset.range (2 * N + 2), c j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ ↦ hc_nn _)
    _ = (∑ m ∈ Finset.range (N + 1), c (2 * m)) +
          (∑ m ∈ Finset.range (N + 1), c (2 * m + 1)) := h_even_odd N
    _ ≤ (1 + 2 * C1) * (innerRieszCapacity n α A).toReal +
          (1 + 2 * C1) * (innerRieszCapacity n α A).toReal :=
          add_le_add (hparity_bound 0 N) (hparity_bound 1 N)
    _ = 2 * (1 + 2 * C1) * (innerRieszCapacity n α A).toReal := by ring

/-- **Theorem 4.5**: For arbitrary $A \subseteq \mathbb{R}^n$
($0 < \alpha \le 2$, $\alpha < n$), the following are equivalent:
- `(i₁)` $c_\alpha(A) < \infty$;
- `(ii₁)` $\sum_{j \in \mathbb{N}} c_\alpha(A_j) < \infty$ for every (equivalently, some)
  $y \in \mathbb{R}^n$ and $q > 1$, where $A_j = A \cap \{x : q^j \le \|x - y\| < q^{j+1}\}$;
- `(iii₁)` $\varepsilon_y^{A_y^*} \in \mathcal{E}^+_\alpha$ for every (equivalently, some)
  $y \in \mathbb{R}^n$. -/
theorem finiteCapacity_tfae {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    List.TFAE [
      innerRieszCapacity n α A < ⊤,
      ∀ y : EuclideanSpace ℝ (Fin n), ∀ q : ℝ, 1 < q →
        Summable (fun j : ℕ ↦
          (innerRieszCapacity n α
            (A ∩ {x | q ^ j ≤ ‖x - y‖ ∧ ‖x - y‖ < q ^ (j + 1)})).toReal),
      ∀ y : EuclideanSpace ℝ (Fin n),
        IsFiniteRieszEnergy n α (innerHarmonicMeasure n α (invertedSet y A) y)
    ] := by
  tfae_have 1 → 2 := fun hA y q hq ↦
    summable_shell_capacity_of_innerRieszCapacity_lt_top hα0 hα2 hαn hq y A hA
  tfae_have 2 → 1 := by
    intro h2
    have hsum := h2 0 2 (by norm_num)
    let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦
      if j = 0 then {x | ‖x - 0‖ < 1}
      else {x | (2 : ℝ) ^ (j - 1) ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ j}
    have hB_meas : ∀ j : ℕ, MeasurableSet (B j) := fun j ↦ by
      dsimp only [B]; split_ifs
      · exact (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
          continuous_const).measurableSet
      · exact (isClosed_le continuous_const
          (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet.inter
          ((isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
            continuous_const).measurableSet)
    have hcov : A ⊆ ⋃ j : ℕ, A ∩ B j := by
      intro x hxA
      by_cases hlt1 : ‖x - 0‖ < 1
      · refine mem_iUnion.mpr ⟨0, hxA, ?_⟩
        simpa [B] using hlt1
      · push Not at hlt1
        obtain ⟨k, hk⟩ := exists_nat_gt ‖x - 0‖
        have hk_pow : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
          exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
            (Nat.lt_two_pow_self (n := k + 1)).le
        have hex : ∃ m : ℕ, ‖x - 0‖ < (2 : ℝ) ^ (m + 1) := ⟨k, hk.trans hk_pow⟩
        classical
        let m₀ := Nat.find hex
        refine mem_iUnion.mpr ⟨m₀ + 1, hxA, ?_⟩
        simp only [B, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        refine ⟨?_, Nat.find_spec hex⟩
        rcases eq_or_ne m₀ 0 with hm0 | hm0
        · simpa [hm0] using hlt1
        · have hnot := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm0) zero_lt_one)
          rw [show m₀ - 1 + 1 = m₀ by omega] at hnot
          exact not_lt.mp hnot
    have hsubadd := innerRieszCapacity_iUnion_inter_borel_le_tsum hα0 hαn A B hB_meas
    have hB0_lt : innerRieszCapacity n α (A ∩ B 0) < ⊤ :=
      innerRieszCapacity_lt_top_of_isBounded hαn
        ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 1)).subset
          fun _ hx ↦ by rw [mem_closedBall, dist_eq_norm]; simp [B] at hx; simpa using hx.2.le)
    have hBj_lt : ∀ j : ℕ, innerRieszCapacity n α (A ∩ B (j + 1)) < ⊤ := fun j ↦
      innerRieszCapacity_lt_top_of_isBounded hαn
        ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
          (r := (2 : ℝ) ^ (j + 1))).subset fun _ hx ↦ by
            rw [mem_closedBall, dist_eq_norm]; simp [B] at hx; simpa using hx.2.2.le)
    have htail_eq : (∑' j : ℕ, innerRieszCapacity n α (A ∩ B (j + 1))) =
        ENNReal.ofReal (∑' j : ℕ, (innerRieszCapacity n α (A ∩ B (j + 1))).toReal) := by
      have hcongr : (fun j : ℕ ↦ innerRieszCapacity n α (A ∩ B (j + 1))) =
          fun j : ℕ ↦ ENNReal.ofReal (innerRieszCapacity n α (A ∩ B (j + 1))).toReal :=
        funext fun j ↦ (ENNReal.ofReal_toReal (hBj_lt j).ne).symm
      rw [hcongr]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsum).symm
    have htsum_le : ∑' j : ℕ, innerRieszCapacity n α (A ∩ B j) ≤
        innerRieszCapacity n α (A ∩ B 0) +
          ENNReal.ofReal (∑' j : ℕ, (innerRieszCapacity n α (A ∩ B (j + 1))).toReal) := by
      rw [← htail_eq, tsum_eq_iSup_sum]
      refine iSup_le fun s ↦ ?_
      have hsub : ∑ j ∈ s, innerRieszCapacity n α (A ∩ B j) ≤
          innerRieszCapacity n α (A ∩ B 0) +
            ∑ j ∈ s.erase 0, innerRieszCapacity n α (A ∩ B j) := by
        by_cases h0 : (0 : ℕ) ∈ s
        · rw [← Finset.add_sum_erase s _ h0]
        · rw [Finset.erase_eq_of_notMem h0]; exact le_add_of_nonneg_left zero_le
      refine hsub.trans (add_le_add_right ?_ _)
      have hinj : ∑ j ∈ s.erase 0, innerRieszCapacity n α (A ∩ B j) ≤
          ∑ k ∈ (s.erase 0).image (· - 1), innerRieszCapacity n α (A ∩ B (k + 1)) := by
        rw [Finset.sum_image]
        · refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
        · intro a ha b hb hab
          have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
          have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
          dsimp only at hab; omega
      exact hinj.trans (sum_le_tsum _)
    exact ((innerRieszCapacity_mono hcov).trans (hsubadd.trans htsum_le)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hB0_lt, ENNReal.ofReal_lt_top⟩)
  tfae_have 1 → 3 := by
    intro hA y
    have h2pos : (0 : ℝ) < 2 := by norm_num
    let r2 : ℝ := (2 : ℝ) ^ (-((n : ℝ) - α))
    have hr2_0 : 0 < r2 := by positivity
    have hr2_1 : r2 < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (sub_pos.mpr hαn))
    have hwiener : Summable (fun j : ℕ ↦
        (innerRieszCapacity n α
          (A ∩ {x | (2 : ℝ) ^ j ≤ ‖x - y‖ ∧ ‖x - y‖ < (2 : ℝ) ^ (j + 1)})).toReal /
          (2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) - α))) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg ENNReal.toReal_nonneg (by positivity))
        (fun j ↦ ?_) ((summable_geometric_of_lt_one hr2_0.le hr2_1).mul_left
          (innerRieszCapacity n α A).toReal)
      have hcap_le : (innerRieszCapacity n α
          (A ∩ {x | (2 : ℝ) ^ j ≤ ‖x - y‖ ∧ ‖x - y‖ < (2 : ℝ) ^ (j + 1)})).toReal ≤
          (innerRieszCapacity n α A).toReal :=
        (ENNReal.toReal_le_toReal
          (innerRieszCapacity_lt_top_of_isBounded hαn
            ((Metric.isBounded_closedBall (x := y) (r := (2 : ℝ) ^ (j + 1))).subset
              fun _ hx ↦ by rw [mem_closedBall, dist_eq_norm]; exact hx.2.2.le)).ne
          hA.ne).mpr (innerRieszCapacity_mono inter_subset_left)
      have hr2_pow : r2 ^ j = (2 : ℝ) ^ (-((j : ℝ) * ((n : ℝ) - α))) := by
        dsimp only [r2]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((n : ℝ) - α))), ← Real.rpow_mul h2pos.le]
        congr 1; ring
      rw [div_eq_mul_inv, ← Real.rpow_neg h2pos.le, ← hr2_pow]
      exact mul_le_mul_of_nonneg_right hcap_le (by positivity)
    have hnreg : ¬ IsInnerRieszRegular n α (invertedSet y A) y :=
      (not_isInnerRieszRegular_invertedSet_iff_summable hα0 hα2 hαn (by norm_num) y A).mpr hwiener
    have hthin : IsInnerRieszThinAtInfinity n α A :=
      (isInnerRieszThinAtInfinity_iff_exists_not_isInnerRieszRegular hα0 hα2 hαn A).mpr ⟨y, hnreg⟩
    obtain ⟨hγ_eq, _⟩ := kelvinTransform_innerHarmonicMeasure_isEquilibrium hα0 hα2 hαn A y hnreg
    have hvag := tendstoVaguely_innerRieszEquilibriumMeasure_compact hα0 hα2 hαn hγ_eq
    have hne : Nonempty {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A} :=
      ⟨⟨∅, isCompact_empty, empty_subset _⟩⟩
    have hdir : IsDirectedOrder {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A} :=
      ⟨fun K₁ K₂ ↦ ⟨⟨K₁.1 ∪ K₂.1, K₁.2.1.union K₂.2.1, union_subset K₁.2.2 K₂.2.2⟩,
        subset_union_left, subset_union_right⟩⟩
    have : ∀ K : {K : Set (EuclideanSpace ℝ (Fin n)) // IsCompact K ∧ K ⊆ A},
        IsLocallyFiniteMeasure (innerRieszEquilibriumMeasure n α K.1) := fun K ↦ by
      obtain ⟨γK, hγK_eq, _, _, _⟩ :=
        isInnerRieszEquilibriumMeasure_of_isBounded hα0 hα2 hαn K.2.1.isBounded
      exact (isInnerRieszEquilibriumMeasure_innerRieszEquilibriumMeasure
        ⟨γK, hγK_eq⟩).isRieszAdmissible.isLocallyFiniteMeasure
    have : IsLocallyFiniteMeasure
        (kelvinTransform α y (innerHarmonicMeasure n α (invertedSet y A) y)) :=
      hγ_eq.isRieszAdmissible.isLocallyFiniteMeasure
    have hγ_E_le :
        rieszEnergy n α (innerRieszEquilibriumMeasure n α A) ≤ innerRieszCapacity n α A := by
      rw [innerRieszEquilibriumMeasure_of_exists hα0 hα2 hαn hγ_eq]
      refine (rieszEnergy_le_liminf_of_tendstoVaguely (α := α) hvag).trans ?_
      refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
      obtain ⟨K, hK⟩ := hb.exists
      refine hK.trans ?_
      obtain ⟨γK, hγK_eq, _, hγK_E, hγK_cap⟩ :=
        isInnerRieszEquilibriumMeasure_of_isBounded hα0 hα2 hαn K.2.1.isBounded
      rw [innerRieszEquilibriumMeasure_of_exists hα0 hα2 hαn hγK_eq, ← hγK_E, hγK_cap]
      exact innerRieszCapacity_mono K.2.2
    have hγ_E : IsFiniteRieszEnergy n α (innerRieszEquilibriumMeasure n α A) :=
      ⟨(isInnerRieszEquilibriumMeasure_innerRieszEquilibriumMeasure
        ⟨_, hγ_eq⟩).isRieszAdmissible.isLocallyFiniteMeasure, hγ_E_le.trans_lt hA⟩
    rw [← kelvinTransform_innerRieszEquilibriumMeasure hα0 hα2 hαn A hthin y]
    exact hγ_E.kelvinTransform hα0 hαn y
  tfae_have 3 → 1 := by
    intro h3
    have hε_E := h3 0
    have hnreg := (isInnerRieszCapacityAbsCont_innerHarmonicMeasure_iff hα0 hα2 hαn _ 0).mp
      hε_E.isInnerRieszCapacityAbsCont
    obtain ⟨hγ_eq, _⟩ := kelvinTransform_innerHarmonicMeasure_isEquilibrium hα0 hα2 hαn A 0 hnreg
    let γ0 := kelvinTransform α 0 (innerHarmonicMeasure n α (invertedSet 0 A) 0)
    have hγ_E : IsFiniteRieszEnergy n α γ0 := hε_E.kelvinTransform hα0 hαn 0
    rw [innerRieszCapacity_def]
    refine lt_of_le_of_lt
      (iSup_le fun μ ↦ iSup_le fun hμ_E ↦ iSup_le fun hμ_conc ↦ iSup_le fun hμ_1 ↦ ?_)
      hγ_E.rieszEnergy_lt_top
    have hae_A : ∀ᵐ x ∂μ, x ∈ A := ae_iff.mpr (isConcentratedOn_iff.mp hμ_conc)
    have hA_nm : NullMeasurableSet A μ :=
      NullMeasurableSet.of_compl (NullMeasurableSet.of_null (isConcentratedOn_iff.mp hμ_conc))
    have hP_meas : MeasurableSet {x | ¬ (1 ≤ rieszPotential n α γ0 x)} := by
      have heq : {x | ¬ (1 ≤ rieszPotential n α γ0 x)} = {x | rieszPotential n α γ0 x < 1} := by
        ext x; simp
      rw [heq]
      exact measurableSet_lt (measurable_rieszPotential n α γ0) measurable_const
    have hae1 : ∀ᵐ x ∂μ, 1 ≤ rieszPotential n α γ0 x := by
      have hae_imp := ae_of_nearlyEverywhereOn hγ_eq.nearlyEverywhereOn hμ_E
        (hA_nm.inter hP_meas.nullMeasurableSet)
      filter_upwards [hae_A, hae_imp] with x hxA hP using hP hxA
    have hmut_ge1 : 1 ≤ rieszMutualEnergy n α μ γ0 := by
      calc (1 : ℝ≥0∞) = μ univ := hμ_1.symm
        _ = ∫⁻ _ : EuclideanSpace ℝ (Fin n), 1 ∂μ := by simp
        _ ≤ ∫⁻ x, rieszPotential n α γ0 x ∂μ := lintegral_mono_ae hae1
        _ = rieszMutualEnergy n α μ γ0 := (rieszMutualEnergy_def n α μ γ0).symm
    have h1_le_prod : (1 : ℝ≥0∞) ≤ rieszEnergy n α μ * rieszEnergy n α γ0 := by
      calc (1 : ℝ≥0∞) = 1 ^ 2 := by norm_num
        _ ≤ rieszMutualEnergy n α μ γ0 ^ 2 := pow_le_pow_left' hmut_ge1 2
        _ ≤ rieszEnergy n α μ * rieszEnergy n α γ0 := rieszMutualEnergy_sq_le hαn hμ_E hγ_E
    rcases eq_or_ne (rieszEnergy n α μ) 0 with hE0 | hE0
    · rw [hE0] at h1_le_prod; simp at h1_le_prod
    · rcases eq_or_ne (rieszEnergy n α μ) ⊤ with hEtop | hEtop
      · simp [hEtop]
      · calc (rieszEnergy n α μ)⁻¹ = (rieszEnergy n α μ)⁻¹ * 1 := (mul_one _).symm
          _ ≤ (rieszEnergy n α μ)⁻¹ * (rieszEnergy n α μ * rieszEnergy n α γ0) :=
              mul_le_mul_of_nonneg_left h1_le_prod zero_le
          _ = rieszEnergy n α γ0 := by rw [← mul_assoc, ENNReal.inv_mul_cancel hE0 hEtop, one_mul]
  tfae_finish

/-- **Corollary 4.6(a)**: If $A \subseteq \mathbb{R}^n$ is not inner
$\alpha$-thin at infinity, then necessarily $c_\alpha(A) = \infty$. -/
theorem innerRieszCapacity_eq_top_of_not_isInnerRieszThinAtInfinity {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : ¬ IsInnerRieszThinAtInfinity n α A) :
    innerRieszCapacity n α A = ⊤ := by
  by_contra hlt
  have hlt' : innerRieszCapacity n α A < ⊤ := lt_top_iff_ne_top.mpr hlt
  have h3 := ((finiteCapacity_tfae hα0 hα2 hαn A).out 1 3 rfl rfl).mp hlt'
  exact hA fun y ↦ (isInnerRieszCapacityAbsCont_innerHarmonicMeasure_iff hα0 hα2 hαn _ y).mp
    (h3 y).isInnerRieszCapacityAbsCont

end Papers.arxiv_2202_12418
