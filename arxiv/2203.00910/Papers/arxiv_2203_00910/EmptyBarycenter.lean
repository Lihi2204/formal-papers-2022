module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raoul Müller, Anita Schöbel, Dominic
   Schuhmacher, "Location problems with cutoff", arXiv:2203.00910 (v1),
   https://arxiv.org/abs/2203.00910. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2203_00910.FamilyObjectives

import Papers.arxiv_2203_00910.MetricSpaces

/-!
# Comparing $\mathrm{Bar}_C$ with $\mathrm{Bar}_{C,\alpha}$ and Cluster Subproblems

This module formalizes Sections 5, 7, and 8.1 of `arXiv:2203.00910v1`, analyzing when the empty
barycenter $\emptyset$ (`none : Option X`) is or cannot be optimal for
$\mathrm{Bar}_{C,\alpha}(\mathcal{A})$:

* Lemma 19: $\emptyset \in \mathcal{X}_{C,\alpha}^*(\mathcal{A})$
  whenever no closed ball of radius $C^{1/q}$ contains more than $(1 - \alpha) |\mathcal{A}|$
  points.
* Lemma 21: $\emptyset \notin \mathcal{X}_{C,\alpha}^*(\mathcal{A})$
  whenever $\alpha > \frac{n - 1}{n}$.
* Definition 22 (`MSS_Location_problems.tex:L984`) and Lemma 23 (`MSS_Location_problems.tex:L995`):
  mean pairwise cutoff distance $\mathrm{mpd}(\mathcal{A})$, normalized $\mathrm{mpd}_C$,
  upper-triangular symmetry identity, and bounds $0 \le \mathrm{mpd}(\mathcal{A}) \le C$ and
  $0 \le \mathrm{mpd}(\mathcal{A}) \le \mathrm{diam}(\mathcal{A})^q$.
* Lemma 24 and Corollary 25 (`MSS_Location_problems.tex:L1022`):
  $\emptyset \notin \mathcal{X}_{C,\alpha}^*(\mathcal{A})$ when
  $\alpha > \mathrm{mpd}_C(\mathcal{A}) \frac{n - 1}{n}$ or
  $\alpha > \frac{\mathrm{diam}(\mathcal{A})^q}{C} \frac{n - 1}{n}$.
* Lemma 26 and post-Lemma 26 Remark: small-$\alpha$ optimality of
  $\emptyset$ (with the $q$-th root threshold $\mathrm{diam}(\mathcal{A}) \ge 2 C^{1/q}$,
  specializing literally to $2 C$ for $q = 1$).
* Lemma 27: sharp repair for the exact feasible range
  $0 < \varepsilon \le \frac{1}{2} C$, constructing a pairwise-distinct finite set
  $\mathcal{A} \subseteq E$ in any nontrivial real normed space (including $\mathbb{R}^k$ for all
  $k \ge 1$) with $\mathrm{mpd}(\mathcal{A}) = \frac{1}{2} C + \varepsilon$ and
  $f_{C, 1/2}(\emptyset, \mathcal{A}) < f_{C, 1/2}(x, \mathcal{A})$ for all $x \in E$ (paired with
  the $\varepsilon > \frac{1}{2} C$ impossibility proof in `Counterexamples.lean`).
* Example 6: $\mathrm{mpd}(\mathcal{A}) = C - \varepsilon$ arbitrarily
  close to $C$ with $\emptyset \notin \mathcal{X}_{C,\alpha}^*$ for $\alpha \ge 1/2$.
* Sections 7 and 8.1: point-pattern cluster subproblem Eq. (10)
  (`MSS_Location_problems.tex:L1328`) with virtual points $\aleph$ and monotone active-set
  heuristic descent.
-/

public section

open Finset Metric Set

namespace Papers.arxiv_2203_00910

/-! ### 1. Ball-Density Sufficiency and Large-$\alpha$ Exclusion (Lemmas 19 and 21) -/

section DensityAndAlpha

variable {X : Type*} [MetricSpace X]

/-- Lemma 19: the empty barycenter (`none`) is an optimal solution to
$\mathrm{Bar}_{C,\alpha}(\mathcal{A})$ ($q > 0$, $C \ge 0$) if no closed ball of radius $C^{1/q}$
contains more than $(1 - \alpha) |\mathcal{A}|$ points of $\mathcal{A}$. -/
theorem none_mem_emptyOptSol_of_forall_card_closedBall_le {q C α : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    {A : Finset X}
    (hball : ∀ x : X,
      (((A : Set X) ∩ closedBall x (C ^ (1 / q))).ncard : ℝ) ≤ (1 - α) * A.card) :
    none ∈ emptyOptSol q C α A := by
  classical
  rw [mem_emptyOptSol_iff]
  rintro (_ | x)
  · exact le_rfl
  · rw [emptyObj_none, emptyObj_some]
    have hact_eq : (activePts q C A x : Set X) = (A : Set X) ∩ closedBall x (C ^ (1 / q)) := by
      ext a
      simp only [Finset.mem_coe, mem_activePts_iff, mem_inter_iff, mem_closedBall, dist_comm a x,
        dist_rpow_le_iff hq hC x a]
    have hact_le : ((activePts q C A x).card : ℝ) ≤ (1 - α) * A.card := by
      have hc : (activePts q C A x).card = ((A : Set X) ∩ closedBall x (C ^ (1 / q))).ncard := by
        rw [← Set.ncard_coe_finset, hact_eq]
      rw [hc]
      exact hball x
    have hsum_card : ((activePts q C A x).card : ℝ) + (constPts q C A x).card = A.card := by
      exact_mod_cast card_activePts_add_card_constPts q C A x
    have hconst_ge : α * A.card ≤ (constPts q C A x).card := by linarith
    calc
      (A.card : ℝ) * (α * C) = C * (α * A.card) := by ring
      _ ≤ C * (constPts q C A x).card := mul_le_mul_of_nonneg_left hconst_ge hC
      _ ≤ cutoffObj q C A x := mul_card_constPts_le_cutoffObj q C A x

/-- Lemma 21: if $q > 0$, $C > 0$, $\mathcal{A}$ is nonempty, and
$\alpha > \frac{|\mathcal{A}| - 1}{|\mathcal{A}|}$, then the empty barycenter (`none`) is never an
optimal solution to $\mathrm{Bar}_{C,\alpha}(\mathcal{A})$. -/
theorem none_not_mem_emptyOptSol_of_pred_div_lt {q C α : ℝ} (hq : 0 < q) (hC : 0 < C)
    {A : Finset X} (hA : A.Nonempty) (hα : ((A.card : ℝ) - 1) / A.card < α) :
    none ∉ emptyOptSol q C α A := by
  intro hnone
  obtain ⟨a, ha⟩ := hA
  have hn_pos : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr ⟨a, ha⟩
  have hmul : (A.card : ℝ) - 1 < α * A.card := (div_lt_iff₀ hn_pos).mp hα
  have hlt : emptyObj q C α A (some a) < emptyObj q C α A none := by
    rw [emptyObj_some, emptyObj_none]
    calc
      cutoffObj q C A a ≤ ((A.card : ℝ) - 1) * C := cutoffObj_mem_le_pred_card_mul hq hC.le ha
      _ < (α * A.card) * C := mul_lt_mul_of_pos_right hmul hC
      _ = A.card * (α * C) := by ring
  exact not_lt_of_ge ((mem_emptyOptSol_iff ..).mp hnone (some a)) hlt

end DensityAndAlpha

/-! ### 2. Mean Pairwise Distance and Empty-Option Criteria (Def 22, Lemmas 23–26, Cor 25) -/

section MeanPairwiseDistance

variable {X : Type*} [MetricSpace X]

/-- Definition 22 (`MSS_Location_problems.tex:L984`): mean pairwise cutoff distance
$\mathrm{mpd}(\mathcal{A}) = \frac{1}{n(n - 1)} \sum_{a_1 \in \mathcal{A}}
\sum_{a_2 \in \mathcal{A}} d_C^q(a_1, a_2)$ on a finite set $\mathcal{A}$ ($n = |\mathcal{A}|$). -/
noncomputable def mpd (q C : ℝ) (A : Finset X) : ℝ :=
  ((A.card : ℝ) * ((A.card : ℝ) - 1))⁻¹ * ∑ a₁ ∈ A, ∑ a₂ ∈ A, cutoffDistPow q C a₁ a₂

lemma mpd_def (q C : ℝ) (A : Finset X) :
    mpd q C A =
      ((A.card : ℝ) * ((A.card : ℝ) - 1))⁻¹ * ∑ a₁ ∈ A, ∑ a₂ ∈ A, cutoffDistPow q C a₁ a₂ := by
  rfl

/-- Normalized mean pairwise cutoff distance
$\mathrm{mpd}_C(\mathcal{A}) = \mathrm{mpd}(\mathcal{A}) / C$. -/
noncomputable def mpdNorm (q C : ℝ) (A : Finset X) : ℝ :=
  mpd q C A / C

lemma mpdNorm_def (q C : ℝ) (A : Finset X) :
    mpdNorm q C A = mpd q C A / C := by
  rfl

/-- Bridge between `familyMpd` and `mpd` for injective point families. -/
lemma familyMpd_of_injective [DecidableEq X] {n : ℕ} (q C : ℝ) {a : Fin n → X}
    (ha : Function.Injective a) :
    familyMpd q C a = mpd q C (Finset.univ.image a) := by
  rw [familyMpd_def, mpd_def, Finset.card_image_of_injective _ ha, Finset.card_fin]
  congr 1
  rw [Finset.sum_image (fun i _ j _ h ↦ ha h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ ha h)]

/-- Definition 22 symmetry identity (`MSS_Location_problems.tex:L984`):
$\mathrm{mpd}(a) = \frac{2}{n(n - 1)} \sum_{i < j} d_C^q(a_i, a_j)$ for $q > 0$ and $C \ge 0$. -/
theorem familyMpd_eq_two_div_sum_lt {n : ℕ} {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    (a : Fin n → X) :
    familyMpd q C a =
      2 / ((n : ℝ) * ((n : ℝ) - 1)) *
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
          cutoffDistPow q C (a p.1) (a p.2) := by
  classical
  rw [familyMpd_def]
  set U : Finset (Fin n × Fin n) := Finset.univ
  let Slt := U.filter (fun p ↦ p.1 < p.2)
  let Seq := U.filter (fun p ↦ p.1 = p.2)
  let Sgt := U.filter (fun p ↦ p.2 < p.1)
  have h_double :
      ∑ i : Fin n, ∑ j : Fin n, cutoffDistPow q C (a i) (a j) =
        ∑ p ∈ U, cutoffDistPow q C (a p.1) (a p.2) := by
    rw [← Finset.sum_product']
    rfl
  have hunion1 : Slt ∪ (Seq ∪ Sgt) = U := by
    ext ⟨i, j⟩
    simp only [Slt, Seq, Sgt, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact lt_trichotomy i j
  have hdisj1 : Disjoint Slt (Seq ∪ Sgt) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [Slt, Seq, Sgt, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h2 with ⟨_, rfl⟩ | ⟨_, hgt⟩
    · exact lt_irrefl i h1.2
    · exact lt_asymm h1.2 hgt
  have hdisj2 : Disjoint Seq Sgt := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [Seq, Sgt, Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    exact lt_irrefl j h2.2
  have hdiag : ∑ p ∈ Seq, cutoffDistPow q C (a p.1) (a p.2) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
    rw [heq, cutoffDistPow_self hq hC]
  have hswap :
      ∑ p ∈ Sgt, cutoffDistPow q C (a p.1) (a p.2) =
        ∑ p ∈ Slt, cutoffDistPow q C (a p.1) (a p.2) := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      simp only [Sgt, Slt, Finset.mem_filter, U, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      cases h
      rfl
    · rintro ⟨i, j⟩ hp
      refine ⟨(j, i), ?_, rfl⟩
      simp only [Sgt, Slt, Finset.mem_filter, U, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · rintro ⟨i, j⟩ _
      exact cutoffDistPow_comm q C (a i) (a j)
  have hU_sum :
      ∑ p ∈ U, cutoffDistPow q C (a p.1) (a p.2) =
        2 * ∑ p ∈ Slt, cutoffDistPow q C (a p.1) (a p.2) := by
    calc
      ∑ p ∈ U, cutoffDistPow q C (a p.1) (a p.2) =
          ∑ p ∈ Slt ∪ (Seq ∪ Sgt), cutoffDistPow q C (a p.1) (a p.2) := by
        rw [hunion1]
      _ = (∑ p ∈ Slt, cutoffDistPow q C (a p.1) (a p.2)) +
            (0 + ∑ p ∈ Slt, cutoffDistPow q C (a p.1) (a p.2)) := by
        rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, hdiag, hswap]
      _ = 2 * ∑ p ∈ Slt, cutoffDistPow q C (a p.1) (a p.2) := by ring
  rw [h_double, hU_sum, div_eq_mul_inv]
  ring

/-- Lemma 23, nonnegativity (`MSS_Location_problems.tex:L995`): $0 \le \mathrm{mpd}(\mathcal{A})$
for $C \ge 0$. -/
lemma mpd_nonneg {C : ℝ} (hC : 0 ≤ C) (q : ℝ) (A : Finset X) :
    0 ≤ mpd q C A := by
  rw [mpd_def]
  refine mul_nonneg (inv_nonneg.mpr ?_) ?_
  · rcases eq_or_ne A.card 0 with h0 | hn
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ A.card := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1)
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ cutoffDistPow_nonneg hC q _ _

/-- Lemma 23, first upper bound (`MSS_Location_problems.tex:L995`):
$\mathrm{mpd}(\mathcal{A}) \le C$ when $|\mathcal{A}| \ge 2$, $q > 0$, and $C \ge 0$. -/
theorem mpd_le_cutoff {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C) {A : Finset X} (hA : 1 < A.card) :
    mpd q C A ≤ C := by
  classical
  rw [mpd_def]
  have hn0 : (0 : ℝ) < A.card := by exact_mod_cast lt_trans zero_lt_one hA
  have hn1 : (0 : ℝ) < (A.card : ℝ) - 1 := by
    have : (1 : ℝ) < A.card := by exact_mod_cast hA
    linarith
  have hden : 0 < (A.card : ℝ) * ((A.card : ℝ) - 1) := mul_pos hn0 hn1
  have hrow : ∀ a₁ ∈ A, ∑ a₂ ∈ A, cutoffDistPow q C a₁ a₂ ≤ ((A.card : ℝ) - 1) * C := by
    intro a₁ ha₁
    rw [← Finset.add_sum_erase A _ ha₁, cutoffDistPow_self hq hC, zero_add]
    calc
      ∑ a₂ ∈ A.erase a₁, cutoffDistPow q C a₁ a₂ ≤ ∑ _a₂ ∈ A.erase a₁, C :=
        Finset.sum_le_sum fun _ _ ↦ cutoffDistPow_le_cutoff q C _ _
      _ = ((A.erase a₁).card : ℝ) * C := by simp
      _ = ((A.card : ℝ) - 1) * C := by
        have hc : (A.erase a₁).card + 1 = A.card := Finset.card_erase_add_one ha₁
        have hcr : ((A.erase a₁).card : ℝ) = (A.card : ℝ) - 1 :=
          eq_sub_of_add_eq (by exact_mod_cast hc)
        rw [hcr]
  have hsum :
      ∑ a₁ ∈ A, ∑ a₂ ∈ A, cutoffDistPow q C a₁ a₂ ≤
        ((A.card : ℝ) * ((A.card : ℝ) - 1)) * C := by
    calc
      ∑ a₁ ∈ A, ∑ a₂ ∈ A, cutoffDistPow q C a₁ a₂ ≤ ∑ _a₁ ∈ A, ((A.card : ℝ) - 1) * C :=
        Finset.sum_le_sum hrow
      _ = ((A.card : ℝ) * ((A.card : ℝ) - 1)) * C := by simp [mul_assoc]
  calc
    ((A.card : ℝ) * ((A.card : ℝ) - 1))⁻¹ *
        ∑ a₁ ∈ A, ∑ a₂ ∈ A, cutoffDistPow q C a₁ a₂ ≤
        ((A.card : ℝ) * ((A.card : ℝ) - 1))⁻¹ *
          (((A.card : ℝ) * ((A.card : ℝ) - 1)) * C) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hden.le)
    _ = C := by field_simp [hden.ne']

/-- Lemma 23, second upper bound (`MSS_Location_problems.tex:L995`):
$\mathrm{mpd}(\mathcal{A}) \le \mathrm{diam}(\mathcal{A})^q$ when $|\mathcal{A}| \ge 2$,
$q > 0$, and $C \ge 0$. -/
theorem mpd_le_diam_rpow {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C) {A : Finset X}
    (hA : 1 < A.card) :
    mpd q C A ≤ Metric.diam (A : Set X) ^ q := by
  classical
  rw [mpd_def]
  have hn0 : (0 : ℝ) < A.card := by exact_mod_cast lt_trans zero_lt_one hA
  have hn1 : (0 : ℝ) < (A.card : ℝ) - 1 := by
    have : (1 : ℝ) < A.card := by exact_mod_cast hA
    linarith
  have hden : 0 < (A.card : ℝ) * ((A.card : ℝ) - 1) := mul_pos hn0 hn1
  have hrow : ∀ a₁ ∈ A,
      ∑ a₂ ∈ A, cutoffDistPow q C a₁ a₂ ≤ ((A.card : ℝ) - 1) * Metric.diam (A : Set X) ^ q := by
    intro a₁ ha₁
    rw [← Finset.add_sum_erase A _ ha₁, cutoffDistPow_self hq hC, zero_add]
    calc
      ∑ a₂ ∈ A.erase a₁, cutoffDistPow q C a₁ a₂ ≤
          ∑ _a₂ ∈ A.erase a₁, Metric.diam (A : Set X) ^ q :=
        Finset.sum_le_sum fun a₂ ha₂ ↦
          (cutoffDistPow_le_rpow q C a₁ a₂).trans
            (Real.rpow_le_rpow dist_nonneg
              (dist_le_diam_coe ha₁ (Finset.mem_of_mem_erase ha₂)) hq.le)
      _ = ((A.erase a₁).card : ℝ) * Metric.diam (A : Set X) ^ q := by simp
      _ = ((A.card : ℝ) - 1) * Metric.diam (A : Set X) ^ q := by
        have hc : (A.erase a₁).card + 1 = A.card := Finset.card_erase_add_one ha₁
        have hcr : ((A.erase a₁).card : ℝ) = (A.card : ℝ) - 1 :=
          eq_sub_of_add_eq (by exact_mod_cast hc)
        rw [hcr]
  have hsum :
      ∑ a₁ ∈ A, ∑ a₂ ∈ A, cutoffDistPow q C a₁ a₂ ≤
        ((A.card : ℝ) * ((A.card : ℝ) - 1)) * Metric.diam (A : Set X) ^ q := by
    calc
      ∑ a₁ ∈ A, ∑ a₂ ∈ A, cutoffDistPow q C a₁ a₂ ≤
          ∑ _a₁ ∈ A, ((A.card : ℝ) - 1) * Metric.diam (A : Set X) ^ q :=
        Finset.sum_le_sum hrow
      _ = ((A.card : ℝ) * ((A.card : ℝ) - 1)) * Metric.diam (A : Set X) ^ q := by
        simp [mul_assoc]
  calc
    ((A.card : ℝ) * ((A.card : ℝ) - 1))⁻¹ *
        ∑ a₁ ∈ A, ∑ a₂ ∈ A, cutoffDistPow q C a₁ a₂ ≤
        ((A.card : ℝ) * ((A.card : ℝ) - 1))⁻¹ *
          (((A.card : ℝ) * ((A.card : ℝ) - 1)) * Metric.diam (A : Set X) ^ q) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hden.le)
    _ = Metric.diam (A : Set X) ^ q := by field_simp [hden.ne']

/-- Lemma 23 combined statement (`MSS_Location_problems.tex:L995`): for $|\mathcal{A}| \ge 2$,
$q > 0$, and $C \ge 0$, both $0 \le \mathrm{mpd}(\mathcal{A}) \le C$ and
$0 \le \mathrm{mpd}(\mathcal{A}) \le \mathrm{diam}(\mathcal{A})^q$ hold. -/
theorem mpd_bounds {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C) {A : Finset X} (hA : 1 < A.card) :
    (0 ≤ mpd q C A ∧ mpd q C A ≤ C) ∧
      (0 ≤ mpd q C A ∧ mpd q C A ≤ Metric.diam (A : Set X) ^ q) :=
  ⟨⟨mpd_nonneg hC q A, mpd_le_cutoff hq hC hA⟩,
   ⟨mpd_nonneg hC q A, mpd_le_diam_rpow hq hC hA⟩⟩

/-- Lemma 24: if $|\mathcal{A}| \ge 2$, $C > 0$, and
$\alpha > \mathrm{mpd}_C(\mathcal{A}) \cdot \frac{|\mathcal{A}| - 1}{|\mathcal{A}|}$, then at
least one point $a \in \mathcal{A}$ satisfies
$f_{C,\alpha}(a, \mathcal{A}) < f_{C,\alpha}(\emptyset, \mathcal{A})$, so the empty barycenter
(`none`) is never optimal. -/
theorem exists_mem_emptyObj_lt_none_and_not_opt_of_mpdNorm_mul_lt {q C α : ℝ} (hC : 0 < C)
    {A : Finset X} (hA : 1 < A.card)
    (hα : mpdNorm q C A * (((A.card : ℝ) - 1) / A.card) < α) :
    (∃ a ∈ A, emptyObj q C α A (some a) < emptyObj q C α A none) ∧
      none ∉ emptyOptSol q C α A := by
  have hn0 : (0 : ℝ) < A.card := by exact_mod_cast lt_trans zero_lt_one hA
  have hn1 : (0 : ℝ) < (A.card : ℝ) - 1 := by
    have : (1 : ℝ) < A.card := by exact_mod_cast hA
    linarith
  have hden : 0 < (A.card : ℝ) * ((A.card : ℝ) - 1) := mul_pos hn0 hn1
  have hex : ∃ a ∈ A, emptyObj q C α A (some a) < emptyObj q C α A none := by
    by_contra hall
    push Not at hall
    have hsum_ge :
        (A.card : ℝ) * ((A.card : ℝ) * (α * C)) ≤
          ∑ a₁ ∈ A, ∑ a₂ ∈ A, cutoffDistPow q C a₁ a₂ := by
      calc
        (A.card : ℝ) * ((A.card : ℝ) * (α * C)) = ∑ _a₁ ∈ A, emptyObj q C α A none := by
          simp
        _ ≤ ∑ a₁ ∈ A, emptyObj q C α A (some a₁) := Finset.sum_le_sum hall
        _ = ∑ a₁ ∈ A, ∑ a₂ ∈ A, cutoffDistPow q C a₁ a₂ := by
          refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
          rw [emptyObj_some, cutoffObj_eq_sum_cutoffDistPow]
    have hmpd_ge :
        α ≤ mpdNorm q C A * (((A.card : ℝ) - 1) / A.card) := by
      rw [mpdNorm_def, mpd_def]
      have h1 :
          α * (C * ((A.card : ℝ) * ((A.card : ℝ) - 1)) * (A.card : ℝ) / ((A.card : ℝ) - 1)) =
            (A.card : ℝ) * ((A.card : ℝ) * (α * C)) := by
        field_simp [hn1.ne']
      have hdiv :
          ((A.card : ℝ) * ((A.card : ℝ) - 1))⁻¹ *
              (∑ a₁ ∈ A, ∑ a₂ ∈ A, cutoffDistPow q C a₁ a₂) / C *
              (((A.card : ℝ) - 1) / A.card) =
            (∑ a₁ ∈ A, ∑ a₂ ∈ A, cutoffDistPow q C a₁ a₂) /
              ((A.card : ℝ) * ((A.card : ℝ) * C)) := by
        field_simp [hn0.ne', hn1.ne', hC.ne']
      rw [hdiv, le_div_iff₀ (mul_pos hn0 (mul_pos hn0 hC))]
      nlinarith
    linarith
  refine ⟨hex, fun hnone ↦ ?_⟩
  obtain ⟨a, _, hlt⟩ := hex
  exact not_lt_of_ge ((mem_emptyOptSol_iff ..).mp hnone (some a)) hlt

/-- Corollary 25 (`MSS_Location_problems.tex:L1022`): if $|\mathcal{A}| \ge 2$, $q > 0$, $C > 0$,
and $\alpha > \frac{\mathrm{diam}(\mathcal{A})^q}{C} \cdot \frac{|\mathcal{A}| - 1}{|\mathcal{A}|}$,
then the empty barycenter (`none`) is never an optimal solution to
$\mathrm{Bar}_{C,\alpha}(\mathcal{A})$. -/
theorem none_not_mem_emptyOptSol_of_diam_rpow_div_mul_lt {q C α : ℝ} (hq : 0 < q) (hC : 0 < C)
    {A : Finset X} (hA : 1 < A.card)
    (hα : (Metric.diam (A : Set X) ^ q / C) * (((A.card : ℝ) - 1) / A.card) < α) :
    none ∉ emptyOptSol q C α A := by
  have hn0 : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hn1 : 0 ≤ (A.card : ℝ) - 1 := by
    have : (1 : ℝ) < A.card := by exact_mod_cast hA
    linarith
  have hmpd_le : mpdNorm q C A ≤ Metric.diam (A : Set X) ^ q / C := by
    rw [mpdNorm_def]
    exact div_le_div_of_nonneg_right (mpd_le_diam_rpow hq hC.le hA) hC.le
  have hfrac_nn : 0 ≤ ((A.card : ℝ) - 1) / A.card := div_nonneg hn1 hn0
  have hlt : mpdNorm q C A * (((A.card : ℝ) - 1) / A.card) < α :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmpd_le hfrac_nn) hα
  exact (exists_mem_emptyObj_lt_none_and_not_opt_of_mpdNorm_mul_lt hC hA hlt).2

/-- Lemma 26: if $\mathcal{A}$ is nonempty, $q > 0$, $C > 0$, and
$\alpha \le \min\left\{\frac{\mathrm{diam}(\mathcal{A})^q}{2^q |\mathcal{A}| C},
\frac{1}{|\mathcal{A}|}\right\}$, then the empty barycenter (`none`) is an optimal solution to
$\mathrm{Bar}_{C,\alpha}(\mathcal{A})$. -/
theorem none_mem_emptyOptSol_of_le_min_diam {q C α : ℝ} (hq : 0 < q) (hC : 0 < C)
    {A : Finset X} (hA : A.Nonempty)
    (hα : α ≤ min (Metric.diam (A : Set X) ^ q / (2 ^ q * (A.card * C))) (1 / A.card)) :
    none ∈ emptyOptSol q C α A := by
  rw [mem_emptyOptSol_iff]
  rintro (_ | x)
  · exact le_rfl
  · rw [emptyObj_none, emptyObj_some]
    obtain ⟨a₁, ha₁, a₂, ha₂, hdiam_eq⟩ := exists_dist_eq_diam_coe hA
    have htri : Metric.diam (A : Set X) ≤ dist x a₁ + dist x a₂ := by
      rw [← hdiam_eq, dist_comm x a₁]
      exact dist_triangle a₁ x a₂
    have hex_far : ∃ a ∈ A, Metric.diam (A : Set X) / 2 ≤ dist x a := by
      by_cases h1 : Metric.diam (A : Set X) / 2 ≤ dist x a₁
      · exact ⟨a₁, ha₁, h1⟩
      · exact ⟨a₂, ha₂, by linarith⟩
    obtain ⟨a, ha, hdist_ge⟩ := hex_far
    have hdiam_nn : 0 ≤ Metric.diam (A : Set X) := Metric.diam_nonneg
    have hrpow_ge : Metric.diam (A : Set X) ^ q / 2 ^ q ≤ dist x a ^ q := by
      calc
        Metric.diam (A : Set X) ^ q / 2 ^ q = (Metric.diam (A : Set X) / 2) ^ q :=
          (Real.div_rpow hdiam_nn (by norm_num) q).symm
        _ ≤ dist x a ^ q := Real.rpow_le_rpow (by positivity) hdist_ge hq.le
    have hsingle : min (dist x a ^ q) C ≤ cutoffObj q C A x := by
      rw [cutoffObj_def]
      exact Finset.single_le_sum (f := fun b ↦ min (dist x b ^ q) C)
        (fun _ _ ↦ le_min (Real.rpow_nonneg dist_nonneg q) hC.le) ha
    have hn_pos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    have h2_pos : (0 : ℝ) < 2 ^ q := Real.rpow_pos_of_pos (by norm_num) q
    have hα1 : α ≤ Metric.diam (A : Set X) ^ q / (2 ^ q * (A.card * C)) :=
      hα.trans (min_le_left _ _)
    have hα2 : α ≤ 1 / A.card := hα.trans (min_le_right _ _)
    have h_lhs1 : (A.card : ℝ) * (α * C) ≤ Metric.diam (A : Set X) ^ q / 2 ^ q := by
      have hm := (le_div_iff₀ (mul_pos h2_pos (mul_pos hn_pos hC))).mp hα1
      rw [le_div_iff₀ h2_pos]
      nlinarith
    have h_lhs2 : (A.card : ℝ) * (α * C) ≤ C := by
      have hm : α * A.card ≤ 1 := (le_div_iff₀ hn_pos).mp hα2
      nlinarith
    exact (le_min (h_lhs1.trans hrpow_ge) h_lhs2).trans hsingle

/-- Post-Lemma 26 Remark (`MSS_Location_problems.tex:L1049`, repaired with $2 C^{1/q}$ for general
$q > 0$, coinciding with $2 C$ when $q = 1$): when $\mathrm{diam}(\mathcal{A}) \ge 2 C^{1/q}$ and
$\alpha \le 1 / |\mathcal{A}|$, the minimum threshold equals $1 / |\mathcal{A}|$ and `none` is
optimal for $\mathrm{Bar}_{C,\alpha}(\mathcal{A})$. -/
theorem none_mem_emptyOptSol_of_two_mul_rpow_le_diam {q C α : ℝ} (hq : 0 < q) (hC : 0 < C)
    {A : Finset X} (hA : A.Nonempty) (hdiam : 2 * C ^ (1 / q) ≤ Metric.diam (A : Set X))
    (hα : α ≤ 1 / A.card) :
    min (Metric.diam (A : Set X) ^ q / (2 ^ q * (A.card * C))) (1 / A.card) = 1 / A.card ∧
      none ∈ emptyOptSol q C α A := by
  have hn_pos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h2_pos : (0 : ℝ) < 2 ^ q := Real.rpow_pos_of_pos (by norm_num) q
  have hpow : 2 ^ q * C ≤ Metric.diam (A : Set X) ^ q := by
    calc
      2 ^ q * C = 2 ^ q * (C ^ (1 / q)) ^ q := by
        rw [← Real.rpow_mul hC.le, one_div_mul_cancel hq.ne', Real.rpow_one]
      _ = (2 * C ^ (1 / q)) ^ q :=
        (Real.mul_rpow (by norm_num) (Real.rpow_nonneg hC.le _)).symm
      _ ≤ Metric.diam (A : Set X) ^ q :=
        Real.rpow_le_rpow (by positivity) hdiam hq.le
  have hge : 1 / (A.card : ℝ) ≤ Metric.diam (A : Set X) ^ q / (2 ^ q * (A.card * C)) := by
    rw [div_le_div_iff₀ hn_pos (mul_pos h2_pos (mul_pos hn_pos hC))]
    nlinarith
  have hmin_eq :
      min (Metric.diam (A : Set X) ^ q / (2 ^ q * (A.card * C))) (1 / A.card) = 1 / A.card :=
    min_eq_right hge
  refine ⟨hmin_eq, none_mem_emptyOptSol_of_le_min_diam hq hC hA ?_⟩
  rwa [hmin_eq]

end MeanPairwiseDistance

/-! ### 3. Sharp Repair of Lemma 27 & Example 6 -/

section IntermediateMpd

private lemma sum_range_id_real (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_abs_sub (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |(i : ℝ) - (j : ℝ)| =
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 3 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsplit :
        ∑ x ∈ Finset.range m, ∑ j ∈ Finset.range (m + 1), |(x : ℝ) - (j : ℝ)| =
          (∑ x ∈ Finset.range m, ∑ j ∈ Finset.range m, |(x : ℝ) - (j : ℝ)|) +
            ∑ x ∈ Finset.range m, ((m : ℝ) - (x : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.sum_range_succ]
      congr 1
      have hlt : (x : ℝ) < m := by exact_mod_cast Finset.mem_range.mp hx
      rw [abs_of_neg (by linarith)]
      ring
    have hlast :
        ∑ j ∈ Finset.range (m + 1), |(m : ℝ) - (j : ℝ)| =
          ∑ j ∈ Finset.range m, ((m : ℝ) - (j : ℝ)) := by
      rw [Finset.sum_range_succ, sub_self, abs_zero, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hle : (j : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hj).le
      exact abs_of_nonneg (sub_nonneg.mpr hle)
    have hlin :
        ∑ x ∈ Finset.range m, ((m : ℝ) - (x : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        sum_range_id_real]
      ring
    rw [hsplit, hlast, ih, hlin]
    push_cast
    ring

/-- Lemma 27 (`MSS_Location_problems.tex:L1056`, repaired with the sharp upper bound
$\varepsilon \le \frac{1}{2} C$ required by Lemma 23): for $\alpha = 1/2$, $q = 1$, $C > 0$, and
every $0 < \varepsilon \le \frac{1}{2} C$, on any nontrivial real normed space $E$ (in particular
$\mathbb{R}^k$ for every $k \ge 1$) there exists a finite set $\mathcal{A} \subseteq E$ with
$|\mathcal{A}| \ge 2$ such that $\mathrm{mpd}(\mathcal{A}) = \frac{1}{2} C + \varepsilon$ and
$f_{C, 1/2}(\emptyset, \mathcal{A}) < f_{C, 1/2}(x, \mathcal{A})$ for all $x \in E$. -/
theorem exists_finset_mpd_eq_half_add_and_none_strict_opt (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hε_le : ε ≤ C / 2) :
    ∃ A : Finset E, 1 < A.card ∧
      mpd 1 C A = C / 2 + ε ∧
      ∀ x : E, emptyObj 1 C (1 / 2) A none < emptyObj 1 C (1 / 2) A (some x) := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hnorm_v₀ : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let u : E := (‖v₀‖⁻¹) • v₀
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_v₀.le), inv_mul_cancel₀ hnorm_v₀.ne']
  have hdist_line : ∀ s₁ s₂ : ℝ, dist (s₁ • u) (s₂ • u) = |s₁ - s₂| := by
    intro s₁ s₂
    rw [dist_eq_norm, ← sub_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs]
  obtain ⟨n, hn_ge2, ht_pos, ht_le_C⟩ :
      ∃ n : ℕ, 2 ≤ n ∧
        0 < 3 * (2 * (2 * (n : ℝ) - 1) * ε - C) / (2 * ((n : ℝ) + 1)) ∧
        3 * (2 * (2 * (n : ℝ) - 1) * ε - C) / (2 * ((n : ℝ) + 1)) ≤ C := by
    by_cases hbig : C / 6 < ε
    · refine ⟨2, le_rfl, ?_, ?_⟩
      · have hnum : 0 < 3 * (2 * (2 * ((2 : ℕ) : ℝ) - 1) * ε - C) := by push_cast; linarith
        exact div_pos hnum (by push_cast; norm_num)
      · push_cast
        rw [div_le_iff₀ (by norm_num)]
        linarith
    · push Not at hbig
      obtain ⟨m, hm⟩ := exists_nat_gt (C / (4 * ε) + 1)
      let n : ℕ := m + 2
      have hn2 : 2 ≤ n := by omega
      have hn_gt : C / (4 * ε) + 1 < n := by
        have : (m : ℝ) < n := by exact_mod_cast (by omega : m < n)
        linarith
      have hnum_pos : 0 < 2 * (2 * (n : ℝ) - 1) * ε - C := by
        have h1 : C / (4 * ε) < (n : ℝ) - 1 := by linarith
        have h4eps : 0 < 4 * ε := by linarith
        have h2 : C < ((n : ℝ) - 1) * (4 * ε) := (div_lt_iff₀ h4eps).mp h1
        linarith
      have hden_pos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
      refine ⟨n, hn2, div_pos (by linarith) hden_pos, ?_⟩
      rw [div_le_iff₀ hden_pos]
      have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      nlinarith
  set t : ℝ := 3 * (2 * (2 * (n : ℝ) - 1) * ε - C) / (2 * ((n : ℝ) + 1))
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn_ge2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let coord : ℕ → ℝ := fun k ↦
    if k < n then (k : ℝ) / ((n : ℝ) - 1) * t
    else 4 * C + ((k - n : ℕ) : ℝ) / ((n : ℝ) - 1) * t
  have hcoord_lt : ∀ i < n, coord i = (i : ℝ) / ((n : ℝ) - 1) * t := by
    intro i hi
    simp [coord, hi]
  have hcoord_ge : ∀ i < n, coord (n + i) = 4 * C + (i : ℝ) / ((n : ℝ) - 1) * t := by
    intro i _
    have hnot : ¬ n + i < n := by omega
    simp [coord, hnot]
  have hcoord_in_cluster1 : ∀ i < n, 0 ≤ coord i ∧ coord i ≤ t := by
    intro i hi
    rw [hcoord_lt i hi]
    have hi_le : (i : ℝ) ≤ (n : ℝ) - 1 := by
      have : i + 1 ≤ n := hi
      have : (i : ℝ) + 1 ≤ n := by exact_mod_cast this
      linarith
    refine ⟨by positivity, ?_⟩
    have hdiv_le : (i : ℝ) / ((n : ℝ) - 1) ≤ 1 := (div_le_one hn1_pos).mpr hi_le
    nlinarith
  have hcoord_strict : StrictMonoOn coord (Finset.range (2 * n)) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    by_cases hi_lt : i < n
    · by_cases hj_lt : j < n
      · rw [hcoord_lt i hi_lt, hcoord_lt j hj_lt]
        have hij_r : (i : ℝ) < j := by exact_mod_cast hij
        exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hij_r hn1_pos) ht_pos
      · have h1 := (hcoord_in_cluster1 i hi_lt).2
        have hj_eq : j = n + (j - n) := by omega
        have hj_sub : j - n < n := by omega
        have h2 : 4 * C ≤ coord j := by
          rw [hj_eq, hcoord_ge (j - n) hj_sub]
          have : 0 ≤ ((j - n : ℕ) : ℝ) / ((n : ℝ) - 1) * t := by positivity
          linarith
        linarith
    · have hi_eq : i = n + (i - n) := by omega
      have hj_eq : j = n + (j - n) := by omega
      have hi_sub : i - n < n := by omega
      have hj_sub : j - n < n := by omega
      have hsub_lt : (i - n : ℕ) < j - n := by omega
      rw [hi_eq, hj_eq, hcoord_ge (i - n) hi_sub, hcoord_ge (j - n) hj_sub]
      have hlt_r : ((i - n : ℕ) : ℝ) < (j - n : ℕ) := by exact_mod_cast hsub_lt
      linarith [mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt_r hn1_pos) ht_pos]
  let f : ℕ → E := fun k ↦ coord k • u
  have hf_inj : Set.InjOn f (Finset.range (2 * n)) := by
    intro i hi j hj heq
    have hd0 : dist (f i) (f j) = 0 := by rw [heq, dist_self]
    rw [hdist_line, abs_eq_zero, sub_eq_zero] at hd0
    exact hcoord_strict.injOn hi hj hd0
  let A : Finset E := (Finset.range (2 * n)).image f
  have hA_card : A.card = 2 * n := by
    rw [Finset.card_image_of_injOn hf_inj, Finset.card_range]
  have hA_gt1 : 1 < A.card := by omega
  -- Compute mpd 1 C A
  have hsum_double :
      ∑ a₁ ∈ A, ∑ a₂ ∈ A, cutoffDistPow 1 C a₁ a₂ =
        2 * (n : ℝ) ^ 2 * C + 2 * (n : ℝ) * ((n : ℝ) + 1) / 3 * t := by
    dsimp [A]
    rw [Finset.sum_image hf_inj]
    have hinner_img : ∀ i ∈ Finset.range (2 * n),
        ∑ a₂ ∈ (Finset.range (2 * n)).image f, cutoffDistPow 1 C (f i) a₂ =
          ∑ j ∈ Finset.range (2 * n), min |coord i - coord j| C := by
      intro i _
      rw [Finset.sum_image hf_inj]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [cutoffDistPow_apply, f, hdist_line]
    rw [Finset.sum_congr rfl hinner_img]
    have hrange_split : ∀ g : ℕ → ℝ,
        ∑ k ∈ Finset.range (2 * n), g k =
          (∑ i ∈ Finset.range n, g i) + ∑ i ∈ Finset.range n, g (n + i) := by
      intro g
      rw [show 2 * n = n + n by ring, Finset.sum_range_add]
    rw [hrange_split]
    have hcross1 : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
        min |coord i - coord (n + j)| C = C := by
      intro i hi j hj
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      have hc1 := hcoord_in_cluster1 i hi'
      have hc2 : 4 * C ≤ coord (n + j) := by
        rw [hcoord_ge j hj']
        have : 0 ≤ (j : ℝ) / ((n : ℝ) - 1) * t := by positivity
        linarith
      refine min_eq_right ?_
      rw [abs_of_neg (by linarith)]
      linarith
    have hcross2 : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
        min |coord (n + i) - coord j| C = C := by
      intro i hi j hj
      rw [abs_sub_comm]
      exact hcross1 j hj i hi
    have hintra1 : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
        min |coord i - coord j| C = t / ((n : ℝ) - 1) * |(i : ℝ) - (j : ℝ)| := by
      intro i hi j hj
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      have hc_i := hcoord_in_cluster1 i hi'
      have hc_j := hcoord_in_cluster1 j hj'
      have hle_C : |coord i - coord j| ≤ C := by
        rw [abs_le]
        constructor <;> linarith
      rw [min_eq_left hle_C, hcoord_lt i hi', hcoord_lt j hj']
      have hsub :
          (i : ℝ) / ((n : ℝ) - 1) * t - (j : ℝ) / ((n : ℝ) - 1) * t =
            (t / ((n : ℝ) - 1)) * ((i : ℝ) - (j : ℝ)) := by ring
      rw [hsub, abs_mul, abs_of_pos (div_pos ht_pos hn1_pos)]
    have hintra2 : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
        min |coord (n + i) - coord (n + j)| C = t / ((n : ℝ) - 1) * |(i : ℝ) - (j : ℝ)| := by
      intro i hi j hj
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      have hdiff : coord (n + i) - coord (n + j) = coord i - coord j := by
        rw [hcoord_ge i hi', hcoord_ge j hj', hcoord_lt i hi', hcoord_lt j hj']
        ring
      rw [hdiff]
      exact hintra1 i hi j hj
    have hsum_intra :
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (t / ((n : ℝ) - 1) * |(i : ℝ) - (j : ℝ)|) =
          (n : ℝ) * ((n : ℝ) + 1) / 3 * t := by
      simp_rw [← Finset.mul_sum]
      rw [sum_range_abs_sub]
      have hsq : (n : ℝ) ^ 2 - 1 = ((n : ℝ) - 1) * ((n : ℝ) + 1) := by ring
      rw [hsq]
      field_simp [hn1_pos.ne']
    have hpart1 :
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (2 * n), min |coord i - coord j| C =
          (n : ℝ) * ((n : ℝ) + 1) / 3 * t + (n : ℝ) ^ 2 * C := by
      calc
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (2 * n), min |coord i - coord j| C =
            ∑ i ∈ Finset.range n,
              ((∑ j ∈ Finset.range n, min |coord i - coord j| C) +
                ∑ j ∈ Finset.range n, min |coord i - coord (n + j)| C) :=
          Finset.sum_congr rfl fun i _ ↦ hrange_split _
        _ = (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
              (t / ((n : ℝ) - 1) * |(i : ℝ) - (j : ℝ)|)) +
            ∑ i ∈ Finset.range n, ∑ _j ∈ Finset.range n, C := by
          rw [Finset.sum_add_distrib]
          congr 1
          · exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl (hintra1 i hi)
          · exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl (hcross1 i hi)
        _ = (n : ℝ) * ((n : ℝ) + 1) / 3 * t + (n : ℝ) ^ 2 * C := by
          rw [hsum_intra]
          simp [sq]
          ring
    have hpart2 :
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (2 * n), min |coord (n + i) - coord j| C =
          (n : ℝ) ^ 2 * C + (n : ℝ) * ((n : ℝ) + 1) / 3 * t := by
      calc
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (2 * n), min |coord (n + i) - coord j| C =
            ∑ i ∈ Finset.range n,
              ((∑ j ∈ Finset.range n, min |coord (n + i) - coord j| C) +
                ∑ j ∈ Finset.range n, min |coord (n + i) - coord (n + j)| C) :=
          Finset.sum_congr rfl fun i _ ↦ hrange_split _
        _ = (∑ i ∈ Finset.range n, ∑ _j ∈ Finset.range n, C) +
            ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
              (t / ((n : ℝ) - 1) * |(i : ℝ) - (j : ℝ)|) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl (hcross2 i hi)
          · exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl (hintra2 i hi)
        _ = (n : ℝ) ^ 2 * C + (n : ℝ) * ((n : ℝ) + 1) / 3 * t := by
          rw [hsum_intra]
          simp [sq]
          ring
    rw [hpart1, hpart2]
    ring
  have hmpd_eq : mpd 1 C A = C / 2 + ε := by
    rw [mpd_def, hA_card, hsum_double]
    push_cast
    dsimp [t]
    have hn_pos : (0 : ℝ) < n := by linarith
    have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
    have hn_p1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    field_simp [hn_pos.ne', h2n1_pos.ne', hn_p1_pos.ne']
    ring
  -- Show f_{C, 1/2}(none, A) < f_{C, 1/2}(some x, A) for all x : E
  refine ⟨A, hA_gt1, hmpd_eq, fun x ↦ ?_⟩
  rw [emptyObj_none, emptyObj_some, hA_card]
  push_cast
  have hnone_val : 2 * (n : ℝ) * (1 / 2 * C) = (n : ℝ) * C := by ring
  rw [hnone_val]
  dsimp [A]
  rw [cutoffObj_def, Finset.sum_image hf_inj]
  have hsplit_x :
      ∑ k ∈ Finset.range (2 * n), min (dist x (f k) ^ (1 : ℝ)) C =
        (∑ i ∈ Finset.range n, min (dist x (f i)) C) +
          ∑ i ∈ Finset.range n, min (dist x (f (n + i))) C := by
    simp_rw [Real.rpow_one]
    rw [show 2 * n = n + n by ring, Finset.sum_range_add]
  rw [hsplit_x]
  let _ : Fact (0 < C) := ⟨hC⟩
  have htri_cut : ∀ p q : E, min (dist p q) C ≤ min (dist x p) C + min (dist x q) C := by
    intro p q
    have h := dist_triangle (WithCutoff.ofCutoff p : WithCutoff C E)
      (WithCutoff.ofCutoff x) (WithCutoff.ofCutoff q)
    simpa [dist_comm] using h
  have hpair1_pos : 0 < min (dist x (f 0)) C + min (dist x (f 1)) C := by
    have hd01 : dist (f 0) (f 1) = t / ((n : ℝ) - 1) := by
      dsimp [f]
      rw [hdist_line, hcoord_lt 0 (by omega), hcoord_lt 1 (by omega)]
      simp only [Nat.cast_zero, zero_div, zero_mul, zero_sub, Nat.cast_one, abs_neg]
      rw [abs_of_pos (by positivity)]
      ring
    have hd01_pos : 0 < min (dist (f 0) (f 1)) C := by
      rw [hd01]
      exact lt_min (by positivity) hC
    exact lt_of_lt_of_le hd01_pos (htri_cut (f 0) (f 1))
  have hpair2_pos : 0 < min (dist x (f n)) C + min (dist x (f (n + 1))) C := by
    have hdn : dist (f n) (f (n + 1)) = t / ((n : ℝ) - 1) := by
      dsimp [f]
      rw [hdist_line]
      have hc0 : coord n = 4 * C + (0 : ℕ) / ((n : ℝ) - 1) * t := by
        simpa using hcoord_ge 0 (by omega)
      rw [hc0, hcoord_ge 1 (by omega)]
      have hsub :
          4 * C + (0 : ℕ) / ((n : ℝ) - 1) * t - (4 * C + (1 : ℕ) / ((n : ℝ) - 1) * t) =
            -(t / ((n : ℝ) - 1)) := by push_cast; ring
      rw [hsub, abs_neg, abs_of_pos (by positivity)]
    have hdn_pos : 0 < min (dist (f n) (f (n + 1))) C := by
      rw [hdn]
      exact lt_min (by positivity) hC
    exact lt_of_lt_of_le hdn_pos (htri_cut (f n) (f (n + 1)))
  have hsum1_pos : 0 < ∑ i ∈ Finset.range n, min (dist x (f i)) C := by
    have hsub2 : ({0, 1} : Finset ℕ) ⊆ Finset.range n := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub2
      (fun k _ _ ↦ le_min (dist_nonneg (x := x) (y := f k)) hC.le)
    rw [Finset.sum_pair (by decide)] at hle
    linarith
  have hsum2_pos : 0 < ∑ i ∈ Finset.range n, min (dist x (f (n + i))) C := by
    have hsub2 : ({0, 1} : Finset ℕ) ⊆ Finset.range n := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub2
      (fun k _ _ ↦ le_min (dist_nonneg (x := x) (y := f (n + k))) hC.le)
    rw [Finset.sum_pair (by decide), add_zero] at hle
    linarith
  by_cases hx_near1 : ∃ i ∈ Finset.range n, dist x (f i) ≤ C
  · obtain ⟨i₀, hi₀, hdist_i₀⟩ := hx_near1
    have hall2 : ∀ j ∈ Finset.range n, min (dist x (f (n + j))) C = C := by
      intro j hj
      refine min_eq_right ?_
      have hi₀' := Finset.mem_range.mp hi₀
      have hj' := Finset.mem_range.mp hj
      have hc1 := hcoord_in_cluster1 i₀ hi₀'
      have hc2 : 4 * C ≤ coord (n + j) := by
        rw [hcoord_ge j hj']
        have : 0 ≤ (j : ℝ) / ((n : ℝ) - 1) * t := by positivity
        linarith
      have hdf : 3 * C ≤ dist (f i₀) (f (n + j)) := by
        dsimp [f]
        rw [hdist_line, abs_of_neg (by linarith)]
        linarith
      have htri : dist (f i₀) (f (n + j)) ≤ dist (f i₀) x + dist x (f (n + j)) :=
        dist_triangle _ _ _
      rw [dist_comm (f i₀) x] at htri
      linarith
    have hsum2_eq : ∑ j ∈ Finset.range n, min (dist x (f (n + j))) C = (n : ℝ) * C := by
      rw [Finset.sum_congr rfl hall2]
      simp
    linarith
  · push Not at hx_near1
    have hall1 : ∀ i ∈ Finset.range n, min (dist x (f i)) C = C :=
      fun i hi ↦ min_eq_right (hx_near1 i hi).le
    have hsum1_eq : ∑ i ∈ Finset.range n, min (dist x (f i)) C = (n : ℝ) * C := by
      rw [Finset.sum_congr rfl hall1]
      simp
    linarith

/-- Example 6: for $q > 0$, $C > 0$, $0 < \varepsilon < C$, and
$\alpha \ge 1/2$, the two-point set $\mathcal{A} = \{0, (C - \varepsilon)^{1/q}\} \subseteq
\mathbb{R}$ satisfies $\mathrm{mpd}(\mathcal{A}) = C - \varepsilon$ while
$f_{C,\alpha}(0, \mathcal{A}) = C - \varepsilon < 2 \alpha C =
f_{C,\alpha}(\emptyset, \mathcal{A})$,
so $\emptyset \notin \mathcal{X}_{C,\alpha}^*(\mathcal{A})$. -/
theorem example6_large_mpd_none_not_opt {q C ε α : ℝ} (hq : 0 < q) (hC : 0 < C)
    (hε : 0 < ε) (hεC : ε < C) (hα : (1 / 2 : ℝ) ≤ α) :
    let a₂ : ℝ := (C - ε) ^ (1 / q)
    let A : Finset ℝ := {0, a₂}
    mpd q C A = C - ε ∧
      emptyObj q C α A (some 0) = C - ε ∧
      emptyObj q C α A (some 0) < emptyObj q C α A none ∧
      none ∉ emptyOptSol q C α A := by
  intro a₂ A
  have hCe_pos : 0 < C - ε := by linarith
  have ha₂_pos : 0 < a₂ := Real.rpow_pos_of_pos hCe_pos _
  have hne : (0 : ℝ) ≠ a₂ := ha₂_pos.ne
  have hd_pow : dist (0 : ℝ) a₂ ^ q = C - ε := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos ha₂_pos]
    dsimp [a₂]
    rw [← Real.rpow_mul hCe_pos.le, one_div_mul_cancel hq.ne', Real.rpow_one]
  have hd_pow_sym : dist a₂ (0 : ℝ) ^ q = C - ε := by rw [dist_comm]; exact hd_pow
  have hcard : A.card = 2 := Finset.card_pair hne
  have hmpd : mpd q C A = C - ε := by
    rw [mpd_def, hcard]
    dsimp [A]
    rw [Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
    simp only [cutoffDistPow_self hq hC.le, hd_pow, hd_pow_sym, cutoffDistPow_apply,
      min_eq_left (by linarith : C - ε ≤ C)]
    norm_num
    ring
  have hval0 : emptyObj q C α A (some 0) = C - ε := by
    rw [emptyObj_some, cutoffObj_def]
    dsimp [A]
    rw [Finset.sum_pair hne, dist_self, Real.zero_rpow hq.ne', hd_pow,
      min_eq_left hC.le, min_eq_left (by linarith : C - ε ≤ C), zero_add]
  have hval_none : emptyObj q C α A none = 2 * (α * C) := by
    rw [emptyObj_none, hcard]
    norm_num
  have hlt : emptyObj q C α A (some 0) < emptyObj q C α A none := by
    rw [hval0, hval_none]
    nlinarith
  exact ⟨hmpd, hval0, hlt, fun h ↦ not_lt_of_ge ((mem_emptyOptSol_iff ..).mp h (some 0)) hlt⟩

end IntermediateMpd

/-! ### 4. Section 7 Cluster Subproblem (Eq. (10)) and Heuristic Descent -/

section Applications

variable {X : Type*} [MetricSpace X]

/-- Section 7 cluster objective Eq. (10) (`MSS_Location_problems.tex:L1328`):
for a cluster $x : \mathrm{Fin}\; m \to \mathrm{Option}\; X$ (where `none` represents the virtual
point $\aleph$), $F_{\mathrm{cluster}}(z) = \sum_{j=1}^m d'(x_j, z)^q$ with $\alpha = 1/2$. -/
noncomputable def clusterObj {m : ℕ} (q C : ℝ) (x : Fin m → Option X) (z : Option X) : ℝ :=
  ∑ j : Fin m, emptyDistPow q C (1 / 2) (x j) z

/-- Section 7 reduction (`MSS_Location_problems.tex:L1328-1332`): for a cluster with real points
indexed by `realPts` and `virtCount` virtual points (`none`), at $z = \mathrm{some}\; y$ the
virtual points contribute the constant offset $\mathrm{virtCount} \cdot \frac{1}{2} C$, while at
$z = \mathrm{none}$ (`\aleph`) the virtual points contribute $0$. -/
theorem clusterObj_some_and_none {m : ℕ} (q C : ℝ) (x : Fin m → Option X) (y : X) :
    clusterObj q C x (some y) =
      (∑ j ∈ Finset.univ.filter (fun j ↦ (x j).isSome),
        min (dist ((x j).getD y) y ^ q) C) +
        ((Finset.univ.filter (fun j ↦ (x j).isNone)).card : ℝ) * (1 / 2 * C) ∧
      clusterObj q C x none =
        ((Finset.univ.filter (fun j ↦ (x j).isSome)).card : ℝ) * (1 / 2 * C) := by
  classical
  set S_some := Finset.univ.filter (fun j : Fin m ↦ (x j).isSome)
  set S_none := Finset.univ.filter (fun j : Fin m ↦ (x j).isNone)
  have hunion : S_some ∪ S_none = Finset.univ := by
    ext j
    simp only [S_some, S_none, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    cases x j <;> simp
  have hdisj : Disjoint S_some S_none := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [S_some, S_none, Finset.mem_filter] at h1 h2
    cases hx : x j <;> simp [hx] at h1 h2
  refine ⟨?_, ?_⟩
  · unfold clusterObj
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hs := (Finset.mem_filter.mp hj).2
      rcases hx : x j with _ | a
      · simp [hx] at hs
      · simp
    · calc
        ∑ j ∈ S_none, emptyDistPow q C (1 / 2) (x j) (some y) =
            ∑ _j ∈ S_none, (1 / 2 * C) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hn := (Finset.mem_filter.mp hj).2
          rcases hx : x j with _ | a
          · simp
          · simp [hx] at hn
        _ = (S_none.card : ℝ) * (1 / 2 * C) := by simp
  · unfold clusterObj
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ j ∈ S_some, emptyDistPow q C (1 / 2) (x j) none =
        (S_some.card : ℝ) * (1 / 2 * C) := by
      calc
        ∑ j ∈ S_some, emptyDistPow q C (1 / 2) (x j) none = ∑ _j ∈ S_some, (1 / 2 * C) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hs := (Finset.mem_filter.mp hj).2
          rcases hx : x j with _ | a
          · simp [hx] at hs
          · simp
        _ = (S_some.card : ℝ) * (1 / 2 * C) := by simp
    have h2 : ∑ j ∈ S_none, emptyDistPow q C (1 / 2) (x j) none = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hn := (Finset.mem_filter.mp hj).2
      rcases hx : x j with _ | a
      · simp
      · simp [hx] at hn
    rw [h1, h2, add_zero]

/-- Section 8.1 active-set heuristic descent (`MSS_Location_problems.tex:L1477-1480`): starting
from any point $x \in X$, if $\xi^* \in \mathcal{X}^*(\mathrm{active}_C(x))$, then
$f_C(\xi^*, \mathcal{A}) \le f_C(x, \mathcal{A})$ (the objective function value never increases). -/
theorem cutoffObj_le_of_mem_optSol_activePts {q C : ℝ} {A : Finset X} {x ξ : X}
    (hξ : ξ ∈ optSol q (activePts q C A x)) :
    cutoffObj q C A ξ ≤ cutoffObj q C A x := by
  classical
  have hconst : A \ activePts q C A x = constPts q C A x := by
    ext a
    simp only [Finset.mem_sdiff, mem_activePts_iff, mem_constPts_iff, not_and, not_le]
    exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha, h ha⟩, fun ⟨ha, h⟩ ↦ ⟨ha, fun _ ↦ h⟩⟩
  calc
    cutoffObj q C A ξ ≤ barycenterObj q (activePts q C A x) ξ + C * (A \ activePts q C A x).card :=
      cutoffObj_le_barycenterObj_add_sdiff q C (activePts_subset q C A x) ξ
    _ ≤ barycenterObj q (activePts q C A x) x + C * (constPts q C A x).card := by
      rw [hconst]
      linarith [(mem_optSol_iff ..).mp hξ x]
    _ = cutoffObj q C A x := (cutoffObj_eq_barycenterObj_activePts_add q C A x).symm

end Applications

end Papers.arxiv_2203_00910
