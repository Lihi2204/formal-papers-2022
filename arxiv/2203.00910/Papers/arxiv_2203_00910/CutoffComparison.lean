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

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Papers.arxiv_2203_00910.FamilyObjectives
public import Papers.arxiv_2203_00910.LocalStructure

/-!
# Comparing $\mathrm{Bar}_C$ and $\mathrm{Bar}$ (Section 4)

This module formalizes Section 4 of `arXiv:2203.00910v1`, comparing the cutoff location problem
$\mathrm{Bar}_C(\mathcal{A})$ against the classical Weber / barycenter problem
$\mathrm{Bar}(\mathcal{A})$ across all diameter and cutoff regimes:

* Lemma 14: condition `(a)` ($\mathcal{Z}^* = \mathcal{Z}_C^*$) implies
  condition `(b)` ($\mathcal{X}^* \subseteq \mathcal{X}_C^*$).
* Example 1: one-dimensional counterexample to `(b) => (a)`.
* Lemma 15: midpoint optimality $\bar{x} = \frac{1}{2}(a + b)$ for
  two points under any norm (in particular any $\ell_p$-norm, $1 \le p \le \infty$) and $q \ge 1$.
* Theorem 16: strict inequality $\mathcal{Z}_C^* < \mathcal{Z}^*$ for
  large diameter ($\mathrm{diam}(\mathcal{A}) > 2 C$ when $q = 1$, and
  $\mathrm{diam}(\mathcal{A}) > 2 C^{1/q}$ when $q > 1$ on $\ell_p$).
* Theorem 17: under `(conv)` and $\mathrm{diam}(\mathcal{A}) \le C^{1/q}$,
  both $\mathcal{Z}^* = \mathcal{Z}_C^*$ and $\mathcal{X}^* \subseteq \mathcal{X}_C^*$ hold.
* Examples 2–5: intermediate-diameter regime $C^{1/q} < \mathrm{diam}(\mathcal{A}) \le
  2 C^{1/q}$ where `(a)` and `(b)` may either hold or fail.
* Lemma 18 (`MSS_Location_problems.tex:L872`): small-cutoff ($|\mathrm{active}_C(\xi^*)| = 1$,
  $\xi^* \in \mathcal{A}$) and large-cutoff ($|\mathrm{active}_C(\xi^*)| = n$,
  $\mathcal{Z}^* = \mathcal{Z}_C^*$, $\mathcal{X}^* = \mathcal{X}_C^*$) characterizations.
-/

public section

open Filter Finset Metric Set WithLp
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2203_00910

/-! ### 1. Implication `(a) => (b)` and Counterexample to `(b) => (a)` -/

section AtoB

variable {X : Type*} [MetricSpace X]

/-- Lemma 14: if condition `(a)` holds ($\mathcal{Z}^*(\mathcal{A}) =
\mathcal{Z}_C^*(\mathcal{A})$), then condition `(b)` holds as well
($\mathcal{X}^*(\mathcal{A}) \subseteq \mathcal{X}_C^*(\mathcal{A})$). -/
theorem optSol_subset_cutoffOptSol_of_optVal_eq {C : ℝ} (hC : 0 ≤ C) (q : ℝ) (A : Finset X)
    (ha : optVal q A = cutoffOptVal q C A) :
    optSol q A ⊆ cutoffOptSol q C A := by
  intro ξ hξ
  rw [mem_cutoffOptSol_iff_eq_cutoffOptVal hC]
  have hξ_val : barycenterObj q A ξ = optVal q A := (mem_optSol_iff_eq_optVal q A ξ).mp hξ
  refine le_antisymm ?_ (cutoffOptVal_le_cutoffObj hC q A ξ)
  calc
    cutoffObj q C A ξ ≤ barycenterObj q A ξ := cutoffObj_le_barycenterObj q C A ξ
    _ = optVal q A := hξ_val
    _ = cutoffOptVal q C A := ha

/-- Indexed-family companion to Lemma 14. -/
lemma familyOptSol_subset_familyCutoffOptSol_of_eq {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (q : ℝ)
    (a : Fin n → X) (ha : familyOptVal q a = familyCutoffOptVal q C a) :
    familyOptSol q a ⊆ familyCutoffOptSol q C a := by
  intro ξ hξ
  rw [mem_familyCutoffOptSol_iff_eq_familyCutoffOptVal hC]
  have hξ_val : familyBarycenterObj q a ξ = familyOptVal q a :=
    (mem_familyOptSol_iff_eq_familyOptVal q a ξ).mp hξ
  refine le_antisymm ?_ (familyCutoffOptVal_le_familyCutoffObj hC q a ξ)
  calc
    familyCutoffObj q C a ξ ≤ familyBarycenterObj q a ξ :=
      familyCutoffObj_le_familyBarycenterObj q C a ξ
    _ = familyOptVal q a := hξ_val
    _ = familyCutoffOptVal q C a := ha

/-- Point configuration $a_1 = a_2 = 0, a_3 = C + \varepsilon, a_4 = -C - \varepsilon$ in
$\mathbb{R}$ from Example 1. -/
def example1Pts (C ε : ℝ) : Fin 4 → ℝ :=
  ![0, 0, C + ε, -(C + ε)]

/-- Example 1: for $a = (0, 0, C + \varepsilon, -C - \varepsilon)$ in
$\mathbb{R}$ with $C > 0$, $\varepsilon > 0$, and $q = 1$, both optimal solution sets equal
$\{0\}$, while $\mathcal{Z}_C^*(a) = 2 C < 2(C + \varepsilon) = \mathcal{Z}^*(a)$ (disproving the
converse `(b) => (a)`). -/
theorem example1_sol_eq_and_cutoffOptVal_lt {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    familyOptSol 1 (example1Pts C ε) = {0} ∧
      familyCutoffOptSol 1 C (example1Pts C ε) = {0} ∧
      familyOptVal 1 (example1Pts C ε) = 2 * (C + ε) ∧
      familyCutoffOptVal 1 C (example1Pts C ε) = 2 * C ∧
      familyCutoffOptVal 1 C (example1Pts C ε) < familyOptVal 1 (example1Pts C ε) := by
  have h_cl_eval : ∀ x : ℝ,
      familyBarycenterObj 1 (example1Pts C ε) x =
        2 * |x| + |x - (C + ε)| + |x + (C + ε)| := by
    intro x
    simp only [familyBarycenterObj_def, example1Pts, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Real.rpow_one, Real.dist_eq, sub_zero, sub_neg_eq_add]
    ring
  have h_cut_eval : ∀ x : ℝ,
      familyCutoffObj 1 C (example1Pts C ε) x =
        2 * min |x| C + min |x - (C + ε)| C + min |x + (C + ε)| C := by
    intro x
    simp only [familyCutoffObj_def, example1Pts, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Real.rpow_one, Real.dist_eq, sub_zero, sub_neg_eq_add]
    ring
  have h_cl_0 : familyBarycenterObj 1 (example1Pts C ε) 0 = 2 * (C + ε) := by
    rw [h_cl_eval]
    have hpos : 0 ≤ C + ε := by linarith
    rw [abs_zero, zero_sub, zero_add, abs_neg, abs_of_nonneg hpos]
    ring
  have h_cl_gt : ∀ x : ℝ, x ≠ 0 → 2 * (C + ε) < familyBarycenterObj 1 (example1Pts C ε) x := by
    intro x hx
    rw [h_cl_eval]
    have hpos : 0 < |x| := abs_pos.mpr hx
    have htri : 2 * (C + ε) ≤ |x - (C + ε)| + |x + (C + ε)| := by
      have h1 := abs_sub_le (C + ε) (-x) (-(C + ε))
      have h2 : |C + ε - (-x)| = |x + (C + ε)| := by ring_nf
      have h3 : |-x - -(C + ε)| = |x - (C + ε)| := by
        rw [← abs_neg]
        ring_nf
      have h4 : |C + ε - -(C + ε)| = 2 * (C + ε) := by
        have : C + ε - -(C + ε) = 2 * (C + ε) := by ring
        rw [this, abs_of_nonneg (by linarith)]
      linarith
    linarith
  have h_cut_0 : familyCutoffObj 1 C (example1Pts C ε) 0 = 2 * C := by
    rw [h_cut_eval]
    have hpos : C ≤ C + ε := by linarith
    have hpos0 : 0 ≤ C + ε := by linarith
    rw [abs_zero, min_eq_left hC.le, zero_sub, zero_add, abs_neg, abs_of_nonneg hpos0,
      min_eq_right hpos]
    ring
  have h_cut_gt : ∀ x : ℝ, x ≠ 0 → 2 * C < familyCutoffObj 1 C (example1Pts C ε) x := by
    intro x hx
    rw [h_cut_eval]
    rcases le_or_gt C |x| with hge | hlt
    · have hm1 : min |x| C = C := min_eq_right hge
      have hsum_pos : 0 < min |x - (C + ε)| C + min |x + (C + ε)| C := by
        have hnn1 : 0 ≤ min |x - (C + ε)| C := le_min (abs_nonneg _) hC.le
        have hnn2 : 0 ≤ min |x + (C + ε)| C := le_min (abs_nonneg _) hC.le
        by_cases hx1 : x = C + ε
        · subst hx1
          have h2p : 0 < min |C + ε + (C + ε)| C :=
            lt_min (abs_pos.mpr (by linarith)) hC
          linarith
        · have h1p : 0 < min |x - (C + ε)| C :=
            lt_min (abs_pos.mpr (sub_ne_zero.mpr hx1)) hC
          linarith
      linarith
    · rcases lt_trichotomy x 0 with hneg | rfl | hpos
      · have habs : |x| = -x := abs_of_neg hneg
        have hm1 : min |x| C = -x := by rw [habs]; exact min_eq_left (by linarith)
        have h_far : C ≤ |x - (C + ε)| := by
          rw [abs_of_neg (by linarith)]
          linarith
        have hm2 : min |x - (C + ε)| C = C := min_eq_right h_far
        have hm3 : C + x ≤ min |x + (C + ε)| C :=
          le_min (by rw [abs_of_pos (by linarith)]; linarith) (by linarith)
        linarith
      · exact (hx rfl).elim
      · have habs : |x| = x := abs_of_pos hpos
        have hm1 : min |x| C = x := by rw [habs]; exact min_eq_left (by linarith)
        have h_far : C ≤ |x + (C + ε)| := by
          rw [abs_of_pos (by linarith)]
          linarith
        have hm3 : min |x + (C + ε)| C = C := min_eq_right h_far
        have hm2 : C - x ≤ min |x - (C + ε)| C :=
          le_min (by rw [abs_of_neg (by linarith)]; linarith) (by linarith)
        linarith
  have h_optSol : familyOptSol 1 (example1Pts C ε) = {0} := by
    ext x
    simp only [mem_familyOptSol_iff, mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      linarith [hx 0, h_cl_0, h_cl_gt x hne]
    · rintro rfl y
      by_cases hy : y = 0
      · subst hy; exact le_rfl
      · exact (h_cl_0.trans_lt (h_cl_gt y hy)).le
  have h_cutSol : familyCutoffOptSol 1 C (example1Pts C ε) = {0} := by
    ext x
    simp only [mem_familyCutoffOptSol_iff, mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      linarith [hx 0, h_cut_0, h_cut_gt x hne]
    · rintro rfl y
      by_cases hy : y = 0
      · subst hy; exact le_rfl
      · exact (h_cut_0.trans_lt (h_cut_gt y hy)).le
  have h0_cl : (0 : ℝ) ∈ familyOptSol 1 (example1Pts C ε) := by simp [h_optSol]
  have h0_cut : (0 : ℝ) ∈ familyCutoffOptSol 1 C (example1Pts C ε) := by simp [h_cutSol]
  have hv_cl : familyOptVal 1 (example1Pts C ε) = 2 * (C + ε) := by
    rw [← (mem_familyOptSol_iff_eq_familyOptVal 1 (example1Pts C ε) 0).mp h0_cl, h_cl_0]
  have hv_cut : familyCutoffOptVal 1 C (example1Pts C ε) = 2 * C := by
    rw [← (mem_familyCutoffOptSol_iff_eq_familyCutoffOptVal hC.le 1 (example1Pts C ε) 0).mp h0_cut,
      h_cut_0]
  exact ⟨h_optSol, h_cutSol, hv_cl, hv_cut, by linarith⟩

end AtoB

/-! ### 2. Midpoint Optimality & Large Diameter -/

section LargeDiam

/-- Core two-point norm inequality for Lemma 15: in any real normed
space $E$ and for all $q \ge 1$, the midpoint $\bar{x} = \frac{1}{2}(a + b)$ minimizes
$\|a - x\|^q + \|b - x\|^q$ with value $2 \cdot (\|a - b\| / 2)^q$. -/
theorem two_mul_rpow_half_norm_le_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq : 1 ≤ q) (a b x : E) :
    let m : E := (2 : ℝ)⁻¹ • (a + b)
    ‖a - m‖ ^ q + ‖b - m‖ ^ q = 2 * (‖a - b‖ / 2) ^ q ∧
      2 * (‖a - b‖ / 2) ^ q ≤ ‖a - x‖ ^ q + ‖b - x‖ ^ q := by
  intro m
  have ha_sub : a - m = (2 : ℝ)⁻¹ • (a - b) := by
    calc
      a - (2 : ℝ)⁻¹ • (a + b) = (1 : ℝ) • a - (2 : ℝ)⁻¹ • a - (2 : ℝ)⁻¹ • b := by
        rw [one_smul, smul_add, sub_add_eq_sub_sub]
      _ = ((1 : ℝ) - (2 : ℝ)⁻¹) • a - (2 : ℝ)⁻¹ • b := by rw [sub_smul]
      _ = (2 : ℝ)⁻¹ • (a - b) := by norm_num [smul_sub]
  have hb_sub : b - m = (2 : ℝ)⁻¹ • (b - a) := by
    calc
      b - (2 : ℝ)⁻¹ • (a + b) = (1 : ℝ) • b - (2 : ℝ)⁻¹ • a - (2 : ℝ)⁻¹ • b := by
        rw [one_smul, smul_add, sub_add_eq_sub_sub]
      _ = ((1 : ℝ) - (2 : ℝ)⁻¹) • b - (2 : ℝ)⁻¹ • a := by
        rw [sub_smul]
        abel
      _ = (2 : ℝ)⁻¹ • (b - a) := by norm_num [smul_sub]
  have hnorm_a : ‖a - m‖ = ‖a - b‖ / 2 := by
    rw [ha_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  have hnorm_b : ‖b - m‖ = ‖a - b‖ / 2 := by
    rw [hb_sub, norm_smul, Real.norm_of_nonneg (by norm_num), norm_sub_rev]
    ring
  refine ⟨by rw [hnorm_a, hnorm_b]; ring, ?_⟩
  have htri : ‖a - b‖ / 2 ≤ (2 : ℝ)⁻¹ * ‖a - x‖ + (2 : ℝ)⁻¹ * ‖b - x‖ := by
    have h1 : ‖a - b‖ ≤ ‖a - x‖ + ‖x - b‖ := by
      have : a - b = (a - x) + (x - b) := by abel
      rw [this]
      exact norm_add_le _ _
    rw [norm_sub_rev x b] at h1
    linarith
  have hmono :
      (‖a - b‖ / 2) ^ q ≤ ((2 : ℝ)⁻¹ * ‖a - x‖ + (2 : ℝ)⁻¹ * ‖b - x‖) ^ q :=
    Real.rpow_le_rpow (by positivity) htri (by linarith)
  have hconv :
      ((2 : ℝ)⁻¹ * ‖a - x‖ + (2 : ℝ)⁻¹ * ‖b - x‖) ^ q ≤
        (2 : ℝ)⁻¹ * ‖a - x‖ ^ q + (2 : ℝ)⁻¹ * ‖b - x‖ ^ q := by
    simpa [smul_eq_mul] using
      (convexOn_rpow hq).2 (mem_Ici.mpr (norm_nonneg _)) (mem_Ici.mpr (norm_nonneg _))
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  linarith

/-- Lemma 15: for any two points $a, b \in \mathbb{R}^k$, any
$\ell_p$-norm ($1 \le p \le \infty$), and any $q \ge 1$, the midpoint $\frac{1}{2}(a + b)$
minimizes $\|a - x\|^q + \|b - x\|^q$ (and belongs to $\mathcal{X}^*(\{a, b\})$). -/
theorem midpoint_mem_optSol_pair_piLp {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ} (hq : 1 ≤ q)
    (a b : PiLp p (fun _ : Fin k ↦ ℝ)) :
    (∀ x : PiLp p (fun _ : Fin k ↦ ℝ),
      ‖a - (2 : ℝ)⁻¹ • (a + b)‖ ^ q + ‖b - (2 : ℝ)⁻¹ • (a + b)‖ ^ q ≤
        ‖a - x‖ ^ q + ‖b - x‖ ^ q) ∧
      (2 : ℝ)⁻¹ • (a + b) ∈ optSol q ({a, b} : Finset (PiLp p (fun _ : Fin k ↦ ℝ))) := by
  classical
  refine ⟨fun x ↦ ?_, ?_⟩
  · obtain ⟨heq, hle⟩ := two_mul_rpow_half_norm_le_add hq a b x
    rwa [heq]
  · rw [mem_optSol_iff]
    intro x
    by_cases hab : a = b
    · subst hab
      have hm : (2 : ℝ)⁻¹ • (a + a) = a := by
        rw [← two_smul ℝ a, smul_smul]
        norm_num
      rw [hm]
      simp [Real.zero_rpow (by linarith : q ≠ 0), Real.rpow_nonneg dist_nonneg q]
    · simp only [barycenterObj_def, Finset.sum_pair hab, dist_eq_norm]
      rw [norm_sub_rev x a, norm_sub_rev x b,
        norm_sub_rev ((2 : ℝ)⁻¹ • (a + b)) a, norm_sub_rev ((2 : ℝ)⁻¹ • (a + b)) b]
      obtain ⟨heq, hle⟩ := two_mul_rpow_half_norm_le_add hq a b x
      rwa [heq]

/-- Theorem 16(i): on any nonempty proper metric space, if $C > 0$,
$q = 1$, and $\mathrm{diam}(\mathcal{A}) > 2 C$, then
$\mathcal{Z}_C^*(\mathcal{A}) < \mathcal{Z}^*(\mathcal{A})$. -/
theorem cutoffOptVal_lt_optVal_of_two_mul_lt_diam_one {X : Type*} [MetricSpace X]
    [ProperSpace X] [Nonempty X] {C : ℝ} (hC : 0 < C) {A : Finset X}
    (hdiam : 2 * C < Metric.diam (A : Set X)) :
    cutoffOptVal 1 C A < optVal 1 A := by
  classical
  have hA : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hdiam
    linarith
  obtain ⟨a, ha, b, hb, hab_diam⟩ := exists_dist_eq_diam_coe hA
  have hab_gt : 2 * C < dist a b := by linarith
  have hab_ne : a ≠ b := by
    intro h_eq
    subst h_eq
    rw [dist_self] at hab_gt
    linarith
  obtain ⟨ξ, hξ⟩ := optSol_nonempty zero_lt_one A
  have hξ_val : barycenterObj 1 A ξ = optVal 1 A := (mem_optSol_iff_eq_optVal 1 A ξ).mp hξ
  have hsum_gt : 2 * C < dist ξ a ^ (1 : ℝ) + dist ξ b ^ (1 : ℝ) := by
    simp only [Real.rpow_one]
    have htri : dist a b ≤ dist a ξ + dist ξ b := dist_triangle a ξ b
    rw [dist_comm a ξ] at htri
    linarith
  have hstrict : cutoffObj 1 C A ξ < barycenterObj 1 A ξ := by
    rw [cutoffObj_def, barycenterObj_def]
    refine Finset.sum_lt_sum (fun x _ ↦ min_le_left _ _) ?_
    by_cases hxa : C < dist ξ a ^ (1 : ℝ)
    · exact ⟨a, ha, min_lt_of_right_lt hxa⟩
    · have hxb : C < dist ξ b ^ (1 : ℝ) := by linarith
      exact ⟨b, hb, min_lt_of_right_lt hxb⟩
  calc
    cutoffOptVal 1 C A ≤ cutoffObj 1 C A ξ := cutoffOptVal_le_cutoffObj hC.le 1 A ξ
    _ < barycenterObj 1 A ξ := hstrict
    _ = optVal 1 A := hξ_val

/-- Theorem 16(ii): for any $\ell_p$-norm on $\mathbb{R}^k$
($1 \le p \le \infty$), $q > 1$, and $C > 0$, if $\mathrm{diam}(\mathcal{A}) > 2 C^{1/q}$, then
$\mathcal{Z}_C^*(\mathcal{A}) < \mathcal{Z}^*(\mathcal{A})$. -/
theorem cutoffOptVal_lt_optVal_of_two_mul_rpow_lt_diam_piLp {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {q C : ℝ} (hq : 1 < q) (hC : 0 < C) {A : Finset (PiLp p (fun _ : Fin k ↦ ℝ))}
    (hdiam : 2 * C ^ (1 / q) < Metric.diam (A : Set (PiLp p (fun _ : Fin k ↦ ℝ)))) :
    cutoffOptVal q C A < optVal q A := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hA : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    rw [Finset.coe_empty, Metric.diam_empty] at hdiam
    have hpos : 0 < C ^ (1 / q) := Real.rpow_pos_of_pos hC _
    linarith
  obtain ⟨a, ha, b, hb, hab_diam⟩ := exists_dist_eq_diam_coe hA
  have hab_gt : 2 * C ^ (1 / q) < dist a b := by linarith
  obtain ⟨ξ, hξ⟩ := optSol_nonempty hq0 A
  have hξ_val : barycenterObj q A ξ = optVal q A := (mem_optSol_iff_eq_optVal q A ξ).mp hξ
  have hsum_gt : 2 * C < dist ξ a ^ q + dist ξ b ^ q := by
    obtain ⟨_, hmid⟩ := two_mul_rpow_half_norm_le_add hq.le a b ξ
    have hhalf_gt : C ^ (1 / q) < ‖a - b‖ / 2 := by
      rw [← dist_eq_norm]
      linarith
    have hpow_gt : C < (‖a - b‖ / 2) ^ q := by
      calc
        C = (C ^ (1 / q)) ^ q := by
          rw [← Real.rpow_mul hC.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
        _ < (‖a - b‖ / 2) ^ q :=
          Real.rpow_lt_rpow (Real.rpow_nonneg hC.le _) hhalf_gt hq0
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev ξ a, norm_sub_rev ξ b]
    linarith
  have hstrict : cutoffObj q C A ξ < barycenterObj q A ξ := by
    rw [cutoffObj_def, barycenterObj_def]
    refine Finset.sum_lt_sum (fun x _ ↦ min_le_left _ _) ?_
    by_cases hxa : C < dist ξ a ^ q
    · exact ⟨a, ha, min_lt_of_right_lt hxa⟩
    · have hxb : C < dist ξ b ^ q := by linarith
      exact ⟨b, hb, min_lt_of_right_lt hxb⟩
  calc
    cutoffOptVal q C A ≤ cutoffObj q C A ξ := cutoffOptVal_le_cutoffObj hC.le q A ξ
    _ < barycenterObj q A ξ := hstrict
    _ = optVal q A := hξ_val

end LargeDiam

/-! ### 3. Small-Diameter Equivalence Under `(conv)` -/

section IgnoreCut

/-- Theorem 17: on any nonempty proper real normed space (including
$\mathbb{R}^k$ under any norm), if `(conv)` holds for $\mathcal{A}$, $q > 0$, $C > 0$, and
$\mathrm{diam}(\mathcal{A}) \le C^{1/q}$, then $\mathcal{Z}^*(\mathcal{A}) =
\mathcal{Z}_C^*(\mathcal{A})$ and $\mathcal{X}^*(\mathcal{A}) \subseteq
\mathcal{X}_C^*(\mathcal{A})$. -/
theorem optVal_eq_cutoffOptVal_and_subset_of_diam_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [Nonempty E] {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    {A : Finset E} (hconv : ConvexHullLocalization q A)
    (hdiam : Metric.diam (A : Set E) ≤ C ^ (1 / q)) :
    optVal q A = cutoffOptVal q C A ∧ optSol q A ⊆ cutoffOptSol q C A := by
  have heq : optVal q A = cutoffOptVal q C A := by
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp [optVal_def, cutoffOptVal_def]
    · obtain ⟨η, hη_cut, hη_hull⟩ := cutoffOptSol_inter_convexHull_nonempty hq hC hA hconv
      have hdist_le : ∀ a ∈ A, dist η a ^ q ≤ C := by
        intro a ha
        rw [dist_rpow_le_iff hq hC.le]
        have hsub : (A : Set E) ⊆ closedBall a (Metric.diam (A : Set E)) := by
          intro b hb
          rw [mem_closedBall]
          exact dist_le_diam_coe hb ha
        have hhull : convexHull ℝ (A : Set E) ⊆ closedBall a (Metric.diam (A : Set E)) :=
          convexHull_min hsub (convex_closedBall a _)
        exact (mem_closedBall.mp (hhull hη_hull)).trans hdiam
      have hobj_eq : cutoffObj q C A η = barycenterObj q A η := by
        rw [cutoffObj_def, barycenterObj_def]
        exact Finset.sum_congr rfl fun a ha ↦ min_eq_left (hdist_le a ha)
      have hη_val : cutoffObj q C A η = cutoffOptVal q C A :=
        (mem_cutoffOptSol_iff_eq_cutoffOptVal hC.le q A η).mp hη_cut
      refine le_antisymm ?_ (cutoffOptVal_le_optVal hC.le q A)
      calc
        optVal q A ≤ barycenterObj q A η := optVal_le_barycenterObj q A η
        _ = cutoffObj q C A η := hobj_eq.symm
        _ = cutoffOptVal q C A := hη_val
  exact ⟨heq, optSol_subset_cutoffOptSol_of_optVal_eq hC.le q A heq⟩

end IgnoreCut

/-! ### 4. Intermediate-Diameter Examples 2–5 (`MSS_Location_problems.tex:L776-834`) -/

section Examples

/-- Point family $a_1 = \dots = a_n = 0, a_{n+1} = C - \varepsilon, a_{n+2} = -(C - \varepsilon)$
in $\mathbb{R}$ from Example 2. -/
def example2Pts (n : ℕ) (C ε : ℝ) (i : Fin (n + 2)) : ℝ :=
  if (i : ℕ) < n then 0 else if (i : ℕ) = n then C - ε else -(C - ε)

/-- Example 2: for $n \ge 2$, $C > 0$, and $0 < \varepsilon < C / 2$,
the family `example2Pts n C ε` has range diameter $2 C - 2 \varepsilon \in (C, 2 C]$ while
$\mathcal{X}^* = \mathcal{X}_C^* = \{0\}$ and
$\mathcal{Z}^* = \mathcal{Z}_C^* = 2(C - \varepsilon)$. -/
theorem example2_intermediate_diam_holds {n : ℕ} (hn : 2 ≤ n) {C ε : ℝ} (hC : 0 < C)
    (hε : 0 < ε) (hεC : ε < C / 2) :
    let a := example2Pts n C ε
    C < Metric.diam (range a) ∧ Metric.diam (range a) ≤ 2 * C ∧
      familyOptSol 1 a = {0} ∧ familyCutoffOptSol 1 C a = {0} ∧
      familyOptVal 1 a = familyCutoffOptVal 1 C a := by
  intro a
  set d : ℝ := C - ε
  have hd_def : d = C - ε := rfl
  have hd_pos : 0 < d := by linarith
  have hd_gt_half : C / 2 < d := by linarith
  have hd_lt_C : d < C := by linarith
  have hrange : Set.range a = ({0, d, -d} : Set ℝ) := by
    ext y
    simp only [Set.mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp [a, example2Pts, d]
      split_ifs with h1 h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp [a, example2Pts, Nat.zero_lt_of_lt (by omega : 1 < n)]
      · refine ⟨⟨n, by omega⟩, ?_⟩
        simp [a, example2Pts, d]
      · refine ⟨⟨n + 1, by omega⟩, ?_⟩
        have h1 : ¬ n + 1 < n := by omega
        simp [a, example2Pts, d, h1]
  have hdiam_eq : Metric.diam (range a) = 2 * d := by
    rw [hrange]
    have hbdd : Bornology.IsBounded ({0, d, -d} : Set ℝ) :=
      (Set.toFinite ({0, d, -d} : Set ℝ)).isBounded
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) <;>
        · rw [Real.dist_eq]
          rw [abs_le]
          constructor <;> linarith
    · have hmem1 : d ∈ ({0, d, -d} : Set ℝ) := by simp
      have hmem2 : -d ∈ ({0, d, -d} : Set ℝ) := by simp
      have hd_pair : dist d (-d) ≤ Metric.diam ({0, d, -d} : Set ℝ) :=
        Metric.dist_le_diam_of_mem hbdd hmem1 hmem2
      have hval : dist d (-d) = 2 * d := by
        rw [Real.dist_eq, sub_neg_eq_add, abs_of_nonneg (by linarith)]
        ring
      linarith
  have hsum_split : ∀ (g : ℝ → ℝ),
      ∑ i : Fin (n + 2), g (a i) = (n : ℝ) * g 0 + g d + g (-d) := by
    intro g
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast : a (Fin.last (n + 1)) = -d := by
      have h1 : ¬ n + 1 < n := by omega
      simp [a, example2Pts, d, h1]
    have hpen : a (Fin.castSucc (Fin.last n)) = d := by
      simp [a, example2Pts, d]
    have hinit : ∑ i : Fin n, g (a (Fin.castSucc (Fin.castSucc i))) = (n : ℝ) * g 0 := by
      have hcongr : ∀ i : Fin n, a (Fin.castSucc (Fin.castSucc i)) = 0 := by
        intro i
        simp [a, example2Pts, i.isLt]
      simp [hcongr]
    rw [hlast, hpen, hinit]
  have h_cl_eval : ∀ x : ℝ, familyBarycenterObj 1 a x = (n : ℝ) * |x| + |x - d| + |x + d| := by
    intro x
    rw [familyBarycenterObj_def]
    have := hsum_split (fun y ↦ dist x y ^ (1 : ℝ))
    simpa [Real.rpow_one, Real.dist_eq, sub_neg_eq_add] using this
  have h_cut_eval : ∀ x : ℝ,
      familyCutoffObj 1 C a x = (n : ℝ) * min |x| C + min |x - d| C + min |x + d| C := by
    intro x
    rw [familyCutoffObj_def]
    have := hsum_split (fun y ↦ min (dist x y ^ (1 : ℝ)) C)
    simpa [Real.rpow_one, Real.dist_eq, sub_neg_eq_add] using this
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h_cl_0 : familyBarycenterObj 1 a 0 = 2 * d := by
    rw [h_cl_eval, abs_zero, mul_zero, zero_add, zero_sub, zero_add, abs_neg,
      abs_of_nonneg hd_pos.le]
    ring
  have h_cl_gt : ∀ x : ℝ, x ≠ 0 → 2 * d < familyBarycenterObj 1 a x := by
    intro x hx
    rw [h_cl_eval]
    have hx_pos : 0 < |x| := abs_pos.mpr hx
    have hnx : 0 < (n : ℝ) * |x| := mul_pos (by linarith) hx_pos
    have htri : 2 * d ≤ |x - d| + |x + d| := by
      have h1 := abs_sub_le d (-x) (-d)
      have h2 : |d - (-x)| = |x + d| := by ring_nf
      have h3 : |-x - -d| = |x - d| := by rw [← abs_neg]; ring_nf
      have h4 : |d - -d| = 2 * d := by
        have : d - -d = 2 * d := by ring
        rw [this, abs_of_nonneg (by linarith)]
      linarith
    linarith
  have h_cut_0 : familyCutoffObj 1 C a 0 = 2 * d := by
    rw [h_cut_eval, abs_zero, min_eq_left hC.le, mul_zero, zero_add, zero_sub, zero_add,
      abs_neg, abs_of_nonneg hd_pos.le, min_eq_left hd_lt_C.le]
    ring
  have h_cut_gt : ∀ x : ℝ, x ≠ 0 → 2 * d < familyCutoffObj 1 C a x := by
    intro x hx
    rw [h_cut_eval]
    rcases le_or_gt C |x| with hge | hlt
    · have hm1 : min |x| C = C := min_eq_right hge
      have hnn1 : 0 ≤ min |x - d| C := le_min (abs_nonneg _) hC.le
      have hnn2 : 0 ≤ min |x + d| C := le_min (abs_nonneg _) hC.le
      have hnC : 2 * C ≤ (n : ℝ) * C := by nlinarith
      rw [hm1]
      linarith
    · rcases le_or_gt |x| ε with hle_eps | hgt_eps
      · have hm1 : min |x| C = |x| := min_eq_left hlt.le
        have hd1 : |x - d| ≤ C := by
          have := abs_sub_abs_le_abs_sub x d
          rw [abs_le]
          rw [abs_le] at hle_eps
          constructor <;> dsimp [d] <;> linarith
        have hd2 : |x + d| ≤ C := by
          rw [abs_le]
          rw [abs_le] at hle_eps
          constructor <;> dsimp [d] <;> linarith
        rw [hm1, min_eq_left hd1, min_eq_left hd2, ← h_cl_eval x]
        exact h_cl_gt x hx
      · have hm1 : min |x| C = |x| := min_eq_left hlt.le
        have hnx : 2 * |x| ≤ (n : ℝ) * |x| := by nlinarith [abs_nonneg x]
        rcases lt_trichotomy x 0 with hneg | rfl | hpos
        · have habs : |x| = -x := abs_of_neg hneg
          have hfar : C ≤ |x - d| := by
            rw [abs_of_neg (by linarith)]
            rw [habs] at hgt_eps
            linarith
          have hm2 : min |x - d| C = C := min_eq_right hfar
          have hm3 : d + x ≤ min |x + d| C :=
            le_min (by have := le_abs_self (x + d); linarith) (by linarith)
          rw [hm1, hm2, habs]
          rw [habs] at hnx hgt_eps
          linarith
        · exact (hx rfl).elim
        · have habs : |x| = x := abs_of_pos hpos
          have hfar : C ≤ |x + d| := by
            rw [abs_of_pos (by linarith)]
            rw [habs] at hgt_eps
            linarith
          have hm3 : min |x + d| C = C := min_eq_right hfar
          have hm2 : d - x ≤ min |x - d| C :=
            le_min (by have := neg_le_abs (x - d); linarith) (by linarith)
          rw [hm1, hm3, habs]
          rw [habs] at hnx hgt_eps
          linarith
  have h_optSol : familyOptSol 1 a = {0} := by
    ext x
    simp only [mem_familyOptSol_iff, mem_singleton_iff]
    exact ⟨fun h ↦ by by_contra hne; linarith [h 0, h_cl_0, h_cl_gt x hne],
      by rintro rfl y; by_cases hy : y = 0; · subst hy; exact le_rfl
         · exact (h_cl_0.trans_lt (h_cl_gt y hy)).le⟩
  have h_cutSol : familyCutoffOptSol 1 C a = {0} := by
    ext x
    simp only [mem_familyCutoffOptSol_iff, mem_singleton_iff]
    exact ⟨fun h ↦ by by_contra hne; linarith [h 0, h_cut_0, h_cut_gt x hne],
      by rintro rfl y; by_cases hy : y = 0; · subst hy; exact le_rfl
         · exact (h_cut_0.trans_lt (h_cut_gt y hy)).le⟩
  have h0_cl : (0 : ℝ) ∈ familyOptSol 1 a := by simp [h_optSol]
  have h0_cut : (0 : ℝ) ∈ familyCutoffOptSol 1 C a := by simp [h_cutSol]
  have hv_cl : familyOptVal 1 a = 2 * d := by
    rw [← (mem_familyOptSol_iff_eq_familyOptVal 1 a 0).mp h0_cl, h_cl_0]
  have hv_cut : familyCutoffOptVal 1 C a = 2 * d := by
    rw [← (mem_familyCutoffOptSol_iff_eq_familyCutoffOptVal hC.le 1 a 0).mp h0_cut, h_cut_0]
  refine ⟨by rw [hdiam_eq]; linarith, by rw [hdiam_eq]; linarith, h_optSol, h_cutSol, ?_⟩
  rw [hv_cl, hv_cut]

/-- Helper constructor for planar $\ell_1$ vectors in `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`. -/
@[expose] noncomputable def l1Pair (x y : ℝ) : PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
  toLp 1 ![x, y]

private lemma dist_l1Pair (x₁ y₁ x₂ y₂ : ℝ) :
    dist (l1Pair x₁ y₁) (l1Pair x₂ y₂) = |x₁ - x₂| + |y₁ - y₂| := by
  rw [dist_eq_norm, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
  rfl

/-- Example 3: 5-point configuration in $(\mathbb{R}^2, \ell_1)$ with
$q = 1$, $C > 0$, and $0 < \varepsilon \le C$, satisfying $C < \mathrm{diam}(\mathcal{A}) \le 2 C$,
$a_3 = (0, 0) \in \mathcal{X}^*(\mathcal{A})$, and $a_3 \notin \mathcal{X}_C^*(\mathcal{A})$. -/
theorem example3_l1_optSol_not_cutoffOptSol {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hεC : ε ≤ C) :
    let a₁ := l1Pair (-ε / 2) (ε / 2)
    let a₂ := l1Pair (-ε / 2) (-ε / 2)
    let a₃ := l1Pair 0 0
    let a₄ := l1Pair (C - ε / 4) (ε / 4)
    let a₅ := l1Pair (C - ε / 4) (-ε / 4)
    let η := l1Pair (-ε / 2) 0
    let A : Finset (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := {a₁, a₂, a₃, a₄, a₅}
    Metric.diam (A : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ))) = C + ε ∧
      a₃ ∈ optSol 1 A ∧
      cutoffObj 1 C A η < cutoffObj 1 C A a₃ ∧
      a₃ ∉ cutoffOptSol 1 C A := by
  classical
  intro a₁ a₂ a₃ a₄ a₅ η A
  have hne : ∀ {u₁ v₁ u₂ v₂ : ℝ}, (u₁ ≠ u₂ ∨ v₁ ≠ v₂) → l1Pair u₁ v₁ ≠ l1Pair u₂ v₂ := by
    intro u₁ v₁ u₂ v₂ h heq
    have h0 : (l1Pair u₁ v₁ : Fin 2 → ℝ) 0 = (l1Pair u₂ v₂ : Fin 2 → ℝ) 0 := by rw [heq]
    have h1 : (l1Pair u₁ v₁ : Fin 2 → ℝ) 1 = (l1Pair u₂ v₂ : Fin 2 → ℝ) 1 := by rw [heq]
    simp only [l1Pair, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rcases h with hu | hv
    · exact hu h0
    · exact hv h1
  have h12 : a₁ ≠ a₂ := hne (Or.inr (by linarith))
  have h13 : a₁ ≠ a₃ := hne (Or.inl (by linarith))
  have h14 : a₁ ≠ a₄ := hne (Or.inl (by linarith))
  have h15 : a₁ ≠ a₅ := hne (Or.inl (by linarith))
  have h23 : a₂ ≠ a₃ := hne (Or.inl (by linarith))
  have h24 : a₂ ≠ a₄ := hne (Or.inl (by linarith))
  have h25 : a₂ ≠ a₅ := hne (Or.inl (by linarith))
  have h34 : a₃ ≠ a₄ := hne (Or.inl (by linarith))
  have h35 : a₃ ≠ a₅ := hne (Or.inl (by linarith))
  have h45 : a₄ ≠ a₅ := hne (Or.inr (by linarith))
  have hsum_A : ∀ g : PiLp 1 (fun _ : Fin 2 ↦ ℝ) → ℝ,
      ∑ p ∈ A, g p = g a₁ + g a₂ + g a₃ + g a₄ + g a₅ := by
    intro g
    dsimp [A]
    rw [Finset.sum_insert (by simp [h12, h13, h14, h15]),
      Finset.sum_insert (by simp [h23, h24, h25]),
      Finset.sum_insert (by simp [h34, h35]),
      Finset.sum_insert (by simp [h45]), Finset.sum_singleton]
    ring
  have hd_pair : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ C + ε := by
    have hmem : ∀ p ∈ A, p = a₁ ∨ p = a₂ ∨ p = a₃ ∨ p = a₄ ∨ p = a₅ := by
      intro p hp
      simpa [A] using hp
    intro p hp q hq
    rcases hmem p hp with rfl | rfl | rfl | rfl | rfl <;>
      rcases hmem q hq with rfl | rfl | rfl | rfl | rfl <;>
      · dsimp [a₁, a₂, a₃, a₄, a₅]
        rw [dist_l1Pair]
        have h_abs : ∀ z : ℝ, z ≤ C + ε / 4 → -z ≤ C + ε / 4 → |z| ≤ _ := fun _ _ _ ↦ le_rfl
        clear h_abs
        repeat' (first | rw [abs_of_nonneg (by linarith)] | rw [abs_of_nonpos (by linarith)])
        linarith
  have hd15 : dist a₁ a₅ = C + ε := by
    dsimp [a₁, a₅]
    rw [dist_l1Pair, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    ring
  have hdiam : Metric.diam (A : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ))) = C + ε := by
    refine le_antisymm ?_ ?_
    · exact Metric.diam_le_of_forall_dist_le (by linarith) fun p hp q hq ↦ hd_pair p hp q hq
    · have h1A : a₁ ∈ A := by simp [A]
      have h5A : a₅ ∈ A := by simp [A]
      rw [← hd15]
      exact dist_le_diam_coe h1A h5A
  have ha₃_cl_val : barycenterObj 1 A a₃ = 2 * C + 2 * ε := by
    rw [barycenterObj_def, hsum_A]
    simp only [Real.rpow_one, a₁, a₂, a₃, a₄, a₅, dist_l1Pair]
    repeat' (first | rw [abs_of_nonneg (by linarith)] | rw [abs_of_nonpos (by linarith)])
    ring
  have ha₃_opt : a₃ ∈ optSol 1 A := by
    rw [mem_optSol_iff]
    intro z
    let zx : ℝ := (z : Fin 2 → ℝ) 0
    let zy : ℝ := (z : Fin 2 → ℝ) 1
    have hz_eq : z = l1Pair zx zy := by
      ext i
      fin_cases i <;> rfl
    rw [ha₃_cl_val, barycenterObj_def, hsum_A, hz_eq]
    simp only [Real.rpow_one, a₁, a₂, a₃, a₄, a₅, dist_l1Pair]
    have hx1 : C - ε / 4 + ε / 2 ≤ |zx - (-ε / 2)| + |zx - (C - ε / 4)| := by
      have h := abs_sub_le (-ε / 2) zx (C - ε / 4)
      have h_l : |-ε / 2 - (C - ε / 4)| = C - ε / 4 + ε / 2 := by
        rw [abs_of_nonpos (by linarith)]
        ring
      have h_r : |-ε / 2 - zx| = |zx - (-ε / 2)| := abs_sub_comm _ _
      linarith
    have hy1 : ε ≤ |zy - ε / 2| + |zy - (-ε / 2)| := by
      have h := abs_sub_le (ε / 2) zy (-ε / 2)
      have h_l : |ε / 2 - (-ε / 2)| = ε := by
        have : ε / 2 - (-ε / 2) = ε := by ring
        rw [this, abs_of_pos hε]
      have h_r : |ε / 2 - zy| = |zy - ε / 2| := abs_sub_comm _ _
      linarith
    have hy2 : ε / 2 ≤ |zy - ε / 4| + |zy - (-ε / 4)| := by
      have h := abs_sub_le (ε / 4) zy (-ε / 4)
      have h_l : |ε / 4 - (-ε / 4)| = ε / 2 := by
        have : ε / 4 - (-ε / 4) = ε / 2 := by ring
        rw [this, abs_of_pos (by linarith)]
      have h_r : |ε / 4 - zy| = |zy - ε / 4| := abs_sub_comm _ _
      linarith
    linarith [abs_nonneg (zx - 0), abs_nonneg (zy - 0)]
  have ha₃_cut_val : cutoffObj 1 C A a₃ = 2 * C + 2 * ε := by
    rw [cutoffObj_def, hsum_A]
    simp only [Real.rpow_one, a₁, a₂, a₃, a₄, a₅, dist_l1Pair]
    have hd1 : |0 - (-ε / 2)| + |0 - ε / 2| = ε := by
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
    have hd2 : |0 - (-ε / 2)| + |0 - (-ε / 2)| = ε := by
      rw [abs_of_nonneg (by linarith)]; ring
    have hd3 : |0 - (0 : ℝ)| + |0 - (0 : ℝ)| = 0 := by simp
    have hd4 : |0 - (C - ε / 4)| + |0 - ε / 4| = C := by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
    have hd5 : |0 - (C - ε / 4)| + |0 - (-ε / 4)| = C := by
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
    rw [hd1, hd2, hd3, hd4, hd5, min_eq_left hεC, min_eq_left hC.le, min_self]
    ring
  have hη_cut_val : cutoffObj 1 C A η = 3 * ε / 2 + 2 * C := by
    rw [cutoffObj_def, hsum_A]
    simp only [Real.rpow_one, a₁, a₂, a₃, a₄, a₅, η, dist_l1Pair]
    have hd1 : |-ε / 2 - (-ε / 2)| + |0 - ε / 2| = ε / 2 := by
      rw [sub_self, abs_zero, abs_of_nonpos (by linarith)]; ring
    have hd2 : |-ε / 2 - (-ε / 2)| + |0 - (-ε / 2)| = ε / 2 := by
      rw [sub_self, abs_zero, abs_of_nonneg (by linarith)]; ring
    have hd3 : |-ε / 2 - 0| + |0 - (0 : ℝ)| = ε / 2 := by
      rw [sub_zero, sub_self, abs_zero, add_zero, abs_of_neg (by linarith)]
      ring
    have hd4 : |-ε / 2 - (C - ε / 4)| + |0 - ε / 4| = C + ε / 2 := by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
    have hd5 : |-ε / 2 - (C - ε / 4)| + |0 - (-ε / 4)| = C + ε / 2 := by
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
    rw [hd1, hd2, hd3, hd4, hd5, min_eq_left (by linarith : ε / 2 ≤ C),
      min_eq_right (by linarith : C ≤ C + ε / 2)]
    ring
  have hlt_cut : cutoffObj 1 C A η < cutoffObj 1 C A a₃ := by
    rw [hη_cut_val, ha₃_cut_val]
    linarith
  exact ⟨hdiam, ha₃_opt, hlt_cut, fun h ↦ not_lt_of_ge ((mem_cutoffOptSol_iff ..).mp h η) hlt_cut⟩

/-- Helper constructor for planar Euclidean vectors in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def l2Pair (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![x, y]

lemma l2Pair_def (x y : ℝ) : l2Pair x y = toLp 2 ![x, y] := by rfl

private lemma norm_sq_l2Pair (x y : ℝ) :
    ‖l2Pair x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [l2Pair]

private lemma dist_sq_l2Pair (x₁ y₁ x₂ y₂ : ℝ) :
    dist (l2Pair x₁ y₁) (l2Pair x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
  simp [l2Pair]

private lemma inner_l2Pair (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪l2Pair x₁ y₁, l2Pair x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [l2Pair, mul_comm]

/-- Example 4: equilateral triangle in $(\mathbb{R}^2, \ell_2)$ with side
length $\sqrt{3} C \in (C, 2 C)$ ($q = 1$, $C > 0$), where $\xi = (0, 0) \in \mathcal{X}^*$,
$f_C(\xi) = 3 C$, and $f_C(\eta) = (\sqrt{3} + 1) C < 3 C$ at $\eta = (-C / 2, 0)$, so
$\xi \notin \mathcal{X}_C^*$. -/
theorem example4_triangle_l2_q1 {C : ℝ} (hC : 0 < C) :
    let a₁ := l2Pair (-C / 2) (Real.sqrt 3 * C / 2)
    let a₂ := l2Pair (-C / 2) (-Real.sqrt 3 * C / 2)
    let a₃ := l2Pair C 0
    let ξ := l2Pair 0 0
    let η := l2Pair (-C / 2) 0
    let A : Finset (EuclideanSpace ℝ (Fin 2)) := {a₁, a₂, a₃}
    Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) = Real.sqrt 3 * C ∧
      C < Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 * C ∧
      ξ ∈ optSol 1 A ∧
      cutoffObj 1 C A η = (Real.sqrt 3 + 1) * C ∧
      cutoffObj 1 C A η < cutoffObj 1 C A ξ ∧
      ξ ∉ cutoffOptSol 1 C A := by
  classical
  intro a₁ a₂ a₃ ξ η A
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := by
    nlinarith [hsqrt3_sq, hsqrt3_pos]
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    nlinarith [hsqrt3_sq, hsqrt3_pos]
  have hdist_eq_of_sq : ∀ {u v : EuclideanSpace ℝ (Fin 2)} {r : ℝ},
      0 ≤ r → dist u v ^ 2 = r ^ 2 → dist u v = r := by
    intro u v r hr hsq
    nlinarith [dist_nonneg (x := u) (y := v)]
  have hd12 : dist a₁ a₂ = Real.sqrt 3 * C := by
    refine hdist_eq_of_sq (by positivity) ?_
    dsimp [a₁, a₂]
    rw [dist_sq_l2Pair]
    calc
      (-C / 2 - -C / 2) ^ 2 + (Real.sqrt 3 * C / 2 - -Real.sqrt 3 * C / 2) ^ 2 =
          Real.sqrt 3 ^ 2 * C ^ 2 := by ring
      _ = (Real.sqrt 3 * C) ^ 2 := by ring
  have hd13 : dist a₁ a₃ = Real.sqrt 3 * C := by
    refine hdist_eq_of_sq (by positivity) ?_
    dsimp [a₁, a₃]
    rw [dist_sq_l2Pair]
    calc
      (-C / 2 - C) ^ 2 + (Real.sqrt 3 * C / 2 - 0) ^ 2 =
          (9 + Real.sqrt 3 ^ 2) / 4 * C ^ 2 := by ring
      _ = 3 * C ^ 2 := by rw [hsqrt3_sq]; ring
      _ = (Real.sqrt 3 * C) ^ 2 := by rw [mul_pow, hsqrt3_sq]
  have hd23 : dist a₂ a₃ = Real.sqrt 3 * C := by
    refine hdist_eq_of_sq (by positivity) ?_
    dsimp [a₂, a₃]
    rw [dist_sq_l2Pair]
    calc
      (-C / 2 - C) ^ 2 + (-Real.sqrt 3 * C / 2 - 0) ^ 2 =
          (9 + Real.sqrt 3 ^ 2) / 4 * C ^ 2 := by ring
      _ = 3 * C ^ 2 := by rw [hsqrt3_sq]; ring
      _ = (Real.sqrt 3 * C) ^ 2 := by rw [mul_pow, hsqrt3_sq]
  have h12_ne : a₁ ≠ a₂ := fun h ↦ by rw [h, dist_self] at hd12; nlinarith
  have h13_ne : a₁ ≠ a₃ := fun h ↦ by rw [h, dist_self] at hd13; nlinarith
  have h23_ne : a₂ ≠ a₃ := fun h ↦ by rw [h, dist_self] at hd23; nlinarith
  have hsum_A : ∀ g : EuclideanSpace ℝ (Fin 2) → ℝ,
      ∑ p ∈ A, g p = g a₁ + g a₂ + g a₃ := by
    intro g
    dsimp [A]
    rw [Finset.sum_insert (by simp [h12_ne, h13_ne]),
      Finset.sum_insert (by simp [h23_ne]), Finset.sum_singleton]
    ring
  have hdiam : Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) = Real.sqrt 3 * C := by
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le (by positivity) fun p hp q hq ↦ ?_
      have hp' : p = a₁ ∨ p = a₂ ∨ p = a₃ := by simpa [A] using hp
      have hq' : q = a₁ ∨ q = a₂ ∨ q = a₃ := by simpa [A] using hq
      rcases hp' with rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl <;>
        first
        | (rw [dist_self]; positivity)
        | rw [hd12]
        | (rw [dist_comm, hd12])
        | rw [hd13]
        | (rw [dist_comm, hd13])
        | rw [hd23]
        | (rw [dist_comm, hd23])
    · rw [← hd12]
      exact dist_le_diam_coe (by simp [A]) (by simp [A])
  have hd01 : dist ξ a₁ = C := by
    refine hdist_eq_of_sq hC.le ?_
    dsimp [ξ, a₁]; rw [dist_sq_l2Pair]
    calc
      (0 - -C / 2) ^ 2 + (0 - Real.sqrt 3 * C / 2) ^ 2 =
          (1 + Real.sqrt 3 ^ 2) / 4 * C ^ 2 := by ring
      _ = C ^ 2 := by rw [hsqrt3_sq]; ring
  have hd02 : dist ξ a₂ = C := by
    refine hdist_eq_of_sq hC.le ?_
    dsimp [ξ, a₂]; rw [dist_sq_l2Pair]
    calc
      (0 - -C / 2) ^ 2 + (0 - -Real.sqrt 3 * C / 2) ^ 2 =
          (1 + Real.sqrt 3 ^ 2) / 4 * C ^ 2 := by ring
      _ = C ^ 2 := by rw [hsqrt3_sq]; ring
  have hd03 : dist ξ a₃ = C := by
    refine hdist_eq_of_sq hC.le ?_
    dsimp [ξ, a₃]; rw [dist_sq_l2Pair]; ring
  have hξ_opt : ξ ∈ optSol 1 A := by
    rw [mem_optSol_iff]
    intro z
    rw [barycenterObj_def, barycenterObj_def, hsum_A, hsum_A]
    simp only [Real.rpow_one, hd01, hd02, hd03]
    let u₁ := l2Pair (-1 / 2) (Real.sqrt 3 / 2)
    let u₂ := l2Pair (-1 / 2) (-Real.sqrt 3 / 2)
    let u₃ := l2Pair 1 0
    have hu1 : ‖u₁‖ = 1 := by
      have hsq : ‖u₁‖ ^ 2 = 1 := by
        dsimp [u₁]; rw [norm_sq_l2Pair]
        calc (-1 / 2) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = (1 + Real.sqrt 3 ^ 2) / 4 := by ring
          _ = 1 := by rw [hsqrt3_sq]; ring
      nlinarith [norm_nonneg u₁]
    have hu2 : ‖u₂‖ = 1 := by
      have hsq : ‖u₂‖ ^ 2 = 1 := by
        dsimp [u₂]; rw [norm_sq_l2Pair]
        calc (-1 / 2) ^ 2 + (-Real.sqrt 3 / 2) ^ 2 = (1 + Real.sqrt 3 ^ 2) / 4 := by ring
          _ = 1 := by rw [hsqrt3_sq]; ring
      nlinarith [norm_nonneg u₂]
    have hu3 : ‖u₃‖ = 1 := by
      have hsq : ‖u₃‖ ^ 2 = 1 := by dsimp [u₃]; rw [norm_sq_l2Pair]; ring
      nlinarith [norm_nonneg u₃]
    let zx : ℝ := (z : Fin 2 → ℝ) 0
    let zy : ℝ := (z : Fin 2 → ℝ) 1
    have hz_eq : z = l2Pair zx zy := by ext i; fin_cases i <;> rfl
    have hcs1 : ⟪a₁ - z, u₁⟫ ≤ dist z a₁ := by
      calc ⟪a₁ - z, u₁⟫ ≤ ‖a₁ - z‖ * ‖u₁‖ := real_inner_le_norm _ _
        _ = dist z a₁ := by rw [hu1, mul_one, dist_comm, dist_eq_norm]
    have hcs2 : ⟪a₂ - z, u₂⟫ ≤ dist z a₂ := by
      calc ⟪a₂ - z, u₂⟫ ≤ ‖a₂ - z‖ * ‖u₂‖ := real_inner_le_norm _ _
        _ = dist z a₂ := by rw [hu2, mul_one, dist_comm, dist_eq_norm]
    have hcs3 : ⟪a₃ - z, u₃⟫ ≤ dist z a₃ := by
      calc ⟪a₃ - z, u₃⟫ ≤ ‖a₃ - z‖ * ‖u₃‖ := real_inner_le_norm _ _
        _ = dist z a₃ := by rw [hu3, mul_one, dist_comm, dist_eq_norm]
    have hsum_inner : ⟪a₁ - z, u₁⟫ + ⟪a₂ - z, u₂⟫ + ⟪a₃ - z, u₃⟫ = 3 * C := by
      rw [hz_eq]
      have hs1 : a₁ - l2Pair zx zy = l2Pair (-C / 2 - zx) (Real.sqrt 3 * C / 2 - zy) := by
        ext i; fin_cases i <;> rfl
      have hs2 : a₂ - l2Pair zx zy = l2Pair (-C / 2 - zx) (-Real.sqrt 3 * C / 2 - zy) := by
        ext i; fin_cases i <;> rfl
      have hs3 : a₃ - l2Pair zx zy = l2Pair (C - zx) (0 - zy) := by
        ext i; fin_cases i <;> rfl
      rw [hs1, hs2, hs3]
      dsimp [u₁, u₂, u₃]
      rw [inner_l2Pair, inner_l2Pair, inner_l2Pair]
      calc
        (-C / 2 - zx) * (-1 / 2) + (Real.sqrt 3 * C / 2 - zy) * (Real.sqrt 3 / 2) +
            ((-C / 2 - zx) * (-1 / 2) + (-Real.sqrt 3 * C / 2 - zy) * (-Real.sqrt 3 / 2)) +
            ((C - zx) * 1 + (0 - zy) * 0) =
          (3 + Real.sqrt 3 ^ 2) / 2 * C := by ring
        _ = 3 * C := by rw [hsqrt3_sq]; ring
    linarith
  have hξ_cut : cutoffObj 1 C A ξ = 3 * C := by
    rw [cutoffObj_def, hsum_A]
    simp only [Real.rpow_one, hd01, hd02, hd03, min_self]
    ring
  have hdη1 : dist η a₁ = Real.sqrt 3 * C / 2 := by
    refine hdist_eq_of_sq (by positivity) ?_
    dsimp [η, a₁]; rw [dist_sq_l2Pair]; ring
  have hdη2 : dist η a₂ = Real.sqrt 3 * C / 2 := by
    refine hdist_eq_of_sq (by positivity) ?_
    dsimp [η, a₂]; rw [dist_sq_l2Pair]; ring
  have hdη3 : dist η a₃ = 3 * C / 2 := by
    refine hdist_eq_of_sq (by positivity) ?_
    dsimp [η, a₃]; rw [dist_sq_l2Pair]; ring
  have hη_cut : cutoffObj 1 C A η = (Real.sqrt 3 + 1) * C := by
    rw [cutoffObj_def, hsum_A]
    simp only [Real.rpow_one, hdη1, hdη2, hdη3]
    rw [min_eq_left (by nlinarith : Real.sqrt 3 * C / 2 ≤ C),
      min_eq_right (by linarith : C ≤ 3 * C / 2)]
    ring
  have hlt : cutoffObj 1 C A η < cutoffObj 1 C A ξ := by
    rw [hη_cut, hξ_cut]
    nlinarith
  exact ⟨hdiam, by rw [hdiam]; nlinarith, by rw [hdiam]; nlinarith,
    hξ_opt, hη_cut, hlt, fun h ↦ not_lt_of_ge ((mem_cutoffOptSol_iff ..).mp h η) hlt⟩

/-- Example 5: equilateral triangle in $(\mathbb{R}^2, \ell_2)$ with
$C = 1$ and $q = 2$, where $\mathrm{diam}(\mathcal{A}) = \sqrt{3} \in (1, 2]$,
$\mathcal{X}^* = \{(0, 0)\}$ with $\mathcal{Z}^* = 3 = f_1(0)$, and
$f_1((-1 / 2, 0)) = 5 / 2 < 3$, so $(0, 0) \notin \mathcal{X}_1^*$. -/
theorem example5_triangle_l2_q2 :
    let a₁ := l2Pair (-1 / 2) (Real.sqrt 3 / 2)
    let a₂ := l2Pair (-1 / 2) (-Real.sqrt 3 / 2)
    let a₃ := l2Pair 1 0
    let ξ := l2Pair 0 0
    let η := l2Pair (-1 / 2) 0
    let A : Finset (EuclideanSpace ℝ (Fin 2)) := {a₁, a₂, a₃}
    Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) = Real.sqrt 3 ∧
      optSol 2 A = {ξ} ∧
      cutoffObj 2 1 A ξ = 3 ∧
      cutoffObj 2 1 A η = 5 / 2 ∧
      ξ ∉ cutoffOptSol 2 1 A := by
  classical
  intro a₁ a₂ a₃ ξ η A
  obtain ⟨hdiam, _, _, _, _, _, _⟩ := example4_triangle_l2_q1 zero_lt_one
  have hdiam1 : Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) = Real.sqrt 3 := by
    simpa [a₁, a₂, a₃, A] using hdiam
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h12_ne : a₁ ≠ a₂ := by
    intro h
    have h1 : (a₁ : Fin 2 → ℝ) 1 = (a₂ : Fin 2 → ℝ) 1 := by rw [h]
    simp only [a₁, a₂, l2Pair, ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linarith
  have h13_ne : a₁ ≠ a₃ := by
    intro h
    have h0 : (a₁ : Fin 2 → ℝ) 0 = (a₃ : Fin 2 → ℝ) 0 := by rw [h]
    simp only [a₁, a₃, l2Pair, ofLp_toLp, Matrix.cons_val_zero] at h0
    norm_num at h0
  have h23_ne : a₂ ≠ a₃ := by
    intro h
    have h0 : (a₂ : Fin 2 → ℝ) 0 = (a₃ : Fin 2 → ℝ) 0 := by rw [h]
    simp only [a₂, a₃, l2Pair, ofLp_toLp, Matrix.cons_val_zero] at h0
    norm_num at h0
  have hsum_A : ∀ g : EuclideanSpace ℝ (Fin 2) → ℝ,
      ∑ p ∈ A, g p = g a₁ + g a₂ + g a₃ := by
    intro g
    dsimp [A]
    rw [Finset.sum_insert (by simp [h12_ne, h13_ne]),
      Finset.sum_insert (by simp [h23_ne]), Finset.sum_singleton]
    ring
  have hA_ne : A.Nonempty := ⟨a₁, by simp [A]⟩
  have hcent : (A.card : ℝ)⁻¹ • ∑ b ∈ A, b = ξ := by
    have hcard : A.card = 3 := by
      dsimp [A]
      rw [Finset.card_insert_of_notMem (by simp [h12_ne, h13_ne]),
        Finset.card_insert_of_notMem (by simp [h23_ne]), Finset.card_singleton]
    rw [hcard]
    have hsum_id : ∑ b ∈ A, b = a₁ + a₂ + a₃ := by
      dsimp [A]
      rw [Finset.sum_insert (by simp [h12_ne, h13_ne]),
        Finset.sum_insert (by simp [h23_ne]), Finset.sum_singleton]
      abel
    rw [hsum_id]
    ext i
    fin_cases i
    · simp [a₁, a₂, a₃, ξ, l2Pair]
      ring
    · simp [a₁, a₂, a₃, ξ, l2Pair]
      ring
  have hopt_eq : optSol 2 A = {ξ} := by
    have h := (centroid_mem_optSol_sq_and_convexHull hA_ne).1
    rwa [hcent] at h
  have hξ_cut : cutoffObj 2 1 A ξ = 3 := by
    rw [cutoffObj_def, hsum_A]
    simp only [Real.rpow_two, ξ, a₁, a₂, a₃, dist_sq_l2Pair]
    have h1 : (0 - -1 / 2) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 = 1 := by
      calc (0 - -1 / 2) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 = (1 + Real.sqrt 3 ^ 2) / 4 := by ring
        _ = 1 := by rw [hsqrt3_sq]; ring
    have h2 : (0 - -1 / 2) ^ 2 + (0 - -Real.sqrt 3 / 2) ^ 2 = 1 := by
      calc (0 - -1 / 2) ^ 2 + (0 - -Real.sqrt 3 / 2) ^ 2 = (1 + Real.sqrt 3 ^ 2) / 4 := by ring
        _ = 1 := by rw [hsqrt3_sq]; ring
    have h3 : (0 - (1 : ℝ)) ^ 2 + (0 - (0 : ℝ)) ^ 2 = 1 := by ring
    rw [h1, h2, h3, min_self]
    ring
  have hη_cut : cutoffObj 2 1 A η = 5 / 2 := by
    rw [cutoffObj_def, hsum_A]
    simp only [Real.rpow_two, η, a₁, a₂, a₃, dist_sq_l2Pair]
    have h1 : (-1 / 2 - -1 / 2) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      calc (-1 / 2 - -1 / 2) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 := by ring
        _ = 3 / 4 := by rw [hsqrt3_sq]
    have h2 : (-1 / 2 - -1 / 2) ^ 2 + (0 - -Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      calc (-1 / 2 - -1 / 2) ^ 2 + (0 - -Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 := by ring
        _ = 3 / 4 := by rw [hsqrt3_sq]
    have h3 : (-1 / 2 - (1 : ℝ)) ^ 2 + (0 - (0 : ℝ)) ^ 2 = 9 / 4 := by ring
    rw [h1, h2, h3, min_eq_left (by norm_num : (3 / 4 : ℝ) ≤ 1),
      min_eq_right (by norm_num : (1 : ℝ) ≤ 9 / 4)]
    ring
  refine ⟨hdiam1, hopt_eq, hξ_cut, hη_cut, fun h ↦ ?_⟩
  have hle := (mem_cutoffOptSol_iff ..).mp h η
  rw [hξ_cut, hη_cut] at hle
  norm_num at hle

end Examples

/-! ### 5. Small and Large Cutoff Characterizations (Lemma 18, `MSS_Location_problems.tex:L872`) -/

section ExtremeCutoffs

variable {X : Type*} [MetricSpace X]

/-- Lemma 18(i) (`MSS_Location_problems.tex:L872`): if $q > 0$, $C > 0$, $\mathcal{A}$ is
nonempty, and $C < \frac{1}{2^q} d(a_1, a_2)^q$ for all distinct $a_1 \ne a_2$ in $\mathcal{A}$,
then every optimal solution $\xi^* \in \mathcal{X}_C^*(\mathcal{A})$ satisfies
$\xi^* \in \mathcal{A}$ and $|\mathrm{active}_C(\xi^*)| = 1$. -/
theorem mem_and_card_activePts_eq_one_of_lt_min_dist {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    {A : Finset X} (hA : A.Nonempty)
    (hsmall : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → C < dist a₁ a₂ ^ q / 2 ^ q)
    {ξ : X} (hξ : ξ ∈ cutoffOptSol q C A) :
    ξ ∈ A ∧ (activePts q C A ξ).card = 1 := by
  have hact_ne : (activePts q C A ξ).Nonempty :=
    activePts_nonempty_of_mem_cutoffOptSol hq hC hA hξ
  have hcard_le : (activePts q C A ξ).card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp hgt
    rcases mem_activePts_iff.mp ha₁ with ⟨ha₁A, hd₁⟩
    rcases mem_activePts_iff.mp ha₂ with ⟨ha₂A, hd₂⟩
    have hr₁ : dist ξ a₁ ≤ C ^ (1 / q) := (dist_rpow_le_iff hq hC.le ξ a₁).mp hd₁
    have hr₂ : dist ξ a₂ ≤ C ^ (1 / q) := (dist_rpow_le_iff hq hC.le ξ a₂).mp hd₂
    have htri : dist a₁ a₂ ≤ 2 * C ^ (1 / q) := by
      calc
        dist a₁ a₂ ≤ dist a₁ ξ + dist ξ a₂ := dist_triangle a₁ ξ a₂
        _ = dist ξ a₁ + dist ξ a₂ := by rw [dist_comm a₁ ξ]
        _ ≤ C ^ (1 / q) + C ^ (1 / q) := add_le_add hr₁ hr₂
        _ = 2 * C ^ (1 / q) := by ring
    have hpow : dist a₁ a₂ ^ q ≤ 2 ^ q * C := by
      calc
        dist a₁ a₂ ^ q ≤ (2 * C ^ (1 / q)) ^ q := Real.rpow_le_rpow dist_nonneg htri hq.le
        _ = 2 ^ q * (C ^ (1 / q)) ^ q := Real.mul_rpow (by norm_num) (Real.rpow_nonneg hC.le _)
        _ = 2 ^ q * C := by rw [← Real.rpow_mul hC.le, one_div_mul_cancel hq.ne', Real.rpow_one]
    have hlt := hsmall a₁ ha₁A a₂ ha₂A hne
    have h2pos : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
    rw [lt_div_iff₀ h2pos, mul_comm] at hlt
    linarith
  have hcard_eq : (activePts q C A ξ).card = 1 :=
    le_antisymm hcard_le (Finset.card_pos.mpr hact_ne)
  obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp hcard_eq
  have ha₀_mem : a₀ ∈ activePts q C A ξ := by simp [ha₀_eq]
  have ha₀A : a₀ ∈ A := (mem_activePts_iff.mp ha₀_mem).1
  have hconst_card : ((constPts q C A ξ).card : ℝ) = (A.card : ℝ) - 1 := by
    have hsum := card_activePts_add_card_constPts q C A ξ
    rw [hcard_eq] at hsum
    have hcast : (1 : ℝ) + (constPts q C A ξ).card = A.card := by exact_mod_cast hsum
    linarith
  have hval_ξ : cutoffObj q C A ξ = dist ξ a₀ ^ q + ((A.card : ℝ) - 1) * C := by
    rw [cutoffObj_eq_barycenterObj_activePts_add, ha₀_eq, barycenterObj_singleton, hconst_card]
    ring
  have hval_a₀ : cutoffObj q C A a₀ ≤ ((A.card : ℝ) - 1) * C :=
    cutoffObj_mem_le_pred_card_mul hq hC.le ha₀A
  have hopt := (mem_cutoffOptSol_iff ..).mp hξ a₀
  have hd_le : dist ξ a₀ ^ q ≤ 0 := by linarith
  have hd_eq0 : dist ξ a₀ ^ q = 0 := le_antisymm hd_le (Real.rpow_nonneg dist_nonneg q)
  have hdist0 : dist ξ a₀ = 0 := by
    by_contra hne0
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hne0)) q).ne' hd_eq0
  have hξ_eq : ξ = a₀ := dist_eq_zero.mp hdist0
  exact ⟨hξ_eq ▸ ha₀A, hcard_eq⟩

/-- Core active-set Saturation of Lemma 18(ii) (`MSS_Location_problems.tex:L872`): if $q > 0$,
$C > 0$, $\mathcal{A}$ is nonempty, and $2 \cdot \mathrm{diam}(\mathcal{A}) \le C^{1/q}$, then
every $\eta \in \mathcal{X}_C^*(\mathcal{A})$ satisfies $\mathrm{active}_C(\eta) = \mathcal{A}$. -/
lemma activePts_eq_self_of_two_mul_diam_le {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    {A : Finset X} (hA : A.Nonempty) (hlarge : 2 * Metric.diam (A : Set X) ≤ C ^ (1 / q))
    {η : X} (hη : η ∈ cutoffOptSol q C A) :
    activePts q C A η = A := by
  classical
  by_contra hne
  have hsub : activePts q C A η ⊂ A :=
    Finset.ssubset_iff_subset_ne.mpr ⟨activePts_subset q C A η, hne⟩
  obtain ⟨a₁, ha₁A, ha₁_not⟩ := Finset.exists_of_ssubset hsub
  have hd_gt_C : C < dist η a₁ ^ q :=
    lt_of_not_ge fun h ↦ ha₁_not (mem_activePts_iff.mpr ⟨ha₁A, h⟩)
  have hd_gt_rpow : C ^ (1 / q) < dist η a₁ := by
    by_contra hle
    push Not at hle
    exact not_le_of_gt hd_gt_C ((dist_rpow_le_iff hq hC.le η a₁).mpr hle)
  rcases eq_or_ne A.card 1 with hcard1 | hcard_ne1
  · obtain ⟨a₀, rfl⟩ := Finset.card_eq_one.mp hcard1
    have ha₁_eq : a₁ = a₀ := Finset.mem_singleton.mp ha₁A
    subst ha₁_eq
    have hopt := (mem_cutoffOptSol_iff ..).mp hη a₁
    simp only [cutoffObj_singleton, dist_self, Real.zero_rpow hq.ne', min_eq_left hC.le,
      min_eq_right hd_gt_C.le] at hopt
    linarith
  · have hcard2 : 1 < A.card := lt_of_le_of_ne (Nat.succ_le_of_lt hA.card_pos) hcard_ne1.symm
    obtain ⟨b₁, hb₁, b₂, hb₂, hne_b⟩ := Finset.one_lt_card.mp hcard2
    have hdiam_pos : 0 < Metric.diam (A : Set X) :=
      lt_of_lt_of_le (dist_pos.mpr hne_b) (dist_le_diam_coe hb₁ hb₂)
    have hdiam_rpow_pos : 0 < Metric.diam (A : Set X) ^ q := Real.rpow_pos_of_pos hdiam_pos q
    have hC_ge_diam : Metric.diam (A : Set X) ^ q ≤ C := by
      have hle : Metric.diam (A : Set X) ≤ C ^ (1 / q) := by linarith
      calc
        Metric.diam (A : Set X) ^ q ≤ (C ^ (1 / q)) ^ q :=
          Real.rpow_le_rpow hdiam_pos.le hle hq.le
        _ = C := by rw [← Real.rpow_mul hC.le, one_div_mul_cancel hq.ne', Real.rpow_one]
    have h_each : ∀ a ∈ A, Metric.diam (A : Set X) ^ q ≤ min (dist η a ^ q) C := by
      intro a ha
      refine le_min ?_ hC_ge_diam
      have htri : Metric.diam (A : Set X) < dist η a := by
        have h1 : dist η a₁ ≤ dist η a + dist a a₁ := dist_triangle η a a₁
        have h2 : dist a a₁ ≤ Metric.diam (A : Set X) := dist_le_diam_coe ha ha₁A
        linarith
      exact (Real.rpow_lt_rpow hdiam_pos.le htri hq).le
    have hlb_η : (A.card : ℝ) * Metric.diam (A : Set X) ^ q ≤ cutoffObj q C A η := by
      calc
        (A.card : ℝ) * Metric.diam (A : Set X) ^ q =
            ∑ _a ∈ A, Metric.diam (A : Set X) ^ q := by simp
        _ ≤ ∑ a ∈ A, min (dist η a ^ q) C := Finset.sum_le_sum h_each
        _ = cutoffObj q C A η := (cutoffObj_def q C A η).symm
    have hub_a₁ : cutoffObj q C A a₁ ≤ ((A.card : ℝ) - 1) * Metric.diam (A : Set X) ^ q := by
      calc
        cutoffObj q C A a₁ ≤ barycenterObj q A a₁ := cutoffObj_le_barycenterObj q C A a₁
        _ = ∑ a ∈ A, dist a₁ a ^ q := barycenterObj_def q A a₁
        _ = dist a₁ a₁ ^ q + ∑ a ∈ A.erase a₁, dist a₁ a ^ q :=
          (Finset.add_sum_erase A _ ha₁A).symm
        _ = ∑ a ∈ A.erase a₁, dist a₁ a ^ q := by
          rw [dist_self, Real.zero_rpow hq.ne', zero_add]
        _ ≤ ∑ _a ∈ A.erase a₁, Metric.diam (A : Set X) ^ q :=
          Finset.sum_le_sum fun a ha ↦
            Real.rpow_le_rpow dist_nonneg
              (dist_le_diam_coe ha₁A (Finset.mem_of_mem_erase ha)) hq.le
        _ = ((A.erase a₁).card : ℝ) * Metric.diam (A : Set X) ^ q := by simp
        _ = ((A.card : ℝ) - 1) * Metric.diam (A : Set X) ^ q := by
          have hc : (A.erase a₁).card + 1 = A.card := Finset.card_erase_add_one ha₁A
          have hcr : ((A.erase a₁).card : ℝ) = (A.card : ℝ) - 1 :=
            eq_sub_of_add_eq (by exact_mod_cast hc)
          rw [hcr]
    have hopt := (mem_cutoffOptSol_iff ..).mp hη a₁
    linarith

/-- Lemma 18(ii) (`MSS_Location_problems.tex:L872`): if $q > 0$, $C > 0$, $\mathcal{A}$ is
nonempty, $\xi^* \in \mathcal{X}_C^*(\mathcal{A})$, and
$2 \cdot \mathrm{diam}(\mathcal{A}) \le C^{1/q}$, then $|\mathrm{active}_C(\xi^*)| = |\mathcal{A}|$,
$\mathcal{Z}^*(\mathcal{A}) = \mathcal{Z}_C^*(\mathcal{A})$, and
$\mathcal{X}^*(\mathcal{A}) = \mathcal{X}_C^*(\mathcal{A})$. -/
theorem card_activePts_eq_card_and_eq_of_two_mul_diam_le {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    {A : Finset X} (hA : A.Nonempty) (hlarge : 2 * Metric.diam (A : Set X) ≤ C ^ (1 / q))
    {ξ : X} (hξ : ξ ∈ cutoffOptSol q C A) :
    (activePts q C A ξ).card = A.card ∧
      optVal q A = cutoffOptVal q C A ∧
      optSol q A = cutoffOptSol q C A := by
  have hact_eq : activePts q C A ξ = A :=
    activePts_eq_self_of_two_mul_diam_le hq hC hA hlarge hξ
  have hξ_cl : ξ ∈ optSol q A := by
    have h := mem_optSol_activePts_of_mem_cutoffOptSol hξ
    rwa [hact_eq] at h
  have hconst_empty : constPts q C A ξ = ∅ := by
    ext a
    simp only [mem_constPts_iff, Finset.notMem_empty, iff_false, not_and, not_lt]
    intro ha
    have ha_act : a ∈ activePts q C A ξ := hact_eq.symm ▸ ha
    exact (mem_activePts_iff.mp ha_act).2
  have hobj_eq : cutoffObj q C A ξ = barycenterObj q A ξ := by
    rw [cutoffObj_eq_barycenterObj_activePts_add, hact_eq, hconst_empty]
    simp
  have hval_eq : optVal q A = cutoffOptVal q C A := by
    rw [← (mem_optSol_iff_eq_optVal q A ξ).mp hξ_cl,
      ← (mem_cutoffOptSol_iff_eq_cutoffOptVal hC.le q A ξ).mp hξ, hobj_eq]
  have hsol_eq : optSol q A = cutoffOptSol q C A := by
    refine Subset.antisymm (optSol_subset_cutoffOptSol_of_optVal_eq hC.le q A hval_eq) ?_
    intro η hη
    have hη_act := activePts_eq_self_of_two_mul_diam_le hq hC hA hlarge hη
    have h := mem_optSol_activePts_of_mem_cutoffOptSol hη
    rwa [hη_act] at h
  exact ⟨congrArg Finset.card hact_eq, hval_eq, hsol_eq⟩

end ExtremeCutoffs

end Papers.arxiv_2203_00910
