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

public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2203_00910.CutoffComparison

/-!
# Sensitivity Analysis with Respect to the Cutoff $C$ (Section 6)

This module formalizes Section 6 of `arXiv:2203.00910v1`, analyzing the dependence of the
pointwise objective $g_x(C) = f_C(x, \mathcal{A})$, the optimal cutoff value
$g(C) = \mathcal{Z}_C^*(\mathcal{A})$, and the extended empty-option optimal value
$g^{(\alpha)}(C) = \mathcal{Z}_{C,\alpha}^*(\mathcal{A})$ on $C \in [0, \infty)$:

* Definition 28 (`MSS_Location_problems.tex:L1108`): `gx`, `gOpt`, and `gAlpha`.
* Example 7: full characterization of $\mathcal{X}_C^*(\mathcal{A})$
  across $[0, 0.5]$, $[0.5, 1.5]$, $[1.5, 5.25]$, and $[5.25, \infty)$ for
  $\mathcal{A} = \{0, 0.5, 5, 6, 7\} \subseteq \mathbb{R}$, exhibiting the jump discontinuity of
  minimizers at $C = 1.5$.
* Lemma 29: active/sorted piecewise-linear representation, continuity, monotonicity, and
  concavity of $g_x$.
* Theorem 30: continuity, monotonicity, concavity, and finite
  subset-barycenter envelope representation of $g$.
* Note: Algorithm 4 and Theorem 31 (`MSS_Location_problems.tex:L1261`)
  are formalized in `Papers/arxiv_2203_00910/CalAllC.lean`.
* Final Section 6 Remark (`MSS_Location_problems.tex:L1293`): identity
  $g^{(\alpha)}(C) = \min\{g(C), \alpha n C\}$, equality $g^{(\alpha)} = g$ for
  $\alpha \ge \frac{n - 1}{n}$, and unique positive crossover $C_0 > 0$ for
  $0 < \alpha < \frac{n - 1}{n}$.
-/

public section

open Filter Finset Metric Set Topology

namespace Papers.arxiv_2203_00910

/-! ### 1. Sensitivity Functionals (Definition 28, `MSS_Location_problems.tex:L1108`) -/

section Defs28

variable {X : Type*} [MetricSpace X]

/-- Definition 28(i) (`MSS_Location_problems.tex:L1108`): pointwise cutoff sensitivity function
$g_x(C) = f_C(x, \mathcal{A})$. -/
noncomputable def gx (q : ℝ) (A : Finset X) (x : X) (C : ℝ) : ℝ :=
  cutoffObj q C A x

@[simp]
lemma gx_apply (q : ℝ) (A : Finset X) (x : X) (C : ℝ) :
    gx q A x C = cutoffObj q C A x := by
  rfl

/-- Definition 28(ii) (`MSS_Location_problems.tex:L1108`): optimal cutoff value curve
$g(C) = \mathcal{Z}_C^*(\mathcal{A}) = \inf_{\xi \in X} f_C(\xi, \mathcal{A})$. -/
noncomputable def gOpt (q : ℝ) (A : Finset X) (C : ℝ) : ℝ :=
  cutoffOptVal q C A

@[simp]
lemma gOpt_apply (q : ℝ) (A : Finset X) (C : ℝ) :
    gOpt q A C = cutoffOptVal q C A := by
  rfl

/-- Extended optimal cutoff value curve $g^{(\alpha)}(C) = \mathcal{Z}_{C,\alpha}^*(\mathcal{A})$
from the Remark at the end of Section 6 (`MSS_Location_problems.tex:L1293`). -/
noncomputable def gAlpha (q α : ℝ) (A : Finset X) (C : ℝ) : ℝ :=
  emptyOptVal q C α A

@[simp]
lemma gAlpha_apply (q α : ℝ) (A : Finset X) (C : ℝ) :
    gAlpha q α A C = emptyOptVal q C α A := by
  rfl

end Defs28

/-! ### 2. Example 7: Discontinuity of $\mathcal{X}_C^*$ -/

section Example7

/-- Five-point configuration $\mathcal{A} = \{0, 1/2, 5, 6, 7\} \subseteq \mathbb{R}$ from
Example 7. -/
noncomputable def example7Set : Finset ℝ :=
  {0, 1 / 2, 5, 6, 7}

private lemma sum_example7Set (g : ℝ → ℝ) :
    ∑ a ∈ example7Set, g a = g 0 + g (1 / 2) + g 5 + g 6 + g 7 := by
  dsimp [example7Set]
  rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
    Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton]
  ring

private lemma cutoffObj_example7Set (C x : ℝ) :
    cutoffObj 1 C example7Set x =
      min |x| C + min |x - 1 / 2| C + min |x - 5| C + min |x - 6| C + min |x - 7| C := by
  rw [cutoffObj_def, sum_example7Set]
  simp [Real.rpow_one, Real.dist_eq]

private lemma min_abs_add_min_abs_ge {C : ℝ} (hC : 0 ≤ C) (u v x : ℝ) :
    min |u - v| C ≤ min |x - u| C + min |x - v| C := by
  have htri : |u - v| ≤ |x - u| + |x - v| := by
    have h := abs_sub_le u x v
    rwa [abs_sub_comm u x] at h
  by_cases h1 : |x - u| ≤ C
  · by_cases h2 : |x - v| ≤ C
    · rw [min_eq_left h1, min_eq_left h2]
      exact (min_le_left _ _).trans htri
    · rw [min_eq_left h1, min_eq_right (le_of_not_ge h2)]
      have hnn : 0 ≤ |x - u| := abs_nonneg _
      exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right (le_of_not_ge h1)]
    have hnn : 0 ≤ min |x - v| C := le_min (abs_nonneg _) hC
    exact (min_le_right _ _).trans (by linarith)

private lemma cluster567_lb {C : ℝ} (hC : 0 ≤ C) (x : ℝ) :
    2 * min 1 C ≤ min |x - 5| C + min |x - 6| C + min |x - 7| C := by
  rcases le_or_gt x 6 with hx6 | hx6
  · have h56 : min 1 C ≤ min |x - 5| C + min |x - 6| C := by
      have h := min_abs_add_min_abs_ge hC 5 6 x
      rwa [show |(5 : ℝ) - 6| = 1 by norm_num] at h
    have h7 : min 1 C ≤ min |x - 7| C := by
      have habs : 1 ≤ |x - 7| := by rw [abs_of_nonpos (by linarith)]; linarith
      exact min_le_min_right C habs
    linarith
  · have h67 : min 1 C ≤ min |x - 6| C + min |x - 7| C := by
      have h := min_abs_add_min_abs_ge hC 6 7 x
      rwa [show |(6 : ℝ) - 7| = 1 by norm_num] at h
    have h5 : min 1 C ≤ min |x - 5| C := by
      have habs : 1 ≤ |x - 5| := by rw [abs_of_pos (by linarith)]; linarith
      exact min_le_min_right C habs
    linarith

/-- Example 7: complete description of optimal solutions to
$\mathrm{Bar}_C(\{0, 0.5, 5, 6, 7\})$ across all four cutoff regimes, demonstrating that the
optimal solution set jumps discontinuously from $[0, 0.5]$ to $\{6\}$ as $C$ crosses $1.5$, and
from $\{6\}$ to $\{5\} = \mathcal{X}^*(\mathcal{A})$ as $C$ crosses $5.25$. -/
theorem example7_cutoffOptSol_regimes :
    (∀ C : ℝ, 0 ≤ C → C ≤ 1 / 2 →
      (example7Set : Set ℝ) ⊆ cutoffOptSol 1 C example7Set ∧
        cutoffOptVal 1 C example7Set = 4 * C) ∧
      (∀ C : ℝ, 1 / 2 ≤ C → C ≤ 3 / 2 →
        Icc (0 : ℝ) (1 / 2) ⊆ cutoffOptSol 1 C example7Set ∧
          cutoffOptVal 1 C example7Set = 1 / 2 + 3 * C) ∧
      (∀ C : ℝ, 3 / 2 ≤ C → C ≤ 21 / 4 →
        (6 : ℝ) ∈ cutoffOptSol 1 C example7Set ∧
          cutoffOptVal 1 C example7Set = 2 + 2 * C) ∧
      (∀ C : ℝ, 3 / 2 < C → C < 21 / 4 →
        cutoffOptSol 1 C example7Set = {6}) ∧
      (∀ C : ℝ, 21 / 4 ≤ C →
        (5 : ℝ) ∈ cutoffOptSol 1 C example7Set ∧
          (5 : ℝ) ∈ optSol 1 example7Set ∧
          cutoffOptVal 1 C example7Set = 25 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Regime 1: 0 ≤ C ≤ 1/2
    intro C hC0 hChalf
    have hlb : ∀ x : ℝ, 4 * C ≤ cutoffObj 1 C example7Set x := by
      intro x
      rw [cutoffObj_example7Set]
      by_cases hnear : |x| ≤ C ∨ |x - 1 / 2| ≤ C
      · have hx_le1 : x ≤ 1 := by
          rcases hnear with h0 | h1
          · rw [abs_le] at h0; linarith
          · rw [abs_le] at h1; linarith
        have hm01 : C ≤ min |x| C + min |x - 1 / 2| C := by
          have h := min_abs_add_min_abs_ge hC0 0 (1 / 2) x
          have hm : min |(0 : ℝ) - 1 / 2| C = C := by
            rw [show |(0 : ℝ) - 1 / 2| = 1 / 2 by norm_num]
            exact min_eq_right hChalf
          rwa [hm, sub_zero] at h
        have hm5 : min |x - 5| C = C :=
          min_eq_right (by rw [abs_of_neg (by linarith)]; linarith)
        have hm6 : min |x - 6| C = C :=
          min_eq_right (by rw [abs_of_neg (by linarith)]; linarith)
        have hm7 : min |x - 7| C = C :=
          min_eq_right (by rw [abs_of_neg (by linarith)]; linarith)
        linarith
      · push Not at hnear
        have hm0 : min |x| C = C := min_eq_right hnear.1.le
        have hm1 : min |x - 1 / 2| C = C := min_eq_right hnear.2.le
        have hcl := cluster567_lb hC0 x
        have hm_one : min 1 C = C := min_eq_right (by linarith)
        rw [hm_one] at hcl
        linarith
    have hval_mem : ∀ a ∈ example7Set, cutoffObj 1 C example7Set a = 4 * C := by
      intro a ha
      have ha' : a = 0 ∨ a = 1 / 2 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by simpa [example7Set] using ha
      rcases ha' with rfl | rfl | rfl | rfl | rfl <;>
        · rw [cutoffObj_example7Set]
          norm_num
          repeat' (first | rw [min_eq_left hC0] | rw [min_eq_right (by linarith)])
          ring
    have hsub : (example7Set : Set ℝ) ⊆ cutoffOptSol 1 C example7Set := by
      intro a ha
      rw [mem_cutoffOptSol_iff]
      intro y
      rw [hval_mem a ha]
      exact hlb y
    have h0_opt : (0 : ℝ) ∈ cutoffOptSol 1 C example7Set := hsub (by simp [example7Set])
    refine ⟨hsub, ?_⟩
    rw [← (mem_cutoffOptSol_iff_eq_cutoffOptVal hC0 1 example7Set 0).mp h0_opt,
      hval_mem 0 (by simp [example7Set])]
  · -- Regime 2: 1/2 ≤ C ≤ 3/2
    intro C hClo hChi
    have hC0 : 0 ≤ C := by linarith
    have hlb : ∀ x : ℝ, 1 / 2 + 3 * C ≤ cutoffObj 1 C example7Set x := by
      intro x
      rw [cutoffObj_example7Set]
      by_cases hx_left : x ≤ 5 - C
      · have hm01 : 1 / 2 ≤ min |x| C + min |x - 1 / 2| C := by
          have h := min_abs_add_min_abs_ge hC0 0 (1 / 2) x
          have hm : min |(0 : ℝ) - 1 / 2| C = 1 / 2 := by
            rw [show |(0 : ℝ) - 1 / 2| = 1 / 2 by norm_num]
            exact min_eq_left hClo
          rwa [hm, sub_zero] at h
        have hm5 : min |x - 5| C = C :=
          min_eq_right (by rw [abs_of_nonpos (by linarith)]; linarith)
        have hm6 : min |x - 6| C = C :=
          min_eq_right (by rw [abs_of_neg (by linarith)]; linarith)
        have hm7 : min |x - 7| C = C :=
          min_eq_right (by rw [abs_of_neg (by linarith)]; linarith)
        linarith
      · push Not at hx_left
        have hm0 : min |x| C = C := min_eq_right (by rw [abs_of_pos (by linarith)]; linarith)
        have hm1 : min |x - 1 / 2| C = C :=
          min_eq_right (by rw [abs_of_pos (by linarith)]; linarith)
        have hcl := cluster567_lb hC0 x
        rcases min_cases 1 C with ⟨hm, hmle⟩ | ⟨hm, hmle⟩ <;> linarith
    have hval_icc : ∀ x ∈ Icc (0 : ℝ) (1 / 2), cutoffObj 1 C example7Set x = 1 / 2 + 3 * C := by
      rintro x ⟨hx0, hx1⟩
      rw [cutoffObj_example7Set]
      have hd0 : min |x| C = x := by rw [abs_of_nonneg hx0]; exact min_eq_left (by linarith)
      have hd1 : min |x - 1 / 2| C = 1 / 2 - x := by
        rw [abs_of_nonpos (by linarith), show -(x - 1 / 2) = 1 / 2 - x by ring]
        exact min_eq_left (by linarith)
      have hd5 : min |x - 5| C = C := min_eq_right (by rw [abs_of_neg (by linarith)]; linarith)
      have hd6 : min |x - 6| C = C := min_eq_right (by rw [abs_of_neg (by linarith)]; linarith)
      have hd7 : min |x - 7| C = C := min_eq_right (by rw [abs_of_neg (by linarith)]; linarith)
      rw [hd0, hd1, hd5, hd6, hd7]
      ring
    have hsub : Icc (0 : ℝ) (1 / 2) ⊆ cutoffOptSol 1 C example7Set := by
      intro x hx
      rw [mem_cutoffOptSol_iff]
      intro y
      rw [hval_icc x hx]
      exact hlb y
    have h0_opt : (0 : ℝ) ∈ cutoffOptSol 1 C example7Set := hsub ⟨le_rfl, by norm_num⟩
    refine ⟨hsub, ?_⟩
    rw [← (mem_cutoffOptSol_iff_eq_cutoffOptVal hC0 1 example7Set 0).mp h0_opt,
      hval_icc 0 ⟨le_rfl, by norm_num⟩]
  · -- Regime 3: 3/2 ≤ C ≤ 21/4
    intro C hClo hChi
    have hC0 : 0 ≤ C := by linarith
    have hval6 : cutoffObj 1 C example7Set 6 = 2 + 2 * C := by
      rw [cutoffObj_example7Set]
      rw [show |(6 : ℝ)| = 6 by norm_num, show |(6 : ℝ) - 1 / 2| = 11 / 2 by norm_num,
        show |(6 : ℝ) - 5| = 1 by norm_num, show |(6 : ℝ) - 6| = 0 by norm_num,
        show |(6 : ℝ) - 7| = 1 by norm_num]
      rw [min_eq_right (by linarith : C ≤ 6), min_eq_right (by linarith : C ≤ 11 / 2),
        min_eq_left (by linarith : (1 : ℝ) ≤ C), min_eq_left hC0]
      ring
    have hlb : ∀ x : ℝ, 2 + 2 * C ≤ cutoffObj 1 C example7Set x := by
      intro x
      rw [cutoffObj_example7Set]
      by_cases hx_right : 1 / 2 + C ≤ x
      · have hm0 : min |x| C = C := min_eq_right (by rw [abs_of_pos (by linarith)]; linarith)
        have hm1 : min |x - 1 / 2| C = C :=
          min_eq_right (by rw [abs_of_nonneg (by linarith)]; linarith)
        have hcl := cluster567_lb hC0 x
        rw [min_eq_left (by linarith : (1 : ℝ) ≤ C)] at hcl
        linarith
      · by_cases hx_left : x ≤ 5 - C
        · have hm01 : 1 / 2 ≤ min |x| C + min |x - 1 / 2| C := by
            have h := min_abs_add_min_abs_ge hC0 0 (1 / 2) x
            have hm : min |(0 : ℝ) - 1 / 2| C = 1 / 2 := by
              rw [show |(0 : ℝ) - 1 / 2| = 1 / 2 by norm_num]
              exact min_eq_left (by linarith)
            rwa [hm, sub_zero] at h
          have hm5 : min |x - 5| C = C :=
            min_eq_right (by rw [abs_of_nonpos (by linarith)]; linarith)
          have hm6 : min |x - 6| C = C :=
            min_eq_right (by rw [abs_of_neg (by linarith)]; linarith)
          have hm7 : min |x - 7| C = C :=
            min_eq_right (by rw [abs_of_neg (by linarith)]; linarith)
          linarith
        · push Not at hx_right hx_left
          have hx_lt6 : x < 6 := by linarith
          have hm7 : min |x - 7| C = min (7 - x) C := by
            rw [abs_of_neg (by linarith), show -(x - 7) = 7 - x by ring]
          have hm6 : min |x - 6| C = min (6 - x) C := by
            rw [abs_of_neg (by linarith), show -(x - 6) = 6 - x by ring]
          rcases le_or_gt x (1 / 2) with hx_half | hx_half
          · have hm01 : 1 / 2 ≤ min |x| C + min |x - 1 / 2| C := by
              have h := min_abs_add_min_abs_ge hC0 0 (1 / 2) x
              have hm : min |(0 : ℝ) - 1 / 2| C = 1 / 2 := by
                rw [show |(0 : ℝ) - 1 / 2| = 1 / 2 by norm_num]
                exact min_eq_left (by linarith)
              rwa [hm, sub_zero] at h
            have hm5' : min |x - 5| C = 5 - x := by
              rw [abs_of_neg (by linarith), show -(x - 5) = 5 - x by ring]
              exact min_eq_left (by linarith)
            have hm6' : min |x - 6| C = C :=
              min_eq_right (by rw [abs_of_neg (by linarith)]; linarith)
            have hm7' : min |x - 7| C = C :=
              min_eq_right (by rw [abs_of_neg (by linarith)]; linarith)
            linarith
          · rcases le_or_gt x 5 with hx5 | hx5
            · have ha0 : |x| = x := abs_of_pos (by linarith)
              have ha1 : |x - 1 / 2| = x - 1 / 2 := abs_of_pos (by linarith)
              have ha5 : |x - 5| = 5 - x := by
                rw [abs_of_nonpos (by linarith)]; ring
              rw [ha0, ha1, ha5, hm6, hm7]
              have hm1_eq : min (x - 1 / 2) C = x - 1 / 2 := min_eq_left (by linarith)
              have hm5_eq : min (5 - x) C = 5 - x := min_eq_left (by linarith)
              rw [hm1_eq, hm5_eq]
              by_cases hc0 : x ≤ C <;> by_cases hc6 : 6 - x ≤ C
              · have h0 := min_eq_left hc0
                have h6 := min_eq_left hc6
                rcases min_cases (7 - x) C with ⟨h7, _⟩ | ⟨h7, _⟩ <;> linarith
              · have h0 := min_eq_left hc0
                have h6 := min_eq_right (le_of_not_ge hc6)
                have h7 : min (7 - x) C = C := min_eq_right (by linarith)
                linarith
              · have h0 := min_eq_right (le_of_not_ge hc0)
                have h6 := min_eq_left hc6
                rcases min_cases (7 - x) C with ⟨h7, _⟩ | ⟨h7, _⟩ <;> linarith
              · have h0 := min_eq_right (le_of_not_ge hc0)
                have h6 := min_eq_right (le_of_not_ge hc6)
                have h7 : min (7 - x) C = C := min_eq_right (by linarith)
                linarith
            · have ha0 : |x| = x := abs_of_pos (by linarith)
              have ha1 : |x - 1 / 2| = x - 1 / 2 := abs_of_pos (by linarith)
              have ha5 : |x - 5| = x - 5 := abs_of_pos (by linarith)
              rw [ha0, ha1, ha5, hm6, hm7]
              have hm1_eq : min (x - 1 / 2) C = x - 1 / 2 := min_eq_left (by linarith)
              have hm5_eq : min (x - 5) C = x - 5 := min_eq_left (by linarith)
              have hm6_eq : min (6 - x) C = 6 - x := min_eq_left (by linarith)
              rw [hm1_eq, hm5_eq, hm6_eq]
              rcases min_cases x C with ⟨_, _⟩ | ⟨_, _⟩ <;>
                rcases min_cases (7 - x) C with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have h6_opt : (6 : ℝ) ∈ cutoffOptSol 1 C example7Set := by
      rw [mem_cutoffOptSol_iff]
      intro y
      rw [hval6]
      exact hlb y
    refine ⟨h6_opt, ?_⟩
    rw [← (mem_cutoffOptSol_iff_eq_cutoffOptVal hC0 1 example7Set 6).mp h6_opt, hval6]
  · -- Strict interior of Regime 3: 3/2 < C < 21/4 gives cutoffOptSol = {6}
    intro C hClo hChi
    have hC0 : 0 ≤ C := by linarith
    have hval6 : cutoffObj 1 C example7Set 6 = 2 + 2 * C := by
      rw [cutoffObj_example7Set]
      rw [show |(6 : ℝ)| = 6 by norm_num, show |(6 : ℝ) - 1 / 2| = 11 / 2 by norm_num,
        show |(6 : ℝ) - 5| = 1 by norm_num, show |(6 : ℝ) - 6| = 0 by norm_num,
        show |(6 : ℝ) - 7| = 1 by norm_num]
      rw [min_eq_right (by linarith : C ≤ 6), min_eq_right (by linarith : C ≤ 11 / 2),
        min_eq_left (by linarith : (1 : ℝ) ≤ C), min_eq_left hC0]
      ring
    have hstrict : ∀ x : ℝ, x ≠ 6 → 2 + 2 * C < cutoffObj 1 C example7Set x := by
      intro x hx6_ne
      rw [cutoffObj_example7Set]
      rcases lt_or_gt_of_ne hx6_ne with hx6 | hx6
      · rcases le_or_gt x (1 / 2) with hx_half | hx_half
        · have hm01 : 1 / 2 ≤ min |x| C + min |x - 1 / 2| C := by
            have h := min_abs_add_min_abs_ge hC0 0 (1 / 2) x
            have hm : min |(0 : ℝ) - 1 / 2| C = 1 / 2 := by
              rw [show |(0 : ℝ) - 1 / 2| = 1 / 2 by norm_num]
              exact min_eq_left (by linarith)
            rwa [hm, sub_zero] at h
          have hm6 : min |x - 6| C = C :=
            min_eq_right (by rw [abs_of_neg (by linarith)]; linarith)
          have hm7 : min |x - 7| C = C :=
            min_eq_right (by rw [abs_of_neg (by linarith)]; linarith)
          have hm5 : min (9 / 2) C ≤ min |x - 5| C :=
            min_le_min_right C (by rw [abs_of_neg (by linarith)]; linarith)
          rcases min_cases (9 / 2) C with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        · by_cases hx_right : 1 / 2 + C ≤ x
          · have hm0 : min |x| C = C :=
              min_eq_right (by rw [abs_of_pos (by linarith)]; linarith)
            have hm1 : min |x - 1 / 2| C = C :=
              min_eq_right (by rw [abs_of_pos (by linarith)]; linarith)
            have h56 : 1 ≤ min |x - 5| C + min |x - 6| C := by
              have h := min_abs_add_min_abs_ge hC0 5 6 x
              rwa [show |(5 : ℝ) - 6| = 1 by norm_num,
                min_eq_left (by linarith : (1 : ℝ) ≤ C)] at h
            have h7 : 1 < min |x - 7| C :=
              lt_min (by rw [abs_of_neg (by linarith)]; linarith) (by linarith)
            linarith
          · by_cases hx_left : x ≤ 5 - C
            · have hm01 : 1 / 2 < min |x| C + min |x - 1 / 2| C := by
                have h0 : min (1 / 2) C < min |x| C := by
                  rw [min_eq_left (by linarith : (1 / 2 : ℝ) ≤ C)]
                  exact lt_min (by rw [abs_of_pos (by linarith)]; linarith) (by linarith)
                rw [min_eq_left (by linarith : (1 / 2 : ℝ) ≤ C)] at h0
                have h1 : 0 ≤ min |x - 1 / 2| C := le_min (abs_nonneg _) hC0
                linarith
              have hm5 : min |x - 5| C = C :=
                min_eq_right (by rw [abs_of_nonpos (by linarith)]; linarith)
              have hm6 : min |x - 6| C = C :=
                min_eq_right (by rw [abs_of_neg (by linarith)]; linarith)
              have hm7 : min |x - 7| C = C :=
                min_eq_right (by rw [abs_of_neg (by linarith)]; linarith)
              linarith
            · push Not at hx_right hx_left
              have ha0 : |x| = x := abs_of_pos (by linarith)
              have ha1 : |x - 1 / 2| = x - 1 / 2 := abs_of_pos (by linarith)
              have ha6 : |x - 6| = 6 - x := by rw [abs_of_neg (by linarith)]; ring
              have ha7 : |x - 7| = 7 - x := by rw [abs_of_neg (by linarith)]; ring
              rw [ha0, ha1, ha6, ha7, min_eq_left (by linarith : x - 1 / 2 ≤ C)]
              rcases le_or_gt x 5 with hx5 | hx5
              · have ha5 : |x - 5| = 5 - x := by rw [abs_of_nonpos (by linarith)]; ring
                rw [ha5, min_eq_left (by linarith : 5 - x ≤ C)]
                by_cases hc6 : 6 - x ≤ C
                · rw [min_eq_left hc6]
                  rcases min_cases x C with ⟨_, _⟩ | ⟨_, _⟩ <;>
                    rcases min_cases (7 - x) C with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
                · rw [min_eq_right (le_of_not_ge hc6),
                    min_eq_right (by linarith : C ≤ 7 - x)]
                  rcases min_cases x C with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
              · have ha5 : |x - 5| = x - 5 := abs_of_pos (by linarith)
                rw [ha5, min_eq_left (by linarith : x - 5 ≤ C),
                  min_eq_left (by linarith : 6 - x ≤ C)]
                rcases min_cases x C with ⟨_, _⟩ | ⟨_, _⟩ <;>
                  rcases min_cases (7 - x) C with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      · have hm0 : min |x| C = C := min_eq_right (by rw [abs_of_pos (by linarith)]; linarith)
        have hm1 : min |x - 1 / 2| C = C :=
          min_eq_right (by rw [abs_of_pos (by linarith)]; linarith)
        have hm5 : min (1 : ℝ) C < min |x - 5| C ∨ C ≤ 1 := by
          left
          rw [min_eq_left (by linarith : (1 : ℝ) ≤ C)]
          exact lt_min (by rw [abs_of_pos (by linarith)]; linarith) (by linarith)
        have h67 : 1 ≤ min |x - 6| C + min |x - 7| C := by
          have h := min_abs_add_min_abs_ge hC0 6 7 x
          rw [show |(6 : ℝ) - 7| = 1 by norm_num, min_eq_left (by linarith : (1 : ℝ) ≤ C)] at h
          exact h
        rcases hm5 with hlt5 | hle1
        · rw [min_eq_left (by linarith : (1 : ℝ) ≤ C)] at hlt5
          linarith
        · linarith
    ext x
    simp only [mem_cutoffOptSol_iff, mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      linarith [hx 6, hval6, hstrict x hne]
    · rintro rfl y
      by_cases hy : y = 6
      · subst hy; exact le_rfl
      · exact (hval6.trans_lt (hstrict y hy)).le
  · -- Regime 4: 21/4 ≤ C
    intro C hClo
    have hC0 : 0 ≤ C := by linarith
    have h5_cl_val : barycenterObj 1 example7Set 5 = 25 / 2 := by
      rw [barycenterObj_def, sum_example7Set]
      simp only [Real.rpow_one, Real.dist_eq]
      norm_num
    have h5_cl_opt : (5 : ℝ) ∈ optSol 1 example7Set := by
      rw [mem_optSol_iff]
      intro x
      rw [h5_cl_val, barycenterObj_def, sum_example7Set]
      simp only [Real.rpow_one, Real.dist_eq]
      have h07 : 7 ≤ |x - 0| + |x - 7| := by
        have h := abs_sub_le (0 : ℝ) x 7
        rw [abs_sub_comm 0 x] at h
        norm_num at h ⊢
        linarith
      have h16 : 11 / 2 ≤ |x - 1 / 2| + |x - 6| := by
        have h := abs_sub_le (1 / 2 : ℝ) x 6
        rw [abs_sub_comm (1 / 2) x] at h
        norm_num at h ⊢
        linarith
      linarith [abs_nonneg (x - 5)]
    have h5_cut_val : cutoffObj 1 C example7Set 5 = 25 / 2 := by
      rw [cutoffObj_example7Set]
      norm_num
      rw [min_eq_left (by linarith : (5 : ℝ) ≤ C), min_eq_left (by linarith : (9 / 2 : ℝ) ≤ C),
        min_eq_left hC0, min_eq_left (by linarith : (1 : ℝ) ≤ C),
        min_eq_left (by linarith : (2 : ℝ) ≤ C)]
      ring
    have hlb : ∀ x : ℝ, 25 / 2 ≤ cutoffObj 1 C example7Set x := by
      intro x
      -- Monotonicity of cutoffObj in C from C_0 = 21/4 ≤ C
      have hmono : cutoffObj 1 (21 / 4) example7Set x ≤ cutoffObj 1 C example7Set x := by
        rw [cutoffObj_def, cutoffObj_def]
        exact Finset.sum_le_sum fun _ _ ↦ min_le_min_left _ hClo
      suffices 25 / 2 ≤ cutoffObj 1 (21 / 4) example7Set x by linarith
      rw [cutoffObj_example7Set]
      rcases le_or_gt x 0 with hx0 | hx0
      · rw [abs_of_nonpos hx0, abs_of_neg (by linarith), abs_of_neg (by linarith),
          abs_of_neg (by linarith), abs_of_neg (by linarith)]
        have hm6 : min (-(x - 6)) (21 / 4) = 21 / 4 := min_eq_right (by linarith)
        have hm7 : min (-(x - 7)) (21 / 4) = 21 / 4 := min_eq_right (by linarith)
        have hm5 : 5 ≤ min (-(x - 5)) (21 / 4) := le_min (by linarith) (by norm_num)
        have hm0 : 0 ≤ min (-x) (21 / 4) := le_min (by linarith) (by norm_num)
        have hm1 : 0 ≤ min (-(x - 1 / 2)) (21 / 4) := le_min (by linarith) (by norm_num)
        linarith
      · rcases le_or_gt x (1 / 2) with hx1 | hx1
        · rw [abs_of_pos hx0, abs_of_nonpos (by linarith), abs_of_neg (by linarith),
            abs_of_neg (by linarith), abs_of_neg (by linarith)]
          have hm0 : min x (21 / 4) = x := min_eq_left (by linarith)
          have hm1 : min (-(x - 1 / 2)) (21 / 4) = 1 / 2 - x := by
            rw [show -(x - 1 / 2) = 1 / 2 - x by ring]; exact min_eq_left (by linarith)
          have hm5 : min (-(x - 5)) (21 / 4) = 5 - x := by
            rw [show -(x - 5) = 5 - x by ring]; exact min_eq_left (by linarith)
          have hm6 : min (-(x - 6)) (21 / 4) = 21 / 4 := min_eq_right (by linarith)
          have hm7 : min (-(x - 7)) (21 / 4) = 21 / 4 := min_eq_right (by linarith)
          linarith
        · rcases le_or_gt x 5 with hx5 | hx5
          · rw [abs_of_pos hx0, abs_of_pos (by linarith), abs_of_nonpos (by linarith),
              abs_of_neg (by linarith), abs_of_neg (by linarith),
              show -(x - 5) = 5 - x by ring, show -(x - 6) = 6 - x by ring,
              show -(x - 7) = 7 - x by ring, min_eq_left (by linarith : x ≤ 21 / 4),
              min_eq_left (by linarith : x - 1 / 2 ≤ 21 / 4),
              min_eq_left (by linarith : 5 - x ≤ 21 / 4)]
            rcases min_cases (6 - x) (21 / 4) with ⟨_, _⟩ | ⟨_, _⟩ <;>
              rcases min_cases (7 - x) (21 / 4) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
          · rcases le_or_gt x 6 with hx6 | hx6
            · rw [abs_of_pos hx0, abs_of_pos (by linarith), abs_of_pos (by linarith),
                abs_of_nonpos (by linarith), abs_of_neg (by linarith),
                show -(x - 6) = 6 - x by ring, show -(x - 7) = 7 - x by ring,
                min_eq_left (by linarith : x - 5 ≤ 21 / 4),
                min_eq_left (by linarith : 6 - x ≤ 21 / 4),
                min_eq_left (by linarith : 7 - x ≤ 21 / 4)]
              rcases min_cases x (21 / 4) with ⟨_, _⟩ | ⟨_, _⟩ <;>
                rcases min_cases (x - 1 / 2) (21 / 4) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
            · have hm0 : min |x| (21 / 4) = 21 / 4 :=
                min_eq_right (by rw [abs_of_pos (by linarith)]; linarith)
              have hm1 : min |x - 1 / 2| (21 / 4) = 21 / 4 :=
                min_eq_right (by rw [abs_of_pos (by linarith)]; linarith)
              have hcl := cluster567_lb (by norm_num : (0 : ℝ) ≤ 21 / 4) x
              rw [min_eq_left (by norm_num : (1 : ℝ) ≤ 21 / 4)] at hcl
              linarith
    have h5_cut_opt : (5 : ℝ) ∈ cutoffOptSol 1 C example7Set := by
      rw [mem_cutoffOptSol_iff]
      intro y
      rw [h5_cut_val]
      exact hlb y
    refine ⟨h5_cut_opt, h5_cl_opt, ?_⟩
    rw [← (mem_cutoffOptSol_iff_eq_cutoffOptVal hC0 1 example7Set 5).mp h5_cut_opt, h5_cut_val]

end Example7

/-! ### 3. Properties of $g_x$ and $g$ (Lemma 29 and Theorem 30) -/

section ConcaveSensitivity

variable {X : Type*} [MetricSpace X]

/-- Lemma 29(i): piecewise-linear active
representation $g_x(C) = \sum_{a \in \mathrm{active}_C(x)} d(x, a)^q + (n - j) C$ with
$j = |\mathrm{active}_C(x)|$. -/
theorem gx_eq_sum_activePts_add (q : ℝ) (A : Finset X) (x : X) (C : ℝ) :
    gx q A x C =
      (∑ a ∈ activePts q C A x, dist x a ^ q) +
        ((A.card : ℝ) - (activePts q C A x).card) * C := by
  rw [gx_apply, cutoffObj_eq_barycenterObj_activePts_add, barycenterObj_def]
  have hcard : ((activePts q C A x).card : ℝ) + (constPts q C A x).card = A.card := by
    exact_mod_cast card_activePts_add_card_constPts q C A x
  have hconst : ((constPts q C A x).card : ℝ) = (A.card : ℝ) - (activePts q C A x).card := by
    linarith
  rw [hconst]
  ring

/-- Sorted indexed-family form of Lemma 29(i): for points $a : \mathrm{Fin}\; n
\to X$ ordered so $d_i = d(x, a_i)^q$ is non-decreasing, if $j$ is the number of active indices
($d_i \le C$), then $\sum_{i=1}^n \min\{d_i, C\} = \sum_{i < j} d_i + (n - j) C$. -/
theorem familyCutoffObj_sorted_eq {n : ℕ} (q C : ℝ) (a : Fin n → X) (x : X)
    (hsort : Monotone (fun i : Fin n ↦ dist x (a i) ^ q)) :
    let j : ℕ := (Finset.univ.filter (fun i : Fin n ↦ dist x (a i) ^ q ≤ C)).card
    familyCutoffObj q C a x =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < j), dist x (a i) ^ q) +
        ((n : ℝ) - j) * C := by
  intro j
  set Act := Finset.univ.filter (fun i : Fin n ↦ dist x (a i) ^ q ≤ C)
  have hAct_eq : Act = Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < j) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      push Not at hge
      -- Every k with k < j is < j ≤ i, so if all k ≤ i were in Act we'd have ≥ i + 1 > j elements
      have hsub : Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) ≤ i) ⊆ Act := by
        intro k hk
        rw [Finset.mem_filter] at hk ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hle_k : k ≤ i := Fin.le_iff_val_le_val.mpr hk.2
        exact (hsort hle_k).trans hi.2
      have hcard_le : (Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) ≤ i)).card ≤ j :=
        Finset.card_le_card hsub
      have hbij :
          (Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) ≤ i)).card = (i : ℕ) + 1 := by
        have h_img :
            (Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) ≤ i)).image Fin.val =
              Finset.range ((i : ℕ) + 1) := by
          ext m
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨k, hk, rfl⟩
            omega
          · intro hm
            exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, h_img, Finset.card_range]
      omega
    · have h_img :
          (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < j)).image Fin.val = Finset.range j := by
        have hj_le : j ≤ n := by
          dsimp [j]
          exact (Finset.card_le_univ _).trans (by simp)
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm hj_le⟩, hm, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, h_img, Finset.card_range]
  rw [← hAct_eq, familyCutoffObj_def]
  have hunion : Act ∪ (Finset.univ \ Act) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ Act)
  have hdisj : Disjoint Act (Finset.univ \ Act) := disjoint_sdiff_self_right
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union hdisj]
  congr 1
  · exact Finset.sum_congr rfl fun i hi ↦ min_eq_left (Finset.mem_filter.mp hi).2
  · have hconst :
        ∑ i ∈ Finset.univ \ Act, min (dist x (a i) ^ q) C =
          ((Finset.univ \ Act).card : ℝ) * C := by
      calc
        ∑ i ∈ Finset.univ \ Act, min (dist x (a i) ^ q) C = ∑ _i ∈ Finset.univ \ Act, C := by
          refine Finset.sum_congr rfl fun i hi ↦ min_eq_right ?_
          simp only [Act, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
            not_le] at hi
          exact hi.le
        _ = ((Finset.univ \ Act).card : ℝ) * C := by simp
    rw [hconst]
    have hcard_u : Act.card + (Finset.univ \ Act).card = n := by
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_fin] at this
      exact this.symm
    have hcr : ((Finset.univ \ Act).card : ℝ) = (n : ℝ) - j := by
      have : (j : ℝ) + (Finset.univ \ Act).card = n := by exact_mod_cast hcard_u
      linarith
    rw [hcr]

/-- Lemma 29(ii): $g_x$ is continuous. -/
theorem continuous_gx (q : ℝ) (A : Finset X) (x : X) :
    Continuous (gx q A x) := by
  classical
  unfold gx
  simp_rw [cutoffObj_def]
  induction A using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (continuous_const.min continuous_id).add ih

/-- Lemma 29(iii): $g_x$ is non-decreasing. -/
theorem monotone_gx (q : ℝ) (A : Finset X) (x : X) :
    Monotone (gx q A x) := by
  intro C₁ C₂ hC
  rw [gx_apply, gx_apply, cutoffObj_def, cutoffObj_def]
  exact Finset.sum_le_sum fun _ _ ↦ min_le_min_left _ hC

/-- Lemma 29(iv): $g_x$ is concave on $\mathbb{R}$ (and in
particular on $[0, \infty)$). -/
theorem concaveOn_gx (q : ℝ) (A : Finset X) (x : X) :
    ConcaveOn ℝ univ (gx q A x) := by
  refine ⟨convex_univ, fun C₁ _ C₂ _ u v hu hv huv ↦ ?_⟩
  simp only [gx_apply, cutoffObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hd : u * dist x a ^ q + v * dist x a ^ q = dist x a ^ q := by
    calc u * dist x a ^ q + v * dist x a ^ q = (u + v) * dist x a ^ q := by ring
      _ = dist x a ^ q := by rw [huv, one_mul]
  refine le_min ?_ ?_
  · have h1 : u * min (dist x a ^ q) C₁ ≤ u * dist x a ^ q :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hu
    have h2 : v * min (dist x a ^ q) C₂ ≤ v * dist x a ^ q :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hv
    linarith
  · have h1 : u * min (dist x a ^ q) C₁ ≤ u * C₁ :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hu
    have h2 : v * min (dist x a ^ q) C₂ ≤ v * C₂ :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hv
    linarith

/-- Pointwise Lipschitz bound $|g(C_1) - g(C_2)| \le |\mathcal{A}| \cdot |C_1 - C_2|$ on
$[0, \infty)$. -/
lemma abs_gOpt_sub_le [Nonempty X] (q : ℝ) (A : Finset X) {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    |gOpt q A C₁ - gOpt q A C₂| ≤ (A.card : ℝ) * |C₁ - C₂| := by
  have hstep : ∀ {U V : ℝ}, 0 ≤ U → U ≤ V →
      gOpt q A U ≤ gOpt q A V ∧ gOpt q A V - gOpt q A U ≤ (A.card : ℝ) * (V - U) := by
    intro U V hU hUV
    have hV : 0 ≤ V := hU.trans hUV
    have hmono : gOpt q A U ≤ gOpt q A V := by
      conv_rhs => rw [gOpt_apply, cutoffOptVal_def]
      exact le_ciInf fun x ↦ (cutoffOptVal_le_cutoffObj hU q A x).trans (monotone_gx q A x hUV)
    have hdiff : gOpt q A V ≤ gOpt q A U + (A.card : ℝ) * (V - U) := by
      have hub : ∀ x : X, gOpt q A V ≤ cutoffObj q U A x + (A.card : ℝ) * (V - U) := by
        intro x
        calc
          gOpt q A V ≤ cutoffObj q V A x := cutoffOptVal_le_cutoffObj hV q A x
          _ = ∑ a ∈ A, min (dist x a ^ q) V := cutoffObj_def q V A x
          _ ≤ ∑ a ∈ A, (min (dist x a ^ q) U + (V - U)) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rcases min_cases (dist x a ^ q) U with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [h1]
              have := min_le_left (dist x a ^ q) V
              linarith
            · rw [h1]
              have := min_le_right (dist x a ^ q) V
              linarith
          _ = cutoffObj q U A x + (A.card : ℝ) * (V - U) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← cutoffObj_def]
      have hshift : ∀ x : X, gOpt q A V - (A.card : ℝ) * (V - U) ≤ cutoffObj q U A x :=
        fun x ↦ by linarith [hub x]
      have hinf : gOpt q A V - (A.card : ℝ) * (V - U) ≤ gOpt q A U := by
        conv_rhs => rw [gOpt_apply, cutoffOptVal_def]
        exact le_ciInf hshift
      linarith
    exact ⟨hmono, by linarith⟩
  rcases le_total C₁ C₂ with hle | hge
  · obtain ⟨h1, h2⟩ := hstep hC₁ hle
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · obtain ⟨h1, h2⟩ := hstep hC₂ hge
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- Theorem 30: the optimal cutoff value curve
$g : [0, \infty) \to \mathbb{R}$, $C \mapsto \mathcal{Z}_C^*(\mathcal{A})$, is continuous,
non-decreasing, and concave on $[0, \infty)$. -/
theorem gOpt_continuousOn_monotoneOn_concaveOn [Nonempty X] (q : ℝ) (A : Finset X) :
    ContinuousOn (gOpt q A) (Ici 0) ∧
      MonotoneOn (gOpt q A) (Ici 0) ∧
      ConcaveOn ℝ (Ici 0) (gOpt q A) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.continuousOn_iff]
    intro C₁ hC₁ ε hε
    refine ⟨ε / ((A.card : ℝ) + 1), div_pos hε (by positivity), fun C₂ hC₂ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rw [abs_sub_comm]
    calc
      |gOpt q A C₁ - gOpt q A C₂| ≤ (A.card : ℝ) * |C₁ - C₂| :=
        abs_gOpt_sub_le q A (mem_Ici.mp hC₁) (mem_Ici.mp hC₂)
      _ ≤ ((A.card : ℝ) + 1) * |C₂ - C₁| := by
        rw [abs_sub_comm]
        nlinarith [abs_nonneg (C₂ - C₁)]
      _ < ((A.card : ℝ) + 1) * (ε / ((A.card : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · intro C₁ hC₁ C₂ _ hle
    conv_rhs => rw [gOpt_apply, cutoffOptVal_def]
    exact le_ciInf fun x ↦
      (cutoffOptVal_le_cutoffObj (mem_Ici.mp hC₁) q A x).trans (monotone_gx q A x hle)
  · refine ⟨convex_Ici 0, fun C₁ hC₁ C₂ hC₂ u v hu hv huv ↦ ?_⟩
    simp only [smul_eq_mul]
    conv_rhs => rw [gOpt_apply, cutoffOptVal_def]
    refine le_ciInf fun x ↦ ?_
    have h1 : u * gOpt q A C₁ ≤ u * gx q A x C₁ :=
      mul_le_mul_of_nonneg_left (cutoffOptVal_le_cutoffObj (mem_Ici.mp hC₁) q A x) hu
    have h2 : v * gOpt q A C₂ ≤ v * gx q A x C₂ :=
      mul_le_mul_of_nonneg_left (cutoffOptVal_le_cutoffObj (mem_Ici.mp hC₂) q A x) hv
    have h3 : u * gx q A x C₁ + v * gx q A x C₂ ≤ gx q A x (u * C₁ + v * C₂) := by
      simpa [smul_eq_mul] using (concaveOn_gx q A x).2 (mem_univ C₁) (mem_univ C₂) hu hv huv
    rw [← gx_apply]
    linarith

/-- Finite candidate-envelope representation from the proof of Theorem 30
(`MSS_Location_problems.tex:L1197-1202`): on any nonempty proper metric space and $q > 0$,
choosing one classical barycenter $\xi_B \in \mathcal{X}^*(B)$ for each subset
$B \subseteq \mathcal{A}$ yields $g(C) = \min_{B \subseteq \mathcal{A}} g_{\xi_B}(C)$ for all
$C \ge 0$. -/
theorem gOpt_eq_inf_powerset [ProperSpace X] [Nonempty X] {q : ℝ} (hq : 0 < q) (A : Finset X)
    (pick : Finset X → X) (hpick : ∀ B ⊆ A, pick B ∈ optSol q B) {C : ℝ} (hC : 0 ≤ C) :
    gOpt q A C =
      A.powerset.inf' A.powerset_nonempty (fun B ↦ gx q A (pick B) C) := by
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro B _
    exact cutoffOptVal_le_cutoffObj hC q A (pick B)
  · rcases eq_or_lt_of_le hC with rfl | hC_pos
    · have h0_le : gOpt q A 0 ≤ 0 := by
        obtain ⟨x₀⟩ := ‹Nonempty X›
        calc gOpt q A 0 ≤ cutoffObj q 0 A x₀ := cutoffOptVal_le_cutoffObj le_rfl q A x₀
          _ ≤ (A.card : ℝ) * 0 := cutoffObj_le_card_mul q 0 A x₀
          _ = 0 := by ring
      have h0_ge : 0 ≤ gOpt q A 0 := by
        rw [gOpt_apply, cutoffOptVal_def]
        exact le_ciInf fun x ↦ cutoffObj_nonneg le_rfl q A x
      have h0_eq : gOpt q A 0 = 0 := le_antisymm h0_le h0_ge
      rw [h0_eq]
      rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
      · have hemp : ({} : Finset X) ∈ (∅ : Finset X).powerset := by simp
        exact (Finset.inf'_le _ hemp).trans (by simp [gx])
      · have hsing_mem : ({a₀} : Finset X) ∈ A.powerset :=
          Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ha₀)
        calc
          A.powerset.inf' _ (fun B ↦ gx q A (pick B) 0) ≤ gx q A (pick {a₀}) 0 :=
            Finset.inf'_le _ hsing_mem
          _ ≤ (A.card : ℝ) * 0 := cutoffObj_le_card_mul q 0 A _
          _ = 0 := by ring
    · obtain ⟨ξ, hξ⟩ := cutoffOptSol_nonempty hq hC_pos A
      let B := activePts q C A ξ
      have hBA : B ⊆ A := activePts_subset q C A ξ
      have hpick_cut : pick B ∈ cutoffOptSol q C A :=
        optSol_activePts_subset_cutoffOptSol hξ (hpick B hBA)
      have hval : gx q A (pick B) C = gOpt q A C :=
        (mem_cutoffOptSol_iff_eq_cutoffOptVal hC q A (pick B)).mp hpick_cut
      rw [← hval]
      exact Finset.inf'_le _ (Finset.mem_powerset.mpr hBA)

end ConcaveSensitivity

/-! ### 4. Final Section 6 Remark on $g^{(\alpha)}$ (`MSS_Location_problems.tex:L1293`) -/

section GAlphaRemark

variable {X : Type*} [MetricSpace X]

/-- Pointwise envelope formula $g^{(\alpha)}(C) = \min\{g(C), \alpha n C\}$ from the Remark at
the end of Section 6 (`MSS_Location_problems.tex:L1293`). -/
theorem gAlpha_eq_min [Nonempty X] {q α C : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) (A : Finset X) :
    gAlpha q α A C = min (gOpt q A C) (α * A.card * C) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · exact emptyOptVal_le_cutoffOptVal hC hα q A
  · calc
      emptyOptVal q C α A ≤ emptyObj q C α A none := emptyOptVal_le_emptyObj hC hα q A none
      _ = α * A.card * C := by rw [emptyObj_none]; ring
  · rw [gAlpha_apply, emptyOptVal_def]
    refine le_ciInf fun z ↦ ?_
    cases z with
    | none => exact (min_le_right _ _).trans_eq (by rw [emptyObj_none]; ring)
    | some x =>
      exact (min_le_left _ _).trans
        ((cutoffOptVal_le_cutoffObj hC q A x).trans_eq (emptyObj_some q C α A x).symm)

/-- First regime of the final Section 6 Remark (`MSS_Location_problems.tex:L1293`): if
$\alpha \ge \frac{n - 1}{n}$, then $g^{(\alpha)}(C) = g(C)$ for all $C \ge 0$. -/
theorem gAlpha_eq_gOpt_of_pred_div_le {q α C : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    {A : Finset X} (hA : A.Nonempty) (hα : ((A.card : ℝ) - 1) / A.card ≤ α) :
    gAlpha q α A C = gOpt q A C := by
  have _ : Nonempty X := ⟨hA.choose⟩
  have hn_pos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h1_le : (1 : ℝ) ≤ A.card := by exact_mod_cast Nat.succ_le_of_lt hA.card_pos
  have hα_nn : 0 ≤ α := (div_nonneg (sub_nonneg.mpr h1_le) hn_pos.le).trans hα
  rw [gAlpha_eq_min hC hα_nn]
  refine min_eq_left ?_
  have hmul : (A.card : ℝ) - 1 ≤ α * A.card := (div_le_iff₀ hn_pos).mp hα
  exact (cutoffOptVal_le_pred_card_mul hq hC hA).trans (mul_le_mul_of_nonneg_right hmul hC)

/-- Exact initial slope $g(C) = (n - 1) C$ for small cutoffs $0 \le C < \min_{a_1 \ne a_2}
d(a_1, a_2)^q / 2^q$ on any metric space. -/
theorem gOpt_eq_pred_card_mul_of_lt_pair_div {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    {A : Finset X} (hA : A.Nonempty)
    (hsmall : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → C < dist a₁ a₂ ^ q / 2 ^ q) :
    gOpt q A C = ((A.card : ℝ) - 1) * C := by
  have _ : Nonempty X := ⟨hA.choose⟩
  refine le_antisymm (cutoffOptVal_le_pred_card_mul hq hC hA) ?_
  rw [gOpt_apply, cutoffOptVal_def]
  refine le_ciInf fun x ↦ ?_
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · simpa using cutoffObj_nonneg le_rfl q A x
  · have hcard_act : (activePts q C A x).card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro a₁ a₂ ha₁ ha₂
      by_contra hne
      have hd₁ := (mem_activePts_iff.mp ha₁).2
      have hd₂ := (mem_activePts_iff.mp ha₂).2
      have hr₁ := (dist_rpow_le_iff hq hC x a₁).mp hd₁
      have hr₂ := (dist_rpow_le_iff hq hC x a₂).mp hd₂
      have htri : dist a₁ a₂ ≤ 2 * C ^ (1 / q) := by
        calc
          dist a₁ a₂ ≤ dist a₁ x + dist x a₂ := dist_triangle a₁ x a₂
          _ = dist x a₁ + dist x a₂ := by rw [dist_comm a₁ x]
          _ ≤ 2 * C ^ (1 / q) := by linarith
      have hpow : dist a₁ a₂ ^ q ≤ 2 ^ q * C := by
        calc
          dist a₁ a₂ ^ q ≤ (2 * C ^ (1 / q)) ^ q := Real.rpow_le_rpow dist_nonneg htri hq.le
          _ = 2 ^ q * (C ^ (1 / q)) ^ q := Real.mul_rpow (by norm_num) (Real.rpow_nonneg hC _)
          _ = 2 ^ q * C := by
            rw [← Real.rpow_mul hC, one_div_mul_cancel hq.ne', Real.rpow_one]
      have hlt := hsmall a₁ (mem_activePts_iff.mp ha₁).1 a₂ (mem_activePts_iff.mp ha₂).1 hne
      have h2pos : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
      rw [lt_div_iff₀ h2pos, mul_comm] at hlt
      linarith
    have hsum := card_activePts_add_card_constPts q C A x
    have hconst_ge : (A.card : ℝ) - 1 ≤ (constPts q C A x).card := by
      have hnat : A.card ≤ 1 + (constPts q C A x).card := by omega
      have hreal : (A.card : ℝ) ≤ 1 + (constPts q C A x).card := by exact_mod_cast hnat
      linarith
    have h1 := cutoffObj_eq_barycenterObj_activePts_add q C A x
    have h2 := barycenterObj_nonneg q (activePts q C A x) x
    have h3 : ((A.card : ℝ) - 1) * C ≤ (constPts q C A x).card * C :=
      mul_le_mul_of_nonneg_right hconst_ge hC
    linarith

/-- Second regime of the final Section 6 Remark (`MSS_Location_problems.tex:L1293`): when
$|\mathcal{A}| > 1$ and $0 < \alpha < \frac{n - 1}{n}$, there is a unique positive cutoff
$C_0 > 0$ solving $g(C_0) = \alpha n C_0$, with $g^{(\alpha)}(C) = \alpha n C$ on $[0, C_0]$
and $g^{(\alpha)}(C) = g(C)$ on $[C_0, \infty)$. -/
theorem existsUnique_pos_gOpt_eq_linear {q α : ℝ} (hq : 0 < q) (hα_pos : 0 < α)
    {A : Finset X} (hcard : 1 < A.card) (hα_lt : α < ((A.card : ℝ) - 1) / A.card) :
    ∃ C₀ : ℝ, (0 < C₀ ∧ gOpt q A C₀ = α * A.card * C₀) ∧
      (∀ C : ℝ, 0 < C → gOpt q A C = α * A.card * C → C = C₀) ∧
      (∀ C ∈ Icc 0 C₀, gAlpha q α A C = α * A.card * C) ∧
      (∀ C : ℝ, C₀ ≤ C → gAlpha q α A C = gOpt q A C) := by
  classical
  have hA : A.Nonempty := Finset.card_pos.mp (lt_trans zero_lt_one hcard)
  have _ : Nonempty X := ⟨hA.choose⟩
  obtain ⟨b₁, hb₁, b₂, hb₂, hne_b⟩ := Finset.one_lt_card.mp hcard
  let pairs := (A ×ˢ A).filter (fun p ↦ p.1 ≠ p.2)
  have hpairs_ne : pairs.Nonempty :=
    ⟨(b₁, b₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb₁, hb₂⟩, hne_b⟩⟩
  let m0 : ℝ := pairs.inf' hpairs_ne (fun p ↦ dist p.1 p.2 ^ q / 2 ^ q)
  have hm0_pos : 0 < m0 := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    exact div_pos (Real.rpow_pos_of_pos (dist_pos.mpr hp_ne) q)
      (Real.rpow_pos_of_pos (by norm_num) q)
  let δ : ℝ := m0 / 2
  have hδ_pos : 0 < δ := half_pos hm0_pos
  have hg_δ : gOpt q A δ = ((A.card : ℝ) - 1) * δ := by
    refine gOpt_eq_pred_card_mul_of_lt_pair_div hq hδ_pos.le hA fun a₁ ha₁ a₂ ha₂ hne ↦ ?_
    have hmem : (a₁, a₂) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha₁, ha₂⟩, hne⟩
    have hle : m0 ≤ dist a₁ a₂ ^ q / 2 ^ q := Finset.inf'_le _ hmem
    dsimp [δ]
    linarith
  have hn_pos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hαn_pos : 0 < α * A.card := mul_pos hα_pos hn_pos
  have hslope_diff : 0 < ((A.card : ℝ) - 1) - α * A.card := by
    have := (lt_div_iff₀ hn_pos).mp hα_lt
    linarith
  let h : ℝ → ℝ := fun C ↦ gOpt q A C - α * A.card * C
  have hh_δ_pos : 0 < h δ := by
    dsimp [h]
    rw [hg_δ]
    have : ((A.card : ℝ) - 1) * δ - α * A.card * δ = (((A.card : ℝ) - 1) - α * A.card) * δ := by
      ring
    rw [this]
    exact mul_pos hslope_diff hδ_pos
  let Chi : ℝ := max δ ((optVal q A + 1) / (α * A.card))
  have hδ_le_Chi : δ ≤ Chi := le_max_left _ _
  have hChi_pos : 0 < Chi := hδ_pos.trans_le hδ_le_Chi
  have hh_Chi_neg : h Chi < 0 := by
    dsimp [h]
    have h1 : gOpt q A Chi ≤ optVal q A := cutoffOptVal_le_optVal hChi_pos.le q A
    have h2 : (optVal q A + 1) / (α * A.card) ≤ Chi := le_max_right _ _
    have h3 : optVal q A + 1 ≤ α * A.card * Chi := by
      have := (div_le_iff₀ hαn_pos).mp h2
      linarith
    linarith
  obtain ⟨hcont_g, _, hconc_g⟩ := gOpt_continuousOn_monotoneOn_concaveOn q A
  have hsub_icc : Icc δ Chi ⊆ Ici (0 : ℝ) := fun x hx ↦ mem_Ici.mpr (hδ_pos.le.trans hx.1)
  have hcont_h : ContinuousOn h (Icc δ Chi) :=
    (hcont_g.mono hsub_icc).sub (continuous_const.mul continuous_id).continuousOn
  have h0_mem : (0 : ℝ) ∈ Icc (h Chi) (h δ) := ⟨hh_Chi_neg.le, hh_δ_pos.le⟩
  obtain ⟨C₀, hC₀_mem, hC₀_eq⟩ := intermediate_value_Icc' hδ_le_Chi hcont_h h0_mem
  have hδ_lt_C₀ : δ < C₀ := lt_of_le_of_ne hC₀_mem.1 fun heq ↦ by
    rw [← heq] at hC₀_eq; linarith
  have hC₀_pos : 0 < C₀ := hδ_pos.trans hδ_lt_C₀
  have hg_C₀ : gOpt q A C₀ = α * A.card * C₀ := sub_eq_zero.mp hC₀_eq
  have hg_0 : gOpt q A 0 = 0 :=
    le_antisymm
      ((cutoffOptVal_le_cutoffObj le_rfl q A b₁).trans
        (by simpa using cutoffObj_le_card_mul q 0 A b₁))
      (by rw [gOpt_apply, cutoffOptVal_def]; exact le_ciInf fun x ↦ cutoffObj_nonneg le_rfl q A x)
  have hh_pos_lt : ∀ C : ℝ, 0 < C → C < C₀ → 0 < h C := by
    intro C hC_pos hC_lt
    by_cases hle_δ : C ≤ δ
    · let θ : ℝ := C / δ
      have hθ0 : 0 < θ := div_pos hC_pos hδ_pos
      have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hδ_pos).mpr hle_δ)
      have hcomb : (1 - θ) * 0 + θ * δ = C := by dsimp [θ]; field_simp [hδ_pos.ne']; ring
      have hc := hconc_g.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hδ_pos.le) hθ1 hθ0.le (by ring)
      have hcomb' : θ * δ = C := by linarith [hcomb]
      simp only [smul_eq_mul, hg_0, mul_zero, zero_add, hcomb'] at hc
      dsimp [h] at hh_δ_pos ⊢
      have hlin : α * A.card * C = θ * (α * A.card * δ) := by
        rw [← hcomb']; ring
      nlinarith
    · push Not at hle_δ
      have hspan : 0 < C₀ - δ := sub_pos.mpr hδ_lt_C₀
      let θ : ℝ := (C - δ) / (C₀ - δ)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hle_δ.le) hspan.le
      have hθ1 : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hspan).mpr (by linarith))
      have hcomb : (1 - θ) * δ + θ * C₀ = C := by dsimp [θ]; field_simp [hspan.ne']; ring
      have hc :=
        hconc_g.2 (mem_Ici.mpr hδ_pos.le) (mem_Ici.mpr hC₀_pos.le) hθ1.le hθ0 (by ring)
      simp only [smul_eq_mul, hcomb, hg_C₀] at hc
      dsimp [h] at hh_δ_pos ⊢
      have hlin : α * A.card * C = (1 - θ) * (α * A.card * δ) + θ * (α * A.card * C₀) := by
        rw [← hcomb]; ring
      nlinarith
  have hh_neg_gt : ∀ C : ℝ, C₀ < C → h C < 0 := by
    intro C hC_gt
    have hspan : 0 < C - δ := by linarith
    let θ : ℝ := (C₀ - δ) / (C - δ)
    have hθ0 : 0 < θ := div_pos (sub_pos.mpr hδ_lt_C₀) hspan
    have hθ1 : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hspan).mpr (by linarith))
    have hcomb : (1 - θ) * δ + θ * C = C₀ := by dsimp [θ]; field_simp [hspan.ne']; ring
    have hc :=
      hconc_g.2 (mem_Ici.mpr hδ_pos.le) (mem_Ici.mpr (hC₀_pos.le.trans hC_gt.le))
        hθ1.le hθ0.le (by ring)
    simp only [smul_eq_mul, hcomb, hg_C₀] at hc
    dsimp [h] at hh_δ_pos ⊢
    have hlin : α * A.card * C₀ = (1 - θ) * (α * A.card * δ) + θ * (α * A.card * C) := by
      rw [← hcomb]; ring
    by_contra hge
    push Not at hge
    have h1 : 0 < (1 - θ) * (gOpt q A δ - α * A.card * δ) := mul_pos hθ1 hh_δ_pos
    have h2 : 0 ≤ θ * (gOpt q A C - α * A.card * C) := mul_nonneg hθ0.le hge
    linarith
  refine ⟨C₀, ⟨hC₀_pos, hg_C₀⟩, ?_, ?_, ?_⟩
  · intro C hC_pos hC_eq
    have hhC0 : h C = 0 := sub_eq_zero.mpr hC_eq
    rcases lt_trichotomy C C₀ with hlt | rfl | hgt
    · linarith [hh_pos_lt C hC_pos hlt]
    · rfl
    · linarith [hh_neg_gt C hgt]
  · intro C hC_icc
    rw [gAlpha_eq_min hC_icc.1 hα_pos.le]
    refine min_eq_right ?_
    rcases eq_or_lt_of_le hC_icc.1 with rfl | hC_pos
    · rw [hg_0]
      norm_num
    · rcases eq_or_lt_of_le hC_icc.2 with rfl | hC_lt
      · exact hg_C₀.symm.le
      · have := hh_pos_lt C hC_pos hC_lt
        dsimp [h] at this
        linarith
  · intro C hC_ge
    rw [gAlpha_eq_min (hC₀_pos.le.trans hC_ge) hα_pos.le]
    refine min_eq_left ?_
    rcases eq_or_lt_of_le hC_ge with rfl | hC_gt
    · exact hg_C₀.le
    · have := hh_neg_gt C hC_gt
      dsimp [h] at this
      linarith

end GAlphaRemark

end Papers.arxiv_2203_00910
