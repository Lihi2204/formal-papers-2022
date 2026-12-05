module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Gallo, Caio Pena, "Critical
   Parameter of the Frog Model on Homogeneous Trees with Geometric Lifetime", arXiv:2206.13695,
   https://arxiv.org/abs/2206.13695, DOI: https://doi.org/10.1007/s10955-022-03049-4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13695.LowerBound
public import Papers.arxiv_2206_13695.OrientedCritical

/-!
# Main Bounds for the Critical Parameter of the Frog Model on Homogeneous Trees

This module assembles the results of Sections 1–3 and the Appendix of Sandro Gallo and Caio Pena,
*Critical Parameter of the Frog Model on Homogeneous Trees with Geometric Lifetime*
(`arXiv:2206.13695`), proving Theorem 1 (, `\eqref{eq:bounds}`), the
two-sided bounds on the oriented critical parameter $\hat{p}_c(d)$ from Proposition 3 and
Lemma 4, and the cross-dimension monotonicity comparisons $p_c(m) < p_c(d)$ for
$m \ge \frac{7}{4} d$.

## Main declarations

- `Papers.arxiv_2206_13695.paramR_pCritOriented_mem_Ioo`,
  `Papers.arxiv_2206_13695.root_polyL_le_paramR_pCritOriented`,
  `Papers.arxiv_2206_13695.paramR_pCritOriented_le_root_polyU`,
  `Papers.arxiv_2206_13695.explicitRL_le_paramR_pCritOriented`,
  `Papers.arxiv_2206_13695.paramR_pCritOriented_le_explicitRU`: polynomial-root and explicit
  rational bounds on $r(\hat{p}_c(d), d)$.
- `Papers.arxiv_2206_13695.paramP_explicitRL_le_pCritOriented`,
  `Papers.arxiv_2206_13695.pCritOriented_le_theoremUpperBound`: two-sided explicit bounds on
  the critical parameter $\hat{p}_c(d)$ of the oriented frog model.
- `Papers.arxiv_2206_13695.pCrit_le_theoremUpperBound`,
  `Papers.arxiv_2206_13695.theorem_bounds`,
  `Papers.arxiv_2206_13695.theorem_bounds_explicit`: **Theorem 1** (,
  `\eqref{eq:bounds}`) establishing the explicit lower and upper bounds on $p_c(d)$ for all
  $d \ge 2$.
- `Papers.arxiv_2206_13695.theoremUpperBound_lt_theoremLowerBound_of_seven_mul_le`,
  `Papers.arxiv_2206_13695.pCrit_lt_pCrit_of_seven_mul_le`,
  `Papers.arxiv_2206_13695.pCrit_four_lt_pCrit_two`,
  `Papers.arxiv_2206_13695.pCrit_seven_lt_pCrit_four`,
  `Papers.arxiv_2206_13695.pCrit_thirteen_lt_pCrit_seven`: strict cross-dimension comparisons
  $p_c(d) > p_c(m)$ for $m \ge 1.75 d$ ($d \ge 2$), including
  $p_c(2) > p_c(4) > p_c(7) > p_c(13)$.
- Subsection 3.3 and Subsection 3.4:
  `Papers.arxiv_2206_13695.paramP_explicitRL_le_pCritOriented`,
  `Papers.arxiv_2206_13695.pCritOriented_le_theoremUpperBound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set

namespace Papers.arxiv_2206_13695

/-! ### 1. Oriented critical parameter bounds -/

section OrientedAndMainBounds

/-- For $d \ge 2$, $r(\hat{p}_c(d), d)$ lies in the open interval $(0, 1 / d)$. -/
theorem paramR_pCritOriented_mem_Ioo {d : ℕ} (hd : 2 ≤ d) :
    paramR d (pCritOriented d) ∈ Ioo (0 : ℝ) (1 / (d : ℝ)) := by
  have hd1 : 1 ≤ d := by omega
  have hpc_mem : pCritOriented d ∈ Icc (0 : ℝ) 1 := pCritOriented_mem_Icc hd1
  have hr_icc : paramR d (pCritOriented d) ∈ Icc (0 : ℝ) (1 / (d : ℝ)) :=
    mapsTo_paramR hd hpc_mem
  have hgraal := graalSeries_paramR_pCritOriented_eq_one hd
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_ne hr_icc.1 fun h0 ↦ ?_
    rw [← h0, graalSeries_zero] at hgraal
    norm_num at hgraal
  · refine lt_of_le_of_ne hr_icc.2 fun h1 ↦ ?_
    have hpc_one : pCritOriented d = 1 := by
      rw [← paramP_paramR hd hpc_mem, h1, paramP_inv_d hd]
    have hpU_mem : theoremUpperBound d ∈ Icc (0 : ℝ) 1 := by
      rw [← paramP_explicitRU_eq_theoremUpperBound hd]
      have hrU := explicitRU_mem_Ioo hd
      exact mapsTo_paramP hd ⟨hrU.1.le, hrU.2.le⟩
    have hpU_lt_one : theoremUpperBound d < 1 :=
      (theoremUpperBound_lt_lmpUpperBound hd).trans (by
        have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
        rw [div_lt_one (by linarith)]
        linarith)
    have hlow_gt1 : 1 < seriesLowerBound d (explicitRU d) := by
      by_contra hle
      push Not at hle
      have hpoly := (seriesLowerBound_le_one_iff hd (explicitRU_mem_Ioo hd).2).mp hle
      linarith [polyU_explicitRU_neg hd]
    have hgraal_gt1 : 1 < graalSeries d (explicitRU d) :=
      hlow_gt1.trans_le
        (seriesLowerBound_le_graalSeries_le_seriesUpperBound hd (explicitRU_mem_Ioo hd)).1
    have hsurv : 0 < (frogMeasure d (theoremUpperBound d)).real (OrientedFrogSurvives d) := by
      refine measureReal_orientedFrogSurvives_pos_of_exists_one_lt hd
        (exists_one_lt_mul_orientedRayProb_of_one_lt_graalSeries hd hpU_mem ?_)
      have hrU := explicitRU_mem_Ioo hd
      rwa [← paramP_explicitRU_eq_theoremUpperBound hd,
        paramR_paramP hd ⟨hrU.1.le, hrU.2.le⟩]
    have hpc_le : pCritOriented d ≤ theoremUpperBound d :=
      csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨hpU_mem, hsurv⟩
    linarith

/-- Lower polynomial-root bound $\underline{r}(d) \le r(\hat{p}_c(d), d)$ (Proposition 3). -/
theorem root_polyL_le_paramR_pCritOriented {d : ℕ} (hd : 2 ≤ d)
    {rL0 : ℝ} (hrL0 : rL0 ∈ Ioo (0 : ℝ) (1 / (d : ℝ))) (hrootL : polyL d rL0 = 0) :
    rL0 ≤ paramR d (pCritOriented d) :=
  root_polyL_le_of_graalSeries_eq_one hd (paramR_pCritOriented_mem_Ioo hd)
    (graalSeries_paramR_pCritOriented_eq_one hd) hrL0 hrootL

/-- Upper polynomial-root bound $r(\hat{p}_c(d), d) \le \overline{r}(d)$ (Proposition 3). -/
theorem paramR_pCritOriented_le_root_polyU {d : ℕ} (hd : 2 ≤ d)
    {rU0 : ℝ} (hrU0 : rU0 ∈ Ioo (0 : ℝ) (1 / (d : ℝ))) (hrootU : polyU d rU0 = 0) :
    paramR d (pCritOriented d) ≤ rU0 :=
  le_root_polyU_of_graalSeries_eq_one hd (paramR_pCritOriented_mem_Ioo hd)
    (graalSeries_paramR_pCritOriented_eq_one hd) hrU0 hrootU

/-- Explicit rational lower bound $r_L(d) \le r(\hat{p}_c(d), d)$ for $d \ge 2$ (Lemma 4). -/
theorem explicitRL_le_paramR_pCritOriented {d : ℕ} (hd : 2 ≤ d) :
    explicitRL d ≤ paramR d (pCritOriented d) := by
  obtain ⟨rL0, ⟨hrL0_mem, hrootL⟩, _⟩ := existsUnique_root_polyL hd
  exact (explicitRL_le_root_polyL hd hrL0_mem hrootL).trans
    (root_polyL_le_paramR_pCritOriented hd hrL0_mem hrootL)

/-- Explicit rational upper bound $r(\hat{p}_c(d), d) \le r_U(d)$ for $d \ge 2$ (Lemma 4). -/
theorem paramR_pCritOriented_le_explicitRU {d : ℕ} (hd : 2 ≤ d) :
    paramR d (pCritOriented d) ≤ explicitRU d := by
  obtain ⟨rU0, ⟨hrU0_mem, hrootU⟩, _⟩ := existsUnique_root_polyU hd
  exact (paramR_pCritOriented_le_root_polyU hd hrU0_mem hrootU).trans
    (root_polyU_le_explicitRU hd hrU0_mem hrootU)

/-- Explicit lower bound $p(r_L(d), d) \le \hat{p}_c(d)$ on the oriented critical parameter
(Display `\eqref{eq:r_vs_p}` and Lemma 4). -/
theorem paramP_explicitRL_le_pCritOriented {d : ℕ} (hd : 2 ≤ d) :
    paramP d (explicitRL d) ≤ pCritOriented d := by
  have hd1 : 1 ≤ d := by omega
  have hrL := explicitRL_mem_Ioo hd
  have hrc := paramR_pCritOriented_mem_Ioo hd
  rw [← paramP_paramR hd (pCritOriented_mem_Icc hd1)]
  exact (strictMonoOn_paramP hd).monotoneOn ⟨hrL.1.le, hrL.2.le⟩ ⟨hrc.1.le, hrc.2.le⟩
    (explicitRL_le_paramR_pCritOriented hd)

/-- Explicit upper bound $\hat{p}_c(d) \le \mathrm{theoremUpperBound}(d)$ on the oriented critical
parameter (Display `\eqref{eq:r_vs_p}` and Lemma 4). -/
theorem pCritOriented_le_theoremUpperBound {d : ℕ} (hd : 2 ≤ d) :
    pCritOriented d ≤ theoremUpperBound d := by
  have hd1 : 1 ≤ d := by omega
  have hrU := explicitRU_mem_Ioo hd
  have hrc := paramR_pCritOriented_mem_Ioo hd
  rw [← paramP_paramR hd (pCritOriented_mem_Icc hd1), ← paramP_explicitRU_eq_theoremUpperBound hd]
  exact (strictMonoOn_paramP hd).monotoneOn ⟨hrc.1.le, hrc.2.le⟩ ⟨hrU.1.le, hrU.2.le⟩
    (paramR_pCritOriented_le_explicitRU hd)

/-- Upper bound of Theorem 1: $p_c(d) \le \mathrm{theoremUpperBound}(d)$ for every $d \ge 2$. -/
theorem pCrit_le_theoremUpperBound {d : ℕ} (hd : 2 ≤ d) :
    pCrit d ≤ theoremUpperBound d :=
  (pCrit_le_pCritOriented (by omega)).trans (pCritOriented_le_theoremUpperBound hd)

/-- **Theorem 1**: for any $d \ge 2$, the critical parameter $p_c(d)$
of the frog model on $\mathbb{T}_d$ with geometric lifetime satisfies
`theoremLowerBound d ≤ pCrit d ∧ pCrit d ≤ theoremUpperBound d`. -/
theorem theorem_bounds {d : ℕ} (hd : 2 ≤ d) :
    theoremLowerBound d ≤ pCrit d ∧ pCrit d ≤ theoremUpperBound d :=
  ⟨theoremLowerBound_le_pCrit hd, pCrit_le_theoremUpperBound hd⟩

/-- **Theorem 1 (, Display `\eqref{eq:bounds}`)**: expanded closed-form
statement for any $d \ge 2$:
$$\frac{2(d+1)}{\sqrt{4d^2+4d-3}+2d+1} \le p_c(d) \le
\frac{(d+1)\left(2 - \frac{1}{14d^2} - 4d\right)(5d - 8d^2)}
{(5d - 8d^2)^2 + d\left(2 - \frac{1}{14d^2} - 4d\right)^2}.$$ -/
theorem theorem_bounds_explicit {d : ℕ} (hd : 2 ≤ d) :
    2 * ((d : ℝ) + 1) / (Real.sqrt (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3) + 2 * (d : ℝ) + 1) ≤
      pCrit d ∧
    pCrit d ≤
      ((d : ℝ) + 1) * (2 - 1 / (14 * (d : ℝ) ^ 2) - 4 * (d : ℝ)) *
        (5 * (d : ℝ) - 8 * (d : ℝ) ^ 2) /
        ((5 * (d : ℝ) - 8 * (d : ℝ) ^ 2) ^ 2 +
          (d : ℝ) * (2 - 1 / (14 * (d : ℝ) ^ 2) - 4 * (d : ℝ)) ^ 2) := by
  simpa only [theoremLowerBound_def, theoremUpperBound_def] using theorem_bounds hd

end OrientedAndMainBounds

/-! ### 2. Cross-dimension strict monotonicity comparisons (Section 1) -/

section CrossDimensionMonotonicity

private lemma eight_d_cube_mul_add_one_div_lt_theoremLowerBound {d : ℕ} (hd : 2 ≤ d) :
    8 * (d : ℝ) ^ 3 * ((d : ℝ) + 1) /
      (16 * (d : ℝ) ^ 4 + 8 * (d : ℝ) ^ 3 - 4 * (d : ℝ) ^ 2 + 2 * (d : ℝ) - 1) <
      theoremLowerBound d := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdisc_nn : 0 ≤ 4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3 := by nlinarith
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  have hsqrt_lt : Real.sqrt (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3) <
      2 * (d : ℝ) + 1 - 1 / (d : ℝ) + 1 / (2 * (d : ℝ) ^ 2) - 1 / (4 * (d : ℝ) ^ 3) := by
    rw [Real.sqrt_lt' (by
      have h1 : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have h2 : 1 / (4 * (d : ℝ) ^ 3) ≤ 1 / (2 * (d : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith)]
    have hsq : (2 * (d : ℝ) + 1 - 1 / (d : ℝ) + 1 / (2 * (d : ℝ) ^ 2) - 1 / (4 * (d : ℝ) ^ 3)) ^ 2 -
        (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3) =
        (16 * (d : ℝ) ^ 4 - 24 * (d : ℝ) ^ 3 + 12 * (d : ℝ) ^ 2 - 4 * (d : ℝ) + 1) /
          (16 * (d : ℝ) ^ 6) := by
      field_simp; ring
    have hnum_pos :
        0 < 16 * (d : ℝ) ^ 4 - 24 * (d : ℝ) ^ 3 + 12 * (d : ℝ) ^ 2 - 4 * (d : ℝ) + 1 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      have hexp :
          16 * ((k : ℝ) + 2) ^ 4 - 24 * ((k : ℝ) + 2) ^ 3 +
            12 * ((k : ℝ) + 2) ^ 2 - 4 * ((k : ℝ) + 2) + 1 =
            105 + (k : ℝ) * 268 + (k : ℝ) ^ 2 * 252 + (k : ℝ) ^ 3 * 104 + (k : ℝ) ^ 4 * 16 := by
        ring
      rw [hexp]
      positivity
    have hpos :
        0 < (16 * (d : ℝ) ^ 4 - 24 * (d : ℝ) ^ 3 + 12 * (d : ℝ) ^ 2 - 4 * (d : ℝ) + 1) /
          (16 * (d : ℝ) ^ 6) := by positivity
    linarith
  have hden1 : 0 < 16 * (d : ℝ) ^ 4 + 8 * (d : ℝ) ^ 3 - 4 * (d : ℝ) ^ 2 + 2 * (d : ℝ) - 1 := by
    nlinarith
  have hden2 : 0 < Real.sqrt (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3) + 2 * (d : ℝ) + 1 := by
    linarith [Real.sqrt_nonneg (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3)]
  rw [theoremLowerBound_def, div_lt_div_iff₀ hden1 hden2]
  have h1 : Real.sqrt (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3) + 2 * (d : ℝ) + 1 <
      (16 * (d : ℝ) ^ 4 + 8 * (d : ℝ) ^ 3 - 4 * (d : ℝ) ^ 2 + 2 * (d : ℝ) - 1) /
        (4 * (d : ℝ) ^ 3) := by
    have h2 : (2 * (d : ℝ) + 1 - 1 / (d : ℝ) + 1 / (2 * (d : ℝ) ^ 2) - 1 / (4 * (d : ℝ) ^ 3)) +
        2 * (d : ℝ) + 1 =
        (16 * (d : ℝ) ^ 4 + 8 * (d : ℝ) ^ 3 - 4 * (d : ℝ) ^ 2 + 2 * (d : ℝ) - 1) /
          (4 * (d : ℝ) ^ 3) := by
      field_simp; ring
    linarith
  have hmul := mul_lt_mul_of_pos_left h1 (show 0 < 8 * (d : ℝ) ^ 3 * ((d : ℝ) + 1) by positivity)
  have hrew : 8 * (d : ℝ) ^ 3 * ((d : ℝ) + 1) *
      ((16 * (d : ℝ) ^ 4 + 8 * (d : ℝ) ^ 3 - 4 * (d : ℝ) ^ 2 + 2 * (d : ℝ) - 1) /
        (4 * (d : ℝ) ^ 3)) =
      2 * ((d : ℝ) + 1) *
        (16 * (d : ℝ) ^ 4 + 8 * (d : ℝ) ^ 3 - 4 * (d : ℝ) ^ 2 + 2 * (d : ℝ) - 1) := by
    field_simp; ring
  linarith

private lemma theoremUpperBound_lt_eight_add_seven {m : ℕ} (hm : 4 ≤ m) :
    theoremUpperBound m < (8 * (m : ℝ) + 7) / (16 * (m : ℝ)) := by
  have hm_ge : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h85_pos : 0 < 8 * (m : ℝ) - 5 := by linarith
  rw [← paramP_explicitRU_eq_theoremUpperBound (by omega : 2 ≤ m), paramP_def,
    explicitRU_eq_pos_div (by omega : 2 ≤ m)]
  set N : ℝ := 56 * (m : ℝ) ^ 3 - 28 * (m : ℝ) ^ 2 + 1
  set D : ℝ := 14 * (m : ℝ) ^ 3 * (8 * (m : ℝ) - 5)
  have hD_pos : 0 < D := by positivity
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hden1 : 0 < 1 + (m : ℝ) * (N / D) ^ 2 := by positivity
  have hden2 : 0 < 16 * (m : ℝ) := by linarith
  rw [div_lt_div_iff₀ hden1 hden2]
  have hrew : ((m : ℝ) + 1) * (N / D) * (16 * (m : ℝ)) <
        (8 * (m : ℝ) + 7) * (1 + (m : ℝ) * (N / D) ^ 2) ↔
      ((m : ℝ) + 1) * (16 * (m : ℝ)) * N * D / D ^ 2 <
        (8 * (m : ℝ) + 7) * (D ^ 2 + (m : ℝ) * N ^ 2) / D ^ 2 := by
    field_simp
  rw [hrew, div_lt_div_iff_of_pos_right (pow_pos hD_pos 2)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  simp only [N, D]
  push_cast
  suffices hnum :
      (8 * ((k : ℝ) + 4) + 7) *
        ((14 * ((k : ℝ) + 4) ^ 3 * (8 * ((k : ℝ) + 4) - 5)) ^ 2 +
          ((k : ℝ) + 4) * (56 * ((k : ℝ) + 4) ^ 3 - 28 * ((k : ℝ) + 4) ^ 2 + 1) ^ 2) -
      (((k : ℝ) + 4) + 1) * (16 * ((k : ℝ) + 4)) *
        (56 * ((k : ℝ) + 4) ^ 3 - 28 * ((k : ℝ) + 4) ^ 2 + 1) *
        (14 * ((k : ℝ) + 4) ^ 3 * (8 * ((k : ℝ) + 4) - 5)) > 0 by
    linarith
  have hexp :
      (8 * ((k : ℝ) + 4) + 7) *
        ((14 * ((k : ℝ) + 4) ^ 3 * (8 * ((k : ℝ) + 4) - 5)) ^ 2 +
          ((k : ℝ) + 4) * (56 * ((k : ℝ) + 4) ^ 3 - 28 * ((k : ℝ) + 4) ^ 2 + 1) ^ 2) -
      (((k : ℝ) + 4) + 1) * (16 * ((k : ℝ) + 4)) *
        (56 * ((k : ℝ) + 4) ^ 3 - 28 * ((k : ℝ) + 4) ^ 2 + 1) *
        (14 * ((k : ℝ) + 4) ^ 3 * (8 * ((k : ℝ) + 4) - 5)) =
      75124380 + (k : ℝ) * 143169223 + (k : ℝ) ^ 2 * 116579240 +
      (k : ℝ) ^ 3 * 52582264 + (k : ℝ) ^ 4 * 14189616 + (k : ℝ) ^ 5 * 2291184 +
      (k : ℝ) ^ 6 * 204988 + (k : ℝ) ^ 7 * 7840 := by ring
  rw [hexp]
  positivity

/-- For every $d \ge 2$ and $m \ge \frac{7}{4} d$ (i.e. $7d \le 4m$, corresponding to $a \ge 1.75$
in Section 1), the upper bound at $m$ is strictly smaller than the lower bound at $d$. -/
theorem theoremUpperBound_lt_theoremLowerBound_of_seven_mul_le {d m : ℕ}
    (hd : 2 ≤ d) (hdm : 7 * d ≤ 4 * m) :
    theoremUpperBound m < theoremLowerBound d := by
  have hm : 4 ≤ m := by omega
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm_ge : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hdm_r : 7 * (d : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hdm
  have hup := theoremUpperBound_lt_eight_add_seven hm
  have hlow := eight_d_cube_mul_add_one_div_lt_theoremLowerBound hd
  have hmid : (8 * (m : ℝ) + 7) / (16 * (m : ℝ)) ≤
      8 * (d : ℝ) ^ 3 * ((d : ℝ) + 1) /
        (16 * (d : ℝ) ^ 4 + 8 * (d : ℝ) ^ 3 - 4 * (d : ℝ) ^ 2 + 2 * (d : ℝ) - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by nlinarith)]
    have hc1 : 0 < 8 * (d : ℝ) ^ 3 + 4 * (d : ℝ) ^ 2 - 2 * (d : ℝ) + 1 := by nlinarith
    have hc2 : (14 * (d : ℝ)) * (8 * (d : ℝ) ^ 3 + 4 * (d : ℝ) ^ 2 - 2 * (d : ℝ) + 1) ≤
        (8 * (m : ℝ)) * (8 * (d : ℝ) ^ 3 + 4 * (d : ℝ) ^ 2 - 2 * (d : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hc1.le
    linarith
  exact hup.trans (hmid.trans_lt hlow)

/-- Strict cross-dimension monotonicity: whenever $d \ge 2$ and $7d \le 4m$ (i.e. $m \ge 1.75 d$),
$p_c(m) < p_c(d)$ (Section 1). -/
theorem pCrit_lt_pCrit_of_seven_mul_le {d m : ℕ} (hd : 2 ≤ d) (hdm : 7 * d ≤ 4 * m) :
    pCrit m < pCrit d :=
  (pCrit_le_theoremUpperBound (by omega : 2 ≤ m)).trans_lt
    ((theoremUpperBound_lt_theoremLowerBound_of_seven_mul_le hd hdm).trans_le
      (theoremLowerBound_le_pCrit hd))

/-- Section 1 consequence: $p_c(4) < p_c(2)$. -/
theorem pCrit_four_lt_pCrit_two : pCrit 4 < pCrit 2 :=
  pCrit_lt_pCrit_of_seven_mul_le (by omega) (by omega)

/-- Section 1 consequence: $p_c(7) < p_c(4)$. -/
theorem pCrit_seven_lt_pCrit_four : pCrit 7 < pCrit 4 :=
  pCrit_lt_pCrit_of_seven_mul_le (by omega) (by omega)

/-- Section 1 consequence: $p_c(13) < p_c(7)$. -/
theorem pCrit_thirteen_lt_pCrit_seven : pCrit 13 < pCrit 7 :=
  pCrit_lt_pCrit_of_seven_mul_le (by omega) (by omega)

end CrossDimensionMonotonicity

end Papers.arxiv_2206_13695
