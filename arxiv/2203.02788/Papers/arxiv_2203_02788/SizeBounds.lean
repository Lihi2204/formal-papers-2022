module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Dionysis Theodosis,
   Markos Papageorgiou, "Constructing Artificial Traffic Fluids by Designing Cruise
   Controllers", arXiv:2203.02788 (v1), https://arxiv.org/abs/2203.02788. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2203_02788.Model

import PaperLib.Analysis.ODE.BarbalatSplit
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# CLF Size Bounds, Second-Derivative Barbalat, and Witness (`arXiv:2203.02788`)

Formalizes canonical size-function bounds for the Newtonian and Pseudo-Relativistic Control
Lyapunov Functions (`angleSizeBound`, `latSizeBound`, `distSizeBound`, `relSpeedLower`,
`relSpeedUpper`, Lemma 1, and Lemma 2), the second-derivative Barbalat lemma (Lemma 3), and a
concrete two-vehicle admissible road/potential witness with the speed-well counterexample under
standard Lean axioms.

## Main declarations

In `namespace Papers.arxiv_2203_02788`:
* `angleSizeBound`, `latSizeBound`, `distSizeBound`, `relSpeedLower`, `relSpeedUpper`: canonical
  monotone/antitone size functions with range, symmetry, and sublevel bound theorems
  `newtonianCLF_size_bounds_of_le`, `newtonianCLF_size_bounds`,
  `relativisticCLF_size_bounds_of_le`, and `relativisticCLF_size_bounds`.
* `lemma_1_newtonian_partial_size`, `half_speedWell_le_relativisticCLF`,
  `lemma_2_relativistic_size`: partial and full CLF size-function estimates.
* `lemma_3_barbalat_second_deriv`, `lemma_3_barbalat_second_deriv_of_hasDerivWithinAt`,
  `lemma_3_barbalat_second_deriv_hasDerivAt`: second-derivative Barbalat lemma.
* `exampleRoadGeometry`, `exampleCruisePotentials`, `isInviscid_exampleCruisePotentials`,
  `erratum_5_6_counterexample`: two-vehicle admissible inviscid instance and counterexample.

## Source correspondence

From `2-D_ACC_SCL.tex` (`arXiv:2203.02788v1`, 2022):
* Lemma 1 (`\eqref{GrindEQ__3_10_}`, `\eqref{GrindEQ__5_1_}`–`\eqref{GrindEQ__5_5_}`):
  `angleSizeBound`, `latSizeBound`, `distSizeBound`, `newtonianCLF_size_bounds`,
  `lemma_1_newtonian_partial_size`.
* Lemma 2 (`\eqref{GrindEQ__3_19_}`, `\eqref{GrindEQ__5_6_}`–`\eqref{GrindEQ__5_7_}`):
  `relSpeedLower`, `relSpeedUpper`, `half_speedWell_le_relativisticCLF`,
  `relativisticCLF_size_bounds`, `lemma_2_relativistic_size`.
* Lemma 3 (Section 5, line 437): `lemma_3_barbalat_second_deriv`,
  `lemma_3_barbalat_second_deriv_of_hasDerivWithinAt`, `lemma_3_barbalat_second_deriv_hasDerivAt`.

## Formalization Notes

* In `\eqref{GrindEQ__5_6_}` of `arXiv:2203.02788v1`, the proof of Lemma 2 omits $\frac{1}{2}$
  from `\eqref{GrindEQ__3_18_}` in $f(v) := \frac{(v - v^*)^2}{(v_{\max} - v)v}$ and states
  $f(v_i) \le H_R(w)$. For $\theta_i = 0$, $y_i = 0$, $d_{i,j} \ge \lambda$, $v_i \ne v^*$,
  $H_R(w) = \frac{1}{2} f(v_i) < f(v_i)$ (`erratum_5_6_counterexample`). Scaling by $\frac{1}{2}$
  yields `half_speedWell_le_relativisticCLF`.
-/

public section
noncomputable section
namespace Papers.arxiv_2203_02788
open Filter Set Topology
open scoped BigOperators

/-! ### 1. Canonical CLF Size Functions and Estimates -/

section SizeFunctions

/-- Canonical non-decreasing heading-angle size bound `ω(s) ∈ [0, φ)` for barrier weight `A`. -/
def angleSizeBound {n : ℕ} (G : RoadGeometry n) (A s : ℝ) : ℝ :=
  Real.arccos (Real.cos G.phi + (A * (1 - Real.cos G.phi)) / (A + max s 0 * (1 - Real.cos G.phi)))
/-- Canonical non-decreasing lateral-position size bound `η_i(s) ∈ [0, a)` for vehicle `i`. -/
def latSizeBound {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) (i : Fin n) (s : ℝ) : ℝ :=
  sSup {r ∈ Ico 0 G.roadHalfWidth | P.U i r ≤ max s 0 ∨ P.U i (-r) ≤ max s 0}
/-- Canonical non-increasing pairwise separation lower bound `ρ_{i,j}(s) ∈ (L_{i,j}, λ]`. -/
def distSizeBound {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n)
    (i j : Fin n) (s : ℝ) : ℝ :=
  sInf {d ∈ Ioc (G.L i j) P.lam | P.V i j d ≤ max s 0}

lemma angleSizeBound_def {n : ℕ} (G : RoadGeometry n) (A s : ℝ) : angleSizeBound G A s =
    Real.arccos
      (Real.cos G.phi + (A * (1 - Real.cos G.phi)) / (A + max s 0 * (1 - Real.cos G.phi))) := by
  rfl
lemma latSizeBound_def {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n)
    (i : Fin n) (s : ℝ) : latSizeBound G P i s =
      sSup {r ∈ Ico 0 G.roadHalfWidth | P.U i r ≤ max s 0 ∨ P.U i (-r) ≤ max s 0} := by rfl
lemma distSizeBound_def {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n)
    (i j : Fin n) (s : ℝ) :
    distSizeBound G P i j s = sInf {d ∈ Ioc (G.L i j) P.lam | P.V i j d ≤ max s 0} := by rfl

/-- Monotonicity of `angleSizeBound G A`. -/
theorem monotone_angleSizeBound {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {A : ℝ} (hA : 0 < A) : Monotone (angleSizeBound G A) := fun _ _ hs ↦
  Real.antitone_arccos (add_le_add_right (div_le_div_of_nonneg_left
    (mul_nonneg hA.le hG.one_sub_cos_phi_pos.le)
    (add_pos_of_pos_of_nonneg hA (mul_nonneg (le_max_right _ _) hG.one_sub_cos_phi_pos.le))
    (by gcongr; exact hG.one_sub_cos_phi_pos.le)) _)

/-- `angleSizeBound G A s` takes values in `[0, G.phi)`. -/
theorem angleSizeBound_mem_Ico {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {A : ℝ} (hA : 0 < A) (s : ℝ) : angleSizeBound G A s ∈ Ico 0 G.phi := by
  have h1c := hG.one_sub_cos_phi_pos
  have hden : 0 < A + max s 0 * (1 - Real.cos G.phi) :=
    add_pos_of_pos_of_nonneg hA (mul_nonneg (le_max_right _ _) h1c.le)
  have hfrac_le : (A * (1 - Real.cos G.phi)) / (A + max s 0 * (1 - Real.cos G.phi)) ≤
      1 - Real.cos G.phi := by
    rw [div_le_iff₀ hden]
    linarith [mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg (le_max_right s 0) h1c.le) : A ≤ A + max s 0 * (1 - Real.cos G.phi)) h1c.le]
  refine ⟨Real.arccos_nonneg _, ?_⟩
  have hlt := Real.arccos_lt_arccos (Real.neg_one_le_cos G.phi)
    (lt_add_of_pos_right _ (div_pos (mul_pos hA h1c) hden)) (by linarith)
  rwa [Real.arccos_cos hG.phi_pos.le (by linarith [hG.phi_lt_pi_div_two, Real.pi_pos])] at hlt

private lemma etaSet_nonempty_bddAbove {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {P : CruisePotentials n} (hP : IsAdmissiblePotentials G P) (i : Fin n) (s : ℝ) :
    {r ∈ Ico 0 G.roadHalfWidth | P.U i r ≤ max s 0 ∨ P.U i (-r) ≤ max s 0}.Nonempty ∧
    ∃ R < G.roadHalfWidth, ∀ r ∈
      {r ∈ Ico 0 G.roadHalfWidth | P.U i r ≤ max s 0 ∨ P.U i (-r) ≤ max s 0}, r ≤ R := by
  refine ⟨⟨0, ⟨le_rfl, hG.roadHalfWidth_pos⟩,
    Or.inl (by rw [hP.U_zero i]; exact le_max_right _ _)⟩, ?_⟩
  obtain ⟨l, hl, hlt⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((Filter.tendsto_atTop.mp (hP.U_tendsto_top i)) (max s 0 + 1))
  obtain ⟨u, hu, hgt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((Filter.tendsto_atTop.mp (hP.U_tendsto_bot i)) (max s 0 + 1))
  have hl' : l < G.roadHalfWidth := hl; have hu' : -G.roadHalfWidth < u := hu
  let yP := max 0 ((l + G.roadHalfWidth) / 2); let yM := min 0 ((-G.roadHalfWidth + u) / 2)
  have hyP_lt : yP < G.roadHalfWidth := max_lt hG.roadHalfWidth_pos (by linarith)
  have hyM_gt : -G.roadHalfWidth < yM := lt_min (neg_lt_zero.mpr hG.roadHalfWidth_pos) (by linarith)
  refine ⟨max yP (-yM), max_lt hyP_lt (by linarith), fun r hr ↦ ?_⟩
  by_contra hnot
  have h1 : max yP (-yM) < r := lt_of_not_ge hnot
  have hUr : max s 0 + 1 ≤ P.U i r :=
    hlt ⟨by linarith [le_max_left yP (-yM), le_max_right 0 ((l + G.roadHalfWidth) / 2)], hr.1.2⟩
  have hUmr : max s 0 + 1 ≤ P.U i (-r) := hgt ⟨by linarith [hr.1.2],
    by linarith [le_max_right yP (-yM), min_le_right 0 ((-G.roadHalfWidth + u) / 2)]⟩
  rcases hr.2 with h | h <;> linarith

/-- Monotonicity of `latSizeBound G P i`. -/
theorem monotone_latSizeBound {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {P : CruisePotentials n} (hP : IsAdmissiblePotentials G P) (i : Fin n) :
    Monotone (latSizeBound G P i) := by
  intro s₁ s₂ hs
  obtain ⟨_, R, _, hR⟩ := etaSet_nonempty_bddAbove hG hP i s₂
  refine csSup_le_csSup ⟨R, hR⟩ (etaSet_nonempty_bddAbove hG hP i s₁).1 fun r hr ↦ ⟨hr.1, ?_⟩
  rcases hr.2 with h | h <;> [exact Or.inl (h.trans (max_le_max_right 0 hs));
    exact Or.inr (h.trans (max_le_max_right 0 hs))]

/-- `latSizeBound G P i s` takes values in `[0, G.roadHalfWidth)`. -/
theorem latSizeBound_mem_Ico {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {P : CruisePotentials n} (hP : IsAdmissiblePotentials G P) (i : Fin n) (s : ℝ) :
    latSizeBound G P i s ∈ Ico 0 G.roadHalfWidth := by
  obtain ⟨hne, R, hR_lt, hR⟩ := etaSet_nonempty_bddAbove hG hP i s
  exact ⟨le_csSup ⟨R, hR⟩ ⟨⟨le_rfl, hG.roadHalfWidth_pos⟩,
    Or.inl (by rw [hP.U_zero i]; exact le_max_right _ _)⟩, (csSup_le hne hR).trans_lt hR_lt⟩

private lemma rhoSet_nonempty_bddBelow {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j) (s : ℝ) :
    {d ∈ Ioc (G.L i j) P.lam | P.V i j d ≤ max s 0}.Nonempty ∧
    ∃ r > G.L i j, ∀ d ∈ {d ∈ Ioc (G.L i j) P.lam | P.V i j d ≤ max s 0}, r ≤ d := by
  refine ⟨⟨P.lam, ⟨hP.L_lt_lam hij, le_rfl⟩,
    by rw [hP.V_eq_zero_of_lam_le hij le_rfl]; exact le_max_right _ _⟩, ?_⟩
  obtain ⟨u, hu, hgt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((Filter.tendsto_atTop.mp (hP.V_tendsto_top hij)) (max s 0 + 1))
  have hu' : G.L i j < u := hu
  refine ⟨min P.lam ((G.L i j + u) / 2), lt_min (hP.L_lt_lam hij) (by linarith), fun d hd ↦ ?_⟩
  by_contra hnot
  have hVd : max s 0 + 1 ≤ P.V i j d :=
    hgt ⟨hd.1.1, (lt_of_not_ge hnot).trans_le ((min_le_right _ _).trans_lt (by linarith)).le⟩
  linarith [hd.2]

/-- Antitonicity of `distSizeBound G P i j` for `i ≠ j`. -/
theorem antitone_distSizeBound {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j) :
    Antitone (distSizeBound G P i j) := by
  intro s₁ s₂ hs
  obtain ⟨_, r, _, hr⟩ := rhoSet_nonempty_bddBelow hP hij s₂
  exact csInf_le_csInf ⟨r, hr⟩ (rhoSet_nonempty_bddBelow hP hij s₁).1
    fun d hd ↦ ⟨hd.1, hd.2.trans (max_le_max_right 0 hs)⟩

/-- `distSizeBound G P i j s` takes values in `(G.L i j, P.lam]` for `i ≠ j`. -/
theorem distSizeBound_mem_Ioc {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j) (s : ℝ) :
    distSizeBound G P i j s ∈ Ioc (G.L i j) P.lam := by
  obtain ⟨hne, r, hr_gt, hr⟩ := rhoSet_nonempty_bddBelow hP hij s
  exact ⟨hr_gt.trans_le (le_csInf hne hr), csInf_le ⟨r, hr⟩ ⟨⟨hP.L_lt_lam hij, le_rfl⟩,
    by rw [hP.V_eq_zero_of_lam_le hij le_rfl]; exact le_max_right _ _⟩⟩

/-- Symmetry of `distSizeBound G P i j s` in `(i, j)`. -/
theorem distSizeBound_symm {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {P : CruisePotentials n} (hP : IsAdmissiblePotentials G P) (i j : Fin n) (s : ℝ) :
    distSizeBound G P i j s = distSizeBound G P j i s := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · have hset : {d ∈ Ioc (G.L i j) P.lam | P.V i j d ≤ max s 0} =
        {d ∈ Ioc (G.L j i) P.lam | P.V j i d ≤ max s 0} := by
      ext d; simp only [mem_ofPred, mem_Ioc]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩
      · exact ⟨⟨hG.L_symm hij ▸ h1, h2⟩, by rwa [← hP.V_symm hij h1]⟩
      · have h1' : G.L i j < d := (hG.L_symm hij).symm ▸ h1
        exact ⟨⟨h1', h2⟩, by rwa [hP.V_symm hij h1']⟩
    simp only [distSizeBound_def, hset]

private lemma partialSize_bounds_of_potentialBarrierSum_le {n : ℕ} {G : RoadGeometry n}
    {P : CruisePotentials n} {A s : ℝ} (hG : IsAdmissibleRoad G)
    (hP : IsAdmissiblePotentials G P) (hA : 0 < A) {w : TrafficState n}
    (hw : w ∈ roadDomain G) (hs : potentialBarrierSum G P A w ≤ s) :
    (∀ i, |heading w i| ≤ angleSizeBound G A s) ∧
    (∀ i, |posY w i| ≤ latSizeBound G P i s) ∧
    (∀ i j, i ≠ j → distSizeBound G P i j s ≤ ellipticalDist G w i j) := by
  have hw' := (mem_roadDomain_iff G w).mp hw
  have hbox := (mem_stateBox_iff G w).mp hw'.1
  have hs_nn : 0 ≤ s := (potentialBarrierSum_nonneg hG hP hA hw).trans hs
  have hU_nn : 0 ≤ ∑ i, P.U i (posY w i) :=
    Finset.sum_nonneg fun i _ ↦ hP.U_nonneg i ⟨(hbox i).1, (hbox i).2.1⟩
  have hV_nn :
      0 ≤ (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, P.V i j (ellipticalDist G w i j) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j hj ↦
      hP.V_nonneg (Finset.ne_of_mem_erase hj).symm (hw'.2 _ j (Finset.ne_of_mem_erase hj).symm))
  have hAng_nn : 0 ≤ A * ∑ i, (1 / (Real.cos (heading w i) - Real.cos G.phi) -
      1 / (1 - Real.cos G.phi)) :=
    mul_nonneg hA.le (Finset.sum_nonneg fun i _ ↦ angleBarrierTerm_nonneg hG hw i)
  rw [potentialBarrierSum_def] at hs
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hterm_le :
        A * (1 / (Real.cos (heading w i) - Real.cos G.phi) - 1 / (1 - Real.cos G.phi)) ≤ s := by
      have h1 := mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun k ↦ 1 / (Real.cos (heading w k) - Real.cos G.phi) - 1 / (1 - Real.cos G.phi))
        (fun k _ ↦ angleBarrierTerm_nonneg hG hw k) (Finset.mem_univ i)) hA.le
      linarith
    have h1c := hG.one_sub_cos_phi_pos
    have hθ : |heading w i| < G.phi := abs_lt.mpr ⟨(hbox i).2.2.1, (hbox i).2.2.2.1⟩
    have hcos_pos : 0 < Real.cos (heading w i) - Real.cos G.phi :=
      sub_pos.mpr (hG.cos_phi_lt_cos_of_abs_lt hθ)
    have hden_pos : 0 < A + max s 0 * (1 - Real.cos G.phi) :=
      add_pos_of_pos_of_nonneg hA (mul_nonneg (le_max_right _ _) h1c.le)
    have hinv_le : 1 / (Real.cos (heading w i) - Real.cos G.phi) ≤
        (A + max s 0 * (1 - Real.cos G.phi)) / (A * (1 - Real.cos G.phi)) := by
      have hs' : 1 / (Real.cos (heading w i) - Real.cos G.phi) - 1 / (1 - Real.cos G.phi) ≤
          max s 0 / A := by rw [le_div_iff₀ hA, mul_comm, max_eq_left hs_nn]; exact hterm_le
      have hcalc : (A + max s 0 * (1 - Real.cos G.phi)) / (A * (1 - Real.cos G.phi)) =
          1 / (1 - Real.cos G.phi) + max s 0 / A := by field_simp [hA.ne', h1c.ne']
      linarith
    have hdiff_ge : (A * (1 - Real.cos G.phi)) / (A + max s 0 * (1 - Real.cos G.phi)) ≤
        Real.cos (heading w i) - Real.cos G.phi := by
      have h1 := one_div_le_one_div_of_le (one_div_pos.mpr hcos_pos) hinv_le
      have hrecip : 1 / ((A + max s 0 * (1 - Real.cos G.phi)) / (A * (1 - Real.cos G.phi))) =
          (A * (1 - Real.cos G.phi)) / (A + max s 0 * (1 - Real.cos G.phi)) := by
        field_simp [hA.ne', h1c.ne', hden_pos.ne']
      simpa [one_div_one_div, hrecip] using h1
    have harccos := Real.arccos_le_arccos (show Real.cos G.phi +
        (A * (1 - Real.cos G.phi)) / (A + max s 0 * (1 - Real.cos G.phi)) ≤
        Real.cos (heading w i) by linarith)
    rw [← Real.cos_abs (heading w i), Real.arccos_cos (abs_nonneg _)
      (hθ.trans (by linarith [hG.phi_lt_pi_div_two, Real.pi_pos])).le] at harccos
    exact harccos
  · have hUi_le : P.U i (posY w i) ≤ max s 0 := by
      have hterm := Finset.single_le_sum (f := fun k ↦ P.U k (posY w k))
        (fun k _ ↦ hP.U_nonneg k ⟨(hbox k).1, (hbox k).2.1⟩) (Finset.mem_univ i)
      rw [max_eq_left hs_nn]; linarith
    have hy_cond : P.U i |posY w i| ≤ max s 0 ∨ P.U i (-|posY w i|) ≤ max s 0 := by
      rcases le_total 0 (posY w i) with hy | hy
      · exact Or.inl (by simpa [abs_of_nonneg hy] using hUi_le)
      · exact Or.inr (by simpa [abs_of_nonpos hy] using hUi_le)
    obtain ⟨_, R, _, hR⟩ := etaSet_nonempty_bddAbove hG hP i s
    exact le_csSup ⟨R, hR⟩ ⟨⟨abs_nonneg _, abs_lt.mpr ⟨(hbox i).1, (hbox i).2.1⟩⟩, hy_cond⟩
  · by_cases hd : P.lam < ellipticalDist G w i j
    · exact (distSizeBound_mem_Ioc hP hij s).2.trans hd.le
    · let S : Fin n → ℝ := fun a ↦ ∑ b ∈ Finset.univ.erase a, P.V a b (ellipticalDist G w a b)
      have hpair_le : S i + S j ≤ ∑ a, S a := by
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := S) (Finset.subset_univ {i, j})
          fun a _ _ ↦ Finset.sum_nonneg fun b hb ↦ hP.V_nonneg
            (Finset.ne_of_mem_erase hb).symm (hw'.2 a b (Finset.ne_of_mem_erase hb).symm)
        rwa [Finset.sum_pair hij] at hsum
      have hterm_ij : P.V i j (ellipticalDist G w i j) ≤ S i :=
        Finset.single_le_sum (f := fun b ↦ P.V i b (ellipticalDist G w i b))
          (fun b hb ↦ hP.V_nonneg (Finset.ne_of_mem_erase hb).symm
            (hw'.2 i b (Finset.ne_of_mem_erase hb).symm))
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
      have hterm_ji : P.V j i (ellipticalDist G w j i) ≤ S j :=
        Finset.single_le_sum (f := fun b ↦ P.V j b (ellipticalDist G w j b))
          (fun b hb ↦ hP.V_nonneg (Finset.ne_of_mem_erase hb).symm
            (hw'.2 j b (Finset.ne_of_mem_erase hb).symm))
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      have hV_eq : P.V j i (ellipticalDist G w j i) = P.V i j (ellipticalDist G w i j) := by
        rw [ellipticalDist_symm hG w j i, ← hP.V_symm hij (hw'.2 i j hij)]
      have hV_le : P.V i j (ellipticalDist G w i j) ≤ max s 0 := by
        rw [max_eq_left hs_nn]; linarith
      obtain ⟨_, r, _, hr⟩ := rhoSet_nonempty_bddBelow hP hij s
      exact csInf_le ⟨r, hr⟩ ⟨⟨hw'.2 i j hij, not_lt.mp hd⟩, hV_le⟩

/-- Canonical partial size bounds on heading angles, lateral positions, and pairwise distances
at any sublevel `newtonianCLF G P A b w ≤ s`. -/
theorem newtonianCLF_size_bounds_of_le {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    {A b s : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) {w : TrafficState n} (hw : w ∈ roadDomain G)
    (hs : newtonianCLF G P A b w ≤ s) :
    (∀ i, |heading w i| ≤ angleSizeBound G A s) ∧
    (∀ i, |posY w i| ≤ latSizeBound G P i s) ∧
    (∀ i j, i ≠ j → distSizeBound G P i j s ≤ ellipticalDist G w i j) :=
  partialSize_bounds_of_potentialBarrierSum_le hG hP hA hw
    ((potentialBarrierSum_le_newtonianCLF hG hb).trans hs)

/-- Canonical partial size bounds evaluated at `newtonianCLF G P A b w` on `roadDomain G`. -/
theorem newtonianCLF_size_bounds {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) {w : TrafficState n} (hw : w ∈ roadDomain G) :
    (∀ i, |heading w i| ≤ angleSizeBound G A (newtonianCLF G P A b w)) ∧
    (∀ i, |posY w i| ≤ latSizeBound G P i (newtonianCLF G P A b w)) ∧
    (∀ i j, i ≠ j → distSizeBound G P i j (newtonianCLF G P A b w) ≤ ellipticalDist G w i j) :=
  newtonianCLF_size_bounds_of_le hG hP hA hb hw le_rfl

/-- Existence of monotone/antitone partial size bounds for `newtonianCLF` on `roadDomain G`. -/
theorem lemma_1_newtonian_partial_size {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) :
    ∃ (ω : ℝ → ℝ) (η : Fin n → ℝ → ℝ) (ρ : Fin n → Fin n → ℝ → ℝ),
      Monotone ω ∧ (∀ s ≥ 0, ω s ∈ Ico 0 G.phi) ∧
      (∀ i, Monotone (η i)) ∧ (∀ i, ∀ s ≥ 0, η i s ∈ Ico 0 G.roadHalfWidth) ∧
      (∀ i j, i ≠ j → Antitone (ρ i j)) ∧
      (∀ i j, i ≠ j → ∀ s ≥ 0, ρ i j s ∈ Ioc (G.L i j) P.lam) ∧
      (∀ i j, i ≠ j → ∀ s, ρ i j s = ρ j i s) ∧
      ∀ w ∈ roadDomain G,
        (∀ i, |heading w i| ≤ ω (newtonianCLF G P A b w)) ∧
        (∀ i, |posY w i| ≤ η i (newtonianCLF G P A b w)) ∧
        (∀ i j, i ≠ j → ρ i j (newtonianCLF G P A b w) ≤ ellipticalDist G w i j) :=
  ⟨angleSizeBound G A, latSizeBound G P, distSizeBound G P,
    monotone_angleSizeBound hG hA, fun s _ ↦ angleSizeBound_mem_Ico hG hA s,
    fun i ↦ monotone_latSizeBound hG hP i, fun i s _ ↦ latSizeBound_mem_Ico hG hP i s,
    fun _ _ hij ↦ antitone_distSizeBound hP hij,
    fun _ _ hij s _ ↦ distSizeBound_mem_Ioc hP hij s,
    fun i j _ s ↦ distSizeBound_symm hG hP i j s,
    fun _ hw ↦ newtonianCLF_size_bounds hG hP hA hb hw⟩

/-- Repaired kinetic speed-well lower bound for `relativisticCLF` on `roadDomain G`:
`(v_i - v*)^2 / (2 * (v_max - v_i) * v_i) ≤ H_R(w)`. -/
theorem half_speedWell_le_relativisticCLF {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) {w : TrafficState n} (hw : w ∈ roadDomain G)
    (i : Fin n) :
    (speed w i - G.vStar) ^ 2 / (2 * (G.vMax - speed w i) * speed w i) ≤
      relativisticCLF G P A b w := by
  have hb_pos : 0 < b := hG.one_sub_vStar_div_vMax_pos.trans hb
  have hbox := (mem_stateBox_iff G w).mp ((mem_roadDomain_iff G w).mp hw).1
  have hvi_pos : 0 < speed w i := (hbox i).2.2.2.2.1
  have hvi_lt : speed w i < G.vMax := (hbox i).2.2.2.2.2
  have hden_pos : 0 < (G.vMax - speed w i) * speed w i := mul_pos (sub_pos.mpr hvi_lt) hvi_pos
  have hnum_le : (speed w i - G.vStar) ^ 2 ≤
      (speed w i * Real.cos (heading w i) - G.vStar) ^ 2 +
        b * speed w i ^ 2 * Real.sin (heading w i) ^ 2 := by
    have hdiff_id : (speed w i * Real.cos (heading w i) - G.vStar) ^ 2 +
        b * speed w i ^ 2 * Real.sin (heading w i) ^ 2 - (speed w i - G.vStar) ^ 2 =
        speed w i * (1 - Real.cos (heading w i)) *
          (2 * G.vStar + (b - 1) * (speed w i * (1 + Real.cos (heading w i)))) := by
      rw [Real.sin_sq]; ring
    have h1cos : 0 ≤ 1 - Real.cos (heading w i) := sub_nonneg.mpr (Real.cos_le_one _)
    have h1pcos_nn : 0 ≤ 1 + Real.cos (heading w i) := by
      linarith [Real.neg_one_le_cos (heading w i)]
    have h1pcos_le : 1 + Real.cos (heading w i) ≤ 2 := by linarith [Real.cos_le_one (heading w i)]
    have hlin : 0 ≤ 2 * G.vStar + (b - 1) * (speed w i * (1 + Real.cos (heading w i))) := by
      rcases le_or_gt 1 b with hb1 | hb1
      · linarith [hG.vStar_pos, mul_nonneg (sub_nonneg.mpr hb1) (mul_nonneg hvi_pos.le h1pcos_nn)]
      · have hbm1 : -(G.vStar / G.vMax) < b - 1 := by linarith
        have hprod_le : speed w i * (1 + Real.cos (heading w i)) ≤ 2 * G.vMax := by
          nlinarith [hvi_pos, hvi_lt, h1pcos_nn, h1pcos_le]
        have hstep1 := mul_le_mul_of_nonpos_left hprod_le (sub_neg.mpr hb1).le
        have hstep2 := mul_le_mul_of_nonneg_right hbm1.le (mul_pos two_pos hG.vMax_pos).le
        have hcancel : -(G.vStar / G.vMax) * (2 * G.vMax) = -(2 * G.vStar) := by
          field_simp [hG.vMax_pos.ne']
        linarith
    linarith [mul_nonneg (mul_nonneg hvi_pos.le h1cos) hlin]
  have hterm_le : (speed w i - G.vStar) ^ 2 / (2 * (G.vMax - speed w i) * speed w i) ≤
      (1 / 2 : ℝ) * (((speed w i * Real.cos (heading w i) - G.vStar) ^ 2 +
        b * speed w i ^ 2 * Real.sin (heading w i) ^ 2) / ((G.vMax - speed w i) * speed w i)) := by
    have heq : (speed w i - G.vStar) ^ 2 / (2 * (G.vMax - speed w i) * speed w i) =
        (1 / 2 : ℝ) * ((speed w i - G.vStar) ^ 2 / ((G.vMax - speed w i) * speed w i)) := by
      field_simp [(sub_pos.mpr hvi_lt).ne', hvi_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le hden_pos.le) (by norm_num)
  have hsum_le : (1 / 2 : ℝ) * (((speed w i * Real.cos (heading w i) - G.vStar) ^ 2 +
      b * speed w i ^ 2 * Real.sin (heading w i) ^ 2) / ((G.vMax - speed w i) * speed w i)) ≤
      (1 / 2 : ℝ) * ∑ k, ((speed w k * Real.cos (heading w k) - G.vStar) ^ 2 +
        b * speed w k ^ 2 * Real.sin (heading w k) ^ 2) / ((G.vMax - speed w k) * speed w k) :=
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ ↦ relKinTerm_nonneg hb_pos hw k)
      (Finset.mem_univ i)) (by norm_num)
  rw [relativisticCLF_eq_add_potential]; linarith [potentialBarrierSum_nonneg hG hP hA hw]

/-- Canonical non-increasing lower speed bound `ℓ₁(s) ∈ (0, v*]` for `relativisticCLF`. -/
def relSpeedLower {n : ℕ} (G : RoadGeometry n) (s : ℝ) : ℝ :=
  (G.vStar + max s 0 * G.vMax -
    Real.sqrt ((max s 0) ^ 2 * G.vMax ^ 2 + 2 * max s 0 * G.vStar * (G.vMax - G.vStar))) /
    (1 + 2 * max s 0)

/-- Canonical non-decreasing upper speed bound `ℓ₂(s) ∈ [v*, v_max)` for `relativisticCLF`. -/
def relSpeedUpper {n : ℕ} (G : RoadGeometry n) (s : ℝ) : ℝ :=
  (G.vStar + max s 0 * G.vMax +
    Real.sqrt ((max s 0) ^ 2 * G.vMax ^ 2 + 2 * max s 0 * G.vStar * (G.vMax - G.vStar))) /
    (1 + 2 * max s 0)

lemma relSpeedLower_def {n : ℕ} (G : RoadGeometry n) (s : ℝ) : relSpeedLower G s =
    (G.vStar + max s 0 * G.vMax -
      Real.sqrt ((max s 0) ^ 2 * G.vMax ^ 2 + 2 * max s 0 * G.vStar * (G.vMax - G.vStar))) /
      (1 + 2 * max s 0) := by rfl
lemma relSpeedUpper_def {n : ℕ} (G : RoadGeometry n) (s : ℝ) : relSpeedUpper G s =
    (G.vStar + max s 0 * G.vMax +
      Real.sqrt ((max s 0) ^ 2 * G.vMax ^ 2 + 2 * max s 0 * G.vStar * (G.vMax - G.vStar))) /
      (1 + 2 * max s 0) := by rfl

private lemma speedWellQuad_factor {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    (s v : ℝ) : (1 + 2 * max s 0) * (v - relSpeedLower G s) * (v - relSpeedUpper G s) =
      (v - G.vStar) ^ 2 - 2 * max s 0 * (G.vMax - v) * v := by
  have hden : 1 + 2 * max s 0 ≠ 0 := by linarith [le_max_right s 0]
  have hrad : 0 ≤ (max s 0) ^ 2 * G.vMax ^ 2 + 2 * max s 0 * G.vStar * (G.vMax - G.vStar) :=
    add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (by positivity) hG.vStar_pos.le) (sub_pos.mpr hG.vStar_lt_vMax).le)
  rw [relSpeedLower_def, relSpeedUpper_def]
  set R := Real.sqrt ((max s 0) ^ 2 * G.vMax ^ 2 + 2 * max s 0 * G.vStar * (G.vMax - G.vStar))
  have hsq : R ^ 2 = (max s 0) ^ 2 * G.vMax ^ 2 + 2 * max s 0 * G.vStar * (G.vMax - G.vStar) :=
    Real.sq_sqrt hrad
  field_simp [hden]; nlinarith [hsq]

private lemma speedBounds_range {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G) (s : ℝ) :
    0 < relSpeedLower G s ∧ relSpeedLower G s ≤ G.vStar ∧
      G.vStar ≤ relSpeedUpper G s ∧ relSpeedUpper G s < G.vMax := by
  have hs : 0 ≤ max s 0 := le_max_right s 0
  have hden : 0 < 1 + 2 * max s 0 := by linarith
  have hdisc := Real.sqrt_nonneg
    ((max s 0) ^ 2 * G.vMax ^ 2 + 2 * max s 0 * G.vStar * (G.vMax - G.vStar))
  have hle : relSpeedLower G s ≤ relSpeedUpper G s := by
    rw [relSpeedLower_def, relSpeedUpper_def]
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  have h0_pos : 0 < relSpeedLower G s * relSpeedUpper G s := by
    have h0 := speedWellQuad_factor hG s 0
    have hmul : (1 + 2 * max s 0) * (relSpeedLower G s * relSpeedUpper G s) = G.vStar ^ 2 := by
      linarith [show (1 + 2 * max s 0) * (relSpeedLower G s * relSpeedUpper G s) =
        (1 + 2 * max s 0) * (0 - relSpeedLower G s) * (0 - relSpeedUpper G s) by ring]
    exact pos_of_mul_pos_right (by rw [hmul]; exact sq_pos_of_pos hG.vStar_pos) hden.le
  have hsum_pos : 0 < relSpeedLower G s + relSpeedUpper G s := by
    rw [show relSpeedLower G s + relSpeedUpper G s =
      2 * (G.vStar + max s 0 * G.vMax) / (1 + 2 * max s 0) by
        rw [relSpeedLower_def, relSpeedUpper_def]; ring]
    exact div_pos (by linarith [hG.vStar_pos, mul_nonneg hs hG.vMax_pos.le]) hden
  have hlow_pos : 0 < relSpeedLower G s := by nlinarith
  have hvstar_le : (G.vStar - relSpeedLower G s) * (G.vStar - relSpeedUpper G s) ≤ 0 := by
    have hv := speedWellQuad_factor hG s G.vStar
    have hnn : 0 ≤ 2 * max s 0 * (G.vMax - G.vStar) * G.vStar :=
      mul_nonneg (mul_nonneg (by positivity) (sub_pos.mpr hG.vStar_lt_vMax).le) hG.vStar_pos.le
    exact nonpos_of_mul_nonpos_right (by linarith) hden
  have hmid : relSpeedLower G s ≤ G.vStar ∧ G.vStar ≤ relSpeedUpper G s := by
    rcases mul_nonpos_iff.mp hvstar_le with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hm_pos : 0 < (G.vMax - relSpeedLower G s) * (G.vMax - relSpeedUpper G s) := by
    have hm := speedWellQuad_factor hG s G.vMax
    have hmul : (1 + 2 * max s 0) *
        ((G.vMax - relSpeedLower G s) * (G.vMax - relSpeedUpper G s)) =
        (G.vMax - G.vStar) ^ 2 := by
      linarith [show (1 + 2 * max s 0) * ((G.vMax - relSpeedLower G s) *
        (G.vMax - relSpeedUpper G s)) = (1 + 2 * max s 0) * (G.vMax - relSpeedLower G s) *
        (G.vMax - relSpeedUpper G s) by ring]
    exact pos_of_mul_pos_right
      (by rw [hmul]; exact sq_pos_of_pos (sub_pos.mpr hG.vStar_lt_vMax)) hden.le
  exact ⟨hlow_pos, hmid.1, hmid.2,
    sub_pos.mp (pos_of_mul_pos_right hm_pos (sub_pos.mpr (hmid.1.trans_lt hG.vStar_lt_vMax)).le)⟩

/-- `relSpeedLower G s` takes values in `(0, G.vStar]`. -/
theorem relSpeedLower_mem_Ioc {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G) (s : ℝ) :
    relSpeedLower G s ∈ Ioc 0 G.vStar :=
  ⟨(speedBounds_range hG s).1, (speedBounds_range hG s).2.1⟩

/-- `relSpeedUpper G s` takes values in `[G.vStar, G.vMax)`. -/
theorem relSpeedUpper_mem_Ico {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G) (s : ℝ) :
    relSpeedUpper G s ∈ Ico G.vStar G.vMax :=
  ⟨(speedBounds_range hG s).2.2.1, (speedBounds_range hG s).2.2.2⟩

private lemma speed_mem_Icc_of_quad_le {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {s v : ℝ} (hbound : (v - G.vStar) ^ 2 ≤ 2 * max s 0 * (G.vMax - v) * v) :
    relSpeedLower G s ≤ v ∧ v ≤ relSpeedUpper G s := by
  have hden : 0 < 1 + 2 * max s 0 := by linarith [le_max_right s 0]
  have hbr := speedBounds_range hG s
  have hfac := speedWellQuad_factor hG s v
  have hnonpos : (v - relSpeedLower G s) * (v - relSpeedUpper G s) ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith) hden
  rcases mul_nonpos_iff.mp hnonpos with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Antitonicity of `relSpeedLower G`. -/
theorem antitone_relSpeedLower {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G) :
    Antitone (relSpeedLower G) := fun s₁ s₂ hs ↦ by
  let v := relSpeedLower G s₁; have hbr := speedBounds_range hG s₁
  have hv_eq : (v - G.vStar) ^ 2 - 2 * max s₁ 0 * (G.vMax - v) * v = 0 := by
    rw [← speedWellQuad_factor hG s₁ v]; simp [v]
  have hden := mul_nonneg (sub_pos.mpr (hbr.2.1.trans_lt hG.vStar_lt_vMax)).le hbr.1.le
  exact (speed_mem_Icc_of_quad_le hG (by nlinarith [max_le_max_right 0 hs])).1

/-- Monotonicity of `relSpeedUpper G`. -/
theorem monotone_relSpeedUpper {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G) :
    Monotone (relSpeedUpper G) := fun s₁ s₂ hs ↦ by
  let v := relSpeedUpper G s₁; have hbr := speedBounds_range hG s₁
  have hv_eq : (v - G.vStar) ^ 2 - 2 * max s₁ 0 * (G.vMax - v) * v = 0 := by
    rw [← speedWellQuad_factor hG s₁ v]; simp [v]
  have hden := mul_nonneg (sub_pos.mpr hbr.2.2.2).le (hG.vStar_pos.trans_le hbr.2.2.1).le
  exact (speed_mem_Icc_of_quad_le hG (by nlinarith [max_le_max_right 0 hs])).2

/-- Canonical full size bounds on speeds, heading angles, lateral positions, and pairwise
distances at any sublevel `relativisticCLF G P A b w ≤ s`. -/
theorem relativisticCLF_size_bounds_of_le {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    {A b s : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) {w : TrafficState n} (hw : w ∈ roadDomain G)
    (hs : relativisticCLF G P A b w ≤ s) :
    (∀ i, relSpeedLower G s ≤ speed w i ∧ speed w i ≤ relSpeedUpper G s) ∧
    (∀ i, |heading w i| ≤ angleSizeBound G A s) ∧
    (∀ i, |posY w i| ≤ latSizeBound G P i s) ∧
    (∀ i j, i ≠ j → distSizeBound G P i j s ≤ ellipticalDist G w i j) := by
  have hbox := (mem_stateBox_iff G w).mp ((mem_roadDomain_iff G w).mp hw).1
  have hs_nn : 0 ≤ s := (relativisticCLF_nonneg hG hP hA hb hw).trans hs
  obtain ⟨hθ, hy, hd⟩ := partialSize_bounds_of_potentialBarrierSum_le hG hP hA hw
    ((potentialBarrierSum_le_relativisticCLF hG hb hw).trans hs)
  refine ⟨fun i ↦ ?_, hθ, hy, hd⟩
  have hden_pos : 0 < 2 * (G.vMax - speed w i) * speed w i :=
    mul_pos (mul_pos two_pos (sub_pos.mpr (hbox i).2.2.2.2.2)) (hbox i).2.2.2.2.1
  have h1 := (div_le_iff₀ hden_pos).mp
    ((half_speedWell_le_relativisticCLF hG hP hA hb hw i).trans hs)
  rw [← max_eq_left hs_nn] at h1; exact speed_mem_Icc_of_quad_le hG (by linarith)

/-- Canonical full size bounds evaluated at `relativisticCLF G P A b w` on `roadDomain G`. -/
theorem relativisticCLF_size_bounds {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) {w : TrafficState n} (hw : w ∈ roadDomain G) :
    (∀ i, relSpeedLower G (relativisticCLF G P A b w) ≤ speed w i ∧
      speed w i ≤ relSpeedUpper G (relativisticCLF G P A b w)) ∧
    (∀ i, |heading w i| ≤ angleSizeBound G A (relativisticCLF G P A b w)) ∧
    (∀ i, |posY w i| ≤ latSizeBound G P i (relativisticCLF G P A b w)) ∧
    (∀ i j, i ≠ j → distSizeBound G P i j (relativisticCLF G P A b w) ≤ ellipticalDist G w i j) :=
  relativisticCLF_size_bounds_of_le hG hP hA hb hw le_rfl

/-- Existence of monotone/antitone full size-function bounds for `relativisticCLF` on
`roadDomain G`. -/
theorem lemma_2_relativistic_size {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b) :
    ∃ (η : Fin n → ℝ → ℝ) (ℓ₁ ℓ₂ ω : ℝ → ℝ) (ρ : Fin n → Fin n → ℝ → ℝ),
      (∀ i, Monotone (η i)) ∧ (∀ i, ∀ s ≥ 0, η i s ∈ Ico 0 G.roadHalfWidth) ∧
      Antitone ℓ₁ ∧ (∀ s ≥ 0, ℓ₁ s ∈ Ioc 0 G.vStar) ∧
      Monotone ℓ₂ ∧ (∀ s ≥ 0, ℓ₂ s ∈ Ico G.vStar G.vMax) ∧
      Monotone ω ∧ (∀ s ≥ 0, ω s ∈ Ico 0 G.phi) ∧
      (∀ i j, i ≠ j → Antitone (ρ i j)) ∧
      (∀ i j, i ≠ j → ∀ s ≥ 0, ρ i j s ∈ Ioc (G.L i j) P.lam) ∧
      (∀ i j, i ≠ j → ∀ s, ρ i j s = ρ j i s) ∧
      ∀ w ∈ roadDomain G,
        (∀ i, ℓ₁ (relativisticCLF G P A b w) ≤ speed w i ∧
          speed w i ≤ ℓ₂ (relativisticCLF G P A b w)) ∧
        (∀ i, |heading w i| ≤ ω (relativisticCLF G P A b w)) ∧
        (∀ i, |posY w i| ≤ η i (relativisticCLF G P A b w)) ∧
        (∀ i j, i ≠ j → ρ i j (relativisticCLF G P A b w) ≤ ellipticalDist G w i j) :=
  ⟨latSizeBound G P, relSpeedLower G, relSpeedUpper G, angleSizeBound G A, distSizeBound G P,
    fun i ↦ monotone_latSizeBound hG hP i, fun i s _ ↦ latSizeBound_mem_Ico hG hP i s,
    antitone_relSpeedLower hG, fun s _ ↦ relSpeedLower_mem_Ioc hG s,
    monotone_relSpeedUpper hG, fun s _ ↦ relSpeedUpper_mem_Ico hG s,
    monotone_angleSizeBound hG hA, fun s _ ↦ angleSizeBound_mem_Ico hG hA s,
    fun _ _ hij ↦ antitone_distSizeBound hP hij,
    fun _ _ hij s _ ↦ distSizeBound_mem_Ioc hP hij s,
    fun i j _ s ↦ distSizeBound_symm hG hP i j s,
    fun _ hw ↦ relativisticCLF_size_bounds hG hP hA hb hw⟩

end SizeFunctions

/-! ### 2. Second-Derivative Barbalat Lemma -/

section BarbalatSecondDeriv

/-- Second-derivative Barbalat lemma (explicit right-derivative form): if `g` is continuous on
`[0, ∞)` with limit `L` at `+∞` and right derivative `g'` continuous on `[0, ∞)` whose right
derivative `g''` on `(0, ∞)` is bounded by `M`, then `g' t → 0` as `t → +∞`. -/
theorem lemma_3_barbalat_second_deriv_of_hasDerivWithinAt {g g' g'' : ℝ → ℝ} {L M : ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_lim : Tendsto g atTop (𝓝 L))
    (hg_deriv : ∀ t ≥ 0, HasDerivWithinAt g (g' t) (Ici t) t)
    (hg'_cont : ContinuousOn g' (Ici 0))
    (hg'_deriv : ∀ t > 0, HasDerivWithinAt g' (g'' t) (Ioi t) t)
    (hg''_bd : ∀ t ≥ 0, |g'' t| ≤ M) : Tendsto g' atTop (𝓝 0) := by
  have hg''_tendsto : ∀ t ∈ Ioi (0 : ℝ),
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (g' (t + ((n : ℝ) + 1)⁻¹) - g' t))
        atTop (𝓝 (g'' t)) := fun t ht ↦ by
    have hslope : Tendsto (slope g' t) (𝓝[>] t) (𝓝 (g'' t)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp (hg'_deriv t ht)).mono_left
        (nhdsWithin_mono t fun _ (hs : _ ∈ Ioi t) ↦ ⟨hs, hs.ne'⟩)
    have hseq_lim : Tendsto (fun n : ℕ ↦ t + ((n : ℝ) + 1)⁻¹) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).add (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    have hseq : Tendsto (fun n : ℕ ↦ t + ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq_lim,
        Eventually.of_forall fun n ↦ lt_add_of_pos_right t (inv_pos.mpr (Nat.cast_add_one_pos n))⟩
    refine (hslope.comp hseq).congr fun n ↦ ?_
    simp only [Function.comp_def, slope_def_field, add_sub_cancel_left, div_eq_mul_inv, inv_inv]
    ring
  have hg''_meas_Ioi :
      MeasureTheory.AEStronglyMeasurable g'' (MeasureTheory.volume.restrict (Ioi (0 : ℝ))) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_)
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hg''_tendsto))
    let shift : ℝ → ℝ := fun t ↦ t + ((n : ℝ) + 1)⁻¹
    have hshift_maps : MapsTo shift (Ioi 0) (Ici 0) := fun t (ht : (0 : ℝ) < t) ↦
      mem_Ici.mpr (add_pos ht (inv_pos.mpr (Nat.cast_add_one_pos n))).le
    exact (continuousOn_const.mul
      ((hg'_cont.comp (continuous_id.add continuous_const).continuousOn hshift_maps).sub
        (hg'_cont.mono Ioi_subset_Ici_self))).aestronglyMeasurable measurableSet_Ioi
  have hg''_meas :
      MeasureTheory.AEStronglyMeasurable g'' (MeasureTheory.volume.restrict (Ici (0 : ℝ))) := by
    rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioi_ae_eq_Ici]; exact hg''_meas_Ioi
  have hnu : MeasureTheory.MemLp g'' ⊤ (MeasureTheory.volume.restrict (Ici (0 : ℝ))) :=
    MeasureTheory.memLp_top_of_bound hg''_meas M ((MeasureTheory.ae_restrict_iff'
      measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦ by
      simpa [Real.norm_eq_abs] using hg''_bd t ht))
  exact ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt hg_cont hg_lim hg_deriv
    (ODE.uniformContinuousOn_of_hasDerivWithinAt_add (u := g') (ξ := 0) (ν := g'')
      hg'_cont (fun t ht ↦ by simpa using hg'_deriv t ht) MeasureTheory.integrableOn_zero hnu)

/-- Second-derivative Barbalat lemma (`ContDiffOn ℝ 2` form on `[0, ∞)`). -/
theorem lemma_3_barbalat_second_deriv {g : ℝ → ℝ} {L M : ℝ}
    (hg_c2 : ContDiffOn ℝ 2 g (Ici 0)) (hg_lim : Tendsto g atTop (𝓝 L))
    (hg''_bd : ∀ t ≥ 0, |iteratedDerivWithin 2 g (Ici 0) t| ≤ M) :
    Tendsto (deriv g) atTop (𝓝 0) := by
  let g' : ℝ → ℝ := derivWithin g (Ici 0)
  have hg_diff : DifferentiableOn ℝ g (Ici 0) := hg_c2.differentiableOn (by norm_num)
  have hg'_c1 : ContDiffOn ℝ 1 g' (Ici 0) := hg_c2.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hlim_within : Tendsto g' atTop (𝓝 0) :=
    lemma_3_barbalat_second_deriv_of_hasDerivWithinAt hg_c2.continuousOn hg_lim
      (fun t ht ↦ (hg_diff t ht).hasDerivWithinAt.mono (Ici_subset_Ici.mpr ht))
      hg'_c1.continuousOn (fun t ht ↦ by
        have hd := ((hg'_c1.differentiableOn one_ne_zero) t (le_of_lt ht)).hasDerivWithinAt
        rw [show derivWithin g' (Ici 0) t = iteratedDerivWithin 2 g (Ici 0) t by
          simp only [g', iteratedDerivWithin_succ, iteratedDerivWithin_zero]] at hd
        exact hd.mono (Ioi_subset_Ici (le_of_lt ht))) hg''_bd
  exact hlim_within.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦
    derivWithin_of_mem_nhds (Ici_mem_nhds (by linarith))⟩)

/-- Second-derivative Barbalat lemma (two-sided `HasDerivAt` form on `[0, ∞)`). -/
theorem lemma_3_barbalat_second_deriv_hasDerivAt {g g' g'' : ℝ → ℝ} {L M : ℝ}
    (hg_lim : Tendsto g atTop (𝓝 L)) (hg_deriv : ∀ t ≥ 0, HasDerivAt g (g' t) t)
    (hg'_deriv : ∀ t ≥ 0, HasDerivAt g' (g'' t) t) (hg''_bd : ∀ t ≥ 0, |g'' t| ≤ M) :
    Tendsto g' atTop (𝓝 0) :=
  lemma_3_barbalat_second_deriv_of_hasDerivWithinAt
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt) hg_lim
    (fun t ht ↦ (hg_deriv t ht).hasDerivWithinAt)
    (fun t ht ↦ (hg'_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg'_deriv t ht.le).hasDerivWithinAt) hg''_bd

end BarbalatSecondDeriv

/-! ### 3. Concrete Admissible Instance and Counterexample -/

section ConcreteWitness

/-- Concrete two-vehicle admissible road geometry. -/
def exampleRoadGeometry : RoadGeometry 2 where
  roadHalfWidth := 1; vMax := 4; vStar := 2; phi := Real.pi / 4
  p := fun _ _ ↦ 1; L := fun _ _ ↦ 1

/-- Admissibility of `exampleRoadGeometry`. -/
theorem isAdmissibleRoad_exampleRoadGeometry : IsAdmissibleRoad exampleRoadGeometry := by
  rw [isAdmissibleRoad_def]
  refine ⟨by norm_num [exampleRoadGeometry], by norm_num [exampleRoadGeometry],
    by norm_num [exampleRoadGeometry], by norm_num [exampleRoadGeometry],
    div_pos Real.pi_pos (by norm_num), ?_, ?_, fun _ _ ↦ ⟨le_rfl, rfl⟩,
    fun _ _ _ ↦ ⟨by norm_num [exampleRoadGeometry], rfl⟩⟩
  · dsimp [exampleRoadGeometry]; linarith [Real.pi_pos]
  · simp only [exampleRoadGeometry, Real.cos_pi_div_four]
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)]

/-- Concrete two-vehicle admissible inviscid potential bundle with `λ = 2`. -/
def exampleCruisePotentials : CruisePotentials 2 where
  lam := 2; V := fun _ _ d ↦ Real.smoothTransition (2 - d) / (d - 1)
  U := fun _ y ↦ y ^ 2 / (1 - y ^ 2); kappa := fun _ _ _ ↦ 0

/-- `exampleCruisePotentials` defines an inviscid controller (`κ_{i,j} ≡ 0`). -/
theorem isInviscid_exampleCruisePotentials :
    IsInviscid exampleRoadGeometry exampleCruisePotentials := by
  rw [isInviscid_iff]; intro _ _ _ _ _; rfl

private lemma tendsto_sq_div_one_sub_sq_nhdsWithin (c : ℝ) (hc : c = -1 ∨ c = 1)
    {s : Set ℝ} (hs : ∀ᶠ y in 𝓝[s] c, y ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun y : ℝ ↦ y ^ 2 / (1 - y ^ 2)) (𝓝[s] c) atTop := by
  have hc2 : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hnum : Tendsto (fun y : ℝ ↦ y ^ 2) (𝓝[s] c) (𝓝 1) := by
    simpa [hc2] using ((continuous_pow 2).continuousAt (x := c)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := s))
  have hden : Tendsto (fun y : ℝ ↦ 1 - y ^ 2) (𝓝[s] c) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hs.mono fun y hy ↦ by
      have hp := mul_pos (by linarith [hy.1] : 0 < 1 + y) (by linarith [hy.2] : 0 < 1 - y)
      change 0 < 1 - y ^ 2; linarith⟩
    have hc_fn : Continuous (fun y : ℝ ↦ (1 : ℝ) - y ^ 2) := by fun_prop
    simpa [hc2] using (hc_fn.continuousAt (x := c)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := s))
  simpa [div_eq_mul_inv] using hnum.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hden)

/-- Admissibility of `exampleCruisePotentials` relative to `exampleRoadGeometry`. -/
theorem isAdmissiblePotentials_exampleCruisePotentials :
    IsAdmissiblePotentials exampleRoadGeometry exampleCruisePotentials := by
  rw [isAdmissiblePotentials_def]
  have hV_cd : ContDiffOn ℝ 2 (fun d : ℝ ↦ Real.smoothTransition (2 - d) / (d - 1)) (Ioi 1) :=
    ((((Real.smoothTransition.contDiff (n := 2)).comp
      (contDiff_const.sub contDiff_id)).of_le (by norm_num)).contDiffOn).div
      ((contDiff_id.sub contDiff_const).contDiffOn)
      fun _ (hd : (1 : ℝ) < _) ↦ sub_ne_zero.mpr hd.ne'
  have hU_cd : ContDiffOn ℝ 2 (fun y : ℝ ↦ y ^ 2 / (1 - y ^ 2)) (Ioo (-1) 1) :=
    ((contDiff_id.pow 2).contDiffOn).div
      ((contDiff_const.sub (contDiff_id.pow 2)).contDiffOn) fun y hy ↦ by
        linarith [mul_pos (by linarith [hy.1] : 0 < 1 + y) (by linarith [hy.2] : 0 < 1 - y)]
  refine ⟨by norm_num [exampleCruisePotentials],
    fun _ _ _ ↦ by norm_num [exampleRoadGeometry, exampleCruisePotentials], ?_,
    fun _ _ _ d hd ↦ by
      dsimp [exampleCruisePotentials] at hd ⊢
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_div],
    fun _ _ _ _ _ ↦ rfl,
    fun _ _ _ d hd ↦ div_nonneg (Real.smoothTransition.nonneg _) (by
      dsimp [exampleRoadGeometry] at hd; linarith),
    fun _ _ _ ↦ hV_cd,
    fun _ ↦ tendsto_sq_div_one_sub_sq_nhdsWithin (-1) (Or.inl rfl) (Ioo_mem_nhdsGT (by norm_num)),
    fun _ ↦ tendsto_sq_div_one_sub_sq_nhdsWithin 1 (Or.inr rfl) (Ioo_mem_nhdsLT (by norm_num)),
    fun _ ↦ by norm_num [exampleCruisePotentials],
    fun _ y hy ↦ div_nonneg (sq_nonneg y) (by
      dsimp [exampleRoadGeometry] at hy
      linarith [mul_pos (by linarith [hy.1] : 0 < 1 + y) (by linarith [hy.2] : 0 < 1 - y)]),
    fun _ ↦ hU_cd, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ le_rfl,
    fun _ _ _ ↦ contDiffOn_const⟩
  intro _ _ _; dsimp [exampleRoadGeometry, exampleCruisePotentials]
  have hnum : Tendsto (fun d : ℝ ↦ Real.smoothTransition (2 - d)) (𝓝[>] 1) (𝓝 1) := by
    have hval := Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2 - 1)
    have hc_fn : Continuous (fun d : ℝ ↦ Real.smoothTransition (2 - d)) :=
      Real.smoothTransition.continuous.comp (by fun_prop)
    simpa [hval] using (hc_fn.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun d : ℝ ↦ d - (1 : ℝ)) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      eventually_nhdsWithin_of_forall fun d (hd : d ∈ Ioi (1 : ℝ)) ↦ sub_pos.mpr hd⟩
    have hc_fn : Continuous (fun d : ℝ ↦ d - (1 : ℝ)) := by fun_prop
    simpa using (hc_fn.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  simpa [div_eq_mul_inv] using hnum.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hsub)

/-- Concrete two-vehicle admissible counterexample showing that the unscaled speed well
`(v_i - v*)^2 / ((v_max - v_i) * v_i)` can strictly exceed `relativisticCLF` when `1 / 2` is
omitted. -/
theorem erratum_5_6_counterexample :
    ∃ (G : RoadGeometry 2) (P : CruisePotentials 2) (A b : ℝ) (w : TrafficState 2) (i : Fin 2),
      IsAdmissibleRoad G ∧ IsAdmissiblePotentials G P ∧ 0 < A ∧
      1 - G.vStar / G.vMax < b ∧ w ∈ roadDomain G ∧
      relativisticCLF G P A b w <
        (speed w i - G.vStar) ^ 2 / ((G.vMax - speed w i) * speed w i) := by
  let x : Fin 2 → ℝ := ![0, 3]; let y : Fin 2 → ℝ := ![0, 0]
  let θ : Fin 2 → ℝ := ![0, 0]; let v : Fin 2 → ℝ := ![1, 2]
  let w : TrafficState 2 := mkTrafficState x y θ v
  have hd01 : ellipticalDist exampleRoadGeometry w 0 1 = 3 := by
    simp [w, x, y, exampleRoadGeometry, ellipticalDist_def, ellipticalDistSq_def]
  have hd10 : ellipticalDist exampleRoadGeometry w 1 0 = 3 := by
    simp [w, x, y, exampleRoadGeometry, ellipticalDist_def, ellipticalDistSq_def]
  have hw : w ∈ roadDomain exampleRoadGeometry := by
    refine (mem_roadDomain_iff exampleRoadGeometry w).mpr ⟨(mem_stateBox_iff _ _).mpr ?_, ?_⟩
    · intro i; have hpi4 : 0 < Real.pi / 4 := div_pos Real.pi_pos (by norm_num)
      fin_cases i <;> simp [w, y, θ, v, exampleRoadGeometry, hpi4]; norm_num
    · intro i j hij; fin_cases i <;> fin_cases j <;>
        [exact absurd rfl hij; exact hd01.symm ▸ (by norm_num [exampleRoadGeometry]);
         exact hd10.symm ▸ (by norm_num [exampleRoadGeometry]); exact absurd rfl hij]
  refine ⟨exampleRoadGeometry, exampleCruisePotentials, 1, 1, w, 0,
    isAdmissibleRoad_exampleRoadGeometry, isAdmissiblePotentials_exampleCruisePotentials,
    zero_lt_one, by norm_num [exampleRoadGeometry], hw, ?_⟩
  have hV01 : exampleCruisePotentials.V 0 1 (ellipticalDist exampleRoadGeometry w 0 1) = 0 :=
    hd01 ▸ isAdmissiblePotentials_exampleCruisePotentials.V_eq_zero_of_lam_le
      (by decide : (0 : Fin 2) ≠ 1) (by norm_num [exampleCruisePotentials])
  have hV10 : exampleCruisePotentials.V 1 0 (ellipticalDist exampleRoadGeometry w 1 0) = 0 :=
    hd10 ▸ isAdmissiblePotentials_exampleCruisePotentials.V_eq_zero_of_lam_le
      (by decide : (1 : Fin 2) ≠ 0) (by norm_num [exampleCruisePotentials])
  have hHR : relativisticCLF exampleRoadGeometry exampleCruisePotentials 1 1 w = 1 / 6 := by
    rw [relativisticCLF_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      show Finset.univ.erase (1 : Fin 2) = {0} by decide,
      Finset.sum_singleton, Finset.sum_singleton, hV01, hV10]
    simp [w, x, y, θ, v, exampleRoadGeometry, exampleCruisePotentials]; norm_num
  have hf : (speed w 0 - exampleRoadGeometry.vStar) ^ 2 /
      ((exampleRoadGeometry.vMax - speed w 0) * speed w 0) = 1 / 3 := by
    simp [w, v, exampleRoadGeometry]; norm_num
  linarith

end ConcreteWitness

end Papers.arxiv_2203_02788
