module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Lifshits, Arman Tadevosian, "On the
   maximum of a special random assignment process", arXiv:2205.01199,
   https://arxiv.org/abs/2205.01199. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomAssignment.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Logic.Equiv.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Core Definitions for the Special Random Assignment Process

This module defines the combinatorial assignment functional, the special logarithmic-exponential
cost matrix $w_{ij} = \log(1 + \gamma_{ij} h_{ij})$, the Laplace transform
$\Lambda(\rho) = \mathbb{E}[\mathbf{1}_{\{\gamma > 0\}} \exp(-\rho \gamma^{-1})]$, and the tail
quantile function $g(p) = \inf\{r \ge 0 : \Lambda(e^r - 1) \le p\}$ from Sections 1 and 2 of
Lifshits and Tadevosian (`arXiv:2205.01199`).

## Main declarations

- `Papers.arxiv_2205_01199.assignmentSum`: permutation assignment weight
  $R_\pi = \sum_{i=1}^n w_{i, \pi(i)}$.
- `Papers.arxiv_2205_01199.maxAssignment`: maximum assignment value
  $\mathcal{M}_R = \max_{\pi \in \mathcal{S}_n} R_\pi$.
- `Papers.arxiv_2205_01199.specialWeight` and `Papers.arxiv_2205_01199.specialMatrix`:
  the special cost entry $w = \log(1 + \gamma h)$ and matrix $(w_{ij})_{1 \le i,j \le n}$.
- `Papers.arxiv_2205_01199.laplaceInv`: the Laplace transform
  $\Lambda(\rho) = \int_{(0, \infty)} \exp(-\rho y^{-1})\, d\mu(y)$.
- `Papers.arxiv_2205_01199.tailQuantile` and `Papers.arxiv_2205_01199.rvTailQuantile`:
  the tail quantile function $g(p)$ defined via $\Lambda(e^r - 1) \le p$ and via
  $\mathbb{P}(W \ge r) \le p$.

## Source correspondence

- `main.tex` lines 86–95 (`R_\pi`, `\mathcal{M}_R`),
  line 141 (`w_{ij} = \log(1 + \gamma_{ij} h_{ij})`), lines 153–162 (`\Lambda(\rho)` and
  `p = \Lambda(e^r - 1)`), and lines 171–182 (tail quantile `g(p)`).
-/

public section

namespace Papers.arxiv_2205_01199

open Filter MeasureTheory ProbabilityTheory Set Topology

/-- Permutation assignment sum $R_\pi = \sum_{i=1}^n w_{i, \pi(i)}$ for an $n \times n$ cost
matrix `w` and a permutation `π : Equiv.Perm (Fin n)`. -/
@[expose]
def assignmentSum {n : ℕ} (w : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ProbabilityTheory.matchingCost w π

lemma assignmentSum_def {n : ℕ} (w : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    assignmentSum w π = ∑ i : Fin n, w i (π i) :=
  ProbabilityTheory.matchingCost_apply w π

@[simp]
lemma assignmentSum_apply {n : ℕ} (w : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    assignmentSum w π = ∑ i : Fin n, w i (π i) :=
  ProbabilityTheory.matchingCost_apply w π

lemma assignmentSum_eq_matchingCost {n : ℕ} (w : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    assignmentSum w π = ProbabilityTheory.matchingCost w π :=
  rfl

/-- Maximum assignment value $\mathcal{M}_R = \max_{\pi \in \mathcal{S}_n} R_\pi$ over all
permutations of `Fin n`. -/
@[expose]
def maxAssignment {n : ℕ} (w : Fin n → Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun π : Equiv.Perm (Fin n) ↦ assignmentSum w π)

lemma maxAssignment_def {n : ℕ} (w : Fin n → Fin n → ℝ) :
    maxAssignment w =
      Finset.univ.sup' Finset.univ_nonempty (fun π : Equiv.Perm (Fin n) ↦ assignmentSum w π) :=
  rfl

lemma assignmentSum_le_maxAssignment {n : ℕ} (w : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    assignmentSum w π ≤ maxAssignment w :=
  Finset.le_sup' (fun σ : Equiv.Perm (Fin n) ↦ assignmentSum w σ) (Finset.mem_univ π)

lemma assignmentSum_nonneg {n : ℕ} {w : Fin n → Fin n → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (π : Equiv.Perm (Fin n)) : 0 ≤ assignmentSum w π := by
  rw [assignmentSum_apply]
  exact Finset.sum_nonneg fun i _ ↦ hw i (π i)

lemma maxAssignment_nonneg {n : ℕ} {w : Fin n → Fin n → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    0 ≤ maxAssignment w :=
  (assignmentSum_nonneg hw 1).trans (assignmentSum_le_maxAssignment w 1)

lemma maxAssignment_mono {n : ℕ} {w₁ w₂ : Fin n → Fin n → ℝ} (h : ∀ i j, w₁ i j ≤ w₂ i j) :
    maxAssignment w₁ ≤ maxAssignment w₂ := by
  rw [maxAssignment_def, Finset.sup'_le_iff]
  intro π _
  refine LE.le.trans ?_ (assignmentSum_le_maxAssignment w₂ π)
  rw [assignmentSum_apply]
  exact Finset.sum_le_sum fun i _ ↦ h i (π i)

lemma maxAssignment_le_sum_rowMax {n : ℕ} (hn : 0 < n) (w : Fin n → Fin n → ℝ) :
    maxAssignment w ≤
      ∑ i : Fin n, Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j ↦ w i j) := by
  rw [maxAssignment_def, Finset.sup'_le_iff]
  intro π _
  rw [assignmentSum_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Finset.le_sup' (fun j ↦ w i j) (Finset.mem_univ (π i))

/-- Any partial matching of size `m` given by injective row and column maps
`row, col : Fin m → Fin n` in a non-negative cost matrix `w` yields a lower bound on
`maxAssignment w`. -/
theorem le_maxAssignment_of_injective {n m : ℕ} {w : Fin n → Fin n → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {row col : Fin m → Fin n} (hrow : Function.Injective row) (hcol : Function.Injective col) :
    ∑ k : Fin m, w (row k) (col k) ≤ maxAssignment w := by
  classical
  let eRow : Fin m ≃ Set.range row := Equiv.ofInjective row hrow
  let eCol : Fin m ≃ Set.range col := Equiv.ofInjective col hcol
  let π : Equiv.Perm (Fin n) := (eRow.symm.trans eCol).extendSubtype
  have hπ : ∀ k : Fin m, π (row k) = col k := by
    intro k
    have hk : row k ∈ Set.range row := ⟨k, rfl⟩
    have h1 := Equiv.extendSubtype_apply_of_mem (eRow.symm.trans eCol) (row k) hk
    have h2 : ((eRow.symm.trans eCol) ⟨row k, hk⟩ : Fin n) = col k := by
      simp [eRow, eCol]
    exact h1.trans h2
  calc
    ∑ k : Fin m, w (row k) (col k)
        = ∑ k : Fin m, w (row k) (π (row k)) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hπ k]
    _ = ∑ i ∈ Finset.univ.image row, w i (π i) :=
          (Finset.sum_image (f := fun i ↦ w i (π i)) (g := row)
            fun a _ b _ hab ↦ hrow hab).symm
    _ ≤ ∑ i : Fin n, w i (π i) :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ hw i (π i)
    _ ≤ maxAssignment w := assignmentSum_le_maxAssignment w π

/-- Special assignment weight $w = \log(1 + \gamma h)$. -/
@[expose]
noncomputable def specialWeight (γ h : ℝ) : ℝ :=
  Real.log (1 + γ * h)

lemma specialWeight_def (γ h : ℝ) :
    specialWeight γ h = Real.log (1 + γ * h) :=
  rfl

@[simp]
lemma specialWeight_apply (γ h : ℝ) :
    specialWeight γ h = Real.log (1 + γ * h) :=
  rfl

lemma specialWeight_nonneg {γ h : ℝ} (hγ : 0 ≤ γ) (hh : 0 ≤ h) :
    0 ≤ specialWeight γ h :=
  Real.log_nonneg (by linarith [mul_nonneg hγ hh])

lemma specialWeight_ge_iff {γ h r : ℝ} (hγ : 0 ≤ γ) (hh : 0 ≤ h) :
    r ≤ specialWeight γ h ↔ Real.exp r - 1 ≤ γ * h := by
  have hpos : 0 < 1 + γ * h := by linarith [mul_nonneg hγ hh]
  rw [specialWeight_def, Real.le_log_iff_exp_le hpos]
  exact sub_le_iff_le_add'.symm

/-- Special random assignment cost matrix $w_{ij} = \log(1 + \gamma_{ij} h_{ij})$. -/
@[expose]
noncomputable def specialMatrix {n : ℕ} (γ h : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  specialWeight (γ i j) (h i j)

lemma specialMatrix_def {n : ℕ} (γ h : Fin n → Fin n → ℝ) (i j : Fin n) :
    specialMatrix γ h i j = specialWeight (γ i j) (h i j) :=
  rfl

@[simp]
lemma specialMatrix_apply {n : ℕ} (γ h : Fin n → Fin n → ℝ) (i j : Fin n) :
    specialMatrix γ h i j = specialWeight (γ i j) (h i j) :=
  rfl

lemma specialMatrix_nonneg {n : ℕ} {γ h : Fin n → Fin n → ℝ}
    (hγ : ∀ i j, 0 ≤ γ i j) (hh : ∀ i j, 0 ≤ h i j) (i j : Fin n) :
    0 ≤ specialMatrix γ h i j :=
  specialWeight_nonneg (hγ i j) (hh i j)

/-- Laplace transform $\Lambda(\rho) = \int_{(0, \infty)} \exp(-\rho y^{-1})\, d\mu(y)$ of
$\gamma^{-1}$ restricted to $\{\gamma > 0\}$. -/
noncomputable def laplaceInv (μ : Measure ℝ) (ρ : ℝ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), Real.exp (-ρ * y⁻¹) ∂μ

lemma laplaceInv_def (μ : Measure ℝ) (ρ : ℝ) :
    laplaceInv μ ρ = ∫ y in Set.Ioi (0 : ℝ), Real.exp (-ρ * y⁻¹) ∂μ := by
  rfl

lemma laplaceInv_zero (μ : Measure ℝ) :
    laplaceInv μ 0 = μ.real (Set.Ioi 0) := by
  simp [laplaceInv_def, Measure.real]

lemma laplaceInv_nonneg (μ : Measure ℝ) (ρ : ℝ) : 0 ≤ laplaceInv μ ρ :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le

lemma integrableOn_exp_neg_mul_inv (μ : Measure ℝ) [IsFiniteMeasure μ] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-ρ * y⁻¹)) (Set.Ioi 0) μ := by
  refine Integrable.mono' (g := fun _ : ℝ ↦ (1 : ℝ))
    (integrableOn_const (hs := measure_ne_top μ _)) ?_ ?_
  · exact ((measurable_const.mul measurable_id.inv).exp).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ) (inv_nonneg.mpr hy.le))

lemma laplaceInv_le_measureReal_Ioi (μ : Measure ℝ) [IsFiniteMeasure μ] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    laplaceInv μ ρ ≤ μ.real (Set.Ioi 0) := by
  rw [laplaceInv_def]
  calc
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-ρ * y⁻¹) ∂μ
        ≤ ∫ _ in Set.Ioi (0 : ℝ), (1 : ℝ) ∂μ := by
          refine setIntegral_mono_on (integrableOn_exp_neg_mul_inv μ hρ)
            (integrableOn_const (hs := measure_ne_top μ _)) measurableSet_Ioi fun y hy ↦ ?_
          exact Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ) (inv_nonneg.mpr hy.le))
    _ = μ.real (Set.Ioi 0) := by simp [Measure.real]

lemma laplaceInv_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    laplaceInv μ ρ ≤ 1 := by
  refine (laplaceInv_le_measureReal_Ioi μ hρ).trans ?_
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using measure_mono (μ := μ) (Set.subset_univ (Set.Ioi (0 : ℝ))))

lemma laplaceInv_antitoneOn_Ici (μ : Measure ℝ) [IsFiniteMeasure μ] :
    AntitoneOn (laplaceInv μ) (Set.Ici 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hle
  refine setIntegral_mono_on (integrableOn_exp_neg_mul_inv μ hρ₂)
    (integrableOn_exp_neg_mul_inv μ hρ₁) measurableSet_Ioi fun y hy ↦ ?_
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hle) (inv_nonneg.mpr hy.le)

lemma laplaceInv_strictAntiOn_Ici (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : 0 < μ (Set.Ioi 0)) : StrictAntiOn (laplaceInv μ) (Set.Ici 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have hint1 := integrableOn_exp_neg_mul_inv μ hρ₁
  have hint2 := integrableOn_exp_neg_mul_inv μ hρ₂
  have hsub : 0 < ∫ y in Set.Ioi (0 : ℝ),
      (Real.exp (-ρ₁ * y⁻¹) - Real.exp (-ρ₂ * y⁻¹)) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (fun y : ℝ ↦ Real.exp (-ρ₁ * y⁻¹) - Real.exp (-ρ₂ * y⁻¹)) ∩
          Set.Ioi 0 = Set.Ioi 0 := by
        ext y
        simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, Set.mem_Ioi,
          and_iff_right_iff_imp]
        intro hy
        have hlt' : Real.exp (-ρ₂ * y⁻¹) < Real.exp (-ρ₁ * y⁻¹) := by
          rw [Real.exp_lt_exp]
          exact mul_lt_mul_of_pos_right (neg_lt_neg hlt) (inv_pos.mpr hy)
        exact sub_ne_zero.mpr hlt'.ne'
      rw [Measure.restrict_apply' measurableSet_Ioi, hsupp]
      exact hμ
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hle' : Real.exp (-ρ₂ * y⁻¹) ≤ Real.exp (-ρ₁ * y⁻¹) := by
        rw [Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_right (neg_le_neg hlt.le) (inv_nonneg.mpr hy.le)
      exact sub_nonneg.mpr hle'
    · exact hint1.sub hint2
  rw [integral_sub hint1 hint2] at hsub
  exact sub_pos.mp hsub

lemma tendsto_laplaceInv_atTop (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (laplaceInv μ) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ) ∂μ := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrableOn_const (hs := measure_ne_top μ _)) ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ _
    exact ((measurable_const.mul measurable_id.inv).exp).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ) (inv_nonneg.mpr hy.le))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hmul : Tendsto (fun ρ : ℝ ↦ -ρ * y⁻¹) atTop atBot := by
      have : (fun ρ : ℝ ↦ -ρ * y⁻¹) = (fun ρ : ℝ ↦ -(ρ * y⁻¹)) := by ext ρ; ring
      rw [this]
      exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (inv_pos.mpr hy))
    exact Real.tendsto_exp_atBot.comp hmul

lemma continuousWithinAt_laplaceInv_Ici (μ : Measure ℝ) [IsFiniteMeasure μ] (ρ₀ : ℝ) :
    ContinuousWithinAt (laplaceInv μ) (Set.Ici 0) ρ₀ := by
  refine continuousWithinAt_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrableOn_const (hs := measure_ne_top μ _)) ?_
  · filter_upwards [self_mem_nhdsWithin] with ρ _
    exact ((measurable_const.mul measurable_id.inv).exp).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ) (inv_nonneg.mpr hy.le))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    exact Real.continuous_exp.continuousAt.tendsto.comp
      (Continuous.continuousWithinAt (by fun_prop))

lemma continuousOn_laplaceInv_Ici (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ContinuousOn (laplaceInv μ) (Set.Ici 0) :=
  fun ρ₀ _ ↦ continuousWithinAt_laplaceInv_Ici μ ρ₀

/-- Tail quantile function $g(p) = \inf\{r \ge 0 : \Lambda(e^r - 1) \le p\}$ associated with a
distribution $\mu$ on $[0, \infty)$. -/
noncomputable def tailQuantile (μ : Measure ℝ) (p : ℝ) : ℝ :=
  sInf { r : ℝ | 0 ≤ r ∧ laplaceInv μ (Real.exp r - 1) ≤ p }

lemma tailQuantile_def (μ : Measure ℝ) (p : ℝ) :
    tailQuantile μ p = sInf { r : ℝ | 0 ≤ r ∧ laplaceInv μ (Real.exp r - 1) ≤ p } := by
  rfl

lemma tailQuantile_nonneg (μ : Measure ℝ) (p : ℝ) : 0 ≤ tailQuantile μ p :=
  Real.sInf_nonneg fun _ h ↦ h.1

lemma tailQuantile_eq_of_laplaceInv_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : 0 < μ (Set.Ioi 0)) {p r : ℝ} (hr : 0 ≤ r)
    (heq : laplaceInv μ (Real.exp r - 1) = p) :
    tailQuantile μ p = r := by
  rw [tailQuantile_def]
  have hanti := laplaceInv_strictAntiOn_Ici μ hμ
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hr, le_of_eq heq⟩
  · refine le_csInf ⟨r, hr, le_of_eq heq⟩ ?_
    intro x ⟨hx0, hxp⟩
    by_contra hlt
    push Not at hlt
    have hexp_lt : Real.exp x - 1 < Real.exp r - 1 := by
      linarith [Real.exp_lt_exp.mpr hlt]
    have hx_nonneg : 0 ≤ Real.exp x - 1 := sub_nonneg.mpr (Real.one_le_exp hx0)
    have hr_nonneg : 0 ≤ Real.exp r - 1 := sub_nonneg.mpr (Real.one_le_exp hr)
    have hgt := hanti hx_nonneg hr_nonneg hexp_lt
    linarith

lemma exists_laplaceInv_eq (μ : Measure ℝ) [IsFiniteMeasure μ] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < μ.real (Set.Ioi 0)) :
    ∃ r > 0, laplaceInv μ (Real.exp r - 1) = p := by
  let f : ℝ → ℝ := fun r ↦ laplaceInv μ (Real.exp r - 1)
  have hf_cont : ContinuousOn f (Set.Ici 0) := by
    refine (continuousOn_laplaceInv_Ici μ).comp
      (Real.continuous_exp.sub continuous_const).continuousOn ?_
    intro r hr
    exact sub_nonneg.mpr (Real.one_le_exp hr)
  have hf_atTop : Tendsto f atTop (𝓝 0) := by
    refine (tendsto_laplaceInv_atTop μ).comp ?_
    exact tendsto_atTop_add_const_right atTop (-1) Real.tendsto_exp_atTop
  obtain ⟨R, hR0, hRp⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hf_atTop.eventually (Iio_mem_nhds hp0))).exists
  have hf0 : p < f 0 := by
    simpa [f, laplaceInv_zero] using hp1
  have hmem : p ∈ Set.Icc (f R) (f 0) := ⟨le_of_lt hRp, le_of_lt hf0⟩
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_Icc' hR0.le (hf_cont.mono Set.Icc_subset_Ici_self) hmem
  have hr_pos : 0 < r := by
    refine lt_of_le_of_ne hr_mem.1 ?_
    rintro rfl
    linarith
  exact ⟨r, hr_pos, hr_eq⟩

lemma laplaceInv_tailQuantile_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : 0 < μ (Set.Ioi 0)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < μ.real (Set.Ioi 0)) :
    0 < tailQuantile μ p ∧ laplaceInv μ (Real.exp (tailQuantile μ p) - 1) = p := by
  obtain ⟨r, hr_pos, hr_eq⟩ := exists_laplaceInv_eq μ hp0 hp1
  have hq : tailQuantile μ p = r := tailQuantile_eq_of_laplaceInv_eq μ hμ hr_pos.le hr_eq
  rw [hq]
  exact ⟨hr_pos, hr_eq⟩

lemma tailQuantile_antitoneOn (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : 0 < μ (Set.Ioi 0)) :
    AntitoneOn (tailQuantile μ) (Set.Ioo 0 (μ.real (Set.Ioi 0))) := by
  intro p₁ hp₁ p₂ hp₂ hle
  obtain ⟨hr₁, heq₁⟩ := laplaceInv_tailQuantile_eq μ hμ hp₁.1 hp₁.2
  rw [tailQuantile_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hr₁.le, heq₁.le.trans hle⟩

/-- Tail quantile function $g_W(p) = \inf\{r \in \mathbb{R} : \mathbb{P}(W \ge r) \le p\}$ of a
real-valued random variable `W`. -/
noncomputable def rvTailQuantile {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Ω → ℝ) (p : ℝ) : ℝ :=
  sInf { r : ℝ | P.real { ω | r ≤ W ω } ≤ p }

lemma rvTailQuantile_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Ω → ℝ) (p : ℝ) :
    rvTailQuantile P W p = sInf { r : ℝ | P.real { ω | r ≤ W ω } ≤ p } := by
  rfl

end Papers.arxiv_2205_01199
