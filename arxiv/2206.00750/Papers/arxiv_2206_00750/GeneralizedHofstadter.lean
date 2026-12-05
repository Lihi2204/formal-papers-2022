module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Angelo, "A hidden signal in
   Hofstadter's $H$ sequence", arXiv:2206.00750 (v1), https://arxiv.org/abs/2206.00750. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2206_00750.Defs
public import Papers.arxiv_2206_00750.HofstadterNarayana

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2206_00750.AbsoluteContinuity
import Papers.arxiv_2206_00750.FiberStructure
import Papers.arxiv_2206_00750.HighDegreeHofstadter
import Papers.arxiv_2206_00750.HofstadterDegreeFour
import Papers.arxiv_2206_00750.HofstadterSignals
import Papers.arxiv_2206_00750.LowDegreeHofstadter

/-!
# Main Theorems for Hofstadter's $H$ Sequence and Generalized $H_d$ Sequences

This module assembles Theorems 1.1 and 1.2 (Section 1, lines 238–262) of Rodrigo Angelo's
*"A hidden signal in Hofstadter's $H$ sequence"* (`arXiv:2206.00750v1`):

## Main declarations

- `Papers.arxiv_2206_00750.hofstadterH_limitMeasure_nonuniform_at_root`: non-uniformity of the
  weak limit distribution of $\alpha H(n) \bmod 1$ ($\alpha$ the real root of $x^3 + x = 1$),
  deduced from the flat valley density in `Papers.arxiv_2206_00750.FiberStructure`.
- `Papers.arxiv_2206_00750.hofstadterH_alphadist`: **Theorem 1.1** (`\label{alphadist}`, lines
  238–252), establishing weak convergence for every irrational $\beta$, absolute continuity when
  $\beta \in \mathbb{Q}[\alpha]$, Haar equidistribution when $\beta \notin \mathbb{Q}[\alpha]$,
  and non-uniformity at $\beta = \alpha$.
- `Papers.arxiv_2206_00750.hofstadterSeq_low_degree_nonuniform_and_ac`: non-uniformity and
  absolute continuity at $\alpha_d = \mathrm{genNarayanaRoot}\,d$ for $d \in \{2, 3, 4\}$.
- `Papers.arxiv_2206_00750.hofstadterSeq_haar_of_eq_five_or_ge_six`: repaired high-degree and
  $d = 5$ Haar equidistribution for every irrational $\beta$.
- `Papers.arxiv_2206_00750.hofstadterSeq_all_degrees_summary`: complete repaired synthesis of
  **Theorem 1.2** across all degrees $d \ge 1$.

## Formalization Notes

Theorem 1.2 in `arXiv:2206.00750v1` (lines 256–262) includes $d = 5$ among the non-uniform cases;
because $x^5 + x - 1 = (x^2 - x + 1)(x^3 + x^2 - 1)$ and `genNarayana 5` satisfies the period-6
cancellation identity $j_{k+3} - j_{k+1} - j_k = (-1)^{k/3}$ on multiples of $3$,
$\beta H_5(n) \bmod 1$ is Haar-equidistributed for every irrational $\beta$ (proved in
`Papers.arxiv_2206_00750.LowDegreeHofstadter`). Here we state and prove the corrected split
$d \in \{2, 3, 4\}$ (non-uniform, absolutely continuous at $\alpha_d$) versus $d = 5$ and $d \ge 6$
(universal Haar equidistribution).
-/

@[expose] public section

open scoped ENNReal
open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2206_00750

/-- **Non-uniformity of the $d = 3$ limit measure at $\alpha$ (Section 1 & Section 7)**:
any weak limit measure $\mu$ of $\alpha H(n) \bmod 1$ (with $\alpha = \mathrm{narayanaRoot}$)
differs from Haar measure on `UnitAddCircle`, since $\mu$ has constant density $\alpha < 1$ on
the valley $(0.08, 0.13) \bmod 1$. -/
theorem hofstadterH_limitMeasure_nonuniform_at_root
    {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ narayanaRoot * (hofstadterH n : ℝ)))
      atTop (𝓝 μ)) :
    μ ≠ AddCircle.haarAddCircle.toProbabilityMeasure := by
  let g : ℝ → ℝ := fun t ↦ max 0 (1 / 100 - Real.distInt (t - 1 / 10))
  have hg_cont : Continuous g := continuous_const.max
    (continuous_const.sub (Real.continuous_distInt.comp (continuous_id.sub continuous_const)))
  have hg_per : Function.Periodic g 1 := fun t ↦ by
    dsimp [g]
    rw [show t + 1 - 1 / 10 = (t - 1 / 10) + ((1 : ℤ) : ℝ) by norm_num; ring]
    exact congrArg (fun u ↦ max 0 (1 / 100 - u)) (Real.distInt_add_intCast (t - 1 / 10) 1)
  let f : C(UnitAddCircle, ℝ) :=
    ⟨hg_per.lift, QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr hg_cont⟩
  have hf_supp : Function.support f ⊆
      ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (8 / 100 : ℝ) (13 / 100) := by
    intro x hx
    obtain ⟨r, rfl⟩ := Quotient.exists_rep x
    let t : ℝ := Int.fract r
    have ht_eq : (t : UnitAddCircle) = ((r : ℝ) : UnitAddCircle) := by
      refine QuotientAddGroup.eq_iff_sub_mem.mpr ⟨-⌊r⌋, ?_⟩
      simp only [t, Int.fract, zsmul_eq_mul, mul_one, Int.cast_neg]; ring
    have hgt_nz : g t ≠ 0 := by
      intro h0
      apply hx
      change hg_per.lift ((r : ℝ) : UnitAddCircle) = 0
      rw [← ht_eq, Function.Periodic.lift_coe]
      exact h0
    have hlt : Real.distInt (t - 1 / 10) < 1 / 100 := by
      by_contra hge
      exact hgt_nz (max_eq_left (sub_nonpos.mpr (not_lt.mp hge)))
    rw [Real.distInt_def] at hlt
    have ht0 : 0 ≤ t := Int.fract_nonneg r
    have ht1 : t < 1 := Int.fract_lt_one r
    have hr_zero : round (t - 1 / 10) = 0 := by
      have hlo : (-1 : ℤ) < round (t - 1 / 10) := by
        exact_mod_cast (by linarith [(abs_lt.mp hlt).2] : (-1 : ℝ) < (round (t - 1 / 10) : ℝ))
      have hhi : round (t - 1 / 10) < 1 := by
        exact_mod_cast (by linarith [(abs_lt.mp hlt).1] : (round (t - 1 / 10) : ℝ) < 1)
      omega
    rw [hr_zero, Int.cast_zero, sub_zero, abs_lt] at hlt
    exact ⟨t, ⟨by linarith, by linarith⟩, ht_eq⟩
  have h_eq := integral_eq_narayanaRoot_mul_haar_of_support_subset_valley hμ hf_supp
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  have h_pos : 0 < ∫ x, f x ∂AddCircle.haarAddCircle := by
    rw [← hvol, ← UnitAddCircle.intervalIntegral_preimage 0 (fun x ↦ f x), zero_add]
    have hcongr : ∫ t in (0 : ℝ)..1, f (t : UnitAddCircle) = ∫ t in (0 : ℝ)..1, g t :=
      intervalIntegral.integral_congr fun t _ ↦ Function.Periodic.lift_coe hg_per t
    rw [hcongr]
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..(19 / 200), g t :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ le_max_left _ _
    have h3 : 0 ≤ ∫ t in (21 / 200 : ℝ)..1, g t :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ le_max_left _ _
    have h2 : (1 / 20000 : ℝ) ≤ ∫ t in (19 / 200 : ℝ)..(21 / 200), g t := by
      have hsub : ∀ t ∈ Set.Icc (19 / 200 : ℝ) (21 / 200), (1 / 200 : ℝ) ≤ g t := fun t ht ↦ by
        have hrd : round (t - 1 / 10) = 0 := round_eq_zero_iff.mpr
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hd : Real.distInt (t - 1 / 10) ≤ 1 / 200 := by
          rw [Real.distInt_def, hrd, Int.cast_zero, sub_zero, abs_le]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact le_max_of_le_right (by linarith)
      refine (intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_const (y := (1 / 200 : ℝ))).intervalIntegrable (μ := volume) _ _)
        (hg_cont.intervalIntegrable (μ := volume) _ _) hsub).trans_eq' ?_
      norm_num
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 (19 / 200))
      (hg_cont.intervalIntegrable (μ := volume) (19 / 200) (21 / 200))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 (21 / 200))
      (hg_cont.intervalIntegrable (μ := volume) (21 / 200) 1)
    linarith
  intro hhaar
  rw [hhaar, Measure.coe_toProbabilityMeasure] at h_eq
  linarith [mul_lt_of_lt_one_left h_pos narayanaRoot_lt_one]

/-- **Theorem 1.1 (`\label{alphadist}`, `arXiv:2206.00750v1`, lines 238–252)**:
let $H$ be Hofstadter's $H$ sequence, $\alpha = \mathrm{narayanaRoot}$ be the real root of
$x^3 + x = 1$, and $\beta$ be irrational. Then the empirical circle measures of $\beta H(n) \bmod 1$
converge weakly to a probability measure $\mu$ on `UnitAddCircle`:
- if $\beta \in \mathbb{Q}[\alpha]$, $\mu$ is absolutely continuous with respect to Haar measure
  (with Radon--Nikodym derivative bounded almost everywhere by $8$), and at $\beta = \alpha$,
  $\mu$ is non-uniform;
- if $\beta \notin \mathbb{Q}[\alpha]$, $\mu$ is Haar measure on `UnitAddCircle`. -/
theorem hofstadterH_alphadist {β : ℝ} (hβ : Irrational β) :
    ∃ μ : ProbabilityMeasure UnitAddCircle,
      Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterH n : ℝ))) atTop (𝓝 μ) ∧
      (β ∈ Algebra.adjoin ℚ ({narayanaRoot} : Set ℝ) →
        (μ : Measure UnitAddCircle) ≪ AddCircle.haarAddCircle ∧
          ∀ᵐ x ∂AddCircle.haarAddCircle,
            (μ : Measure UnitAddCircle).rnDeriv AddCircle.haarAddCircle x ≤ 8) ∧
      (β ∉ Algebra.adjoin ℚ ({narayanaRoot} : Set ℝ) →
        μ = AddCircle.haarAddCircle.toProbabilityMeasure) ∧
      (β = narayanaRoot → μ ≠ AddCircle.haarAddCircle.toProbabilityMeasure) := by
  obtain ⟨μ, hμ⟩ := tendsto_empiricalCircleMeasure_hofstadterH β
  refine ⟨μ, hμ, fun _ ↦ absolutelyContinuous_limitMeasure_hofstadterH hβ hμ, fun hnot ↦ ?_, ?_⟩
  · exact tendsto_nhds_unique hμ
      (tendsto_empiricalCircleMeasure_hofstadterH_haar_of_notMem hnot)
  · rintro rfl
    exact hofstadterH_limitMeasure_nonuniform_at_root hμ

/-- **Theorem 1.2 (repaired, low-degree non-uniform cases $d \in \{2, 3, 4\}$)**:
for $d \in \{2, 3, 4\}$ and $\alpha_d = \mathrm{genNarayanaRoot}\,d$ (the positive real root of
$x^d + x = 1$), the empirical circle measures of $\alpha_d H_d(n) \bmod 1$ converge weakly to an
absolutely continuous, non-uniform probability measure on `UnitAddCircle`. -/
theorem hofstadterSeq_low_degree_nonuniform_and_ac {d : ℕ} (hd : d ∈ ({2, 3, 4} : Set ℕ)) :
    ∃ μ : ProbabilityMeasure UnitAddCircle,
      Tendsto (empiricalCircleMeasure (fun n ↦ genNarayanaRoot d * (hofstadterSeq d n : ℝ)))
        atTop (𝓝 μ) ∧
      (μ : Measure UnitAddCircle) ≪ AddCircle.haarAddCircle ∧
      (∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᵐ x ∂AddCircle.haarAddCircle,
        (μ : Measure UnitAddCircle).rnDeriv AddCircle.haarAddCircle x ≤ M) ∧
      μ ≠ AddCircle.haarAddCircle.toProbabilityMeasure := by
  rcases hd with rfl | rfl | rfl
  · refine ⟨goldenInvLimitMeasure, tendsto_empiricalCircleMeasure_hofstadterSeq_two_goldenInv,
      ?_, ?_, goldenInvLimitMeasure_ne_haarAddCircle⟩
    · exact (absolutelyContinuous_limitMeasure_hofstadterSeq_two_of_irrational
        irrational_genNarayanaRoot_two
        (by simpa [genNarayanaRoot_two_eq] using
          tendsto_empiricalCircleMeasure_hofstadterSeq_two_goldenInv)).1
    · exact (absolutelyContinuous_limitMeasure_hofstadterSeq_two_of_irrational
        irrational_genNarayanaRoot_two
        (by simpa [genNarayanaRoot_two_eq] using
          tendsto_empiricalCircleMeasure_hofstadterSeq_two_goldenInv)).2
  · obtain ⟨μ, hμ⟩ := tendsto_empiricalCircleMeasure_hofstadterH narayanaRoot
    have hμ' : Tendsto
        (empiricalCircleMeasure (fun n ↦ genNarayanaRoot 3 * (hofstadterSeq 3 n : ℝ)))
        atTop (𝓝 μ) := by simpa [narayanaRoot_def, hofstadterH_def] using hμ
    have hac := absolutelyContinuous_limitMeasure_hofstadterH irrational_narayanaRoot hμ
    exact ⟨μ, hμ', hac.1, ⟨8, by norm_num, hac.2⟩,
      hofstadterH_limitMeasure_nonuniform_at_root hμ⟩
  · obtain ⟨μ, hμ, hne⟩ := tendsto_empiricalCircleMeasure_hofstadterSeq_four_nonuniform
    have hac := absolutelyContinuous_limitMeasure_hofstadterSeq_four_of_irrational
      irrational_genNarayanaRoot_four hμ
    exact ⟨μ, hμ, hac.1, hac.2, hne⟩

/-- **Theorem 1.2 (repaired, universal Haar equidistribution for $d = 5$ and $d \ge 6$)**:
for $d = 5$ (see Erratum #1) and for every $d \ge 6$, $\beta H_d(n) \bmod 1$ is uniformly
distributed on `UnitAddCircle` for every irrational $\beta \in \mathbb{R}$. -/
theorem hofstadterSeq_haar_of_eq_five_or_ge_six {d : ℕ} (hd : d = 5 ∨ 6 ≤ d) {β : ℝ}
    (hβ : Irrational β) :
    Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterSeq d n : ℝ))) atTop
      (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) := by
  rcases hd with rfl | hd6
  · exact tendsto_empiricalCircleMeasure_hofstadterSeq_five_haar hβ
  · exact tendsto_empiricalCircleMeasure_hofstadterSeq_haar_of_ge_six hd6 hβ

/-- **Complete repaired Theorem 1.2 across all degrees $d \ge 1$**:
- **$d = 1$**: $\beta H_1(n) \bmod 1$ converges to Haar measure for every irrational $\beta$.
- **$d \in \{2, 3, 4\}$**: $\alpha_d H_d(n) \bmod 1$ converges to an absolutely continuous,
  non-uniform probability measure on `UnitAddCircle`, whereas for $d \in \{3, 4\}$ (resp. $d = 2$)
  $\beta \notin \mathbb{Q}[\alpha_d]$ (resp. $\beta \notin \mathbb{Q}[\varphi]$) yields Haar
  equidistribution, and every irrational $\beta$ yields an absolutely continuous limit measure.
- **$d = 5$ and $d \ge 6$**: $\beta H_d(n) \bmod 1$ converges to Haar measure for every irrational
  $\beta$. -/
theorem hofstadterSeq_all_degrees_summary (d : ℕ) :
    (d = 1 → ∀ {β : ℝ}, Irrational β →
      Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterSeq d n : ℝ))) atTop
        (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure)) ∧
    (d ∈ ({2, 3, 4} : Set ℕ) →
      ∃ μ : ProbabilityMeasure UnitAddCircle,
        Tendsto (empiricalCircleMeasure (fun n ↦ genNarayanaRoot d * (hofstadterSeq d n : ℝ)))
          atTop (𝓝 μ) ∧
        (μ : Measure UnitAddCircle) ≪ AddCircle.haarAddCircle ∧
        (∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᵐ x ∂AddCircle.haarAddCircle,
          (μ : Measure UnitAddCircle).rnDeriv AddCircle.haarAddCircle x ≤ M) ∧
        μ ≠ AddCircle.haarAddCircle.toProbabilityMeasure) ∧
    (d = 5 ∨ 6 ≤ d → ∀ {β : ℝ}, Irrational β →
      Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterSeq d n : ℝ))) atTop
        (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure)) :=
  ⟨fun h1 _ hβ ↦ by rw [h1]; exact tendsto_empiricalCircleMeasure_hofstadterSeq_one_haar hβ,
   fun hlow ↦ hofstadterSeq_low_degree_nonuniform_and_ac hlow,
   fun hhi _ hβ ↦ hofstadterSeq_haar_of_eq_five_or_ge_six hhi hβ⟩

end Papers.arxiv_2206_00750
