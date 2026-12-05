module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Exact results for the order picking time distribution under return routing",
   arXiv:2207.12695, https://arxiv.org/abs/2207.12695, DOI:
   https://doi.org/10.1016/j.orl.2023.02.003. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12695.SubAisleLST

import Mathlib.Probability.Independence.Integration

/-!
# Two-Block Warehouse Order Picking Time Laplace-Stieltjes Transform

This module formalizes the 2-block warehouse return-routing analysis from Section 3.2 of
Engels, Adan, Boxma, and Resing, *Exact results for the order picking time distribution under
return routing*: the per-sub-aisle Laplace-Stieltjes transform component $\psi_{T_{l,j}}(s)$,
the distribution of the rightmost active full aisle $k^+$, the conditional full-aisle
Laplace-Stieltjes transforms given $\{k^+ > i\}$ and $\{k^+ = i\}$, and the unconditional total
order picking time Laplace-Stieltjes transform (Theorem 3.3).

## Main declarations

* `Papers.arxiv_2207_12695.twoBlockSubAisleLST`,
  `Papers.arxiv_2207_12695.rvLST_twoBlockFullSubAisleTime`: per-sub-aisle transform
  component $\psi_{T_{i,j}}(s)$ and full-traversal sub-aisle LST.
* `Papers.arxiv_2207_12695.prob_furthestAisle_twoBlock`,
  `Papers.arxiv_2207_12695.prob_lt_furthestAisle_twoBlock`,
  `Papers.arxiv_2207_12695.measure_lt_furthestAisle_twoBlock_ne_zero_iff`,
  `Papers.arxiv_2207_12695.measure_furthestAisle_twoBlock_eq_coe_ne_zero_iff`: distribution
  and support of the rightmost active full aisle $k^+$ in a 2-block warehouse.
* `Papers.arxiv_2207_12695.condLST_twoBlockAisleTime_of_lt_furthestAisle`,
  `Papers.arxiv_2207_12695.condLST_twoBlockAisleTime_of_eq_furthestAisle`,
  `Papers.arxiv_2207_12695.condLST_twoBlockAisleTime_of_eq_furthestAisle_eq_cond_lt`:
  conditional LSTs of $T_i$ given $\{k^+ > i\}$ and $\{k^+ = i\}$.
* `Papers.arxiv_2207_12695.lst_twoBlockTotalTime`: total order picking time LST in a
  2-block warehouse.

## Source correspondence

* Theorem 3.3 and sub-aisle transform: , ,
  .

## Formalization Notes

None.
-/

public section

open Function MeasureTheory Measure Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2207_12695

/-! ### Per-sub-aisle Laplace-Stieltjes transform component $\psi_{T_{i,j}}(s)$ -/

section SubLST

/-- Per-sub-aisle Laplace-Stieltjes transform component $\psi_{T_{i,j}}(s)$ in a 2-block warehouse
under return routing. -/
noncomputable def twoBlockSubAisleLST {k : ℕ} (l w_a v lam : ℝ)
    (S : StoragePolicy (Fin k × Fin 2)) (μP : Measure ℝ) (i : Fin k) (j : Fin 2) (s : ℝ) : ℝ :=
  Real.exp (-lam * S.prob (i, j) - w_a * s / v) *
    (Real.exp (lam * S.prob (i, j) * laplaceStieltjes μP s - l * s / v) +
      (l * s / v) * ∫ x in (0 : ℝ)..1,
        Real.exp (-(l * s / v) * x +
          lam * S.prob (i, j) * laplaceStieltjes μP s * S.locCDF (i, j) x))

theorem twoBlockSubAisleLST_def {k : ℕ} (l w_a v lam : ℝ)
    (S : StoragePolicy (Fin k × Fin 2)) (μP : Measure ℝ) (i : Fin k) (j : Fin 2) (s : ℝ) :
    twoBlockSubAisleLST l w_a v lam S μP i j s =
      Real.exp (-lam * S.prob (i, j) - w_a * s / v) *
        (Real.exp (lam * S.prob (i, j) * laplaceStieltjes μP s - l * s / v) +
          (l * s / v) * ∫ x in (0 : ℝ)..1,
            Real.exp (-(l * s / v) * x +
              lam * S.prob (i, j) * laplaceStieltjes μP s * S.locCDF (i, j) x)) := by rfl

/-- `twoBlockSubAisleLST` is an instance of `subAisleLSTFormula` with rate $\lambda p_{i,j}$,
within-sub-aisle travel scale $l/v$, and half cross-aisle travel shift $w_a/v$. -/
theorem twoBlockSubAisleLST_eq_subAisleLSTFormula {k : ℕ} (l w_a v lam : ℝ)
    (S : StoragePolicy (Fin k × Fin 2)) (μP : Measure ℝ) (i : Fin k) (j : Fin 2) (s : ℝ) :
    twoBlockSubAisleLST l w_a v lam S μP i j s =
      subAisleLSTFormula (lam * S.prob (i, j)) (l / v) (w_a / v) (S.locCDF (i, j)) μP s := by
  rw [twoBlockSubAisleLST_def, subAisleLSTFormula_def]
  have h1 : -lam * S.prob (i, j) - w_a * s / v = -(lam * S.prob (i, j)) - w_a / v * s := by ring
  have h2 : lam * S.prob (i, j) * laplaceStieltjes μP s - l * s / v =
      lam * S.prob (i, j) * laplaceStieltjes μP s - l / v * s := by ring
  have h3 : l * s / v = l / v * s := by ring
  rw [h1, h2, h3]

/-- At `s = 0`, `twoBlockSubAisleLST l w_a v lam S μP i j 0 = 1`. -/
@[simp, grind =]
theorem twoBlockSubAisleLST_zero {k : ℕ} (l w_a v lam : ℝ)
    (S : StoragePolicy (Fin k × Fin 2)) (μP : Measure ℝ) [IsProbabilityMeasure μP]
    (i : Fin k) (j : Fin 2) :
    twoBlockSubAisleLST l w_a v lam S μP i j 0 = 1 := by
  rw [twoBlockSubAisleLST_eq_subAisleLSTFormula, subAisleLSTFormula_zero]

private lemma subAisleLSTFormula_zero_shift_eq_exp_mul_twoBlock {k : ℕ}
    (l w_a v lam : ℝ) (S : StoragePolicy (Fin k × Fin 2)) (μP : Measure ℝ)
    (i : Fin k) (j : Fin 2) (s : ℝ) :
    subAisleLSTFormula (lam * S.prob (i, j)) (l / v) 0 (S.locCDF (i, j)) μP s =
      Real.exp (w_a * s / v) * twoBlockSubAisleLST l w_a v lam S μP i j s := by
  rw [twoBlockSubAisleLST_eq_subAisleLSTFormula, subAisleLSTFormula_def, subAisleLSTFormula_def,
    ← mul_assoc, ← Real.exp_add]
  congr 2; ring

end SubLST

/-! ### Private independence and conditional-expectation helpers -/

section PrivateHelpers

private abbrev tbTriple {k : ℕ} {Ω : Type*} (M : Ω → ℕ) (subAisle : ℕ → Ω → Fin k × Fin 2)
    (depth pickTime : ℕ → Ω → ℝ) (z : Fin k × Fin 2) (ω : Ω) : ℕ × ℝ × ℝ :=
  (subAisleCount M subAisle z ω, furthestPickLoc M subAisle depth z ω,
    subAislePickTimeSum M subAisle pickTime z ω)

private noncomputable def tbAisleBase {k : ℕ} {Ω : Type*} (l v : ℝ) (M : Ω → ℕ)
    (subAisle : ℕ → Ω → Fin k × Fin 2) (depth pickTime : ℕ → Ω → ℝ) (i : Fin k) (ω : Ω) : ℝ :=
  (subAislePickTimeSum M subAisle pickTime (i, 0) ω +
      subAislePickTimeSum M subAisle pickTime (i, 1) ω) +
    (l / v) * (furthestPickLoc M subAisle depth (i, 0) ω +
      furthestPickLoc M subAisle depth (i, 1) ω)

private noncomputable def tbFullExp (l w_a v s : ℝ) (t : ℕ × ℝ × ℝ) : ℝ :=
  Real.exp (-s * (t.2.2 + (l / v) * t.2.1 + w_a / v))

private noncomputable def tbNoShiftExp (l v s : ℝ) (t : ℕ × ℝ × ℝ) : ℝ :=
  Real.exp (-s * (t.2.2 + (l / v) * t.2.1))

private def tbZeroInd (t : ℕ × ℝ × ℝ) : ℝ := if t.1 = 0 then 1 else 0

private lemma tbZeroInd_pair_eq {k : ℕ} {Ω : Type*} (M : Ω → ℕ)
    (subAisle : ℕ → Ω → Fin k × Fin 2) (depth pickTime : ℕ → Ω → ℝ) (m : Fin k) (ω : Ω) :
    tbZeroInd (tbTriple M subAisle depth pickTime (m, 0) ω) *
      tbZeroInd (tbTriple M subAisle depth pickTime (m, 1) ω) =
      if twoBlockAisleCount M subAisle m ω = 0 then 1 else 0 := by
  simp only [twoBlockAisleCount_def, Nat.add_eq_zero_iff, tbZeroInd]
  by_cases h0 : subAisleCount M subAisle (m, 0) ω = 0 <;>
    by_cases h1 : subAisleCount M subAisle (m, 1) ω = 0 <;> simp [h0, h1]

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {lam : ℝ} {S : StoragePolicy (Fin k × Fin 2)} {μP : Measure ℝ}
  {M : Ω → ℕ} {subAisle : ℕ → Ω → Fin k × Fin 2} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}

private lemma measurable_tbFullExp (l w_a v s : ℝ) : Measurable (tbFullExp l w_a v s) :=
  Real.continuous_exp.measurable.comp (measurable_const.mul
    (((measurable_snd.comp measurable_snd).add
      (measurable_const.mul (measurable_fst.comp measurable_snd))).add measurable_const))

private lemma measurable_tbNoShiftExp (l v s : ℝ) : Measurable (tbNoShiftExp l v s) :=
  Real.continuous_exp.measurable.comp (measurable_const.mul
    ((measurable_snd.comp measurable_snd).add
      (measurable_const.mul (measurable_fst.comp measurable_snd))))

private lemma measurable_tbZeroInd : Measurable tbZeroInd :=
  (Measurable.of_discrete (f := fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0)).comp measurable_fst

private lemma aemeasurable_tbTriple
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (z : Fin k × Fin 2) :
    AEMeasurable (tbTriple M subAisle depth pickTime z) P :=
  (aemeasurable_subAisleCount h z).prodMk
    ((aemeasurable_furthestPickLoc h z).prodMk (aemeasurable_subAislePickTimeSum h z))

private lemma integrable_and_integral_tbProd
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s)
    (u : Finset (Fin k × Fin 2)) (φ : Fin k × Fin 2 → ℕ × ℝ × ℝ → ℝ)
    (hcases : ∀ z, φ z = tbFullExp l w_a v s ∨ φ z = tbNoShiftExp l v s ∨ φ z = tbZeroInd) :
    Integrable (fun ω ↦ ∏ z ∈ u, φ z (tbTriple M subAisle depth pickTime z ω)) P ∧
      ∫ ω, ∏ z ∈ u, φ z (tbTriple M subAisle depth pickTime z ω) ∂P =
        ∏ z ∈ u, ∫ ω, φ z (tbTriple M subAisle depth pickTime z ω) ∂P := by
  have _ : IsProbabilityMeasure P := h.isProb
  have hα : 0 ≤ l / v := div_nonneg hl hv.le
  let B : ℝ := max 1 (Real.exp (-s * (w_a / v)))
  have hB : 0 ≤ B := le_max_of_le_left zero_le_one
  have hφ : ∀ z, Measurable (φ z) := fun z ↦ by
    rcases hcases z with hz | hz | hz <;>
      [exact hz ▸ measurable_tbFullExp l w_a v s;
       exact hz ▸ measurable_tbNoShiftExp l v s;
       exact hz ▸ measurable_tbZeroInd]
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' (integrable_const (B ^ u.card))
      (Finset.aestronglyMeasurable_fun_prod u fun z _ ↦
        ((hφ z).comp_aemeasurable (aemeasurable_tbTriple h z)).aestronglyMeasurable) ?_
    filter_upwards [ae_forall_pickTime_nonneg h] with ω hp
    rw [norm_prod]
    have hprod_le : (∏ z ∈ u, ‖φ z (tbTriple M subAisle depth pickTime z ω)‖) ≤ ∏ _ ∈ u, B := by
      gcongr with z _
      rw [Real.norm_eq_abs]
      have hpz : 0 ≤ subAislePickTimeSum M subAisle pickTime z ω :=
        subAislePickTimeSum_nonneg fun r _ ↦ hp r
      have hdz : 0 ≤ (l / v) * furthestPickLoc M subAisle depth z ω :=
        mul_nonneg hα (furthestPickLoc_nonneg M subAisle depth z ω)
      rcases hcases z with hz | hz | hz
      · rw [hz]; dsimp [tbFullExp]; rw [abs_of_nonneg (Real.exp_nonneg _)]
        exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_right _ _)
      · rw [hz]; dsimp [tbNoShiftExp]; rw [abs_of_nonneg (Real.exp_nonneg _)]
        exact (Real.exp_le_one_iff.mpr (by nlinarith)).trans (le_max_left _ _)
      · rw [hz]; dsimp [tbZeroInd]; split_ifs
        · rw [abs_one]; exact le_max_left _ _
        · rw [abs_zero]; exact hB
    exact hprod_le.trans_eq (by simp)
  · let ψ : Fin k × Fin 2 → ℕ × ℝ × ℝ → ℝ := fun z t ↦ if z ∈ u then φ z t else 1
    have hψ : ∀ z, Measurable (ψ z) := fun z ↦ by
      by_cases hz : z ∈ u <;> simp [ψ, hz, hφ z, measurable_const]
    have hind := (iIndepFun_subAisleTriple h).comp ψ hψ
    have hmeas : ∀ z, AEStronglyMeasurable (ψ z ∘ tbTriple M subAisle depth pickTime z) P :=
      fun z ↦ ((hψ z).comp_aemeasurable (aemeasurable_tbTriple h z)).aestronglyMeasurable
    have hprod_eq (ω : Ω) : ∏ z ∈ u, φ z (tbTriple M subAisle depth pickTime z ω) =
        ∏ z : Fin k × Fin 2, (ψ z ∘ tbTriple M subAisle depth pickTime z) ω := by
      simp [ψ, Function.comp_apply, Finset.prod_ite_mem]
    simp_rw [hprod_eq]
    refine (hind.integral_fun_prod_eq_prod_integral hmeas).trans ?_
    rw [Finset.prod_congr rfl fun z _ ↦
      show ∫ ω, (ψ z ∘ tbTriple M subAisle depth pickTime z) ω ∂P =
        if z ∈ u then ∫ ω, φ z (tbTriple M subAisle depth pickTime z ω) ∂P else 1 by
          by_cases hz : z ∈ u <;> simp [ψ, hz]]
    simp [Finset.prod_ite_mem]

private lemma nullMeasurableSet_twoBlockFurthestAisle_pred
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (p : WithBot (Fin k) → Prop) :
    NullMeasurableSet {ω | p (furthestAisle (twoBlockAisleCount M subAisle) ω)} P := by
  let s : Set (Fin k → ℕ) := {f | p ((Finset.univ.filter (fun j : Fin k ↦ 0 < f j)).max)}
  rw [show {ω | p (furthestAisle (twoBlockAisleCount M subAisle) ω)} =
    (fun ω j ↦ twoBlockAisleCount M subAisle j ω) ⁻¹' s by ext ω; simp [s, furthestAisle_def]]
  exact (aemeasurable_pi_iff.mpr fun j ↦
    aemeasurable_twoBlockAisleCount h j).nullMeasurable MeasurableSet.of_discrete

private lemma integral_indicator_one_eq_measureReal_twoBlock
    {E : Set Ω} (hE : NullMeasurableSet E P) :
    ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real E := by
  rw [integral_indicator₀ hE, setIntegral_const, smul_eq_mul, mul_one]

private lemma prod_integral_zero_ind_tb
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (u : Finset (Fin k))
    (φ : Fin k × Fin 2 → ℕ × ℝ × ℝ → ℝ) (hφ0 : ∀ m ∈ u, ∀ b : Fin 2, φ (m, b) = tbZeroInd) :
    (∏ m ∈ u, ∏ b : Fin 2, ∫ ω, φ (m, b) (tbTriple M subAisle depth pickTime (m, b) ω) ∂P) =
      Real.exp (-lam * ∑ m ∈ u, (S.prob (m, 0) + S.prob (m, 1))) := by
  have _ : IsProbabilityMeasure P := h.isProb
  have hfac (m : Fin k) (hm : m ∈ u) :
      (∏ b : Fin 2, ∫ ω, φ (m, b) (tbTriple M subAisle depth pickTime (m, b) ω) ∂P) =
        Real.exp (-lam * (S.prob (m, 0) + S.prob (m, 1))) := by
    have hsub (b : Fin 2) : ∫ ω, φ (m, b) (tbTriple M subAisle depth pickTime (m, b) ω) ∂P =
        Real.exp (-(lam * S.prob (m, b))) := by
      have hnull : NullMeasurableSet {ω | subAisleCount M subAisle (m, b) ω = 0} P :=
        (aemeasurable_subAisleCount h (m, b)).nullMeasurable (measurableSet_singleton 0)
      rw [show (fun ω ↦ φ (m, b) (tbTriple M subAisle depth pickTime (m, b) ω)) =
          ({ω | subAisleCount M subAisle (m, b) ω = 0} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) by
            ext ω; rw [hφ0 m hm b, Set.indicator_apply]; rfl,
        integral_indicator_one_eq_measureReal_twoBlock hnull, prob_subAisleCount_eq_zero h (m, b)]
    rw [Fin.prod_univ_two, hsub 0, hsub 1, ← Real.exp_add]; congr 1; ring
  rw [Finset.prod_congr rfl hfac, ← Real.exp_sum, Finset.mul_sum]

private lemma rvLST_cond_mul_measureReal_twoBlock {X : Ω → ℝ} {E : Set Ω} [IsFiniteMeasure P]
    (hE : NullMeasurableSet E P) (hc : P E ≠ 0) (s : ℝ) :
    rvLST X (P[|E]) s * P.real E = ∫ ω, E.indicator (fun ω ↦ Real.exp (-s * X ω)) ω ∂P := by
  have hPreal : P.real E ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]; exact ⟨hc, measure_ne_top P E⟩
  rw [rvLST_def, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← integral_indicator₀ hE, inv_mul_eq_div, div_mul_cancel₀ _ hPreal]

private lemma one_sub_exp_neg_mul_ne_zero_iff_tb {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - Real.exp (-a * b) ≠ 0 ↔ 0 < a ∧ 0 < b := by
  refine ⟨fun hne ↦ ?_, fun ⟨ha_pos, hb_pos⟩ ↦ ?_⟩
  · have hmul : -a * b ≠ 0 := fun h0 ↦ hne (by rw [h0, Real.exp_zero, sub_self])
    exact ⟨lt_of_le_of_ne ha (fun h0 : 0 = a ↦ hmul (by simp [← h0])),
      lt_of_le_of_ne hb (fun h0 : 0 = b ↦ hmul (by simp [← h0]))⟩
  · have hexp_lt : Real.exp (-a * b) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith

end PrivateHelpers

/-! ### 2-block intermediate distributions, conditional LSTs, and Theorem 3.3 -/

section MainResults

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {lam : ℝ} {S : StoragePolicy (Fin k × Fin 2)} {μP : Measure ℝ}
  {M : Ω → ℕ} {subAisle : ℕ → Ω → Fin k × Fin 2} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}

/-- Unconditional Laplace-Stieltjes transform of the full-traversal sub-aisle time
$P_{i,j} + (l/v) A_{i,j} + w_a/v$, equal to `twoBlockSubAisleLST l w_a v lam S μP i j s`. -/
theorem rvLST_twoBlockFullSubAisleTime
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (i : Fin k) (j : Fin 2) {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s) :
    rvLST (fun ω ↦ subAislePickTimeSum M subAisle pickTime (i, j) ω +
        (l / v) * furthestPickLoc M subAisle depth (i, j) ω + w_a / v) P s =
      twoBlockSubAisleLST l w_a v lam S μP i j s := by
  have hα : 0 ≤ l / v := div_nonneg hl hv.le
  have hfun : (fun ω ↦ subAislePickTimeSum M subAisle pickTime (i, j) ω +
        (l / v) * furthestPickLoc M subAisle depth (i, j) ω + w_a / v) =
      fun ω ↦ if 1 ≤ subAisleCount M subAisle (i, j) ω then
        (l / v) * furthestPickLoc M subAisle depth (i, j) ω + (w_a / v) +
          subAislePickTimeSum M subAisle pickTime (i, j) ω
      else w_a / v := by
    ext ω
    by_cases hpos : 1 ≤ subAisleCount M subAisle (i, j) ω
    · simp only [hpos, ↓reduceIte]; ring
    · have h0 : subAisleCount M subAisle (i, j) ω = 0 := by omega
      simp [hpos, subAislePickTimeSum_of_subAisleCount_eq_zero h0,
        furthestPickLoc_of_subAisleCount_eq_zero h0]
  rw [hfun, rvLST_indicator_subAisleCount h (i, j) hα hs,
    twoBlockSubAisleLST_eq_subAisleLSTFormula]
  ring

private lemma rvLST_twoBlockSubAisleNoShift
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (i : Fin k) (j : Fin 2) {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s) :
    rvLST (fun ω ↦ subAislePickTimeSum M subAisle pickTime (i, j) ω +
        (l / v) * furthestPickLoc M subAisle depth (i, j) ω) P s =
      Real.exp (w_a * s / v) * twoBlockSubAisleLST l w_a v lam S μP i j s := by
  have hα : 0 ≤ l / v := div_nonneg hl hv.le
  have hcomm : (fun ω ↦ subAislePickTimeSum M subAisle pickTime (i, j) ω +
      (l / v) * furthestPickLoc M subAisle depth (i, j) ω) =
      fun ω ↦ (l / v) * furthestPickLoc M subAisle depth (i, j) ω +
        subAislePickTimeSum M subAisle pickTime (i, j) ω := by ext ω; ring
  rw [hcomm, rvLST_mul_furthestPickLoc_add_subAislePickTimeSum h (i, j) hα hs,
    subAisleLSTFormula_zero_shift_eq_exp_mul_twoBlock]

private lemma integral_lt_furthestAisle_twoBlock_exp
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (i : Fin k) {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s) :
    ∫ ω, ({ω | (i : WithBot (Fin k)) <
          furthestAisle (twoBlockAisleCount M subAisle) ω} : Set Ω).indicator
        (fun ω ↦ Real.exp (-s * twoBlockAisleTime l w_a v M subAisle depth pickTime i ω)) ω ∂P =
      (twoBlockSubAisleLST l w_a v lam S μP i 0 s *
        twoBlockSubAisleLST l w_a v lam S μP i 1 s) *
        (1 - Real.exp (-lam * ∑ m ∈ Finset.Ioi i, (S.prob (m, 0) + S.prob (m, 1)))) := by
  have _ : IsProbabilityMeasure P := h.isProb
  let E : Set Ω := {ω | (i : WithBot (Fin k)) < furthestAisle (twoBlockAisleCount M subAisle) ω}
  let u1 : Finset (Fin k × Fin 2) := ({i} : Finset (Fin k)) ×ˢ Finset.univ
  let u2 : Finset (Fin k × Fin 2) := (insert i (Finset.Ioi i)) ×ˢ Finset.univ
  let φ : Fin k × Fin 2 → ℕ × ℝ × ℝ → ℝ := fun z ↦
    if z.1 = i then tbFullExp l w_a v s else tbZeroInd
  have hφ_cases (z : Fin k × Fin 2) :
      φ z = tbFullExp l w_a v s ∨ φ z = tbNoShiftExp l v s ∨ φ z = tbZeroInd := by
    by_cases hzi : z.1 = i <;> [exact Or.inl (by simp [φ, hzi]);
      exact Or.inr (Or.inr (by simp [φ, hzi]))]
  have hind_pt (ω : Ω) : E.indicator
      (fun ω ↦ Real.exp (-s * twoBlockAisleTime l w_a v M subAisle depth pickTime i ω)) ω =
      (∏ z ∈ u1, φ z (tbTriple M subAisle depth pickTime z ω)) -
        (∏ z ∈ u2, φ z (tbTriple M subAisle depth pickTime z ω)) := by
    simp only [u1, u2, Finset.prod_product, Finset.prod_singleton,
      Finset.prod_insert Finset.notMem_Ioi_self]
    have hfac_i : (∏ b : Fin 2, φ (i, b) (tbTriple M subAisle depth pickTime (i, b) ω)) =
        Real.exp (-s * (tbAisleBase l v M subAisle depth pickTime i ω + 2 * w_a / v)) := by
      rw [Fin.prod_univ_two]; simp only [φ, tbFullExp, tbAisleBase, ↓reduceIte, ← Real.exp_add]
      congr 1; ring
    have hrest : (∏ m ∈ Finset.Ioi i, ∏ b : Fin 2,
        φ (m, b) (tbTriple M subAisle depth pickTime (m, b) ω)) =
        ∏ m ∈ Finset.Ioi i, if twoBlockAisleCount M subAisle m ω = 0 then (1 : ℝ) else 0 :=
      Finset.prod_congr rfl fun m hm ↦ by
        rw [Fin.prod_univ_two]; simp [φ, (Finset.mem_Ioi.mp hm).ne', tbZeroInd_pair_eq]
    rw [hfac_i, hrest]
    by_cases hω : ω ∈ E
    · have hlt : (i : WithBot (Fin k)) < furthestAisle (twoBlockAisleCount M subAisle) ω := hω
      obtain ⟨m, hm, hpos⟩ := (coe_lt_furthestAisle_iff i).mp hlt
      rw [Set.indicator_of_mem hω, Finset.prod_eq_zero (Finset.mem_Ioi.mpr hm)
          (f := fun m ↦ if twoBlockAisleCount M subAisle m ω = 0 then (1 : ℝ) else 0)
          (by simp [hpos.ne']),
        mul_zero, sub_zero, twoBlockAisleTime_def, ite_eq_left hlt]; rfl
    · have hall : ∀ m ∈ Finset.Ioi i, twoBlockAisleCount M subAisle m ω = 0 := by
        intro m hm; by_contra hm0
        exact hω ((coe_lt_furthestAisle_iff i).mpr
          ⟨m, Finset.mem_Ioi.mp hm, Nat.pos_of_ne_zero hm0⟩)
      rw [Set.indicator_of_notMem hω, Finset.prod_eq_one fun m hm ↦ by simp [hall m hm],
        mul_one, sub_self]
  have hp1 := integrable_and_integral_tbProd h hl hv hs u1 φ hφ_cases
  have hp2 := integrable_and_integral_tbProd h hl hv hs u2 φ hφ_cases
  have hint_ib (b : Fin 2) :
      ∫ ω, φ (i, b) (tbTriple M subAisle depth pickTime (i, b) ω) ∂P =
        twoBlockSubAisleLST l w_a v lam S μP i b s := by
    simp only [φ, tbFullExp, ↓reduceIte, ← rvLST_def]
    exact rvLST_twoBlockFullSubAisleTime h i b hl hv hs
  dsimp only [E] at hind_pt; simp_rw [hind_pt]
  rw [integral_sub hp1.1 hp2.1, hp1.2, hp2.2]
  simp only [u1, u2, Finset.prod_product, Finset.prod_singleton,
    Finset.prod_insert Finset.notMem_Ioi_self]
  rw [prod_integral_zero_ind_tb h (Finset.Ioi i) φ
      (fun m hm _ ↦ by simp [φ, (Finset.mem_Ioi.mp hm).ne']),
    Fin.prod_univ_two, hint_ib 0, hint_ib 1]
  ring

private lemma integral_twoBlock_eq_furthestAisle_exp
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (i : Fin k) (u_lt : Finset (Fin k)) (hu_lt : ∀ m ∈ u_lt, m < i)
    {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s) :
    let F : Ω → ℝ := ({ω | furthestAisle (twoBlockAisleCount M subAisle) ω = i} : Set Ω).indicator
      fun ω ↦ Real.exp (-s * ((∑ m ∈ u_lt,
        (tbAisleBase l v M subAisle depth pickTime m ω + 2 * w_a / v)) +
          tbAisleBase l v M subAisle depth pickTime i ω))
    Integrable F P ∧ ∫ ω, F ω ∂P =
      (Real.exp (2 * w_a * s / v) * twoBlockSubAisleLST l w_a v lam S μP i 0 s *
          twoBlockSubAisleLST l w_a v lam S μP i 1 s -
        Real.exp (-lam * (S.prob (i, 0) + S.prob (i, 1)))) *
      Real.exp (-lam * ∑ m ∈ Finset.Ioi i, (S.prob (m, 0) + S.prob (m, 1))) *
      ∏ m ∈ u_lt, (twoBlockSubAisleLST l w_a v lam S μP m 0 s *
        twoBlockSubAisleLST l w_a v lam S μP m 1 s) := by
  intro F; have _ : IsProbabilityMeasure P := h.isProb
  have hdisj : Disjoint u_lt (insert i (Finset.Ioi i)) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
      rcases Finset.mem_insert.mp hm2 with rfl | hm_gt
      · exact (hu_lt m hm1).ne rfl
      · exact not_lt_of_gt (Finset.mem_Ioi.mp hm_gt) (hu_lt m hm1)
  let u := (Finset.disjUnion u_lt (insert i (Finset.Ioi i)) hdisj) ×ˢ (Finset.univ : Finset (Fin 2))
  let φ₁ (z : Fin k × Fin 2) : ℕ × ℝ × ℝ → ℝ :=
    if z.1 ∈ u_lt then tbFullExp l w_a v s else if z.1 = i then tbNoShiftExp l v s else tbZeroInd
  let φ₂ (z : Fin k × Fin 2) : ℕ × ℝ × ℝ → ℝ :=
    if z.1 ∈ u_lt then tbFullExp l w_a v s else tbZeroInd
  have hφ₁_cases (z : Fin k × Fin 2) :
      φ₁ z = tbFullExp l w_a v s ∨ φ₁ z = tbNoShiftExp l v s ∨ φ₁ z = tbZeroInd := by
    by_cases h1 : z.1 ∈ u_lt
    · exact Or.inl (by simp [φ₁, h1])
    · by_cases h2 : z.1 = i
      · exact Or.inr (Or.inl (by simp [φ₁, h2, show i ∉ u_lt from h2 ▸ h1]))
      · exact Or.inr (Or.inr (by simp [φ₁, h1, h2]))
  have hφ₂_cases (z : Fin k × Fin 2) :
      φ₂ z = tbFullExp l w_a v s ∨ φ₂ z = tbNoShiftExp l v s ∨ φ₂ z = tbZeroInd := by
    by_cases h1 : z.1 ∈ u_lt <;> [exact Or.inl (by simp [φ₂, h1]);
      exact Or.inr (Or.inr (by simp [φ₂, h1]))]
  have hi_not_lt : i ∉ u_lt := fun hm ↦ (hu_lt i hm).ne rfl
  have hF_eq : F = fun ω ↦ (∏ z ∈ u, φ₁ z (tbTriple M subAisle depth pickTime z ω)) -
      (∏ z ∈ u, φ₂ z (tbTriple M subAisle depth pickTime z ω)) := by
    ext ω; simp only [u, Finset.prod_product, Finset.prod_disjUnion,
      Finset.prod_insert Finset.notMem_Ioi_self]
    have hp_lt1 : (∏ m ∈ u_lt, ∏ b : Fin 2, φ₁ (m, b) (tbTriple M subAisle depth pickTime (m, b) ω))
        = Real.exp (-s * ∑ m ∈ u_lt,
            (tbAisleBase l v M subAisle depth pickTime m ω + 2 * w_a / v)) := by
      rw [Finset.mul_sum, Real.exp_sum]; refine Finset.prod_congr rfl fun m hm ↦ ?_
      rw [Fin.prod_univ_two]
      simp only [φ₁, tbFullExp, tbAisleBase, hm, ↓reduceIte, ← Real.exp_add]; congr 1; ring
    have hp_lt2 : (∏ m ∈ u_lt, ∏ b : Fin 2, φ₂ (m, b) (tbTriple M subAisle depth pickTime (m, b) ω))
        = ∏ m ∈ u_lt, ∏ b : Fin 2, φ₁ (m, b) (tbTriple M subAisle depth pickTime (m, b) ω) :=
      Finset.prod_congr rfl fun m hm ↦ Finset.prod_congr rfl fun _ _ ↦ by simp [φ₁, φ₂, hm]
    have hp_gt1 : (∏ m ∈ Finset.Ioi i, ∏ b : Fin 2,
        φ₁ (m, b) (tbTriple M subAisle depth pickTime (m, b) ω)) =
        ∏ m ∈ Finset.Ioi i, if twoBlockAisleCount M subAisle m ω = 0 then (1 : ℝ) else 0 :=
      Finset.prod_congr rfl fun m hm ↦ by
        have hgt := Finset.mem_Ioi.mp hm
        rw [Fin.prod_univ_two]; simp [φ₁, show m ∉ u_lt from fun hmem ↦
          not_lt_of_gt hgt (hu_lt m hmem), hgt.ne', tbZeroInd_pair_eq]
    have hp_gt2 : (∏ m ∈ Finset.Ioi i, ∏ b : Fin 2,
        φ₂ (m, b) (tbTriple M subAisle depth pickTime (m, b) ω)) =
        ∏ m ∈ Finset.Ioi i, if twoBlockAisleCount M subAisle m ω = 0 then (1 : ℝ) else 0 :=
      Finset.prod_congr rfl fun m hm ↦ by
        rw [Fin.prod_univ_two]; simp [φ₂, show m ∉ u_lt from fun hmem ↦
          not_lt_of_gt (Finset.mem_Ioi.mp hm) (hu_lt m hmem), tbZeroInd_pair_eq]
    rw [hp_lt2, hp_lt1, hp_gt1, hp_gt2]
    by_cases hgt : ∀ m ∈ Finset.Ioi i, twoBlockAisleCount M subAisle m ω = 0
    · have hprod_gt : (∏ m ∈ Finset.Ioi i,
          if twoBlockAisleCount M subAisle m ω = 0 then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun m hm ↦ by simp [hgt m hm]
      rw [hprod_gt, mul_one, mul_one]
      have hi2 : (∏ b : Fin 2, φ₂ (i, b) (tbTriple M subAisle depth pickTime (i, b) ω)) =
          if twoBlockAisleCount M subAisle i ω = 0 then 1 else 0 := by
        rw [Fin.prod_univ_two]; simp [φ₂, hi_not_lt, tbZeroInd_pair_eq]
      rw [hi2, Fin.prod_univ_two]; simp only [φ₁, hi_not_lt, ↓reduceIte]
      by_cases hi0 : twoBlockAisleCount M subAisle i ω = 0
      · have hnot : furthestAisle (twoBlockAisleCount M subAisle) ω ≠ i := by
          simp [furthestAisle_eq_coe_iff, hi0]
        rw [show F ω = 0 from Set.indicator_of_notMem hnot _, ite_eq_left hi0]
        rw [twoBlockAisleCount_def, Nat.add_eq_zero_iff] at hi0
        simp [tbNoShiftExp,
          subAislePickTimeSum_of_subAisleCount_eq_zero hi0.1,
          subAislePickTimeSum_of_subAisleCount_eq_zero hi0.2,
          furthestPickLoc_of_subAisleCount_eq_zero hi0.1,
          furthestPickLoc_of_subAisleCount_eq_zero hi0.2]
      · have hmem : furthestAisle (twoBlockAisleCount M subAisle) ω = i :=
          (furthestAisle_eq_coe_iff i).mpr
            ⟨Nat.pos_of_ne_zero hi0, fun m hm ↦ hgt m (Finset.mem_Ioi.mpr hm)⟩
        rw [show F ω = _ from Set.indicator_of_mem hmem _, ite_eq_right hi0, mul_zero, sub_zero]
        simp only [tbNoShiftExp, tbAisleBase, ← Real.exp_add]; congr 1; ring
    · simp only [Finset.mem_Ioi, not_forall] at hgt; obtain ⟨m, hm, hm0⟩ := hgt
      have hprod0 := Finset.prod_eq_zero (Finset.mem_Ioi.mpr hm)
        (f := fun m ↦ if twoBlockAisleCount M subAisle m ω = 0 then (1 : ℝ) else 0) (by simp [hm0])
      have hnot : furthestAisle (twoBlockAisleCount M subAisle) ω ≠ i := by
        simp only [ne_eq, furthestAisle_eq_coe_iff, not_and_or, not_forall]
        exact Or.inr ⟨m, hm, hm0⟩
      rw [show F ω = 0 from Set.indicator_of_notMem hnot _, hprod0]; ring
  have hp1 := integrable_and_integral_tbProd h hl hv hs u φ₁ hφ₁_cases
  have hp2 := integrable_and_integral_tbProd h hl hv hs u φ₂ hφ₂_cases
  refine ⟨hF_eq ▸ hp1.1.sub hp2.1, ?_⟩
  rw [hF_eq, integral_sub hp1.1 hp2.1, hp1.2, hp2.2]
  simp only [u, Finset.prod_product, Finset.prod_disjUnion,
    Finset.prod_insert Finset.notMem_Ioi_self]
  have hIio₁ : (∏ m ∈ u_lt, ∏ b : Fin 2,
      ∫ ω, φ₁ (m, b) (tbTriple M subAisle depth pickTime (m, b) ω) ∂P) =
      ∏ m ∈ u_lt, (twoBlockSubAisleLST l w_a v lam S μP m 0 s *
        twoBlockSubAisleLST l w_a v lam S μP m 1 s) :=
    Finset.prod_congr rfl fun m hm ↦ by
      have hb (b : Fin 2) : ∫ ω, φ₁ (m, b) (tbTriple M subAisle depth pickTime (m, b) ω) ∂P =
          twoBlockSubAisleLST l w_a v lam S μP m b s := by
        simp only [φ₁, tbFullExp, hm, ↓reduceIte, ← rvLST_def]
        exact rvLST_twoBlockFullSubAisleTime h m b hl hv hs
      rw [Fin.prod_univ_two, hb 0, hb 1]
  have hIio₂ : (∏ m ∈ u_lt, ∏ b : Fin 2,
      ∫ ω, φ₂ (m, b) (tbTriple M subAisle depth pickTime (m, b) ω) ∂P) =
      ∏ m ∈ u_lt, (twoBlockSubAisleLST l w_a v lam S μP m 0 s *
        twoBlockSubAisleLST l w_a v lam S μP m 1 s) :=
    hIio₁ ▸ Finset.prod_congr rfl fun m hm ↦ Finset.prod_congr rfl fun _ _ ↦ by simp [φ₁, φ₂, hm]
  have hi₁ : (∏ b : Fin 2, ∫ ω, φ₁ (i, b) (tbTriple M subAisle depth pickTime (i, b) ω) ∂P) =
      Real.exp (2 * w_a * s / v) * twoBlockSubAisleLST l w_a v lam S μP i 0 s *
        twoBlockSubAisleLST l w_a v lam S μP i 1 s := by
    have hb (b : Fin 2) : ∫ ω, φ₁ (i, b) (tbTriple M subAisle depth pickTime (i, b) ω) ∂P =
        Real.exp (w_a * s / v) * twoBlockSubAisleLST l w_a v lam S μP i b s := by
      simp only [φ₁, tbNoShiftExp, hi_not_lt, ↓reduceIte, ← rvLST_def]
      exact rvLST_twoBlockSubAisleNoShift h i b hl hv hs
    rw [Fin.prod_univ_two, hb 0, hb 1, show Real.exp (w_a * s / v) *
        twoBlockSubAisleLST l w_a v lam S μP i 0 s *
        (Real.exp (w_a * s / v) * twoBlockSubAisleLST l w_a v lam S μP i 1 s) =
      (Real.exp (w_a * s / v) * Real.exp (w_a * s / v)) *
        twoBlockSubAisleLST l w_a v lam S μP i 0 s *
        twoBlockSubAisleLST l w_a v lam S μP i 1 s by ring, ← Real.exp_add]
    congr 3; ring
  have hi₂ : (∏ b : Fin 2, ∫ ω, φ₂ (i, b) (tbTriple M subAisle depth pickTime (i, b) ω) ∂P) =
      Real.exp (-lam * (S.prob (i, 0) + S.prob (i, 1))) := by
    simpa only [Finset.prod_singleton, Finset.sum_singleton] using
      prod_integral_zero_ind_tb h {i} φ₂ fun m hm _ ↦ by
        simp [φ₂, Finset.mem_singleton.mp hm, hi_not_lt]
  rw [hIio₁, hIio₂, hi₁, hi₂,
    prod_integral_zero_ind_tb h (Finset.Ioi i) φ₁ fun m hm _ ↦ by
      have hgt := Finset.mem_Ioi.mp hm
      simp [φ₁, show m ∉ u_lt from fun hmem ↦ not_lt_of_gt hgt (hu_lt m hmem), hgt.ne'],
    prod_integral_zero_ind_tb h (Finset.Ioi i) φ₂ fun m hm _ ↦ by
      simp [φ₂, show m ∉ u_lt from fun hmem ↦ not_lt_of_gt (Finset.mem_Ioi.mp hm) (hu_lt m hmem)]]
  ring

/-- Probability that full aisle `i` lies strictly to the left of the rightmost active aisle $k^+$
in a 2-block warehouse:
$\mathbb{P}(i < k^+) = 1 - \exp\bigl(-\lambda \sum_{m > i} (p_{m,1} + p_{m,2})\bigr)$. -/
theorem prob_lt_furthestAisle_twoBlock
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (i : Fin k) :
    P.real {ω | (i : WithBot (Fin k)) < furthestAisle (twoBlockAisleCount M subAisle) ω} =
      1 - Real.exp (-lam * ∑ m ∈ Finset.Ioi i, (S.prob (m, 0) + S.prob (m, 1))) := by
  have _ : IsProbabilityMeasure P := h.isProb
  have _ : IsProbabilityMeasure μP := h.isProb_pick
  have hE_null : NullMeasurableSet
      {ω | (i : WithBot (Fin k)) < furthestAisle (twoBlockAisleCount M subAisle) ω} P :=
    nullMeasurableSet_twoBlockFurthestAisle_pred h ((i : WithBot (Fin k)) < ·)
  have hmain := integral_lt_furthestAisle_twoBlock_exp h i
    (l := 0) (w_a := 0) (v := 1) (s := 0) le_rfl zero_lt_one le_rfl
  simp only [neg_zero, zero_mul, Real.exp_zero, twoBlockSubAisleLST_zero, one_mul] at hmain
  rw [← integral_indicator_one_eq_measureReal_twoBlock hE_null, hmain]

/-- Distribution of the rightmost active full aisle $k^+$ in a 2-block warehouse:
$$\mathbb{P}(k^+ = j)
  = \exp\Bigl(-\lambda \sum_{i > j} (p_{i,1} + p_{i,2})\Bigr)
    \bigl(1 - \exp(-\lambda (p_{j,1} + p_{j,2}))\bigr).$$ -/
theorem prob_furthestAisle_twoBlock
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (j : Fin k) :
    P.real {ω | furthestAisle (twoBlockAisleCount M subAisle) ω = j} =
      Real.exp (-lam * ∑ i ∈ Finset.Ioi j, (S.prob (i, 0) + S.prob (i, 1))) *
        (1 - Real.exp (-lam * (S.prob (j, 0) + S.prob (j, 1)))) := by
  have _ : IsProbabilityMeasure P := h.isProb
  have _ : IsProbabilityMeasure μP := h.isProb_pick
  have hEj_null : NullMeasurableSet {ω | furthestAisle (twoBlockAisleCount M subAisle) ω = j} P :=
    nullMeasurableSet_twoBlockFurthestAisle_pred h (· = j)
  have hmain := (integral_twoBlock_eq_furthestAisle_exp h j ∅ (by simp)
    (l := 0) (w_a := 0) (v := 1) (s := 0) le_rfl zero_lt_one le_rfl).2
  simp only [neg_zero, zero_mul, Real.exp_zero, Finset.prod_empty, mul_one, mul_zero, zero_div,
    twoBlockSubAisleLST_zero] at hmain
  rw [← integral_indicator_one_eq_measureReal_twoBlock hEj_null, hmain]; ring

/-- The conditioning event $\{i < k^+\}$ in a 2-block warehouse has nonzero probability iff
$\lambda > 0$ and some full aisle $m > i$ has $p_{m,1} + p_{m,2} > 0$. -/
theorem measure_lt_furthestAisle_twoBlock_ne_zero_iff
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (i : Fin k) :
    P {ω | (i : WithBot (Fin k)) < furthestAisle (twoBlockAisleCount M subAisle) ω} ≠ 0 ↔
      0 < lam ∧ ∃ m > i, 0 < S.prob (m, 0) + S.prob (m, 1) := by
  have _ : IsProbabilityMeasure P := h.isProb
  let E : Set Ω := {ω | (i : WithBot (Fin k)) < furthestAisle (twoBlockAisleCount M subAisle) ω}
  have hreal_iff : P E ≠ 0 ↔ P.real E ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]
    exact ⟨fun hc ↦ ⟨hc, measure_ne_top P E⟩, And.left⟩
  have hnn (m : Fin k) : 0 ≤ S.prob (m, 0) + S.prob (m, 1) :=
    add_nonneg (S.prob_nonneg (m, 0)) (S.prob_nonneg (m, 1))
  rw [hreal_iff, prob_lt_furthestAisle_twoBlock h i,
    one_sub_exp_neg_mul_ne_zero_iff_tb h.lam_nonneg (Finset.sum_nonneg fun m _ ↦ hnn m)]
  refine and_congr_right' ⟨fun hpos ↦ ?_, fun ⟨m, hm, hp⟩ ↦
    Finset.sum_pos' (fun x _ ↦ hnn x) ⟨m, Finset.mem_Ioi.mpr hm, hp⟩⟩
  obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  exact ⟨m, Finset.mem_Ioi.mp hm, lt_of_le_of_ne (hnn m) hne.symm⟩

/-- The conditioning event $\{k^+ = i\}$ in a 2-block warehouse has nonzero probability iff
$\lambda > 0$ and $p_{i,1} + p_{i,2} > 0$. -/
theorem measure_furthestAisle_twoBlock_eq_coe_ne_zero_iff
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (i : Fin k) :
    P {ω | furthestAisle (twoBlockAisleCount M subAisle) ω = i} ≠ 0 ↔
      0 < lam ∧ 0 < S.prob (i, 0) + S.prob (i, 1) := by
  have _ : IsProbabilityMeasure P := h.isProb
  let E : Set Ω := {ω | furthestAisle (twoBlockAisleCount M subAisle) ω = i}
  have hreal_iff : P E ≠ 0 ↔ P.real E ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]
    exact ⟨fun hc ↦ ⟨hc, measure_ne_top P E⟩, And.left⟩
  rw [hreal_iff, prob_furthestAisle_twoBlock h i,
    mul_ne_zero_iff, and_iff_right (Real.exp_pos _).ne',
    one_sub_exp_neg_mul_ne_zero_iff_tb h.lam_nonneg
      (add_nonneg (S.prob_nonneg (i, 0)) (S.prob_nonneg (i, 1)))]

/-- Conditional Laplace-Stieltjes transform of `twoBlockAisleTime` given $\{i < k^+\}$:
$\mathbb{E}[\exp(-s T_i) \mid k^+ > i] = \psi_{T_{i,1}}(s) \psi_{T_{i,2}}(s)$. -/
theorem condLST_twoBlockAisleTime_of_lt_furthestAisle
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (i : Fin k) {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s)
    (hc : P {ω | (i : WithBot (Fin k)) < furthestAisle (twoBlockAisleCount M subAisle) ω} ≠ 0) :
    rvLST (twoBlockAisleTime l w_a v M subAisle depth pickTime i)
        (P[|{ω | (i : WithBot (Fin k)) < furthestAisle (twoBlockAisleCount M subAisle) ω}]) s =
      twoBlockSubAisleLST l w_a v lam S μP i 0 s *
        twoBlockSubAisleLST l w_a v lam S μP i 1 s := by
  have _ : IsProbabilityMeasure P := h.isProb
  let E : Set Ω := {ω | (i : WithBot (Fin k)) < furthestAisle (twoBlockAisleCount M subAisle) ω}
  have hE_null : NullMeasurableSet E P :=
    nullMeasurableSet_twoBlockFurthestAisle_pred h ((i : WithBot (Fin k)) < ·)
  have hPreal_ne : P.real E ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]; exact ⟨hc, measure_ne_top P E⟩
  have hnum : ∫ ω, E.indicator
      (fun ω ↦ Real.exp (-s * twoBlockAisleTime l w_a v M subAisle depth pickTime i ω)) ω ∂P =
      (twoBlockSubAisleLST l w_a v lam S μP i 0 s *
        twoBlockSubAisleLST l w_a v lam S μP i 1 s) * P.real E := by
    dsimp only [E]
    rw [integral_lt_furthestAisle_twoBlock_exp h i hl hv hs,
      prob_lt_furthestAisle_twoBlock h i]
  exact mul_right_cancel₀ hPreal_ne
    ((rvLST_cond_mul_measureReal_twoBlock hE_null hc s).trans hnum)

/-- Conditional LST of `twoBlockAisleTime` given $\{k^+ = i\}$. -/
theorem condLST_twoBlockAisleTime_of_eq_furthestAisle
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (i : Fin k) {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s)
    (hc : P {ω | furthestAisle (twoBlockAisleCount M subAisle) ω = i} ≠ 0) :
    rvLST (twoBlockAisleTime l w_a v M subAisle depth pickTime i)
        (P[|{ω | furthestAisle (twoBlockAisleCount M subAisle) ω = i}]) s =
      (Real.exp (2 * w_a * s / v) * twoBlockSubAisleLST l w_a v lam S μP i 0 s *
          twoBlockSubAisleLST l w_a v lam S μP i 1 s -
        Real.exp (-lam * (S.prob (i, 0) + S.prob (i, 1)))) /
        (1 - Real.exp (-lam * (S.prob (i, 0) + S.prob (i, 1)))) := by
  have _ : IsProbabilityMeasure P := h.isProb
  let E : Set Ω := {ω | furthestAisle (twoBlockAisleCount M subAisle) ω = i}
  have hE_null : NullMeasurableSet E P :=
    nullMeasurableSet_twoBlockFurthestAisle_pred h (· = i)
  have hPreal_ne : P.real E ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]; exact ⟨hc, measure_ne_top P E⟩
  have hprob_eq := prob_furthestAisle_twoBlock h i
  have hden_ne : 1 - Real.exp (-lam * (S.prob (i, 0) + S.prob (i, 1))) ≠ 0 :=
    right_ne_zero_of_mul (hprob_eq ▸ hPreal_ne)
  have hind_eq : E.indicator
      (fun ω ↦ Real.exp (-s * twoBlockAisleTime l w_a v M subAisle depth pickTime i ω)) =
      E.indicator fun ω ↦ Real.exp (-s * ((∑ m ∈ (∅ : Finset (Fin k)),
        (tbAisleBase l v M subAisle depth pickTime m ω + 2 * w_a / v)) +
          tbAisleBase l v M subAisle depth pickTime i ω)) := by
    ext ω; by_cases hω : ω ∈ E
    · have heq_fa : furthestAisle (twoBlockAisleCount M subAisle) ω = i := hω
      have hnot_lt : ¬ ((i : WithBot (Fin k)) <
          furthestAisle (twoBlockAisleCount M subAisle) ω) := by rw [heq_fa]; exact lt_irrefl _
      rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Finset.sum_empty, zero_add,
        twoBlockAisleTime_def, ite_eq_right hnot_lt, add_zero]; rfl
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  have hnum : ∫ ω, E.indicator
      (fun ω ↦ Real.exp (-s * twoBlockAisleTime l w_a v M subAisle depth pickTime i ω)) ω ∂P =
      (Real.exp (2 * w_a * s / v) * twoBlockSubAisleLST l w_a v lam S μP i 0 s *
          twoBlockSubAisleLST l w_a v lam S μP i 1 s -
        Real.exp (-lam * (S.prob (i, 0) + S.prob (i, 1)))) *
        Real.exp (-lam * ∑ m ∈ Finset.Ioi i, (S.prob (m, 0) + S.prob (m, 1))) := by
    rw [show (fun ω ↦ E.indicator _ ω) = _ from hind_eq]
    simpa only [Finset.prod_empty, mul_one] using
      (integral_twoBlock_eq_furthestAisle_exp h i ∅ (by simp) (w_a := w_a) hl hv hs).2
  have hmul_raw := (rvLST_cond_mul_measureReal_twoBlock hE_null hc s).trans hnum
  rw [show P.real E = Real.exp (-lam * ∑ m ∈ Finset.Ioi i, (S.prob (m, 0) + S.prob (m, 1))) *
      (1 - Real.exp (-lam * (S.prob (i, 0) + S.prob (i, 1)))) from hprob_eq] at hmul_raw
  refine eq_div_of_mul_eq hden_ne (mul_left_cancel₀
    (Real.exp_pos (-lam * ∑ m ∈ Finset.Ioi i, (S.prob (m, 0) + S.prob (m, 1)))).ne' (by linarith))

/-- Conditional LST relation in a 2-block warehouse when $\{k^+ = i\}$ and $\{i < k^+\}$ hold
with positive probability. -/
theorem condLST_twoBlockAisleTime_of_eq_furthestAisle_eq_cond_lt
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (i : Fin k) {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s)
    (hc : P {ω | furthestAisle (twoBlockAisleCount M subAisle) ω = i} ≠ 0)
    (hc_lt : P {ω | (i : WithBot (Fin k)) < furthestAisle (twoBlockAisleCount M subAisle) ω} ≠ 0) :
    rvLST (twoBlockAisleTime l w_a v M subAisle depth pickTime i)
        (P[|{ω | furthestAisle (twoBlockAisleCount M subAisle) ω = i}]) s =
      (Real.exp (2 * w_a * s / v) * rvLST (twoBlockAisleTime l w_a v M subAisle depth pickTime i)
          (P[|{ω | (i : WithBot (Fin k)) < furthestAisle (twoBlockAisleCount M subAisle) ω}]) s -
        Real.exp (-lam * (S.prob (i, 0) + S.prob (i, 1)))) /
        (1 - Real.exp (-lam * (S.prob (i, 0) + S.prob (i, 1)))) := by
  rw [condLST_twoBlockAisleTime_of_eq_furthestAisle h i hl hv hs hc,
    condLST_twoBlockAisleTime_of_lt_furthestAisle h i hl hv hs hc_lt, ← mul_assoc]

/-! ### Theorem 3.3: Total order picking time LST in a 2-block warehouse -/

/-- Exact Laplace-Stieltjes transform of the total order picking time in a 2-block warehouse under
return routing (Theorem 3.3, ). -/
theorem lst_twoBlockTotalTime
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s) :
    rvLST (twoBlockTotalTime l w_a v M subAisle depth pickTime) P s =
      Real.exp (-lam) + ∑ i : Fin k,
        (Real.exp (2 * w_a * s / v) * twoBlockSubAisleLST l w_a v lam S μP i 0 s *
            twoBlockSubAisleLST l w_a v lam S μP i 1 s -
          Real.exp (-lam * (S.prob (i, 0) + S.prob (i, 1)))) *
        Real.exp (-lam * ∑ m ∈ Finset.Ioi i, (S.prob (m, 0) + S.prob (m, 1))) *
        ∏ m ∈ Finset.Iio i, (twoBlockSubAisleLST l w_a v lam S μP m 0 s *
          twoBlockSubAisleLST l w_a v lam S μP m 1 s) := by
  have _ : IsProbabilityMeasure P := h.isProb
  let Ebot : Set Ω := {ω | furthestAisle (twoBlockAisleCount M subAisle) ω = ⊥}
  let F (i : Fin k) : Ω → ℝ :=
    ({ω | furthestAisle (twoBlockAisleCount M subAisle) ω = i} : Set Ω).indicator fun ω ↦
      Real.exp (-s * ((∑ m ∈ Finset.Iio i,
        (tbAisleBase l v M subAisle depth pickTime m ω + 2 * w_a / v)) +
          tbAisleBase l v M subAisle depth pickTime i ω))
  have hF_ind (i : Fin k) (ω : Ω) :
      ({ω | furthestAisle (twoBlockAisleCount M subAisle) ω = i} : Set Ω).indicator
        (fun ω ↦ Real.exp (-s * twoBlockTotalTime l w_a v M subAisle depth pickTime ω)) ω =
        F i ω := by
    by_cases hω : furthestAisle (twoBlockAisleCount M subAisle) ω = i
    · rw [Set.indicator_of_mem hω, show F i ω = _ from Set.indicator_of_mem hω _,
        twoBlockTotalTime_of_furthestAisle_eq_coe hω]
      have hsum_eq : ∑ m ∈ Finset.Iio i, twoBlockAisleTime l w_a v M subAisle depth pickTime m ω =
          ∑ m ∈ Finset.Iio i, (tbAisleBase l v M subAisle depth pickTime m ω + 2 * w_a / v) :=
        Finset.sum_congr rfl fun m hm ↦ by
          rw [twoBlockAisleTime_def, ite_eq_left (hω ▸ WithBot.coe_lt_coe.mpr
            (Finset.mem_Iio.mp hm))]; rfl
      have hnot_lt : ¬ ((i : WithBot (Fin k)) <
          furthestAisle (twoBlockAisleCount M subAisle) ω) := by rw [hω]; exact lt_irrefl _
      rw [hsum_eq, twoBlockAisleTime_def, ite_eq_right hnot_lt, add_zero]; rfl
    · rw [Set.indicator_of_notMem hω, show F i ω = 0 from Set.indicator_of_notMem hω _]
  have hdecomp (ω : Ω) : Real.exp (-s * twoBlockTotalTime l w_a v M subAisle depth pickTime ω) =
      Ebot.indicator (fun _ ↦ (1 : ℝ)) ω + ∑ i : Fin k, F i ω := by
    simp_rw [← hF_ind]
    cases hmax : furthestAisle (twoBlockAisleCount M subAisle) ω with
    | bot =>
      have hT0 := twoBlockTotalTime_of_furthestAisle_eq_bot
        (l := l) (w_a := w_a) (v := v) (depth := depth) (pickTime := pickTime) hmax
      have hsum0 : (∑ i : Fin k, ({ω | furthestAisle (twoBlockAisleCount M subAisle) ω =
          (i : WithBot (Fin k))} : Set Ω).indicator
            (fun ω ↦ Real.exp (-s * twoBlockTotalTime l w_a v M subAisle depth pickTime ω)) ω) =
          0 := Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
        (fun hmem : furthestAisle (twoBlockAisleCount M subAisle) ω = i ↦
          nomatch hmax.symm.trans hmem) _
      rw [hT0, mul_zero, Real.exp_zero, Set.indicator_of_mem (show ω ∈ Ebot from hmax), hsum0,
        add_zero]
    | coe j =>
      have hnot_bot : ω ∉ Ebot := fun hmem : furthestAisle (twoBlockAisleCount M subAisle) ω = ⊥ ↦
        nomatch hmax.symm.trans hmem
      rw [Set.indicator_of_notMem hnot_bot, zero_add,
        Finset.sum_eq_single j (fun i _ hij ↦ Set.indicator_of_notMem
          (fun hmem : furthestAisle (twoBlockAisleCount M subAisle) ω = i ↦
            hij (WithBot.coe_inj.mp (hmem.symm.trans hmax))) _)
          (fun hj ↦ absurd (Finset.mem_univ j) hj), Set.indicator_of_mem hmax]
  have hEbot_null : NullMeasurableSet Ebot P :=
    nullMeasurableSet_twoBlockFurthestAisle_pred h (· = ⊥)
  have hF_main (i : Fin k) := integral_twoBlock_eq_furthestAisle_exp h
    i (Finset.Iio i) (fun _ hm ↦ Finset.mem_Iio.mp hm) (l := l) (w_a := w_a) (v := v) (s := s)
    hl hv hs
  rw [rvLST_def]; simp_rw [hdecomp]
  rw [integral_add ((integrable_const 1).indicator₀ hEbot_null)
      (integrable_finsetSum Finset.univ fun i _ ↦ (hF_main i).1),
    integral_indicator_one_eq_measureReal_twoBlock hEbot_null,
    show Ebot = {ω | M ω = 0} by
      ext ω; exact furthestAisle_twoBlockAisleCount_eq_bot_iff M subAisle ω,
    prob_orderSize_eq_zero h,
    integral_finsetSum Finset.univ fun i _ ↦ (hF_main i).1]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hF_main i).2

end MainResults

end Papers.arxiv_2207_12695
