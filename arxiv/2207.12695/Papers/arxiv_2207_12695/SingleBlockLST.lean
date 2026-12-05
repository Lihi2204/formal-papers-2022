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
# Single-Block Warehouse Order Picking Time Laplace-Stieltjes Transform

This module formalizes the single-block warehouse return-routing analysis from Section 3.1 of
Engels, Adan, Boxma, and Resing, *Exact results for the order picking time distribution under
return routing*: the per-aisle Laplace-Stieltjes transform component $\psi_{T_i}(s)$, the
distribution of the rightmost active aisle $k^+$, the conditional aisle-time Laplace-Stieltjes
transforms given $\{k^+ > i\}$ and $\{k^+ = i\}$ (Lemma 3.1), the unconditional total order
picking time Laplace-Stieltjes transform (Theorem 3.2), and the general first-moment formula.

## Main declarations

* `Papers.arxiv_2207_12695.singleBlockAisleSubLST`,
  `Papers.arxiv_2207_12695.rvLST_singleBlockFullAisleTime`: per-aisle transform component
  $\psi_{T_i}(s)$ and full-traversal single-aisle LST.
* `Papers.arxiv_2207_12695.prob_furthestAisle_singleBlock`,
  `Papers.arxiv_2207_12695.prob_lt_furthestAisle_singleBlock`,
  `Papers.arxiv_2207_12695.measure_lt_furthestAisle_ne_zero_iff`,
  `Papers.arxiv_2207_12695.measure_furthestAisle_eq_coe_ne_zero_iff`: distribution and
  support of the rightmost active aisle $k^+$.
* `Papers.arxiv_2207_12695.condLST_singleBlockAisleTime_of_lt_furthestAisle`,
  `Papers.arxiv_2207_12695.condLST_singleBlockAisleTime_of_eq_furthestAisle`,
  `Papers.arxiv_2207_12695.condLST_singleBlockAisleTime_of_eq_furthestAisle_eq_cond_lt`:
  conditional LSTs of $T_i$ given $\{k^+ > i\}$ and $\{k^+ = i\}$.
* `Papers.arxiv_2207_12695.lst_singleBlockTotalTime`: total order picking time LST.
* `Papers.arxiv_2207_12695.integrable_singleBlockTotalTime`,
  `Papers.arxiv_2207_12695.integral_singleBlockTotalTime`: integrability and exact expected
  total order picking time $\mathbb{E}[T]$.

## Source correspondence

* Lemma 3.1: , , ,
  . Theorem 3.2: , .

## Formalization Notes

None.
-/

public section

open Function MeasureTheory Measure Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2207_12695

/-! ### Per-aisle Laplace-Stieltjes transform component $\psi_{T_i}(s)$ -/

section SubLST

/-- Per-aisle Laplace-Stieltjes transform component $\psi_{T_i}(s)$ in a single-block warehouse
under return routing. -/
noncomputable def singleBlockAisleSubLST {k : ℕ} (l w_a v lam : ℝ)
    (S : StoragePolicy (Fin k)) (μP : Measure ℝ) (i : Fin k) (s : ℝ) : ℝ :=
  Real.exp (-lam * S.prob i - 2 * w_a * s / v) *
    (Real.exp (lam * S.prob i * laplaceStieltjes μP s - 2 * l * s / v) +
      (2 * l * s / v) * ∫ x in (0 : ℝ)..1,
        Real.exp (-(2 * l * s / v) * x +
          lam * S.prob i * laplaceStieltjes μP s * S.locCDF i x))

theorem singleBlockAisleSubLST_def {k : ℕ} (l w_a v lam : ℝ)
    (S : StoragePolicy (Fin k)) (μP : Measure ℝ) (i : Fin k) (s : ℝ) :
    singleBlockAisleSubLST l w_a v lam S μP i s =
      Real.exp (-lam * S.prob i - 2 * w_a * s / v) *
        (Real.exp (lam * S.prob i * laplaceStieltjes μP s - 2 * l * s / v) +
          (2 * l * s / v) * ∫ x in (0 : ℝ)..1,
            Real.exp (-(2 * l * s / v) * x +
              lam * S.prob i * laplaceStieltjes μP s * S.locCDF i x)) := by rfl

/-- `singleBlockAisleSubLST` is an instance of `subAisleLSTFormula` with rate $\lambda p_i$,
within-aisle travel scale $2l/v$, and cross-aisle travel shift $2w_a/v$. -/
theorem singleBlockAisleSubLST_eq_subAisleLSTFormula {k : ℕ} (l w_a v lam : ℝ)
    (S : StoragePolicy (Fin k)) (μP : Measure ℝ) (i : Fin k) (s : ℝ) :
    singleBlockAisleSubLST l w_a v lam S μP i s =
      subAisleLSTFormula (lam * S.prob i) (2 * l / v) (2 * w_a / v) (S.locCDF i) μP s := by
  rw [singleBlockAisleSubLST_def, subAisleLSTFormula_def]
  have h1 : -lam * S.prob i - 2 * w_a * s / v = -(lam * S.prob i) - 2 * w_a / v * s := by ring
  have h2 : lam * S.prob i * laplaceStieltjes μP s - 2 * l * s / v =
      lam * S.prob i * laplaceStieltjes μP s - 2 * l / v * s := by ring
  have h3 : 2 * l * s / v = 2 * l / v * s := by ring
  rw [h1, h2, h3]

/-- At `s = 0`, `singleBlockAisleSubLST l w_a v lam S μP i 0 = 1`. -/
@[simp, grind =]
theorem singleBlockAisleSubLST_zero {k : ℕ} (l w_a v lam : ℝ)
    (S : StoragePolicy (Fin k)) (μP : Measure ℝ) [IsProbabilityMeasure μP] (i : Fin k) :
    singleBlockAisleSubLST l w_a v lam S μP i 0 = 1 := by
  rw [singleBlockAisleSubLST_eq_subAisleLSTFormula, subAisleLSTFormula_zero]

private lemma subAisleLSTFormula_zero_shift_eq_exp_mul_singleBlock {k : ℕ}
    (l w_a v lam : ℝ) (S : StoragePolicy (Fin k)) (μP : Measure ℝ) (i : Fin k) (s : ℝ) :
    subAisleLSTFormula (lam * S.prob i) (2 * l / v) 0 (S.locCDF i) μP s =
      Real.exp (2 * w_a * s / v) * singleBlockAisleSubLST l w_a v lam S μP i s := by
  rw [singleBlockAisleSubLST_eq_subAisleLSTFormula, subAisleLSTFormula_def, subAisleLSTFormula_def,
    ← mul_assoc, ← Real.exp_add]
  congr 2; ring

end SubLST

/-! ### Private independence and conditional-expectation helpers -/

section PrivateHelpers

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {lam : ℝ} {S : StoragePolicy (Fin k)} {μP : Measure ℝ}
  {M : Ω → ℕ} {aisle : ℕ → Ω → Fin k} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}

private abbrev sbTriple (M : Ω → ℕ) (aisle : ℕ → Ω → Fin k) (depth pickTime : ℕ → Ω → ℝ)
    (i : Fin k) (ω : Ω) : ℕ × ℝ × ℝ :=
  (subAisleCount M aisle i ω, furthestPickLoc M aisle depth i ω,
    subAislePickTimeSum M aisle pickTime i ω)

private noncomputable def sbAisleBase (l v : ℝ) (M : Ω → ℕ) (aisle : ℕ → Ω → Fin k)
    (depth pickTime : ℕ → Ω → ℝ) (i : Fin k) (ω : Ω) : ℝ :=
  subAislePickTimeSum M aisle pickTime i ω + (2 * l / v) * furthestPickLoc M aisle depth i ω

private noncomputable def sbFullExp (l w_a v s : ℝ) (t : ℕ × ℝ × ℝ) : ℝ :=
  Real.exp (-s * (t.2.2 + (2 * l / v) * t.2.1 + 2 * w_a / v))

private noncomputable def sbPosExp (l v s : ℝ) (t : ℕ × ℝ × ℝ) : ℝ :=
  if 0 < t.1 then Real.exp (-s * (t.2.2 + (2 * l / v) * t.2.1)) else 0

private def sbZeroInd (t : ℕ × ℝ × ℝ) : ℝ := if t.1 = 0 then 1 else 0

private lemma measurable_sbFullExp (l w_a v s : ℝ) : Measurable (sbFullExp l w_a v s) :=
  Real.continuous_exp.measurable.comp (measurable_const.mul
    (((measurable_snd.comp measurable_snd).add
      (measurable_const.mul (measurable_fst.comp measurable_snd))).add measurable_const))

private lemma measurable_sbPosExp (l v s : ℝ) : Measurable (sbPosExp l v s) :=
  Measurable.ite ((measurableSet_Ioi (a := 0)).preimage measurable_fst)
    (Real.continuous_exp.measurable.comp (measurable_const.mul
      ((measurable_snd.comp measurable_snd).add
        (measurable_const.mul (measurable_fst.comp measurable_snd)))))
    measurable_const

private lemma measurable_sbZeroInd : Measurable sbZeroInd :=
  (Measurable.of_discrete (f := fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0)).comp measurable_fst

private lemma aemeasurable_sbTriple
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P) (i : Fin k) :
    AEMeasurable (sbTriple M aisle depth pickTime i) P :=
  (aemeasurable_subAisleCount h i).prodMk
    ((aemeasurable_furthestPickLoc h i).prodMk (aemeasurable_subAislePickTimeSum h i))

private lemma integrable_and_integral_sbProd
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P)
    {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s)
    (u : Finset (Fin k)) (φ : Fin k → ℕ × ℝ × ℝ → ℝ)
    (hcases : ∀ m, φ m = sbFullExp l w_a v s ∨ φ m = sbPosExp l v s ∨ φ m = sbZeroInd) :
    Integrable (fun ω ↦ ∏ m ∈ u, φ m (sbTriple M aisle depth pickTime m ω)) P ∧
      ∫ ω, ∏ m ∈ u, φ m (sbTriple M aisle depth pickTime m ω) ∂P =
        ∏ m ∈ u, ∫ ω, φ m (sbTriple M aisle depth pickTime m ω) ∂P := by
  have _ : IsProbabilityMeasure P := h.isProb
  have hα : 0 ≤ 2 * l / v := div_nonneg (mul_nonneg zero_le_two hl) hv.le
  let B : ℝ := max 1 (Real.exp (-s * (2 * w_a / v)))
  have hB : 0 ≤ B := le_max_of_le_left zero_le_one
  have hφ : ∀ m, Measurable (φ m) := fun m ↦ by
    rcases hcases m with hm | hm | hm <;>
      [exact hm ▸ measurable_sbFullExp l w_a v s;
       exact hm ▸ measurable_sbPosExp l v s;
       exact hm ▸ measurable_sbZeroInd]
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' (integrable_const (B ^ u.card))
      (Finset.aestronglyMeasurable_fun_prod u fun m _ ↦
        ((hφ m).comp_aemeasurable (aemeasurable_sbTriple h m)).aestronglyMeasurable) ?_
    filter_upwards [ae_forall_pickTime_nonneg h] with ω hp
    rw [norm_prod]
    have hprod_le : (∏ m ∈ u, ‖φ m (sbTriple M aisle depth pickTime m ω)‖) ≤ ∏ _ ∈ u, B := by
      gcongr with m _
      rw [Real.norm_eq_abs]
      have hpm : 0 ≤ subAislePickTimeSum M aisle pickTime m ω :=
        subAislePickTimeSum_nonneg fun r _ ↦ hp r
      have hdm : 0 ≤ (2 * l / v) * furthestPickLoc M aisle depth m ω :=
        mul_nonneg hα (furthestPickLoc_nonneg M aisle depth m ω)
      rcases hcases m with hm | hm | hm
      · rw [hm]; dsimp [sbFullExp]; rw [abs_of_nonneg (Real.exp_nonneg _)]
        exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_right _ _)
      · rw [hm]; dsimp [sbPosExp]; split_ifs
        · rw [abs_of_nonneg (Real.exp_nonneg _)]
          exact (Real.exp_le_one_iff.mpr (by nlinarith)).trans (le_max_left _ _)
        · rw [abs_zero]; exact hB
      · rw [hm]; dsimp [sbZeroInd]; split_ifs
        · rw [abs_one]; exact le_max_left _ _
        · rw [abs_zero]; exact hB
    exact hprod_le.trans_eq (by simp)
  · let ψ : Fin k → ℕ × ℝ × ℝ → ℝ := fun i t ↦ if i ∈ u then φ i t else 1
    have hψ : ∀ i, Measurable (ψ i) := fun i ↦ by
      by_cases hi : i ∈ u <;> simp [ψ, hi, hφ i, measurable_const]
    have hind := (iIndepFun_subAisleTriple h).comp ψ hψ
    have hmeas : ∀ i, AEStronglyMeasurable (ψ i ∘ sbTriple M aisle depth pickTime i) P := fun i ↦
      ((hψ i).comp_aemeasurable (aemeasurable_sbTriple h i)).aestronglyMeasurable
    have hprod_eq (ω : Ω) : ∏ i ∈ u, φ i (sbTriple M aisle depth pickTime i ω) =
        ∏ i : Fin k, (ψ i ∘ sbTriple M aisle depth pickTime i) ω := by
      simp [ψ, Function.comp_apply, Finset.prod_ite_mem]
    simp_rw [hprod_eq]
    refine (hind.integral_fun_prod_eq_prod_integral hmeas).trans ?_
    calc
      (∏ i : Fin k, ∫ ω, ψ i (sbTriple M aisle depth pickTime i ω) ∂P)
        = ∏ i : Fin k, if i ∈ u then ∫ ω, φ i (sbTriple M aisle depth pickTime i ω) ∂P else 1 :=
          Finset.prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ u <;> simp [ψ, hi]
      _ = ∏ i ∈ u, ∫ ω, φ i (sbTriple M aisle depth pickTime i ω) ∂P := by
          simp [Finset.prod_ite_mem]

private lemma nullMeasurableSet_furthestAisle_pred
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P) (p : WithBot (Fin k) → Prop) :
    NullMeasurableSet {ω | p (furthestAisle (subAisleCount M aisle) ω)} P := by
  let s : Set (Fin k → ℕ) := {f | p ((Finset.univ.filter (fun j : Fin k ↦ 0 < f j)).max)}
  have heq : {ω | p (furthestAisle (subAisleCount M aisle) ω)} =
      (fun ω j ↦ subAisleCount M aisle j ω) ⁻¹' s := by ext ω; simp [s, furthestAisle_def]
  rw [heq]
  exact (aemeasurable_pi_iff.mpr fun j ↦
    aemeasurable_subAisleCount h j).nullMeasurable MeasurableSet.of_discrete

private lemma integral_indicator_one_eq_measureReal
    {E : Set Ω} (hE : NullMeasurableSet E P) :
    ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real E := by
  rw [integral_indicator₀ hE, setIntegral_const, smul_eq_mul, mul_one]

private lemma prod_integral_zero_ind_sb
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P)
    (u : Finset (Fin k)) (φ : Fin k → ℕ × ℝ × ℝ → ℝ) (hφ0 : ∀ m ∈ u, φ m = sbZeroInd) :
    (∏ m ∈ u, ∫ ω, φ m (sbTriple M aisle depth pickTime m ω) ∂P) =
      Real.exp (-lam * ∑ m ∈ u, S.prob m) := by
  have _ : IsProbabilityMeasure P := h.isProb
  have hterm (m : Fin k) (hm : m ∈ u) :
      ∫ ω, φ m (sbTriple M aisle depth pickTime m ω) ∂P = Real.exp (-(lam * S.prob m)) := by
    have hnull : NullMeasurableSet {ω | subAisleCount M aisle m ω = 0} P :=
      (aemeasurable_subAisleCount h m).nullMeasurable (measurableSet_singleton 0)
    have hind : (fun ω ↦ φ m (sbTriple M aisle depth pickTime m ω)) =
        ({ω | subAisleCount M aisle m ω = 0} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; rw [hφ0 m hm, Set.indicator_apply]; rfl
    rw [hind, integral_indicator_one_eq_measureReal hnull, prob_subAisleCount_eq_zero h m]
  rw [Finset.prod_congr rfl hterm, ← Real.exp_sum]; congr 1; simp [Finset.mul_sum]

private lemma rvLST_cond_mul_measureReal
    {X : Ω → ℝ} {E : Set Ω} [IsFiniteMeasure P] (hE : NullMeasurableSet E P)
    (hc : P E ≠ 0) (s : ℝ) :
    rvLST X (P[|E]) s * P.real E = ∫ ω, E.indicator (fun ω ↦ Real.exp (-s * X ω)) ω ∂P := by
  have hPreal : P.real E ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]; exact ⟨hc, measure_ne_top P E⟩
  rw [rvLST_def, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← integral_indicator₀ hE,
    inv_mul_eq_div, div_mul_cancel₀ _ hPreal]

private lemma one_sub_exp_neg_mul_ne_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - Real.exp (-a * b) ≠ 0 ↔ 0 < a ∧ 0 < b := by
  constructor
  · intro hne
    have hexp : Real.exp (-a * b) ≠ 1 := fun heq ↦ hne (by linarith)
    have hmul : -a * b ≠ 0 := fun h0 ↦ hexp (by rw [h0, Real.exp_zero])
    have ha0 : a ≠ 0 := fun h0 ↦ hmul (by simp [h0])
    have hb0 : b ≠ 0 := fun h0 ↦ hmul (by simp [h0])
    exact ⟨lt_of_le_of_ne ha ha0.symm, lt_of_le_of_ne hb hb0.symm⟩
  · rintro ⟨ha_pos, hb_pos⟩
    have hexp_lt : Real.exp (-a * b) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith

end PrivateHelpers

/-! ### Unconditional single-aisle full-traversal LST and Lemma 3.1 -/

section MainResults

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {lam : ℝ} {S : StoragePolicy (Fin k)} {μP : Measure ℝ}
  {M : Ω → ℕ} {aisle : ℕ → Ω → Fin k} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}

/-- Unconditional Laplace-Stieltjes transform of the full-traversal single-aisle time
$P_i + (2l/v) A_i + 2w_a/v$, equal to `singleBlockAisleSubLST l w_a v lam S μP i s`. -/
theorem rvLST_singleBlockFullAisleTime
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P)
    (i : Fin k) {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s) :
    rvLST (fun ω ↦ subAislePickTimeSum M aisle pickTime i ω +
        (2 * l / v) * furthestPickLoc M aisle depth i ω + 2 * w_a / v) P s =
      singleBlockAisleSubLST l w_a v lam S μP i s := by
  have hα : 0 ≤ 2 * l / v := div_nonneg (mul_nonneg zero_le_two hl) hv.le
  have hfun : (fun ω ↦ subAislePickTimeSum M aisle pickTime i ω +
        (2 * l / v) * furthestPickLoc M aisle depth i ω + 2 * w_a / v) =
      fun ω ↦ if 1 ≤ subAisleCount M aisle i ω then
        (2 * l / v) * furthestPickLoc M aisle depth i ω + (2 * w_a / v) +
          subAislePickTimeSum M aisle pickTime i ω
      else 2 * w_a / v := by
    ext ω
    by_cases hpos : 1 ≤ subAisleCount M aisle i ω
    · simp only [hpos, ↓reduceIte]; ring
    · have h0 : subAisleCount M aisle i ω = 0 := by omega
      simp [hpos, subAislePickTimeSum_of_subAisleCount_eq_zero h0,
        furthestPickLoc_of_subAisleCount_eq_zero h0]
  rw [hfun, rvLST_indicator_subAisleCount h i hα hs, singleBlockAisleSubLST_eq_subAisleLSTFormula]
  ring

private lemma integral_pos_aisle_exp
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P)
    (i : Fin k) {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s) :
    ∫ ω, sbPosExp l v s (sbTriple M aisle depth pickTime i ω) ∂P =
      Real.exp (2 * w_a * s / v) * singleBlockAisleSubLST l w_a v lam S μP i s -
        Real.exp (-lam * S.prob i) := by
  have hα : 0 ≤ 2 * l / v := div_nonneg (mul_nonneg zero_le_two hl) hv.le
  have hfun : (fun ω ↦ sbPosExp l v s (sbTriple M aisle depth pickTime i ω)) =
      fun ω ↦ ({ω | 1 ≤ subAisleCount M aisle i ω} : Set Ω).indicator
        (fun ω ↦ Real.exp (-s * ((2 * l / v) * furthestPickLoc M aisle depth i ω + 0 +
          subAislePickTimeSum M aisle pickTime i ω))) ω := by
    ext ω; dsimp [sbPosExp]
    by_cases hpos : 0 < subAisleCount M aisle i ω
    · have h1 : 1 ≤ subAisleCount M aisle i ω := hpos
      rw [ite_eq_left hpos, Set.indicator_of_mem h1]; congr 1; ring
    · have hnot : ¬ (1 ≤ subAisleCount M aisle i ω) := by omega
      rw [ite_eq_right hpos, Set.indicator_of_notMem hnot]
  rw [hfun, integral_indicator_subAisleCount_pos_exp h i hα hs,
    subAisleLSTFormula_zero_shift_eq_exp_mul_singleBlock]
  congr 1; congr 1; ring

private lemma integral_lt_furthestAisle_singleBlock_exp
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P)
    (i : Fin k) {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s) :
    ∫ ω, ({ω | (i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω} : Set Ω).indicator
        (fun ω ↦ Real.exp (-s * singleBlockAisleTime l w_a v M aisle depth pickTime i ω)) ω ∂P =
      singleBlockAisleSubLST l w_a v lam S μP i s *
        (1 - Real.exp (-lam * ∑ m ∈ Finset.Ioi i, S.prob m)) := by
  have _ : IsProbabilityMeasure P := h.isProb
  let E : Set Ω := {ω | (i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω}
  let φ : Fin k → ℕ × ℝ × ℝ → ℝ := fun m ↦ if m = i then sbFullExp l w_a v s else sbZeroInd
  have hφ_cases (m : Fin k) :
      φ m = sbFullExp l w_a v s ∨ φ m = sbPosExp l v s ∨ φ m = sbZeroInd := by
    by_cases hmi : m = i <;> [exact Or.inl (by simp [φ, hmi]);
      exact Or.inr (Or.inr (by simp [φ, hmi]))]
  have hind_pt (ω : Ω) : E.indicator
      (fun ω ↦ Real.exp (-s * singleBlockAisleTime l w_a v M aisle depth pickTime i ω)) ω =
      (∏ m ∈ ({i} : Finset (Fin k)), φ m (sbTriple M aisle depth pickTime m ω)) -
        (∏ m ∈ insert i (Finset.Ioi i), φ m (sbTriple M aisle depth pickTime m ω)) := by
    rw [Finset.prod_singleton, Finset.prod_insert Finset.notMem_Ioi_self]
    have hprod_rest : (∏ m ∈ Finset.Ioi i, φ m (sbTriple M aisle depth pickTime m ω)) =
        ∏ m ∈ Finset.Ioi i, if subAisleCount M aisle m ω = 0 then (1 : ℝ) else 0 :=
      Finset.prod_congr rfl fun m hm ↦ by simp [φ, sbZeroInd, (Finset.mem_Ioi.mp hm).ne']
    rw [hprod_rest]
    by_cases hω : ω ∈ E
    · have hlt : (i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω := hω
      obtain ⟨m, hm, hp⟩ := (coe_lt_furthestAisle_iff i).mp hlt
      rw [Set.indicator_of_mem hω, Finset.prod_eq_zero (Finset.mem_Ioi.mpr hm)
          (f := fun m ↦ if subAisleCount M aisle m ω = 0 then (1 : ℝ) else 0) (by simp [hp.ne']),
        mul_zero, sub_zero, singleBlockAisleTime_def, ite_eq_left hlt]
      simp [φ, sbFullExp]
    · have hall : ∀ m ∈ Finset.Ioi i, subAisleCount M aisle m ω = 0 := by
        intro m hm; by_contra hm0
        exact hω ((coe_lt_furthestAisle_iff i).mpr
          ⟨m, Finset.mem_Ioi.mp hm, Nat.pos_of_ne_zero hm0⟩)
      rw [Set.indicator_of_notMem hω, Finset.prod_eq_one fun m hm ↦ by simp [hall m hm],
        mul_one, sub_self]
  have hp1 := integrable_and_integral_sbProd h hl hv hs {i} φ hφ_cases
  have hp2 := integrable_and_integral_sbProd h hl hv hs (insert i (Finset.Ioi i)) φ hφ_cases
  have hφi_int : ∫ ω, φ i (sbTriple M aisle depth pickTime i ω) ∂P =
      singleBlockAisleSubLST l w_a v lam S μP i s := by
    simp only [φ, sbFullExp, ↓reduceIte, ← rvLST_def]
    exact rvLST_singleBlockFullAisleTime h i hl hv hs
  dsimp only [E] at hind_pt; simp_rw [hind_pt]
  rw [integral_sub hp1.1 hp2.1, hp1.2, hp2.2, Finset.prod_singleton,
    Finset.prod_insert Finset.notMem_Ioi_self, hφi_int,
    prod_integral_zero_ind_sb h (Finset.Ioi i) φ
      (fun m hm ↦ by simp [φ, (Finset.mem_Ioi.mp hm).ne'])]
  ring

private lemma integral_singleBlock_eq_furthestAisle_exp
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P)
    (i : Fin k) (u_lt : Finset (Fin k)) (hu_lt : ∀ m ∈ u_lt, m < i)
    {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s) :
    let F : Ω → ℝ :=
      ({ω | furthestAisle (subAisleCount M aisle) ω = i} : Set Ω).indicator fun ω ↦
        Real.exp (-s * ((∑ m ∈ u_lt, (sbAisleBase l v M aisle depth pickTime m ω + 2 * w_a / v)) +
          sbAisleBase l v M aisle depth pickTime i ω))
    Integrable F P ∧
      ∫ ω, F ω ∂P =
        Real.exp (-lam * ∑ m ∈ Finset.Ioi i, S.prob m) *
          (Real.exp (2 * w_a * s / v) * singleBlockAisleSubLST l w_a v lam S μP i s -
            Real.exp (-lam * S.prob i)) *
          ∏ m ∈ u_lt, singleBlockAisleSubLST l w_a v lam S μP m s := by
  intro F
  have _ : IsProbabilityMeasure P := h.isProb
  have hdisj : Disjoint u_lt (insert i (Finset.Ioi i)) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
      rcases Finset.mem_insert.mp hm2 with rfl | hm_gt
      · exact (hu_lt m hm1).ne rfl
      · exact not_lt_of_gt (Finset.mem_Ioi.mp hm_gt) (hu_lt m hm1)
  let u := Finset.disjUnion u_lt (insert i (Finset.Ioi i)) hdisj
  let φ (m : Fin k) : ℕ × ℝ × ℝ → ℝ :=
    if m ∈ u_lt then sbFullExp l w_a v s else if m = i then sbPosExp l v s else sbZeroInd
  have hφ_cases (m : Fin k) :
      φ m = sbFullExp l w_a v s ∨ φ m = sbPosExp l v s ∨ φ m = sbZeroInd := by
    by_cases h1 : m ∈ u_lt
    · exact Or.inl (by simp [φ, h1])
    · by_cases h2 : m = i
      · subst h2; exact Or.inr (Or.inl (by simp [φ, h1]))
      · exact Or.inr (Or.inr (by simp [φ, h1, h2]))
  have hi_not_lt : i ∉ u_lt := fun hm ↦ (hu_lt i hm).ne rfl
  have hF_eq : F = fun ω ↦ ∏ m ∈ u, φ m (sbTriple M aisle depth pickTime m ω) := by
    ext ω
    simp only [u, Finset.prod_disjUnion, Finset.prod_insert Finset.notMem_Ioi_self]
    have hp_lt : (∏ m ∈ u_lt, φ m (sbTriple M aisle depth pickTime m ω)) =
        Real.exp (-s * ∑ m ∈ u_lt, (sbAisleBase l v M aisle depth pickTime m ω + 2 * w_a / v)) := by
      rw [Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_congr rfl fun m hm ↦ by simp [φ, sbFullExp, sbAisleBase, hm]
    have hp_gt : (∏ m ∈ Finset.Ioi i, φ m (sbTriple M aisle depth pickTime m ω)) =
        ∏ m ∈ Finset.Ioi i, if subAisleCount M aisle m ω = 0 then (1 : ℝ) else 0 :=
      Finset.prod_congr rfl fun m hm ↦ by
        have hgt := Finset.mem_Ioi.mp hm
        have hnot : m ∉ u_lt := fun hmem ↦ not_lt_of_gt hgt (hu_lt m hmem)
        simp [φ, sbZeroInd, hnot, hgt.ne']
    rw [hp_lt, show φ i = sbPosExp l v s by simp [φ, hi_not_lt], hp_gt]
    by_cases hω : furthestAisle (subAisleCount M aisle) ω = i
    · have ⟨hipos, hgt⟩ := (furthestAisle_eq_coe_iff i).mp hω
      rw [show F ω = _ from Set.indicator_of_mem hω _,
        show sbPosExp l v s (sbTriple M aisle depth pickTime i ω) =
          Real.exp (-s * sbAisleBase l v M aisle depth pickTime i ω) by
          simp [sbPosExp, sbAisleBase, hipos],
        Finset.prod_eq_one fun m hm ↦ by simp [hgt m (Finset.mem_Ioi.mp hm)], mul_one,
        ← Real.exp_add]
      congr 1; ring
    · rw [show F ω = 0 from Set.indicator_of_notMem hω _]
      by_cases hipos : 0 < subAisleCount M aisle i ω
      · have hex : ∃ m ∈ Finset.Ioi i, subAisleCount M aisle m ω ≠ 0 := by
          by_contra hall; push Not at hall
          exact hω ((furthestAisle_eq_coe_iff i).mpr
            ⟨hipos, fun m hm ↦ hall m (Finset.mem_Ioi.mpr hm)⟩)
        obtain ⟨m, hm, hm0⟩ := hex
        rw [Finset.prod_eq_zero hm
          (f := fun m ↦ if subAisleCount M aisle m ω = 0 then (1 : ℝ) else 0) (by simp [hm0]),
          mul_zero, mul_zero]
      · simp [sbPosExp, hipos]
  have hp := integrable_and_integral_sbProd h hl hv hs u φ hφ_cases
  refine ⟨hF_eq ▸ hp.1, ?_⟩
  rw [hF_eq, hp.2]
  simp only [u, Finset.prod_disjUnion, Finset.prod_insert Finset.notMem_Ioi_self]
  have hprod_lt : (∏ m ∈ u_lt, ∫ ω, φ m (sbTriple M aisle depth pickTime m ω) ∂P) =
      ∏ m ∈ u_lt, singleBlockAisleSubLST l w_a v lam S μP m s :=
    Finset.prod_congr rfl fun m hm ↦ by
      simp only [φ, sbFullExp, hm, ↓reduceIte, ← rvLST_def]
      exact rvLST_singleBlockFullAisleTime h m hl hv hs
  rw [hprod_lt, show φ i = sbPosExp l v s by simp [φ, hi_not_lt],
    integral_pos_aisle_exp h i hl hv hs,
    prod_integral_zero_ind_sb h (Finset.Ioi i) φ fun m hm ↦ by
      have hgt := Finset.mem_Ioi.mp hm
      have hnot : m ∉ u_lt := fun hmem ↦ not_lt_of_gt hgt (hu_lt m hmem)
      simp [φ, hnot, hgt.ne']]
  ring

/-- Probability that aisle `i` lies strictly to the left of the rightmost active aisle $k^+$:
$\mathbb{P}(i < k^+) = 1 - \exp\bigl(-\lambda \sum_{m > i} p_m\bigr)$. -/
theorem prob_lt_furthestAisle_singleBlock
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P) (i : Fin k) :
    P.real {ω | (i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω} =
      1 - Real.exp (-lam * ∑ m ∈ Finset.Ioi i, S.prob m) := by
  have _ : IsProbabilityMeasure P := h.isProb
  have _ : IsProbabilityMeasure μP := h.isProb_pick
  have hE_null : NullMeasurableSet
      {ω | (i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω} P :=
    nullMeasurableSet_furthestAisle_pred h ((i : WithBot (Fin k)) < ·)
  have hmain := integral_lt_furthestAisle_singleBlock_exp h i
    (l := 0) (w_a := 0) (v := 1) (s := 0) le_rfl zero_lt_one le_rfl
  simp only [neg_zero, zero_mul, Real.exp_zero, singleBlockAisleSubLST_zero, one_mul] at hmain
  rw [← integral_indicator_one_eq_measureReal hE_null, hmain]

/-- Distribution of the rightmost active aisle $k^+$ in a single-block warehouse
(Lemma 3.1, ):
$\mathbb{P}(k^+ = j) = \exp\bigl(-\lambda \sum_{i > j} p_i\bigr) (1 - \exp(-\lambda p_j))$. -/
theorem prob_furthestAisle_singleBlock
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P) (j : Fin k) :
    P.real {ω | furthestAisle (subAisleCount M aisle) ω = j} =
      Real.exp (-lam * ∑ i ∈ Finset.Ioi j, S.prob i) * (1 - Real.exp (-lam * S.prob j)) := by
  have _ : IsProbabilityMeasure P := h.isProb
  have _ : IsProbabilityMeasure μP := h.isProb_pick
  have hEj_null : NullMeasurableSet {ω | furthestAisle (subAisleCount M aisle) ω = j} P :=
    nullMeasurableSet_furthestAisle_pred h (· = j)
  have hmain := (integral_singleBlock_eq_furthestAisle_exp h j ∅ (by simp)
    (l := 0) (w_a := 0) (v := 1) (s := 0) le_rfl zero_lt_one le_rfl).2
  simp only [neg_zero, zero_mul, Real.exp_zero, Finset.prod_empty, mul_one, mul_zero, zero_div,
    singleBlockAisleSubLST_zero] at hmain
  rw [← integral_indicator_one_eq_measureReal hEj_null, hmain]

/-- The conditioning event $\{i < k^+\}$ has nonzero probability if and only if $\lambda > 0$ and
some aisle $m > i$ has $p_m > 0$. -/
theorem measure_lt_furthestAisle_ne_zero_iff
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P) (i : Fin k) :
    P {ω | (i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω} ≠ 0 ↔
      0 < lam ∧ ∃ m > i, 0 < S.prob m := by
  have _ : IsProbabilityMeasure P := h.isProb
  let E : Set Ω := {ω | (i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω}
  have hreal_iff : P E ≠ 0 ↔ P.real E ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]
    exact ⟨fun hc ↦ ⟨hc, measure_ne_top P E⟩, And.left⟩
  rw [hreal_iff, prob_lt_furthestAisle_singleBlock h i,
    one_sub_exp_neg_mul_ne_zero_iff h.lam_nonneg (Finset.sum_nonneg fun m _ ↦ S.prob_nonneg m)]
  refine and_congr_right' ⟨fun hpos ↦ ?_, fun ⟨m, hm, hp⟩ ↦
    Finset.sum_pos' (fun x _ ↦ S.prob_nonneg x) ⟨m, Finset.mem_Ioi.mpr hm, hp⟩⟩
  obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  exact ⟨m, Finset.mem_Ioi.mp hm, lt_of_le_of_ne (S.prob_nonneg m) hne.symm⟩

/-- The conditioning event $\{k^+ = i\}$ has nonzero probability if and only if $\lambda > 0$ and
$p_i > 0$. -/
theorem measure_furthestAisle_eq_coe_ne_zero_iff
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P) (i : Fin k) :
    P {ω | furthestAisle (subAisleCount M aisle) ω = i} ≠ 0 ↔
      0 < lam ∧ 0 < S.prob i := by
  have _ : IsProbabilityMeasure P := h.isProb
  let E : Set Ω := {ω | furthestAisle (subAisleCount M aisle) ω = i}
  have hreal_iff : P E ≠ 0 ↔ P.real E ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]
    exact ⟨fun hc ↦ ⟨hc, measure_ne_top P E⟩, And.left⟩
  rw [hreal_iff, prob_furthestAisle_singleBlock h i,
    mul_ne_zero_iff, and_iff_right (Real.exp_pos _).ne',
    one_sub_exp_neg_mul_ne_zero_iff h.lam_nonneg (S.prob_nonneg i)]

/-- Conditional Laplace-Stieltjes transform of `singleBlockAisleTime` given $\{i < k^+\}$
(Lemma 3.1, ). -/
theorem condLST_singleBlockAisleTime_of_lt_furthestAisle
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P)
    (i : Fin k) {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s)
    (hc : P {ω | (i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω} ≠ 0) :
    rvLST (singleBlockAisleTime l w_a v M aisle depth pickTime i)
        (P[|{ω | (i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω}]) s =
      singleBlockAisleSubLST l w_a v lam S μP i s := by
  have _ : IsProbabilityMeasure P := h.isProb
  let E : Set Ω := {ω | (i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω}
  have hE_null : NullMeasurableSet E P :=
    nullMeasurableSet_furthestAisle_pred h ((i : WithBot (Fin k)) < ·)
  have hPreal_ne : P.real E ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]; exact ⟨hc, measure_ne_top P E⟩
  have hnum : ∫ ω, E.indicator
      (fun ω ↦ Real.exp (-s * singleBlockAisleTime l w_a v M aisle depth pickTime i ω)) ω ∂P =
      singleBlockAisleSubLST l w_a v lam S μP i s * P.real E := by
    dsimp only [E]
    rw [integral_lt_furthestAisle_singleBlock_exp h i hl hv hs,
      prob_lt_furthestAisle_singleBlock h i]
  exact mul_right_cancel₀ hPreal_ne ((rvLST_cond_mul_measureReal hE_null hc s).trans hnum)

/-- Conditional Laplace-Stieltjes transform of `singleBlockAisleTime` given $\{k^+ = i\}$ in terms
of `singleBlockAisleSubLST` (Lemma 3.1, ). -/
theorem condLST_singleBlockAisleTime_of_eq_furthestAisle
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P)
    (i : Fin k) {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s)
    (hc : P {ω | furthestAisle (subAisleCount M aisle) ω = i} ≠ 0) :
    rvLST (singleBlockAisleTime l w_a v M aisle depth pickTime i)
        (P[|{ω | furthestAisle (subAisleCount M aisle) ω = i}]) s =
      (Real.exp (2 * w_a * s / v) * singleBlockAisleSubLST l w_a v lam S μP i s -
        Real.exp (-lam * S.prob i)) / (1 - Real.exp (-lam * S.prob i)) := by
  have _ : IsProbabilityMeasure P := h.isProb
  let E : Set Ω := {ω | furthestAisle (subAisleCount M aisle) ω = i}
  have hE_null : NullMeasurableSet E P :=
    nullMeasurableSet_furthestAisle_pred h (· = i)
  have hPreal_ne : P.real E ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]; exact ⟨hc, measure_ne_top P E⟩
  have hprob_eq := prob_furthestAisle_singleBlock h i
  have hden_ne : 1 - Real.exp (-lam * S.prob i) ≠ 0 := right_ne_zero_of_mul (hprob_eq ▸ hPreal_ne)
  have hind_eq : E.indicator
      (fun ω ↦ Real.exp (-s * singleBlockAisleTime l w_a v M aisle depth pickTime i ω)) =
      E.indicator fun ω ↦ Real.exp (-s * ((∑ m ∈ (∅ : Finset (Fin k)),
        (sbAisleBase l v M aisle depth pickTime m ω + 2 * w_a / v)) +
          sbAisleBase l v M aisle depth pickTime i ω)) := by
    ext ω; by_cases hω : ω ∈ E
    · have heq_fa : furthestAisle (subAisleCount M aisle) ω = i := hω
      have hnot_lt : ¬ ((i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω) := by
        rw [heq_fa]; exact lt_irrefl _
      rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Finset.sum_empty, zero_add,
        singleBlockAisleTime_def, ite_eq_right hnot_lt, add_zero]; rfl
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  have hnum : ∫ ω, E.indicator
      (fun ω ↦ Real.exp (-s * singleBlockAisleTime l w_a v M aisle depth pickTime i ω)) ω ∂P =
      Real.exp (-lam * ∑ m ∈ Finset.Ioi i, S.prob m) *
        (Real.exp (2 * w_a * s / v) * singleBlockAisleSubLST l w_a v lam S μP i s -
          Real.exp (-lam * S.prob i)) := by
    rw [show (fun ω ↦ E.indicator _ ω) = _ from hind_eq]
    simpa only [Finset.prod_empty, mul_one] using
      (integral_singleBlock_eq_furthestAisle_exp h i ∅ (by simp) (w_a := w_a) hl hv hs).2
  have hmul_raw := (rvLST_cond_mul_measureReal hE_null hc s).trans hnum
  rw [show P.real E = Real.exp (-lam * ∑ m ∈ Finset.Ioi i, S.prob m) *
      (1 - Real.exp (-lam * S.prob i)) from hprob_eq] at hmul_raw
  refine eq_div_of_mul_eq hden_ne (mul_left_cancel₀
    (Real.exp_pos (-lam * ∑ m ∈ Finset.Ioi i, S.prob m)).ne' (by linarith))

/-- Verbatim conditional LST relation of Lemma 3.1. -/
theorem condLST_singleBlockAisleTime_of_eq_furthestAisle_eq_cond_lt
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P)
    (i : Fin k) {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s)
    (hc : P {ω | furthestAisle (subAisleCount M aisle) ω = i} ≠ 0)
    (hc_lt : P {ω | (i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω} ≠ 0) :
    rvLST (singleBlockAisleTime l w_a v M aisle depth pickTime i)
        (P[|{ω | furthestAisle (subAisleCount M aisle) ω = i}]) s =
      (Real.exp (2 * w_a * s / v) * rvLST (singleBlockAisleTime l w_a v M aisle depth pickTime i)
          (P[|{ω | (i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω}]) s -
        Real.exp (-lam * S.prob i)) / (1 - Real.exp (-lam * S.prob i)) := by
  rw [condLST_singleBlockAisleTime_of_eq_furthestAisle h i hl hv hs hc,
    condLST_singleBlockAisleTime_of_lt_furthestAisle h i hl hv hs hc_lt]

/-! ### Theorem 3.2: Total order picking time LST in a single-block warehouse -/

/-- Exact Laplace-Stieltjes transform of the total order picking time in a single-block warehouse
under return routing (Theorem 3.2, , ). -/
theorem lst_singleBlockTotalTime
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P)
    {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s) :
    rvLST (singleBlockTotalTime l w_a v M aisle depth pickTime) P s =
      Real.exp (-lam) + ∑ i : Fin k, Real.exp (-lam * ∑ m ∈ Finset.Ioi i, S.prob m) *
        (Real.exp (2 * w_a * s / v) * singleBlockAisleSubLST l w_a v lam S μP i s -
          Real.exp (-lam * S.prob i)) *
        ∏ m ∈ Finset.Iio i, singleBlockAisleSubLST l w_a v lam S μP m s := by
  have _ : IsProbabilityMeasure P := h.isProb
  let Ebot : Set Ω := {ω | furthestAisle (subAisleCount M aisle) ω = ⊥}
  let F (i : Fin k) : Ω → ℝ :=
    ({ω | furthestAisle (subAisleCount M aisle) ω = i} : Set Ω).indicator fun ω ↦
      Real.exp (-s * ((∑ m ∈ Finset.Iio i,
          (sbAisleBase l v M aisle depth pickTime m ω + 2 * w_a / v)) +
        sbAisleBase l v M aisle depth pickTime i ω))
  have hF_ind (i : Fin k) (ω : Ω) :
      ({ω | furthestAisle (subAisleCount M aisle) ω = i} : Set Ω).indicator
          (fun ω ↦ Real.exp (-s * singleBlockTotalTime l w_a v M aisle depth pickTime ω)) ω =
        F i ω := by
    by_cases hω : furthestAisle (subAisleCount M aisle) ω = i
    · rw [Set.indicator_of_mem hω, show F i ω = _ from Set.indicator_of_mem hω _,
        singleBlockTotalTime_of_furthestAisle_eq_coe hω]
      have hsum_eq : ∑ m ∈ Finset.Iio i, singleBlockAisleTime l w_a v M aisle depth pickTime m ω =
          ∑ m ∈ Finset.Iio i, (sbAisleBase l v M aisle depth pickTime m ω + 2 * w_a / v) :=
        Finset.sum_congr rfl fun m hm ↦ by
          have hmlt : (m : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω :=
            hω ▸ WithBot.coe_lt_coe.mpr (Finset.mem_Iio.mp hm)
          rw [singleBlockAisleTime_def, ite_eq_left hmlt]; rfl
      have hnot_lt : ¬ ((i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω) := by
        rw [hω]; exact lt_irrefl _
      rw [hsum_eq, singleBlockAisleTime_def, ite_eq_right hnot_lt, add_zero]; rfl
    · rw [Set.indicator_of_notMem hω, show F i ω = 0 from Set.indicator_of_notMem hω _]
  have hdecomp (ω : Ω) :
      Real.exp (-s * singleBlockTotalTime l w_a v M aisle depth pickTime ω) =
        Ebot.indicator (fun _ ↦ (1 : ℝ)) ω + ∑ i : Fin k, F i ω := by
    simp_rw [← hF_ind]
    cases hmax : furthestAisle (subAisleCount M aisle) ω with
    | bot =>
      have hT0 := singleBlockTotalTime_of_furthestAisle_eq_bot
        (l := l) (w_a := w_a) (v := v) (depth := depth) (pickTime := pickTime) hmax
      have hsum0 : (∑ i : Fin k,
          ({ω | furthestAisle (subAisleCount M aisle) ω = (i : WithBot (Fin k))} : Set Ω).indicator
            (fun ω ↦ Real.exp (-s * singleBlockTotalTime l w_a v M aisle depth pickTime ω)) ω) =
          0 := Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
        (fun hmem : furthestAisle (subAisleCount M aisle) ω = i ↦ nomatch hmax.symm.trans hmem) _
      rw [hT0, mul_zero, Real.exp_zero, Set.indicator_of_mem (show ω ∈ Ebot from hmax), hsum0,
        add_zero]
    | coe j =>
      have hnot_bot : ω ∉ Ebot :=
        fun hmem : furthestAisle (subAisleCount M aisle) ω = ⊥ ↦ nomatch hmax.symm.trans hmem
      rw [Set.indicator_of_notMem hnot_bot, zero_add,
        Finset.sum_eq_single j (fun i _ hij ↦ Set.indicator_of_notMem
          (fun hmem : furthestAisle (subAisleCount M aisle) ω = i ↦
            hij (WithBot.coe_inj.mp (hmem.symm.trans hmax))) _)
          (fun hj ↦ absurd (Finset.mem_univ j) hj), Set.indicator_of_mem hmax]
  have hEbot_null : NullMeasurableSet Ebot P :=
    nullMeasurableSet_furthestAisle_pred h (· = ⊥)
  have hF_main (i : Fin k) := integral_singleBlock_eq_furthestAisle_exp h
    i (Finset.Iio i) (fun _ hm ↦ Finset.mem_Iio.mp hm) (l := l) (w_a := w_a) (v := v) (s := s)
    hl hv hs
  rw [rvLST_def]; simp_rw [hdecomp]
  rw [integral_add ((integrable_const 1).indicator₀ hEbot_null)
      (integrable_finsetSum Finset.univ fun i _ ↦ (hF_main i).1),
    integral_indicator_one_eq_measureReal hEbot_null,
    show Ebot = {ω | M ω = 0} by ext ω; exact furthestAisle_subAisleCount_eq_bot_iff M aisle ω,
    prob_orderSize_eq_zero h,
    integral_finsetSum Finset.univ fun i _ ↦ (hF_main i).1]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hF_main i).2

/-! ### First moment of `singleBlockTotalTime` -/

private lemma integrable_singleBlockAisleTime
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P)
    {l w_a v : ℝ} (i : Fin k) (hμP : Integrable id μP) :
    Integrable (singleBlockAisleTime l w_a v M aisle depth pickTime i) P := by
  have _ : IsProbabilityMeasure P := h.isProb
  have hnull : NullMeasurableSet
      {ω | (i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω} P :=
    nullMeasurableSet_furthestAisle_pred h ((i : WithBot (Fin k)) < ·)
  have heq : singleBlockAisleTime l w_a v M aisle depth pickTime i =
      fun ω ↦ sbAisleBase l v M aisle depth pickTime i ω +
        ({ω | (i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω} : Set Ω).indicator
          (fun _ ↦ 2 * w_a / v) ω := by
    ext ω; rw [singleBlockAisleTime_def, Set.indicator_apply]; rfl
  rw [heq]
  exact ((integrable_subAislePickTimeSum h i hμP).add
    ((integrable_furthestPickLoc h i).const_mul (2 * l / v))).add
      ((integrable_const (2 * w_a / v)).indicator₀ hnull)

/-- `singleBlockTotalTime` is `P`-integrable whenever `Integrable id μP`. -/
theorem integrable_singleBlockTotalTime
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P)
    {l w_a v : ℝ} (hμP : Integrable id μP) :
    Integrable (singleBlockTotalTime l w_a v M aisle depth pickTime) P := by
  rw [show singleBlockTotalTime l w_a v M aisle depth pickTime =
    fun ω ↦ ∑ i : Fin k, singleBlockAisleTime l w_a v M aisle depth pickTime i ω from
    funext (singleBlockTotalTime_eq_sum l w_a v M aisle depth pickTime)]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_singleBlockAisleTime h i hμP

/-- General first-moment formula for `singleBlockTotalTime` under return routing. -/
theorem integral_singleBlockTotalTime
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P)
    {l w_a v : ℝ} (hμP : Integrable id μP) :
    ∫ ω, singleBlockTotalTime l w_a v M aisle depth pickTime ω ∂P =
      lam * (∫ x, x ∂μP) +
        (2 * l / v) * (∑ i : Fin k, ∫ x in (0 : ℝ)..1,
          (1 - Real.exp (-(lam * S.prob i) * (1 - S.locCDF i x)))) +
        (2 * w_a / v) * ∑ i : Fin k,
          (1 - Real.exp (-lam * ∑ m ∈ Finset.Ioi i, S.prob m)) := by
  have _ : IsProbabilityMeasure P := h.isProb
  simp_rw [singleBlockTotalTime_eq_sum]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_singleBlockAisleTime h i hμP]
  have haisle (i : Fin k) :
      ∫ ω, singleBlockAisleTime l w_a v M aisle depth pickTime i ω ∂P =
        lam * S.prob i * (∫ x, x ∂μP) +
          (2 * l / v) * (∫ x in (0 : ℝ)..1,
            (1 - Real.exp (-(lam * S.prob i) * (1 - S.locCDF i x)))) +
          (2 * w_a / v) * (1 - Real.exp (-lam * ∑ m ∈ Finset.Ioi i, S.prob m)) := by
    let E : Set Ω := {ω | (i : WithBot (Fin k)) < furthestAisle (subAisleCount M aisle) ω}
    have hE_null : NullMeasurableSet E P :=
      nullMeasurableSet_furthestAisle_pred h ((i : WithBot (Fin k)) < ·)
    have heq : (fun ω ↦ singleBlockAisleTime l w_a v M aisle depth pickTime i ω) =
        fun ω ↦ sbAisleBase l v M aisle depth pickTime i ω +
          E.indicator (fun _ ↦ 2 * w_a / v) ω := by
      ext ω; rw [singleBlockAisleTime_def, Set.indicator_apply]; rfl
    have hintP : Integrable (fun ω ↦ subAislePickTimeSum M aisle pickTime i ω) P :=
      integrable_subAislePickTimeSum h i hμP
    have hintA : Integrable (fun ω ↦ (2 * l / v) * furthestPickLoc M aisle depth i ω) P :=
      (integrable_furthestPickLoc h i).const_mul (2 * l / v)
    rw [heq, integral_add (f := sbAisleBase l v M aisle depth pickTime i)
        (g := fun ω ↦ E.indicator (fun _ ↦ 2 * w_a / v) ω) (hintP.add hintA)
        ((integrable_const (2 * w_a / v)).indicator₀ hE_null)]
    dsimp only [sbAisleBase]
    rw [integral_add hintP hintA, integral_subAislePickTimeSum h i hμP,
      integral_const_mul, integral_furthestPickLoc h i,
      integral_indicator₀ hE_null, setIntegral_const, smul_eq_mul]
    dsimp only [E]
    rw [prob_lt_furthestAisle_singleBlock h i]
    ring
  simp_rw [haisle, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_pick : ∑ x : Fin k, lam * S.prob x * (∫ y, y ∂μP) = lam * (∫ y, y ∂μP) := by
    rw [show (∑ x : Fin k, lam * S.prob x * (∫ y, y ∂μP)) =
      (∑ x : Fin k, S.prob x) * (lam * ∫ y, y ∂μP) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      S.sum_prob, one_mul]
  rw [hsum_pick]

end MainResults

end Papers.arxiv_2207_12695
