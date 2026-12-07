module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Martila, Stefan Groote, "Evaluation
   of the Gauss integral", arXiv:2202.12394 (v2), https://arxiv.org/abs/2202.12394, DOI:
   https://doi.org/10.3390/stats5020032. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12394.Defs
import Papers.arxiv_2202_12394.BasicConcepts
import Papers.arxiv_2202_12394.OctagonProcedure
import Papers.arxiv_2202_12394.IterativeConstructionBase
import Papers.arxiv_2202_12394.IteratedSquares
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Half-Step 16-Gon Geometry, Order-Statistic Correspondences, and $\pi/16$ Counterexamples

Formalizes the geometric half-step construction (`gauss.tex` Section 5, lines 229–276) and the
exact order-statistic region correspondences for $N = 2, 3, 4$ of Dmitri Martila and Stefan Groote,
*Evaluation of the Gauss integral* (`arXiv:2202.12394v2`, *Stats* 2022, 5(2), 538–545), under
standard Lean axioms:

- Definitions of the half-step 16-angle regions `halfStepInner16Gon`, `halfStepOuter16Gon`, their
  Gaussian probability integrals `halfStepInner16GonProb`, `halfStepOuter16GonProb`, and canonical
  effective widths `halfStepInner16GonWidth`, `halfStepOuter16GonWidth`.
- Exact correspondences between `iteratedSquareRegion N n t` for $N \in \{2, 3, 4\}$ and the
  canonical octagon, ternary 12-gon, and half-step 16-gon regions.
- Rotational invariance of `gaussDensity2D` on rotated measurable sets, the half-step
  inclusion-exclusion identity, and the unconditional representation
  `gaussProb_eq_gaussApproxHalfStep_geometric` with strict width bounds
  `halfStepGeometricWidths_bounds`.
- Exact counterexamples showing why the literal rotation angle $\pi / 16$ mentioned at `gauss.tex`
  line 234 fails the $\pi / 8$ disk inclusions, whereas the $\pi / 8$ rotation satisfies all bounds.
-/

public section

namespace Papers.arxiv_2202_12394

open MeasureTheory ProbabilityTheory Real Set
open scoped Real NNReal

/-! ### Half-step 16-gon definitions -/

/-- The inner 16-angle figure formed by intersecting `outerOctagon t` with its copy rotated by
$\pi / 8$ (`gauss.tex` Section 5, lines 234–249). -/
noncomputable def halfStepInner16Gon (t : ℝ) : Set (ℝ × ℝ) :=
  outerOctagon t ∩ {p : ℝ × ℝ | planarRotate (-(Real.pi / 8)) p ∈ outerOctagon t}

theorem halfStepInner16Gon_def (t : ℝ) :
    halfStepInner16Gon t =
      outerOctagon t ∩ {p : ℝ × ℝ | planarRotate (-(Real.pi / 8)) p ∈ outerOctagon t} := by rfl

/-- The outer 16-angle figure formed by taking the union of `outerOctagon t` with its copy rotated
by $\pi / 8$ (`gauss.tex` Section 5, lines 234–249). -/
noncomputable def halfStepOuter16Gon (t : ℝ) : Set (ℝ × ℝ) :=
  outerOctagon t ∪ {p : ℝ × ℝ | planarRotate (-(Real.pi / 8)) p ∈ outerOctagon t}

theorem halfStepOuter16Gon_def (t : ℝ) :
    halfStepOuter16Gon t =
      outerOctagon t ∪ {p : ℝ × ℝ | planarRotate (-(Real.pi / 8)) p ∈ outerOctagon t} := by rfl

/-- The Gaussian probability integral over `halfStepInner16Gon t` (`gauss.tex` Eq. (20)). -/
noncomputable def halfStepInner16GonProb (t : ℝ) : ℝ :=
  ∫ p in halfStepInner16Gon t, gaussDensity2D p

theorem halfStepInner16GonProb_def (t : ℝ) :
    halfStepInner16GonProb t = ∫ p in halfStepInner16Gon t, gaussDensity2D p := by rfl

/-- The Gaussian probability integral over `halfStepOuter16Gon t` (`gauss.tex` Eq. (21)). -/
noncomputable def halfStepOuter16GonProb (t : ℝ) : ℝ :=
  ∫ p in halfStepOuter16Gon t, gaussDensity2D p

theorem halfStepOuter16GonProb_def (t : ℝ) :
    halfStepOuter16GonProb t = ∫ p in halfStepOuter16Gon t, gaussDensity2D p := by rfl

/-- The canonical effective width $k_3(t)$ of `halfStepInner16Gon t` (`gauss.tex` Eq. (20)). -/
noncomputable def halfStepInner16GonWidth (t : ℝ) : ℝ :=
  Real.sqrt (-2 * Real.log (1 - halfStepInner16GonProb t)) / |t|

theorem halfStepInner16GonWidth_def (t : ℝ) :
    halfStepInner16GonWidth t =
      Real.sqrt (-2 * Real.log (1 - halfStepInner16GonProb t)) / |t| := by rfl

/-- The canonical effective width $k_4(t)$ of `halfStepOuter16Gon t` (`gauss.tex` Eq. (21)). -/
noncomputable def halfStepOuter16GonWidth (t : ℝ) : ℝ :=
  Real.sqrt (-2 * Real.log (1 - halfStepOuter16GonProb t)) / |t|

theorem halfStepOuter16GonWidth_def (t : ℝ) :
    halfStepOuter16GonWidth t =
      Real.sqrt (-2 * Real.log (1 - halfStepOuter16GonProb t)) / |t| := by rfl

/-! ### Exact `iteratedSquareRegion` correspondences for $N = 2, 3, 4$ -/

private theorem filter_range_two_card {P : ℕ → Prop} [DecidablePred P] :
    ((Finset.range 2).filter P).card = (if P 0 then 1 else 0) + (if P 1 then 1 else 0) := by
  rw [show Finset.range 2 = {0, 1} by decide, Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp

private theorem filter_range_three_card {P : ℕ → Prop} [DecidablePred P] :
    ((Finset.range 3).filter P).card =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) := by
  rw [show Finset.range 3 = insert 0 {1, 2} by decide, Finset.filter_insert,
    Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp

private theorem filter_range_four_card {P : ℕ → Prop} [DecidablePred P] :
    ((Finset.range 4).filter P).card =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) +
        (if P 2 then 1 else 0) + (if P 3 then 1 else 0) := by
  rw [show Finset.range 4 = insert 0 (insert 1 {2, 3}) by decide, Finset.filter_insert,
    Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp

private theorem mem_rotatedSquare_zero_mul (N : ℕ) (t : ℝ) (p : ℝ × ℝ) :
    p ∈ rotatedSquare ((0 : ℕ) * Real.pi / (2 * (N : ℝ))) t ↔ p ∈ integrationSquare t := by
  simp

private theorem mem_rotatedSquare_two_one (t : ℝ) (p : ℝ × ℝ) :
    p ∈ rotatedSquare ((1 : ℕ) * Real.pi / (2 * (2 : ℕ))) t ↔
      p ∈ rotatedSquare (Real.pi / 4) t := by
  rw [show (1 : ℕ) * Real.pi / (2 * (2 : ℕ)) = Real.pi / 4 by push_cast; ring]

private theorem mem_rotatedSquare_three_one (t : ℝ) (p : ℝ × ℝ) :
    p ∈ rotatedSquare ((1 : ℕ) * Real.pi / (2 * (3 : ℕ))) t ↔
      p ∈ rotatedSquare (Real.pi / 6) t := by
  rw [show (1 : ℕ) * Real.pi / (2 * (3 : ℕ)) = Real.pi / 6 by push_cast; ring]

private theorem mem_rotatedSquare_three_two (t : ℝ) (p : ℝ × ℝ) :
    p ∈ rotatedSquare ((2 : ℕ) * Real.pi / (2 * (3 : ℕ))) t ↔
      p ∈ rotatedSquare (Real.pi / 3) t := by
  rw [show (2 : ℕ) * Real.pi / (2 * (3 : ℕ)) = Real.pi / 3 by push_cast; ring]

private theorem mem_rotatedSquare_four_one (t : ℝ) (p : ℝ × ℝ) :
    p ∈ rotatedSquare ((1 : ℕ) * Real.pi / (2 * (4 : ℕ))) t ↔
      p ∈ rotatedSquare (Real.pi / 8) t := by
  rw [show (1 : ℕ) * Real.pi / (2 * (4 : ℕ)) = Real.pi / 8 by push_cast; ring]

private theorem mem_rotatedSquare_four_two (t : ℝ) (p : ℝ × ℝ) :
    p ∈ rotatedSquare ((2 : ℕ) * Real.pi / (2 * (4 : ℕ))) t ↔
      p ∈ rotatedSquare (Real.pi / 4) t := by
  rw [show (2 : ℕ) * Real.pi / (2 * (4 : ℕ)) = Real.pi / 4 by push_cast; ring]

private theorem mem_rotatedSquare_four_three (t : ℝ) (p : ℝ × ℝ) :
    p ∈ rotatedSquare ((3 : ℕ) * Real.pi / (2 * (4 : ℕ))) t ↔
      p ∈ rotatedSquare (3 * Real.pi / 8) t := by
  rw [show (3 : ℕ) * Real.pi / (2 * (4 : ℕ)) = 3 * Real.pi / 8 by push_cast; ring]

private theorem count2_ge2 (a b : Prop) [Decidable a] [Decidable b] :
    2 ≤ (if a then 1 else 0) + (if b then 1 else 0) ↔ a ∧ b := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

private theorem count2_ge1 (a b : Prop) [Decidable a] [Decidable b] :
    1 ≤ (if a then 1 else 0) + (if b then 1 else 0) ↔ a ∨ b := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

private theorem count3_ge3 (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
    3 ≤ (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) ↔ (a ∧ b) ∧ c := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

private theorem count3_ge2 (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
    2 ≤ (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) ↔
      ((a ∧ b) ∨ (b ∧ c)) ∨ (c ∧ a) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

private theorem count3_ge1 (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
    1 ≤ (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) ↔ (a ∨ b) ∨ c := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

private theorem count4_ge1 (a b c d : Prop)
    [Decidable a] [Decidable b] [Decidable c] [Decidable d] :
    (a ∨ c) ∨ (b ∨ d) ↔
      1 ≤ (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) +
        (if d then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp [ha, hb, hc, hd]

private theorem count4_ge2_of_imp (a b c d : Prop)
    [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (hac : a → c → b ∨ d) (hbd : b → d → a ∨ c) :
    (a ∨ c) ∧ (b ∨ d) ↔
      2 ≤ (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) +
        (if d then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp [ha, hb, hc, hd] <;> tauto

/-- The order-statistic region `iteratedSquareRegion 2 1 t` equals `innerOctagon t`. -/
theorem iteratedSquareRegion_two_one_eq_innerOctagon (t : ℝ) :
    iteratedSquareRegion 2 1 t = innerOctagon t := by
  classical
  ext p
  rw [iteratedSquareRegion_def, Set.mem_ofPred_eq, filter_range_two_card,
    mem_rotatedSquare_zero_mul, mem_rotatedSquare_two_one, innerOctagon_def, Set.mem_inter_iff]
  exact count2_ge2 _ _

/-- The order-statistic region `iteratedSquareRegion 2 2 t` equals `outerOctagon t`. -/
theorem iteratedSquareRegion_two_two_eq_outerOctagon (t : ℝ) :
    iteratedSquareRegion 2 2 t = outerOctagon t := by
  classical
  ext p
  rw [iteratedSquareRegion_def, Set.mem_ofPred_eq, filter_range_two_card,
    mem_rotatedSquare_zero_mul, mem_rotatedSquare_two_one, outerOctagon_def, Set.mem_union]
  exact count2_ge1 _ _

/-- The order-statistic region `iteratedSquareRegion 3 1 t` equals `ternaryInner12Gon t`. -/
theorem iteratedSquareRegion_three_one_eq_ternaryInner12Gon (t : ℝ) :
    iteratedSquareRegion 3 1 t = ternaryInner12Gon t := by
  classical
  ext p
  rw [iteratedSquareRegion_def, Set.mem_ofPred_eq, filter_range_three_card,
    mem_rotatedSquare_zero_mul, mem_rotatedSquare_three_one, mem_rotatedSquare_three_two,
    ternaryInner12Gon_def, Set.mem_inter_iff, Set.mem_inter_iff]
  exact count3_ge3 _ _ _

/-- The order-statistic region `iteratedSquareRegion 3 2 t` equals `ternaryMid12Gon t`. -/
theorem iteratedSquareRegion_three_two_eq_ternaryMid12Gon (t : ℝ) :
    iteratedSquareRegion 3 2 t = ternaryMid12Gon t := by
  classical
  ext p
  rw [iteratedSquareRegion_def, Set.mem_ofPred_eq, filter_range_three_card,
    mem_rotatedSquare_zero_mul, mem_rotatedSquare_three_one, mem_rotatedSquare_three_two,
    ternaryMid12Gon_def, Set.mem_union, Set.mem_union,
    Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_inter_iff]
  exact count3_ge2 _ _ _

/-- The order-statistic region `iteratedSquareRegion 3 3 t` equals `ternaryOuter12Gon t`. -/
theorem iteratedSquareRegion_three_three_eq_ternaryOuter12Gon (t : ℝ) :
    iteratedSquareRegion 3 3 t = ternaryOuter12Gon t := by
  classical
  ext p
  rw [iteratedSquareRegion_def, Set.mem_ofPred_eq, filter_range_three_card,
    mem_rotatedSquare_zero_mul, mem_rotatedSquare_three_one, mem_rotatedSquare_three_two,
    ternaryOuter12Gon_def, Set.mem_union, Set.mem_union]
  exact count3_ge1 _ _ _

private theorem planarRotate_neg_pi_div_eight_mem_outerOctagon_iff (t : ℝ) (p : ℝ × ℝ) :
    planarRotate (-(Real.pi / 8)) p ∈ outerOctagon t ↔
      p ∈ rotatedSquare (Real.pi / 8) t ∨ p ∈ rotatedSquare (3 * Real.pi / 8) t := by
  rw [outerOctagon_def, Set.mem_union]
  have h1 : planarRotate (-(Real.pi / 8)) p ∈ integrationSquare t ↔
      p ∈ rotatedSquare (Real.pi / 8) t := by
    rw [rotatedSquare_def]; rfl
  have h2 : planarRotate (-(Real.pi / 8)) p ∈ rotatedSquare (Real.pi / 4) t ↔
      p ∈ rotatedSquare (3 * Real.pi / 8) t := by
    simp only [rotatedSquare_def, Set.mem_ofPred_eq, ← planarRotate_add,
      show -(Real.pi / 4) + -(Real.pi / 8) = -(3 * Real.pi / 8) by ring]
  rw [h1, h2]

private theorem mem_halfStepInner16Gon_iff (t : ℝ) (p : ℝ × ℝ) :
    p ∈ halfStepInner16Gon t ↔
      p ∈ outerOctagon t ∧ planarRotate (-(Real.pi / 8)) p ∈ outerOctagon t := by
  rw [halfStepInner16Gon_def]; rfl

private theorem mem_halfStepOuter16Gon_iff (t : ℝ) (p : ℝ × ℝ) :
    p ∈ halfStepOuter16Gon t ↔
      p ∈ outerOctagon t ∨ planarRotate (-(Real.pi / 8)) p ∈ outerOctagon t := by
  rw [halfStepOuter16Gon_def]; rfl

/-- The inner half-step 16-angle figure equals the $N = 4, n = 3$ order-statistic region
`iteratedSquareRegion 4 3 t`. -/
theorem halfStepInner16Gon_eq_iteratedSquareRegion (t : ℝ) :
    halfStepInner16Gon t = iteratedSquareRegion 4 3 t := by
  classical
  ext p
  rw [mem_halfStepInner16Gon_iff, planarRotate_neg_pi_div_eight_mem_outerOctagon_iff,
    outerOctagon_def, Set.mem_union]
  simp only [iteratedSquareRegion_def, Set.mem_ofPred_eq, filter_range_four_card,
    mem_rotatedSquare_zero_mul, mem_rotatedSquare_four_one,
    mem_rotatedSquare_four_two, mem_rotatedSquare_four_three]
  refine count4_ge2_of_imp _ _ _ _ ?_ ?_
  · intro h0 h2
    rcases lt_or_ge t 0 with ht | ht
    · rw [rotatedSquare_eq_empty_of_neg ht] at h2; exact absurd h2 (Set.notMem_empty p)
    · have hp_in : p ∈ innerOctagon t := by rw [innerOctagon_def]; exact ⟨h0, h2⟩
      have hdisk := innerOctagon_subset_integrationDisk ht hp_in
      rw [mem_integrationDisk_iff, ← planarRotate_sq_add_sq (-(Real.pi / 8)) p,
        ← mem_integrationDisk_iff] at hdisk
      exact (planarRotate_neg_pi_div_eight_mem_outerOctagon_iff t p).mp
        (integrationDisk_subset_outerOctagon ht hdisk)
  · intro h1 h3
    rcases lt_or_ge t 0 with ht | ht
    · rw [rotatedSquare_eq_empty_of_neg ht] at h1; exact absurd h1 (Set.notMem_empty p)
    · have hq1 : planarRotate (-(Real.pi / 8)) p ∈ integrationSquare t := by
        rw [rotatedSquare_def, Set.mem_ofPred_eq] at h1; exact h1
      have hq2 : planarRotate (-(Real.pi / 8)) p ∈ rotatedSquare (Real.pi / 4) t := by
        rw [rotatedSquare_def, Set.mem_ofPred_eq, ← planarRotate_add,
          show -(Real.pi / 4) + -(Real.pi / 8) = -(3 * Real.pi / 8) by ring]
        rw [rotatedSquare_def, Set.mem_ofPred_eq] at h3; exact h3
      have hq_in : planarRotate (-(Real.pi / 8)) p ∈ innerOctagon t := by
        rw [innerOctagon_def]; exact ⟨hq1, hq2⟩
      have hdisk := innerOctagon_subset_integrationDisk ht hq_in
      rw [mem_integrationDisk_iff, planarRotate_sq_add_sq] at hdisk
      have hp_outer := integrationDisk_subset_outerOctagon ht (mem_integrationDisk_iff.mpr hdisk)
      rwa [outerOctagon_def, Set.mem_union] at hp_outer

/-- The outer half-step 16-angle figure equals the $N = 4, n = 4$ order-statistic region
`iteratedSquareRegion 4 4 t`. -/
theorem halfStepOuter16Gon_eq_iteratedSquareRegion (t : ℝ) :
    halfStepOuter16Gon t = iteratedSquareRegion 4 4 t := by
  classical
  ext p
  rw [mem_halfStepOuter16Gon_iff, planarRotate_neg_pi_div_eight_mem_outerOctagon_iff,
    outerOctagon_def, Set.mem_union]
  simp only [iteratedSquareRegion_def, Set.mem_ofPred_eq, filter_range_four_card,
    mem_rotatedSquare_zero_mul, mem_rotatedSquare_four_one,
    mem_rotatedSquare_four_two, mem_rotatedSquare_four_three]
  exact count4_ge1 _ _ _ _

/-! ### Rotational invariance and half-step inclusion-exclusion identities -/

private noncomputable def planarRotateCLM (θ : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]).toContinuousLinearMap

private theorem planarRotateCLM_apply (θ : ℝ) (p : ℝ × ℝ) :
    planarRotateCLM θ p = planarRotate θ p := by
  unfold planarRotateCLM; rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> simp [planarRotate_def, sub_eq_add_neg]

private theorem hasFDerivAt_planarRotate (θ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (planarRotate θ) (planarRotateCLM θ) p := by
  have hfun : planarRotate θ = ⇑(planarRotateCLM θ) := by ext q <;> rw [planarRotateCLM_apply]
  rw [hfun]; exact (planarRotateCLM θ).hasFDerivAt

private theorem det_planarRotateCLM (θ : ℝ) : (planarRotateCLM θ).det = 1 := by
  unfold planarRotateCLM
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  linear_combination Real.cos_sq_add_sin_sq θ

private theorem planarRotate_injective (θ : ℝ) : Function.Injective (planarRotate θ) :=
  fun _ _ hpq ↦ by simpa using congr_arg (planarRotate (-θ)) hpq

private theorem continuous_planarRotate (θ : ℝ) : Continuous (planarRotate θ) := by
  have hfun : planarRotate θ = ⇑(planarRotateCLM θ) := by ext q <;> rw [planarRotateCLM_apply]
  rw [hfun]; exact (planarRotateCLM θ).continuous

private theorem setIntegral_preimage_planarRotate_gaussDensity2D (θ : ℝ) {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) :
    (∫ p in {p : ℝ × ℝ | planarRotate (-θ) p ∈ A}, gaussDensity2D p) =
      ∫ p in A, gaussDensity2D p := by
  have himg : {p : ℝ × ℝ | planarRotate (-θ) p ∈ A} = planarRotate θ '' A := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun hp ↦ ⟨planarRotate (-θ) p, hp, planarRotate_planarRotate_neg θ p⟩,
      by rintro ⟨q, hq, rfl⟩; rwa [planarRotate_neg_planarRotate]⟩
  rw [himg,
    integral_image_eq_integral_abs_det_fderiv_smul volume hA
      (fun p _ ↦ (hasFDerivAt_planarRotate θ p).hasFDerivWithinAt)
      (planarRotate_injective θ).injOn]
  simp only [det_planarRotateCLM, abs_one, one_smul, gaussDensity2D_planarRotate]

private theorem measurableSet_outerOctagon (t : ℝ) : MeasurableSet (outerOctagon t) := by
  rw [outerOctagon_def]
  exact (measurableSet_integrationSquare t).union (measurableSet_rotatedSquare (Real.pi / 4) t)

/-- Half-step inclusion-exclusion identity between `halfStepOuter16GonProb t`,
`halfStepInner16GonProb t`, and `outerOctagonProb t` (`gauss.tex` Section 5, lines 234–249,
analog of Eq. (14)). -/
theorem halfStepOuter16GonProb_add_halfStepInner16GonProb (t : ℝ) :
    halfStepOuter16GonProb t + halfStepInner16GonProb t = 2 * outerOctagonProb t := by
  rw [halfStepOuter16GonProb_def, halfStepInner16GonProb_def,
    halfStepOuter16Gon_def, halfStepInner16Gon_def]
  set A : Set (ℝ × ℝ) := outerOctagon t
  set B : Set (ℝ × ℝ) := {p : ℝ × ℝ | planarRotate (-(Real.pi / 8)) p ∈ outerOctagon t}
  have hA : MeasurableSet A := measurableSet_outerOctagon t
  have hB : MeasurableSet B := hA.preimage (continuous_planarRotate (-(Real.pi / 8))).measurable
  have hunion : A ∪ B = (A \ B) ∪ B := by ext p; simp
  have h1 :
      (∫ p in A ∪ B, gaussDensity2D p) =
        (∫ p in A \ B, gaussDensity2D p) + ∫ p in B, gaussDensity2D p := by
    rw [hunion]
    exact setIntegral_union disjoint_sdiff_self_left hB
      integrable_gaussDensity2D.integrableOn integrable_gaussDensity2D.integrableOn
  have h2 :
      (∫ p in A ∩ B, gaussDensity2D p) + (∫ p in A \ B, gaussDensity2D p) =
        ∫ p in A, gaussDensity2D p :=
    integral_inter_add_sdiff hB integrable_gaussDensity2D.integrableOn
  have hIntA : (∫ p in A, gaussDensity2D p) = outerOctagonProb t := by
    rw [outerOctagonProb_def]
  have hIntB : (∫ p in B, gaussDensity2D p) = outerOctagonProb t := by
    rw [outerOctagonProb_def]
    exact setIntegral_preimage_planarRotate_gaussDensity2D (Real.pi / 8) hA
  linarith

/-- Combined half-step probability identity
$2\,\omega(t) + P_{\mathrm{in},16}(t) + P_{\mathrm{out},16}(t) = 4 P^2(t)$ for $t \ge 0$
(`gauss.tex` Eqs. (14) and (23), lines 234–273). -/
theorem halfStepGeometric_prob_identity {t : ℝ} (ht : 0 ≤ t) :
    2 * innerOctagonProb t + halfStepInner16GonProb t + halfStepOuter16GonProb t =
      4 * gaussProb t ^ 2 := by
  linarith [halfStepOuter16GonProb_add_halfStepInner16GonProb t,
    outerOctagonProb_add_innerOctagonProb ht]

/-! ### Unconditional canonical half-step representation and strict width bounds -/

/-- `halfStepInner16GonWidth t` equals `iteratedSquareWidth 4 3 t`. -/
theorem halfStepInner16GonWidth_eq_iteratedSquareWidth (t : ℝ) :
    halfStepInner16GonWidth t = iteratedSquareWidth 4 3 t := by
  rw [halfStepInner16GonWidth_def, iteratedSquareWidth_def,
    halfStepInner16GonProb_def, iteratedSquareProb_def,
    halfStepInner16Gon_eq_iteratedSquareRegion]

/-- `halfStepOuter16GonWidth t` equals `iteratedSquareWidth 4 4 t`. -/
theorem halfStepOuter16GonWidth_eq_iteratedSquareWidth (t : ℝ) :
    halfStepOuter16GonWidth t = iteratedSquareWidth 4 4 t := by
  rw [halfStepOuter16GonWidth_def, iteratedSquareWidth_def,
    halfStepOuter16GonProb_def, iteratedSquareProb_def,
    halfStepOuter16Gon_eq_iteratedSquareRegion]

/-- Unconditional canonical half-step representation $P(t) = P_{\mathrm{half}}(k_2(t), k_3(t),
k_4(t), t)$ for all $t > 0$ (`gauss.tex` Eq. (23)). -/
theorem gaussProb_eq_gaussApproxHalfStep_geometric {t : ℝ} (ht : 0 < t) :
    gaussProb t =
      gaussApproxHalfStep (innerOctagonWidth t) (halfStepInner16GonWidth t)
        (halfStepOuter16GonWidth t) t := by
  have hP3 : halfStepInner16GonProb t = iteratedSquareProb 4 3 t := by
    rw [halfStepInner16GonProb_def, iteratedSquareProb_def,
      halfStepInner16Gon_eq_iteratedSquareRegion]
  have hP4 : halfStepOuter16GonProb t = iteratedSquareProb 4 4 t := by
    rw [halfStepOuter16GonProb_def, iteratedSquareProb_def,
      halfStepOuter16Gon_eq_iteratedSquareRegion]
  obtain ⟨h3_nn, h3_lt⟩ :=
    iteratedSquareProb_bounds (N := 4) (n := 3) (by decide) (by decide) (by decide) t
  obtain ⟨h4_nn, h4_lt⟩ :=
    iteratedSquareProb_bounds (N := 4) (n := 4) (by decide) (by decide) (by decide) t
  rw [← hP3] at h3_nn h3_lt
  rw [← hP4] at h4_nn h4_lt
  have he2 := innerOctagonProb_eq_one_sub_exp ht
  have he3 := prob_eq_one_sub_exp_of_width ht h3_nn h3_lt (halfStepInner16GonWidth_def t)
  have he4 := prob_eq_one_sub_exp_of_width ht h4_nn h4_lt (halfStepOuter16GonWidth_def t)
  have hid := halfStepGeometric_prob_identity ht.le
  have hsq : gaussProb t ^ 2 =
      gaussApproxHalfStepSq (innerOctagonWidth t) (halfStepInner16GonWidth t)
        (halfStepOuter16GonWidth t) t := by
    rw [gaussApproxHalfStepSq_def]; linarith
  rw [gaussApproxHalfStep_def, ← hsq, Real.sqrt_sq (gaussProb_nonneg ht.le)]

/-- Unconditional strict geometric bounds on the canonical half-step effective widths:
$1 < k_2(t) < 1/\cos(\pi/8) < k_3(t) < 1/\cos(3\pi/16) < k_4(t) < \sqrt{2}$ for all $t > 0$
(`gauss.tex` Eqs. (19)–(21)). -/
theorem halfStepGeometricWidths_bounds {t : ℝ} (ht : 0 < t) :
    (1 < innerOctagonWidth t ∧ innerOctagonWidth t < (Real.cos (Real.pi / 8))⁻¹) ∧
      ((Real.cos (Real.pi / 8))⁻¹ < halfStepInner16GonWidth t ∧
        halfStepInner16GonWidth t < (Real.cos (3 * Real.pi / 16))⁻¹) ∧
      ((Real.cos (3 * Real.pi / 16))⁻¹ < halfStepOuter16GonWidth t ∧
        halfStepOuter16GonWidth t < Real.sqrt 2) := by
  have hspec := (iteratedSquareWidths_spec (by decide : 0 < 4) ht).2
  have hb3 := hspec 3 (by decide)
  have hb4 := hspec 4 (by decide)
  have h43 : partitionKMax 4 3 = (Real.cos (3 * Real.pi / 16))⁻¹ := by
    rw [partitionKMax_def]; congr 2; push_cast; ring
  have h34 : partitionKMin 4 4 = (Real.cos (3 * Real.pi / 16))⁻¹ := by
    rw [partitionKMin_succ, h43]
  have h44 : partitionKMax 4 4 = Real.sqrt 2 := partitionKMax_self (by decide)
  rw [← halfStepInner16GonWidth_eq_iteratedSquareWidth, partitionKMin_four_three_eq, h43] at hb3
  rw [← halfStepOuter16GonWidth_eq_iteratedSquareWidth, h34, h44] at hb4
  exact ⟨(octagonWidths_bounds ht).1, hb3, hb4⟩

/-! ### Counterexamples for the literal $\pi / 16$ rotation at `gauss.tex` line 234 -/

private theorem cos_three_pi_div_sixteen_pos : 0 < Real.cos (3 * Real.pi / 16) := by
  apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [Real.pi_pos]

private theorem cos_seven_pi_div_thirtytwo_pos : 0 < Real.cos (7 * Real.pi / 32) := by
  apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [Real.pi_pos]

/-- Counterexample showing that rotating `outerOctagon t` by the literal angle $\pi / 16$ written at
`gauss.tex` line 234 fails the inner 16-gon disk inclusion $D(t / \cos(3\pi / 16))$. -/
theorem not_outerOctagon_inter_rotPiDiv16_subset_disk {t : ℝ} (ht : 0 < t) :
    ¬ (outerOctagon t ∩ {p : ℝ × ℝ | planarRotate (-(Real.pi / 16)) p ∈ outerOctagon t} ⊆
      integrationDisk (t / Real.cos (3 * Real.pi / 16))) := by
  intro hsub
  set r : ℝ := t / Real.cos (7 * Real.pi / 32)
  set φ : ℝ := Real.pi / 32
  set p : ℝ × ℝ := (r * Real.cos φ, r * Real.sin φ)
  have hcos7_pos : 0 < Real.cos (7 * Real.pi / 32) := cos_seven_pi_div_thirtytwo_pos
  have hr_pos : 0 < r := div_pos ht hcos7_pos
  have hrcos7 : r * Real.cos (7 * Real.pi / 32) = t := div_mul_cancel₀ t hcos7_pos.ne'
  have hsin_le_cos : Real.sin (7 * Real.pi / 32) ≤ Real.cos (7 * Real.pi / 32) := by
    have h1 : Real.sin (7 * Real.pi / 32) ≤ Real.sin (Real.pi / 4) :=
      Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    have h2 : Real.cos (Real.pi / 4) ≤ Real.cos (7 * Real.pi / 32) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    linarith [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsin_nn : 0 ≤ Real.sin (7 * Real.pi / 32) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hrsin_nn : 0 ≤ r * Real.sin (7 * Real.pi / 32) := mul_nonneg hr_pos.le hsin_nn
  have hrsin_le : r * Real.sin (7 * Real.pi / 32) ≤ t :=
    (mul_le_mul_of_nonneg_left hsin_le_cos hr_pos.le).trans_eq hrcos7
  have hp_rot4 : p ∈ rotatedSquare (Real.pi / 4) t := by
    rw [rotatedSquare_def, Set.mem_ofPred_eq]
    dsimp only [p]
    rw [planarRotate_polar,
      show φ + -(Real.pi / 4) = -(7 * Real.pi / 32) by dsimp only [φ]; ring,
      Real.cos_neg, Real.sin_neg, mem_integrationSquare_iff, hrcos7]
    exact ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, by linarith⟩⟩
  have hp_rot16 : planarRotate (-(Real.pi / 16)) p ∈ rotatedSquare (Real.pi / 4) t := by
    rw [rotatedSquare_def, Set.mem_ofPred_eq, ← planarRotate_add]
    dsimp only [p]
    rw [planarRotate_polar,
      show φ + (-(Real.pi / 4) + -(Real.pi / 16)) = -(Real.pi / 2 - 7 * Real.pi / 32) by
        dsimp only [φ]; ring,
      Real.cos_neg, Real.cos_pi_div_two_sub, Real.sin_neg, Real.sin_pi_div_two_sub,
      mem_integrationSquare_iff]
    dsimp only
    rw [mul_neg, hrcos7]
    exact ⟨⟨by linarith, hrsin_le⟩, ⟨by linarith, by linarith⟩⟩
  have hp_mem :
      p ∈ outerOctagon t ∩ {q : ℝ × ℝ | planarRotate (-(Real.pi / 16)) q ∈ outerOctagon t} :=
    ⟨by rw [outerOctagon_def]; right; exact hp_rot4,
      by rw [Set.mem_ofPred_eq, outerOctagon_def]; right; exact hp_rot16⟩
  have hp_disk := hsub hp_mem
  rw [mem_integrationDisk_iff] at hp_disk
  have hp_sq : p.1 ^ 2 + p.2 ^ 2 = r ^ 2 := by
    dsimp only [p]; linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ
  rw [hp_sq] at hp_disk
  have hcos_lt : Real.cos (7 * Real.pi / 32) < Real.cos (3 * Real.pi / 16) :=
    Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  have hr_gt : t / Real.cos (3 * Real.pi / 16) < r :=
    div_lt_div_of_pos_left ht hcos7_pos hcos_lt
  have hR_pos : 0 < t / Real.cos (3 * Real.pi / 16) :=
    div_pos ht cos_three_pi_div_sixteen_pos
  nlinarith

/-- Counterexample showing that rotating `outerOctagon t` by the literal angle $\pi / 16$ written at
`gauss.tex` line 234 fails to cover the disk $D(t / \cos(3\pi / 16))$ in the union. -/
theorem not_disk_subset_outerOctagon_union_rotPiDiv16 {t : ℝ} (ht : 0 < t) :
    ¬ (integrationDisk (t / Real.cos (3 * Real.pi / 16)) ⊆
      outerOctagon t ∪ {p : ℝ × ℝ | planarRotate (-(Real.pi / 16)) p ∈ outerOctagon t}) := by
  intro hsub
  set r : ℝ := t / Real.cos (3 * Real.pi / 16)
  set φ : ℝ := 5 * Real.pi / 32
  set p : ℝ × ℝ := (r * Real.cos φ, r * Real.sin φ)
  have hcos3_pos : 0 < Real.cos (3 * Real.pi / 16) := cos_three_pi_div_sixteen_pos
  have hr_pos : 0 < r := div_pos ht hcos3_pos
  have hrcos3 : r * Real.cos (3 * Real.pi / 16) = t := div_mul_cancel₀ t hcos3_pos.ne'
  have hp_disk : p ∈ integrationDisk (t / Real.cos (3 * Real.pi / 16)) := by
    rw [mem_integrationDisk_iff]
    dsimp only [p, r]; linear_combination (t / Real.cos (3 * Real.pi / 16)) ^ 2 *
      Real.cos_sq_add_sin_sq φ
  have hcos5_gt : t < r * Real.cos (5 * Real.pi / 32) := by
    have hlt : Real.cos (3 * Real.pi / 16) < Real.cos (5 * Real.pi / 32) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    calc t = r * Real.cos (3 * Real.pi / 16) := hrcos3.symm
      _ < r * Real.cos (5 * Real.pi / 32) := mul_lt_mul_of_pos_left hlt hr_pos
  have hcos3_gt : t < r * Real.cos (3 * Real.pi / 32) := by
    have hlt : Real.cos (3 * Real.pi / 16) < Real.cos (3 * Real.pi / 32) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    calc t = r * Real.cos (3 * Real.pi / 16) := hrcos3.symm
      _ < r * Real.cos (3 * Real.pi / 32) := mul_lt_mul_of_pos_left hlt hr_pos
  have hnot0 : p ∉ integrationSquare t := by
    rw [mem_integrationSquare_iff]; intro h; dsimp only [p, φ] at h; linarith [h.1.2]
  have hnot2 : p ∉ rotatedSquare (Real.pi / 4) t := by
    rw [rotatedSquare_def, Set.mem_ofPred_eq]
    dsimp only [p]
    rw [planarRotate_polar,
      show φ + -(Real.pi / 4) = -(3 * Real.pi / 32) by dsimp only [φ]; ring,
      Real.cos_neg, mem_integrationSquare_iff]
    intro h; linarith [h.1.2]
  have hnot1 : planarRotate (-(Real.pi / 16)) p ∉ integrationSquare t := by
    dsimp only [p]
    rw [planarRotate_polar,
      show φ + -(Real.pi / 16) = 3 * Real.pi / 32 by dsimp only [φ]; ring,
      mem_integrationSquare_iff]
    intro h; linarith [h.1.2]
  have hnot3 : planarRotate (-(Real.pi / 16)) p ∉ rotatedSquare (Real.pi / 4) t := by
    rw [rotatedSquare_def, Set.mem_ofPred_eq, ← planarRotate_add]
    dsimp only [p]
    rw [planarRotate_polar,
      show φ + (-(Real.pi / 4) + -(Real.pi / 16)) = -(5 * Real.pi / 32) by dsimp only [φ]; ring,
      Real.cos_neg, mem_integrationSquare_iff]
    intro h; linarith [h.1.2]
  rcases hsub hp_disk with hp_outer | hp_rot16
  · rw [outerOctagon_def, Set.mem_union] at hp_outer
    exact hp_outer.elim hnot0 hnot2
  · rw [Set.mem_ofPred_eq, outerOctagon_def, Set.mem_union] at hp_rot16
    exact hp_rot16.elim hnot1 hnot3

end Papers.arxiv_2202_12394
