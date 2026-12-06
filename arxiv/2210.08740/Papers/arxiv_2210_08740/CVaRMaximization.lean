module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Peter W. Glynn, "Risk-Sensitive
   Markov Decision Processes with Long-Run CVaR Criterion", arXiv:2210.08740 (v1),
   https://arxiv.org/abs/2210.08740v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.SionMinimax
public import Papers.arxiv_2210_08740.BilevelOptimality

/-!
# Long-Run CVaR Maximization via Minimax Interchange

Formalizes Section 4.2 (Eq. (31), Eq. (32), Eq. (33),
and Lemma 5 at `CVaR_MDP_v16.tex:1011-1065`) of Li Xia and Peter W. Glynn, *"Risk-Sensitive
Markov Decision Processes with Long-Run CVaR Criterion"* (`arXiv:2210.08740v1`), under standard Lean
axioms:

- Cost bounds $\underline{c} = \min_{i, a} c(i, a)$ (`cMin`) and
  $\overline{c} = \max_{i, a} c(i, a)$ (`cMax`), and the compact convex polytope $\mathbb{X}$
  of feasible steady-state state-action occupancy vectors (`occupancyFeasibleSet`).
- Reduction of the inner Rockafellar–Uryasev minimization from $y \in \mathbb{R}$ to
  $y \in [\underline{c}, \overline{c}]$ (`cvarMax_eq_maximin_Icc`).
- Minimax value interchange (`maximin_eq_minimax_cvarMax`) and saddle-point existence
  $(y^*, x^*) \in [\underline{c}, \overline{c}] \times \mathbb{X}$ (`exists_saddlePoint_cvarMax`,
  Lemma 5).
- Maximin reformulation (`randomizedLongRunCVaRSet_eq_image_sInf_pseudoCVaR`,
  `sSup_randomizedLongRunCVaRSet_eq_sSup_sInf_pseudoCVaR`) and attainment of the maximum
  long-run $\mathrm{CVaR}$ by a stationary
  randomized policy $\pi^*$ realizing $x^*$
  (`sSup_randomizedLongRunCVaRSet_eq_minimax_and_saddlePoint`).

## Main declarations

- `Papers.arxiv_2210_08740.cMin`, `Papers.arxiv_2210_08740.cMax`: minimum and maximum one-step
  costs $\underline{c}$ and $\overline{c}$.
- `Papers.arxiv_2210_08740.occupancyFeasibleSet`,
  `Papers.arxiv_2210_08740.convex_occupancyFeasibleSet`,
  `Papers.arxiv_2210_08740.isCompact_occupancyFeasibleSet`,
  `Papers.arxiv_2210_08740.nonempty_occupancyFeasibleSet`: feasible occupancy polytope
  $\mathbb{X}$ and its convexity, compactness, and nonemptiness.
- `Papers.arxiv_2210_08740.occupancyPseudoCVaR_eq_sum_of_sum_eq_one`: equivalence between
  `occupancyPseudoCVaR` and the pseudo-cost weighted sum when occupancy weights sum to `1`.
- `Papers.arxiv_2210_08740.cvarMax_eq_maximin_Icc`,
  `Papers.arxiv_2210_08740.maximin_eq_minimax_cvarMax`,
  `Papers.arxiv_2210_08740.exists_saddlePoint_cvarMax`: domain restriction to
  $[\underline{c}, \overline{c}]$, minimax interchange, and saddle-point existence.
- `Papers.arxiv_2210_08740.randomizedLongRunCVaRSet_eq_image_sInf_pseudoCVaR`,
  `Papers.arxiv_2210_08740.sSup_randomizedLongRunCVaRSet_eq_sSup_sInf_pseudoCVaR`,
  `Papers.arxiv_2210_08740.sSup_randomizedLongRunCVaRSet_eq_minimax_and_saddlePoint`:
  maximin reformulations and policy attainment.

## Source correspondence

- Eq. (31) (`CVaR_MDP_v16.tex:1016-1022`): `randomizedLongRunCVaRSet_eq_image_sInf_pseudoCVaR`,
  `sSup_randomizedLongRunCVaRSet_eq_minimax_and_saddlePoint`.
- Eq. (32) (`CVaR_MDP_v16.tex:1025-1029`): `occupancyPseudoCVaR_eq_sum_of_sum_eq_one`,
  `sSup_randomizedLongRunCVaRSet_eq_sSup_sInf_pseudoCVaR`.
- Eq. (33) (`CVaR_MDP_v16.tex:1039-1043`), Lemma 5 (`CVaR_MDP_v16.tex:1061-1065`): `cMin`,
  `cMax`, `occupancyFeasibleSet`, `convex_occupancyFeasibleSet`, `isCompact_occupancyFeasibleSet`,
  `nonempty_occupancyFeasibleSet`, `cvarMax_eq_maximin_Icc`, `maximin_eq_minimax_cvarMax`,
  `exists_saddlePoint_cvarMax`, `sSup_randomizedLongRunCVaRSet_eq_minimax_and_saddlePoint`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_08740

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix Topology

/-! ### 1. Section 4.2: Long-Run CVaR Maximization via Minimax Theorem -/

section CVaRMaximizationMinimax

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Minimum one-step cost $\underline{c} := \min_{i, a} c(i, a)$. -/
@[expose] noncomputable def cMin [Nonempty S] [Nonempty A] (c : S → A → ℝ) : ℝ :=
  (costRange c).min' (nonempty_costRange c)

omit [DecidableEq S] in
/-- Definitional equality for `Papers.arxiv_2210_08740.cMin`. -/
lemma cMin_def [Nonempty S] [Nonempty A] (c : S → A → ℝ) :
    cMin c = (costRange c).min' (nonempty_costRange c) :=
  rfl

/-- Maximum one-step cost $\overline{c} := \max_{i, a} c(i, a)$. -/
@[expose] noncomputable def cMax [Nonempty S] [Nonempty A] (c : S → A → ℝ) : ℝ :=
  (costRange c).max' (nonempty_costRange c)

omit [DecidableEq S] in
/-- Definitional equality for `Papers.arxiv_2210_08740.cMax`. -/
lemma cMax_def [Nonempty S] [Nonempty A] (c : S → A → ℝ) :
    cMax c = (costRange c).max' (nonempty_costRange c) :=
  rfl

omit [DecidableEq S] in
lemma cMin_le_cost [Nonempty S] [Nonempty A] (c : S → A → ℝ) (s : S) (a : A) :
    cMin c ≤ c s a := by
  rw [cMin_def]
  exact Finset.min'_le _ _ ((mem_costRange_iff c _).mpr ⟨s, a, rfl⟩)

omit [DecidableEq S] in
lemma cost_le_cMax [Nonempty S] [Nonempty A] (c : S → A → ℝ) (s : S) (a : A) :
    c s a ≤ cMax c := by
  rw [cMax_def]
  exact Finset.le_max' _ _ ((mem_costRange_iff c _).mpr ⟨s, a, rfl⟩)

omit [DecidableEq S] in
lemma cMin_le_cMax [Nonempty S] [Nonempty A] (c : S → A → ℝ) :
    cMin c ≤ cMax c := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨a⟩ := ‹Nonempty A›
  exact (cMin_le_cost c s a).trans (cost_le_cMax c s a)

/-- Feasible domain $\mathbb{X}$ of steady-state state-action occupancy vectors
(`unichainOccupancyLPMatrix P *ᵥ x = 1`, $x \ge 0$) in Eq. (33) (`CVaR_MDP_v16.tex:1039-1043`). -/
@[expose] def occupancyFeasibleSet (P : S → A → S → ℝ) : Set (S × A → ℝ) :=
  {x : S × A → ℝ |
    LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x}

/-- Definitional equality for `Papers.arxiv_2210_08740.occupancyFeasibleSet`. -/
lemma occupancyFeasibleSet_def (P : S → A → S → ℝ) :
    occupancyFeasibleSet P =
      {x : S × A → ℝ |
        LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2210_08740.occupancyFeasibleSet`. -/
@[simp, grind =]
lemma mem_occupancyFeasibleSet_iff (P : S → A → S → ℝ) (x : S × A → ℝ) :
    x ∈ occupancyFeasibleSet P ↔
      LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x :=
  Iff.rfl

omit [DecidableEq S] in
/-- Whenever the occupancy weights sum to `1`, `occupancyPseudoCVaR c α x y` equals the
pseudo-cost weighted sum $\sum_{i, a} x(i, a)\tilde{c}(y, i, a)$. -/
lemma occupancyPseudoCVaR_eq_sum_of_sum_eq_one (c : S → A → ℝ) (α : ℝ)
    {x : S × A → ℝ} (hx : ∑ sa : S × A, x sa = 1) (y : ℝ) :
    occupancyPseudoCVaR c α x y = ∑ sa : S × A, x sa * pseudoCost c α y sa.1 sa.2 := by
  rw [occupancyPseudoCVaR_apply]
  have hsum :
      ∑ sa : S × A, x sa * pseudoCost c α y sa.1 sa.2 =
        (∑ sa : S × A, x sa) * y +
          (1 - α)⁻¹ * ∑ sa : S × A, x sa * max (c sa.1 sa.2 - y) 0 := by
    simp_rw [pseudoCost_apply, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun sa _ ↦ by ring
  simpa only [hx, one_mul] using hsum.symm

/-- $\mathbb{X}$ is convex. -/
theorem convex_occupancyFeasibleSet [Nonempty S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) :
    Convex ℝ (occupancyFeasibleSet P) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_occupancyFeasibleSet_iff,
    isPrimalFeasible_unichainOccupancyLPMatrix_iff hP] at hx hy ⊢
  refine ⟨fun sa ↦ add_nonneg (mul_nonneg ha (hx.1 sa)) (mul_nonneg hb (hy.1 sa)), fun i ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hx.2.1 i, hy.2.1 i]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun act _ ↦ by ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2.2, hy.2.2]
    linarith

/-- $\mathbb{X}$ is compact in `S × A → ℝ`. -/
theorem isCompact_occupancyFeasibleSet [Nonempty S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) :
    IsCompact (occupancyFeasibleSet P) := by
  have hsub : occupancyFeasibleSet P ⊆ Set.pi Set.univ fun _ : S × A ↦ Set.Icc (0 : ℝ) 1 := by
    intro x hx sa _
    rw [mem_occupancyFeasibleSet_iff, isPrimalFeasible_unichainOccupancyLPMatrix_iff hP] at hx
    refine ⟨hx.1 sa, ?_⟩
    have hle : x sa ≤ ∑ sa' : S × A, x sa' :=
      Finset.single_le_sum (fun sa' _ ↦ hx.1 sa') (Finset.mem_univ sa)
    linarith [hx.2.2]
  have hclosed : IsClosed (occupancyFeasibleSet P) := by
    have heq : occupancyFeasibleSet P =
        (⋂ sa : S × A, {x : S × A → ℝ | 0 ≤ x sa}) ∩
        (⋂ i : S, {x : S × A → ℝ | ∑ a : A, x (i, a) = ∑ j : S, ∑ a : A, P j a i * x (j, a)}) ∩
        {x : S × A → ℝ | ∑ sa : S × A, x sa = 1} := by
      ext x
      simp only [mem_occupancyFeasibleSet_iff, isPrimalFeasible_unichainOccupancyLPMatrix_iff hP,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      tauto
    rw [heq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun sa ↦ isClosed_le continuous_const (continuous_apply sa)
    · refine isClosed_iInter fun i ↦ isClosed_eq ?_ ?_ <;> fun_prop
    · exact isClosed_eq (by fun_prop) continuous_const
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- $\mathbb{X}$ is nonempty whenever `P` is a unichain MDP and `A` is nonempty. -/
theorem nonempty_occupancyFeasibleSet [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P) :
    (occupancyFeasibleSet P).Nonempty := by
  have : Nonempty S := hU.nonempty_state
  obtain ⟨d₀⟩ : Nonempty (S → A) := inferInstance
  exact ⟨policyStateActionOccupancy (hU.isUnichain_deterministic d₀),
    isPrimalFeasible_policyStateActionOccupancy hU.isMDPTransitionKernel
      (isStochasticMatrix_deterministicPolicyMatrix d₀) _⟩

/-- For any $x \in \mathbb{X}$ and $\alpha \in (0, 1)$, the infimum of $f(x, y)$ over
$y \in \mathbb{R}$ coincides with its infimum over the compact interval
$[\underline{c}, \overline{c}]$. -/
theorem cvarMax_eq_maximin_Icc [Nonempty S] [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {x : S × A → ℝ} (hx : x ∈ occupancyFeasibleSet P) :
    sInf (Set.range (occupancyPseudoCVaR c α x)) =
      sInf ((occupancyPseudoCVaR c α x) '' Set.Icc (cMin c) (cMax c)) := by
  rw [mem_occupancyFeasibleSet_iff, isPrimalFeasible_unichainOccupancyLPMatrix_iff hP] at hx
  obtain ⟨hx_nn, _, hx_sum⟩ := hx
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hbound (y : ℝ) :
      ∃ y' ∈ Set.Icc (cMin c) (cMax c),
        occupancyPseudoCVaR c α x y' ≤ occupancyPseudoCVaR c α x y := by
    by_cases hlt : y < cMin c
    · refine ⟨cMin c, ⟨le_rfl, cMin_le_cMax c⟩, ?_⟩
      have heq_y : occupancyPseudoCVaR c α x y =
          y + (1 - α)⁻¹ * ∑ sa : S × A, x sa * (c sa.1 sa.2 - y) := by
        rw [occupancyPseudoCVaR_apply]
        congr 2
        refine Finset.sum_congr rfl fun sa _ ↦ congrArg _ ?_
        exact max_eq_left (sub_nonneg.mpr (hlt.le.trans (cMin_le_cost c sa.1 sa.2)))
      have heq_cmin : occupancyPseudoCVaR c α x (cMin c) =
          cMin c + (1 - α)⁻¹ * ∑ sa : S × A, x sa * (c sa.1 sa.2 - cMin c) := by
        rw [occupancyPseudoCVaR_apply]
        congr 2
        refine Finset.sum_congr rfl fun sa _ ↦ congrArg _ ?_
        exact max_eq_left (sub_nonneg.mpr (cMin_le_cost c sa.1 sa.2))
      have hsum_diff :
          (∑ sa : S × A, x sa * (c sa.1 sa.2 - cMin c)) -
            ∑ sa : S × A, x sa * (c sa.1 sa.2 - y) =
          -(cMin c - y) := by
        rw [← Finset.sum_sub_distrib]
        have hterm (sa : S × A) :
            x sa * (c sa.1 sa.2 - cMin c) - x sa * (c sa.1 sa.2 - y) =
              x sa * -(cMin c - y) := by ring
        simp_rw [hterm, ← Finset.sum_mul, hx_sum, one_mul]
      have hmul_le : (1 - α)⁻¹ * -(cMin c - y) ≤ -(cMin c - y) := by
        have h1_le : 1 ≤ (1 - α)⁻¹ := (one_le_inv₀ h1α).mpr (by linarith [hα.1])
        nlinarith [hlt]
      have hdiff_cvar :
          occupancyPseudoCVaR c α x (cMin c) - occupancyPseudoCVaR c α x y =
            (cMin c - y) + (1 - α)⁻¹ * -(cMin c - y) := by
        rw [heq_cmin, heq_y, ← hsum_diff]; ring
      linarith
    · push Not at hlt
      by_cases hgt : cMax c < y
      · refine ⟨cMax c, ⟨cMin_le_cMax c, le_rfl⟩, ?_⟩
        have heq_y : occupancyPseudoCVaR c α x y = y := by
          rw [occupancyPseudoCVaR_apply]
          have h0 : ∑ sa : S × A, x sa * max (c sa.1 sa.2 - y) 0 = 0 :=
            Finset.sum_eq_zero fun sa _ ↦ by
              rw [max_eq_right (sub_nonpos.mpr ((cost_le_cMax c sa.1 sa.2).trans hgt.le)),
                mul_zero]
          rw [h0, mul_zero, add_zero]
        have heq_cmax : occupancyPseudoCVaR c α x (cMax c) = cMax c := by
          rw [occupancyPseudoCVaR_apply]
          have h0 : ∑ sa : S × A, x sa * max (c sa.1 sa.2 - cMax c) 0 = 0 :=
            Finset.sum_eq_zero fun sa _ ↦ by
              rw [max_eq_right (sub_nonpos.mpr (cost_le_cMax c sa.1 sa.2)), mul_zero]
          rw [h0, mul_zero, add_zero]
        rw [heq_cmax, heq_y]
        exact hgt.le
      · push Not at hgt
        exact ⟨y, ⟨hlt, hgt⟩, le_rfl⟩
  have hIcc_ne : ((occupancyPseudoCVaR c α x) '' Set.Icc (cMin c) (cMax c)).Nonempty :=
    ⟨occupancyPseudoCVaR c α x (cMin c), cMin c, ⟨le_rfl, cMin_le_cMax c⟩, rfl⟩
  have hIcc_bdd : BddBelow ((occupancyPseudoCVaR c α x) '' Set.Icc (cMin c) (cMax c)) := by
    refine ⟨cMin c, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [occupancyPseudoCVaR_apply]
    have hnn : 0 ≤ (1 - α)⁻¹ * ∑ sa : S × A, x sa * max (c sa.1 sa.2 - y) 0 :=
      mul_nonneg (inv_nonneg.mpr h1α.le)
        (Finset.sum_nonneg fun sa _ ↦ mul_nonneg (hx_nn sa) (le_max_right _ _))
    linarith [hy.1]
  have hrange_bdd : BddBelow (Set.range (occupancyPseudoCVaR c α x)) := by
    refine ⟨cMin c, ?_⟩
    rintro _ ⟨y, rfl⟩
    obtain ⟨y', hy', hle⟩ := hbound y
    refine le_trans ?_ hle
    rw [occupancyPseudoCVaR_apply]
    have hnn : 0 ≤ (1 - α)⁻¹ * ∑ sa : S × A, x sa * max (c sa.1 sa.2 - y') 0 :=
      mul_nonneg (inv_nonneg.mpr h1α.le)
        (Finset.sum_nonneg fun sa _ ↦ mul_nonneg (hx_nn sa) (le_max_right _ _))
    linarith [hy'.1]
  apply le_antisymm
  · refine le_csInf hIcc_ne ?_
    rintro _ ⟨y, _, rfl⟩
    exact csInf_le hrange_bdd ⟨y, rfl⟩
  · refine le_csInf ⟨occupancyPseudoCVaR c α x (cMin c), cMin c, rfl⟩ ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨y', hy', hle⟩ := hbound y
    exact (csInf_le hIcc_bdd ⟨y', hy', rfl⟩).trans hle

private lemma convexOn_occupancyPseudoCVaR [Nonempty S] [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {x : S × A → ℝ} (hx : x ∈ occupancyFeasibleSet P) :
    ConvexOn ℝ (Set.Icc (cMin c) (cMax c)) (fun y ↦ occupancyPseudoCVaR c α x y) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  rw [mem_occupancyFeasibleSet_iff, isPrimalFeasible_unichainOccupancyLPMatrix_iff hP] at hx
  refine ⟨convex_Icc _ _, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [occupancyPseudoCVaR_apply, smul_eq_mul]
  have hmax_conv (sa : S × A) :
      max (c sa.1 sa.2 - (a * y₁ + b * y₂)) 0 ≤
        a * max (c sa.1 sa.2 - y₁) 0 + b * max (c sa.1 sa.2 - y₂) 0 := by
    have hlin : c sa.1 sa.2 - (a * y₁ + b * y₂) =
        a * (c sa.1 sa.2 - y₁) + b * (c sa.1 sa.2 - y₂) := by
      calc
        c sa.1 sa.2 - (a * y₁ + b * y₂)
          = (a + b) * c sa.1 sa.2 - (a * y₁ + b * y₂) := by rw [hab, one_mul]
        _ = a * (c sa.1 sa.2 - y₁) + b * (c sa.1 sa.2 - y₂) := by ring
    rw [hlin]
    refine (max_le_max (add_le_add (mul_le_mul_of_nonneg_left
        (le_max_left (c sa.1 sa.2 - y₁) (0 : ℝ)) ha)
      (mul_le_mul_of_nonneg_left (le_max_left (c sa.1 sa.2 - y₂) (0 : ℝ)) hb))
      (le_refl (0 : ℝ))).trans_eq ?_
    exact max_eq_left (add_nonneg
      (mul_nonneg ha (le_max_right (c sa.1 sa.2 - y₁) (0 : ℝ)))
      (mul_nonneg hb (le_max_right (c sa.1 sa.2 - y₂) (0 : ℝ))))
  have hsum_le : ∑ sa : S × A, x sa * max (c sa.1 sa.2 - (a * y₁ + b * y₂)) 0 ≤
      a * (∑ sa : S × A, x sa * max (c sa.1 sa.2 - y₁) 0) +
      b * (∑ sa : S × A, x sa * max (c sa.1 sa.2 - y₂) 0) := by
    calc
      ∑ sa : S × A, x sa * max (c sa.1 sa.2 - (a * y₁ + b * y₂)) 0
        ≤ ∑ sa : S × A, x sa *
            (a * max (c sa.1 sa.2 - y₁) 0 + b * max (c sa.1 sa.2 - y₂) 0) :=
          Finset.sum_le_sum fun sa _ ↦ mul_le_mul_of_nonneg_left (hmax_conv sa) (hx.1 sa)
      _ = a * (∑ sa : S × A, x sa * max (c sa.1 sa.2 - y₁) 0) +
          b * (∑ sa : S × A, x sa * max (c sa.1 sa.2 - y₂) 0) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun sa _ ↦ by ring
  have hmul_sum := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h1α.le)
  linarith

private lemma concaveOn_occupancyPseudoCVaR [Nonempty S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (α y : ℝ) :
    ConcaveOn ℝ (occupancyFeasibleSet P) (fun x ↦ occupancyPseudoCVaR c α x y) := by
  refine ⟨convex_occupancyFeasibleSet hP, fun x₁ _ x₂ _ a b _ _ hab ↦ ?_⟩
  simp only [occupancyPseudoCVaR_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hy_eq : a * y + b * y = y := by linear_combination y * hab
  linarith

/-- **Minimax interchange for long-run CVaR maximization** (unlabeled Lemma in Section 4.2,
lines 1061–1065): the saddle-point kernel
$f(x, y) := y + \frac{1}{1 - \alpha} \sum_{i, a} x(i, a)\max(c(i, a) - y, 0)$ is linear
(hence concave and continuous) in $x \in \mathbb{X}$ and convex (and continuous) in
$y \in [\underline{c}, \overline{c}]$, so von Neumann / Sion's minimax theorem gives
$\max_{x \in \mathbb{X}} \min_{y \in [\underline{c}, \overline{c}]} f(x, y) =
\min_{y \in [\underline{c}, \overline{c}]} \max_{x \in \mathbb{X}} f(x, y)$. -/
theorem maximin_eq_minimax_cvarMax [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    have : Nonempty S := hU.nonempty_state
    GameTheory.maximinValue (Set.Icc (cMin c) (cMax c)) (occupancyFeasibleSet P)
        (fun y x ↦ occupancyPseudoCVaR c α x y) =
      GameTheory.minimaxValue (Set.Icc (cMin c) (cMax c)) (occupancyFeasibleSet P)
        (fun y x ↦ occupancyPseudoCVaR c α x y) := by
  have : Nonempty S := hU.nonempty_state
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  exact Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn
    (E := ℝ) (F := S × A → ℝ)
    (X := Set.Icc (cMin c) (cMax c)) (Y := occupancyFeasibleSet P)
    (L := fun y x ↦ occupancyPseudoCVaR c α x y)
    (Set.nonempty_Icc.mpr (cMin_le_cMax c))
    (nonempty_occupancyFeasibleSet hU)
    (isCompact_occupancyFeasibleSet hU.isMDPTransitionKernel)
    (fun x hx ↦ by
      refine ⟨cMin c, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [mem_occupancyFeasibleSet_iff,
        isPrimalFeasible_unichainOccupancyLPMatrix_iff hU.isMDPTransitionKernel] at hx
      rw [occupancyPseudoCVaR_apply]
      have hnn : 0 ≤ (1 - α)⁻¹ * ∑ sa : S × A, x sa * max (c sa.1 sa.2 - y) 0 :=
        mul_nonneg (inv_nonneg.mpr h1α.le)
          (Finset.sum_nonneg fun sa _ ↦ mul_nonneg (hx.1 sa) (le_max_right _ _))
      linarith [hy.1])
    (fun x _ ↦ by
      simp only [occupancyPseudoCVaR_apply]
      fun_prop)
    (fun x hx ↦ convexOn_occupancyPseudoCVaR hU.isMDPTransitionKernel c hα hx)
    (fun y _ ↦ by
      simp only [occupancyPseudoCVaR_apply]
      fun_prop)
    (fun y _ ↦ concaveOn_occupancyPseudoCVaR hU.isMDPTransitionKernel c α y)

/-- **Saddle-point existence and minimax value identity for long-run CVaR maximization**
(Section 4.2 Lemma, lines 1061–1065): there exists a saddle point
$(y^*, x^*) \in [\underline{c}, \overline{c}] \times \mathbb{X}$ of
$f(x, y) := y + \frac{1}{1 - \alpha}\sum_{i, a} x(i, a)\max(c(i, a) - y, 0)$ whose value
equals both the maximin lower value and the minimax upper value. -/
theorem exists_saddlePoint_cvarMax [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    have : Nonempty S := hU.nonempty_state
    ∃ yStar ∈ Set.Icc (cMin c) (cMax c), ∃ xStar ∈ occupancyFeasibleSet P,
      IsSaddlePointOn (Set.Icc (cMin c) (cMax c)) (occupancyFeasibleSet P)
        (fun y x ↦ occupancyPseudoCVaR c α x y) yStar xStar ∧
      occupancyPseudoCVaR c α xStar yStar =
        GameTheory.maximinValue (Set.Icc (cMin c) (cMax c)) (occupancyFeasibleSet P)
          (fun y x ↦ occupancyPseudoCVaR c α x y) ∧
      occupancyPseudoCVaR c α xStar yStar =
        GameTheory.minimaxValue (Set.Icc (cMin c) (cMax c)) (occupancyFeasibleSet P)
          (fun y x ↦ occupancyPseudoCVaR c α x y) := by
  have : Nonempty S := hU.nonempty_state
  have hcont : ContinuousOn
      (Function.uncurry fun (y : ℝ) (x : S × A → ℝ) ↦ occupancyPseudoCVaR c α x y)
      (Set.Icc (cMin c) (cMax c) ×ˢ occupancyFeasibleSet P) := by
    refine Continuous.continuousOn ?_
    simp only [Function.uncurry_def, occupancyPseudoCVaR_apply]
    fun_prop
  obtain ⟨yStar, hyStar, xStar, hxStar, hsaddle, hmax, hmin⟩ :=
    GameTheory.exists_isSaddlePointOn_and_value_of_quasiconvexOn_quasiconcaveOn
      (Set.nonempty_Icc.mpr (cMin_le_cMax c))
      isCompact_Icc
      (nonempty_occupancyFeasibleSet hU)
      (isCompact_occupancyFeasibleSet hU.isMDPTransitionKernel)
      hcont
      (fun x hx ↦ (convexOn_occupancyPseudoCVaR hU.isMDPTransitionKernel c hα hx).quasiconvexOn)
      (fun y _ ↦ (concaveOn_occupancyPseudoCVaR hU.isMDPTransitionKernel c α y).quasiconcaveOn)
  exact ⟨yStar, hyStar, xStar, hxStar, hsaddle, hmax.symm, hmin⟩

/-- **Attainment of maximum long-run CVaR and minimax equality**: in an ergodic MDP
(`IsErgodicMDP P`), there
exists a saddle point $(y^*, x^*) \in [\underline{c}, \overline{c}] \times \mathbb{X}$ and an
optimal randomized stationary policy $\pi^*$ realizing $x^*$ whose long-run $\mathrm{CVaR}$
attains the global maximum over $\mathcal{D}$ and coincides with both the maximin and minimax
values. -/
theorem sSup_randomizedLongRunCVaRSet_eq_minimax_and_saddlePoint [Nonempty A]
    {P : S → A → S → ℝ} (hE : IsErgodicMDP P) (c : S → A → ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    have : Nonempty S := hE.nonempty_state
    ∃ (yStar : ℝ) (xStar : S × A → ℝ) (πStar : Matrix S A ℝ) (hπStar : IsStochasticMatrix πStar),
      yStar ∈ Set.Icc (cMin c) (cMax c) ∧
      xStar ∈ occupancyFeasibleSet P ∧
      IsSaddlePointOn (Set.Icc (cMin c) (cMax c)) (occupancyFeasibleSet P)
        (fun y x ↦ occupancyPseudoCVaR c α x y) yStar xStar ∧
      policyStateActionOccupancy (hE.isUnichainMDP.isUnichain_stochastic hπStar) = xStar ∧
      IsGreatest (randomizedLongRunCVaRSet hE.isUnichainMDP c α)
        (longRunCVaR c α (hE.isUnichainMDP.isUnichain_stochastic hπStar)) ∧
      sSup (randomizedLongRunCVaRSet hE.isUnichainMDP c α) =
        GameTheory.maximinValue (Set.Icc (cMin c) (cMax c)) (occupancyFeasibleSet P)
          (fun y x ↦ occupancyPseudoCVaR c α x y) ∧
      sSup (randomizedLongRunCVaRSet hE.isUnichainMDP c α) =
        GameTheory.minimaxValue (Set.Icc (cMin c) (cMax c)) (occupancyFeasibleSet P)
          (fun y x ↦ occupancyPseudoCVaR c α x y) := by
  have : Nonempty S := hE.nonempty_state
  let hU := hE.isUnichainMDP
  obtain ⟨yStar, hyStar, xStar, hxStar, hsaddle, hmax_eq, hmin_eq⟩ :=
    exists_saddlePoint_cvarMax hU c hα
  have hxStar_lp :
      LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) xStar := by
    simpa only [mem_occupancyFeasibleSet_iff] using hxStar
  obtain ⟨πStar, hπStar, hstatStar⟩ := bilevel_lp_equivalence hU hxStar_lp
  let hPπStar := hU.isUnichain_stochastic hπStar
  have hcvar_eq_inf : ∀ {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π),
      let hPπ := hU.isUnichain_stochastic hπ
      longRunCVaR c α hPπ =
        sInf ((occupancyPseudoCVaR c α (policyStateActionOccupancy hPπ)) ''
          Set.Icc (cMin c) (cMax c)) := by
    intro π hπ hPπ
    have hx : policyStateActionOccupancy hPπ ∈ occupancyFeasibleSet P :=
      isPrimalFeasible_policyStateActionOccupancy hE.isMDPTransitionKernel hπ hPπ
    have hleast := isLeast_range_pseudoCVaR c hα hπ hPπ
    have hfun : pseudoCVaR c α hPπ = occupancyPseudoCVaR c α (policyStateActionOccupancy hPπ) :=
      funext fun y ↦ (occupancyPseudoCVaR_policyStateActionOccupancy c α hπ hPπ y).symm
    rw [hfun] at hleast
    rw [← hleast.csInf_eq]
    exact cvarMax_eq_maximin_Icc hE.isMDPTransitionKernel c hα hx
  have hcvar_le : ∀ {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π),
      longRunCVaR c α (hU.isUnichain_stochastic hπ) ≤
        occupancyPseudoCVaR c α xStar yStar := by
    intro π hπ
    let hPπ := hU.isUnichain_stochastic hπ
    have hx : policyStateActionOccupancy hPπ ∈ occupancyFeasibleSet P :=
      isPrimalFeasible_policyStateActionOccupancy hE.isMDPTransitionKernel hπ hPπ
    have hleast := isLeast_range_pseudoCVaR c hα hπ hPπ
    have hfun : pseudoCVaR c α hPπ = occupancyPseudoCVaR c α (policyStateActionOccupancy hPπ) :=
      funext fun y ↦ (occupancyPseudoCVaR_policyStateActionOccupancy c α hπ hPπ y).symm
    rw [hfun] at hleast
    have hbdd :
        BddBelow ((occupancyPseudoCVaR c α (policyStateActionOccupancy hPπ)) ''
          Set.Icc (cMin c) (cMax c)) :=
      hleast.bddBelow.mono (Set.image_subset_range _ _)
    calc
      longRunCVaR c α hPπ
        = sInf ((occupancyPseudoCVaR c α (policyStateActionOccupancy hPπ)) ''
            Set.Icc (cMin c) (cMax c)) := hcvar_eq_inf hπ
      _ ≤ occupancyPseudoCVaR c α (policyStateActionOccupancy hPπ) yStar :=
          csInf_le hbdd ⟨yStar, hyStar, rfl⟩
      _ ≤ occupancyPseudoCVaR c α xStar yStar :=
          hsaddle yStar hyStar (policyStateActionOccupancy hPπ) hx
  have hvalStar : longRunCVaR c α hPπStar = occupancyPseudoCVaR c α xStar yStar := by
    refine le_antisymm (hcvar_le hπStar) ?_
    rw [hcvar_eq_inf hπStar, hstatStar]
    refine le_csInf ⟨occupancyPseudoCVaR c α xStar yStar, yStar, hyStar, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hsaddle y hy xStar hxStar
  have hgreat : IsGreatest (randomizedLongRunCVaRSet hU c α) (longRunCVaR c α hPπStar) := by
    rw [randomizedLongRunCVaRSet_def]
    refine ⟨⟨πStar, hπStar, rfl⟩, ?_⟩
    rintro _ ⟨π, hπ, rfl⟩
    exact (hcvar_le hπ).trans hvalStar.symm.le
  have hsup : sSup (randomizedLongRunCVaRSet hU c α) = occupancyPseudoCVaR c α xStar yStar :=
    hgreat.csSup_eq.trans hvalStar
  exact ⟨yStar, xStar, πStar, hπStar, hyStar, hxStar, hsaddle, hstatStar, hgreat,
    hsup.trans hmax_eq, hsup.trans hmin_eq⟩

/-- **Bilevel minimax reformulation of the achievable long-run CVaR set**: for any unichain MDP
and $\alpha \in (0, 1)$, the set
`randomizedLongRunCVaRSet hU c α` of long-run $\mathrm{CVaR}$ values over all randomized
stationary policies coincides with
$\{\inf_{y \in \mathbb{R}} \widetilde{\mathrm{CVaR}}^\pi(y) : \pi \in \mathcal{D}\}$. -/
theorem randomizedLongRunCVaRSet_eq_image_sInf_pseudoCVaR {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    randomizedLongRunCVaRSet hU c α =
      {v : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
        v = sInf (Set.range (pseudoCVaR c α (hU.isUnichain_stochastic hπ)))} := by
  ext v
  simp only [randomizedLongRunCVaRSet_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨π, hπ, rfl⟩
    exact ⟨π, hπ, (isLeast_range_pseudoCVaR c hα hπ (hU.isUnichain_stochastic hπ)).csInf_eq.symm⟩
  · rintro ⟨π, hπ, rfl⟩
    exact ⟨π, hπ, (isLeast_range_pseudoCVaR c hα hπ (hU.isUnichain_stochastic hπ)).csInf_eq⟩

/-- **Maximin conversion of long-run CVaR maximization**:
$\sup_{\pi \in \mathcal{D}} \mathrm{CVaR}^\pi =
\sup_{\pi \in \mathcal{D}} \inf_{y \in \mathbb{R}} \widetilde{\mathrm{CVaR}}^\pi(y)$. -/
theorem sSup_randomizedLongRunCVaRSet_eq_sSup_sInf_pseudoCVaR {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    sSup (randomizedLongRunCVaRSet hU c α) =
      sSup {v : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
        v = sInf (Set.range (pseudoCVaR c α (hU.isUnichain_stochastic hπ)))} :=
  congrArg sSup (randomizedLongRunCVaRSet_eq_image_sInf_pseudoCVaR hU c hα)

end CVaRMaximizationMinimax

end Papers.arxiv_2210_08740
