module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Turner, Thorsten Koch, Felipe Serrano,
   Michael Winkler, "Adaptive Cut Selection in Mixed-Integer Linear Programming",
   arXiv:2202.10962v3, https://arxiv.org/abs/2202.10962. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10962.CuttingPlane

import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linter.Lint
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Parameter Discretizations, Main Theorem, Corollary, and SCIP Default Cut Selector

Formalization of finite `λ`-discretizations and unexplored parameter sets, Equation (39),
Theorem 3.1, pairwise-disjoint good-cut intervals (Equation (40)), Corollary 1, and the summarized
SCIP default cut selector Algorithm 1 (Section 4) of Mark Turner, Thorsten Koch, Felipe Serrano, and
Michael Winkler, *Adaptive Cut Selection in Mixed-Integer Linear Programming*
(`main.tex`, `arXiv:2202.10962v3`).

## Main declarations

- **Finite discretizations & unexplored intervals**: `IsLambdaDiscretization`,
  `lambdaDiscretizationGaps`, `exists_open_ball_subset_Ioo_diff_finset`.
- **Main theorem & corollary**: `exists_d_lambdaUb_maxA_eq`,
  `exists_epsHat_lambdaInterval_subset_Ioo`, `adaptive_cut_selection_main_theorem`,
  `adaptive_cut_selection_disjoint_intervals`, `not_solvesToIntOptimality_reverseShiftedMaxA`,
  `corollary_no_lambda_solves_family`.
- **SCIP default cut selector (Section 4, Algorithm 1)**: `scipArgmaxCut`,
  `cutParallelism`, `scipCutScoreWithIncumbent`, `scipFilterParallel`, `scipPrefilterForced`,
  `scipGreedyLoop`, `scipDefaultCutSelector`, `scipDefaultCutSelector_snd_eq_length`,
  `scipDefaultCutSelector_not_too_parallel_forced`,
  `scipDefaultCutSelector_single_round_eq_selectRoundCut`.

## Source correspondence

- `main.tex` (`arXiv:2202.10962v3`):
  - Finite discretization `Λ` and `Λ̃` (`lines 169–175`):
    `IsLambdaDiscretization`, `lambdaDiscretizationGaps`.
  - Equation (39) (`lines 971–973`): `exists_d_lambdaUb_maxA_eq`.
  - Equation (40) (`lines 975–981`) & Theorem 3.1 (`lines 163–166, 951–985`):
    `exists_epsHat_lambdaInterval_subset_Ioo`,
    `adaptive_cut_selection_main_theorem`, `adaptive_cut_selection_disjoint_intervals`.
  - Corollary 1 (`lines 987–999`): `not_solvesToIntOptimality_reverseShiftedMaxA`,
    `corollary_no_lambda_solves_family`.
  - Section 4 & Algorithm 1 (`lines 179–220`): `cutParallelism`,
    `scipCutScoreWithIncumbent`, `scipDefaultCutSelector`,
    `scipDefaultCutSelector_snd_eq_length`, `scipDefaultCutSelector_not_too_parallel_forced`,
    `scipDefaultCutSelector_single_round_eq_selectRoundCut`.
-/

public section

namespace Papers.arxiv_2202_10962

open Optimization

/-! ### 1. Finite parameter discretizations and unexplored intervals -/

section Discretization

/-- A finite grid discretization `Λ ⊆ [0, 1]` of the cut-scoring weight `λ`. -/
@[nolint defsWithUnderscore]
def IsLambdaDiscretization (Λ : Finset ℝ) : Prop :=
  (Λ : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1

lemma isLambdaDiscretization_def (Λ : Finset ℝ) :
    IsLambdaDiscretization Λ = ((Λ : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1) := by rfl

@[simp, grind =] lemma isLambdaDiscretization_iff (Λ : Finset ℝ) :
    IsLambdaDiscretization Λ ↔ (Λ : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by rfl

/-- The unexplored parameter set `Λ̃ = [0, 1] \ Λ` complement to a finite discretization `Λ`. -/
@[nolint defsWithUnderscore]
def lambdaDiscretizationGaps (Λ : Finset ℝ) : Set ℝ :=
  Set.Icc (0 : ℝ) 1 \ (Λ : Set ℝ)

lemma lambdaDiscretizationGaps_def (Λ : Finset ℝ) :
    lambdaDiscretizationGaps Λ = Set.Icc (0 : ℝ) 1 \ (Λ : Set ℝ) := by rfl

@[simp, grind =] lemma mem_lambdaDiscretizationGaps_iff (Λ : Finset ℝ) (lam : ℝ) :
    lam ∈ lambdaDiscretizationGaps Λ ↔ lam ∈ Set.Icc (0 : ℝ) 1 ∧ lam ∉ Λ := by rfl

/-- Every nonempty open interval `(α, β)` contains an open ball `(c - δ, c + δ)` avoiding any
finite set `Λ : Finset ℝ`. -/
theorem exists_open_ball_subset_Ioo_diff_finset {α β : ℝ} (h : α < β) (Λ : Finset ℝ) :
    ∃ c ∈ Set.Ioo α β, ∃ δ > 0, Set.Ioo (c - δ) (c + δ) ⊆ Set.Ioo α β \ (Λ : Set ℝ) := by
  have hinf : (Set.Ioo α β \ (Λ : Set ℝ)).Infinite := (Set.Ioo_infinite h).sdiff Λ.finite_toSet
  obtain ⟨c, hc⟩ := hinf.nonempty
  have hopen : IsOpen (Set.Ioo α β \ (Λ : Set ℝ)) :=
    isOpen_Ioo.inter Λ.finite_toSet.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen c hc
  rw [Real.ball_eq_Ioo] at hball
  exact ⟨c, hc.1, δ, hδ, hball⟩

end Discretization

/-! ### 2. Intermediate-value solvability, main theorem, and corollary -/

section MainTheoremAndCorollary

/-- For every `lam ∈ [lambdaUb (maxA 0) 0, lambdaUb (maxA 1) 1]`, there exists `d' ∈ [0, 1]` with
`lambdaUb (maxA d') d' = lam`. -/
theorem exists_d_lambdaUb_maxA_eq {lam : ℝ}
    (hlam : lam ∈ Set.Icc (lambdaUb (maxA 0) 0) (lambdaUb (maxA 1) 1)) :
    ∃ d' ∈ Set.Icc (0 : ℝ) 1, lambdaUb (maxA d') d' = lam := by
  obtain ⟨d', hd', heq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    continuousOn_lambdaUb_maxA hlam
  exact ⟨d', hd', heq⟩

/-- Continuity perturbation around `(maxA d', d')`: if `lambdaUb (maxA d') d' ∈ (u, v)`, then for
sufficiently small `epsHat ∈ (0, maxA d')`, the non-degenerate interval
`lambdaInterval (shiftedMaxA d' epsHat) d'` lies strictly inside `(u, v)`. -/
theorem exists_epsHat_lambdaInterval_subset_Ioo {d' u v : ℝ} (hd' : d' ∈ Set.Icc (0 : ℝ) 1)
    (huv : lambdaUb (maxA d') d' ∈ Set.Ioo u v) :
    ∃ η ∈ Set.Ioo (0 : ℝ) (maxA d'), ∀ epsHat ∈ Set.Ioc (0 : ℝ) η,
      lambdaInterval (shiftedMaxA d' epsHat) d' ⊆ Set.Ioo u v := by
  set c := lambdaUb (maxA d') d'
  have hc_lb : lambdaLb (maxA d') d' = c := (lambdaUb_maxA_eq_lambdaLb_maxA hd').symm
  let dom : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ maxA p.2}
  let φ : ℝ → ℝ × ℝ := fun e ↦ (shiftedMaxA d' e, d')
  have hφ_cont : Continuous φ := by
    refine Continuous.prodMk ?_ continuous_const
    rw [funext (shiftedMaxA_def d')]; fun_prop
  have hmaps : Set.MapsTo φ (Set.Icc (0 : ℝ) (maxA d')) dom := fun e he ↦ by
    refine ⟨hd', ?_, ?_⟩
    · dsimp [φ]; rw [shiftedMaxA_def]; linarith [he.2]
    · dsimp [φ]; rw [shiftedMaxA_def]; linarith [he.1]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (maxA d') := ⟨le_rfl, (maxA_pos hd').le⟩
  have hcontLb : ContinuousWithinAt (fun e ↦ lambdaLb (shiftedMaxA d' e) d')
      (Set.Icc (0 : ℝ) (maxA d')) 0 :=
    (continuousOn_lambdaLb.comp hφ_cont.continuousOn hmaps) 0 h0_mem
  have hcontUb : ContinuousWithinAt (fun e ↦ lambdaUb (shiftedMaxA d' e) d')
      (Set.Icc (0 : ℝ) (maxA d')) 0 :=
    (continuousOn_lambdaUb.comp hφ_cont.continuousOn hmaps) 0 h0_mem
  let rad := min (c - u) (v - c)
  have hrad : 0 < rad := lt_min (sub_pos.mpr huv.1) (sub_pos.mpr huv.2)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp hcontLb rad hrad
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp hcontUb rad hrad
  let η := min (maxA d' / 2) (min (δ₁ / 2) (δ₂ / 2))
  have hη_pos : 0 < η := lt_min (half_pos (maxA_pos hd'))
    (lt_min (half_pos hδ₁) (half_pos hδ₂))
  have hη_lt : η < maxA d' := lt_of_le_of_lt (min_le_left _ _) (half_lt_self (maxA_pos hd'))
  refine ⟨η, ⟨hη_pos, hη_lt⟩, fun e he lam hlam ↦ ?_⟩
  have heIcc : e ∈ Set.Icc (0 : ℝ) (maxA d') := ⟨he.1.le, le_trans he.2 hη_lt.le⟩
  have he_lt1 : dist e 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos he.1]
    exact lt_of_le_of_lt (le_trans he.2 (le_trans (min_le_right _ _) (min_le_left _ _)))
      (half_lt_self hδ₁)
  have he_lt2 : dist e 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos he.1]
    exact lt_of_le_of_lt (le_trans he.2 (le_trans (min_le_right _ _) (min_le_right _ _)))
      (half_lt_self hδ₂)
  have hdLb := hb₁ heIcc he_lt1
  have hdUb := hb₂ heIcc he_lt2
  simp only [shiftedMaxA_def, sub_zero, hc_lb, Real.dist_eq] at hdLb hdUb
  rw [← shiftedMaxA_def] at hdLb hdUb
  have hlb_gt : u < lambdaLb (shiftedMaxA d' e) d' := by
    linarith [(abs_lt.mp hdLb).1, show rad ≤ c - u from min_le_left _ _]
  have hub_lt : lambdaUb (shiftedMaxA d' e) d' < v := by
    linarith [(abs_lt.mp hdUb).2, show rad ≤ v - c from min_le_right _ _]
  rw [mem_lambdaInterval_iff] at hlam
  exact ⟨lt_of_lt_of_le hlb_gt hlam.1, lt_of_le_of_lt hlam.2 hub_lt⟩

/-- For any finite discretization `Λ : Finset ℝ` of `λ`, there exist an admissible shift sequence
`eps : ℕ → ℝ` (yielding the infinite family-wide valid cut pool `allCandidateCuts eps`), an
injective infinite family `k ↦ mipInstance (aSeq k) d'` of MILP instances (`0 ≤ aSeq k < maxA d'`,
`d' ∈ [0, 1]`), and an infinite set `altLambdas ⊆ lambdaDiscretizationGaps Λ` such that under the
single-cut pure cutting-plane process, every instance in the family fails to solve to integer
optimality for every `lam ∈ Λ`, while every instance solves to integer optimality for every
`lam ∈ altLambdas`. -/
theorem adaptive_cut_selection_main_theorem (Λ : Finset ℝ) :
    ∃ (eps : ℕ → ℝ) (aSeq : ℕ → ℝ) (d' : ℝ) (altLambdas : Set ℝ),
      IsValidEpsSeq eps ∧
      d' ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ k, 0 ≤ aSeq k ∧ aSeq k < maxA d') ∧
      Function.Injective (fun k ↦ mipInstance (aSeq k) d') ∧
      (Set.range fun k ↦ mipInstance (aSeq k) d').Infinite ∧
      (allCandidateCuts eps).Infinite ∧
      (∀ k, ∀ c ∈ allCandidateCuts eps, c.ValidFor (mipInstance (aSeq k) d').intFeasibleSet) ∧
      altLambdas ⊆ lambdaDiscretizationGaps Λ ∧
      altLambdas.Infinite ∧
      (∀ k, ∀ lam ∈ Λ, ¬ SolvesToIntOptimality (aSeq k) d' lam eps) ∧
      (∀ k, ∀ lam ∈ altLambdas, SolvesToIntOptimality (aSeq k) d' lam eps) := by
  obtain ⟨eps, heps⟩ := exists_isValidEpsSeq
  have h0_mem := lambdaUb_mem_Ioo (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (maxA_pos ⟨le_rfl, zero_le_one⟩).le (by linarith)
  have h1_mem := lambdaUb_mem_Ioo (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
    (maxA_pos ⟨zero_le_one, le_rfl⟩).le (by linarith)
  obtain ⟨c, hcIoo, δ, hδ, hball⟩ := exists_open_ball_subset_Ioo_diff_finset
    lambdaUb_maxA_zero_lt_one Λ
  obtain ⟨d', hd', hd'_eq⟩ := exists_d_lambdaUb_maxA_eq ⟨hcIoo.1.le, hcIoo.2.le⟩
  obtain ⟨η, hη, hη_sub⟩ := exists_epsHat_lambdaInterval_subset_Ioo hd'
    (by rw [hd'_eq]; exact ⟨by linarith, by linarith⟩ :
      lambdaUb (maxA d') d' ∈ Set.Ioo (c - δ) (c + δ))
  let a₀ := shiftedMaxA d' η
  have ha₀_pos : 0 < a₀ := by dsimp [a₀]; rw [shiftedMaxA_def]; linarith [hη.2]
  have ha₀_lt : a₀ < maxA d' := by dsimp [a₀]; rw [shiftedMaxA_def]; linarith [hη.1]
  have hI₀_sub : lambdaInterval a₀ d' ⊆ Set.Ioo (c - δ) (c + δ) :=
    hη_sub η ⟨hη.1, le_rfl⟩
  have hlen_pos : 0 < lambdaUb a₀ d' - lambdaLb a₀ d' :=
    lambdaUb_sub_lambdaLb_shiftedMaxA_pos hd' hη.1 hη.2.le
  have hlb₀_in : lambdaLb a₀ d' ∈ Set.Ioo (c - δ) (c + δ) :=
    hI₀_sub ((mem_lambdaInterval_iff a₀ d' _).mpr ⟨le_rfl, by linarith⟩)
  have hub₀_in : lambdaUb a₀ d' ∈ Set.Ioo (c - δ) (c + δ) :=
    hI₀_sub ((mem_lambdaInterval_iff a₀ d' _).mpr ⟨by linarith, le_rfl⟩)
  let q := (lambdaUb a₀ d' - lambdaLb a₀ d') / 4
  have hq : 0 < q := by dsimp [q]; linarith
  let altLambdas : Set ℝ := Set.Icc (lambdaLb a₀ d' + q) (lambdaUb a₀ d' - q)
  have halt_lt : lambdaLb a₀ d' + q < lambdaUb a₀ d' - q := by dsimp [q]; linarith
  let dom : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ maxA p.2}
  let ψ : ℝ → ℝ × ℝ := fun a ↦ (a, d')
  have hψ_cont : Continuous ψ := Continuous.prodMk continuous_id continuous_const
  have hψ_maps : Set.MapsTo ψ (Set.Icc (0 : ℝ) (maxA d')) dom := fun a ha ↦ ⟨hd', ha.1, ha.2⟩
  have ha₀_Icc : a₀ ∈ Set.Icc (0 : ℝ) (maxA d') := ⟨ha₀_pos.le, ha₀_lt.le⟩
  have hcontLb : ContinuousWithinAt (fun a ↦ lambdaLb a d') (Set.Icc (0 : ℝ) (maxA d')) a₀ :=
    (continuousOn_lambdaLb.comp hψ_cont.continuousOn hψ_maps) a₀ ha₀_Icc
  have hcontUb : ContinuousWithinAt (fun a ↦ lambdaUb a d') (Set.Icc (0 : ℝ) (maxA d')) a₀ :=
    (continuousOn_lambdaUb.comp hψ_cont.continuousOn hψ_maps) a₀ ha₀_Icc
  let rad := min q (min (lambdaLb a₀ d' - (c - δ)) ((c + δ) - lambdaUb a₀ d'))
  have hrad : 0 < rad := lt_min hq (lt_min (sub_pos.mpr hlb₀_in.1) (sub_pos.mpr hub₀_in.2))
  obtain ⟨r₁, hr₁, hbr₁⟩ := Metric.continuousWithinAt_iff.mp hcontLb rad hrad
  obtain ⟨r₂, hr₂, hbr₂⟩ := Metric.continuousWithinAt_iff.mp hcontUb rad hrad
  let ρ := min a₀ (min r₁ r₂)
  have hρ : 0 < ρ := lt_min ha₀_pos (lt_min hr₁ hr₂)
  let aSeq : ℕ → ℝ := fun k ↦ a₀ - ρ / ((k : ℝ) + 2)
  have haSeq_bounds : ∀ k, 0 ≤ aSeq k ∧ aSeq k < maxA d' := fun k ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv_pos : 0 < ρ / ((k : ℝ) + 2) := div_pos hρ (by linarith)
    have hdiv_lt : ρ / ((k : ℝ) + 2) < ρ := div_lt_self hρ (by linarith)
    have hρ_a₀ : ρ ≤ a₀ := min_le_left _ _
    dsimp [aSeq]; exact ⟨by linarith, by linarith⟩
  have haSeq_strict : StrictMono aSeq := fun j k hjk ↦ by
    have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hlt : (j : ℝ) + 2 < (k : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hjk 2
    dsimp [aSeq]; linarith [div_lt_div_of_pos_left hρ hj hlt]
  have hinj : Function.Injective (fun k ↦ mipInstance (aSeq k) d') := fun j k h ↦
    haSeq_strict.injective (mipInstance_inj_iff.mp h).1
  have hI_bounds : ∀ k, altLambdas ⊆ lambdaInterval (aSeq k) d' ∧
      lambdaInterval (aSeq k) d' ⊆ Set.Ioo (c - δ) (c + δ) := fun k ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdist_eq : dist (aSeq k) a₀ = ρ / ((k : ℝ) + 2) := by
      dsimp [aSeq]
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (div_pos hρ (by linarith))]
    have hdiv_lt : ρ / ((k : ℝ) + 2) < ρ := div_lt_self hρ (by linarith)
    have haIcc : aSeq k ∈ Set.Icc (0 : ℝ) (maxA d') :=
      ⟨(haSeq_bounds k).1, (haSeq_bounds k).2.le⟩
    have hd1 := hbr₁ haIcc (by
      rw [hdist_eq]
      exact lt_of_lt_of_le hdiv_lt (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hd2 := hbr₂ haIcc (by
      rw [hdist_eq]
      exact lt_of_lt_of_le hdiv_lt (le_trans (min_le_right _ _) (min_le_right _ _)))
    rw [Real.dist_eq] at hd1 hd2
    have hrad_q : rad ≤ q := min_le_left _ _
    have hrad_l : rad ≤ lambdaLb a₀ d' - (c - δ) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hrad_u : rad ≤ (c + δ) - lambdaUb a₀ d' :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hlb_upper : lambdaLb (aSeq k) d' < lambdaLb a₀ d' + q := by linarith [(abs_lt.mp hd1).2]
    have hlb_lower : c - δ < lambdaLb (aSeq k) d' := by linarith [(abs_lt.mp hd1).1]
    have hub_lower : lambdaUb a₀ d' - q < lambdaUb (aSeq k) d' := by linarith [(abs_lt.mp hd2).1]
    have hub_upper : lambdaUb (aSeq k) d' < c + δ := by linarith [(abs_lt.mp hd2).2]
    refine ⟨fun lam hlam ↦ (mem_lambdaInterval_iff _ _ _).mpr
        ⟨by linarith [hlam.1], by linarith [hlam.2]⟩,
      fun lam hlam ↦ ?_⟩
    rw [mem_lambdaInterval_iff] at hlam
    exact ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
  refine ⟨eps, aSeq, d', altLambdas, heps, hd', haSeq_bounds, hinj,
    Set.infinite_range_of_injective hinj, infinite_allCandidateCuts heps,
    fun k c hc ↦ allCandidateCuts_validFor heps (aSeq k) d' hc, ?_,
    Set.Icc_infinite halt_lt, ?_, ?_⟩
  · intro lam hlam
    have hmem := hball ((hI_bounds 0).2 ((hI_bounds 0).1 hlam))
    exact ⟨⟨le_trans h0_mem.1.le hmem.1.1.le, le_trans hmem.1.2.le h1_mem.2.le⟩, hmem.2⟩
  · intro k lam hlam hsol
    have hmemI := (solvesToIntOptimality_iff_mem_lambdaInterval hd' (haSeq_bounds k).1
      (haSeq_bounds k).2.le heps).mp hsol
    exact (hball ((hI_bounds k).2 hmemI)).2 hlam
  · intro k lam hlam
    exact (solvesToIntOptimality_iff_mem_lambdaInterval hd' (haSeq_bounds k).1
      (haSeq_bounds k).2.le heps).mpr ((hI_bounds k).1 hlam)

/-- Pairwise-disjoint interval refinement: for any finite discretization `Λ : Finset ℝ` and
admissible `eps : ℕ → ℝ`, there exist sequences `dSeq, epsHatSeq : ℕ → ℝ` defining an injective
family `k ↦ mipInstance (shiftedMaxA (dSeq k) (epsHatSeq k)) (dSeq k)` whose good-cut intervals
`lambdaInterval (shiftedMaxA (dSeq k) (epsHatSeq k)) (dSeq k)` are pairwise disjoint, have strictly
positive length (hence are infinite), lie inside `lambdaDiscretizationGaps Λ`, and exactly
characterize the parameter values `lam : ℝ` solving instance `k` to integer optimality. -/
theorem adaptive_cut_selection_disjoint_intervals (Λ : Finset ℝ) {eps : ℕ → ℝ}
    (heps : IsValidEpsSeq eps) :
    ∃ (dSeq epsHatSeq : ℕ → ℝ),
      (∀ k, dSeq k ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k, epsHatSeq k ∈ Set.Ioo (0 : ℝ) (maxA (dSeq k))) ∧
      Function.Injective (fun k ↦ mipInstance (shiftedMaxA (dSeq k) (epsHatSeq k)) (dSeq k)) ∧
      Pairwise (fun j k ↦ Disjoint
        (lambdaInterval (shiftedMaxA (dSeq j) (epsHatSeq j)) (dSeq j))
        (lambdaInterval (shiftedMaxA (dSeq k) (epsHatSeq k)) (dSeq k))) ∧
      ∀ k,
        0 < lambdaUb (shiftedMaxA (dSeq k) (epsHatSeq k)) (dSeq k) -
              lambdaLb (shiftedMaxA (dSeq k) (epsHatSeq k)) (dSeq k) ∧
        (lambdaInterval (shiftedMaxA (dSeq k) (epsHatSeq k)) (dSeq k)).Infinite ∧
        lambdaInterval (shiftedMaxA (dSeq k) (epsHatSeq k)) (dSeq k) ⊆
          lambdaDiscretizationGaps Λ ∧
        ∀ lam : ℝ,
          SolvesToIntOptimality (shiftedMaxA (dSeq k) (epsHatSeq k)) (dSeq k) lam eps ↔
            lam ∈ lambdaInterval (shiftedMaxA (dSeq k) (epsHatSeq k)) (dSeq k) := by
  have h0_mem := lambdaUb_mem_Ioo (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (maxA_pos ⟨le_rfl, zero_le_one⟩).le (by linarith)
  have h1_mem := lambdaUb_mem_Ioo (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
    (maxA_pos ⟨zero_le_one, le_rfl⟩).le (by linarith)
  obtain ⟨c, _, δ, hδ, hball⟩ := exists_open_ball_subset_Ioo_diff_finset
    lambdaUb_maxA_zero_lt_one Λ
  let u : ℕ → ℝ := fun k ↦ c + δ / (2 * ((k : ℝ) + 2))
  let v : ℕ → ℝ := fun k ↦ c + δ / (2 * ((k : ℝ) + 1))
  have huv_lt : ∀ k, u k < v k := fun k ↦ by
    have hk1 : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
    have hk12 : 2 * ((k : ℝ) + 1) < 2 * ((k : ℝ) + 2) := by linarith
    dsimp [u, v]; linarith [div_lt_div_of_pos_left hδ hk1 hk12]
  have huv_sub : ∀ k, Set.Ioo (u k) (v k) ⊆ Set.Ioo (c - δ) (c + δ) := fun k x hx ↦ by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hdiv_pos : 0 < δ / (2 * ((k : ℝ) + 2)) := div_pos hδ (by linarith)
    have hdiv_le : δ / (2 * ((k : ℝ) + 1)) ≤ δ / 2 :=
      div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
    dsimp [u, v] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hex : ∀ k : ℕ, ∃ p : ℝ × ℝ, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) (maxA p.1) ∧
      lambdaInterval (shiftedMaxA p.1 p.2) p.1 ⊆ Set.Ioo (u k) (v k) := fun k ↦ by
    let m := (u k + v k) / 2
    have hm_in : m ∈ Set.Ioo (u k) (v k) := by
      dsimp [m]; exact ⟨by linarith [huv_lt k], by linarith [huv_lt k]⟩
    have hm_range := (hball (huv_sub k hm_in)).1
    obtain ⟨d', hd', hd'_eq⟩ := exists_d_lambdaUb_maxA_eq ⟨hm_range.1.le, hm_range.2.le⟩
    obtain ⟨η, hη, hη_sub⟩ := exists_epsHat_lambdaInterval_subset_Ioo hd'
      (by rw [hd'_eq]; exact hm_in)
    exact ⟨(d', η), hd', hη, hη_sub η ⟨hη.1, le_rfl⟩⟩
  choose p hp using hex
  let dSeq : ℕ → ℝ := fun k ↦ (p k).1
  let epsHatSeq : ℕ → ℝ := fun k ↦ (p k).2
  have hdisj_uv : Pairwise fun j k ↦ Disjoint (Set.Ioo (u j) (v j)) (Set.Ioo (u k) (v k)) := by
    intro j k hjk; rw [Set.disjoint_left]; intro x hxj hxk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hle : (j : ℝ) + 2 ≤ (k : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hlt) 1
      have hdiv : δ / (2 * ((k : ℝ) + 1)) ≤ δ / (2 * ((j : ℝ) + 2)) :=
        div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith)
      dsimp [u, v] at hxj hxk; linarith [hxj.1, hxk.2]
    · have hle : (k : ℝ) + 2 ≤ (j : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hgt) 1
      have hdiv : δ / (2 * ((j : ℝ) + 1)) ≤ δ / (2 * ((k : ℝ) + 2)) :=
        div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith)
      dsimp [u, v] at hxj hxk; linarith [hxk.1, hxj.2]
  have hdisj : Pairwise fun j k ↦ Disjoint
      (lambdaInterval (shiftedMaxA (dSeq j) (epsHatSeq j)) (dSeq j))
      (lambdaInterval (shiftedMaxA (dSeq k) (epsHatSeq k)) (dSeq k)) := fun j k hjk ↦
    (hdisj_uv hjk).mono (hp j).2.2 (hp k).2.2
  have hpos : ∀ k, 0 < lambdaUb (shiftedMaxA (dSeq k) (epsHatSeq k)) (dSeq k) -
      lambdaLb (shiftedMaxA (dSeq k) (epsHatSeq k)) (dSeq k) := fun k ↦
    lambdaUb_sub_lambdaLb_shiftedMaxA_pos (hp k).1 (hp k).2.1.1 (hp k).2.1.2.le
  have hinj : Function.Injective
      (fun k ↦ mipInstance (shiftedMaxA (dSeq k) (epsHatSeq k)) (dSeq k)) := by
    intro j k heq
    by_contra hne
    obtain ⟨ha_eq, hd_eq⟩ := mipInstance_inj_iff.mp heq
    have hmem : lambdaLb (shiftedMaxA (dSeq j) (epsHatSeq j)) (dSeq j) ∈
        lambdaInterval (shiftedMaxA (dSeq j) (epsHatSeq j)) (dSeq j) :=
      (mem_lambdaInterval_iff _ _ _).mpr ⟨le_rfl, by linarith [hpos j]⟩
    have hmem' : lambdaLb (shiftedMaxA (dSeq j) (epsHatSeq j)) (dSeq j) ∈
        lambdaInterval (shiftedMaxA (dSeq k) (epsHatSeq k)) (dSeq k) := by
      rw [← ha_eq, ← hd_eq]; exact hmem
    exact Set.disjoint_left.mp (hdisj hne) hmem hmem'
  refine ⟨dSeq, epsHatSeq, fun k ↦ (hp k).1, fun k ↦ (hp k).2.1, hinj, hdisj, fun k ↦ ?_⟩
  refine ⟨hpos k, ?_, fun lam hlam ↦ ?_, fun lam ↦
    solvesToIntOptimality_iff_mem_lambdaInterval (hp k).1
      (by rw [shiftedMaxA_def]; linarith [(hp k).2.1.2])
      (by rw [shiftedMaxA_def]; linarith [(hp k).2.1.1]) heps⟩
  · rw [lambdaInterval_def]; exact Set.Icc_infinite (sub_pos.mp (hpos k))
  · have hmem := hball (huv_sub k ((hp k).2.2 hlam))
    exact ⟨⟨le_trans h0_mem.1.le hmem.1.1.le, le_trans hmem.1.2.le h1_mem.2.le⟩, hmem.2⟩

/-- For any `d ∈ [0, 1]`, `epsTilde ∈ (0, 1 / 10]`, admissible `eps : ℕ → ℝ`, and every parameter
`lam : ℝ`, the upper-shifted instance `mipInstance (reverseShiftedMaxA d epsTilde) d` fails to
solve to integer optimality under the single-cut pure cutting-plane process. -/
theorem not_solvesToIntOptimality_reverseShiftedMaxA {d epsTilde : ℝ}
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (he : epsTilde ∈ Set.Ioc (0 : ℝ) (1 / 10))
    {eps : ℕ → ℝ} (heps : IsValidEpsSeq eps) (lam : ℝ) :
    ¬ SolvesToIntOptimality (reverseShiftedMaxA d epsTilde) d lam eps := by
  set a := reverseShiftedMaxA d epsTilde
  have ha_gt : maxA d < a := by dsimp [a]; rw [reverseShiftedMaxA_def]; linarith [he.1]
  have ha6 : a ∈ Set.Icc (0 : ℝ) 6 := by
    dsimp [a]; rw [reverseShiftedMaxA_def]
    exact ⟨by linarith [maxA_pos hd, he.1], by linarith [(maxA_bounds hd).2, he.2]⟩
  rw [solvesToIntOptimality_def]
  by_cases hcross : crossoverLambda a d ≤ lam
  · have hsel : ∀ n afterIntSup, selectRoundCut a d lam eps n afterIntSup = intSupCut (eps n) :=
      fun n afterIntSup ↦ by
        obtain ⟨h1, h2⟩ := goodCut_lt_intSupCut_of_crossoverLambda_le hd ha_gt ha6.2 hcross
          (eps n) 0
        rw [selectRoundCut_def]; dsimp only
        rw [simpleCutScore_roundObjParalCandidate_eq]
        split_ifs <;> grind
    rintro ⟨N, hN⟩
    exact (cuttingPlane_intSupCut_trajectory hd ha6 heps hsel N).2.1 hN
  · have hcross' := lt_of_not_ge hcross
    have hsel : ∀ n, selectRoundCut a d lam eps n false = objParalCut (eps n) := fun n ↦ by
      obtain ⟨h1, _⟩ := goodCut_lt_objParalCut_of_le_crossoverLambda hd ha_gt ha6.2 hcross'.le
        (eps n) (eps n)
      have h2 := (simpleCutScore_intSupCut_lt_objParalCut_iff hd ha6.1 ha6.2 lam
        (eps n) (eps n)).mpr hcross'
      rw [selectRoundCut_def]; dsimp only
      rw [roundObjParalCandidate_false]
      split_ifs <;> grind
    rintro ⟨N, hN⟩
    exact (cuttingPlane_objParalCut_trajectory hd ha6 heps hsel N).2.1 hN

/-- Existence of an admissible shift sequence `eps : ℕ → ℝ` (yielding the infinite family-wide
valid cut pool `allCandidateCuts eps`) and an injective infinite family
`k ↦ mipInstance (aSeq k) d` of MILP instances (`0 ≤ aSeq k`, `d ∈ [0, 1]`) such that under the
single-cut pure cutting-plane process, none of the instances solves to integer optimality for any
`lam : ℝ` (in particular for any `lam ∈ [0, 1]`). -/
theorem corollary_no_lambda_solves_family :
    ∃ (eps : ℕ → ℝ) (aSeq : ℕ → ℝ) (d : ℝ),
      IsValidEpsSeq eps ∧
      d ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ k, 0 ≤ aSeq k) ∧
      Function.Injective (fun k ↦ mipInstance (aSeq k) d) ∧
      (Set.range fun k ↦ mipInstance (aSeq k) d).Infinite ∧
      (allCandidateCuts eps).Infinite ∧
      (∀ k, ∀ c ∈ allCandidateCuts eps, c.ValidFor (mipInstance (aSeq k) d).intFeasibleSet) ∧
      ∀ k (lam : ℝ), ¬ SolvesToIntOptimality (aSeq k) d lam eps := by
  obtain ⟨eps, heps⟩ := exists_isValidEpsSeq
  let d : ℝ := 0
  have hd : d ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let epsTildeSeq : ℕ → ℝ := fun k ↦ 1 / (10 * ((k : ℝ) + 1))
  have heSeq : ∀ k, epsTildeSeq k ∈ Set.Ioc (0 : ℝ) (1 / 10) := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact ⟨div_pos one_pos (by linarith),
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)⟩
  let aSeq : ℕ → ℝ := fun k ↦ reverseShiftedMaxA d (epsTildeSeq k)
  have ha_anti : StrictAnti aSeq := fun j k hjk ↦ by
    have hj : (0 : ℝ) < 10 * ((j : ℝ) + 1) := by positivity
    have hlt : 10 * ((j : ℝ) + 1) < 10 * ((k : ℝ) + 1) := by
      have hjk' : (j : ℝ) + 1 < (k : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hjk 1
      linarith
    dsimp [aSeq, epsTildeSeq]
    rw [reverseShiftedMaxA_def, reverseShiftedMaxA_def]
    linarith [div_lt_div_of_pos_left one_pos hj hlt]
  have hinj : Function.Injective (fun k ↦ mipInstance (aSeq k) d) := fun j k h ↦
    ha_anti.injective (mipInstance_inj_iff.mp h).1
  refine ⟨eps, aSeq, d, heps, hd,
    fun k ↦ by dsimp [aSeq]; rw [reverseShiftedMaxA_def]; linarith [maxA_pos hd, (heSeq k).1],
    hinj, Set.infinite_range_of_injective hinj, infinite_allCandidateCuts heps,
    fun k c hc ↦ allCandidateCuts_validFor heps (aSeq k) d hc,
    fun k lam ↦ not_solvesToIntOptimality_reverseShiftedMaxA hd (heSeq k) heps lam⟩

end MainTheoremAndCorollary

/-! ### 3. Greedy cut selector with parallelism filtering -/

section SCIPCutSelector

/-- First highest-scoring cut in a nonempty candidate list `(head :: tail)` under score `f`
(retaining the earlier cut on ties). -/
@[nolint defsWithUnderscore]
noncomputable def scipArgmaxCut {n : Type*} (f : LinearCut n → ℝ) :
    LinearCut n → List (LinearCut n) → LinearCut n
  | best, [] => best
  | best, c :: rest =>
      if f best < f c then scipArgmaxCut f c rest else scipArgmaxCut f best rest

lemma scipArgmaxCut_mem {n : Type*} (f : LinearCut n → ℝ) (best : LinearCut n)
    (rest : List (LinearCut n)) :
    scipArgmaxCut f best rest ∈ best :: rest := by
  induction rest generalizing best with
  | nil => simp [scipArgmaxCut]
  | cons c rs ih =>
    simp only [scipArgmaxCut]
    split_ifs
    · exact List.mem_cons_of_mem best (ih c)
    · rcases List.mem_cons.mp (ih best) with heq | hm
      · rw [heq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem best (List.mem_cons_of_mem c hm)

lemma scipArgmaxCut_ge_all {n : Type*} (f : LinearCut n → ℝ) (best : LinearCut n)
    (rest : List (LinearCut n)) :
    ∀ x ∈ best :: rest, f x ≤ f (scipArgmaxCut f best rest) := by
  induction rest generalizing best with
  | nil => intro x hx; rw [List.mem_singleton.mp hx]; rfl
  | cons c rs ih =>
    have hbest_le : ∀ b r, f b ≤ f (scipArgmaxCut f b r) := fun b r ↦ by
      induction r generalizing b with
      | nil => exact le_rfl
      | cons d ds ihd =>
        simp only [scipArgmaxCut]; split_ifs with hlt
        · exact le_trans hlt.le (ihd d)
        · exact ihd b
    intro x hx
    simp only [scipArgmaxCut]
    split_ifs with hlt
    · rcases List.mem_cons.mp hx with heq | hxc
      · rw [heq]; exact le_trans hlt.le (hbest_le c rs)
      · exact ih c x hxc
    · have hle := le_of_not_gt hlt
      rcases List.mem_cons.mp hx with heq | hxc
      · rw [heq]; exact hbest_le best rs
      · rcases List.mem_cons.mp hxc with heq | hxr
        · rw [heq]; exact le_trans hle (hbest_le best rs)
        · exact ih best x (List.mem_cons_of_mem best hxr)

variable {n : Type*} [Fintype n]

/-- Cosine parallelism `objectiveParallelism c₁ c₂.coeff` between the normal vectors of two linear
cuts. -/
@[nolint defsWithUnderscore]
noncomputable def cutParallelism (c₁ c₂ : LinearCut n) : ℝ :=
  objectiveParallelism c₁ c₂.coeff

lemma cutParallelism_def (c₁ c₂ : LinearCut n) :
    cutParallelism c₁ c₂ = objectiveParallelism c₁ c₂.coeff := by rfl

/-- `cutParallelism` is symmetric. -/
theorem cutParallelism_comm (c₁ c₂ : LinearCut n) :
    cutParallelism c₁ c₂ = cutParallelism c₂ c₁ := by
  rw [cutParallelism_def, cutParallelism_def, objectiveParallelism_def, objectiveParallelism_def,
    dotProduct_comm, mul_comm ‖WithLp.toLp 2 c₁.coeff‖]

/-- Four-weight SCIP cut scoring rule with optional primal incumbent: uses `scipCutScore` when an
incumbent `some xInc` is present, and replaces `directedCutoffDistance` by `efficacy` when
`incumbent = none`. -/
@[nolint defsWithUnderscore]
noncomputable def scipCutScoreWithIncumbent (J : Set n) (w : Fin 4 → ℝ) (cut : LinearCut n)
    (c xLP : n → ℝ) : Option (n → ℝ) → ℝ
  | some xInc => scipCutScore J w cut c xLP xInc
  | none =>
      w 0 * efficacy cut xLP + w 1 * efficacy cut xLP +
        w 2 * integerSupport J cut + w 3 * objectiveParallelism cut c

@[simp, grind =] lemma scipCutScoreWithIncumbent_some (J : Set n) (w : Fin 4 → ℝ)
    (cut : LinearCut n) (c xLP xInc : n → ℝ) :
    scipCutScoreWithIncumbent J w cut c xLP (some xInc) = scipCutScore J w cut c xLP xInc := by rfl

@[simp, grind =] lemma scipCutScoreWithIncumbent_none (J : Set n) (w : Fin 4 → ℝ)
    (cut : LinearCut n) (c xLP : n → ℝ) :
    scipCutScoreWithIncumbent J w cut c xLP none =
      w 0 * efficacy cut xLP + w 1 * efficacy cut xLP +
        w 2 * integerSupport J cut + w 3 * objectiveParallelism cut c := by rfl

/-- When `w = ![0, 0, lam, 1 - lam]`, `scipCutScoreWithIncumbent` coincides with `simpleCutScore`
regardless of whether an incumbent is present. -/
theorem scipCutScoreWithIncumbent_eq_simpleCutScore (J : Set n) (lam : ℝ) (cut : LinearCut n)
    (c xLP : n → ℝ) (inc : Option (n → ℝ)) :
    scipCutScoreWithIncumbent J ![0, 0, lam, 1 - lam] cut c xLP inc =
      simpleCutScore J lam cut c := by
  cases inc <;> simp [scipCutScore_eq_simpleCutScore, simpleCutScore_def]

/-- Remove candidate cuts from `cuts` whose parallelism with `refCut` strictly exceeds
`maxParallelism`. -/
@[nolint defsWithUnderscore]
noncomputable def scipFilterParallel (maxParallelism : ℝ) (refCut : LinearCut n)
    (cuts : List (LinearCut n)) : List (LinearCut n) := by
  classical
  exact cuts.filter fun cut ↦ decide (cutParallelism cut refCut ≤ maxParallelism)

lemma mem_scipFilterParallel_iff (maxParallelism : ℝ) (refCut : LinearCut n)
    (cuts : List (LinearCut n)) (cut : LinearCut n) :
    cut ∈ scipFilterParallel maxParallelism refCut cuts ↔
      cut ∈ cuts ∧ cutParallelism cut refCut ≤ maxParallelism := by
  classical simp [scipFilterParallel]

lemma length_scipFilterParallel_le (maxParallelism : ℝ) (refCut : LinearCut n)
    (cuts : List (LinearCut n)) :
    (scipFilterParallel maxParallelism refCut cuts).length ≤ cuts.length := by
  classical exact List.length_filter_le _ _

/-- Sequential pre-filtering of `cuts` against all `forcedCuts`. -/
@[nolint defsWithUnderscore]
noncomputable def scipPrefilterForced (maxParallelism : ℝ) (forcedCuts cuts : List (LinearCut n)) :
    List (LinearCut n) :=
  forcedCuts.foldl (fun acc fc ↦ scipFilterParallel maxParallelism fc acc) cuts

lemma mem_scipPrefilterForced_iff (maxParallelism : ℝ) (forcedCuts cuts : List (LinearCut n))
    (cut : LinearCut n) :
    cut ∈ scipPrefilterForced maxParallelism forcedCuts cuts ↔
      cut ∈ cuts ∧ ∀ fc ∈ forcedCuts, cutParallelism cut fc ≤ maxParallelism := by
  induction forcedCuts generalizing cuts with
  | nil => simp [scipPrefilterForced]
  | cons fc rest ih =>
    change cut ∈ scipPrefilterForced maxParallelism rest
        (scipFilterParallel maxParallelism fc cuts) ↔ _
    rw [ih, mem_scipFilterParallel_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

/-- Greedy selection loop iteratively picking `scipArgmaxCut`, removing the chosen occurrence, and
filtering parallel cuts up to `budget` selections. -/
@[nolint defsWithUnderscore]
noncomputable def scipGreedyLoop (f : LinearCut n → ℝ) (maxParallelism : ℝ) :
    ℕ → List (LinearCut n) → List (LinearCut n)
  | 0, _ => []
  | _, [] => []
  | k + 1, head :: tail => by
      classical
      let best := scipArgmaxCut f head tail
      let remaining := scipFilterParallel maxParallelism best ((head :: tail).erase best)
      exact best :: scipGreedyLoop f maxParallelism k remaining

/-- Summarized SCIP default cut selector returning `forcedCuts ++ selectedCuts` together with the
total count of selected cuts. -/
@[nolint defsWithUnderscore]
noncomputable def scipDefaultCutSelector (J : Set n) (w : Fin 4 → ℝ) (c xLP : n → ℝ)
    (inc : Option (n → ℝ)) (maxParallelism : ℝ)
    (cuts forcedCuts : List (LinearCut n)) (maxCuts : ℕ) : List (LinearCut n) × ℕ :=
  let filtered := scipPrefilterForced maxParallelism forcedCuts cuts
  let selected := scipGreedyLoop (scipCutScoreWithIncumbent J w · c xLP inc)
    maxParallelism maxCuts filtered
  (forcedCuts ++ selected, forcedCuts.length + selected.length)

lemma scipDefaultCutSelector_def (J : Set n) (w : Fin 4 → ℝ) (c xLP : n → ℝ)
    (inc : Option (n → ℝ)) (maxParallelism : ℝ)
    (cuts forcedCuts : List (LinearCut n)) (maxCuts : ℕ) :
    scipDefaultCutSelector J w c xLP inc maxParallelism cuts forcedCuts maxCuts =
      let filtered := scipPrefilterForced maxParallelism forcedCuts cuts
      let selected := scipGreedyLoop (scipCutScoreWithIncumbent J w · c xLP inc)
        maxParallelism maxCuts filtered
      (forcedCuts ++ selected, forcedCuts.length + selected.length) := by rfl

/-- The second component returned by `scipDefaultCutSelector` equals the length of the returned
list of cuts. -/
theorem scipDefaultCutSelector_snd_eq_length (J : Set n) (w : Fin 4 → ℝ) (c xLP : n → ℝ)
    (inc : Option (n → ℝ)) (maxParallelism : ℝ)
    (cuts forcedCuts : List (LinearCut n)) (maxCuts : ℕ) :
    (scipDefaultCutSelector J w c xLP inc maxParallelism cuts forcedCuts maxCuts).2 =
      (scipDefaultCutSelector J w c xLP inc maxParallelism cuts forcedCuts maxCuts).1.length := by
  simp [scipDefaultCutSelector_def]

/-- Every cut selected by `scipGreedyLoop` comes from the input list, and at most
`min budget cuts.length` cuts are selected. -/
theorem scipGreedyLoop_subset_and_length_le (f : LinearCut n → ℝ) (maxParallelism : ℝ) :
    ∀ (budget : ℕ) (cuts : List (LinearCut n)),
      (∀ cut ∈ scipGreedyLoop f maxParallelism budget cuts, cut ∈ cuts) ∧
        (scipGreedyLoop f maxParallelism budget cuts).length ≤ min budget cuts.length
  | 0, cuts => by simp [scipGreedyLoop]
  | _ + 1, [] => by simp [scipGreedyLoop]
  | k + 1, head :: tail => by
      classical
      let best := scipArgmaxCut f head tail
      let rem := scipFilterParallel maxParallelism best ((head :: tail).erase best)
      have hrec := scipGreedyLoop_subset_and_length_le f maxParallelism k rem
      have hbest : best ∈ head :: tail := scipArgmaxCut_mem f head tail
      have hrem_sub : ∀ cut ∈ rem, cut ∈ head :: tail := fun cut hc ↦
        List.mem_of_mem_erase ((mem_scipFilterParallel_iff _ _ _ _).mp hc).1
      have hrem_len : rem.length ≤ tail.length := by
        calc rem.length ≤ ((head :: tail).erase best).length :=
              length_scipFilterParallel_le _ _ _
          _ = tail.length := by simp [List.length_erase_of_mem hbest]
      have hloop_eq : scipGreedyLoop f maxParallelism (k + 1) (head :: tail) =
          best :: scipGreedyLoop f maxParallelism k rem := rfl
      rw [hloop_eq]
      refine ⟨fun cut hc ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hc with rfl | hmem
        · exact hbest
        · exact hrem_sub cut (hrec.1 cut hmem)
      · rw [List.length_cons, List.length_cons]
        have h1 := hrec.2
        omega

/-- Every non-forced cut selected by `scipDefaultCutSelector` belongs to `cuts` and satisfies
`cutParallelism cut fc ≤ maxParallelism` against every `fc ∈ forcedCuts`. -/
theorem scipDefaultCutSelector_not_too_parallel_forced (J : Set n) (w : Fin 4 → ℝ) (c xLP : n → ℝ)
    (inc : Option (n → ℝ)) (maxParallelism : ℝ)
    (cuts forcedCuts : List (LinearCut n)) (maxCuts : ℕ) :
    let filtered := scipPrefilterForced maxParallelism forcedCuts cuts
    let selected := scipGreedyLoop (scipCutScoreWithIncumbent J w · c xLP inc)
      maxParallelism maxCuts filtered
    selected.length ≤ maxCuts ∧
      ∀ cut ∈ selected, cut ∈ cuts ∧ ∀ fc ∈ forcedCuts, cutParallelism cut fc ≤ maxParallelism := by
  intro filtered selected
  obtain ⟨hsub, hlen⟩ := scipGreedyLoop_subset_and_length_le
    (scipCutScoreWithIncumbent J w · c xLP inc) maxParallelism maxCuts filtered
  exact ⟨le_trans hlen (Nat.min_le_left _ _),
    fun cut hcut ↦ (mem_scipPrefilterForced_iff maxParallelism forcedCuts cuts cut).mp
      (hsub cut hcut)⟩

/-- With `forcedCuts = []`, `maxCuts = 1`, `w = ![0, 0, lam, 1 - lam]`, and
`cuts = [goodCut, intSupCut (eps n), roundObjParalCandidate eps n afterIntSup]`,
`scipDefaultCutSelector` returns `([selectRoundCut a d lam eps n afterIntSup], 1)`. -/
theorem scipDefaultCutSelector_single_round_eq_selectRoundCut (a d lam : ℝ)
    (xLP : Fin 3 → ℝ) (inc : Option (Fin 3 → ℝ)) (maxParallelism : ℝ)
    (eps : ℕ → ℝ) (n : ℕ) (afterIntSup : Bool) :
    scipDefaultCutSelector mipIntVars ![0, 0, lam, 1 - lam] (mipObj a d) xLP inc maxParallelism
      [goodCut, intSupCut (eps n), roundObjParalCandidate eps n afterIntSup] [] 1 =
      ([selectRoundCut a d lam eps n afterIntSup], 1) := by
  rw [scipDefaultCutSelector_def]; dsimp only [scipPrefilterForced, List.foldl_nil]
  have hscore : (fun cut ↦ scipCutScoreWithIncumbent mipIntVars ![0, 0, lam, 1 - lam]
      cut (mipObj a d) xLP inc) = fun cut ↦ simpleCutScore mipIntVars lam cut (mipObj a d) :=
    funext fun cut ↦ scipCutScoreWithIncumbent_eq_simpleCutScore mipIntVars lam cut (mipObj a d)
      xLP inc
  simp only [scipGreedyLoop, hscore, List.nil_append, List.length_nil, zero_add,
    List.length_singleton]
  congr 2
  simp only [scipArgmaxCut, selectRoundCut_def]
  split_ifs <;> grind

end SCIPCutSelector

end Papers.arxiv_2202_10962
