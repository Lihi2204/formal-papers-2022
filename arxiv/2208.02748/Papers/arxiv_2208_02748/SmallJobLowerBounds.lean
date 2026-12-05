module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter Györgyi, Tamás Kis, Tímea Tamási, "An
   online joint replenishment problem combined with single machine scheduling",
   arXiv:2208.02748 (v1), https://arxiv.org/abs/2208.02748v1, DOI:
   https://doi.org/10.1007/s10878-023-01064-z. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2208_02748.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Small-Job Online Lower Bounds (`arXiv:2208.02748`)

Formalization of the small-job lower bounds in Section 6 of Györgyi, Kis, and Tamási,
*An online joint replenishment problem combined with single machine scheduling*
(`arXiv:2208.02748v1`).

## Main declarations

- **Three-job adversarial family**: `threeJobInput`, `numJobs_threeJobInput`,
  `isNonneg_threeJobInput`, `optCost_threeJobInput_le_one_repl`,
  `optCost_threeJobInput_le_two_repl`, `optCost_threeJobInput_le_three_repl`,
  `optCost_threeJobInput_le`.
- **Two-job `3/2` lower bound**: `no_better_than_three_halves_two_jobs`,
  `no_better_than_three_halves_of_numJobs_eq_two`, `no_onlineAlgorithm_better_than_three_halves`.
- **Three-job `4/3` lower bound**: `no_better_than_four_thirds_of_numJobs_eq_three`,
  `no_better_than_four_thirds_three_jobs`, `no_better_than_four_thirds_of_three_le_numJobs`,
  `no_onlineAlgorithm_better_than_four_thirds`.

## Source correspondence

- `no_better_than_three_halves_two_jobs` and `no_onlineAlgorithm_better_than_three_halves`:
  Section 6, `\label{thm:neg_res_2jobs}` (Theorem 3).
- `threeJobInput`, `optCost_threeJobInput_le`, `no_better_than_four_thirds_three_jobs`, and
  `no_onlineAlgorithm_better_than_four_thirds`: Section 6, `\label{thm:neg_res_3jobs}`
  (Theorem 4).

## Formalization notes

- **Proof of `\label{thm:neg_res_3jobs}` (`arXiv:2208.02748v1`, Section 6)**: While the theorem
  statement itself holds, the intermediate claim that on `{0, t_1 + 1, t_2 + 1}` one has
  `OPT = min {K + t_2 + 2, 2K + t_1 + 1, 3K + 1}` and may assume `t_1 + 1 ≤ t_2 - t_1` is
  slightly imprecise. Scheduling `{0, t_1 + 1, t_2 + 1}` with replenishments `{t_1 + 1, t_2 + 1}`
  delays job `0` to start at `t_1 + 1`, giving flow time `t_1 + 2` and cost `2K + t_1 + 2`
  (not `2K + t_1 + 1`), and replenishments `{0, t_2 + 1}` give cost `2K + t_2 - t_1 + 1`. For
  example, at `K = 2, t_1 = 1, t_2 = 3`, `OPT({0, 2, 4}) = 7 > 6 = 2K + t_1 + 1`. In the second
  case (`t_1 ≤ K - 1` and `t_2 - t_1 ≥ K`), `OPT ≤ 3K + 1` unconditionally, yielding
  `ALG / OPT ≥ 4K / (3K + 1) → 4/3` as `K → ∞`, and handling `t_2 - t_1 < t_1 + 1` directly
  via `F_max ≥ max (t_1 + 1) (t_2 - t_1)` completes the proof without extra assumptions.
-/

public section

namespace Papers.arxiv_2208_02748

section ThreeJobInput

/-- Three-job input `{0, a, b}` with `1 ≤ a` and `a + 1 ≤ b`. -/
@[expose] def threeJobInput (a b : ℤ) (_ha : 1 ≤ a) (_hb : a + 1 ≤ b) : Input where
  jobs := {0, a, b}
  nonempty := Finset.insert_nonempty 0 {a, b}

@[simp] theorem threeJobInput_jobs (a b : ℤ) (ha : 1 ≤ a) (hb : a + 1 ≤ b) :
    (threeJobInput a b ha hb).jobs = {0, a, b} := rfl

theorem mem_threeJobInput_iff (a b : ℤ) (ha : 1 ≤ a) (hb : a + 1 ≤ b) {r : ℤ} :
    r ∈ (threeJobInput a b ha hb).jobs ↔ r = 0 ∨ r = a ∨ r = b := by
  simp [threeJobInput_jobs]

theorem numJobs_threeJobInput (a b : ℤ) (ha : 1 ≤ a) (hb : a + 1 ≤ b) :
    (threeJobInput a b ha hb).numJobs = 3 := by
  rw [Input.numJobs_def, threeJobInput_jobs,
    Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]

theorem minReleaseDate_threeJobInput (a b : ℤ) (ha : 1 ≤ a) (hb : a + 1 ≤ b) :
    (threeJobInput a b ha hb).minReleaseDate = 0 :=
  le_antisymm
    ((threeJobInput a b ha hb).minReleaseDate_le
      ((mem_threeJobInput_iff a b ha hb).mpr (Or.inl rfl)))
    ((threeJobInput a b ha hb).le_minReleaseDate_iff.mpr fun r hr ↦ by
      rcases (mem_threeJobInput_iff a b ha hb).mp hr with rfl | rfl | rfl <;> omega)

theorem maxReleaseDate_threeJobInput (a b : ℤ) (ha : 1 ≤ a) (hb : a + 1 ≤ b) :
    (threeJobInput a b ha hb).maxReleaseDate = b :=
  le_antisymm
    ((threeJobInput a b ha hb).maxReleaseDate_le_iff.mpr fun r hr ↦ by
      rcases (mem_threeJobInput_iff a b ha hb).mp hr with rfl | rfl | rfl <;> omega)
    ((threeJobInput a b ha hb).le_maxReleaseDate
      ((mem_threeJobInput_iff a b ha hb).mpr (Or.inr (Or.inr rfl))))

theorem isNonneg_threeJobInput (a b : ℤ) (ha : 1 ≤ a) (hb : a + 1 ≤ b) :
    (threeJobInput a b ha hb).IsNonneg := by
  rw [Input.isNonneg_iff_zero_le_minReleaseDate, minReleaseDate_threeJobInput]

theorem optCost_threeJobInput_le_one_repl {K a b : ℤ} (hK : 1 ≤ K) (ha : 1 ≤ a)
    (hb : a + 1 ≤ b) : (threeJobInput a b ha hb).optCost K ≤ K + b + 1 := by
  let sol : Solution :=
    ⟨fun r ↦ if r = 0 then b else if r = a then b + 1 else b + 2, {b},
      Finset.singleton_nonempty b⟩
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hba : b ≠ a := by omega
  have hfeas : sol.IsFeasible (threeJobInput a b ha hb) := by
    rw [Solution.isFeasible_iff]
    refine ⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ hne ↦ ?_⟩
    · rcases (mem_threeJobInput_iff a b ha hb).mp hr with rfl | hra | hrb
      · exact ⟨b, Finset.mem_singleton_self b, by omega, by simp [sol]⟩
      · exact ⟨b, Finset.mem_singleton_self b, by omega, by simp [sol, hra, ha0]⟩
      · exact ⟨b, Finset.mem_singleton_self b, by omega, by simp [sol, hrb, hb0, hba]⟩
    · rcases (mem_threeJobInput_iff a b ha hb).mp hr₁ with rfl | h1a | h1b <;>
        rcases (mem_threeJobInput_iff a b ha hb).mp hr₂ with rfl | h2a | h2b
      · exact absurd rfl hne
      · exact Or.inl (by simp [sol, h2a, ha0])
      · exact Or.inl (by simp [sol, h2b, hb0, hba])
      · exact Or.inr (by simp [sol, h1a, ha0])
      · exact absurd (h1a.trans h2a.symm) hne
      · exact Or.inl (by simp [sol, h1a, h2b, ha0, hb0, hba]; omega)
      · exact Or.inr (by simp [sol, h1b, hb0, hba])
      · exact Or.inr (by simp [sol, h1b, h2a, ha0, hb0, hba]; omega)
      · exact absurd (h1b.trans h2b.symm) hne
  have hmax : sol.maxFlowTime (threeJobInput a b ha hb) ≤ b + 1 :=
    (sol.maxFlowTime_le_iff _).mpr fun r hr ↦ by
      rcases (mem_threeJobInput_iff a b ha hb).mp hr with rfl | hra | hrb
      · simp [sol, Solution.flowTime_eq]
      · simp [sol, Solution.flowTime_eq, hra, ha0]; omega
      · simp [sol, Solution.flowTime_eq, hrb, hb0, hba]; omega
  have hcost : sol.cost (threeJobInput a b ha hb) K ≤ K + b + 1 := by
    rw [Solution.cost_eq, Solution.numReplenishments_def, Finset.card_singleton]
    norm_num
    linarith
  exact le_trans ((threeJobInput a b ha hb).optCost_le_cost hK hfeas) hcost

theorem optCost_threeJobInput_le_two_repl {K a b : ℤ} (hK : 1 ≤ K) (ha : 1 ≤ a)
    (hb : a + 1 ≤ b) : (threeJobInput a b ha hb).optCost K ≤ 2 * K + a + 1 := by
  let sol : Solution :=
    ⟨fun r ↦ if r = 0 then a else if r = a then a + 1 else max (a + 2) b,
      {a, b}, Finset.insert_nonempty a {b}⟩
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hba : b ≠ a := by omega
  have hs0 : sol.startTime 0 = a := rfl
  have hsa : sol.startTime a = a + 1 := by dsimp [sol]; split_ifs <;> omega
  have hsb : sol.startTime b = max (a + 2) b := by dsimp [sol]; split_ifs <;> omega
  have hfeas : sol.IsFeasible (threeJobInput a b ha hb) := by
    rw [Solution.isFeasible_iff]
    refine ⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ hne ↦ ?_⟩
    · rcases (mem_threeJobInput_iff a b ha hb).mp hr with rfl | hra | hrb
      · exact ⟨a, Finset.mem_insert_self a {b}, by omega, by rw [hs0]⟩
      · exact ⟨a, Finset.mem_insert_self a {b}, by omega, by rw [hra, hsa]; omega⟩
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), by omega,
          by rw [hrb, hsb]; exact le_max_right _ _⟩
    · rcases (mem_threeJobInput_iff a b ha hb).mp hr₁ with rfl | h1a | h1b <;>
        rcases (mem_threeJobInput_iff a b ha hb).mp hr₂ with rfl | h2a | h2b
      · exact absurd rfl hne
      · exact Or.inl (by rw [hs0, h2a, hsa])
      · exact Or.inl (by rw [hs0, h2b, hsb]; exact le_trans (by omega) (le_max_left _ _))
      · exact Or.inr (by rw [h1a, hsa, hs0])
      · exact absurd (h1a.trans h2a.symm) hne
      · exact Or.inl (by rw [h1a, hsa, h2b, hsb]; exact le_trans (by omega) (le_max_left _ _))
      · exact Or.inr (by rw [h1b, hsb, hs0]; exact le_trans (by omega) (le_max_left _ _))
      · exact Or.inr (by rw [h1b, hsb, h2a, hsa]; exact le_trans (by omega) (le_max_left _ _))
      · exact absurd (h1b.trans h2b.symm) hne
  have hmax : sol.maxFlowTime (threeJobInput a b ha hb) ≤ a + 1 :=
    (sol.maxFlowTime_le_iff _).mpr fun r hr ↦ by
      rcases (mem_threeJobInput_iff a b ha hb).mp hr with rfl | hra | hrb
      · rw [Solution.flowTime_eq, hs0]; omega
      · rw [Solution.flowTime_eq, hra, hsa]; omega
      · rw [Solution.flowTime_eq, hrb, hsb]; omega
  have hcost : sol.cost (threeJobInput a b ha hb) K ≤ 2 * K + a + 1 := by
    rw [Solution.cost_eq, Solution.numReplenishments_def, Finset.card_pair hba.symm]
    norm_num
    linarith
  exact le_trans ((threeJobInput a b ha hb).optCost_le_cost hK hfeas) hcost

theorem optCost_threeJobInput_le_three_repl {K a b : ℤ} (hK : 1 ≤ K) (ha : 1 ≤ a)
    (hb : a + 1 ≤ b) : (threeJobInput a b ha hb).optCost K ≤ 3 * K + 1 := by
  have hfeas := immediateOnlineAlgorithm.isFeasible hK (threeJobInput a b ha hb)
  have hcost := immediateOnlineAlgorithm_cost K (threeJobInput a b ha hb)
  rw [numJobs_threeJobInput] at hcost
  norm_num at hcost
  linarith [(threeJobInput a b ha hb).optCost_le_cost hK hfeas]

/-- Upper bound on `OPT({0, a, b})` from one-, two-, and three-replenishment schedules. -/
theorem optCost_threeJobInput_le {K a b : ℤ} (hK : 1 ≤ K) (ha : 1 ≤ a) (hb : a + 1 ≤ b) :
    (threeJobInput a b ha hb).optCost K ≤ min (K + b + 1) (min (2 * K + a + 1) (3 * K + 1)) :=
  le_min (optCost_threeJobInput_le_one_repl hK ha hb)
    (le_min (optCost_threeJobInput_le_two_repl hK ha hb)
      (optCost_threeJobInput_le_three_repl hK ha hb))

end ThreeJobInput

section Helpers

private lemma agreesUpTo_twoJobInput {t a b : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hta : t < a)
    (htb : t < b) : AgreesUpTo t (twoJobInput a ha) (twoJobInput b hb) := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Finset.mem_filter, mem_twoJobInput_iff]
    constructor <;> rintro ⟨rfl | rfl, hx⟩
    · exact ⟨Or.inl rfl, hx⟩
    · omega
    · exact ⟨Or.inl rfl, hx⟩
    · omega
  · simp only [maxReleaseDate_twoJobInput]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

private lemma agreesUpTo_threeJobInput_fst {t a₁ b₁ a₂ b₂ : ℤ} (ha₁ : 1 ≤ a₁) (hb₁ : a₁ + 1 ≤ b₁)
    (ha₂ : 1 ≤ a₂) (hb₂ : a₂ + 1 ≤ b₂) (hta₁ : t < a₁) (hta₂ : t < a₂) :
    AgreesUpTo t (threeJobInput a₁ b₁ ha₁ hb₁) (threeJobInput a₂ b₂ ha₂ hb₂) := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Finset.mem_filter, mem_threeJobInput_iff]
    constructor <;> rintro ⟨rfl | rfl | rfl, hx⟩
    · exact ⟨Or.inl rfl, hx⟩
    · omega
    · omega
    · exact ⟨Or.inl rfl, hx⟩
    · omega
    · omega
  · simp only [maxReleaseDate_threeJobInput]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

private lemma agreesUpTo_threeJobInput_snd {t a b₁ b₂ : ℤ} (ha : 1 ≤ a) (hb₁ : a + 1 ≤ b₁)
    (hb₂ : a + 1 ≤ b₂) (htb₁ : t < b₁) (htb₂ : t < b₂) :
    AgreesUpTo t (threeJobInput a b₁ ha hb₁) (threeJobInput a b₂ ha hb₂) := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Finset.mem_filter, mem_threeJobInput_iff]
    constructor <;> rintro ⟨rfl | rfl | rfl, hx⟩
    · exact ⟨Or.inl rfl, hx⟩
    · exact ⟨Or.inr (Or.inl rfl), hx⟩
    · omega
    · exact ⟨Or.inl rfl, hx⟩
    · exact ⟨Or.inr (Or.inl rfl), hx⟩
    · omega
  · simp only [maxReleaseDate_threeJobInput]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

private lemma two_le_numReplenishments_of_lt {sol : Solution} {τ₁ τ₂ : ℤ}
    (hτ₁ : τ₁ ∈ sol.replenishments) (hτ₂ : τ₂ ∈ sol.replenishments) (hlt : τ₁ < τ₂) :
    2 ≤ sol.numReplenishments := by
  rw [Solution.numReplenishments_def]
  have hsub : {τ₁, τ₂} ⊆ sol.replenishments := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hτ₁
    · rcases Finset.mem_singleton.mp hx with rfl; exact hτ₂
  simpa [Finset.card_pair (ne_of_lt hlt)] using Finset.card_le_card hsub

private lemma three_le_numReplenishments_of_lt {sol : Solution} {τ₁ τ₂ τ₃ : ℤ}
    (hτ₁ : τ₁ ∈ sol.replenishments) (hτ₂ : τ₂ ∈ sol.replenishments)
    (hτ₃ : τ₃ ∈ sol.replenishments) (h12 : τ₁ < τ₂) (h23 : τ₂ < τ₃) :
    3 ≤ sol.numReplenishments := by
  rw [Solution.numReplenishments_def]
  have hsub : {τ₁, τ₂, τ₃} ⊆ sol.replenishments := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hτ₁
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hτ₂
      · rcases Finset.mem_singleton.mp hx with rfl; exact hτ₃
  have hcard : ({τ₁, τ₂, τ₃} : Finset ℤ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (ne_of_lt h23)]
  simpa [hcard] using Finset.card_le_card hsub

private lemma cost_ge_of_repl_and_flow {sol : Solution} {I : Input} {K q r F : ℤ}
    (hK : 1 ≤ K) (hq : q ≤ (sol.numReplenishments : ℤ)) (hr : r ∈ I.jobs)
    (hF : F ≤ sol.flowTime r) : q * K + F ≤ sol.cost I K := by
  rw [Solution.cost_eq]
  have hrep : q * K ≤ K * (sol.numReplenishments : ℤ) := by
    rw [mul_comm q K]
    exact mul_le_mul_of_nonneg_left hq (by omega)
  have hmax : F ≤ sol.maxFlowTime I := le_trans hF (sol.flowTime_le_maxFlowTime hr)
  linarith

private lemma real_cost_le_mul_bound {sol : Solution} {I : Input} {K B : ℤ} {c c₁ : ℝ}
    (hcomp : ((sol.cost I K : ℤ) : ℝ) ≤ c * ((I.optCost K : ℤ) : ℝ)) (hK : 1 ≤ K)
    (hc : c ≤ c₁) (hc₁ : 0 ≤ c₁) (hB : I.optCost K ≤ B) :
    ((sol.cost I K : ℤ) : ℝ) ≤ c₁ * (B : ℝ) := by
  have hopt_nonneg : (0 : ℝ) ≤ (I.optCost K : ℝ) := by
    have : 0 ≤ I.optCost K := by linarith [I.add_one_le_optCost hK]
    exact_mod_cast this
  have h1 : c * (I.optCost K : ℝ) ≤ c₁ * (I.optCost K : ℝ) :=
    mul_le_mul_of_nonneg_right hc hopt_nonneg
  have h2 : c₁ * (I.optCost K : ℝ) ≤ c₁ * (B : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hB) hc₁
  linarith

end Helpers

section LowerBounds

/-- On nonnegative two-job inputs, no causal deterministic online algorithm can be
`c`-competitive for any `c < 3 / 2`. -/
theorem no_better_than_three_halves_two_jobs (run : ℤ → Input → Solution) {c : ℝ}
    (hc : c < 3 / 2) :
    ¬ IsCompetitiveOn {I : Input | I.IsNonneg ∧ I.numJobs = 2} run c := by
  intro hcomp
  let c₁ : ℝ := max c 1
  have hc_le : c ≤ c₁ := le_max_left c 1
  have hc₁_ge : 1 ≤ c₁ := le_max_right c 1
  have hc₁_lt : c₁ < 3 / 2 := max_lt hc (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (c₁ / (3 - 2 * c₁))
  let K : ℤ := (N : ℤ) + 1
  have hK : 1 ≤ K := by omega
  have hK_real : c₁ / (3 - 2 * c₁) < (K : ℝ) := by
    have : (N : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : (N : ℤ) < K)
    linarith
  have hK_ineq : c₁ * (2 * (K : ℝ) + 1) < 3 * (K : ℝ) := by
    have hmul : c₁ < (K : ℝ) * (3 - 2 * c₁) :=
      (div_lt_iff₀ (by linarith : (0 : ℝ) < 3 - 2 * c₁)).mp hK_real
    linarith
  let M : ℤ := 2 * K
  have hM : 1 ≤ M := by omega
  let I_big := twoJobInput M hM
  have hI_big : I_big ∈ {I : Input | I.IsNonneg ∧ I.numJobs = 2} :=
    ⟨isNonneg_twoJobInput M hM, numJobs_twoJobInput M hM⟩
  have hfeas_big := hcomp.isOnlineOn.isFeasible hK hI_big
  let t : ℤ := (run K I_big).startTime 0
  have ht0 : 0 ≤ t := hfeas_big.le_startTime (by simp [I_big])
  have hcost_big_lb : K + (t + 1) ≤ (run K I_big).cost I_big K := by
    have hq : (1 : ℤ) ≤ (run K I_big).numReplenishments :=
      Int.ofNat_le.mpr (run K I_big).one_le_numReplenishments
    simpa [Solution.flowTime_eq, t] using
      cost_ge_of_repl_and_flow hK hq (by simp [I_big] : (0 : ℤ) ∈ I_big.jobs) le_rfl
  have hopt_big : I_big.optCost K ≤ 2 * K + 1 := by
    rw [optCost_twoJobInput hK hM]
    exact min_le_right _ _
  have hcost_big_ub : (run K I_big).cost I_big K < 3 * K := by
    have hr := real_cost_le_mul_bound (hcomp.cost_le hK hI_big) hK hc_le (by linarith) hopt_big
    push_cast at hr
    rw [← Int.cast_lt (R := ℝ)]
    push_cast
    linarith
  have ht_lt : t + 1 < M := by omega
  let I₂ := twoJobInput (t + 1) (by omega)
  have hI₂ : I₂ ∈ {I : Input | I.IsNonneg ∧ I.numJobs = 2} :=
    ⟨isNonneg_twoJobInput (t + 1) (by omega), numJobs_twoJobInput (t + 1) (by omega)⟩
  have hag := agreesUpTo_twoJobInput hM (by omega : 1 ≤ t + 1) (by omega : t < M)
    (by omega : t < t + 1)
  have ht_eq : (run K I₂).startTime 0 = t :=
    (hcomp.isOnlineOn.startTime_eq hK hI_big hI₂ hag (by simp [I_big]) ht0 le_rfl).symm
  have hfeas₂ := hcomp.isOnlineOn.isFeasible hK hI₂
  obtain ⟨τ₁, hτ₁, hτ₁_ge, hτ₁_le⟩ :=
    (Solution.isFeasible_iff _ _).mp hfeas₂ |>.1 0 (by simp [I₂])
  obtain ⟨τ₂, hτ₂, hτ₂_ge, -⟩ :=
    (Solution.isFeasible_iff _ _).mp hfeas₂ |>.1 (t + 1) (by simp [I₂])
  have hq₂ : (2 : ℤ) ≤ (run K I₂).numReplenishments :=
    Int.ofNat_le.mpr (two_le_numReplenishments_of_lt hτ₁ hτ₂ (by omega))
  have hcost₂_lb : 2 * K + t + 1 ≤ (run K I₂).cost I₂ K := by
    simpa [Solution.flowTime_eq, ht_eq, add_assoc] using
      cost_ge_of_repl_and_flow hK hq₂ (by simp [I₂] : (0 : ℤ) ∈ I₂.jobs) le_rfl
  by_cases hKt : K ≤ t
  · have hopt₂ : I₂.optCost K ≤ 2 * K + 1 := by
      rw [optCost_twoJobInput hK (by omega)]
      exact min_le_right _ _
    have hr := real_cost_le_mul_bound (hcomp.cost_le hK hI₂) hK hc_le (by linarith) hopt₂
    push_cast at hr
    have h3K : (3 * (K : ℝ)) ≤ ((run K I₂).cost I₂ K : ℝ) := by
      exact_mod_cast (by omega : 3 * K ≤ (run K I₂).cost I₂ K)
    linarith
  · have hopt₂ : I₂.optCost K ≤ K + t + 2 := by
      rw [optCost_twoJobInput hK (by omega)]
      exact le_trans (min_le_left _ _) (by omega)
    have hr := real_cost_le_mul_bound (hcomp.cost_le hK hI₂) hK hc_le (by linarith) hopt₂
    push_cast at hr
    have hlb : (2 * (K : ℝ) + (t : ℝ) + 1) ≤ ((run K I₂).cost I₂ K : ℝ) := by
      exact_mod_cast hcost₂_lb
    have ht_le : (t : ℝ) ≤ (K : ℝ) - 1 := by exact_mod_cast (by omega : t ≤ K - 1)
    nlinarith

/-- On general two-job inputs, no causal deterministic online algorithm can be `c`-competitive
for any `c < 3 / 2`. -/
theorem no_better_than_three_halves_of_numJobs_eq_two (run : ℤ → Input → Solution) {c : ℝ}
    (hc : c < 3 / 2) : ¬ IsCompetitiveOn {I : Input | I.numJobs = 2} run c :=
  fun hcomp ↦ no_better_than_three_halves_two_jobs run hc (hcomp.mono fun _ hI ↦ hI.2)

/-- No global `OnlineAlgorithm` can be `c`-competitive for any `c < 3 / 2`. -/
theorem no_onlineAlgorithm_better_than_three_halves (alg : OnlineAlgorithm) {c : ℝ}
    (hc : c < 3 / 2) : ¬ alg.IsCompetitive c :=
  fun hcomp ↦ no_better_than_three_halves_two_jobs alg.run hc (hcomp.mono (Set.subset_univ _))

/-- On nonnegative three-job inputs, no causal deterministic online algorithm can be
`c`-competitive for any `c < 4 / 3`. -/
theorem no_better_than_four_thirds_of_numJobs_eq_three (run : ℤ → Input → Solution) {c : ℝ}
    (hc : c < 4 / 3) :
    ¬ IsCompetitiveOn {I : Input | I.IsNonneg ∧ I.numJobs = 3} run c := by
  intro hcomp
  let c₁ : ℝ := max c 1
  have hc_le : c ≤ c₁ := le_max_left c 1
  have hc₁_ge : 1 ≤ c₁ := le_max_right c 1
  have hc₁_lt : c₁ < 4 / 3 := max_lt hc (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (c₁ / (4 - 3 * c₁))
  let K : ℤ := (N : ℤ) + 1
  have hK : 1 ≤ K := by omega
  have hK_real : c₁ / (4 - 3 * c₁) < (K : ℝ) := by
    have : (N : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : (N : ℤ) < K)
    linarith
  have hK_ineq : c₁ * (3 * (K : ℝ) + 1) < 4 * (K : ℝ) := by
    have hmul : c₁ < (K : ℝ) * (4 - 3 * c₁) :=
      (div_lt_iff₀ (by linarith : (0 : ℝ) < 4 - 3 * c₁)).mp hK_real
    linarith
  have hK_ineq' : c₁ * (3 * (K : ℝ)) < 4 * (K : ℝ) - 1 := by nlinarith
  let M : ℤ := 5 * K
  have hM : 1 ≤ M := by omega
  let I₀ := threeJobInput M (2 * M) hM (by omega)
  have hI₀ : I₀ ∈ {I : Input | I.IsNonneg ∧ I.numJobs = 3} :=
    ⟨isNonneg_threeJobInput M (2 * M) hM (by omega),
      numJobs_threeJobInput M (2 * M) hM (by omega)⟩
  have hfeas₀ := hcomp.isOnlineOn.isFeasible hK hI₀
  let t₁ : ℤ := (run K I₀).startTime 0
  have ht₁_nonneg : 0 ≤ t₁ := hfeas₀.le_startTime (by simp [I₀])
  have hcost₀_lb : K + (t₁ + 1) ≤ (run K I₀).cost I₀ K := by
    have hq : (1 : ℤ) ≤ (run K I₀).numReplenishments :=
      Int.ofNat_le.mpr (run K I₀).one_le_numReplenishments
    simpa [Solution.flowTime_eq, t₁] using
      cost_ge_of_repl_and_flow hK hq (by simp [I₀] : (0 : ℤ) ∈ I₀.jobs) le_rfl
  have hopt₀ := optCost_threeJobInput_le_three_repl hK hM (by omega : M + 1 ≤ 2 * M)
  have hcost₀_ub : (run K I₀).cost I₀ K < 4 * K := by
    have hr := real_cost_le_mul_bound (hcomp.cost_le hK hI₀) hK hc_le (by linarith) hopt₀
    push_cast at hr
    rw [← Int.cast_lt (R := ℝ)]
    push_cast
    linarith
  have ht₁_lt : t₁ + 1 < 3 * K := by omega
  let I₁ := threeJobInput (t₁ + 1) M (by omega) (by omega)
  have hI₁ : I₁ ∈ {I : Input | I.IsNonneg ∧ I.numJobs = 3} :=
    ⟨isNonneg_threeJobInput (t₁ + 1) M (by omega) (by omega),
      numJobs_threeJobInput (t₁ + 1) M (by omega) (by omega)⟩
  have hag₀₁ := agreesUpTo_threeJobInput_fst hM (by omega : M + 1 ≤ 2 * M)
    (by omega : 1 ≤ t₁ + 1) (by omega : t₁ + 1 + 1 ≤ M) (by omega : t₁ < M)
    (by omega : t₁ < t₁ + 1)
  have ht₁_eq₁ : (run K I₁).startTime 0 = t₁ :=
    (hcomp.isOnlineOn.startTime_eq hK hI₀ hI₁ hag₀₁ (by simp [I₀]) ht₁_nonneg le_rfl).symm
  have hfeas₁ := hcomp.isOnlineOn.isFeasible hK hI₁
  let t₂ : ℤ := (run K I₁).startTime (t₁ + 1)
  have ht₁₂ : t₁ + 1 ≤ t₂ := hfeas₁.le_startTime (by simp [I₁])
  obtain ⟨τ₁, hτ₁, hτ₁_ge, hτ₁_le⟩ :=
    (Solution.isFeasible_iff _ _).mp hfeas₁ |>.1 0 (by simp [I₁])
  obtain ⟨τ₂, hτ₂, hτ₂_ge, -⟩ :=
    (Solution.isFeasible_iff _ _).mp hfeas₁ |>.1 (t₁ + 1) (by simp [I₁])
  have hq₁ : (2 : ℤ) ≤ (run K I₁).numReplenishments :=
    Int.ofNat_le.mpr (two_le_numReplenishments_of_lt hτ₁ hτ₂ (by omega))
  have hcost₁_lb : 2 * K + (t₂ - t₁) ≤ (run K I₁).cost I₁ K := by
    have hfl : t₂ - t₁ ≤ (run K I₁).flowTime (t₁ + 1) := by
      rw [Solution.flowTime_eq]; change t₂ - t₁ ≤ t₂ + 1 - (t₁ + 1); omega
    exact cost_ge_of_repl_and_flow hK hq₁ (by simp [I₁] : t₁ + 1 ∈ I₁.jobs) hfl
  have hopt₁ := optCost_threeJobInput_le_three_repl hK (by omega : 1 ≤ t₁ + 1)
    (by omega : t₁ + 1 + 1 ≤ M)
  have hcost₁_ub : (run K I₁).cost I₁ K < 4 * K := by
    have hr := real_cost_le_mul_bound (hcomp.cost_le hK hI₁) hK hc_le (by linarith) hopt₁
    push_cast at hr
    rw [← Int.cast_lt (R := ℝ)]
    push_cast
    linarith
  have ht₂_lt : t₂ + 1 < M := by omega
  let I₂ := threeJobInput (t₁ + 1) (t₂ + 1) (by omega) (by omega)
  have hI₂ : I₂ ∈ {I : Input | I.IsNonneg ∧ I.numJobs = 3} :=
    ⟨isNonneg_threeJobInput (t₁ + 1) (t₂ + 1) (by omega) (by omega),
      numJobs_threeJobInput (t₁ + 1) (t₂ + 1) (by omega) (by omega)⟩
  have hag₁₂ := agreesUpTo_threeJobInput_snd (by omega : 1 ≤ t₁ + 1)
    (by omega : t₁ + 1 + 1 ≤ M) (by omega : t₁ + 1 + 1 ≤ t₂ + 1) (by omega : t₂ < M)
    (by omega : t₂ < t₂ + 1)
  have ht₁_eq₂ : (run K I₂).startTime 0 = t₁ :=
    (hcomp.isOnlineOn.startTime_eq hK hI₁ hI₂ hag₁₂ (by simp [I₁])
      (by omega : (0 : ℤ) ≤ t₂) (by omega : (run K I₁).startTime 0 ≤ t₂)).symm.trans ht₁_eq₁
  have ht₂_eq₂ : (run K I₂).startTime (t₁ + 1) = t₂ :=
    (hcomp.isOnlineOn.startTime_eq hK hI₁ hI₂ hag₁₂ (by simp [I₁]) ht₁₂ le_rfl).symm
  have hfeas₂ := hcomp.isOnlineOn.isFeasible hK hI₂
  obtain ⟨σ₁, hσ₁, hσ₁_ge, hσ₁_le⟩ :=
    (Solution.isFeasible_iff _ _).mp hfeas₂ |>.1 0 (by simp [I₂])
  obtain ⟨σ₂, hσ₂, hσ₂_ge, hσ₂_le⟩ :=
    (Solution.isFeasible_iff _ _).mp hfeas₂ |>.1 (t₁ + 1) (by simp [I₂])
  obtain ⟨σ₃, hσ₃, hσ₃_ge, -⟩ :=
    (Solution.isFeasible_iff _ _).mp hfeas₂ |>.1 (t₂ + 1) (by simp [I₂])
  have hq₂ : (3 : ℤ) ≤ (run K I₂).numReplenishments :=
    Int.ofNat_le.mpr (three_le_numReplenishments_of_lt hσ₁ hσ₂ hσ₃ (by omega) (by omega))
  have hcost₂_fst : 3 * K + (t₁ + 1) ≤ (run K I₂).cost I₂ K := by
    simpa [Solution.flowTime_eq, ht₁_eq₂] using
      cost_ge_of_repl_and_flow hK hq₂ (by simp [I₂] : (0 : ℤ) ∈ I₂.jobs) le_rfl
  have hcost₂_snd : 3 * K + (t₂ - t₁) ≤ (run K I₂).cost I₂ K := by
    have hfl : t₂ - t₁ ≤ (run K I₂).flowTime (t₁ + 1) := by
      rw [Solution.flowTime_eq, ht₂_eq₂]; omega
    exact cost_ge_of_repl_and_flow hK hq₂ (by simp [I₂] : t₁ + 1 ∈ I₂.jobs) hfl
  by_cases ht₁K : K ≤ t₁
  · have hopt₂ := optCost_threeJobInput_le_three_repl hK (by omega : 1 ≤ t₁ + 1)
      (by omega : t₁ + 1 + 1 ≤ t₂ + 1)
    have hr := real_cost_le_mul_bound (hcomp.cost_le hK hI₂) hK hc_le (by linarith) hopt₂
    push_cast at hr
    have h4K : (4 * (K : ℝ)) ≤ ((run K I₂).cost I₂ K : ℝ) := by
      exact_mod_cast (by omega : 4 * K ≤ (run K I₂).cost I₂ K)
    linarith
  · by_cases hdiffK : K ≤ t₂ - t₁
    · have hopt₂ := optCost_threeJobInput_le_three_repl hK (by omega : 1 ≤ t₁ + 1)
        (by omega : t₁ + 1 + 1 ≤ t₂ + 1)
      have hr := real_cost_le_mul_bound (hcomp.cost_le hK hI₂) hK hc_le (by linarith) hopt₂
      push_cast at hr
      have h4K : (4 * (K : ℝ)) ≤ ((run K I₂).cost I₂ K : ℝ) := by
        exact_mod_cast (by omega : 4 * K ≤ (run K I₂).cost I₂ K)
      linarith
    · have hopt₂ : I₂.optCost K ≤ K + t₂ + 2 := by
        have h := optCost_threeJobInput_le_one_repl hK (by omega : 1 ≤ t₁ + 1)
          (by omega : t₁ + 1 + 1 ≤ t₂ + 1)
        exact le_trans h (by omega)
      have hr := real_cost_le_mul_bound (hcomp.cost_le hK hI₂) hK hc_le (by linarith) hopt₂
      push_cast at hr
      have hlb : (2 * (K : ℝ) + (t₂ : ℝ) + 1) ≤ ((run K I₂).cost I₂ K : ℝ) := by
        exact_mod_cast (by omega : 2 * K + t₂ + 1 ≤ (run K I₂).cost I₂ K)
      have ht₂_le : (t₂ : ℝ) ≤ 2 * (K : ℝ) - 2 := by
        exact_mod_cast (by omega : t₂ ≤ 2 * K - 2)
      nlinarith

/-- On nonnegative inputs with at least three jobs, no causal deterministic online algorithm can
be `c`-competitive for any `c < 4 / 3`. -/
theorem no_better_than_four_thirds_three_jobs (run : ℤ → Input → Solution) {c : ℝ}
    (hc : c < 4 / 3) :
    ¬ IsCompetitiveOn {I : Input | I.IsNonneg ∧ 3 ≤ I.numJobs} run c :=
  fun hcomp ↦
    have hsub : {I : Input | I.IsNonneg ∧ I.numJobs = 3} ⊆
        {I : Input | I.IsNonneg ∧ 3 ≤ I.numJobs} :=
      fun _ hI ↦ ⟨hI.1, le_of_eq hI.2.symm⟩
    no_better_than_four_thirds_of_numJobs_eq_three run hc (hcomp.mono hsub)

/-- On general inputs with at least three jobs, no causal deterministic online algorithm can be
`c`-competitive for any `c < 4 / 3`. -/
theorem no_better_than_four_thirds_of_three_le_numJobs (run : ℤ → Input → Solution) {c : ℝ}
    (hc : c < 4 / 3) : ¬ IsCompetitiveOn {I : Input | 3 ≤ I.numJobs} run c :=
  fun hcomp ↦ no_better_than_four_thirds_three_jobs run hc (hcomp.mono fun _ hI ↦ hI.2)

/-- No global `OnlineAlgorithm` can be `c`-competitive for any `c < 4 / 3`. -/
theorem no_onlineAlgorithm_better_than_four_thirds (alg : OnlineAlgorithm) {c : ℝ}
    (hc : c < 4 / 3) : ¬ alg.IsCompetitive c :=
  fun hcomp ↦ no_better_than_four_thirds_three_jobs alg.run hc (hcomp.mono (Set.subset_univ _))

end LowerBounds

end Papers.arxiv_2208_02748
