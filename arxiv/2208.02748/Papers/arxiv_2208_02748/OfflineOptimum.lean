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

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2208_02748.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Offline Properties of Single-Machine Scheduling with Joint Replenishment (`arXiv:2208.02748`)

Formalization of Section 3 (properties of the offline optimum) of Györgyi, Kis, and Tamási,
*An online joint replenishment problem combined with single machine scheduling*
(`arXiv:2208.02748v1`).

## Main declarations

- **Structural normalizations and monotonicity**: `exists_strictMonoOn_feasible_cost_le`,
  `greedySchedule_cost_le_of_strictMonoOn`, `greedySchedule_cost_le`,
  `exists_replenishments_subset_feasible_cost_le`, `exists_greedySchedule_cost_le`,
  `optCost_mono_subset`.
- **Non-distinct release dates vs. general processing times**:
  `exists_generalInstance_optCost_eq_unitInstance`,
  `exists_unitInstance_optCost_eq_generalInstance`.
- **Consecutive block flow time and greedy attainment**:
  `flowTime_ge_flowTime_of_consecutive`, `not_obs_fmax_idle_general`,
  `greedySchedule_maxFlowTime_attained_at_replenishment`, `exists_isOptimal_greedySchedule`.
- **Exact optimum and square-root bounds for `p`-regular inputs**: `ceilDivPos`,
  `flowTime_ge_of_replenishment_regularInput`, `exists_flowTime_ge_ceil_div_regularInput`,
  `cost_ge_ceil_div_regularInput`, `minCostWithRepl_regularInput_eq`,
  `optCost_regularInput_eq_sInf`, `exists_numReplenishments_optCost_regularInput`,
  `regularRelaxCost`, `two_sqrt_sub_le_regularRelaxCost`, `regularRelaxCost_sqrt_eq`,
  `sInf_regularRelaxCost_eq`, `sInf_regularRelaxCost_le_optCost_regularInput`,
  `two_sqrt_sub_le_optCost_regularInput`, `optCost_regularInput_le_two_sqrt_add`.
- **Dense, associated `p`-regular, and `p`-bounded span bounds**:
  `optCost_le_optCost_denseInput`, `not_associatedRegularInput_optCost_le`,
  `span_add_le_numReplenishments_mul_of_isBounded`, `two_sqrt_span_le_optCost_of_isBounded`,
  `optCost_image_add`, `associatedRegularInput_optCost_sub_le_optCost`.

## Source correspondence

- `exists_strictMonoOn_feasible_cost_le`: Section 3, `\label{obs:repl_times_increasing}`.
- `exists_replenishments_subset_feasible_cost_le`: Section 3, `\label{obs:repl_times_rel_dates}`.
- `optCost_mono_subset`: Section 3, `\label{obs:subset}`.
- `exists_generalInstance_optCost_eq_unitInstance` and
  `exists_unitInstance_optCost_eq_generalInstance`: Section 3, `\label{prop:distinct}`.
- `flowTime_ge_flowTime_of_consecutive`: Section 3, `\label{obs:block_flowtime}`.
- `not_obs_fmax_idle_general` and `greedySchedule_maxFlowTime_attained_at_replenishment`:
  Section 3, `\label{obs:fmax_idle}` (general counterexample and greedy repair).
- `exists_isOptimal_greedySchedule`: Section 3, greedy optimal schedule reduction.
- `flowTime_ge_of_replenishment_regularInput`, `exists_flowTime_ge_ceil_div_regularInput`, and
  `cost_ge_ceil_div_regularInput`: Section 3, `\label{obs:flowtime_from_replenishment}`.
- `minCostWithRepl_regularInput_eq`: Section 3, `\label{prop:opt_q_repl}`.
- `optCost_regularInput_eq_sInf`, `exists_numReplenishments_optCost_regularInput`, and
  `exists_isOptimal_numReplenishments_eq_of_optCost_eq`: Section 3, `\label{lem:opt_balanced}`.
- `regularRelaxCost`, `two_sqrt_sub_le_regularRelaxCost`, `regularRelaxCost_sqrt_eq`,
  `sInf_regularRelaxCost_eq`, `sInf_regularRelaxCost_le_optCost_regularInput`, and
  `two_sqrt_sub_le_optCost_regularInput`: Section 3, `\label{lem:opt_lb}`.
- `optCost_regularInput_le_two_sqrt_add`: Section 3, `\label{lem:opt_lb_diff}`.
- `optCost_le_optCost_denseInput`, `not_associatedRegularInput_optCost_le`,
  `two_sqrt_span_le_optCost_of_isBounded`, and `associatedRegularInput_optCost_sub_le_optCost`:
  Section 3, `\label{prop:opt_R_I}` and repaired `p`-bounded lower bounds.

## Formalization notes

- **`\label{obs:fmax_idle}` (`arXiv:2208.02748v1`, Section 3)**: The compiled claim that for
  every feasible solution the maximum flow time is attained at the first job scheduled at a
  replenishment preceded by idle time fails in general, even when replenishments lie in `I.jobs`
  (`not_obs_fmax_idle_general`). It holds for greedy release-date-order schedules
  (`greedySchedule_maxFlowTime_attained_at_replenishment`), which suffices for optimality.
- **`\label{prop:opt_R_I}` (`arXiv:2208.02748v1`, Section 3)**: While
  `OPT(I) ≤ OPT(D_I)` holds (`optCost_le_optCost_denseInput`), the reverse inequality
  `OPT(R_I) ≤ OPT(I)` for `p`-bounded inputs fails in general because shifting a job to a later
  release date in `R_I` at the same start time can miss an intermediate replenishment; on
  `{0, 1, 3, 4}` (`p = 2, K = 2`), `OPT(I) ≤ 6 < 7 ≤ OPT(R_I)`
  (`not_associatedRegularInput_optCost_le`). Repaired bounds give
  `2 * sqrt ((t_max - t_min + p) * K) - p + 1 ≤ OPT(I)` and `OPT(R_I) - p - K ≤ OPT(I)`.
-/

@[expose] public section

namespace Papers.arxiv_2208_02748

universe u

section OrderingAndNormalization

private lemma strictMono_sub_ge {N : ℕ} {f : Fin N → ℤ} (hf : StrictMono f)
    {a b : Fin N} (hab : a ≤ b) : (b : ℤ) - (a : ℤ) ≤ f b - f a := by
  have haux : ∀ n m : ℕ, ∀ (hm : m < N) (hn : n < N), m ≤ n →
      (n : ℤ) - (m : ℤ) ≤ f ⟨n, hn⟩ - f ⟨m, hm⟩ := by
    intro n; induction n with
    | zero => intro m hm hn hle; obtain rfl : m = 0 := by omega
              simp
    | succ n ih =>
      intro m hm hn hle; rcases Nat.lt_or_eq_of_le hle with hlt | rfl
      · have := hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n) :
          (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin N) < ⟨n + 1, hn⟩)
        have := ih m hm (Nat.lt_of_succ_lt hn) (Nat.lt_succ_iff.mp hlt); omega
      · simp
  exact haux b.1 a.1 a.2 b.2 (Fin.le_iff_val_le_val.mp hab)

private lemma exists_mono_feasible_cost_le_unit {J : Type*} {N : ℕ} [Fintype J] [Nonempty J]
    (U : UnitInstance J) (e : Fin N ≃ J) (hmono : Monotone (U.releaseDate ∘ e))
    (usol : GeneralSolution J) (husol : usol.IsFeasible U.toGeneralInstance) (K : ℤ) :
    ∃ (s : Fin N → ℤ) (usol' : GeneralSolution J),
      StrictMono s ∧ usol'.IsFeasible U.toGeneralInstance ∧
        usol'.replenishments = usol.replenishments ∧
        (∀ i : Fin N, usol'.startTime (e i) = s i) ∧
        usol'.cost U.toGeneralInstance K ≤ usol.cost U.toGeneralInstance K := by
  classical
  have hinj : Function.Injective usol.startTime := fun j₁ j₂ heq ↦ by
    by_contra hne
    rcases (GeneralSolution.isFeasible_iff usol U.toGeneralInstance).mp husol |>.2 j₁ j₂ hne with
      h1 | h2 <;> simp_all only [UnitInstance.toGeneralInstance_procTime] <;> omega
  let T := Finset.univ.image usol.startTime
  have hT_card : T.card = N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_congr e.symm,
      Fintype.card_fin]
  let s : Fin N → ℤ := T.orderEmbOfFin hT_card
  have hs_mono : StrictMono s := (T.orderEmbOfFin hT_card).strictMono
  have hex_idx (i : Fin N) : ∃ j : Fin N, s j = usol.startTime (e i) := by
    have hmem : usol.startTime (e i) ∈ (T : Set ℤ) := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rwa [← Finset.range_orderEmbOfFin T hT_card] at hmem
  let σ (i : Fin N) : Fin N := Classical.choose (hex_idx i)
  have hσ_spec (i : Fin N) : s (σ i) = usol.startTime (e i) := Classical.choose_spec (hex_idx i)
  have hσ_inj : Function.Injective σ := fun i₁ i₂ heq ↦
    e.injective (hinj (by rw [← hσ_spec i₁, ← hσ_spec i₂, heq]))
  let σEquiv := Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩)
  have hcard_lt (i : Fin N) :
      (Finset.univ.filter (· < i)).card < (Finset.univ.filter (· ≤ i)).card :=
    Finset.card_lt_card ⟨fun _ hx ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hx).2⟩, fun hsub ↦ lt_irrefl i
        (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩))).2⟩
  have hupper (i : Fin N) : ∃ k : Fin N, k ≤ i ∧ i ≤ σ k := by
    by_contra hno; push Not at hno
    exact not_lt_of_ge (Finset.card_le_card_of_injOn σ (fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hno k (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2⟩)
      (fun _ _ _ _ heq ↦ hσ_inj heq)) (hcard_lt i)
  have hlower (i : Fin N) : ∃ m : Fin N, i ≤ m ∧ σ m ≤ i := by
    by_contra hno; push Not at hno
    refine not_lt_of_ge (Finset.card_le_card_of_injOn σEquiv.symm (fun j hj ↦ ?_)
      (fun _ _ _ _ heq ↦ σEquiv.symm.injective heq)) (hcard_lt i)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; by_contra hnot
    exact not_lt_of_ge (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      (σEquiv.apply_symm_apply j ▸ hno (σEquiv.symm j) (not_lt.mp hnot))
  let usol' : GeneralSolution J :=
    ⟨fun j ↦ s (e.symm j), usol.replenishments, usol.replenishments_nonempty⟩
  have hfeas' : usol'.IsFeasible U.toGeneralInstance := by
    rw [GeneralSolution.isFeasible_iff]; refine ⟨fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := e.surjective j; obtain ⟨m, him, hmi⟩ := hlower i
      obtain ⟨τ, hτ, hrm, hms⟩ :=
        (GeneralSolution.isFeasible_iff usol U.toGeneralInstance).mp husol |>.1 (e m)
      have hsle : usol.startTime (e m) ≤ usol'.startTime (e i) := by
        simpa [usol', hσ_spec m] using hs_mono.monotone hmi
      exact ⟨τ, hτ, le_trans (hmono him) hrm, le_trans hms hsle⟩
    · rcases lt_or_gt_of_ne (fun heq ↦ hne (e.symm.injective heq)) with h12 | h21
      · left; have := hs_mono h12; simp [usol']; omega
      · right; have := hs_mono h21; simp [usol']; omega
  have hmax' : usol'.maxFlowTime U.toGeneralInstance ≤ usol.maxFlowTime U.toGeneralInstance := by
    rw [GeneralSolution.maxFlowTime_le_iff]; intro j
    obtain ⟨i, rfl⟩ := e.surjective j; obtain ⟨k, hki, hik⟩ := hupper i
    have hrel : U.releaseDate (e k) ≤ U.releaseDate (e i) := hmono hki
    have hst : usol'.startTime (e i) ≤ usol.startTime (e k) := by
      simpa [usol', hσ_spec k] using hs_mono.monotone hik
    have hflow : usol'.flowTime U.toGeneralInstance (e i) ≤
        usol.flowTime U.toGeneralInstance (e k) := by
      rw [GeneralSolution.flowTime_eq, GeneralSolution.flowTime_eq]
      simp only [UnitInstance.toGeneralInstance_releaseDate,
        UnitInstance.toGeneralInstance_procTime]; linarith
    exact le_trans hflow (usol.flowTime_le_maxFlowTime U.toGeneralInstance (e k))
  refine ⟨s, usol', hs_mono, hfeas', rfl, fun i ↦ by simp [usol'], ?_⟩
  rw [GeneralSolution.cost_eq, GeneralSolution.cost_eq, GeneralSolution.numReplenishments_def,
    GeneralSolution.numReplenishments_def]; exact add_le_add_right hmax' _

/-- Every feasible solution on `I` can be reordered into a feasible solution with the same
replenishments, strictly increasing starting times in release-date order, and no larger cost. -/
theorem exists_strictMonoOn_feasible_cost_le (I : Input) (sol : Solution)
    (hsol : sol.IsFeasible I) (K : ℤ) :
    ∃ sol' : Solution, sol'.IsFeasible I ∧ sol'.replenishments = sol.replenishments ∧
      StrictMonoOn sol'.startTime (I.jobs : Set ℤ) ∧ sol'.cost I K ≤ sol.cost I K := by
  let e' : Fin I.numJobs ≃ I.jobs := (I.jobs.orderIsoOfFin rfl).toEquiv
  have he_val (i : Fin I.numJobs) : (e' i : ℤ) = I.releaseDate i := by rw [I.releaseDate_def]; rfl
  have hmono : Monotone (I.toUnitInstance.releaseDate ∘ e') := fun a b hab ↦ by
    change (e' a : ℤ) ≤ (e' b : ℤ); rw [he_val, he_val]; exact I.strictMono_releaseDate.monotone hab
  let usol : GeneralSolution I.jobs :=
    ⟨fun j ↦ sol.startTime j.1, sol.replenishments, sol.replenishments_nonempty⟩
  have husol : usol.IsFeasible I.toUnitInstance.toGeneralInstance := by
    rw [Solution.isFeasible_iff] at hsol; rw [GeneralSolution.isFeasible_iff]
    exact ⟨fun j ↦ hsol.1 j.1 j.2, fun j k hjk ↦ by
      simpa using hsol.2 j.1 j.2 k.1 k.2 (fun h ↦ hjk (Subtype.ext h))⟩
  obtain ⟨s, usol', hs_mono, hfeas', hrep', husol'_eq, hcost'⟩ :=
    exists_mono_feasible_cost_le_unit I.toUnitInstance e' hmono usol husol K
  let sol' : Solution := ⟨fun r ↦ if hr : r ∈ I.jobs then usol'.startTime ⟨r, hr⟩ else r,
    usol'.replenishments, usol'.replenishments_nonempty⟩
  refine ⟨sol', ?_, hrep', ?_, ?_⟩
  · rw [GeneralSolution.isFeasible_iff] at hfeas'; rw [Solution.isFeasible_iff]
    refine ⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ hne ↦ ?_⟩
    · obtain ⟨τ, hτ, h1, h2⟩ := hfeas'.1 ⟨r, hr⟩; exact ⟨τ, hτ, h1, by simpa [sol', hr] using h2⟩
    · simpa [sol', hr₁, hr₂] using
        hfeas'.2 ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ (fun h ↦ hne (congrArg Subtype.val h))
  · intro r₁ hr₁ r₂ hr₂ hlt
    obtain ⟨i₁, hi₁⟩ := I.exists_releaseDate_eq (Finset.mem_coe.mp hr₁)
    obtain ⟨i₂, hi₂⟩ := I.exists_releaseDate_eq (Finset.mem_coe.mp hr₂)
    have he₁ : e' i₁ = ⟨r₁, Finset.mem_coe.mp hr₁⟩ := Subtype.ext ((he_val i₁).trans hi₁)
    have he₂ : e' i₂ = ⟨r₂, Finset.mem_coe.mp hr₂⟩ := Subtype.ext ((he_val i₂).trans hi₂)
    have hs₁ : sol'.startTime r₁ = s i₁ := by
      dsimp [sol']; rw [dite_eq_left (Finset.mem_coe.mp hr₁), ← he₁, husol'_eq i₁]
    have hs₂ : sol'.startTime r₂ = s i₂ := by
      dsimp [sol']; rw [dite_eq_left (Finset.mem_coe.mp hr₂), ← he₂, husol'_eq i₂]
    rw [hs₁, hs₂]; exact hs_mono (I.releaseDate_lt_releaseDate_iff.mp (by rw [hi₁, hi₂]; exact hlt))
  · have hmax_le : sol'.maxFlowTime I ≤ sol.maxFlowTime I := by
      have h1 : sol'.maxFlowTime I ≤ usol'.maxFlowTime I.toUnitInstance.toGeneralInstance :=
        (sol'.maxFlowTime_le_iff I).mpr fun r hr ↦ by
          have : sol'.flowTime r = usol'.flowTime I.toUnitInstance.toGeneralInstance ⟨r, hr⟩ := by
            simp [Solution.flowTime_eq, GeneralSolution.flowTime_eq, sol', hr]
          exact this ▸ usol'.flowTime_le_maxFlowTime _ ⟨r, hr⟩
      have h2 : usol.maxFlowTime I.toUnitInstance.toGeneralInstance ≤ sol.maxFlowTime I :=
        (usol.maxFlowTime_le_iff _).mpr fun j ↦ by
          have : usol.flowTime I.toUnitInstance.toGeneralInstance j = sol.flowTime j.1 := by
            simp [Solution.flowTime_eq, GeneralSolution.flowTime_eq, usol]
          exact this ▸ sol.flowTime_le_maxFlowTime j.2
      rw [GeneralSolution.cost_eq, GeneralSolution.cost_eq, GeneralSolution.numReplenishments_def,
        GeneralSolution.numReplenishments_def, hrep'] at hcost'; linarith
    rw [Solution.cost_eq, Solution.cost_eq, Solution.numReplenishments_def,
      Solution.numReplenishments_def, show sol'.replenishments = sol.replenishments from hrep']
    exact add_le_add_right hmax_le _

/-- If `sol` is feasible for `I` and schedules jobs in strictly increasing release-date order,
then the greedy schedule on `sol.replenishments` is feasible and has no larger cost. -/
theorem greedySchedule_cost_le_of_strictMonoOn (I : Input) (sol : Solution)
    (hsol : sol.IsFeasible I) (hmono : StrictMonoOn sol.startTime (I.jobs : Set ℤ)) (K : ℤ) :
    (greedySchedule I sol.replenishments sol.replenishments_nonempty).IsFeasible I ∧
      (greedySchedule I sol.replenishments sol.replenishments_nonempty).cost I K ≤
        sol.cost I K := by
  have hcov : ∀ r ∈ I.jobs, ∃ τ ∈ sol.replenishments, r ≤ τ := fun r hr ↦ by
    obtain ⟨τ, hτ, h1, _⟩ := (Solution.isFeasible_iff sol I).mp hsol |>.1 r hr; exact ⟨τ, hτ, h1⟩
  have hstart_le : ∀ k : ℕ, ∀ (hk : k < I.numJobs),
      (greedySchedule I sol.replenishments sol.replenishments_nonempty).startTime
        (I.releaseDate ⟨k, hk⟩) ≤ sol.startTime (I.releaseDate ⟨k, hk⟩) := by
    intro k; induction k with
    | zero =>
      intro hk; rw [show (⟨0, hk⟩ : Fin I.numJobs) = ⟨0, I.numJobs_pos⟩ from rfl,
        greedySchedule_startTime_zero]
      obtain ⟨τ, hτ, h1, h2⟩ :=
        (Solution.isFeasible_iff sol I).mp hsol |>.1 _ (I.releaseDate_mem _)
      exact le_trans (nextReplenishment_le hτ h1) h2
    | succ k ih =>
      intro hk; have hk' := Nat.lt_of_succ_lt hk
      rw [greedySchedule_startTime_succ]; refine max_le ?_ ?_
      · have hlt := I.strictMono_releaseDate (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k) :
          (⟨k, hk'⟩ : Fin I.numJobs) < ⟨k + 1, hk⟩)
        have := hmono (I.releaseDate_mem _) (I.releaseDate_mem _) hlt; have := ih hk'; omega
      · obtain ⟨τ, hτ, h1, h2⟩ :=
          (Solution.isFeasible_iff sol I).mp hsol |>.1 _ (I.releaseDate_mem _)
        exact le_trans (nextReplenishment_le hτ h1) h2
  have hmax_le :
      (greedySchedule I sol.replenishments sol.replenishments_nonempty).maxFlowTime I ≤
        sol.maxFlowTime I := by
    rw [Solution.maxFlowTime_le_iff]; intro r hr; obtain ⟨i, rfl⟩ := I.exists_releaseDate_eq hr
    have hfl : (greedySchedule I sol.replenishments sol.replenishments_nonempty).flowTime
        (I.releaseDate i) ≤ sol.flowTime (I.releaseDate i) := by
      rw [Solution.flowTime_eq, Solution.flowTime_eq]; linarith [hstart_le i.1 i.2]
    exact le_trans hfl (sol.flowTime_le_maxFlowTime hr)
  refine ⟨greedySchedule_isFeasible I _ _ hcov, ?_⟩
  rw [Solution.cost_eq, Solution.cost_eq, Solution.numReplenishments_def,
    Solution.numReplenishments_def, greedySchedule_replenishments]; exact add_le_add_right hmax_le _

/-- For any feasible solution `sol` on `I`, the greedy schedule on `sol.replenishments` is
feasible and has no larger cost. -/
theorem greedySchedule_cost_le (I : Input) (sol : Solution) (hsol : sol.IsFeasible I) (K : ℤ) :
    (greedySchedule I sol.replenishments sol.replenishments_nonempty).IsFeasible I ∧
      (greedySchedule I sol.replenishments sol.replenishments_nonempty).cost I K ≤
        sol.cost I K := by
  obtain ⟨sol', hfeas', hrep', hmono', hcost'⟩ := exists_strictMonoOn_feasible_cost_le I sol hsol K
  obtain ⟨hg_feas, hg_cost⟩ := greedySchedule_cost_le_of_strictMonoOn I sol' hfeas' hmono' K
  rw [show greedySchedule I sol.replenishments sol.replenishments_nonempty =
    greedySchedule I sol'.replenishments sol'.replenishments_nonempty by congr 1; exact hrep'.symm]
  exact ⟨hg_feas, le_trans hg_cost hcost'⟩

/-- Every feasible solution `sol` on `I` can be transformed into a feasible solution whose
replenishments are a subset of `I.jobs` and whose cost (`K ≥ 1`) is at most `sol.cost I K`. -/
theorem exists_replenishments_subset_feasible_cost_le (I : Input) (sol : Solution)
    (hsol : sol.IsFeasible I) {K : ℤ} (hK : 1 ≤ K) :
    ∃ sol' : Solution, sol'.IsFeasible I ∧ sol'.replenishments ⊆ I.jobs ∧
      sol'.cost I K ≤ sol.cost I K := by
  let active := sol.replenishments.filter (fun τ ↦ (I.jobs.filter (· ≤ τ)).Nonempty)
  have hactive_ne : active.Nonempty := by
    obtain ⟨τ, hτ, hmin, _⟩ :=
      (Solution.isFeasible_iff sol I).mp hsol |>.1 I.minReleaseDate I.minReleaseDate_mem
    exact ⟨τ, Finset.mem_filter.mpr ⟨hτ, ⟨I.minReleaseDate,
      Finset.mem_filter.mpr ⟨I.minReleaseDate_mem, hmin⟩⟩⟩⟩
  let shift : ℤ → ℤ := fun τ ↦
    if h : (I.jobs.filter (· ≤ τ)).Nonempty then (I.jobs.filter (· ≤ τ)).max' h
    else I.minReleaseDate
  have hshift_eq {τ} (h : (I.jobs.filter (· ≤ τ)).Nonempty) :
      shift τ = (I.jobs.filter (· ≤ τ)).max' h := by dsimp [shift]; exact dite_eq_left h
  let sol' : Solution := ⟨sol.startTime, active.image shift, hactive_ne.image shift⟩
  refine ⟨sol', ?_, fun τ' hτ' ↦ ?_, ?_⟩
  · rw [Solution.isFeasible_iff]
    refine ⟨fun r hr ↦ ?_, (Solution.isFeasible_iff sol I).mp hsol |>.2⟩
    obtain ⟨τ, hτ, hrτ, hτs⟩ := (Solution.isFeasible_iff sol I).mp hsol |>.1 r hr
    have hne : (I.jobs.filter (· ≤ τ)).Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr, hrτ⟩⟩
    refine ⟨shift τ, Finset.mem_image_of_mem shift (Finset.mem_filter.mpr ⟨hτ, hne⟩), ?_, ?_⟩
    · rw [hshift_eq hne]
      exact (I.jobs.filter (· ≤ τ)).le_max' r (Finset.mem_filter.mpr ⟨hr, hrτ⟩)
    · exact le_trans (by rw [hshift_eq hne]; exact (Finset.mem_filter.mp
        ((I.jobs.filter (· ≤ τ)).max'_mem hne)).2) hτs
  · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hτ'
    have hne := (Finset.mem_filter.mp hτ).2; rw [hshift_eq hne]
    exact (Finset.mem_filter.mp ((I.jobs.filter (· ≤ τ)).max'_mem hne)).1
  · have hcard : sol'.numReplenishments ≤ sol.numReplenishments := by
      rw [Solution.numReplenishments_def, Solution.numReplenishments_def]
      exact le_trans Finset.card_image_le (Finset.card_filter_le _ _)
    rw [Solution.cost_eq, Solution.cost_eq, Solution.maxFlowTime_congr (sol₁ := sol')
      (sol₂ := sol) fun _ _ ↦ rfl]
    have := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hcard) (show 0 ≤ K by omega); omega

/-- Every feasible solution `sol` on `I` is dominated by a greedy schedule with replenishments
in `I.jobs` containing `I.maxReleaseDate`. -/
theorem exists_greedySchedule_cost_le (I : Input) (sol : Solution)
    (hsol : sol.IsFeasible I) {K : ℤ} (hK : 1 ≤ K) :
    ∃ (Q : Finset ℤ) (hne : Q.Nonempty), Q ⊆ I.jobs ∧ I.maxReleaseDate ∈ Q ∧
      (greedySchedule I Q hne).IsFeasible I ∧ (greedySchedule I Q hne).cost I K ≤ sol.cost I K := by
  obtain ⟨sol₁, hfeas₁, hsub₁, hcost₁⟩ :=
    exists_replenishments_subset_feasible_cost_le I sol hsol hK
  obtain ⟨hg_feas, hg_cost⟩ := greedySchedule_cost_le I sol₁ hfeas₁ K
  have hmax_mem : I.maxReleaseDate ∈ sol₁.replenishments := by
    obtain ⟨τ, hτ, hle, _⟩ :=
      (Solution.isFeasible_iff sol₁ I).mp hfeas₁ |>.1 I.maxReleaseDate I.maxReleaseDate_mem
    exact (le_antisymm (I.le_maxReleaseDate (hsub₁ hτ)) hle) ▸ hτ
  exact ⟨sol₁.replenishments, sol₁.replenishments_nonempty, hsub₁, hmax_mem, hg_feas,
    le_trans hg_cost hcost₁⟩

/-- Subset monotonicity of the offline optimum: if `I'.jobs ⊆ I.jobs` and `1 ≤ K`, then
`I'.optCost K ≤ I.optCost K`. -/
theorem optCost_mono_subset {I I' : Input} (hsub : I'.jobs ⊆ I.jobs) {K : ℤ} (hK : 1 ≤ K) :
    I'.optCost K ≤ I.optCost K := by
  obtain ⟨sol, hopt⟩ := I.exists_isOptimal hK
  obtain ⟨hfeas, hcost⟩ := (I.isOptimal_iff_cost_eq_optCost hK).mp hopt
  exact hcost ▸ le_trans (I'.optCost_le_cost hK (hfeas.subset hsub)) (sol.cost_mono_subset hsub K)

/-- Consecutive jobs `r₁ < r₂` with `S_{r₁} + 1 = S_{r₂}` satisfy `F_{r₂} ≤ F_{r₁}`. -/
theorem flowTime_ge_flowTime_of_consecutive (sol : Solution) {r₁ r₂ : ℤ}
    (hr : r₁ < r₂) (hconsec : sol.startTime r₁ + 1 = sol.startTime r₂) :
    sol.flowTime r₂ ≤ sol.flowTime r₁ := by
  rw [Solution.flowTime_eq, Solution.flowTime_eq]; omega

/-- Counterexample showing that for an arbitrary feasible solution (even with replenishments inside
`I.jobs`), the maximum flow time need not be attained at a job starting at a replenishment time
preceded by idle machine time. -/
theorem not_obs_fmax_idle_general :
    ∃ sol : Solution, sol.IsFeasible (unitRegularInput 2 (by omega)) ∧
      sol.replenishments ⊆ (unitRegularInput 2 (by omega)).jobs ∧
      ¬ ∃ r ∈ (unitRegularInput 2 (by omega)).jobs,
        sol.flowTime r = sol.maxFlowTime (unitRegularInput 2 (by omega)) ∧
          (sol.startTime r ∈ sol.replenishments ∨
            ∀ r' ∈ (unitRegularInput 2 (by omega)).jobs,
              sol.completionTime r' ≠ sol.startTime r) := by
  let I := unitRegularInput 2 (by omega)
  let sol : Solution := ⟨fun r ↦ if r = 0 then 2 else 1, {1}, Finset.singleton_nonempty 1⟩
  have hmem (r : ℤ) : r ∈ I.jobs ↔ r = 0 ∨ r = 1 := by rw [mem_unitRegularInput_iff]; omega
  have h0 : (0 : ℤ) ∈ I.jobs := (hmem 0).mpr (Or.inl rfl)
  have h1 : (1 : ℤ) ∈ I.jobs := (hmem 1).mpr (Or.inr rfl)
  have hfeas : sol.IsFeasible I := by
    rw [Solution.isFeasible_iff]; refine ⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ hne ↦ ?_⟩
    · rcases (hmem r).mp hr with rfl | rfl <;>
        exact ⟨1, Finset.mem_singleton_self 1, by omega, by simp [sol]⟩
    · rcases (hmem r₁).mp hr₁ with rfl | rfl <;>
        rcases (hmem r₂).mp hr₂ with rfl | rfl <;> simp [sol] at hne ⊢
  have hmax : sol.maxFlowTime I = 3 := le_antisymm
    ((sol.maxFlowTime_le_iff I).mpr fun r hr ↦ by
      rcases (hmem r).mp hr with rfl | rfl <;> simp [sol, Solution.flowTime_eq])
    (by have := sol.flowTime_le_maxFlowTime h0; rw [Solution.flowTime_eq] at this
        dsimp [sol] at this; omega)
  refine ⟨sol, hfeas, fun τ hτ ↦ Finset.mem_singleton.mp hτ ▸ h1, ?_⟩
  rintro ⟨r, hr, hflow, hdisj⟩; rcases (hmem r).mp hr with rfl | rfl
  · rcases hdisj with hrep | hidle
    · simp [sol] at hrep
    · exact hidle 1 h1 (by simp [sol, Solution.completionTime_def])
  · rw [hmax, Solution.flowTime_eq] at hflow; dsimp [sol] at hflow; omega

/-- For any covered replenishment set `Q`, the maximum flow time of `greedySchedule I Q hne` is
attained by a job starting at a replenishment in `Q` with idle machine time immediately prior. -/
theorem greedySchedule_maxFlowTime_attained_at_replenishment (I : Input) (Q : Finset ℤ)
    (hne : Q.Nonempty) (hcov : ∀ r ∈ I.jobs, ∃ τ ∈ Q, r ≤ τ) :
    ∃ r ∈ I.jobs,
      (greedySchedule I Q hne).flowTime r = (greedySchedule I Q hne).maxFlowTime I ∧
        (greedySchedule I Q hne).startTime r ∈ Q ∧
        ∀ r' ∈ I.jobs,
          (greedySchedule I Q hne).completionTime r' ≠ (greedySchedule I Q hne).startTime r := by
  classical
  let sol := greedySchedule I Q hne
  let P : ℕ → Prop := fun k ↦ ∃ hk : k < I.numJobs,
    sol.flowTime (I.releaseDate ⟨k, hk⟩) = sol.maxFlowTime I
  have hex : ∃ k, P k := by
    obtain ⟨r, hr, hmax⟩ := sol.exists_mem_flowTime_eq_maxFlowTime I
    obtain ⟨i, rfl⟩ := I.exists_releaseDate_eq hr; exact ⟨i.1, i.2, hmax⟩
  let k₀ := Nat.find hex; obtain ⟨hk₀, hflow₀⟩ := Nat.find_spec hex
  let r₀ := I.releaseDate ⟨k₀, hk₀⟩
  rcases Nat.eq_zero_or_pos k₀ with hk₀_z | hk₀_pos
  · have hst : sol.startTime r₀ = nextReplenishment Q r₀ := by
      dsimp [sol, r₀]; rw [show (⟨k₀, hk₀⟩ : Fin I.numJobs) = ⟨0, I.numJobs_pos⟩ from
        Fin.ext hk₀_z, greedySchedule_startTime_zero]
    refine ⟨r₀, I.releaseDate_mem _, hflow₀,
      hst ▸ nextReplenishment_mem (hcov _ (I.releaseDate_mem _)), fun r' hr' ↦ ?_⟩
    obtain ⟨j, rfl⟩ := I.exists_releaseDate_eq hr'; rw [Solution.completionTime_def]
    have hle := (strictMono_greedySchedule_startTime I Q hne).monotone
      (Fin.le_def.mpr (by dsimp; omega : (⟨k₀, hk₀⟩ : Fin I.numJobs).1 ≤ j.1))
    change sol.startTime r₀ ≤ sol.startTime (I.releaseDate j) at hle
    change sol.startTime (I.releaseDate j) + 1 ≠ sol.startTime r₀; omega
  · let k := k₀ - 1; have hk1 : k + 1 < I.numJobs := by omega
    have hk : k < I.numJobs := Nat.lt_of_succ_lt hk1
    have hr₀_eq : r₀ = I.releaseDate ⟨k + 1, hk1⟩ := by
      dsimp [r₀]; congr 1; exact Fin.ext (Nat.sub_add_cancel hk₀_pos).symm
    have hsucc : sol.startTime r₀ =
        max (sol.startTime (I.releaseDate ⟨k, hk⟩) + 1) (nextReplenishment Q r₀) := by
      dsimp [sol]; rw [hr₀_eq]; exact greedySchedule_startTime_succ I Q hne k hk1
    have hgap : sol.startTime (I.releaseDate ⟨k, hk⟩) + 1 < nextReplenishment Q r₀ := by
      by_contra hnot
      have hconsec : sol.startTime (I.releaseDate ⟨k, hk⟩) + 1 = sol.startTime r₀ := by
        rw [hsucc, max_eq_left (not_lt.mp hnot)]
      have hrel_lt : I.releaseDate ⟨k, hk⟩ < r₀ := by
        rw [hr₀_eq]; exact I.strictMono_releaseDate (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hflow_prev : sol.flowTime (I.releaseDate ⟨k, hk⟩) = sol.maxFlowTime I := le_antisymm
        (sol.flowTime_le_maxFlowTime (I.releaseDate_mem _))
        (hflow₀ ▸ flowTime_ge_flowTime_of_consecutive sol hrel_lt hconsec)
      exact Nat.find_min hex (by omega : k < k₀) ⟨hk, hflow_prev⟩
    have hst : sol.startTime r₀ = nextReplenishment Q r₀ := by
      rw [hsucc, max_eq_right (le_of_lt hgap)]
    refine ⟨r₀, I.releaseDate_mem _, hflow₀,
      hst ▸ nextReplenishment_mem (hcov _ (I.releaseDate_mem _)), fun r' hr' ↦ ?_⟩
    obtain ⟨j, rfl⟩ := I.exists_releaseDate_eq hr'; rw [Solution.completionTime_def]
    change sol.startTime (I.releaseDate j) + 1 ≠ sol.startTime r₀
    rcases le_or_gt j.1 k with hjk | hkj
    · have hst_le : sol.startTime (I.releaseDate j) ≤ sol.startTime (I.releaseDate ⟨k, hk⟩) :=
        (strictMono_greedySchedule_startTime I Q hne).monotone (Fin.le_def.mpr hjk)
      rw [← hst] at hgap; omega
    · have hst_le : sol.startTime r₀ ≤ sol.startTime (I.releaseDate j) :=
        (strictMono_greedySchedule_startTime I Q hne).monotone
          (Fin.le_def.mpr (by dsimp [k] at hkj ⊢; omega : (⟨k₀, hk₀⟩ : Fin I.numJobs).1 ≤ j.1))
      omega

/-- For every `I` and `K ≥ 1`, there exists an optimal greedy schedule whose replenishment set is a
subset of `I.jobs` containing `I.maxReleaseDate`. -/
theorem exists_isOptimal_greedySchedule (I : Input) {K : ℤ} (hK : 1 ≤ K) :
    ∃ (Q : Finset ℤ) (hne : Q.Nonempty),
      Q ⊆ I.jobs ∧ I.maxReleaseDate ∈ Q ∧ (greedySchedule I Q hne).IsOptimal I K := by
  obtain ⟨sol, hopt⟩ := I.exists_isOptimal hK
  obtain ⟨hfeas, hcost⟩ := (I.isOptimal_iff_cost_eq_optCost hK).mp hopt
  obtain ⟨Q, hne, hsub, hmax, hg_feas, hg_cost⟩ := exists_greedySchedule_cost_le I sol hfeas hK
  refine ⟨Q, hne, hsub, hmax, (I.isOptimal_iff_cost_eq_optCost hK).mpr ⟨hg_feas, ?_⟩⟩
  exact le_antisymm (le_trans hg_cost (le_of_eq hcost)) (I.optCost_le_cost hK hg_feas)

end OrderingAndNormalization

section DistinctVsGeneral

private lemma finSigmaFinEquiv_lt_of_fst_lt {M : ℕ} {n : Fin M → ℕ}
    {i₁ i₂ : Fin M} (k₁ : Fin (n i₁)) (k₂ : Fin (n i₂)) (hi : i₁ < i₂) :
    (finSigmaFinEquiv ⟨i₁, k₁⟩ : ℕ) < (finSigmaFinEquiv ⟨i₂, k₂⟩ : ℕ) := by
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]; dsimp only
  have hlt_le : i₁.1 + 1 ≤ i₂.1 := hi
  let f : Fin i₂.1 → ℕ := fun m ↦ n (Fin.castLE i₂.2.le m)
  have hle_sum : ∑ j : Fin (i₁.1 + 1), f (Fin.castLE hlt_le j) ≤ ∑ m : Fin i₂.1, f m := by
    rw [← Finset.sum_image (f := f) (g := Fin.castLE hlt_le)
      fun _ _ _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hsucc : ∑ j : Fin (i₁.1 + 1), f (Fin.castLE hlt_le j) =
      ∑ j : Fin i₁.1, n (Fin.castLE i₁.2.le j) + n i₁ := by rw [Fin.sum_univ_castSucc]; rfl
  calc ∑ j : Fin i₁.1, n (Fin.castLE i₁.2.le j) + k₁.1
      < ∑ j : Fin i₁.1, n (Fin.castLE i₁.2.le j) + n i₁ := Nat.add_lt_add_left k₁.2 _
    _ = ∑ j : Fin (i₁.1 + 1), f (Fin.castLE hlt_le j) := hsucc.symm
    _ ≤ ∑ m : Fin i₂.1, f m := hle_sum
    _ ≤ ∑ m : Fin i₂.1, n (Fin.castLE i₂.2.le m) + k₂.1 := Nat.le_add_right _ _

private lemma unitInstance_optCost_le_generalInstance_of_fiber {J J' : Type*}
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype J'] [Nonempty J']
    (G : GeneralInstance J) (U : UnitInstance J') (proj : J' → J)
    (hrel : ∀ j' : J', U.releaseDate j' = G.releaseDate (proj j'))
    (hcard : ∀ j : J, (Finset.univ.filter (fun j' ↦ proj j' = j)).card = (G.procTime j).toNat)
    {K : ℤ} (hK : 1 ≤ K) : U.optCost K ≤ G.optCost K := by
  classical
  let enum (j : J) : {j' : J' // proj j' = j} ≃ Fin (G.procTime j).toNat :=
    Fintype.equivFinOfCardEq (by
      rw [← hcard j]; exact Fintype.card_of_subtype _ fun x ↦ by simp)
  obtain ⟨gsol, hgfeas, hgcost⟩ := G.exists_feasible_cost_eq_optCost hK
  let idx (j' : J') : ℕ := (enum (proj j') ⟨j', rfl⟩).1
  have hidx_eq {j : J} (x : J') (hx : proj x = j) : idx x = (enum j ⟨x, hx⟩).1 := by cases hx; rfl
  let usol : GeneralSolution J' := ⟨fun j' ↦ gsol.startTime (proj j') + (idx j' : ℤ),
    gsol.replenishments, gsol.replenishments_nonempty⟩
  have hidx_lt (j' : J') : (idx j' : ℤ) < G.procTime (proj j') := by
    have := G.procTime_pos (proj j'); have := Int.ofNat_lt.mpr (enum (proj j') ⟨j', rfl⟩).2
    dsimp [idx]; omega
  have hufeas : usol.IsFeasible U.toGeneralInstance := by
    rw [GeneralSolution.isFeasible_iff]; refine ⟨fun j' ↦ ?_, fun j₁' j₂' hne' ↦ ?_⟩
    · obtain ⟨τ, hτ, h1, h2⟩ := (GeneralSolution.isFeasible_iff gsol G).mp hgfeas |>.1 (proj j')
      exact ⟨τ, hτ, by rw [UnitInstance.toGeneralInstance_releaseDate, hrel j']; exact h1,
        le_trans h2 (le_add_of_nonneg_right (Int.natCast_nonneg _))⟩
    · by_cases hproj : proj j₁' = proj j₂'
      · have hidx_ne : idx j₁' ≠ idx j₂' := fun heq ↦ hne' <| by
          rw [hidx_eq j₁' hproj, hidx_eq j₂' rfl] at heq
          exact congrArg Subtype.val ((enum (proj j₂')).injective (Fin.ext heq))
        simp only [usol, UnitInstance.toGeneralInstance_procTime, hproj]; omega
      · rcases (GeneralSolution.isFeasible_iff gsol G).mp hgfeas |>.2 _ _ hproj with h12 | h21
        · left; have := hidx_lt j₁'
          simp only [usol, UnitInstance.toGeneralInstance_procTime]; omega
        · right; have := hidx_lt j₂'
          simp only [usol, UnitInstance.toGeneralInstance_procTime]; omega
  have humax : usol.maxFlowTime U.toGeneralInstance ≤ gsol.maxFlowTime G :=
    (usol.maxFlowTime_le_iff _).mpr fun j' ↦ by
      have hfl : usol.flowTime U.toGeneralInstance j' ≤ gsol.flowTime G (proj j') := by
        rw [GeneralSolution.flowTime_eq, GeneralSolution.flowTime_eq]
        simp only [UnitInstance.toGeneralInstance_releaseDate,
          UnitInstance.toGeneralInstance_procTime]; have := hidx_lt j'; have := hrel j'
        dsimp [usol]; omega
      exact le_trans hfl (gsol.flowTime_le_maxFlowTime G (proj j'))
  rw [← hgcost]; refine le_trans (U.optCost_le_cost hK hufeas) ?_
  rw [GeneralSolution.cost_eq, GeneralSolution.cost_eq, GeneralSolution.numReplenishments_def,
    GeneralSolution.numReplenishments_def]; exact add_le_add_right humax _

private lemma generalInstance_optCost_le_unitInstance_of_fiber {J J' : Type*}
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype J'] [Nonempty J']
    (G : GeneralInstance J) (U : UnitInstance J') (proj : J' → J)
    (hrel : ∀ j' : J', U.releaseDate j' = G.releaseDate (proj j'))
    (hcard : ∀ j : J, (Finset.univ.filter (fun j' ↦ proj j' = j)).card = (G.procTime j).toNat)
    {K : ℤ} (hK : 1 ≤ K) : G.optCost K ≤ U.optCost K := by
  classical
  let enum (j : J) : {j' : J' // proj j' = j} ≃ Fin (G.procTime j).toNat :=
    Fintype.equivFinOfCardEq (by
      rw [← hcard j]; exact Fintype.card_of_subtype _ fun x ↦ by simp)
  obtain ⟨usol, hufeas, hucost⟩ := U.exists_feasible_cost_eq_optCost hK
  let M := Fintype.card J; let raw : J ≃ Fin M := Fintype.equivFin J
  let φ : J → ℤ := fun j ↦ G.releaseDate j * (M : ℤ) + ((raw j).1 : ℤ)
  have hφ_inj : Function.Injective φ := fun j₁ j₂ heq ↦ by
    have hlt₁ : ((raw j₁).1 : ℤ) < M := Int.ofNat_lt.mpr (raw j₁).2
    have hlt₂ : ((raw j₂).1 : ℤ) < M := Int.ofNat_lt.mpr (raw j₂).2
    have hrel_eq : G.releaseDate j₁ = G.releaseDate j₂ := by
      by_contra hne; rcases lt_or_gt_of_ne hne with h12 | h21
      · have : G.releaseDate j₁ * (M : ℤ) + M ≤ G.releaseDate j₂ * (M : ℤ) := by nlinarith
        dsimp [φ] at heq; omega
      · have : G.releaseDate j₂ * (M : ℤ) + M ≤ G.releaseDate j₁ * (M : ℤ) := by nlinarith
        dsimp [φ] at heq; omega
    dsimp [φ] at heq; rw [hrel_eq] at heq; exact raw.injective (Fin.ext (by omega))
  have hφ_mono {j₁ j₂ : J} (hle : φ j₁ ≤ φ j₂) : G.releaseDate j₁ ≤ G.releaseDate j₂ := by
    by_contra hgt; have hlt₂ : ((raw j₂).1 : ℤ) < M := Int.ofNat_lt.mpr (raw j₂).2
    have : G.releaseDate j₂ * (M : ℤ) + M ≤ G.releaseDate j₁ * (M : ℤ) := by nlinarith
    dsimp [φ] at hle; omega
  let S := Finset.univ.image φ
  have hS_card : S.card = M := by rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
  let sEmb := S.orderIsoOfFin hS_card
  have hs_mem (i : Fin M) : ∃ j : J, φ j = (sEmb i).1 := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (sEmb i).2; exact ⟨j, hj⟩
  let gJ (i : Fin M) : J := Classical.choose (hs_mem i)
  have hgJ_spec (i : Fin M) : φ (gJ i) = (sEmb i).1 := Classical.choose_spec (hs_mem i)
  let eJ : Fin M ≃ J := Equiv.ofBijective gJ ((Fintype.bijective_iff_injective_and_card gJ).mpr
    ⟨fun i₁ i₂ heq ↦ sEmb.injective (Subtype.ext (by rw [← hgJ_spec i₁, ← hgJ_spec i₂, heq])),
     Fintype.card_fin M⟩)
  have heJ_mono : Monotone (G.releaseDate ∘ eJ) := fun i₁ i₂ hi ↦
    hφ_mono (by rw [show eJ i₁ = gJ i₁ from rfl, show eJ i₂ = gJ i₂ from rfl,
      hgJ_spec i₁, hgJ_spec i₂]; exact sEmb.monotone hi)
  let n (i : Fin M) : ℕ := (G.procTime (eJ i)).toNat
  have hn_pos (i : Fin M) : 0 < n i := by have := G.procTime_pos (eJ i); dsimp [n]; omega
  have hsum_card : ∑ i : Fin M, n i = Fintype.card J' := by
    have hdisj : (Finset.univ : Finset (Fin M)).biUnion
        (fun i ↦ Finset.univ.filter (fun j' ↦ proj j' = eJ i)) = Finset.univ := by
      ext j'; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨eJ.symm (proj j'), (eJ.apply_symm_apply (proj j')).symm⟩⟩
    rw [← Finset.card_univ, ← hdisj, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun i _ ↦ (hcard (eJ i)).symm
    · intro i₁ _ i₂ _ hne; exact Finset.disjoint_left.mpr fun j' hj₁ hj₂ ↦ hne (eJ.injective
        ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2))
  let sigmaSub : (Σ i : Fin M, {j' : J' // proj j' = eJ i}) ≃ J' :=
    { toFun := fun x ↦ x.2.1
      invFun := fun j' ↦ ⟨eJ.symm (proj j'), ⟨j', (eJ.apply_symm_apply _).symm⟩⟩
      left_inv := fun ⟨i, ⟨j', hj'⟩⟩ ↦ by
        have hi : eJ.symm (proj j') = i := by rw [hj', eJ.symm_apply_apply]
        cases hi; rfl
      right_inv := fun _ ↦ rfl }
  let e : Fin (Fintype.card J') ≃ J' :=
    ((finCongr hsum_card.symm).trans finSigmaFinEquiv.symm).trans
      ((Equiv.sigmaCongrRight fun i ↦ (enum (eJ i)).symm).trans sigmaSub)
  have hproj_e (i : Fin M) (k : Fin (n i)) :
      proj (e (finCongr hsum_card (finSigmaFinEquiv ⟨i, k⟩))) = eJ i := by
    have he_eq : e (finCongr hsum_card (finSigmaFinEquiv ⟨i, k⟩)) =
        ((enum (eJ i)).symm k).1 := by simp [e, sigmaSub]
    exact he_eq ▸ ((enum (eJ i)).symm k).2
  have hmono_e : Monotone (U.releaseDate ∘ e) := fun a b hab ↦ by
    obtain ⟨⟨i₁, k₁⟩, ha⟩ := finSigmaFinEquiv.surjective (finCongr hsum_card.symm a)
    obtain ⟨⟨i₂, k₂⟩, hb⟩ := finSigmaFinEquiv.surjective (finCongr hsum_card.symm b)
    have ha' : a = finCongr hsum_card (finSigmaFinEquiv ⟨i₁, k₁⟩) := by rw [ha]; simp
    have hb' : b = finCongr hsum_card (finSigmaFinEquiv ⟨i₂, k₂⟩) := by rw [hb]; simp
    have hi_le : i₁ ≤ i₂ := by
      by_contra hnot
      exact not_lt_of_ge (Fin.le_iff_val_le_val.mp hab)
        (by simpa [ha', hb'] using finSigmaFinEquiv_lt_of_fst_lt k₂ k₁ (not_le.mp hnot))
    change U.releaseDate (e a) ≤ U.releaseDate (e b)
    rw [ha', hb', hrel, hrel, hproj_e i₁ k₁, hproj_e i₂ k₂]; exact heJ_mono hi_le
  obtain ⟨s, usol', hs_mono, hufeas', _, husol'_eq, hucost'⟩ :=
    exists_mono_feasible_cost_le_unit U e hmono_e usol hufeas K
  let aIdx (i : Fin M) : Fin (Fintype.card J') :=
    finCongr hsum_card (finSigmaFinEquiv ⟨i, ⟨0, hn_pos i⟩⟩)
  let bIdx (i : Fin M) : Fin (Fintype.card J') :=
    finCongr hsum_card (finSigmaFinEquiv ⟨i, ⟨n i - 1, Nat.sub_lt (hn_pos i) Nat.zero_lt_one⟩⟩)
  have ha_le_b (i : Fin M) : aIdx i ≤ bIdx i := by
    change (aIdx i : ℕ) ≤ (bIdx i : ℕ)
    simp only [aIdx, bIdx, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]; omega
  have hb_sub_a (i : Fin M) : (bIdx i : ℤ) - (aIdx i : ℤ) = G.procTime (eJ i) - 1 := by
    have := G.procTime_pos (eJ i); have hn1 : 1 ≤ n i := hn_pos i
    simp only [aIdx, bIdx, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
    have : (n i : ℤ) = G.procTime (eJ i) := Int.toNat_of_nonneg (by omega); omega
  have hb_lt_a {i₁ i₂ : Fin M} (hi : i₁ < i₂) : bIdx i₁ < aIdx i₂ := by
    change (bIdx i₁ : ℕ) < (aIdx i₂ : ℕ)
    simpa [bIdx, aIdx] using finSigmaFinEquiv_lt_of_fst_lt
      ⟨n i₁ - 1, Nat.sub_lt (hn_pos i₁) Nat.zero_lt_one⟩ ⟨0, hn_pos i₂⟩ hi
  let gsol : GeneralSolution J := ⟨fun j ↦ s (bIdx (eJ.symm j)) - (G.procTime j - 1),
    usol'.replenishments, usol'.replenishments_nonempty⟩
  have hgfeas : gsol.IsFeasible G := by
    rw [GeneralSolution.isFeasible_iff]; refine ⟨fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := eJ.surjective j
      obtain ⟨τ, hτ, h1, h2⟩ :=
        (GeneralSolution.isFeasible_iff usol' U.toGeneralInstance).mp hufeas' |>.1 (e (aIdx i))
      have hrel_a : U.releaseDate (e (aIdx i)) = G.releaseDate (eJ i) := by
        rw [hrel]; congr 1; exact hproj_e i ⟨0, hn_pos i⟩
      have := strictMono_sub_ge hs_mono (ha_le_b i); have := hb_sub_a i
      have hsa : s (aIdx i) ≤ gsol.startTime (eJ i) := by
        dsimp [gsol]; rw [eJ.symm_apply_apply]; omega
      rw [UnitInstance.toGeneralInstance_releaseDate] at h1
      exact ⟨τ, hτ, hrel_a ▸ h1, le_trans (le_trans h2 (le_of_eq (husol'_eq (aIdx i)))) hsa⟩
    · rcases lt_or_gt_of_ne (fun h ↦ hne (eJ.symm.injective h)) with h12 | h21
      · left; have := hs_mono (hb_lt_a h12)
        have := strictMono_sub_ge hs_mono (ha_le_b (eJ.symm j₂))
        have hsub := hb_sub_a (eJ.symm j₂); rw [eJ.apply_symm_apply] at hsub; dsimp [gsol]; omega
      · right; have := hs_mono (hb_lt_a h21)
        have := strictMono_sub_ge hs_mono (ha_le_b (eJ.symm j₁))
        have hsub := hb_sub_a (eJ.symm j₁); rw [eJ.apply_symm_apply] at hsub; dsimp [gsol]; omega
  have hgmax : gsol.maxFlowTime G ≤ usol'.maxFlowTime U.toGeneralInstance :=
    (gsol.maxFlowTime_le_iff _).mpr fun j ↦ by
      obtain ⟨i, rfl⟩ := eJ.surjective j
      have hrel_b : U.releaseDate (e (bIdx i)) = G.releaseDate (eJ i) := by
        rw [hrel]; congr 1; exact hproj_e i _
      have hfl : gsol.flowTime G (eJ i) = usol'.flowTime U.toGeneralInstance (e (bIdx i)) := by
        rw [GeneralSolution.flowTime_eq, GeneralSolution.flowTime_eq]
        simp only [UnitInstance.toGeneralInstance_releaseDate,
          UnitInstance.toGeneralInstance_procTime, gsol, eJ.symm_apply_apply,
          husol'_eq (bIdx i), hrel_b]; omega
      exact hfl ▸ usol'.flowTime_le_maxFlowTime U.toGeneralInstance (e (bIdx i))
  rw [← hucost]; refine le_trans (G.optCost_le_cost hK hgfeas) (le_trans ?_ hucost')
  rw [GeneralSolution.cost_eq, GeneralSolution.cost_eq, GeneralSolution.numReplenishments_def,
    GeneralSolution.numReplenishments_def]; exact add_le_add_right hgmax _

/-- Any unit-processing-time instance with arbitrary release dates has the same optimal cost
as an instance with distinct release dates and arbitrary positive integer processing times. -/
theorem exists_generalInstance_optCost_eq_unitInstance {J : Type u} [Fintype J] [Nonempty J]
    (U : UnitInstance J) :
    ∃ (J' : Type u) (_ : Fintype J') (_ : Nonempty J') (G : GeneralInstance J'),
      Function.Injective G.releaseDate ∧ ∀ ⦃K : ℤ⦄, 1 ≤ K → G.optCost K = U.optCost K := by
  classical
  let R : Finset (ULift.{u} ℤ) := Finset.univ.image (fun j ↦ ULift.up (U.releaseDate j))
  have hR_ne : Nonempty R := (Finset.univ_nonempty.image _).to_subtype
  let G : GeneralInstance R :=
    { releaseDate := fun t ↦ t.1.down
      procTime := fun t ↦
        ((Finset.univ.filter (fun j : J ↦ U.releaseDate j = t.1.down)).card : ℤ)
      procTime_pos := fun t ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp t.2
        have hpos : 0 < (Finset.univ.filter (fun j : J ↦ U.releaseDate j = t.1.down)).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, congrArg ULift.down hj⟩⟩
        omega }
  let proj : J → R := fun j ↦
    ⟨ULift.up (U.releaseDate j), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  have hinj : Function.Injective G.releaseDate := fun a b hab ↦
    Subtype.ext (ULift.down_injective hab)
  refine ⟨R, inferInstance, hR_ne, G, hinj, fun K hK ↦ le_antisymm ?_ ?_⟩
  all_goals
    have hcard (t : R) : (Finset.univ.filter (fun j ↦ proj j = t)).card = (G.procTime t).toNat := by
      have heq : Finset.univ.filter (fun j ↦ proj j = t) =
          Finset.univ.filter (fun j ↦ U.releaseDate j = t.1.down) := by
        ext j; simp [proj, Subtype.ext_iff, ULift.ext_iff]
      rw [heq]; simp [G]
  · exact generalInstance_optCost_le_unitInstance_of_fiber G U proj (fun _ ↦ rfl) hcard hK
  · exact unitInstance_optCost_le_generalInstance_of_fiber G U proj (fun _ ↦ rfl) hcard hK

/-- Any general-processing-time instance has the same optimal cost as a unit-processing-time
instance with non-distinct release dates obtained by splitting each job `j` into `p_j` unit jobs. -/
theorem exists_unitInstance_optCost_eq_generalInstance {J : Type u} [Fintype J] [Nonempty J]
    (G : GeneralInstance J) :
    ∃ (J' : Type u) (_ : Fintype J') (_ : Nonempty J') (U : UnitInstance J'),
      ∀ ⦃K : ℤ⦄, 1 ≤ K → U.optCost K = G.optCost K := by
  classical
  let J' := Σ j : J, Fin (G.procTime j).toNat
  let j0 : J := Classical.arbitrary J
  have hj0_pos : 0 < (G.procTime j0).toNat := by have := G.procTime_pos j0; omega
  have hJ'_ne : Nonempty J' := ⟨⟨j0, ⟨0, hj0_pos⟩⟩⟩
  let U : UnitInstance J' := ⟨fun x ↦ G.releaseDate x.1⟩
  refine ⟨J', inferInstance, hJ'_ne, U, fun K hK ↦ le_antisymm ?_ ?_⟩
  all_goals
    have hcard (j : J) :
        (Finset.univ.filter (fun x : J' ↦ x.1 = j)).card = (G.procTime j).toNat := by
      let f : Fin (G.procTime j).toNat → J' := fun k ↦ ⟨j, k⟩
      have himg : Finset.univ.image f = Finset.univ.filter (fun x : J' ↦ x.1 = j) := by
        ext ⟨j₁, k₁⟩; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
        exact ⟨fun ⟨k, hk⟩ ↦ by cases hk; rfl, fun h ↦ by subst h; exact ⟨k₁, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
        Finset.card_univ, Fintype.card_fin]
  · exact unitInstance_optCost_le_generalInstance_of_fiber G U Sigma.fst (fun _ ↦ rfl) hcard hK
  · exact generalInstance_optCost_le_unitInstance_of_fiber G U Sigma.fst (fun _ ↦ rfl) hcard hK

end DistinctVsGeneral

section RegularInputAnalysis

/-- Integer ceiling division `⌈n / q⌉` for nonnegative `n` and positive `q`, defined via
Mathlib's `Nat.ceilDiv` (`n ⌈/⌉ q`). -/
def ceilDivPos (n q : ℕ) : ℤ := ((n ⌈/⌉ q : ℕ) : ℤ)

theorem ceilDivPos_def (n q : ℕ) : ceilDivPos n q = ((n + q - 1) / q : ℕ) := by
  rw [ceilDivPos, Nat.ceilDiv_eq_add_pred_div]

@[simp] theorem ceilDivPos_eq_nat_ceilDiv (n q : ℕ) :
    ceilDivPos n q = ((n ⌈/⌉ q : ℕ) : ℤ) := rfl

theorem ceilDivPos_one_right (n : ℕ) : ceilDivPos n 1 = (n : ℤ) := by
  rw [ceilDivPos_eq_nat_ceilDiv, ceilDiv_one]

theorem ceilDivPos_pos {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) : 1 ≤ ceilDivPos n q := by
  rw [ceilDivPos_def]; exact Int.ofNat_le.mpr (Nat.div_pos (by omega) hq)

theorem ceilDivPos_le_iff {n q m : ℕ} (hq : 1 ≤ q) : ceilDivPos n q ≤ m ↔ n ≤ q * m := by
  rw [ceilDivPos_eq_nat_ceilDiv, Int.ofNat_le, ceilDiv_le_iff_le_mul hq]

theorem le_mul_ceilDivPos {n q : ℕ} (hq : 1 ≤ q) : (n : ℤ) ≤ (q : ℤ) * ceilDivPos n q := by
  rw [ceilDivPos_eq_nat_ceilDiv]
  exact_mod_cast (ceilDiv_le_iff_le_mul (by omega : 0 < q)).mp le_rfl

theorem ceilDivPos_of_le {n q : ℕ} (hn : 1 ≤ n) (hq : n ≤ q) : ceilDivPos n q = 1 :=
  le_antisymm ((ceilDivPos_le_iff (le_trans hn hq) (m := 1)).mpr (by omega))
    (ceilDivPos_pos hn (le_trans hn hq))

theorem ceilDivPos_eq_ceil_real {n q : ℕ} (hq : 1 ≤ q) : ceilDivPos n q = ⌈(n : ℝ) / (q : ℝ)⌉ := by
  symm; rw [Int.ceil_eq_iff]; have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨(lt_div_iff₀ hqR).mpr ?_, (div_le_iff₀ hqR).mpr ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ceilDivPos_eq_nat_ceilDiv, hqR]
    · have hpos : 1 ≤ n ⌈/⌉ q := by
        have := ceilDivPos_pos hn hq; rw [ceilDivPos_eq_nat_ceilDiv] at this; exact_mod_cast this
      have hnot : ¬ n ≤ q * (n ⌈/⌉ q - 1) := by rw [← ceilDiv_le_iff_le_mul hq]; omega
      have hltR : ((n ⌈/⌉ q - 1 : ℕ) : ℝ) * q < n := by
        exact_mod_cast (show (n ⌈/⌉ q - 1) * q < n by nlinarith [not_le.mp hnot])
      rw [Nat.cast_sub hpos, Nat.cast_one] at hltR
      simpa [ceilDivPos_eq_nat_ceilDiv] using hltR
  · have hle : (n : ℝ) ≤ (q : ℝ) * (ceilDivPos n q : ℝ) := by exact_mod_cast le_mul_ceilDivPos hq
    linarith

theorem ceil_nat_div_eq_ceilDivPos (n q : ℕ) (hq : 1 ≤ q) :
    ⌈(n : ℝ) / (q : ℝ)⌉ = ceilDivPos n q := (ceilDivPos_eq_ceil_real hq).symm

theorem div_le_ceilDivPos {n q : ℕ} (hq : 1 ≤ q) :
    (n : ℝ) / (q : ℝ) ≤ (ceilDivPos n q : ℝ) := by
  rw [ceilDivPos_eq_ceil_real hq]; exact Int.le_ceil _

theorem ceilDivPos_lt_div_add_one {n q : ℕ} (hq : 1 ≤ q) :
    (ceilDivPos n q : ℝ) < (n : ℝ) / (q : ℝ) + 1 := by
  rw [ceilDivPos_eq_ceil_real hq]; exact Int.ceil_lt_add_one _

/-- If a time `τ` serves at least `n'` jobs of `regularInput n p hn hp` (with `r ≤ τ ≤ S_r`),
then the maximum flow time is at least `(n' - 1) * p + 1`. -/
theorem flowTime_ge_of_replenishment_regularInput {n n' : ℕ} {p : ℤ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {sol : Solution} (hsol : sol.IsFeasible (regularInput n p hn hp)) {τ : ℤ}
    {S : Finset ℤ} (hS : S ⊆ (regularInput n p hn hp).jobs)
    (hcard : n' ≤ S.card) (hserv : ∀ r ∈ S, r ≤ τ ∧ τ ≤ sol.startTime r) :
    ((n' : ℤ) - 1) * p + 1 ≤ sol.maxFlowTime (regularInput n p hn hp) := by
  rcases Nat.eq_zero_or_pos n' with rfl | hn'_pos
  · have := Solution.one_le_maxFlowTime hsol; simp only [Nat.cast_zero, zero_sub, neg_one_mul]
    linarith
  · have hSne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hn'_pos hcard)
    obtain ⟨iMin, _, hiMin⟩ := (mem_regularInput_iff n p hn hp).mp (hS (S.min'_mem hSne))
    obtain ⟨iMax, _, hiMax⟩ := (mem_regularInput_iff n p hn hp).mp (hS (S.max'_mem hSne))
    have hS_sub : S ⊆ (Finset.Icc iMin iMax).image (fun k : ℕ ↦ (k : ℤ) * p) := by
      intro r hr; obtain ⟨k, _, hk⟩ := (mem_regularInput_iff n p hn hp).mp (hS hr)
      have h1 : S.min' hSne ≤ r := S.min'_le r hr
      have h2 : r ≤ S.max' hSne := S.le_max' r hr
      rw [← hiMin, ← hk] at h1; rw [← hk, ← hiMax] at h2
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr
        ⟨by exact_mod_cast (show (iMin : ℤ) ≤ k by nlinarith),
         by exact_mod_cast (show (k : ℤ) ≤ iMax by nlinarith)⟩, hk⟩
    have hcard_le : S.card ≤ iMax + 1 - iMin :=
      (Finset.card_le_card hS_sub).trans (Finset.card_image_le.trans (Nat.card_Icc iMin iMax).le)
    have hmul : ((n' : ℤ) - 1) * p ≤ S.max' hSne - S.min' hSne := calc
      ((n' : ℤ) - 1) * p ≤ ((iMax : ℤ) - (iMin : ℤ)) * p :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      _ = S.max' hSne - S.min' hSne := by rw [← hiMax, ← hiMin]; ring
    have hflow : S.max' hSne - S.min' hSne + 1 ≤ sol.flowTime (S.min' hSne) := by
      have := (hserv _ (S.min'_mem hSne)).2; have := (hserv _ (S.max'_mem hSne)).1
      rw [Solution.flowTime_eq]; omega
    exact le_trans (by linarith)
      (le_trans hflow (sol.flowTime_le_maxFlowTime (hS (S.min'_mem hSne))))

/-- For any feasible solution `sol` on `regularInput n p hn hp` with `q = sol.numReplenishments`,
there exists a job whose flow time is at least `(ceilDivPos n q - 1) * p + 1`. -/
theorem exists_flowTime_ge_ceil_div_regularInput {n : ℕ} {p : ℤ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {sol : Solution} (hsol : sol.IsFeasible (regularInput n p hn hp)) :
    ∃ r ∈ (regularInput n p hn hp).jobs,
      (ceilDivPos n sol.numReplenishments - 1) * p + 1 ≤ sol.flowTime r := by
  classical
  let R := regularInput n p hn hp; let q := sol.numReplenishments
  have hq : 1 ≤ q := sol.one_le_numReplenishments
  have hassign := (Solution.isFeasible_iff sol R).mp hsol |>.1
  let pick : ℤ → ℤ := fun r ↦ if hr : r ∈ R.jobs then Classical.choose (hassign r hr) else 0
  have hpick_spec (r : ℤ) (hr : r ∈ R.jobs) :
      pick r ∈ sol.replenishments ∧ r ≤ pick r ∧ pick r ≤ sol.startTime r := by
    dsimp [pick]; rw [dite_eq_left hr]; exact Classical.choose_spec (hassign r hr)
  let fiber : ℤ → Finset ℤ := fun τ ↦ R.jobs.filter (fun r ↦ pick r = τ)
  have hc_pos := ceilDivPos_pos hn hq
  have hm_eq : ((ceilDivPos n q).toNat : ℤ) = ceilDivPos n q := Int.toNat_of_nonneg (by omega)
  have hex_fiber : ∃ τ ∈ sol.replenishments, (ceilDivPos n q).toNat ≤ (fiber τ).card := by
    by_contra hno; push Not at hno; let m := (ceilDivPos n q).toNat
    have hm_pos : 1 ≤ m := by dsimp only [m]; omega
    have hsum_eq : ∑ τ ∈ sol.replenishments, (fiber τ).card = n := by
      have h1 := Finset.sum_card_fiberwise_eq_card_filter R.jobs sol.replenishments pick
      rw [Finset.filter_true_of_mem fun r hr ↦ (hpick_spec r hr).1] at h1
      rw [← numJobs_regularInput n p hn hp, Input.numJobs_def, h1]
    have hsum_le : ∑ τ ∈ sol.replenishments, (fiber τ).card ≤ q * (m - 1) := calc
      ∑ τ ∈ sol.replenishments, (fiber τ).card ≤ ∑ _τ ∈ sol.replenishments, (m - 1) :=
        Finset.sum_le_sum fun τ hτ ↦ by have := hno τ hτ; omega
      _ = q * (m - 1) := by rw [Finset.sum_const, smul_eq_mul]; rfl
    have := (ceilDivPos_le_iff hq).mpr (hsum_eq ▸ hsum_le); dsimp only [m] at this; omega
  obtain ⟨τ, _, hcard⟩ := hex_fiber
  have hmax := flowTime_ge_of_replenishment_regularInput hn hp hsol (Finset.filter_subset _ _)
    hcard (fun r hr ↦ by have hr' := Finset.mem_filter.mp hr; exact hr'.2 ▸ (hpick_spec r hr'.1).2)
  rw [hm_eq] at hmax
  obtain ⟨r, hr, hflow⟩ := sol.exists_mem_flowTime_eq_maxFlowTime R
  exact ⟨r, hr, hflow.symm ▸ hmax⟩

/-- Lower bound on the cost of any feasible solution on `regularInput n p hn hp`. -/
theorem cost_ge_ceil_div_regularInput {n : ℕ} {p : ℤ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {sol : Solution} (hsol : sol.IsFeasible (regularInput n p hn hp)) (K : ℤ) :
    K * (sol.numReplenishments : ℤ) + (ceilDivPos n sol.numReplenishments - 1) * p + 1 ≤
      sol.cost (regularInput n p hn hp) K := by
  obtain ⟨r, hr, hflow⟩ := exists_flowTime_ge_ceil_div_regularInput hn hp hsol
  have := le_trans hflow (sol.flowTime_le_maxFlowTime hr); rw [Solution.cost_eq]; linarith

private def balancedBlockEnd (n q i : ℕ) : ℕ := i * (n / min q n) + min i (n % min q n)

private lemma balancedBlockEnd_end {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    balancedBlockEnd n q (min q n) = n := by
  dsimp [balancedBlockEnd]
  rw [min_eq_right (le_of_lt (Nat.mod_lt n (lt_min hq hn))), Nat.div_add_mod]

private lemma balancedBlockEnd_step (n q i : ℕ) :
    balancedBlockEnd n q (i + 1) - balancedBlockEnd n q i =
      n / min q n + if i < n % min q n then 1 else 0 := by
  dsimp [balancedBlockEnd]; split_ifs with h
  · rw [min_eq_left (Nat.succ_le_of_lt h), min_eq_left (le_of_lt h)]
    have : (i + 1) * (n / min q n) + (i + 1) =
        (i * (n / min q n) + i) + (n / min q n + 1) := by ring
    rw [this, Nat.add_sub_cancel_left]
  · rw [min_eq_right (not_lt.mp h), min_eq_right (le_trans (not_lt.mp h) (Nat.le_succ i))]
    have : (i + 1) * (n / min q n) + n % min q n =
        (i * (n / min q n) + n % min q n) + n / min q n := by ring
    rw [this, Nat.add_sub_cancel_left, add_zero]

private lemma balancedBlockEnd_strictMono {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    StrictMono (balancedBlockEnd n q) :=
  strictMono_nat_of_lt_succ fun i ↦ by
    have := Nat.div_pos (min_le_right q n) (le_min hq hn)
    have := balancedBlockEnd_step n q i; omega

private lemma balancedBlockEnd_step_le_ceil {n q i : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    balancedBlockEnd n q (i + 1) - balancedBlockEnd n q i ≤ (ceilDivPos n q).toNat := by
  rw [balancedBlockEnd_step, show (ceilDivPos n q).toNat = (n + q - 1) / q from
    by rw [ceilDivPos_def, Int.toNat_natCast]]
  rcases le_or_gt q n with hqn | hnq
  · rw [min_eq_left hqn]; split_ifs with hrem
    · have hlt : n / q * q < n := by have := Nat.div_add_mod' n q; omega
      exact (Nat.le_div_iff_mul_le hq).mpr (by rw [add_mul, one_mul]; omega)
    · exact Nat.div_le_div_right (by omega)
  · rw [min_eq_right (le_of_lt hnq), Nat.div_self hn, Nat.mod_self,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt_zero i), add_zero]
    have := ceilDivPos_of_le hn (le_of_lt hnq); rw [ceilDivPos_def] at this; omega

private def balancedReplSet (n q : ℕ) (p : ℤ) : Finset ℤ :=
  (Finset.range (min q n)).image (fun i ↦ ((balancedBlockEnd n q (i + 1) - 1 : ℕ) : ℤ) * p) ∪
    (Finset.Ico 1 (q - min q n + 1)).image (fun d : ℕ ↦ ((n - 1 : ℕ) : ℤ) * p + (d : ℤ))

private lemma balancedReplSet_card {n q : ℕ} {p : ℤ} (hn : 1 ≤ n) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (balancedReplSet n q p).card = q := by
  dsimp [balancedReplSet]; have hstrict := balancedBlockEnd_strictMono hn hq
  have hz : balancedBlockEnd n q 0 = 0 := by simp [balancedBlockEnd]
  have h0_inj : Function.Injective (fun i : ℕ ↦ ((balancedBlockEnd n q (i + 1) - 1 : ℕ) : ℤ) * p) :=
    fun i₁ i₂ heq ↦ by
      have h1 : balancedBlockEnd n q (i₁ + 1) - 1 = balancedBlockEnd n q (i₂ + 1) - 1 := by
        have := mul_right_cancel₀ (by omega : p ≠ 0) heq; omega
      have hp1 : 0 < balancedBlockEnd n q (i₁ + 1) := hz ▸ hstrict (Nat.zero_lt_succ i₁)
      have hp2 : 0 < balancedBlockEnd n q (i₂ + 1) := hz ▸ hstrict (Nat.zero_lt_succ i₂)
      exact Nat.add_right_cancel (m := 1) (hstrict.injective (by omega))
  have h1_inj : Function.Injective (fun d : ℕ ↦ ((n - 1 : ℕ) : ℤ) * p + (d : ℤ)) :=
    fun _ _ h ↦ Nat.cast_injective (add_left_cancel h)
  have hdisj : Disjoint
      ((Finset.range (min q n)).image (fun i ↦ ((balancedBlockEnd n q (i + 1) - 1 : ℕ) : ℤ) * p))
      ((Finset.Ico 1 (q - min q n + 1)).image (fun d : ℕ ↦ ((n - 1 : ℕ) : ℤ) * p + (d : ℤ))) := by
    refine Finset.disjoint_left.mpr fun x hx₀ hx₁ ↦ ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx₀; obtain ⟨d, hd, hxeq⟩ := Finset.mem_image.mp hx₁
    have hb_le : balancedBlockEnd n q (i + 1) ≤ n := calc
      balancedBlockEnd n q (i + 1) ≤ balancedBlockEnd n q (min q n) :=
        hstrict.monotone (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
      _ = n := balancedBlockEnd_end hn hq
    have hleft : ((balancedBlockEnd n q (i + 1) - 1 : ℕ) : ℤ) * p ≤ ((n - 1 : ℕ) : ℤ) * p :=
      Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right hb_le 1)) (by omega)
    have hd1 := (Finset.mem_Ico.mp hd).1; omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ h0_inj,
    Finset.card_image_of_injective _ h1_inj, Finset.card_range, Nat.card_Ico]
  have := min_le_left q n; omega

private lemma nextReplenishment_balancedReplSet_le {n q k : ℕ} {p : ℤ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : k < n) :
    nextReplenishment (balancedReplSet n q p) ((k : ℤ) * p) ≤
      (k : ℤ) * p + (ceilDivPos n q - 1) * p := by
  classical
  have hm_pos : 1 ≤ min q n := le_min hq hn
  let P : ℕ → Prop := fun i ↦ k < balancedBlockEnd n q (i + 1)
  have hex : ∃ i, P i := ⟨min q n - 1, by
    dsimp [P]; rw [Nat.sub_add_cancel hm_pos, balancedBlockEnd_end hn hq]; exact hk⟩
  let i := Nat.find hex; have hi_lt : k < balancedBlockEnd n q (i + 1) := Nat.find_spec hex
  have hi_m : i < min q n := by
    by_contra hnot; exact Nat.find_min hex (by omega : min q n - 1 < i)
      (by dsimp [P]; rw [Nat.sub_add_cancel hm_pos, balancedBlockEnd_end hn hq]; exact hk)
  have hbi_le : balancedBlockEnd n q i ≤ k := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0]; simp [balancedBlockEnd]
    · have := Nat.find_min hex (by omega : i - 1 < i)
      dsimp [P] at this; rw [Nat.sub_add_cancel hpos] at this; exact not_lt.mp this
  let τ := ((balancedBlockEnd n q (i + 1) - 1 : ℕ) : ℤ) * p
  have hτ_mem : τ ∈ balancedReplSet n q p :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi_m, rfl⟩)
  have hk_le_τ : (k : ℤ) * p ≤ τ := Int.mul_le_mul_of_nonneg_right
    (Int.ofNat_le.mpr (Nat.le_pred_of_lt hi_lt)) (by omega)
  have hb_step := balancedBlockEnd_step_le_ceil (n := n) (q := q) (i := i) hn hq
  have hc_pos : 1 ≤ (ceilDivPos n q).toNat := by have := ceilDivPos_pos hn hq; omega
  have hc_eq : ((ceilDivPos n q).toNat : ℤ) = ceilDivPos n q :=
    Int.toNat_of_nonneg (by have := ceilDivPos_pos hn hq; omega)
  have h1 : ((balancedBlockEnd n q (i + 1) - 1 : ℕ) : ℤ) ≤ (k : ℤ) + (ceilDivPos n q - 1) := by
    have := Int.ofNat_le.mpr (show balancedBlockEnd n q (i + 1) - 1 ≤
      k + ((ceilDivPos n q).toNat - 1) by omega); omega
  have hτ_le : τ ≤ (k : ℤ) * p + (ceilDivPos n q - 1) * p := calc
    τ ≤ ((k : ℤ) + (ceilDivPos n q - 1)) * p := Int.mul_le_mul_of_nonneg_right h1 (by omega)
    _ = (k : ℤ) * p + (ceilDivPos n q - 1) * p := by ring
  exact le_trans (nextReplenishment_le hτ_mem hk_le_τ) hτ_le

/-- Exact minimum cost of a feasible solution on `regularInput n p hn hp` with `q ≥ 1`
replenishments, with an explicit attaining feasible schedule. -/
theorem minCostWithRepl_regularInput_eq {n q : ℕ} {p : ℤ} (hn : 1 ≤ n) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (K : ℤ) :
    (∃ sol : Solution, sol.IsFeasible (regularInput n p hn hp) ∧
      sol.numReplenishments = q ∧
      sol.cost (regularInput n p hn hp) K = K * (q : ℤ) + (ceilDivPos n q - 1) * p + 1) ∧
    (∀ sol : Solution, sol.IsFeasible (regularInput n p hn hp) → sol.numReplenishments = q →
      K * (q : ℤ) + (ceilDivPos n q - 1) * p + 1 ≤ sol.cost (regularInput n p hn hp) K) := by
  refine ⟨?_, fun sol hsol hnum ↦ hnum ▸ cost_ge_ceil_div_regularInput hn hp hsol K⟩
  let R := regularInput n p hn hp; let Q := balancedReplSet n q p
  have hQ_card : Q.card = q := balancedReplSet_card hn hp hq
  have hQ_ne : Q.Nonempty := Finset.card_pos.mp (by omega)
  have hm_pos : 1 ≤ min q n := le_min hq hn
  have hmax_mem : R.maxReleaseDate ∈ Q := by
    rw [maxReleaseDate_regularInput]; refine Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨min q n - 1, Finset.mem_range.mpr (Nat.sub_lt hm_pos Nat.zero_lt_one), ?_⟩)
    rw [Nat.sub_add_cancel hm_pos, balancedBlockEnd_end hn hq, Int.ofNat_sub hn, Nat.cast_one]
  let sol := greedySchedule R Q hQ_ne
  have hfeas :=
    greedySchedule_isFeasible_of_maxReleaseDate_le R Q hQ_ne ⟨R.maxReleaseDate, hmax_mem, le_rfl⟩
  have hstart_le : ∀ k : ℕ, ∀ (hk : k < R.numJobs),
      sol.startTime (R.releaseDate ⟨k, hk⟩) ≤ (k : ℤ) * p + (ceilDivPos n q - 1) * p := by
    intro k; induction k with
    | zero =>
      intro hk; rw [show (⟨0, hk⟩ : Fin R.numJobs) = ⟨0, R.numJobs_pos⟩ from rfl]
      dsimp [sol]; rw [greedySchedule_startTime_zero, releaseDate_regularInput]
      simpa using nextReplenishment_balancedReplSet_le hn hp hq hn
    | succ k ih =>
      intro hk; have hk_n : k + 1 < n := by rwa [numJobs_regularInput] at hk
      have hk' : k < R.numJobs := Nat.lt_of_succ_lt hk
      dsimp only [sol, R]; rw [greedySchedule_startTime_succ]; simp only [releaseDate_regularInput]
      have hih := ih hk'; dsimp only [sol, R] at hih; rw [releaseDate_regularInput] at hih
      have hleft : (greedySchedule (regularInput n p hn hp) Q hQ_ne).startTime ((k : ℤ) * p) + 1 ≤
          ((k + 1 : ℕ) : ℤ) * p + (ceilDivPos n q - 1) * p := by
        rw [Nat.cast_add, Nat.cast_one, add_one_mul]; linarith
      exact max_le hleft (nextReplenishment_balancedReplSet_le hn hp hq hk_n)
  have hmax_le : sol.maxFlowTime R ≤ (ceilDivPos n q - 1) * p + 1 := by
    rw [Solution.maxFlowTime_le_iff]; intro r hr; obtain ⟨i, rfl⟩ := R.exists_releaseDate_eq hr
    have hst := hstart_le i.1 i.2; rw [releaseDate_regularInput] at hst
    rw [Solution.flowTime_eq, releaseDate_regularInput]; linarith
  have hnum : sol.numReplenishments = q := by
    rw [Solution.numReplenishments_def, greedySchedule_replenishments, hQ_card]
  exact ⟨sol, hfeas, hnum, le_antisymm (by rw [Solution.cost_eq, hnum]; linarith)
    (hnum ▸ cost_ge_ceil_div_regularInput hn hp hfeas K)⟩

/-- For `regularInput n p hn hp` and `1 ≤ K`, the offline optimum is the infimum over `q ≥ 1` of
`K * q + (ceilDivPos n q - 1) * p + 1`. -/
theorem optCost_regularInput_eq_sInf {n : ℕ} {p K : ℤ} (hn : 1 ≤ n) (hp : 1 ≤ p) (hK : 1 ≤ K) :
    (regularInput n p hn hp).optCost K =
      sInf { c : ℤ | ∃ q : ℕ, 1 ≤ q ∧ c = K * (q : ℤ) + (ceilDivPos n q - 1) * p + 1 } := by
  let R := regularInput n p hn hp
  let S : Set ℤ := { c : ℤ | ∃ q : ℕ, 1 ≤ q ∧ c = K * (q : ℤ) + (ceilDivPos n q - 1) * p + 1 }
  have hSbdd : BddBelow S := ⟨K + 1, by
    rintro _ ⟨q, hq, rfl⟩; have hqZ : (1 : ℤ) ≤ q := Int.ofNat_le.mpr hq
    have := ceilDivPos_pos hn hq; nlinarith⟩
  apply le_antisymm
  · refine le_csInf ⟨K * 1 + (ceilDivPos n 1 - 1) * p + 1, 1, le_rfl, rfl⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨⟨sol, hfeas, _, hcost⟩, _⟩ := minCostWithRepl_regularInput_eq hn hp hq K
    exact hcost ▸ R.optCost_le_cost hK hfeas
  · rw [R.le_optCost_iff hK]; intro sol hsol
    exact le_trans (csInf_le hSbdd ⟨sol.numReplenishments, sol.one_le_numReplenishments, rfl⟩)
      (cost_ge_ceil_div_regularInput hn hp hsol K)

/-- There exists `q ≥ 1` (the replenishment count of an optimal solution) achieving
`OPT(R_n) = K * q + (ceilDivPos n q - 1) * p + 1` and minimizing that expression over `q' ≥ 1`. -/
theorem exists_numReplenishments_optCost_regularInput {n : ℕ} {p K : ℤ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hK : 1 ≤ K) :
    ∃ q : ℕ, 1 ≤ q ∧
      (regularInput n p hn hp).optCost K = K * (q : ℤ) + (ceilDivPos n q - 1) * p + 1 ∧
      ∀ q' : ℕ, 1 ≤ q' →
        (regularInput n p hn hp).optCost K ≤ K * (q' : ℤ) + (ceilDivPos n q' - 1) * p + 1 := by
  let R := regularInput n p hn hp
  obtain ⟨sol, hopt⟩ := R.exists_isOptimal hK
  obtain ⟨hfeas, hcost⟩ := (R.isOptimal_iff_cost_eq_optCost hK).mp hopt
  let q := sol.numReplenishments; have hq := sol.one_le_numReplenishments
  obtain ⟨⟨sol', hfeas', _, hcost'⟩, _⟩ := minCostWithRepl_regularInput_eq hn hp hq K
  refine ⟨q, hq, le_antisymm (hcost' ▸ R.optCost_le_cost hK hfeas')
    (hcost ▸ cost_ge_ceil_div_regularInput hn hp hfeas K), fun q' hq' ↦ ?_⟩
  obtain ⟨⟨sol'', hfeas'', _, hcost''⟩, _⟩ := minCostWithRepl_regularInput_eq hn hp hq' K
  exact hcost'' ▸ R.optCost_le_cost hK hfeas''

/-- Any `q ≥ 1` attaining the minimum value `OPT(R_n) = K * q + (⌈n / q⌉ - 1) * p + 1` in
Lemma 1 is the number of replenishments of an optimal feasible
solution on `R_n`. -/
theorem exists_isOptimal_numReplenishments_eq_of_optCost_eq {n q : ℕ} {p K : ℤ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hK : 1 ≤ K) (hq : 1 ≤ q)
    (hmin : (regularInput n p hn hp).optCost K = K * (q : ℤ) + (ceilDivPos n q - 1) * p + 1) :
    ∃ sol : Solution, sol.IsOptimal (regularInput n p hn hp) K ∧ sol.numReplenishments = q := by
  obtain ⟨⟨sol, hfeas, hnum, hcost⟩, _⟩ := minCostWithRepl_regularInput_eq hn hp hq K
  exact ⟨sol, ((regularInput n p hn hp).isOptimal_iff_cost_eq_optCost hK).mpr
    ⟨hfeas, hcost.trans hmin.symm⟩, hnum⟩

private lemma real_two_sqrt_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a * b) ≤ a + b := by
  have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  rw [Real.sqrt_mul ha]; nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- Continuous relaxation `f(q) = K * q + (n / q - 1) * p + 1` of the `p`-regular cost
objective on `q > 0`. -/
noncomputable def regularRelaxCost (n : ℕ) (p K : ℤ) (q : ℝ) : ℝ :=
  (K : ℝ) * q + ((n : ℝ) / q - 1) * (p : ℝ) + 1

theorem regularRelaxCost_def (n : ℕ) (p K : ℤ) (q : ℝ) :
    regularRelaxCost n p K q = (K : ℝ) * q + ((n : ℝ) / q - 1) * (p : ℝ) + 1 := rfl

/-- Continuous lower bound `2 * sqrt (n * p * K) - p + 1 ≤ f(q)` for all `q > 0`. -/
theorem two_sqrt_sub_le_regularRelaxCost {n : ℕ} {p K : ℤ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hK : 1 ≤ K) {q : ℝ} (hq : 0 < q) :
    2 * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) - (p : ℝ) + 1 ≤ regularRelaxCost n p K q := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have ham : 2 * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) ≤
      (K : ℝ) * q + (n : ℝ) * (p : ℝ) / q := by
    have hprod : ((K : ℝ) * q) * ((n : ℝ) * (p : ℝ) / q) = (n : ℝ) * (p : ℝ) * (K : ℝ) := by
      field_simp
    rw [← hprod]; exact real_two_sqrt_le_add (by positivity) (by positivity)
  rw [regularRelaxCost_def]
  have hdiv : ((n : ℝ) / q - 1) * (p : ℝ) = (n : ℝ) * (p : ℝ) / q - (p : ℝ) := by ring
  linarith

/-- At `q = sqrt (n * p / K)`, `regularRelaxCost` attains `2 * sqrt (n * p * K) - p + 1`. -/
theorem regularRelaxCost_sqrt_eq {n : ℕ} {p K : ℤ} (hn : 1 ≤ n) (hp : 1 ≤ p) (hK : 1 ≤ K) :
    regularRelaxCost n p K (Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ))) =
      2 * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) - (p : ℝ) + 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  let x : ℝ := Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ))
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have hKx : (K : ℝ) * x = Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) := calc
    (K : ℝ) * x = Real.sqrt ((K : ℝ) ^ 2) * Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ)) := by
      rw [Real.sqrt_sq hKR.le]
    _ = Real.sqrt ((K : ℝ) ^ 2 * ((n : ℝ) * (p : ℝ) / (K : ℝ))) := by
      rw [← Real.sqrt_mul (sq_nonneg _)]
    _ = Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) := by congr 1; field_simp
  have hdivx : (n : ℝ) * (p : ℝ) / x = Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) := by
    rw [div_eq_iff hx_pos.ne', ← hKx]
    calc (n : ℝ) * (p : ℝ) = (K : ℝ) * ((n : ℝ) * (p : ℝ) / (K : ℝ)) := by field_simp
      _ = (K : ℝ) * x ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      _ = (K : ℝ) * x * x := by ring
  rw [regularRelaxCost_def]
  have hdiv : ((n : ℝ) / x - 1) * (p : ℝ) = (n : ℝ) * (p : ℝ) / x - (p : ℝ) := by ring
  change (K : ℝ) * x + ((n : ℝ) / x - 1) * (p : ℝ) + 1 = _; linarith

/-- The minimum of `regularRelaxCost n p K` on `(0, ∞)` equals `2 * sqrt (n * p * K) - p + 1`. -/
theorem sInf_regularRelaxCost_eq {n : ℕ} {p K : ℤ} (hn : 1 ≤ n) (hp : 1 ≤ p) (hK : 1 ≤ K) :
    sInf (regularRelaxCost n p K '' Set.Ioi (0 : ℝ)) =
      2 * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) - (p : ℝ) + 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  let x : ℝ := Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ))
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have hbdd : BddBelow (regularRelaxCost n p K '' Set.Ioi (0 : ℝ)) :=
    ⟨2 * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) - (p : ℝ) + 1, by
      rintro _ ⟨q, hq, rfl⟩; exact two_sqrt_sub_le_regularRelaxCost hn hp hK hq⟩
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨x, hx_pos, rfl⟩⟩ ?_)
  · exact (csInf_le hbdd ⟨x, hx_pos, rfl⟩).trans_eq (regularRelaxCost_sqrt_eq hn hp hK)
  · rintro _ ⟨q, hq, rfl⟩; exact two_sqrt_sub_le_regularRelaxCost hn hp hK hq

/-- Continuous relaxation lower bound: `inf_{q > 0} f(q) ≤ OPT(R_n)`. -/
theorem sInf_regularRelaxCost_le_optCost_regularInput {n : ℕ} {p K : ℤ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hK : 1 ≤ K) :
    sInf (regularRelaxCost n p K '' Set.Ioi (0 : ℝ)) ≤
      ((regularInput n p hn hp).optCost K : ℝ) := by
  obtain ⟨q, hq, heq, _⟩ := exists_numReplenishments_optCost_regularInput hn hp hK
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hceil : (n : ℝ) / (q : ℝ) ≤ (ceilDivPos n q : ℝ) := div_le_ceilDivPos hq
  have hopt_cast : ((regularInput n p hn hp).optCost K : ℝ) =
      (K : ℝ) * (q : ℝ) + ((ceilDivPos n q : ℝ) - 1) * (p : ℝ) + 1 := by exact_mod_cast heq
  have hrelax_le : regularRelaxCost n p K (q : ℝ) ≤ ((regularInput n p hn hp).optCost K : ℝ) := by
    rw [regularRelaxCost_def, hopt_cast]; nlinarith
  have hbdd : BddBelow (regularRelaxCost n p K '' Set.Ioi (0 : ℝ)) :=
    ⟨2 * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) - (p : ℝ) + 1, by
      rintro _ ⟨q', hq', rfl⟩; exact two_sqrt_sub_le_regularRelaxCost hn hp hK hq'⟩
  exact (csInf_le hbdd ⟨(q : ℝ), hqR, rfl⟩).trans hrelax_le

/-- Square-root lower bound for the `p`-regular input: `2 * sqrt (n * p * K) - p + 1 ≤ OPT(R_n)`. -/
theorem two_sqrt_sub_le_optCost_regularInput {n : ℕ} {p K : ℤ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hK : 1 ≤ K) :
    2 * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) - (p : ℝ) + 1 ≤
      ((regularInput n p hn hp).optCost K : ℝ) := by
  rw [← sInf_regularRelaxCost_eq hn hp hK]
  exact sInf_regularRelaxCost_le_optCost_regularInput hn hp hK

/-- Square-root upper bound for the `p`-regular input: `OPT(R_n) ≤ 2 * sqrt (n * p * K) + K + 1`. -/
theorem optCost_regularInput_le_two_sqrt_add {n : ℕ} {p K : ℤ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hK : 1 ≤ K) :
    ((regularInput n p hn hp).optCost K : ℝ) ≤
      2 * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) + (K : ℝ) + 1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let x : ℝ := Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ))
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
  let q : ℕ := Nat.ceil x; have hq : 1 ≤ q := Nat.ceil_pos.mpr hx_pos
  have hx_le_q : x ≤ (q : ℝ) := Nat.le_ceil x
  have hq_lt : (q : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
  obtain ⟨_, _, _, hmin⟩ := exists_numReplenishments_optCost_regularInput hn hp hK
  have hopt_le : ((regularInput n p hn hp).optCost K : ℝ) ≤
      (K : ℝ) * (q : ℝ) + ((ceilDivPos n q : ℝ) - 1) * (p : ℝ) + 1 := by exact_mod_cast hmin q hq
  have h1 : ((ceilDivPos n q : ℝ) - 1) * (p : ℝ) < (n : ℝ) * (p : ℝ) / (q : ℝ) := by
    calc ((ceilDivPos n q : ℝ) - 1) * (p : ℝ) < ((n : ℝ) / (q : ℝ)) * (p : ℝ) :=
          mul_lt_mul_of_pos_right (by linarith [@ceilDivPos_lt_div_add_one n q hq]) hpR
      _ = (n : ℝ) * (p : ℝ) / (q : ℝ) := by ring
  have h2 :=
    div_le_div_of_nonneg_left (show (0 : ℝ) ≤ (n : ℝ) * (p : ℝ) by positivity) hx_pos hx_le_q
  have h3 : (K : ℝ) * (q : ℝ) < (K : ℝ) * x + (K : ℝ) := by nlinarith
  have hKx : (K : ℝ) * x = Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) := calc
    (K : ℝ) * x = Real.sqrt ((K : ℝ) ^ 2) * Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ)) := by
      rw [Real.sqrt_sq hKR.le]
    _ = Real.sqrt ((K : ℝ) ^ 2 * ((n : ℝ) * (p : ℝ) / (K : ℝ))) := by
      rw [← Real.sqrt_mul (sq_nonneg _)]
    _ = Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) := by congr 1; field_simp
  have hdivx : (n : ℝ) * (p : ℝ) / x = Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) := by
    rw [div_eq_iff hx_pos.ne', ← hKx]
    calc (n : ℝ) * (p : ℝ) = (K : ℝ) * ((n : ℝ) * (p : ℝ) / (K : ℝ)) := by field_simp
      _ = (K : ℝ) * x ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      _ = (K : ℝ) * x * x := by ring
  linarith

end RegularInputAnalysis

section BoundedAndAssociatedInputs

/-- Dense-input upper bound on the offline optimum: `OPT(I) ≤ OPT(D_I)` for `1 ≤ K`. -/
theorem optCost_le_optCost_denseInput (I : Input) {K : ℤ} (hK : 1 ≤ K) :
    I.optCost K ≤ I.denseInput.optCost K :=
  optCost_mono_subset I.subset_denseInput hK

/-- Counterexample showing that `OPT(R_I) ≤ OPT(I)` fails in general for `p`-bounded inputs
(even when `I.IsNonneg`): on `I = {0, 1, 3, 4}` (`p = 2`, `K = 2`), `OPT(I) ≤ 6 < 7 ≤ OPT(R_I)`. -/
theorem not_associatedRegularInput_optCost_le :
    ∃ (I : Input) (p K : ℤ) (hp : 1 ≤ p), 1 ≤ K ∧ I.IsBounded p ∧ I.IsNonneg ∧
      I.optCost K < (I.associatedRegularInput p hp).optCost K := by
  let I : Input := ⟨{0, 1, 3, 4}, by decide⟩
  have hI_mem (r : ℤ) : r ∈ I.jobs ↔ r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 := by simp [I]
  obtain ⟨_, hrel⟩ := I.releaseDate_eq_of_strictMono
    (by decide : StrictMono (![0, 1, 3, 4] : Fin 4 → ℤ))
    (by decide : Finset.univ.image (fun i : Fin 4 ↦ (![0, 1, 3, 4] : Fin 4 → ℤ) i) = I.jobs)
  have hbd : I.IsBounded 2 := by
    rw [Input.isBounded_iff]; intro k hk; rw [hrel ⟨k, Nat.lt_of_succ_lt hk⟩, hrel ⟨k + 1, hk⟩]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num
  have hnonneg : I.IsNonneg := (I.isNonneg_iff).mpr fun r hr ↦ by
    rcases (hI_mem r).mp hr with rfl | rfl | rfl | rfl <;> omega
  let sol : Solution := ⟨fun r ↦ if r = 0 then 1 else if r = 1 then 2 else if r = 3 then 4 else 5,
    {1, 4}, Finset.insert_nonempty 1 {4}⟩
  have hfeas : sol.IsFeasible I := by
    rw [Solution.isFeasible_iff]; refine ⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ hne ↦ ?_⟩
    · rcases (hI_mem r).mp hr with rfl | rfl | rfl | rfl
      · exact ⟨1, Finset.mem_insert_self 1 {4}, by omega, by simp [sol]⟩
      · exact ⟨1, Finset.mem_insert_self 1 {4}, by omega, by simp [sol]⟩
      · exact ⟨4, Finset.mem_insert_of_mem (Finset.mem_singleton_self 4), by omega, by simp [sol]⟩
      · exact ⟨4, Finset.mem_insert_of_mem (Finset.mem_singleton_self 4), by omega, by simp [sol]⟩
    · rcases (hI_mem r₁).mp hr₁ with rfl | rfl | rfl | rfl <;>
        rcases (hI_mem r₂).mp hr₂ with rfl | rfl | rfl | rfl <;> simp [sol] at hne ⊢
  have hmax : sol.maxFlowTime I ≤ 2 := (sol.maxFlowTime_le_iff I).mpr fun r hr ↦ by
    rcases (hI_mem r).mp hr with rfl | rfl | rfl | rfl <;> simp [sol, Solution.flowTime_eq]
  have hq : sol.numReplenishments = 2 := by
    rw [Solution.numReplenishments_def]; exact Finset.card_pair (by omega)
  have hopt_le : I.optCost 2 ≤ 6 :=
    le_trans (I.optCost_le_cost (by omega) hfeas) (by rw [Solution.cost_eq, hq]; omega)
  have hRI_eq : I.associatedRegularInput 2 (by omega) = regularInput 3 2 (by omega) (by omega) := by
    ext r
    have hmin : I.minReleaseDate = 0 := le_antisymm
      (I.minReleaseDate_le ((hI_mem 0).mpr (Or.inl rfl))) (I.le_minReleaseDate_iff.mpr fun x hx ↦ by
        rcases (hI_mem x).mp hx with rfl | rfl | rfl | rfl <;> omega)
    have hmaxR : I.maxReleaseDate = 4 := le_antisymm (I.maxReleaseDate_le_iff.mpr fun x hx ↦ by
        rcases (hI_mem x).mp hx with rfl | rfl | rfl | rfl <;> omega)
      (I.le_maxReleaseDate ((hI_mem 4).mpr (Or.inr (Or.inr (Or.inr rfl)))))
    rw [I.mem_associatedRegularInput_iff, mem_regularInput_iff, hmin, hmaxR]
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, by omega, by omega⟩, fun ⟨k, hk, h⟩ ↦ ⟨k, by omega, by omega⟩⟩
  have hRI_ge : 7 ≤ (I.associatedRegularInput 2 (by omega)).optCost 2 := by
    rw [hRI_eq, (regularInput 3 2 (by omega) (by omega)).le_optCost_iff (by omega)]
    intro sol' hsol'
    have hge := cost_ge_ceil_div_regularInput (n := 3) (p := 2) (by omega) (by omega) hsol' 2
    let q := sol'.numReplenishments; have hq' := sol'.one_le_numReplenishments
    have harith : 7 ≤ 2 * (q : ℤ) + (ceilDivPos 3 q - 1) * 2 + 1 := by
      rcases (show q = 1 ∨ q = 2 ∨ 3 ≤ q by omega) with hq1 | hq2 | hq3
      · rw [hq1, ceilDivPos_one_right]; norm_num
      · rw [hq2, ceilDivPos_def]; norm_num
      · have := ceilDivPos_pos (n := 3) (by omega) hq'; nlinarith
    exact le_trans harith hge
  exact ⟨I, 2, 2, by omega, by omega, hbd, hnonneg, by omega⟩

/-- Span bound for any `p`-bounded input `I`: `t_max - t_min + p ≤ q * (F_max + p - 1)`. -/
theorem span_add_le_numReplenishments_mul_of_isBounded {I : Input} {p : ℤ}
    (hb : I.IsBounded p) (hp : 1 ≤ p) {sol : Solution} (hsol : sol.IsFeasible I) :
    I.maxReleaseDate - I.minReleaseDate + p ≤
      (sol.numReplenishments : ℤ) * (sol.maxFlowTime I + p - 1) := by
  classical
  let τ : Fin I.numJobs → ℤ := fun i ↦ nextReplenishment sol.replenishments (I.releaseDate i)
  have hτ_mem (i : Fin I.numJobs) : τ i ∈ sol.replenishments := by
    obtain ⟨t, ht, hle, _⟩ := (Solution.isFeasible_iff sol I).mp hsol |>.1 _ (I.releaseDate_mem i)
    exact nextReplenishment_mem ⟨t, ht, hle⟩
  have hτ_le_start (i : Fin I.numJobs) : τ i ≤ sol.startTime (I.releaseDate i) := by
    obtain ⟨t, ht, h1, h2⟩ := (Solution.isFeasible_iff sol I).mp hsol |>.1 _ (I.releaseDate_mem i)
    exact le_trans (nextReplenishment_le ht h1) h2
  have hτ_mono : Monotone τ := fun i j hij ↦ by
    obtain ⟨t, ht, hle, _⟩ := (Solution.isFeasible_iff sol I).mp hsol |>.1 _ (I.releaseDate_mem j)
    exact nextReplenishment_mono sol.replenishments (I.strictMono_releaseDate.monotone hij)
      ⟨t, ht, hle⟩
  let F := sol.maxFlowTime I; have hF_pos : 1 ≤ F := Solution.one_le_maxFlowTime hsol
  have hspan_same {a k : Fin I.numJobs} (_ : a ≤ k) (htau : τ a = τ k) :
      I.releaseDate k - I.releaseDate a ≤ F - 1 := by
    have h1 : I.releaseDate k ≤ τ k := le_nextReplenishment _ _
    have h2 : τ a ≤ sol.startTime (I.releaseDate a) := hτ_le_start a
    have h3 : sol.flowTime (I.releaseDate a) ≤ F :=
      sol.flowTime_le_maxFlowTime (I.releaseDate_mem a)
    rw [Solution.flowTime_eq] at h3; rw [← htau] at h1; omega
  let U : ℕ → Finset ℤ := fun k ↦
    (Finset.range (k + 1)).image (fun j ↦ if hj : j < I.numJobs then τ ⟨j, hj⟩ else 0)
  have hU_sub {k : ℕ} (hk : k < I.numJobs) : U k ⊆ sol.replenishments := fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hj_lt : j < I.numJobs := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
    rw [dite_eq_left hj_lt]; exact hτ_mem ⟨j, hj_lt⟩
  have hind : ∀ k : ℕ, ∀ (hk : k < I.numJobs),
      ∃ a : ℕ, ∃ ha : a ≤ k, τ ⟨a, lt_of_le_of_lt ha hk⟩ = τ ⟨k, hk⟩ ∧
        I.releaseDate ⟨a, lt_of_le_of_lt ha hk⟩ - I.minReleaseDate ≤
          (((U k).card : ℤ) - 1) * (F + p - 1) := by
    intro k; induction k with
    | zero =>
      intro hk
      have hU_ne : (U 0).Nonempty := ⟨τ ⟨0, I.numJobs_pos⟩, Finset.mem_image.mpr
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ 0), by rw [dite_eq_left I.numJobs_pos]⟩⟩
      have hcard_ge := Finset.card_pos.mpr hU_ne
      refine ⟨0, le_rfl, rfl, ?_⟩
      rw [show (⟨0, hk⟩ : Fin I.numJobs) = ⟨0, I.numJobs_pos⟩ from rfl,
        I.releaseDate_zero_eq_min, sub_self]; exact mul_nonneg (by omega) (by omega)
    | succ k ih =>
      intro hk; have hk' := Nat.lt_of_succ_lt hk; obtain ⟨a, ha, hτa, hspan_a⟩ := ih hk'
      have hτ_le := hτ_mono (Fin.mk_le_mk.mpr (Nat.le_succ k) :
        (⟨k, hk'⟩ : Fin I.numJobs) ≤ ⟨k + 1, hk⟩)
      have hU_sub_succ : U k ⊆ U (k + 1) := fun x hx ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr
          ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), rfl⟩
      rcases eq_or_lt_of_le hτ_le with hτeq | hτlt
      · have := Finset.card_le_card hU_sub_succ
        exact ⟨a, Nat.le_succ_of_le ha, hτa.trans hτeq,
          le_trans hspan_a (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))⟩
      · have hnot_mem : τ ⟨k + 1, hk⟩ ∉ U k := fun hmem ↦ by
          obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmem
          have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hj_lt := lt_of_le_of_lt hj_le hk'; rw [dite_eq_left hj_lt] at hjeq
          have := hτ_mono (Fin.mk_le_mk.mpr hj_le : (⟨j, hj_lt⟩ : Fin I.numJobs) ≤ ⟨k, hk'⟩)
          omega
        have hmem_succ : τ ⟨k + 1, hk⟩ ∈ U (k + 1) := Finset.mem_image.mpr
          ⟨k + 1, Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)), by rw [dite_eq_left hk]⟩
        have hcard_lt := Finset.card_lt_card
          ((Finset.ssubset_iff_of_subset hU_sub_succ).mpr ⟨_, hmem_succ, hnot_mem⟩)
        have hstep_p := hb k hk; have hsame := hspan_same (Fin.mk_le_mk.mpr ha :
          (⟨a, lt_of_le_of_lt ha hk'⟩ : Fin I.numJobs) ≤ ⟨k, hk'⟩) hτa
        have hbound : I.releaseDate ⟨k + 1, hk⟩ - I.minReleaseDate ≤
            ((U k).card : ℤ) * (F + p - 1) := by
          have : (((U k).card : ℤ) - 1) * (F + p - 1) + (F + p - 1) =
              ((U k).card : ℤ) * (F + p - 1) := by ring
          linarith
        exact ⟨k + 1, le_rfl, rfl,
          le_trans hbound (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))⟩
  have hlast : I.numJobs - 1 < I.numJobs := Nat.sub_lt I.numJobs_pos Nat.zero_lt_one
  obtain ⟨a, ha, hτa, hspan_a⟩ := hind (I.numJobs - 1) hlast
  have hsame := hspan_same (Fin.mk_le_mk.mpr ha :
    (⟨a, lt_of_le_of_lt ha hlast⟩ : Fin I.numJobs) ≤ ⟨I.numJobs - 1, hlast⟩) hτa
  have hcard_le : (U (I.numJobs - 1)).card ≤ sol.numReplenishments := by
    rw [Solution.numReplenishments_def]; exact Finset.card_le_card (hU_sub hlast)
  have hlast_eq := I.releaseDate_last_eq_max
  have htotal : I.maxReleaseDate - I.minReleaseDate + p ≤
      ((U (I.numJobs - 1)).card : ℤ) * (F + p - 1) := by
    have : (((U (I.numJobs - 1)).card : ℤ) - 1) * (F + p - 1) + (F + p - 1) =
        ((U (I.numJobs - 1)).card : ℤ) * (F + p - 1) := by ring
    linarith
  exact le_trans htotal (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hcard_le) (by omega))

/-- Square-root lower bound for any `p`-bounded input `I`:
`2 * sqrt ((I.maxReleaseDate - I.minReleaseDate + p) * K) - p + 1 ≤ OPT(I)`. -/
theorem two_sqrt_span_le_optCost_of_isBounded {I : Input} {p K : ℤ}
    (hb : I.IsBounded p) (hp : 1 ≤ p) (hK : 1 ≤ K) :
    2 * Real.sqrt (((I.maxReleaseDate - I.minReleaseDate + p : ℤ) : ℝ) * (K : ℝ)) - (p : ℝ) + 1 ≤
      (I.optCost K : ℝ) := by
  obtain ⟨sol, hopt⟩ := I.exists_isOptimal hK
  obtain ⟨hfeas, hcost⟩ := (I.isOptimal_iff_cost_eq_optCost hK).mp hopt
  have hspanR : ((I.maxReleaseDate - I.minReleaseDate + p : ℤ) : ℝ) ≤
      (sol.numReplenishments : ℝ) * ((sol.maxFlowTime I : ℝ) + (p : ℝ) - 1) := by
    exact_mod_cast span_add_le_numReplenishments_mul_of_isBounded hb hp hfeas
  have hqR : (0 : ℝ) < (sol.numReplenishments : ℝ) := by exact_mod_cast sol.numReplenishments_pos
  have hS_nonneg : (0 : ℝ) ≤ ((I.maxReleaseDate - I.minReleaseDate + p : ℤ) : ℝ) := by
    have := I.minReleaseDate_le_maxReleaseDate
    exact_mod_cast (by omega : 0 ≤ I.maxReleaseDate - I.minReleaseDate + p)
  have hKR : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 0 ≤ K)
  have hdiv : ((I.maxReleaseDate - I.minReleaseDate + p : ℤ) : ℝ) /
      (sol.numReplenishments : ℝ) ≤ (sol.maxFlowTime I : ℝ) + (p : ℝ) - 1 :=
    (div_le_iff₀ hqR).mpr (by linarith)
  have ham : 2 * Real.sqrt (((I.maxReleaseDate - I.minReleaseDate + p : ℤ) : ℝ) * (K : ℝ)) ≤
      (K : ℝ) * (sol.numReplenishments : ℝ) +
        ((I.maxReleaseDate - I.minReleaseDate + p : ℤ) : ℝ) / (sol.numReplenishments : ℝ) := by
    have hprod : ((K : ℝ) * (sol.numReplenishments : ℝ)) *
        (((I.maxReleaseDate - I.minReleaseDate + p : ℤ) : ℝ) / (sol.numReplenishments : ℝ)) =
        ((I.maxReleaseDate - I.minReleaseDate + p : ℤ) : ℝ) * (K : ℝ) := by field_simp
    rw [← hprod]; exact real_two_sqrt_le_add (by positivity) (by positivity)
  have hcostR : (I.optCost K : ℝ) =
      (K : ℝ) * (sol.numReplenishments : ℝ) + (sol.maxFlowTime I : ℝ) := by
    have := hcost.symm; rw [Solution.cost_eq] at this; exact_mod_cast this
  linarith

private lemma shiftInput_cost_set_eq (I : Input) (c K : ℤ) :
    let I' : Input := ⟨I.jobs.image (c + ·), I.nonempty.image (c + ·)⟩
    { x : ℤ | ∃ sol' : Solution, sol'.IsFeasible I' ∧ sol'.cost I' K = x } =
      { x : ℤ | ∃ sol : Solution, sol.IsFeasible I ∧ sol.cost I K = x } := by
  intro I'; ext cost_val
  have map_cost (A B : Input) (d : ℤ) (hB : B.jobs = A.jobs.image (d + ·)) :
      ∀ sol : Solution, sol.IsFeasible A →
        ∃ sol' : Solution, sol'.IsFeasible B ∧ sol'.cost B K = sol.cost A K := by
    intro sol hfeas
    let sol' : Solution := ⟨fun r' ↦ sol.startTime (r' - d) + d,
      sol.replenishments.image (d + ·), sol.replenishments_nonempty.image _⟩
    refine ⟨sol', ?_, ?_⟩
    · rw [Solution.isFeasible_iff] at hfeas ⊢
      refine ⟨fun r' hr' ↦ ?_, fun r₁' hr₁' r₂' hr₂' hne' ↦ ?_⟩
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hB ▸ hr')
        obtain ⟨τ, hτ, h1, h2⟩ := hfeas.1 r hr
        exact ⟨d + τ, Finset.mem_image_of_mem _ hτ, by omega,
          by dsimp [sol']; rw [add_sub_cancel_left]; omega⟩
      · obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp (hB ▸ hr₁')
        obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp (hB ▸ hr₂')
        rcases hfeas.2 r₁ hr₁ r₂ hr₂ (by omega) with h12 | h21 <;> [left; right] <;>
          (dsimp [sol']; rw [add_sub_cancel_left, add_sub_cancel_left]; omega)
    · rw [Solution.cost_eq, Solution.cost_eq, Solution.numReplenishments_def,
        Solution.numReplenishments_def, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
      congr 1; apply le_antisymm
      · rw [Solution.maxFlowTime_le_iff]; intro r' hr'
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hB ▸ hr')
        have hfl : sol'.flowTime (d + r) = sol.flowTime r := by
          rw [Solution.flowTime_eq, Solution.flowTime_eq]; dsimp [sol']
          rw [add_sub_cancel_left]; omega
        exact hfl ▸ sol.flowTime_le_maxFlowTime hr
      · rw [Solution.maxFlowTime_le_iff]; intro r hr
        have hfl : sol.flowTime r = sol'.flowTime (d + r) := by
          rw [Solution.flowTime_eq, Solution.flowTime_eq]; dsimp [sol']
          rw [add_sub_cancel_left]; omega
        exact hfl ▸ sol'.flowTime_le_maxFlowTime (hB ▸ Finset.mem_image_of_mem _ hr)
  constructor
  · rintro ⟨sol', hfeas', rfl⟩
    have hback : I.jobs = I'.jobs.image (-c + ·) := by
      ext r; simp only [I', Finset.mem_image]
      exact ⟨fun hr ↦ ⟨c + r, ⟨r, hr, rfl⟩, by omega⟩,
        fun ⟨_, ⟨r, hr, rfl⟩, h⟩ ↦ by convert hr; omega⟩
    exact map_cost I' I (-c) hback sol' hfeas'
  · rintro ⟨sol, hfeas, rfl⟩; exact map_cost I I' c rfl sol hfeas

/-- Translation invariance of `optCost`: shifting every release date by `c` preserves `optCost`. -/
theorem optCost_image_add (I : Input) (c K : ℤ) :
    ({ jobs := I.jobs.image (c + ·),
       nonempty := I.nonempty.image (c + ·) } : Input).optCost K = I.optCost K := by
  rw [Input.optCost_def, Input.optCost_def, shiftInput_cost_set_eq]

/-- Repaired lower bound relating a `p`-bounded input `I` and its associated `p`-regular input
`R_I`: `OPT(R_I) - p - K ≤ OPT(I)` for `1 ≤ p` and `1 ≤ K`. -/
theorem associatedRegularInput_optCost_sub_le_optCost {I : Input} {p K : ℤ}
    (hb : I.IsBounded p) (hp : 1 ≤ p) (hK : 1 ≤ K) :
    ((I.associatedRegularInput p hp).optCost K : ℝ) - (p : ℝ) - (K : ℝ) ≤ (I.optCost K : ℝ) := by
  let qDiv := (I.maxReleaseDate - I.minReleaseDate).toNat / p.toNat; let m := qDiv + 1
  have hm : 1 ≤ m := Nat.succ_pos _
  have hshift_eq : I.associatedRegularInput p hp =
      { jobs := (regularInput m p hm hp).jobs.image (I.minReleaseDate + ·),
        nonempty := (regularInput m p hm hp).nonempty.image (I.minReleaseDate + ·) } := by
    ext r; simp only [Input.associatedRegularInput_jobs, regularInput_jobs, Finset.mem_image,
      Finset.mem_range]
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨(k : ℤ) * p, ⟨k, hk, rfl⟩, h⟩,
      fun ⟨_, ⟨k, hk, rfl⟩, h⟩ ↦ ⟨k, hk, h⟩⟩
  have hopt_eq : (I.associatedRegularInput p hp).optCost K =
      (regularInput m p hm hp).optCost K := by rw [hshift_eq, optCost_image_add]
  have hupper := optCost_regularInput_le_two_sqrt_add hm hp hK
  have hlower := two_sqrt_span_le_optCost_of_isBounded hb hp hK
  have hmp_le : (m : ℤ) * p ≤ I.maxReleaseDate - I.minReleaseDate + p := by
    have hd : ((I.maxReleaseDate - I.minReleaseDate).toNat : ℤ) =
        I.maxReleaseDate - I.minReleaseDate :=
      Int.toNat_of_nonneg (sub_nonneg.mpr I.minReleaseDate_le_maxReleaseDate)
    have hp_to : (p.toNat : ℤ) = p := Int.toNat_of_nonneg (by omega)
    have hdivZ : (qDiv : ℤ) * p ≤ I.maxReleaseDate - I.minReleaseDate := by
      have hnat : (qDiv : ℤ) * (p.toNat : ℤ) ≤
          ((I.maxReleaseDate - I.minReleaseDate).toNat : ℤ) :=
        Int.ofNat_le.mpr (Nat.div_mul_le_self _ _)
      rwa [hp_to, hd] at hnat
    calc (m : ℤ) * p = (qDiv : ℤ) * p + p := by simp only [m, Nat.cast_add, Nat.cast_one]; ring
      _ ≤ I.maxReleaseDate - I.minReleaseDate + p := by linarith
  have hsqrt_le : Real.sqrt ((m : ℝ) * (p : ℝ) * (K : ℝ)) ≤
      Real.sqrt (((I.maxReleaseDate - I.minReleaseDate + p : ℤ) : ℝ) * (K : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hmp_le)
      (by exact_mod_cast (by omega : 0 ≤ K)))
  rw [hopt_eq]; linarith

end BoundedAndAssociatedInputs

end Papers.arxiv_2208_02748
