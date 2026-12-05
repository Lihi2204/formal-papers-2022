module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man Xiao, Xiaoqiao Liu, Weidong Li, Xin
   Chen, Malgorzata Sterna, Jacek Blazewicz, "Online and semi-online scheduling on two
   hierarchical machines with a common due date to maximize the total early work",
   arXiv:2209.08704 (v1), https://arxiv.org/abs/2209.08704v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08704.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Semi-Online Scheduling with Known Total Processing Time (Section 4)

Formalizes Section 4 (`main.tex`, lines 305–402) for the semi-online
problem $P2 \mid GoS, online, d_j = d, T \mid \max(X)$, where the total processing time
$T = \sum_{j=1}^n p_j$ is known in advance:
- **Theorem 4** (`theorem4_totalTime_witness` and `theorem4_totalTime_lower_bound`): every
  deterministic semi-online algorithm knowing $T$ has competitive ratio at least $4 / 3$.
- **Algorithm 2** (`alg2Step` and `alg2`): state-machine threshold algorithm assigning
  high-hierarchy jobs to $M_2$ while $T - L_2^{j-1} - p_j > \frac{5}{8} T$, making one final
  switch decision when $T - L_2^{j-1} - p_j \le \frac{5}{8} T$ (assigning $J_j$ to $M_2$ if
  $T - L_2^{j-1} - p_j \ge L_2^{j-1}$ and to $M_1$ otherwise), and routing all subsequent jobs
  to $M_1$.
- **Theorem 5** (`theorem5_alg2_competitive_ratio`, `theorem5_alg2_competitive_ratio_div`, and
  `alg2_tightness_witness`): Algorithm 2 achieves competitive ratio at most $4 / 3$ (matching the
  lower bound of Theorem 4), with explicit instances achieving ratio arbitrarily close to $4 / 3$.

## Main declarations

- `theorem4_totalTime_witness`, `theorem4_totalTime_lower_bound`
- `alg2Step`, `alg2`
- `theorem5_alg2_competitive_ratio`, `theorem5_alg2_competitive_ratio_div`,
  `alg2_tightness_witness`

## Source correspondence

Corresponds to `main.tex`:
- Theorem 4 (lines 309–317): `theorem4_totalTime_witness`, `theorem4_totalTime_lower_bound`.
- Algorithm 2 (lines 321–341): `alg2Step`, `alg2`.
- Theorem 5 (lines 343–397): `theorem5_alg2_competitive_ratio`,
  `theorem5_alg2_competitive_ratio_div`, `alg2_tightness_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_08704

/-! ### Theorem 4: Lower bound $4 / 3$ when total processing time $T$ is known -/

private lemma valid_total_one_of_bounds {T : ℝ} {J : List Job}
    (hJ : ∀ j ∈ J, 0 ≤ j.proc ∧ j.proc ≤ 1) (hT : totalProc J = T) :
    IsValidTotalInstance 1 T J :=
  (isValidTotalInstance_iff 1 T J).mpr
    ⟨(isValidInstance_iff 1 J).mpr ⟨by norm_num, fun j hj ↦ (Job.isValid_iff 1 j).mpr (hJ j hj)⟩,
      hT⟩

private lemma total_one_job_assign_eq {alg : SemiOnlineTotalAlgorithm} (d T : ℝ) (j₁ : Job) :
    ∃ s₁ : Machine, alg.assign d T [j₁] = [s₁] := by
  have hlen : (alg.assign d T [j₁]).length = 1 :=
    ((isFeasibleSchedule_iff _ _).mp (alg.feasible d T [j₁])).1
  cases h : alg.assign d T [j₁] with
  | nil => simp [h] at hlen
  | cons s₁ rest =>
    cases rest with
    | nil => exact ⟨s₁, rfl⟩
    | cons _ _ => simp [h] at hlen

private lemma total_two_job_assign_eq {alg : SemiOnlineTotalAlgorithm} (d T : ℝ) (j₁ j₂ : Job)
    {s₁ : Machine} (h1 : alg.assign d T [j₁] = [s₁]) :
    ∃ s₂ : Machine, alg.assign d T [j₁, j₂] = [s₁, s₂] := by
  have hlen : (alg.assign d T [j₁, j₂]).length = 2 :=
    ((isFeasibleSchedule_iff _ _).mp (alg.feasible d T [j₁, j₂])).1
  have htake : (alg.assign d T [j₁, j₂]).take 1 = [s₁] := by
    simpa [h1] using alg.nonanticipative d T [j₁] [j₂]
  cases h : alg.assign d T [j₁, j₂] with
  | nil => simp [h] at hlen
  | cons a rest =>
    cases rest with
    | nil => simp [h] at hlen
    | cons b rest₂ =>
      cases rest₂ with
      | nil =>
        simp only [h, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at htake
        exact ⟨b, by simp [htake]⟩
      | cons _ _ => simp [h] at hlen

private lemma total_three_job_assign_of_prefix1 {alg : SemiOnlineTotalAlgorithm} (d T : ℝ)
    (j₁ j₂ j₃ : Job) {s₁ : Machine} (h1 : alg.assign d T [j₁] = [s₁]) :
    ∃ s₂ s₃ : Machine, alg.assign d T [j₁, j₂, j₃] = [s₁, s₂, s₃] := by
  have hlen : (alg.assign d T [j₁, j₂, j₃]).length = 3 :=
    ((isFeasibleSchedule_iff _ _).mp (alg.feasible d T [j₁, j₂, j₃])).1
  have htake : (alg.assign d T [j₁, j₂, j₃]).take 1 = [s₁] := by
    simpa [h1] using alg.nonanticipative d T [j₁] [j₂, j₃]
  cases h : alg.assign d T [j₁, j₂, j₃] with
  | nil => simp [h] at hlen
  | cons a rest =>
    cases rest with
    | nil => simp [h] at hlen
    | cons b rest₂ =>
      cases rest₂ with
      | nil => simp [h] at hlen
      | cons c rest₃ =>
        cases rest₃ with
        | nil =>
          simp only [h, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at htake
          exact ⟨b, c, by simp [htake]⟩
        | cons _ _ => simp [h] at hlen

private lemma total_three_job_assign_of_prefix2 {alg : SemiOnlineTotalAlgorithm} (d T : ℝ)
    (j₁ j₂ j₃ : Job) {s₁ s₂ : Machine} (h12 : alg.assign d T [j₁, j₂] = [s₁, s₂]) :
    ∃ s₃ : Machine, alg.assign d T [j₁, j₂, j₃] = [s₁, s₂, s₃] := by
  have hlen : (alg.assign d T [j₁, j₂, j₃]).length = 3 :=
    ((isFeasibleSchedule_iff _ _).mp (alg.feasible d T [j₁, j₂, j₃])).1
  have htake : (alg.assign d T [j₁, j₂, j₃]).take 2 = [s₁, s₂] := by
    simpa [h12] using alg.nonanticipative d T [j₁, j₂] [j₃]
  cases h : alg.assign d T [j₁, j₂, j₃] with
  | nil => simp [h] at hlen
  | cons a rest =>
    cases rest with
    | nil => simp [h] at hlen
    | cons b rest₂ =>
      cases rest₂ with
      | nil => simp [h] at hlen
      | cons c rest₃ =>
        cases rest₃ with
        | nil =>
          simp only [h, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at htake
          exact ⟨c, by simp [htake.1, htake.2]⟩
        | cons _ _ => simp [h] at hlen

private lemma optEarlyWork_ge_two_of_sched {J : List Job} {σ : List Machine}
    (hfeas : IsFeasibleSchedule J σ) (hew : earlyWork 1 J σ = 2) :
    (2 : ℝ) ≤ optEarlyWork 1 J := by
  linarith [earlyWork_le_optEarlyWork (d := 1) hfeas]

/-- **Theorem 4** (adversary witness): for any deterministic semi-online algorithm `alg` knowing
the total processing time $T$, there exists a valid instance `(d, T, J)` with positive algorithm
early work such that $C^{OPT}(d, J) / C^{alg}(d, J) \ge 4 / 3$. -/
theorem theorem4_totalTime_witness (alg : SemiOnlineTotalAlgorithm) :
    ∃ (d T : ℝ) (J : List Job),
      IsValidTotalInstance d T J ∧ 0 < earlyWork d J (alg.assign d T J) ∧
      (4 / 3 : ℝ) ≤ optEarlyWork d J / earlyWork d J (alg.assign d T J) := by
  let j₁ : Job := ⟨1 / 2, .high⟩
  obtain ⟨s₁, hs₁⟩ := total_one_job_assign_eq (alg := alg) 1 2 j₁
  cases s₁ with
  | m1 =>
    let j₂ : Job := ⟨1, .low⟩
    let j₃ : Job := ⟨1 / 2, .high⟩
    let J : List Job := [j₁, j₂, j₃]
    have hval : IsValidTotalInstance 1 2 J := by
      refine valid_total_one_of_bounds (fun j hj ↦ ?_) (by norm_num [J, j₁, j₂, j₃])
      simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl <;> constructor <;> dsimp [j₁, j₂, j₃] <;> norm_num
    obtain ⟨s₂, s₃, hass⟩ := total_three_job_assign_of_prefix1 1 2 j₁ j₂ j₃ hs₁
    have hs₂ : s₂ = .m1 := by
      have hfeas := (isFeasibleSchedule_iff _ _).mp (alg.feasible 1 2 J)
      have := hfeas.2 1 (by simp [J]) (by simp [J, hass]) (by simp [J, j₂])
      simpa [J, hass] using this
    have hfeas_opt : IsFeasibleSchedule J [.m2, .m1, .m2] :=
      isFeasibleSchedule_cons (by simp [j₁])
        (isFeasibleSchedule_cons (by simp [j₂])
          (isFeasibleSchedule_cons (by simp [j₃]) isFeasibleSchedule_nil))
    have hopt_ge : (2 : ℝ) ≤ optEarlyWork 1 J := by
      refine optEarlyWork_ge_two_of_sched hfeas_opt ?_
      rw [earlyWork_def]
      simp [J, j₁, j₂, j₃]
      norm_num
    have hew_bounds : 0 < earlyWork 1 J (alg.assign 1 2 J) ∧
        earlyWork 1 J (alg.assign 1 2 J) ≤ 3 / 2 := by
      rw [hass, hs₂, earlyWork_def]
      cases s₃ <;> simp [J, j₁, j₂, j₃] <;> norm_num
    refine ⟨1, 2, J, hval, hew_bounds.1, ?_⟩
    rw [le_div_iff₀ hew_bounds.1]
    linarith [hew_bounds.2]
  | m2 =>
    let j₂ : Job := ⟨1, .high⟩
    obtain ⟨s₂, hs₂⟩ := total_two_job_assign_eq (alg := alg) 1 2 j₁ j₂ hs₁
    cases s₂ with
    | m1 =>
      let j₃ : Job := ⟨1 / 2, .low⟩
      let J : List Job := [j₁, j₂, j₃]
      have hval : IsValidTotalInstance 1 2 J := by
        refine valid_total_one_of_bounds (fun j hj ↦ ?_) (by norm_num [J, j₁, j₂, j₃])
        simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> constructor <;> dsimp [j₁, j₂, j₃] <;> norm_num
      obtain ⟨s₃, hass⟩ := total_three_job_assign_of_prefix2 1 2 j₁ j₂ j₃ hs₂
      have hs₃ : s₃ = .m1 := by
        have hfeas := (isFeasibleSchedule_iff _ _).mp (alg.feasible 1 2 J)
        have := hfeas.2 2 (by simp [J]) (by simp [J, hass]) (by simp [J, j₃])
        simpa [J, hass] using this
      have hew : earlyWork 1 J (alg.assign 1 2 J) = 3 / 2 := by
        rw [hass, hs₃, earlyWork_def]
        simp [J, j₁, j₂, j₃]
        norm_num
      have hfeas_opt : IsFeasibleSchedule J [.m1, .m2, .m1] :=
        isFeasibleSchedule_cons (by simp [j₁])
          (isFeasibleSchedule_cons (by simp [j₂])
            (isFeasibleSchedule_cons (by simp [j₃]) isFeasibleSchedule_nil))
      have hopt_ge : (2 : ℝ) ≤ optEarlyWork 1 J := by
        refine optEarlyWork_ge_two_of_sched hfeas_opt ?_
        rw [earlyWork_def]
        simp [J, j₁, j₂, j₃]
        norm_num
      refine ⟨1, 2, J, hval, by rw [hew]; norm_num, ?_⟩
      rw [hew, le_div_iff₀ (by norm_num)]
      linarith
    | m2 =>
      let j₃ : Job := ⟨1 / 2, .high⟩
      let J : List Job := [j₁, j₂, j₃]
      have hval : IsValidTotalInstance 1 2 J := by
        refine valid_total_one_of_bounds (fun j hj ↦ ?_) (by norm_num [J, j₁, j₂, j₃])
        simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> constructor <;> dsimp [j₁, j₂, j₃] <;> norm_num
      obtain ⟨s₃, hass⟩ := total_three_job_assign_of_prefix2 1 2 j₁ j₂ j₃ hs₂
      have hfeas_opt : IsFeasibleSchedule J [.m1, .m2, .m1] :=
        isFeasibleSchedule_cons (by simp [j₁])
          (isFeasibleSchedule_cons (by simp [j₂])
            (isFeasibleSchedule_cons (by simp [j₃]) isFeasibleSchedule_nil))
      have hopt_ge : (2 : ℝ) ≤ optEarlyWork 1 J := by
        refine optEarlyWork_ge_two_of_sched hfeas_opt ?_
        rw [earlyWork_def]
        simp [J, j₁, j₂, j₃]
        norm_num
      have hew_bounds : 0 < earlyWork 1 J (alg.assign 1 2 J) ∧
          earlyWork 1 J (alg.assign 1 2 J) ≤ 3 / 2 := by
        rw [hass, earlyWork_def]
        cases s₃ <;> simp [J, j₁, j₂, j₃] <;> norm_num
      refine ⟨1, 2, J, hval, hew_bounds.1, ?_⟩
      rw [le_div_iff₀ hew_bounds.1]
      linarith [hew_bounds.2]

/-- **Theorem 4**: Any deterministic semi-online algorithm `alg` for
$P2 \mid GoS, online, d_j = d, T \mid \max(X)$ has competitive ratio at least $4 / 3$. -/
theorem theorem4_totalTime_lower_bound (alg : SemiOnlineTotalAlgorithm) (r : ℝ)
    (hr : ∀ d T J, IsValidTotalInstance d T J →
      optEarlyWork d J ≤ r * earlyWork d J (alg.assign d T J)) :
    (4 / 3 : ℝ) ≤ r := by
  obtain ⟨d, T, J, hval, hew_pos, hdiv⟩ := theorem4_totalTime_witness alg
  have hbound := hr d T J hval
  rw [le_div_iff₀ hew_pos] at hdiv
  nlinarith

/-! ### Algorithm 2 and Theorem 5: Optimal $4 / 3$-competitive semi-online algorithm -/

/-- One-step transition of **Algorithm 2** (`main.tex`,
lines 321–341), maintaining `(L₂, closed) : ℝ × Bool` where `L₂` is the current load of $M_2$
and `closed` records whether $M_2$ has been closed to all further jobs. -/
noncomputable def alg2Step (_d T : ℝ) (st : ℝ × Bool) (j : Job) : Machine × (ℝ × Bool) :=
  if j.hierarchy = .low then
    (.m1, st)
  else if st.2 then
    (.m1, st)
  else if (5 / 8 : ℝ) * T < T - st.1 - j.proc then
    (.m2, (st.1 + j.proc, false))
  else if st.1 ≤ T - st.1 - j.proc then
    (.m2, (st.1 + j.proc, true))
  else
    (.m1, (st.1, true))

private lemma alg2Step_feasible (d T : ℝ) (st : ℝ × Bool) (j : Job) (hlow : j.hierarchy = .low) :
    (alg2Step d T st j).1 = .m1 := by
  simp [alg2Step, hlow]

/-- **Algorithm 2** for $P2 \mid GoS, online, d_j = d, T \mid \max(X)$. -/
noncomputable def alg2 : SemiOnlineTotalAlgorithm :=
  SemiOnlineTotalAlgorithm.ofStateMachine (fun _ _ ↦ ((0 : ℝ), false)) alg2Step alg2Step_feasible

private noncomputable def runAlg2 (d T : ℝ) (st : ℝ × Bool) : List Job → List Machine
  | [] => []
  | j :: js =>
    let res := alg2Step d T st j
    res.1 :: runAlg2 d T res.2 js

private lemma alg2_assign_eq_runAlg2 (d T : ℝ) (J : List Job) :
    alg2.assign d T J = runAlg2 d T (0, false) J := by
  have hgen : ∀ (init : ℝ → ℝ → ℝ × Bool) (L : List Job),
      (SemiOnlineTotalAlgorithm.ofStateMachine init alg2Step alg2Step_feasible).assign d T L =
        runAlg2 d T (init d T) L := by
    intro init L
    induction L generalizing init with
    | nil => simp [runAlg2]
    | cons j js ih =>
      simp only [SemiOnlineTotalAlgorithm.ofStateMachine_assign_cons, runAlg2]
      exact congrArg ((alg2Step d T (init d T) j).1 :: ·) (ih _)
  exact hgen (fun _ _ ↦ (0, false)) J

private lemma runAlg2_length (d T : ℝ) (st : ℝ × Bool) (J : List Job) :
    (runAlg2 d T st J).length = J.length := by
  induction J generalizing st with
  | nil => simp [runAlg2]
  | cons j js ih => simp [runAlg2, ih]

private lemma runAlg2_closed_m2 (d T L₂ : ℝ) (J : List Job) :
    machineLoad .m2 J (runAlg2 d T (L₂, true) J) = 0 := by
  induction J with
  | nil => simp [runAlg2]
  | cons j js ih =>
    simp only [runAlg2, machineLoad_cons]
    by_cases hlow : j.hierarchy = .low
    · simp [alg2Step, hlow, ih]
    · simp [alg2Step, hlow, ih]

private lemma runAlg2_closed_m1 (d T L₂ : ℝ) (J : List Job) :
    machineLoad .m1 J (runAlg2 d T (L₂, true) J) = totalProc J := by
  have hsum := machineLoad_m1_add_machineLoad_m2 (J := J) (runAlg2_length d T (L₂, true) J)
  rw [runAlg2_closed_m2] at hsum
  linarith

private lemma runAlg2_open_cases {d T L₁₀ L₂₀ : ℝ} {J : List Job} (hd : 0 < d)
    (hJ : ∀ j ∈ J, 0 ≤ j.proc ∧ j.proc ≤ d)
    (hsum : L₁₀ + L₂₀ + totalProc J = T)
    (hclosed : L₂₀ = 0 ∨ L₂₀ < (3 / 8 : ℝ) * T) :
    let L₁ := L₁₀ + machineLoad .m1 J (runAlg2 d T (L₂₀, false) J)
    let L₂ := L₂₀ + machineLoad .m2 J (runAlg2 d T (L₂₀, false) J)
    (machineLoad .m2 J (runAlg2 d T (L₂₀, false) J) = totalProcByHierarchy .high J ∧
      (0 < machineLoad .m2 J (runAlg2 d T (L₂₀, false) J) → (5 / 8 : ℝ) * T < L₁)) ∨
    (∃ j : Job, (0 ≤ j.proc ∧ j.proc ≤ d) ∧ (3 / 8 : ℝ) * T ≤ L₂ ∧ (T - j.proc) / 2 ≤ L₁) ∨
    (∃ j : Job, (0 ≤ j.proc ∧ j.proc ≤ d) ∧ (T - j.proc) / 2 < L₂ ∧
      (L₂ = 0 ∨ L₂ < (3 / 8 : ℝ) * T)) := by
  induction J generalizing L₁₀ L₂₀ with
  | nil =>
    left
    simp [runAlg2]
  | cons j js ih =>
    have hj : 0 ≤ j.proc ∧ j.proc ≤ d := hJ j (List.mem_cons_self ..)
    have hjs : ∀ k ∈ js, 0 ≤ k.proc ∧ k.proc ≤ d := fun k hk ↦ hJ k (List.mem_cons_of_mem j hk)
    rw [totalProc_cons] at hsum
    simp only [runAlg2, machineLoad_cons]
    by_cases hlow : j.hierarchy = .low
    · have hne : j.hierarchy ≠ .high := by simp [hlow]
      simp only [alg2Step, hlow, ↓reduceIte, reduceCtorEq, zero_add,
        totalProcByHierarchy_cons_ne hne]
      have hsum' : (L₁₀ + j.proc) + L₂₀ + totalProc js = T := by linarith
      have hres := ih hjs hsum' hclosed
      dsimp only at hres ⊢
      have hL₁_eq : L₁₀ + (j.proc + machineLoad .m1 js (runAlg2 d T (L₂₀, false) js)) =
          L₁₀ + j.proc + machineLoad .m1 js (runAlg2 d T (L₂₀, false) js) := by ring
      rw [hL₁_eq]
      exact hres
    · have hhigh : j.hierarchy = .high := by cases hg : j.hierarchy <;> simp_all
      rw [totalProcByHierarchy_cons_eq hhigh]
      simp only [alg2Step, hlow, ↓reduceIte]
      by_cases hline7 : (5 / 8 : ℝ) * T < T - L₂₀ - j.proc
      · simp only [hline7, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, zero_add]
        have hsum' : L₁₀ + (L₂₀ + j.proc) + totalProc js = T := by linarith
        have hclosed' : L₂₀ + j.proc = 0 ∨ L₂₀ + j.proc < (3 / 8 : ℝ) * T :=
          Or.inr (by linarith)
        have hres := ih hjs hsum' hclosed'
        dsimp only at hres ⊢
        have hL₂_eq : L₂₀ + (j.proc + machineLoad .m2 js (runAlg2 d T (L₂₀ + j.proc, false) js)) =
            L₂₀ + j.proc + machineLoad .m2 js (runAlg2 d T (L₂₀ + j.proc, false) js) := by ring
        rw [hL₂_eq]
        rcases hres with ⟨hm2_eq, hm2_pos⟩ | h2 | h3
        · left
          refine ⟨by rw [hm2_eq], fun hpos ↦ ?_⟩
          by_cases hjs_pos : 0 < machineLoad .m2 js (runAlg2 d T (L₂₀ + j.proc, false) js)
          · exact hm2_pos hjs_pos
          · push Not at hjs_pos
            have hjs_nonneg : 0 ≤ machineLoad .m2 js (runAlg2 d T (L₂₀ + j.proc, false) js) := by
              rw [hm2_eq]
              exact totalProcByHierarchy_nonneg .high
                ((isValidInstance_iff d js).mpr
                  ⟨hd, fun k hk ↦ (Job.isValid_iff d k).mpr (hjs k hk)⟩)
            have hjs_zero : machineLoad .m2 js (runAlg2 d T (L₂₀ + j.proc, false) js) = 0 :=
              le_antisymm hjs_pos hjs_nonneg
            have htot_js := machineLoad_m1_add_machineLoad_m2
              (J := js) (runAlg2_length d T (L₂₀ + j.proc, false) js)
            rw [hjs_zero, add_zero] at htot_js
            rw [htot_js]
            linarith
        · right; left; exact h2
        · right; right; exact h3
      · simp only [hline7, Bool.false_eq_true, ↓reduceIte]
        by_cases hline10 : L₂₀ ≤ T - L₂₀ - j.proc
        · simp only [hline10, ↓reduceIte, reduceCtorEq, runAlg2_closed_m1,
            runAlg2_closed_m2, add_zero]
          right; left
          refine ⟨j, hj, ?_, ?_⟩ <;> linarith
        · simp only [hline10, ↓reduceIte, reduceCtorEq, runAlg2_closed_m1,
            runAlg2_closed_m2, add_zero]
          right; right
          refine ⟨j, hj, ?_, hclosed⟩
          linarith

private lemma optEarlyWork_le_four_thirds_of_half_bound {d T L jproc : ℝ} {J : List Job}
    (hT_eq : totalProc J = T) (hjd : jproc ≤ d) (hL : (T - jproc) / 2 ≤ L) :
    optEarlyWork d J ≤ (4 / 3 : ℝ) * (d + L) := by
  by_cases hT : 2 * d ≤ T
  · have hopt : optEarlyWork d J ≤ d + totalProc J / 2 :=
      (lemma1_optEarlyWork_le_min d J).trans (lemma1_min_le_d_add_half_total d (totalProc J))
    rw [hT_eq] at hopt
    linarith
  · push Not at hT
    have hopt : optEarlyWork d J ≤ T := by
      have := (lemma1_optEarlyWork_le_min d J).trans (min_le_left _ _)
      rwa [hT_eq] at this
    linarith

/-- **Theorem 5**: Algorithm 2 has competitive ratio at most $4 / 3$ for
$P2 \mid GoS, online, d_j = d, T \mid \max(X)$. -/
theorem theorem5_alg2_competitive_ratio :
    ∀ d T J, IsValidTotalInstance d T J →
      optEarlyWork d J ≤ (4 / 3 : ℝ) * earlyWork d J (alg2.assign d T J) := by
  intro d T J hval
  obtain ⟨hinst, hT_eq⟩ := (isValidTotalInstance_iff d T J).mp hval
  have hd : 0 < d := hinst.pos_dueDate
  have hJ : ∀ j ∈ J, 0 ≤ j.proc ∧ j.proc ≤ d :=
    fun j hj ↦ (Job.isValid_iff d j).mp (hinst.job_valid hj)
  have hT_nonneg : 0 ≤ T := by rw [← hT_eq]; exact totalProc_nonneg hinst
  have hfeas : IsFeasibleSchedule J (alg2.assign d T J) := alg2.feasible d T J
  have hlen : (alg2.assign d T J).length = J.length :=
    ((isFeasibleSchedule_iff _ _).mp hfeas).1
  have hsum_loads :
      machineLoad .m1 J (alg2.assign d T J) + machineLoad .m2 J (alg2.assign d T J) = T := by
    rw [machineLoad_m1_add_machineLoad_m2 hlen, hT_eq]
  have hcases := runAlg2_open_cases (d := d) (T := T) (L₁₀ := 0) (L₂₀ := 0) hd hJ
    (by linarith [hT_eq]) (Or.inl rfl)
  dsimp only at hcases
  rw [← alg2_assign_eq_runAlg2, zero_add, zero_add] at hcases
  refine competitiveRatio_reduction_of_schedule hinst hfeas (by norm_num) ⟨?_, ?_⟩
  · rintro ⟨h1gt, h2lt, h2ltT2⟩
    rw [earlyWork_eq_d_add_m2_of_lt h1gt.le h2lt.le]
    rcases hcases with ⟨hm2_eq, _⟩ | ⟨j, hj, hm2_ge, _⟩ | ⟨j, hj, hm2_gt, _⟩
    · linarith
    · have hopt : optEarlyWork d J ≤ d + totalProc J / 2 :=
        (lemma1_optEarlyWork_le_min d J).trans (lemma1_min_le_d_add_half_total d (totalProc J))
      rw [hT_eq] at hopt
      linarith
    · exact optEarlyWork_le_four_thirds_of_half_bound hT_eq hj.2 hm2_gt.le
  · rintro ⟨h2gt, h1lt⟩
    rw [earlyWork_eq_d_add_m1_of_lt h1lt.le h2gt.le]
    rcases hcases with ⟨_, hm2_pos⟩ | ⟨j, hj, _, hm1_ge⟩ | ⟨_, _, _, hclosed⟩
    · have h1_gt : (5 / 8 : ℝ) * T < machineLoad .m1 J (alg2.assign d T J) :=
        hm2_pos (by linarith)
      linarith
    · exact optEarlyWork_le_four_thirds_of_half_bound hT_eq hj.2 hm1_ge
    · rcases hclosed with hm2_zero | hm2_lt
      · linarith
      · linarith

private lemma machineLoad_m2_replicate_m1 (J : List Job) :
    machineLoad .m2 J (List.replicate J.length .m1) = 0 := by
  induction J with
  | nil => simp
  | cons j js ih =>
    rw [List.length_cons, List.replicate_succ]
    simp [ih]

/-- Quotient form of **Theorem 5**: whenever $T > 0$, Algorithm 2 produces positive early work and
satisfies $C^{OPT}(d, J) / C^{alg_2}(d, J) \le 4 / 3$. -/
theorem theorem5_alg2_competitive_ratio_div {d T : ℝ} {J : List Job}
    (hval : IsValidTotalInstance d T J) (hT : 0 < T) :
    optEarlyWork d J / earlyWork d J (alg2.assign d T J) ≤ 4 / 3 := by
  obtain ⟨hinst, hT_eq⟩ := (isValidTotalInstance_iff d T J).mp hval
  have hd : 0 < d := hinst.pos_dueDate
  have hm2 : machineLoad .m2 J (List.replicate J.length .m1) = 0 :=
    machineLoad_m2_replicate_m1 J
  have hm1 : machineLoad .m1 J (List.replicate J.length .m1) = T := by
    have hsum := machineLoad_m1_add_machineLoad_m2 (J := J)
      (List.length_replicate (n := J.length) (a := Machine.m1))
    linarith [hT_eq]
  have hall : earlyWork d J (List.replicate J.length .m1) = min T d := by
    rw [earlyWork_def, hm1, hm2, min_eq_left hd.le, add_zero]
  have hopt_pos : 0 < optEarlyWork d J := by
    have hle := earlyWork_le_optEarlyWork (d := d) (isFeasibleSchedule_all_m1 J)
    rw [hall] at hle
    exact lt_of_lt_of_le (lt_min hT hd) hle
  have hbound := theorem5_alg2_competitive_ratio d T J hval
  have hew_pos : 0 < earlyWork d J (alg2.assign d T J) := by linarith
  rw [div_le_iff₀ hew_pos]
  exact hbound

/-- Active tightness witness for **Theorem 5**: for every $\varepsilon \in (0, 1 / 2)$, the valid
instance $d = 1$, $T = 2 - \varepsilon$, $J = [(1/2, 2), (1, 2), (1/2 - \varepsilon, 1)]$ achieves
$C^{OPT}(d, J) / C^{alg_2}(d, J) = 4 / 3 - 2 \varepsilon / 3$, showing that $4 / 3$ is tight. -/
theorem alg2_tightness_witness {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (d T : ℝ) (J : List Job),
      IsValidTotalInstance d T J ∧ 0 < earlyWork d J (alg2.assign d T J) ∧
      optEarlyWork d J / earlyWork d J (alg2.assign d T J) = 4 / 3 - 2 * ε / 3 := by
  let j₁ : Job := ⟨1 / 2, .high⟩
  let j₂ : Job := ⟨1, .high⟩
  let j₃ : Job := ⟨1 / 2 - ε, .low⟩
  let J : List Job := [j₁, j₂, j₃]
  have hT_eq : totalProc J = 2 - ε := by
    simp only [J, j₁, j₂, j₃, totalProc_cons, totalProc_nil]
    ring
  have hval : IsValidTotalInstance 1 (2 - ε) J := by
    refine valid_total_one_of_bounds (fun j hj ↦ ?_) hT_eq
    simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> constructor <;> dsimp [j₁, j₂, j₃] <;> linarith
  have hstep1 : alg2Step 1 (2 - ε) (0, false) j₁ = (.m2, (1 / 2, false)) := by
    simp only [alg2Step, j₁, reduceCtorEq, ↓reduceIte, Bool.false_eq_true]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : (5 / 8 : ℝ) * (2 - ε) <
      (2 - ε) - 0 - 1 / 2) h)]
    norm_num
  have hstep2 : alg2Step 1 (2 - ε) (1 / 2, false) j₂ = (.m1, (1 / 2, true)) := by
    simp only [alg2Step, j₂, reduceCtorEq, ↓reduceIte, Bool.false_eq_true]
    rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_right_iff.mpr (fun h ↦ by linarith)]
  have hstep3 : (alg2Step 1 (2 - ε) (1 / 2, true) j₃).1 = .m1 := by
    simp [alg2Step, j₃]
  have hass : alg2.assign 1 (2 - ε) J = [.m2, .m1, .m1] := by
    simp only [J, alg2, SemiOnlineTotalAlgorithm.ofStateMachine_assign_cons,
      SemiOnlineTotalAlgorithm.ofStateMachine_assign_nil, hstep1, hstep2, hstep3]
  have hew : earlyWork 1 J (alg2.assign 1 (2 - ε) J) = 3 / 2 := by
    rw [hass, earlyWork_def]
    simp only [J, j₁, j₂, j₃, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
      ↓reduceIte, add_zero, zero_add]
    rw [min_eq_right (by linarith : (1 : ℝ) ≤ 1 + (1 / 2 - ε)),
      min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    ring
  have hfeas_opt : IsFeasibleSchedule J [.m1, .m2, .m1] :=
    isFeasibleSchedule_cons (by simp [j₁])
      (isFeasibleSchedule_cons (by simp [j₂])
        (isFeasibleSchedule_cons (by simp [j₃]) isFeasibleSchedule_nil))
  have hopt : optEarlyWork 1 J = 2 - ε := by
    apply le_antisymm
    · have hle := (lemma1_optEarlyWork_le_min 1 J).trans (min_le_left _ _)
      rwa [hT_eq] at hle
    · have hcand : earlyWork 1 J [.m1, .m2, .m1] = 2 - ε := by
        rw [earlyWork_def]
        simp only [J, j₁, j₂, j₃, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
          ↓reduceIte, add_zero, zero_add]
        rw [min_eq_left (by linarith : (1 / 2 : ℝ) + (1 / 2 - ε) ≤ 1),
          min_eq_left (by norm_num : (1 : ℝ) ≤ 1)]
        ring
      linarith [earlyWork_le_optEarlyWork (d := 1) hfeas_opt]
  refine ⟨1, 2 - ε, J, hval, by rw [hew]; norm_num, ?_⟩
  rw [hew, hopt]
  ring

end Papers.arxiv_2209_08704
