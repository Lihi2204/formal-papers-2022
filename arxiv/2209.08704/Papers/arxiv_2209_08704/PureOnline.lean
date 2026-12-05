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
# Pure Online Scheduling on Two Hierarchical Machines (Section 3)

Formalizes Section 3 (`main.tex`, lines 231–304) for the pure
online problem $P2 \mid GoS, online, d_j = d \mid \max(X)$:
- **Theorem 2** (`theorem2_pureOnline_lower_bound` and `theorem2_pureOnline_witness`): every
  deterministic online algorithm has competitive ratio at least $\sqrt{2}$.
- **Algorithm 1** (`alg1`): greedy threshold rule assigning high-hierarchy jobs to $M_2$
  whenever $L_2^{j-1} + p_j \le d$ or $L_2^{j-1} \le (\sqrt{2} - 1)d$, and otherwise to $M_1$.
- **Theorem 3** (`theorem3_alg1_competitive_ratio` and `theorem3_alg1_competitive_ratio_div`):
  Algorithm 1 has competitive ratio at most $\sqrt{2}$ (and is therefore optimal by Theorem 2),
  verified sharp on explicit adversary instances.

## Main declarations

- `theorem2_pureOnline_witness`, `theorem2_pureOnline_lower_bound`
- `alg1Step`, `alg1`
- `theorem3_alg1_competitive_ratio`, `theorem3_alg1_competitive_ratio_div`,
  `alg1_tightness_witness`

## Source correspondence

Corresponds to `main.tex`:
- Theorem 2 (lines 235–243): `theorem2_pureOnline_witness`, `theorem2_pureOnline_lower_bound`.
- Algorithm 1 (lines 247–267): `alg1Step`, `alg1`.
- Theorem 3 (lines 269–303): `theorem3_alg1_competitive_ratio`,
  `theorem3_alg1_competitive_ratio_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_08704

/-! ### Auxiliary inequalities for $\sqrt{2}$ -/

private lemma sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  have hsq : Real.sqrt 2 ^ 2 < 2 ^ 2 := by
    rw [sqrt_two_sq]
    norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma two_eq_sqrt_two_mul_sqrt_two : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := by
  linarith [sqrt_two_sq]

/-! ### Theorem 2: Lower bound $\sqrt{2}$ for pure online algorithms -/

private lemma valid_inst_one_of_bounds {J : List Job}
    (hJ : ∀ j ∈ J, 0 ≤ j.proc ∧ j.proc ≤ 1) : IsValidInstance 1 J :=
  (isValidInstance_iff 1 J).mpr ⟨by norm_num, fun j hj ↦ (Job.isValid_iff 1 j).mpr (hJ j hj)⟩

private lemma one_job_assign_eq {alg : OnlineAlgorithm} (d : ℝ) (j₁ : Job) :
    ∃ s₁ : Machine, alg.assign d [j₁] = [s₁] := by
  have hlen : (alg.assign d [j₁]).length = 1 :=
    ((isFeasibleSchedule_iff _ _).mp (alg.feasible d [j₁])).1
  cases h : alg.assign d [j₁] with
  | nil => simp [h] at hlen
  | cons s₁ rest =>
    cases rest with
    | nil => exact ⟨s₁, rfl⟩
    | cons _ _ => simp [h] at hlen

private lemma two_job_assign_eq {alg : OnlineAlgorithm} (d : ℝ) (j₁ j₂ : Job) {s₁ : Machine}
    (h1 : alg.assign d [j₁] = [s₁]) :
    ∃ s₂ : Machine, alg.assign d [j₁, j₂] = [s₁, s₂] := by
  have hlen : (alg.assign d [j₁, j₂]).length = 2 :=
    ((isFeasibleSchedule_iff _ _).mp (alg.feasible d [j₁, j₂])).1
  have htake : (alg.assign d [j₁, j₂]).take 1 = [s₁] := by
    simpa [h1] using alg.nonanticipative d [j₁] [j₂]
  cases h : alg.assign d [j₁, j₂] with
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

private lemma three_job_assign_low_last {alg : OnlineAlgorithm} (d : ℝ) (j₁ j₂ j₃ : Job)
    (hlow : j₃.hierarchy = .low) {s₁ s₂ : Machine}
    (h12 : alg.assign d [j₁, j₂] = [s₁, s₂]) :
    alg.assign d [j₁, j₂, j₃] = [s₁, s₂, .m1] := by
  have hfeas := (isFeasibleSchedule_iff _ _).mp (alg.feasible d [j₁, j₂, j₃])
  have hlen : (alg.assign d [j₁, j₂, j₃]).length = 3 := hfeas.1
  have htake : (alg.assign d [j₁, j₂, j₃]).take 2 = [s₁, s₂] := by
    simpa [h12] using alg.nonanticipative d [j₁, j₂] [j₃]
  cases h : alg.assign d [j₁, j₂, j₃] with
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
          have hc : c = .m1 := by
            have := hfeas.2 2 (by omega) (by simp [h]) (by simpa using hlow)
            simpa [h] using this
          simp [htake.1, htake.2, hc]
        | cons _ _ => simp [h] at hlen

private lemma two_job_assign_low_second {alg : OnlineAlgorithm} (d : ℝ) (j₁ j₂ : Job)
    (hlow : j₂.hierarchy = .low) {s₁ : Machine} (h1 : alg.assign d [j₁] = [s₁]) :
    alg.assign d [j₁, j₂] = [s₁, .m1] := by
  obtain ⟨s₂, hs₂⟩ := two_job_assign_eq d j₁ j₂ h1
  have hfeas := (isFeasibleSchedule_iff _ _).mp (alg.feasible d [j₁, j₂])
  have hs₂_eq : s₂ = .m1 := by
    have := hfeas.2 1 (by simp) (by simp [hs₂]) (by simpa using hlow)
    simpa [hs₂] using this
  simpa [hs₂_eq] using hs₂

/-- **Theorem 2** (adversary witness): for any deterministic online algorithm `alg`, there
exists a valid instance `(d, J)` with positive algorithm early work such that
$C^{OPT}(d, J) / C^{alg}(d, J) \ge \sqrt{2}$. -/
theorem theorem2_pureOnline_witness (alg : OnlineAlgorithm) :
    ∃ (d : ℝ) (J : List Job),
      IsValidInstance d J ∧ 0 < earlyWork d J (alg.assign d J) ∧
      Real.sqrt 2 ≤ optEarlyWork d J / earlyWork d J (alg.assign d J) := by
  have h1lt := one_lt_sqrt_two
  have hlt2 := sqrt_two_lt_two
  let j₁ : Job := ⟨Real.sqrt 2 - 1, .high⟩
  obtain ⟨s₁, hs₁⟩ := one_job_assign_eq (alg := alg) 1 j₁
  cases s₁ with
  | m1 =>
    let j₂ : Job := ⟨1, .low⟩
    let J : List Job := [j₁, j₂]
    have hass : alg.assign 1 J = [.m1, .m1] := two_job_assign_low_second 1 j₁ j₂ rfl hs₁
    have hew : earlyWork 1 J (alg.assign 1 J) = 1 := by
      rw [hass, earlyWork_def]
      simp [J, j₁, j₂]
    refine ⟨1, J, valid_inst_one_of_bounds fun j hj ↦ ?_, by rw [hew]; norm_num, ?_⟩
    · simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> constructor <;> dsimp [j₁, j₂] <;> linarith
    · have hfeas_opt : IsFeasibleSchedule J [.m2, .m1] :=
        isFeasibleSchedule_cons (by simp [j₁]) (isFeasibleSchedule_cons (by simp [j₂])
          isFeasibleSchedule_nil)
      have hopt_ge : Real.sqrt 2 ≤ optEarlyWork 1 J := by
        have hcand : earlyWork 1 J [.m2, .m1] = Real.sqrt 2 := by
          rw [earlyWork_def]
          simp [J, j₁, j₂, min_eq_left (by linarith : Real.sqrt 2 - 1 ≤ 1)]
        linarith [earlyWork_le_optEarlyWork (d := 1) hfeas_opt]
      rw [hew, div_one]
      exact hopt_ge
  | m2 =>
    let j₂ : Job := ⟨1, .high⟩
    obtain ⟨s₂, hs₂⟩ := two_job_assign_eq (alg := alg) 1 j₁ j₂ hs₁
    cases s₂ with
    | m2 =>
      let J : List Job := [j₁, j₂]
      have hew : earlyWork 1 J (alg.assign 1 J) = 1 := by
        rw [hs₂, earlyWork_def]
        simp [J, j₁, j₂]
      refine ⟨1, J, valid_inst_one_of_bounds fun j hj ↦ ?_, by rw [hew]; norm_num, ?_⟩
      · simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> constructor <;> dsimp [j₁, j₂] <;> linarith
      · have hfeas_opt : IsFeasibleSchedule J [.m2, .m1] :=
          isFeasibleSchedule_cons (by simp [j₁]) (isFeasibleSchedule_cons (by simp [j₂])
            isFeasibleSchedule_nil)
        have hopt_ge : Real.sqrt 2 ≤ optEarlyWork 1 J := by
          have hcand : earlyWork 1 J [.m2, .m1] = Real.sqrt 2 := by
            rw [earlyWork_def]
            simp [J, j₁, j₂, min_eq_left (by linarith : Real.sqrt 2 - 1 ≤ 1)]
          linarith [earlyWork_le_optEarlyWork (d := 1) hfeas_opt]
        rw [hew, div_one]
        exact hopt_ge
    | m1 =>
      let j₃ : Job := ⟨1, .low⟩
      let J : List Job := [j₁, j₂, j₃]
      have hass : alg.assign 1 J = [.m2, .m1, .m1] :=
        three_job_assign_low_last 1 j₁ j₂ j₃ rfl hs₂
      have hew : earlyWork 1 J (alg.assign 1 J) = Real.sqrt 2 := by
        rw [hass, earlyWork_def]
        simp only [J, j₁, j₂, j₃, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
          ↓reduceIte, add_zero, zero_add]
        rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 1 + 1),
          min_eq_left (by linarith : Real.sqrt 2 - 1 ≤ 1)]
        ring
      refine ⟨1, J, valid_inst_one_of_bounds fun j hj ↦ ?_, by rw [hew]; linarith, ?_⟩
      · simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> constructor <;> dsimp [j₁, j₂, j₃] <;> linarith
      · have hfeas_opt : IsFeasibleSchedule J [.m2, .m2, .m1] :=
          isFeasibleSchedule_cons (by simp [j₁])
            (isFeasibleSchedule_cons (by simp [j₂])
              (isFeasibleSchedule_cons (by simp [j₃]) isFeasibleSchedule_nil))
        have hopt_ge : (2 : ℝ) ≤ optEarlyWork 1 J := by
          have hcand : earlyWork 1 J [.m2, .m2, .m1] = 2 := by
            rw [earlyWork_def]
            simp only [J, j₁, j₂, j₃, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
              ↓reduceIte, add_zero, zero_add]
            rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 1),
              min_eq_right (by linarith : (1 : ℝ) ≤ Real.sqrt 2 - 1 + 1)]
            norm_num
          linarith [earlyWork_le_optEarlyWork (d := 1) hfeas_opt]
        rw [hew, le_div_iff₀ (by linarith)]
        nlinarith [two_eq_sqrt_two_mul_sqrt_two]

/-- **Theorem 2**: Any online algorithm `alg` for $P2 \mid GoS, online, d_j = d \mid \max(X)$
has a competitive ratio of at least $\sqrt{2}$. -/
theorem theorem2_pureOnline_lower_bound (alg : OnlineAlgorithm) :
    HasCompetitiveRatioAtLeast alg (Real.sqrt 2) := by
  rw [hasCompetitiveRatioAtLeast_iff]
  intro r hr
  obtain ⟨d, J, hval, hew_pos, hdiv⟩ := theorem2_pureOnline_witness alg
  have hbound := (hasCompetitiveRatioAtMost_iff alg r).mp hr d J hval
  rw [le_div_iff₀ hew_pos] at hdiv
  nlinarith

/-! ### Algorithm 1 and Theorem 3: Optimal pure online algorithm -/

/-- One-step transition of **Algorithm 1** (`main.tex`,
lines 247–267), maintaining the current load $L_2^{j-1}$ of machine $M_2$. -/
noncomputable def alg1Step (d L₂ : ℝ) (j : Job) : Machine × ℝ :=
  if j.hierarchy = .low then
    (.m1, L₂)
  else if L₂ + j.proc ≤ d then
    (.m2, L₂ + j.proc)
  else if L₂ ≤ (Real.sqrt 2 - 1) * d then
    (.m2, L₂ + j.proc)
  else
    (.m1, L₂)

private lemma alg1Step_feasible (d L₂ : ℝ) (j : Job) (hlow : j.hierarchy = .low) :
    (alg1Step d L₂ j).1 = .m1 := by
  simp [alg1Step, hlow]

private lemma alg1Step_of_low {d L₂ : ℝ} {j : Job} (hlow : j.hierarchy = .low) :
    alg1Step d L₂ j = (.m1, L₂) := by
  simp [alg1Step, hlow]

private lemma alg1Step_of_high_le_d {d L₂ : ℝ} {j : Job} (hhigh : j.hierarchy = .high)
    (h1 : L₂ + j.proc ≤ d) : alg1Step d L₂ j = (.m2, L₂ + j.proc) := by
  simp [alg1Step, hhigh, h1]

private lemma alg1Step_of_high_le_thresh {d L₂ : ℝ} {j : Job} (hhigh : j.hierarchy = .high)
    (h1 : ¬ L₂ + j.proc ≤ d) (h2 : L₂ ≤ (Real.sqrt 2 - 1) * d) :
    alg1Step d L₂ j = (.m2, L₂ + j.proc) := by
  simp [alg1Step, hhigh, h1, h2]

private lemma alg1Step_of_high_gt {d L₂ : ℝ} {j : Job} (hhigh : j.hierarchy = .high)
    (h1 : ¬ L₂ + j.proc ≤ d) (h2 : ¬ L₂ ≤ (Real.sqrt 2 - 1) * d) :
    alg1Step d L₂ j = (.m1, L₂) := by
  simp [alg1Step, hhigh, h1, h2]

/-- **Algorithm 1** for $P2 \mid GoS, online, d_j = d \mid \max(X)$. -/
noncomputable def alg1 : OnlineAlgorithm :=
  OnlineAlgorithm.ofStateMachine (fun _ ↦ (0 : ℝ)) alg1Step alg1Step_feasible

private noncomputable def runAlg1 (d L₂ : ℝ) : List Job → List Machine
  | [] => []
  | j :: js =>
    let res := alg1Step d L₂ j
    res.1 :: runAlg1 d res.2 js

private lemma alg1_assign_eq_runAlg1 (d : ℝ) (J : List Job) :
    alg1.assign d J = runAlg1 d 0 J := by
  have hgen : ∀ (initFn : ℝ → ℝ) (L : List Job),
      (OnlineAlgorithm.ofStateMachine initFn alg1Step alg1Step_feasible).assign d L =
        runAlg1 d (initFn d) L := by
    intro initFn L
    induction L generalizing initFn with
    | nil => simp [runAlg1]
    | cons j js ih =>
      simp only [OnlineAlgorithm.ofStateMachine_assign_cons, runAlg1]
      exact congrArg ((alg1Step d (initFn d) j).1 :: ·)
        (ih (fun d' ↦ (alg1Step d' (initFn d') j).2))
  exact hgen (fun _ ↦ 0) J

private lemma runAlg1_case1_bound {d L₂ : ℝ} {J : List Job} (hval : IsValidInstance d J)
    (hlt : machineLoad .m2 J (runAlg1 d L₂ J) < totalProcByHierarchy .high J) :
    (Real.sqrt 2 - 1) * d < L₂ + machineLoad .m2 J (runAlg1 d L₂ J) := by
  have hd := hval.pos_dueDate
  induction J generalizing L₂ with
  | nil => simp at hlt
  | cons j js ih =>
    have hjs_val : IsValidInstance d js :=
      (isValidInstance_iff d js).mpr
        ⟨hd, fun k hk ↦ hval.job_valid (List.mem_cons_of_mem j hk)⟩
    simp only [runAlg1, machineLoad_cons] at hlt ⊢
    cases hg : j.hierarchy
    · rw [alg1Step_of_low hg] at hlt ⊢
      rw [totalProcByHierarchy_cons_ne (by simp [hg])] at hlt
      simp only [reduceCtorEq, ↓reduceIte, zero_add] at hlt ⊢
      exact ih hjs_val hlt
    · rw [totalProcByHierarchy_cons_eq hg] at hlt
      by_cases h1 : L₂ + j.proc ≤ d
      · rw [alg1Step_of_high_le_d hg h1] at hlt ⊢
        simp only [↓reduceIte] at hlt ⊢
        have hlt' : machineLoad .m2 js (runAlg1 d (L₂ + j.proc) js) <
            totalProcByHierarchy .high js := by linarith
        linarith [ih hjs_val hlt']
      · by_cases h2 : L₂ ≤ (Real.sqrt 2 - 1) * d
        · rw [alg1Step_of_high_le_thresh hg h1 h2] at hlt ⊢
          simp only [↓reduceIte] at hlt ⊢
          have hlt' : machineLoad .m2 js (runAlg1 d (L₂ + j.proc) js) <
              totalProcByHierarchy .high js := by linarith
          linarith [ih hjs_val hlt']
        · rw [alg1Step_of_high_gt hg h1 h2]
          simp only [reduceCtorEq, ↓reduceIte, zero_add]
          push Not at h2
          have hnonneg : 0 ≤ machineLoad .m2 js (runAlg1 d L₂ js) :=
            machineLoad_nonneg .m2 hjs_val _
          linarith

private lemma runAlg1_all_m1_when_gt_d {d L₂ : ℝ} (hd : 0 < d) (hL₂ : d < L₂) (J : List Job)
    (hJ : ∀ j ∈ J, 0 ≤ j.proc) :
    machineLoad .m1 J (runAlg1 d L₂ J) = totalProc J := by
  have h1lt := one_lt_sqrt_two
  have hlt2 := sqrt_two_lt_two
  induction J with
  | nil => simp
  | cons j js ih =>
    have hj : 0 ≤ j.proc := hJ j (List.mem_cons_self ..)
    have hjs : ∀ k ∈ js, 0 ≤ k.proc := fun k hk ↦ hJ k (List.mem_cons_of_mem j hk)
    simp only [runAlg1, machineLoad_cons, totalProc_cons]
    cases hg : j.hierarchy
    · rw [alg1Step_of_low hg]
      simp only [↓reduceIte, ih hjs]
    · have hnot1 : ¬ L₂ + j.proc ≤ d := by linarith
      have hnot2 : ¬ L₂ ≤ (Real.sqrt 2 - 1) * d := by nlinarith
      rw [alg1Step_of_high_gt hg hnot1 hnot2]
      simp only [↓reduceIte, ih hjs]

private lemma runAlg1_case2_bound {d L₂ : ℝ} {J : List Job} (hval : IsValidInstance d J)
    (hL₂_nonneg : 0 ≤ L₂) (hL₂_le : L₂ ≤ d)
    (hgt : d < L₂ + machineLoad .m2 J (runAlg1 d L₂ J)) :
    L₂ + totalProc J ≤ machineLoad .m1 J (runAlg1 d L₂ J) + Real.sqrt 2 * d := by
  have hd := hval.pos_dueDate
  have h1lt := one_lt_sqrt_two
  induction J generalizing L₂ with
  | nil =>
    simp at hgt
    linarith
  | cons j js ih =>
    have hj := (Job.isValid_iff d j).mp (hval.job_valid (List.mem_cons_self ..))
    have hjs_val : IsValidInstance d js :=
      (isValidInstance_iff d js).mpr
        ⟨hd, fun k hk ↦ hval.job_valid (List.mem_cons_of_mem j hk)⟩
    have hjs_nonneg : ∀ k ∈ js, 0 ≤ k.proc :=
      fun k hk ↦ ((Job.isValid_iff d k).mp (hjs_val.job_valid hk)).1
    simp only [runAlg1, machineLoad_cons, totalProc_cons] at hgt ⊢
    cases hg : j.hierarchy
    · rw [alg1Step_of_low hg] at hgt ⊢
      simp only [↓reduceIte, reduceCtorEq, zero_add] at hgt ⊢
      linarith [ih hjs_val hL₂_nonneg hL₂_le hgt]
    · by_cases h1 : L₂ + j.proc ≤ d
      · rw [alg1Step_of_high_le_d hg h1] at hgt ⊢
        simp only [reduceCtorEq, ↓reduceIte, zero_add] at hgt ⊢
        have hgt' : d < (L₂ + j.proc) + machineLoad .m2 js (runAlg1 d (L₂ + j.proc) js) := by
          linarith
        linarith [ih hjs_val (by linarith [hj.1]) h1 hgt']
      · by_cases h2 : L₂ ≤ (Real.sqrt 2 - 1) * d
        · rw [alg1Step_of_high_le_thresh hg h1 h2] at hgt ⊢
          simp only [reduceCtorEq, ↓reduceIte, zero_add] at hgt ⊢
          push Not at h1
          have hm1_rest : machineLoad .m1 js (runAlg1 d (L₂ + j.proc) js) = totalProc js :=
            runAlg1_all_m1_when_gt_d hd h1 js hjs_nonneg
          rw [hm1_rest]
          nlinarith [hj.2]
        · rw [alg1Step_of_high_gt hg h1 h2] at hgt ⊢
          simp only [↓reduceIte, reduceCtorEq, zero_add] at hgt ⊢
          linarith [ih hjs_val hL₂_nonneg hL₂_le hgt]

/-- **Theorem 3**: The competitive ratio of Algorithm 1 is at most $\sqrt{2}$. -/
theorem theorem3_alg1_competitive_ratio :
    HasCompetitiveRatioAtMost alg1 (Real.sqrt 2) := by
  rw [hasCompetitiveRatioAtMost_iff]
  intro d J hval
  have hd := hval.pos_dueDate
  have h1lt := one_lt_sqrt_two
  refine competitiveRatio_reduction_of_schedule hval (alg1.feasible d J) h1lt.le ⟨?_, ?_⟩
  · rintro ⟨h1gt, h2lt, h2ltT2⟩
    rw [alg1_assign_eq_runAlg1] at h1gt h2lt h2ltT2 ⊢
    have hL2_gt : (Real.sqrt 2 - 1) * d < machineLoad .m2 J (runAlg1 d 0 J) := by
      have := runAlg1_case1_bound hval h2ltT2
      linarith
    have hopt : optEarlyWork d J ≤ 2 * d :=
      (lemma1_optEarlyWork_le_min d J).trans (min_le_right _ _)
    have hew : earlyWork d J (runAlg1 d 0 J) = d + machineLoad .m2 J (runAlg1 d 0 J) :=
      earlyWork_eq_d_add_m2_of_lt h1gt.le h2lt.le
    rw [hew]
    have htwo : 2 * d = Real.sqrt 2 * (d + (Real.sqrt 2 - 1) * d) := by
      have hsq := sqrt_two_sq
      nlinarith
    nlinarith
  · rintro ⟨h2gt, h1lt_d⟩
    rw [alg1_assign_eq_runAlg1] at h2gt h1lt_d ⊢
    have hL2_gt : d < 0 + machineLoad .m2 J (runAlg1 d 0 J) := by linarith
    have hT_bound : totalProc J ≤ machineLoad .m1 J (runAlg1 d 0 J) + Real.sqrt 2 * d := by
      linarith [runAlg1_case2_bound hval le_rfl hd.le hL2_gt]
    have hopt : optEarlyWork d J ≤ totalProc J :=
      (lemma1_optEarlyWork_le_min d J).trans (min_le_left _ _)
    have hew : earlyWork d J (runAlg1 d 0 J) = d + machineLoad .m1 J (runAlg1 d 0 J) :=
      earlyWork_eq_d_add_m1_of_lt h1lt_d.le h2gt.le
    have hm1_nonneg : 0 ≤ machineLoad .m1 J (runAlg1 d 0 J) :=
      machineLoad_nonneg .m1 hval _
    rw [hew]
    nlinarith

/-- Quotient form of **Theorem 3**: whenever $T > 0$,
$C^{OPT}(d, J) / C^{alg_1}(d, J) \le \sqrt{2}$. -/
theorem theorem3_alg1_competitive_ratio_div {d : ℝ} {J : List Job} (hval : IsValidInstance d J)
    (hT : 0 < totalProc J) :
    optEarlyWork d J / earlyWork d J (alg1.assign d J) ≤ Real.sqrt 2 := by
  have h1lt := one_lt_sqrt_two
  have hmult := (hasCompetitiveRatioAtMost_iff alg1 (Real.sqrt 2)).mp
    theorem3_alg1_competitive_ratio d J hval
  have hopt_pos : 0 < optEarlyWork d J := by
    have hfeas := isFeasibleSchedule_all_m1 J
    have hm1 : machineLoad .m1 J (List.replicate J.length .m1) = totalProc J := by
      have hm2 := machineLoad_m1_add_machineLoad_m2 (J := J)
        (σ := List.replicate J.length .m1) List.length_replicate
      have hm2_zero : ∀ L : List Job, machineLoad .m2 L (List.replicate L.length .m1) = 0 := by
        intro L
        induction L with
        | nil => simp
        | cons j js ih =>
          simp only [List.length_cons, List.replicate_succ, machineLoad_cons,
            reduceCtorEq, ↓reduceIte, zero_add, ih]
      linarith [hm2_zero J]
    have hew_all : 0 < earlyWork d J (List.replicate J.length .m1) := by
      rw [earlyWork_def, hm1]
      have hmin : 0 < min (totalProc J) d := lt_min hT hval.pos_dueDate
      have hm2_nonneg : 0 ≤ min (machineLoad .m2 J (List.replicate J.length .m1)) d :=
        le_min (machineLoad_nonneg .m2 hval _) hval.pos_dueDate.le
      linarith
    exact lt_of_lt_of_le hew_all (earlyWork_le_optEarlyWork hfeas)
  have hew_pos : 0 < earlyWork d J (alg1.assign d J) := by
    have hew_nonneg := earlyWork_nonneg hval (alg1.assign d J)
    by_contra hle
    push Not at hle
    have heq0 : earlyWork d J (alg1.assign d J) = 0 := le_antisymm hle hew_nonneg
    rw [heq0, mul_zero] at hmult
    linarith
  rw [div_le_iff₀ hew_pos]
  exact hmult

/-- Non-vacuity witness for **Algorithm 1**: on $d = 1$ and
$J = [(1/2, 2), (1, 2), (1, 1)]$, Algorithm 1 achieves $C^{alg_1} = 3/2$ while $C^{OPT} = 2$. -/
theorem alg1_tightness_witness :
    ∃ (d : ℝ) (J : List Job),
      IsValidInstance d J ∧
      earlyWork d J (alg1.assign d J) = 3 / 2 ∧
      optEarlyWork d J = 2 := by
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by
    have hsq : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
      rw [sqrt_two_sq]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  let j₁ : Job := ⟨1 / 2, .high⟩
  let j₂ : Job := ⟨1, .high⟩
  let j₃ : Job := ⟨1, .low⟩
  let J : List Job := [j₁, j₂, j₃]
  have hval : IsValidInstance 1 J := valid_inst_one_of_bounds fun j hj ↦ by
    simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> constructor <;> dsimp [j₁, j₂, j₃] <;> norm_num
  have hass : alg1.assign 1 J = [.m2, .m1, .m1] := by
    rw [alg1_assign_eq_runAlg1]
    have hle1 : (0 : ℝ) + j₁.proc ≤ 1 := by dsimp [j₁]; norm_num
    have hnot1 : ¬ (0 + j₁.proc) + j₂.proc ≤ 1 := by dsimp [j₁, j₂]; norm_num
    have hnot2 : ¬ (0 + j₁.proc) ≤ (Real.sqrt 2 - 1) * 1 := by dsimp [j₁]; linarith
    simp only [J, runAlg1, alg1Step_of_high_le_d (by simp [j₁] : j₁.hierarchy = .high) hle1,
      alg1Step_of_high_gt (by simp [j₂] : j₂.hierarchy = .high) hnot1 hnot2,
      alg1Step_of_low (by simp [j₃] : j₃.hierarchy = .low)]
  have hew : earlyWork 1 J (alg1.assign 1 J) = 3 / 2 := by
    rw [hass, earlyWork_def]
    simp only [J, j₁, j₂, j₃, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
      ↓reduceIte, add_zero, zero_add]
    rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 1 + 1),
      min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    norm_num
  have hopt : optEarlyWork 1 J = 2 := by
    apply le_antisymm
    · have h1 := lemma1_optEarlyWork_le_min 1 J
      have h2 : min (totalProc J) (2 * (1 : ℝ)) ≤ 2 :=
        (min_le_right _ _).trans (by norm_num)
      exact h1.trans h2
    · have hfeas_opt : IsFeasibleSchedule J [.m2, .m2, .m1] :=
        isFeasibleSchedule_cons (by simp [j₁])
          (isFeasibleSchedule_cons (by simp [j₂])
            (isFeasibleSchedule_cons (by simp [j₃]) isFeasibleSchedule_nil))
      have hcand : earlyWork 1 J [.m2, .m2, .m1] = 2 := by
        rw [earlyWork_def]
        simp only [J, j₁, j₂, j₃, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
          ↓reduceIte, add_zero, zero_add]
        rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 1),
          min_eq_right (by norm_num : (1 : ℝ) ≤ 1 / 2 + 1)]
        norm_num
      linarith [earlyWork_le_optEarlyWork (d := 1) hfeas_opt]
  exact ⟨1, J, hval, hew, hopt⟩

end Papers.arxiv_2209_08704
