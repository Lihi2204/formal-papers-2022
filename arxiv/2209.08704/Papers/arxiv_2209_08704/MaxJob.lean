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
# Semi-Online Scheduling with Largest Processing Time Known (Section 5)

Formalizes Section 5 (`main.tex`, lines 403–593) for the
semi-online problems $P2 \mid GoS, online, d_j = d, \Delta \mid \max(X)$ with
$\Delta \in \{p_{\max}, p_{\max, 1}, p_{\max, 2}\}$:
- **General $p_{\max}$ lower bound** (`section5_maxProc_witness` and
  `section5_maxProc_lower_bound`): knowing only the largest processing time $p_{\max}$ does not
  improve upon the pure online lower bound $\sqrt{2}$.
- **Theorem 6** (`theorem6_maxLow_witness` and `theorem6_maxLow_lower_bound`): every
  deterministic semi-online algorithm for $P2 \mid GoS, online, d_j = d, p_{\max, 1} \mid \max(X)$
  has competitive ratio at least $6 / 5$.
- **Algorithm 3 & Theorem 7** (`alg3`, `theorem7_alg3_competitive_ratio`,
  `theorem7_alg3_competitive_ratio_div`, `alg3_tightness_witness`): assigns high-hierarchy jobs to
  $M_2$ whenever $L_2^{j-1} < 2d / 3$, achieving the tight competitive ratio $6 / 5$.
- **Theorem 8** (`theorem8_maxHigh_witness` and `theorem8_maxHigh_lower_bound`): every
  deterministic semi-online algorithm for $P2 \mid GoS, online, d_j = d, p_{\max, 2} \mid \max(X)$
  has competitive ratio at least $\sqrt{5} - 1$.
- **Algorithm 4 & Theorem 9** (`alg4`, `theorem9_alg4_competitive_ratio`,
  `theorem9_alg4_competitive_ratio_div`, `alg4_tightness_witness`): reserves $M_2$ for the first
  longest job of hierarchy 2 and maintains $L_2 \le (\sqrt{5} - 1)d$, achieving the tight
  competitive ratio $\sqrt{5} - 1$.

## Main declarations

- `section5_maxProc_witness`, `section5_maxProc_lower_bound`
- `theorem6_maxLow_witness`, `theorem6_maxLow_lower_bound`
- `alg3Step`, `alg3`, `theorem7_alg3_competitive_ratio`,
  `theorem7_alg3_competitive_ratio_div`, `alg3_tightness_witness`
- `theorem8_maxHigh_witness`, `theorem8_maxHigh_lower_bound`
- `alg4Step`, `alg4`, `theorem9_alg4_competitive_ratio`,
  `theorem9_alg4_competitive_ratio_div`, `alg4_tightness_witness`

## Source correspondence

Corresponds to `main.tex`:
- Section 5 general $p_{\max}$ remark (line 406): `section5_maxProc_witness`,
  `section5_maxProc_lower_bound`.
- Theorem 6 (lines 419–437): `theorem6_maxLow_witness`, `theorem6_maxLow_lower_bound`.
- Algorithm 3 (lines 439–457): `alg3Step`, `alg3`.
- Theorem 7 (lines 459–500): `theorem7_alg3_competitive_ratio`,
  `theorem7_alg3_competitive_ratio_div`, `alg3_tightness_witness`.
- Theorem 8 (lines 510–518): `theorem8_maxHigh_witness`, `theorem8_maxHigh_lower_bound`.
- Algorithm 4 (lines 520–545): `alg4Step`, `alg4`.
- Theorem 9 (lines 547–591): `theorem9_alg4_competitive_ratio`,
  `theorem9_alg4_competitive_ratio_div`, `alg4_tightness_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_08704

/-! ### Auxiliary arithmetic and instance/feasibility helpers -/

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

private lemma sqrt_five_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

private lemma two_lt_sqrt_five : (2 : ℝ) < Real.sqrt 5 := by
  have hsq : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by
    rw [sqrt_five_sq]
    norm_num
  nlinarith [Real.sqrt_nonneg 5]

private lemma sqrt_five_lt_three : Real.sqrt 5 < 3 := by
  have hsq : Real.sqrt 5 ^ 2 < 3 ^ 2 := by
    rw [sqrt_five_sq]
    norm_num
  nlinarith [Real.sqrt_nonneg 5]

private lemma mkValidInstance {d : ℝ} {J : List Job} (hd : 0 < d)
    (hJ : ∀ j ∈ J, 0 ≤ j.proc ∧ j.proc ≤ d) : IsValidInstance d J :=
  (isValidInstance_iff d J).mpr ⟨hd, fun j hj ↦ (Job.isValid_iff d j).mpr (hJ j hj)⟩

private lemma job_proc_nonneg {d : ℝ} {J : List Job} (h : IsValidInstance d J) {j : Job}
    (hj : j ∈ J) : 0 ≤ j.proc :=
  ((Job.isValid_iff d j).mp (h.job_valid hj)).1

private lemma feas_length {J : List Job} {σ : List Machine} (h : IsFeasibleSchedule J σ) :
    σ.length = J.length :=
  ((isFeasibleSchedule_iff J σ).mp h).1

private lemma feas_low {J : List Job} {σ : List Machine} (h : IsFeasibleSchedule J σ)
    (k : ℕ) (hkJ : k < J.length) (hkσ : k < σ.length) (hlow : (J[k]).hierarchy = .low) :
    σ[k] = .m1 :=
  ((isFeasibleSchedule_iff J σ).mp h).2 k hkJ hkσ hlow

private lemma machineLoad_nonneg_of_proc_nonneg (m : Machine) {J : List Job}
    (hJ : ∀ j ∈ J, 0 ≤ j.proc) (σ : List Machine) : 0 ≤ machineLoad m J σ := by
  induction J generalizing σ with
  | nil => simp
  | cons j js ih =>
    cases σ with
    | nil => simp
    | cons s ss =>
      rw [machineLoad_cons]
      have hj : 0 ≤ j.proc := hJ j (List.mem_cons_self ..)
      have hjs : ∀ k ∈ js, 0 ≤ k.proc := fun k hk ↦ hJ k (List.mem_cons_of_mem j hk)
      have hterm : 0 ≤ (if s = m then j.proc else 0) := by
        split_ifs <;> linarith
      exact add_nonneg hterm (ih hjs ss)

/-! ### Non-anticipativity and feasibility helpers for adversary prefixes -/

private lemma max_one_assign_eq (alg : SemiOnlineMaxAlgorithm) (d pmax : ℝ) (j₁ : Job) :
    ∃ s₁ : Machine, alg.assign d pmax [j₁] = [s₁] := by
  have hlen : (alg.assign d pmax [j₁]).length = 1 := feas_length (alg.feasible d pmax [j₁])
  cases h : alg.assign d pmax [j₁] with
  | nil => simp [h] at hlen
  | cons s₁ rest =>
    cases rest with
    | nil => exact ⟨s₁, rfl⟩
    | cons _ _ => simp [h] at hlen

private lemma max_two_assign_eq (alg : SemiOnlineMaxAlgorithm) (d pmax : ℝ) (j₁ j₂ : Job)
    {s₁ : Machine} (h1 : alg.assign d pmax [j₁] = [s₁]) :
    ∃ s₂ : Machine, alg.assign d pmax [j₁, j₂] = [s₁, s₂] := by
  have hlen : (alg.assign d pmax [j₁, j₂]).length = 2 :=
    feas_length (alg.feasible d pmax [j₁, j₂])
  have htake : (alg.assign d pmax [j₁, j₂]).take 1 = [s₁] := by
    simpa [h1] using alg.nonanticipative d pmax [j₁] [j₂]
  cases h : alg.assign d pmax [j₁, j₂] with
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

private lemma max_two_assign_low_second (alg : SemiOnlineMaxAlgorithm) (d pmax : ℝ) (j₁ j₂ : Job)
    (hlow : j₂.hierarchy = .low) {s₁ : Machine} (h1 : alg.assign d pmax [j₁] = [s₁]) :
    alg.assign d pmax [j₁, j₂] = [s₁, .m1] := by
  obtain ⟨s₂, hs₂⟩ := max_two_assign_eq alg d pmax j₁ j₂ h1
  have hfeas := alg.feasible d pmax [j₁, j₂]
  have hs₂_eq : s₂ = .m1 := by
    have := feas_low hfeas 1 (by simp) (by simp [hs₂]) (by simpa using hlow)
    simpa [hs₂] using this
  simpa [hs₂_eq] using hs₂

private lemma max_three_assign_low_last (alg : SemiOnlineMaxAlgorithm) (d pmax : ℝ)
    (j₁ j₂ j₃ : Job) (hlow : j₃.hierarchy = .low) {s₁ s₂ : Machine}
    (h12 : alg.assign d pmax [j₁, j₂] = [s₁, s₂]) :
    alg.assign d pmax [j₁, j₂, j₃] = [s₁, s₂, .m1] := by
  have hfeas := alg.feasible d pmax [j₁, j₂, j₃]
  have hlen : (alg.assign d pmax [j₁, j₂, j₃]).length = 3 := feas_length hfeas
  have htake : (alg.assign d pmax [j₁, j₂, j₃]).take 2 = [s₁, s₂] := by
    simpa [h12] using alg.nonanticipative d pmax [j₁, j₂] [j₃]
  cases h : alg.assign d pmax [j₁, j₂, j₃] with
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
            have := feas_low hfeas 2 (by simp) (by simp [h]) (by simpa using hlow)
            simpa [h] using this
          simp [htake.1, htake.2, hc]
        | cons _ _ => simp [h] at hlen

private lemma maxH_one_assign_eq (alg : SemiOnlineMaxHierarchyAlgorithm) (d pmax : ℝ)
    (j₁ : Job) : ∃ s₁ : Machine, alg.assign d pmax [j₁] = [s₁] := by
  have hlen : (alg.assign d pmax [j₁]).length = 1 := feas_length (alg.feasible d pmax [j₁])
  cases h : alg.assign d pmax [j₁] with
  | nil => simp [h] at hlen
  | cons s₁ rest =>
    cases rest with
    | nil => exact ⟨s₁, rfl⟩
    | cons _ _ => simp [h] at hlen

private lemma maxH_two_assign_eq (alg : SemiOnlineMaxHierarchyAlgorithm) (d pmax : ℝ)
    (j₁ j₂ : Job) {s₁ : Machine} (h1 : alg.assign d pmax [j₁] = [s₁]) :
    ∃ s₂ : Machine, alg.assign d pmax [j₁, j₂] = [s₁, s₂] := by
  have hlen : (alg.assign d pmax [j₁, j₂]).length = 2 :=
    feas_length (alg.feasible d pmax [j₁, j₂])
  have htake : (alg.assign d pmax [j₁, j₂]).take 1 = [s₁] := by
    simpa [h1] using alg.nonanticipative d pmax [j₁] [j₂]
  cases h : alg.assign d pmax [j₁, j₂] with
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

private lemma maxH_three_assign_eq (alg : SemiOnlineMaxHierarchyAlgorithm) (d pmax : ℝ)
    (j₁ j₂ j₃ : Job) {s₁ s₂ : Machine} (h12 : alg.assign d pmax [j₁, j₂] = [s₁, s₂]) :
    ∃ s₃ : Machine, alg.assign d pmax [j₁, j₂, j₃] = [s₁, s₂, s₃] := by
  have hlen : (alg.assign d pmax [j₁, j₂, j₃]).length = 3 :=
    feas_length (alg.feasible d pmax [j₁, j₂, j₃])
  have htake : (alg.assign d pmax [j₁, j₂, j₃]).take 2 = [s₁, s₂] := by
    simpa [h12] using alg.nonanticipative d pmax [j₁, j₂] [j₃]
  cases h : alg.assign d pmax [j₁, j₂, j₃] with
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
          exact ⟨c, by simp [htake]⟩
        | cons _ _ => simp [h] at hlen

private lemma maxH_four_assign_eq (alg : SemiOnlineMaxHierarchyAlgorithm) (d pmax : ℝ)
    (j₁ j₂ j₃ j₄ : Job) {s₁ s₂ s₃ : Machine}
    (h123 : alg.assign d pmax [j₁, j₂, j₃] = [s₁, s₂, s₃]) :
    ∃ s₄ : Machine, alg.assign d pmax [j₁, j₂, j₃, j₄] = [s₁, s₂, s₃, s₄] := by
  have hlen : (alg.assign d pmax [j₁, j₂, j₃, j₄]).length = 4 :=
    feas_length (alg.feasible d pmax [j₁, j₂, j₃, j₄])
  have htake : (alg.assign d pmax [j₁, j₂, j₃, j₄]).take 3 = [s₁, s₂, s₃] := by
    simpa [h123] using alg.nonanticipative d pmax [j₁, j₂, j₃] [j₄]
  cases h : alg.assign d pmax [j₁, j₂, j₃, j₄] with
  | nil => simp [h] at hlen
  | cons a rest =>
    cases rest with
    | nil => simp [h] at hlen
    | cons b rest₂ =>
      cases rest₂ with
      | nil => simp [h] at hlen
      | cons c rest₃ =>
        cases rest₃ with
        | nil => simp [h] at hlen
        | cons e rest₄ =>
          cases rest₄ with
          | nil =>
            simp only [h, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at htake
            exact ⟨e, by simp [htake]⟩
          | cons _ _ => simp [h] at hlen

private lemma maxH_assign_append_low (alg : SemiOnlineMaxHierarchyAlgorithm) (d pmax : ℝ)
    (J₁ J₂ : List Job) (σ₁ : List Machine) (h1 : alg.assign d pmax J₁ = σ₁)
    (hlow : ∀ j ∈ J₂, j.hierarchy = .low) :
    alg.assign d pmax (J₁ ++ J₂) = σ₁ ++ List.replicate J₂.length .m1 := by
  have hfeas := alg.feasible d pmax (J₁ ++ J₂)
  have hlen : (alg.assign d pmax (J₁ ++ J₂)).length = J₁.length + J₂.length := by
    simpa using feas_length hfeas
  have htake : (alg.assign d pmax (J₁ ++ J₂)).take J₁.length = σ₁ := by
    simpa [h1] using alg.nonanticipative d pmax J₁ J₂
  have hlen1 : σ₁.length = J₁.length := by
    rw [← h1]
    exact feas_length (alg.feasible d pmax J₁)
  apply List.ext_getElem (by simp [hlen, hlen1])
  intro k hk1 hk2
  by_cases hlt : k < J₁.length
  · have hlt' : k < σ₁.length := hlen1 ▸ hlt
    rw [List.getElem_append_left hlt']
    have hk_take : k < ((alg.assign d pmax (J₁ ++ J₂)).take J₁.length).length := by
      rw [htake]; exact hlt'
    have hget := List.getElem_take (xs := alg.assign d pmax (J₁ ++ J₂)) (i := k) (j := J₁.length)
      (h := hk_take)
    simp only [htake] at hget
    exact hget.symm
  · have hge : J₁.length ≤ k := Nat.le_of_not_lt hlt
    have hge' : σ₁.length ≤ k := hlen1 ▸ hge
    rw [List.getElem_append_right hge', List.getElem_replicate]
    have hkJ : k < (J₁ ++ J₂).length := by simp; omega
    have hjob_low : ((J₁ ++ J₂)[k]).hierarchy = .low := by
      rw [List.getElem_append_right hge]
      exact hlow _ (List.getElem_mem _)
    exact feas_low hfeas k hkJ hk1 hjob_low

/-! ### Section 5 remark: general $p_{\max}$ lower bound ($\sqrt{2}$) -/

private lemma valid_max_inst_one {J : List Job}
    (hJ : ∀ j ∈ J, 0 ≤ j.proc ∧ j.proc ≤ 1) (hex : ∃ j ∈ J, j.proc = 1) :
    IsValidMaxInstance 1 1 J := by
  rw [isValidMaxInstance_iff]
  exact ⟨mkValidInstance (by norm_num) hJ, le_rfl, fun j hj ↦ (hJ j hj).2, hex⟩

/-- **Section 5 lower-bound witness** (`main.tex`, line 406):
for any semi-online algorithm `alg` knowing $p_{\max}$, there exists a valid instance with
$d = p_{\max} = 1$ on which $C^{OPT} / C^{alg} \ge \sqrt{2}$. -/
theorem section5_maxProc_witness (alg : SemiOnlineMaxAlgorithm) :
    ∃ (d pmax : ℝ) (J : List Job),
      IsValidMaxInstance d pmax J ∧ 0 < earlyWork d J (alg.assign d pmax J) ∧
      Real.sqrt 2 ≤ optEarlyWork d J / earlyWork d J (alg.assign d pmax J) := by
  have h1lt := one_lt_sqrt_two
  have hlt2 := sqrt_two_lt_two
  let j₁ : Job := ⟨Real.sqrt 2 - 1, .high⟩
  obtain ⟨s₁, hs₁⟩ := max_one_assign_eq alg 1 1 j₁
  cases s₁ with
  | m1 =>
    let j₂ : Job := ⟨1, .low⟩
    let J : List Job := [j₁, j₂]
    have hass : alg.assign 1 1 J = [.m1, .m1] :=
      max_two_assign_low_second alg 1 1 j₁ j₂ rfl hs₁
    have hew : earlyWork 1 J (alg.assign 1 1 J) = 1 := by
      rw [hass, earlyWork_def]
      simp only [J, j₁, j₂, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
        ↓reduceIte, add_zero]
      rw [min_eq_right (by linarith : (1 : ℝ) ≤ Real.sqrt 2 - 1 + 1),
        min_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
      ring
    refine ⟨1, 1, J, valid_max_inst_one (fun j hj ↦ ?_) ⟨j₂, by simp [J], rfl⟩,
      by linarith, ?_⟩
    · simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> constructor <;> dsimp [j₁, j₂] <;> linarith
    · have hfeas_opt : IsFeasibleSchedule J [.m2, .m1] :=
        isFeasibleSchedule_cons (by simp [j₁])
          (isFeasibleSchedule_cons (by simp [j₂]) isFeasibleSchedule_nil)
      have hcand : earlyWork 1 J [.m2, .m1] = Real.sqrt 2 := by
        rw [earlyWork_def]
        simp only [J, j₁, j₂, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
          ↓reduceIte, add_zero, zero_add]
        rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 1),
          min_eq_left (by linarith : Real.sqrt 2 - 1 ≤ 1)]
        ring
      have hopt_ge : Real.sqrt 2 ≤ optEarlyWork 1 J := by
        linarith [earlyWork_le_optEarlyWork (d := 1) hfeas_opt]
      rw [hew, div_one]
      exact hopt_ge
  | m2 =>
    let j₂ : Job := ⟨1, .high⟩
    obtain ⟨s₂, hs₂⟩ := max_two_assign_eq alg 1 1 j₁ j₂ hs₁
    cases s₂ with
    | m2 =>
      let J : List Job := [j₁, j₂]
      have hew : earlyWork 1 J (alg.assign 1 1 J) = 1 := by
        rw [hs₂, earlyWork_def]
        simp only [J, j₁, j₂, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
          ↓reduceIte, add_zero]
        rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 1),
          min_eq_right (by linarith : (1 : ℝ) ≤ Real.sqrt 2 - 1 + 1)]
        ring
      refine ⟨1, 1, J, valid_max_inst_one (fun j hj ↦ ?_) ⟨j₂, by simp [J], rfl⟩,
        by linarith, ?_⟩
      · simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> constructor <;> dsimp [j₁, j₂] <;> linarith
      · have hfeas_opt : IsFeasibleSchedule J [.m2, .m1] :=
          isFeasibleSchedule_cons (by simp [j₁])
            (isFeasibleSchedule_cons (by simp [j₂]) isFeasibleSchedule_nil)
        have hcand : earlyWork 1 J [.m2, .m1] = Real.sqrt 2 := by
          rw [earlyWork_def]
          simp only [J, j₁, j₂, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
            ↓reduceIte, add_zero, zero_add]
          rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 1),
            min_eq_left (by linarith : Real.sqrt 2 - 1 ≤ 1)]
          ring
        have hopt_ge : Real.sqrt 2 ≤ optEarlyWork 1 J := by
          linarith [earlyWork_le_optEarlyWork (d := 1) hfeas_opt]
        rw [hew, div_one]
        exact hopt_ge
    | m1 =>
      let j₃ : Job := ⟨1, .low⟩
      let J : List Job := [j₁, j₂, j₃]
      have hass : alg.assign 1 1 J = [.m2, .m1, .m1] :=
        max_three_assign_low_last alg 1 1 j₁ j₂ j₃ rfl hs₂
      have hew : earlyWork 1 J (alg.assign 1 1 J) = Real.sqrt 2 := by
        rw [hass, earlyWork_def]
        simp only [J, j₁, j₂, j₃, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
          ↓reduceIte, add_zero, zero_add]
        rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 1 + 1),
          min_eq_left (by linarith : Real.sqrt 2 - 1 ≤ 1)]
        ring
      refine ⟨1, 1, J, valid_max_inst_one (fun j hj ↦ ?_) ⟨j₂, by simp [J], rfl⟩,
        by linarith, ?_⟩
      · simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> constructor <;> dsimp [j₁, j₂, j₃] <;> linarith
      · have hfeas_opt : IsFeasibleSchedule J [.m2, .m2, .m1] :=
          isFeasibleSchedule_cons (by simp [j₁])
            (isFeasibleSchedule_cons (by simp [j₂])
              (isFeasibleSchedule_cons (by simp [j₃]) isFeasibleSchedule_nil))
        have hcand : earlyWork 1 J [.m2, .m2, .m1] = 2 := by
          rw [earlyWork_def]
          simp only [J, j₁, j₂, j₃, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
            ↓reduceIte, add_zero, zero_add]
          rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 1),
            min_eq_right (by linarith : (1 : ℝ) ≤ Real.sqrt 2 - 1 + 1)]
          norm_num
        have hopt_ge : (2 : ℝ) ≤ optEarlyWork 1 J := by
          linarith [earlyWork_le_optEarlyWork (d := 1) hfeas_opt]
        rw [hew, le_div_iff₀ (by linarith)]
        nlinarith [sqrt_two_sq]

/-- **Section 5 lower bound** (`main.tex`, line 406): any
semi-online algorithm knowing only $p_{\max}$ has competitive ratio at least $\sqrt{2}$. -/
theorem section5_maxProc_lower_bound (alg : SemiOnlineMaxAlgorithm) (r : ℝ)
    (hr : ∀ d pmax J, IsValidMaxInstance d pmax J →
      optEarlyWork d J ≤ r * earlyWork d J (alg.assign d pmax J)) :
    Real.sqrt 2 ≤ r := by
  obtain ⟨d, pmax, J, hval, hew_pos, hdiv⟩ := section5_maxProc_witness alg
  have hbound := hr d pmax J hval
  rw [le_div_iff₀ hew_pos] at hdiv
  nlinarith

/-! ### Section 5.1: Longest job with low hierarchy ($\Delta = p_{\max, 1}$) -/

private lemma valid_maxLow_two_thirds {J : List Job}
    (hJ : ∀ j ∈ J, 0 ≤ j.proc ∧ j.proc ≤ 2 / 3)
    (hex : ∃ j ∈ J, j.hierarchy = .low ∧ j.proc = 2 / 3) :
    IsValidMaxHierarchyInstance .low 1 (2 / 3) J := by
  rw [isValidMaxHierarchyInstance_iff]
  exact ⟨mkValidInstance (by norm_num) (fun j hj ↦ ⟨(hJ j hj).1, by linarith [(hJ j hj).2]⟩),
    by norm_num, fun j hj ↦ (hJ j hj).2, hex⟩

/-- **Theorem 6** (adversary witness): for any semi-online algorithm `alg` for
$P2 \mid GoS, online, d_j = d, p_{\max, 1} \mid \max(X)$, there exists a valid instance with
$d = 1$ and $p_{\max, 1} = 2 / 3$ achieving $C^{OPT} / C^{alg} \ge 6 / 5$. -/
theorem theorem6_maxLow_witness (alg : SemiOnlineMaxHierarchyAlgorithm) :
    ∃ (d pmax : ℝ) (J : List Job),
      IsValidMaxHierarchyInstance .low d pmax J ∧ 0 < earlyWork d J (alg.assign d pmax J) ∧
      (6 / 5 : ℝ) ≤ optEarlyWork d J / earlyWork d J (alg.assign d pmax J) := by
  let j₁ : Job := ⟨2 / 3, .low⟩
  let j₂ : Job := ⟨1 / 3, .high⟩
  have h1 : alg.assign 1 (2 / 3) [j₁] = [.m1] := by
    obtain ⟨s₁, hs₁⟩ := maxH_one_assign_eq alg 1 (2 / 3) j₁
    have hs₁_eq : s₁ = .m1 := by
      have := feas_low (alg.feasible 1 (2 / 3) [j₁]) 0 (by simp) (by simp [hs₁]) rfl
      simpa [hs₁] using this
    simpa [hs₁_eq] using hs₁
  obtain ⟨s₂, hs₂⟩ := maxH_two_assign_eq alg 1 (2 / 3) j₁ j₂ h1
  cases s₂ with
  | m1 =>
    let j₃ : Job := ⟨2 / 3, .low⟩
    let J : List Job := [j₁, j₂, j₃]
    have hass : alg.assign 1 (2 / 3) J = [.m1, .m1, .m1] := by
      simpa [J] using maxH_assign_append_low alg 1 (2 / 3) [j₁, j₂] [j₃] [.m1, .m1] hs₂
        (by simp [j₃])
    have hew : earlyWork 1 J (alg.assign 1 (2 / 3) J) = 1 := by
      rw [hass, earlyWork_def]
      simp only [J, j₁, j₂, j₃, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
        ↓reduceIte, add_zero]
      rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 2 / 3 + (1 / 3 + 2 / 3)),
        min_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
      norm_num
    refine ⟨1, 2 / 3, J,
      valid_maxLow_two_thirds (fun j hj ↦ ?_) ⟨j₁, List.mem_cons_self .., rfl, rfl⟩,
      by linarith, ?_⟩
    · simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl <;> constructor <;> dsimp [j₁, j₂, j₃] <;> norm_num
    · have hfeas_opt : IsFeasibleSchedule J [.m1, .m2, .m1] :=
        isFeasibleSchedule_cons (by simp [j₁])
          (isFeasibleSchedule_cons (by simp [j₂])
            (isFeasibleSchedule_cons (by simp [j₃]) isFeasibleSchedule_nil))
      have hcand : earlyWork 1 J [.m1, .m2, .m1] = 4 / 3 := by
        rw [earlyWork_def]
        simp only [J, j₁, j₂, j₃, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
          ↓reduceIte, add_zero, zero_add]
        rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 2 / 3 + 2 / 3),
          min_eq_left (by norm_num : (1 / 3 : ℝ) ≤ 1)]
        norm_num
      have hopt_ge : (4 / 3 : ℝ) ≤ optEarlyWork 1 J := by
        linarith [earlyWork_le_optEarlyWork (d := 1) hfeas_opt]
      rw [hew, div_one]
      linarith
  | m2 =>
    let j₃ : Job := ⟨1 / 3, .high⟩
    obtain ⟨s₃, hs₃⟩ := maxH_three_assign_eq alg 1 (2 / 3) j₁ j₂ j₃ hs₂
    cases s₃ with
    | m1 =>
      let j₄ : Job := ⟨2 / 3, .low⟩
      let J : List Job := [j₁, j₂, j₃, j₄]
      have hass : alg.assign 1 (2 / 3) J = [.m1, .m2, .m1, .m1] := by
        simpa [J] using maxH_assign_append_low alg 1 (2 / 3) [j₁, j₂, j₃] [j₄] [.m1, .m2, .m1]
          hs₃ (by simp [j₄])
      have hew : earlyWork 1 J (alg.assign 1 (2 / 3) J) = 4 / 3 := by
        rw [hass, earlyWork_def]
        simp only [J, j₁, j₂, j₃, j₄, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
          ↓reduceIte, add_zero, zero_add]
        rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 2 / 3 + (1 / 3 + 2 / 3)),
          min_eq_left (by norm_num : (1 / 3 : ℝ) ≤ 1)]
        norm_num
      refine ⟨1, 2 / 3, J,
        valid_maxLow_two_thirds (fun j hj ↦ ?_) ⟨j₁, List.mem_cons_self .., rfl, rfl⟩,
        by linarith, ?_⟩
      · simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> constructor <;> dsimp [j₁, j₂, j₃, j₄] <;>
          norm_num
      · have hfeas_opt : IsFeasibleSchedule J [.m1, .m2, .m2, .m1] :=
          isFeasibleSchedule_cons (by simp [j₁])
            (isFeasibleSchedule_cons (by simp [j₂])
              (isFeasibleSchedule_cons (by simp [j₃])
                (isFeasibleSchedule_cons (by simp [j₄]) isFeasibleSchedule_nil)))
        have hcand : earlyWork 1 J [.m1, .m2, .m2, .m1] = 5 / 3 := by
          rw [earlyWork_def]
          simp only [J, j₁, j₂, j₃, j₄, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
            ↓reduceIte, add_zero, zero_add]
          rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 2 / 3 + 2 / 3),
            min_eq_left (by norm_num : (1 / 3 + 1 / 3 : ℝ) ≤ 1)]
          norm_num
        have hopt_ge : (5 / 3 : ℝ) ≤ optEarlyWork 1 J := by
          linarith [earlyWork_le_optEarlyWork (d := 1) hfeas_opt]
        rw [hew, le_div_iff₀ (by norm_num)]
        linarith
    | m2 =>
      let j₄ : Job := ⟨2 / 3, .high⟩
      obtain ⟨s₄, hs₄⟩ := maxH_four_assign_eq alg 1 (2 / 3) j₁ j₂ j₃ j₄ hs₃
      cases s₄ with
      | m1 =>
        let j₅ : Job := ⟨2 / 3, .low⟩
        let J : List Job := [j₁, j₂, j₃, j₄, j₅]
        have hass : alg.assign 1 (2 / 3) J = [.m1, .m2, .m2, .m1, .m1] := by
          simpa [J] using maxH_assign_append_low alg 1 (2 / 3) [j₁, j₂, j₃, j₄] [j₅]
            [.m1, .m2, .m2, .m1] hs₄ (by simp [j₅])
        have hew : earlyWork 1 J (alg.assign 1 (2 / 3) J) = 5 / 3 := by
          rw [hass, earlyWork_def]
          simp only [J, j₁, j₂, j₃, j₄, j₅, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
            ↓reduceIte, add_zero, zero_add]
          rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 2 / 3 + (2 / 3 + 2 / 3)),
            min_eq_left (by norm_num : (1 / 3 + 1 / 3 : ℝ) ≤ 1)]
          norm_num
        refine ⟨1, 2 / 3, J,
          valid_maxLow_two_thirds (fun j hj ↦ ?_) ⟨j₁, List.mem_cons_self .., rfl, rfl⟩,
          by linarith, ?_⟩
        · simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl | rfl | rfl | rfl <;> constructor <;>
            dsimp [j₁, j₂, j₃, j₄, j₅] <;> norm_num
        · have hfeas_opt : IsFeasibleSchedule J [.m1, .m2, .m1, .m2, .m1] :=
            isFeasibleSchedule_cons (by simp [j₁])
              (isFeasibleSchedule_cons (by simp [j₂])
                (isFeasibleSchedule_cons (by simp [j₃])
                  (isFeasibleSchedule_cons (by simp [j₄])
                    (isFeasibleSchedule_cons (by simp [j₅]) isFeasibleSchedule_nil))))
          have hcand : earlyWork 1 J [.m1, .m2, .m1, .m2, .m1] = 2 := by
            rw [earlyWork_def]
            simp only [J, j₁, j₂, j₃, j₄, j₅, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
              ↓reduceIte, add_zero, zero_add]
            rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 2 / 3 + (1 / 3 + 2 / 3)),
              min_eq_right (by norm_num : (1 : ℝ) ≤ 1 / 3 + 2 / 3)]
            norm_num
          have hopt_ge : (2 : ℝ) ≤ optEarlyWork 1 J := by
            linarith [earlyWork_le_optEarlyWork (d := 1) hfeas_opt]
          rw [hew, le_div_iff₀ (by norm_num)]
          linarith
      | m2 =>
        let J : List Job := [j₁, j₂, j₃, j₄]
        have hew : earlyWork 1 J (alg.assign 1 (2 / 3) J) = 5 / 3 := by
          rw [hs₄, earlyWork_def]
          simp only [J, j₁, j₂, j₃, j₄, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
            ↓reduceIte, add_zero, zero_add]
          rw [min_eq_left (by norm_num : (2 / 3 : ℝ) ≤ 1),
            min_eq_right (by norm_num : (1 : ℝ) ≤ 1 / 3 + (1 / 3 + 2 / 3))]
          norm_num
        refine ⟨1, 2 / 3, J,
          valid_maxLow_two_thirds (fun j hj ↦ ?_) ⟨j₁, List.mem_cons_self .., rfl, rfl⟩,
          by linarith, ?_⟩
        · simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl | rfl | rfl <;> constructor <;> dsimp [j₁, j₂, j₃, j₄] <;>
            norm_num
        · have hfeas_opt : IsFeasibleSchedule J [.m1, .m1, .m2, .m2] :=
            isFeasibleSchedule_cons (by simp [j₁])
              (isFeasibleSchedule_cons (by simp [j₂])
                (isFeasibleSchedule_cons (by simp [j₃])
                  (isFeasibleSchedule_cons (by simp [j₄]) isFeasibleSchedule_nil)))
          have hcand : earlyWork 1 J [.m1, .m1, .m2, .m2] = 2 := by
            rw [earlyWork_def]
            simp only [J, j₁, j₂, j₃, j₄, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
              ↓reduceIte, add_zero, zero_add]
            rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 2 / 3 + 1 / 3),
              min_eq_right (by norm_num : (1 : ℝ) ≤ 1 / 3 + 2 / 3)]
            norm_num
          have hopt_ge : (2 : ℝ) ≤ optEarlyWork 1 J := by
            linarith [earlyWork_le_optEarlyWork (d := 1) hfeas_opt]
          rw [hew, le_div_iff₀ (by norm_num)]
          linarith

/-- **Theorem 6** (`main.tex`, lines 419–437): any semi-online
algorithm for $P2 \mid GoS, online, d_j = d, p_{\max, 1} \mid \max(X)$ has competitive ratio at
least $6 / 5$. -/
theorem theorem6_maxLow_lower_bound (alg : SemiOnlineMaxHierarchyAlgorithm) (r : ℝ)
    (hr : ∀ d pmax J, IsValidMaxHierarchyInstance .low d pmax J →
      optEarlyWork d J ≤ r * earlyWork d J (alg.assign d pmax J)) :
    (6 / 5 : ℝ) ≤ r := by
  obtain ⟨d, pmax, J, hval, hew_pos, hdiv⟩ := theorem6_maxLow_witness alg
  have hbound := hr d pmax J hval
  rw [le_div_iff₀ hew_pos] at hdiv
  nlinarith

/-- One-step transition of **Algorithm 3** (`main.tex`,
lines 439–457), maintaining the current load $L_2^{j-1}$ of machine $M_2$. -/
noncomputable def alg3Step (d _pmax L₂ : ℝ) (j : Job) : Machine × ℝ :=
  if j.hierarchy = .low then
    (.m1, L₂)
  else if L₂ < 2 * d / 3 then
    (.m2, L₂ + j.proc)
  else
    (.m1, L₂)

private lemma alg3Step_feasible (d pmax L₂ : ℝ) (j : Job) (hlow : j.hierarchy = .low) :
    (alg3Step d pmax L₂ j).1 = .m1 := by
  simp [alg3Step, hlow]

/-- **Algorithm 3** for $P2 \mid GoS, online, d_j = d, p_{\max, 1} \mid \max(X)$. -/
noncomputable def alg3 : SemiOnlineMaxHierarchyAlgorithm :=
  SemiOnlineMaxHierarchyAlgorithm.ofStateMachine (fun _ _ ↦ (0 : ℝ)) alg3Step alg3Step_feasible

private noncomputable def runAlg3 (d pmax L₂ : ℝ) : List Job → List Machine
  | [] => []
  | j :: js =>
    let res := alg3Step d pmax L₂ j
    res.1 :: runAlg3 d pmax res.2 js

private lemma alg3_assign_eq_runAlg3 (d pmax : ℝ) (J : List Job) :
    alg3.assign d pmax J = runAlg3 d pmax 0 J := by
  have hgen : ∀ (init : ℝ → ℝ → ℝ) (L : List Job),
      (SemiOnlineMaxHierarchyAlgorithm.ofStateMachine init alg3Step alg3Step_feasible).assign
        d pmax L = runAlg3 d pmax (init d pmax) L := by
    intro init L
    induction L generalizing init with
    | nil => simp [runAlg3]
    | cons j js ih =>
      simp only [SemiOnlineMaxHierarchyAlgorithm.ofStateMachine_assign_cons, runAlg3]
      exact congrArg ((alg3Step d pmax (init d pmax) j).1 :: ·)
        (ih (fun d' pmax' ↦ (alg3Step d' pmax' (init d' pmax') j).2))
  exact hgen (fun _ _ ↦ 0) J

private lemma alg3Step_low {d pmax L₂ : ℝ} {j : Job} (hlow : j.hierarchy = .low) :
    alg3Step d pmax L₂ j = (.m1, L₂) := by
  simp [alg3Step, hlow]

private lemma alg3Step_high {d pmax L₂ : ℝ} {j : Job} (hhigh : j.hierarchy = .high) :
    alg3Step d pmax L₂ j =
      if L₂ < 2 * d / 3 then (.m2, L₂ + j.proc) else (.m1, L₂) := by
  simp [alg3Step, hhigh]

private lemma runAlg3_case1_bound {d pmax L₂ : ℝ} {J : List Job}
    (hJ : ∀ j ∈ J, 0 ≤ j.proc)
    (hlt : machineLoad .m2 J (runAlg3 d pmax L₂ J) < totalProcByHierarchy .high J) :
    2 * d / 3 ≤ L₂ + machineLoad .m2 J (runAlg3 d pmax L₂ J) := by
  induction J generalizing L₂ with
  | nil => simp at hlt
  | cons j js ih =>
    have hj : 0 ≤ j.proc := hJ j (List.mem_cons_self ..)
    have hjs : ∀ k ∈ js, 0 ≤ k.proc := fun k hk ↦ hJ k (List.mem_cons_of_mem j hk)
    simp only [runAlg3, machineLoad_cons] at hlt ⊢
    by_cases hlow : j.hierarchy = .low
    · have hne : j.hierarchy ≠ .high := by simp [hlow]
      rw [alg3Step_low hlow, totalProcByHierarchy_cons_ne hne] at hlt
      rw [alg3Step_low hlow]
      simp only [reduceCtorEq, ↓reduceIte, zero_add] at hlt ⊢
      exact ih hjs hlt
    · have hhigh : j.hierarchy = .high := by cases h : j.hierarchy <;> simp_all
      rw [totalProcByHierarchy_cons_eq hhigh] at hlt
      rw [alg3Step_high hhigh] at hlt ⊢
      by_cases hlt2 : L₂ < 2 * d / 3
      · simp only [hlt2, ↓reduceIte] at hlt ⊢
        have hlt' : machineLoad .m2 js (runAlg3 d pmax (L₂ + j.proc) js) <
            totalProcByHierarchy .high js := by linarith
        linarith [ih hjs hlt']
      · simp only [hlt2, ↓reduceIte, reduceCtorEq, zero_add]
        push Not at hlt2
        have hnonneg := machineLoad_nonneg_of_proc_nonneg .m2 hjs (runAlg3 d pmax L₂ js)
        linarith

private lemma runAlg3_m2_upper {d pmax L₂ : ℝ} {J : List Job}
    (hJ : ∀ j ∈ J, 0 ≤ j.proc ∧ j.proc ≤ pmax)
    (hpos : 0 < machineLoad .m2 J (runAlg3 d pmax L₂ J)) :
    L₂ + machineLoad .m2 J (runAlg3 d pmax L₂ J) < 2 * d / 3 + pmax := by
  induction J generalizing L₂ with
  | nil => simp at hpos
  | cons j js ih =>
    have hj := hJ j (List.mem_cons_self ..)
    have hjs : ∀ k ∈ js, 0 ≤ k.proc ∧ k.proc ≤ pmax :=
      fun k hk ↦ hJ k (List.mem_cons_of_mem j hk)
    simp only [runAlg3, machineLoad_cons] at hpos ⊢
    by_cases hlow : j.hierarchy = .low
    · rw [alg3Step_low hlow] at hpos ⊢
      simp only [reduceCtorEq, ↓reduceIte, zero_add] at hpos ⊢
      exact ih hjs hpos
    · have hhigh : j.hierarchy = .high := by cases h : j.hierarchy <;> simp_all
      rw [alg3Step_high hhigh] at hpos ⊢
      by_cases hlt2 : L₂ < 2 * d / 3
      · simp only [hlt2, ↓reduceIte] at hpos ⊢
        have hnonneg' :=
          machineLoad_nonneg_of_proc_nonneg .m2 (fun k hk ↦ (hjs k hk).1)
            (runAlg3 d pmax (L₂ + j.proc) js)
        by_cases hjs_pos : 0 < machineLoad .m2 js (runAlg3 d pmax (L₂ + j.proc) js)
        · linarith [ih (L₂ := L₂ + j.proc) hjs hjs_pos]
        · have hjs_zero : machineLoad .m2 js (runAlg3 d pmax (L₂ + j.proc) js) = 0 := by
            linarith
          linarith [hj.2]
      · simp only [hlt2, ↓reduceIte, reduceCtorEq, zero_add] at hpos ⊢
        exact ih (L₂ := L₂) hjs hpos

private lemma mem_proc_le_totalProcByHierarchy {k : Hierarchy} {d : ℝ} {J : List Job}
    (hval : IsValidInstance d J) {j : Job} (hj : j ∈ J) (hk : j.hierarchy = k) :
    j.proc ≤ totalProcByHierarchy k J := by
  induction J with
  | nil => simp at hj
  | cons a as ih =>
    have ha : 0 ≤ a.proc := job_proc_nonneg hval (List.mem_cons_self ..)
    have has : IsValidInstance d as :=
      (isValidInstance_iff d as).mpr
        ⟨hval.pos_dueDate, fun x hx ↦ hval.job_valid (List.mem_cons_of_mem a hx)⟩
    rcases List.mem_cons.mp hj with rfl | hmem
    · rw [totalProcByHierarchy_cons_eq hk]
      linarith [totalProcByHierarchy_nonneg k has]
    · by_cases hak : a.hierarchy = k
      · rw [totalProcByHierarchy_cons_eq hak]
        linarith [ih has hmem]
      · rw [totalProcByHierarchy_cons_ne hak]
        exact ih has hmem

/-- **Theorem 7** (`main.tex`, lines 459–500): Algorithm 3 has
competitive ratio at most $6 / 5$ for $P2 \mid GoS, online, d_j = d, p_{\max, 1} \mid \max(X)$. -/
theorem theorem7_alg3_competitive_ratio (d pmax : ℝ) (J : List Job)
    (hval : IsValidMaxHierarchyInstance .low d pmax J) :
    optEarlyWork d J ≤ (6 / 5 : ℝ) * earlyWork d J (alg3.assign d pmax J) := by
  rw [isValidMaxHierarchyInstance_iff] at hval
  obtain ⟨hinst, hpmax_d, hle_pmax, jstar, hjstar, hlow_star, hpmax_star⟩ := hval
  have hd : 0 < d := hinst.pos_dueDate
  have hfeas : IsFeasibleSchedule J (alg3.assign d pmax J) := alg3.feasible d pmax J
  have hpmax_le_L1 : pmax ≤ machineLoad .m1 J (alg3.assign d pmax J) := by
    calc
      pmax = jstar.proc := hpmax_star.symm
      _ ≤ totalProcByHierarchy .low J := mem_proc_le_totalProcByHierarchy hinst hjstar hlow_star
      _ ≤ machineLoad .m1 J (alg3.assign d pmax J) := totalProcLow_le_machineLoad_m1 hinst hfeas
  refine competitiveRatio_reduction_of_schedule hinst hfeas (by norm_num) ⟨?_, ?_⟩
  · rintro ⟨h1gt, h2lt, h2ltT2⟩
    rw [alg3_assign_eq_runAlg3] at h2ltT2
    have h2ge : 2 * d / 3 ≤ machineLoad .m2 J (alg3.assign d pmax J) := by
      rw [alg3_assign_eq_runAlg3]
      have h := runAlg3_case1_bound (pmax := pmax) (L₂ := 0)
        (fun j hj ↦ job_proc_nonneg hinst hj) h2ltT2
      linarith
    have hopt : optEarlyWork d J ≤ 2 * d :=
      (lemma1_optEarlyWork_le_min d J).trans (min_le_right _ _)
    have hew : earlyWork d J (alg3.assign d pmax J) =
        d + machineLoad .m2 J (alg3.assign d pmax J) :=
      earlyWork_eq_d_add_m2_of_lt h1gt.le h2lt.le
    rw [hew]
    linarith
  · rintro ⟨h2gt, h1lt⟩
    have hew : earlyWork d J (alg3.assign d pmax J) =
        d + machineLoad .m1 J (alg3.assign d pmax J) :=
      earlyWork_eq_d_add_m1_of_lt h1lt.le h2gt.le
    by_cases hpmax_ge : 2 * d / 3 ≤ pmax
    · have hopt : optEarlyWork d J ≤ 2 * d :=
        (lemma1_optEarlyWork_le_min d J).trans (min_le_right _ _)
      rw [hew]
      linarith
    · push Not at hpmax_ge
      have h2pos : 0 < machineLoad .m2 J (runAlg3 d pmax 0 J) := by
        rw [← alg3_assign_eq_runAlg3]
        linarith
      have h2_upper : machineLoad .m2 J (alg3.assign d pmax J) < 2 * d / 3 + pmax := by
        rw [alg3_assign_eq_runAlg3]
        have h := runAlg3_m2_upper (L₂ := 0)
          (fun j hj ↦ ⟨job_proc_nonneg hinst hj, hle_pmax j hj⟩) h2pos
        linarith
      have hopt : optEarlyWork d J ≤ totalProc J :=
        (lemma1_optEarlyWork_le_min d J).trans (min_le_left _ _)
      have hsum := machineLoad_m1_add_machineLoad_m2 (feas_length hfeas)
      rw [hew]
      linarith

/-- Quotient formulation of **Theorem 7** whenever Algorithm 3 achieves positive early work. -/
theorem theorem7_alg3_competitive_ratio_div (d pmax : ℝ) (J : List Job)
    (hval : IsValidMaxHierarchyInstance .low d pmax J)
    (hew : 0 < earlyWork d J (alg3.assign d pmax J)) :
    optEarlyWork d J / earlyWork d J (alg3.assign d pmax J) ≤ (6 / 5 : ℝ) := by
  rw [div_le_iff₀ hew]
  exact theorem7_alg3_competitive_ratio d pmax J hval

/-- Active tightness witness for **Algorithm 3**: on $d = 1$, $p_{\max, 1} = 2 / 3$, and
$J = [(2 / 3, 1), (1 / 3, 2), (1 / 3, 2), (2 / 3, 2), (2 / 3, 1)]$, Algorithm 3 achieves
$C^{OPT} = (6 / 5) \cdot C^{alg3}$. -/
theorem alg3_tightness_witness :
    ∃ (d pmax : ℝ) (J : List Job),
      IsValidMaxHierarchyInstance .low d pmax J ∧
      0 < earlyWork d J (alg3.assign d pmax J) ∧
      optEarlyWork d J = (6 / 5 : ℝ) * earlyWork d J (alg3.assign d pmax J) := by
  let j₁ : Job := ⟨2 / 3, .low⟩
  let j₂ : Job := ⟨1 / 3, .high⟩
  let j₃ : Job := ⟨1 / 3, .high⟩
  let j₄ : Job := ⟨2 / 3, .high⟩
  let j₅ : Job := ⟨2 / 3, .low⟩
  let J : List Job := [j₁, j₂, j₃, j₄, j₅]
  have hval : IsValidMaxHierarchyInstance .low 1 (2 / 3) J := by
    refine valid_maxLow_two_thirds (fun j hj ↦ ?_) ⟨j₁, List.mem_cons_self .., rfl, rfl⟩
    simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> constructor <;>
      dsimp [j₁, j₂, j₃, j₄, j₅] <;> norm_num
  have hass : alg3.assign 1 (2 / 3) J = [.m1, .m2, .m2, .m1, .m1] := by
    rw [alg3_assign_eq_runAlg3]
    simp [J, j₁, j₂, j₃, j₄, runAlg3, alg3Step]
    norm_num
  have hew : earlyWork 1 J (alg3.assign 1 (2 / 3) J) = 5 / 3 := by
    rw [hass, earlyWork_def]
    simp only [J, j₁, j₂, j₃, j₄, j₅, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
      ↓reduceIte, add_zero, zero_add]
    rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 2 / 3 + (2 / 3 + 2 / 3)),
      min_eq_left (by norm_num : (1 / 3 + 1 / 3 : ℝ) ≤ 1)]
    norm_num
  have hfeas_opt : IsFeasibleSchedule J [.m1, .m2, .m1, .m2, .m1] :=
    isFeasibleSchedule_cons (by simp [j₁])
      (isFeasibleSchedule_cons (by simp [j₂])
        (isFeasibleSchedule_cons (by simp [j₃])
          (isFeasibleSchedule_cons (by simp [j₄])
            (isFeasibleSchedule_cons (by simp [j₅]) isFeasibleSchedule_nil))))
  have hcand : earlyWork 1 J [.m1, .m2, .m1, .m2, .m1] = 2 := by
    rw [earlyWork_def]
    simp only [J, j₁, j₂, j₃, j₄, j₅, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
      ↓reduceIte, add_zero, zero_add]
    rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 2 / 3 + (1 / 3 + 2 / 3)),
      min_eq_right (by norm_num : (1 : ℝ) ≤ 1 / 3 + 2 / 3)]
    norm_num
  have hopt_ge : (2 : ℝ) ≤ optEarlyWork 1 J := by
    linarith [earlyWork_le_optEarlyWork (d := 1) hfeas_opt]
  have hopt_le := theorem7_alg3_competitive_ratio 1 (2 / 3) J hval
  refine ⟨1, 2 / 3, J, hval, by linarith, ?_⟩
  linarith

/-! ### Section 5.2: Longest job with high hierarchy ($\Delta = p_{\max, 2}$) -/

private lemma valid_maxHigh_golden {J : List Job}
    (hJ : ∀ j ∈ J, 0 ≤ j.proc ∧ j.proc ≤ (Real.sqrt 5 - 1) / 2)
    (hex : ∃ j ∈ J, j.hierarchy = .high ∧ j.proc = (Real.sqrt 5 - 1) / 2) :
    IsValidMaxHierarchyInstance .high 1 ((Real.sqrt 5 - 1) / 2) J := by
  have hlt3 := sqrt_five_lt_three
  rw [isValidMaxHierarchyInstance_iff]
  exact ⟨mkValidInstance (by norm_num) (fun j hj ↦ ⟨(hJ j hj).1, by linarith [(hJ j hj).2]⟩),
    by linarith, fun j hj ↦ (hJ j hj).2, hex⟩

/-- **Theorem 8** (adversary witness): for any semi-online algorithm `alg` for
$P2 \mid GoS, online, d_j = d, p_{\max, 2} \mid \max(X)$, there exists a valid instance with
$d = 1$ and $p_{\max, 2} = (\sqrt{5} - 1) / 2$ achieving $C^{OPT} / C^{alg} \ge \sqrt{5} - 1$. -/
theorem theorem8_maxHigh_witness (alg : SemiOnlineMaxHierarchyAlgorithm) :
    ∃ (d pmax : ℝ) (J : List Job),
      IsValidMaxHierarchyInstance .high d pmax J ∧ 0 < earlyWork d J (alg.assign d pmax J) ∧
      Real.sqrt 5 - 1 ≤ optEarlyWork d J / earlyWork d J (alg.assign d pmax J) := by
  have h2lt := two_lt_sqrt_five
  have hlt3 := sqrt_five_lt_three
  let φ : ℝ := (Real.sqrt 5 - 1) / 2
  let j₁ : Job := ⟨φ, .high⟩
  obtain ⟨s₁, hs₁⟩ := maxH_one_assign_eq alg 1 φ j₁
  cases s₁ with
  | m1 =>
    let j₂ : Job := ⟨1 / 2, .low⟩
    let j₃ : Job := ⟨1 / 2, .low⟩
    let J : List Job := [j₁, j₂, j₃]
    have hass : alg.assign 1 φ J = [.m1, .m1, .m1] := by
      simpa [J] using maxH_assign_append_low alg 1 φ [j₁] [j₂, j₃] [.m1] hs₁
        (by simp [j₂, j₃])
    have hew : earlyWork 1 J (alg.assign 1 φ J) = 1 := by
      rw [hass, earlyWork_def]
      simp only [J, j₁, j₂, j₃, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
        ↓reduceIte, add_zero]
      rw [min_eq_right (by dsimp [φ]; linarith : (1 : ℝ) ≤ φ + (1 / 2 + 1 / 2)),
        min_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
      ring
    refine ⟨1, φ, J,
      valid_maxHigh_golden (fun j hj ↦ ?_) ⟨j₁, List.mem_cons_self .., rfl, rfl⟩,
      by linarith, ?_⟩
    · simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl <;> constructor <;> dsimp [j₁, j₂, j₃, φ] <;> linarith
    · have hfeas_opt : IsFeasibleSchedule J [.m2, .m1, .m1] :=
        isFeasibleSchedule_cons (by simp [j₁])
          (isFeasibleSchedule_cons (by simp [j₂])
            (isFeasibleSchedule_cons (by simp [j₃]) isFeasibleSchedule_nil))
      have hcand : earlyWork 1 J [.m2, .m1, .m1] = 1 + φ := by
        rw [earlyWork_def]
        simp only [J, j₁, j₂, j₃, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
          ↓reduceIte, add_zero, zero_add]
        rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 1 / 2 + 1 / 2),
          min_eq_left (by dsimp [φ]; linarith : φ ≤ 1)]
      have hopt_ge : 1 + φ ≤ optEarlyWork 1 J := by
        linarith [earlyWork_le_optEarlyWork (d := 1) hfeas_opt]
      rw [hew, div_one]
      dsimp [φ] at hopt_ge
      linarith
  | m2 =>
    let j₂ : Job := ⟨φ, .high⟩
    obtain ⟨s₂, hs₂⟩ := maxH_two_assign_eq alg 1 φ j₁ j₂ hs₁
    cases s₂ with
    | m1 =>
      let j₃ : Job := ⟨1 / 2, .low⟩
      let j₄ : Job := ⟨1 / 2, .low⟩
      let J : List Job := [j₁, j₂, j₃, j₄]
      have hass : alg.assign 1 φ J = [.m2, .m1, .m1, .m1] := by
        simpa [J] using maxH_assign_append_low alg 1 φ [j₁, j₂] [j₃, j₄] [.m2, .m1] hs₂
          (by simp [j₃, j₄])
      have hew : earlyWork 1 J (alg.assign 1 φ J) = 1 + φ := by
        rw [hass, earlyWork_def]
        simp only [J, j₁, j₂, j₃, j₄, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
          ↓reduceIte, add_zero, zero_add]
        rw [min_eq_right (by dsimp [φ]; linarith : (1 : ℝ) ≤ φ + (1 / 2 + 1 / 2)),
          min_eq_left (by dsimp [φ]; linarith : φ ≤ 1)]
      refine ⟨1, φ, J,
        valid_maxHigh_golden (fun j hj ↦ ?_) ⟨j₁, List.mem_cons_self .., rfl, rfl⟩,
        by rw [hew]; dsimp [φ]; linarith, ?_⟩
      · simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> constructor <;> dsimp [j₁, j₂, j₃, j₄, φ] <;>
          linarith
      · have hfeas_opt : IsFeasibleSchedule J [.m2, .m2, .m1, .m1] :=
          isFeasibleSchedule_cons (by simp [j₁])
            (isFeasibleSchedule_cons (by simp [j₂])
              (isFeasibleSchedule_cons (by simp [j₃])
                (isFeasibleSchedule_cons (by simp [j₄]) isFeasibleSchedule_nil)))
        have hcand : earlyWork 1 J [.m2, .m2, .m1, .m1] = 2 := by
          rw [earlyWork_def]
          simp only [J, j₁, j₂, j₃, j₄, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
            ↓reduceIte, add_zero, zero_add]
          rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 1 / 2 + 1 / 2),
            min_eq_right (by dsimp [φ]; linarith : (1 : ℝ) ≤ φ + φ)]
          norm_num
        have hopt_ge : (2 : ℝ) ≤ optEarlyWork 1 J := by
          linarith [earlyWork_le_optEarlyWork (d := 1) hfeas_opt]
        rw [hew, le_div_iff₀ (by dsimp [φ]; linarith)]
        dsimp [φ]
        nlinarith [sqrt_five_sq]
    | m2 =>
      let J : List Job := [j₁, j₂]
      have hew : earlyWork 1 J (alg.assign 1 φ J) = 1 := by
        rw [hs₂, earlyWork_def]
        simp only [J, j₁, j₂, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
          ↓reduceIte, add_zero]
        rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 1),
          min_eq_right (by dsimp [φ]; linarith : (1 : ℝ) ≤ φ + φ)]
        ring
      refine ⟨1, φ, J,
        valid_maxHigh_golden (fun j hj ↦ ?_) ⟨j₁, List.mem_cons_self .., rfl, rfl⟩,
        by linarith, ?_⟩
      · simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> constructor <;> dsimp [j₁, j₂, φ] <;> linarith
      · have hfeas_opt : IsFeasibleSchedule J [.m2, .m1] :=
          isFeasibleSchedule_cons (by simp [j₁])
            (isFeasibleSchedule_cons (by simp [j₂]) isFeasibleSchedule_nil)
        have hcand : earlyWork 1 J [.m2, .m1] = Real.sqrt 5 - 1 := by
          rw [earlyWork_def]
          simp only [J, j₁, j₂, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
            ↓reduceIte, add_zero, zero_add]
          rw [min_eq_left (by dsimp [φ]; linarith : φ ≤ 1)]
          dsimp [φ]
          ring
        have hopt_ge : Real.sqrt 5 - 1 ≤ optEarlyWork 1 J := by
          linarith [earlyWork_le_optEarlyWork (d := 1) hfeas_opt]
        rw [hew, div_one]
        exact hopt_ge

/-- **Theorem 8** (`main.tex`, lines 510–518): any semi-online
algorithm for $P2 \mid GoS, online, d_j = d, p_{\max, 2} \mid \max(X)$ has competitive ratio at
least $\sqrt{5} - 1$. -/
theorem theorem8_maxHigh_lower_bound (alg : SemiOnlineMaxHierarchyAlgorithm) (r : ℝ)
    (hr : ∀ d pmax J, IsValidMaxHierarchyInstance .high d pmax J →
      optEarlyWork d J ≤ r * earlyWork d J (alg.assign d pmax J)) :
    Real.sqrt 5 - 1 ≤ r := by
  obtain ⟨d, pmax, J, hval, hew_pos, hdiv⟩ := theorem8_maxHigh_witness alg
  have hbound := hr d pmax J hval
  rw [le_div_iff₀ hew_pos] at hdiv
  nlinarith

/-- One-step transition of **Algorithm 4** (`main.tex`,
lines 520–545), maintaining `(L₂, seenMax)` where `seenMax` records whether the first job of
processing time $p_{\max, 2}$ has already arrived ($n_2 = 1$). -/
noncomputable def alg4Step (d pmax : ℝ) (st : ℝ × Bool) (j : Job) : Machine × (ℝ × Bool) :=
  let L₂ := st.1
  let seenMax := st.2
  if j.hierarchy = .low then
    (.m1, (L₂, seenMax))
  else if !seenMax ∧ j.proc ≠ pmax then
    if L₂ + pmax + j.proc ≤ (Real.sqrt 5 - 1) * d then
      (.m2, (L₂ + j.proc, false))
    else
      (.m1, (L₂, false))
  else if !seenMax ∧ j.proc = pmax then
    (.m2, (L₂ + j.proc, true))
  else if L₂ + j.proc ≤ (Real.sqrt 5 - 1) * d then
    (.m2, (L₂ + j.proc, seenMax))
  else
    (.m1, (L₂, seenMax))

private lemma alg4Step_feasible (d pmax : ℝ) (st : ℝ × Bool) (j : Job)
    (hlow : j.hierarchy = .low) : (alg4Step d pmax st j).1 = .m1 := by
  simp [alg4Step, hlow]

/-- **Algorithm 4** for $P2 \mid GoS, online, d_j = d, p_{\max, 2} \mid \max(X)$. -/
noncomputable def alg4 : SemiOnlineMaxHierarchyAlgorithm :=
  SemiOnlineMaxHierarchyAlgorithm.ofStateMachine (fun _ _ ↦ ((0 : ℝ), false)) alg4Step
    alg4Step_feasible

private noncomputable def runAlg4 (d pmax : ℝ) (st : ℝ × Bool) : List Job → List Machine
  | [] => []
  | j :: js =>
    let res := alg4Step d pmax st j
    res.1 :: runAlg4 d pmax res.2 js

private lemma alg4_assign_eq_runAlg4 (d pmax : ℝ) (J : List Job) :
    alg4.assign d pmax J = runAlg4 d pmax (0, false) J := by
  have hgen : ∀ (init : ℝ → ℝ → ℝ × Bool) (L : List Job),
      (SemiOnlineMaxHierarchyAlgorithm.ofStateMachine init alg4Step alg4Step_feasible).assign
        d pmax L = runAlg4 d pmax (init d pmax) L := by
    intro init L
    induction L generalizing init with
    | nil => simp [runAlg4]
    | cons j js ih =>
      simp only [SemiOnlineMaxHierarchyAlgorithm.ofStateMachine_assign_cons, runAlg4]
      exact congrArg ((alg4Step d pmax (init d pmax) j).1 :: ·)
        (ih (fun d' pmax' ↦ (alg4Step d' pmax' (init d' pmax') j).2))
  exact hgen (fun _ _ ↦ (0, false)) J

private lemma alg4Step_low {d pmax : ℝ} {st : ℝ × Bool} {j : Job} (hlow : j.hierarchy = .low) :
    alg4Step d pmax st j = (.m1, st) := by
  simp [alg4Step, hlow]

private lemma alg4Step_high_false_ne {d pmax L₂ : ℝ} {j : Job} (hhigh : j.hierarchy = .high)
    (hneq : j.proc ≠ pmax) :
    alg4Step d pmax (L₂, false) j =
      if L₂ + pmax + j.proc ≤ (Real.sqrt 5 - 1) * d then (.m2, (L₂ + j.proc, false))
      else (.m1, (L₂, false)) := by
  simp [alg4Step, hhigh, hneq]

private lemma alg4Step_high_false_eq {d pmax L₂ : ℝ} {j : Job} (hhigh : j.hierarchy = .high)
    (heq : j.proc = pmax) :
    alg4Step d pmax (L₂, false) j = (.m2, (L₂ + j.proc, true)) := by
  simp [alg4Step, hhigh, heq]

private lemma alg4Step_high_true {d pmax L₂ : ℝ} {j : Job} (hhigh : j.hierarchy = .high) :
    alg4Step d pmax (L₂, true) j =
      if L₂ + j.proc ≤ (Real.sqrt 5 - 1) * d then (.m2, (L₂ + j.proc, true))
      else (.m1, (L₂, true)) := by
  simp [alg4Step, hhigh]

private lemma runAlg4_max_seen_bound {d pmax L₂ : ℝ} {J : List Job}
    (hJ : ∀ j ∈ J, 0 ≤ j.proc)
    (hex : ∃ j ∈ J, j.hierarchy = .high ∧ j.proc = pmax) :
    L₂ + pmax ≤ L₂ + machineLoad .m2 J (runAlg4 d pmax (L₂, false) J) := by
  induction J generalizing L₂ with
  | nil => simp at hex
  | cons j js ih =>
    have hj : 0 ≤ j.proc := hJ j (List.mem_cons_self ..)
    have hjs : ∀ k ∈ js, 0 ≤ k.proc := fun k hk ↦ hJ k (List.mem_cons_of_mem j hk)
    simp only [runAlg4, machineLoad_cons]
    by_cases hlow : j.hierarchy = .low
    · rw [alg4Step_low hlow]
      simp only [reduceCtorEq, ↓reduceIte, zero_add]
      rcases hex with ⟨k, hmem, hk_high, hk_eq⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · simp [hlow] at hk_high
      · exact ih hjs ⟨k, hmem', hk_high, hk_eq⟩
    · have hhigh : j.hierarchy = .high := by cases h : j.hierarchy <;> simp_all
      by_cases hneq : j.proc ≠ pmax
      · rw [alg4Step_high_false_ne hhigh hneq]
        rcases hex with ⟨k, hmem, hk_high, hk_eq⟩
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact absurd hk_eq hneq
        · by_cases hcond : L₂ + pmax + j.proc ≤ (Real.sqrt 5 - 1) * d
          · simp only [hcond, ↓reduceIte]
            linarith [ih (L₂ := L₂ + j.proc) hjs ⟨k, hmem', hk_high, hk_eq⟩]
          · simp only [hcond, ↓reduceIte, reduceCtorEq, zero_add]
            exact ih (L₂ := L₂) hjs ⟨k, hmem', hk_high, hk_eq⟩
      · push Not at hneq
        rw [alg4Step_high_false_eq hhigh hneq]
        simp only [↓reduceIte]
        have hnonneg' :=
          machineLoad_nonneg_of_proc_nonneg .m2 hjs (runAlg4 d pmax (L₂ + j.proc, true) js)
        linarith

private lemma runAlg4_case1_bound {d pmax L₂ : ℝ} {seenMax : Bool} {J : List Job}
    (hL₂ : 0 ≤ L₂) (hJ : ∀ j ∈ J, 0 ≤ j.proc ∧ j.proc ≤ pmax)
    (hstate : (seenMax = true ∧ pmax ≤ L₂) ∨
      (seenMax = false ∧ ∃ j ∈ J, j.hierarchy = .high ∧ j.proc = pmax))
    (hlt : machineLoad .m2 J (runAlg4 d pmax (L₂, seenMax) J) < totalProcByHierarchy .high J) :
    (Real.sqrt 5 - 1) * d / 2 < L₂ + machineLoad .m2 J (runAlg4 d pmax (L₂, seenMax) J) := by
  induction J generalizing L₂ seenMax with
  | nil => simp at hlt
  | cons j js ih =>
    have hj := hJ j (List.mem_cons_self ..)
    have hjs : ∀ k ∈ js, 0 ≤ k.proc ∧ k.proc ≤ pmax :=
      fun k hk ↦ hJ k (List.mem_cons_of_mem j hk)
    simp only [runAlg4, machineLoad_cons] at hlt ⊢
    by_cases hlow : j.hierarchy = .low
    · have hne : j.hierarchy ≠ .high := by simp [hlow]
      rw [alg4Step_low hlow, totalProcByHierarchy_cons_ne hne] at hlt
      rw [alg4Step_low hlow]
      simp only [reduceCtorEq, ↓reduceIte, zero_add] at hlt ⊢
      have hstate' : (seenMax = true ∧ pmax ≤ L₂) ∨
          (seenMax = false ∧ ∃ k ∈ js, k.hierarchy = .high ∧ k.proc = pmax) := by
        rcases hstate with h1 | ⟨hfalse, k, hmem, hk_high, hk_eq⟩
        · exact Or.inl h1
        · rcases List.mem_cons.mp hmem with rfl | hmem'
          · simp [hlow] at hk_high
          · exact Or.inr ⟨hfalse, k, hmem', hk_high, hk_eq⟩
      exact ih hL₂ hjs hstate' hlt
    · have hhigh : j.hierarchy = .high := by cases h : j.hierarchy <;> simp_all
      rw [totalProcByHierarchy_cons_eq hhigh] at hlt
      cases seenMax with
      | false =>
        have hex : ∃ k ∈ j :: js, k.hierarchy = .high ∧ k.proc = pmax := by
          rcases hstate with ⟨hfalse, _⟩ | ⟨_, hex⟩
          · cases hfalse
          · exact hex
        by_cases hneq : j.proc ≠ pmax
        · rw [alg4Step_high_false_ne hhigh hneq] at hlt ⊢
          have hex_js : ∃ k ∈ js, k.hierarchy = .high ∧ k.proc = pmax := by
            rcases hex with ⟨k, hmem, hk_high, hk_eq⟩
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact absurd hk_eq hneq
            · exact ⟨k, hmem', hk_high, hk_eq⟩
          by_cases hcond : L₂ + pmax + j.proc ≤ (Real.sqrt 5 - 1) * d
          · simp only [hcond, ↓reduceIte] at hlt ⊢
            have hlt' : machineLoad .m2 js (runAlg4 d pmax (L₂ + j.proc, false) js) <
                totalProcByHierarchy .high js := by linarith
            linarith [ih (by linarith [hj.1]) hjs (Or.inr ⟨rfl, hex_js⟩) hlt']
          · simp only [hcond, ↓reduceIte, reduceCtorEq, zero_add]
            push Not at hcond
            have hseen :=
              runAlg4_max_seen_bound (d := d) (L₂ := L₂) (fun k hk ↦ (hjs k hk).1) hex_js
            linarith [hj.2]
        · push Not at hneq
          rw [alg4Step_high_false_eq hhigh hneq] at hlt ⊢
          simp only [↓reduceIte] at hlt ⊢
          have hlt' : machineLoad .m2 js (runAlg4 d pmax (L₂ + j.proc, true) js) <
              totalProcByHierarchy .high js := by linarith
          linarith [ih (by linarith [hj.1]) hjs
            (Or.inl ⟨rfl, by linarith [hj.1]⟩) hlt']
      | true =>
        have hpmax_L₂ : pmax ≤ L₂ := by
          rcases hstate with ⟨_, h⟩ | ⟨hfalse, _⟩
          · exact h
          · cases hfalse
        rw [alg4Step_high_true hhigh] at hlt ⊢
        by_cases hcond : L₂ + j.proc ≤ (Real.sqrt 5 - 1) * d
        · simp only [hcond, ↓reduceIte] at hlt ⊢
          have hlt' : machineLoad .m2 js (runAlg4 d pmax (L₂ + j.proc, true) js) <
              totalProcByHierarchy .high js := by linarith
          linarith [ih (by linarith [hj.1]) hjs
            (Or.inl ⟨rfl, by linarith [hj.1]⟩) hlt']
        · simp only [hcond, ↓reduceIte, reduceCtorEq, zero_add]
          push Not at hcond
          have hnonneg :=
            machineLoad_nonneg_of_proc_nonneg .m2 (fun k hk ↦ (hjs k hk).1)
              (runAlg4 d pmax (L₂, true) js)
          linarith [hj.2]

private def alg4Inv (d pmax : ℝ) (st : ℝ × Bool) : Prop :=
  if st.2 then st.1 ≤ (Real.sqrt 5 - 1) * d else st.1 + pmax ≤ (Real.sqrt 5 - 1) * d

private lemma runAlg4_m2_le_golden {d pmax : ℝ} {st : ℝ × Bool} {J : List Job}
    (hpmax : 0 ≤ pmax) (hinv : alg4Inv d pmax st) (hJ : ∀ j ∈ J, 0 ≤ j.proc) :
    st.1 + machineLoad .m2 J (runAlg4 d pmax st J) ≤ (Real.sqrt 5 - 1) * d := by
  induction J generalizing st with
  | nil =>
    simp only [machineLoad_nil_left, add_zero]
    cases hst : st.2 <;> simp only [alg4Inv, hst, ↓reduceIte, Bool.false_eq_true] at hinv
    · linarith
    · exact hinv
  | cons j js ih =>
    have hj : 0 ≤ j.proc := hJ j (List.mem_cons_self ..)
    have hjs : ∀ k ∈ js, 0 ≤ k.proc := fun k hk ↦ hJ k (List.mem_cons_of_mem j hk)
    simp only [runAlg4, machineLoad_cons]
    by_cases hlow : j.hierarchy = .low
    · rw [alg4Step_low hlow]
      simp only [reduceCtorEq, ↓reduceIte, zero_add]
      exact ih hinv hjs
    · have hhigh : j.hierarchy = .high := by cases h : j.hierarchy <;> simp_all
      rcases st with ⟨L₂, seenMax⟩
      cases seenMax with
      | false =>
        simp only [alg4Inv, Bool.false_eq_true, ↓reduceIte] at hinv
        by_cases hneq : j.proc ≠ pmax
        · rw [alg4Step_high_false_ne hhigh hneq]
          by_cases hcond : L₂ + pmax + j.proc ≤ (Real.sqrt 5 - 1) * d
          · simp only [hcond, ↓reduceIte]
            have hinv' : alg4Inv d pmax (L₂ + j.proc, false) := by
              simp only [alg4Inv, Bool.false_eq_true, ↓reduceIte]
              linarith
            linarith [ih (st := (L₂ + j.proc, false)) hinv' hjs]
          · simp only [hcond, ↓reduceIte, reduceCtorEq, zero_add]
            have hinv' : alg4Inv d pmax (L₂, false) := by
              simp only [alg4Inv, Bool.false_eq_true, ↓reduceIte]
              exact hinv
            exact ih (st := (L₂, false)) hinv' hjs
        · push Not at hneq
          rw [alg4Step_high_false_eq hhigh hneq]
          simp only [↓reduceIte]
          have hinv' : alg4Inv d pmax (L₂ + j.proc, true) := by
            simp only [alg4Inv, ↓reduceIte]
            linarith
          linarith [ih (st := (L₂ + j.proc, true)) hinv' hjs]
      | true =>
        simp only [alg4Inv, ↓reduceIte] at hinv
        rw [alg4Step_high_true hhigh]
        by_cases hcond : L₂ + j.proc ≤ (Real.sqrt 5 - 1) * d
        · simp only [hcond, ↓reduceIte]
          have hinv' : alg4Inv d pmax (L₂ + j.proc, true) := by
            simp only [alg4Inv, ↓reduceIte]
            linarith
          linarith [ih (st := (L₂ + j.proc, true)) hinv' hjs]
        · simp only [hcond, ↓reduceIte, reduceCtorEq, zero_add]
          have hinv' : alg4Inv d pmax (L₂, true) := by
            simp only [alg4Inv, ↓reduceIte]
            exact hinv
          exact ih (st := (L₂, true)) hinv' hjs

/-- **Theorem 9** (`main.tex`, lines 547–591): Algorithm 4 has
competitive ratio at most $\sqrt{5} - 1$ for
$P2 \mid GoS, online, d_j = d, p_{\max, 2} \mid \max(X)$. -/
theorem theorem9_alg4_competitive_ratio (d pmax : ℝ) (J : List Job)
    (hval : IsValidMaxHierarchyInstance .high d pmax J) :
    optEarlyWork d J ≤ (Real.sqrt 5 - 1) * earlyWork d J (alg4.assign d pmax J) := by
  have h2lt := two_lt_sqrt_five
  rw [isValidMaxHierarchyInstance_iff] at hval
  obtain ⟨hinst, hpmax_d, hle_pmax, jstar, hjstar, hhigh_star, hpmax_star⟩ := hval
  have hd : 0 < d := hinst.pos_dueDate
  have hpmax_nonneg : 0 ≤ pmax := by linarith [job_proc_nonneg hinst hjstar]
  have hfeas : IsFeasibleSchedule J (alg4.assign d pmax J) := alg4.feasible d pmax J
  refine competitiveRatio_reduction_of_schedule hinst hfeas (by linarith) ⟨?_, ?_⟩
  · rintro ⟨h1gt, h2lt_d, h2ltT2⟩
    rw [alg4_assign_eq_runAlg4] at h2ltT2
    have h2ge : (Real.sqrt 5 - 1) * d / 2 ≤ machineLoad .m2 J (alg4.assign d pmax J) := by
      rw [alg4_assign_eq_runAlg4]
      have h := runAlg4_case1_bound (L₂ := 0) (seenMax := false) le_rfl
        (fun j hj ↦ ⟨job_proc_nonneg hinst hj, hle_pmax j hj⟩)
        (Or.inr ⟨rfl, jstar, hjstar, hhigh_star, hpmax_star⟩) h2ltT2
      linarith
    have hopt : optEarlyWork d J ≤ 2 * d :=
      (lemma1_optEarlyWork_le_min d J).trans (min_le_right _ _)
    have hew : earlyWork d J (alg4.assign d pmax J) =
        d + machineLoad .m2 J (alg4.assign d pmax J) :=
      earlyWork_eq_d_add_m2_of_lt h1gt.le h2lt_d.le
    rw [hew]
    have hprod : (Real.sqrt 5 - 1) * ((Real.sqrt 5 + 1) * d / 2) = 2 * d := by
      nlinarith [sqrt_five_sq]
    nlinarith
  · rintro ⟨h2gt, h1lt⟩
    have hinv0 : alg4Inv d pmax (0, false) := by
      simp only [alg4Inv, Bool.false_eq_true, ↓reduceIte]
      nlinarith
    have h2le : machineLoad .m2 J (alg4.assign d pmax J) ≤ (Real.sqrt 5 - 1) * d := by
      rw [alg4_assign_eq_runAlg4]
      have h := runAlg4_m2_le_golden hpmax_nonneg hinv0 (fun j hj ↦ job_proc_nonneg hinst hj)
      linarith
    have hopt : optEarlyWork d J ≤ totalProc J :=
      (lemma1_optEarlyWork_le_min d J).trans (min_le_left _ _)
    have hsum := machineLoad_m1_add_machineLoad_m2 (feas_length hfeas)
    have h1nonneg : 0 ≤ machineLoad .m1 J (alg4.assign d pmax J) :=
      machineLoad_nonneg .m1 hinst _
    have hew : earlyWork d J (alg4.assign d pmax J) =
        d + machineLoad .m1 J (alg4.assign d pmax J) :=
      earlyWork_eq_d_add_m1_of_lt h1lt.le h2gt.le
    rw [hew]
    nlinarith

/-- Quotient formulation of **Theorem 9** whenever Algorithm 4 achieves positive early work. -/
theorem theorem9_alg4_competitive_ratio_div (d pmax : ℝ) (J : List Job)
    (hval : IsValidMaxHierarchyInstance .high d pmax J)
    (hew : 0 < earlyWork d J (alg4.assign d pmax J)) :
    optEarlyWork d J / earlyWork d J (alg4.assign d pmax J) ≤ Real.sqrt 5 - 1 := by
  rw [div_le_iff₀ hew]
  exact theorem9_alg4_competitive_ratio d pmax J hval

/-- Active tightness witness for **Algorithm 4**: on $d = 1$,
$p_{\max, 2} = (\sqrt{5} - 1) / 2$, and $J = [((\sqrt{5} - 1) / 2, 2), ((\sqrt{5} - 1) / 2, 2)]$,
Algorithm 4 achieves $C^{OPT} = (\sqrt{5} - 1) \cdot C^{alg4}$. -/
theorem alg4_tightness_witness :
    ∃ (d pmax : ℝ) (J : List Job),
      IsValidMaxHierarchyInstance .high d pmax J ∧
      0 < earlyWork d J (alg4.assign d pmax J) ∧
      optEarlyWork d J = (Real.sqrt 5 - 1) * earlyWork d J (alg4.assign d pmax J) := by
  have h2lt := two_lt_sqrt_five
  have hlt3 := sqrt_five_lt_three
  let φ : ℝ := (Real.sqrt 5 - 1) / 2
  let j₁ : Job := ⟨φ, .high⟩
  let j₂ : Job := ⟨φ, .high⟩
  let J : List Job := [j₁, j₂]
  have hval : IsValidMaxHierarchyInstance .high 1 φ J := by
    refine valid_maxHigh_golden (fun j hj ↦ ?_) ⟨j₁, List.mem_cons_self .., rfl, rfl⟩
    simp only [J, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> constructor <;> dsimp [j₁, j₂, φ] <;> linarith
  have hass : alg4.assign 1 φ J = [.m2, .m2] := by
    have hcond : φ + φ ≤ Real.sqrt 5 - 1 := by dsimp [φ]; linarith
    rw [alg4_assign_eq_runAlg4]
    simp [J, j₁, j₂, runAlg4, alg4Step, hcond]
  have hew : earlyWork 1 J (alg4.assign 1 φ J) = 1 := by
    rw [hass, earlyWork_def]
    simp only [J, j₁, j₂, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
      ↓reduceIte, add_zero]
    rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 1),
      min_eq_right (by dsimp [φ]; linarith : (1 : ℝ) ≤ φ + φ)]
    ring
  have hfeas_opt : IsFeasibleSchedule J [.m2, .m1] :=
    isFeasibleSchedule_cons (by simp [j₁])
      (isFeasibleSchedule_cons (by simp [j₂]) isFeasibleSchedule_nil)
  have hcand : earlyWork 1 J [.m2, .m1] = Real.sqrt 5 - 1 := by
    rw [earlyWork_def]
    simp only [J, j₁, j₂, machineLoad_cons, machineLoad_nil_left, reduceCtorEq,
      ↓reduceIte, add_zero, zero_add]
    rw [min_eq_left (by dsimp [φ]; linarith : φ ≤ 1)]
    dsimp [φ]
    ring
  have hopt_ge : Real.sqrt 5 - 1 ≤ optEarlyWork 1 J := by
    linarith [earlyWork_le_optEarlyWork (d := 1) hfeas_opt]
  have hopt_le := theorem9_alg4_competitive_ratio 1 φ J hval
  refine ⟨1, φ, J, hval, by linarith, ?_⟩
  rw [hew] at hopt_le ⊢
  linarith

end Papers.arxiv_2209_08704
