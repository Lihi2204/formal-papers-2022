module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Hall, Sean B. Andersson, Christos G.
   Cassandras, "Optimal Persistent Monitoring of Mobile Targets in One Dimension",
   arXiv:2210.01294, https://arxiv.org/abs/2210.01294. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01294.FiniteDimReduction
public import Papers.arxiv_2210_01294.Parameterizations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parameter Synthesis: Theorem 1 Containment and Multi-Stage Practical Closed-Loop

Formalizes:
- Exact evaluation of `agentTraj` at the switching times `optSwitchStart` and `optTrackStart`
  of `OptimalParam`.
- Containment of the optimal control of Theorem 1 (`exists_optimal_control`) inside the
  finite-dimensional optimal parameterization `OptimalParam` via single-target simplex vertices
  (`sections/parametrization.tex`, Section IV).
- Existence and uniqueness of the continuous multi-stage closed-loop trajectory across all `L`
  stages of `PracticalParam` (`Eqs. (13)–(16)`).
- Non-degenerate joint witness `optimalAndPracticalParam_witness` for `OptimalParam` and
  `PracticalParam` (`L = 2, M = 2`).

## Main declarations
- `Papers.«arxiv-2210.01294».agentTraj_optimalParamControl_optSwitchStart`: exact agent position
  `(optState s₀ dϑ p k).2` at stage boundary `optSwitchStart s₀ dϑ p k`.
- `Papers.«arxiv-2210.01294».agentTraj_optimalParamControl_optTrackStart`: exact agent position
  `p.ψ ℓ` at target-tracking start time `optTrackStart s₀ dϑ p ℓ`.
- `Papers.«arxiv-2210.01294».optimalParam_contains_optimal_control`: every instance satisfying
  `StandingAssumptions` admits an `OptimalParam` tuple using single-target simplex weights
  `Pi.single i 1` that achieves optimal cost `J`.
- `Papers.«arxiv-2210.01294».existsUnique_practicalParam_closedLoop`: global existence and
  uniqueness of the continuous closed-loop trajectory across all stages of `PracticalParam`.
- `Papers.«arxiv-2210.01294».optimalAndPracticalParam_witness`: concrete `L = 2, M = 2` witness
  for both parameterizations.

## Source correspondence
- `sec:parameterizations`, Eqs. (12)–(16) (`sections/parametrization.tex`).
-/

public section

namespace Papers.arxiv_2210_01294

open MeasureTheory Set

/-! ### Shared Trajectory and Parameter Helpers -/

private lemma abs_mul_sign_self (x : ℝ) : |x| * Real.sign x = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx, Real.sign_of_neg hx]; ring
  · simp
  · rw [abs_of_pos hx, Real.sign_of_pos hx, mul_one]

private lemma signFlagToReal_abs_eq_one_of_ne_zero {c : Fin 3} (hc : signFlagToReal c ≠ 0) :
    |signFlagToReal c| = 1 := by
  fin_cases c <;> simp_all

private lemma real_sign_signFlagToReal (c : Fin 3) :
    Real.sign (signFlagToReal c) = signFlagToReal c := by
  fin_cases c
  · change Real.sign (signFlagToReal 0) = signFlagToReal 0
    rw [signFlagToReal_zero, Real.sign_of_neg (by norm_num)]
  · simp
  · simp

private lemma real_sign_pos_mul {a x : ℝ} (ha : 0 < a) : Real.sign (a * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hx)]
  · simp
  · rw [Real.sign_of_pos hx, Real.sign_of_pos (mul_pos ha hx)]

private lemma agentTraj_sub_eq_integral_of_Ioo {N : ℕ} {T : ℝ} (s₀ : Fin N → ℝ)
    {u : Fin N → ℝ → ℝ} {j : Fin N} (hu : u j ∈ AdmissibleControl T)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : ∀ σ ∈ Ioo a b, u j σ = g σ) :
    agentTraj s₀ u j b - agentTraj s₀ u j a = ∫ σ in a..b, g σ := by
  rw [agentTraj_sub s₀ hu ha hb]
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hab]
  filter_upwards [ae_iff.2 (by simp : volume {σ : ℝ | ¬σ ≠ b} = 0)] with σ hσb hσ
  exact hg σ ⟨hσ.1, lt_of_le_of_ne hσ.2 hσb⟩

private lemma agentParam_tBar_mono' {M n : ℕ} {T : ℝ} (p : AgentParam M n T)
    {a b : Fin (n + 1)} (hab : a ≤ b) : p.tBar a ≤ p.tBar b := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b.val = a.val + m := Nat.exists_eq_add_of_le hab
  induction m generalizing b with
  | zero =>
    have : a = b := Fin.ext (by omega)
    subst this; exact le_rfl
  | succ m ih =>
    have hlt : a.val + m < n := by omega
    let ℓ : Fin n := ⟨a.val + m, hlt⟩
    have hprev : p.tBar a ≤ p.tBar ℓ.castSucc := ih (Nat.le_add_right _ _) rfl
    have hsucc_eq : ℓ.succ = b := Fin.ext (by dsimp [ℓ]; omega)
    rw [← hsucc_eq]
    exact le_trans hprev (le_trans (p.ordered ℓ).1 (le_trans (p.ordered ℓ).2.1 (p.ordered ℓ).2.2))

private lemma agentParam_times_mem_Icc' {M n : ℕ} {T : ℝ} (p : AgentParam M n T) :
    (∀ k : Fin (n + 1), p.tBar k ∈ Icc (0 : ℝ) T) ∧
    (∀ ℓ : Fin n, p.tCheck ℓ ∈ Icc (0 : ℝ) T) ∧
    (∀ ℓ : Fin n, p.tHat ℓ ∈ Icc (0 : ℝ) T) := by
  have htBar : ∀ k : Fin (n + 1), p.tBar k ∈ Icc (0 : ℝ) T := fun k ↦
    ⟨le_trans (le_of_eq p.tBar_zero.symm) (agentParam_tBar_mono' p (Fin.zero_le k)),
     le_trans (agentParam_tBar_mono' p (Fin.le_last k)) (le_of_eq p.tBar_last)⟩
  refine ⟨htBar, fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
  · exact ⟨le_trans (htBar ℓ.castSucc).1 (p.ordered ℓ).1,
      le_trans (le_trans (p.ordered ℓ).2.1 (p.ordered ℓ).2.2) (htBar ℓ.succ).2⟩
  · exact ⟨le_trans (htBar ℓ.castSucc).1 (le_trans (p.ordered ℓ).1 (p.ordered ℓ).2.1),
      le_trans (p.ordered ℓ).2.2 (htBar ℓ.succ).2⟩

private lemma agentParamToControl_eq_on_Ioo' {M n : ℕ} {T : ℝ}
    (dϑ : Fin M → ℝ → ℝ) (p : AgentParam M n T) (ℓ : Fin n) :
    (∀ τ ∈ Ioo (p.tBar ℓ.castSucc) (p.tCheck ℓ),
      agentParamToControl dϑ p τ = signFlagToReal (p.sign1 ℓ)) ∧
    (∀ τ ∈ Ioo (p.tCheck ℓ) (p.tHat ℓ),
      agentParamToControl dϑ p τ = dϑ (p.targetIdx ℓ) τ) ∧
    (∀ τ ∈ Ioo (p.tHat ℓ) (p.tBar ℓ.succ),
      agentParamToControl dϑ p τ = signFlagToReal (p.sign2 ℓ)) := by
  have hother : ∀ ℓ' : Fin n, ℓ' ≠ ℓ →
      ∀ τ ∈ Ico (p.tBar ℓ.castSucc) (p.tBar ℓ.succ),
        (Ico (p.tBar ℓ'.castSucc) (p.tCheck ℓ')).indicator
          (fun _ ↦ signFlagToReal (p.sign1 ℓ')) τ +
        (Ico (p.tCheck ℓ') (p.tHat ℓ')).indicator (dϑ (p.targetIdx ℓ')) τ +
        (Ico (p.tHat ℓ') (p.tBar ℓ'.succ)).indicator
          (fun _ ↦ signFlagToReal (p.sign2 ℓ')) τ = 0 := by
    intro ℓ' hne τ hτ
    have hnot : τ ∉ Ico (p.tBar ℓ'.castSucc) (p.tBar ℓ'.succ) := by
      intro hτ'
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : p.tBar ℓ'.succ ≤ p.tBar ℓ.castSucc :=
          agentParam_tBar_mono' p (Nat.succ_le_of_lt hlt)
        linarith [hτ'.2, hτ.1]
      · have hle : p.tBar ℓ.succ ≤ p.tBar ℓ'.castSucc :=
          agentParam_tBar_mono' p (Nat.succ_le_of_lt hgt)
        linarith [hτ.2, hτ'.1]
    have h1 : τ ∉ Ico (p.tBar ℓ'.castSucc) (p.tCheck ℓ') := fun h ↦
      hnot ⟨h.1, lt_of_lt_of_le h.2 (le_trans (p.ordered ℓ').2.1 (p.ordered ℓ').2.2)⟩
    have h2 : τ ∉ Ico (p.tCheck ℓ') (p.tHat ℓ') := fun h ↦
      hnot ⟨le_trans (p.ordered ℓ').1 h.1, lt_of_lt_of_le h.2 (p.ordered ℓ').2.2⟩
    have h3 : τ ∉ Ico (p.tHat ℓ') (p.tBar ℓ'.succ) := fun h ↦
      hnot ⟨le_trans (p.ordered ℓ').1 (le_trans (p.ordered ℓ').2.1 h.1), h.2⟩
    simp [h1, h2, h3]
  refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hτb : τ ∈ Ico (p.tBar ℓ.castSucc) (p.tBar ℓ.succ) :=
      ⟨hτ.1.le, lt_of_lt_of_le hτ.2 (le_trans (p.ordered ℓ).2.1 (p.ordered ℓ).2.2)⟩
    rw [agentParamToControl_def, Finset.sum_eq_single ℓ]
    · have h1 : τ ∈ Ico (p.tBar ℓ.castSucc) (p.tCheck ℓ) := ⟨hτ.1.le, hτ.2⟩
      have h2 : τ ∉ Ico (p.tCheck ℓ) (p.tHat ℓ) := fun h ↦ not_lt_of_ge h.1 hτ.2
      have h3 : τ ∉ Ico (p.tHat ℓ) (p.tBar ℓ.succ) := fun h ↦
        not_lt_of_ge (le_trans (p.ordered ℓ).2.1 h.1) hτ.2
      simp [h1, h2, h3]
    · intro ℓ' _ hne; exact hother ℓ' hne τ hτb
    · intro hmem; exact absurd (Finset.mem_univ ℓ) hmem
  · have hτb : τ ∈ Ico (p.tBar ℓ.castSucc) (p.tBar ℓ.succ) :=
      ⟨le_trans (p.ordered ℓ).1 hτ.1.le, lt_of_lt_of_le hτ.2 (p.ordered ℓ).2.2⟩
    rw [agentParamToControl_def, Finset.sum_eq_single ℓ]
    · have h1 : τ ∉ Ico (p.tBar ℓ.castSucc) (p.tCheck ℓ) := fun h ↦ not_lt_of_ge hτ.1.le h.2
      have h2 : τ ∈ Ico (p.tCheck ℓ) (p.tHat ℓ) := ⟨hτ.1.le, hτ.2⟩
      have h3 : τ ∉ Ico (p.tHat ℓ) (p.tBar ℓ.succ) := fun h ↦ not_lt_of_ge h.1 hτ.2
      simp [h1, h2, h3]
    · intro ℓ' _ hne; exact hother ℓ' hne τ hτb
    · intro hmem; exact absurd (Finset.mem_univ ℓ) hmem
  · have hτb : τ ∈ Ico (p.tBar ℓ.castSucc) (p.tBar ℓ.succ) :=
      ⟨le_trans (p.ordered ℓ).1 (le_trans (p.ordered ℓ).2.1 hτ.1.le), hτ.2⟩
    rw [agentParamToControl_def, Finset.sum_eq_single ℓ]
    · have h1 : τ ∉ Ico (p.tBar ℓ.castSucc) (p.tCheck ℓ) := fun h ↦
        not_lt_of_ge (le_trans (p.ordered ℓ).2.1 hτ.1.le) h.2
      have h2 : τ ∉ Ico (p.tCheck ℓ) (p.tHat ℓ) := fun h ↦ not_lt_of_ge hτ.1.le h.2
      have h3 : τ ∈ Ico (p.tHat ℓ) (p.tBar ℓ.succ) := ⟨hτ.1.le, hτ.2⟩
      simp [h1, h2, h3]
    · intro ℓ' _ hne; exact hother ℓ' hne τ hτb
    · intro hmem; exact absurd (Finset.mem_univ ℓ) hmem

/-! ### Exact Stagewise Trajectory of `OptimalParam` -/

private lemma agentTraj_optimalParamControl_stage {L M : ℕ} {T : ℝ}
    (s₀ : ℝ) {dϑ : Fin M → ℝ → ℝ} (hdϑ_meas : ∀ i, Measurable (dϑ i))
    (hdϑ_bnd : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, |dϑ i t| ≤ 1)
    (p : OptimalParam L M) (ℓ : Fin L) (hEnd : optIntervalEnd s₀ dϑ p ℓ ≤ T)
    (hStart : agentTraj (fun _ : Fin 1 ↦ s₀) (fun _ ↦ optimalParamControl s₀ dϑ p) 0
      (optSwitchStart s₀ dϑ p ℓ.val) = (optState s₀ dϑ p ℓ.val).2) :
    agentTraj (fun _ : Fin 1 ↦ s₀) (fun _ ↦ optimalParamControl s₀ dϑ p) 0
      (optTrackStart s₀ dϑ p ℓ) = p.ψ ℓ ∧
    agentTraj (fun _ : Fin 1 ↦ s₀) (fun _ ↦ optimalParamControl s₀ dϑ p) 0
      (optIntervalEnd s₀ dϑ p ℓ) =
      p.ψ ℓ + ∫ σ in (optTrackStart s₀ dϑ p ℓ)..(optIntervalEnd s₀ dϑ p ℓ),
        ∑ i : Fin M, p.α ℓ i * dϑ i σ := by
  have hu := optimalParamControl_mem_admissibleControl s₀ hdϑ_meas hdϑ_bnd p
  set t₀ := optSwitchStart s₀ dϑ p ℓ.val
  set t₁ := optTrackStart s₀ dϑ p ℓ
  set t₂ := optIntervalEnd s₀ dϑ p ℓ
  have ht₀0 : 0 ≤ t₀ := optSwitchStart_zero s₀ dϑ p ▸ optSwitchStart_mono s₀ dϑ p (Nat.zero_le _)
  have ht₀₁ : t₀ ≤ t₁ := optSwitchStart_le_optTrackStart s₀ dϑ p ℓ
  have ht₁₂ : t₁ ≤ t₂ := optTrackStart_le_optIntervalEnd s₀ dϑ p ℓ
  have ht₀Icc : t₀ ∈ Icc (0 : ℝ) T := ⟨ht₀0, le_trans (le_trans ht₀₁ ht₁₂) hEnd⟩
  have ht₁Icc : t₁ ∈ Icc (0 : ℝ) T := ⟨le_trans ht₀0 ht₀₁, le_trans ht₁₂ hEnd⟩
  have ht₂Icc : t₂ ∈ Icc (0 : ℝ) T := ⟨le_trans ht₀0 (le_trans ht₀₁ ht₁₂), hEnd⟩
  have hsub1 := agentTraj_sub_eq_integral_of_Ioo (fun _ : Fin 1 ↦ s₀)
    (u := fun _ ↦ optimalParamControl s₀ dϑ p) (j := 0) hu ht₀Icc ht₁Icc ht₀₁
    (g := fun _ ↦ Real.sign (p.ψ ℓ - (optState s₀ dϑ p ℓ.val).2))
    fun σ hσ ↦ optimalParamControl_eq_sign s₀ dϑ p ⟨hσ.1.le, hσ.2⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, hStart,
    show t₁ - t₀ = |p.ψ ℓ - (optState s₀ dϑ p ℓ.val).2| by
      rw [show t₁ = optTrackStart s₀ dϑ p ℓ from rfl,
        show t₀ = optSwitchStart s₀ dϑ p ℓ.val from rfl, optTrackStart_def]; ring,
    abs_mul_sign_self] at hsub1
  have htrack_pos : agentTraj (fun _ : Fin 1 ↦ s₀) (fun _ ↦ optimalParamControl s₀ dϑ p) 0 t₁ =
      p.ψ ℓ := by
    linarith
  have hsub2 := agentTraj_sub_eq_integral_of_Ioo (fun _ : Fin 1 ↦ s₀)
    (u := fun _ ↦ optimalParamControl s₀ dϑ p) (j := 0) hu ht₁Icc ht₂Icc ht₁₂
    (g := fun σ ↦ ∑ i : Fin M, p.α ℓ i * dϑ i σ)
    fun σ hσ ↦ optimalParamControl_eq_track s₀ dϑ p ⟨hσ.1.le, hσ.2⟩
  rw [htrack_pos] at hsub2
  exact ⟨htrack_pos, by linarith⟩

/-- At every stage boundary `k ≤ L`, the induced trajectory of `optimalParamControl s₀ dϑ p`
equals `(optState s₀ dϑ p k).2`. -/
theorem agentTraj_optimalParamControl_optSwitchStart {L M : ℕ} {T : ℝ}
    (s₀ : ℝ) {dϑ : Fin M → ℝ → ℝ} (hdϑ_meas : ∀ i, Measurable (dϑ i))
    (hdϑ_bnd : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, |dϑ i t| ≤ 1)
    (p : OptimalParam L M) (hT : optSwitchStart s₀ dϑ p L ≤ T) :
    ∀ k ≤ L,
      agentTraj (fun _ : Fin 1 ↦ s₀) (fun _ ↦ optimalParamControl s₀ dϑ p) 0
        (optSwitchStart s₀ dϑ p k) = (optState s₀ dϑ p k).2 := by
  intro k hk
  induction k with
  | zero => simp [optSwitchStart_def, optState_zero]
  | succ k ih =>
    have hkL : k < L := Nat.lt_of_succ_le hk
    let ℓ : Fin L := ⟨k, hkL⟩
    have hEnd : optIntervalEnd s₀ dϑ p ℓ ≤ T :=
      (optSwitchStart_succ s₀ dϑ p ℓ) ▸ le_trans (optSwitchStart_mono s₀ dϑ p hk) hT
    have hstep := (agentTraj_optimalParamControl_stage s₀ hdϑ_meas hdϑ_bnd p ℓ hEnd
      (ih (Nat.le_of_succ_le hk))).2
    rw [optSwitchStart_succ s₀ dϑ p ℓ, hstep]
    simp [optState_succ, hkL, optIntervalEnd_def, optTrackStart_def, optSwitchStart_def]; rfl

/-- At every target-tracking start time `optTrackStart s₀ dϑ p ℓ`, the induced trajectory of
`optimalParamControl s₀ dϑ p` equals `p.ψ ℓ`. -/
theorem agentTraj_optimalParamControl_optTrackStart {L M : ℕ} {T : ℝ}
    (s₀ : ℝ) {dϑ : Fin M → ℝ → ℝ} (hdϑ_meas : ∀ i, Measurable (dϑ i))
    (hdϑ_bnd : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, |dϑ i t| ≤ 1)
    (p : OptimalParam L M) (hT : optSwitchStart s₀ dϑ p L ≤ T) (ℓ : Fin L) :
    agentTraj (fun _ : Fin 1 ↦ s₀) (fun _ ↦ optimalParamControl s₀ dϑ p) 0
      (optTrackStart s₀ dϑ p ℓ) = p.ψ ℓ := by
  have hEnd : optIntervalEnd s₀ dϑ p ℓ ≤ T :=
    (optSwitchStart_succ s₀ dϑ p ℓ) ▸
      le_trans (optSwitchStart_mono s₀ dϑ p (Nat.succ_le_of_lt ℓ.isLt)) hT
  exact (agentTraj_optimalParamControl_stage s₀ hdϑ_meas hdϑ_bnd p ℓ hEnd
    (agentTraj_optimalParamControl_optSwitchStart s₀ hdϑ_meas hdϑ_bnd p hT
      ℓ.val ℓ.isLt.le)).1

/-! ### Theorem 1 Containment in `OptimalParam` (`sections/parametrization.tex`) -/

private lemma target_abs_sub_le_of_sa {N M : ℕ} {T : ℝ} {r : Fin N → ℝ}
    {dϑ ϑ : Fin M → ℝ → ℝ} {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin)
    (i : Fin M) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    |ϑ i b - ϑ i a| ≤ |b - a| := by
  have hbnd : ∀ x ∈ uIcc a b, ‖dϑ i x‖ ≤ (1 : ℝ) := fun x hx ↦ by
    rw [Real.norm_eq_abs]; exact hSA.target_vel_bound x (uIcc_subset_Icc ha hb hx) i
  have h := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (hSA.target_hasDerivAt i x).hasDerivWithinAt) hbnd left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using h

private lemma target_sub_eq_integral_of_sa {N M : ℕ} {T : ℝ} {r : Fin N → ℝ}
    {dϑ ϑ : Fin M → ℝ → ℝ} {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin)
    (i : Fin M) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    ϑ i b - ϑ i a = ∫ σ in a..b, dϑ i σ := by
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hSA.target_hasDerivAt i x) ?_).symm
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ)) intervalIntegrable_const
    (hSA.measurable_dϑ i).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [Real.norm_eq_abs]
  exact hSA.target_vel_bound x (uIcc_subset_Icc ha hb (uIoc_subset_uIcc hx)) i

private lemma exists_arrival_of_end_eq_target {N M : ℕ} {T : ℝ} {r : Fin N → ℝ}
    {dϑ ϑ : Fin M → ℝ → ℝ} {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin)
    (s₀ : Fin N → ℝ) {u : Fin N → ℝ → ℝ} {j : Fin N} (hu : u j ∈ AdmissibleControl T)
    (i : Fin M) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hend : agentTraj s₀ u j b = ϑ i b) :
    let s_a := agentTraj s₀ u j a
    let γ₁ := Real.sign (ϑ i a - s_a)
    ∃ t_c ∈ Icc a b,
      s_a + γ₁ * (t_c - a) = ϑ i t_c ∧ (a < t_c → γ₁ ≠ 0) ∧
      ∀ t ∈ Icc a t_c, |ϑ i t - (s_a + γ₁ * (t - a))| ≤ |ϑ i t - agentTraj s₀ u j t| := by
  dsimp only
  set s_a := agentTraj s₀ u j a
  set γ₁ := Real.sign (ϑ i a - s_a)
  have haIcc : a ∈ Icc (0 : ℝ) T := ⟨ha0, le_trans hab hbT⟩
  have hbIcc : b ∈ Icc (0 : ℝ) T := ⟨le_trans ha0 hab, hbT⟩
  have hcont_ϑ : Continuous (ϑ i) :=
    continuous_iff_continuousAt.2 fun t ↦ (hSA.target_hasDerivAt i t).continuousAt
  have hstep_ab := abs_le.1 (agentTraj_abs_sub_le s₀ hu haIcc hbIcc)
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at hstep_ab
  rcases lt_trichotomy (ϑ i a - s_a) 0 with hneg | hzero | hpos
  · have hγ : γ₁ = -1 := Real.sign_of_neg hneg
    let f : ℝ → ℝ := fun x ↦ s_a + γ₁ * (x - a) - ϑ i x
    have hf_cont : ContinuousOn f (Icc a b) :=
      ((continuous_const.add (continuous_const.mul
        (continuous_id.sub continuous_const))).sub hcont_ϑ).continuousOn
    have h0 : (0 : ℝ) ∈ Icc (f b) (f a) :=
      ⟨by dsimp [f]; rw [hγ]; linarith [hend, hstep_ab.1], by dsimp [f]; linarith⟩
    obtain ⟨t_c, ht_c, hftc⟩ := intermediate_value_Icc' hab hf_cont h0
    refine ⟨t_c, ht_c, sub_eq_zero.1 hftc, fun _ ↦ by rw [hγ]; norm_num, fun t ht ↦ ?_⟩
    have htIcc : t ∈ Icc (0 : ℝ) T := ⟨le_trans ha0 ht.1, le_trans (le_trans ht.2 ht_c.2) hbT⟩
    have htcIcc : t_c ∈ Icc (0 : ℝ) T := ⟨le_trans ha0 ht_c.1, le_trans ht_c.2 hbT⟩
    have hϑ := abs_le.1 (target_abs_sub_le_of_sa hSA i htIcc htcIcc)
    have hs := abs_le.1 (agentTraj_abs_sub_le s₀ hu haIcc htIcc)
    rw [abs_of_nonneg (sub_nonneg.2 ht.2)] at hϑ
    rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at hs
    have heq : s_a - (t_c - a) = ϑ i t_c := by
      have h0 : f t_c = 0 := hftc; dsimp [f] at h0; rw [hγ] at h0; linarith
    have h1 : ϑ i t ≤ s_a + γ₁ * (t - a) := by rw [hγ]; linarith [hϑ.2, heq]
    have h2 : s_a + γ₁ * (t - a) ≤ agentTraj s₀ u j t := by rw [hγ]; linarith [hs.1]
    rw [abs_of_nonpos (sub_nonpos.2 h1), abs_of_nonpos (sub_nonpos.2 (le_trans h1 h2))]
    linarith
  · have hγ : γ₁ = 0 := Real.sign_eq_zero_iff.2 hzero
    refine ⟨a, left_mem_Icc.2 hab, ?_, fun hlt ↦ absurd hlt (lt_irrefl a), fun t ht ↦ ?_⟩
    · simp [hγ]; linarith
    · have hta : t = a := le_antisymm ht.2 ht.1; subst hta; simp [hγ]; linarith
  · have hγ : γ₁ = 1 := Real.sign_of_pos hpos
    let f : ℝ → ℝ := fun x ↦ s_a + γ₁ * (x - a) - ϑ i x
    have hf_cont : ContinuousOn f (Icc a b) :=
      ((continuous_const.add (continuous_const.mul
        (continuous_id.sub continuous_const))).sub hcont_ϑ).continuousOn
    have h0 : (0 : ℝ) ∈ Icc (f a) (f b) :=
      ⟨by dsimp [f]; linarith, by dsimp [f]; rw [hγ]; linarith [hend, hstep_ab.2]⟩
    obtain ⟨t_c, ht_c, hftc⟩ := intermediate_value_Icc hab hf_cont h0
    refine ⟨t_c, ht_c, sub_eq_zero.1 hftc, fun _ ↦ by rw [hγ]; norm_num, fun t ht ↦ ?_⟩
    have htIcc : t ∈ Icc (0 : ℝ) T := ⟨le_trans ha0 ht.1, le_trans (le_trans ht.2 ht_c.2) hbT⟩
    have htcIcc : t_c ∈ Icc (0 : ℝ) T := ⟨le_trans ha0 ht_c.1, le_trans ht_c.2 hbT⟩
    have hϑ := abs_le.1 (target_abs_sub_le_of_sa hSA i htIcc htcIcc)
    have hs := abs_le.1 (agentTraj_abs_sub_le s₀ hu haIcc htIcc)
    rw [abs_of_nonneg (sub_nonneg.2 ht.2)] at hϑ
    rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at hs
    have heq : s_a + (t_c - a) = ϑ i t_c := by
      have h0 : f t_c = 0 := hftc; dsimp [f] at h0; rw [hγ] at h0; linarith
    have h1 : s_a + γ₁ * (t - a) ≤ ϑ i t := by rw [hγ]; linarith [hϑ.1, heq]
    have h2 : agentTraj s₀ u j t ≤ s_a + γ₁ * (t - a) := by rw [hγ]; linarith [hs.2]
    rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 (le_trans h2 h1))]
    linarith

private lemma exists_departure_of_start_eq_target {N M : ℕ} {T : ℝ} {r : Fin N → ℝ}
    {dϑ ϑ : Fin M → ℝ → ℝ} {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin)
    (s₀ : Fin N → ℝ) {u : Fin N → ℝ → ℝ} {j : Fin N} (hu : u j ∈ AdmissibleControl T)
    (i : Fin M) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hstart : agentTraj s₀ u j a = ϑ i a) :
    let s_b := agentTraj s₀ u j b
    let γ₂ := Real.sign (s_b - ϑ i b)
    ∃ t_h ∈ Icc a b,
      ϑ i t_h + γ₂ * (b - t_h) = s_b ∧ (t_h < b → γ₂ ≠ 0) ∧
      ∀ t ∈ Icc t_h b, |ϑ i t - (ϑ i t_h + γ₂ * (t - t_h))| ≤ |ϑ i t - agentTraj s₀ u j t| := by
  dsimp only
  set s_b := agentTraj s₀ u j b
  set γ₂ := Real.sign (s_b - ϑ i b)
  have haIcc : a ∈ Icc (0 : ℝ) T := ⟨ha0, le_trans hab hbT⟩
  have hbIcc : b ∈ Icc (0 : ℝ) T := ⟨le_trans ha0 hab, hbT⟩
  have hcont_ϑ : Continuous (ϑ i) :=
    continuous_iff_continuousAt.2 fun t ↦ (hSA.target_hasDerivAt i t).continuousAt
  have hstep_ab := abs_le.1 (agentTraj_abs_sub_le s₀ hu haIcc hbIcc)
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at hstep_ab
  rcases lt_trichotomy (s_b - ϑ i b) 0 with hneg | hzero | hpos
  · have hγ : γ₂ = -1 := Real.sign_of_neg hneg
    let g : ℝ → ℝ := fun x ↦ ϑ i x + γ₂ * (b - x) - s_b
    have hg_cont : ContinuousOn g (Icc a b) :=
      ((hcont_ϑ.add (continuous_const.mul
        (continuous_const.sub continuous_id))).sub continuous_const).continuousOn
    have h0 : (0 : ℝ) ∈ Icc (g a) (g b) :=
      ⟨by dsimp [g]; rw [hγ]; linarith [hstart, hstep_ab.1], by dsimp [g]; linarith⟩
    obtain ⟨t_h, ht_h, hgth⟩ := intermediate_value_Icc hab hg_cont h0
    refine ⟨t_h, ht_h, sub_eq_zero.1 hgth, fun _ ↦ by rw [hγ]; norm_num, fun t ht ↦ ?_⟩
    have htIcc : t ∈ Icc (0 : ℝ) T := ⟨le_trans ha0 (le_trans ht_h.1 ht.1), le_trans ht.2 hbT⟩
    have hthIcc : t_h ∈ Icc (0 : ℝ) T := ⟨le_trans ha0 ht_h.1, le_trans ht_h.2 hbT⟩
    have hϑ := abs_le.1 (target_abs_sub_le_of_sa hSA i hthIcc htIcc)
    have hs := abs_le.1 (agentTraj_abs_sub_le s₀ hu htIcc hbIcc)
    rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at hϑ
    rw [abs_of_nonneg (sub_nonneg.2 ht.2)] at hs
    have heq : ϑ i t_h - (b - t_h) = s_b := by
      have h0 : g t_h = 0 := hgth; dsimp [g] at h0; rw [hγ] at h0; linarith
    have h1 : ϑ i t_h + γ₂ * (t - t_h) ≤ ϑ i t := by rw [hγ]; linarith [hϑ.1]
    have h2 : agentTraj s₀ u j t ≤ ϑ i t_h + γ₂ * (t - t_h) := by rw [hγ]; linarith [hs.1, heq]
    rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 (le_trans h2 h1))]
    linarith
  · have hγ : γ₂ = 0 := Real.sign_eq_zero_iff.2 hzero
    refine ⟨b, right_mem_Icc.2 hab, ?_, fun hlt ↦ absurd hlt (lt_irrefl b), fun t ht ↦ ?_⟩
    · simp [hγ]; linarith
    · have htb : t = b := le_antisymm ht.2 ht.1; subst htb; simp [hγ]
  · have hγ : γ₂ = 1 := Real.sign_of_pos hpos
    let g : ℝ → ℝ := fun x ↦ ϑ i x + γ₂ * (b - x) - s_b
    have hg_cont : ContinuousOn g (Icc a b) :=
      ((hcont_ϑ.add (continuous_const.mul
        (continuous_const.sub continuous_id))).sub continuous_const).continuousOn
    have h0 : (0 : ℝ) ∈ Icc (g b) (g a) :=
      ⟨by dsimp [g]; linarith, by dsimp [g]; rw [hγ]; linarith [hstart, hstep_ab.2]⟩
    obtain ⟨t_h, ht_h, hgth⟩ := intermediate_value_Icc' hab hg_cont h0
    refine ⟨t_h, ht_h, sub_eq_zero.1 hgth, fun _ ↦ by rw [hγ]; norm_num, fun t ht ↦ ?_⟩
    have htIcc : t ∈ Icc (0 : ℝ) T := ⟨le_trans ha0 (le_trans ht_h.1 ht.1), le_trans ht.2 hbT⟩
    have hthIcc : t_h ∈ Icc (0 : ℝ) T := ⟨le_trans ha0 ht_h.1, le_trans ht_h.2 hbT⟩
    have hϑ := abs_le.1 (target_abs_sub_le_of_sa hSA i hthIcc htIcc)
    have hs := abs_le.1 (agentTraj_abs_sub_le s₀ hu htIcc hbIcc)
    rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at hϑ
    rw [abs_of_nonneg (sub_nonneg.2 ht.2)] at hs
    have heq : ϑ i t_h + (b - t_h) = s_b := by
      have h0 : g t_h = 0 := hgth; dsimp [g] at h0; rw [hγ] at h0; linarith
    have h1 : ϑ i t ≤ ϑ i t_h + γ₂ * (t - t_h) := by rw [hγ]; linarith [hϑ.2]
    have h2 : ϑ i t_h + γ₂ * (t - t_h) ≤ agentTraj s₀ u j t := by rw [hγ]; linarith [hs.2, heq]
    rw [abs_of_nonpos (sub_nonpos.2 h1), abs_of_nonpos (sub_nonpos.2 (le_trans h1 h2))]
    linarith

private lemma exists_nondeg_agentParam {N M : ℕ} {T Δmin : ℝ} {r : Fin N → ℝ}
    {dϑ ϑ : Fin M → ℝ → ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) [NeZero M]
    (s₀ : Fin N → ℝ) {u : Fin N → ℝ → ℝ} {j : Fin N} (hu : u j ∈ AdmissibleControl T) :
    let n := maxSensingBlocks T Δmin
    ∃ p : AgentParam M n T,
      (∀ ℓ : Fin n, p.tBar ℓ.castSucc < p.tCheck ℓ → signFlagToReal (p.sign1 ℓ) ≠ 0) ∧
      (∀ ℓ : Fin n, p.tHat ℓ < p.tBar ℓ.succ → signFlagToReal (p.sign2 ℓ) ≠ 0) ∧
      ∀ i' : Fin M, ∀ t ∈ Icc (0 : ℝ) T,
        monitoringFun r j (ϑ i' t) (agentTraj s₀ u j t) ≤
          monitoringFun r j (ϑ i' t)
            (agentTraj (fun _ : Fin 1 ↦ s₀ j) (fun _ ↦ agentParamToControl dϑ p) 0 t) := by
  classical
  dsimp only
  set n := maxSensingBlocks T Δmin
  have hdϑ := hSA.measurable_dϑ
  obtain ⟨tBar, idx, htBar0, htBarLast, htBarMono, hSingle⟩ :=
    exists_singleTarget_partition hSA s₀ hu
  have htBar_le : ∀ a b : Fin (n + 1), a ≤ b → tBar a ≤ tBar b := by
    intro a b hab
    obtain ⟨m, hm⟩ : ∃ m : ℕ, b.val = a.val + m := Nat.exists_eq_add_of_le hab
    induction m generalizing b with
    | zero => have : a = b := Fin.ext (by omega); subst this; exact le_rfl
    | succ m ih =>
      have hlt : a.val + m < n := by omega
      let ℓ : Fin n := ⟨a.val + m, hlt⟩
      have hsucc_eq : ℓ.succ = b := Fin.ext (by dsimp [ℓ]; omega)
      rw [← hsucc_eq]
      exact le_trans (ih ℓ.castSucc (Nat.le_add_right _ _) rfl) (htBarMono ℓ)
  have htBar_Icc : ∀ k : Fin (n + 1), tBar k ∈ Icc (0 : ℝ) T := fun k ↦
    ⟨htBar0 ▸ htBar_le 0 k (Fin.zero_le k), htBarLast ▸ htBar_le k (Fin.last n) (Fin.le_last k)⟩
  have hblock_sw : ∀ ℓ : Fin n,
      ∃ t_c t_h : ℝ,
        tBar ℓ.castSucc ≤ t_c ∧ t_c ≤ t_h ∧ t_h ≤ tBar ℓ.succ ∧
        (tBar ℓ.castSucc < t_c →
          Real.sign (ϑ (idx ℓ) (tBar ℓ.castSucc) - agentTraj s₀ u j (tBar ℓ.castSucc)) ≠ 0) ∧
        (t_h < tBar ℓ.succ →
          Real.sign (agentTraj s₀ u j (tBar ℓ.succ) - ϑ (idx ℓ) (tBar ℓ.succ)) ≠ 0) ∧
        (let w := singleTargetBangTrackBangControl u j (idx ℓ) dϑ ϑ s₀
          (tBar ℓ.castSucc) (tBar ℓ.succ) t_c t_h
         agentTraj s₀ w j (tBar ℓ.succ) = agentTraj s₀ u j (tBar ℓ.succ) ∧
         ∀ t ∈ Ioo (tBar ℓ.castSucc) (tBar ℓ.succ),
           |ϑ (idx ℓ) t - agentTraj s₀ w j t| ≤ |ϑ (idx ℓ) t - agentTraj s₀ u j t|) := by
    intro ℓ
    set a := tBar ℓ.castSucc; set b := tBar ℓ.succ; set i := idx ℓ
    set s_a := agentTraj s₀ u j a; set s_b := agentTraj s₀ u j b
    set γ₁ := Real.sign (ϑ i a - s_a); set γ₂ := Real.sign (s_b - ϑ i b)
    have ha0 := (htBar_Icc ℓ.castSucc).1; have hab := htBarMono ℓ; have hbT := (htBar_Icc ℓ.succ).2
    by_cases hγ : γ₁ ≠ 0 ∧ γ₂ ≠ 0
    · set sw := singleTargetSwitchingTimes u j i ϑ s₀ a b
      obtain ⟨h1, h2, h12, hend, _, hdist⟩ :=
        singleTargetSwitchingTimes_props hSA s₀ hu ha0 hab hbT
      exact ⟨sw.1, sw.2, h1.1, h12, h2.2, fun _ ↦ hγ.1, fun _ ↦ hγ.2, hend, hdist⟩
    · rw [not_and_or, not_not, not_not] at hγ
      rcases hγ with hγ1 | hγ2
      · have hs_a : s_a = ϑ i a := (sub_eq_zero.1 (Real.sign_eq_zero_iff.1 hγ1)).symm
        obtain ⟨t_h, hth, hreach, hne2, hdist2⟩ :=
          exists_departure_of_start_eq_target hSA s₀ hu i ha0 hab hbT hs_a
        refine ⟨a, t_h, le_rfl, hth.1, hth.2, fun hlt ↦ absurd hlt (lt_irrefl a), hne2, ?_⟩
        dsimp only
        set w := singleTargetBangTrackBangControl u j i dϑ ϑ s₀ a b a t_h
        have hw_adm : w j ∈ AdmissibleControl T :=
          singleTargetBangTrackBangControl_mem_admissibleControl (t₁ := a) (t₂ := b)
            (tCheck := a) (tHat := t_h) hu (hdϑ i)
            (fun t ht ↦ hSA.target_vel_bound t ht i) ϑ s₀
        have hw_a : agentTraj s₀ w j a = ϑ i a := by
          rw [agentTraj_def]; dsimp [s_a] at hs_a; rw [← hs_a, agentTraj_def]; congr 1
          refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
          rw [uIcc_of_le ha0] at hσ
          exact singleTargetBangTrackBangControl_of_not_mem_Ioo _ _ _ _ _ _ _ _ _ _ _
            fun hmem ↦ not_lt_of_ge hσ.2 hmem.1
        have hthIcc : t_h ∈ Icc (0 : ℝ) T := ⟨le_trans ha0 hth.1, le_trans hth.2 hbT⟩
        have hw_track : ∀ t ∈ Icc a t_h, agentTraj s₀ w j t = ϑ i t := by
          intro t ht
          have htIcc : t ∈ Icc (0 : ℝ) T := ⟨le_trans ha0 ht.1, le_trans (le_trans ht.2 hth.2) hbT⟩
          have hsub := agentTraj_sub_eq_integral_of_Ioo s₀ hw_adm (htBar_Icc ℓ.castSucc) htIcc ht.1
            fun σ hσ ↦ singleTargetBangTrackBangControl_of_mem_Icc_mid _ _ _ _ _ _
              ⟨⟨hσ.1.le, le_trans hσ.2.le ht.2⟩, ⟨hσ.1, lt_of_lt_of_le hσ.2 (le_trans ht.2 hth.2)⟩⟩
          rw [← target_sub_eq_integral_of_sa hSA i (htBar_Icc ℓ.castSucc) htIcc, hw_a] at hsub
          linarith
        have hw_dep : ∀ t ∈ Icc t_h b, agentTraj s₀ w j t = ϑ i t_h + γ₂ * (t - t_h) := by
          intro t ht
          have htIcc : t ∈ Icc (0 : ℝ) T := ⟨le_trans ha0 (le_trans hth.1 ht.1), le_trans ht.2 hbT⟩
          have hsub := agentTraj_sub_eq_integral_of_Ioo s₀ hw_adm hthIcc htIcc ht.1
            fun σ hσ ↦ singleTargetBangTrackBangControl_of_mem_Ioo_right _ _ _ _ _ _ le_rfl hth.1
              ⟨hσ.1, lt_of_lt_of_le hσ.2 ht.2⟩
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm,
            hw_track t_h (right_mem_Icc.2 hth.1)] at hsub
          linarith
        refine ⟨by rw [hw_dep b (right_mem_Icc.2 hth.2), hreach], fun t ht ↦ ?_⟩
        rcases le_or_gt t t_h with hle | hgt
        · rw [hw_track t ⟨ht.1.le, hle⟩, sub_self, abs_zero]; exact abs_nonneg _
        · rw [hw_dep t ⟨hgt.le, ht.2.le⟩]; exact hdist2 t ⟨hgt.le, ht.2.le⟩
      · have hs_b : s_b = ϑ i b := sub_eq_zero.1 (Real.sign_eq_zero_iff.1 hγ2)
        obtain ⟨t_c, htc, hreach, hne1, hdist1⟩ :=
          exists_arrival_of_end_eq_target hSA s₀ hu i ha0 hab hbT hs_b
        refine ⟨t_c, b, htc.1, htc.2, le_rfl, hne1, fun hlt ↦ absurd hlt (lt_irrefl b), ?_⟩
        dsimp only
        set w := singleTargetBangTrackBangControl u j i dϑ ϑ s₀ a b t_c b
        have hw_adm : w j ∈ AdmissibleControl T :=
          singleTargetBangTrackBangControl_mem_admissibleControl (t₁ := a) (t₂ := b)
            (tCheck := t_c) (tHat := b) hu (hdϑ i)
            (fun t ht ↦ hSA.target_vel_bound t ht i) ϑ s₀
        have hw_a : agentTraj s₀ w j a = s_a := by
          rw [agentTraj_def]; dsimp [s_a]; rw [agentTraj_def]; congr 1
          refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
          rw [uIcc_of_le ha0] at hσ
          exact singleTargetBangTrackBangControl_of_not_mem_Ioo _ _ _ _ _ _ _ _ _ _ _
            fun hmem ↦ not_lt_of_ge hσ.2 hmem.1
        have htcIcc : t_c ∈ Icc (0 : ℝ) T := ⟨le_trans ha0 htc.1, le_trans htc.2 hbT⟩
        have hw_arr : ∀ t ∈ Icc a t_c, agentTraj s₀ w j t = s_a + γ₁ * (t - a) := by
          intro t ht
          have htIcc : t ∈ Icc (0 : ℝ) T := ⟨le_trans ha0 ht.1, le_trans (le_trans ht.2 htc.2) hbT⟩
          have hsub := agentTraj_sub_eq_integral_of_Ioo s₀ hw_adm (htBar_Icc ℓ.castSucc) htIcc ht.1
            fun σ hσ ↦ singleTargetBangTrackBangControl_of_mem_Ioo_left _ _ _ _ _ _
              le_rfl htc.2 ⟨hσ.1, lt_of_lt_of_le hσ.2 ht.2⟩
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm, hw_a] at hsub
          linarith
        have hw_track : ∀ t ∈ Icc t_c b, agentTraj s₀ w j t = ϑ i t := by
          intro t ht
          have htIcc : t ∈ Icc (0 : ℝ) T := ⟨le_trans ha0 (le_trans htc.1 ht.1), le_trans ht.2 hbT⟩
          have hsub := agentTraj_sub_eq_integral_of_Ioo s₀ hw_adm htcIcc htIcc ht.1
            fun σ hσ ↦ singleTargetBangTrackBangControl_of_mem_Icc_mid _ _ _ _ _ _
              ⟨⟨hσ.1.le, le_trans hσ.2.le ht.2⟩,
                ⟨lt_of_le_of_lt htc.1 hσ.1, lt_of_lt_of_le hσ.2 ht.2⟩⟩
          rw [← target_sub_eq_integral_of_sa hSA i htcIcc htIcc,
            hw_arr t_c (right_mem_Icc.2 htc.1), hreach] at hsub
          linarith
        refine ⟨by rw [hw_track b (right_mem_Icc.2 htc.2), hs_b], fun t ht ↦ ?_⟩
        rcases le_or_gt t t_c with hle | hgt
        · rw [hw_arr t ⟨ht.1.le, hle⟩]; exact hdist1 t ⟨ht.1.le, hle⟩
        · rw [hw_track t ⟨hgt.le, ht.2.le⟩, sub_self, abs_zero]; exact abs_nonneg _
  let p : AgentParam M n T :=
    { targetIdx := idx
      sign1 := fun ℓ ↦ realToSignFlag (ϑ (idx ℓ) (tBar ℓ.castSucc) -
        agentTraj s₀ u j (tBar ℓ.castSucc))
      sign2 := fun ℓ ↦ realToSignFlag (agentTraj s₀ u j (tBar ℓ.succ) -
        ϑ (idx ℓ) (tBar ℓ.succ))
      tBar := tBar, tCheck := fun ℓ ↦ (hblock_sw ℓ).choose
      tHat := fun ℓ ↦ (hblock_sw ℓ).choose_spec.choose
      tBar_zero := htBar0, tBar_last := htBarLast
      ordered := fun ℓ ↦ ⟨(hblock_sw ℓ).choose_spec.choose_spec.1,
        (hblock_sw ℓ).choose_spec.choose_spec.2.1, (hblock_sw ℓ).choose_spec.choose_spec.2.2.1⟩ }
  refine ⟨p, ?_, ?_, ?_⟩
  · intro ℓ hlt; simp only [p, signFlagToReal_realToSignFlag] at hlt ⊢
    exact (hblock_sw ℓ).choose_spec.choose_spec.2.2.2.1 hlt
  · intro ℓ hlt; simp only [p, signFlagToReal_realToSignFlag] at hlt ⊢
    exact (hblock_sw ℓ).choose_spec.choose_spec.2.2.2.2.1 hlt
  · let u' : Fin N → ℝ → ℝ := fun _ ↦ agentParamToControl dϑ p
    have hu' : u' j ∈ AdmissibleControl T := by
      have h : paramToControl dϑ (fun _ : Fin 1 ↦ p) 0 ∈ AdmissibleControl T :=
        paramToControl_mem_admissibleControl hdϑ (fun t ht i ↦ hSA.target_vel_bound t ht i)
          (fun _ : Fin 1 ↦ p) 0
      rw [paramToControl_def dϑ (fun _ : Fin 1 ↦ p) 0] at h
      exact h
    have htraj_block : ∀ ℓ : Fin n,
        agentTraj s₀ u' j (p.tBar ℓ.castSucc) = agentTraj s₀ u j (p.tBar ℓ.castSucc) →
        ∀ τ ∈ Icc (p.tBar ℓ.castSucc) (p.tBar ℓ.succ),
          agentTraj s₀ u' j τ =
            agentTraj s₀ (singleTargetBangTrackBangControl u j (p.targetIdx ℓ) dϑ ϑ s₀
              (p.tBar ℓ.castSucc) (p.tBar ℓ.succ) (p.tCheck ℓ) (p.tHat ℓ)) j τ := by
      intro ℓ hstart τ hτ
      set w := singleTargetBangTrackBangControl u j (p.targetIdx ℓ) dϑ ϑ s₀
        (p.tBar ℓ.castSucc) (p.tBar ℓ.succ) (p.tCheck ℓ) (p.tHat ℓ)
      have hw_adm : w j ∈ AdmissibleControl T :=
        singleTargetBangTrackBangControl_mem_admissibleControl (t₁ := p.tBar ℓ.castSucc)
          (t₂ := p.tBar ℓ.succ) (tCheck := p.tCheck ℓ) (tHat := p.tHat ℓ)
          hu (hdϑ (p.targetIdx ℓ)) (fun x hx ↦ hSA.target_vel_bound x hx (p.targetIdx ℓ)) ϑ s₀
      have hw_start : agentTraj s₀ w j (p.tBar ℓ.castSucc) =
          agentTraj s₀ u j (p.tBar ℓ.castSucc) := by
        rw [agentTraj_def, agentTraj_def]; congr 1
        refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
        rw [uIcc_of_le (htBar_Icc ℓ.castSucc).1] at hσ
        exact singleTargetBangTrackBangControl_of_not_mem_Ioo _ _ _ _ _ _ _ _ _ _ _
          fun hmem ↦ not_lt_of_ge hσ.2 hmem.1
      have hτIcc : τ ∈ Icc (0 : ℝ) T :=
        ⟨le_trans (htBar_Icc ℓ.castSucc).1 hτ.1, le_trans hτ.2 (htBar_Icc ℓ.succ).2⟩
      have hsub1 := agentTraj_sub s₀ hu' (htBar_Icc ℓ.castSucc) hτIcc
      have hsub2 := agentTraj_sub s₀ hw_adm (htBar_Icc ℓ.castSucc) hτIcc
      have hint : ∫ σ in (p.tBar ℓ.castSucc)..τ, u' j σ = ∫ σ in (p.tBar ℓ.castSucc)..τ, w j σ := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hτ.1]
        have hnull : volume ({p.tCheck ℓ, p.tHat ℓ, τ} : Set ℝ) = 0 :=
          (((Set.finite_singleton τ).insert (p.tHat ℓ)).insert (p.tCheck ℓ)).measure_zero volume
        have hae : ∀ᵐ σ : ℝ, σ ∉ ({p.tCheck ℓ, p.tHat ℓ, τ} : Set ℝ) := by
          rw [ae_iff]; simp only [Classical.not_not]; exact hnull
        filter_upwards [hae] with σ hne hσ
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
        have hσ_oo : σ ∈ Ioo (p.tBar ℓ.castSucc) (p.tBar ℓ.succ) :=
          ⟨hσ.1, lt_of_lt_of_le (lt_of_le_of_ne hσ.2 hne.2.2) hτ.2⟩
        rcases lt_or_gt_of_ne hne.1 with hlt_tc | hgt_tc
        · dsimp [u', w]
          rw [(agentParamToControl_eq_on_Ioo' dϑ p ℓ).1 σ ⟨hσ.1, hlt_tc⟩,
            singleTargetBangTrackBangControl_of_mem_Ioo_left _ _ _ _ _ _
              (p.ordered ℓ).2.2 (p.ordered ℓ).2.1 ⟨hσ.1, hlt_tc⟩]
          simp [p]
        · rcases lt_or_gt_of_ne hne.2.1 with hlt_th | hgt_th
          · dsimp [u', w]
            rw [(agentParamToControl_eq_on_Ioo' dϑ p ℓ).2.1 σ ⟨hgt_tc, hlt_th⟩,
              singleTargetBangTrackBangControl_of_mem_Icc_mid _ _ _ _ _ _
                ⟨⟨hgt_tc.le, hlt_th.le⟩, hσ_oo⟩]
          · dsimp [u', w]
            rw [(agentParamToControl_eq_on_Ioo' dϑ p ℓ).2.2 σ ⟨hgt_th, hσ_oo.2⟩,
              singleTargetBangTrackBangControl_of_mem_Ioo_right _ _ _ _ _ _
                (p.ordered ℓ).1 (p.ordered ℓ).2.1 ⟨hgt_th, hσ_oo.2⟩]
            simp [p]
      linarith
    have htraj_node : ∀ k : Fin (n + 1),
        agentTraj s₀ u' j (p.tBar k) = agentTraj s₀ u j (p.tBar k) := by
      intro k
      obtain ⟨m, hm⟩ : ∃ m : ℕ, k.val = m := ⟨k.val, rfl⟩
      induction m generalizing k with
      | zero => have hk0 : k = 0 := Fin.ext hm; subst hk0; simp [p.tBar_zero]
      | succ m ih =>
        have hlt : m < n := by omega
        let ℓ : Fin n := ⟨m, hlt⟩
        have hsucc_eq : ℓ.succ = k := Fin.ext (by dsimp [ℓ]; omega)
        rw [← hsucc_eq, htraj_block ℓ (ih ℓ.castSucc rfl) (p.tBar ℓ.succ)
          (right_mem_Icc.2
            (le_trans (p.ordered ℓ).1 (le_trans (p.ordered ℓ).2.1 (p.ordered ℓ).2.2)))]
        exact (hblock_sw ℓ).choose_spec.choose_spec.2.2.2.2.2.1
    intro i' t ht
    have hex_block : ∃ ℓ : Fin n, t ∈ Icc (p.tBar ℓ.castSucc) (p.tBar ℓ.succ) := by
      by_contra hnone; push Not at hnone
      have hgt_all : ∀ k : Fin (n + 1), p.tBar k ≤ t := by
        intro k; obtain ⟨m, hm⟩ : ∃ m : ℕ, k.val = m := ⟨k.val, rfl⟩
        induction m generalizing k with
        | zero => have hk0 : k = 0 := Fin.ext hm; subst hk0; rw [p.tBar_zero]; exact ht.1
        | succ m ih =>
          have hlt : m < n := by omega
          let ℓ : Fin n := ⟨m, hlt⟩
          have hsucc_eq : ℓ.succ = k := Fin.ext (by dsimp [ℓ]; omega)
          rw [← hsucc_eq]; by_contra hgt; push Not at hgt
          exact hnone ℓ ⟨ih ℓ.castSucc rfl, hgt.le⟩
      have ht_eq : t = T := le_antisymm ht.2 (by simpa [p.tBar_last] using hgt_all (Fin.last n))
      let ℓ_last : Fin n := ⟨n - 1, Nat.sub_lt (maxSensingBlocks_pos T Δmin) zero_lt_one⟩
      have hlast_succ : ℓ_last.succ = Fin.last n :=
        Fin.ext (Nat.sub_add_cancel (maxSensingBlocks_pos T Δmin))
      refine hnone ℓ_last ⟨ht_eq ▸ (htBar_Icc ℓ_last.castSucc).2, by rw [ht_eq, hlast_succ,
        p.tBar_last]⟩
    rcases hex_block with ⟨ℓ, htℓ⟩
    change monitoringFun r j (ϑ i' t) (agentTraj s₀ u j t) ≤
      monitoringFun r j (ϑ i' t) (agentTraj s₀ u' j t)
    by_cases ht_open : t ∈ Ioo (p.tBar ℓ.castSucc) (p.tBar ℓ.succ)
    · rw [htraj_block ℓ (htraj_node ℓ.castSucc) t htℓ]
      by_cases hi_eq : i' = p.targetIdx ℓ
      · rw [hi_eq]
        exact monitoringFun_anti_dist (hSA.pos_r j)
          ((hblock_sw ℓ).choose_spec.choose_spec.2.2.2.2.2.2 t ht_open)
      · rw [monitoringFun_eq_zero_of_le_abs (hSA.pos_r j) (hSingle ℓ t ht_open i' hi_eq)]
        exact monitoringFun_nonneg r j (ϑ i' t) _
    · rcases eq_or_lt_of_le htℓ.1 with h1 | h1
      · rw [← h1, htraj_node ℓ.castSucc]
      · rcases eq_or_lt_of_le htℓ.2 with h2 | h2
        · rw [h2, htraj_node ℓ.succ]
        · exact absurd ⟨h1, h2⟩ ht_open

private noncomputable def agentParamToOptimalParam {M n : ℕ} {T : ℝ}
    (s_init : ℝ) (dϑ : Fin M → ℝ → ℝ) (p : AgentParam M n T) : OptimalParam (2 * n) M :=
  let s : ℝ → ℝ := agentTraj (fun _ : Fin 1 ↦ s_init) (fun _ ↦ agentParamToControl dϑ p) 0
  { ψ := fun m ↦
      let ℓ : Fin n := ⟨m.val / 2, Nat.div_lt_of_lt_mul m.isLt⟩
      if m.val % 2 = 0 then s (p.tCheck ℓ) else s (p.tBar ℓ.succ)
    α := fun m ↦
      let ℓ : Fin n := ⟨m.val / 2, Nat.div_lt_of_lt_mul m.isLt⟩
      Pi.single (p.targetIdx ℓ) 1
    φ := fun m ↦
      let ℓ : Fin n := ⟨m.val / 2, Nat.div_lt_of_lt_mul m.isLt⟩
      if m.val % 2 = 0 then p.tHat ℓ - p.tCheck ℓ else 0
    alpha_mem := fun _ ↦ piSingle_mem_simplex _
    phi_nonneg := fun m ↦ by
      dsimp only; split_ifs
      · exact sub_nonneg.2 (p.ordered _).2.1
      · exact le_rfl }

private lemma agentParamToOptimalParam_trajectory_eq {M n : ℕ} {T : ℝ}
    (s_init : ℝ) (dϑ : Fin M → ℝ → ℝ)
    (p : AgentParam M n T) (hu_p : agentParamToControl dϑ p ∈ AdmissibleControl T)
    (hs1 : ∀ ℓ : Fin n, p.tBar ℓ.castSucc < p.tCheck ℓ → signFlagToReal (p.sign1 ℓ) ≠ 0)
    (hs2 : ∀ ℓ : Fin n, p.tHat ℓ < p.tBar ℓ.succ → signFlagToReal (p.sign2 ℓ) ≠ 0) :
    let q := agentParamToOptimalParam s_init dϑ p
    ∀ t ∈ Icc (0 : ℝ) T,
      agentTraj (fun _ : Fin 1 ↦ s_init) (fun _ ↦ optimalParamControl s_init dϑ q) 0 t =
        agentTraj (fun _ : Fin 1 ↦ s_init) (fun _ ↦ agentParamToControl dϑ p) 0 t := by
  dsimp only
  set q := agentParamToOptimalParam s_init dϑ p
  set u_p := agentParamToControl dϑ p
  set s := agentTraj (fun _ : Fin 1 ↦ s_init) (fun _ ↦ u_p) 0
  obtain ⟨htBar_Icc, htc_Icc, hth_Icc⟩ := agentParam_times_mem_Icc' p
  have hs_disp1 : ∀ ℓ : Fin n,
      s (p.tCheck ℓ) - s (p.tBar ℓ.castSucc) =
        (p.tCheck ℓ - p.tBar ℓ.castSucc) * signFlagToReal (p.sign1 ℓ) := by
    intro ℓ
    have hsub := agentTraj_sub_eq_integral_of_Ioo (fun _ : Fin 1 ↦ s_init) (u := fun _ ↦ u_p)
      (j := 0) hu_p (htBar_Icc ℓ.castSucc) (htc_Icc ℓ) (p.ordered ℓ).1
      (g := fun _ ↦ signFlagToReal (p.sign1 ℓ))
      (fun σ hσ ↦ (agentParamToControl_eq_on_Ioo' dϑ p ℓ).1 σ hσ)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hsub
    exact hsub
  have hs_disp2 : ∀ ℓ : Fin n,
      s (p.tHat ℓ) - s (p.tCheck ℓ) =
        ∫ σ in (p.tCheck ℓ)..(p.tHat ℓ), dϑ (p.targetIdx ℓ) σ := fun ℓ ↦
    agentTraj_sub_eq_integral_of_Ioo (fun _ : Fin 1 ↦ s_init) (u := fun _ ↦ u_p)
      (j := 0) hu_p (htc_Icc ℓ) (hth_Icc ℓ) (p.ordered ℓ).2.1
      (g := dϑ (p.targetIdx ℓ))
      (fun σ hσ ↦ (agentParamToControl_eq_on_Ioo' dϑ p ℓ).2.1 σ hσ)
  have hs_disp3 : ∀ ℓ : Fin n,
      s (p.tBar ℓ.succ) - s (p.tHat ℓ) =
        (p.tBar ℓ.succ - p.tHat ℓ) * signFlagToReal (p.sign2 ℓ) := by
    intro ℓ
    have hsub := agentTraj_sub_eq_integral_of_Ioo (fun _ : Fin 1 ↦ s_init) (u := fun _ ↦ u_p)
      (j := 0) hu_p (hth_Icc ℓ) (htBar_Icc ℓ.succ) (p.ordered ℓ).2.2
      (g := fun _ ↦ signFlagToReal (p.sign2 ℓ))
      (fun σ hσ ↦ (agentParamToControl_eq_on_Ioo' dϑ p ℓ).2.2 σ hσ)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hsub
    exact hsub
  have hstages : ∀ (k : ℕ) (hk : k ≤ n),
      optState s_init dϑ q (2 * k) =
        (p.tBar ⟨k, Nat.lt_succ_of_le hk⟩, s (p.tBar ⟨k, Nat.lt_succ_of_le hk⟩)) ∧
      ∀ ℓ : Fin n, ℓ.val < k →
        let m₀ : Fin (2 * n) := ⟨2 * ℓ.val, by omega⟩
        let m₁ : Fin (2 * n) := ⟨2 * ℓ.val + 1, by omega⟩
        optSwitchStart s_init dϑ q m₀.val = p.tBar ℓ.castSucc ∧
        optTrackStart s_init dϑ q m₀ = p.tCheck ℓ ∧
        optIntervalEnd s_init dϑ q m₀ = p.tHat ℓ ∧
        optSwitchStart s_init dϑ q m₁.val = p.tHat ℓ ∧
        optTrackStart s_init dϑ q m₁ = p.tBar ℓ.succ ∧
        optIntervalEnd s_init dϑ q m₁ = p.tBar ℓ.succ := by
    intro k hk
    induction k with
    | zero => refine ⟨by simp [optState_zero, p.tBar_zero, s],
      fun ℓ hlt ↦ absurd hlt (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨hprev_st, hprev_times⟩ := ih (Nat.le_of_succ_le hk)
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      let ℓ : Fin n := ⟨k, hk_lt⟩
      let m₀ : Fin (2 * n) := ⟨2 * k, by omega⟩
      let m₁ : Fin (2 * n) := ⟨2 * k + 1, by omega⟩
      have hm₀_div : m₀.val / 2 = k := by dsimp [m₀]; omega
      have hm₀_mod : m₀.val % 2 = 0 := by dsimp [m₀]; omega
      have hm₁_div : m₁.val / 2 = k := by dsimp [m₁]; omega
      have hm₁_mod : m₁.val % 2 = 1 := by dsimp [m₁]; omega
      have hq_ψ₀ : q.ψ m₀ = s (p.tCheck ℓ) := by
        simp [q, agentParamToOptimalParam, hm₀_mod, hm₀_div, ℓ, s, u_p]
      have hq_φ₀ : q.φ m₀ = p.tHat ℓ - p.tCheck ℓ := by
        simp [q, agentParamToOptimalParam, hm₀_mod, hm₀_div, ℓ]
      have hq_α₀ : q.α m₀ = Pi.single (p.targetIdx ℓ) 1 := by
        simp [q, agentParamToOptimalParam, hm₀_div, ℓ]
      have hq_ψ₁ : q.ψ m₁ = s (p.tBar ℓ.succ) := by
        simp [q, agentParamToOptimalParam, hm₁_mod, hm₁_div, ℓ, s, u_p]
      have hq_φ₁ : q.φ m₁ = 0 := by
        simp [q, agentParamToOptimalParam, hm₁_mod]
      have hq_α₁ : q.α m₁ = Pi.single (p.targetIdx ℓ) 1 := by
        simp [q, agentParamToOptimalParam, hm₁_div, ℓ]
      have hstart₀ : optSwitchStart s_init dϑ q m₀.val = p.tBar ℓ.castSucc := by
        dsimp [m₀]; rw [optSwitchStart_def, hprev_st]; rfl
      have habs1 : |s (p.tCheck ℓ) - s (p.tBar ℓ.castSucc)| = p.tCheck ℓ - p.tBar ℓ.castSucc := by
        rw [hs_disp1 ℓ, abs_mul, abs_of_nonneg (sub_nonneg.2 (p.ordered ℓ).1)]
        rcases eq_or_lt_of_le (p.ordered ℓ).1 with heq | hlt
        · rw [← heq]; simp
        · rw [signFlagToReal_abs_eq_one_of_ne_zero (hs1 ℓ hlt), mul_one]
      have htrack₀ : optTrackStart s_init dϑ q m₀ = p.tCheck ℓ := by
        rw [optTrackStart_def, hstart₀, hq_ψ₀]
        have hst2 : (optState s_init dϑ q m₀.val).2 = s (p.tBar ℓ.castSucc) := by
          dsimp [m₀]; rw [hprev_st]; rfl
        rw [hst2, habs1]; ring
      have hend₀ : optIntervalEnd s_init dϑ q m₀ = p.tHat ℓ := by
        rw [optIntervalEnd_def, htrack₀, hq_φ₀]; ring
      have hst_mid : optState s_init dϑ q (2 * k + 1) = (p.tHat ℓ, s (p.tHat ℓ)) := by
        have hlt2n : 2 * k < 2 * n := by omega
        have heq_step : optState s_init dϑ q (2 * k + 1) =
            (optIntervalEnd s_init dϑ q m₀,
              q.ψ m₀ + ∫ σ in (optTrackStart s_init dϑ q m₀)..(optIntervalEnd s_init dϑ q m₀),
                ∑ i : Fin M, q.α m₀ i * dϑ i σ) := by
          simp only [optState_succ, hlt2n, ↓reduceDIte, optIntervalEnd_def, optTrackStart_def,
            optSwitchStart_def]
          rfl
        rw [heq_step, hend₀, htrack₀, hq_ψ₀, hq_α₀]
        congr 1
        have hsum :
            (fun σ ↦ ∑ i : Fin M, (Pi.single (p.targetIdx ℓ) (1 : ℝ) : Fin M → ℝ) i * dϑ i σ) =
              dϑ (p.targetIdx ℓ) := by
          ext σ; rw [Finset.sum_eq_single (p.targetIdx ℓ)]
          · simp
          · intro i _ hne; simp [Pi.single_eq_of_ne hne]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        rw [hsum, ← hs_disp2 ℓ]; ring
      have hstart₁ : optSwitchStart s_init dϑ q m₁.val = p.tHat ℓ := by
        dsimp [m₁]; rw [optSwitchStart_def, hst_mid]
      have habs2 : |s (p.tBar ℓ.succ) - s (p.tHat ℓ)| = p.tBar ℓ.succ - p.tHat ℓ := by
        rw [hs_disp3 ℓ, abs_mul, abs_of_nonneg (sub_nonneg.2 (p.ordered ℓ).2.2)]
        rcases eq_or_lt_of_le (p.ordered ℓ).2.2 with heq | hlt
        · rw [← heq]; simp
        · rw [signFlagToReal_abs_eq_one_of_ne_zero (hs2 ℓ hlt), mul_one]
      have htrack₁ : optTrackStart s_init dϑ q m₁ = p.tBar ℓ.succ := by
        rw [optTrackStart_def, hstart₁, hq_ψ₁]
        have hst2 : (optState s_init dϑ q m₁.val).2 = s (p.tHat ℓ) := by
          dsimp [m₁]; rw [hst_mid]
        rw [hst2, habs2]; ring
      have hend₁ : optIntervalEnd s_init dϑ q m₁ = p.tBar ℓ.succ := by
        rw [optIntervalEnd_def, htrack₁, hq_φ₁, add_zero]
      have hst_next : optState s_init dϑ q (2 * (k + 1)) =
          (p.tBar ⟨k + 1, Nat.lt_succ_of_le hk⟩, s (p.tBar ⟨k + 1, Nat.lt_succ_of_le hk⟩)) := by
        have hlt2n : 2 * k + 1 < 2 * n := by omega
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        have heq_step : optState s_init dϑ q ((2 * k + 1) + 1) =
            (optIntervalEnd s_init dϑ q m₁,
              q.ψ m₁ + ∫ σ in (optTrackStart s_init dϑ q m₁)..(optIntervalEnd s_init dϑ q m₁),
                ∑ i : Fin M, q.α m₁ i * dϑ i σ) := by
          simp only [optState_succ, hlt2n, ↓reduceDIte, optIntervalEnd_def, optTrackStart_def,
            optSwitchStart_def]
          rfl
        rw [heq_step, hend₁, htrack₁, hq_ψ₁, hq_α₁, intervalIntegral.integral_same, add_zero]; rfl
      refine ⟨hst_next, fun ℓ' hlt' ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt' with hlt_k | heq_k
      · exact hprev_times ℓ' hlt_k
      · have hℓ_eq : ℓ' = ℓ := Fin.ext heq_k; subst hℓ_eq
        exact ⟨hstart₀, htrack₀, hend₀, hstart₁, htrack₁, hend₁⟩
  obtain ⟨_, htimes_all⟩ := hstages n le_rfl
  intro t ht
  rw [show agentTraj (fun _ : Fin 1 ↦ s_init) (fun _ ↦ optimalParamControl s_init dϑ q) 0 t =
      s_init + ∫ σ in (0 : ℝ)..t, optimalParamControl s_init dϑ q σ from agentTraj_def _ _ 0 t]
  dsimp [s]
  rw [agentTraj_def]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le ht.1]
  let bad : Set ℝ :=
    (⋃ k : Fin (n + 1), {p.tBar k}) ∪ (⋃ ℓ : Fin n, {p.tCheck ℓ, p.tHat ℓ}) ∪ {t}
  have hbad_null : volume bad = 0 :=
    measure_union_null (measure_union_null (measure_iUnion_null fun k ↦ measure_singleton _)
      (measure_iUnion_null fun ℓ ↦ Set.Finite.measure_zero (by simp) volume))
      (measure_singleton t)
  have hae : ∀ᵐ σ : ℝ, σ ∉ bad := by
    rw [ae_iff]
    change volume {σ : ℝ | ¬ σ ∉ bad} = 0
    simp only [Classical.not_not]
    exact hbad_null
  filter_upwards [hae] with σ hnot hσ
  have hσ_Icc : σ ∈ Icc (0 : ℝ) T := ⟨le_trans (le_refl 0) hσ.1.le, le_trans hσ.2 ht.2⟩
  have hex_block : ∃ ℓ : Fin n, σ ∈ Ioo (p.tBar ℓ.castSucc) (p.tBar ℓ.succ) := by
    by_contra hnone; push Not at hnone
    have hgt_all : ∀ k : Fin (n + 1), p.tBar k ≤ σ := by
      intro k; obtain ⟨m, hm⟩ : ∃ m : ℕ, k.val = m := ⟨k.val, rfl⟩
      induction m generalizing k with
      | zero => have hk0 : k = 0 := Fin.ext hm; subst hk0; rw [p.tBar_zero]; exact hσ_Icc.1
      | succ m ih =>
        have hlt : m < n := by omega
        let ℓ : Fin n := ⟨m, hlt⟩
        have hsucc_eq : ℓ.succ = k := Fin.ext (by dsimp [ℓ]; omega)
        rw [← hsucc_eq]
        have hne_prev : σ ≠ p.tBar ℓ.castSucc := fun heq ↦
          hnot (Or.inl (Or.inl (mem_iUnion.2 ⟨ℓ.castSucc, heq⟩)))
        by_contra hgt; push Not at hgt
        exact hnone ℓ ⟨lt_of_le_of_ne (ih ℓ.castSucc rfl) hne_prev.symm, hgt⟩
    have hσ_eq : σ = T := le_antisymm hσ_Icc.2 (by simpa [p.tBar_last] using hgt_all (Fin.last n))
    exact hnot (Or.inl (Or.inl (mem_iUnion.2 ⟨Fin.last n, hσ_eq.trans p.tBar_last.symm⟩)))
  rcases hex_block with ⟨ℓ, hσ_oo⟩
  obtain ⟨hs0, htc0, hhe0, hs1_t, htc1, _⟩ := htimes_all ℓ ℓ.isLt
  let m₀ : Fin (2 * n) := ⟨2 * ℓ.val, by omega⟩
  let m₁ : Fin (2 * n) := ⟨2 * ℓ.val + 1, by omega⟩
  have hm₀_div : m₀.val / 2 = ℓ.val := by dsimp [m₀]; omega
  have hm₀_mod : m₀.val % 2 = 0 := by dsimp [m₀]; omega
  have hm₁_div : m₁.val / 2 = ℓ.val := by dsimp [m₁]; omega
  have hm₁_mod : m₁.val % 2 = 1 := by dsimp [m₁]; omega
  have hne_tc : σ ≠ p.tCheck ℓ := fun heq ↦ hnot (Or.inl (Or.inr (mem_iUnion.2 ⟨ℓ, Or.inl heq⟩)))
  have hne_th : σ ≠ p.tHat ℓ := fun heq ↦ hnot (Or.inl (Or.inr (mem_iUnion.2 ⟨ℓ, Or.inr heq⟩)))
  rcases lt_or_gt_of_ne hne_tc with hlt_tc | hgt_tc
  · dsimp [u_p]
    rw [(agentParamToControl_eq_on_Ioo' dϑ p ℓ).1 σ ⟨hσ_oo.1, hlt_tc⟩]
    rw [optimalParamControl_eq_sign s_init dϑ q
      (by rw [hs0, htc0]; exact ⟨hσ_oo.1.le, hlt_tc⟩ : σ ∈ Ico _ _)]
    have hst2 : (optState s_init dϑ q m₀.val).2 = s (p.tBar ℓ.castSucc) := by
      dsimp [m₀]; rw [(hstages ℓ.val ℓ.isLt.le).1]; rfl
    have hq_ψ₀ : q.ψ m₀ = s (p.tCheck ℓ) := by
      simp [q, agentParamToOptimalParam, hm₀_mod, hm₀_div, s, u_p]
    rw [hst2, hq_ψ₀, hs_disp1 ℓ, real_sign_pos_mul (sub_pos.2 (lt_trans hσ_oo.1 hlt_tc)),
      real_sign_signFlagToReal]
  · rcases lt_or_gt_of_ne hne_th with hlt_th | hgt_th
    · dsimp [u_p]
      rw [(agentParamToControl_eq_on_Ioo' dϑ p ℓ).2.1 σ ⟨hgt_tc, hlt_th⟩]
      rw [optimalParamControl_eq_track s_init dϑ q
        (by rw [htc0, hhe0]; exact ⟨hgt_tc.le, hlt_th⟩ : σ ∈ Ico _ _)]
      have hq_α₀ : q.α m₀ = Pi.single (p.targetIdx ℓ) 1 := by
        simp [q, agentParamToOptimalParam, hm₀_div]
      rw [hq_α₀, Finset.sum_eq_single (p.targetIdx ℓ)]
      · simp
      · intro i _ hne; simp [Pi.single_eq_of_ne hne]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · dsimp [u_p]
      rw [(agentParamToControl_eq_on_Ioo' dϑ p ℓ).2.2 σ ⟨hgt_th, hσ_oo.2⟩]
      rw [optimalParamControl_eq_sign s_init dϑ q
        (by rw [hs1_t, htc1]; exact ⟨hgt_th.le, hσ_oo.2⟩ : σ ∈ Ico _ _)]
      have hst2 : (optState s_init dϑ q m₁.val).2 = s (p.tHat ℓ) := by
        have hlt2n : 2 * ℓ.val < 2 * n := by omega
        have heq_step : optState s_init dϑ q m₁.val =
            (optIntervalEnd s_init dϑ q m₀,
              q.ψ m₀ + ∫ τ in (optTrackStart s_init dϑ q m₀)..(optIntervalEnd s_init dϑ q m₀),
                ∑ i : Fin M, q.α m₀ i * dϑ i τ) := by
          simp only [m₁, optState_succ, hlt2n, ↓reduceDIte, optIntervalEnd_def, optTrackStart_def,
            optSwitchStart_def]
          rfl
        rw [heq_step, hhe0, htc0]
        have hq_ψ₀ : q.ψ m₀ = s (p.tCheck ℓ) := by
          simp [q, agentParamToOptimalParam, hm₀_mod, hm₀_div, s, u_p]
        have hq_α₀ : q.α m₀ = Pi.single (p.targetIdx ℓ) 1 := by
          simp [q, agentParamToOptimalParam, hm₀_div]
        rw [hq_ψ₀, hq_α₀]
        have hsum :
            (fun τ ↦ ∑ i : Fin M, (Pi.single (p.targetIdx ℓ) (1 : ℝ) : Fin M → ℝ) i * dϑ i τ) =
              dϑ (p.targetIdx ℓ) := by
          ext τ; rw [Finset.sum_eq_single (p.targetIdx ℓ)]
          · simp
          · intro i _ hne; simp [Pi.single_eq_of_ne hne]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        rw [hsum, ← hs_disp2 ℓ]; ring
      have hq_ψ₁ : q.ψ m₁ = s (p.tBar ℓ.succ) := by
        dsimp [q, agentParamToOptimalParam]
        rw [ite_eq_right_iff.mpr (fun h ↦ by rw [hm₁_mod] at h; exact absurd h (by decide))]
        congr 2
        exact Fin.ext (by simp [hm₁_div])
      rw [hst2, hq_ψ₁, hs_disp3 ℓ, real_sign_pos_mul (sub_pos.2 (lt_trans hgt_th hσ_oo.2)),
        real_sign_signFlagToReal]

/-- Containment of Theorem 1 optimal controls inside `OptimalParam`
(`sections/parametrization.tex`): under `StandingAssumptions`, there exists
`q : Fin N → OptimalParam (2 * maxSensingBlocks T Δmin) M` using single-target simplex vertices
`Pi.single i 1` whose induced control `optimalParamControl` is admissible and minimizes the average
uncertainty cost `J(u)` over all admissible controls. -/
theorem optimalParam_contains_optimal_control {N M : ℕ} {T Δmin : ℝ}
    {A B : Fin M → ℝ} {r : Fin N → ℝ} {dϑ ϑ : Fin M → ℝ → ℝ}
    (hSA : StandingAssumptions T r dϑ ϑ Δmin) [NeZero M]
    (hA : ∀ i, 0 < A i) (hAB : ∀ i, A i < B i) (R₀ : Fin M → ℝ) (s₀ : Fin N → ℝ) :
    ∃ q : Fin N → OptimalParam (2 * maxSensingBlocks T Δmin) M,
      (∀ j m, ∃ i, (q j).α m = Pi.single i 1) ∧
      (∀ j, optimalParamControl (s₀ j) dϑ (q j) ∈ AdmissibleControl T) ∧
      ∀ u, (∀ j, u j ∈ AdmissibleControl T) →
        cost T A B r R₀ ϑ s₀ (fun j ↦ optimalParamControl (s₀ j) dϑ (q j)) ≤
          cost T A B r R₀ ϑ s₀ u := by
  have hdϑ := hSA.measurable_dϑ
  obtain ⟨_, u_star, _, hu_star_adm, hu_star_opt⟩ := exists_optimal_control hSA hA hAB R₀ s₀
  have hagent : ∀ j : Fin N,
      ∃ p : AgentParam M (maxSensingBlocks T Δmin) T,
        (∀ ℓ, p.tBar ℓ.castSucc < p.tCheck ℓ → signFlagToReal (p.sign1 ℓ) ≠ 0) ∧
        (∀ ℓ, p.tHat ℓ < p.tBar ℓ.succ → signFlagToReal (p.sign2 ℓ) ≠ 0) ∧
        ∀ i' : Fin M, ∀ t ∈ Icc (0 : ℝ) T,
          monitoringFun r j (ϑ i' t) (agentTraj s₀ u_star j t) ≤
            monitoringFun r j (ϑ i' t)
              (agentTraj (fun _ : Fin 1 ↦ s₀ j) (fun _ ↦ agentParamToControl dϑ p) 0 t) :=
    fun j ↦ exists_nondeg_agentParam hSA s₀ (hu_star_adm j)
  let p_star : Fin N → AgentParam M (maxSensingBlocks T Δmin) T := fun j ↦ (hagent j).choose
  let q : Fin N → OptimalParam (2 * maxSensingBlocks T Δmin) M :=
    fun j ↦ agentParamToOptimalParam (s₀ j) dϑ (p_star j)
  have hq_adm : ∀ j, optimalParamControl (s₀ j) dϑ (q j) ∈ AdmissibleControl T := fun j ↦
    optimalParamControl_mem_admissibleControl (s₀ j) hdϑ
      (fun t ht i ↦ hSA.target_vel_bound t ht i) (q j)
  refine ⟨q, fun j m ↦ ⟨_, rfl⟩, hq_adm, fun u hu ↦ le_trans ?_ (hu_star_opt u hu)⟩
  have hcont_ϑ : ∀ i, ContinuousOn (ϑ i) (Icc (0 : ℝ) T) := fun i ↦
    (continuous_iff_continuousAt.2 fun t ↦ (hSA.target_hasDerivAt i t).continuousAt).continuousOn
  refine cost_mono_of_jointMonitoring_le hSA.pos_T hSA.pos_r hA hAB R₀ hcont_ϑ s₀
    hu_star_adm hq_adm fun i t ht ↦ jointMonitoring_mono hSA.pos_r fun j ↦ ?_
  have hu_p_adm : agentParamToControl dϑ (p_star j) ∈ AdmissibleControl T := by
    have h : paramToControl dϑ (fun _ : Fin 1 ↦ p_star j) 0 ∈ AdmissibleControl T :=
      paramToControl_mem_admissibleControl hdϑ (fun t ht i ↦ hSA.target_vel_bound t ht i)
        (fun _ : Fin 1 ↦ p_star j) 0
    rw [paramToControl_def dϑ (fun _ : Fin 1 ↦ p_star j) 0] at h
    exact h
  have htraj_eq := agentParamToOptimalParam_trajectory_eq (s₀ j) dϑ (p_star j) hu_p_adm
    (hagent j).choose_spec.1 (hagent j).choose_spec.2.1 t ht
  have htraj_j : agentTraj s₀ (fun j' ↦ optimalParamControl (s₀ j') dϑ (q j')) j t =
      agentTraj (fun _ : Fin 1 ↦ s₀ j) (fun _ ↦ optimalParamControl (s₀ j) dϑ (q j)) 0 t := rfl
  rw [htraj_j, htraj_eq]
  exact (hagent j).choose_spec.2.2 i t ht

/-! ### Multi-Stage Practical Closed-Loop Existence and Uniqueness (`Eqs. (13)–(16)`) -/

private def practicalParamInit {L M : ℕ} (p : PracticalParam (L + 1) M) : PracticalParam L M where
  φ := fun m ↦ p.φ m.castSucc
  α := fun m ↦ p.α m.castSucc
  phi_nonneg := fun m ↦ p.phi_nonneg m.castSucc
  alpha_mem := fun m ↦ p.alpha_mem m.castSucc

private lemma practicalSwitchTime_practicalParamInit {L M : ℕ} (p : PracticalParam (L + 1) M)
    {k : ℕ} (hk : k ≤ L) :
    practicalSwitchTime (practicalParamInit p) k = practicalSwitchTime p k := by
  simp only [practicalSwitchTime_def, practicalParamInit]
  refine Finset.sum_nbij Fin.castSucc ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; exact hm
  · intro a _ b _ h; exact Fin.castSucc_injective L h
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact ⟨⟨m.val, lt_of_lt_of_le hm hk⟩,
      by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact hm,
      Fin.ext rfl⟩
  · intro _ _; rfl

private lemma practicalSwitchTime_nonneg {L M : ℕ} (p : PracticalParam L M) (k : ℕ) :
    0 ≤ practicalSwitchTime p k :=
  (practicalSwitchTime_zero p) ▸ practicalSwitchTime_mono p (Nat.zero_le k)

private lemma practicalPIControl_integral_eq_of_eqOn
    {Kp Ki ε_tol a b t : ℝ} {e₁ e₂ : ℝ → ℝ}
    (hab : a ≤ b) (ht : t ∈ Icc a b) (heq : ∀ σ ∈ Icc a b, e₁ σ = e₂ σ) :
    ∫ σ in a..t, practicalPIControl Kp Ki ε_tol a b e₁ σ =
      ∫ σ in a..t, practicalPIControl Kp Ki ε_tol a b e₂ σ := by
  have htt := integratorStartTime_eq_of_eq_on (Kp := Kp) (ε_tol := ε_tol) heq
  refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
  rw [uIcc_of_le ht.1] at hσ
  have hσIcc : σ ∈ Icc a b := ⟨hσ.1, le_trans hσ.2 ht.2⟩
  simp only [practicalPIControl_def, htt, piControllerRaw_def, heq σ hσIcc]
  congr 4
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have htt_mem := integratorStartTime_mem_Icc (Kp := Kp) (ε_tol := ε_tol) hab e₂
  have hm_mem : max σ (integratorStartTime a b Kp ε_tol e₂) ∈ Icc a b :=
    ⟨le_trans htt_mem.1 (le_max_right _ _), max_le hσIcc.2 htt_mem.2⟩
  have hτIcc : τ ∈ Icc a b := by
    rw [← uIcc_of_le hab]; exact uIcc_subset_Icc (Icc_subset_uIcc htt_mem)
      (Icc_subset_uIcc hm_mem) hτ
  exact heq τ hτIcc

/-- Global existence and uniqueness of the continuous closed-loop trajectory `s` across all `L`
stages of `PracticalParam`, solving the saturated PI feedback equation on every stage
`[t̄_ℓ, t̄_{ℓ+1}]`. -/
theorem existsUnique_practicalParam_closedLoop {L M : ℕ}
    (p : PracticalParam L M) (Kp Ki ε_tol s_init : ℝ)
    {ϑ : Fin M → ℝ → ℝ} (hϑ : ∀ i, ContinuousOn (ϑ i) (Icc (0 : ℝ) (practicalSwitchTime p L))) :
    ∃ s : ℝ → ℝ,
      ContinuousOn s (Icc (0 : ℝ) (practicalSwitchTime p L)) ∧
      s 0 = s_init ∧
      (∀ ℓ : Fin L, ∀ t ∈ Icc (practicalSwitchTime p ℓ.val) (practicalSwitchTime p (ℓ.val + 1)),
        s t = s (practicalSwitchTime p ℓ.val) +
          ∫ σ in (practicalSwitchTime p ℓ.val)..t,
            practicalPIControl Kp Ki ε_tol
              (practicalSwitchTime p ℓ.val) (practicalSwitchTime p (ℓ.val + 1))
              (practicalTrackingError (p.α ℓ) ϑ s) σ) ∧
      ∀ s' : ℝ → ℝ,
        ContinuousOn s' (Icc (0 : ℝ) (practicalSwitchTime p L)) →
        s' 0 = s_init →
        (∀ ℓ : Fin L, ∀ t ∈ Icc (practicalSwitchTime p ℓ.val) (practicalSwitchTime p (ℓ.val + 1)),
          s' t = s' (practicalSwitchTime p ℓ.val) +
            ∫ σ in (practicalSwitchTime p ℓ.val)..t,
              practicalPIControl Kp Ki ε_tol
                (practicalSwitchTime p ℓ.val) (practicalSwitchTime p (ℓ.val + 1))
                (practicalTrackingError (p.α ℓ) ϑ s') σ) →
        ∀ t ∈ Icc (0 : ℝ) (practicalSwitchTime p L), s' t = s t := by
  induction L with
  | zero =>
    refine ⟨fun _ ↦ s_init, continuousOn_const, rfl, fun ℓ ↦ Fin.elim0 ℓ, ?_⟩
    intro s' _ hs'0 _ t ht
    rw [practicalSwitchTime_zero] at ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0; exact hs'0
  | succ L ih =>
    let p_prev := practicalParamInit p
    have htL_eq : practicalSwitchTime p_prev L = practicalSwitchTime p L :=
      practicalSwitchTime_practicalParamInit p le_rfl
    have htL_le : practicalSwitchTime p L ≤ practicalSwitchTime p (L + 1) :=
      practicalSwitchTime_mono p (Nat.le_succ L)
    have htL0 : 0 ≤ practicalSwitchTime p L := practicalSwitchTime_nonneg p L
    obtain ⟨s_prev, hs_prev_cont, hs_prev_0, hs_prev_st, hs_prev_uniq⟩ := ih p_prev fun i ↦ by
      rw [htL_eq]; exact (hϑ i).mono (Icc_subset_Icc_right htL_le)
    rw [htL_eq] at hs_prev_cont hs_prev_uniq
    let ℓ_last : Fin (L + 1) := Fin.last L
    obtain ⟨s_last, hs_last_cont, hs_last_st, hs_last_uniq⟩ :=
      existsUnique_practical_closedLoop Kp Ki ε_tol
        (practicalSwitchTime p L) (practicalSwitchTime p (L + 1))
        (s_prev (practicalSwitchTime p L)) htL_le (p.α ℓ_last)
        fun i ↦ (hϑ i).mono (Icc_subset_Icc_left htL0)
    have hs_last_at_L : s_last (practicalSwitchTime p L) = s_prev (practicalSwitchTime p L) := by
      simpa using hs_last_st (practicalSwitchTime p L) (left_mem_Icc.2 htL_le)
    let s : ℝ → ℝ := fun t ↦ if t ≤ practicalSwitchTime p L then s_prev t else s_last t
    have hs_at_L : s (practicalSwitchTime p L) = s_prev (practicalSwitchTime p L) := by simp [s]
    have hs_cont : ContinuousOn s (Icc (0 : ℝ) (practicalSwitchTime p (L + 1))) := by
      rw [← Icc_union_Icc_eq_Icc htL0 htL_le]
      refine ContinuousOn.union_of_isClosed
        (hs_prev_cont.congr fun t ht1 ↦ by simp [s, ht1.2])
        (hs_last_cont.congr fun t ht2 ↦ ?_)
        isClosed_Icc isClosed_Icc
      rcases eq_or_lt_of_le ht2.1 with rfl | hlt
      · simp [s, hs_last_at_L]
      · simp [s, not_le_of_gt hlt]
    have hs_0 : s 0 = s_init := by simp [s, htL0, hs_prev_0]
    have hs_stages : ∀ ℓ : Fin (L + 1),
        ∀ t ∈ Icc (practicalSwitchTime p ℓ.val) (practicalSwitchTime p (ℓ.val + 1)),
          s t = s (practicalSwitchTime p ℓ.val) +
            ∫ σ in (practicalSwitchTime p ℓ.val)..t,
              practicalPIControl Kp Ki ε_tol
                (practicalSwitchTime p ℓ.val) (practicalSwitchTime p (ℓ.val + 1))
                (practicalTrackingError (p.α ℓ) ϑ s) σ := by
      intro ℓ
      refine Fin.lastCases ?_ ?_ ℓ
      · intro t ht
        simp only [Fin.val_last] at ht
        have hint_eq := practicalPIControl_integral_eq_of_eqOn (Kp := Kp) (Ki := Ki)
          (ε_tol := ε_tol) htL_le ht
          (e₁ := practicalTrackingError (p.α ℓ_last) ϑ s)
          (e₂ := practicalTrackingError (p.α ℓ_last) ϑ s_last) fun σ hσ ↦ by
            rw [practicalTrackingError_def (p.α ℓ_last) ϑ s σ,
              practicalTrackingError_def (p.α ℓ_last) ϑ s_last σ]
            rcases eq_or_lt_of_le hσ.1 with rfl | hlt
            · rw [hs_at_L, hs_last_at_L]
            · dsimp [s]; rw [ite_eq_right (fun hle ↦ absurd hlt (not_lt.2 hle))]
        have hlast_val : s t = s_last t := by
          rcases eq_or_lt_of_le ht.1 with rfl | hlt
          · rw [hs_at_L, hs_last_at_L]
          · dsimp [s]; rw [ite_eq_right (fun hle ↦ absurd hlt (not_lt.2 hle))]
        change s t = s (practicalSwitchTime p L) +
          ∫ σ in (practicalSwitchTime p L)..t,
            practicalPIControl Kp Ki ε_tol
              (practicalSwitchTime p L) (practicalSwitchTime p (L + 1))
              (practicalTrackingError (p.α ℓ_last) ϑ s) σ
        rw [hlast_val, hs_at_L, hint_eq]
        exact hs_last_st t ht
      · intro m t ht
        have hm1_le : m.val + 1 ≤ L := Nat.succ_le_of_lt m.isLt
        have ht_end_le := practicalSwitchTime_mono p hm1_le
        have hint_eq := practicalPIControl_integral_eq_of_eqOn (Kp := Kp) (Ki := Ki)
          (ε_tol := ε_tol) (le_trans ht.1 ht.2) ht
          (e₁ := practicalTrackingError (p.α m.castSucc) ϑ s)
          (e₂ := practicalTrackingError (p_prev.α m) ϑ s_prev) fun σ hσ ↦ by
            rw [practicalTrackingError_def (p.α m.castSucc) ϑ s σ,
              practicalTrackingError_def (p_prev.α m) ϑ s_prev σ]
            dsimp [practicalParamInit, p_prev, s]
            rw [ite_eq_left (le_trans hσ.2 ht_end_le)]
        have hm0 := practicalSwitchTime_practicalParamInit p (Nat.le_of_succ_le hm1_le)
        have hm1 := practicalSwitchTime_practicalParamInit p hm1_le
        have hprev_eq := hs_prev_st m t (by rw [hm0, hm1]; exact ht)
        rw [hm0, hm1] at hprev_eq
        simp only [s, le_trans ht.2 ht_end_le, le_trans (le_trans ht.1 ht.2) ht_end_le,
          ↓reduceIte, hint_eq]
        exact hprev_eq
    refine ⟨s, hs_cont, hs_0, hs_stages, ?_⟩
    intro s' hs'_cont hs'0 hs'_st t ht
    have hs'_prev : ∀ τ ∈ Icc (0 : ℝ) (practicalSwitchTime p L), s' τ = s_prev τ := by
      refine hs_prev_uniq s' (hs'_cont.mono (Icc_subset_Icc_right htL_le)) hs'0 fun m τ hτ ↦ ?_
      have hm0 :=
        practicalSwitchTime_practicalParamInit p (Nat.le_of_succ_le (Nat.succ_le_of_lt m.isLt))
      have hm1 := practicalSwitchTime_practicalParamInit p (Nat.succ_le_of_lt m.isLt)
      rw [hm0, hm1] at hτ ⊢
      exact hs'_st m.castSucc τ hτ
    rcases le_or_gt t (practicalSwitchTime p L) with hle | hgt
    · simp only [s, hle, ↓reduceIte]; exact hs'_prev t ⟨ht.1, hle⟩
    · have hs'_at_L : s' (practicalSwitchTime p L) = s_prev (practicalSwitchTime p L) :=
        hs'_prev (practicalSwitchTime p L) (right_mem_Icc.2 htL0)
      have hs'_last_st : ∀ τ ∈ Icc (practicalSwitchTime p L) (practicalSwitchTime p (L + 1)),
          s' τ = s_prev (practicalSwitchTime p L) +
            ∫ σ in (practicalSwitchTime p L)..τ,
              practicalPIControl Kp Ki ε_tol
                (practicalSwitchTime p L) (practicalSwitchTime p (L + 1))
                (practicalTrackingError (p.α ℓ_last) ϑ s') σ := by
        intro τ hτ
        have h := hs'_st ℓ_last τ hτ
        change s' τ = s' (practicalSwitchTime p L) + _ at h
        rwa [hs'_at_L] at h
      simp only [s, not_le_of_gt hgt, ↓reduceIte]
      exact hs_last_uniq s' (hs'_cont.mono (Icc_subset_Icc_left htL0)) hs'_last_st
        t ⟨hgt.le, ht.2⟩

/-! ### Non-Degenerate Witness for `OptimalParam` and `PracticalParam` (`L = 2, M = 2`) -/

/-- Unconditional non-degenerate joint witness (`L = 2, M = 2`) for `OptimalParam` and
`PracticalParam`, verifying admissibility, exact stage switching/tracking evaluation, and
existence of a multi-stage closed-loop trajectory. -/
theorem optimalAndPracticalParam_witness :
    let s₀ : ℝ := 0
    let ϑ : Fin 2 → ℝ → ℝ := fun i t ↦ if i = 0 then (1 / 2) * t else 3 - (1 / 2) * t
    let dϑ : Fin 2 → ℝ → ℝ := fun i _ ↦ if i = 0 then 1 / 2 else -1 / 2
    let p_opt : OptimalParam 2 2 :=
      { ψ := ![1, 2]
        α := fun ℓ ↦ if ℓ = 0 then ![1 / 2, 1 / 2] else ![1, 0]
        φ := ![1, 1]
        alpha_mem := fun ℓ ↦ by
          rw [mem_simplex_iff]
          fin_cases ℓ <;> refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩
        phi_nonneg := fun ℓ ↦ by fin_cases ℓ <;> norm_num }
    let p_prac : PracticalParam 2 2 :=
      { φ := ![1, 1]
        α := fun ℓ ↦ if ℓ = 0 then ![1 / 2, 1 / 2] else ![0, 1]
        phi_nonneg := fun ℓ ↦ by fin_cases ℓ <;> norm_num
        alpha_mem := fun ℓ ↦ by
          rw [mem_simplex_iff]
          fin_cases ℓ <;> refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩ }
    optimalParamControl s₀ dϑ p_opt ∈ AdmissibleControl 4 ∧
      agentTraj (fun _ : Fin 1 ↦ s₀) (fun _ ↦ optimalParamControl s₀ dϑ p_opt) 0
        (optTrackStart s₀ dϑ p_opt 0) = 1 ∧
      agentTraj (fun _ : Fin 1 ↦ s₀) (fun _ ↦ optimalParamControl s₀ dϑ p_opt) 0
        (optSwitchStart s₀ dϑ p_opt 2) = 5 / 2 ∧
      ∃ s : ℝ → ℝ, ContinuousOn s (Icc 0 (practicalSwitchTime p_prac 2)) ∧ s 0 = s₀ ∧
        (∀ ℓ : Fin 2,
          ∀ t ∈ Icc (practicalSwitchTime p_prac ℓ.val) (practicalSwitchTime p_prac (ℓ.val + 1)),
            s t = s (practicalSwitchTime p_prac ℓ.val) +
              ∫ σ in (practicalSwitchTime p_prac ℓ.val)..t,
                practicalPIControl 1 1 (1 / 10)
                  (practicalSwitchTime p_prac ℓ.val) (practicalSwitchTime p_prac (ℓ.val + 1))
                  (practicalTrackingError (p_prac.α ℓ) ϑ s) σ) := by
  intro s₀ ϑ dϑ p_opt p_prac
  have hdϑ_meas : ∀ i, Measurable (dϑ i) := fun i ↦ by fin_cases i <;> exact measurable_const
  have hdϑ_bnd : ∀ t ∈ Icc (0 : ℝ) 4, ∀ i, |dϑ i t| ≤ 1 := fun _ _ i ↦ by
    fin_cases i <;> norm_num [dϑ]
  have hst0 : optState s₀ dϑ p_opt 0 = (0, 0) := rfl
  have htr0 : optTrackStart s₀ dϑ p_opt 0 = 1 := by
    rw [optTrackStart_def, optSwitchStart_def]
    change (optState s₀ dϑ p_opt 0).1 + |p_opt.ψ 0 - (optState s₀ dϑ p_opt 0).2| = 1
    rw [hst0]
    dsimp [p_opt]
    norm_num
  have hst1 : optState s₀ dϑ p_opt 1 = (2, 1) := by
    have h1 : optState s₀ dϑ p_opt 1 =
        (optTrackStart s₀ dϑ p_opt 0 + p_opt.φ 0,
          p_opt.ψ 0 + ∫ σ in (optTrackStart s₀ dϑ p_opt 0)..(optTrackStart s₀ dϑ p_opt 0 +
            p_opt.φ 0),
            ∑ i : Fin 2, p_opt.α 0 i * dϑ i σ) := rfl
    rw [h1, htr0]
    simp only [p_opt, Matrix.cons_val_zero, ↓reduceIte, Fin.sum_univ_two, Matrix.cons_val_one,
      dϑ, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have htr1 : optTrackStart s₀ dϑ p_opt 1 = 3 := by
    rw [optTrackStart_def, optSwitchStart_def]
    change (optState s₀ dϑ p_opt 1).1 + |p_opt.ψ 1 - (optState s₀ dϑ p_opt 1).2| = 3
    rw [hst1]
    dsimp [p_opt]
    norm_num
  have hst2 : optState s₀ dϑ p_opt 2 = (4, 5 / 2) := by
    have h2 : optState s₀ dϑ p_opt 2 =
        (optTrackStart s₀ dϑ p_opt 1 + p_opt.φ 1,
          p_opt.ψ 1 + ∫ σ in (optTrackStart s₀ dϑ p_opt 1)..(optTrackStart s₀ dϑ p_opt 1 +
            p_opt.φ 1),
            ∑ i : Fin 2, p_opt.α 1 i * dϑ i σ) := rfl
    rw [h2, htr1]
    simp only [p_opt, Matrix.cons_val_one, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
      Fin.sum_univ_two, Matrix.cons_val_zero, dϑ, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hsw2 : optSwitchStart s₀ dϑ p_opt 2 = 4 := by simp [optSwitchStart_def, hst2]
  have hϑ_cont : ∀ i, ContinuousOn (ϑ i) (Icc 0 (practicalSwitchTime p_prac 2)) := by
    intro i; fin_cases i
    · dsimp [ϑ]; exact (continuousOn_const.mul continuousOn_id)
    · dsimp [ϑ]; exact (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
  obtain ⟨s, hs_cont, hs_0, hs_st, _⟩ :=
    existsUnique_practicalParam_closedLoop p_prac 1 1 (1 / 10) s₀ hϑ_cont
  refine ⟨optimalParamControl_mem_admissibleControl s₀ hdϑ_meas hdϑ_bnd p_opt,
    agentTraj_optimalParamControl_optTrackStart s₀ hdϑ_meas hdϑ_bnd p_opt (by linarith) 0,
    ?_, s, hs_cont, hs_0, hs_st⟩
  rw [agentTraj_optimalParamControl_optSwitchStart s₀ hdϑ_meas hdϑ_bnd p_opt (by linarith) 2 le_rfl,
    hst2]

end Papers.arxiv_2210_01294
