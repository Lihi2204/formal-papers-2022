module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchun Liu, Daniel E. Quevedo, Branka
   Vucetic, Yonghui Li, "Stability Conditions for Remote State Estimation of Multiple Systems
   over Semi-Markov Fading Channels", arXiv:2203.16826 (v3), https://arxiv.org/abs/2203.16826.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16826.MarkovDynamics

/-!
# Persistent Serial Scheduling Combinatorics and Exponential AoI Tail Bounds

This module formalizes the persistent serial transmission scheduling policy of Wanchun Liu, Daniel
E. Quevedo, Branka Vucetic, and Yonghui Li, *"Stability Conditions for Remote State Estimation of
Multiple Systems over Semi-Markov Fading Channels"* (`arXiv:2203.16826v3`, Section III):

1. **Maximum-AoI selector and persistent serial policy**: `maxAoiSensor`,
   `le_aoi_maxAoiSensor`, `maxAoiSensor_aoiNextVec_allFalse`, `persistentSerialPolicyOf`, and
   `isValidSchedulingAction_persistentSerialPolicyOf`.
2. **Pigeonhole bound and pattern matrix product**: `persistentSerialStepAoi`,
   `persistentSerialAoiPath`, `card_successes_lt_card_of_sensor_no_success`,
   `persistentSerialPatternMatrix`, `persistentSerial_kernel_pow_tail_le`,
   `lintegral_currentCSIKernel_persistentSerial`, and `lintegral_delayedCSIKernel_persistentSerial`.
3. **Exponential AoI tail decay**: `persistentSerialPatternMatrix_rowSum_le_of_count_le`,
   `persistentSerial_kernel_pow_tail_le_exp`, and `cyclic_failRun_rowSum_le`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2203_16826
/-! ### 5. Persistent Serial Scheduling Combinatorics and Kernel Tail Bound -/

section PersistentSerial

variable {N M_tilde M_freq : Type*}
variable [Fintype N] [Nonempty N]

/-- Tie-broken maximum-AoI sensor selector: returns the sensor achieving `max_n ϕ n` with minimal
index under `e : N ≃ Fin (Fintype.card N)`. -/
def maxAoiSensor (e : N ≃ Fin (Fintype.card N)) (ϕ : N → ℕ) : N :=
  let M : ℕ := Finset.univ.sup' Finset.univ_nonempty ϕ
  let S : Finset N := Finset.univ.filter (fun n ↦ ϕ n = M)
  have hS : S.Nonempty := by
    obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ϕ
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn.symm⟩⟩
  e.symm ((S.image e).min' (hS.image e))

/-- Every sensor's AoI is bounded above by the AoI of `maxAoiSensor e ϕ`. -/
theorem le_aoi_maxAoiSensor (e : N ≃ Fin (Fintype.card N)) (ϕ : N → ℕ) (n : N) :
    ϕ n ≤ ϕ (maxAoiSensor e ϕ) := by
  let M : ℕ := Finset.univ.sup' Finset.univ_nonempty ϕ
  let S : Finset N := Finset.univ.filter (fun m ↦ ϕ m = M)
  have hS : S.Nonempty := by
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ϕ
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm.symm⟩⟩
  have hmem : (S.image e).min' (hS.image e) ∈ S.image e := Finset.min'_mem _ _
  obtain ⟨m, hmS, hme⟩ := Finset.mem_image.mp hmem
  have hmax_eq : maxAoiSensor e ϕ = m := by
    change e.symm ((S.image e).min' (hS.image e)) = m
    rw [← hme, Equiv.symm_apply_apply]
  rw [hmax_eq, (Finset.mem_filter.mp hmS).2]
  exact Finset.le_sup' ϕ (Finset.mem_univ n)

/-- Incrementing every sensor's AoI by `1` (the all-false reception step) leaves `maxAoiSensor`
unchanged. -/
theorem maxAoiSensor_aoiNextVec_allFalse (e : N ≃ Fin (Fintype.card N)) (ϕ : N → ℕ) :
    maxAoiSensor e (aoiNextVec (fun _ ↦ false) ϕ) = maxAoiSensor e ϕ := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty (aoiNextVec (fun _ ↦ false) ϕ) =
      Finset.univ.sup' Finset.univ_nonempty ϕ + 1 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun n _ ↦ ?_
      simp only [aoiNextVec_apply, aoiNext_false]
      exact Nat.add_le_add_right (Finset.le_sup' ϕ (Finset.mem_univ n)) 1
    · obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ϕ
      rw [hn]
      have hle := Finset.le_sup' (aoiNextVec (fun _ ↦ false) ϕ) (Finset.mem_univ n)
      rw [aoiNextVec_apply, aoiNext_false] at hle
      exact hle
  have hset : Finset.univ.filter (fun n : N ↦
      aoiNextVec (fun _ ↦ false) ϕ n =
        Finset.univ.sup' Finset.univ_nonempty (aoiNextVec (fun _ ↦ false) ϕ)) =
      Finset.univ.filter (fun n : N ↦
        ϕ n = Finset.univ.sup' Finset.univ_nonempty ϕ) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hsup]
    simp only [aoiNextVec_apply, aoiNext_false, Nat.add_right_cancel_iff]
  dsimp only [maxAoiSensor]
  congr 1
  simp_rw [hset]

/-- Persistent serial stationary scheduling policy: schedules only the maximum-AoI sensor
`maxAoiSensor e ϕ` on frequency channel `freqRule (ϕ n) h`, leaving all other sensors idle. -/
def persistentSerialPolicyOf [DecidableEq N] (e : N ≃ Fin (Fintype.card N))
    (freqRule : ℕ → M_tilde → M_freq) : StationarySchedulingPolicy N M_tilde M_freq :=
  fun ϕ h n ↦ if n = maxAoiSensor e ϕ then some (freqRule (ϕ n) h) else none

theorem persistentSerialPolicyOf_apply [DecidableEq N] (e : N ≃ Fin (Fintype.card N))
    (freqRule : ℕ → M_tilde → M_freq) (ϕ : N → ℕ) (h : M_tilde) (n : N) :
    persistentSerialPolicyOf e freqRule ϕ h n =
      if n = maxAoiSensor e ϕ then some (freqRule (ϕ n) h) else none := by rfl

/-- Every scheduling action produced by `persistentSerialPolicyOf` satisfies the channel
contention constraint. -/
theorem isValidSchedulingAction_persistentSerialPolicyOf [DecidableEq N]
    (e : N ≃ Fin (Fintype.card N)) (freqRule : ℕ → M_tilde → M_freq)
    (ϕ : N → ℕ) (h : M_tilde) :
    IsValidSchedulingAction (persistentSerialPolicyOf e freqRule ϕ h) := by
  rw [isValidSchedulingAction_def]
  intro n₁ n₂ m h1 h2
  rw [persistentSerialPolicyOf_apply] at h1 h2
  split_ifs at h1 with hn1
  split_ifs at h2 with hn2
  exact hn1.trans hn2.symm

/-- Deterministic one-step AoI update under a persistent serial policy given success bit `succ`. -/
def persistentSerialStepAoi [DecidableEq N] (e : N ≃ Fin (Fintype.card N))
    (ϕ : N → ℕ) (succ : Bool) : N → ℕ :=
  if succ then aoiNextVec (fun n ↦ decide (n = maxAoiSensor e ϕ)) ϕ
  else aoiNextVec (fun _ ↦ false) ϕ

@[simp, grind =]
theorem persistentSerialStepAoi_false [DecidableEq N] (e : N ≃ Fin (Fintype.card N))
    (ϕ : N → ℕ) :
    persistentSerialStepAoi e ϕ false = aoiNextVec (fun _ ↦ false) ϕ := by rfl

@[simp, grind =]
theorem persistentSerialStepAoi_true [DecidableEq N] (e : N ≃ Fin (Fintype.card N))
    (ϕ : N → ℕ) :
    persistentSerialStepAoi e ϕ true =
      aoiNextVec (fun n ↦ decide (n = maxAoiSensor e ϕ)) ϕ := by rfl

/-- Deterministic AoI trajectory under a persistent serial policy driven by success bits `w`. -/
def persistentSerialAoiPath [DecidableEq N] (e : N ≃ Fin (Fintype.card N))
    (ϕ : N → ℕ) (w : ℕ → Bool) : ℕ → N → ℕ
  | 0 => ϕ
  | r + 1 => persistentSerialStepAoi e (persistentSerialAoiPath e ϕ w r) (w r)

@[simp, grind =]
theorem persistentSerialAoiPath_zero [DecidableEq N] (e : N ≃ Fin (Fintype.card N))
    (ϕ : N → ℕ) (w : ℕ → Bool) :
    persistentSerialAoiPath e ϕ w 0 = ϕ := by rfl

@[simp, grind =]
theorem persistentSerialAoiPath_succ [DecidableEq N] (e : N ≃ Fin (Fintype.card N))
    (ϕ : N → ℕ) (w : ℕ → Bool) (r : ℕ) :
    persistentSerialAoiPath e ϕ w (r + 1) =
      persistentSerialStepAoi e (persistentSerialAoiPath e ϕ w r) (w r) := by rfl

private theorem one_le_persistentSerialAoiPath [DecidableEq N] (e : N ≃ Fin (Fintype.card N))
    {ϕ : N → ℕ} (hϕ : ∀ m, 1 ≤ ϕ m) (w : ℕ → Bool) (r : ℕ) (m : N) :
    1 ≤ persistentSerialAoiPath e ϕ w r m := by
  induction r with
  | zero => exact hϕ m
  | succ r _ =>
    rw [persistentSerialAoiPath_succ]
    cases w r
    · exact one_le_aoiNextVec _ _ m
    · exact one_le_aoiNextVec _ _ m

private theorem persistentSerialAoiPath_succ_le_add_one [DecidableEq N]
    (e : N ≃ Fin (Fintype.card N)) (ϕ : N → ℕ) (w : ℕ → Bool) (r : ℕ) (m : N) :
    persistentSerialAoiPath e ϕ w (r + 1) m ≤ persistentSerialAoiPath e ϕ w r m + 1 := by
  rw [persistentSerialAoiPath_succ]
  cases w r
  · exact aoiNextVec_le_add_one _ _ m
  · exact aoiNextVec_le_add_one _ _ m

/-- Pigeonhole bound for persistent serial scheduling: if every sensor starts with AoI `≥ 1` and
sensor `n` never achieves a successful transmission in `k` steps, then strictly fewer than `|N|`
total transmissions can succeed across all sensors during those `k` steps. -/
theorem card_successes_lt_card_of_sensor_no_success [DecidableEq N]
    (e : N ≃ Fin (Fintype.card N)) {ϕ : N → ℕ} (hϕ : ∀ m, 1 ≤ ϕ m) {k : ℕ}
    (w : Fin k → Bool) (n : N)
    (hno : ∀ r : Fin k, ¬ (w r = true ∧
      maxAoiSensor e (persistentSerialAoiPath e ϕ
        (fun s ↦ if h : s < k then w ⟨s, h⟩ else false) r.val) = n)) :
    (Finset.univ.filter (fun r : Fin k ↦ w r = true)).card < Fintype.card N := by
  let wExt : ℕ → Bool := fun s ↦ if h : s < k then w ⟨s, h⟩ else false
  let path : ℕ → N → ℕ := persistentSerialAoiPath e ϕ wExt
  let sched : Fin k → N := fun r ↦ maxAoiSensor e (path r.val)
  let S : Finset (Fin k) := Finset.univ.filter (fun r : Fin k ↦ w r = true)
  have hstep_n (s : ℕ) (hs : s < k) : path (s + 1) n = path s n + 1 := by
    have hnot := hno ⟨s, hs⟩
    change persistentSerialStepAoi e (path s) (wExt s) n = path s n + 1
    have hw_eq : wExt s = w ⟨s, hs⟩ := dite_eq_left hs
    rw [hw_eq]
    cases hw : w ⟨s, hs⟩ with
    | false => simp
    | true =>
      have hne : maxAoiSensor e (path s) ≠ n := fun heq ↦ hnot ⟨hw, heq⟩
      simp [Ne.symm hne]
  have hlt_after (r₁ : Fin k) (hr₁ : r₁ ∈ S) (s : ℕ) (hs1 : r₁.val + 1 ≤ s) (hsk : s ≤ k) :
      path s (sched r₁) < path s n := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs1
    induction d with
    | zero =>
      have hw1 : w r₁ = true := (Finset.mem_filter.mp hr₁).2
      have hne : sched r₁ ≠ n := fun heq ↦ hno r₁ ⟨hw1, heq⟩
      have hpath_m : path (r₁.val + 1) (sched r₁) = 1 := by
        change persistentSerialStepAoi e (path r₁.val) (wExt r₁.val) (sched r₁) = 1
        have hw_eq : wExt r₁.val = true := by simp [wExt, r₁.isLt, hw1]
        simp [hw_eq, sched]
      have hpath_n : path (r₁.val + 1) n = path r₁.val n + 1 := hstep_n r₁.val r₁.isLt
      have hge1 : 1 ≤ path r₁.val n := one_le_persistentSerialAoiPath e hϕ wExt r₁.val n
      simp only [Nat.add_zero]
      omega
    | succ d ih =>
      have hprev : path (r₁.val + 1 + d) (sched r₁) < path (r₁.val + 1 + d) n :=
        ih (by omega) (by omega)
      have hlt_k : r₁.val + 1 + d < k := by omega
      have hle_m : path (r₁.val + 1 + d + 1) (sched r₁) ≤
          path (r₁.val + 1 + d) (sched r₁) + 1 :=
        persistentSerialAoiPath_succ_le_add_one e ϕ wExt (r₁.val + 1 + d) (sched r₁)
      have heq_n : path (r₁.val + 1 + d + 1) n = path (r₁.val + 1 + d) n + 1 :=
        hstep_n (r₁.val + 1 + d) hlt_k
      have hassoc : r₁.val + 1 + (d + 1) = r₁.val + 1 + d + 1 := by omega
      rw [hassoc]
      omega
  have hmaps : Set.MapsTo sched (S : Set (Fin k)) ((Finset.univ.erase n : Finset N) : Set N) := by
    intro r hr
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    intro heq
    exact hno r ⟨(Finset.mem_filter.mp hr).2, heq⟩
  have hinj : Set.InjOn sched (S : Set (Fin k)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 := hlt_after r₁ hr₁ r₂.val (by omega) (le_of_lt r₂.isLt)
      have h2 := le_aoi_maxAoiSensor e (path r₂.val) n
      change path r₂.val n ≤ path r₂.val (sched r₂) at h2
      rw [← heq] at h2
      omega
    · have h1 := hlt_after r₂ hr₂ r₁.val (by omega) (le_of_lt r₁.isLt)
      have h2 := le_aoi_maxAoiSensor e (path r₁.val) n
      change path r₁.val n ≤ path r₁.val (sched r₁) at h2
      rw [heq] at h2
      omega
  have hcard_le : S.card ≤ (Finset.univ.erase n).card :=
    Finset.card_le_card_of_injOn sched hmaps hinj
  have hcard_erase : (Finset.univ.erase n).card = Fintype.card N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_univ]
  have hpos : 0 < Fintype.card N := Fintype.card_pos
  dsimp [S] at hcard_le
  omega

/-- Channel transition matrix product along a `k`-step success/failure bit pattern `w` under
persistent serial scheduling. -/
def persistentSerialPatternMatrix [DecidableEq N] [Fintype M_tilde] [DecidableEq M_tilde]
    (e : N ≃ Fin (Fintype.card N))
    (failMat succMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ) :
    (k : ℕ) → (N → ℕ) → (Fin k → Bool) → Matrix M_tilde M_tilde ℝ
  | 0, _, _ => 1
  | k + 1, ϕ, w =>
    (if w 0 then succMat ϕ else failMat ϕ) *
      persistentSerialPatternMatrix e failMat succMat k
        (persistentSerialStepAoi e ϕ (w 0)) (fun r ↦ w r.succ)

@[simp, grind =]
theorem persistentSerialPatternMatrix_zero [DecidableEq N] [Fintype M_tilde] [DecidableEq M_tilde]
    (e : N ≃ Fin (Fintype.card N))
    (failMat succMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ)
    (ϕ : N → ℕ) (w : Fin 0 → Bool) :
    persistentSerialPatternMatrix e failMat succMat 0 ϕ w = 1 := by rfl

@[simp, grind =]
theorem persistentSerialPatternMatrix_succ [DecidableEq N] [Fintype M_tilde] [DecidableEq M_tilde]
    (e : N ≃ Fin (Fintype.card N))
    (failMat succMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ)
    (k : ℕ) (ϕ : N → ℕ) (w : Fin (k + 1) → Bool) :
    persistentSerialPatternMatrix e failMat succMat (k + 1) ϕ w =
      (if w 0 then succMat ϕ else failMat ϕ) *
        persistentSerialPatternMatrix e failMat succMat k
          (persistentSerialStepAoi e ϕ (w 0)) (fun r ↦ w r.succ) := by rfl

/-- Entrywise nonnegativity of `persistentSerialPatternMatrix` when `failMat` and `succMat` are
entrywise nonnegative. -/
theorem persistentSerialPatternMatrix_nonneg [DecidableEq N] [Fintype M_tilde]
    [DecidableEq M_tilde] (e : N ≃ Fin (Fintype.card N))
    {failMat succMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ}
    (hfail : ∀ ϕ h h', 0 ≤ failMat ϕ h h') (hsucc : ∀ ϕ h h', 0 ≤ succMat ϕ h h') :
    ∀ (k : ℕ) (ϕ : N → ℕ) (w : Fin k → Bool) (h h' : M_tilde),
      0 ≤ persistentSerialPatternMatrix e failMat succMat k ϕ w h h'
  | 0, _, _, h, h' => by
    rw [persistentSerialPatternMatrix_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | k + 1, ϕ, w, h, h' => by
    rw [persistentSerialPatternMatrix_succ, Matrix.mul_apply]
    refine Finset.sum_nonneg fun h₁ _ ↦ mul_nonneg ?_
      (persistentSerialPatternMatrix_nonneg e hfail hsucc k _ _ h₁ h')
    cases w 0
    · simpa using hfail ϕ h h₁
    · simpa using hsucc ϕ h h₁

private theorem persistentSerialAoiPath_shift [DecidableEq N] (e : N ≃ Fin (Fintype.card N))
    (ϕ : N → ℕ) (k : ℕ) (w : Fin (k + 1) → Bool) (r : ℕ) (hr : r ≤ k) :
    persistentSerialAoiPath e ϕ (fun s ↦ if h : s < k + 1 then w ⟨s, h⟩ else false) (r + 1) =
      persistentSerialAoiPath e (persistentSerialStepAoi e ϕ (w 0))
        (fun s ↦ if h : s < k then w ⟨s + 1, Nat.succ_lt_succ h⟩ else false) r := by
  induction r with
  | zero =>
    simp [persistentSerialAoiPath]
  | succ r ih =>
    rw [persistentSerialAoiPath_succ, ih (by omega), persistentSerialAoiPath_succ]
    have hlt1 : r + 1 < k + 1 := by omega
    have hlt2 : r < k := by omega
    simp [hlt1, hlt2]

private theorem lintegral_persistentSerial_kernel_pow [DecidableEq N] [Fintype M_tilde]
    [DecidableEq M_tilde] [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    (e : N ≃ Fin (Fintype.card N))
    {failMat succMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ}
    (hfail : ∀ ϕ h h', 0 ≤ failMat ϕ h h') (hsucc : ∀ ϕ h h', 0 ≤ succMat ϕ h h')
    (κ : Kernel ((N → ℕ) × M_tilde) ((N → ℕ) × M_tilde)) [IsMarkovKernel κ]
    (hκ : ∀ (ϕ : N → ℕ) (h : M_tilde) (f : (N → ℕ) × M_tilde → ℝ≥0∞),
      ∫⁻ y, f y ∂(κ (ϕ, h)) =
        ∑ h' : M_tilde,
          (ENNReal.ofReal (failMat ϕ h h') * f (persistentSerialStepAoi e ϕ false, h') +
            ENNReal.ofReal (succMat ϕ h h') * f (persistentSerialStepAoi e ϕ true, h'))) :
    ∀ (k : ℕ) (ϕ : N → ℕ) (h : M_tilde) (f : (N → ℕ) × M_tilde → ℝ≥0∞),
      ∫⁻ y, f y ∂((κ ^ k) (ϕ, h)) =
        ∑ w : Fin k → Bool, ∑ h' : M_tilde,
          ENNReal.ofReal (persistentSerialPatternMatrix e failMat succMat k ϕ w h h') *
            f (persistentSerialAoiPath e ϕ
              (fun s ↦ if hs : s < k then w ⟨s, hs⟩ else false) k, h')
  | 0, ϕ, h, f => by
    rw [pow_zero]
    change ∫⁻ y, f y ∂(Kernel.id (ϕ, h)) = _
    rw [Kernel.id_apply, lintegral_dirac]
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim w Fin.elim0
    rw [huniq, Finset.sum_singleton, Finset.sum_eq_single h]
    · simp only [persistentSerialPatternMatrix_zero, persistentSerialAoiPath_zero,
        Matrix.one_apply, ↓reduceIte, ENNReal.ofReal_one, one_mul]
    · intro h' _ hne
      simp [persistentSerialPatternMatrix_zero, Ne.symm hne]
    · intro hmem
      exact absurd (Finset.mem_univ h) hmem
  | k + 1, ϕ, h, f => by
    have hpow : κ ^ (k + 1) = (κ ^ k) ∘ₖ κ := by
      rw [Kernel.pow_add, pow_one]
    rw [hpow, Kernel.lintegral_comp _ _ _ Measurable.of_discrete, hκ]
    simp_rw [lintegral_persistentSerial_kernel_pow e hfail hsucc κ hκ k]
    let splitEquiv : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun w ↦ (w 0, fun r ↦ w r.succ)
        left_inv := fun ⟨b, w'⟩ ↦ by ext <;> simp
        right_inv := fun w ↦ by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type, Fintype.sum_bool,
      Finset.sum_add_distrib]
    conv_rhs => rw [add_comm]
    congr 1
    · calc ∑ h₁ : M_tilde, ENNReal.ofReal (failMat ϕ h h₁) *
            ∑ w' : Fin k → Bool, ∑ h' : M_tilde,
              ENNReal.ofReal (persistentSerialPatternMatrix e failMat succMat k
                (persistentSerialStepAoi e ϕ false) w' h₁ h') *
              f (persistentSerialAoiPath e (persistentSerialStepAoi e ϕ false)
                (fun s ↦ if hs : s < k then w' ⟨s, hs⟩ else false) k, h')
          = ∑ w' : Fin k → Bool, ∑ h' : M_tilde, ∑ h₁ : M_tilde,
              ENNReal.ofReal (failMat ϕ h h₁) *
                (ENNReal.ofReal (persistentSerialPatternMatrix e failMat succMat k
                  (persistentSerialStepAoi e ϕ false) w' h₁ h') *
                f (persistentSerialAoiPath e (persistentSerialStepAoi e ϕ false)
                  (fun s ↦ if hs : s < k then w' ⟨s, hs⟩ else false) k, h')) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w' _ ↦ Finset.sum_comm
        _ = ∑ w' : Fin k → Bool, ∑ h' : M_tilde,
              ENNReal.ofReal (persistentSerialPatternMatrix e failMat succMat (k + 1) ϕ
                (splitEquiv (false, w')) h h') *
              f (persistentSerialAoiPath e ϕ
                (fun s ↦ if hs : s < k + 1 then (splitEquiv (false, w')) ⟨s, hs⟩ else false)
                (k + 1), h') := by
            refine Finset.sum_congr rfl fun w' _ ↦ Finset.sum_congr rfl fun h' _ ↦ ?_
            have hshift := persistentSerialAoiPath_shift e ϕ k (splitEquiv (false, w')) k le_rfl
            have hw2 : (fun s ↦ if h : s < k then
                (splitEquiv (false, w')) ⟨s + 1, Nat.succ_lt_succ h⟩ else false) =
                fun s ↦ if hs : s < k then w' ⟨s, hs⟩ else false := by
              ext s
              split_ifs with hs
              · simp only [splitEquiv, Equiv.coe_fn_mk]
                rw [show (⟨s + 1, Nat.succ_lt_succ hs⟩ : Fin (k + 1)) = (⟨s, hs⟩ : Fin k).succ
                    from Fin.ext rfl, Fin.cons_succ]
              · rfl
            have h0_eq : (splitEquiv (false, w')) 0 = false := rfl
            have hshift' : persistentSerialAoiPath e ϕ
                (fun s ↦ if hs : s < k + 1 then (splitEquiv (false, w')) ⟨s, hs⟩ else false)
                (k + 1) =
                persistentSerialAoiPath e (persistentSerialStepAoi e ϕ false)
                  (fun s ↦ if hs : s < k then w' ⟨s, hs⟩ else false) k := by
              rw [hshift, hw2, h0_eq]
            rw [hshift', persistentSerialPatternMatrix_succ]
            simp only [splitEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ,
              Bool.false_eq_true, ↓reduceIte, Matrix.mul_apply]
            rw [ENNReal.ofReal_sum_of_nonneg fun h₁ _ ↦ mul_nonneg (hfail ϕ h h₁)
              (persistentSerialPatternMatrix_nonneg e hfail hsucc k _ _ h₁ h'), Finset.sum_mul]
            refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
            rw [← mul_assoc, ENNReal.ofReal_mul (hfail ϕ h h₁)]
    · calc ∑ h₁ : M_tilde, ENNReal.ofReal (succMat ϕ h h₁) *
            ∑ w' : Fin k → Bool, ∑ h' : M_tilde,
              ENNReal.ofReal (persistentSerialPatternMatrix e failMat succMat k
                (persistentSerialStepAoi e ϕ true) w' h₁ h') *
              f (persistentSerialAoiPath e (persistentSerialStepAoi e ϕ true)
                (fun s ↦ if hs : s < k then w' ⟨s, hs⟩ else false) k, h')
          = ∑ w' : Fin k → Bool, ∑ h' : M_tilde, ∑ h₁ : M_tilde,
              ENNReal.ofReal (succMat ϕ h h₁) *
                (ENNReal.ofReal (persistentSerialPatternMatrix e failMat succMat k
                  (persistentSerialStepAoi e ϕ true) w' h₁ h') *
                f (persistentSerialAoiPath e (persistentSerialStepAoi e ϕ true)
                  (fun s ↦ if hs : s < k then w' ⟨s, hs⟩ else false) k, h')) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w' _ ↦ Finset.sum_comm
        _ = ∑ w' : Fin k → Bool, ∑ h' : M_tilde,
              ENNReal.ofReal (persistentSerialPatternMatrix e failMat succMat (k + 1) ϕ
                (splitEquiv (true, w')) h h') *
              f (persistentSerialAoiPath e ϕ
                (fun s ↦ if hs : s < k + 1 then (splitEquiv (true, w')) ⟨s, hs⟩ else false)
                (k + 1), h') := by
            refine Finset.sum_congr rfl fun w' _ ↦ Finset.sum_congr rfl fun h' _ ↦ ?_
            have hshift := persistentSerialAoiPath_shift e ϕ k (splitEquiv (true, w')) k le_rfl
            have hw2 : (fun s ↦ if h : s < k then
                (splitEquiv (true, w')) ⟨s + 1, Nat.succ_lt_succ h⟩ else false) =
                fun s ↦ if hs : s < k then w' ⟨s, hs⟩ else false := by
              ext s
              split_ifs with hs
              · simp only [splitEquiv, Equiv.coe_fn_mk]
                rw [show (⟨s + 1, Nat.succ_lt_succ hs⟩ : Fin (k + 1)) = (⟨s, hs⟩ : Fin k).succ
                    from Fin.ext rfl, Fin.cons_succ]
              · rfl
            have h0_eq : (splitEquiv (true, w')) 0 = true := rfl
            have hshift' : persistentSerialAoiPath e ϕ
                (fun s ↦ if hs : s < k + 1 then (splitEquiv (true, w')) ⟨s, hs⟩ else false)
                (k + 1) =
                persistentSerialAoiPath e (persistentSerialStepAoi e ϕ true)
                  (fun s ↦ if hs : s < k then w' ⟨s, hs⟩ else false) k := by
              rw [hshift, hw2, h0_eq]
            rw [hshift', persistentSerialPatternMatrix_succ]
            simp only [splitEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ,
              ↓reduceIte, Matrix.mul_apply]
            rw [ENNReal.ofReal_sum_of_nonneg fun h₁ _ ↦ mul_nonneg (hsucc ϕ h h₁)
              (persistentSerialPatternMatrix_nonneg e hfail hsucc k _ _ h₁ h'), Finset.sum_mul]
            refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
            rw [← mul_assoc, ENNReal.ofReal_mul (hsucc ϕ h h₁)]

/-- `k`-step AoI tail bound for any persistent serial Markov kernel: starting from `(ϕ, h)` with
`∀ m, 1 ≤ ϕ m`, the probability that sensor `n` has AoI `≥ k + 1` after `k` steps is bounded above
by the sum of row-`h` sums of `persistentSerialPatternMatrix` over bit patterns `w : Fin k → Bool`
having strictly fewer than `|N|` successes. -/
theorem persistentSerial_kernel_pow_tail_le [DecidableEq N] [Fintype M_tilde]
    [DecidableEq M_tilde] [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    (e : N ≃ Fin (Fintype.card N))
    {failMat succMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ}
    (hfail : ∀ ϕ h h', 0 ≤ failMat ϕ h h') (hsucc : ∀ ϕ h h', 0 ≤ succMat ϕ h h')
    (κ : Kernel ((N → ℕ) × M_tilde) ((N → ℕ) × M_tilde)) [IsMarkovKernel κ]
    (hκ : ∀ (ϕ : N → ℕ) (h : M_tilde) (f : (N → ℕ) × M_tilde → ℝ≥0∞),
      ∫⁻ y, f y ∂(κ (ϕ, h)) =
        ∑ h' : M_tilde,
          (ENNReal.ofReal (failMat ϕ h h') * f (persistentSerialStepAoi e ϕ false, h') +
            ENNReal.ofReal (succMat ϕ h h') * f (persistentSerialStepAoi e ϕ true, h')))
    (k : ℕ) {ϕ : N → ℕ} (hϕ : ∀ m, 1 ≤ ϕ m) (h : M_tilde) (n : N) :
    ((κ ^ k) (ϕ, h)) {x | k + 1 ≤ x.1 n} ≤
      ENNReal.ofReal
        (∑ w ∈ (Finset.univ : Finset (Fin k → Bool)).filter
            (fun w ↦ (Finset.univ.filter (fun r ↦ w r = true)).card < Fintype.card N),
          ∑ h' : M_tilde, persistentSerialPatternMatrix e failMat succMat k ϕ w h h') := by
  let S : Set ((N → ℕ) × M_tilde) := {x | k + 1 ≤ x.1 n}
  let good : Finset (Fin k → Bool) := (Finset.univ : Finset (Fin k → Bool)).filter
    (fun w ↦ (Finset.univ.filter (fun r ↦ w r = true)).card < Fintype.card N)
  rw [← lintegral_indicator_one (s := S) .of_discrete,
    lintegral_persistentSerial_kernel_pow e hfail hsucc κ hκ k ϕ h]
  have hofReal : ENNReal.ofReal
      (∑ w ∈ good, ∑ h' : M_tilde, persistentSerialPatternMatrix e failMat succMat k ϕ w h h') =
      ∑ w ∈ good, ∑ h' : M_tilde,
        ENNReal.ofReal (persistentSerialPatternMatrix e failMat succMat k ϕ w h h') := by
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ ↦ Finset.sum_nonneg fun h' _ ↦
      persistentSerialPatternMatrix_nonneg e hfail hsucc k ϕ w h h']
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun h' _ ↦
      persistentSerialPatternMatrix_nonneg e hfail hsucc k ϕ w h h']
  rw [hofReal]
  have hsub_zero : ∑ w ∈ Finset.univ, ∑ h' : M_tilde,
      ENNReal.ofReal (persistentSerialPatternMatrix e failMat succMat k ϕ w h h') *
        S.indicator 1 (persistentSerialAoiPath e ϕ
          (fun s ↦ if hs : s < k then w ⟨s, hs⟩ else false) k, h') =
      ∑ w ∈ good, ∑ h' : M_tilde,
        ENNReal.ofReal (persistentSerialPatternMatrix e failMat succMat k ϕ w h h') *
          S.indicator 1 (persistentSerialAoiPath e ϕ
            (fun s ↦ if hs : s < k then w ⟨s, hs⟩ else false) k, h') := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hnot ↦ ?_
    refine Finset.sum_eq_zero fun h' _ ↦ ?_
    have hnot_mem : (persistentSerialAoiPath e ϕ
        (fun s ↦ if hs : s < k then w ⟨s, hs⟩ else false) k, h') ∉ S := by
      intro hmem
      apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
      refine card_successes_lt_card_of_sensor_no_success e hϕ w n fun r ⟨hwr, hmax⟩ ↦ ?_
      let wExt : ℕ → Bool := fun s ↦ if hs : s < k then w ⟨s, hs⟩ else false
      have hreset : persistentSerialAoiPath e ϕ wExt (r.val + 1) n = 1 := by
        rw [persistentSerialAoiPath_succ]
        have hw_eq : wExt r.val = true := by simp [wExt, r.isLt, hwr]
        have hmax' : maxAoiSensor e (persistentSerialAoiPath e ϕ wExt r.val) = n := hmax
        rw [hw_eq, persistentSerialStepAoi_true, aoiNextVec_apply, hmax', decide_eq_true rfl,
          aoiNext_true]
      have hgrow : ∀ d : ℕ, persistentSerialAoiPath e ϕ wExt (r.val + 1 + d) n ≤ 1 + d := by
        intro d
        induction d with
        | zero => simp [hreset]
        | succ d ih =>
          have hstep := persistentSerialAoiPath_succ_le_add_one e ϕ wExt (r.val + 1 + d) n
          have hassoc : r.val + 1 + (d + 1) = r.val + 1 + d + 1 := by omega
          rw [hassoc]
          omega
      have hk_eq : r.val + 1 + (k - (r.val + 1)) = k := by omega
      have hle_k : persistentSerialAoiPath e ϕ wExt k n ≤ 1 + (k - (r.val + 1)) := by
        simpa [hk_eq] using hgrow (k - (r.val + 1))
      have hge : k + 1 ≤ persistentSerialAoiPath e ϕ wExt k n := hmem
      omega
    simp [Set.indicator, hnot_mem]
  rw [hsub_zero]
  refine Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun h' _ ↦ ?_
  by_cases hmem : (persistentSerialAoiPath e ϕ
      (fun s ↦ if hs : s < k then w ⟨s, hs⟩ else false) k, h') ∈ S
  · simp [Set.indicator, hmem]
  · simp [Set.indicator, hmem]

/-- Verification that `currentCSIKernel d M_mat (persistentSerialPolicyOf e freqRule)` satisfies
the two-branch Lebesgue integral identity required by `persistentSerial_kernel_pow_tail_le`. -/
theorem lintegral_currentCSIKernel_persistentSerial [DecidableEq N] [Fintype M_tilde]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    (e : N ≃ Fin (Fintype.card N)) (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (freqRule : ℕ → M_tilde → M_freq)
    (ϕ : N → ℕ) (h : M_tilde) (f : (N → ℕ) × M_tilde → ℝ≥0∞) :
    ∫⁻ y, f y ∂(currentCSIKernel d M_mat (persistentSerialPolicyOf e freqRule) (ϕ, h)) =
      ∑ h' : M_tilde,
        (ENNReal.ofReal (d h (freqRule (ϕ (maxAoiSensor e ϕ)) h) * M_mat h h') *
            f (persistentSerialStepAoi e ϕ false, h') +
          ENNReal.ofReal ((1 - d h (freqRule (ϕ (maxAoiSensor e ϕ)) h)) * M_mat h h') *
            f (persistentSerialStepAoi e ϕ true, h')) := by
  let a : N := maxAoiSensor e ϕ
  let m : M_freq := freqRule (ϕ a) h
  let γ0 : N → Bool := fun _ ↦ false
  let γ1 : N → Bool := fun n ↦ decide (n = a)
  have hne : γ0 ≠ γ1 := by
    intro heq
    have hval := congrFun heq a
    simp [γ0, γ1] at hval
  have hact : persistentSerialPolicyOf e freqRule ϕ h = fun n ↦ if n = a then some m else none := by
    ext n
    rw [persistentSerialPolicyOf_apply]
    by_cases hn : n = a
    · subst hn; simp [a, m]
    · simp [a, hn]
  rw [lintegral_currentCSIKernel, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ ↦ ?_
  rw [hact]
  have hpair : ({γ0, γ1} : Finset (N → Bool)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hpair]
  · rw [Finset.sum_pair hne, receptionProb_singleScheduled_allFalse,
      receptionProb_singleScheduled_onlyTrue]
    rfl
  · intro γ _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [receptionProb_singleScheduled_eq_zero d h a m hnot.1 hnot.2, zero_mul,
      ENNReal.ofReal_zero, zero_mul]

/-- Verification that `delayedCSIKernel d M_mat (persistentSerialPolicyOf e freqRule)` satisfies
the two-branch Lebesgue integral identity required by `persistentSerial_kernel_pow_tail_le`. -/
theorem lintegral_delayedCSIKernel_persistentSerial [DecidableEq N] [Fintype M_tilde]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    (e : N ≃ Fin (Fintype.card N)) (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (freqRule : ℕ → M_tilde → M_freq)
    (ϕ : N → ℕ) (h : M_tilde) (f : (N → ℕ) × M_tilde → ℝ≥0∞) :
    ∫⁻ y, f y ∂(delayedCSIKernel d M_mat (persistentSerialPolicyOf e freqRule) (ϕ, h)) =
      ∑ h' : M_tilde,
        (ENNReal.ofReal (M_mat h h' * d h' (freqRule (ϕ (maxAoiSensor e ϕ)) h)) *
            f (persistentSerialStepAoi e ϕ false, h') +
          ENNReal.ofReal (M_mat h h' * (1 - d h' (freqRule (ϕ (maxAoiSensor e ϕ)) h))) *
            f (persistentSerialStepAoi e ϕ true, h')) := by
  let a : N := maxAoiSensor e ϕ
  let m : M_freq := freqRule (ϕ a) h
  let γ0 : N → Bool := fun _ ↦ false
  let γ1 : N → Bool := fun n ↦ decide (n = a)
  have hne : γ0 ≠ γ1 := by
    intro heq
    have hval := congrFun heq a
    simp [γ0, γ1] at hval
  have hact : persistentSerialPolicyOf e freqRule ϕ h = fun n ↦ if n = a then some m else none := by
    ext n
    rw [persistentSerialPolicyOf_apply]
    by_cases hn : n = a
    · subst hn; simp [a, m]
    · simp [a, hn]
  rw [lintegral_delayedCSIKernel]
  refine Finset.sum_congr rfl fun h' _ ↦ ?_
  rw [hact]
  have hpair : ({γ0, γ1} : Finset (N → Bool)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hpair]
  · rw [Finset.sum_pair hne, receptionProb_singleScheduled_allFalse,
      receptionProb_singleScheduled_onlyTrue]
    rfl
  · intro γ _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [receptionProb_singleScheduled_eq_zero d h' a m hnot.1 hnot.2, mul_zero,
      ENNReal.ofReal_zero, zero_mul]

end PersistentSerial

/-! ### 6. Exponential Row-Sum and AoI Tail Bounds for Persistent Serial Scheduling -/

section PersistentSerialExponentialDecay

variable {N M_tilde : Type*} [Fintype N] [Nonempty N] [DecidableEq N]
  [Fintype M_tilde] [DecidableEq M_tilde]

omit [DecidableEq M_tilde] in
private theorem mul_rowSum_le_of_nonneg {A B : Matrix M_tilde M_tilde ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (_hB : ∀ i j, 0 ≤ B i j)
    {α β : ℝ} (hβ : 0 ≤ β)
    (hrowA : ∀ i : M_tilde, ∑ j : M_tilde, A i j ≤ α)
    (hrowB : ∀ i : M_tilde, ∑ j : M_tilde, B i j ≤ β)
    (i : M_tilde) :
    ∑ j : M_tilde, (A * B) i j ≤ α * β := by
  simp_rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  have h1 : ∑ k : M_tilde, ∑ j : M_tilde, A i k * B k j =
      ∑ k : M_tilde, A i k * ∑ j : M_tilde, B k j :=
    Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  rw [h1]
  have h2 : ∑ k : M_tilde, A i k * ∑ j : M_tilde, B k j ≤
      ∑ k : M_tilde, A i k * β :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hrowB k) (hA i k)
  rw [← Finset.sum_mul] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right (hrowA i) hβ)

/-- Contiguous `m`-step all-failure transition product starting from AoI vector `ϕ` under
persistent serial scheduling. -/
def persistentSerialFailRun (e : N ≃ Fin (Fintype.card N))
    (failMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ) :
    ℕ → (N → ℕ) → Matrix M_tilde M_tilde ℝ
  | 0, _ => 1
  | m + 1, ϕ => failMat ϕ * persistentSerialFailRun e failMat m (persistentSerialStepAoi e ϕ false)

@[simp, grind =]
theorem persistentSerialFailRun_zero (e : N ≃ Fin (Fintype.card N))
    (failMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ) (ϕ : N → ℕ) :
    persistentSerialFailRun e failMat 0 ϕ = 1 := by rfl

@[simp, grind =]
theorem persistentSerialFailRun_succ (e : N ≃ Fin (Fintype.card N))
    (failMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ) (m : ℕ) (ϕ : N → ℕ) :
    persistentSerialFailRun e failMat (m + 1) ϕ =
      failMat ϕ * persistentSerialFailRun e failMat m (persistentSerialStepAoi e ϕ false) := by rfl

theorem persistentSerialFailRun_nonneg (e : N ≃ Fin (Fintype.card N))
    {failMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ}
    (hfail : ∀ ϕ h h', 0 ≤ failMat ϕ h h') :
    ∀ (m : ℕ) (ϕ : N → ℕ) (h h' : M_tilde), 0 ≤ persistentSerialFailRun e failMat m ϕ h h'
  | 0, _, h, h' => by
    rw [persistentSerialFailRun_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | m + 1, ϕ, h, h' => by
    rw [persistentSerialFailRun_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hfail ϕ h k) (persistentSerialFailRun_nonneg e hfail m _ k h')

private theorem persistentSerialPatternMatrix_eq_failRun_of_all_false
    (e : N ≃ Fin (Fintype.card N))
    (failMat succMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ) :
    ∀ (k : ℕ) (ϕ : N → ℕ) (w : Fin k → Bool),
      (∀ r : Fin k, w r = false) →
      persistentSerialPatternMatrix e failMat succMat k ϕ w =
        persistentSerialFailRun e failMat k ϕ
  | 0, _, _, _ => rfl
  | k + 1, ϕ, w, hw => by
    rw [persistentSerialPatternMatrix_succ, persistentSerialFailRun_succ]
    have hw0 : w 0 = false := hw 0
    simp only [hw0, Bool.false_eq_true, ↓reduceIte]
    rw [persistentSerialPatternMatrix_eq_failRun_of_all_false e failMat succMat k _ _
      fun r ↦ hw r.succ]

private theorem persistentSerialPatternMatrix_cast
    (e : N ≃ Fin (Fintype.card N))
    (failMat succMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (ϕ : N → ℕ)
    (w₁ : Fin k₁ → Bool) (w₂ : Fin k₂ → Bool)
    (hw : ∀ (i : ℕ) (h₁ : i < k₁) (h₂ : i < k₂), w₁ ⟨i, h₁⟩ = w₂ ⟨i, h₂⟩) :
    persistentSerialPatternMatrix e failMat succMat k₁ ϕ w₁ =
      persistentSerialPatternMatrix e failMat succMat k₂ ϕ w₂ := by
  subst hk
  congr 1
  ext ⟨i, hi⟩
  exact hw i hi hi

private theorem persistentSerialPatternMatrix_split_at_first_true
    (e : N ≃ Fin (Fintype.card N))
    (failMat succMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ) :
    ∀ (k : ℕ) (ϕ : N → ℕ) (w : Fin k → Bool) (r₀ : Fin k),
      w r₀ = true →
      (∀ r : Fin k, r < r₀ → w r = false) →
      ∃ (ϕ_mid : N → ℕ) (w_rest : Fin (k - r₀.val - 1) → Bool),
        persistentSerialPatternMatrix e failMat succMat k ϕ w =
          persistentSerialFailRun e failMat r₀.val ϕ * succMat ϕ_mid *
            persistentSerialPatternMatrix e failMat succMat (k - r₀.val - 1)
              (persistentSerialStepAoi e ϕ_mid true) w_rest ∧
        (Finset.univ.filter (fun r : Fin (k - r₀.val - 1) ↦ w_rest r = true)).card + 1 =
          (Finset.univ.filter (fun r : Fin k ↦ w r = true)).card
  | 0, _, _, r₀, _, _ => Fin.elim0 r₀
  | k + 1, ϕ, w, r₀, hr₀, hmin => by
    revert hr₀ hmin
    refine Fin.cases ?_ ?_ r₀
    · intro hr₀ _
      have h0 : w 0 = true := hr₀
      have hsub : k + 1 - (0 : Fin (k + 1)).val - 1 = k := by simp
      refine ⟨ϕ, fun r ↦ w ⟨r.val + 1, by omega⟩, ?_, ?_⟩
      · have hcast : persistentSerialPatternMatrix e failMat succMat
            (k + 1 - (0 : Fin (k + 1)).val - 1) (persistentSerialStepAoi e ϕ true)
            (fun r ↦ w ⟨r.val + 1, by omega⟩) =
            persistentSerialPatternMatrix e failMat succMat k
              (persistentSerialStepAoi e ϕ true) (fun r ↦ w r.succ) :=
          persistentSerialPatternMatrix_cast e failMat succMat hsub _ _ _ fun _ _ _ ↦ rfl
        rw [hcast, persistentSerialPatternMatrix_succ]
        simp [h0, persistentSerialFailRun_zero]
      · let eFin : Fin (k + 1 - (0 : Fin (k + 1)).val - 1) ≃
            {r : Fin (k + 1) // r ≠ 0} :=
          { toFun := fun r ↦ ⟨⟨r.val + 1, by omega⟩, Fin.succ_ne_zero ⟨r.val, by omega⟩⟩
            invFun := fun r ↦ ⟨r.1.val - 1, by have := Fin.pos_of_ne_zero r.2; omega⟩
            left_inv := fun r ↦ Fin.ext (by simp)
            right_inv := fun r ↦ Subtype.ext (Fin.ext (by
              have := Fin.pos_of_ne_zero r.2; simp; omega)) }
        have hcard_eq :
            (Finset.univ.filter (fun r : Fin (k + 1 - (0 : Fin (k + 1)).val - 1) ↦
              w ⟨r.val + 1, by omega⟩ = true)).card =
            (Finset.univ.filter (fun r : {r : Fin (k + 1) // r ≠ 0} ↦ w r.1 = true)).card := by
          refine Finset.card_bijective eFin eFin.bijective fun r ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, eFin, Equiv.coe_fn_mk]
        have hpart : (Finset.univ.filter (fun r : Fin (k + 1) ↦ w r = true)).card =
            (Finset.univ.filter (fun r : {r : Fin (k + 1) // r ≠ 0} ↦ w r.1 = true)).card + 1 := by
          have hdisj : Disjoint ({0} : Finset (Fin (k + 1)))
              ((Finset.univ.filter (fun r : {r : Fin (k + 1) // r ≠ 0} ↦ w r.1 = true)).map
                ⟨Subtype.val, Subtype.coe_injective⟩) := by
            rw [Finset.disjoint_singleton_left, Finset.mem_map]
            rintro ⟨⟨r, hr⟩, _, h0'⟩
            exact hr h0'
          have hunion : Finset.univ.filter (fun r : Fin (k + 1) ↦ w r = true) =
              {0} ∪ (Finset.univ.filter (fun r : {r : Fin (k + 1) // r ≠ 0} ↦ w r.1 = true)).map
                ⟨Subtype.val, Subtype.coe_injective⟩ := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_singleton, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
            rcases eq_or_ne r 0 with rfl | hne
            · simp [h0]
            · simp [hne]
          rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
            Finset.card_map, add_comm]
        dsimp only
        rw [hcard_eq, ← hpart]
    · intro r₀' hr₀ hmin
      have h0_false : w 0 = false := hmin 0 (Fin.succ_pos r₀')
      have hr₀_succ : w r₀'.succ = true := hr₀
      have hmin_succ : ∀ r : Fin k, r < r₀' → w r.succ = false :=
        fun r hr ↦ hmin r.succ (Fin.succ_lt_succ_iff.mpr hr)
      obtain ⟨ϕ_mid, w_rest, hmat, hcard⟩ :=
        persistentSerialPatternMatrix_split_at_first_true e failMat succMat k
          (persistentSerialStepAoi e ϕ false) (fun r ↦ w r.succ) r₀' hr₀_succ hmin_succ
      have hsub : k + 1 - r₀'.succ.val - 1 = k - r₀'.val - 1 := by
        simp [Fin.val_succ]
      refine ⟨ϕ_mid, fun r ↦ w_rest ⟨r.val, by omega⟩, ?_, ?_⟩
      · have hcast : persistentSerialPatternMatrix e failMat succMat (k + 1 - r₀'.succ.val - 1)
            (persistentSerialStepAoi e ϕ_mid true) (fun r ↦ w_rest ⟨r.val, by omega⟩) =
            persistentSerialPatternMatrix e failMat succMat (k - r₀'.val - 1)
              (persistentSerialStepAoi e ϕ_mid true) w_rest :=
          persistentSerialPatternMatrix_cast e failMat succMat hsub _ _ _ fun _ _ _ ↦ rfl
        rw [hcast, persistentSerialPatternMatrix_succ]
        simp only [h0_false, Bool.false_eq_true, ↓reduceIte, hmat]
        rw [Fin.val_succ, persistentSerialFailRun_succ]
        simp only [Matrix.mul_assoc]
      · have hcard_rest :
            (Finset.univ.filter (fun r : Fin (k + 1 - r₀'.succ.val - 1) ↦
              w_rest ⟨r.val, by omega⟩ = true)).card =
            (Finset.univ.filter (fun r : Fin (k - r₀'.val - 1) ↦ w_rest r = true)).card := by
          refine Finset.card_bij (fun r _ ↦ ⟨r.val, by omega⟩)
            (fun r hr ↦ by simpa using hr)
            (fun r₁ _ r₂ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun r hr ↦ ⟨⟨r.val, by omega⟩, by simpa using hr, rfl⟩)
        have hcard_w :
            (Finset.univ.filter (fun r : Fin (k + 1) ↦ w r = true)).card =
            (Finset.univ.filter (fun r : Fin k ↦ w r.succ = true)).card := by
          symm
          refine Finset.card_bij (fun r _ ↦ r.succ)
            (fun r hr ↦ by simpa using hr)
            (fun r₁ _ r₂ _ h ↦ Fin.succ_injective k h)
            (fun r hr ↦ ?_)
          have hne0 : r ≠ 0 := by rintro rfl; simp [h0_false] at hr
          exact ⟨r.pred hne0, by simpa using hr, Fin.succ_pred r hne0⟩
        dsimp only
        rw [hcard_rest, hcard_w]
        exact hcard

/-- Exponential row-sum bound for `persistentSerialPatternMatrix`: if contiguous failure runs of
length `m` have row sums `≤ C_run * ρ_run ^ m` (with `1 ≤ C_run`, `0 < ρ_run < 1`) and success
matrices have row sums `≤ 1`, then any pattern `w : Fin k → Bool` with `s` successes has row sums
`≤ (C_run / ρ_run) ^ (s + 1) * ρ_run ^ k`. -/
theorem persistentSerialPatternMatrix_rowSum_le_of_count_le
    (e : N ≃ Fin (Fintype.card N))
    {failMat succMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ}
    (hfail : ∀ ϕ h h', 0 ≤ failMat ϕ h h')
    (hsucc : ∀ ϕ h h', 0 ≤ succMat ϕ h h')
    (hsucc_row : ∀ ϕ h, ∑ h' : M_tilde, succMat ϕ h h' ≤ 1)
    {C_run ρ_run : ℝ} (hC_ge : 1 ≤ C_run) (hρ_pos : 0 < ρ_run) (hρ_lt : ρ_run < 1)
    (hrun : ∀ (m : ℕ) (ϕ : N → ℕ) (h : M_tilde),
      ∑ h' : M_tilde, persistentSerialFailRun e failMat m ϕ h h' ≤ C_run * ρ_run ^ m) :
    ∀ (k : ℕ) (ϕ : N → ℕ) (w : Fin k → Bool) (h : M_tilde),
      ∑ h' : M_tilde, persistentSerialPatternMatrix e failMat succMat k ϕ w h h' ≤
        (C_run / ρ_run) ^ ((Finset.univ.filter (fun r : Fin k ↦ w r = true)).card + 1) *
          ρ_run ^ k
  | k => by
    intro ϕ w h
    set S : Finset (Fin k) := Finset.univ.filter (fun r : Fin k ↦ w r = true)
    by_cases hS : S.Nonempty
    · let r₀ : Fin k := S.min' hS
      have hr₀_mem : r₀ ∈ S := Finset.min'_mem S hS
      have hr₀_true : w r₀ = true := (Finset.mem_filter.mp hr₀_mem).2
      have hmin : ∀ r : Fin k, r < r₀ → w r = false := by
        intro r hr
        by_contra hnot
        have htrue : w r = true := by cases hval : w r <;> simp_all
        have hr_mem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, htrue⟩
        exact absurd (Finset.min'_le S r hr_mem) (not_le_of_gt hr)
      obtain ⟨ϕ_mid, w_rest, hmat, hcard⟩ :=
        persistentSerialPatternMatrix_split_at_first_true e failMat succMat k ϕ w r₀ hr₀_true hmin
      have hlt_k : k - r₀.val - 1 < k := by omega
      have hih := persistentSerialPatternMatrix_rowSum_le_of_count_le
        e hfail hsucc hsucc_row hC_ge hρ_pos hρ_lt hrun (k - r₀.val - 1)
        (persistentSerialStepAoi e ϕ_mid true) w_rest
      have hratio_ge : 1 ≤ C_run / ρ_run :=
        one_le_div hρ_pos |>.mpr (hρ_lt.le.trans hC_ge)
      have hrhs_nn : 0 ≤ (C_run / ρ_run) ^
          ((Finset.univ.filter (fun r : Fin (k - r₀.val - 1) ↦ w_rest r = true)).card + 1) *
          ρ_run ^ (k - r₀.val - 1) := by positivity
      have hprod1 : ∀ i : M_tilde,
          ∑ j : M_tilde, (persistentSerialFailRun e failMat r₀.val ϕ * succMat ϕ_mid) i j ≤
            (C_run * ρ_run ^ r₀.val) * 1 :=
        fun i ↦ mul_rowSum_le_of_nonneg
          (persistentSerialFailRun_nonneg e hfail r₀.val ϕ) (hsucc ϕ_mid) zero_le_one
          (hrun r₀.val ϕ) (hsucc_row ϕ_mid) i
      have hprod2 : ∑ h' : M_tilde, persistentSerialPatternMatrix e failMat succMat k ϕ w h h' ≤
          ((C_run * ρ_run ^ r₀.val) * 1) *
            ((C_run / ρ_run) ^
              ((Finset.univ.filter (fun r : Fin (k - r₀.val - 1) ↦ w_rest r = true)).card + 1) *
              ρ_run ^ (k - r₀.val - 1)) := by
        rw [hmat]
        refine mul_rowSum_le_of_nonneg (fun a b ↦ ?_)
          (persistentSerialPatternMatrix_nonneg e hfail hsucc (k - r₀.val - 1)
            (persistentSerialStepAoi e ϕ_mid true) w_rest)
          hrhs_nn hprod1 hih h
        rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun x _ ↦
          mul_nonneg (persistentSerialFailRun_nonneg e hfail r₀.val ϕ a x) (hsucc ϕ_mid x b)
      have hexp : ((C_run * ρ_run ^ r₀.val) * 1) *
          ((C_run / ρ_run) ^
            ((Finset.univ.filter (fun r : Fin (k - r₀.val - 1) ↦ w_rest r = true)).card + 1) *
            ρ_run ^ (k - r₀.val - 1)) =
          (C_run / ρ_run) ^ (S.card + 1) * ρ_run ^ k := by
        set s' : ℕ := (Finset.univ.filter (fun r : Fin (k - r₀.val - 1) ↦ w_rest r = true)).card
        have hs_eq : S.card = s' + 1 := hcard.symm
        have hk_eq : k = r₀.val + 1 + (k - r₀.val - 1) := by omega
        rw [hs_eq, pow_succ (C_run / ρ_run) (s' + 1), pow_succ (C_run / ρ_run) s']
        conv_rhs => rw [hk_eq, pow_add, pow_add, pow_one]
        have hρ_ne : ρ_run ≠ 0 := hρ_pos.ne'
        field_simp [hρ_ne]
      exact hprod2.trans_eq hexp
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hall_false : ∀ r : Fin k, w r = false := by
        intro r
        by_contra hnot
        have htrue : w r = true := by cases hval : w r <;> simp_all
        have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, htrue⟩
        rw [hS] at hmem
        exact Finset.notMem_empty r hmem
      rw [persistentSerialPatternMatrix_eq_failRun_of_all_false e failMat succMat k ϕ w hall_false,
        hS, Finset.card_empty, zero_add, pow_one]
      have h1 : C_run * ρ_run ^ k ≤ (C_run / ρ_run) * ρ_run ^ k := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ_pos.le k)
        exact le_div_self (zero_le_one.trans hC_ge) hρ_pos hρ_lt.le
      exact (hrun k ϕ h).trans h1
termination_by k => k

omit [Nonempty N] [DecidableEq N] in
private theorem card_filter_lt_le_pow (k : ℕ) :
    ((Finset.univ : Finset (Fin k → Bool)).filter
      (fun w ↦ (Finset.univ.filter (fun r ↦ w r = true)).card < Fintype.card N)).card ≤
      (k + 1) ^ Fintype.card N := by
  let good : Finset (Fin k → Bool) := (Finset.univ : Finset (Fin k → Bool)).filter
    (fun w ↦ (Finset.univ.filter (fun r ↦ w r = true)).card < Fintype.card N)
  let enc : (Fin k → Bool) → (Fin (Fintype.card N) → Fin (k + 1)) := fun w j ↦
    let S := Finset.univ.filter (fun r : Fin k ↦ w r = true)
    if hj : j.val < S.card then
      (((S.orderIsoOfFin rfl) ⟨j.val, hj⟩ : S) : Fin k).castSucc
    else
      Fin.last k
  have hinj : Set.InjOn enc (good : Set (Fin k → Bool)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    ext r
    have hiff (w : Fin k → Bool) (hw : w ∈ good) :
        w r = true ↔ ∃ j : Fin (Fintype.card N), enc w j = r.castSucc := by
      let S := Finset.univ.filter (fun r' : Fin k ↦ w r' = true)
      constructor
      · intro hr
        have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
        let idx := (S.orderIsoOfFin rfl).symm ⟨r, hrS⟩
        have hidx : (((S.orderIsoOfFin rfl) idx : S) : Fin k) = r :=
          congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨r, hrS⟩)
        have hlt_N : idx.val < Fintype.card N := by
          have : S.card < Fintype.card N := (Finset.mem_filter.mp hw).2
          omega
        refine ⟨⟨idx.val, hlt_N⟩, ?_⟩
        simp only [enc]
        split_ifs with hlt
        · have hidx' : (⟨idx.val, hlt⟩ : Fin S.card) = idx := Fin.ext rfl
          rw [hidx', hidx]
        · exact absurd idx.isLt hlt
      · rintro ⟨j, hj⟩
        simp only [enc] at hj
        split_ifs at hj with hlt
        · have hcast : (((S.orderIsoOfFin rfl) ⟨j.val, hlt⟩ : S) : Fin k) = r :=
            Fin.castSucc_injective k hj
          have hmem : (((S.orderIsoOfFin rfl) ⟨j.val, hlt⟩ : S) : Fin k) ∈ S :=
            ((S.orderIsoOfFin rfl) ⟨j.val, hlt⟩).2
          rw [hcast] at hmem
          exact (Finset.mem_filter.mp hmem).2
        · exact absurd hj (Fin.castSucc_ne_last r).symm
    have hbool (b₁ b₂ : Bool) : (b₁ = true ↔ b₂ = true) → b₁ = b₂ := by
      cases b₁ <;> cases b₂ <;> simp
    refine hbool (w₁ r) (w₂ r) ?_
    rw [hiff w₁ hw₁, hiff w₂ hw₂, heq]
  have hle : good.card ≤ (Finset.univ : Finset (Fin (Fintype.card N) → Fin (k + 1))).card :=
    Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa [good] using hle

/-- Exponential AoI tail bound for any persistent serial Markov kernel whose failure runs decay
geometrically at rate `ρ_run < 1`. -/
theorem persistentSerial_kernel_pow_tail_le_exp
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    (e : N ≃ Fin (Fintype.card N))
    {failMat succMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ}
    (hfail : ∀ ϕ h h', 0 ≤ failMat ϕ h h')
    (hsucc : ∀ ϕ h h', 0 ≤ succMat ϕ h h')
    (hsucc_row : ∀ ϕ h, ∑ h' : M_tilde, succMat ϕ h h' ≤ 1)
    {C_run ρ_run : ℝ} (hC_ge : 1 ≤ C_run) (hρ_pos : 0 < ρ_run) (hρ_lt : ρ_run < 1)
    (hrun : ∀ (m : ℕ) (ϕ : N → ℕ) (h : M_tilde),
      ∑ h' : M_tilde, persistentSerialFailRun e failMat m ϕ h h' ≤ C_run * ρ_run ^ m)
    (κ : Kernel ((N → ℕ) × M_tilde) ((N → ℕ) × M_tilde)) [IsMarkovKernel κ]
    (hκ : ∀ (ϕ : N → ℕ) (h : M_tilde) (f : (N → ℕ) × M_tilde → ℝ≥0∞),
      ∫⁻ y, f y ∂(κ (ϕ, h)) =
        ∑ h' : M_tilde,
          (ENNReal.ofReal (failMat ϕ h h') * f (persistentSerialStepAoi e ϕ false, h') +
            ENNReal.ofReal (succMat ϕ h h') * f (persistentSerialStepAoi e ϕ true, h')))
    (k : ℕ) {ϕ : N → ℕ} (hϕ : ∀ m, 1 ≤ ϕ m) (h : M_tilde) (n : N) :
    (((κ ^ k) (ϕ, h)) {x | k + 1 ≤ x.1 n}).toReal ≤
      (C_run / ρ_run) ^ Fintype.card N * ((k + 1 : ℝ) ^ Fintype.card N * ρ_run ^ k) := by
  let good : Finset (Fin k → Bool) := (Finset.univ : Finset (Fin k → Bool)).filter
    (fun w ↦ (Finset.univ.filter (fun r ↦ w r = true)).card < Fintype.card N)
  let S_real : ℝ := ∑ w ∈ good,
    ∑ h' : M_tilde, persistentSerialPatternMatrix e failMat succMat k ϕ w h h'
  have hS_nn : 0 ≤ S_real := Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun h' _ ↦
    persistentSerialPatternMatrix_nonneg e hfail hsucc k ϕ w h h'
  have h1 : (((κ ^ k) (ϕ, h)) {x | k + 1 ≤ x.1 n}).toReal ≤ S_real := by
    have hle := persistentSerial_kernel_pow_tail_le e hfail hsucc κ hκ k hϕ h n
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hS_nn] at hto
  have hratio_ge : 1 ≤ C_run / ρ_run :=
    one_le_div hρ_pos |>.mpr (hρ_lt.le.trans hC_ge)
  have hterm (w : Fin k → Bool) (hw : w ∈ good) :
      ∑ h' : M_tilde, persistentSerialPatternMatrix e failMat succMat k ϕ w h h' ≤
        (C_run / ρ_run) ^ Fintype.card N * ρ_run ^ k := by
    have hlt_N : (Finset.univ.filter (fun r : Fin k ↦ w r = true)).card < Fintype.card N :=
      (Finset.mem_filter.mp hw).2
    have hpow_le : (C_run / ρ_run) ^
        ((Finset.univ.filter (fun r : Fin k ↦ w r = true)).card + 1) ≤
        (C_run / ρ_run) ^ Fintype.card N :=
      pow_le_pow_right₀ hratio_ge (by omega)
    exact (persistentSerialPatternMatrix_rowSum_le_of_count_le
      e hfail hsucc hsucc_row hC_ge hρ_pos hρ_lt hrun k ϕ w h).trans
      (mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hρ_pos.le k))
  have h2 : S_real ≤ (good.card : ℝ) * ((C_run / ρ_run) ^ Fintype.card N * ρ_run ^ k) := by
    calc S_real
        ≤ ∑ _w ∈ good, ((C_run / ρ_run) ^ Fintype.card N * ρ_run ^ k) :=
          Finset.sum_le_sum fun w hw ↦ hterm w hw
      _ = (good.card : ℝ) * ((C_run / ρ_run) ^ Fintype.card N * ρ_run ^ k) := by
          simp [mul_comm]
  have hcard : (good.card : ℝ) ≤ (k + 1 : ℝ) ^ Fintype.card N := by
    have hc := card_filter_lt_le_pow (N := N) k
    have hc_real : (good.card : ℝ) ≤ (((k + 1) ^ Fintype.card N : ℕ) : ℝ) :=
      Nat.cast_le.mpr hc
    simpa using hc_real
  have h3 : (good.card : ℝ) * ((C_run / ρ_run) ^ Fintype.card N * ρ_run ^ k) ≤
      (C_run / ρ_run) ^ Fintype.card N * ((k + 1 : ℝ) ^ Fintype.card N * ρ_run ^ k) := by
    calc (good.card : ℝ) * ((C_run / ρ_run) ^ Fintype.card N * ρ_run ^ k)
        ≤ (k + 1 : ℝ) ^ Fintype.card N * ((C_run / ρ_run) ^ Fintype.card N * ρ_run ^ k) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (C_run / ρ_run) ^ Fintype.card N * ((k + 1 : ℝ) ^ Fintype.card N * ρ_run ^ k) := by
          ring
  exact h1.trans (h2.trans h3)

private theorem persistentSerialAoiPath_allFalse_maxAoi
    (e : N ≃ Fin (Fintype.card N)) (ϕ : N → ℕ) :
    ∀ m : ℕ, maxAoiSensor e (persistentSerialAoiPath e ϕ (fun _ ↦ false) m) = maxAoiSensor e ϕ
  | 0 => rfl
  | m + 1 => by
    rw [persistentSerialAoiPath_succ, persistentSerialStepAoi_false,
      maxAoiSensor_aoiNextVec_allFalse, persistentSerialAoiPath_allFalse_maxAoi e ϕ m]

private theorem persistentSerialAoiPath_allFalse_apply
    (e : N ≃ Fin (Fintype.card N)) (ϕ : N → ℕ) (n : N) :
    ∀ m : ℕ, persistentSerialAoiPath e ϕ (fun _ ↦ false) m n = ϕ n + m
  | 0 => rfl
  | m + 1 => by
    rw [persistentSerialAoiPath_succ, persistentSerialStepAoi_false, aoiNextVec_apply,
      aoiNext_false, persistentSerialAoiPath_allFalse_apply e ϕ n m]
    omega

private def persistentSerialSeg (seq : ℕ → Matrix M_tilde M_tilde ℝ)
    (start : ℕ) : ℕ → Matrix M_tilde M_tilde ℝ
  | 0 => 1
  | len + 1 => seq start * persistentSerialSeg seq (start + 1) len

private theorem persistentSerialSeg_zero (seq : ℕ → Matrix M_tilde M_tilde ℝ) (start : ℕ) :
    persistentSerialSeg seq start 0 = 1 := rfl

private theorem persistentSerialSeg_succ (seq : ℕ → Matrix M_tilde M_tilde ℝ) (start len : ℕ) :
    persistentSerialSeg seq start (len + 1) =
      seq start * persistentSerialSeg seq (start + 1) len := rfl

private theorem persistentSerialSeg_one (seq : ℕ → Matrix M_tilde M_tilde ℝ) (start : ℕ) :
    persistentSerialSeg seq start 1 = seq start := by
  rw [persistentSerialSeg_succ, persistentSerialSeg_zero, Matrix.mul_one]

private theorem persistentSerialSeg_nonneg (seq : ℕ → Matrix M_tilde M_tilde ℝ)
    (hseq_nn : ∀ t i j, 0 ≤ seq t i j)
    (start len : ℕ) (i j : M_tilde) :
    0 ≤ persistentSerialSeg seq start len i j := by
  induction len generalizing start i j with
  | zero =>
    rw [persistentSerialSeg_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ len ih =>
    rw [persistentSerialSeg_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hseq_nn start i k) (ih (start + 1) k j)

private theorem persistentSerialSeg_rowSum_le (seq : ℕ → Matrix M_tilde M_tilde ℝ)
    (hseq_nn : ∀ t i j, 0 ≤ seq t i j)
    (hseq_row : ∀ t i, ∑ j : M_tilde, seq t i j ≤ 1)
    (start len : ℕ) (i : M_tilde) :
    ∑ j : M_tilde, persistentSerialSeg seq start len i j ≤ 1 := by
  induction len generalizing start i with
  | zero =>
    simp_rw [persistentSerialSeg_zero, Matrix.one_apply]
    simp
  | succ len ih =>
    rw [persistentSerialSeg_succ]
    simpa using mul_rowSum_le_of_nonneg (hseq_nn start)
      (persistentSerialSeg_nonneg seq hseq_nn (start + 1) len) zero_le_one
      (hseq_row start) (ih (start + 1)) i

private theorem persistentSerialSeg_add (seq : ℕ → Matrix M_tilde M_tilde ℝ)
    (start len₁ len₂ : ℕ) :
    persistentSerialSeg seq start (len₁ + len₂) =
      persistentSerialSeg seq start len₁ * persistentSerialSeg seq (start + len₁) len₂ := by
  induction len₁ generalizing start with
  | zero =>
    rw [Nat.zero_add, persistentSerialSeg_zero, Matrix.one_mul, Nat.add_zero]
  | succ len₁ ih =>
    have h1 : len₁ + 1 + len₂ = (len₁ + len₂) + 1 := by omega
    have h2 : start + 1 + len₁ = start + (len₁ + 1) := by omega
    rw [h1, persistentSerialSeg_succ, persistentSerialSeg_succ, ih (start + 1),
      Matrix.mul_assoc, h2]

private theorem persistentSerialFailRun_eq_seg
    (e : N ≃ Fin (Fintype.card N))
    {L : ℕ} (hL : 0 < L)
    (stepMat : Fin L → Matrix M_tilde M_tilde ℝ)
    {failMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ}
    (hfail_eq : ∀ ϕ, failMat ϕ = stepMat ⟨ϕ (maxAoiSensor e ϕ) % L, Nat.mod_lt _ hL⟩)
    (a₀ : N) (n₀ : ℕ) :
    ∀ (len s : ℕ) (ψ : N → ℕ),
      maxAoiSensor e ψ = a₀ → ψ a₀ = n₀ + s →
      persistentSerialFailRun e failMat len ψ =
        persistentSerialSeg (fun t ↦ stepMat ⟨(n₀ + t) % L, Nat.mod_lt _ hL⟩) s len
  | 0, _, _, _, _ => rfl
  | len + 1, s, ψ, hmax, hval => by
    rw [persistentSerialFailRun_succ, persistentSerialSeg_succ]
    have hmax' : maxAoiSensor e (persistentSerialStepAoi e ψ false) = a₀ := by
      rw [persistentSerialStepAoi_false, maxAoiSensor_aoiNextVec_allFalse, hmax]
    have hval' : persistentSerialStepAoi e ψ false a₀ = n₀ + (s + 1) := by
      rw [persistentSerialStepAoi_false, aoiNextVec_apply, aoiNext_false, hval]
      omega
    rw [persistentSerialFailRun_eq_seg e hL stepMat hfail_eq a₀ n₀ len (s + 1) _ hmax' hval',
      hfail_eq ψ, hmax, hval]

/-- Periodic block failure-run bound: if `failMat ϕ` depends on `ϕ` only through
`(ϕ (maxAoiSensor e ϕ)) % L`, each `stepMat r` (`r < L`) is entrywise nonnegative with row sums
`≤ 1`, and the `L`-step block product `B = stepMat 0 * ... * stepMat (L - 1)` satisfies
`B.perronRoot < θ_L` (`0 < θ_L < 1`), then contiguous failure runs of length `m` have row sums
`≤ C_run * ρ_run ^ m` for some `1 ≤ C_run` and `0 < ρ_run < θ_L ^ (1 / L) < 1`. -/
theorem cyclic_failRun_rowSum_le
    (e : N ≃ Fin (Fintype.card N))
    {L : ℕ} (hL : 0 < L)
    (stepMat : Fin L → Matrix M_tilde M_tilde ℝ)
    (hstep_nn : ∀ r h h', 0 ≤ stepMat r h h')
    (hstep_row : ∀ r h, ∑ h' : M_tilde, stepMat r h h' ≤ 1)
    {failMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ}
    (hfail_eq : ∀ ϕ, failMat ϕ = stepMat ⟨ϕ (maxAoiSensor e ϕ) % L, Nat.mod_lt _ hL⟩)
    (blockProd : (r : ℕ) → Matrix M_tilde M_tilde ℝ)
    (hblock0 : blockProd 0 = 1)
    (hblock_succ : ∀ r : ℕ, blockProd (r + 1) =
      blockProd r * stepMat ⟨r % L, Nat.mod_lt r hL⟩)
    {θ_L : ℝ} (hθ_lt : (blockProd L).perronRoot < θ_L) (hθ_le : θ_L ≤ 1) :
    ∃ C_run ρ_run : ℝ, 1 ≤ C_run ∧ 0 < ρ_run ∧ ρ_run < θ_L ^ (1 / (L : ℝ)) ∧
      ∀ (m : ℕ) (ϕ : N → ℕ) (h : M_tilde),
        ∑ h' : M_tilde, persistentSerialFailRun e failMat m ϕ h h' ≤ C_run * ρ_run ^ m := by
  obtain ⟨C₀, hC₀_pos, ρ₀, ⟨hρ₀_pos, hρ₀_lt⟩, hpow⟩ :=
    Matrix.exists_norm_pow_le_of_perronRoot_lt hθ_lt
  have hρ₀_lt_one : ρ₀ < 1 := hρ₀_lt.trans_le hθ_le
  set ρ_run : ℝ := ρ₀ ^ (1 / (L : ℝ))
  have hρ_run_pos : 0 < ρ_run := Real.rpow_pos_of_pos hρ₀_pos _
  have hρ_run_lt : ρ_run < θ_L ^ (1 / (L : ℝ)) :=
    Real.rpow_lt_rpow hρ₀_pos.le hρ₀_lt (by positivity)
  have hρ_run_lt_one : ρ_run < 1 := by
    calc ρ_run < θ_L ^ (1 / (L : ℝ)) := hρ_run_lt
      _ ≤ 1 ^ (1 / (L : ℝ)) := Real.rpow_le_rpow (hρ₀_pos.le.trans hρ₀_lt.le) hθ_le (by positivity)
      _ = 1 := Real.one_rpow _
  have hρ_run_pow_L : ρ_run ^ L = ρ₀ := by
    dsimp [ρ_run]
    rw [one_div, Real.rpow_inv_natCast_pow hρ₀_pos.le hL.ne']
  set M_card : ℝ := (Fintype.card M_tilde : ℝ)
  set C_blk : ℝ := max 1 (M_card * C₀)
  have hC_blk_ge : 1 ≤ C_blk := le_max_left _ _
  set C_run : ℝ := C_blk / ρ₀ ^ 2
  have hρ₀_sq_pos : 0 < ρ₀ ^ 2 := sq_pos_of_pos hρ₀_pos
  have hρ₀_sq_le_one : ρ₀ ^ 2 ≤ 1 := by nlinarith
  have hC_run_ge : 1 ≤ C_run :=
    (one_le_div hρ₀_sq_pos).mpr (hρ₀_sq_le_one.trans hC_blk_ge)
  refine ⟨C_run, ρ_run, hC_run_ge, hρ_run_pos, hρ_run_lt, fun m ϕ h ↦ ?_⟩
  let a₀ : N := maxAoiSensor e ϕ
  let n₀ : ℕ := ϕ a₀
  let seq : ℕ → Matrix M_tilde M_tilde ℝ :=
    fun t ↦ stepMat ⟨(n₀ + t) % L, Nat.mod_lt _ hL⟩
  have hseq_nn (t : ℕ) (i j : M_tilde) : 0 ≤ seq t i j := hstep_nn _ i j
  have hseq_row (t : ℕ) (i : M_tilde) : ∑ j : M_tilde, seq t i j ≤ 1 := hstep_row _ i
  let seg : ℕ → ℕ → Matrix M_tilde M_tilde ℝ := persistentSerialSeg seq
  have hseg_zero (start : ℕ) : seg start 0 = 1 := persistentSerialSeg_zero seq start
  have hseg_nn (start len : ℕ) (i j : M_tilde) : 0 ≤ seg start len i j :=
    persistentSerialSeg_nonneg seq hseq_nn start len i j
  have hseg_row (start len : ℕ) (i : M_tilde) : ∑ j : M_tilde, seg start len i j ≤ 1 :=
    persistentSerialSeg_rowSum_le seq hseq_nn hseq_row start len i
  have hseg_add (start len₁ len₂ : ℕ) :
      seg start (len₁ + len₂) = seg start len₁ * seg (start + len₁) len₂ :=
    persistentSerialSeg_add seq start len₁ len₂
  have hrun_seg : persistentSerialFailRun e failMat m ϕ = seg 0 m :=
    persistentSerialFailRun_eq_seg e hL stepMat hfail_eq a₀ n₀ m 0 ϕ rfl (Nat.add_zero n₀).symm
  rw [hrun_seg]
  let pref : ℕ := (L - n₀ % L) % L
  have hpref_lt : pref < L := Nat.mod_lt _ hL
  have hpref_mod : (n₀ + pref) % L = 0 := by
    have hlt := Nat.mod_lt n₀ hL
    rcases eq_or_ne (n₀ % L) 0 with h0 | hne
    · have hp0 : pref = 0 := by simp [pref, h0]
      rw [hp0, add_zero, h0]
    · have hsub_lt : L - n₀ % L < L := by omega
      have hp_eq : pref = L - n₀ % L := Nat.mod_eq_of_lt hsub_lt
      rw [hp_eq]
      have hdecomp : n₀ + (L - n₀ % L) = (n₀ / L + 1) * L := by
        have hdiv := Nat.div_add_mod n₀ L
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n₀ / L) L]
        omega
      rw [hdecomp, Nat.mul_mod_left]
  by_cases hm_le : m ≤ pref
  · have hlt_2L : m ≤ 2 * L := by omega
    have hpow_le : ρ_run ^ (2 * L) ≤ ρ_run ^ m :=
      pow_le_pow_of_le_one hρ_run_pos.le hρ_run_lt_one.le hlt_2L
    have hpow_2L : ρ_run ^ (2 * L) = ρ₀ ^ 2 := by
      rw [mul_comm 2 L, pow_mul, hρ_run_pow_L]
    have h1_le : (1 : ℝ) ≤ C_run * ρ_run ^ m := by
      calc (1 : ℝ) ≤ C_blk := hC_blk_ge
        _ = (C_blk / ρ₀ ^ 2) * ρ₀ ^ 2 := (div_mul_cancel₀ C_blk hρ₀_sq_pos.ne').symm
        _ = C_run * ρ_run ^ (2 * L) := by rw [hpow_2L]
        _ ≤ C_run * ρ_run ^ m := mul_le_mul_of_nonneg_left hpow_le (zero_le_one.trans hC_run_ge)
    exact (hseg_row 0 m h).trans h1_le
  · push Not at hm_le
    have hm_split : m = pref + (m - pref) := by omega
    let q : ℕ := (m - pref) / L
    let rem : ℕ := (m - pref) % L
    have hrem_lt : rem < L := Nat.mod_lt _ hL
    have hdiv_mod : m - pref = q * L + rem := by
      have h := Nat.div_add_mod (m - pref) L
      rw [Nat.mul_comm] at h
      exact h.symm
    have hseg_block : ∀ (start : ℕ), (n₀ + start) % L = 0 →
        ∀ r : ℕ, seg start r = blockProd r := by
      intro start hstart r
      induction r with
      | zero => exact hblock0.symm
      | succ r ih =>
        have h1 : seg start (r + 1) = seg start r * seg (start + r) 1 := hseg_add start r 1
        have h2 : seg (start + r) 1 = seq (start + r) := persistentSerialSeg_one seq (start + r)
        have hmod_eq : (n₀ + (start + r)) % L = r % L := by
          rw [← add_assoc, Nat.add_mod, hstart, zero_add, Nat.mod_mod]
        have hseq_eq : seq (start + r) = stepMat ⟨r % L, Nat.mod_lt r hL⟩ := by
          dsimp [seq]
          congr 1
          exact Fin.ext hmod_eq
        rw [h1, ih, h2, hseq_eq, hblock_succ]
    have hseg_mul_L : ∀ (start : ℕ), (n₀ + start) % L = 0 →
        ∀ k_blk : ℕ, seg start (k_blk * L) = (blockProd L) ^ k_blk := by
      intro start hstart k_blk
      induction k_blk with
      | zero => rw [Nat.zero_mul, hseg_zero, pow_zero]
      | succ k_blk ih =>
        have h1 : (k_blk + 1) * L = k_blk * L + L := by ring
        rw [h1, hseg_add, ih, pow_succ]
        congr 1
        refine hseg_block (start + k_blk * L) ?_ L
        rw [← add_assoc, Nat.add_mod, hstart, zero_add, Nat.mul_mod_left, Nat.zero_mod]
    have hseg_full : seg 0 m =
        seg 0 pref * ((blockProd L) ^ q * seg (pref + q * L) rem) := by
      conv_lhs => rw [hm_split, hseg_add 0 pref (m - pref), zero_add]
      congr 1
      rw [hdiv_mod, hseg_add pref (q * L) rem, hseg_mul_L pref hpref_mod q]
    have hblk_nn : ∀ i j : M_tilde, 0 ≤ blockProd L i j := by
      intro i j
      rw [← hseg_block pref hpref_mod L]
      exact hseg_nn pref L i j
    have hpow_row (i : M_tilde) : ∑ j : M_tilde, ((blockProd L) ^ q) i j ≤ C_blk * ρ₀ ^ q := by
      calc ∑ j : M_tilde, ((blockProd L) ^ q) i j
          ≤ ∑ _j : M_tilde, (C₀ * ρ₀ ^ q) :=
            Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (hpow q i j)
        _ = M_card * C₀ * ρ₀ ^ q := by simp [M_card, mul_assoc]
        _ ≤ C_blk * ρ₀ ^ q :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ₀_pos.le q)
    have hmid_row (i : M_tilde) :
        ∑ j : M_tilde, ((blockProd L) ^ q * seg (pref + q * L) rem) i j ≤
          (C_blk * ρ₀ ^ q) * 1 :=
      mul_rowSum_le_of_nonneg (Matrix.pow_apply_nonneg hblk_nn q)
        (hseg_nn (pref + q * L) rem) zero_le_one hpow_row (hseg_row (pref + q * L) rem) i
    have htotal_row : ∑ j : M_tilde, seg 0 m h j ≤ 1 * ((C_blk * ρ₀ ^ q) * 1) := by
      rw [hseg_full]
      refine mul_rowSum_le_of_nonneg (hseg_nn 0 pref) (fun a b ↦ ?_)
        (by positivity) (hseg_row 0 pref) hmid_row h
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun x _ ↦
        mul_nonneg (Matrix.pow_apply_nonneg hblk_nn q a x) (hseg_nn (pref + q * L) rem x b)
    have hpow_bound : ρ₀ ^ q ≤ (ρ₀ ^ 2)⁻¹ * ρ_run ^ m := by
      have hm_le_q2 : m ≤ (q + 2) * L := by
        have h1 : m = pref + q * L + rem := by omega
        have h2 : pref + rem ≤ 2 * L := by omega
        have h3 : (q + 2) * L = q * L + 2 * L := by ring
        omega
      have hpow_le : ρ_run ^ ((q + 2) * L) ≤ ρ_run ^ m :=
        pow_le_pow_of_le_one hρ_run_pos.le hρ_run_lt_one.le hm_le_q2
      have hpow_eq : ρ_run ^ ((q + 2) * L) = ρ₀ ^ 2 * ρ₀ ^ q := by
        rw [add_mul, pow_add, mul_comm q L, pow_mul, hρ_run_pow_L, mul_comm 2 L, pow_mul,
          hρ_run_pow_L, mul_comm]
      rw [hpow_eq] at hpow_le
      calc ρ₀ ^ q = (ρ₀ ^ 2)⁻¹ * (ρ₀ ^ 2 * ρ₀ ^ q) := by field_simp [hρ₀_sq_pos.ne']
        _ ≤ (ρ₀ ^ 2)⁻¹ * ρ_run ^ m := mul_le_mul_of_nonneg_left hpow_le (by positivity)
    calc ∑ j : M_tilde, seg 0 m h j
        ≤ 1 * ((C_blk * ρ₀ ^ q) * 1) := htotal_row
      _ = C_blk * ρ₀ ^ q := by ring
      _ ≤ C_blk * ((ρ₀ ^ 2)⁻¹ * ρ_run ^ m) :=
          mul_le_mul_of_nonneg_left hpow_bound (zero_le_one.trans hC_blk_ge)
      _ = C_run * ρ_run ^ m := by dsimp [C_run]; ring

end PersistentSerialExponentialDecay

end Papers.arxiv_2203_16826
