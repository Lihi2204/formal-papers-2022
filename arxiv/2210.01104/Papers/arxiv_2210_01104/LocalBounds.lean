module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ghaffari, "Local Computation of
   Maximal Independent Set", arXiv:2210.01104, https://arxiv.org/abs/2210.01104. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01104.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Structural Bounds for the LOCAL Algorithm (Claims 2.1 and 2.2)

Deterministic properties of the `T`-round near-MIS LOCAL algorithm defined in
`Papers.arxiv_2210_01104.Defs` (`main.tex:310-335`):

* Monotonicity of relevant neighbor sets `N_{t''}(v)` (shrinking), `stopped`, and `sleeping`.
* Membership invariant: every marked neighbor of `v` in round `t''` remains in `N_{t''}(v)` at
  every round `s`, implying unconditionally that `localIndepSet G cfg ρ` is an independent set of
  `G` (`isIndepSet_localIndepSet`).
* **Claim 2.1 (`clm:NeighborsIfNOTASLEEP`, `main.tex:313-315`)**:
  `claim_2_1_neighbors_if_not_asleep` — at the end of round `t`,
  `|N_{t''}(v)| ≤ 2^(10(t''-t+1)) + K` for `t'' ≥ t + 1` unless `v` has been declared sleeping for
  round `t''`.
* Step 1, Step 2, and Step 4 relevant-neighbor cardinality bounds (`card_relNbrs_past_le`,
  `card_relNbrs_future_start_le`, `card_relNbrs_self_le`).
* **Claim 2.2 (`clm:messagesRead`, `main.tex:320-322`)**: `claim_2_2_messages_read` — in any round
  `t ∈ [1, T]` and any past round `t' ≤ t - 1`, `v` reads messages of at most
  `2^(25(t - t' + 1)) + K * (t - t')` neighbors sent during round `t'`.
* Strict temporal causality (`localState_eq_of_rand_agree`) and decomposition/monotonicity of
  sleeping events in round-`t` randomness.
-/

public section

namespace Papers.arxiv_2210_01104

open Finset

section Step2Invariants

variable {V : Type*} (cfg : LocalConfig) (ρ : RandTape V cfg)
  (deadAt : ℕ → V → Bool) (pShiftAt : ℕ → V → ℕ)

/-- `refineStep2ForRound` never adds vertices to the relevant neighbor set. -/
theorem refineStep2ForRound_subset (t'' : ℕ) (rs : List ℕ) (curSet : Finset V)
    (curStopped : Bool) :
    (refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (curSet, curStopped)).1 ⊆ curSet := by
  induction rs generalizing curSet curStopped with
  | nil =>
    rw [refineStep2ForRound_nil]
  | cons r rs ih =>
    rw [refineStep2ForRound_cons]
    cases curStopped with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact Finset.filter_subset _ _
      · exact (ih _ false).trans (Finset.filter_subset _ _)

/-- `refineStep2ForRound` is monotone in the `stopped` flag. -/
theorem refineStep2ForRound_stopped_mono (t'' : ℕ) (rs : List ℕ) (curSet : Finset V)
    {curStopped : Bool} (h : curStopped = true) :
    (refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (curSet, curStopped)).2.1 = true := by
  cases rs with
  | nil => simpa [refineStep2ForRound_nil] using h
  | cons r rs => simp [refineStep2ForRound_cons, h]

/-- If `refineStep2ForRound` returns `some r`, then `r ∈ rs`, `curStopped = false`, the final
`stopped` flag is `true`, and the returned set exceeds `2 ^ (5 * (t'' - r)) + K`. -/
theorem refineStep2ForRound_some_spec {t'' : ℕ} {rs : List ℕ} {curSet : Finset V}
    {curStopped : Bool} {r : ℕ}
    (h : (refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (curSet, curStopped)).2.2 = some r) :
    r ∈ rs ∧ curStopped = false ∧
      (refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (curSet, curStopped)).2.1 = true ∧
      2 ^ (5 * (t'' - r)) + cfg.threshK <
        (refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (curSet, curStopped)).1.card := by
  induction rs generalizing curSet curStopped with
  | nil =>
    rw [refineStep2ForRound_nil] at h
    cases h
  | cons a rs ih =>
    rw [refineStep2ForRound_cons] at h ⊢
    cases curStopped with
    | true => simp at h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      split_ifs at h ⊢ with hcard
      · injection h with har
        subst har
        exact ⟨List.mem_cons_self, trivial, rfl, hcard⟩
      · obtain ⟨hr, -, hstop, hlt⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hr, trivial, hstop, hlt⟩

/-- Conversely, if `curStopped = false` and `refineStep2ForRound` stops (`stopped = true`), it
returns `some r` for some `r ∈ rs`. -/
theorem refineStep2ForRound_exists_some_of_stopped {t'' : ℕ} {rs : List ℕ} {curSet : Finset V}
    (h : (refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (curSet, false)).2.1 = true) :
    ∃ r ∈ rs,
      (refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (curSet, false)).2.2 = some r := by
  induction rs generalizing curSet with
  | nil =>
    rw [refineStep2ForRound_nil] at h
    cases h
  | cons a rs ih =>
    rw [refineStep2ForRound_cons] at h ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    split_ifs at h ⊢ with hcard
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · obtain ⟨r, hr, hsome⟩ := ih h
      exact ⟨r, List.mem_cons_of_mem _ hr, hsome⟩

/-- A vertex surviving every per-round filter in `rs` remains in the output of
`refineStep2ForRound`. -/
theorem refineStep2ForRound_mem_of_forall {t'' : ℕ} {rs : List ℕ} {curSet : Finset V}
    {curStopped : Bool} {u : V} (hu : u ∈ curSet)
    (hpass : ∀ r ∈ rs, deadAt r u = false ∧
      belowDyadic cfg (randVal ρ u t'') (pShiftAt r u) (t'' - r) = true) :
    u ∈ (refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (curSet, curStopped)).1 := by
  induction rs generalizing curSet curStopped with
  | nil =>
    rw [refineStep2ForRound_nil]
    exact hu
  | cons r rs ih =>
    rw [refineStep2ForRound_cons]
    cases curStopped with
    | true => simp [hu]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmem : u ∈ curSet.filter (fun u =>
          (!deadAt r u && belowDyadic cfg (randVal ρ u t'') (pShiftAt r u) (t'' - r)) = true) := by
        rw [Finset.mem_filter]
        obtain ⟨hd, hb⟩ := hpass r List.mem_cons_self
        exact ⟨hu, by simp [hd, hb]⟩
      split_ifs
      · exact hmem
      · exact ih hmem (fun r' hr' => hpass r' (List.mem_cons_of_mem _ hr'))

/-- If `refineStep2ForRound` starts with `curStopped = false` on a strictly increasing list `rs`,
and does not stop at any `r' ≤ r`, then for any `r ∈ rs` the output set has cardinality at most
`2 ^ (5 * (t'' - r)) + K`. -/
theorem refineStep2ForRound_card_le {t'' r : ℕ} {rs : List ℕ} (hsorted : rs.Pairwise (· < ·))
    (hr : r ∈ rs) (curSet : Finset V)
    (hnot : ∀ r0,
      (refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (curSet, false)).2.2 = some r0 → r < r0) :
    (refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (curSet, false)).1.card ≤
      2 ^ (5 * (t'' - r)) + cfg.threshK := by
  induction rs generalizing curSet with
  | nil => cases hr
  | cons a rs ih =>
    rw [List.pairwise_cons] at hsorted
    rw [refineStep2ForRound_cons] at hnot ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hnot ⊢
    rcases List.mem_cons.mp hr with rfl | hr'
    · split_ifs at hnot ⊢ with hcard
      · exact absurd (hnot r rfl) (lt_irrefl r)
      · exact (Finset.card_le_card
          (refineStep2ForRound_subset cfg ρ deadAt pShiftAt t'' rs _ false)).trans
            (Nat.le_of_not_lt hcard)
    · have har : a < r := hsorted.1 r hr'
      split_ifs at hnot ⊢ with hcard
      · exact absurd (hnot a rfl) (by omega)
      · exact ih hsorted.2 hr' _ hnot

end Step2Invariants

/-! ### Monotonicity, Membership Invariant, and Independence of `localIndepSet` -/

section BasicInvariants

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (cfg : LocalConfig) (ρ : RandTape V cfg)

/-- Relevant neighbor sets `N_{t''}(v)` shrink monotonically across rounds. -/
theorem relNbrs_subset_of_le {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (v : V) (t'' : ℕ) :
    (localState G cfg ρ s₂ v).relNbrs t'' ⊆ (localState G cfg ρ s₁ v).relNbrs t'' := by
  induction s₂ with
  | zero =>
    obtain rfl : s₁ = 0 := Nat.le_zero.mp h
    exact Subset.rfl
  | succ s₂ ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact Subset.rfl
    · refine Subset.trans ?_ (ih (by omega))
      rw [localState_succ]
      dsimp only
      rw [step2ForTarget_eq]
      split_ifs
      · exact refineStep2ForRound_subset _ _ _ _ _ _ _ _
      · exact Subset.rfl

/-- Every vertex in `N_{t''}(v)` at any round `s` is a neighbor of `v` in `G`. -/
theorem relNbrs_subset_neighborFinset (s : ℕ) (v : V) (t'' : ℕ) :
    (localState G cfg ρ s v).relNbrs t'' ⊆ G.neighborFinset v := by
  refine (relNbrs_subset_of_le G cfg ρ (Nat.zero_le s) v t'').trans ?_
  intro u hu
  rw [localState_zero_relNbrs, mem_initRelNbrs] at hu
  exact (G.mem_neighborFinset v u).mpr hu.2.2.1

/-- `stopped t''` is monotone across rounds. -/
theorem stopped_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (v : V) (t'' : ℕ)
    (hstop : (localState G cfg ρ s₁ v).stopped t'' = true) :
    (localState G cfg ρ s₂ v).stopped t'' = true := by
  induction s₂ with
  | zero =>
    obtain rfl : s₁ = 0 := Nat.le_zero.mp h
    exact hstop
  | succ s₂ ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact hstop
    · have hs := ih (by omega)
      rw [localState_succ]
      dsimp only
      rw [step2ForTarget_eq]
      split_ifs
      · exact refineStep2ForRound_stopped_mono _ _ _ _ _ _ _ hs
      · exact hs

/-- `sleeping s` is monotone across rounds. -/
theorem sleeping_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (v : V) (s : ℕ)
    (hslp : (localState G cfg ρ t₁ v).sleeping s = true) :
    (localState G cfg ρ t₂ v).sleeping s = true := by
  induction t₂ with
  | zero =>
    obtain rfl : t₁ = 0 := Nat.le_zero.mp h
    exact hslp
  | succ t₂ ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact hslp
    · have hs := ih (by omega)
      rw [localState_succ]
      simp [hs]

/-- Whenever `N_{t''}(v)` has been stopped (`stopped t'' = true`), `v` is declared sleeping for
round `t''` (`sleeping t'' = true`). -/
theorem sleeping_of_stopped (t : ℕ) (v : V) (t'' : ℕ)
    (hstop : (localState G cfg ρ t v).stopped t'' = true) :
    (localState G cfg ρ t v).sleeping t'' = true := by
  induction t with
  | zero =>
    rw [localState_zero_stopped, initStopped_eq_true_iff] at hstop
    rw [localState_zero_sleeping, initSleeping_eq_true_iff]
    refine ⟨hstop.1, hstop.2.1, t'', Finset.mem_Icc.mpr ⟨hstop.1, le_rfl⟩, Or.inl hstop.2.2⟩
  | succ t ih =>
    rw [localState_succ] at hstop ⊢
    dsimp only at hstop ⊢
    by_cases hprev : (localState G cfg ρ t v).stopped t'' = true
    · simp [ih hprev]
    · have hprev_f : (localState G cfg ρ t v).stopped t'' = false :=
        Bool.eq_false_iff.mpr hprev
      rw [step2ForTarget_eq] at hstop
      split_ifs at hstop with hrange
      · rw [hprev_f] at hstop
        obtain ⟨r, -, hsome⟩ := refineStep2ForRound_exists_some_of_stopped _ _ _ _ hstop
        rw [Bool.or_eq_true]
        right
        rw [step2NewSleep_eq_true_iff]
        refine ⟨t'', Finset.mem_Icc.mpr ⟨hrange.1, le_min le_rfl hrange.2⟩, r, ?_, le_rfl,
          Nat.le_add_right _ _⟩
        rw [step2ForTarget_eq]
        simp [hrange, hprev_f, hsome]
      · simp [hprev_f] at hstop

/-- Core membership invariant: if `u` is adjacent to `v` and marked in round `t''` (`1 ≤ t'' ≤ T`),
then `u ∈ N_{t''}(v)` at every round `s`. -/
theorem mem_relNbrs_of_isMarked {t'' : ℕ} (ht1 : 1 ≤ t'') (htT : t'' ≤ cfg.rounds)
    {v u : V} (hadj : G.Adj v u) (hmk : isMarked G cfg ρ t'' u = true) (s : ℕ) :
    u ∈ (localState G cfg ρ s v).relNbrs t'' := by
  rw [isMarked_eq_true_iff] at hmk
  obtain ⟨hnotdead, hrand⟩ := hmk
  have hp_le : (localState G cfg ρ (t'' - 1) u).pShift ≤ cfg.precBits := by
    have hb := (pShift_bounds G cfg ρ (t'' - 1) u).2
    have hpb := cfg.precBits_eq
    omega
  induction s with
  | zero =>
    rw [localState_zero_relNbrs, mem_initRelNbrs]
    refine ⟨ht1, htT, hadj, ?_⟩
    have hsm := pShift_le_add_sub G cfg ρ (Nat.zero_le (t'' - 1)) u
    rw [localState_zero_pShift, Nat.sub_zero] at hsm
    have hexp : cfg.precBits - (localState G cfg ρ (t'' - 1) u).pShift ≤
        cfg.precBits - cfg.initShift + (t'' - 1) := by omega
    exact hrand.trans_le (Nat.pow_le_pow_right (by decide) hexp)
  | succ s ih =>
    rw [localState_succ]
    dsimp only
    rw [step2ForTarget_eq]
    split_ifs with hrange
    · refine refineStep2ForRound_mem_of_forall _ _ _ _ ih ?_
      intro r hr
      have hrm := mem_step2Range.mp hr
      have hrt'' : r ≤ t'' - 1 := by omega
      constructor
      · cases hd : (localState G cfg ρ r u).dead
        · rfl
        · exfalso
          have hd' := dead_mono G cfg ρ hrt'' hd
          rw [hd'] at hnotdead
          cases hnotdead
      · rw [belowDyadic_eq_true_iff]
        have hsm := pShift_le_add_sub G cfg ρ (by omega : r - 1 ≤ t'' - 1) u
        have hexp : cfg.precBits - (localState G cfg ρ (t'' - 1) u).pShift ≤
            cfg.precBits - (localState G cfg ρ (r - 1) u).pShift + (t'' - r) := by omega
        exact hrand.trans_le (Nat.pow_le_pow_right (by decide) hexp)
    · exact ih

/-- Joining in round `t` (`1 ≤ t`) implies `v` was active after Step 1, not sleeping, marked, and
had no marked neighbor in `N_t(v)`. -/
theorem joinedInRound_spec {t : ℕ} (ht : 1 ≤ t) {v : V}
    (hj : joinedInRound G cfg ρ t v = true) :
    isDeadAfterStep1 G cfg ρ t v = false ∧
      isSleeping G cfg ρ t v = false ∧
      isMarked G cfg ρ t v = true ∧
      ∀ w ∈ (localState G cfg ρ (t - 1) v).relNbrs t, isMarked G cfg ρ t w = false := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  rw [joinedInRound_eq, localState_succ] at hj
  simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    not_exists, not_and] at hj
  refine ⟨hj.1.1.1, by rw [isSleeping_eq]; exact hj.1.1.2, hj.1.2, ?_⟩
  intro w hw
  cases hm : isMarked G cfg ρ (k + 1) w
  · rfl
  · exact absurd hm (hj.2 w hw)

private theorem not_adj_of_joinedInRound_le {u v : V} {ru rv : ℕ}
    (hru1 : 1 ≤ ru) (hruT : ru ≤ cfg.rounds) (hrv1 : 1 ≤ rv) (hle : ru ≤ rv)
    (hju : joinedInRound G cfg ρ ru u = true) (hjv : joinedInRound G cfg ρ rv v = true)
    (hadj : G.Adj u v) : False := by
  have hsu := joinedInRound_spec G cfg ρ hru1 hju
  have hsv := joinedInRound_spec G cfg ρ hrv1 hjv
  rcases eq_or_lt_of_le hle with rfl | hlt
  · have hu_mem : u ∈ (localState G cfg ρ (ru - 1) v).relNbrs ru :=
      mem_relNbrs_of_isMarked G cfg ρ hru1 hruT hadj.symm hsu.2.2.1 (ru - 1)
    have hnotmk := hsv.2.2.2 u hu_mem
    rw [hsu.2.2.1] at hnotmk
    cases hnotmk
  · have hu_mem : u ∈ (localState G cfg ρ (rv - 1) v).relNbrs ru :=
      mem_relNbrs_of_isMarked G cfg ρ hru1 hruT hadj.symm hsu.2.2.1 (rv - 1)
    have hd1 : isDeadAfterStep1 G cfg ρ rv v = true := by
      rw [isDeadAfterStep1_eq_true_iff]
      right
      refine ⟨by rw [← isSleeping_eq]; exact hsv.2.1,
        ru, Finset.mem_Icc.mpr ⟨hru1, by omega⟩, u, hu_mem, hju⟩
    rw [hsv.1] at hd1
    cases hd1

/-- **Unconditional Independence (`main.tex:246,306`)**: for every graph `G`, configuration `cfg`,
and random tape `ρ`, `localIndepSet G cfg ρ` is an independent set of `G`. -/
theorem isIndepSet_localIndepSet :
    G.IsIndepSet (localIndepSet G cfg ρ : Set V) := by
  intro u hu v hv _ hadj
  rw [Finset.mem_coe, mem_localIndepSet] at hu hv
  obtain ⟨ru, hru, hju⟩ := hu
  obtain ⟨rv, hrv, hjv⟩ := hv
  rw [Finset.mem_Icc] at hru hrv
  rcases le_total ru rv with hle | hle
  · exact not_adj_of_joinedInRound_le G cfg ρ hru.1 hru.2 hrv.1 hle hju hjv hadj
  · exact not_adj_of_joinedInRound_le G cfg ρ hrv.1 hrv.2 hru.1 hle hjv hju hadj.symm

/-! ### Claim 2.1 (`clm:NeighborsIfNOTASLEEP`) and Cardinality Bounds -/

/-- If `v` is not sleeping at round `s` at the end of round `t`, and `r ∈ step2Range t t''`
with `t'' ≤ s ≤ t'' + (t'' - r)`, and `N_{t''}(v)` was not stopped before round `t`, then at the
end of round `t`, `|N_{t''}(v)| ≤ 2 ^ (5 * (t'' - r)) + K`. -/
theorem card_relNbrs_le_of_step2_not_sleeping {t t'' r s : ℕ} (ht1 : 1 ≤ t) (ht''1 : t ≤ t'')
    (ht''T : t'' ≤ cfg.rounds) (hr : r ∈ step2Range t t'') (hts : t'' ≤ s)
    (hsle : s ≤ t'' + (t'' - r)) (v : V)
    (hprev : (localState G cfg ρ (t - 1) v).stopped t'' = false)
    (hnslp : (localState G cfg ρ t v).sleeping s = false) :
    ((localState G cfg ρ t v).relNbrs t'').card ≤ 2 ^ (5 * (t'' - r)) + cfg.threshK := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hprev
  rw [localState_succ] at hnslp ⊢
  dsimp only at hnslp ⊢
  rw [Bool.or_eq_false_iff] at hnslp
  rw [step2ForTarget_eq]
  simp only [ht''1, ht''T, and_self, ↓reduceIte, hprev]
  refine refineStep2ForRound_card_le cfg ρ _ _ (step2Range_pairwise_lt (k + 1) t'') hr _ ?_
  intro r0 hsome
  by_contra hnotlt
  have hr0_le : r0 ≤ r := Nat.le_of_not_lt hnotlt
  have hrm := mem_step2Range.mp hr
  have hsle0 : s ≤ t'' + (t'' - r0) := by omega
  have hnew : step2NewSleep cfg ρ (fun r u => (localState G cfg ρ r u).dead)
      (fun r u => (localState G cfg ρ (r - 1) u).pShift) (k + 1)
      (localState G cfg ρ k v).relNbrs (localState G cfg ρ k v).stopped s = true := by
    rw [step2NewSleep_eq_true_iff]
    refine ⟨t'', Finset.mem_Icc.mpr ⟨ht''1, le_min hts ht''T⟩, r0, ?_, hts, hsle0⟩
    rw [step2ForTarget_eq]
    simp [ht''1, ht''T, hprev, hsome]
  rw [hnslp.2] at hnew
  cases hnew

/-- Initialization cardinality bound: if `N_{t''}(v)` was not stopped at `t = 0`, then
`|N_{t''}^{(0)}(v)| ≤ 2 ^ (5 * (t'' - 1)) + K`. -/
theorem card_initRelNbrs_le_of_not_stopped {t'' : ℕ} (ht1 : 1 ≤ t'') (htT : t'' ≤ cfg.rounds)
    (v : V) (hstop : (localState G cfg ρ 0 v).stopped t'' = false) :
    ((localState G cfg ρ 0 v).relNbrs t'').card ≤ 2 ^ (5 * (t'' - 1)) + cfg.threshK := by
  rw [localState_zero_stopped] at hstop
  rw [localState_zero_relNbrs]
  by_contra hlt
  have hst : initStopped G cfg ρ v t'' = true :=
    (initStopped_eq_true_iff G cfg ρ v t'').mpr ⟨ht1, htT, Nat.lt_of_not_ge hlt⟩
  rw [hstop] at hst
  cases hst

/-- Strong form of **Claim 2.1 (`clm:NeighborsIfNOTASLEEP`, `main.tex:313-315`)** for all
`t'' ≥ t + 1` (assuming `stopped t'' = false` at round `t`):
`|N_{t''}(v)| ≤ 2 ^ (10 * (t'' - t) + 5) + K`. -/
theorem card_relNbrs_le_of_not_stopped {t t'' : ℕ} (ht1 : 1 ≤ t) (ht'' : t + 1 ≤ t'')
    (ht''T : t'' ≤ cfg.rounds) (v : V)
    (hstop : (localState G cfg ρ t v).stopped t'' = false) :
    ((localState G cfg ρ t v).relNbrs t'').card ≤ 2 ^ (10 * (t'' - t) + 5) + cfg.threshK := by
  by_cases hrpos : t'' + 2 ≤ 2 * t
  · set r := 2 * t - t'' - 1
    have hrmem : r ∈ step2Range t t'' := by
      rw [mem_step2Range]
      omega
    have hprev : (localState G cfg ρ (t - 1) v).stopped t'' = false := by
      cases hs : (localState G cfg ρ (t - 1) v).stopped t''
      · rfl
      · exfalso
        have h' := stopped_mono G cfg ρ (by omega : t - 1 ≤ t) v t'' hs
        rw [hstop] at h'
        cases h'
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hprev
    rw [localState_succ] at hstop ⊢
    dsimp only at hstop ⊢
    rw [step2ForTarget_eq] at hstop ⊢
    simp only [show k + 1 ≤ t'' by omega, ht''T, and_self, ↓reduceIte, hprev] at hstop ⊢
    have hcard :
        (refineStep2ForRound cfg ρ (fun r u => (localState G cfg ρ r u).dead)
          (fun r u => (localState G cfg ρ (r - 1) u).pShift) t'' (step2Range (k + 1) t'')
          ((localState G cfg ρ k v).relNbrs t'', false)).1.card ≤
        2 ^ (5 * (t'' - r)) + cfg.threshK := by
      refine refineStep2ForRound_card_le cfg ρ _ _ (step2Range_pairwise_lt (k + 1) t'') hrmem _ ?_
      intro r0 hsome
      have hst := (refineStep2ForRound_some_spec cfg ρ _ _ hsome).2.2.1
      rw [hstop] at hst
      cases hst
    have hexp : 5 * (t'' - r) = 10 * (t'' - (k + 1)) + 5 := by omega
    rwa [hexp] at hcard
  · have hstop0 : (localState G cfg ρ 0 v).stopped t'' = false := by
      cases hs : (localState G cfg ρ 0 v).stopped t''
      · rfl
      · exfalso
        have h' := stopped_mono G cfg ρ (Nat.zero_le t) v t'' hs
        rw [hstop] at h'
        cases h'
    have hinit := card_initRelNbrs_le_of_not_stopped G cfg ρ (by omega) ht''T v hstop0
    have hsub := Finset.card_le_card (relNbrs_subset_of_le G cfg ρ (Nat.zero_le t) v t'')
    have hexp : 5 * (t'' - 1) ≤ 10 * (t'' - t) + 5 := by omega
    exact hsub.trans (hinit.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hexp) _))

/-- **Claim 2.1 (`clm:NeighborsIfNOTASLEEP`, `main.tex:313-315`)**:
At the end of round `t`, the set of relevant neighbors `N_{t''}(v)` for a future round `t'' > t + 1`
(and in fact for any `t'' ≥ t + 1`) has size at most `2 ^ (10 * (t'' - t + 1)) + K`, unless `v`
has been declared sleeping for round `t''`. -/
theorem claim_2_1_neighbors_if_not_asleep {t t'' : ℕ} (ht1 : 1 ≤ t) (ht'' : t + 1 ≤ t'')
    (ht''T : t'' ≤ cfg.rounds) (v : V)
    (hnslp : (localState G cfg ρ t v).sleeping t'' = false) :
    ((localState G cfg ρ t v).relNbrs t'').card ≤
      2 ^ (10 * (t'' - t + 1)) + cfg.threshK := by
  have hstop : (localState G cfg ρ t v).stopped t'' = false := by
    cases hs : (localState G cfg ρ t v).stopped t''
    · rfl
    · exfalso
      have h' := sleeping_of_stopped G cfg ρ t v t'' hs
      rw [hnslp] at h'
      cases h'
  have h1 := card_relNbrs_le_of_not_stopped G cfg ρ ht1 ht'' ht''T v hstop
  have hexp : 10 * (t'' - t) + 5 ≤ 10 * (t'' - t + 1) := by omega
  exact h1.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hexp) _)

/-- Start-of-round Step 2 bound: at the beginning of round `t` (end of round `t - 1`), for any
`t < t'' ≤ T` with `stopped t'' = false`, `|N_{t''}(v)| ≤ 2 ^ (10 * (t'' - t) + 15) + K`. -/
theorem card_relNbrs_future_start_le {t t'' : ℕ} (ht1 : 1 ≤ t) (ht'' : t < t'')
    (ht''T : t'' ≤ cfg.rounds) (v : V)
    (hstop : (localState G cfg ρ (t - 1) v).stopped t'' = false) :
    ((localState G cfg ρ (t - 1) v).relNbrs t'').card ≤
      2 ^ (10 * (t'' - t) + 15) + cfg.threshK := by
  by_cases ht2 : t = 1
  · subst ht2
    simp only [Nat.sub_self] at hstop ⊢
    have hinit := card_initRelNbrs_le_of_not_stopped G cfg ρ (by omega) ht''T v hstop
    have hexp : 5 * (t'' - 1) ≤ 10 * (t'' - 1) + 15 := by omega
    exact hinit.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hexp) _)
  · have h1 := card_relNbrs_le_of_not_stopped G cfg ρ (by omega : 1 ≤ t - 1)
      (by omega : (t - 1) + 1 ≤ t'') ht''T v hstop
    have hexp : 10 * (t'' - (t - 1)) + 5 = 10 * (t'' - t) + 15 := by omega
    rwa [hexp] at h1

/-- Step 4 bound: at the beginning of round `t` (`1 ≤ t ≤ T`), if `v` is not sleeping in round `t`,
then `|N_t(v)| ≤ 2 ^ 15 + K`. -/
theorem card_relNbrs_self_le {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ cfg.rounds) (v : V)
    (hnslp : (localState G cfg ρ (t - 1) v).sleeping t = false) :
    ((localState G cfg ρ (t - 1) v).relNbrs t).card ≤ 2 ^ 15 + cfg.threshK := by
  have hstop : (localState G cfg ρ (t - 1) v).stopped t = false := by
    cases hs : (localState G cfg ρ (t - 1) v).stopped t
    · rfl
    · exfalso
      have h' := sleeping_of_stopped G cfg ρ (t - 1) v t hs
      rw [hnslp] at h'
      cases h'
  by_cases ht2 : t = 1
  · subst ht2
    simp only [Nat.sub_self] at hstop ⊢
    have hinit := card_initRelNbrs_le_of_not_stopped G cfg ρ le_rfl htT v hstop
    exact hinit.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) _)
  · have h1 := card_relNbrs_le_of_not_stopped G cfg ρ (by omega : 1 ≤ t - 1)
      (by omega : (t - 1) + 1 ≤ t) htT v hstop
    have hexp : 10 * (t - (t - 1)) + 5 = 15 := by omega
    rwa [hexp] at h1

/-- Step 1 size bound (`main.tex:326`, Part A of Claim 2.2):
for any `1 ≤ t' < t ≤ T`, if `v` is not sleeping in round `t` (at the end of round `t - 1`), then
`|N_{t'}(v)| ≤ 2 ^ (10 * (t - t' + 1)) + K`. -/
theorem card_relNbrs_past_le {t t' : ℕ} (ht'1 : 1 ≤ t') (ht't : t' < t) (htT : t ≤ cfg.rounds)
    (v : V) (hnslp : (localState G cfg ρ (t - 1) v).sleeping t = false) :
    ((localState G cfg ρ (t - 1) v).relNbrs t').card ≤
      2 ^ (10 * (t - t' + 1)) + cfg.threshK := by
  have hnslp0 : (localState G cfg ρ 0 v).sleeping t = false := by
    cases h : (localState G cfg ρ 0 v).sleeping t
    · rfl
    · exfalso
      have h' := sleeping_mono G cfg ρ (Nat.zero_le (t - 1)) v t h
      rw [hnslp] at h'
      cases h'
  have hinit_le :
      ((localState G cfg ρ 0 v).relNbrs t').card ≤ 2 ^ (5 * (t - 1)) + cfg.threshK := by
    rw [localState_zero_relNbrs]
    by_contra hlt
    have hslp0 : (localState G cfg ρ 0 v).sleeping t = true := by
      rw [localState_zero_sleeping, initSleeping_eq_true_iff]
      refine ⟨by omega, htT, t', Finset.mem_Icc.mpr ⟨ht'1, by omega⟩,
        Or.inl (Nat.lt_of_not_ge hlt)⟩
    rw [hnslp0] at hslp0
    cases hslp0
  have hsub0 := Finset.card_le_card (relNbrs_subset_of_le G cfg ρ (Nat.zero_le (t - 1)) v t')
  by_cases hhalf : 5 * (t - 1) ≤ 10 * (t - t' + 1)
  · exact hsub0.trans
      (hinit_le.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hhalf) _))
  have hstop0 : (localState G cfg ρ 0 v).stopped t' = false := by
    cases hs : (localState G cfg ρ 0 v).stopped t'
    · rfl
    · exfalso
      rw [localState_zero_stopped, initStopped_eq_true_iff] at hs
      have hslp0 : (localState G cfg ρ 0 v).sleeping t = true := by
        rw [localState_zero_sleeping, initSleeping_eq_true_iff]
        refine ⟨by omega, htT, t', Finset.mem_Icc.mpr ⟨ht'1, by omega⟩,
          Or.inr ⟨by omega, hs.2.2⟩⟩
      rw [hnslp0] at hslp0
      cases hslp0
  have hsr : ∃ s r, 1 ≤ s ∧ s < t' ∧ r ∈ step2Range s t' ∧
      t ≤ t' + (t' - r) ∧ 2 * (s - 1) ≤ t' + r ∧ 5 * (t' - r) ≤ 10 * (t - t' + 1) := by
    by_cases h3 : t - t' ≤ 3
    · refine ⟨t' - 1, t' - 3, by omega, by omega, ?_, by omega, by omega, by omega⟩
      rw [mem_step2Range]; omega
    · by_cases h4 : t - t' = 4
      · refine ⟨t' - 2, t' - 5, by omega, by omega, ?_, by omega, by omega, by omega⟩
        rw [mem_step2Range]; omega
      · refine ⟨(t' + (2 * t' - t) + 2) / 2, 2 * t' - t, by omega, by omega, ?_,
          by omega, by omega, by omega⟩
        rw [mem_step2Range]; omega
  obtain ⟨s, r, hs1, hst', hrmem, hcov, hsmax, hexp⟩ := hsr
  have hprev : (localState G cfg ρ (s - 1) v).stopped t' = false := by
    by_contra hne
    have hst : (localState G cfg ρ (s - 1) v).stopped t' = true := by
      cases h : (localState G cfg ρ (s - 1) v).stopped t' <;> simp_all
    have hex : ∃ a, a ≤ s - 1 ∧ (localState G cfg ρ a v).stopped t' = true :=
      ⟨s - 1, le_rfl, hst⟩
    classical
    let a := Nat.find hex
    have ha_spec : a ≤ s - 1 ∧ (localState G cfg ρ a v).stopped t' = true := Nat.find_spec hex
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, hstop0] at ha_spec
      cases ha_spec.2
    have ha_prev : (localState G cfg ρ (a - 1) v).stopped t' = false := by
      have hlt := Nat.find_min hex (show a - 1 < a by omega)
      cases h : (localState G cfg ρ (a - 1) v).stopped t'
      · rfl
      · exact absurd ⟨by omega, h⟩ hlt
    obtain ⟨k, hk⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    have ha_st : (localState G cfg ρ (k + 1) v).stopped t' = true := hk ▸ ha_spec.2
    have ha_pr : (localState G cfg ρ k v).stopped t' = false := by
      have : a - 1 = k := by omega
      rwa [this] at ha_prev
    rw [localState_succ] at ha_st
    dsimp only at ha_st
    rw [step2ForTarget_eq] at ha_st
    have harange : k + 1 ≤ t' ∧ t' ≤ cfg.rounds := ⟨by omega, by omega⟩
    simp only [harange, and_self, ↓reduceIte, ha_pr] at ha_st
    obtain ⟨r0, hr0_mem, hsome⟩ := refineStep2ForRound_exists_some_of_stopped _ _ _ _ ha_st
    have hr0m := mem_step2Range.mp hr0_mem
    have hr0_le : r0 ≤ r := by omega
    have hslp_a : (localState G cfg ρ (k + 1) v).sleeping t = true := by
      rw [localState_succ]
      dsimp only
      rw [Bool.or_eq_true]
      right
      rw [step2NewSleep_eq_true_iff]
      refine ⟨t', Finset.mem_Icc.mpr ⟨by omega, le_min (by omega) (by omega)⟩, r0, ?_,
        by omega, by omega⟩
      rw [step2ForTarget_eq]
      simp [harange, ha_pr, hsome]
    have hslp_t := sleeping_mono G cfg ρ (by omega : k + 1 ≤ t - 1) v t hslp_a
    rw [hnslp] at hslp_t
    cases hslp_t
  have hnslp_s : (localState G cfg ρ s v).sleeping t = false := by
    cases h : (localState G cfg ρ s v).sleeping t
    · rfl
    · exfalso
      have h' := sleeping_mono G cfg ρ (by omega : s ≤ t - 1) v t h
      rw [hnslp] at h'
      cases h'
  have hcard_s := card_relNbrs_le_of_step2_not_sleeping G cfg ρ hs1 (by omega) (by omega) hrmem
    (by omega) hcov v hprev hnslp_s
  have hsub_s := Finset.card_le_card (relNbrs_subset_of_le G cfg ρ (by omega : s ≤ t - 1) v t')
  exact hsub_s.trans
    (hcard_s.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hexp) _))

/-! ### Claim 2.2 (`clm:messagesRead`, `main.tex:320-322`) -/

/-- Upper bound on the total number of messages sent in past round `t' ≤ t - 1` that vertex `v`
reads during round `t` (Part A: Step 1 reading `N_{t'}(v)` if `v` is not sleeping in round `t`,
plus Part B: Step 2 reading `N_{t''}(v)` for every future round `t'' ∈ [t, T]` with
`t' ∈ step2Range t t''` and `stopped t'' = false` at the start of round `t`). -/
@[nolint defsWithUnderscore] def messagesReadFromRound (t t' : ℕ) (v : V) : ℕ :=
  (if (localState G cfg ρ (t - 1) v).sleeping t then 0
    else ((localState G cfg ρ (t - 1) v).relNbrs t').card) +
  ∑ t'' ∈ (Finset.Icc t cfg.rounds).filter (fun t'' =>
      t' ∈ step2Range t t'' ∧ (localState G cfg ρ (t - 1) v).stopped t'' = false),
    ((localState G cfg ρ (t - 1) v).relNbrs t'').card

theorem messagesReadFromRound_eq (t t' : ℕ) (v : V) :
    messagesReadFromRound G cfg ρ t t' v =
      (if (localState G cfg ρ (t - 1) v).sleeping t then 0
        else ((localState G cfg ρ (t - 1) v).relNbrs t').card) +
      ∑ t'' ∈ (Finset.Icc t cfg.rounds).filter (fun t'' =>
          t' ∈ step2Range t t'' ∧ (localState G cfg ρ (t - 1) v).stopped t'' = false),
        ((localState G cfg ρ (t - 1) v).relNbrs t'').card := by
  rfl

/-- Geometric sum helper: `∑ j ∈ Finset.Icc 1 m, 2 ^ (10 * j + 15) ≤ 2 ^ (10 * m + 16)`. -/
private theorem sum_two_pow_ten_le (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, 2 ^ (10 * j + 15) ≤ 2 ^ (10 * m + 16) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      have h1 : Finset.Icc 1 1 = {1} := by ext x; simp
      rw [h1, Finset.sum_singleton]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : 2 ^ (10 * m + 16) ≤ 2 ^ (10 * (m + 1) + 15) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (10 * (m + 1) + 15) + 2 ^ (10 * (m + 1) + 15) =
          2 ^ (10 * (m + 1) + 16) := by
        rw [show 10 * (m + 1) + 16 = (10 * (m + 1) + 15) + 1 by omega, pow_succ]
        ring
      exact (Nat.add_le_add_left (ih.trans hstep) _).trans_eq h2

/-- **Claim 2.2 (`clm:messagesRead`, `main.tex:320-322`)**:
In any round `t ∈ [1, T]`, for any past round `t' ∈ [1, t - 1]`, any node `v` reads the messages of
at most `2 ^ (25 * (t - t' + 1)) + K * (t - t')` neighbors sent during round `t'`. -/
theorem claim_2_2_messages_read {t t' : ℕ} (ht'1 : 1 ≤ t') (ht't : t' < t) (htT : t ≤ cfg.rounds)
    (v : V) :
    messagesReadFromRound G cfg ρ t t' v ≤
      2 ^ (25 * (t - t' + 1)) + cfg.threshK * (t - t') := by
  unfold messagesReadFromRound
  have hPartA :
      (if (localState G cfg ρ (t - 1) v).sleeping t then 0
        else ((localState G cfg ρ (t - 1) v).relNbrs t').card) ≤
      2 ^ (10 * (t - t' + 1)) + cfg.threshK := by
    split_ifs with hslp
    · exact Nat.zero_le _
    · have hnslp : (localState G cfg ρ (t - 1) v).sleeping t = false :=
        Bool.eq_false_iff.mpr hslp
      exact card_relNbrs_past_le G cfg ρ ht'1 ht't htT v hnslp
  set S := (Finset.Icc t cfg.rounds).filter (fun t'' =>
    t' ∈ step2Range t t'' ∧ (localState G cfg ρ (t - 1) v).stopped t'' = false)
  have hS_sub : S ⊆ Finset.Icc (t + 1) (t + (t - t' - 1)) := by
    intro t'' ht''
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at ht'' ⊢
    have hrm := mem_step2Range.mp ht''.2.1
    omega
  have hPartB :
      ∑ t'' ∈ S, ((localState G cfg ρ (t - 1) v).relNbrs t'').card ≤
      2 ^ (10 * (t - t' - 1) + 16) + cfg.threshK * (t - t' - 1) := by
    calc ∑ t'' ∈ S, ((localState G cfg ρ (t - 1) v).relNbrs t'').card
        ≤ ∑ t'' ∈ S, (2 ^ (10 * (t'' - t) + 15) + cfg.threshK) := by
          refine Finset.sum_le_sum fun t'' ht'' => ?_
          have hmem : t'' ∈ Finset.Icc t cfg.rounds ∧ t' ∈ step2Range t t'' ∧
              (localState G cfg ρ (t - 1) v).stopped t'' = false := by
            simpa only [S, Finset.mem_filter] using ht''
          have hrm := mem_step2Range.mp hmem.2.1
          exact card_relNbrs_future_start_le G cfg ρ (by omega) (by omega)
            (Finset.mem_Icc.mp hmem.1).2 v hmem.2.2
      _ ≤ ∑ t'' ∈ Finset.Icc (t + 1) (t + (t - t' - 1)),
            (2 ^ (10 * (t'' - t) + 15) + cfg.threshK) :=
          Finset.sum_le_sum_of_subset hS_sub
      _ = (∑ t'' ∈ Finset.Icc (t + 1) (t + (t - t' - 1)), 2 ^ (10 * (t'' - t) + 15)) +
            ∑ _t'' ∈ Finset.Icc (t + 1) (t + (t - t' - 1)), cfg.threshK :=
          Finset.sum_add_distrib
      _ = (∑ j ∈ Finset.Icc 1 (t - t' - 1), 2 ^ (10 * j + 15)) +
            cfg.threshK * (t - t' - 1) := by
          apply congrArg₂ (· + ·)
          · refine Finset.sum_nbij' (fun t'' => t'' - t) (fun j => t + j) ?_ ?_ ?_ ?_ ?_
            · intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
            · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
            · intro x hx; rw [Finset.mem_Icc] at hx; omega
            · intro j hj; rw [Finset.mem_Icc] at hj; omega
            · intro x _; rfl
          · rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_comm,
              show t + (t - t' - 1) + 1 - (t + 1) = t - t' - 1 by omega]
      _ ≤ 2 ^ (10 * (t - t' - 1) + 16) + cfg.threshK * (t - t' - 1) :=
          Nat.add_le_add_right (sum_two_pow_ten_le (t - t' - 1)) _
  have hK : cfg.threshK + cfg.threshK * (t - t' - 1) = cfg.threshK * (t - t') := by
    have hd : t - t' = 1 + (t - t' - 1) := by omega
    conv_rhs => rw [hd, mul_add, mul_one]
  have hPow1 : 2 ^ (10 * (t - t' + 1)) ≤ 2 ^ (25 * (t - t' + 1) - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hPow2 : 2 ^ (10 * (t - t' - 1) + 16) ≤ 2 ^ (25 * (t - t' + 1) - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hPowSum :
      2 ^ (25 * (t - t' + 1) - 1) + 2 ^ (25 * (t - t' + 1) - 1) = 2 ^ (25 * (t - t' + 1)) := by
    rw [← two_mul, ← pow_succ']
    congr 1
  calc (if (localState G cfg ρ (t - 1) v).sleeping t then 0
          else ((localState G cfg ρ (t - 1) v).relNbrs t').card) +
        ∑ t'' ∈ S, ((localState G cfg ρ (t - 1) v).relNbrs t'').card
      ≤ (2 ^ (10 * (t - t' + 1)) + cfg.threshK) +
        (2 ^ (10 * (t - t' - 1) + 16) + cfg.threshK * (t - t' - 1)) :=
        Nat.add_le_add hPartA hPartB
    _ = (2 ^ (10 * (t - t' + 1)) + 2 ^ (10 * (t - t' - 1) + 16)) +
        (cfg.threshK + cfg.threshK * (t - t' - 1)) := by ring
    _ ≤ (2 ^ (25 * (t - t' + 1) - 1) + 2 ^ (25 * (t - t' + 1) - 1)) +
        cfg.threshK * (t - t') := by
        rw [hK]
        exact Nat.add_le_add_right (Nat.add_le_add hPow1 hPow2) _
    _ = 2 ^ (25 * (t - t' + 1)) + cfg.threshK * (t - t') := by rw [hPowSum]

/-! ### Strict Temporal Causality & Decomposition of Round-`t` Sleeping -/

/-- **Strict Temporal Causality**: if two random tapes `ρ₁, ρ₂` agree on all rounds `1 ≤ s ≤ t`,
then for every round `k ≤ t` and every vertex `v`, the state fields `dead`, `pShift`,
`joinedAt r` (`r ≤ t`), `stopped s` (`s ≤ t`), `sleeping s` (`s ≤ t`), and `relNbrs s` (`s ≤ t`)
are identical under `ρ₁` and `ρ₂`. -/
theorem localState_eq_of_rand_agree {ρ₁ ρ₂ : RandTape V cfg} {t : ℕ}
    (hagree : ∀ u : V, ∀ s : ℕ, 1 ≤ s → s ≤ t → randVal ρ₁ u s = randVal ρ₂ u s) :
    ∀ k ≤ t, ∀ v : V,
      (localState G cfg ρ₁ k v).dead = (localState G cfg ρ₂ k v).dead ∧
      (localState G cfg ρ₁ k v).pShift = (localState G cfg ρ₂ k v).pShift ∧
      (∀ r ≤ t, (localState G cfg ρ₁ k v).joinedAt r = (localState G cfg ρ₂ k v).joinedAt r) ∧
      (∀ s ≤ t, (localState G cfg ρ₁ k v).stopped s = (localState G cfg ρ₂ k v).stopped s) ∧
      (∀ s ≤ t, (localState G cfg ρ₁ k v).sleeping s = (localState G cfg ρ₂ k v).sleeping s) ∧
      (∀ s ≤ t, (localState G cfg ρ₁ k v).relNbrs s = (localState G cfg ρ₂ k v).relNbrs s) := by
  have hinitRel : ∀ v s, s ≤ t → initRelNbrs G cfg ρ₁ v s = initRelNbrs G cfg ρ₂ v s := by
    intro v s hs
    ext u
    simp only [mem_initRelNbrs]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩
    · exact ⟨h1, h2, h3, by rwa [← hagree u s h1 hs]⟩
    · exact ⟨h1, h2, h3, by rwa [hagree u s h1 hs]⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      intro _ v
      refine ⟨by rw [localState_zero_dead, localState_zero_dead],
        by rw [localState_zero_pShift, localState_zero_pShift],
        fun r _ => by rw [localState_zero_joinedAt, localState_zero_joinedAt], ?_, ?_, ?_⟩
      · intro s hs
        rw [localState_zero_stopped, localState_zero_stopped]
        apply Bool.eq_iff_iff.mpr
        simp only [initStopped_eq_true_iff, hinitRel v s hs]
      · intro s hs
        rw [localState_zero_sleeping, localState_zero_sleeping]
        apply Bool.eq_iff_iff.mpr
        simp only [initSleeping_eq_true_iff]
        refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun a =>
          and_congr_right fun ha => ?_
        rw [hinitRel v a ((Finset.mem_Icc.mp ha).2.trans hs)]
      · intro s hs
        rw [localState_zero_relNbrs, localState_zero_relNbrs]
        exact hinitRel v s hs
    | succ k =>
      intro hk v
      have ihk := ih k (Nat.lt_succ_self k) (by omega)
      have hd1 : isDeadAfterStep1 G cfg ρ₁ (k + 1) v = isDeadAfterStep1 G cfg ρ₂ (k + 1) v := by
        apply Bool.eq_iff_iff.mpr
        simp only [isDeadAfterStep1_eq_true_iff, Nat.add_sub_cancel, (ihk v).1,
          (ihk v).2.2.2.2.1 (k + 1) hk]
        refine or_congr_right (and_congr_right fun _ => exists_congr fun r =>
          and_congr_right fun hr => ?_)
        have hrle : r ≤ t := (Finset.mem_Icc.mp hr).2.trans (by omega)
        have hrlt : r < k + 1 := by have := (Finset.mem_Icc.mp hr).2; omega
        rw [(ihk v).2.2.2.2.2 r hrle]
        refine exists_congr fun w => and_congr_right fun _ => ?_
        rw [joinedInRound_eq, joinedInRound_eq, (ih r hrlt hrle w).2.2.1 r hrle]
      have hmk : ∀ w, isMarked G cfg ρ₁ (k + 1) w = isMarked G cfg ρ₂ (k + 1) w := by
        intro w
        apply Bool.eq_iff_iff.mpr
        simp only [isMarked_eq_true_iff, Nat.add_sub_cancel, (ihk w).1, (ihk w).2.1,
          hagree w (k + 1) (by omega) hk]
      have href : ∀ t'' ≤ t,
          step2ForTarget cfg ρ₁ (fun r u => (localState G cfg ρ₁ r u).dead)
            (fun r u => (localState G cfg ρ₁ (r - 1) u).pShift) (k + 1) t''
            ((localState G cfg ρ₁ k v).relNbrs t'') ((localState G cfg ρ₁ k v).stopped t'') =
          step2ForTarget cfg ρ₂ (fun r u => (localState G cfg ρ₂ r u).dead)
            (fun r u => (localState G cfg ρ₂ (r - 1) u).pShift) (k + 1) t''
            ((localState G cfg ρ₂ k v).relNbrs t'') ((localState G cfg ρ₂ k v).stopped t'') := by
        intro t'' ht''
        rw [step2ForTarget_eq, step2ForTarget_eq, (ihk v).2.2.2.2.2 t'' ht'',
          (ihk v).2.2.2.1 t'' ht'']
        split_ifs with hrange
        · have hstep : ∀ (rs : List ℕ) (st : Finset V × Bool),
              (∀ r ∈ rs, r ≤ k) →
              refineStep2ForRound cfg ρ₁ (fun r u => (localState G cfg ρ₁ r u).dead)
                (fun r u => (localState G cfg ρ₁ (r - 1) u).pShift) t'' rs st =
              refineStep2ForRound cfg ρ₂ (fun r u => (localState G cfg ρ₂ r u).dead)
                (fun r u => (localState G cfg ρ₂ (r - 1) u).pShift) t'' rs st := by
            intro rs
            induction rs with
            | nil =>
              intro ⟨cs, cst⟩ _
              rw [refineStep2ForRound_nil, refineStep2ForRound_nil]
            | cons r rs ihrs =>
              intro ⟨cs, cst⟩ hrs
              rw [refineStep2ForRound_cons, refineStep2ForRound_cons]
              have hrk : r ≤ k := hrs r List.mem_cons_self
              have hfilt : cs.filter (fun u =>
                  (!(localState G cfg ρ₁ r u).dead &&
                    belowDyadic cfg (randVal ρ₁ u t'') (localState G cfg ρ₁ (r - 1) u).pShift
                      (t'' - r)) = true) =
                cs.filter (fun u =>
                  (!(localState G cfg ρ₂ r u).dead &&
                    belowDyadic cfg (randVal ρ₂ u t'') (localState G cfg ρ₂ (r - 1) u).pShift
                      (t'' - r)) = true) := by
                refine Finset.filter_congr fun u _ => ?_
                rw [(ih r (by omega) (by omega) u).1, (ih (r - 1) (by omega) (by omega) u).2.1,
                  hagree u t'' (by omega) ht'']
              by_cases hcs : cst = true
              · simp [hcs]
              · simp only [hcs, Bool.false_eq_true, ↓reduceIte]
                rw [hfilt]
                split_ifs
                · rfl
                · exact ihrs _ (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr'))
          exact hstep _ _ fun r hr => by have := (mem_step2Range.mp hr).2.1; omega
        · rfl
      have hnslp : ∀ s ≤ t,
          step2NewSleep cfg ρ₁ (fun r u => (localState G cfg ρ₁ r u).dead)
            (fun r u => (localState G cfg ρ₁ (r - 1) u).pShift) (k + 1)
            (localState G cfg ρ₁ k v).relNbrs (localState G cfg ρ₁ k v).stopped s =
          step2NewSleep cfg ρ₂ (fun r u => (localState G cfg ρ₂ r u).dead)
            (fun r u => (localState G cfg ρ₂ (r - 1) u).pShift) (k + 1)
            (localState G cfg ρ₂ k v).relNbrs (localState G cfg ρ₂ k v).stopped s := by
        intro s hs
        apply Bool.eq_iff_iff.mpr
        simp only [step2NewSleep_eq_true_iff]
        refine exists_congr fun t'' => and_congr_right fun ht'' => ?_
        have ht''le : t'' ≤ t := ((Finset.mem_Icc.mp ht'').2.trans (min_le_left _ _)).trans hs
        rw [href t'' ht''le]
      have hmk_fun : isMarked G cfg ρ₁ (k + 1) = isMarked G cfg ρ₂ (k + 1) := funext hmk
      rw [localState_succ, localState_succ]
      dsimp only
      rw [hd1, (ihk v).2.2.2.2.1 (k + 1) hk, (ihk v).2.2.2.2.2 (k + 1) hk, hmk_fun, (ihk v).2.1]
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
      · intro r hr
        split_ifs
        · rfl
        · exact (ihk v).2.2.1 r hr
      · intro s hs
        exact congrArg (fun x => x.2.1) (href s hs)
      · intro s hs
        rw [(ihk v).2.2.2.2.1 s hs, hnslp s hs]
      · intro s hs
        exact congrArg Prod.fst (href s hs)

/-- Corollary: `effProb G cfg ρ t v` depends only on rounds `1 .. t - 1`. -/
theorem effProb_eq_of_rand_agree {ρ₁ ρ₂ : RandTape V cfg} {t : ℕ}
    (hagree : ∀ u : V, ∀ s : ℕ, 1 ≤ s → s ≤ t - 1 → randVal ρ₁ u s = randVal ρ₂ u s) (v : V) :
    effProb G cfg ρ₁ t v = effProb G cfg ρ₂ t v := by
  have h := localState_eq_of_rand_agree G cfg hagree (t - 1) le_rfl v
  rw [effProb_eq_ite, effProb_eq_ite, h.1, h.2.1]

/-- Corollary: `degSum G cfg ρ t v` depends only on rounds `1 .. t - 1`. -/
theorem degSum_eq_of_rand_agree {ρ₁ ρ₂ : RandTape V cfg} {t : ℕ}
    (hagree : ∀ u : V, ∀ s : ℕ, 1 ≤ s → s ≤ t - 1 → randVal ρ₁ u s = randVal ρ₂ u s) (v : V) :
    degSum G cfg ρ₁ t v = degSum G cfg ρ₂ t v := by
  rw [degSum_eq_sum, degSum_eq_sum]
  exact Finset.sum_congr rfl fun u _ => effProb_eq_of_rand_agree G cfg hagree u

/-- Exact characterization of `sleeping s` at the end of round `t`: `v` is sleeping for round `s`
iff `v` was declared sleeping for `s` at initialization OR at some round `a ∈ [1, t]` via some
target `t'' ∈ [a, min s T]` returning `some r` with `s ≤ t'' + (t'' - r)`. -/
theorem sleeping_eq_true_iff (t : ℕ) (v : V) (s : ℕ) :
    (localState G cfg ρ t v).sleeping s = true ↔
      initSleeping G cfg ρ v s = true ∨
        ∃ a ∈ Finset.Icc 1 t,
          ∃ t'' ∈ Finset.Icc a (min s cfg.rounds),
            ∃ r,
              (step2ForTarget cfg ρ (fun j u => (localState G cfg ρ j u).dead)
                (fun j u => (localState G cfg ρ (j - 1) u).pShift) a t''
                ((localState G cfg ρ (a - 1) v).relNbrs t'')
                ((localState G cfg ρ (a - 1) v).stopped t'')).2.2 = some r ∧
              t'' ≤ s ∧ s ≤ t'' + (t'' - r) := by
  induction t with
  | zero =>
    rw [localState_zero_sleeping]
    simp
  | succ t ih =>
    rw [localState_succ]
    dsimp only
    rw [Bool.or_eq_true, ih, step2NewSleep_eq_true_iff]
    constructor
    · rintro ((h0 | ⟨a, ha, rest⟩) | ⟨t'', ht'', r, hsome, h1, h2⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨a, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1, by
          have := (Finset.mem_Icc.mp ha).2; omega⟩, rest⟩
      · exact Or.inr ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, t'', ht'', r,
          by simpa using hsome, h1, h2⟩
    · rintro (h0 | ⟨a, ha, t'', ht'', r, hsome, h1, h2⟩)
      · exact Or.inl (Or.inl h0)
      · rw [Finset.mem_Icc] at ha
        rcases eq_or_lt_of_le ha.2 with rfl | hlt
        · exact Or.inr ⟨t'', ht'', r, by simpa using hsome, h1, h2⟩
        · exact Or.inl (Or.inr ⟨a, Finset.mem_Icc.mpr ⟨ha.1, by omega⟩, t'', ht'', r,
            hsome, h1, h2⟩)

/-- **Pre-round sleeping (`ℱ_{t-1}`-measurable)**: `v` was declared sleeping for round `t` by some
earlier target `t'' < t` (either at initialization or during Step 2 of some round `a ≤ t - 1`). -/
@[nolint defsWithUnderscore] def PreSleeping (t : ℕ) (v : V) : Prop :=
  (1 ≤ t ∧ t ≤ cfg.rounds ∧
    ∃ t'' ∈ Finset.Icc 1 (t - 1),
      2 ^ (5 * (t - 1)) + cfg.threshK < (initRelNbrs G cfg ρ v t'').card ∨
        (t < 2 * t'' ∧
          2 ^ (5 * (t'' - 1)) + cfg.threshK < (initRelNbrs G cfg ρ v t'').card)) ∨
  ∃ a ∈ Finset.Icc 1 (t - 1),
    ∃ t'' ∈ Finset.Icc a (min (t - 1) cfg.rounds),
      ∃ r,
        (step2ForTarget cfg ρ (fun j u => (localState G cfg ρ j u).dead)
          (fun j u => (localState G cfg ρ (j - 1) u).pShift) a t''
          ((localState G cfg ρ (a - 1) v).relNbrs t'')
          ((localState G cfg ρ (a - 1) v).stopped t'')).2.2 = some r ∧
        t'' ≤ t ∧ t ≤ t'' + (t'' - r)

/-- **Own-round sleeping**: `N_t(v)` itself exceeded a sleep threshold (at initialization or in
Step 2 of some round `a ≤ t - 1`), which is precisely `(localState G cfg ρ (t - 1) v).stopped t`. -/
@[nolint defsWithUnderscore] def ownSleeping (t : ℕ) (v : V) : Bool :=
  (localState G cfg ρ (t - 1) v).stopped t

theorem ownSleeping_eq (t : ℕ) (v : V) :
    ownSleeping G cfg ρ t v = (localState G cfg ρ (t - 1) v).stopped t := by
  rfl

/-- Exact decomposition of `isSleeping G cfg ρ t v = true` into `PreSleeping` (depends only on
rounds `< t`) and `ownSleeping` (depends only on rounds `< t` and `ρ_t(Γ(v))`). -/
theorem isSleeping_iff_preSleeping_or_ownSleeping {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ cfg.rounds)
    (v : V) :
    isSleeping G cfg ρ t v = true ↔
      PreSleeping G cfg ρ t v ∨ ownSleeping G cfg ρ t v = true := by
  rw [isSleeping_eq, sleeping_eq_true_iff]
  unfold PreSleeping ownSleeping
  constructor
  · rintro (hinit | ⟨a, ha, t'', ht'', r, hsome, h1, h2⟩)
    · rw [initSleeping_eq_true_iff] at hinit
      obtain ⟨_, _, t'', ht'', hcond⟩ := hinit
      rw [Finset.mem_Icc] at ht''
      rcases eq_or_lt_of_le ht''.2 with heq | hlt
      · subst heq
        right
        have hgt : 2 ^ (5 * (t'' - 1)) + cfg.threshK < (initRelNbrs G cfg ρ v t'').card := by
          rcases hcond with h | ⟨_, h⟩ <;> exact h
        exact stopped_mono G cfg ρ (Nat.zero_le (t'' - 1)) v t''
          (by rw [localState_zero_stopped]
              exact (initStopped_eq_true_iff G cfg ρ v t'').mpr ⟨ht1, htT, hgt⟩)
      · left; left
        exact ⟨ht1, htT, t'', Finset.mem_Icc.mpr ⟨ht''.1, by omega⟩, hcond⟩
    · rw [Finset.mem_Icc] at ht''
      have ht''le : t'' ≤ t := ht''.2.trans (min_le_left _ _)
      rcases eq_or_lt_of_le ht''le with heq | hlt
      · subst heq
        right
        have hst_a : (localState G cfg ρ a v).stopped t'' = true := by
          obtain ⟨k, hk⟩ : ∃ k, a = k + 1 := ⟨a - 1, by have := (Finset.mem_Icc.mp ha).1; omega⟩
          rw [hk, localState_succ]
          dsimp only
          have hsome' : (step2ForTarget cfg ρ (fun j u => (localState G cfg ρ j u).dead)
              (fun j u => (localState G cfg ρ (j - 1) u).pShift) (k + 1) t''
              ((localState G cfg ρ k v).relNbrs t'')
              ((localState G cfg ρ k v).stopped t'')).2.2 = some r := by
            simpa [hk] using hsome
          rw [step2ForTarget_eq] at hsome' ⊢
          have hrange : k + 1 ≤ t'' ∧ t'' ≤ cfg.rounds := ⟨by omega, htT⟩
          simp only [hrange, and_self, ↓reduceIte] at hsome' ⊢
          exact (refineStep2ForRound_some_spec cfg ρ _ _ hsome').2.2.1
        exact stopped_mono G cfg ρ (Finset.mem_Icc.mp ha).2 v t'' hst_a
      · left; right
        exact ⟨a, ha, t'', Finset.mem_Icc.mpr ⟨ht''.1, le_min (by omega) (by omega)⟩, r, hsome, h1,
          h2⟩
  · rintro ((⟨_, _, t'', ht'', hcond⟩ | ⟨a, ha, t'', ht'', r, hsome, h1, h2⟩) | hown)
    · left
      rw [initSleeping_eq_true_iff]
      exact ⟨ht1, htT, t'', Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht'').1,
        by have := (Finset.mem_Icc.mp ht'').2; omega⟩, hcond⟩
    · right
      exact ⟨a, ha, t'', Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht'').1,
        le_min (by have := (Finset.mem_Icc.mp ht'').2.trans (min_le_left _ _); omega)
          (by have := (Finset.mem_Icc.mp ht'').2.trans (min_le_right _ _); exact this)⟩,
        r, hsome, h1, h2⟩
    · exact (sleeping_eq_true_iff G cfg ρ (t - 1) v t).mp
        (sleeping_of_stopped G cfg ρ (t - 1) v t hown)

/-- `PreSleeping G cfg ρ t v` depends only on rounds `1 .. t - 1`. -/
theorem preSleeping_iff_of_rand_agree {ρ₁ ρ₂ : RandTape V cfg} {t : ℕ}
    (hagree : ∀ u : V, ∀ s : ℕ, 1 ≤ s → s ≤ t - 1 → randVal ρ₁ u s = randVal ρ₂ u s) (v : V) :
    PreSleeping G cfg ρ₁ t v ↔ PreSleeping G cfg ρ₂ t v := by
  have hst := localState_eq_of_rand_agree G cfg hagree
  have hinit : ∀ t'' ≤ t - 1, initRelNbrs G cfg ρ₁ v t'' = initRelNbrs G cfg ρ₂ v t'' := by
    intro t'' ht''
    simpa [localState_zero_relNbrs] using (hst 0 (Nat.zero_le _) v).2.2.2.2.2 t'' ht''
  unfold PreSleeping
  refine or_congr ?_ ?_
  · refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun t'' =>
      and_congr_right fun ht'' => ?_
    rw [hinit t'' (Finset.mem_Icc.mp ht'').2]
  · refine exists_congr fun a => and_congr_right fun ha => exists_congr fun t'' =>
      and_congr_right fun ht'' => exists_congr fun r => and_congr_left fun _ => ?_
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha2 := (Finset.mem_Icc.mp ha).2
    have ht''le : t'' ≤ t - 1 := (Finset.mem_Icc.mp ht'').2.trans (min_le_left _ _)
    have hstep :
        step2ForTarget cfg ρ₁ (fun j u => (localState G cfg ρ₁ j u).dead)
          (fun j u => (localState G cfg ρ₁ (j - 1) u).pShift) a t''
          ((localState G cfg ρ₁ (a - 1) v).relNbrs t'')
          ((localState G cfg ρ₁ (a - 1) v).stopped t'') =
        step2ForTarget cfg ρ₂ (fun j u => (localState G cfg ρ₂ j u).dead)
          (fun j u => (localState G cfg ρ₂ (j - 1) u).pShift) a t''
          ((localState G cfg ρ₂ (a - 1) v).relNbrs t'')
          ((localState G cfg ρ₂ (a - 1) v).stopped t'') := by
      rw [step2ForTarget_eq, step2ForTarget_eq,
        (hst (a - 1) (by omega) v).2.2.2.2.2 t'' ht''le,
        (hst (a - 1) (by omega) v).2.2.2.1 t'' ht''le]
      split_ifs with hrange
      · have hgo : ∀ (rs : List ℕ) (st : Finset V × Bool), (∀ j ∈ rs, j < a) →
            refineStep2ForRound cfg ρ₁ (fun j u => (localState G cfg ρ₁ j u).dead)
              (fun j u => (localState G cfg ρ₁ (j - 1) u).pShift) t'' rs st =
            refineStep2ForRound cfg ρ₂ (fun j u => (localState G cfg ρ₂ j u).dead)
              (fun j u => (localState G cfg ρ₂ (j - 1) u).pShift) t'' rs st := by
          intro rs
          induction rs with
          | nil =>
            intro ⟨cs, cst⟩ _
            rw [refineStep2ForRound_nil, refineStep2ForRound_nil]
          | cons j rs ihrs =>
            intro ⟨cs, cst⟩ hrs
            rw [refineStep2ForRound_cons, refineStep2ForRound_cons]
            have hja : j < a := hrs j List.mem_cons_self
            have hfilt : cs.filter (fun u =>
                (!(localState G cfg ρ₁ j u).dead &&
                  belowDyadic cfg (randVal ρ₁ u t'') (localState G cfg ρ₁ (j - 1) u).pShift
                    (t'' - j)) = true) =
              cs.filter (fun u =>
                (!(localState G cfg ρ₂ j u).dead &&
                  belowDyadic cfg (randVal ρ₂ u t'') (localState G cfg ρ₂ (j - 1) u).pShift
                    (t'' - j)) = true) := by
              refine Finset.filter_congr fun u _ => ?_
              rw [(hst j (by omega) u).1, (hst (j - 1) (by omega) u).2.1,
                hagree u t'' (by omega) ht''le]
            by_cases hcs : cst = true
            · simp [hcs]
            · simp only [hcs, Bool.false_eq_true, ↓reduceIte]
              rw [hfilt]
              split_ifs
              · rfl
              · exact ihrs _ fun j' hj' => hrs j' (List.mem_cons_of_mem _ hj')
        exact hgo _ _ fun j hj => (mem_step2Range.mp hj).2.1
      · rfl
    rw [hstep]

/-- Monotonicity of `N_t(v)` and `ownSleeping t v` in the round-`t` randomness `ρ_t(Γ(v))` (when
rounds `< t` are fixed): increasing `ρ_t(u)` for `u ∈ Γ(v)` can only shrink `N_t(v)` and turn
`ownSleeping t v` from `true` to `false`. -/
theorem ownSleeping_antitone_in_round {ρ₁ ρ₂ : RandTape V cfg} {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ cfg.rounds) (v : V)
    (hprev : ∀ u : V, ∀ s : ℕ, 1 ≤ s → s ≤ t - 1 → randVal ρ₁ u s = randVal ρ₂ u s)
    (hle : ∀ u ∈ G.neighborFinset v, randVal ρ₁ u t ≤ randVal ρ₂ u t) :
    ∀ k ≤ t - 1,
      ((localState G cfg ρ₂ k v).stopped t = false →
        (localState G cfg ρ₁ k v).stopped t = false →
        (localState G cfg ρ₂ k v).relNbrs t ⊆ (localState G cfg ρ₁ k v).relNbrs t) ∧
      ((localState G cfg ρ₁ k v).stopped t = false →
        (localState G cfg ρ₂ k v).stopped t = false) := by
  have hst := localState_eq_of_rand_agree G cfg hprev
  have hinit_sub : initRelNbrs G cfg ρ₂ v t ⊆ initRelNbrs G cfg ρ₁ v t := by
    intro u hu
    rw [mem_initRelNbrs] at hu ⊢
    refine ⟨hu.1, hu.2.1, hu.2.2.1, lt_of_le_of_lt ?_ hu.2.2.2⟩
    exact hle u ((G.mem_neighborFinset v u).mpr hu.2.2.1)
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ _ => by simpa [localState_zero_relNbrs] using hinit_sub, ?_⟩
    intro h1
    rw [localState_zero_stopped] at h1 ⊢
    cases h2 : initStopped G cfg ρ₂ v t
    · rfl
    · exfalso
      rw [initStopped_eq_true_iff] at h2
      have hgt : 2 ^ (5 * (t - 1)) + cfg.threshK < (initRelNbrs G cfg ρ₁ v t).card :=
        h2.2.2.trans_le (Finset.card_le_card hinit_sub)
      have ht1' := (initStopped_eq_true_iff G cfg ρ₁ v t).mpr ⟨ht1, htT, hgt⟩
      rw [h1] at ht1'
      cases ht1'
  | succ k ih =>
    intro hk
    obtain ⟨ih_sub, ih_stop⟩ := ih (by omega)
    have hgo : ∀ (rs : List ℕ) (cs₁ cs₂ : Finset V),
        (∀ r ∈ rs, r ≤ k) → cs₂ ⊆ cs₁ → cs₁ ⊆ G.neighborFinset v →
        (refineStep2ForRound cfg ρ₁ (fun r u => (localState G cfg ρ₁ r u).dead)
          (fun r u => (localState G cfg ρ₁ (r - 1) u).pShift) t rs (cs₁, false)).2.1 = false →
        (refineStep2ForRound cfg ρ₂ (fun r u => (localState G cfg ρ₂ r u).dead)
          (fun r u => (localState G cfg ρ₂ (r - 1) u).pShift) t rs (cs₂, false)).2.1 = false ∧
        (refineStep2ForRound cfg ρ₂ (fun r u => (localState G cfg ρ₂ r u).dead)
          (fun r u => (localState G cfg ρ₂ (r - 1) u).pShift) t rs (cs₂, false)).1 ⊆
        (refineStep2ForRound cfg ρ₁ (fun r u => (localState G cfg ρ₁ r u).dead)
          (fun r u => (localState G cfg ρ₁ (r - 1) u).pShift) t rs (cs₁, false)).1 := by
      intro rs
      induction rs with
      | nil =>
        intro cs₁ cs₂ _ hsub _ _
        rw [refineStep2ForRound_nil, refineStep2ForRound_nil]
        exact ⟨rfl, hsub⟩
      | cons r rs ihrs =>
        intro cs₁ cs₂ hrs hsub hnbr hnot1
        rw [refineStep2ForRound_cons] at hnot1
        rw [refineStep2ForRound_cons, refineStep2ForRound_cons]
        dsimp only at hnot1 ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hnot1 ⊢
        have hrk : r ≤ k := hrs r List.mem_cons_self
        have hfilt_sub :
            cs₂.filter (fun u =>
              (!(localState G cfg ρ₂ r u).dead &&
                belowDyadic cfg (randVal ρ₂ u t) (localState G cfg ρ₂ (r - 1) u).pShift
                  (t - r)) = true) ⊆
            cs₁.filter (fun u =>
              (!(localState G cfg ρ₁ r u).dead &&
                belowDyadic cfg (randVal ρ₁ u t) (localState G cfg ρ₁ (r - 1) u).pShift
                  (t - r)) = true) := by
          intro u hu
          rw [Finset.mem_filter] at hu ⊢
          refine ⟨hsub hu.1, ?_⟩
          simp only [Bool.and_eq_true, Bool.not_eq_true', belowDyadic_eq_true_iff] at hu ⊢
          rw [(hst r (by omega) u).1, (hst (r - 1) (by omega) u).2.1]
          exact ⟨hu.2.1, lt_of_le_of_lt (hle u (hnbr (hsub hu.1))) hu.2.2⟩
        by_cases hcard1 :
            2 ^ (5 * (t - r)) + cfg.threshK <
              (cs₁.filter (fun u =>
                (!(localState G cfg ρ₁ r u).dead &&
                  belowDyadic cfg (randVal ρ₁ u t) (localState G cfg ρ₁ (r - 1) u).pShift
                    (t - r)) = true)).card
        · simp only [hcard1, ↓reduceIte] at hnot1
          cases hnot1
        · have hcard2 :
              ¬ (2 ^ (5 * (t - r)) + cfg.threshK <
                (cs₂.filter (fun u =>
                  (!(localState G cfg ρ₂ r u).dead &&
                    belowDyadic cfg (randVal ρ₂ u t) (localState G cfg ρ₂ (r - 1) u).pShift
                      (t - r)) = true)).card) := by
            have := Finset.card_le_card hfilt_sub
            omega
          simp only [hcard1, hcard2, ↓reduceIte] at hnot1 ⊢
          exact ihrs _ _ (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr'))
            hfilt_sub ((Finset.filter_subset _ _).trans hnbr) hnot1
    have hmain : (localState G cfg ρ₁ (k + 1) v).stopped t = false →
        (localState G cfg ρ₂ (k + 1) v).stopped t = false ∧
        (localState G cfg ρ₂ (k + 1) v).relNbrs t ⊆ (localState G cfg ρ₁ (k + 1) v).relNbrs t := by
      intro h1
      have hp1 : (localState G cfg ρ₁ k v).stopped t = false := by
        cases h : (localState G cfg ρ₁ k v).stopped t
        · rfl
        · exfalso
          have h' := stopped_mono G cfg ρ₁ (Nat.le_succ k) v t h
          rw [h1] at h'
          cases h'
      have hp2 : (localState G cfg ρ₂ k v).stopped t = false := ih_stop hp1
      have hsubk : (localState G cfg ρ₂ k v).relNbrs t ⊆ (localState G cfg ρ₁ k v).relNbrs t :=
        ih_sub hp2 hp1
      rw [localState_succ] at h1
      rw [localState_succ, localState_succ]
      dsimp only at h1 ⊢
      rw [step2ForTarget_eq] at h1
      rw [step2ForTarget_eq, step2ForTarget_eq]
      have hrange : k + 1 ≤ t ∧ t ≤ cfg.rounds := ⟨by omega, htT⟩
      simp only [hrange, and_self, ↓reduceIte, hp1, hp2] at h1 ⊢
      exact hgo (step2Range (k + 1) t) _ _
        (fun r hr => by have := (mem_step2Range.mp hr).2.1; omega)
        hsubk (relNbrs_subset_neighborFinset G cfg ρ₁ k v t) h1
    exact ⟨fun _ h1 => (hmain h1).2, fun h1 => (hmain h1).1⟩

/-- Corollary: `ownSleeping G cfg ρ t v = false` is monotone increasing in `ρ_t(Γ(v))`. -/
theorem ownSleeping_false_mono_in_round {ρ₁ ρ₂ : RandTape V cfg} {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ cfg.rounds) (v : V)
    (hprev : ∀ u : V, ∀ s : ℕ, 1 ≤ s → s ≤ t - 1 → randVal ρ₁ u s = randVal ρ₂ u s)
    (hle : ∀ u ∈ G.neighborFinset v, randVal ρ₁ u t ≤ randVal ρ₂ u t)
    (h1 : ownSleeping G cfg ρ₁ t v = false) :
    ownSleeping G cfg ρ₂ t v = false :=
  (ownSleeping_antitone_in_round G cfg ht1 htT v hprev hle (t - 1) le_rfl).2 h1

/-- Corollary: `ownSleeping G cfg ρ t v` depends only on rounds `< t` and `ρ_t(Γ(v))`. -/
theorem ownSleeping_eq_of_nbr_rand_agree {ρ₁ ρ₂ : RandTape V cfg} {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ cfg.rounds) (v : V)
    (hprev : ∀ u : V, ∀ s : ℕ, 1 ≤ s → s ≤ t - 1 → randVal ρ₁ u s = randVal ρ₂ u s)
    (hnbr : ∀ u ∈ G.neighborFinset v, randVal ρ₁ u t = randVal ρ₂ u t) :
    ownSleeping G cfg ρ₁ t v = ownSleeping G cfg ρ₂ t v := by
  cases h1 : ownSleeping G cfg ρ₁ t v
  · exact (ownSleeping_false_mono_in_round G cfg ht1 htT v hprev
      (fun u hu => (hnbr u hu).le) h1).symm
  · cases h2 : ownSleeping G cfg ρ₂ t v
    · exfalso
      have h1' := ownSleeping_false_mono_in_round G cfg ht1 htT v
        (fun u s hs1 hs2 => (hprev u s hs1 hs2).symm)
        (fun u hu => (hnbr u hu).ge) h2
      rw [h1] at h1'
      cases h1'
    · rfl

end BasicInvariants

/-! ### Counterexample to Claim 2.2 under Literal `[t, t + z]` Initialization Sleeping -/

section LiteralInitSleepingCounterexample

/-- Literal initialization sleeping predicate (`[t, t + z]` without `2 * t - 1` extension). -/
def initSleepingLiteral {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) (s : ℕ) : Bool :=
  if 1 ≤ s ∧ s ≤ cfg.rounds then
    decide ((Finset.Icc 1 s).filter (fun t =>
      2 ^ (5 * (s - 1)) + cfg.threshK < (initRelNbrs G cfg ρ v t).card)).Nonempty
  else false

theorem initSleepingLiteral_eq_true_iff_exists_z {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) (s : ℕ) :
    initSleepingLiteral G cfg ρ v s = true ↔ 1 ≤ s ∧ s ≤ cfg.rounds ∧
      ∃ t ∈ Finset.Icc 1 s, ∃ z : ℕ,
        2 ^ (5 * (t + z - 1)) + cfg.threshK < (initRelNbrs G cfg ρ v t).card ∧
          t ≤ s ∧ s ≤ t + z := by
  unfold initSleepingLiteral
  split_ifs with hs
  · simp only [decide_eq_true_eq, Finset.filter_nonempty_iff, Finset.mem_Icc, hs, true_and]
    exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, s - t, by rwa [show t + (s - t) - 1 = s - 1 by omega],
        ht.2, by omega⟩,
      fun ⟨t, ht, z, h, _, _⟩ => ⟨t, ht, lt_of_le_of_lt (Nat.add_le_add_right
        (Nat.pow_le_pow_right (by decide) (by omega)) _) h⟩⟩
  · simp only [false_iff, not_and]; exact fun h1 h2 => absurd ⟨h1, h2⟩ hs

/-- Initial node state using literal `[t, t + z]` initialization sleeping. -/
def initNodeStateLiteral {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) : NodeState V where
  relNbrs := initRelNbrs G cfg ρ v
  stopped := initStopped G cfg ρ v
  sleeping := initSleepingLiteral G cfg ρ v
  dead := false
  joinedAt := fun _ => false
  pShift := cfg.initShift

/-- Round-by-round state history under literal `[t, t + z]` initialization sleeping. -/
def localHistLiteral {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) : (t : ℕ) → (ℕ → V → NodeState V)
  | 0 => fun _ v => initNodeStateLiteral G cfg ρ v
  | t + 1 =>
    let prev := localHistLiteral G cfg ρ t
    let rCur := t + 1
    fun s v =>
      if s ≤ t then prev s v
      else
        let stPrev := prev t v
        let d1 := deadAfterStep1 prev rCur v
        let deadAt := fun r u => (prev r u).dead
        let pShiftAt := fun r u => (prev (r - 1) u).pShift
        let slp := stPrev.sleeping rCur
        let mkSelf := !stPrev.dead && belowDyadic cfg (randVal ρ v rCur) stPrev.pShift 0
        let anyNbrMk :=
          decide (∃ w ∈ stPrev.relNbrs rCur, markedInRound cfg ρ prev rCur w = true)
        let joinedNow := !d1 && !slp && mkSelf && !anyNbrMk
        { relNbrs := fun t'' => (step2ForTarget cfg ρ deadAt pShiftAt rCur t''
            (stPrev.relNbrs t'') (stPrev.stopped t'')).1
          stopped := fun t'' => (step2ForTarget cfg ρ deadAt pShiftAt rCur t''
            (stPrev.relNbrs t'') (stPrev.stopped t'')).2.1
          sleeping := fun s' => stPrev.sleeping s' ||
            step2NewSleep cfg ρ deadAt pShiftAt rCur stPrev.relNbrs stPrev.stopped s'
          dead := d1 || joinedNow
          joinedAt := fun r => if r = rCur then joinedNow else stPrev.joinedAt r
          pShift := if slp ∨ anyNbrMk then stPrev.pShift + 1 else max (stPrev.pShift - 1) 1 }

/-- Vertex state at round `t` under literal `[t, t + z]` initialization sleeping. -/
def localStateLiteral {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) (t : ℕ) (v : V) : NodeState V :=
  localHistLiteral G cfg ρ t t v

private theorem localStateLiteral_succ_fields {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) (k : ℕ) (v : V) (s t'' : ℕ) :
    let d := fun r u => (localHistLiteral G cfg ρ k r u).dead
    let p := fun r u => (localHistLiteral G cfg ρ k (r - 1) u).pShift
    let st := localStateLiteral G cfg ρ k v
    (localStateLiteral G cfg ρ (k + 1) v).relNbrs t'' =
      (step2ForTarget cfg ρ d p (k + 1) t'' (st.relNbrs t'') (st.stopped t'')).1 ∧
    (localStateLiteral G cfg ρ (k + 1) v).stopped t'' =
      (step2ForTarget cfg ρ d p (k + 1) t'' (st.relNbrs t'') (st.stopped t'')).2.1 ∧
    (localStateLiteral G cfg ρ (k + 1) v).sleeping s =
      (st.sleeping s || step2NewSleep cfg ρ d p (k + 1) st.relNbrs st.stopped s) := by
  simp [localStateLiteral, localHistLiteral, show ¬ (k + 1 ≤ k) by omega]

/-- Messages read in round `t` from round `t'` under literal `[t, t + z]` initialization sleep. -/
def messagesReadFromRoundLiteral {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) (t t' : ℕ) (v : V) : ℕ :=
  (if (localStateLiteral G cfg ρ (t - 1) v).sleeping t then 0
    else ((localStateLiteral G cfg ρ (t - 1) v).relNbrs t').card) +
  ∑ t'' ∈ (Finset.Icc t cfg.rounds).filter (fun t'' =>
      t' ∈ step2Range t t'' ∧ (localStateLiteral G cfg ρ (t - 1) v).stopped t'' = false),
    ((localStateLiteral G cfg ρ (t - 1) v).relNbrs t'').card

private theorem refineStep2ForRound_empty_snd {V : Type*} (cfg : LocalConfig) (ρ : RandTape V cfg)
    (deadAt : ℕ → V → Bool) (pShiftAt : ℕ → V → ℕ) (t'' : ℕ) :
    ∀ rs : List ℕ,
      (refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (∅, false)).1 = ∅ ∧
      (refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (∅, false)).2.2 = none
  | [] => ⟨by rw [refineStep2ForRound_nil], by rw [refineStep2ForRound_nil]⟩
  | r :: rs => by
    rw [refineStep2ForRound_cons]
    have hfilt : (∅ : Finset V).filter (fun u => (!deadAt r u &&
        belowDyadic cfg (randVal ρ u t'') (pShiftAt r u) (t'' - r)) = true) = ∅ :=
      Finset.filter_empty _
    have hcard : ¬ (2 ^ (5 * (t'' - r)) + cfg.threshK < (∅ : Finset V).card) := by simp
    simp only [Bool.false_eq_true, ↓reduceIte, hfilt, hcard]
    exact refineStep2ForRound_empty_snd cfg ρ deadAt pShiftAt t'' rs

private theorem refineStep2ForRound_true_snd {V : Type*} (cfg : LocalConfig) (ρ : RandTape V cfg)
    (deadAt : ℕ → V → Bool) (pShiftAt : ℕ → V → ℕ) (t'' : ℕ) (cs : Finset V) :
    ∀ rs : List ℕ,
      (refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (cs, true)).1 = cs ∧
      (refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (cs, true)).2.1 = true ∧
      (refineStep2ForRound cfg ρ deadAt pShiftAt t'' rs (cs, true)).2.2 = none
  | [] => ⟨by rw [refineStep2ForRound_nil], by rw [refineStep2ForRound_nil],
      by rw [refineStep2ForRound_nil]⟩
  | _ :: _ => by rw [refineStep2ForRound_cons]; simp

/-- **Counterexample to Claim 2.2 under literal `[t, t + z]` (`main.tex:273`)**. -/
theorem claim_2_2_counterexample_literal_initSleeping (R : ℕ) (hR : 12 ≤ R) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V),
      (∀ u, G.degree u ≤ cfg.maxDeg) ∧ 220 ≤ cfg.threshK ∧ cfg.rounds = R ∧
      2 ^ (25 * (12 - 11 + 1)) + cfg.threshK * (12 - 11) <
        messagesReadFromRoundLiteral G cfg ρ 12 11 v := by
  let N : ℕ := 2 ^ 55 + 220
  let V := Fin (N + 1)
  let v0 : V := ⟨0, Nat.succ_pos N⟩
  let G : SimpleGraph V :=
    { Adj := fun u w => (u = v0 ∧ w ≠ v0) ∨ (w = v0 ∧ u ≠ v0)
      symm := ⟨fun _ _ h => by rcases h with h | h <;> [exact Or.inr h; exact Or.inl h]⟩
      loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩ }
  let cfg : LocalConfig := ⟨N, 220, R⟩
  have hmd : cfg.maxDeg = N := rfl
  have htk : cfg.threshK = 220 := rfl
  have hcr : cfg.rounds = R := rfl
  have h12_lt_init : 12 < cfg.initShift := by
    rw [cfg.initShift_eq, hmd]
    exact Nat.lt_succ_of_lt ((Nat.lt_clog_iff_pow_lt (by decide)).mpr (by norm_num [N]))
  have hpow_lt : ∀ s ≤ 12,
      2 ^ (cfg.precBits - cfg.initShift + (s - 1)) < 2 ^ cfg.precBits - 1 := fun s hs => by
    have hpb := cfg.precBits_eq
    have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (show cfg.precBits - cfg.initShift + (s - 1) ≤ cfg.precBits - 2 by omega)
    have h2 : 2 ^ (cfg.precBits - 2) * 4 = 2 ^ cfg.precBits := by
      rw [← show 2 ^ 2 = 4 by rfl, ← pow_add, show cfg.precBits - 2 + 2 = cfg.precBits by omega]
    have hpos : 2 ≤ 2 ^ (cfg.precBits - 2) := Nat.le_self_pow (by omega) 2
    omega
  have hBpos : 0 < 2 ^ cfg.precBits := Nat.two_pow_pos _
  let ρ : RandTape V cfg := fun _ r =>
    if r.val + 1 = 11 then ⟨0, hBpos⟩ else ⟨2 ^ cfg.precBits - 1, Nat.sub_lt hBpos (by decide)⟩
  have hrand_11 : ∀ u : V, randVal ρ u 11 = 0 := fun u => by
    rw [randVal_eq_of_mem ρ u (by omega) (by omega)]; simp [ρ]
  have hrand_ne : ∀ u : V, ∀ s, 1 ≤ s → s ≤ 12 → s ≠ 11 →
      randVal ρ u s = 2 ^ cfg.precBits - 1 := fun u s hs1 hs12 hne => by
    rw [randVal_eq_of_mem ρ u hs1 (by omega)]; simp [ρ, hne]
  have hdeg : ∀ u : V, G.degree u ≤ cfg.maxDeg := fun u => by
    rw [← G.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun w hw =>
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u w).mp hw).ne.symm, Finset.mem_univ _⟩
    exact (Finset.card_le_card hsub).trans (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]; exact le_rfl)
  have hnbr0 : G.neighborFinset v0 = Finset.univ.erase v0 := by
    ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    dsimp only [G]
    exact ⟨fun h => by rcases h with ⟨_, h2⟩ | ⟨rfl, h2⟩ <;> exact h2, fun h => Or.inl ⟨rfl, h⟩⟩
  have hnbr0_card : (G.neighborFinset v0).card = N := by
    rw [hnbr0, Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_fin]; omega
  have hinit11 : initRelNbrs G cfg ρ v0 11 = G.neighborFinset v0 := by
    ext u; rw [mem_initRelNbrs, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2.2.1, fun h => ⟨by omega, by omega, h,
      by rw [hrand_11 u]; exact Nat.two_pow_pos _⟩⟩
  have hinit_ne : ∀ s, s ≤ 12 → s ≠ 11 → initRelNbrs G cfg ρ v0 s = ∅ := fun s hs hne => by
    ext u; rw [mem_initRelNbrs]; simp only [Finset.notMem_empty, iff_false]
    rintro ⟨hs1, _, _, hlt⟩; rw [hrand_ne u s hs1 hs hne] at hlt
    exact absurd hlt (Nat.not_lt_of_ge (hpow_lt s hs).le)
  have hstop11_0 : (localStateLiteral G cfg ρ 0 v0).stopped 11 = true := by
    change initStopped G cfg ρ v0 11 = true
    rw [initStopped_eq_true_iff, hinit11, hnbr0_card]
    exact ⟨by omega, by omega, by norm_num [N, htk]⟩
  have hslp12_0 : (localStateLiteral G cfg ρ 0 v0).sleeping 12 = false := by
    change initSleepingLiteral G cfg ρ v0 12 = false
    rw [← Bool.not_eq_true, initSleepingLiteral_eq_true_iff_exists_z]
    rintro ⟨_, _, t, ht, z, hgt, _, _⟩; rw [Finset.mem_Icc] at ht
    by_cases ht11 : t = 11
    · subst ht11; rw [hinit11, hnbr0_card] at hgt
      have : 2 ^ 55 + 220 ≤ 2 ^ (5 * (11 + z - 1)) + 220 :=
        Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) _
      rw [htk] at hgt; dsimp [N] at hgt; omega
    · rw [hinit_ne t (by omega) ht11] at hgt; simp at hgt
  have hinv : ∀ k ≤ 11, (localStateLiteral G cfg ρ k v0).relNbrs 11 = G.neighborFinset v0 ∧
      (localStateLiteral G cfg ρ k v0).stopped 11 = true ∧
      (localStateLiteral G cfg ρ k v0).sleeping 12 = false ∧
      (∀ t'', t'' ≤ 12 → t'' ≠ 11 → (localStateLiteral G cfg ρ k v0).relNbrs t'' = ∅) := by
    intro k hk; induction k with
    | zero =>
      exact ⟨by change initRelNbrs G cfg ρ v0 11 = _; exact hinit11, hstop11_0, hslp12_0,
        fun t'' ht'' hne => by change initRelNbrs G cfg ρ v0 t'' = _; exact hinit_ne t'' ht'' hne⟩
    | succ k ih =>
      obtain ⟨ih_r11, ih_s11, ih_slp, ih_ne⟩ := ih (by omega)
      have h11 : (step2ForTarget cfg ρ (fun r u => (localHistLiteral G cfg ρ k r u).dead)
          (fun r u => (localHistLiteral G cfg ρ k (r - 1) u).pShift) (k + 1) 11
          ((localStateLiteral G cfg ρ k v0).relNbrs 11)
          ((localStateLiteral G cfg ρ k v0).stopped 11)) = (G.neighborFinset v0, true, none) := by
        rw [step2ForTarget_eq, ih_r11, ih_s11]; split_ifs
        · exact Prod.ext (refineStep2ForRound_true_snd _ _ _ _ _ _ _).1
            (Prod.ext (refineStep2ForRound_true_snd _ _ _ _ _ _ _).2.1
              (refineStep2ForRound_true_snd _ _ _ _ _ _ _).2.2)
        · rfl
      have hnone : ∀ t'' ≤ 12, (step2ForTarget cfg ρ
          (fun r u => (localHistLiteral G cfg ρ k r u).dead)
          (fun r u => (localHistLiteral G cfg ρ k (r - 1) u).pShift) (k + 1) t''
          ((localStateLiteral G cfg ρ k v0).relNbrs t'')
          ((localStateLiteral G cfg ρ k v0).stopped t'')).2.2 = none := fun t'' ht'' => by
        by_cases ht11 : t'' = 11
        · subst ht11; rw [h11]
        · rw [step2ForTarget_eq, ih_ne t'' ht'' ht11]; split_ifs
          · cases (localStateLiteral G cfg ρ k v0).stopped t''
            · exact (refineStep2ForRound_empty_snd _ _ _ _ _ _).2
            · exact (refineStep2ForRound_true_snd _ _ _ _ _ _ _).2.2
          · rfl
      have hnewslp : step2NewSleep cfg ρ (fun r u => (localHistLiteral G cfg ρ k r u).dead)
          (fun r u => (localHistLiteral G cfg ρ k (r - 1) u).pShift) (k + 1)
          (localStateLiteral G cfg ρ k v0).relNbrs
          (localStateLiteral G cfg ρ k v0).stopped 12 = false := by
        rw [← Bool.not_eq_true, step2NewSleep_eq_true_iff]
        rintro ⟨t'', ht'', r, hsome, _, _⟩
        rw [hnone t'' ((Finset.mem_Icc.mp ht'').2.trans (min_le_left _ _))] at hsome; cases hsome
      have hf11 := localStateLiteral_succ_fields G cfg ρ k v0 12 11
      refine ⟨by rw [hf11.1, h11], by rw [hf11.2.1, h11],
        by rw [hf11.2.2, ih_slp, hnewslp]; rfl, fun t'' ht'' hne => ?_⟩
      rw [(localStateLiteral_succ_fields G cfg ρ k v0 12 t'').1, step2ForTarget_eq,
        ih_ne t'' ht'' hne]; split_ifs
      · cases (localStateLiteral G cfg ρ k v0).stopped t''
        · exact (refineStep2ForRound_empty_snd _ _ _ _ _ _).1
        · exact (refineStep2ForRound_true_snd _ _ _ _ _ _ _).1
      · rfl
  obtain ⟨hr11, _, hslp12, _⟩ := hinv 11 le_rfl
  refine ⟨V, inferInstance, G, inferInstance, cfg, ρ, v0, hdeg, le_rfl, rfl, ?_⟩
  unfold messagesReadFromRoundLiteral
  simp only [show (12 : ℕ) - 1 = 11 by rfl, hslp12, Bool.false_eq_true, ↓reduceIte,
    hr11, hnbr0_card]
  have hge : 2 ^ (25 * (12 - 11 + 1)) + cfg.threshK * (12 - 11) < N := by norm_num [N, htk]
  omega
attribute [nolint defsWithUnderscore] initSleepingLiteral initNodeStateLiteral localHistLiteral
  localStateLiteral messagesReadFromRoundLiteral
end LiteralInitSleepingCounterexample
end Papers.arxiv_2210_01104
