module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majed Haddad, Piotr Wiecek, Oussama
   Habachi, Samir M. Perlaza, Shahid M. Shah, "FEAT: Fair Coordinated Iterative Water-Filling
   Algorithm", arXiv:2206.10211 (v1), https://arxiv.org/abs/2206.10211. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized Channel Gains and Phase A Bisection of FEAT

Formalization of normalized channel gains $\rho_n^k$, the single-round assignment quality metric
$\alpha(\nu)$, and Phase A threshold slot assignment and bisection search of Algorithm 1 (`FEAT`)
from `arXiv:2206.10211v1`.

## Main declarations

- `Papers.«arxiv-2206.10211».normGain`: normalized channel gain
  $\rho_n^k = g_n^k / \max_{l \le K} g_n^l$.
- `Papers.«arxiv-2206.10211».assignmentRatio`: single-round carrier assignment quality
  $\alpha(\nu) = \min_{n \le N} g_n^{\nu(n)} / \max_{l \le K} g_n^l$.
- `Papers.«arxiv-2206.10211».goodCarrierCount`: number of available carriers $k \in \mathrm{avail}$
  with $\rho_u^k \ge \alpha$.
- `Papers.«arxiv-2206.10211».featTryThreshold`: Phase A Step A.2 greedy threshold slot assignment.
- `Papers.«arxiv-2206.10211».featBisectionSteps`, `Papers.«arxiv-2206.10211».featBisection`:
  Phase A bisection search over $\alpha \in [0, 1]$ with tolerance $\delta > 0$.
- `Papers.«arxiv-2206.10211».featTryThreshold_rank_guarantee`,
  `Papers.«arxiv-2206.10211».featBisection_steps_le`,
  `Papers.«arxiv-2206.10211».featBisection_invariant`,
  `Papers.«arxiv-2206.10211».featBisection_lo_pos`: rank-guarantee, logarithmic step bound,
  structural invariant, and strict positivity of the guaranteed threshold.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2206.10211v1`):
- Section 5 (`arxiv.tex:298–300`): `normGain`, `assignmentRatio`.
- Algorithm 1 Phase A (`arxiv.tex:308–316`): `goodCarrierCount`, `featTryThreshold`,
  `featBisectionSteps`, `featBisection`.
-/

public section

namespace Papers.arxiv_2206_10211

section NormalizedGains

variable {N K : ℕ}

/-- Normalized channel gain $\rho_n^k = g_n^k / \max_{l \le K} g_n^l$. -/
noncomputable def normGain [NeZero K] (g : Fin N → Fin K → ℝ) (n : Fin N) (k : Fin K) : ℝ :=
  g n k / Finset.univ.sup' Finset.univ_nonempty (g n)

lemma normGain_def [NeZero K] (g : Fin N → Fin K → ℝ) (n : Fin N) (k : Fin K) :
    normGain g n k = g n k / Finset.univ.sup' Finset.univ_nonempty (g n) := by
  unfold normGain; rfl

/-- Single-round channel assignment benefit $\alpha(\nu) = \min_{n \le N} \rho_n^{\nu(n)}$
for a carrier assignment $\nu : \mathrm{Fin}\,N \to \mathrm{Fin}\,K$. -/
noncomputable def assignmentRatio [NeZero N] [NeZero K] (g : Fin N → Fin K → ℝ)
    (nu : Fin N → Fin K) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun n ↦ normGain g n (nu n)

lemma assignmentRatio_def [NeZero N] [NeZero K] (g : Fin N → Fin K → ℝ)
    (nu : Fin N → Fin K) :
    assignmentRatio g nu = Finset.univ.inf' Finset.univ_nonempty fun n ↦ normGain g n (nu n) := by
  unfold assignmentRatio; rfl

lemma assignmentRatio_le_normGain [NeZero N] [NeZero K] (g : Fin N → Fin K → ℝ)
    (nu : Fin N → Fin K) (n : Fin N) :
    assignmentRatio g nu ≤ normGain g n (nu n) := by
  rw [assignmentRatio_def]
  exact Finset.inf'_le _ (Finset.mem_univ n)

lemma le_assignmentRatio_iff [NeZero N] [NeZero K] {g : Fin N → Fin K → ℝ}
    {nu : Fin N → Fin K} {c : ℝ} :
    c ≤ assignmentRatio g nu ↔ ∀ n : Fin N, c ≤ normGain g n (nu n) := by
  rw [assignmentRatio_def, Finset.le_inf'_iff]
  exact ⟨fun h n ↦ h n (Finset.mem_univ n), fun h n _ ↦ h n⟩

/-- Positivity of normalized channel gains when all channel gains are strictly positive. -/
theorem normGain_pos [NeZero K] {g : Fin N → Fin K → ℝ} (hg : ∀ n k, 0 < g n k)
    (n : Fin N) (k : Fin K) : 0 < normGain g n k := by
  rw [normGain_def]
  have hsup : 0 < Finset.univ.sup' Finset.univ_nonempty (g n) :=
    lt_of_lt_of_le (hg n k) (Finset.le_sup' (g n) (Finset.mem_univ k))
  exact div_pos (hg n k) hsup

/-- Every normalized channel gain is bounded above by $1$ under positive gains. -/
theorem normGain_le_one [NeZero K] {g : Fin N → Fin K → ℝ} (hg : ∀ n k, 0 < g n k)
    (n : Fin N) (k : Fin K) : normGain g n k ≤ 1 := by
  rw [normGain_def]
  have hle : g n k ≤ Finset.univ.sup' Finset.univ_nonempty (g n) :=
    Finset.le_sup' (g n) (Finset.mem_univ k)
  have hsup : 0 < Finset.univ.sup' Finset.univ_nonempty (g n) := lt_of_lt_of_le (hg n k) hle
  exact (div_le_one hsup).mpr hle

/-- Every user achieves normalized gain $1$ on at least one carrier when some gain is positive. -/
theorem exists_normGain_eq_one [NeZero K] (g : Fin N → Fin K → ℝ) (n : Fin N)
    (hpos : ∃ k, 0 < g n k) : ∃ k, normGain g n k = 1 := by
  obtain ⟨k₀, hk₀⟩ := hpos
  obtain ⟨k, _, hsup_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (g n)
  have hgk_pos : 0 < g n k := by
    have hle : g n k₀ ≤ g n k := hsup_eq ▸ Finset.le_sup' (g n) (Finset.mem_univ k₀)
    linarith
  refine ⟨k, ?_⟩
  rw [normGain_def, hsup_eq, div_self hgk_pos.ne']

end NormalizedGains

section PhaseA

variable {N K : ℕ}

/-- Number of available carriers $k \in \mathrm{avail}$ with $\rho_u^k \ge \alpha$, equal to the
largest sorted rank $l^*$ with $\rho_u(l^*) \ge \alpha$ (`0` if none exists). -/
noncomputable def goodCarrierCount (rho : Fin N → Fin K → ℝ) (avail : Finset (Fin K))
    (alpha : ℝ) (u : Fin N) : ℕ := by
  classical
  exact (avail.filter (fun k ↦ alpha ≤ rho u k)).card

lemma goodCarrierCount_le_card (rho : Fin N → Fin K → ℝ) (avail : Finset (Fin K))
    (alpha : ℝ) (u : Fin N) :
    goodCarrierCount rho avail alpha u ≤ avail.card := by
  classical
  unfold goodCarrierCount
  exact Finset.card_filter_le _ _

lemma goodCarrierCount_le_K (rho : Fin N → Fin K → ℝ) (avail : Finset (Fin K))
    (alpha : ℝ) (u : Fin N) :
    goodCarrierCount rho avail alpha u ≤ K := by
  calc goodCarrierCount rho avail alpha u ≤ avail.card := goodCarrierCount_le_card rho avail alpha u
    _ ≤ Fintype.card (Fin K) := Finset.card_le_univ avail
    _ = K := Fintype.card_fin K

lemma goodCarrierCount_anti (rho : Fin N → Fin K → ℝ) (avail : Finset (Fin K))
    {alpha₁ alpha₂ : ℝ} (hle : alpha₁ ≤ alpha₂) (u : Fin N) :
    goodCarrierCount rho avail alpha₂ u ≤ goodCarrierCount rho avail alpha₁ u := by
  classical
  unfold goodCarrierCount
  refine Finset.card_le_card fun k hk ↦ ?_
  simp only [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, hle.trans hk.2⟩

lemma goodCarrierCount_eq_card_of_forall_le (rho : Fin N → Fin K → ℝ) (avail : Finset (Fin K))
    {alpha : ℝ} {u : Fin N} (hall : ∀ k ∈ avail, alpha ≤ rho u k) :
    goodCarrierCount rho avail alpha u = avail.card := by
  classical
  unfold goodCarrierCount
  rw [Finset.filter_true_of_mem hall]

theorem goodCarrierCount_le_card_of_subset (rho : Fin N → Fin K → ℝ)
    {avail₀ avail : Finset (Fin K)} {alpha : ℝ} {u : Fin N}
    (h : ∀ k ∈ avail₀, alpha ≤ rho u k → k ∉ avail) :
    goodCarrierCount rho avail₀ alpha u ≤ (avail₀ \ avail).card := by
  classical
  unfold goodCarrierCount
  refine Finset.card_le_card fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_sdiff] at hk ⊢
  exact ⟨hk.1, h k hk.1 hk.2⟩

private def findEmptySlot {N K : ℕ} (slots : Fin K → Option (Fin N)) : ℕ → Option (Fin K)
  | 0 => none
  | m + 1 =>
    if h : m < K then
      if slots ⟨m, h⟩ = none then some ⟨m, h⟩
      else findEmptySlot slots m
    else
      findEmptySlot slots m

private lemma findEmptySlot_spec {N K : ℕ} {slots : Fin K → Option (Fin N)}
    {bound : ℕ} {s : Fin K} (hfind : findEmptySlot slots bound = some s) :
    s.val < bound ∧ slots s = none := by
  induction bound with
  | zero => simp [findEmptySlot] at hfind
  | succ m ih =>
    simp only [findEmptySlot] at hfind
    split_ifs at hfind with hm hnone
    · cases hfind
      exact ⟨Nat.lt_succ_self m, hnone⟩
    · obtain ⟨hlt, hslot⟩ := ih hfind
      exact ⟨Nat.lt_succ_of_lt hlt, hslot⟩
    · obtain ⟨hlt, hslot⟩ := ih hfind
      exact ⟨Nat.lt_succ_of_lt hlt, hslot⟩

private lemma findEmptySlot_isSome {N K : ℕ} {slots : Fin K → Option (Fin N)}
    {bound : ℕ} (hex : ∃ s : Fin K, s.val < bound ∧ slots s = none) :
    (findEmptySlot slots bound).isSome := by
  induction bound with
  | zero =>
    obtain ⟨_, hlt, _⟩ := hex
    omega
  | succ m ih =>
    simp only [findEmptySlot]
    split_ifs with hm hnone
    · rfl
    · refine ih ?_
      obtain ⟨s, hlt, hslot⟩ := hex
      refine ⟨s, ?_, hslot⟩
      have hne : s.val ≠ m := by
        intro heq
        have hs : s = ⟨m, hm⟩ := Fin.ext heq
        rw [hs] at hslot
        exact hnone hslot
      omega
    · refine ih ?_
      obtain ⟨s, hlt, hslot⟩ := hex
      exact ⟨s, by omega, hslot⟩

private noncomputable def assignSlots {N K : ℕ} (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (alpha : ℝ) :
    List (Fin N) → (Fin K → Option (Fin N)) → Option (Fin K → Option (Fin N))
  | [], slots => some slots
  | u :: us, slots =>
    match findEmptySlot slots (goodCarrierCount rho avail alpha u) with
    | none => none
    | some s => assignSlots rho avail alpha us (Function.update slots s (some u))

/-- Phase A Step A.2 threshold feasibility test: greedily assigns each user $u \in \pi^*$ to the
largest unoccupied slot $l \le \mathrm{goodCarrierCount}(\rho, \mathrm{avail}, \alpha, u)$,
returning the compacted ordering with empty slots removed, or `none` if some user has no valid
slot. -/
noncomputable def featTryThreshold (K : ℕ) (rho : Fin N → Fin K → ℝ) (avail : Finset (Fin K))
    (piStar : List (Fin N)) (alpha : ℝ) : Option (List (Fin N)) :=
  (assignSlots rho avail alpha piStar (fun _ ↦ none)).map
    fun slots ↦ (List.finRange K).filterMap slots

private lemma filterMap_update_perm {α β : Type*} [DecidableEq α] :
    ∀ (l : List α) (_ : l.Nodup) (f : α → Option β) (s : α),
      s ∈ l → f s = none → ∀ u : β,
      (l.filterMap (Function.update f s (some u))).Perm (u :: l.filterMap f)
  | [], _, _, _, hs, _, _ => by simp at hs
  | a :: as, hnodup, f, s, hs, hnone, u => by
    rw [List.nodup_cons] at hnodup
    rcases eq_or_ne a s with rfl | hne
    · have hcongr : as.filterMap (Function.update f a (some u)) = as.filterMap f := by
        refine List.filterMap_congr fun x hx ↦ ?_
        have hxa : x ≠ a := fun h ↦ hnodup.1 (h ▸ hx)
        simp [Function.update_of_ne hxa]
      simp [hnone, hcongr]
    · have hs' : s ∈ as := (List.mem_cons.mp hs).resolve_left hne.symm
      have ih := filterMap_update_perm as hnodup.2 f s hs' hnone u
      simp only [List.filterMap_cons, Function.update_of_ne hne]
      cases hfa : f a with
      | none => exact ih
      | some v =>
        exact (ih.cons v).trans (List.Perm.swap u v (as.filterMap f))

private lemma assignSlots_perm {N K : ℕ} (rho : Fin N → Fin K → ℝ) (avail : Finset (Fin K))
    (alpha : ℝ) :
    ∀ (us : List (Fin N)) (slots₀ slots₁ : Fin K → Option (Fin N)),
      assignSlots rho avail alpha us slots₀ = some slots₁ →
      ((List.finRange K).filterMap slots₁).Perm (us ++ (List.finRange K).filterMap slots₀)
  | [], slots₀, slots₁, h => by
    simp only [assignSlots, Option.some.injEq] at h
    subst h
    simp
  | u :: us, slots₀, slots₁, h => by
    simp only [assignSlots] at h
    cases hfind : findEmptySlot slots₀ (goodCarrierCount rho avail alpha u) with
    | none => simp [hfind] at h
    | some s =>
      simp only [hfind] at h
      have ih := assignSlots_perm rho avail alpha us (Function.update slots₀ s (some u)) slots₁ h
      have hnone : slots₀ s = none := (findEmptySlot_spec hfind).2
      have hstep : ((List.finRange K).filterMap (Function.update slots₀ s (some u))).Perm
          (u :: (List.finRange K).filterMap slots₀) :=
        filterMap_update_perm (List.finRange K) (List.nodup_finRange K) slots₀ s
          (List.mem_finRange s) hnone u
      exact (ih.trans (List.Perm.append_left us hstep)).trans List.perm_middle

/-- If `featTryThreshold` succeeds with `some piOut`, then `piOut` is a permutation of `piStar`. -/
theorem featTryThreshold_perm {K : ℕ} {rho : Fin N → Fin K → ℝ} {avail : Finset (Fin K)}
    {piStar piOut : List (Fin N)} {alpha : ℝ}
    (h : featTryThreshold K rho avail piStar alpha = some piOut) :
    piOut.Perm piStar := by
  unfold featTryThreshold at h
  cases hass : assignSlots rho avail alpha piStar (fun _ ↦ none) with
  | none => simp [hass] at h
  | some slots =>
    simp only [hass, Option.map_some, Option.some.injEq] at h
    subst h
    have hperm := assignSlots_perm rho avail alpha piStar (fun _ ↦ none) slots hass
    simpa using hperm

private lemma assignSlots_slot_lt {N K : ℕ} (rho : Fin N → Fin K → ℝ) (avail : Finset (Fin K))
    (alpha : ℝ) :
    ∀ (us : List (Fin N)) (slots₀ slots₁ : Fin K → Option (Fin N)),
      (∀ s u, slots₀ s = some u → s.val < goodCarrierCount rho avail alpha u) →
      assignSlots rho avail alpha us slots₀ = some slots₁ →
      ∀ s u, slots₁ s = some u → s.val < goodCarrierCount rho avail alpha u
  | [], slots₀, slots₁, hinv, h => by
    simp only [assignSlots, Option.some.injEq] at h
    exact h ▸ hinv
  | u :: us, slots₀, slots₁, hinv, h => by
    simp only [assignSlots] at h
    cases hfind : findEmptySlot slots₀ (goodCarrierCount rho avail alpha u) with
    | none => simp [hfind] at h
    | some s₀ =>
      simp only [hfind] at h
      refine assignSlots_slot_lt rho avail alpha us
        (Function.update slots₀ s₀ (some u)) slots₁ ?_ h
      intro s v hsv
      rcases eq_or_ne s s₀ with rfl | hne
      · simp only [Function.update_self, Option.some.injEq] at hsv
        subst hsv
        exact (findEmptySlot_spec hfind).1
      · rw [Function.update_of_ne hne] at hsv
        exact hinv s v hsv

private lemma pairwise_lt_fin_index_le {K : ℕ} :
    ∀ (l : List (Fin K)) (c : ℕ),
      (∀ x ∈ l, c ≤ x.val) → l.Pairwise (· < ·) → ∀ i (hi : i < l.length), c + i ≤ l[i].val
  | [], _, _, _, _, hi => by simp at hi
  | a :: as, c, hge, hpw, 0, _ => by
    simpa using hge a (List.mem_cons_self ..)
  | a :: as, c, hge, hpw, i + 1, hi => by
    rw [List.pairwise_cons] at hpw
    have ha : c ≤ a.val := hge a (List.mem_cons_self ..)
    have hge' : ∀ x ∈ as, c + 1 ≤ x.val := fun x hx ↦ by
      have hlt : a < x := hpw.1 x hx
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ha hlt)
    have ih := pairwise_lt_fin_index_le as (c + 1) hge' hpw.2 i (Nat.lt_of_succ_lt_succ hi)
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih

private lemma filterMap_eq_map_filter_some {α β : Type*} (f : α → Option β) :
    ∀ (l : List α),
      (l.filterMap f).length = (l.filter (fun x ↦ (f x).isSome)).length ∧
        ∀ i (hi : i < (l.filterMap f).length)
          (hi' : i < (l.filter (fun x ↦ (f x).isSome)).length),
          f ((l.filter (fun x ↦ (f x).isSome))[i]'hi') = some ((l.filterMap f)[i]'hi)
  | [] => ⟨rfl, fun _ hi _ ↦ by simp at hi⟩
  | a :: as => by
    obtain ⟨hlen, hget⟩ := filterMap_eq_map_filter_some f as
    cases hfa : f a with
    | none =>
      simp only [List.filterMap_cons, List.filter_cons, hfa, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte]
      exact ⟨hlen, fun i hi hi' ↦ hget i hi hi'⟩
    | some v =>
      simp only [List.filterMap_cons, List.filter_cons, hfa, Option.isSome_some, ↓reduceIte,
        List.length_cons]
      refine ⟨by omega, fun i hi hi' ↦ ?_⟩
      cases i with
      | zero => simpa using hfa
      | succ j => exact hget j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

/-- Key rank-guarantee invariant of `featTryThreshold`: if `featTryThreshold` succeeds with
`some piOut`, then every user at index `i` of `piOut` has at least `i + 1` available carriers
with normalized gain at least `alpha`. -/
theorem featTryThreshold_rank_guarantee {K : ℕ} {rho : Fin N → Fin K → ℝ} {avail : Finset (Fin K)}
    {piStar piOut : List (Fin N)} {alpha : ℝ}
    (h : featTryThreshold K rho avail piStar alpha = some piOut) :
    ∀ i (hi : i < piOut.length), i + 1 ≤ goodCarrierCount rho avail alpha piOut[i] := by
  unfold featTryThreshold at h
  cases hass : assignSlots rho avail alpha piStar (fun _ ↦ none) with
  | none => simp [hass] at h
  | some slots =>
    simp only [hass, Option.map_some, Option.some.injEq] at h
    subst h
    have hslot_lt := assignSlots_slot_lt rho avail alpha piStar (fun _ ↦ none) slots
      (fun _ _ h0 ↦ by simp at h0) hass
    let active := (List.finRange K).filter (fun s ↦ (slots s).isSome)
    have hsub : active.Sublist (List.finRange K) := List.filter_sublist
    have hpw : active.Pairwise (· < ·) := (List.pairwise_lt_finRange K).sublist hsub
    obtain ⟨hlen, hget⟩ := filterMap_eq_map_filter_some slots (List.finRange K)
    intro i hi
    have hi' : i < active.length := hlen ▸ hi
    have hidx : i ≤ active[i].val := by
      simpa using pairwise_lt_fin_index_le active 0 (fun _ _ ↦ Nat.zero_le _) hpw i hi'
    have hlt : active[i].val < goodCarrierCount rho avail alpha
        (((List.finRange K).filterMap slots)[i]'hi) :=
      hslot_lt active[i] _ (hget i hi hi')
    omega

private noncomputable def occupiedSlots {N K : ℕ} (slots : Fin K → Option (Fin N)) : ℕ :=
  (Finset.univ.filter fun s : Fin K ↦ (slots s).isSome).card

private lemma occupiedSlots_zero {N K : ℕ} :
    occupiedSlots (fun _ : Fin K ↦ (none : Option (Fin N))) = 0 := by
  simp [occupiedSlots]

private lemma occupiedSlots_update_none {N K : ℕ} (slots : Fin K → Option (Fin N))
    {s : Fin K} (hnone : slots s = none) (u : Fin N) :
    occupiedSlots (Function.update slots s (some u)) = occupiedSlots slots + 1 := by
  unfold occupiedSlots
  have hset : Finset.univ.filter (fun x : Fin K ↦ (Function.update slots s (some u) x).isSome) =
      insert s (Finset.univ.filter fun x : Fin K ↦ (slots x).isSome) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rcases eq_or_ne x s with rfl | hne
    · simp
    · simp [hne]
  have hnotmem : s ∉ Finset.univ.filter (fun x : Fin K ↦ (slots x).isSome) := by
    simp [hnone]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

private lemma exists_empty_slot_of_occupied_lt {N K : ℕ} (slots : Fin K → Option (Fin N))
    {m : ℕ} (hmK : m ≤ K) (hlt : occupiedSlots slots < m) :
    ∃ s : Fin K, s.val < m ∧ slots s = none := by
  by_contra hno
  push Not at hno
  let S : Finset (Fin K) := Finset.univ.filter (fun s : Fin K ↦ s.val < m)
  have hScard : S.card = m := by
    have heq : S = Finset.univ.map ⟨fun i : Fin m ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmK⟩,
        fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩ := by
      ext s
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hs
        exact ⟨⟨s.val, hs⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩
        exact i.isLt
    rw [heq, Finset.card_map, Finset.card_fin]
  have hsub : S ⊆ Finset.univ.filter (fun s : Fin K ↦ (slots s).isSome) := by
    intro s hs
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    cases hval : slots s with
    | none => exact absurd hval (hno s hs)
    | some _ => rfl
  have hle := Finset.card_le_card hsub
  rw [hScard] at hle
  unfold occupiedSlots at hlt
  omega

private lemma assignSlots_isSome {N K : ℕ} {rho : Fin N → Fin K → ℝ} {avail : Finset (Fin K)}
    {alpha : ℝ} :
    ∀ (us : List (Fin N)) (slots : Fin K → Option (Fin N)),
      occupiedSlots slots + us.length ≤ avail.card →
      (∀ u ∈ us, ∀ k ∈ avail, alpha ≤ rho u k) →
      (assignSlots rho avail alpha us slots).isSome
  | [], slots, _, _ => by simp [assignSlots]
  | u :: us, slots, hcard, hall => by
    simp only [List.length_cons] at hcard
    have hcount : goodCarrierCount rho avail alpha u = avail.card :=
      goodCarrierCount_eq_card_of_forall_le rho avail
        (hall u (List.mem_cons_self ..))
    have havailK : avail.card ≤ K := by
      calc avail.card ≤ Fintype.card (Fin K) := Finset.card_le_univ avail
        _ = K := Fintype.card_fin K
    have hex : ∃ s : Fin K, s.val < goodCarrierCount rho avail alpha u ∧ slots s = none := by
      rw [hcount]
      exact exists_empty_slot_of_occupied_lt slots havailK (by omega)
    have hfind := findEmptySlot_isSome hex
    cases hres : findEmptySlot slots (goodCarrierCount rho avail alpha u) with
    | none => simp [hres] at hfind
    | some s =>
      simp only [assignSlots, hres]
      have hnone : slots s = none := (findEmptySlot_spec hres).2
      refine assignSlots_isSome us (Function.update slots s (some u)) ?_ ?_
      · rw [occupiedSlots_update_none slots hnone u]
        omega
      · intro v hv k hk
        exact hall v (List.mem_cons_of_mem u hv) k hk

/-- Sufficient condition for `featTryThreshold` to succeed: if `piStar.length ≤ avail.card` and
every user in `piStar` has normalized gain at least `alpha` on every available carrier, then
`featTryThreshold` returns `some _`. -/
theorem featTryThreshold_isSome {K : ℕ} {rho : Fin N → Fin K → ℝ} {avail : Finset (Fin K)}
    {piStar : List (Fin N)} {alpha : ℝ}
    (hlen : piStar.length ≤ avail.card)
    (hall : ∀ u ∈ piStar, ∀ k ∈ avail, alpha ≤ rho u k) :
    (featTryThreshold K rho avail piStar alpha).isSome := by
  unfold featTryThreshold
  rw [Option.isSome_map]
  refine assignSlots_isSome piStar (fun _ ↦ none) ?_ hall
  rw [occupiedSlots_zero, Nat.zero_add]
  exact hlen

/-- Maximum bisection iterations `Nat.clog 2 (Nat.ceil (1 / delta)) + 1` for `delta > 0`. -/
noncomputable def featBisectionSteps (delta : ℝ) : ℕ := by
  classical
  exact if 0 < delta then Nat.clog 2 (Nat.ceil (1 / delta)) + 1 else 0

private noncomputable def featBisectionAux {N : ℕ} (K : ℕ) (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (delta : ℝ) :
    ℕ → ℝ → ℝ → ℝ → List (Fin N) → ℕ → ℝ × ℝ × List (Fin N) × ℕ
  | 0, lo, _hi, alphaLast, piCur, steps => (lo, alphaLast, piCur, steps)
  | fuel + 1, lo, hi, alphaLast, piCur, steps => by
    classical
    exact if hi - lo < delta then
      (lo, alphaLast, piCur, steps)
    else
      let mid := (lo + hi) / 2
      match featTryThreshold K rho avail piCur mid with
      | some pi' => featBisectionAux K rho avail delta fuel mid hi mid pi' (steps + 1)
      | none => featBisectionAux K rho avail delta fuel lo mid mid piCur (steps + 1)

/-- Phase A bisection search over $\alpha \in [0, 1]$ with precision $\delta > 0$, returning
`(lo, alphaLast, piOut, steps)`. -/
noncomputable def featBisection (K : ℕ) (rho : Fin N → Fin K → ℝ) (avail : Finset (Fin K))
    (piStar : List (Fin N)) (delta : ℝ) : ℝ × ℝ × List (Fin N) × ℕ :=
  featBisectionAux K rho avail delta (featBisectionSteps delta) 0 1 0 piStar 0

private lemma featBisectionAux_steps_le {N : ℕ} (K : ℕ) (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (delta : ℝ) :
    ∀ (fuel : ℕ) (lo hi alphaLast : ℝ) (piCur : List (Fin N)) (steps : ℕ),
      (featBisectionAux K rho avail delta fuel lo hi alphaLast piCur steps).2.2.2 ≤
        steps + fuel
  | 0, lo, hi, alphaLast, piCur, steps => by
    dsimp only [featBisectionAux]
    omega
  | fuel + 1, lo, hi, alphaLast, piCur, steps => by
    classical
    by_cases hlt : hi - lo < delta
    · simp only [featBisectionAux, hlt, ↓reduceIte]
      omega
    · cases htry : featTryThreshold K rho avail piCur ((lo + hi) / 2) with
      | some pi' =>
        simp only [featBisectionAux, hlt, ↓reduceIte, htry]
        have ih := featBisectionAux_steps_le K rho avail delta fuel
          ((lo + hi) / 2) hi ((lo + hi) / 2) pi' (steps + 1)
        omega
      | none =>
        simp only [featBisectionAux, hlt, ↓reduceIte, htry]
        have ih := featBisectionAux_steps_le K rho avail delta fuel
          lo ((lo + hi) / 2) ((lo + hi) / 2) piCur (steps + 1)
        omega

/-- `featBisection` terminates in at most `Nat.clog 2 (Nat.ceil (1 / delta)) + 1` steps for
`0 < delta`. -/
theorem featBisection_steps_le (K : ℕ) (rho : Fin N → Fin K → ℝ) (avail : Finset (Fin K))
    (piStar : List (Fin N)) {delta : ℝ} (hdelta : 0 < delta) :
    (featBisection K rho avail piStar delta).2.2.2 ≤
      Nat.clog 2 (Nat.ceil (1 / delta)) + 1 := by
  unfold featBisection
  have hsteps : featBisectionSteps delta = Nat.clog 2 (Nat.ceil (1 / delta)) + 1 := by
    unfold featBisectionSteps
    exact dite_eq_left_iff.mpr fun hnot ↦ absurd hdelta hnot
  have hle := featBisectionAux_steps_le K rho avail delta
    (featBisectionSteps delta) 0 1 0 piStar 0
  omega

private lemma featBisectionAux_invariant {N : ℕ} (K : ℕ) (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (delta : ℝ) (piStar : List (Fin N)) :
    ∀ (fuel : ℕ) (lo hi alphaLast : ℝ) (piCur : List (Fin N)) (steps : ℕ),
      0 ≤ lo → lo ≤ alphaLast → alphaLast ≤ hi → hi ≤ 1 →
      piCur.Perm piStar →
      let res := featBisectionAux K rho avail delta fuel lo hi alphaLast piCur steps
      0 ≤ res.1 ∧ res.1 ≤ res.2.1 ∧ res.2.1 ≤ 1 ∧
        res.2.2.1.Perm piStar ∧
        ((∀ i (hi_len : i < piCur.length), i + 1 ≤ goodCarrierCount rho avail lo piCur[i]) →
          ∀ i (hi_len : i < res.2.2.1.length),
            i + 1 ≤ goodCarrierCount rho avail res.1 res.2.2.1[i])
  | 0, lo, hi, alphaLast, piCur, steps, h0, hla, hah, h1, hperm => by
    dsimp only [featBisectionAux]
    exact ⟨h0, hla, hah.trans h1, hperm, fun hrank ↦ hrank⟩
  | fuel + 1, lo, hi, alphaLast, piCur, steps, h0, hla, hah, h1, hperm => by
    classical
    by_cases hlt : hi - lo < delta
    · simp only [featBisectionAux, hlt, ↓reduceIte]
      exact ⟨h0, hla, hah.trans h1, hperm, fun hrank ↦ hrank⟩
    · have hlo_hi : lo ≤ hi := hla.trans hah
      have hmid_ge : lo ≤ (lo + hi) / 2 := by linarith
      have hmid_le : (lo + hi) / 2 ≤ hi := by linarith
      cases htry : featTryThreshold K rho avail piCur ((lo + hi) / 2) with
      | some pi' =>
        simp only [featBisectionAux, hlt, ↓reduceIte, htry]
        obtain ⟨r1, r2, r3, r4, r5⟩ := featBisectionAux_invariant K rho avail delta piStar fuel
          ((lo + hi) / 2) hi ((lo + hi) / 2) pi' (steps + 1)
          (h0.trans hmid_ge) le_rfl hmid_le h1
          ((featTryThreshold_perm htry).trans hperm)
        exact ⟨r1, r2, r3, r4, fun _ ↦ r5 (featTryThreshold_rank_guarantee htry)⟩
      | none =>
        simp only [featBisectionAux, hlt, ↓reduceIte, htry]
        exact featBisectionAux_invariant K rho avail delta piStar fuel
          lo ((lo + hi) / 2) ((lo + hi) / 2) piCur (steps + 1)
          h0 hmid_ge le_rfl (hmid_le.trans h1) hperm

/-- Unconditional interval bounds and permutation property of `featBisection`:
`0 ≤ lo ≤ alphaLast ≤ 1` and `piOut.Perm piStar`. -/
theorem featBisection_perm_and_bounds (K : ℕ) (rho : Fin N → Fin K → ℝ) (avail : Finset (Fin K))
    (piStar : List (Fin N)) (delta : ℝ) :
    let res := featBisection K rho avail piStar delta
    0 ≤ res.1 ∧ res.1 ≤ res.2.1 ∧ res.2.1 ≤ 1 ∧ res.2.2.1.Perm piStar := by
  dsimp only
  unfold featBisection
  obtain ⟨r1, r2, r3, r4, _⟩ := featBisectionAux_invariant K rho avail delta piStar
    (featBisectionSteps delta) 0 1 0 piStar 0 le_rfl le_rfl zero_le_one le_rfl
    (List.Perm.refl piStar)
  exact ⟨r1, r2, r3, r4⟩

/-- Structural invariant of `featBisection`: `0 ≤ lo ≤ alphaLast ≤ 1`, `piOut` is a permutation
of `piStar`, and every user at index `i` of `piOut` has at least `i + 1` available carriers with
normalized gain at least `lo`. -/
theorem featBisection_invariant (K : ℕ) (rho : Fin N → Fin K → ℝ) (avail : Finset (Fin K))
    (piStar : List (Fin N)) (delta : ℝ)
    (hlen : piStar.length ≤ avail.card)
    (hnonneg : ∀ u ∈ piStar, ∀ k ∈ avail, 0 ≤ rho u k) :
    let res := featBisection K rho avail piStar delta
    0 ≤ res.1 ∧ res.1 ≤ res.2.1 ∧ res.2.1 ≤ 1 ∧
      res.2.2.1.Perm piStar ∧
      ∀ i (hi_len : i < res.2.2.1.length),
        i + 1 ≤ goodCarrierCount rho avail res.1 res.2.2.1[i] := by
  dsimp only
  unfold featBisection
  obtain ⟨r1, r2, r3, r4, r5⟩ := featBisectionAux_invariant K rho avail delta piStar
    (featBisectionSteps delta) 0 1 0 piStar 0 le_rfl le_rfl zero_le_one le_rfl
    (List.Perm.refl piStar)
  have hinit : ∀ i (hi_len : i < piStar.length),
      i + 1 ≤ goodCarrierCount rho avail 0 piStar[i] := by
    intro i hi_len
    rw [goodCarrierCount_eq_card_of_forall_le rho avail
      (hnonneg piStar[i] (List.getElem_mem hi_len))]
    omega
  exact ⟨r1, r2, r3, r4, r5 hinit⟩

private lemma featBisectionAux_lo_ge {N : ℕ} (K : ℕ) (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (delta : ℝ) :
    ∀ (fuel : ℕ) (lo hi alphaLast : ℝ) (piCur : List (Fin N)) (steps : ℕ),
      lo ≤ hi →
      lo ≤ (featBisectionAux K rho avail delta fuel lo hi alphaLast piCur steps).1
  | 0, lo, _hi, alphaLast, piCur, steps, _ => by simp [featBisectionAux]
  | fuel + 1, lo, hi, alphaLast, piCur, steps, hlohi => by
    classical
    simp only [featBisectionAux]
    split_ifs with hlt
    · exact le_rfl
    · have hmid_ge : lo ≤ (lo + hi) / 2 := by linarith
      have hmid_le : (lo + hi) / 2 ≤ hi := by linarith
      cases featTryThreshold K rho avail piCur ((lo + hi) / 2) with
      | some pi' =>
        exact hmid_ge.trans (featBisectionAux_lo_ge K rho avail delta fuel
          ((lo + hi) / 2) hi ((lo + hi) / 2) pi' (steps + 1) hmid_le)
      | none =>
        exact featBisectionAux_lo_ge K rho avail delta fuel
          lo ((lo + hi) / 2) ((lo + hi) / 2) piCur (steps + 1) hmid_ge

private lemma featBisectionAux_lo_pos {N : ℕ} (K : ℕ) (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) {delta : ℝ} (hdelta : 0 < delta) :
    ∀ (fuel : ℕ) (hi alphaLast : ℝ) (piCur : List (Fin N)) (steps : ℕ),
      delta ≤ hi →
      hi < delta * (2 : ℝ) ^ fuel →
      piCur.length ≤ avail.card →
      (∀ u ∈ piCur, ∀ k ∈ avail, delta ≤ rho u k) →
      0 < (featBisectionAux K rho avail delta fuel 0 hi alphaLast piCur steps).1
  | 0, hi, _, _, _, hge, hlt, _, _ => by
    simp only [pow_zero, mul_one] at hlt
    linarith
  | fuel + 1, hi, alphaLast, piCur, steps, hhi_ge, hhi_bound, hlen, hall => by
    classical
    simp only [featBisectionAux]
    rw [ite_eq_right_iff.mpr fun hlt ↦ by linarith]
    have hmid_pos : 0 < (0 + hi) / 2 := by linarith
    cases htry : featTryThreshold K rho avail piCur ((0 + hi) / 2) with
    | some pi' =>
      exact lt_of_lt_of_le hmid_pos (featBisectionAux_lo_ge K rho avail delta fuel
        ((0 + hi) / 2) hi ((0 + hi) / 2) pi' (steps + 1) (by linarith))
    | none =>
      have hmid_gt : delta ≤ (0 + hi) / 2 := by
        by_contra hlt
        push Not at hlt
        have hsome := featTryThreshold_isSome (K := K) hlen fun u hu k hk ↦
          hlt.le.trans (hall u hu k hk)
        rw [zero_add] at htry
        simp [htry] at hsome
      have hmid_bound : (0 + hi) / 2 < delta * (2 : ℝ) ^ fuel := by
        rw [pow_succ] at hhi_bound
        linarith
      exact featBisectionAux_lo_pos K rho avail hdelta fuel
        ((0 + hi) / 2) ((0 + hi) / 2) piCur (steps + 1) hmid_gt hmid_bound hlen hall

/-- Strict positivity of the lower threshold `lo` returned by `featBisection` whenever
`piStar.length ≤ avail.card`, `0 < delta ≤ 1`, and every available carrier has normalized gain at
least `delta` for every user in `piStar`. -/
theorem featBisection_lo_pos (K : ℕ) (rho : Fin N → Fin K → ℝ) (avail : Finset (Fin K))
    (piStar : List (Fin N)) {delta : ℝ} (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (hlen : piStar.length ≤ avail.card)
    (hall : ∀ u ∈ piStar, ∀ k ∈ avail, delta ≤ rho u k) :
    0 < (featBisection K rho avail piStar delta).1 := by
  unfold featBisection
  have hsteps : featBisectionSteps delta = Nat.clog 2 (Nat.ceil (1 / delta)) + 1 := by
    unfold featBisectionSteps
    exact dite_eq_left_iff.mpr fun hnot ↦ absurd hdelta hnot
  rw [hsteps]
  have hbound : (1 : ℝ) < delta * (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil (1 / delta)) + 1) := by
    have hclog : Nat.ceil (1 / delta) ≤ 2 ^ Nat.clog 2 (Nat.ceil (1 / delta)) :=
      Nat.le_pow_clog one_lt_two _
    have hpow : (1 / delta : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (1 / delta)) :=
      (Nat.le_ceil (1 / delta)).trans (by exact_mod_cast hclog)
    have hpow' : (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (1 / delta)) <
        (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil (1 / delta)) + 1) := by
      rw [pow_succ]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (1 / delta)) := by positivity
      linarith
    exact (div_lt_iff₀' hdelta).mp (hpow.trans_lt hpow')
  exact featBisectionAux_lo_pos K rho avail hdelta
    (Nat.clog 2 (Nat.ceil (1 / delta)) + 1) 1 0 piStar 0 hdelta1 hbound hlen hall

private lemma featBisectionAux_lo_ge_of_all_one {N K : ℕ} (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (delta : ℝ) (hrho : ∀ u k, rho u k = 1) :
    ∀ (fuel : ℕ) (lo alphaLast : ℝ) (piCur : List (Fin N)) (steps : ℕ),
      lo ≤ 1 →
      piCur.length ≤ avail.card →
      1 - delta ≤ (featBisectionAux K rho avail delta fuel lo 1 alphaLast piCur steps).1 ∨
        1 - (1 - lo) / (2 : ℝ) ^ fuel ≤
          (featBisectionAux K rho avail delta fuel lo 1 alphaLast piCur steps).1
  | 0, lo, _, _, _, _, _ => Or.inr (by simp [featBisectionAux])
  | fuel + 1, lo, _, piCur, steps, hlo1, hlen => by
      classical
      by_cases hlt : 1 - lo < delta
      · simp only [featBisectionAux, hlt, ↓reduceIte]
        exact Or.inl (by linarith)
      · have hmid_le : (lo + 1) / 2 ≤ 1 := by linarith
        have hsome : (featTryThreshold K rho avail piCur ((lo + 1) / 2)).isSome = true := by
          refine featTryThreshold_isSome (K := K) hlen fun u _ k _ ↦ ?_
          rw [hrho]
          exact hmid_le
        cases htry : featTryThreshold K rho avail piCur ((lo + 1) / 2) with
        | none =>
          rw [htry] at hsome
          simp at hsome
        | some pi' =>
          simp only [featBisectionAux, hlt, ↓reduceIte, htry]
          have hlen' : pi'.length ≤ avail.card := by
            rw [(featTryThreshold_perm htry).length_eq]
            exact hlen
          rcases featBisectionAux_lo_ge_of_all_one rho avail delta hrho
              fuel ((lo + 1) / 2) ((lo + 1) / 2) pi' (steps + 1) hmid_le hlen' with h1 | h2
          · exact Or.inl h1
          · refine Or.inr ?_
            have hpow : (1 - (lo + 1) / 2) / (2 : ℝ) ^ fuel =
                (1 - lo) / (2 : ℝ) ^ (fuel + 1) := by
              rw [pow_succ]
              ring
            linarith

/-- Lower bound on `lo` returned by `featBisection` when `0 < delta` and `rho u k = 1`
identically. -/
theorem featBisection_lo_ge_of_all_one (K : ℕ) (rho : Fin N → Fin K → ℝ) (avail : Finset (Fin K))
    (piStar : List (Fin N)) {delta : ℝ} (hdelta : 0 < delta)
    (hlen : piStar.length ≤ avail.card) (hrho : ∀ u k, rho u k = 1) :
    1 - delta ≤ (featBisection K rho avail piStar delta).1 ∨
      1 - 1 / (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil (1 / delta)) + 1) ≤
        (featBisection K rho avail piStar delta).1 := by
  unfold featBisection
  have hsteps : featBisectionSteps delta = Nat.clog 2 (Nat.ceil (1 / delta)) + 1 := by
    unfold featBisectionSteps
    exact dite_eq_left_iff.mpr fun hnot ↦ absurd hdelta hnot
  rw [hsteps]
  simpa using featBisectionAux_lo_ge_of_all_one rho avail delta hrho
    (Nat.clog 2 (Nat.ceil (1 / delta)) + 1) 0 0 piStar 0 zero_le_one hlen

private def findEmptySlotOps {N K : ℕ} (slots : Fin K → Option (Fin N)) : ℕ → ℕ
  | 0 => 1
  | m + 1 =>
    if h : m < K then
      if slots ⟨m, h⟩ = none then 1 else 1 + findEmptySlotOps slots m
    else
      1 + findEmptySlotOps slots m

private lemma findEmptySlotOps_le {N K : ℕ} (slots : Fin K → Option (Fin N)) :
    ∀ m : ℕ, findEmptySlotOps slots m ≤ m + 1
  | 0 => le_rfl
  | m + 1 => by
    unfold findEmptySlotOps
    split_ifs
    · omega
    · have := findEmptySlotOps_le slots m; omega
    · have := findEmptySlotOps_le slots m; omega

private noncomputable def assignSlotsOps {N K : ℕ} (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (alpha : ℝ) :
    List (Fin N) → (Fin K → Option (Fin N)) → ℕ
  | [], _ => 1
  | u :: us, slots =>
    let bound := goodCarrierCount rho avail alpha u
    let stepOps := avail.card + findEmptySlotOps slots bound
    match findEmptySlot slots bound with
    | none => stepOps
    | some s => stepOps + assignSlotsOps rho avail alpha us (Function.update slots s (some u))

private lemma assignSlotsOps_le {N K : ℕ} (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (alpha : ℝ) :
    ∀ (us : List (Fin N)) (slots : Fin K → Option (Fin N)),
      assignSlotsOps rho avail alpha us slots ≤ us.length * (2 * K + 1) + 1
  | [], _ => by simp [assignSlotsOps]
  | u :: us, slots => by
    dsimp only [assignSlotsOps]
    have hgc : goodCarrierCount rho avail alpha u ≤ K := goodCarrierCount_le_K rho avail alpha u
    have hav : avail.card ≤ K := by
      simpa [Fintype.card_fin] using Finset.card_le_univ avail
    have hfind := findEmptySlotOps_le slots (goodCarrierCount rho avail alpha u)
    have hstep : avail.card + findEmptySlotOps slots (goodCarrierCount rho avail alpha u) ≤
        2 * K + 1 := by omega
    cases h : findEmptySlot slots (goodCarrierCount rho avail alpha u) with
    | none =>
      have hmul : 2 * K + 1 ≤ (us.length + 1) * (2 * K + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      simp only [List.length_cons]
      omega
    | some s =>
      have hrec := assignSlotsOps_le rho avail alpha us (Function.update slots s (some u))
      simp only [List.length_cons]
      nlinarith

/-- Executed operation count of a single `featTryThreshold` feasibility check (`Step A.2` of
Algorithm 1), tracking carrier-filter scans, slot searches, and output compaction. -/
noncomputable def featTryThresholdOps (K : ℕ) (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (piStar : List (Fin N)) (alpha : ℝ) : ℕ :=
  assignSlotsOps rho avail alpha piStar (fun _ ↦ none) + K

/-- Upper bound on a single `featTryThreshold` feasibility check. -/
theorem featTryThresholdOps_le (K : ℕ) (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (piStar : List (Fin N)) (alpha : ℝ) :
    featTryThresholdOps K rho avail piStar alpha ≤ piStar.length * (2 * K + 1) + K + 1 := by
  unfold featTryThresholdOps
  have := assignSlotsOps_le rho avail alpha piStar (fun _ ↦ none)
  omega

private noncomputable def featBisectionAuxOps {N : ℕ} (K : ℕ) (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (delta : ℝ) :
    ℕ → ℝ → ℝ → List (Fin N) → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, lo, hi, piCur => by
    classical
    exact if hi - lo < delta then
      0
    else
      let mid := (lo + hi) / 2
      let tryOps := featTryThresholdOps K rho avail piCur mid
      match featTryThreshold K rho avail piCur mid with
      | some pi' => tryOps + featBisectionAuxOps K rho avail delta fuel mid hi pi'
      | none => tryOps + featBisectionAuxOps K rho avail delta fuel lo mid piCur

private lemma featBisectionAuxOps_le {N : ℕ} (K : ℕ) (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (delta : ℝ) :
    ∀ (fuel : ℕ) (lo hi : ℝ) (piCur : List (Fin N)),
      featBisectionAuxOps K rho avail delta fuel lo hi piCur ≤
        fuel * (piCur.length * (2 * K + 1) + K + 1)
  | 0, _, _, _ => by simp [featBisectionAuxOps]
  | fuel + 1, lo, hi, piCur => by
    classical
    dsimp only [featBisectionAuxOps]
    split_ifs with hlt
    · exact Nat.zero_le _
    · set mid := (lo + hi) / 2
      have htry_le := featTryThresholdOps_le K rho avail piCur mid
      cases htry : featTryThreshold K rho avail piCur mid with
      | none =>
        have hrec := featBisectionAuxOps_le K rho avail delta fuel lo mid piCur
        simp only [Nat.add_mul, one_mul]
        omega
      | some pi' =>
        have hlen : pi'.length = piCur.length := (featTryThreshold_perm htry).length_eq
        have hrec := featBisectionAuxOps_le K rho avail delta fuel mid hi pi'
        rw [hlen] at hrec
        simp only [Nat.add_mul, one_mul]
        omega

/-- Executed operation count of Phase A of `FEAT` (`Algorithm 1` Phase A), summing initial
per-user gain sorting over $K$ carriers and all executed `featTryThreshold` bisection checks. -/
noncomputable def featPhaseAExecOps (K : ℕ) (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (piStar : List (Fin N)) (delta : ℝ) : ℕ :=
  piStar.length * (K * Nat.clog 2 (K + 2)) +
    featBisectionAuxOps K rho avail delta (featBisectionSteps delta) 0 1 piStar

/-- Upper bound on the executed operation count of Phase A. -/
theorem featPhaseAExecOps_le (K : ℕ) (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (piStar : List (Fin N)) (delta : ℝ) :
    featPhaseAExecOps K rho avail piStar delta ≤
      piStar.length * (K * Nat.clog 2 (K + 2)) +
        featBisectionSteps delta * (piStar.length * (2 * K + 1) + K + 1) := by
  unfold featPhaseAExecOps
  exact Nat.add_le_add_left
    (featBisectionAuxOps_le K rho avail delta (featBisectionSteps delta) 0 1 piStar) _

/-- If every user in a nonempty ordering `piStar` has strictly fewer than `piStar.length` good
carriers at threshold `alpha`, then `featTryThreshold` returns `none`. -/
theorem featTryThreshold_eq_none_of_forall_lt {K : ℕ} {rho : Fin N → Fin K → ℝ}
    {avail : Finset (Fin K)} {piStar : List (Fin N)} {alpha : ℝ}
    (hne : piStar ≠ []) (hlt : ∀ u ∈ piStar, goodCarrierCount rho avail alpha u < piStar.length) :
    featTryThreshold K rho avail piStar alpha = none := by
  cases h : featTryThreshold K rho avail piStar alpha with
  | none => rfl
  | some piOut =>
    have hperm := featTryThreshold_perm h
    have hlen : piOut.length = piStar.length := hperm.length_eq
    have hpos : 0 < piOut.length := by rw [hlen]; exact List.length_pos_iff.mpr hne
    have hrank := featTryThreshold_rank_guarantee h (piOut.length - 1) (by omega)
    have hmem : piOut[piOut.length - 1] ∈ piStar :=
      hperm.mem_iff.mp (List.getElem_mem _)
    have hlt_u := hlt _ hmem
    omega

/-- Exact bisection evaluation at `delta = 1 / 4` when thresholds `1 / 2`, `1 / 4`, `1 / 8` all
fail: returns `alphaLow = 0` and `alphaLast = 1 / 8`. -/
theorem featBisection_eq_of_none_three (K : ℕ) (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (piStar : List (Fin N))
    (h12 : featTryThreshold K rho avail piStar (1 / 2) = none)
    (h14 : featTryThreshold K rho avail piStar (1 / 4) = none)
    (h18 : featTryThreshold K rho avail piStar (1 / 8) = none) :
    featBisection K rho avail piStar (1 / 4) = (0, 1 / 8, piStar, 3) := by
  unfold featBisection
  have hsteps : featBisectionSteps (1 / 4 : ℝ) = 3 := by
    unfold featBisectionSteps
    have hpos : (0 : ℝ) < 1 / 4 := by norm_num
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    have hceil : Nat.ceil (1 / (1 / 4 : ℝ)) = 4 := by norm_num
    rw [hceil]
    decide
  rw [hsteps]
  dsimp only [featBisectionAux]
  rw [ite_eq_right_iff.mpr fun h ↦ by norm_num at h]
  have hm1 : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
  rw [hm1, h12]
  dsimp only [featBisectionAux]
  rw [ite_eq_right_iff.mpr fun h ↦ by norm_num at h]
  have hm2 : ((0 : ℝ) + 1 / 2) / 2 = 1 / 4 := by norm_num
  rw [hm2, h14]
  dsimp only [featBisectionAux]
  rw [ite_eq_right_iff.mpr fun h ↦ by norm_num at h]
  have hm3 : ((0 : ℝ) + 1 / 4) / 2 = 1 / 8 := by norm_num
  rw [hm3, h18]

/-- Exact bisection evaluation at `delta = 1 / 4` when `1 / 2` fails, `1 / 4` succeeds with
`some pi'`, and `3 / 8` fails: returns `alphaLow = 1 / 4` and `alphaLast = 3 / 8`. -/
theorem featBisection_eq_of_none_some_none (K : ℕ) (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (piStar pi' : List (Fin N))
    (h12 : featTryThreshold K rho avail piStar (1 / 2) = none)
    (h14 : featTryThreshold K rho avail piStar (1 / 4) = some pi')
    (h38 : featTryThreshold K rho avail pi' (3 / 8) = none) :
    featBisection K rho avail piStar (1 / 4) = (1 / 4, 3 / 8, pi', 3) := by
  unfold featBisection
  have hsteps : featBisectionSteps (1 / 4 : ℝ) = 3 := by
    unfold featBisectionSteps
    have hpos : (0 : ℝ) < 1 / 4 := by norm_num
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    have hceil : Nat.ceil (1 / (1 / 4 : ℝ)) = 4 := by norm_num
    rw [hceil]
    decide
  rw [hsteps]
  dsimp only [featBisectionAux]
  rw [ite_eq_right_iff.mpr fun h ↦ by norm_num at h]
  have hm1 : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
  rw [hm1, h12]
  dsimp only [featBisectionAux]
  rw [ite_eq_right_iff.mpr fun h ↦ by norm_num at h]
  have hm2 : ((0 : ℝ) + 1 / 2) / 2 = 1 / 4 := by norm_num
  rw [hm2, h14]
  dsimp only [featBisectionAux]
  rw [ite_eq_right_iff.mpr fun h ↦ by norm_num at h]
  have hm3 : ((1 / 4 : ℝ) + 1 / 2) / 2 = 3 / 8 := by norm_num
  rw [hm3, h38]

end PhaseA

end Papers.arxiv_2206_10211
