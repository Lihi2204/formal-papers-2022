module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marin Bougeret, Jérémy Omer, Michael Poss,
   "Approximating optimization problems in graphs with locational uncertainty",
   arXiv:2206.08187, https://arxiv.org/abs/2206.08187, DOI:
   https://doi.org/10.46298/dmtcs.11175. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2206_08187.ShortestPathProfiles

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log

/-!
# Dynamic Programming Algorithms and Complexity Bounds (Section 3.1)

This module formalizes the dynamic programming algorithms and time/space bounds of Section 3.1
(`main.tex:992-1048`) of Marin Bougeret, Jérémy Omer, and Michael Poss,
*Approximating optimization problems in graphs with locational uncertainty* (`arXiv:2206.08187`):

- **Cost model (`Cslib.Algorithms.Lean.TimeM ℕ`)**: following `main.tex:1022-1030`, each arithmetic
  operation, comparison, or adjacency test costs `1` tick; computing `profileExtend` over `σ × σ`
  pairs costs `σ ^ 2` ticks; RAM array lookup/insertion at a profile key of length `σ` costs `σ`
  ticks; copying an entry into the next layer costs `1` tick; and bypassing cycles in a walk of
  length `L` costs `(L + 1) ^ 2` ticks.
- **Main results**:
  - `lemma_laststep` (Lemma 3, `main.tex:999-1007`): optimal simple-path extraction in time
    `≤ n_P * σ + n ^ 2 + 1`.
  - `lemma_recursioncomplexity` (Lemma 4, `main.tex:1017-1031`): single-entry transition in time
    `≤ 4 * n * σ ^ 2 * n_P` and space `≤ n_P * n * (Nat.log 2 n + 1)` bits.
  - `theorem_dp` and `theorem_dp_finset` (Theorem 5, `main.tex:1034-1040`): full DP solver for
    `ROBUST-SP` in time `≤ 7 * n ^ 3 * σ ^ 2 * n_P` and space
    `≤ n_P * n ^ 3 * (Nat.log 2 n + 1)` bits.
  - `obs_dp` (Observation 3, `main.tex:1043-1046`), `theorem_dp_small_metric`, and
    `theorem_dp_integer_weights` (`main.tex:1047`).
-/

public section

namespace Papers.arxiv_2206_08187

open Cslib.Algorithms.Lean

/-- Universe-polymorphic sequential composition for `TimeM ℕ`. -/
private def tmBind {α β : Type*} (m : TimeM ℕ α) (f : α → TimeM ℕ β) : TimeM ℕ β :=
  let r := f m.ret
  ⟨r.ret, m.time + r.time⟩

/-- Universe-polymorphic tick prefix for `TimeM ℕ`. -/
private def tmTick {α : Type*} (c : ℕ) (m : TimeM ℕ α) : TimeM ℕ α :=
  ⟨m.ret, c + m.time⟩

section DPAlgorithms

variable {V M : Type*}

/-- A single entry of the DP representative table `(P^{(i, κ)}, Q^{(i, κ)})`: a profile vector
together with a witness `i → t` walk of length at most `κ` achieving that profile. -/
structure ProfileEntry {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ) (loc : V → Fin σ → M)
    (G : SimpleGraph V) (t i : V) (κ : ℕ) where
  /-- The profile vector `p : Fin σ → ℝ`. -/
  profile : Fin σ → ℝ
  /-- The representative `i → t` walk achieving `profile`. -/
  walk : G.Walk i t
  /-- Edge-count invariant: `walk.length ≤ κ`. -/
  walk_length_le : walk.length ≤ κ
  /-- Profile fidelity invariant: `walkProfile hσ d loc walk = profile`. -/
  walk_profile_eq : walkProfile hσ d loc walk = profile

/-- Transport a list of `ProfileEntry` values along an equality of length bounds `κ₁ = κ₂`. -/
private def castEntries {σ : ℕ} {hσ : 0 < σ} {d : M → M → ℝ} {loc : V → Fin σ → M}
    {G : SimpleGraph V} {t i : V} {κ₁ κ₂ : ℕ} (h : κ₁ = κ₂)
    (l : List (ProfileEntry hσ d loc G t i κ₁)) :
    List (ProfileEntry hσ d loc G t i κ₂) :=
  h ▸ l

private theorem castEntries_rfl {σ : ℕ} {hσ : 0 < σ} {d : M → M → ℝ} {loc : V → Fin σ → M}
    {G : SimpleGraph V} {t i : V} {κ : ℕ} (l : List (ProfileEntry hσ d loc G t i κ)) :
    castEntries rfl l = l :=
  rfl

/-- Validity predicate for a DP table `Q^{(i, κ)}`: distinct profiles covering `dpWalkTable` 1:1.
-/
def IsValidTable [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ) (loc : V → Fin σ → M)
    (G : SimpleGraph V) (t : V) (κ : ℕ) (i : V)
    (entries : List (ProfileEntry hσ d loc G t i κ)) : Prop :=
  (entries.map ProfileEntry.profile).Nodup ∧
    ∀ p, p ∈ entries.map ProfileEntry.profile ↔ p ∈ dpWalkTable hσ d loc G t κ i

/-- Length of any valid DP table equals `(dpWalkTable ... κ i).card`. -/
theorem IsValidTable.length_eq_card [Fintype V] {σ : ℕ} {hσ : 0 < σ} {d : M → M → ℝ}
    {loc : V → Fin σ → M} {G : SimpleGraph V} {t i : V} {κ : ℕ}
    {entries : List (ProfileEntry hσ d loc G t i κ)}
    (hv : IsValidTable hσ d loc G t κ i entries) :
    entries.length = (dpWalkTable hσ d loc G t κ i).card := by
  classical
  have hfin : (entries.map ProfileEntry.profile).toFinset = dpWalkTable hσ d loc G t κ i := by
    ext p
    rw [List.mem_toFinset, hv.2]
  rw [← hfin, List.toFinset_card_of_nodup hv.1, List.length_map]

/-- Bit-space required to store a single walk of `w.length + 1` vertex indices in an `n`-vertex
graph (`(w.length + 1) * (Nat.log 2 n + 1)` bits). -/
def walkSpaceBits {G : SimpleGraph V} {i t : V} (n : ℕ) (w : G.Walk i t) : ℕ :=
  (w.length + 1) * (Nat.log 2 n + 1)

/-- Bit-space required to store a DP table `Q^{(i, κ)}` (`main.tex:1024`). -/
def tableSpaceBits {σ : ℕ} {hσ : 0 < σ} {d : M → M → ℝ} {loc : V → Fin σ → M}
    {G : SimpleGraph V} {t i : V} {κ : ℕ} (n : ℕ)
    (entries : List (ProfileEntry hσ d loc G t i κ)) : ℕ :=
  (entries.map fun e ↦ walkSpaceBits n e.walk).sum

/-- Space bound for any valid DP table with `κ < n`: `≤ n_P * n * (Nat.log 2 n + 1)` bits
(Lemma 4, `main.tex:1019`). -/
theorem tableSpaceBits_le_of_isValid [Fintype V] {σ : ℕ} {hσ : 0 < σ} {d : M → M → ℝ}
    {loc : V → Fin σ → M} {G : SimpleGraph V} {t i : V} {κ : ℕ} (hκ : κ < Fintype.card V)
    {entries : List (ProfileEntry hσ d loc G t i κ)}
    (hv : IsValidTable hσ d loc G t κ i entries) :
    tableSpaceBits (Fintype.card V) entries ≤
      dpProfileCount hσ d loc G t * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) := by
  have hsum : tableSpaceBits (Fintype.card V) entries ≤
      entries.length * (Fintype.card V * (Nat.log 2 (Fintype.card V) + 1)) := by
    unfold tableSpaceBits
    have hle : ∀ x ∈ entries.map (fun e ↦ walkSpaceBits (Fintype.card V) e.walk),
        x ≤ Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) := by
      intro x hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      unfold walkSpaceBits
      exact Nat.mul_le_mul_right _ (by have := e.walk_length_le; omega)
    calc (entries.map (fun e ↦ walkSpaceBits (Fintype.card V) e.walk)).sum
        ≤ (entries.map (fun e ↦ walkSpaceBits (Fintype.card V) e.walk)).length *
            (Fintype.card V * (Nat.log 2 (Fintype.card V) + 1)) := List.sum_le_length_nsmul _ _ hle
      _ = entries.length * (Fintype.card V * (Nat.log 2 (Fintype.card V) + 1)) := by
          rw [List.length_map]
  have hlen : entries.length ≤ dpProfileCount hσ d loc G t := by
    rw [hv.length_eq_card]
    exact card_dpWalkTable_le_dpProfileCount hσ d loc G t hκ i
  calc tableSpaceBits (Fintype.card V) entries
      ≤ entries.length * (Fintype.card V * (Nat.log 2 (Fintype.card V) + 1)) := hsum
    _ ≤ dpProfileCount hσ d loc G t * (Fintype.card V * (Nat.log 2 (Fintype.card V) + 1)) :=
        Nat.mul_le_mul_right _ hlen
    _ = dpProfileCount hσ d loc G t * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) := by
        ring

/-- Compute `profileMax hσ p` by scanning all `σ` coordinates in `σ` ticks. -/
noncomputable def profileMaxM {σ : ℕ} (hσ : 0 < σ) (p : Fin σ → ℝ) : TimeM ℕ ℝ :=
  let rec go : List (Fin σ) → ℝ → TimeM ℕ ℝ
    | [], acc => ⟨acc, 0⟩
    | ℓ :: rest, acc => tmTick 1 (go rest (max acc (p ℓ)))
  go (List.finRange σ) (p ⟨0, hσ⟩)

private theorem profileMaxM_go_spec {σ : ℕ} (p : Fin σ → ℝ) (l : List (Fin σ)) (acc : ℝ) :
    (profileMaxM.go p l acc).time = l.length ∧
      (∀ ℓ ∈ l, p ℓ ≤ (profileMaxM.go p l acc).ret) ∧
      acc ≤ (profileMaxM.go p l acc).ret ∧
      ((profileMaxM.go p l acc).ret = acc ∨ ∃ ℓ ∈ l, (profileMaxM.go p l acc).ret = p ℓ) := by
  induction l generalizing acc with
  | nil =>
    exact ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil, le_rfl, Or.inl rfl⟩
  | cons ℓ rest ih =>
    obtain ⟨ht, hmem, hacc, heq⟩ := ih (max acc (p ℓ))
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [profileMaxM.go, tmTick, ht, List.length_cons]
      omega
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact (le_max_right acc (p k)).trans hacc
      · exact hmem k hk'
    · exact (le_max_left acc (p ℓ)).trans hacc
    · rcases heq with hmax | ⟨k, hk, hkeq⟩
      · rcases max_choice acc (p ℓ) with h | h
        · exact Or.inl (hmax.trans h)
        · exact Or.inr ⟨ℓ, List.mem_cons_self, hmax.trans h⟩
      · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hkeq⟩

/-- Exactness and `σ`-tick cost of `profileMaxM`. -/
theorem profileMaxM_spec {σ : ℕ} (hσ : 0 < σ) (p : Fin σ → ℝ) :
    (profileMaxM hσ p).ret = profileMax hσ p ∧ (profileMaxM hσ p).time = σ := by
  obtain ⟨ht, hmem, _, heq⟩ := profileMaxM_go_spec p (List.finRange σ) (p ⟨0, hσ⟩)
  refine ⟨le_antisymm ?_ ?_, by simpa [profileMaxM] using ht⟩
  · rcases heq with h0 | ⟨ℓ, _, hℓ⟩
    · rw [profileMaxM, h0]; exact le_profileMax hσ p ⟨0, hσ⟩
    · rw [profileMaxM, hℓ]; exact le_profileMax hσ p ℓ
  · rw [profileMax_le_iff]
    intro ℓ
    exact hmem ℓ (List.mem_finRange ℓ)

/-- Compute the full extended profile `profileExtend hσ d loc i j p'` in `σ ^ 2` ticks. -/
noncomputable def profileExtendM {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ) (loc : V → Fin σ → M)
    (i j : V) (p' : Fin σ → ℝ) : TimeM ℕ (Fin σ → ℝ) :=
  let rec go : List (Fin σ) → (Fin σ → ℝ) → TimeM ℕ (Fin σ → ℝ)
    | [], acc => ⟨acc, 0⟩
    | ℓ :: rest, acc =>
        tmBind (profileMaxM hσ (fun ℓ' ↦ d (loc i ℓ) (loc j ℓ') + p' ℓ')) fun val ↦
          go rest (Function.update acc ℓ val)
  go (List.finRange σ) (fun _ ↦ 0)

private theorem profileExtendM_go_spec {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (i j : V) (p' : Fin σ → ℝ) (l : List (Fin σ)) (acc : Fin σ → ℝ) :
    (profileExtendM.go hσ d loc i j p' l acc).time = l.length * σ ∧
      (∀ ℓ ∈ l, (profileExtendM.go hσ d loc i j p' l acc).ret ℓ =
        profileExtend hσ d loc i j p' ℓ) ∧
      (∀ ℓ ∉ l, (profileExtendM.go hσ d loc i j p' l acc).ret ℓ = acc ℓ) := by
  induction l generalizing acc with
  | nil =>
    exact ⟨by simp [profileExtendM.go], fun _ h ↦ absurd h List.not_mem_nil, fun _ _ ↦ rfl⟩
  | cons ℓ rest ih =>
    have hcoord := profileMaxM_spec hσ (fun ℓ' ↦ d (loc i ℓ) (loc j ℓ') + p' ℓ')
    obtain ⟨ht, hmem, hnot⟩ := ih (Function.update acc ℓ
      (profileMaxM hσ (fun ℓ' ↦ d (loc i ℓ) (loc j ℓ') + p' ℓ')).ret)
    refine ⟨?_, ?_, ?_⟩
    · simp only [profileExtendM.go, tmBind, hcoord.2, ht, List.length_cons]
      ring
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk'
      · by_cases hkr : k ∈ rest
        · exact hmem k hkr
        · rw [profileExtendM.go, tmBind, hnot k hkr, Function.update_self,
            profileExtend_eq_profileMax]
          exact hcoord.1
      · exact hmem k hk'
    · intro k hk
      have hkne : k ≠ ℓ := fun h ↦ hk (h ▸ List.mem_cons_self)
      have hkr : k ∉ rest := fun h ↦ hk (List.mem_cons_of_mem _ h)
      rw [profileExtendM.go, tmBind, hnot k hkr, Function.update_of_ne hkne]

/-- Exactness and `σ ^ 2`-tick cost of `profileExtendM`. -/
theorem profileExtendM_spec {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ) (loc : V → Fin σ → M)
    (i j : V) (p' : Fin σ → ℝ) :
    (profileExtendM hσ d loc i j p').ret = profileExtend hσ d loc i j p' ∧
      (profileExtendM hσ d loc i j p').time = σ ^ 2 := by
  obtain ⟨ht, hmem, _⟩ := profileExtendM_go_spec hσ d loc i j p' (List.finRange σ) (fun _ ↦ 0)
  refine ⟨funext fun ℓ ↦ hmem ℓ (List.mem_finRange ℓ), ?_⟩
  simp only [profileExtendM, ht, List.length_finRange, sq]

/-- RAM-indexed array lookup and insertion of a candidate profile entry into `(P, Q)` in `σ` ticks
(`main.tex:1025-1030`). -/
noncomputable def insertProfileM {σ : ℕ} {hσ : 0 < σ} {d : M → M → ℝ} {loc : V → Fin σ → M}
    {G : SimpleGraph V} {t i : V} {κ : ℕ}
    (acc : List (ProfileEntry hσ d loc G t i κ))
    (cand : ProfileEntry hσ d loc G t i κ) :
    TimeM ℕ (List (ProfileEntry hσ d loc G t i κ)) := by
  classical
  exact tmTick σ ⟨if cand.profile ∈ acc.map ProfileEntry.profile then acc else cand :: acc, 0⟩

private theorem insertProfileM_spec {σ : ℕ} {hσ : 0 < σ} {d : M → M → ℝ} {loc : V → Fin σ → M}
    {G : SimpleGraph V} {t i : V} {κ : ℕ}
    (acc : List (ProfileEntry hσ d loc G t i κ))
    (cand : ProfileEntry hσ d loc G t i κ)
    (hnodup : (acc.map ProfileEntry.profile).Nodup) :
    (insertProfileM acc cand).time = σ ∧
      ((insertProfileM acc cand).ret.map ProfileEntry.profile).Nodup ∧
      ∀ p, p ∈ (insertProfileM acc cand).ret.map ProfileEntry.profile ↔
        p = cand.profile ∨ p ∈ acc.map ProfileEntry.profile := by
  classical
  simp only [insertProfileM, tmTick]
  split_ifs with hmem
  · refine ⟨by omega, hnodup, fun p ↦ ?_⟩
    exact ⟨fun hp ↦ Or.inr hp, fun hp ↦ hp.elim (fun h ↦ h ▸ hmem) id⟩
  · refine ⟨by omega, ?_, fun p ↦ ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨hmem, hnodup⟩
    · simp

/-- **Lemma 3 (`lemma:laststep`, `main.tex:999-1007`) algorithm**: given a valid table
`(P^{(s, κ)}, Q^{(s, κ)})`, select a profile `p^{min}` minimizing `x_p = max_ℓ p_ℓ`, bypass any
cycles in its representative walk, and return the resulting optimal simple `s-t` path. -/
noncomputable def selectOptimalM {σ : ℕ} {hσ : 0 < σ} {d : M → M → ℝ} {loc : V → Fin σ → M}
    {G : SimpleGraph V} {t s : V} {κ : ℕ}
    (entries : List (ProfileEntry hσ d loc G t s κ)) :
    TimeM ℕ (Option { P : G.Walk s t // P.IsPath }) := by
  classical
  let rec go : List (ProfileEntry hσ d loc G t s κ) →
      ProfileEntry hσ d loc G t s κ → ℝ →
      TimeM ℕ (ProfileEntry hσ d loc G t s κ × ℝ)
    | [], best, bestVal => ⟨(best, bestVal), 0⟩
    | e :: rest, best, bestVal =>
        tmBind (profileMaxM hσ e.profile) fun v ↦
          if v < bestVal then go rest e v else go rest best bestVal
  exact match entries with
  | [] => tmTick 1 ⟨none, 0⟩
  | e₀ :: rest =>
      tmBind (profileMaxM hσ e₀.profile) fun v₀ ↦
        tmBind (go rest e₀ v₀) fun res ↦
          tmTick ((res.1.walk.length + 1) ^ 2)
            ⟨some ⟨res.1.walk.bypass, res.1.walk.bypass_isPath⟩, 0⟩

private theorem selectOptimalM_go_spec {σ : ℕ} {hσ : 0 < σ} {d : M → M → ℝ}
    {loc : V → Fin σ → M} {G : SimpleGraph V} {t s : V} {κ : ℕ}
    (l : List (ProfileEntry hσ d loc G t s κ))
    (best : ProfileEntry hσ d loc G t s κ) (bestVal : ℝ)
    (hbestVal : bestVal = profileMax hσ best.profile) :
    (selectOptimalM.go l best bestVal).time = l.length * σ ∧
      (selectOptimalM.go l best bestVal).ret.2 =
        profileMax hσ (selectOptimalM.go l best bestVal).ret.1.profile ∧
      (selectOptimalM.go l best bestVal).ret.2 ≤ bestVal ∧
      ∀ e ∈ l, (selectOptimalM.go l best bestVal).ret.2 ≤ profileMax hσ e.profile := by
  classical
  induction l generalizing best bestVal with
  | nil =>
    exact ⟨by simp [selectOptimalM.go], hbestVal, le_rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  | cons e rest ih =>
    have hv := profileMaxM_spec hσ e.profile
    simp only [selectOptimalM.go, tmBind]
    split_ifs with hlt
    · obtain ⟨ht, heq, hle, hall⟩ := ih e (profileMaxM hσ e.profile).ret hv.1
      refine ⟨by rw [hv.2, ht, List.length_cons]; ring, heq, hle.trans hlt.le, ?_⟩
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he''
      · rw [← hv.1]; exact hle
      · exact hall e' he''
    · obtain ⟨ht, heq, hle, hall⟩ := ih best bestVal hbestVal
      refine ⟨by rw [hv.2, ht, List.length_cons]; ring, heq, hle, ?_⟩
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he''
      · rw [← hv.1]; exact hle.trans (not_lt.mp hlt)
      · exact hall e' he''

/-- **Lemma 3 (`lemma:laststep`, `main.tex:999-1007`)**: given a valid table for `(s, n - 1)`,
`selectOptimalM` returns an optimal simple `s-t` path whenever `G.Reachable s t` (and `none`
otherwise), in time `≤ n_P * σ + n ^ 2 + 1` (linear in `n_P` and polynomial in `n`). -/
theorem lemma_laststep [Fintype V] {σ : ℕ} (hσ : 0 < σ) {d : M → M → ℝ}
    (hsym : ∀ x y, d x y = d y x) (hd_nonneg : ∀ x y, 0 ≤ d x y)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (s t : V)
    (entries : List (ProfileEntry hσ d loc G t s (Fintype.card V - 1)))
    (hv : IsValidTable hσ d loc G t (Fintype.card V - 1) s entries) :
    (selectOptimalM entries).time ≤
      dpProfileCount hσ d loc G t * σ + Fintype.card V ^ 2 + 1 ∧
    ((G.Reachable s t →
        ∃ Pmin : { P : G.Walk s t // P.IsPath },
          (selectOptimalM entries).ret = some Pmin ∧
          ∀ P : G.Walk s t, P.IsPath →
            weightRobustCost d hsym (locFinset loc) Pmin.1.toSubgraph.spanningCoe ≤
              weightRobustCost d hsym (locFinset loc) P.toSubgraph.spanningCoe) ∧
      (¬ G.Reachable s t → (selectOptimalM entries).ret = none)) := by
  classical
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨t⟩
  have hκ_lt : Fintype.card V - 1 < Fintype.card V := by omega
  have hlen_le : entries.length ≤ dpProfileCount hσ d loc G t := by
    rw [hv.length_eq_card]
    exact card_dpWalkTable_le_dpProfileCount hσ d loc G t hκ_lt s
  cases entries with
  | nil =>
    refine ⟨by simp [selectOptimalM, tmTick], ?_, fun _ ↦ rfl⟩
    intro hreach
    obtain ⟨w⟩ := hreach
    have hP : w.bypass.IsPath := w.bypass_isPath
    have hPlen : w.bypass.length ≤ Fintype.card V - 1 := by
      have := hP.length_lt; omega
    have hmem : walkProfile hσ d loc w.bypass ∈
        dpWalkTable hσ d loc G t (Fintype.card V - 1) s :=
      (mem_dpWalkTable_iff hσ d loc G t (Fintype.card V - 1) s _).mpr ⟨w.bypass, hPlen, rfl⟩
    have hnil := (hv.2 _).mpr hmem
    simp at hnil
  | cons e₀ rest =>
    have hv₀ := profileMaxM_spec hσ e₀.profile
    obtain ⟨ht, heq, hle₀, hall⟩ :=
      selectOptimalM_go_spec rest e₀ (profileMaxM hσ e₀.profile).ret hv₀.1
    have htime : (selectOptimalM (e₀ :: rest)).time ≤
        dpProfileCount hσ d loc G t * σ + Fintype.card V ^ 2 + 1 := by
      simp only [selectOptimalM, tmBind, tmTick, hv₀.2, ht]
      set res := (selectOptimalM.go rest e₀ (profileMaxM hσ e₀.profile).ret).ret
      have hwalk_le : res.1.walk.length + 1 ≤ Fintype.card V := by
        have := res.1.walk_length_le; omega
      have hsq : (res.1.walk.length + 1) ^ 2 ≤ Fintype.card V ^ 2 :=
        Nat.pow_le_pow_left hwalk_le 2
      have hlen1 : σ + rest.length * σ = (rest.length + 1) * σ := by ring
      have hmul : (rest.length + 1) * σ ≤ dpProfileCount hσ d loc G t * σ :=
        Nat.mul_le_mul_right σ (by simpa using hlen_le)
      omega
    refine ⟨htime, ?_, ?_⟩
    · intro _
      set res := (selectOptimalM.go rest e₀ (profileMaxM hσ e₀.profile).ret).ret
      refine ⟨⟨res.1.walk.bypass, res.1.walk.bypass_isPath⟩, rfl, ?_⟩
      intro P hP
      have hPlen : P.length ≤ Fintype.card V - 1 := by
        have := hP.length_lt; omega
      have hPmem : walkProfile hσ d loc P ∈ dpWalkTable hσ d loc G t (Fintype.card V - 1) s :=
        (mem_dpWalkTable_iff hσ d loc G t (Fintype.card V - 1) s _).mpr ⟨P, hPlen, rfl⟩
      have hmap := (hv.2 _).mpr hPmem
      obtain ⟨eP, heP_mem, heP_eq⟩ := List.mem_map.mp hmap
      have hmin_le : profileMax hσ res.1.profile ≤ profileMax hσ (walkProfile hσ d loc P) := by
        rw [← heq, ← heP_eq]
        rcases List.mem_cons.mp heP_mem with rfl | heP_rest
        · rw [← hv₀.1]; exact hle₀
        · exact hall eP heP_rest
      calc weightRobustCost d hsym (locFinset loc) res.1.walk.bypass.toSubgraph.spanningCoe
          ≤ profileMax hσ (walkProfile hσ d loc res.1.walk) :=
            weightRobustCost_bypass_le hσ hsym hd_nonneg loc res.1.walk
        _ = profileMax hσ res.1.profile := by rw [res.1.walk_profile_eq]
        _ ≤ profileMax hσ (walkProfile hσ d loc P) := hmin_le
        _ = weightRobustCost d hsym (locFinset loc) P.toSubgraph.spanningCoe :=
            profileMax_walkProfile_eq_weightRobustCost_of_isPath hσ d hsym loc hP
    · intro hnot
      exact absurd ⟨e₀.walk⟩ hnot

/-- Lift entries from layer `κ` to layer `κ + 1`, charging `1` tick per entry. -/
private noncomputable def liftEntriesM {σ : ℕ} {hσ : 0 < σ} {d : M → M → ℝ}
    {loc : V → Fin σ → M} {G : SimpleGraph V} {t i : V} {κ : ℕ} :
    List (ProfileEntry hσ d loc G t i κ) →
    TimeM ℕ (List (ProfileEntry hσ d loc G t i (κ + 1)))
  | [] => ⟨[], 0⟩
  | e :: rest =>
      tmTick 1 (tmBind (liftEntriesM rest) fun rest' ↦ ⟨{
        profile := e.profile
        walk := e.walk
        walk_length_le := Nat.le_succ_of_le e.walk_length_le
        walk_profile_eq := e.walk_profile_eq
      } :: rest', 0⟩)

private theorem liftEntriesM_spec {σ : ℕ} {hσ : 0 < σ} {d : M → M → ℝ}
    {loc : V → Fin σ → M} {G : SimpleGraph V} {t i : V} {κ : ℕ}
    (l : List (ProfileEntry hσ d loc G t i κ)) :
    (liftEntriesM l).time = l.length ∧
      (liftEntriesM l).ret.map ProfileEntry.profile = l.map ProfileEntry.profile := by
  induction l with
  | nil => simp [liftEntriesM]
  | cons e rest ih =>
    refine ⟨?_, ?_⟩
    · simp only [liftEntriesM, tmTick, tmBind, ih.1, List.length_cons]
      omega
    · simp only [liftEntriesM, tmTick, tmBind, List.map_cons, ih.2]

/-- Construct the extended `ProfileEntry` for edge `hadj : G.Adj i j` and neighbor entry `e`. -/
private noncomputable def mkConsEntry {σ : ℕ} {hσ : 0 < σ} {d : M → M → ℝ}
    {loc : V → Fin σ → M} {G : SimpleGraph V} {t i j : V} {κ : ℕ}
    (hadj : G.Adj i j) (e : ProfileEntry hσ d loc G t j κ) :
    ProfileEntry hσ d loc G t i (κ + 1) :=
  {
    profile := (profileExtendM hσ d loc i j e.profile).ret
    walk := SimpleGraph.Walk.cons hadj e.walk
    walk_length_le := Nat.succ_le_succ e.walk_length_le
    walk_profile_eq := by
      rw [walkProfile_cons, e.walk_profile_eq]
      exact (profileExtendM_spec hσ d loc i j e.profile).1.symm
  }

/-- Process all entries from a single neighbor `j` (`G.Adj i j`) into accumulator `acc`. -/
private noncomputable def dpStepNeighborM {σ : ℕ} {hσ : 0 < σ} {d : M → M → ℝ}
    {loc : V → Fin σ → M} {G : SimpleGraph V} {t i j : V} {κ : ℕ}
    (hadj : G.Adj i j) :
    List (ProfileEntry hσ d loc G t j κ) →
    List (ProfileEntry hσ d loc G t i (κ + 1)) →
    TimeM ℕ (List (ProfileEntry hσ d loc G t i (κ + 1)))
  | [], acc => ⟨acc, 0⟩
  | e :: rest, acc =>
      tmTick (profileExtendM hσ d loc i j e.profile).time
        (tmBind (insertProfileM acc (mkConsEntry hadj e)) fun acc' ↦
          dpStepNeighborM hadj rest acc')

private theorem dpStepNeighborM_spec {σ : ℕ} {hσ : 0 < σ} {d : M → M → ℝ}
    {loc : V → Fin σ → M} {G : SimpleGraph V} {t i j : V} {κ : ℕ}
    (hadj : G.Adj i j) (l : List (ProfileEntry hσ d loc G t j κ))
    (acc : List (ProfileEntry hσ d loc G t i (κ + 1)))
    (hnodup : (acc.map ProfileEntry.profile).Nodup) :
    (dpStepNeighborM hadj l acc).time = l.length * (σ ^ 2 + σ) ∧
      ((dpStepNeighborM hadj l acc).ret.map ProfileEntry.profile).Nodup ∧
      ∀ p, p ∈ (dpStepNeighborM hadj l acc).ret.map ProfileEntry.profile ↔
        p ∈ acc.map ProfileEntry.profile ∨
          ∃ p' ∈ l.map ProfileEntry.profile, profileExtend hσ d loc i j p' = p := by
  induction l generalizing acc with
  | nil =>
    exact ⟨by simp [dpStepNeighborM], hnodup, fun p ↦ by simp [dpStepNeighborM]⟩
  | cons e rest ih =>
    have hext := profileExtendM_spec hσ d loc i j e.profile
    have hins := insertProfileM_spec acc (mkConsEntry hadj e) hnodup
    obtain ⟨ht, hnd, hmem⟩ := ih (insertProfileM acc (mkConsEntry hadj e)).ret hins.2.1
    refine ⟨?_, hnd, fun p ↦ ?_⟩
    · simp only [dpStepNeighborM, tmTick, tmBind, hext.2, hins.1, ht, List.length_cons]
      ring
    · simp only [dpStepNeighborM, tmTick, tmBind]
      rw [hmem, hins.2.2]
      simp only [mkConsEntry, hext.1, List.map_cons, List.mem_cons, exists_eq_or_imp]
      tauto

/-- **Lemma 4 (`lemma:recursioncomplexity`, `main.tex:1017-1031`) algorithm**: given valid tables
for all `j : V` at step `κ`, compute `(P^{(i, κ + 1)}, Q^{(i, κ + 1)})`. -/
noncomputable def dpStepM [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ) (loc : V → Fin σ → M)
    (G : SimpleGraph V) (t : V) (κ : ℕ) (i : V)
    (prev : ∀ j : V, List (ProfileEntry hσ d loc G t j κ)) :
    TimeM ℕ (List (ProfileEntry hσ d loc G t i (κ + 1))) := by
  classical
  let rec goVerts : List V → List (ProfileEntry hσ d loc G t i (κ + 1)) →
      TimeM ℕ (List (ProfileEntry hσ d loc G t i (κ + 1)))
    | [], acc => ⟨acc, 0⟩
    | j :: rest, acc =>
        tmTick 1 <|
          if hadj : G.Adj i j then
            tmBind (dpStepNeighborM hadj (prev j) acc) fun acc' ↦ goVerts rest acc'
          else
            goVerts rest acc
  exact tmBind (liftEntriesM (prev i)) fun init ↦ goVerts (Finset.univ : Finset V).toList init

private theorem dpStepM_goVerts_spec {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) (κ : ℕ) (i : V)
    (prev : ∀ j : V, List (ProfileEntry hσ d loc G t j κ))
    (B : ℕ) (hB : ∀ j, (prev j).length ≤ B)
    (verts : List V) (acc : List (ProfileEntry hσ d loc G t i (κ + 1)))
    (hnodup : (acc.map ProfileEntry.profile).Nodup) :
    (dpStepM.goVerts hσ d loc G t κ i prev verts acc).time ≤
        verts.length * (1 + B * (σ ^ 2 + σ)) ∧
      ((dpStepM.goVerts hσ d loc G t κ i prev verts acc).ret.map ProfileEntry.profile).Nodup ∧
      ∀ p, p ∈ (dpStepM.goVerts hσ d loc G t κ i prev verts acc).ret.map ProfileEntry.profile ↔
        p ∈ acc.map ProfileEntry.profile ∨
          ∃ j ∈ verts, G.Adj i j ∧
            ∃ p' ∈ (prev j).map ProfileEntry.profile, profileExtend hσ d loc i j p' = p := by
  classical
  induction verts generalizing acc with
  | nil =>
    exact ⟨by simp [dpStepM.goVerts], hnodup, fun p ↦ by simp [dpStepM.goVerts]⟩
  | cons j rest ih =>
    simp only [dpStepM.goVerts, tmTick]
    split_ifs with hadj
    · obtain ⟨ht_nbr, hnd_nbr, hmem_nbr⟩ := dpStepNeighborM_spec hadj (prev j) acc hnodup
      obtain ⟨ht_rest, hnd_rest, hmem_rest⟩ := ih (dpStepNeighborM hadj (prev j) acc).ret hnd_nbr
      refine ⟨?_, hnd_rest, fun p ↦ ?_⟩
      · simp only [tmBind, ht_nbr, List.length_cons]
        have hlenj : (prev j).length * (σ ^ 2 + σ) ≤ B * (σ ^ 2 + σ) :=
          Nat.mul_le_mul_right _ (hB j)
        have hexp : (rest.length + 1) * (1 + B * (σ ^ 2 + σ)) =
            1 + B * (σ ^ 2 + σ) + rest.length * (1 + B * (σ ^ 2 + σ)) := by ring
        omega
      · simp only [tmBind]
        rw [hmem_rest, hmem_nbr]
        simp only [List.mem_cons]
        constructor
        · rintro ((hacc | ⟨p', hp', rfl⟩) | ⟨j', hj', hadj', p', hp', rfl⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨j, Or.inl rfl, hadj, p', hp', rfl⟩
          · exact Or.inr ⟨j', Or.inr hj', hadj', p', hp', rfl⟩
        · rintro (hacc | ⟨j', rfl | hj', hadj', p', hp', rfl⟩)
          · exact Or.inl (Or.inl hacc)
          · exact Or.inl (Or.inr ⟨p', hp', rfl⟩)
          · exact Or.inr ⟨j', hj', hadj', p', hp', rfl⟩
    · obtain ⟨ht_rest, hnd_rest, hmem_rest⟩ := ih acc hnodup
      refine ⟨?_, hnd_rest, fun p ↦ ?_⟩
      · simp only [List.length_cons]
        have hexp : (rest.length + 1) * (1 + B * (σ ^ 2 + σ)) =
            1 + B * (σ ^ 2 + σ) + rest.length * (1 + B * (σ ^ 2 + σ)) := by ring
        omega
      · rw [hmem_rest]
        simp only [List.mem_cons]
        constructor
        · rintro (hacc | ⟨j', hj', hadj', p', hp', rfl⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨j', Or.inr hj', hadj', p', hp', rfl⟩
        · rintro (hacc | ⟨j', rfl | hj', hadj', p', hp', rfl⟩)
          · exact Or.inl hacc
          · exact absurd hadj' hadj
          · exact Or.inr ⟨j', hj', hadj', p', hp', rfl⟩

/-- **Lemma 4 (`lemma:recursioncomplexity`, `main.tex:1017-1031`)**: given valid DP tables at
step `κ` (`κ + 1 < n`), `dpStepM` computes a valid table `(P^{(i, κ + 1)}, Q^{(i, κ + 1)})` in
time `≤ 4 * n * σ ^ 2 * n_P` and space `≤ n_P * n * (Nat.log 2 n + 1)` bits. -/
theorem lemma_recursioncomplexity [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) {κ : ℕ} (hκ : κ + 1 < Fintype.card V)
    (i : V) (prev : ∀ j : V, List (ProfileEntry hσ d loc G t j κ))
    (hprev : ∀ j, IsValidTable hσ d loc G t κ j (prev j)) :
    IsValidTable hσ d loc G t (κ + 1) i (dpStepM hσ d loc G t κ i prev).ret ∧
      (dpStepM hσ d loc G t κ i prev).time ≤
        4 * Fintype.card V * σ ^ 2 * dpProfileCount hσ d loc G t ∧
      tableSpaceBits (Fintype.card V) (dpStepM hσ d loc G t κ i prev).ret ≤
        dpProfileCount hσ d loc G t * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) := by
  classical
  have hB : ∀ j, (prev j).length ≤ dpProfileCount hσ d loc G t := fun j ↦ by
    rw [(hprev j).length_eq_card]
    exact card_dpWalkTable_le_dpProfileCount hσ d loc G t (by omega) j
  have hlift := liftEntriesM_spec (prev i)
  have hnodup_init : ((liftEntriesM (prev i)).ret.map ProfileEntry.profile).Nodup := by
    rw [hlift.2]; exact (hprev i).1
  obtain ⟨ht_verts, hnd_res, hmem_res⟩ := dpStepM_goVerts_spec hσ d loc G t κ i prev
    (dpProfileCount hσ d loc G t) hB (Finset.univ : Finset V).toList
    (liftEntriesM (prev i)).ret hnodup_init
  have hvalid : IsValidTable hσ d loc G t (κ + 1) i (dpStepM hσ d loc G t κ i prev).ret := by
    refine ⟨hnd_res, fun p ↦ ?_⟩
    simp only [dpStepM, tmBind]
    rw [hmem_res, hlift.2, (hprev i).2, mem_dpWalkTable_succ_iff]
    simp only [Finset.mem_toList, Finset.mem_univ, true_and]
    constructor
    · rintro (hp | ⟨j, hadj, p', hp', rfl⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨j, hadj, p', (hprev j).2 p' |>.mp hp', rfl⟩
    · rintro (hp | ⟨j, hadj, p', hp', rfl⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨j, hadj, p', (hprev j).2 p' |>.mpr hp', rfl⟩
  have htime : (dpStepM hσ d loc G t κ i prev).time ≤
      4 * Fintype.card V * σ ^ 2 * dpProfileCount hσ d loc G t := by
    simp only [dpStepM, tmBind, hlift.1]
    have hverts_len : (Finset.univ : Finset V).toList.length = Fintype.card V := by
      rw [Finset.length_toList, Finset.card_univ]
    rw [hverts_len] at ht_verts
    set n := Fintype.card V
    set nP := dpProfileCount hσ d loc G t
    have hn_ge : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨t⟩
    have hσ_ge : 1 ≤ σ := hσ
    have hσsq_ge : 1 ≤ σ ^ 2 := Nat.one_le_pow 2 σ hσ_ge
    have hσ_le_sq : σ ≤ σ ^ 2 := by nlinarith
    have hnP_ge : 1 ≤ nP := one_le_dpProfileCount hσ d loc G t
    have hpi : (prev i).length ≤ nP := hB i
    have h1 : nP ≤ n * σ ^ 2 * nP := by
      have : 1 ≤ n * σ ^ 2 := by nlinarith
      simpa using Nat.mul_le_mul_right nP this
    have h2 : n ≤ n * σ ^ 2 * nP := by
      have : 1 ≤ σ ^ 2 * nP := by nlinarith
      calc n = n * 1 := (Nat.mul_one n).symm
        _ ≤ n * (σ ^ 2 * nP) := Nat.mul_le_mul_left n this
        _ = n * σ ^ 2 * nP := by ring
    have h3 : n * (nP * (σ ^ 2 + σ)) ≤ 2 * (n * σ ^ 2 * nP) := by
      have : σ ^ 2 + σ ≤ 2 * σ ^ 2 := by omega
      calc n * (nP * (σ ^ 2 + σ))
          ≤ n * (nP * (2 * σ ^ 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
        _ = 2 * (n * σ ^ 2 * nP) := by ring
    calc (prev i).length +
          (dpStepM.goVerts hσ d loc G t κ i prev (Finset.univ : Finset V).toList
            (liftEntriesM (prev i)).ret).time
        ≤ nP + n * (1 + nP * (σ ^ 2 + σ)) := Nat.add_le_add hpi ht_verts
      _ = nP + n + n * (nP * (σ ^ 2 + σ)) := by ring
      _ ≤ n * σ ^ 2 * nP + n * σ ^ 2 * nP + 2 * (n * σ ^ 2 * nP) :=
          Nat.add_le_add (Nat.add_le_add h1 h2) h3
      _ = 4 * n * σ ^ 2 * nP := by ring
  exact ⟨hvalid, htime, tableSpaceBits_le_of_isValid hκ hvalid⟩

/-- Base DP table for `κ = 0` at vertex `i`. -/
private noncomputable def dpBaseTable {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ) (loc : V → Fin σ → M)
    (G : SimpleGraph V) (t i : V) : List (ProfileEntry hσ d loc G t i 0) := by
  classical
  exact if hit : i = t then
    [{
      profile := fun _ ↦ 0
      walk := hit ▸ SimpleGraph.Walk.nil
      walk_length_le := by subst hit; exact le_rfl
      walk_profile_eq := by subst hit; exact walkProfile_nil hσ d loc i
    }]
  else
    []

private theorem isValidTable_dpBaseTable [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t i : V) :
    IsValidTable hσ d loc G t 0 i (dpBaseTable hσ d loc G t i) := by
  classical
  unfold dpBaseTable
  split_ifs with hit
  · subst hit
    refine ⟨by simp, fun p ↦ ?_⟩
    rw [mem_dpWalkTable_zero_iff]
    simp
  · refine ⟨by simp, fun p ↦ ?_⟩
    rw [mem_dpWalkTable_zero_iff]
    simp [hit]

/-- Compute layer `κ + 1` for all vertices `i : V` given layer `κ`. -/
private noncomputable def dpLayerM [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) (κ : ℕ)
    (prev : ∀ j : V, List (ProfileEntry hσ d loc G t j κ)) :
    TimeM ℕ (∀ i : V, List (ProfileEntry hσ d loc G t i (κ + 1))) := by
  classical
  let rec go : List V → (∀ i : V, List (ProfileEntry hσ d loc G t i (κ + 1))) →
      TimeM ℕ (∀ i : V, List (ProfileEntry hσ d loc G t i (κ + 1)))
    | [], acc => ⟨acc, 0⟩
    | i :: rest, acc =>
        tmBind (dpStepM hσ d loc G t κ i prev) fun tbl ↦
          go rest (Function.update acc i tbl)
  exact go (Finset.univ : Finset V).toList (fun _ ↦ [])

private theorem dpLayerM_go_spec [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) {κ : ℕ} (hκ : κ + 1 < Fintype.card V)
    (prev : ∀ j : V, List (ProfileEntry hσ d loc G t j κ))
    (hprev : ∀ j, IsValidTable hσ d loc G t κ j (prev j))
    (verts : List V) (acc : ∀ i : V, List (ProfileEntry hσ d loc G t i (κ + 1))) :
    (dpLayerM.go hσ d loc G t κ prev verts acc).time ≤
        verts.length * (4 * Fintype.card V * σ ^ 2 * dpProfileCount hσ d loc G t) ∧
      (∀ i ∈ verts, IsValidTable hσ d loc G t (κ + 1) i
        ((dpLayerM.go hσ d loc G t κ prev verts acc).ret i)) ∧
      (∀ i ∉ verts, (dpLayerM.go hσ d loc G t κ prev verts acc).ret i = acc i) := by
  classical
  induction verts generalizing acc with
  | nil =>
    exact ⟨by simp [dpLayerM.go], fun _ h ↦ absurd h List.not_mem_nil, fun _ _ ↦ rfl⟩
  | cons i rest ih =>
    obtain ⟨hval_i, ht_i, _⟩ := lemma_recursioncomplexity hσ d loc G t hκ i prev hprev
    obtain ⟨ht_rest, hval_rest, hnot_rest⟩ :=
      ih (Function.update acc i (dpStepM hσ d loc G t κ i prev).ret)
    refine ⟨?_, ?_, ?_⟩
    · simp only [dpLayerM.go, tmBind, List.length_cons]
      have hexp : (rest.length + 1) * (4 * Fintype.card V * σ ^ 2 * dpProfileCount hσ d loc G t) =
          4 * Fintype.card V * σ ^ 2 * dpProfileCount hσ d loc G t +
            rest.length * (4 * Fintype.card V * σ ^ 2 * dpProfileCount hσ d loc G t) := by ring
      omega
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · by_cases hvr : v ∈ rest
        · exact hval_rest v hvr
        · simp only [dpLayerM.go, tmBind]
          rw [hnot_rest v hvr, Function.update_self]
          exact hval_i
      · exact hval_rest v hv'
    · intro v hv
      have hvne : v ≠ i := fun h ↦ hv (h ▸ List.mem_cons_self)
      have hvr : v ∉ rest := fun h ↦ hv (List.mem_cons_of_mem _ h)
      simp only [dpLayerM.go, tmBind]
      rw [hnot_rest v hvr, Function.update_of_ne hvne]

/-- Full memoization table built up to layer `κ` (`0 ≤ κ < n`), storing layers `0..κ`. -/
noncomputable def dpBuildMemoM [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) :
    ∀ κ : ℕ, TimeM ℕ (∀ k : Fin (κ + 1), ∀ i : V, List (ProfileEntry hσ d loc G t i k.1))
  | 0 =>
      tmTick (Fintype.card V) ⟨fun k i ↦
        castEntries (Nat.lt_one_iff.mp k.2).symm (dpBaseTable hσ d loc G t i), 0⟩
  | κ + 1 =>
      tmBind (dpBuildMemoM hσ d loc G t κ) fun prevMemo ↦
        tmBind (dpLayerM hσ d loc G t κ (prevMemo ⟨κ, Nat.lt_succ_self κ⟩)) fun nextLayer ↦
          ⟨fun k i ↦
            if hk : k.1 < κ + 1 then
              prevMemo ⟨k.1, hk⟩ i
            else
              castEntries (show κ + 1 = k.1 by have := k.2; omega) (nextLayer i), 0⟩

/-- Total bit-space of a memoization table covering layers `0..κ` across all vertices `i : V`. -/
def memoSpaceBits [Fintype V] {σ : ℕ} {hσ : 0 < σ} {d : M → M → ℝ} {loc : V → Fin σ → M}
    {G : SimpleGraph V} {t : V} {κ : ℕ}
    (memo : ∀ k : Fin (κ + 1), ∀ i : V, List (ProfileEntry hσ d loc G t i k.1)) : ℕ :=
  ∑ k : Fin (κ + 1), ∑ i : V, tableSpaceBits (Fintype.card V) (memo k i)

private theorem dpBuildMemoM_spec [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) (κ : ℕ) (hκ : κ < Fintype.card V) :
    (∀ k : Fin (κ + 1), ∀ i : V,
        IsValidTable hσ d loc G t k.1 i ((dpBuildMemoM hσ d loc G t κ).ret k i)) ∧
      (dpBuildMemoM hσ d loc G t κ).time ≤
        Fintype.card V + κ * (4 * Fintype.card V ^ 2 * σ ^ 2 * dpProfileCount hσ d loc G t) := by
  classical
  induction κ with
  | zero =>
    refine ⟨fun k i ↦ ?_, by simp [dpBuildMemoM, tmTick]⟩
    rcases k with ⟨kval, hlt⟩
    have hk : kval = 0 := Nat.lt_one_iff.mp hlt
    subst hk
    simpa [dpBuildMemoM, tmTick, castEntries_rfl] using isValidTable_dpBaseTable hσ d loc G t i
  | succ κ ih =>
    obtain ⟨hprev_val, hprev_time⟩ := ih (by omega)
    obtain ⟨hlay_time, hlay_val, _⟩ := dpLayerM_go_spec hσ d loc G t hκ
      ((dpBuildMemoM hσ d loc G t κ).ret ⟨κ, Nat.lt_succ_self κ⟩)
      (hprev_val ⟨κ, Nat.lt_succ_self κ⟩) (Finset.univ : Finset V).toList (fun _ ↦ [])
    have hverts_len : (Finset.univ : Finset V).toList.length = Fintype.card V := by
      rw [Finset.length_toList, Finset.card_univ]
    rw [hverts_len] at hlay_time
    refine ⟨fun k i ↦ ?_, ?_⟩
    · simp only [dpBuildMemoM, tmBind]
      split_ifs with hk
      · exact hprev_val ⟨k.1, hk⟩ i
      · rcases k with ⟨kval, hlt⟩
        dsimp only at hk
        have heq : kval = κ + 1 := by omega
        subst heq
        simpa [dpLayerM, castEntries_rfl] using
          hlay_val i (Finset.mem_toList.mpr (Finset.mem_univ i))
    · simp only [dpBuildMemoM, tmBind, dpLayerM]
      have hmul : Fintype.card V * (4 * Fintype.card V * σ ^ 2 * dpProfileCount hσ d loc G t) =
          4 * Fintype.card V ^ 2 * σ ^ 2 * dpProfileCount hσ d loc G t := by ring
      have hexp : (κ + 1) * (4 * Fintype.card V ^ 2 * σ ^ 2 * dpProfileCount hσ d loc G t) =
          κ * (4 * Fintype.card V ^ 2 * σ ^ 2 * dpProfileCount hσ d loc G t) +
            4 * Fintype.card V ^ 2 * σ ^ 2 * dpProfileCount hσ d loc G t := by ring
      omega

/-- Result bundle of `dpSolveM`: the computed optimal simple `s-t` path (if `s` and `t` are
connected) together with the full memoization table for space accounting. -/
structure DPSolveResult [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ) (loc : V → Fin σ → M)
    (G : SimpleGraph V) (s t : V) where
  /-- The full DP memoization table across layers `0 .. n - 1` and vertices `V`. -/
  memo : ∀ k : Fin ((Fintype.card V - 1) + 1), ∀ i : V, List (ProfileEntry hσ d loc G t i k.1)
  /-- The output optimal simple `s-t` path (`none` iff `s` and `t` are disconnected). -/
  path : Option { P : G.Walk s t // P.IsPath }

/-- **Theorem 5 (`thm:dp`, `main.tex:1034-1040`) algorithm**: build the DP memoization table up to
layer `n - 1` and run `selectOptimalM` on `(s, n - 1)`. -/
noncomputable def dpSolveM [Fintype V] {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ) (loc : V → Fin σ → M)
    (G : SimpleGraph V) (s t : V) : TimeM ℕ (DPSolveResult hσ d loc G s t) :=
  tmBind (dpBuildMemoM hσ d loc G t (Fintype.card V - 1)) fun memo ↦
    tmBind (selectOptimalM (memo ⟨Fintype.card V - 1, Nat.lt_succ_self _⟩ s)) fun path ↦
      ⟨{ memo := memo, path := path }, 0⟩

/-- **Theorem 5 (`thm:dp`, `main.tex:1034-1040`)**: `ROBUST-SP` is solved optimally by `dpSolveM`
in time `O(n ^ 3 * σ ^ 2 * n_P)` (explicitly `≤ 7 * n ^ 3 * σ ^ 2 * n_P` ticks) and space
`O(n_P * n ^ 3 * log n)` (explicitly `≤ n_P * n ^ 3 * (Nat.log 2 n + 1)` bits). -/
theorem theorem_dp [Fintype V] {σ : ℕ} (hσ : 0 < σ) {d : M → M → ℝ}
    (hsym : ∀ x y, d x y = d y x) (hd_nonneg : ∀ x y, 0 ≤ d x y)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (s t : V) :
    (dpSolveM hσ d loc G s t).time ≤
        7 * Fintype.card V ^ 3 * σ ^ 2 * dpProfileCount hσ d loc G t ∧
      memoSpaceBits (dpSolveM hσ d loc G s t).ret.memo ≤
        dpProfileCount hσ d loc G t * Fintype.card V ^ 3 * (Nat.log 2 (Fintype.card V) + 1) ∧
      ((G.Reachable s t →
          ∃ Pmin : { P : G.Walk s t // P.IsPath },
            (dpSolveM hσ d loc G s t).ret.path = some Pmin ∧
            ∀ P : G.Walk s t, P.IsPath →
              weightRobustCost d hsym (locFinset loc) Pmin.1.toSubgraph.spanningCoe ≤
                weightRobustCost d hsym (locFinset loc) P.toSubgraph.spanningCoe) ∧
        (¬ G.Reachable s t → (dpSolveM hσ d loc G s t).ret.path = none)) := by
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨t⟩
  have hκ_lt : Fintype.card V - 1 < Fintype.card V := by omega
  obtain ⟨hmemo_val, hmemo_time⟩ := dpBuildMemoM_spec hσ d loc G t (Fintype.card V - 1) hκ_lt
  obtain ⟨hsel_time, hsel_opt⟩ := lemma_laststep hσ hsym hd_nonneg loc G s t
    ((dpBuildMemoM hσ d loc G t (Fintype.card V - 1)).ret
      ⟨Fintype.card V - 1, Nat.lt_succ_self _⟩ s)
    (hmemo_val ⟨Fintype.card V - 1, Nat.lt_succ_self _⟩ s)
  have htime : (dpSolveM hσ d loc G s t).time ≤
      7 * Fintype.card V ^ 3 * σ ^ 2 * dpProfileCount hσ d loc G t := by
    simp only [dpSolveM, tmBind, add_zero]
    set n := Fintype.card V
    set nP := dpProfileCount hσ d loc G t
    have hn_ge : 1 ≤ n := hn_pos
    have hσ_ge : 1 ≤ σ := hσ
    have hn3_ge : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn_ge
    have hσsq_ge : 1 ≤ σ ^ 2 := Nat.one_le_pow 2 σ hσ_ge
    have hnP_ge : 1 ≤ nP := one_le_dpProfileCount hσ d loc G t
    have h1 : (n - 1) * (4 * n ^ 2 * σ ^ 2 * nP) ≤ 4 * (n ^ 3 * σ ^ 2 * nP) := by
      calc (n - 1) * (4 * n ^ 2 * σ ^ 2 * nP)
          ≤ n * (4 * n ^ 2 * σ ^ 2 * nP) := Nat.mul_le_mul_right _ (Nat.sub_le n 1)
        _ = 4 * (n ^ 3 * σ ^ 2 * nP) := by ring
    have h3 : nP * σ ≤ n ^ 3 * σ ^ 2 * nP := by
      have hmul1 : 1 ≤ n ^ 3 * σ := by nlinarith
      calc nP * σ = 1 * (nP * σ) := (Nat.one_mul _).symm
        _ ≤ (n ^ 3 * σ) * (nP * σ) := Nat.mul_le_mul_right _ hmul1
        _ = n ^ 3 * σ ^ 2 * nP := by ring
    have hsum_le : n + (n - 1) * (4 * n ^ 2 * σ ^ 2 * nP) + (nP * σ + n ^ 2 + 1) ≤
        7 * n ^ 3 * σ ^ 2 * nP := by
      by_cases hn1 : n = 1
      · rw [hn1]
        have hσnP : 1 ≤ σ ^ 2 * nP := by nlinarith
        have hmul_σ : nP * σ ≤ σ ^ 2 * nP := by
          calc nP * σ = σ * nP := by ring
            _ ≤ σ * σ * nP := Nat.mul_le_mul_right nP (Nat.le_mul_of_pos_right σ hσ)
            _ = σ ^ 2 * nP := by ring
        simp only [Nat.sub_self, zero_mul, one_pow, mul_one]
        calc 1 + 0 + (nP * σ + 1 + 1) = nP * σ + 3 := by ring
          _ ≤ σ ^ 2 * nP + 3 * (σ ^ 2 * nP) := by omega
          _ ≤ 7 * (σ ^ 2 * nP) := by omega
          _ = 7 * σ ^ 2 * nP := by ring
      · have hn2 : 2 ≤ n := by omega
        have hn_cube : n + n ^ 2 + 1 ≤ 2 * n ^ 3 := by nlinarith
        have hcomb : n + n ^ 2 + 1 ≤ 2 * (n ^ 3 * σ ^ 2 * nP) := by
          have hσnP : 1 ≤ σ ^ 2 * nP := by nlinarith
          calc n + n ^ 2 + 1 ≤ 2 * n ^ 3 := hn_cube
            _ = 2 * n ^ 3 * 1 := (Nat.mul_one _).symm
            _ ≤ 2 * n ^ 3 * (σ ^ 2 * nP) := Nat.mul_le_mul_left _ hσnP
            _ = 2 * (n ^ 3 * σ ^ 2 * nP) := by ring
        calc n + (n - 1) * (4 * n ^ 2 * σ ^ 2 * nP) + (nP * σ + n ^ 2 + 1)
            = (n + n ^ 2 + 1) + (n - 1) * (4 * n ^ 2 * σ ^ 2 * nP) + nP * σ := by ring
          _ ≤ 2 * (n ^ 3 * σ ^ 2 * nP) + 4 * (n ^ 3 * σ ^ 2 * nP) + n ^ 3 * σ ^ 2 * nP :=
              Nat.add_le_add (Nat.add_le_add hcomb h1) h3
          _ = 7 * n ^ 3 * σ ^ 2 * nP := by ring
    exact (Nat.add_le_add hmemo_time hsel_time).trans hsum_le
  have hspace : memoSpaceBits (dpSolveM hσ d loc G s t).ret.memo ≤
      dpProfileCount hσ d loc G t * Fintype.card V ^ 3 * (Nat.log 2 (Fintype.card V) + 1) := by
    simp only [dpSolveM, tmBind, memoSpaceBits]
    have hlayer_bound : ∀ k : Fin ((Fintype.card V - 1) + 1), ∀ i : V,
        tableSpaceBits (Fintype.card V)
          ((dpBuildMemoM hσ d loc G t (Fintype.card V - 1)).ret k i) ≤
          dpProfileCount hσ d loc G t * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) := by
      intro k i
      have hk_lt : k.1 < Fintype.card V := by have := k.2; omega
      exact tableSpaceBits_le_of_isValid hk_lt (hmemo_val k i)
    have hcard_k : Fintype.card (Fin ((Fintype.card V - 1) + 1)) = Fintype.card V := by
      rw [Fintype.card_fin]; omega
    calc ∑ k : Fin ((Fintype.card V - 1) + 1), ∑ i : V,
            tableSpaceBits (Fintype.card V)
              ((dpBuildMemoM hσ d loc G t (Fintype.card V - 1)).ret k i)
        ≤ ∑ _k : Fin ((Fintype.card V - 1) + 1), ∑ _i : V,
            (dpProfileCount hσ d loc G t * Fintype.card V *
              (Nat.log 2 (Fintype.card V) + 1)) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hlayer_bound k i
      _ = Fintype.card V * (Fintype.card V *
            (dpProfileCount hσ d loc G t * Fintype.card V *
              (Nat.log 2 (Fintype.card V) + 1))) := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_k]
      _ = dpProfileCount hσ d loc G t * Fintype.card V ^ 3 *
            (Nat.log 2 (Fintype.card V) + 1) := by ring
  exact ⟨htime, hspace, hsel_opt⟩

/-- **Observation 3 (`obs:dp`, `main.tex:1043-1046`)**: `ROBUST-SP` is solved optimally by
`dpSolveM` in time `O(n ^ 3 * σ ^ 2 * (n_val) ^ σ)` (explicitly
`≤ 7 * n ^ 3 * σ ^ 2 * (n_val) ^ σ` ticks). -/
theorem obs_dp [Fintype V] {σ : ℕ} (hσ : 0 < σ) {d : M → M → ℝ}
    (hsym : ∀ x y, d x y = d y x) (hd_nonneg : ∀ x y, 0 ≤ d x y)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (s t : V) :
    (dpSolveM hσ d loc G s t).time ≤
        7 * Fintype.card V ^ 3 * σ ^ 2 * (dpValCount hσ d loc G t) ^ σ ∧
      ((G.Reachable s t →
          ∃ Pmin : { P : G.Walk s t // P.IsPath },
            (dpSolveM hσ d loc G s t).ret.path = some Pmin ∧
            ∀ P : G.Walk s t, P.IsPath →
              weightRobustCost d hsym (locFinset loc) Pmin.1.toSubgraph.spanningCoe ≤
                weightRobustCost d hsym (locFinset loc) P.toSubgraph.spanningCoe) ∧
        (¬ G.Reachable s t → (dpSolveM hσ d loc G s t).ret.path = none)) := by
  obtain ⟨htime, _, hopt⟩ := theorem_dp hσ hsym hd_nonneg loc G s t
  have hle := dpProfileCount_le_dpValCount_pow hσ d loc G t
  exact ⟨htime.trans (Nat.mul_le_mul_left _ hle), hopt⟩

/-- **Small-metric polynomial-time corollary (`main.tex:1047`)**: when `M` is finite and
`d x x = 0`, `dpSolveM` solves `ROBUST-SP` optimally in time
`≤ 7 * n ^ 3 * σ ^ 2 * (n ^ (|M| * (|M| - 1) / 2)) ^ σ`. -/
theorem theorem_dp_small_metric [Fintype V] [Fintype M] {σ : ℕ} (hσ : 0 < σ) {d : M → M → ℝ}
    (hsym : ∀ x y, d x y = d y x) (hd_nonneg : ∀ x y, 0 ≤ d x y) (hself : ∀ x, d x x = 0)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (s t : V) :
    (dpSolveM hσ d loc G s t).time ≤
        7 * Fintype.card V ^ 3 * σ ^ 2 *
          ((Fintype.card V) ^ (Fintype.card M * (Fintype.card M - 1) / 2)) ^ σ ∧
      ((G.Reachable s t →
          ∃ Pmin : { P : G.Walk s t // P.IsPath },
            (dpSolveM hσ d loc G s t).ret.path = some Pmin ∧
            ∀ P : G.Walk s t, P.IsPath →
              weightRobustCost d hsym (locFinset loc) Pmin.1.toSubgraph.spanningCoe ≤
                weightRobustCost d hsym (locFinset loc) P.toSubgraph.spanningCoe) ∧
        (¬ G.Reachable s t → (dpSolveM hσ d loc G s t).ret.path = none)) := by
  obtain ⟨htime, hopt⟩ := obs_dp hσ hsym hd_nonneg loc G s t
  have hval := dpValCount_le_small_metric hσ d hsym hself loc G t
  exact ⟨htime.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hval σ)), hopt⟩

/-- **Integer-weight corollary (`main.tex:1047`)**: when every pairwise weight `d x y` is a natural
number at most `D` (`1 ≤ D`), `dpSolveM` solves `ROBUST-SP` optimally in time
`≤ 7 * n ^ 3 * σ ^ 2 * (n * D) ^ σ`. -/
theorem theorem_dp_integer_weights [Fintype V] {σ D : ℕ} (hσ : 0 < σ) (hD : 1 ≤ D)
    {d : M → M → ℝ} (hsym : ∀ x y, d x y = d y x) (hd_nonneg : ∀ x y, 0 ≤ d x y)
    (hint : ∀ x y, ∃ k : ℕ, k ≤ D ∧ d x y = (k : ℝ))
    (loc : V → Fin σ → M) (G : SimpleGraph V) (s t : V) :
    (dpSolveM hσ d loc G s t).time ≤
        7 * Fintype.card V ^ 3 * σ ^ 2 * (Fintype.card V * D) ^ σ ∧
      ((G.Reachable s t →
          ∃ Pmin : { P : G.Walk s t // P.IsPath },
            (dpSolveM hσ d loc G s t).ret.path = some Pmin ∧
            ∀ P : G.Walk s t, P.IsPath →
              weightRobustCost d hsym (locFinset loc) Pmin.1.toSubgraph.spanningCoe ≤
                weightRobustCost d hsym (locFinset loc) P.toSubgraph.spanningCoe) ∧
        (¬ G.Reachable s t → (dpSolveM hσ d loc G s t).ret.path = none)) := by
  obtain ⟨htime, hopt⟩ := obs_dp hσ hsym hd_nonneg loc G s t
  have hval := dpValCount_le_integer_weights hσ hD d hsym hint loc G t
  exact ⟨htime.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hval σ)), hopt⟩

/-- **Theorem 5 (`thm:dp`, `main.tex:1034-1040`) stated directly for `Finset`-valued uncertainty
sets `U : V → Finset M`**: given nonempty `U i` with `|U i| ≤ σ` (`0 < σ`), there is an indexed
encoding `loc` with `locFinset loc = U` such that `dpSolveM` solves `ROBUST-SP` optimally in time
`≤ 7 * n ^ 3 * σ ^ 2 * n_P` and space `≤ n_P * n ^ 3 * (Nat.log 2 n + 1)`. -/
theorem theorem_dp_finset [Fintype V] {σ : ℕ} (hσ : 0 < σ) {d : M → M → ℝ}
    (hsym : ∀ x y, d x y = d y x) (hd_nonneg : ∀ x y, 0 ≤ d x y)
    (U : V → Finset M) (hU : ∀ i, (U i).Nonempty) (hcard : ∀ i, (U i).card ≤ σ)
    (G : SimpleGraph V) (s t : V) :
    ∃ loc : V → Fin σ → M,
      (∀ i, locFinset loc i = U i) ∧
      (dpSolveM hσ d loc G s t).time ≤
        7 * Fintype.card V ^ 3 * σ ^ 2 * dpProfileCount hσ d loc G t ∧
      memoSpaceBits (dpSolveM hσ d loc G s t).ret.memo ≤
        dpProfileCount hσ d loc G t * Fintype.card V ^ 3 * (Nat.log 2 (Fintype.card V) + 1) ∧
      ((G.Reachable s t →
          ∃ Pmin : { P : G.Walk s t // P.IsPath },
            (dpSolveM hσ d loc G s t).ret.path = some Pmin ∧
            ∀ P : G.Walk s t, P.IsPath →
              weightRobustCost d hsym U Pmin.1.toSubgraph.spanningCoe ≤
                weightRobustCost d hsym U P.toSubgraph.spanningCoe) ∧
        (¬ G.Reachable s t → (dpSolveM hσ d loc G s t).ret.path = none)) := by
  obtain ⟨loc, hloc⟩ := exists_loc_surj U hU hcard
  have hfun : locFinset loc = U := funext hloc
  obtain ⟨htime, hspace, hopt⟩ := theorem_dp hσ hsym hd_nonneg loc G s t
  rw [hfun] at hopt
  exact ⟨loc, hloc, htime, hspace, hopt⟩

end DPAlgorithms

end Papers.arxiv_2206_08187
