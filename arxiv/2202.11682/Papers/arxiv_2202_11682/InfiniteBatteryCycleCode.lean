module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Omur Ozel, Aylin Yener, Sennur Ulukus,
"State Amplification and Masking While Timely Updating", arXiv:2202.11682 (v1),
https://arxiv.org/abs/2202.11682. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2202_11682.InfiniteBatteryCoding
public import PaperLib.InformationTheory.Entropy.Typicality

import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_2202_11682.RenewalAoI

/-!
# Deterministic Cycle Codebooks for Save-and-Transmit Infinite-Battery Coding

Deterministic binary cycle encoding `encodeCycles`, peak and average AoI bounds, good energy event
`goodEnergyEvent`, energy feasibility under `goodEnergyEvent`, stretched-exponential outage bounds,
and finite-support strong-typicality probability estimates for `arXiv:2202.11682v1`.

All theorems are proved under standard Lean axioms only.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2202_11682

section SaveAndTransmitEngine

/-- Prefix sum of the first `j` shifted cycle lengths `(v i).1 + 1`. -/
def cyclePrefix {n K : ℕ} (v : Fin n → Fin K) (j : ℕ) : ℕ :=
  ∑ i : Fin n with i.1 < j, ((v i).1 + 1)

/-- Definitional unfolding of `cyclePrefix`. -/
lemma cyclePrefix_def {n K : ℕ} (v : Fin n → Fin K) (j : ℕ) :
    cyclePrefix v j = ∑ i : Fin n with i.1 < j, ((v i).1 + 1) := by rfl

private lemma cyclePrefix_zero {n K : ℕ} (v : Fin n → Fin K) : cyclePrefix v 0 = 0 := by
  simp [cyclePrefix]

private lemma cyclePrefix_succ {n K : ℕ} (v : Fin n → Fin K) {j : ℕ} (hj : j < n) :
    cyclePrefix v (j + 1) = cyclePrefix v j + ((v ⟨j, hj⟩).1 + 1) := by
  unfold cyclePrefix
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ i.1 < j) ({⟨j, hj⟩} : Finset (Fin n)) :=
    Finset.disjoint_singleton_right.mpr (by simp)
  have heq : (Finset.univ.filter fun i : Fin n ↦ i.1 < j + 1) =
      (Finset.univ.filter fun i : Fin n ↦ i.1 < j) ∪ {⟨j, hj⟩} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Fin.ext_iff]; omega
  rw [heq, Finset.sum_union hdisj, Finset.sum_singleton]

private lemma cyclePrefix_strictMono {n K : ℕ} (v : Fin n → Fin K)
    {j₁ j₂ : ℕ} (h12 : j₁ < j₂) (h2 : j₂ ≤ n) :
    cyclePrefix v j₁ < cyclePrefix v j₂ := by
  induction j₂ with
  | zero => omega
  | succ k ih =>
    rw [cyclePrefix_succ v (by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h12) with hlt | rfl
    · have := ih hlt (by omega); omega
    · omega

private lemma cyclePrefix_mono {n K : ℕ} (v : Fin n → Fin K)
    {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (h2 : j₂ ≤ n) :
    cyclePrefix v j₁ ≤ cyclePrefix v j₂ := by
  rcases h12.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (cyclePrefix_strictMono v hlt h2).le

/-- Total prefix sum over all `n` cycles. -/
lemma cyclePrefix_total {n K : ℕ} (v : Fin n → Fin K) :
    cyclePrefix v n = ∑ i : Fin n, ((v i).1 + 1) := by
  unfold cyclePrefix
  have : (Finset.univ.filter fun i : Fin n ↦ i.1 < n) = Finset.univ := by
    ext i; simp
  rw [this]

/-- Deterministic save-and-transmit binary codeword associated with a cycle vector
`v : Fin n → Fin K`:
- Saving phase `[0, numSav * d)`: periodic updates at spacing `d` (ending at `S - 1`).
- Message phase `[S, S + L(v))`: updates at `S + cyclePrefix v (j + 1) - 1` for `j < n`.
- Tail phase `[S + L(v), N)`: periodic updates at spacing `K_pad`, plus a forced update at `N - 1`.
-/
def encodeCycles (d numSav K_pad N : ℕ) {n K : ℕ} (v : Fin n → Fin K) : Fin N → Bool :=
  fun t ↦
    let S := numSav * d
    let L := cyclePrefix v n
    if t.1 < S then
      decide ((t.1 + 1) % d = 0)
    else if t.1 < S + L then
      decide (∃ j : Fin n, t.1 - S + 1 = cyclePrefix v (j.1 + 1))
    else
      decide (t.1 + 1 = N ∨ (t.1 - (S + L) + 1) % K_pad = 0)

/-- The last slot `N - 1` of `encodeCycles` is always `true`. -/
lemma encodeCycles_last_true {d numSav K_pad N n K : ℕ} (hN : 0 < N)
    {v : Fin n → Fin K} (hfit : numSav * d + cyclePrefix v n < N) :
    encodeCycles d numSav K_pad N v ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = true := by
  unfold encodeCycles; dsimp only
  have h1 : ¬(N - 1 < numSav * d) := by omega
  have h2 : ¬(N - 1 < numSav * d + cyclePrefix v n) := by omega
  simp only [h1, h2, ↓reduceIte, decide_eq_true_eq]
  left; omega

private lemma encodeCycles_msg_iff {d numSav K_pad N n K : ℕ} (v : Fin n → Fin K)
    {t : Fin N} (hlo : numSav * d ≤ t.1) (hhi : t.1 < numSav * d + cyclePrefix v n) :
    encodeCycles d numSav K_pad N v t = true ↔
      ∃ j : Fin n, t.1 - numSav * d + 1 = cyclePrefix v (j.1 + 1) := by
  unfold encodeCycles; dsimp only
  have h1 : ¬(t.1 < numSav * d) := by omega
  simp only [h1, hhi, ↓reduceIte, decide_eq_true_eq]

/-- Injectivity of `encodeCycles` on cycle vectors fitting inside `[S, N - 1)`. -/
lemma encodeCycles_injective {d numSav K_pad N n K : ℕ}
    {v₁ v₂ : Fin n → Fin K}
    (h1 : numSav * d + cyclePrefix v₁ n < N) (h2 : numSav * d + cyclePrefix v₂ n < N)
    (heq : encodeCycles d numSav K_pad N v₁ = encodeCycles d numSav K_pad N v₂) :
    v₁ = v₂ := by
  let S := numSav * d
  have hS : S = numSav * d := rfl
  have hprefix : ∀ m : ℕ, (hm : m ≤ n) → ∀ j : ℕ, (hj : j < m) →
      v₁ ⟨j, lt_of_lt_of_le hj hm⟩ = v₂ ⟨j, lt_of_lt_of_le hj hm⟩ := by
    intro m
    induction m with
    | zero => intro _ _ hj; omega
    | succ m ih =>
      intro hm
      have hm_lt : m < n := by omega
      have hprev : ∀ j : ℕ, (hj : j < m) →
          v₁ ⟨j, lt_of_lt_of_le hj hm_lt.le⟩ = v₂ ⟨j, lt_of_lt_of_le hj hm_lt.le⟩ :=
        ih hm_lt.le
      have hPprev : cyclePrefix v₁ m = cyclePrefix v₂ m := by
        unfold cyclePrefix
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i.1 < m := (Finset.mem_filter.mp hi).2
        have := hprev i.1 him
        exact congrArg (fun a : Fin K ↦ a.1 + 1) (by simpa using this)
      have hm_eq : v₁ ⟨m, hm_lt⟩ = v₂ ⟨m, hm_lt⟩ := by
        have hstep : ∀ (u₁ u₂ : Fin n → Fin K),
            numSav * d + cyclePrefix u₁ n < N → numSav * d + cyclePrefix u₂ n < N →
            encodeCycles d numSav K_pad N u₁ = encodeCycles d numSav K_pad N u₂ →
            cyclePrefix u₁ m = cyclePrefix u₂ m →
            (u₁ ⟨m, hm_lt⟩).1 ≤ (u₂ ⟨m, hm_lt⟩).1 := by
          intro u₁ u₂ hu1 hu2 hequ hPm
          by_contra hlt; push Not at hlt
          have hP2_lt : cyclePrefix u₂ (m + 1) < cyclePrefix u₁ (m + 1) := by
            rw [cyclePrefix_succ u₁ hm_lt, cyclePrefix_succ u₂ hm_lt, hPm]; omega
          have hP2_pos : 0 < cyclePrefix u₂ (m + 1) := by
            rw [cyclePrefix_succ u₂ hm_lt]; omega
          have hP2_le : cyclePrefix u₂ (m + 1) ≤ cyclePrefix u₂ n :=
            cyclePrefix_mono u₂ hm le_rfl
          have htN : S + cyclePrefix u₂ (m + 1) - 1 < N := by omega
          let t : Fin N := ⟨S + cyclePrefix u₂ (m + 1) - 1, htN⟩
          have ht_val : t.1 = numSav * d + cyclePrefix u₂ (m + 1) - 1 := rfl
          have ht_u2 : encodeCycles d numSav K_pad N u₂ t = true := by
            rw [encodeCycles_msg_iff u₂ (by omega) (by omega)]
            exact ⟨⟨m, hm_lt⟩, by rw [ht_val]; dsimp only; omega⟩
          have ht_u1 : encodeCycles d numSav K_pad N u₁ t = true := by rw [hequ]; exact ht_u2
          have hP2_lt_u1n : cyclePrefix u₂ (m + 1) ≤ cyclePrefix u₁ n :=
            hP2_lt.le.trans (cyclePrefix_mono u₁ hm le_rfl)
          rw [encodeCycles_msg_iff u₁ (by omega) (by omega)] at ht_u1
          obtain ⟨j, hj⟩ := ht_u1
          rw [ht_val] at hj
          have hjeq : cyclePrefix u₁ (j.1 + 1) = cyclePrefix u₂ (m + 1) := by omega
          rcases lt_trichotomy j.1 m with hjm | rfl | hmj
          · have hle : cyclePrefix u₁ (j.1 + 1) ≤ cyclePrefix u₁ m :=
              cyclePrefix_mono u₁ (by omega) hm_lt.le
            rw [hPm, hjeq, cyclePrefix_succ u₂ hm_lt] at hle; omega
          · omega
          · have hlt' : cyclePrefix u₁ (m + 1) < cyclePrefix u₁ (j.1 + 1) :=
              cyclePrefix_strictMono u₁ (by omega) j.2
            omega
        exact Fin.ext (le_antisymm (hstep v₁ v₂ h1 h2 heq hPprev)
          (hstep v₂ v₁ h2 h1 heq.symm hPprev.symm))
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjm | rfl
      · exact hprev j hjm
      · exact hm_eq
  funext j; exact hprefix n le_rfl j.1 j.2

/-- Lower bound on the update count of `encodeCycles`. -/
lemma blockUpdateCount_encodeCycles_ge {d numSav K_pad N n K : ℕ} (hN : 0 < N)
    {v : Fin n → Fin K} (hfit : numSav * d + cyclePrefix v n < N) :
    n ≤ blockUpdateCount (encodeCycles d numSav K_pad N v) := by
  let x := encodeCycles d numSav K_pad N v
  have hlast : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = true := encodeCycles_last_true hN hfit
  rw [blockUpdateCount_eq_sum_of_last_true hN hlast]
  have hcard : (∑ t : Fin N, if x t then 1 else 0) =
      (Finset.univ.filter fun t : Fin N ↦ x t = true).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hcard]
  let f : Fin n → Fin N := fun j ↦ ⟨numSav * d + cyclePrefix v (j.1 + 1) - 1, by
    have hle : cyclePrefix v (j.1 + 1) ≤ cyclePrefix v n := cyclePrefix_mono v (by omega) le_rfl
    omega⟩
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    have hval : numSav * d + cyclePrefix v (j₁.1 + 1) - 1 =
        numSav * d + cyclePrefix v (j₂.1 + 1) - 1 := congrArg Fin.val h
    have hpos1 : 0 < cyclePrefix v (j₁.1 + 1) := by rw [cyclePrefix_succ v j₁.2]; omega
    have hpos2 : 0 < cyclePrefix v (j₂.1 + 1) := by rw [cyclePrefix_succ v j₂.2]; omega
    have hpeq : cyclePrefix v (j₁.1 + 1) = cyclePrefix v (j₂.1 + 1) := by omega
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (cyclePrefix_strictMono v (by omega) (by omega)).ne hpeq
    · exact (cyclePrefix_strictMono v (by omega) (by omega)).ne hpeq.symm
  have hf_mem : ∀ j : Fin n, f j ∈ Finset.univ.filter fun t : Fin N ↦ x t = true := fun j ↦ by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hpos : 0 < cyclePrefix v (j.1 + 1) := by rw [cyclePrefix_succ v j.2]; omega
    have hle : cyclePrefix v (j.1 + 1) ≤ cyclePrefix v n := cyclePrefix_mono v (by omega) le_rfl
    rw [encodeCycles_msg_iff v (by dsimp [f]; omega) (by dsimp [f]; omega)]
    exact ⟨j, by dsimp [f]; omega⟩
  calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
    _ = ((Finset.univ : Finset (Fin n)).image f).card :=
      (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (Finset.univ.filter fun t : Fin N ↦ x t = true).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr fun j _ ↦ hf_mem j)

private lemma blockPrevAge_encodeCycles_saving {d numSav K_pad N n K : ℕ} (hd : 0 < d)
    (v : Fin n → Fin K) (t : Fin N) (ht : t.1 < numSav * d) :
    blockPrevAge (encodeCycles d numSav K_pad N v) t = t.1 % d := by
  rcases t with ⟨t, htN⟩
  induction t with
  | zero =>
    have : (⟨0, htN⟩ : Fin N) = ⟨0, lt_of_le_of_lt (Nat.zero_le _) htN⟩ := rfl
    rw [blockPrevAge_zero]; simp
  | succ k ih =>
    rw [blockPrevAge_succ _ htN]
    have hkS : k < numSav * d := Nat.lt_of_succ_lt ht
    have hprev := ih (Nat.lt_of_succ_lt htN) hkS
    have hx : encodeCycles d numSav K_pad N v ⟨k, Nat.lt_of_succ_lt htN⟩ =
        decide ((k + 1) % d = 0) := by
      unfold encodeCycles; dsimp only; simp only [hkS, ↓reduceIte]
    rw [hx]
    by_cases hmod : (k + 1) % d = 0
    · simp [hmod]
    · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte, hprev]
      have h2 : (k + 1) % d = (k % d + 1) % d := by
        rw [Nat.add_mod (k % d) 1 d, Nat.mod_mod, ← Nat.add_mod]
      have hlt : k % d + 1 < d := by
        have h1 : k % d < d := Nat.mod_lt k hd
        by_contra hge
        have heq : k % d + 1 = d := by omega
        rw [heq, Nat.mod_self] at h2; exact hmod h2
      rw [h2, Nat.mod_eq_of_lt hlt]

private lemma blockPrevAge_encodeCycles_msg {d numSav K_pad N n K : ℕ}
    (v : Fin n → Fin K) (j : Fin n) (u : ℕ) (hu : u < (v j).1 + 1)
    (htN : numSav * d + cyclePrefix v j.1 + u < N) :
    blockPrevAge (encodeCycles d numSav K_pad N v)
      ⟨numSav * d + cyclePrefix v j.1 + u, htN⟩ = u := by
  let S := numSav * d
  have hS : S = numSav * d := rfl
  induction u with
  | zero =>
    by_cases h0 : S + cyclePrefix v j.1 = 0
    · have hzero : (⟨S + cyclePrefix v j.1 + 0, htN⟩ : Fin N) =
          ⟨0, lt_of_le_of_lt (Nat.zero_le _) htN⟩ := Fin.ext (by omega)
      rw [hzero, blockPrevAge_zero]
    · have hpos : 0 < S + cyclePrefix v j.1 := by omega
      have hsucc_lt : (S + cyclePrefix v j.1 - 1) + 1 < N := by omega
      have hsucc_eq : (⟨S + cyclePrefix v j.1 + 0, htN⟩ : Fin N) =
          ⟨(S + cyclePrefix v j.1 - 1) + 1, hsucc_lt⟩ := Fin.ext (by dsimp only; omega)
      rw [hsucc_eq, blockPrevAge_succ]
      suffices hx : encodeCycles d numSav K_pad N v ⟨S + cyclePrefix v j.1 - 1, by omega⟩ = true by
        simp [hx]
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · have hcp0 : cyclePrefix v j.1 = 0 := by rw [hj0, cyclePrefix_zero]
        unfold encodeCycles; dsimp only
        have hltS : S + cyclePrefix v j.1 - 1 < numSav * d := by omega
        simp only [hltS, ↓reduceIte, decide_eq_true_eq]
        have hSeq : S + cyclePrefix v j.1 - 1 + 1 = numSav * d := by omega
        rw [hSeq]; exact Nat.mul_mod_left numSav d
      · have hj1 : j.1 - 1 < n := by omega
        have hPpos : 0 < cyclePrefix v j.1 := by
          have : cyclePrefix v j.1 = cyclePrefix v ((j.1 - 1) + 1) := by congr 1; omega
          rw [this, cyclePrefix_succ v hj1]; omega
        have hPle : cyclePrefix v j.1 ≤ cyclePrefix v n := cyclePrefix_mono v j.2.le le_rfl
        rw [encodeCycles_msg_iff v (by dsimp only; omega) (by dsimp only; omega)]
        refine ⟨⟨j.1 - 1, hj1⟩, ?_⟩
        have heq : j.1 - 1 + 1 = j.1 := by omega
        dsimp only; rw [heq]; omega
  | succ u ih =>
    have hsucc_lt : (S + cyclePrefix v j.1 + u) + 1 < N := by omega
    have hsucc_eq : (⟨S + cyclePrefix v j.1 + (u + 1), htN⟩ : Fin N) =
        ⟨(S + cyclePrefix v j.1 + u) + 1, hsucc_lt⟩ := Fin.ext (by dsimp only; omega)
    rw [hsucc_eq, blockPrevAge_succ]
    have hprev := ih (by omega) (by omega)
    suffices hx : encodeCycles d numSav K_pad N v
        ⟨S + cyclePrefix v j.1 + u, Nat.lt_of_succ_lt hsucc_lt⟩ = false by
      simp only [hx, Bool.false_eq_true, ↓reduceIte]; exact congrArg (· + 1) hprev
    rw [Bool.eq_false_iff]; intro htrue
    have hPle : cyclePrefix v (j.1 + 1) ≤ cyclePrefix v n := cyclePrefix_mono v j.2 le_rfl
    have hPsucc : cyclePrefix v (j.1 + 1) = cyclePrefix v j.1 + ((v j).1 + 1) := by
      simpa only [Fin.eta] using cyclePrefix_succ v j.2
    rw [encodeCycles_msg_iff v (by dsimp only; omega) (by dsimp only; omega)] at htrue
    obtain ⟨j', hj'⟩ := htrue
    dsimp only at hj'
    have hpeq : cyclePrefix v (j'.1 + 1) = cyclePrefix v j.1 + u + 1 := by omega
    rcases lt_or_ge j'.1 j.1 with hlt | hge
    · have hle := cyclePrefix_mono v (show j'.1 + 1 ≤ j.1 by omega) j.2.le
      omega
    · have hle := cyclePrefix_mono v (show j.1 + 1 ≤ j'.1 + 1 by omega) j'.2
      omega

private lemma blockPrevAge_encodeCycles_tail_le {d numSav K_pad N n K : ℕ}
    (hKpad : 0 < K_pad) (v : Fin n → Fin K)
    (t : Fin N) (ht : numSav * d + cyclePrefix v n ≤ t.1) :
    blockPrevAge (encodeCycles d numSav K_pad N v) t ≤ K_pad := by
  let S := numSav * d
  let L := cyclePrefix v n
  have hS : S = numSav * d := rfl
  have hL : L = cyclePrefix v n := rfl
  let r := t.1 - (S + L)
  have htr : t.1 = S + L + r := by omega
  have hmain : ∀ m : ℕ, ∀ (hm : S + L + m < N),
      blockPrevAge (encodeCycles d numSav K_pad N v) ⟨S + L + m, hm⟩ ≤ m % K_pad := by
    intro m
    induction m with
    | zero =>
      intro hm
      by_cases h0 : S + L = 0
      · have hz : (⟨S + L + 0, hm⟩ : Fin N) = ⟨0, lt_of_le_of_lt (Nat.zero_le _) hm⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hz, blockPrevAge_zero]; omega
      · have hsucc_lt : (S + L - 1) + 1 < N := by omega
        have hsucc_eq : (⟨S + L + 0, hm⟩ : Fin N) = ⟨(S + L - 1) + 1, hsucc_lt⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hsucc_eq, blockPrevAge_succ]
        suffices hx : encodeCycles d numSav K_pad N v ⟨S + L - 1, by omega⟩ = true by
          simp [hx]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have hL0 : L = 0 := cyclePrefix_zero v
          unfold encodeCycles; dsimp only
          have hltS : S + L - 1 < numSav * d := by omega
          simp only [hltS, ↓reduceIte, decide_eq_true_eq]
          have : S + L - 1 + 1 = numSav * d := by omega
          rw [this]; exact Nat.mul_mod_left numSav d
        · have hLpos : 0 < L := by
            have : L = cyclePrefix v ((n - 1) + 1) := by dsimp [L]; congr 1; omega
            rw [this, cyclePrefix_succ v (by omega)]; omega
          rw [encodeCycles_msg_iff v (by dsimp only; omega) (by dsimp only; omega)]
          refine ⟨⟨n - 1, by omega⟩, ?_⟩
          have heq : n - 1 + 1 = n := by omega
          dsimp only; rw [heq]; omega
    | succ k ih =>
      intro hm
      have hsucc_lt : (S + L + k) + 1 < N := by omega
      have hsucc_eq : (⟨S + L + (k + 1), hm⟩ : Fin N) = ⟨(S + L + k) + 1, hsucc_lt⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hsucc_eq, blockPrevAge_succ]
      have hprev := ih (by omega)
      by_cases hmod : (k + 1) % K_pad = 0
      · have hx : encodeCycles d numSav K_pad N v ⟨S + L + k, by omega⟩ = true := by
          unfold encodeCycles; dsimp only
          have h1 : ¬(S + L + k < numSav * d) := by omega
          have h2 : ¬(S + L + k < numSav * d + cyclePrefix v n) := by omega
          simp only [h1, h2, ↓reduceIte, decide_eq_true_eq]
          right; have : S + L + k - (numSav * d + cyclePrefix v n) + 1 = k + 1 := by omega
          rw [this]; exact hmod
        simp [hx]
      · have h2 : (k + 1) % K_pad = (k % K_pad + 1) % K_pad := by
          rw [Nat.add_mod (k % K_pad) 1 K_pad, Nat.mod_mod, ← Nat.add_mod]
        have hlt : k % K_pad + 1 < K_pad := by
          have h1 : k % K_pad < K_pad := Nat.mod_lt k hKpad
          by_contra hge
          have heq : k % K_pad + 1 = K_pad := by omega
          rw [heq, Nat.mod_self] at h2; exact hmod h2
        have hmod_succ : (k + 1) % K_pad = k % K_pad + 1 := by rw [h2, Nat.mod_eq_of_lt hlt]
        rw [hmod_succ]
        split_ifs <;> omega
  have hteq : t = ⟨S + L + r, by omega⟩ := Fin.ext htr
  rw [hteq]
  exact (hmain r (by omega)).trans (Nat.mod_lt r hKpad).le

/-- Upper bound on the block average AoI of `encodeCycles`. -/
lemma blockAvgAoI_encodeCycles_le {d numSav K_pad N n K : ℕ} (hN : 0 < N)
    (hd : 0 < d) (hKpad : 0 < K_pad) {v : Fin n → Fin K}
    (hfit : numSav * d + cyclePrefix v n < N) :
    blockAvgAoI (encodeCycles d numSav K_pad N v) ≤
      (∑ j : Fin n, (((v j).1 + 1 : ℕ) : ℝ) ^ 2) / (2 * (N : ℝ)) +
        ((numSav * d : ℕ) : ℝ) * (d : ℝ) / (N : ℝ) +
        ((N - (numSav * d + cyclePrefix v n) : ℕ) : ℝ) * ((K_pad : ℝ) + 1) / (N : ℝ) := by
  let S := numSav * d
  let L := cyclePrefix v n
  have hS : S = numSav * d := rfl
  have hL : L = cyclePrefix v n := rfl
  let x := encodeCycles d numSav K_pad N v
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- Partition `Fin N` into saving (`< S`), message (`S ≤ t < S + L`), and tail (`S + L ≤ t`).
  let sSav : Finset (Fin N) := Finset.univ.filter fun t ↦ t.1 < S
  let sMsg : Finset (Fin N) := Finset.univ.filter fun t ↦ S ≤ t.1 ∧ t.1 < S + L
  let sTail : Finset (Fin N) := Finset.univ.filter fun t ↦ S + L ≤ t.1
  have hunion : (Finset.univ : Finset (Fin N)) = sSav ∪ (sMsg ∪ sTail) := by
    ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, sSav, sMsg,
      sTail]; exact ⟨fun _ ↦ by omega, fun _ ↦ trivial⟩
  have hdisj1 : Disjoint sSav (sMsg ∪ sTail) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    simp only [Finset.mem_filter, Finset.mem_union, sSav, sMsg, sTail] at ht1 ht2; omega
  have hdisj2 : Disjoint sMsg sTail := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    simp only [Finset.mem_filter, sMsg, sTail] at ht1 ht2; omega
  have hsum_split : ∑ t : Fin N, (2 * (blockPrevAge x t : ℝ) + 1) =
      (∑ t ∈ sSav, (2 * (blockPrevAge x t : ℝ) + 1)) +
      (∑ t ∈ sMsg, (2 * (blockPrevAge x t : ℝ) + 1)) +
      (∑ t ∈ sTail, (2 * (blockPrevAge x t : ℝ) + 1)) := by
    rw [hunion, Finset.sum_union hdisj1, Finset.sum_union hdisj2]; ring
  -- Saving sum bound: each term `≤ 2 * d` since `blockPrevAge x t = t % d ≤ d - 1`.
  have hsSav_card : sSav.card = S := by
    have hbij : sSav.card = (Finset.range S).card :=
      Finset.card_bij (fun t _ ↦ t.1)
        (fun t ht ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have hsav_bd : ∑ t ∈ sSav, (2 * (blockPrevAge x t : ℝ) + 1) ≤ 2 * (S : ℝ) * (d : ℝ) := by
    calc ∑ t ∈ sSav, (2 * (blockPrevAge x t : ℝ) + 1)
        ≤ ∑ _t ∈ sSav, (2 * (d : ℝ)) := Finset.sum_le_sum fun t ht ↦ by
          have htS : t.1 < numSav * d := (Finset.mem_filter.mp ht).2
          have hage : blockPrevAge x t = t.1 % d := blockPrevAge_encodeCycles_saving hd v t htS
          have hmod : t.1 % d + 1 ≤ d := Nat.mod_lt t.1 hd
          have hcast : (blockPrevAge x t : ℝ) + 1 ≤ (d : ℝ) := by
            rw [hage]; exact_mod_cast hmod
          linarith
      _ = 2 * (S : ℝ) * (d : ℝ) := by rw [Finset.sum_const, hsSav_card, nsmul_eq_mul]; ring
  -- Tail sum bound: each term `≤ 2 * K_pad + 1 ≤ 2 * (K_pad + 1)`.
  have hsTail_card : sTail.card = N - (S + L) := by
    have hbij : sTail.card = (Finset.range (N - (S + L))).card :=
      Finset.card_bij (fun t _ ↦ t.1 - (S + L))
        (fun t ht ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ht).2; omega))
        (fun t₁ ht₁ t₂ ht₂ h ↦ by
          have h1 := (Finset.mem_filter.mp ht₁).2; have h2 := (Finset.mem_filter.mp ht₂).2
          exact Fin.ext (by omega))
        (fun k hk ↦ ⟨⟨S + L + k, by have := Finset.mem_range.mp hk; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right (S + L) k⟩, by simp⟩)
    rw [hbij, Finset.card_range]
  have htail_bd : ∑ t ∈ sTail, (2 * (blockPrevAge x t : ℝ) + 1) ≤
      2 * ((N - (S + L) : ℕ) : ℝ) * ((K_pad : ℝ) + 1) := by
    calc ∑ t ∈ sTail, (2 * (blockPrevAge x t : ℝ) + 1)
        ≤ ∑ _t ∈ sTail, (2 * ((K_pad : ℝ) + 1)) := Finset.sum_le_sum fun t ht ↦ by
          have hle : (blockPrevAge x t : ℝ) ≤ K_pad := by
            exact_mod_cast blockPrevAge_encodeCycles_tail_le hKpad v t
              (Finset.mem_filter.mp ht).2
          linarith
      _ = 2 * ((N - (S + L) : ℕ) : ℝ) * ((K_pad : ℝ) + 1) := by
          rw [Finset.sum_const, hsTail_card, nsmul_eq_mul]; ring
  -- Message sum exact identity: `∑_{t ∈ sMsg} (2 * prevAge + 1) = ∑_j ((v j).1 + 1)^2`.
  have hmsg_eq : ∑ t ∈ sMsg, (2 * (blockPrevAge x t : ℝ) + 1) =
      ∑ j : Fin n, (((v j).1 + 1 : ℕ) : ℝ) ^ 2 := by
    let idxSet : Finset (Σ j : Fin n, Fin ((v j).1 + 1)) := Finset.univ
    have hbij : ∑ p ∈ idxSet, (2 * (p.2.1 : ℝ) + 1) =
        ∑ t ∈ sMsg, (2 * (blockPrevAge x t : ℝ) + 1) := by
      refine Finset.sum_bij
        (fun p _ ↦ (⟨S + cyclePrefix v p.1.1 + p.2.1, by
          have h1 : cyclePrefix v (p.1.1 + 1) ≤ L := cyclePrefix_mono v p.1.2 le_rfl
          have h2 : cyclePrefix v (p.1.1 + 1) = cyclePrefix v p.1.1 + ((v p.1).1 + 1) :=
            cyclePrefix_succ v p.1.2
          have := p.2.2; omega⟩ : Fin N)) ?_ ?_ ?_ ?_
      · intro p _
        have h1 : cyclePrefix v (p.1.1 + 1) ≤ L := cyclePrefix_mono v p.1.2 le_rfl
        have h2 : cyclePrefix v (p.1.1 + 1) = cyclePrefix v p.1.1 + ((v p.1).1 + 1) :=
          cyclePrefix_succ v p.1.2
        have h3 : p.2.1 < (v p.1).1 + 1 := p.2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · change S ≤ S + cyclePrefix v p.1.1 + p.2.1; omega
        · change S + cyclePrefix v p.1.1 + p.2.1 < S + L; omega
      · intro p₁ _ p₂ _ heq
        have hval : S + cyclePrefix v p₁.1.1 + p₁.2.1 = S + cyclePrefix v p₂.1.1 + p₂.2.1 :=
          congrArg Fin.val heq
        have hj_eq : p₁.1 = p₂.1 := by
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have h1 : cyclePrefix v (p₁.1.1 + 1) = cyclePrefix v p₁.1.1 + ((v p₁.1).1 + 1) := by
              simpa only [Fin.eta] using cyclePrefix_succ v p₁.1.2
            have h2 := cyclePrefix_mono v (show p₁.1.1 + 1 ≤ p₂.1.1 by omega) p₂.1.2.le
            have h3 : p₁.2.1 < (v p₁.1).1 + 1 := p₁.2.2; omega
          · have h1 : cyclePrefix v (p₂.1.1 + 1) = cyclePrefix v p₂.1.1 + ((v p₂.1).1 + 1) := by
              simpa only [Fin.eta] using cyclePrefix_succ v p₂.1.2
            have h2 := cyclePrefix_mono v (show p₂.1.1 + 1 ≤ p₁.1.1 by omega) p₁.1.2.le
            have h3 : p₂.2.1 < (v p₂.1).1 + 1 := p₂.2.2; omega
        cases p₁ with | mk j₁ u₁ =>
        cases p₂ with | mk j₂ u₂ =>
        dsimp only at hj_eq hval; subst hj_eq
        congr 1; exact Fin.ext (by omega)
      · intro t ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨hlo, hhi⟩
        -- Find the largest `j < n` with `cyclePrefix v j ≤ t.1 - S`.
        have hex : ∃ j : Fin n, cyclePrefix v j.1 ≤ t.1 - S ∧
            t.1 - S < cyclePrefix v (j.1 + 1) := by
          have hset : (Finset.univ.filter fun j : Fin n ↦ cyclePrefix v j.1 ≤
            t.1 - S).Nonempty := by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · rw [show L = 0 from cyclePrefix_zero v] at hhi; omega
            · exact ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [cyclePrefix_zero]; omega⟩⟩
          let jmax := (Finset.univ.filter fun j : Fin n ↦ cyclePrefix v j.1 ≤ t.1 - S).max' hset
          have hjmax_le : cyclePrefix v jmax.1 ≤ t.1 - S :=
            (Finset.mem_filter.mp (Finset.max'_mem _ hset)).2
          refine ⟨jmax, hjmax_le, ?_⟩
          by_contra hge; push Not at hge
          rcases Nat.lt_or_eq_of_le jmax.2 with hlt | heq
          · have hmem : ⟨jmax.1 + 1, hlt⟩ ∈
                Finset.univ.filter fun j : Fin n ↦ cyclePrefix v j.1 ≤ t.1 - S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
            have hle := Finset.le_max' _ _ hmem
            exact absurd hle (by change ¬(jmax.1 + 1 ≤ jmax.1); omega)
          · have hLn : cyclePrefix v (jmax.1 + 1) = L := by
              rw [hL]; exact congrArg (cyclePrefix v) heq
            omega
        obtain ⟨j, hj1, hj2⟩ := hex
        have hsucc : cyclePrefix v (j.1 + 1) = cyclePrefix v j.1 + ((v j).1 + 1) := by
          simpa only [Fin.eta] using cyclePrefix_succ v j.2
        have hlt_u : t.1 - S - cyclePrefix v j.1 < (v j).1 + 1 := by omega
        refine ⟨⟨j, ⟨t.1 - S - cyclePrefix v j.1, hlt_u⟩⟩, Finset.mem_univ _,
          Fin.ext (by change S + cyclePrefix v j.1 + (t.1 - S - cyclePrefix v j.1) = t.1; omega)⟩
      · intro p _
        rw [blockPrevAge_encodeCycles_msg v p.1 p.2.1 p.2.2]
    rw [← hbij, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (fun u ↦ 2 * (u : ℝ) + 1)]
    have hsq : ∀ m : ℕ, ∑ u ∈ Finset.range m, (2 * (u : ℝ) + 1) = (m : ℝ) ^ 2 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    exact hsq ((v j).1 + 1)
  have havg_eq : blockAvgAoI x =
      (∑ t : Fin N, (2 * (blockPrevAge x t : ℝ) + 1)) / (2 * (N : ℝ)) := by
    rw [blockAvgAoI_def, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hNpos.ne']
  rw [havg_eq, hsum_split, hmsg_eq]
  have htot : (∑ t ∈ sSav, (2 * (blockPrevAge x t : ℝ) + 1)) +
      (∑ j : Fin n, (((v j).1 + 1 : ℕ) : ℝ) ^ 2) +
      (∑ t ∈ sTail, (2 * (blockPrevAge x t : ℝ) + 1)) ≤
      (∑ j : Fin n, (((v j).1 + 1 : ℕ) : ℝ) ^ 2) +
      2 * (S : ℝ) * (d : ℝ) + 2 * ((N - (S + L) : ℕ) : ℝ) * ((K_pad : ℝ) + 1) := by
    linarith [hsav_bd, htail_bd]
  have hdiv := div_le_div_of_nonneg_right htot (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))
  calc (∑ t ∈ sSav, (2 * (blockPrevAge x t : ℝ) + 1) +
        ∑ j : Fin n, (((v j).1 + 1 : ℕ) : ℝ) ^ 2 +
        ∑ t ∈ sTail, (2 * (blockPrevAge x t : ℝ) + 1)) / (2 * (N : ℝ))
      ≤ (∑ j : Fin n, (((v j).1 + 1 : ℕ) : ℝ) ^ 2 +
          2 * (S : ℝ) * (d : ℝ) + 2 * ((N - (S + L) : ℕ) : ℝ) * ((K_pad : ℝ) + 1)) /
          (2 * (N : ℝ)) := hdiv
    _ = _ := by field_simp [hNpos.ne']; ring

/-- Good energy event for the save-and-transmit scheme:
1. Every saving sub-block `[k * d, (k + 1) * d)` (`k < numSav`) harvests at least 1 unit of energy.
2. Total energy harvested in the saving phase `[0, S)` is at least `(q / 2) * S`.
3. Every prefix of length `t ≤ N - S` after slot `S` harvests strictly more than
   `q * t - (q / 6) * S`. -/
def goodEnergyEvent (q : ℝ) (d numSav N : ℕ) : Set (Fin N → Bool) :=
  let S := numSav * d
  {e | (∀ k < numSav, 1 ≤ ∑ i : Fin N with k * d ≤ i.1 ∧ i.1 < (k + 1) * d,
          if e i then 1 else 0) ∧
       (q / 2) * (S : ℝ) ≤ ∑ i : Fin N with i.1 < S, (if e i then (1 : ℝ) else 0) ∧
       ∀ t ≤ N - S, (t : ℝ) * q - (q / 6) * (S : ℝ) <
          ∑ i ∈ Finset.range t, if h : S + i < N then (if e ⟨S + i, h⟩ then (1 : ℝ) else 0)
            else 0}

private lemma card_filter_shift_mod_eq_zero {N : ℕ} (a b d : ℕ) :
    (Finset.univ.filter fun i : Fin N ↦
      a ≤ i.1 ∧ i.1 < b ∧ (i.1 - a + 1) % d = 0).card ≤ (b - a) / d := by
  have hqpos_of : ∀ m : ℕ, 0 < m → m % d = 0 → 1 ≤ m / d := fun m hm hmod ↦ by
    by_contra h0
    have h0' : m / d = 0 := Nat.eq_zero_of_not_pos (fun hp ↦ h0 hp)
    have hdiv := Nat.div_add_mod m d
    rw [h0', mul_zero, hmod, add_zero] at hdiv; omega
  calc (Finset.univ.filter fun i : Fin N ↦ a ≤ i.1 ∧ i.1 < b ∧ (i.1 - a + 1) % d = 0).card
      ≤ (Finset.range ((b - a) / d)).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin N ↦ (i.1 - a + 1) / d - 1) ?_ ?_
        · intro i hi
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hi
          rcases hi with ⟨h1, h2, hmod⟩
          have hqpos : 1 ≤ (i.1 - a + 1) / d := hqpos_of _ (Nat.succ_pos _) hmod
          have hqle : (i.1 - a + 1) / d ≤ (b - a) / d := Nat.div_le_div_right (by omega)
          exact Finset.mem_range.mpr (by dsimp only; omega)
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hi₁ hi₂
          rcases hi₁ with ⟨h11, _, hm1⟩; rcases hi₂ with ⟨h21, _, hm2⟩
          have hd1 := Nat.div_add_mod (i₁.1 - a + 1) d; rw [hm1, add_zero] at hd1
          have hd2 := Nat.div_add_mod (i₂.1 - a + 1) d; rw [hm2, add_zero] at hd2
          have hq1 : 1 ≤ (i₁.1 - a + 1) / d := hqpos_of _ (Nat.succ_pos _) hm1
          have hq2 : 1 ≤ (i₂.1 - a + 1) / d := hqpos_of _ (Nat.succ_pos _) hm2
          have hqeq : (i₁.1 - a + 1) / d = (i₂.1 - a + 1) / d := by dsimp only at heq; omega
          have hmul : i₁.1 - a + 1 = i₂.1 - a + 1 := by rw [← hd1, ← hd2, hqeq]
          exact Fin.ext (by omega)
    _ = (b - a) / d := Finset.card_range _

/-- Prefix energy feasibility of `encodeCycles` on `goodEnergyEvent`. -/
lemma encodeCycles_energy_feasible {q : ℝ} (hq0 : 0 < q)
    {d numSav K_pad N n K : ℕ} (hd : 0 < d) (hKpad : 1 / q ≤ (K_pad : ℝ))
    (hSbuf : (numSav : ℝ) + 1 ≤ (q / 6) * ((numSav * d : ℕ) : ℝ))
    {μ : ℝ} (hμ : 1 / q ≤ μ) {v : Fin n → Fin K}
    (hfit : numSav * d + cyclePrefix v n < N)
    (hpref : ∀ j ≤ n, (j : ℝ) * μ - ((numSav * d : ℕ) : ℝ) / 6 < (cyclePrefix v j : ℝ))
    {e : Fin N → Bool} (he : e ∈ goodEnergyEvent q d numSav N) :
    ∀ t : Fin N,
      (∑ i : Fin N with i.1 ≤ t.1, if encodeCycles d numSav K_pad N v i then 1 else 0) ≤
        ∑ i : Fin N with i.1 ≤ t.1, if e i then 1 else 0 := by
  let S := numSav * d
  let L := cyclePrefix v n
  have hS : S = numSav * d := rfl
  have hL : L = cyclePrefix v n := rfl
  let x := encodeCycles d numSav K_pad N v
  rcases he with ⟨hG1, hG2, hG3⟩
  intro t
  by_cases htS : t.1 < S
  · -- Saving phase: `(t.1 + 1) / d` updates, each covered by a sub-block with `≥ 1` energy.
    let m := (t.1 + 1) / d
    have hm_le : m ≤ numSav := by
      have : (t.1 + 1) / d ≤ S / d := Nat.div_le_div_right (by omega)
      rwa [hS, Nat.mul_div_cancel numSav hd] at this
    have hmd_le : m * d ≤ t.1 + 1 := Nat.div_mul_le_self (t.1 + 1) d
    have htx_le : (∑ i : Fin N with i.1 ≤ t.1, if x i then 1 else 0) ≤ m := by
      have hcard : (∑ i : Fin N with i.1 ≤ t.1, if x i then 1 else 0) =
          (Finset.univ.filter fun i : Fin N ↦ i.1 ≤ t.1 ∧ x i = true).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ by
          by_cases h1 : i.1 ≤ t.1 <;> by_cases h2 : x i = true <;> simp [h1, h2]
      rw [hcard]
      have hsub : (Finset.univ.filter fun i : Fin N ↦ i.1 ≤ t.1 ∧ x i = true) ⊆
          Finset.univ.filter fun i : Fin N ↦ 0 ≤ i.1 ∧ i.1 < t.1 + 1 ∧ (i.1 - 0 + 1) % d = 0 := by
        intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨hi1, hxt⟩
        have hiS : i.1 < numSav * d := by omega
        have hdiv : (i.1 + 1) % d = 0 := by
          unfold x encodeCycles at hxt; dsimp only at hxt
          simp only [hiS, ↓reduceIte, decide_eq_true_eq] at hxt; exact hxt
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, by omega,
          by simpa using hdiv⟩
      simpa [m] using (Finset.card_le_card hsub).trans
        (card_filter_shift_mod_eq_zero 0 (t.1 + 1) d)
    have he_ge : m ≤ ∑ i : Fin N with i.1 ≤ t.1, if e i then 1 else 0 := by
      have hbi : ∑ k ∈ Finset.range m,
          (∑ i : Fin N with k * d ≤ i.1 ∧ i.1 < (k + 1) * d, if e i then 1 else 0) ≤
          ∑ i : Fin N with i.1 ≤ t.1, if e i then 1 else 0 := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
            true_and] at hi ⊢
          rcases hi with ⟨k, hkm, _, hi2⟩
          have : (k + 1) * d ≤ m * d := Nat.mul_le_mul_right d (by omega)
          omega
        · intro k₁ _ k₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (k₁ + 1) * d ≤ k₂ * d := Nat.mul_le_mul_right d (by omega); omega
          · have : (k₂ + 1) * d ≤ k₁ * d := Nat.mul_le_mul_right d (by omega); omega
      calc m = ∑ _k ∈ Finset.range m, 1 := by simp
        _ ≤ ∑ k ∈ Finset.range m,
            (∑ i : Fin N with k * d ≤ i.1 ∧ i.1 < (k + 1) * d, if e i then 1 else 0) :=
            Finset.sum_le_sum fun k hk ↦ hG1 k (lt_of_lt_of_le (Finset.mem_range.mp hk) hm_le)
        _ ≤ _ := hbi
    exact htx_le.trans he_ge
  · -- Post-saving phase (`S ≤ t.1`): compare in `ℝ` using buffer `(q / 3) * S`.
    suffices hreal : ((∑ i : Fin N with i.1 ≤ t.1, if x i then 1 else 0 : ℕ) : ℝ) ≤
        ((∑ i : Fin N with i.1 ≤ t.1, if e i then 1 else 0 : ℕ) : ℝ) by
      exact_mod_cast hreal
    let t' := t.1 + 1 - S
    have ht' : t' = t.1 + 1 - S := rfl
    have ht'_le : t' ≤ N - S := by omega
    -- Energy lower bound: `∑_{i ≤ t} e_i ≥ q * t' + (q / 3) * S`.
    have he_split : ((∑ i : Fin N with i.1 ≤ t.1, if e i then 1 else 0 : ℕ) : ℝ) =
        (∑ i : Fin N with i.1 < S, if e i then (1 : ℝ) else 0) +
        (∑ k ∈ Finset.range t', if h : S + k < N then (if e ⟨S + k, h⟩ then (1 : ℝ) else 0)
          else 0) := by
      have hsub : (Finset.univ.filter fun i : Fin N ↦ i.1 ≤ t.1) =
          (Finset.univ.filter fun i : Fin N ↦ i.1 < S) ∪
          (Finset.univ.filter fun i : Fin N ↦ S ≤ i.1 ∧ i.1 ≤ t.1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin N ↦ i.1 < S)
          (Finset.univ.filter fun i : Fin N ↦ S ≤ i.1 ∧ i.1 ≤ t.1) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2; omega
      rw [hsub, Finset.sum_union hdisj, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ by cases e i <;> simp
      · symm
        refine Finset.sum_bij (fun k hk ↦ ⟨S + k, by have := Finset.mem_range.mp hk; omega⟩)
          ?_ ?_ ?_ ?_
        · intro k hk; have hk' : k < t' := Finset.mem_range.mp hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right S k,
            by change S + k ≤ t.1; omega⟩
        · intro k₁ _ k₂ _ h; have hval : S + k₁ = S + k₂ := congrArg Fin.val h; omega
        · intro i hi; rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
          exact ⟨i.1 - S, Finset.mem_range.mpr (by omega),
            Fin.ext (by change S + (i.1 - S) = i.1; omega)⟩
        · intro k hk
          have hkN : S + k < N := by have := Finset.mem_range.mp hk; omega
          simp only [hkN, ↓reduceDIte]; cases e ⟨S + k, hkN⟩ <;> simp
    have he_lb : (t' : ℝ) * q + (q / 3) * (S : ℝ) ≤
        ((∑ i : Fin N with i.1 ≤ t.1, if e i then 1 else 0 : ℕ) : ℝ) := by
      rw [he_split]; linarith [hG2, hG3 t' ht'_le]
    -- Transmission upper bound: split `[0, t.1]` into saving, message, and tail parts.
    have hx_split : (∑ i : Fin N with i.1 ≤ t.1, if x i then 1 else 0) =
        (∑ i : Fin N with i.1 < S, if x i then 1 else 0) +
        (∑ i : Fin N with S ≤ i.1 ∧ i.1 < S + L ∧ i.1 ≤ t.1, if x i then 1 else 0) +
        (∑ i : Fin N with S + L ≤ i.1 ∧ i.1 ≤ t.1, if x i then 1 else 0) := by
      have hu : (Finset.univ.filter fun i : Fin N ↦ i.1 ≤ t.1) =
          ((Finset.univ.filter fun i : Fin N ↦ i.1 < S) ∪
           (Finset.univ.filter fun i : Fin N ↦ S ≤ i.1 ∧ i.1 < S + L ∧ i.1 ≤ t.1)) ∪
          (Finset.univ.filter fun i : Fin N ↦ S + L ≤ i.1 ∧ i.1 ≤ t.1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      have hd1 : Disjoint (Finset.univ.filter fun i : Fin N ↦ i.1 < S)
          (Finset.univ.filter fun i : Fin N ↦ S ≤ i.1 ∧ i.1 < S + L ∧ i.1 ≤ t.1) := by
        rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      have hd2 : Disjoint ((Finset.univ.filter fun i : Fin N ↦ i.1 < S) ∪
            (Finset.univ.filter fun i : Fin N ↦ S ≤ i.1 ∧ i.1 < S + L ∧ i.1 ≤ t.1))
          (Finset.univ.filter fun i : Fin N ↦ S + L ≤ i.1 ∧ i.1 ≤ t.1) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
      rw [hu, Finset.sum_union hd2, Finset.sum_union hd1]
    -- Part 1 (saving): `≤ numSav`.
    have hx1 : (∑ i : Fin N with i.1 < S, if x i then 1 else 0) ≤ numSav := by
      have hcard : (∑ i : Fin N with i.1 < S, if x i then 1 else 0) =
          (Finset.univ.filter fun i : Fin N ↦ i.1 < S ∧ x i = true).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ by
          by_cases h1 : i.1 < S <;> by_cases h2 : x i = true <;> simp [h1, h2]
      rw [hcard]
      have hsub : (Finset.univ.filter fun i : Fin N ↦ i.1 < S ∧ x i = true) ⊆
          Finset.univ.filter fun i : Fin N ↦ 0 ≤ i.1 ∧ i.1 < S ∧ (i.1 - 0 + 1) % d = 0 := by
        intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨hiS, hxt⟩
        have hdiv : (i.1 + 1) % d = 0 := by
          unfold x encodeCycles at hxt; dsimp only at hxt
          simp only [show i.1 < numSav * d from hiS, ↓reduceIte, decide_eq_true_eq] at hxt
          exact hxt
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, hiS, by simpa using hdiv⟩
      have hbd := (Finset.card_le_card hsub).trans (card_filter_shift_mod_eq_zero 0 S d)
      simpa [hS, Nat.mul_div_cancel numSav hd] using hbd
    -- Part 2 (message): count `j ≤ n` updates satisfies `j ≤ q * min(t', L) + (q / 6) * S`.
    let mSet : Finset (Fin n) := Finset.univ.filter fun j ↦ cyclePrefix v (j.1 + 1) ≤ t'
    have hx2_eq : (∑ i : Fin N with S ≤ i.1 ∧ i.1 < S + L ∧ i.1 ≤ t.1, if x i then 1 else 0) =
        mSet.card := by
      have hcard : (∑ i : Fin N with S ≤ i.1 ∧ i.1 < S + L ∧ i.1 ≤ t.1, if x i then 1 else 0) =
          (Finset.univ.filter fun i : Fin N ↦
            (S ≤ i.1 ∧ i.1 < S + L ∧ i.1 ≤ t.1) ∧ x i = true).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ by
          by_cases h1 : S ≤ i.1 ∧ i.1 < S + L ∧ i.1 ≤ t.1 <;>
            by_cases h2 : x i = true <;> simp [h1, h2]
      rw [hcard]; symm
      refine Finset.card_bij
        (fun j _ ↦ ⟨S + cyclePrefix v (j.1 + 1) - 1, by
          have : cyclePrefix v (j.1 + 1) ≤ cyclePrefix v n :=
            cyclePrefix_mono v (show j.1 + 1 ≤ n by omega) le_rfl
          omega⟩) ?_ ?_ ?_
      · intro j hj
        have hj' : cyclePrefix v (j.1 + 1) ≤ t' := (Finset.mem_filter.mp hj).2
        have hpos : 0 < cyclePrefix v (j.1 + 1) := by rw [cyclePrefix_succ v j.2]; omega
        have hleL : cyclePrefix v (j.1 + 1) ≤ L :=
          cyclePrefix_mono v (show j.1 + 1 ≤ n by omega) le_rfl
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨by change S ≤ S + cyclePrefix v (j.1 + 1) - 1; omega,
           by change S + cyclePrefix v (j.1 + 1) - 1 < S + L; omega,
           by change S + cyclePrefix v (j.1 + 1) - 1 ≤ t.1; omega⟩, ?_⟩
        rw [encodeCycles_msg_iff v (by change numSav * d ≤ S + cyclePrefix v (j.1 + 1) - 1; omega)
          (by change S + cyclePrefix v (j.1 + 1) - 1 < numSav * d + cyclePrefix v n; omega)]
        exact ⟨j, by change S + cyclePrefix v (j.1 + 1) - 1 - numSav * d + 1 =
          cyclePrefix v (j.1 + 1); omega⟩
      · intro j₁ _ j₂ _ heq
        have hval : S + cyclePrefix v (j₁.1 + 1) - 1 = S + cyclePrefix v (j₂.1 + 1) - 1 :=
          congrArg Fin.val heq
        have hpos1 : 0 < cyclePrefix v (j₁.1 + 1) := by rw [cyclePrefix_succ v j₁.2]; omega
        have hpos2 : 0 < cyclePrefix v (j₂.1 + 1) := by rw [cyclePrefix_succ v j₂.2]; omega
        have hpeq : cyclePrefix v (j₁.1 + 1) = cyclePrefix v (j₂.1 + 1) := by omega
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact (cyclePrefix_strictMono v (by omega) j₂.2).ne hpeq
        · exact (cyclePrefix_strictMono v (by omega) j₁.2).ne hpeq.symm
      · intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨⟨h1, h2, h3⟩, hxtrue⟩
        rw [encodeCycles_msg_iff v h1 h2] at hxtrue
        obtain ⟨j, hj⟩ := hxtrue
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
          Fin.ext (by change S + cyclePrefix v (j.1 + 1) - 1 = i.1; omega)⟩
    have hx2_bd : (mSet.card : ℝ) ≤ q * ((min t' L : ℕ) : ℝ) + (q / 6) * (S : ℝ) := by
      rcases Nat.eq_zero_or_pos mSet.card with h0 | hpos
      · rw [h0, Nat.cast_zero]; positivity
      · have hne : mSet.Nonempty := Finset.card_pos.mp hpos
        let jmax := mSet.max' hne
        have hjmax_le : cyclePrefix v (jmax.1 + 1) ≤ t' :=
          (Finset.mem_filter.mp (Finset.max'_mem mSet hne)).2
        have hjmax_leL : cyclePrefix v (jmax.1 + 1) ≤ L :=
          cyclePrefix_mono v (show jmax.1 + 1 ≤ n by omega) le_rfl
        have hcard_le : mSet.card ≤ jmax.1 + 1 := by
          calc mSet.card ≤ (Finset.univ.filter fun j : Fin n ↦ j.1 < jmax.1 + 1).card :=
                Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Nat.lt_succ_of_le (Finset.le_max' mSet j hj)⟩
            _ = jmax.1 + 1 := by
                have hbij : (Finset.univ.filter fun j : Fin n ↦ j.1 < jmax.1 + 1).card =
                    (Finset.range (jmax.1 + 1)).card :=
                  Finset.card_bij (fun j _ ↦ j.1)
                    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                    (fun _ _ _ _ h ↦ Fin.ext h)
                    (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; have := jmax.2; omega⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
                rw [hbij, Finset.card_range]
        have hp := hpref (jmax.1 + 1) jmax.2
        have hqmul : ((jmax.1 + 1 : ℕ) : ℝ) ≤ q * (cyclePrefix v (jmax.1 + 1) : ℝ) +
            (q / 6) * (S : ℝ) := by
          have h1 : ((jmax.1 + 1 : ℕ) : ℝ) * (1 / q) ≤ ((jmax.1 + 1 : ℕ) : ℝ) * μ :=
            mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg _)
          have h2 : ((jmax.1 + 1 : ℕ) : ℝ) * (1 / q) <
              (cyclePrefix v (jmax.1 + 1) : ℝ) + (S : ℝ) / 6 := by linarith
          have h3 := mul_lt_mul_of_pos_left h2 hq0
          have h4 : q * (((jmax.1 + 1 : ℕ) : ℝ) * (1 / q)) = ((jmax.1 + 1 : ℕ) : ℝ) := by
            field_simp [hq0.ne']
          linarith
        have hmin_le : (cyclePrefix v (jmax.1 + 1) : ℝ) ≤ ((min t' L : ℕ) : ℝ) := by
          exact_mod_cast le_min hjmax_le hjmax_leL
        have hm_le_j : (mSet.card : ℝ) ≤ ((jmax.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
        nlinarith [hq0]
    -- Part 3 (tail): at most `(t' - L) / K_pad + 1 ≤ q * (t' - L) + 1`.
    have hx3_bd : ((∑ i : Fin N with S + L ≤ i.1 ∧ i.1 ≤ t.1, if x i then 1 else 0 : ℕ) : ℝ) ≤
        q * ((t' - L : ℕ) : ℝ) + 1 := by
      have hcard_le : (∑ i : Fin N with S + L ≤ i.1 ∧ i.1 ≤ t.1, if x i then 1 else 0) ≤
          (t' - L) / K_pad + 1 := by
        have hcard : (∑ i : Fin N with S + L ≤ i.1 ∧ i.1 ≤ t.1, if x i then 1 else 0) =
            (Finset.univ.filter fun i : Fin N ↦
              (S + L ≤ i.1 ∧ i.1 ≤ t.1) ∧ x i = true).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ by
            by_cases h1 : S + L ≤ i.1 ∧ i.1 ≤ t.1 <;> by_cases h2 : x i = true <;> simp [h1, h2]
        rw [hcard]
        let sPer := Finset.univ.filter fun i : Fin N ↦
          S + L ≤ i.1 ∧ i.1 < t.1 + 1 ∧ (i.1 - (S + L) + 1) % K_pad = 0
        let sLast : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.1 + 1 = N
        have hsub : (Finset.univ.filter fun i : Fin N ↦
            (S + L ≤ i.1 ∧ i.1 ≤ t.1) ∧ x i = true) ⊆ sPer ∪ sLast := by
          intro i hi
          rcases (Finset.mem_filter.mp hi).2 with ⟨⟨h1, h2⟩, hxt⟩
          unfold x encodeCycles at hxt; dsimp only at hxt
          have hn1 : ¬(i.1 < numSav * d) := by omega
          have hn2 : ¬(i.1 < numSav * d + cyclePrefix v n) := by omega
          simp only [hn1, hn2, ↓reduceIte, decide_eq_true_eq] at hxt
          rw [Finset.mem_union]
          rcases hxt with hNlast | hmod
          · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNlast⟩
          · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by omega, hmod⟩
        have hsLast_le : sLast.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by omega)
        have hsPer_le : sPer.card ≤ (t' - L) / K_pad := by
          have hsub_eq : t.1 + 1 - (S + L) = t' - L := by omega
          have hbd := card_filter_shift_mod_eq_zero (N := N) (S + L) (t.1 + 1) K_pad
          rwa [hsub_eq] at hbd
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
      have hdiv_le : (((t' - L) / K_pad : ℕ) : ℝ) ≤ q * ((t' - L : ℕ) : ℝ) := by
        have hnat : ((t' - L) / K_pad) * K_pad ≤ t' - L := Nat.div_mul_le_self _ _
        have h1 : (((t' - L) / K_pad : ℕ) : ℝ) * (K_pad : ℝ) ≤ ((t' - L : ℕ) : ℝ) := by
          exact_mod_cast hnat
        have h2 : (((t' - L) / K_pad : ℕ) : ℝ) * (1 / q) ≤
            (((t' - L) / K_pad : ℕ) : ℝ) * (K_pad : ℝ) :=
          mul_le_mul_of_nonneg_left hKpad (Nat.cast_nonneg _)
        have h3 : (((t' - L) / K_pad : ℕ) : ℝ) * (1 / q) ≤ ((t' - L : ℕ) : ℝ) := h2.trans h1
        have h4 := mul_le_mul_of_nonneg_left h3 hq0.le
        have h5 : q * ((((t' - L) / K_pad : ℕ) : ℝ) * (1 / q)) =
            (((t' - L) / K_pad : ℕ) : ℝ) := by field_simp [hq0.ne']
        linarith
      have hcast : ((∑ i : Fin N with S + L ≤ i.1 ∧ i.1 ≤ t.1, if x i then 1 else 0 : ℕ) : ℝ) ≤
          (((t' - L) / K_pad : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
      linarith
    have hsum_min : ((min t' L : ℕ) : ℝ) + ((t' - L : ℕ) : ℝ) = (t' : ℝ) := by
      exact_mod_cast (by omega : min t' L + (t' - L) = t')
    have hx1_r : ((∑ i : Fin N with i.1 < S, if x i then 1 else 0 : ℕ) : ℝ) ≤ (numSav : ℝ) := by
      exact_mod_cast hx1
    rw [hx_split, Nat.cast_add, Nat.cast_add, hx2_eq]
    have hqmin : q * ((min t' L : ℕ) : ℝ) + q * ((t' - L : ℕ) : ℝ) = (t' : ℝ) * q := by
      rw [← mul_add, hsum_min, mul_comm]
    linarith [hx1_r, hx2_bd, hx3_bd, hSbuf, he_lb]

/-- Probability of `(goodEnergyEvent q d numSav N)ᶜ` under i.i.d. `Bernoulli(q)` energy arrivals. -/
lemma toOuterMeasure_compl_goodEnergyEvent_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {d numSav N : ℕ} (hSN : numSav * d < N) :
    ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
      (goodEnergyEvent q d numSav N)ᶜ).toReal ≤
      (numSav : ℝ) * (1 - q) ^ d +
      Real.exp (- (q ^ 2 / 2) * ((numSav * d : ℕ) : ℝ)) +
      ((N - numSav * d : ℕ) : ℝ) *
        Real.exp (- (q ^ 2 / 144) * ((numSav * d : ℕ) : ℝ) ^ 2 / ((N - numSav * d : ℕ) : ℝ)) := by
  let S := numSav * d
  have hS : S = numSav * d := rfl
  let μN := (PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toMeasure
  have hpi_eq : ∀ s : Set (Fin N → Bool),
      ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure s).toReal =
        (μN s).toReal := fun s ↦ by
    rw [show μN s = (PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure s
      from PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete]
  rw [hpi_eq]
  let B1 : Set (Fin N → Bool) :=
    ⋃ k ∈ Finset.range numSav,
      {e : Fin N → Bool | ∀ i : Fin N, k * d ≤ i.1 → i.1 < (k + 1) * d → e i = false}
  let B2 : Set (Fin N → Bool) :=
    {e : Fin N → Bool | (∑ i : Fin N with i.1 < S, if e i then (1 : ℝ) else 0) < (q / 2) * (S : ℝ)}
  let B3 : Set (Fin N → Bool) :=
    {e : Fin N → Bool | ∃ t ≤ N - S,
      (∑ i ∈ Finset.range t, if h : S + i < N then (if e ⟨S + i, h⟩ then (1 : ℝ) else 0) else 0) ≤
        (t : ℝ) * q - (q / 6) * (S : ℝ)}
  have hsub : (goodEnergyEvent q d numSav N)ᶜ ⊆ B1 ∪ (B2 ∪ B3) := by
    intro e he
    simp only [Set.mem_compl_iff, goodEnergyEvent, Set.mem_ofPred_eq, not_and_or, not_forall,
      not_le, not_lt] at he
    rcases he with ⟨k, hk, hsum⟩ | h2 | ⟨t, ht, h3⟩
    · left
      refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, fun i hi1 hi2 ↦ ?_⟩
      by_contra hne
      have htrue : e i = true := by cases h : e i <;> [exact absurd h hne; rfl]
      have hge : 1 ≤ ∑ j : Fin N with k * d ≤ j.1 ∧ j.1 < (k + 1) * d, if e j then 1 else 0 := by
        calc 1 = if e i then 1 else 0 := by simp [htrue]
          _ ≤ _ := Finset.single_le_sum (f := fun j : Fin N ↦ if e j then 1 else 0)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hi2⟩)
      omega
    · right; left; exact h2
    · right; right; exact ⟨t, ht, h3⟩
  -- Bound `μN B1 ≤ numSav * (1 - q)^d` via coordinate projection to `Fin d`.
  have hB1 : μN B1 ≤ ENNReal.ofReal ((numSav : ℝ) * (1 - q) ^ d) := by
    have huni : μN B1 ≤ ∑ k ∈ Finset.range numSav,
        μN {e : Fin N → Bool | ∀ i : Fin N, k * d ≤ i.1 → i.1 < (k + 1) * d → e i = false} :=
      measure_biUnion_finset_le _ _
    have hterm : ∀ k ∈ Finset.range numSav,
        μN {e : Fin N → Bool | ∀ i : Fin N, k * d ≤ i.1 → i.1 < (k + 1) * d → e i = false} ≤
          ENNReal.ofReal ((1 - q) ^ d) := by
      intro k hk
      have hkS : (k + 1) * d ≤ N :=
        (Nat.mul_le_mul_right d (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans hSN.le
      have hkd : (k + 1) * d = k * d + d := by ring
      let emb : Fin d → Fin N := fun j ↦ ⟨k * d + j.1, by have := j.2; omega⟩
      have hemb : Function.Injective emb := fun j₁ j₂ h ↦
        Fin.ext (by have hval : k * d + j₁.1 = k * d + j₂.1 := congrArg Fin.val h; omega)
      let proj : (Fin N → Bool) → (Fin d → Bool) := fun e j ↦ e (emb j)
      have hpre : {e : Fin N → Bool | ∀ i : Fin N, k * d ≤ i.1 → i.1 < (k + 1) * d → e i = false} =
          proj ⁻¹' ({fun _ : Fin d ↦ false} : Set (Fin d → Bool)) := by
        ext e; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
          proj]
        refine ⟨fun h j ↦ h (emb j) (by dsimp [emb]; omega) (by dsimp [emb]; have := j.2; omega),
          fun h i hi1 hi2 ↦ ?_⟩
        have hlt : i.1 - k * d < d := by omega
        have := h ⟨i.1 - k * d, hlt⟩
        have heq : emb ⟨i.1 - k * d, hlt⟩ = i := Fin.ext (by dsimp [emb]; omega)
        rwa [heq] at this
      rw [hpre]
      have hmap : μN.map proj =
          (PMF.pi (fun _ : Fin d ↦ InformationTheory.bernoulliPMF q)).toMeasure := by
        dsimp only [μN]
        rw [PMF.toMeasure_map (f := proj) _ (Measurable.of_discrete),
          PMF.map_pi_comp_injective _ hemb]
      have hmeas : μN (proj ⁻¹' {fun _ : Fin d ↦ false}) =
          (μN.map proj) {fun _ : Fin d ↦ false} :=
        (Measure.map_apply (Measurable.of_discrete) (MeasurableSet.singleton _)).symm
      rw [hmeas, hmap, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
        PMF.pi_apply]
      have hbf : InformationTheory.bernoulliPMF q false = ENNReal.ofReal (1 - q) := by
        rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
          toReal_bernoulliPMF_apply hq0.le hq1 false]; simp
      simp only [hbf, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.ofReal_pow (by linarith)]
    calc μN B1 ≤ ∑ _k ∈ Finset.range numSav, ENNReal.ofReal ((1 - q) ^ d) :=
          huni.trans (Finset.sum_le_sum hterm)
      _ = ENNReal.ofReal ((numSav : ℝ) * (1 - q) ^ d) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  -- Bound `μN B2 ≤ exp(-(q^2/2) * S)` via `map_energySeqMeasure_fin` and
  -- `measure_sum_energyRV_le_le`.
  have hB2 : μN B2 ≤ ENNReal.ofReal (Real.exp (- (q ^ 2 / 2) * (S : ℝ))) := by
    have hmap := map_energySeqMeasure_fin q N
    dsimp only [μN]
    have hmeas_proj : Measurable (fun (ω : ℕ → Bool) (i : Fin N) ↦ ω i.1) :=
      Measurable.of_eval fun i : Fin N ↦ measurable_pi_apply i.1
    rw [← hmap, Measure.map_apply hmeas_proj MeasurableSet.of_discrete]
    have hsub2 : (fun (ω : ℕ → Bool) (i : Fin N) ↦ ω i.1) ⁻¹' B2 ⊆
        {ω : ℕ → Bool | ∑ i ∈ Finset.range S, energyRV i ω ≤ (S : ℝ) * q - (q / 2) * (S : ℝ)} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, B2] at hω ⊢
      have hsum_eq : ∑ i ∈ Finset.range S, energyRV i ω =
          ∑ i : Fin N with i.1 < S, if ω i.1 then (1 : ℝ) else 0 := by
        refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_range.mp hk).trans hSN⟩) ?_ ?_ ?_ ?_
        · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩
        · intro k₁ _ k₂ _ h; exact congrArg Fin.val h
        · intro i hi; exact ⟨i.1, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩
        · intro k _; exact energyRV_apply k ω
      rw [hsum_eq]; linarith
    calc energySeqMeasure q ((fun (ω : ℕ → Bool) (i : Fin N) ↦ ω i.1) ⁻¹' B2)
        ≤ energySeqMeasure q {ω | ∑ i ∈ Finset.range S, energyRV i ω ≤
            (S : ℝ) * q - (q / 2) * (S : ℝ)} := measure_mono hsub2
      _ ≤ ENNReal.ofReal (Real.exp (-2 * ((q / 2) * (S : ℝ)) ^ 2 / (S : ℝ))) :=
          measure_sum_energyRV_le_le hq0.le hq1 S (by positivity)
      _ ≤ ENNReal.ofReal (Real.exp (- (q ^ 2 / 2) * (S : ℝ))) := by
          apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
          rcases Nat.eq_zero_or_pos S with hS0 | hSpos
          · simp [hS0]
          · have hSp : (0 : ℝ) < S := Nat.cast_pos.mpr hSpos
            have : -2 * ((q / 2) * (S : ℝ)) ^ 2 / (S : ℝ) = -(q ^ 2 / 2) * (S : ℝ) := by
              field_simp [hSp.ne']
            linarith
  -- Bound `μN B3` via shifting to `Fin (N - S)` and `measure_exists_prefix_energy_le_pi_bernoulli`.
  have hB3 : μN B3 ≤ ENNReal.ofReal (((N - S : ℕ) : ℝ) *
      Real.exp (- (q ^ 2 / 144) * (S : ℝ) ^ 2 / ((N - S : ℕ) : ℝ))) := by
    rcases Nat.eq_zero_or_pos S with hS0 | hSpos
    · have h1 : μN B3 ≤ 1 := prob_le_one
      have hge1 : (1 : ℝ) ≤ ((N - S : ℕ) : ℝ) *
          Real.exp (- (q ^ 2 / 144) * (S : ℝ) ^ 2 / ((N - S : ℕ) : ℝ)) := by
        rw [hS0]; simp only [Nat.sub_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, zero_div, Real.exp_zero, mul_one]
        exact_mod_cast (show 1 ≤ N by omega)
      exact h1.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hge1)
    · let emb : Fin (N - S) → Fin N := fun j ↦ ⟨S + j.1, by have := j.2; omega⟩
      have hemb : Function.Injective emb := fun j₁ j₂ h ↦
        Fin.ext (by have hval : S + j₁.1 = S + j₂.1 := congrArg Fin.val h; omega)
      let proj : (Fin N → Bool) → (Fin (N - S) → Bool) := fun e j ↦ e (emb j)
      let B3' : Set (Fin (N - S) → Bool) :=
        {E | ∃ t ≤ N - S,
          (∑ i ∈ Finset.range t, if h : i < N - S then (if E ⟨i, h⟩ then (1 : ℝ) else 0) else 0) ≤
            (t : ℝ) * q - (q / 6) * (S : ℝ)}
      have hpre : B3 = proj ⁻¹' B3' := by
        ext e; simp only [B3, B3', Set.mem_preimage, Set.mem_ofPred_eq, proj]
        refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
        have hsum : (∑ i ∈ Finset.range t,
            if h : S + i < N then (if e ⟨S + i, h⟩ then (1 : ℝ) else 0) else 0) =
            (∑ i ∈ Finset.range t,
            if h : i < N - S then (if e (emb ⟨i, h⟩) then (1 : ℝ) else 0) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases hi : i < N - S
            · have hi' : S + i < N := by omega
              simp only [hi, hi', ↓reduceDIte, emb]
            · have hi' : ¬(S + i < N) := by omega
              simp only [hi, hi', ↓reduceDIte]
        rw [hsum]
      rw [hpre]
      have hmap : μN.map proj =
          (PMF.pi (fun _ : Fin (N - S) ↦ InformationTheory.bernoulliPMF q)).toMeasure := by
        dsimp only [μN]
        rw [PMF.toMeasure_map (f := proj) _ (Measurable.of_discrete),
          PMF.map_pi_comp_injective _ hemb]
      have hmeas : μN (proj ⁻¹' B3') = (μN.map proj) B3' :=
        (Measure.map_apply (Measurable.of_discrete) MeasurableSet.of_discrete).symm
      rw [hmeas, hmap]
      have hBpos : 0 < (q / 6) * (S : ℝ) := by positivity
      have hbd := measure_exists_prefix_energy_le_pi_bernoulli hq0.le hq1 (N - S) hBpos
      refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
      have hNSp : (0 : ℝ) < ((N - S : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - S by omega)
      have heq : -((q / 6) * (S : ℝ)) ^ 2 / (4 * ((N - S : ℕ) : ℝ)) =
          -(q ^ 2 / 144) * (S : ℝ) ^ 2 / ((N - S : ℕ) : ℝ) := by field_simp [hNSp.ne']; ring
      rw [heq]
  have htot : μN (goodEnergyEvent q d numSav N)ᶜ ≤
      ENNReal.ofReal ((numSav : ℝ) * (1 - q) ^ d +
        Real.exp (- (q ^ 2 / 2) * (S : ℝ)) +
        ((N - S : ℕ) : ℝ) * Real.exp (- (q ^ 2 / 144) * (S : ℝ) ^ 2 / ((N - S : ℕ) : ℝ))) := by
    have hu1 := measure_mono (μ := μN) hsub
    have hu2 := measure_union_le (μ := μN) B1 (B2 ∪ B3)
    have hu3 := measure_union_le (μ := μN) B2 B3
    have hadd1 := add_le_add hB2 hB3
    have hadd2 := add_le_add hB1 (hu3.trans hadd1)
    refine (hu1.trans (hu2.trans hadd2)).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
        (by positivity)]
    rw [add_assoc]
  have hrhs_nn : 0 ≤ (numSav : ℝ) * (1 - q) ^ d + Real.exp (- (q ^ 2 / 2) * (S : ℝ)) +
      ((N - S : ℕ) : ℝ) * Real.exp (- (q ^ 2 / 144) * (S : ℝ) ^ 2 / ((N - S : ℕ) : ℝ)) :=
    add_nonneg (add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)) (Real.exp_pos _).le)
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  have hle_tr := (ENNReal.toReal_le_toReal (measure_ne_top μN _) ENNReal.ofReal_ne_top).mpr htot
  rwa [ENNReal.toReal_ofReal hrhs_nn] at hle_tr

/-- Convert a finite-support `InterUpdatePMF` (supported on `{1, ..., K}`) to a `PMF (Fin K)`. -/
def finiteSupportPMF (V : InterUpdatePMF) (K : ℕ)
    (hsupp : ∀ v : ℕ, K < v → V.pmf v = 0) : PMF (Fin K) :=
  ⟨fun i ↦ V.pmf (i.1 + 1), by
    have hsum1 : ∑ v ∈ Finset.range (K + 1), V.pmf v = 1 := by
      have hts := V.pmf.tsum_coe
      rwa [tsum_eq_sum (s := Finset.range (K + 1)) fun v hv ↦
        hsupp v (by simp only [Finset.mem_range, not_lt] at hv; omega)] at hts
    rw [Finset.sum_range_succ', V.apply_zero, add_zero] at hsum1
    have hfin : ∑ i : Fin K, V.pmf (i.1 + 1) = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ V.pmf (k + 1))]; exact hsum1
    rw [← hfin]
    exact hasSum_fintype _⟩

/-- Evaluation of `finiteSupportPMF`. -/
lemma finiteSupportPMF_apply (V : InterUpdatePMF) (K : ℕ)
    (hsupp : ∀ v : ℕ, K < v → V.pmf v = 0) (i : Fin K) :
    finiteSupportPMF V K hsupp i = V.pmf (i.1 + 1) := by rfl

/-- First moment of `finiteSupportPMF` equals `V.firstMoment`. -/
lemma finiteSupportPMF_firstMoment (V : InterUpdatePMF) (K : ℕ)
    (hsupp : ∀ v : ℕ, K < v → V.pmf v = 0) :
    ∑ i : Fin K, (finiteSupportPMF V K hsupp i).toReal * ((i.1 + 1 : ℕ) : ℝ) = V.firstMoment := by
  rw [InterUpdatePMF.firstMoment_def, tsum_eq_sum (s := Finset.range (K + 1)) fun v hv ↦ by
    rw [hsupp v (by simp only [Finset.mem_range, not_lt] at hv; omega)]; simp]
  rw [Finset.sum_range_succ', V.apply_zero, ENNReal.toReal_zero, zero_mul, add_zero]
  simp_rw [finiteSupportPMF_apply]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ (V.pmf (k + 1)).toReal * ((k + 1 : ℕ) : ℝ)) K

/-- Second moment of `finiteSupportPMF` equals `V.secondMoment`. -/
lemma finiteSupportPMF_secondMoment (V : InterUpdatePMF) (K : ℕ)
    (hsupp : ∀ v : ℕ, K < v → V.pmf v = 0) :
    ∑ i : Fin K, (finiteSupportPMF V K hsupp i).toReal * ((i.1 + 1 : ℕ) : ℝ) ^ 2 =
      V.secondMoment := by
  rw [InterUpdatePMF.secondMoment_def, tsum_eq_sum (s := Finset.range (K + 1)) fun v hv ↦ by
    rw [hsupp v (by simp only [Finset.mem_range, not_lt] at hv; omega)]; simp]
  rw [Finset.sum_range_succ', V.apply_zero, ENNReal.toReal_zero, zero_mul, add_zero]
  simp_rw [finiteSupportPMF_apply]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ (V.pmf (k + 1)).toReal * ((k + 1 : ℕ) : ℝ) ^ 2) K

/-- Entropy in bits of `finiteSupportPMF` equals `V.entropyBits`. -/
lemma finiteSupportPMF_entropyBits (V : InterUpdatePMF) (K : ℕ)
    (hsupp : ∀ v : ℕ, K < v → V.pmf v = 0) :
    (∑ i : Fin K, Real.negMulLog (finiteSupportPMF V K hsupp i).toReal) / Real.log 2 =
      V.entropyBits := by
  rw [InterUpdatePMF.entropyBits_def]
  congr 1
  rw [tsum_eq_sum (s := Finset.range (K + 1)) fun v hv ↦ by
    rw [hsupp v (by simp only [Finset.mem_range, not_lt] at hv; omega)]; simp]
  rw [Finset.sum_range_succ', V.apply_zero, ENNReal.toReal_zero, Real.negMulLog_zero, add_zero]
  simp_rw [finiteSupportPMF_apply]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ Real.negMulLog (V.pmf (k + 1)).toReal) K

/-- Probability upper bound for any strongly `δ`-typical sequence under `(Vfin)^n`:
`P(v) ≤ 2^(-(1 - δ) * n * V.entropyBits)`. -/
lemma toReal_pi_le_of_mem_stronglyTypicalSet {K n : ℕ} (p : PMF (Fin K))
    {δ : ℝ} {v : Fin n → Fin K}
    (hv : v ∈ InformationTheory.stronglyTypicalSet p n δ) :
    (PMF.pi (fun _ : Fin n ↦ p) v).toReal ≤
      Real.exp (- (1 - δ) * (n : ℝ) * ∑ a : Fin K, Real.negMulLog (p a).toReal) := by
  have hpi : (PMF.pi (fun _ : Fin n ↦ p) v).toReal = ∏ j : Fin n, (p (v j)).toReal := by
    rw [PMF.pi_apply, ENNReal.toReal_prod]
  rw [hpi]
  -- Group product by symbol `a : Fin K`.
  have hgrp : ∏ j : Fin n, (p (v j)).toReal =
      ∏ a : Fin K, (p a).toReal ^ (Function.occCount v a) := by
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := v) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
      Finset.prod_const, Function.occCount_eq_card_filter]
  rw [hgrp]
  by_cases hzero : ∃ a : Fin K, (p a).toReal = 0 ∧ 0 < Function.occCount v a
  · rcases hzero with ⟨a, ha0, hpos⟩
    have hprod0 : ∏ b : Fin K, (p b).toReal ^ (Function.occCount v b) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (by rw [ha0, zero_pow hpos.ne'])
    rw [hprod0]; exact (Real.exp_pos _).le
  · push Not at hzero
    -- Every `a` with `occCount v a > 0` has `(p a).toReal > 0`, and `p a ≤ 1`.
    have hlog_eq : ∏ a : Fin K, (p a).toReal ^ (Function.occCount v a) =
        Real.exp (∑ a : Fin K, (Function.occCount v a : ℝ) * Real.log (p a).toReal) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rcases (ENNReal.toReal_nonneg (a := p a)).eq_or_lt with hpa0 | hpa_pos
      · have hocc0 : Function.occCount v a = 0 := Nat.eq_zero_of_le_zero (hzero a hpa0.symm)
        simp [hocc0]
      · rw [mul_comm, Real.exp_mul, Real.exp_log hpa_pos, Real.rpow_natCast]
    rw [hlog_eq]
    apply Real.exp_le_exp.mpr
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hpa_le1 : (p a).toReal ≤ 1 := by
      have : p a ≤ 1 := p.coe_le_one a
      exact (ENNReal.toReal_le_toReal (p.apply_ne_top a) ENNReal.one_ne_top).mpr this
    have hlog_nonpos : Real.log (p a).toReal ≤ 0 :=
      Real.log_nonpos ENNReal.toReal_nonneg hpa_le1
    have hocc_ge := InformationTheory.le_occCount_of_mem_stronglyTypicalSet hv a
    have hmul := mul_le_mul_of_nonpos_right hocc_ge hlog_nonpos
    simp only [Real.negMulLog]
    linarith

end SaveAndTransmitEngine

end Papers.arxiv_2202_11682

end
