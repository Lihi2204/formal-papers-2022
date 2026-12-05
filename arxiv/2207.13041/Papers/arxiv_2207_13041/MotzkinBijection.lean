module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pamela E. Harris, Brian M. Kamau, J. Carlos
   Martínez Mori, Roger Tian, "On the Outcome Map of MVP Parking Functions: Permutations
   Avoiding 321 and 3412, and Motzkin Paths", arXiv:2207.13041,
   https://arxiv.org/abs/2207.13041, DOI: https://doi.org/10.54550/ECA2023V3S2R11. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13041.MotzkinBracketing

import Mathlib.Tactic.FinCases

/-!
# Inverse Construction and Bijection Between the Longest-Word MVP Fiber and Motzkin Paths

This module formalizes the inverse map
$\Phi^{-1} : \mathcal{M}_n \to \mathcal{O}_{\mathrm{MVP}_n}^{-1}(w_0)$, the laminar enclosure
parking dynamics, the bijection $\Phi : \mathcal{O}_{\mathrm{MVP}_n}^{-1}(w_0) \simeq
\mathcal{M}_n$, the Motzkin fiber cardinality theorem $|\mathcal{O}_{\mathrm{MVP}_n}^{-1}(w_0)| =
M_n$, and the length-`9` worked examples from Section 4 of `arXiv:2207.13041` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2207_13041.motzkinToPref`: inverse preference construction $\Phi^{-1}(P)$ for a
  Motzkin path $P \in \mathcal{M}_n$.
- `Papers.arxiv_2207_13041.mvpStreet_lt_u_of_lt_revPerm`: bumping-isolation invariant left of
  spot `u` prior to car `Fin.revPerm u`.
- `Papers.arxiv_2207_13041.enclosure_cars_and_mvpStreet`,
  `Papers.arxiv_2207_13041.motzkinToPref_mem_mvpFiber_revPerm`: laminar enclosure parking
  dynamics and membership $\Phi^{-1}(P) \in \mathcal{O}_{\mathrm{MVP}_n}^{-1}(w_0)$.
- `Papers.arxiv_2207_13041.mvpFiberRevPermEquivMotzkinPath`,
  `Papers.arxiv_2207_13041.card_mvpFiber_revPerm_eq_card_motzkinPath`,
  `Papers.arxiv_2207_13041.card_mvpFiber_revPerm`: bijection
  $\mathcal{O}_{\mathrm{MVP}_n}^{-1}(w_0) \simeq \mathcal{M}_n$ and Motzkin fiber cardinality.
- `Papers.arxiv_2207_13041.examMotzkinPath1`, `Papers.arxiv_2207_13041.examMotzkinPath2`:
  length-`9` worked examples of $\Phi^{-1}$ and laminar level.

## Source correspondence

- `main.tex` (`arXiv:2207.13041`):
  - `\label{thm:motzkin}` (lines 1000–1005): `card_mvpFiber_revPerm_eq_card_motzkinPath`,
    `card_mvpFiber_revPerm`.
  - `\label{mvp construction}` (lines 1067–1075): `motzkinToPref`.
  - `\label{enc exm}`, `\label{fig:p1}` (lines 1079–1120, 1216): `examMotzkinPath1`,
    `motzkinToPref_examMotzkinPath1`, `motzkinToPref_examMotzkinPath1_mem_mvpFiber`,
    `maximalEnclosures_examMotzkinPath1`.
  - `\label{enc exm 2}`, `\label{fig:p2}` (lines 1127–1171, 1217, 1228): `examMotzkinPath2`,
    `motzkinToPref_examMotzkinPath2`, `motzkinToPref_examMotzkinPath2_mem_mvpFiber`,
    `maximalEnclosures_examMotzkinPath2`, `laminarLevel_examMotzkinPath2`.
  - `\label{upward parks downward}` (lines 1232–1244): `enclosure_cars_and_mvpStreet`.
  - `\label{inv mot}` (lines 1246–1252): `motzkinToPref_mem_mvpFiber_revPerm`.
  - `\label{motzkin thm}` (lines 1255–1258): `mvpFiberRevPermEquivMotzkinPath`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_13041

open Equiv Finset

private theorem revPerm_lt_revPerm {n : ℕ} {i j : Fin n} :
    Fin.revPerm i < Fin.revPerm j ↔ j < i := by simp [Fin.rev_lt_rev]

private theorem revPerm_le_revPerm {n : ℕ} {i j : Fin n} :
    Fin.revPerm i ≤ Fin.revPerm j ↔ j ≤ i := by simp [Fin.rev_le_rev]

private theorem revPerm_lt_iff {n : ℕ} {i j : Fin n} :
    Fin.revPerm i < j ↔ Fin.revPerm j < i := by simp [Fin.rev_lt_iff]

/-! ### Inverse map from Motzkin paths to preference vectors -/

/-- Inverse preference vector $\Phi^{-1}(P) : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ associated with
a Motzkin path `P`: if step `Fin.revPerm c` is a downward diagonal (`-1`), car `c` prefers the
upward diagonal paired with `Fin.revPerm c` under `bracketEquiv P`; otherwise step `Fin.revPerm c`
is nondecreasing and car `c` prefers spot `Fin.revPerm c`. -/
def motzkinToPref {n : ℕ} (P : MotzkinPath n) (c : Fin n) : Fin n :=
  if hd : P.1.steps (Fin.revPerm c) = -1 then ((bracketEquiv P).symm ⟨Fin.revPerm c, hd⟩).1
  else Fin.revPerm c

/-- Unapplied unfolding formula for `motzkinToPref`. -/
theorem motzkinToPref_def {n : ℕ} (P : MotzkinPath n) :
    motzkinToPref P = fun c ↦
      if hd : P.1.steps (Fin.revPerm c) = -1 then ((bracketEquiv P).symm ⟨Fin.revPerm c, hd⟩).1
      else Fin.revPerm c := by rfl

/-- Pointwise unfolding formula for `motzkinToPref`. -/
theorem motzkinToPref_apply {n : ℕ} (P : MotzkinPath n) (c : Fin n) :
    motzkinToPref P c =
      if hd : P.1.steps (Fin.revPerm c) = -1 then ((bracketEquiv P).symm ⟨Fin.revPerm c, hd⟩).1
      else Fin.revPerm c := by rfl

/-- When step `Fin.revPerm c` is nondecreasing (`0 ≤ P.1.steps (Fin.revPerm c)`), car `c` prefers
spot `Fin.revPerm c`. -/
theorem motzkinToPref_of_nonneg {n : ℕ} {P : MotzkinPath n} {c : Fin n}
    (h : 0 ≤ P.1.steps (Fin.revPerm c)) : motzkinToPref P c = Fin.revPerm c := by
  have hne : P.1.steps (Fin.revPerm c) ≠ -1 := by omega
  rw [motzkinToPref_apply]; simp only [hne, ↓reduceDIte]

/-- When `(u, Fin.revPerm c)` is a bracketed pair of `P`, car `c` prefers spot `u`. -/
theorem motzkinToPref_of_isBracketPair {n : ℕ} {P : MotzkinPath n} {u c : Fin n}
    (h : IsBracketPair P u (Fin.revPerm c)) : motzkinToPref P c = u := by
  have hd : P.1.steps (Fin.revPerm c) = -1 := (isBracketPair_props h).2.2.1
  rw [motzkinToPref_apply]; simp only [hd, ↓reduceDIte]
  exact bracketEquiv_symm_apply_eq_iff.mpr h

/-- Every car `c` prefers a spot at most `Fin.revPerm c` under `motzkinToPref P`. -/
theorem motzkinToPref_le_revPerm {n : ℕ} (P : MotzkinPath n) (c : Fin n) :
    motzkinToPref P c ≤ Fin.revPerm c := by
  rw [motzkinToPref_apply]; split_ifs with hd
  · exact (isBracketPair_lt (isBracketPair_bracketEquiv_symm P ⟨Fin.revPerm c, hd⟩)).le
  · exact le_rfl

/-- Characterization of when car `c` prefers spot `j` under `motzkinToPref P`: either step `j` is
nondecreasing and `c = Fin.revPerm j`, or `(j, Fin.revPerm c)` is a bracketed pair of `P`. -/
theorem motzkinToPref_eq_iff {n : ℕ} {P : MotzkinPath n} {c j : Fin n} :
    motzkinToPref P c = j ↔
      (0 ≤ P.1.steps j ∧ c = Fin.revPerm j) ∨ IsBracketPair P j (Fin.revPerm c) := by
  rw [motzkinToPref_apply]; split_ifs with hd
  · rw [bracketEquiv_symm_apply_eq_iff]
    refine ⟨Or.inr, fun h ↦ h.elim (fun ⟨h0, hc⟩ ↦ ?_) id⟩
    have hcj : Fin.revPerm c = j := by rw [hc]; simp
    rw [hcj] at hd; omega
  · have hge := P.1.step_ge (Fin.revPerm c)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h; exact Or.inl ⟨by omega, by simp⟩
    · rcases h with ⟨_, rfl⟩ | hpair <;> [simp; exact (hd (isBracketPair_props hpair).2.2.1).elim]

private theorem filter_motzkinToPref_eq_of_steps_eq_neg_one {n : ℕ} {P : MotzkinPath n} {j : Fin n}
    (hj : P.1.steps j = -1) :
    (Finset.univ.filter fun c : Fin n ↦ motzkinToPref P c = j) = ∅ := by
  ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
    motzkinToPref_eq_iff]
  rintro (⟨_, _⟩ | hpair)
  · omega
  · have := (isBracketPair_props hpair).2.1; omega

private theorem filter_motzkinToPref_eq_of_steps_eq_zero {n : ℕ} {P : MotzkinPath n} {j : Fin n}
    (hj : P.1.steps j = 0) :
    (Finset.univ.filter fun c : Fin n ↦ motzkinToPref P c = j) = {Fin.revPerm j} := by
  ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    motzkinToPref_eq_iff]
  refine ⟨?_, fun hc ↦ Or.inl ⟨by omega, hc⟩⟩
  rintro (⟨_, hc⟩ | hpair)
  · exact hc
  · have := (isBracketPair_props hpair).2.1; omega

private theorem filter_motzkinToPref_eq_of_isBracketPair {n : ℕ} {P : MotzkinPath n} {u d : Fin n}
    (h : IsBracketPair P u d) :
    (Finset.univ.filter fun c : Fin n ↦ motzkinToPref P c = u) =
      {Fin.revPerm d, Fin.revPerm u} := by
  have hu1 : P.1.steps u = 1 := (isBracketPair_props h).2.1
  ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, motzkinToPref_eq_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨_, rfl⟩ | hpair)
    · exact Or.inr rfl
    · have hd_eq := (existsUnique_down_of_steps_eq_one P hu1).unique hpair h
      exact Or.inl (by rw [← hd_eq]; simp)
  · rintro (rfl | rfl)
    · exact Or.inr (by simpa using h)
    · exact Or.inl ⟨by omega, rfl⟩

/-- Under `motzkinToPref P`, zero cars prefer any downward diagonal (`P.1.steps j = -1`). -/
theorem prefCount_motzkinToPref_of_steps_eq_neg_one {n : ℕ} {P : MotzkinPath n} {j : Fin n}
    (hj : P.1.steps j = -1) : Combinatorics.prefCount (motzkinToPref P) j = 0 := by
  rw [Combinatorics.prefCount_def, filter_motzkinToPref_eq_of_steps_eq_neg_one hj,
    Finset.card_empty]

/-- Under `motzkinToPref P`, exactly one car prefers any horizontal step (`P.1.steps j = 0`). -/
theorem prefCount_motzkinToPref_of_steps_eq_zero {n : ℕ} {P : MotzkinPath n} {j : Fin n}
    (hj : P.1.steps j = 0) : Combinatorics.prefCount (motzkinToPref P) j = 1 := by
  rw [Combinatorics.prefCount_def, filter_motzkinToPref_eq_of_steps_eq_zero hj,
    Finset.card_singleton]

/-- Under `motzkinToPref P`, exactly two cars prefer any upward diagonal (`P.1.steps j = 1`). -/
theorem prefCount_motzkinToPref_of_steps_eq_one {n : ℕ} {P : MotzkinPath n} {j : Fin n}
    (hj : P.1.steps j = 1) : Combinatorics.prefCount (motzkinToPref P) j = 2 := by
  obtain ⟨d, hd, _⟩ := existsUnique_down_of_steps_eq_one P hj
  rw [Combinatorics.prefCount_def, filter_motzkinToPref_eq_of_isBracketPair hd,
    Finset.card_pair (Fin.revPerm.injective.ne (ne_of_gt (isBracketPair_lt hd)))]

/-- At every spot `j`, `(Combinatorics.prefCount (motzkinToPref P) j : ℤ) - 1` recovers the step
displacement `P.1.steps j`. -/
theorem prefCount_motzkinToPref_cast_sub_one {n : ℕ} (P : MotzkinPath n) (j : Fin n) :
    (Combinatorics.prefCount (motzkinToPref P) j : ℤ) - 1 = P.1.steps j := by
  have hge := P.1.step_ge j; have hle := P.2 j
  rcases eq_or_lt_of_le hge with hneg | hgt
  · rw [prefCount_motzkinToPref_of_steps_eq_neg_one hneg.symm]; omega
  · rcases eq_or_lt_of_le hle with hpos | hlt
    · rw [prefCount_motzkinToPref_of_steps_eq_one hpos, hpos]; rfl
    · have h0 : P.1.steps j = 0 := by omega
      rw [prefCount_motzkinToPref_of_steps_eq_zero h0, h0]; rfl

/-! ### Bumping-isolation invariant prior to car `Fin.revPerm u` -/

private theorem mvpStep_eq_of_lt {n : ℕ} (street : Fin n → Option (Fin n)) (c p j : Fin n)
    (hjp : j < p) : mvpStep street c p j = street j := by
  rcases hsp : street p with _ | old
  · rw [mvpStep_of_eq_none hsp, Function.update_of_ne (ne_of_lt hjp)]
  · rcases hgt : firstEmptyGt street p with _ | k
    · rw [mvpStep_of_eq_some_of_eq_none hsp hgt, Function.update_of_ne (ne_of_lt hjp)]
    · rw [mvpStep_of_eq_some_of_eq_some hsp hgt,
        Function.update_of_ne (ne_of_lt (hjp.trans (firstEmptyGt_eq_some_iff.mp hgt).1)),
        Function.update_of_ne (ne_of_lt hjp)]

/-- Bumping-isolation invariant: if for every spot `j < u` at most one car `c < Fin.revPerm u`
prefers `j`, then at every step `t ≤ (Fin.revPerm u).1`, each arrived car preferring `< u` sits at
its own preferred spot without bumping, and every car occupying a spot `j < u` preferred `j`. -/
theorem mvpStreet_lt_u_of_lt_revPerm {n : ℕ} (α : Fin n → Fin n) (u : Fin n)
    (hcard : ∀ j : Fin n, j < u →
      (Finset.univ.filter fun c : Fin n ↦ c < Fin.revPerm u ∧ α c = j).card ≤ 1)
    {t : ℕ} (ht : t ≤ (Fin.revPerm u).1) :
    (∀ c : Fin n, c.1 < t → α c < u → mvpStreet α t (α c) = some c) ∧
      (∀ j c : Fin n, j < u → mvpStreet α t j = some c → α c = j ∧ c.1 < t) := by
  induction t with
  | zero =>
    exact ⟨fun _ hc _ ↦ (Nat.not_lt_zero _ hc).elim,
      fun j _ _ hj ↦ by rw [mvpStreet_zero] at hj; cases hj⟩
  | succ t ih =>
    have ht_lt_rev : t < (Fin.revPerm u).1 := Nat.lt_of_succ_le ht
    have ht_lt_n : t < n := ht_lt_rev.trans (Fin.revPerm u).isLt
    obtain ⟨iha, ihb⟩ := ih ht_lt_rev.le
    let ct : Fin n := ⟨t, ht_lt_n⟩
    have hct_lt : ct < Fin.revPerm u := Fin.lt_def.mpr ht_lt_rev
    rw [mvpStreet_succ_of_lt α ht_lt_n]
    change (∀ c : Fin n, c.1 < t + 1 → α c < u →
        mvpStep (mvpStreet α t) ct (α ct) (α c) = some c) ∧
      (∀ j c : Fin n, j < u → mvpStep (mvpStreet α t) ct (α ct) j = some c → α c = j ∧ c.1 < t + 1)
    rcases lt_or_ge (α ct) u with hpref_lt | hpref_ge
    · have hnone : mvpStreet α t (α ct) = none := by
        rcases hs : mvpStreet α t (α ct) with _ | old
        · rfl
        · obtain ⟨hold_pref, hold_lt⟩ := ihb (α ct) old hpref_lt hs
          have heq := Finset.card_le_one_iff.mp (hcard (α ct) hpref_lt)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (hold_lt.trans ht_lt_rev),
              hold_pref⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hct_lt, rfl⟩)
          have : old.1 = t := congrArg Fin.val heq; omega
      rw [mvpStep_of_eq_none hnone]
      refine ⟨fun c hc hcu ↦ ?_, fun j c hju hj ↦ ?_⟩
      · rcases eq_or_ne c ct with rfl | hne
        · exact Function.update_self _ _ _
        · have hc_lt_t : c.1 < t := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc)
            (Fin.val_ne_of_ne hne)
          have hpref_ne : α c ≠ α ct := fun heq ↦ hne <|
            Finset.card_le_one_iff.mp (hcard (α ct) hpref_lt)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (hc_lt_t.trans ht_lt_rev),
                heq⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hct_lt, rfl⟩)
          rw [Function.update_of_ne hpref_ne]; exact iha c hc_lt_t hcu
      · rcases eq_or_ne j (α ct) with rfl | hne
        · rw [Function.update_self, Option.some.injEq] at hj
          subst hj; exact ⟨rfl, Nat.lt_succ_self t⟩
        · rw [Function.update_of_ne hne] at hj
          obtain ⟨hpref, hlt⟩ := ihb j c hju hj; exact ⟨hpref, Nat.lt_succ_of_lt hlt⟩
    · refine ⟨fun c hc hcu ↦ ?_, fun j c hju hj ↦ ?_⟩
      · have hne : c ≠ ct := fun e ↦ not_lt_of_ge hpref_ge (e ▸ hcu)
        have hc_lt_t : c.1 < t := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) (Fin.val_ne_of_ne hne)
        rw [mvpStep_eq_of_lt _ _ _ _ (hcu.trans_le hpref_ge)]; exact iha c hc_lt_t hcu
      · rw [mvpStep_eq_of_lt _ _ _ _ (hju.trans_le hpref_ge)] at hj
        obtain ⟨hpref, hlt⟩ := ihb j c hju hj; exact ⟨hpref, Nat.lt_succ_of_lt hlt⟩

private theorem mvpStreet_ge_u_pref_ge {n : ℕ} (α : Fin n → Fin n) (u : Fin n)
    (hcard : ∀ j : Fin n, j < u →
      (Finset.univ.filter fun c : Fin n ↦ c < Fin.revPerm u ∧ α c = j).card ≤ 1)
    {t : ℕ} (ht : t ≤ (Fin.revPerm u).1) {j c : Fin n} (huj : u ≤ j)
    (hj : mvpStreet α t j = some c) : u ≤ α c := by
  by_contra hlt
  have hcu : α c < u := not_le.mp hlt
  have hsome := (mvpStreet_lt_u_of_lt_revPerm α u hcard ht).1 c (mvpStreet_lt_step α t hj) hcu
  exact not_lt_of_ge huj (mvpStreet_injective α t hj hsome ▸ hcu)

private theorem card_lt_revPerm_motzkinToPref_le_one {n : ℕ} (P : MotzkinPath n) {u j : Fin n}
    (hju : j < u) :
    (Finset.univ.filter fun c : Fin n ↦ c < Fin.revPerm u ∧ motzkinToPref P c = j).card ≤ 1 := by
  have hrev : Fin.revPerm u < Fin.revPerm j := revPerm_lt_revPerm.mpr hju
  rw [Finset.card_le_one_iff]
  intro c₁ c₂ hc₁ hc₂
  obtain ⟨h1_lt, h1_eq⟩ := (Finset.mem_filter.mp hc₁).2
  obtain ⟨h2_lt, h2_eq⟩ := (Finset.mem_filter.mp hc₂).2
  have hp₁ : IsBracketPair P j (Fin.revPerm c₁) := (motzkinToPref_eq_iff.mp h1_eq).resolve_left
    fun ⟨_, he⟩ ↦ ne_of_lt (h1_lt.trans hrev) he
  have hp₂ : IsBracketPair P j (Fin.revPerm c₂) := (motzkinToPref_eq_iff.mp h2_eq).resolve_left
    fun ⟨_, he⟩ ↦ ne_of_lt (h2_lt.trans hrev) he
  exact Fin.revPerm.injective <|
    (existsUnique_down_of_steps_eq_one P (isBracketPair_props hp₁).2.1).unique hp₁ hp₂

/-! ### Laminar enclosure parking dynamics and membership in the longest-word fiber -/

private theorem filter_motzkinToPref_mem_enclosure {n : ℕ} {P : MotzkinPath n} {u d : Fin n}
    (h : IsBracketPair P u d) :
    (Finset.univ.filter fun c : Fin n ↦ motzkinToPref P c ∈ enclosure u d) =
      Finset.Icc (Fin.revPerm d) (Fin.revPerm u) := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_enclosure_iff, Finset.mem_Icc]
  have hrhs : (Fin.revPerm d ≤ c ∧ c ≤ Fin.revPerm u) ↔ u ≤ Fin.revPerm c ∧ Fin.revPerm c ≤ d := by
    rw [← revPerm_le_revPerm (i := c), ← revPerm_le_revPerm (j := c)]; simp [and_comm]
  rw [hrhs, motzkinToPref_apply]
  split_ifs with hd
  · obtain ⟨u', hu'_def⟩ : ∃ u' : Fin n, ((bracketEquiv P).symm ⟨Fin.revPerm c, hd⟩).1 = u' :=
      ⟨_, rfl⟩
    rw [hu'_def]
    have hp' : IsBracketPair P u' (Fin.revPerm c) :=
      hu'_def ▸ isBracketPair_bracketEquiv_symm P ⟨Fin.revPerm c, hd⟩
    have hlt' := isBracketPair_lt hp'; have hlt := isBracketPair_lt h
    by_cases heq : (u', Fin.revPerm c) = (u, d)
    · obtain ⟨rfl, hd'⟩ := Prod.mk.inj heq
      rw [hd']; exact ⟨fun _ ↦ ⟨hlt.le, le_rfl⟩, fun _ ↦ ⟨le_rfl, hlt.le⟩⟩
    · rcases isBracketPair_trichotomy h hp' heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3 | h4
      · exact ⟨fun _ ↦ ⟨(h1.trans hlt').le, h2.le⟩, fun _ ↦ ⟨h1.le, (hlt'.trans h2).le⟩⟩
      · exact ⟨fun ⟨a, _⟩ ↦ absurd a (not_le_of_gt h1), fun ⟨_, b⟩ ↦ absurd b (not_le_of_gt h2)⟩
      · exact ⟨fun ⟨a, _⟩ ↦ absurd a (not_le_of_gt (hlt'.trans h3)),
          fun ⟨a, _⟩ ↦ absurd a (not_le_of_gt h3)⟩
      · exact ⟨fun ⟨_, b⟩ ↦ absurd b (not_le_of_gt h4),
          fun ⟨_, b⟩ ↦ absurd b (not_le_of_gt (h4.trans hlt'))⟩
  · rfl

private theorem mvpStreet_motzkinToPref_persist {n : ℕ} (P : MotzkinPath n) {v j c : Fin n}
    (hvj : v ≤ j) {t : ℕ} (ht : (Fin.revPerm v).1 + 1 ≤ t)
    (hj : mvpStreet (motzkinToPref P) ((Fin.revPerm v).1 + 1) j = some c) :
    mvpStreet (motzkinToPref P) t j = some c :=
  mvpStreet_eq_of_no_pref (motzkinToPref P) ht hj fun w hw _ hwj ↦ by
    have hv_lt_w : Fin.revPerm v < w := Fin.lt_def.mpr hw
    have hlt : motzkinToPref P w < v :=
      (motzkinToPref_le_revPerm P w).trans_lt (revPerm_lt_iff.mp hv_lt_w)
    exact ne_of_lt (hlt.trans_le hvj) hwj

/-- For any bracketed pair `(u, d)` of `P`, the cars preferring spots in `enclosure u d` are
precisely `Finset.Icc (Fin.revPerm d) (Fin.revPerm u)`, and after car `Fin.revPerm u` parks (step
`(Fin.revPerm u).1 + 1`), every spot `j ∈ enclosure u d` holds `Fin.revPerm j`. -/
theorem enclosure_cars_and_mvpStreet {n : ℕ} {P : MotzkinPath n} {u d : Fin n}
    (h : IsBracketPair P u d) :
    (Finset.univ.filter fun c : Fin n ↦ motzkinToPref P c ∈ enclosure u d) =
        Finset.Icc (Fin.revPerm d) (Fin.revPerm u) ∧
      ∀ j ∈ enclosure u d,
        mvpStreet (motzkinToPref P) ((Fin.revPerm u).1 + 1) j = some (Fin.revPerm j) := by
  refine ⟨filter_motzkinToPref_mem_enclosure h, ?_⟩
  suffices haux : ∀ m : ℕ, ∀ u d : Fin n, IsBracketPair P u d → laminarLevel P u d ≤ m →
      ∀ j ∈ enclosure u d,
        mvpStreet (motzkinToPref P) ((Fin.revPerm u).1 + 1) j = some (Fin.revPerm j) from
    haux (laminarLevel P u d) u d h le_rfl
  intro m; induction m with
  | zero =>
    intro u d hp hm; rw [laminarLevel_def] at hm; simp only [hp, ↓reduceIte] at hm; omega
  | succ m ih =>
    intro u d hp hm
    let α := motzkinToPref P; let z := Fin.revPerm u; let x := Fin.revPerm d
    obtain ⟨hud, hu1, _, _⟩ := isBracketPair_props hp
    have hxz : x < z := revPerm_lt_revPerm.mpr hud
    have hx_pref : α x = u := motzkinToPref_of_isBracketPair (by simpa [x] using hp)
    have hz_nonneg : 0 ≤ P.1.steps (Fin.revPerm z) := by simp [z, hu1]
    have hz_pref : α z = u := by simpa [α, z] using motzkinToPref_of_nonneg hz_nonneg
    have hu_at_z : mvpStreet α z.1 u = some x := by
      refine mvpStreet_eq_of_no_pref α (Nat.succ_le_of_lt (Fin.lt_def.mp hxz))
        (hx_pref ▸ mvpStreet_apply_pref_succ α x) fun w hwx hwz hwu ↦ ?_
      have hmem : w ∈ ({x, z} : Finset (Fin n)) := by
        rw [← filter_motzkinToPref_eq_of_isBracketPair hp]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu⟩
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · omega
      · have := Finset.mem_singleton.mp hmem'; subst this; omega
    have hmid_at_z : ∀ j ∈ Finset.Ioo u d, mvpStreet α z.1 j = some (Fin.revPerm j) := by
      intro j hj; obtain ⟨huj, _⟩ := Finset.mem_Ioo.mp hj
      rcases mem_inner_enclosure_or_steps_eq_zero hp hj with ⟨u', d', hp', huu', hdd', hj'⟩ | hj0
      · have hlvl := laminarLevel_lt_of_nested hp hp' huu' hdd'
        have hu'_lt_z : Fin.revPerm u' < z := revPerm_lt_revPerm.mpr huu'
        exact mvpStreet_motzkinToPref_persist P (mem_enclosure_iff.mp hj').1
          (Nat.succ_le_of_lt (Fin.lt_def.mp hu'_lt_z)) (ih u' d' hp' (by omega) j hj')
      · let cj := Fin.revPerm j
        have hcj_lt_z : cj < z := revPerm_lt_revPerm.mpr huj
        have hcj_nonneg : 0 ≤ P.1.steps (Fin.revPerm cj) := by simp [cj, hj0]
        have hcj_pref : α cj = j := by simpa [α, cj] using motzkinToPref_of_nonneg hcj_nonneg
        have hcj_occ : mvpStreet α ((Fin.revPerm j).1 + 1) j = some (Fin.revPerm j) := by
          change mvpStreet α (cj.1 + 1) j = some cj
          rw [← hcj_pref]; exact mvpStreet_apply_pref_succ α cj
        exact mvpStreet_motzkinToPref_persist P le_rfl
          (Nat.succ_le_of_lt (Fin.lt_def.mp hcj_lt_z)) hcj_occ
    have hd_at_z : mvpStreet α z.1 d = none := by
      rcases hs : mvpStreet α z.1 d with _ | w
      · rfl
      · have hw_lt : w < z := Fin.lt_def.mpr (mvpStreet_lt_step α z.1 hs)
        have hw_le : α w ≤ d := mvpStreet_pref_le α hs
        have hw_ge : u ≤ α w := mvpStreet_ge_u_pref_ge α u
          (fun _ hju ↦ card_lt_revPerm_motzkinToPref_le_one P hju) le_rfl hud.le hs
        have hw_mem : w ∈ Finset.Icc x z := by
          rw [← filter_motzkinToPref_mem_enclosure hp]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, mem_enclosure_iff.mpr ⟨hw_ge, hw_le⟩⟩
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hw_mem).1 with rfl | hxw
        · exact absurd (mvpStreet_injective α z.1 hu_at_z hs) (ne_of_lt hud)
        · let j := Fin.revPerm w
          have huj : u < j := revPerm_lt_revPerm.mp (by simpa [j, z] using hw_lt)
          have hjd : j < d := by simpa [j, x] using revPerm_lt_revPerm.mpr hxw
          have hj_at_z : mvpStreet α z.1 j = some w := by
            simpa [j] using hmid_at_z j (Finset.mem_Ioo.mpr ⟨huj, hjd⟩)
          exact absurd (mvpStreet_injective α z.1 hj_at_z hs) (ne_of_lt hjd)
    have hgt : firstEmptyGt (mvpStreet α z.1) u = some d :=
      firstEmptyGt_eq_some_iff.mpr ⟨hud, hd_at_z, fun k huk hkd ↦ by
        rw [hmid_at_z k (Finset.mem_Ioo.mpr ⟨huk, hkd⟩)]; rfl⟩
    have hstep_z : mvpStreet α (z.1 + 1) =
        Function.update (Function.update (mvpStreet α z.1) u (some z)) d (some x) := by
      rw [mvpStreet_succ_of_lt α z.isLt]
      change mvpStep (mvpStreet α z.1) z (α z) = _
      rw [hz_pref, mvpStep_of_eq_some_of_eq_some hu_at_z hgt]
    intro j hj; obtain ⟨huj, hjd⟩ := mem_enclosure_iff.mp hj; rw [hstep_z]
    rcases eq_or_lt_of_le hjd with rfl | hjd'
    · exact Function.update_self _ _ _
    · rw [Function.update_of_ne (ne_of_lt hjd')]
      rcases eq_or_lt_of_le huj with rfl | huj'
      · exact Function.update_self _ _ _
      · rw [Function.update_of_ne (ne_of_gt huj')]
        exact hmid_at_z j (Finset.mem_Ioo.mpr ⟨huj', hjd'⟩)

/-- For every Motzkin path `P`, the inverse preference vector `motzkinToPref P` belongs to the
longest-word MVP outcome fiber `mvpFiber Fin.revPerm`. -/
theorem motzkinToPref_mem_mvpFiber_revPerm {n : ℕ} (P : MotzkinPath n) :
    motzkinToPref P ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n)) := by
  rw [mem_mvpFiber, isMVPOutcome_iff]
  obtain ⟨_, _, hunion⟩ := maximal_enclosure_partition P
  intro j
  have hj_mem : j ∈ ((maximalEnclosures P).biUnion fun p ↦ enclosure p.1 p.2) ∪
      Finset.univ.filter fun i : Fin n ↦
        P.1.steps i = 0 ∧ ∀ p ∈ maximalEnclosures P, i ∉ enclosure p.1 p.2 :=
    hunion.symm ▸ Finset.mem_univ j
  rcases Finset.mem_union.mp hj_mem with hj_enc | hj_hor
  · obtain ⟨p, hp, hjp⟩ := Finset.mem_biUnion.mp hj_enc
    have hp_pair := (isMaximalEnclosure_iff.mp (mem_maximalEnclosures_iff.mp hp)).1
    exact mvpStreet_motzkinToPref_persist P (mem_enclosure_iff.mp hjp).1
      (Nat.succ_le_of_lt (Fin.revPerm p.1).isLt) ((enclosure_cars_and_mvpStreet hp_pair).2 j hjp)
  · have hj0 : P.1.steps j = 0 := (Finset.mem_filter.mp hj_hor).2.1
    have h0 : 0 ≤ P.1.steps (Fin.revPerm (Fin.revPerm j)) := by simp [hj0]
    have hpref : motzkinToPref P (Fin.revPerm j) = j := by
      simpa using motzkinToPref_of_nonneg h0
    have hocc := mvpStreet_apply_pref_succ (motzkinToPref P) (Fin.revPerm j)
    rw [hpref] at hocc
    exact mvpStreet_motzkinToPref_persist P le_rfl (Nat.succ_le_of_lt (Fin.revPerm j).isLt) hocc

/-! ### Bijection between the longest-word MVP fiber and Motzkin paths -/

/-- Right-inverse identity $\Phi(\Phi^{-1}(P)) = P$ for every Motzkin path `P`. -/
theorem prefMotzkinPath_motzkinToPref {n : ℕ} (P : MotzkinPath n) :
    prefMotzkinPath ⟨motzkinToPref P, motzkinToPref_mem_mvpFiber_revPerm P⟩ = P := by
  apply MotzkinPath.ext; apply LukasiewiczPath.ext; funext j
  rw [prefMotzkinPath_steps_eq_prefCount_sub_one]; exact prefCount_motzkinToPref_cast_sub_one P j

private theorem fin_card_Ico {n : ℕ} (a b : Fin n) : (Finset.Ico a b).card = b.1 - a.1 := by
  rcases le_or_gt a b with hab | hba
  · have hu : Finset.Iio a ∪ Finset.Ico a b = Finset.Iio b := by
      ext x; simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ico, Fin.lt_def, Fin.le_def]
      have := Fin.le_def.mp hab; omega
    have hd : Disjoint (Finset.Iio a) (Finset.Ico a b) := Finset.disjoint_left.mpr fun x h1 h2 ↦
      not_lt_of_ge (Finset.mem_Ico.mp h2).1 (Finset.mem_Iio.mp h1)
    have hc := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hd, Fin.card_Iio, Fin.card_Iio] at hc
    have := Fin.le_def.mp hab; omega
  · have hemp : Finset.Ico a b = ∅ := by
      ext x; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false, Fin.lt_def, Fin.le_def]
      have := Fin.lt_def.mp hba; omega
    rw [hemp, Finset.card_empty]; have := Fin.lt_def.mp hba; omega

private theorem fin_card_Ioo {n : ℕ} {a b : Fin n} (hab : a < b) :
    (Finset.Ioo a b).card = b.1 - 1 - a.1 := by
  have hins : insert a (Finset.Ioo a b) = Finset.Ico a b := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Ioo, Finset.mem_Ico, Fin.lt_def, Fin.le_def,
      Fin.ext_iff]; have := Fin.lt_def.mp hab; omega
  have hc := congrArg Finset.card hins
  rw [Finset.card_insert_of_notMem (by simp), fin_card_Ico] at hc; have := Fin.lt_def.mp hab; omega

private theorem fin_card_Icc {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    (Finset.Icc a b).card = b.1 + 1 - a.1 := by
  have hins : insert b (Finset.Ico a b) = Finset.Icc a b := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Icc, Fin.lt_def, Fin.le_def,
      Fin.ext_iff]; have := Fin.le_def.mp hab; omega
  have hc := congrArg Finset.card hins
  rw [Finset.card_insert_of_notMem (by simp), fin_card_Ico] at hc; have := Fin.le_def.mp hab; omega

private theorem card_lt_revPerm_of_mem_mvpFiber_revPerm {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))) {u j : Fin n} (hju : j < u) :
    (Finset.univ.filter fun c : Fin n ↦ c < Fin.revPerm u ∧ α c = j).card ≤ 1 := by
  let F := Finset.univ.filter fun c : Fin n ↦ α c = j
  have hle2 : F.card ≤ 2 := by
    rw [← Combinatorics.prefCount_def]; exact prefCount_le_two_of_mem_mvpFiber_revPerm hα j
  by_cases hne : F.Nonempty
  · have hmax : F.max' hne = Fin.revPerm j := by
      have h1 := mvpStreet_final_eq_max_pref α j hne
      rw [(isMVPOutcome_iff.mp (mem_mvpFiber.mp hα)) j, Option.some.injEq] at h1; exact h1.symm
    have hmem : Fin.revPerm j ∈ F := by rw [← hmax]; exact Finset.max'_mem F hne
    have hsub : (Finset.univ.filter fun c : Fin n ↦ c < Fin.revPerm u ∧ α c = j) ⊆
        F.erase (Fin.revPerm j) := fun c hc ↦ by
      obtain ⟨hclt, hcj⟩ := (Finset.mem_filter.mp hc).2
      refine Finset.mem_erase.mpr ⟨fun e ↦ ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcj⟩⟩
      exact not_lt_of_ge (revPerm_lt_revPerm.mpr hju).le (e ▸ hclt)
    have her := Finset.card_erase_of_mem hmem
    have hle := Finset.card_le_card hsub; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hemp : (Finset.univ.filter fun c : Fin n ↦ c < Fin.revPerm u ∧ α c = j) = ∅ := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      exact fun _ hcj ↦ Finset.notMem_empty c (hne ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcj⟩)
    rw [hemp, Finset.card_empty]; omega

/-- Left-inverse identity $\Phi^{-1}(\Phi(\alpha)) = \alpha$ for every preference vector `α` in
`mvpFiber Fin.revPerm`. -/
theorem motzkinToPref_prefMotzkinPath {n : ℕ}
    (α : {α : Fin n → Fin n // α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))}) :
    motzkinToPref (prefMotzkinPath α) = α.1 := by
  let P := prefMotzkinPath α
  have hfinal : ∀ j : Fin n, mvpStreet α.1 n j = some (Fin.revPerm j) :=
    isMVPOutcome_iff.mp (mem_mvpFiber.mp α.2)
  have hcast : ∀ s : Fin n, (Combinatorics.prefCount α.1 s : ℤ) = P.1.steps s + 1 := fun s ↦ by
    have := prefMotzkinPath_steps_eq_prefCount_sub_one α s; change P.1.steps s = _ at this; omega
  have hmax_car : ∀ j : Fin n, 0 < Combinatorics.prefCount α.1 j → α.1 (Fin.revPerm j) = j := by
    intro j hpos
    let F := Finset.univ.filter fun c : Fin n ↦ α.1 c = j
    have hne : F.Nonempty := Finset.card_pos.mp (by rw [← Combinatorics.prefCount_def]; exact hpos)
    have hm := mvpStreet_final_eq_max_pref α.1 j hne
    rw [hfinal j, Option.some.injEq] at hm
    have hmem : Fin.revPerm j ∈ F := by rw [hm]; exact Finset.max'_mem F hne
    exact (Finset.mem_filter.mp hmem).2
  funext c
  let j := Fin.revPerm c
  have hcj : c = Fin.revPerm j := by simp [j]
  have hge := P.1.step_ge j
  rcases eq_or_lt_of_le hge with hneg | hgt
  · obtain ⟨u, hpair, _⟩ := existsUnique_up_of_steps_eq_neg_one P hneg.symm
    rw [motzkinToPref_of_isBracketPair (by simpa [j] using hpair)]
    obtain ⟨hud, hu1, hd1, _⟩ := isBracketPair_props hpair
    have hcnt_u : Combinatorics.prefCount α.1 u = 2 :=
      (prefMotzkinPath_steps_eq_one_iff α u).mp hu1
    have hcnt_d : Combinatorics.prefCount α.1 j = 0 :=
      (prefMotzkinPath_steps_eq_neg_one_iff α j).mp hd1
    let z := Fin.revPerm u
    let F := Finset.univ.filter fun w : Fin n ↦ α.1 w = u
    have hF_card : F.card = 2 := by rw [← Combinatorics.prefCount_def]; exact hcnt_u
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
    have hz_max : F.max' hF_ne = z := by
      have hm := mvpStreet_final_eq_max_pref α.1 u hF_ne
      rw [hfinal u, Option.some.injEq] at hm; exact hm.symm
    have hz_mem : z ∈ F := by rw [← hz_max]; exact Finset.max'_mem F hF_ne
    have hz_pref : α.1 z = u := (Finset.mem_filter.mp hz_mem).2
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_erase_of_mem hz_mem, hF_card] : (F.erase z).card = 1)
    have hx_er : x ∈ F.erase z := hx_eq ▸ Finset.mem_singleton_self x
    have hx_ne_z : x ≠ z := (Finset.mem_erase.mp hx_er).1
    have hx_F : x ∈ F := (Finset.mem_erase.mp hx_er).2
    have hx_pref : α.1 x = u := (Finset.mem_filter.mp hx_F).2
    have hxz : x < z := lt_of_le_of_ne (hz_max ▸ Finset.le_max' F x hx_F) hx_ne_z
    have hF_pair : ∀ w : Fin n, α.1 w = u ↔ w = x ∨ w = z := fun w ↦
      ⟨fun hwu ↦ if hwz : w = z then Or.inr hwz else Or.inl (Finset.mem_singleton.mp
        (hx_eq ▸ Finset.mem_erase.mpr ⟨hwz, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu⟩⟩)),
       by rintro (rfl | rfl) <;> assumption⟩
    have hu_at_z : mvpStreet α.1 z.1 u = some x :=
      mvpStreet_eq_of_no_pref α.1 (Nat.succ_le_of_lt (Fin.lt_def.mp hxz))
        (hx_pref ▸ mvpStreet_apply_pref_succ α.1 x) fun w hwx hwz hwu ↦ by
        rcases (hF_pair w).mp hwu with rfl | rfl <;> omega
    have hgt_z_pref : ∀ w : Fin n, z < w → α.1 w < u := fun w hw ↦
      (mvpStreet_pref_le α.1 (by simpa using hfinal (Fin.revPerm w))).trans_lt
        (revPerm_lt_iff.mp hw)
    let k₁ : Fin n := ⟨j.1 - 1, by have := j.isLt; have := Fin.lt_def.mp hud; omega⟩
    have hk₁_val : k₁.1 = j.1 - 1 := rfl
    have huk₁ : u ≤ k₁ := Fin.le_def.mpr (by have := Fin.lt_def.mp hud; omega)
    have hle_k₁_iff : ∀ s : Fin n, s ≤ k₁ ↔ s < j := fun s ↦ by
      rw [Fin.le_def, Fin.lt_def]; have := Fin.lt_def.mp hud; omega
    have hsum_ico : ∀ j₀ : Fin n, u < j₀ →
        (Finset.univ.filter fun w : Fin n ↦ α.1 w ∈ Finset.Ico j₀ j).card ≤ j.1 - j₀.1 := by
      intro j₀ hj₀
      rw [← Combinatorics.sum_prefCount_eq_card_filter]
      have hsum_z : ((∑ s ∈ Finset.Ico j₀ j, Combinatorics.prefCount α.1 s : ℕ) : ℤ) =
          (∑ s ∈ Finset.Ico j₀ j, P.1.steps s) + (Finset.Ico j₀ j).card := by
        rw [Nat.cast_sum]
        simp only [hcast, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hle0 := sum_Ico_steps_le_zero_of_isBracketPair hpair hj₀
      rw [fin_card_Ico] at hsum_z; omega
    let C := Finset.univ.filter fun w : Fin n ↦ w.1 < z.1 ∧ u ≤ α.1 w ∧ α.1 w ≤ k₁
    have hC_eq : C = insert x (Finset.univ.filter fun w : Fin n ↦ α.1 w ∈ Finset.Ioo u j) := by
      ext w; simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_Ioo, hle_k₁_iff]
      refine ⟨fun ⟨hwz, hwu, hwj⟩ ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le hwu with hwu_eq | hwu_lt
        · rcases (hF_pair w).mp hwu_eq.symm with rfl | rfl <;> [exact Or.inl rfl; omega]
        · exact Or.inr ⟨hwu_lt, hwj⟩
      · rintro (rfl | ⟨hwu_lt, hwj⟩)
        · exact ⟨Fin.lt_def.mp hxz, hx_pref.ge, hx_pref ▸ hud⟩
        · refine ⟨?_, hwu_lt.le, hwj⟩
          rcases lt_trichotomy w z with hwlt | rfl | hwgt
          · exact Fin.lt_def.mp hwlt
          · exact absurd hz_pref (ne_of_gt hwu_lt)
          · exact absurd (hgt_z_pref w hwgt) (not_lt_of_ge hwu_lt.le)
    have hIoo_card : (Finset.univ.filter fun w : Fin n ↦ α.1 w ∈ Finset.Ioo u j).card =
        j.1 - 1 - u.1 := by
      rw [← Combinatorics.sum_prefCount_eq_card_filter]
      have hsum_z : ((∑ s ∈ Finset.Ioo u j, Combinatorics.prefCount α.1 s : ℕ) : ℤ) =
          (∑ s ∈ Finset.Ioo u j, P.1.steps s) + (Finset.Ioo u j).card := by
        rw [Nat.cast_sum]
        simp only [hcast, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [sum_Ioo_steps_eq_zero_of_isBracketPair hpair, fin_card_Ioo hud] at hsum_z; omega
    have hC_card : C.card = k₁.1 + 1 - u.1 := by
      rw [hC_eq, Finset.card_insert_of_notMem (by simp [hx_pref]), hIoo_card]
      have := Fin.lt_def.mp hud; omega
    have hcap : ∀ j₀ : Fin n, j₀ ≤ k₁ →
        (Finset.univ.filter fun w : Fin n ↦ w.1 < z.1 ∧ j₀ ≤ α.1 w ∧ α.1 w ≤ k₁).card ≤
          k₁.1 + 1 - j₀.1 := by
      intro j₀ hj₀
      rcases lt_or_ge u j₀ with huj₀ | hj₀u
      · have hsub : (Finset.univ.filter fun w : Fin n ↦ w.1 < z.1 ∧ j₀ ≤ α.1 w ∧ α.1 w ≤ k₁) ⊆
            Finset.univ.filter fun w : Fin n ↦ α.1 w ∈ Finset.Ico j₀ j := fun w hw ↦ by
          obtain ⟨_, h1, h2⟩ := (Finset.mem_filter.mp hw).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ w, Finset.mem_Ico.mpr ⟨h1, (hle_k₁_iff _).mp h2⟩⟩
        have h1 := (Finset.card_le_card hsub).trans (hsum_ico j₀ huj₀)
        have := Fin.lt_def.mp hud; omega
      · let A := Finset.univ.filter fun w : Fin n ↦ w < z ∧ α.1 w ∈ Finset.Ico j₀ u
        have hsub : (Finset.univ.filter fun w : Fin n ↦ w.1 < z.1 ∧ j₀ ≤ α.1 w ∧ α.1 w ≤ k₁) ⊆
            A ∪ C := fun w hw ↦ by
          obtain ⟨hwz, h1, h2⟩ := (Finset.mem_filter.mp hw).2
          rcases lt_or_ge (α.1 w) u with hltu | hgeu
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ w, Fin.lt_def.mpr hwz, Finset.mem_Ico.mpr ⟨h1, hltu⟩⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwz, hgeu, h2⟩)
        have hA_eq : A = (Finset.Ico j₀ u).biUnion fun s ↦
            Finset.univ.filter fun w : Fin n ↦ w < z ∧ α.1 w = s := by
          ext w; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨α.1 w, h2, h1, rfl⟩, fun ⟨_, hs, h1, h2⟩ ↦ ⟨h1, h2 ▸ hs⟩⟩
        have hA_card : A.card ≤ u.1 - j₀.1 := by
          rw [hA_eq]
          refine Finset.card_biUnion_le.trans ?_
          have hle1 : ∑ s ∈ Finset.Ico j₀ u,
              (Finset.univ.filter fun w : Fin n ↦ w < z ∧ α.1 w = s).card ≤
              ∑ _s ∈ Finset.Ico j₀ u, 1 := Finset.sum_le_sum fun s hs ↦
            card_lt_revPerm_of_mem_mvpFiber_revPerm α.2 (Finset.mem_Ico.mp hs).2
          simpa [fin_card_Ico] using hle1
        have hle_tot := (Finset.card_le_card hsub).trans (Finset.card_union_le A C)
        have := Fin.le_def.mp hj₀u; have := Fin.lt_def.mp hud; omega
    obtain ⟨_, hex_spot, _⟩ := mvpStreet_prefix_closure α.1 z.isLt.le k₁ hcap
    have hd_at_z : mvpStreet α.1 z.1 j = none := by
      rcases hs : mvpStreet α.1 z.1 j with _ | w
      · rfl
      · have hw_ne : α.1 w ≠ j := fun e ↦ by
          have : 0 < Combinatorics.prefCount α.1 j := by
            rw [Combinatorics.prefCount_def]
            exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, e⟩⟩
          omega
        obtain ⟨s, hs_le, hs_eq⟩ := hex_spot w (mvpStreet_lt_step α.1 z.1 hs)
          ((hle_k₁_iff _).mpr (lt_of_le_of_ne (mvpStreet_pref_le α.1 hs) hw_ne))
        exact absurd (mvpStreet_injective α.1 z.1 hs_eq hs) (ne_of_lt ((hle_k₁_iff s).mp hs_le))
    let Occ := (Finset.Icc u k₁).filter fun s ↦ (mvpStreet α.1 z.1 s).isSome = true
    have hC_sub_img : C ⊆ Occ.image fun s ↦ (mvpStreet α.1 z.1 s).getD z := fun w hw ↦ by
      obtain ⟨hwz, hwu, hwk₁⟩ := (Finset.mem_filter.mp hw).2
      obtain ⟨s, hs_le, hs_eq⟩ := hex_spot w hwz hwk₁
      exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hwu.trans (mvpStreet_pref_le α.1 hs_eq), hs_le⟩, by simp [hs_eq]⟩, by simp [hs_eq]⟩
    have hOcc_eq : Occ = Finset.Icc u k₁ := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset _ _) <| by
      rw [fin_card_Icc huk₁, ← hC_card]
      exact (Finset.card_le_card hC_sub_img).trans Finset.card_image_le
    have hgt : firstEmptyGt (mvpStreet α.1 z.1) u = some j :=
      firstEmptyGt_eq_some_iff.mpr ⟨hud, hd_at_z, fun s hus hsj ↦ by
        have hs_occ : s ∈ (Finset.Icc u k₁).filter fun s ↦ (mvpStreet α.1 z.1 s).isSome = true := by
          change s ∈ Occ; rw [hOcc_eq]
          exact Finset.mem_Icc.mpr ⟨hus.le, (hle_k₁_iff s).mpr hsj⟩
        exact (Finset.mem_filter.mp hs_occ).2⟩
    have hstep_z : mvpStreet α.1 (z.1 + 1) j = some x := by
      rw [mvpStreet_succ_of_lt α.1 z.isLt]
      change mvpStep (mvpStreet α.1 z.1) z (α.1 z) j = some x
      rw [hz_pref, mvpStep_of_eq_some_of_eq_some hu_at_z hgt, Function.update_self]
    have hfin_x : mvpStreet α.1 n j = some x :=
      mvpStreet_final_eq_of_no_later_pref α.1 hstep_z z.isLt fun w _ hwj ↦ by
        have : 0 < Combinatorics.prefCount α.1 j := by
          rw [Combinatorics.prefCount_def]
          exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwj⟩⟩
        omega
    rw [hfinal j, Option.some.injEq] at hfin_x
    rw [hcj, hfin_x, hx_pref]
  · have h0_le : 0 ≤ P.1.steps (Fin.revPerm c) := by change 0 ≤ P.1.steps j; omega
    have hpos : 0 < Combinatorics.prefCount α.1 j := by have := hcast j; omega
    rw [motzkinToPref_of_nonneg (P := P) h0_le, hcj, hmax_car j hpos]
    simp

/-- Bijection $\Phi : \mathcal{O}_{\mathrm{MVP}_n}^{-1}(w_0) \xrightarrow{\sim} \mathcal{M}_n$
between the longest-word MVP outcome fiber and Motzkin paths of length `n`. -/
def mvpFiberRevPermEquivMotzkinPath (n : ℕ) :
    {α : Fin n → Fin n // α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))} ≃ MotzkinPath n where
  toFun := prefMotzkinPath
  invFun P := ⟨motzkinToPref P, motzkinToPref_mem_mvpFiber_revPerm P⟩
  left_inv α := Subtype.ext (motzkinToPref_prefMotzkinPath α)
  right_inv := prefMotzkinPath_motzkinToPref

@[simp] theorem mvpFiberRevPermEquivMotzkinPath_apply {n : ℕ}
    (α : {α : Fin n → Fin n // α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))}) :
    mvpFiberRevPermEquivMotzkinPath n α = prefMotzkinPath α := by rfl

@[simp] theorem mvpFiberRevPermEquivMotzkinPath_symm_apply {n : ℕ} (P : MotzkinPath n) :
    ((mvpFiberRevPermEquivMotzkinPath n).symm P).1 = motzkinToPref P := by rfl

/-- The size of the MVP outcome fiber over the longest permutation `Fin.revPerm` equals the number
of Motzkin paths of length `n`. -/
theorem card_mvpFiber_revPerm_eq_card_motzkinPath (n : ℕ) :
    (mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))).card = Fintype.card (MotzkinPath n) := by
  rw [← Fintype.card_coe]; exact Fintype.card_congr (mvpFiberRevPermEquivMotzkinPath n)

/-- The size of the MVP outcome fiber over the longest permutation `Fin.revPerm` equals the `n`th
Motzkin number `Nat.motzkin n`. -/
theorem card_mvpFiber_revPerm (n : ℕ) :
    (mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))).card = Nat.motzkin n := by
  rw [card_mvpFiber_revPerm_eq_card_motzkinPath, card_motzkinPath]

/-! ### Worked length-`9` examples of the inverse construction and laminar level -/

private theorem isBracketPair_imp_cond {n : ℕ} {P : MotzkinPath n} {u d : Fin n}
    (h : IsBracketPair P u d) :
    u < d ∧ P.1.steps u = 1 ∧ P.1.steps d = -1 ∧
      ∑ j ∈ Finset.Icc u d, P.1.steps j = 0 ∧
      ∀ j₀ : Fin n, u < j₀ → ∑ j ∈ Finset.Ico j₀ d, P.1.steps j ≤ 0 :=
  ⟨(isBracketPair_props h).1, (isBracketPair_props h).2.1, (isBracketPair_props h).2.2.1,
    (isBracketPair_props h).2.2.2, fun _ hj₀ ↦ sum_Ico_steps_le_zero_of_isBracketPair h hj₀⟩

/-- First worked Motzkin path of length `9` ($U U H D D U U D D$, step vector
`![1, 1, 0, -1, -1, 1, 1, -1, -1]`). -/
def examMotzkinPath1 : MotzkinPath 9 :=
  ⟨{ steps := ![1, 1, 0, -1, -1, 1, 1, -1, -1]
     step_ge := by decide
     prefix_nonneg := by decide
     final_zero := by decide }, by decide⟩

private theorem isBracketPair_exam1_iff {u d : Fin 9} :
    IsBracketPair examMotzkinPath1 u d ↔
      (u, d) = (6, 7) ∨ (u, d) = (5, 8) ∨ (u, d) = (1, 3) ∨ (u, d) = (0, 4) := by
  obtain ⟨d6, hd6, _⟩ := existsUnique_down_of_steps_eq_one examMotzkinPath1 (u := 6) (by decide)
  obtain ⟨d5, hd5, _⟩ := existsUnique_down_of_steps_eq_one examMotzkinPath1 (u := 5) (by decide)
  obtain ⟨d1, hd1, _⟩ := existsUnique_down_of_steps_eq_one examMotzkinPath1 (u := 1) (by decide)
  obtain ⟨d0, hd0, _⟩ := existsUnique_down_of_steps_eq_one examMotzkinPath1 (u := 0) (by decide)
  have hc6 := isBracketPair_imp_cond hd6; have hc5 := isBracketPair_imp_cond hd5
  have hc1 := isBracketPair_imp_cond hd1; have hc0 := isBracketPair_imp_cond hd0
  have h67 : IsBracketPair examMotzkinPath1 6 7 := by
    fin_cases d6 <;> [revert hc6; revert hc6; revert hc6; revert hc6; revert hc6; revert hc6;
      revert hc6; exact hd6; revert hc6] <;> decide
  have h58 : IsBracketPair examMotzkinPath1 5 8 := by
    fin_cases d5 <;> [revert hc5; revert hc5; revert hc5; revert hc5; revert hc5; revert hc5;
      revert hc5; revert hc5; exact hd5] <;> decide
  have h13 : IsBracketPair examMotzkinPath1 1 3 := by
    fin_cases d1 <;> [revert hc1; revert hc1; revert hc1; exact hd1; revert hc1; revert hc1;
      revert hc1; revert hc1; revert hc1] <;> decide
  have h04 : IsBracketPair examMotzkinPath1 0 4 := by
    fin_cases d0 <;> [revert hc0; revert hc0; revert hc0; revert hc0; exact hd0; revert hc0;
      revert hc0; revert hc0; revert hc0] <;> decide
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hc := isBracketPair_imp_cond h; fin_cases u <;> fin_cases d <;> revert hc <;> decide
  · rintro (h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> assumption

/-- Inverse construction on `examMotzkinPath1`, yielding `![5, 6, 6, 5, 0, 1, 2, 1, 0]`
(1-indexed `(6, 7, 7, 6, 1, 2, 3, 2, 1)`). -/
theorem motzkinToPref_examMotzkinPath1 :
    motzkinToPref examMotzkinPath1 = ![5, 6, 6, 5, 0, 1, 2, 1, 0] := by
  have h67 := isBracketPair_exam1_iff.mpr (Or.inl rfl)
  have h58 := isBracketPair_exam1_iff.mpr (Or.inr (Or.inl rfl))
  have h13 := isBracketPair_exam1_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have h04 := isBracketPair_exam1_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))
  funext c; fin_cases c <;>
    first
    | exact motzkinToPref_of_isBracketPair h58
    | exact motzkinToPref_of_isBracketPair h67
    | exact motzkinToPref_of_isBracketPair h04
    | exact motzkinToPref_of_isBracketPair h13
    | exact motzkinToPref_of_nonneg (by decide)

/-- The preference vector `![5, 6, 6, 5, 0, 1, 2, 1, 0]` belongs to `mvpFiber Fin.revPerm`. -/
theorem motzkinToPref_examMotzkinPath1_mem_mvpFiber :
    (![5, 6, 6, 5, 0, 1, 2, 1, 0] : Fin 9 → Fin 9) ∈
      mvpFiber (Fin.revPerm : Equiv.Perm (Fin 9)) := by
  rw [← motzkinToPref_examMotzkinPath1]; exact motzkinToPref_mem_mvpFiber_revPerm examMotzkinPath1

/-- The maximal enclosures of `examMotzkinPath1` are `(0, 4)` and `(5, 8)` (corresponding to output
pairs `(1, 5)` and `(6, 1)`). -/
theorem maximalEnclosures_examMotzkinPath1 :
    maximalEnclosures examMotzkinPath1 = {(0, 4), (5, 8)} := by
  ext ⟨u, d⟩
  simp only [mem_maximalEnclosures_iff, isMaximalEnclosure_iff, isBracketPair_exam1_iff]
  fin_cases u <;> fin_cases d <;> decide

/-- Second worked Motzkin path of length `9` ($U U H U D D U D D$, step vector
`![1, 1, 0, 1, -1, -1, 1, -1, -1]`). -/
def examMotzkinPath2 : MotzkinPath 9 :=
  ⟨{ steps := ![1, 1, 0, 1, -1, -1, 1, -1, -1]
     step_ge := by decide
     prefix_nonneg := by decide
     final_zero := by decide }, by decide⟩

private theorem isBracketPair_exam2_iff {u d : Fin 9} :
    IsBracketPair examMotzkinPath2 u d ↔
      (u, d) = (6, 7) ∨ (u, d) = (3, 4) ∨ (u, d) = (1, 5) ∨ (u, d) = (0, 8) := by
  obtain ⟨d6, hd6, _⟩ := existsUnique_down_of_steps_eq_one examMotzkinPath2 (u := 6) (by decide)
  obtain ⟨d3, hd3, _⟩ := existsUnique_down_of_steps_eq_one examMotzkinPath2 (u := 3) (by decide)
  obtain ⟨d1, hd1, _⟩ := existsUnique_down_of_steps_eq_one examMotzkinPath2 (u := 1) (by decide)
  obtain ⟨d0, hd0, _⟩ := existsUnique_down_of_steps_eq_one examMotzkinPath2 (u := 0) (by decide)
  have hc6 := isBracketPair_imp_cond hd6; have hc3 := isBracketPair_imp_cond hd3
  have hc1 := isBracketPair_imp_cond hd1; have hc0 := isBracketPair_imp_cond hd0
  have h67 : IsBracketPair examMotzkinPath2 6 7 := by
    fin_cases d6 <;> [revert hc6; revert hc6; revert hc6; revert hc6; revert hc6; revert hc6;
      revert hc6; exact hd6; revert hc6] <;> decide
  have h34 : IsBracketPair examMotzkinPath2 3 4 := by
    fin_cases d3 <;> [revert hc3; revert hc3; revert hc3; revert hc3; exact hd3; revert hc3;
      revert hc3; revert hc3; revert hc3] <;> decide
  have h15 : IsBracketPair examMotzkinPath2 1 5 := by
    fin_cases d1 <;> [revert hc1; revert hc1; revert hc1; revert hc1; revert hc1; exact hd1;
      revert hc1; revert hc1; revert hc1] <;> decide
  have h08 : IsBracketPair examMotzkinPath2 0 8 := by
    fin_cases d0 <;> [revert hc0; revert hc0; revert hc0; revert hc0; revert hc0; revert hc0;
      revert hc0; revert hc0; exact hd0] <;> decide
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hc := isBracketPair_imp_cond h; fin_cases u <;> fin_cases d <;> revert hc <;> decide
  · rintro (h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> assumption

/-- Inverse construction on `examMotzkinPath2`, yielding `![0, 6, 6, 1, 3, 3, 2, 1, 0]`
(1-indexed `(1, 7, 7, 2, 4, 4, 3, 2, 1)`). -/
theorem motzkinToPref_examMotzkinPath2 :
    motzkinToPref examMotzkinPath2 = ![0, 6, 6, 1, 3, 3, 2, 1, 0] := by
  have h67 := isBracketPair_exam2_iff.mpr (Or.inl rfl)
  have h34 := isBracketPair_exam2_iff.mpr (Or.inr (Or.inl rfl))
  have h15 := isBracketPair_exam2_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have h08 := isBracketPair_exam2_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))
  funext c; fin_cases c <;>
    first
    | exact motzkinToPref_of_isBracketPair h08
    | exact motzkinToPref_of_isBracketPair h67
    | exact motzkinToPref_of_isBracketPair h15
    | exact motzkinToPref_of_isBracketPair h34
    | exact motzkinToPref_of_nonneg (by decide)

/-- The preference vector `![0, 6, 6, 1, 3, 3, 2, 1, 0]` belongs to `mvpFiber Fin.revPerm`. -/
theorem motzkinToPref_examMotzkinPath2_mem_mvpFiber :
    (![0, 6, 6, 1, 3, 3, 2, 1, 0] : Fin 9 → Fin 9) ∈
      mvpFiber (Fin.revPerm : Equiv.Perm (Fin 9)) := by
  rw [← motzkinToPref_examMotzkinPath2]; exact motzkinToPref_mem_mvpFiber_revPerm examMotzkinPath2

/-- `examMotzkinPath2` has a unique maximal enclosure `(0, 8)` (corresponding to output pair
`(1, 1)`). -/
theorem maximalEnclosures_examMotzkinPath2 :
    maximalEnclosures examMotzkinPath2 = {(0, 8)} := by
  ext ⟨u, d⟩
  simp only [mem_maximalEnclosures_iff, isMaximalEnclosure_iff, isBracketPair_exam2_iff]
  fin_cases u <;> fin_cases d <;> decide

/-- The outer maximal enclosure `(0, 8)` of `examMotzkinPath2` has laminar level `3`. -/
theorem laminarLevel_examMotzkinPath2 :
    laminarLevel examMotzkinPath2 0 8 = 3 := by
  have h08 := isBracketPair_exam2_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have h15 := isBracketPair_exam2_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have h34 := isBracketPair_exam2_iff.mpr (Or.inr (Or.inl rfl))
  have hge : 3 ≤ laminarLevel examMotzkinPath2 0 8 := by
    refine length_le_laminarLevel_of_isNestedEnclosureChain
      (c := [(0, 8), (1, 5), (3, 4)]) (isNestedEnclosureChain_iff.mpr
      ⟨rfl, fun p hp ↦ ?_, by decide⟩)
    rcases List.mem_cons.mp hp with rfl | hp1
    · exact h08
    · rcases List.mem_cons.mp hp1 with rfl | hp2
      · exact h15
      · exact (List.mem_singleton.mp hp2) ▸ h34
  obtain ⟨c, hc_chain, hlen⟩ := exists_isNestedEnclosureChain_length_eq_laminarLevel h08
  obtain ⟨hhead, hall, hch⟩ := isNestedEnclosureChain_iff.mp hc_chain
  have hle : c.length ≤ 3 := by
    rcases c with _ | ⟨p0, _ | ⟨⟨u1, d1⟩, _ | ⟨⟨u2, d2⟩, _ | ⟨⟨u3, d3⟩, rest⟩⟩⟩⟩ <;>
      [simp; simp; simp; simp; skip]
    exfalso
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    rw [List.isChain_cons_cons, List.isChain_cons_cons, List.isChain_cons_cons] at hch
    have hbounds :
        ((0 : Fin 9) < u1 ∧ d1 < 8) ∧ (u1 < u2 ∧ d2 < d1) ∧ (u2 < u3 ∧ d3 < d2) :=
      ⟨hch.1, hch.2.1, hch.2.2.1⟩
    rcases isBracketPair_exam2_iff.mp (hall (u1, d1) (by simp)) with h1 | h1 | h1 | h1 <;>
      rcases isBracketPair_exam2_iff.mp (hall (u2, d2) (by simp)) with h2 | h2 | h2 | h2 <;>
      rcases isBracketPair_exam2_iff.mp (hall (u3, d3) (by simp)) with h3 | h3 | h3 | h3 <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1 <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2 <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3 <;>
      revert hbounds <;> decide
  omega

end Papers.arxiv_2207_13041
