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

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2207_13041.Defs

/-!
# MVP Parking Invariants, the Outcome Map, and Basic Fibers

This module establishes the structural monotonicity, displacement-interval, and prefix-closure
invariants of `mvpStreet` and formalizes Section 2.2 of `arXiv:2207.13041`: well-definedness of
the MVP outcome map $\mathcal{O}_{\mathrm{MVP}_n} : \mathrm{MVP}_n \to \mathfrak{S}_n$, its fibers
$\mathcal{O}_{\mathrm{MVP}_n}^{-1}(\pi)$, the singleton fiber of the identity permutation, the
inversion identity $\mathcal{O}_{\mathrm{MVP}_n}(\pi) = \pi^{-1}$ for permutations, nonemptiness of
all fibers, and the fixed-point property on involutions.

## Main declarations

- `Papers.arxiv_2207_13041.mvpStreet_mono_step`,
  `Papers.arxiv_2207_13041.mvpStreet_eq_of_no_pref`,
  `Papers.arxiv_2207_13041.mvpStreet_final_eq_max_pref`:
  spot-occupant monotonicity and persistence when no subsequent car prefers a spot.
- `Papers.arxiv_2207_13041.mvpStreet_pref_le_and_Icc_isSome`,
  `Papers.arxiv_2207_13041.mvpStreet_prefix_closure`:
  displacement-interval occupancy and prefix-closure invariants of `mvpStreet`.
- `Papers.arxiv_2207_13041.IsMVPOutcome`, `Papers.arxiv_2207_13041.existsUnique_isMVPOutcome`,
  `Papers.arxiv_2207_13041.mvpOutcome`, `Papers.arxiv_2207_13041.mvpFiber`:
  MVP outcome relation, functional well-definedness, outcome map, and fibers.
- `Papers.arxiv_2207_13041.mvpFiber_one`, `Papers.arxiv_2207_13041.card_mvpFiber_one`:
  singleton fiber of the identity permutation.
- `Papers.arxiv_2207_13041.isMVPParkingFunction_perm`,
  `Papers.arxiv_2207_13041.mvpOutcome_perm`, `Papers.arxiv_2207_13041.one_le_card_mvpFiber`,
  `Papers.arxiv_2207_13041.mvpOutcome_perm_of_involutive`:
  permutation inversion under $\mathcal{O}_{\mathrm{MVP}_n}$, fiber nonemptiness, and involutions.

## Source correspondence

- `main.tex` (`arXiv:2207.13041`):
  - Unlabelled proposition in `\label{sec:fibers}` (lines 232–249):
    `existsUnique_isMVPOutcome`, `mvpOutcome`.
  - `\label{prop: fiber of identity}` (lines 256–266): `mvpFiber_one`, `card_mvpFiber_one`.
  - `\label{thm:size>=1}` (lines 269–287): `isMVPParkingFunction_perm`, `mvpOutcome_perm`.
  - Unlabelled corollaries after `\label{thm:size>=1}` (lines 288–300):
    `one_le_card_mvpFiber`, `mvpOutcome_perm_of_involutive`, `mvpOutcome_perm_of_inv_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_13041

open Combinatorics Equiv Finset

/-! ### Structural invariants of the MVP parking process -/

/-- Every car parked in `mvpStreet α t` arrived at a step strictly less than `t`. -/
theorem mvpStreet_lt_step {n : ℕ} (α : Fin n → Fin n) :
    ∀ t {j c : Fin n}, mvpStreet α t j = some c → c.1 < t
  | 0, _, _, h => by simp at h
  | t + 1, j, c, h => by
    by_cases ht : t < n
    · rw [mvpStreet_succ_of_lt α ht] at h
      let p := α ⟨t, ht⟩
      cases hs : mvpStreet α t p with
      | none =>
        rw [mvpStep_of_eq_none hs] at h
        by_cases hjp : j = p
        · subst hjp
          rw [Function.update_self, Option.some.injEq] at h
          subst h
          exact Nat.lt_succ_self t
        · rw [Function.update_of_ne hjp] at h
          exact Nat.lt_succ_of_lt (mvpStreet_lt_step α t h)
      | some old =>
        have hold_lt : old.1 < t := mvpStreet_lt_step α t hs
        cases hgt : firstEmptyGt (mvpStreet α t) p with
        | none =>
          rw [mvpStep_of_eq_some_of_eq_none hs hgt] at h
          by_cases hjp : j = p
          · subst hjp
            rw [Function.update_self, Option.some.injEq] at h
            subst h
            exact Nat.lt_succ_self t
          · rw [Function.update_of_ne hjp] at h
            exact Nat.lt_succ_of_lt (mvpStreet_lt_step α t h)
        | some k =>
          rw [mvpStep_of_eq_some_of_eq_some hs hgt] at h
          by_cases hjk : j = k
          · subst hjk
            rw [Function.update_self, Option.some.injEq] at h
            subst h
            exact Nat.lt_succ_of_lt hold_lt
          · rw [Function.update_of_ne hjk] at h
            by_cases hjp : j = p
            · subst hjp
              rw [Function.update_self, Option.some.injEq] at h
              subst h
              exact Nat.lt_succ_self t
            · rw [Function.update_of_ne hjp] at h
              exact Nat.lt_succ_of_lt (mvpStreet_lt_step α t h)
    · rw [mvpStreet_succ_of_ge α (Nat.not_lt.mp ht)] at h
      exact Nat.lt_succ_of_lt (mvpStreet_lt_step α t h)

/-- At any step `t`, no car occupies two distinct spots in `mvpStreet α t`. -/
theorem mvpStreet_injective {n : ℕ} (α : Fin n → Fin n) :
    ∀ t {j₁ j₂ c : Fin n},
      mvpStreet α t j₁ = some c → mvpStreet α t j₂ = some c → j₁ = j₂
  | 0, _, _, _, h₁, _ => by simp at h₁
  | t + 1, j₁, j₂, c, h₁, h₂ => by
    by_cases ht : t < n
    · rw [mvpStreet_succ_of_lt α ht] at h₁ h₂
      let p := α ⟨t, ht⟩
      cases hs : mvpStreet α t p with
      | none =>
        rw [mvpStep_of_eq_none hs] at h₁ h₂
        by_cases hp1 : j₁ = p <;> by_cases hp2 : j₂ = p
        · exact hp1.trans hp2.symm
        · subst hp1
          rw [Function.update_self, Option.some.injEq] at h₁
          rw [Function.update_of_ne hp2] at h₂
          subst h₁
          exact absurd (mvpStreet_lt_step α t h₂) (lt_irrefl t)
        · subst hp2
          rw [Function.update_self, Option.some.injEq] at h₂
          rw [Function.update_of_ne hp1] at h₁
          subst h₂
          exact absurd (mvpStreet_lt_step α t h₁) (lt_irrefl t)
        · rw [Function.update_of_ne hp1] at h₁
          rw [Function.update_of_ne hp2] at h₂
          exact mvpStreet_injective α t h₁ h₂
      | some old =>
        have hold_lt : old.1 < t := mvpStreet_lt_step α t hs
        cases hgt : firstEmptyGt (mvpStreet α t) p with
        | none =>
          rw [mvpStep_of_eq_some_of_eq_none hs hgt] at h₁ h₂
          by_cases hp1 : j₁ = p <;> by_cases hp2 : j₂ = p
          · exact hp1.trans hp2.symm
          · subst hp1
            rw [Function.update_self, Option.some.injEq] at h₁
            rw [Function.update_of_ne hp2] at h₂
            subst h₁
            exact absurd (mvpStreet_lt_step α t h₂) (lt_irrefl t)
          · subst hp2
            rw [Function.update_self, Option.some.injEq] at h₂
            rw [Function.update_of_ne hp1] at h₁
            subst h₂
            exact absurd (mvpStreet_lt_step α t h₁) (lt_irrefl t)
          · rw [Function.update_of_ne hp1] at h₁
            rw [Function.update_of_ne hp2] at h₂
            exact mvpStreet_injective α t h₁ h₂
        | some k =>
          rw [mvpStep_of_eq_some_of_eq_some hs hgt] at h₁ h₂
          by_cases hk1 : j₁ = k <;> by_cases hk2 : j₂ = k
          · exact hk1.trans hk2.symm
          · subst hk1
            rw [Function.update_self, Option.some.injEq] at h₁
            subst h₁
            rw [Function.update_of_ne hk2] at h₂
            by_cases hp2 : j₂ = p
            · subst hp2
              rw [Function.update_self, Option.some.injEq] at h₂
              subst h₂
              exact absurd hold_lt (lt_irrefl _)
            · rw [Function.update_of_ne hp2] at h₂
              exact absurd (mvpStreet_injective α t hs h₂) (Ne.symm hp2)
          · subst hk2
            rw [Function.update_self, Option.some.injEq] at h₂
            subst h₂
            rw [Function.update_of_ne hk1] at h₁
            by_cases hp1 : j₁ = p
            · subst hp1
              rw [Function.update_self, Option.some.injEq] at h₁
              subst h₁
              exact absurd hold_lt (lt_irrefl _)
            · rw [Function.update_of_ne hp1] at h₁
              exact absurd (mvpStreet_injective α t hs h₁) (Ne.symm hp1)
          · rw [Function.update_of_ne hk1] at h₁
            rw [Function.update_of_ne hk2] at h₂
            by_cases hp1 : j₁ = p <;> by_cases hp2 : j₂ = p
            · exact hp1.trans hp2.symm
            · subst hp1
              rw [Function.update_self, Option.some.injEq] at h₁
              rw [Function.update_of_ne hp2] at h₂
              subst h₁
              exact absurd (mvpStreet_lt_step α t h₂) (lt_irrefl t)
            · subst hp2
              rw [Function.update_self, Option.some.injEq] at h₂
              rw [Function.update_of_ne hp1] at h₁
              subst h₂
              exact absurd (mvpStreet_lt_step α t h₁) (lt_irrefl t)
            · rw [Function.update_of_ne hp1] at h₁
              rw [Function.update_of_ne hp2] at h₂
              exact mvpStreet_injective α t h₁ h₂
    · rw [mvpStreet_succ_of_ge α (Nat.not_lt.mp ht)] at h₁ h₂
      exact mvpStreet_injective α t h₁ h₂

/-- Immediately after car `c` arrives (at step `c.1 + 1`), car `c` occupies its preferred spot
`α c`. -/
@[simp] theorem mvpStreet_apply_pref_succ {n : ℕ} (α : Fin n → Fin n) (c : Fin n) :
    mvpStreet α (c.1 + 1) (α c) = some c := by
  rw [mvpStreet_succ_of_lt α c.isLt]
  cases hs : mvpStreet α c.1 (α c) with
  | none => rw [mvpStep_of_eq_none hs]; simp
  | some old =>
    cases hgt : firstEmptyGt (mvpStreet α c.1) (α c) with
    | none => rw [mvpStep_of_eq_some_of_eq_none hs hgt]; simp
    | some k =>
      rw [mvpStep_of_eq_some_of_eq_some hs hgt]
      have hne : α c ≠ k := ne_of_lt (firstEmptyGt_eq_some_iff.mp hgt).1
      simp [hne]

/-- **Spot-Monotonicity**: once spot `j` is occupied by car `c` at step `t₁`, at every later step
`t₂ ≥ t₁` spot `j` is occupied by some car `c' ≥ c`. -/
theorem mvpStreet_mono_step {n : ℕ} (α : Fin n → Fin n) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    {j c : Fin n} (hj : mvpStreet α t₁ j = some c) :
    ∃ c' : Fin n, c ≤ c' ∧ mvpStreet α t₂ j = some c' := by
  induction hle with
  | refl => exact ⟨c, le_rfl, hj⟩
  | @step m _ ih =>
    obtain ⟨c', hcc', hm_eq⟩ := ih
    by_cases hm : m < n
    · have hc'_lt : c'.1 < m := mvpStreet_lt_step α m hm_eq
      rw [mvpStreet_succ_of_lt α hm]
      let p := α ⟨m, hm⟩
      cases hs : mvpStreet α m p with
      | none =>
        rw [mvpStep_of_eq_none hs]
        have hjp : j ≠ p := by rintro rfl; simp [hs] at hm_eq
        exact ⟨c', hcc', by rw [Function.update_of_ne hjp, hm_eq]⟩
      | some old =>
        cases hgt : firstEmptyGt (mvpStreet α m) p with
        | none =>
          rw [mvpStep_of_eq_some_of_eq_none hs hgt]
          by_cases hjp : j = p
          · subst hjp
            exact ⟨⟨m, hm⟩, hcc'.trans (Fin.le_def.mpr hc'_lt.le), Function.update_self ..⟩
          · exact ⟨c', hcc', by rw [Function.update_of_ne hjp, hm_eq]⟩
        | some k =>
          rw [mvpStep_of_eq_some_of_eq_some hs hgt]
          have hk_none : mvpStreet α m k = none := (firstEmptyGt_eq_some_iff.mp hgt).2.1
          have hjk : j ≠ k := by rintro rfl; simp [hk_none] at hm_eq
          by_cases hjp : j = p
          · subst hjp
            exact ⟨⟨m, hm⟩, hcc'.trans (Fin.le_def.mpr hc'_lt.le),
              by rw [Function.update_of_ne hjk, Function.update_self]⟩
          · exact ⟨c', hcc',
              by rw [Function.update_of_ne hjk, Function.update_of_ne hjp, hm_eq]⟩
    · rw [mvpStreet_succ_of_ge α (Nat.not_lt.mp hm)]
      exact ⟨c', hcc', hm_eq⟩

/-- Once spot `j` is occupied by car `c` at step `t₁`, if no car arriving in `[t₁, t₂)` prefers
spot `j`, then spot `j` still holds `c` at step `t₂`. -/
theorem mvpStreet_eq_of_no_pref {n : ℕ} (α : Fin n → Fin n) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    {j c : Fin n} (hj : mvpStreet α t₁ j = some c)
    (hnopref : ∀ d : Fin n, t₁ ≤ d.1 → d.1 < t₂ → α d ≠ j) :
    mvpStreet α t₂ j = some c := by
  induction hle with
  | refl => exact hj
  | @step m htm ih =>
    have hm_eq := ih fun d h1 h2 ↦ hnopref d h1 (Nat.lt_succ_of_lt h2)
    by_cases hm : m < n
    · have hne : j ≠ α ⟨m, hm⟩ := (hnopref ⟨m, hm⟩ htm (Nat.lt_succ_self m)).symm
      rw [mvpStreet_succ_of_lt α hm]
      cases hs : mvpStreet α m (α ⟨m, hm⟩) with
      | none =>
        rw [mvpStep_of_eq_none hs, Function.update_of_ne hne, hm_eq]
      | some old =>
        cases hgt : firstEmptyGt (mvpStreet α m) (α ⟨m, hm⟩) with
        | none =>
          rw [mvpStep_of_eq_some_of_eq_none hs hgt, Function.update_of_ne hne, hm_eq]
        | some k =>
          have hk_none : mvpStreet α m k = none := (firstEmptyGt_eq_some_iff.mp hgt).2.1
          have hjk : j ≠ k := by rintro rfl; simp [hk_none] at hm_eq
          rw [mvpStep_of_eq_some_of_eq_some hs hgt, Function.update_of_ne hjk,
            Function.update_of_ne hne, hm_eq]
    · rwa [mvpStreet_succ_of_ge α (Nat.not_lt.mp hm)]

/-- If spot `j` holds car `c` at step `t ≤ n` and no car `d` with `t ≤ d.1` prefers `j`, then
spot `j` holds `c` at step `n`. -/
theorem mvpStreet_final_eq_of_no_later_pref {n : ℕ} (α : Fin n → Fin n) {t : ℕ}
    {j c : Fin n} (hj : mvpStreet α t j = some c) (ht : t ≤ n)
    (hnopref : ∀ d : Fin n, t ≤ d.1 → α d ≠ j) :
    mvpStreet α n j = some c :=
  mvpStreet_eq_of_no_pref α ht hj fun d h1 _ ↦ hnopref d h1

/-- If at least one car prefers spot `j`, then the largest car preferring spot `j` occupies spot
`j` at step `n`. -/
theorem mvpStreet_final_eq_max_pref {n : ℕ} (α : Fin n → Fin n) (j : Fin n)
    (hne : (Finset.univ.filter fun c : Fin n ↦ α c = j).Nonempty) :
    mvpStreet α n j = some ((Finset.univ.filter fun c : Fin n ↦ α c = j).max' hne) := by
  let z := (Finset.univ.filter fun c : Fin n ↦ α c = j).max' hne
  have hz_pref : α z = j := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  have hz_occ : mvpStreet α (z.1 + 1) j = some z := by
    simpa [hz_pref] using mvpStreet_apply_pref_succ α z
  refine mvpStreet_final_eq_of_no_later_pref α hz_occ z.isLt (fun d hd hdj ↦ ?_)
  have hd_le : d ≤ z :=
    Finset.le_max' _ d (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hdj⟩)
  exact not_lt_of_ge (Fin.le_def.mp hd_le) hd

/-- **Displacement-Interval Invariant**: if car `c` occupies spot `j` at step `t` under the MVP
parking rule, then `α c ≤ j` and every spot `u` in `[α c, j]` is occupied at step `t`. -/
theorem mvpStreet_pref_le_and_Icc_isSome {n : ℕ} (α : Fin n → Fin n) :
    ∀ t {j c : Fin n}, mvpStreet α t j = some c →
      α c ≤ j ∧ ∀ u : Fin n, α c ≤ u → u ≤ j → (mvpStreet α t u).isSome = true
  | 0, _, _, h => by simp at h
  | t + 1, j, c, h => by
    have hmono : ∀ u : Fin n, (mvpStreet α t u).isSome = true →
        (mvpStreet α (t + 1) u).isSome = true := by
      intro u hu
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hu
      obtain ⟨d', _, hd'⟩ := mvpStreet_mono_step α (Nat.le_succ t) hd
      simp [hd']
    by_cases ht : t < n
    · have hcur : (mvpStreet α (t + 1) (α ⟨t, ht⟩)).isSome = true := by
        have hstep := mvpStreet_apply_pref_succ α ⟨t, ht⟩
        simpa using congrArg Option.isSome hstep
      rw [mvpStreet_succ_of_lt α ht] at h
      let p := α ⟨t, ht⟩
      cases hs : mvpStreet α t p with
      | none =>
        rw [mvpStep_of_eq_none hs] at h
        by_cases hjp : j = p
        · subst hjp
          rw [Function.update_self, Option.some.injEq] at h
          subst h
          refine ⟨le_rfl, fun u h1 h2 ↦ ?_⟩
          obtain rfl : u = α ⟨t, ht⟩ := le_antisymm h2 h1
          exact hcur
        · rw [Function.update_of_ne hjp] at h
          obtain ⟨hle, hicc⟩ := mvpStreet_pref_le_and_Icc_isSome α t h
          exact ⟨hle, fun u h1 h2 ↦ hmono u (hicc u h1 h2)⟩
      | some old =>
        obtain ⟨hold_le, hold_icc⟩ := mvpStreet_pref_le_and_Icc_isSome α t hs
        cases hgt : firstEmptyGt (mvpStreet α t) p with
        | none =>
          rw [mvpStep_of_eq_some_of_eq_none hs hgt] at h
          by_cases hjp : j = p
          · subst hjp
            rw [Function.update_self, Option.some.injEq] at h
            subst h
            refine ⟨le_rfl, fun u h1 h2 ↦ ?_⟩
            obtain rfl : u = α ⟨t, ht⟩ := le_antisymm h2 h1
            exact hcur
          · rw [Function.update_of_ne hjp] at h
            obtain ⟨hle, hicc⟩ := mvpStreet_pref_le_and_Icc_isSome α t h
            exact ⟨hle, fun u h1 h2 ↦ hmono u (hicc u h1 h2)⟩
        | some k =>
          rw [mvpStep_of_eq_some_of_eq_some hs hgt] at h
          obtain ⟨hpk, _, hmin⟩ := firstEmptyGt_eq_some_iff.mp hgt
          by_cases hjk : j = k
          · subst hjk
            rw [Function.update_self, Option.some.injEq] at h
            subst h
            refine ⟨hold_le.trans hpk.le, fun u h1 h2 ↦ ?_⟩
            rcases eq_or_lt_of_le h2 with rfl | hlt_uj
            · rw [mvpStreet_succ_of_lt α ht, mvpStep_of_eq_some_of_eq_some hs hgt]
              simp
            · rcases le_or_gt u p with hup | hpu
              · exact hmono u (hold_icc u h1 hup)
              · exact hmono u (hmin u hpu hlt_uj)
          · rw [Function.update_of_ne hjk] at h
            by_cases hjp : j = p
            · subst hjp
              rw [Function.update_self, Option.some.injEq] at h
              subst h
              refine ⟨le_rfl, fun u h1 h2 ↦ ?_⟩
              obtain rfl : u = α ⟨t, ht⟩ := le_antisymm h2 h1
              exact hcur
            · rw [Function.update_of_ne hjp] at h
              obtain ⟨hle, hicc⟩ := mvpStreet_pref_le_and_Icc_isSome α t h
              exact ⟨hle, fun u h1 h2 ↦ hmono u (hicc u h1 h2)⟩
    · rw [mvpStreet_succ_of_ge α (Nat.not_lt.mp ht)] at h ⊢
      exact mvpStreet_pref_le_and_Icc_isSome α t h

/-- Corollary of the displacement-interval invariant: if car `c` occupies spot `j` at step `t`,
then `α c ≤ j`. -/
theorem mvpStreet_pref_le {n : ℕ} (α : Fin n → Fin n) {t : ℕ} {j c : Fin n}
    (h : mvpStreet α t j = some c) : α c ≤ j :=
  (mvpStreet_pref_le_and_Icc_isSome α t h).1

/-- **Prefix-Closure Invariant**: if `t ≤ n` and for every `j₀ ≤ k` at most `k.1 + 1 - j₀.1` cars
in `{c | c.1 < t}` prefer a spot in `[j₀, k]`, then at step `t` the cars parked in `{j | j ≤ k}`
are precisely `{c | c.1 < t ∧ α c ≤ k}` (each parked at a unique spot `≤ k`). -/
theorem mvpStreet_prefix_closure {n : ℕ} (α : Fin n → Fin n) {t : ℕ} (ht : t ≤ n) (k : Fin n)
    (hcap : ∀ j₀ : Fin n, j₀ ≤ k →
      (Finset.univ.filter fun c : Fin n ↦ c.1 < t ∧ j₀ ≤ α c ∧ α c ≤ k).card ≤
        k.1 + 1 - j₀.1) :
    (∀ j c : Fin n, j ≤ k → mvpStreet α t j = some c → c.1 < t ∧ α c ≤ k) ∧
      (∀ c : Fin n, c.1 < t → α c ≤ k → ∃ j : Fin n, j ≤ k ∧ mvpStreet α t j = some c) ∧
      (Finset.univ.filter fun j : Fin n ↦ j ≤ k ∧ (mvpStreet α t j).isSome = true).card =
        (Finset.univ.filter fun c : Fin n ↦ c.1 < t ∧ α c ≤ k).card := by
  have h1 : ∀ m, ∀ j c : Fin n, j ≤ k → mvpStreet α m j = some c → c.1 < m ∧ α c ≤ k :=
    fun m j c hjk hm ↦ ⟨mvpStreet_lt_step α m hm, (mvpStreet_pref_le α hm).trans hjk⟩
  suffices hmain : ∀ m ≤ t,
      ∀ c : Fin n, c.1 < m → α c ≤ k → ∃ j : Fin n, j ≤ k ∧ mvpStreet α m j = some c by
    have hex := hmain t le_rfl
    refine ⟨h1 t, hex, ?_⟩
    apply le_antisymm
    · choose car hcar using fun j : {j : Fin n // j ≤ k ∧ (mvpStreet α t j).isSome = true} ↦
        Option.isSome_iff_exists.mp j.2.2
      have hinj : Function.Injective car := fun j₁ j₂ heq ↦
        Subtype.ext (mvpStreet_injective α t (hcar j₁) (heq ▸ hcar j₂))
      have hsub : Finset.univ.image car ⊆
          Finset.univ.filter fun c : Fin n ↦ c.1 < t ∧ α c ≤ k := by
        intro c hc
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 t j.1 (car j) j.2.1 (hcar j)⟩
      calc (Finset.univ.filter fun j : Fin n ↦ j ≤ k ∧ (mvpStreet α t j).isSome = true).card
          = (Finset.univ.image car).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_subtype]
        _ ≤ (Finset.univ.filter fun c : Fin n ↦ c.1 < t ∧ α c ≤ k).card :=
            Finset.card_le_card hsub
    · choose spot hspot using fun c : {c : Fin n // c.1 < t ∧ α c ≤ k} ↦ hex c.1 c.2.1 c.2.2
      have hinj : Function.Injective spot := by
        intro c₁ c₂ heq
        have hs1 := (hspot c₁).2
        have hs2 := heq ▸ (hspot c₂).2
        rw [hs1, Option.some.injEq] at hs2
        exact Subtype.ext hs2
      have hsub : Finset.univ.image spot ⊆
          Finset.univ.filter fun j : Fin n ↦ j ≤ k ∧ (mvpStreet α t j).isSome = true := by
        intro j hj
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hspot c).1, by simp [(hspot c).2]⟩
      calc (Finset.univ.filter fun c : Fin n ↦ c.1 < t ∧ α c ≤ k).card
          = (Finset.univ.image spot).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_subtype]
        _ ≤ (Finset.univ.filter fun j : Fin n ↦ j ≤ k ∧ (mvpStreet α t j).isSome = true).card :=
            Finset.card_le_card hsub
  intro m hm_le
  induction m with
  | zero => intro c hc; omega
  | succ m ih =>
    have hmlt : m < n := Nat.lt_of_succ_le (hm_le.trans ht)
    have ihm := ih (Nat.le_of_succ_le hm_le)
    let cm : Fin n := ⟨m, hmlt⟩
    by_cases hcm_le : α cm ≤ k
    · have hex_empty : ∃ u : Fin n, α cm ≤ u ∧ u ≤ k ∧ mvpStreet α m u = none := by
        by_contra hno
        push Not at hno
        have hall_some : ∀ u : Fin n, α cm ≤ u → u ≤ k → (mvpStreet α m u).isSome = true := by
          intro u h1 h2
          cases hsu : mvpStreet α m u with
          | none => exact False.elim (hno u h1 h2 hsu)
          | some _ => rfl
        have hne : (Finset.univ.filter fun j₀ : Fin n ↦
            j₀ ≤ k ∧ ∀ u : Fin n, j₀ ≤ u → u ≤ k → (mvpStreet α m u).isSome = true).Nonempty :=
          ⟨α cm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcm_le, hall_some⟩⟩
        let j₀ := (Finset.univ.filter fun j₀ : Fin n ↦
          j₀ ≤ k ∧ ∀ u : Fin n, j₀ ≤ u → u ≤ k → (mvpStreet α m u).isSome = true).min' hne
        have hj₀_mem := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        have hj₀_le_k : j₀ ≤ k := hj₀_mem.1
        have hj₀_some : ∀ u : Fin n, j₀ ≤ u → u ≤ k → (mvpStreet α m u).isSome = true :=
          hj₀_mem.2
        have hj₀_le_pref : j₀ ≤ α cm :=
          Finset.min'_le _ (α cm) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcm_le, hall_some⟩)
        choose car hcar using fun u : {u : Fin n // j₀ ≤ u ∧ u ≤ k} ↦
          Option.isSome_iff_exists.mp (hj₀_some u.1 u.2.1 u.2.2)
        have hinj : Function.Injective car := fun u₁ u₂ heq ↦
          Subtype.ext (mvpStreet_injective α m (hcar u₁) (heq ▸ hcar u₂))
        let blockCars : Finset (Fin n) := Finset.univ.image car
        have hcm_notmem : cm ∉ blockCars := by
          intro hmem
          obtain ⟨u, _, heq⟩ := Finset.mem_image.mp hmem
          have hlt := mvpStreet_lt_step α m (heq ▸ hcar u)
          exact lt_irrefl m hlt
        have hsub_cap : insert cm blockCars ⊆
            Finset.univ.filter fun c : Fin n ↦ c.1 < t ∧ j₀ ≤ α c ∧ α c ≤ k := by
          intro x hx
          rw [Finset.mem_insert] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
          rcases hx with rfl | hx
          · exact ⟨hm_le, hj₀_le_pref, hcm_le⟩
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
            have hlt_m : (car u).1 < m := mvpStreet_lt_step α m (hcar u)
            have hle_u : α (car u) ≤ u.1 := mvpStreet_pref_le α (hcar u)
            refine ⟨lt_of_lt_of_le hlt_m (Nat.le_of_succ_le hm_le), ?_, hle_u.trans u.2.2⟩
            rcases Nat.eq_zero_or_pos j₀.1 with hj0 | hjpos
            · exact Fin.le_def.mpr (by omega)
            · by_contra hlt_j0
              rw [not_le] at hlt_j0
              have hlt_n : j₀.1 - 1 < n := by omega
              let w : Fin n := ⟨j₀.1 - 1, hlt_n⟩
              have hw_lt : w < j₀ := Fin.lt_def.mpr (by change j₀.1 - 1 < j₀.1; omega)
              have hw_not : ¬ ∀ v : Fin n, w ≤ v → v ≤ k →
                  (mvpStreet α m v).isSome = true := fun hw ↦
                not_le_of_gt hw_lt (Finset.min'_le _ w
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_lt.le.trans hj₀_le_k, hw⟩))
              have hw_none : mvpStreet α m w = none := by
                cases hsw : mvpStreet α m w with
                | none => rfl
                | some _ =>
                  exfalso; apply hw_not
                  intro v hwv hvk
                  rcases eq_or_lt_of_le hwv with rfl | hlt_wv
                  · simp [hsw]
                  · exact hj₀_some v
                      (Fin.le_def.mpr (by
                        have hlt' : j₀.1 - 1 < v.1 := Fin.lt_def.mp hlt_wv; omega))
                      hvk
              have hpref_le_w : α (car u) ≤ w :=
                Fin.le_def.mpr (by
                  have hlt' : (α (car u)).1 < j₀.1 := Fin.lt_def.mp hlt_j0
                  change (α (car u)).1 ≤ j₀.1 - 1; omega)
              have his := (mvpStreet_pref_le_and_Icc_isSome α m (hcar u)).2 w hpref_le_w
                (hw_lt.le.trans u.2.1)
              simp [hw_none] at his
        have hcard_block : blockCars.card = k.1 + 1 - j₀.1 := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_subtype]
          have hset : (Finset.univ.filter fun u : Fin n ↦ j₀ ≤ u ∧ u ≤ k) = Finset.Icc j₀ k := by
            ext u; simp
          rw [hset, Fin.card_Icc]
        have hle_cap := hcap j₀ hj₀_le_k
        have hgt_cap : k.1 + 1 - j₀.1 + 1 ≤
            (Finset.univ.filter fun c : Fin n ↦ c.1 < t ∧ j₀ ≤ α c ∧ α c ≤ k).card := by
          calc k.1 + 1 - j₀.1 + 1 = (insert cm blockCars).card := by
                rw [Finset.card_insert_of_notMem hcm_notmem, hcard_block]
            _ ≤ _ := Finset.card_le_card hsub_cap
        omega
      intro c hc_lt hc_le
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hc_lt) with heq | hc_lt'
      · have hce : c = cm := Fin.ext heq
        subst hce
        exact ⟨α cm, hcm_le, mvpStreet_apply_pref_succ α cm⟩
      · obtain ⟨j, hjk, hj⟩ := ihm c hc_lt' hc_le
        rw [mvpStreet_succ_of_lt α hmlt]
        change ∃ j ≤ k, mvpStep (mvpStreet α m) cm (α cm) j = some c
        cases hs : mvpStreet α m (α cm) with
        | none =>
          have hne : j ≠ α cm := by rintro rfl; simp [hs] at hj
          exact ⟨j, hjk, by rw [mvpStep_of_eq_none hs, Function.update_of_ne hne, hj]⟩
        | some old =>
          obtain ⟨u, hcm_u, huk, hu_none⟩ := hex_empty
          have hu_gt : α cm < u := lt_of_le_of_ne hcm_u (by rintro rfl; simp [hs] at hu_none)
          have hgt_ne : (Finset.univ.filter fun x : Fin n ↦
              α cm < x ∧ mvpStreet α m x = none).Nonempty :=
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_gt, hu_none⟩⟩
          let q := (Finset.univ.filter fun x : Fin n ↦
            α cm < x ∧ mvpStreet α m x = none).min' hgt_ne
          have hgt_eq : firstEmptyGt (mvpStreet α m) (α cm) = some q := by
            rw [firstEmptyGt_def]
            split_ifs
            rfl
          have hq_le_u : q ≤ u :=
            Finset.min'_le _ u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_gt, hu_none⟩)
          have hq_le_k : q ≤ k := hq_le_u.trans huk
          have hq_none : mvpStreet α m q = none :=
            (Finset.mem_filter.mp (Finset.min'_mem _ hgt_ne)).2.2
          by_cases hjp : j = α cm
          · subst hjp
            rw [hs, Option.some.injEq] at hj
            subst hj
            exact ⟨q, hq_le_k,
              by rw [mvpStep_of_eq_some_of_eq_some hs hgt_eq, Function.update_self]⟩
          · have hjq : j ≠ q := by rintro rfl; simp [hq_none] at hj
            exact ⟨j, hjk, by rw [mvpStep_of_eq_some_of_eq_some hs hgt_eq,
              Function.update_of_ne hjq, Function.update_of_ne hjp, hj]⟩
    · intro c hc_lt hc_le
      have hne_cm : c ≠ cm := by rintro rfl; exact hcm_le hc_le
      have hc_lt' : c.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hc_lt) (Fin.val_ne_of_ne hne_cm)
      obtain ⟨j, hjk, hj⟩ := ihm c hc_lt' hc_le
      have hjp : j ≠ α cm := by rintro rfl; exact hcm_le hjk
      rw [mvpStreet_succ_of_lt α hmlt]
      change ∃ j ≤ k, mvpStep (mvpStreet α m) cm (α cm) j = some c
      cases hs : mvpStreet α m (α cm) with
      | none =>
        exact ⟨j, hjk, by rw [mvpStep_of_eq_none hs, Function.update_of_ne hjp, hj]⟩
      | some old =>
        cases hgt : firstEmptyGt (mvpStreet α m) (α cm) with
        | none =>
          exact ⟨j, hjk,
            by rw [mvpStep_of_eq_some_of_eq_none hs hgt, Function.update_of_ne hjp, hj]⟩
        | some q =>
          have hq_none : mvpStreet α m q = none := (firstEmptyGt_eq_some_iff.mp hgt).2.1
          have hjq : j ≠ q := by rintro rfl; simp [hq_none] at hj
          exact ⟨j, hjk, by rw [mvpStep_of_eq_some_of_eq_some hs hgt,
            Function.update_of_ne hjq, Function.update_of_ne hjp, hj]⟩

/-! ### Section 2.2: The MVP outcome map and its fibers -/

/-- Binary outcome relation $(\alpha, \pi) \in \mathcal{O}_{\mathrm{MVP}_n}$: after all `n` cars
arrive under the MVP parking rule, spot `j` is occupied by car `π j` for every `j : Fin n`. -/
def IsMVPOutcome {n : ℕ} (α : Fin n → Fin n) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ j : Fin n, mvpStreet α n j = some (π j)

/-- Unfolding formula for `IsMVPOutcome`. -/
theorem isMVPOutcome_def {n : ℕ} (α : Fin n → Fin n) (π : Equiv.Perm (Fin n)) :
    IsMVPOutcome α π = ∀ j : Fin n, mvpStreet α n j = some (π j) := by
  rfl

@[simp] theorem isMVPOutcome_iff {n : ℕ} {α : Fin n → Fin n} {π : Equiv.Perm (Fin n)} :
    IsMVPOutcome α π ↔ ∀ j : Fin n, mvpStreet α n j = some (π j) := by
  rfl

/-- Decidability of `IsMVPOutcome`. -/
instance instDecidableIsMVPOutcome {n : ℕ} (α : Fin n → Fin n) (π : Equiv.Perm (Fin n)) :
    Decidable (IsMVPOutcome α π) :=
  decidable_of_iff _ isMVPOutcome_iff.symm

/-- Every vector achieving an MVP outcome `π` is an MVP parking function. -/
theorem isMVPParkingFunction_of_isMVPOutcome {n : ℕ} {α : Fin n → Fin n}
    {π : Equiv.Perm (Fin n)} (h : IsMVPOutcome α π) : IsMVPParkingFunction α :=
  (isMVPParkingFunction_iff_forall_isSome α).mpr fun j ↦ by simp [h j]

/-- Well-definedness (totality and univalence) of the MVP outcome map $\mathcal{O}_{\mathrm{MVP}_n}$
on $\mathrm{MVP}_n$: for every MVP parking function `α`, there exists a unique permutation
`π : Perm (Fin n)` such that `IsMVPOutcome α π`. -/
theorem existsUnique_isMVPOutcome {n : ℕ} {α : Fin n → Fin n} (hα : IsMVPParkingFunction α) :
    ∃! π : Equiv.Perm (Fin n), IsMVPOutcome α π := by
  have hall := (isMVPParkingFunction_iff_forall_isSome α).mp hα
  choose f hf using fun j : Fin n ↦ Option.isSome_iff_exists.mp (hall j)
  have hinj : Function.Injective f := fun j₁ j₂ heq ↦
    mvpStreet_injective α n (hf j₁) (heq ▸ hf j₂)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun j ↦ hf j, ?_⟩
  intro π hπ
  refine Equiv.ext fun j ↦ ?_
  have h1 := hπ j
  rw [hf j, Option.some.injEq] at h1
  exact h1.symm

/-- The MVP outcome map $\mathcal{O}_{\mathrm{MVP}_n} : \mathrm{MVP}_n \to \mathfrak{S}_n$, sending
an MVP parking function `α` to the permutation `π` whose `j`th entry `π j` is the car parked in
spot `j`. -/
noncomputable def mvpOutcome {n : ℕ} (α : {α : Fin n → Fin n // IsMVPParkingFunction α}) :
    Equiv.Perm (Fin n) :=
  (existsUnique_isMVPOutcome α.2).choose

/-- Characterizing specification of `mvpOutcome`: spot `j` holds car `mvpOutcome α j`. -/
@[simp] theorem mvpStreet_eq_some_mvpOutcome {n : ℕ}
    (α : {α : Fin n → Fin n // IsMVPParkingFunction α}) (j : Fin n) :
    mvpStreet α.1 n j = some (mvpOutcome α j) :=
  (existsUnique_isMVPOutcome α.2).choose_spec.1 j

/-- `mvpOutcome α = π` holds if and only if `IsMVPOutcome α.1 π`. -/
theorem mvpOutcome_eq_iff {n : ℕ} (α : {α : Fin n → Fin n // IsMVPParkingFunction α})
    (π : Equiv.Perm (Fin n)) :
    mvpOutcome α = π ↔ IsMVPOutcome α.1 π := by
  constructor
  · rintro rfl; exact fun j ↦ mvpStreet_eq_some_mvpOutcome α j
  · intro h; exact ((existsUnique_isMVPOutcome α.2).choose_spec.2 π h).symm

/-- The fiber $\mathcal{O}_{\mathrm{MVP}_n}^{-1}(\pi) = \{\alpha \in \mathrm{MVP}_n :
\mathcal{O}_{\mathrm{MVP}_n}(\alpha) = \pi\} \subseteq \mathrm{MVP}_n$. -/
def mvpFiber {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n → Fin n) :=
  (mvpParkingFunctions n).filter fun α ↦ IsMVPOutcome α π

/-- Unfolding formula for `mvpFiber`. -/
theorem mvpFiber_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    mvpFiber π = (mvpParkingFunctions n).filter fun α ↦ IsMVPOutcome α π := by
  rfl

/-- Membership in `mvpFiber π` is equivalent to `IsMVPOutcome α π` (since `IsMVPOutcome` implies
`IsMVPParkingFunction`). -/
@[simp] theorem mem_mvpFiber {n : ℕ} {π : Equiv.Perm (Fin n)} {α : Fin n → Fin n} :
    α ∈ mvpFiber π ↔ IsMVPOutcome α π := by
  rw [mvpFiber_def, Finset.mem_filter, mem_mvpParkingFunctions]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isMVPParkingFunction_of_isMVPOutcome h, h⟩⟩

/-- Membership in `mvpFiber π` expressed directly via `mvpOutcome`. -/
theorem mem_mvpFiber_iff_mvpOutcome_eq {n : ℕ} {π : Equiv.Perm (Fin n)} {α : Fin n → Fin n} :
    α ∈ mvpFiber π ↔ ∃ hα : IsMVPParkingFunction α, mvpOutcome ⟨α, hα⟩ = π := by
  rw [mem_mvpFiber]
  exact ⟨fun h ↦ ⟨isMVPParkingFunction_of_isMVPOutcome h,
    (mvpOutcome_eq_iff ⟨α, _⟩ π).mpr h⟩,
    fun ⟨hα, heq⟩ ↦ (mvpOutcome_eq_iff ⟨α, hα⟩ π).mp heq⟩

/-- Every fiber `mvpFiber π` is a subset of `mvpParkingFunctions n`. -/
theorem mvpFiber_subset_mvpParkingFunctions {n : ℕ} (π : Equiv.Perm (Fin n)) :
    mvpFiber π ⊆ mvpParkingFunctions n :=
  Finset.filter_subset _ _

/-- Fiber of the identity permutation: $\mathcal{O}_{\mathrm{MVP}_n}^{-1}((1, 2, \ldots, n)) =
\{(1, 2, \ldots, n)\}$. -/
theorem mvpFiber_one (n : ℕ) :
    mvpFiber (1 : Equiv.Perm (Fin n)) = {(id : Fin n → Fin n)} := by
  ext α
  rw [mem_mvpFiber, Finset.mem_singleton, isMVPOutcome_iff]
  constructor
  · intro h
    funext c
    apply le_antisymm
    · exact mvpStreet_pref_le α (h c)
    · by_contra hlt
      rw [not_le] at hlt
      let s := α c
      have hs_occ : mvpStreet α (c.1 + 1) s = some c := mvpStreet_apply_pref_succ α c
      obtain ⟨c', hcc', hfinal⟩ := mvpStreet_mono_step α c.isLt hs_occ
      rw [h s] at hfinal
      simp only [Equiv.Perm.coe_one, id_eq, Option.some.injEq] at hfinal
      subst hfinal
      exact not_le_of_gt hlt hcc'
  · rintro rfl j
    have hocc : mvpStreet (id : Fin n → Fin n) (j.1 + 1) j = some j :=
      mvpStreet_apply_pref_succ id j
    refine mvpStreet_final_eq_of_no_later_pref id hocc j.isLt (fun d hd hdj ↦ ?_)
    have : d = j := hdj
    subst this
    exact lt_irrefl d.1 hd

/-- Cardinality of the identity fiber: $|\mathcal{O}_{\mathrm{MVP}_n}^{-1}((1, \ldots, n))| = 1$. -/
@[simp] theorem card_mvpFiber_one (n : ℕ) :
    (mvpFiber (1 : Equiv.Perm (Fin n))).card = 1 := by
  rw [mvpFiber_one, Finset.card_singleton]

/-- Every permutation `π : Perm (Fin n)` (viewed as a preference vector `Fin n → Fin n`) is an
MVP parking function. -/
theorem isMVPParkingFunction_perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsMVPParkingFunction (π : Fin n → Fin n) :=
  (isMVPParkingFunction_iff_exists_perm_le π).mpr ⟨π⁻¹, fun i ↦ by simp⟩

/-- For any permutation `π ∈ S_n` viewed as a preference vector, its MVP outcome is the inverse
permutation: $\mathcal{O}_{\mathrm{MVP}_n}(\pi) = \pi^{-1}$. -/
theorem mvpOutcome_perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    mvpOutcome ⟨π, isMVPParkingFunction_perm π⟩ = π⁻¹ := by
  rw [mvpOutcome_eq_iff, isMVPOutcome_iff]
  intro j
  let c := π⁻¹ j
  have hc_pref : π c = j := π.apply_symm_apply j
  have hocc : mvpStreet (π : Fin n → Fin n) (c.1 + 1) j = some c := by
    simpa [hc_pref] using mvpStreet_apply_pref_succ (π : Fin n → Fin n) c
  refine mvpStreet_final_eq_of_no_later_pref (π : Fin n → Fin n) hocc c.isLt (fun d hd hdj ↦ ?_)
  have hdc : d = c := π.injective (hdj.trans hc_pref.symm)
  exact lt_irrefl d.1 (hdc ▸ hd)

/-- Equivalent membership form of `mvpOutcome_perm`: `(π⁻¹ : Fin n → Fin n) ∈ mvpFiber π`. -/
theorem coe_inv_mem_mvpFiber {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ((π⁻¹ : Equiv.Perm (Fin n)) : Fin n → Fin n) ∈ mvpFiber π := by
  rw [mem_mvpFiber_iff_mvpOutcome_eq]
  exact ⟨isMVPParkingFunction_perm π⁻¹, by rw [mvpOutcome_perm, inv_inv]⟩

/-- Every permutation has a nonempty MVP outcome fiber: $|\mathcal{O}_{\mathrm{MVP}_n}^{-1}(\pi)|
\ge 1$. -/
theorem one_le_card_mvpFiber {n : ℕ} (π : Equiv.Perm (Fin n)) :
    1 ≤ (mvpFiber π).card :=
  Finset.card_pos.mpr ⟨(π⁻¹ : Equiv.Perm (Fin n)), coe_inv_mem_mvpFiber π⟩

/-- If `π ∈ S_n` is an involution (`Function.Involutive π`, equivalently `π = π⁻¹`), then
$\mathcal{O}_{\mathrm{MVP}_n}(\pi) = \pi$. -/
theorem mvpOutcome_perm_of_involutive {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : Function.Involutive π) :
    mvpOutcome ⟨π, isMVPParkingFunction_perm π⟩ = π := by
  rw [mvpOutcome_perm]
  exact Equiv.ext fun j ↦ Equiv.Perm.inv_eq_iff_eq.mpr (hπ j).symm

/-- Formulation of the involution corollary under the group-theoretic hypothesis `π⁻¹ = π`. -/
theorem mvpOutcome_perm_of_inv_eq {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : π⁻¹ = π) :
    mvpOutcome ⟨π, isMVPParkingFunction_perm π⟩ = π := by
  rw [mvpOutcome_perm, hπ]

end Papers.arxiv_2207_13041
