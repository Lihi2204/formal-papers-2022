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

public import Papers.arxiv_2207_13041.AllowedSpots
public import Papers.arxiv_2207_13041.MotzkinBijection

import Mathlib.Tactic.FinCases

/-!
# Permutations with an Increasing Tail and MVP Fiber Size Invariance

This module formalizes Section 4.1 of `arXiv:2207.13041` under standard Lean axioms: extending a
permutation $\pi \in \mathfrak{S}_n$ to
$\pi' = \pi (n + 1)(n + 2) \cdots m \in \mathfrak{S}_m$ for $n \le m$, concrete worked examples,
allowed-spot structure on the fixed tail, operational coupling of `mvpStreet` under preference
extension, the explicit fiber bijection
$\mathcal{O}_{\mathrm{MVP}_n}^{-1}(\pi) \simeq \mathcal{O}_{\mathrm{MVP}_m}^{-1}(\pi')$,
invariance of MVP outcome fiber cardinality, and the Motzkin fiber enumeration for the longest
permutation $w_0 \in \mathfrak{S}_n$ extended by an increasing tail.

## Main declarations

- `Papers.arxiv_2207_13041.extendIncreasingTail`,
  `Papers.arxiv_2207_13041.extendIncreasingTail_castLE`,
  `Papers.arxiv_2207_13041.extendIncreasingTail_of_ge`,
  `Papers.arxiv_2207_13041.extendIncreasingTail_injective`:
  permutation extension $\pi \mapsto \pi (n + 1) \cdots m$ from `Perm (Fin n)` to `Perm (Fin m)`.
- `Papers.arxiv_2207_13041.example4231Perm`, `Papers.arxiv_2207_13041.example21543Perm`,
  `Papers.arxiv_2207_13041.coe_extendIncreasingTail_example4231Perm`,
  `Papers.arxiv_2207_13041.coe_extendIncreasingTail_example21543Perm`:
  concrete increasing-tail extensions $4231 \mapsto 42315678$ and $21543 \mapsto 2154367$.
- `Papers.arxiv_2207_13041.allowedSpots_extendIncreasingTail_of_ge`,
  `Papers.arxiv_2207_13041.extendPrefIncreasingTail`,
  `Papers.arxiv_2207_13041.mvpStreet_extendPrefIncreasingTail_final`,
  `Papers.arxiv_2207_13041.isMVPOutcome_extendPrefIncreasingTail_iff`:
  singleton allowed spots on the tail and operational coupling of `mvpStreet`.
- `Papers.arxiv_2207_13041.mvpFiberExtendIncreasingTailEquiv`,
  `Papers.arxiv_2207_13041.card_mvpFiber_extendIncreasingTail`:
  explicit equivalence between `mvpFiber π` and `mvpFiber (extendIncreasingTail h π)`, and
  equality of fiber cardinalities.
- `Papers.arxiv_2207_13041.mvpFiberExtendIncreasingTailRevPermEquivMotzkinPath`,
  `Papers.arxiv_2207_13041.card_mvpFiber_extendIncreasingTail_revPerm_eq_card_motzkinPath`,
  `Papers.arxiv_2207_13041.card_mvpFiber_extendIncreasingTail_revPerm`:
  bijection with `MotzkinPath n` and Motzkin fiber cardinality for $w_0 (n + 1) \cdots m$.

## Source correspondence

- `main.tex` (`arXiv:2207.13041`):
  - Definition 4.3 and worked examples (lines 1265–1273): `extendIncreasingTail`,
    `example4231Perm`, `coe_extendIncreasingTail_example4231Perm`, `example21543Perm`,
    `coe_extendIncreasingTail_example21543Perm`.
  - Lemma 4.7 (lines 1276–1301): `allowedSpots_extendIncreasingTail_of_ge`,
    `extendPrefIncreasingTail`, `mvpFiberExtendIncreasingTailEquiv`,
    `card_mvpFiber_extendIncreasingTail`.
  - Corollary 4.3 (lines 1305–1308, reading $\mathfrak{S}_m$ and $\mathcal{O}_{\mathrm{MVP}_m}^{-1}$
    for the source's subscript typo $\mathfrak{S}_n$ / $\mathcal{O}_{\mathrm{MVP}_n}^{-1}$ and
    $(n+1)(n+2)\cdots m$): `mvpFiberExtendIncreasingTailRevPermEquivMotzkinPath`,
    `card_mvpFiber_extendIncreasingTail_revPerm_eq_card_motzkinPath`,
    `card_mvpFiber_extendIncreasingTail_revPerm`.
-/

public section

namespace Papers.arxiv_2207_13041

open Combinatorics Equiv Finset

/-! ### Extending a permutation by an increasing fixed tail -/

/-- For `h : n ≤ m` and `π : Perm (Fin n)`, `extendIncreasingTail h π : Perm (Fin m)` acts as `π`
on `{0, …, n - 1}` (embedded via `Fin.castLE h`) and fixes every index `j` with `n ≤ j.1`. -/
def extendIncreasingTail {n m : ℕ} (h : n ≤ m) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin m) where
  toFun j := if hj : j.1 < n then Fin.castLE h (π ⟨j.1, hj⟩) else j
  invFun j := if hj : j.1 < n then Fin.castLE h (π.symm ⟨j.1, hj⟩) else j
  left_inv j := by
    by_cases hj : j.1 < n
    · have hp : (Fin.castLE h (π ⟨j.1, hj⟩)).1 < n := (π ⟨j.1, hj⟩).isLt
      simp only [hj, hp, ↓reduceDIte]
      have hmk : (⟨(Fin.castLE h (π ⟨j.1, hj⟩)).1, hp⟩ : Fin n) = π ⟨j.1, hj⟩ := Fin.ext rfl
      rw [hmk, π.symm_apply_apply]
      exact Fin.ext rfl
    · simp [hj]
  right_inv j := by
    by_cases hj : j.1 < n
    · have hp : (Fin.castLE h (π.symm ⟨j.1, hj⟩)).1 < n := (π.symm ⟨j.1, hj⟩).isLt
      simp only [hj, hp, ↓reduceDIte]
      have hmk : (⟨(Fin.castLE h (π.symm ⟨j.1, hj⟩)).1, hp⟩ : Fin n) = π.symm ⟨j.1, hj⟩ :=
        Fin.ext rfl
      rw [hmk, π.apply_symm_apply]
      exact Fin.ext rfl
    · simp [hj]

/-- Unfolding formula for `extendIncreasingTail` as a function `Fin m → Fin m`. -/
theorem extendIncreasingTail_def {n m : ℕ} (h : n ≤ m) (π : Equiv.Perm (Fin n)) :
    (extendIncreasingTail h π : Fin m → Fin m) =
      fun j ↦ if hj : j.1 < n then Fin.castLE h (π ⟨j.1, hj⟩) else j := by
  rfl

/-- Evaluation of `extendIncreasingTail h π` at an index `j` with `j.1 < n`. -/
theorem extendIncreasingTail_of_lt {n m : ℕ} (h : n ≤ m) (π : Equiv.Perm (Fin n)) {j : Fin m}
    (hj : j.1 < n) :
    extendIncreasingTail h π j = Fin.castLE h (π ⟨j.1, hj⟩) := by
  rw [extendIncreasingTail_def]
  simp [hj]

/-- Evaluation of `extendIncreasingTail h π` on `Fin.castLE h i`. -/
@[simp] theorem extendIncreasingTail_castLE {n m : ℕ} (h : n ≤ m) (π : Equiv.Perm (Fin n))
    (i : Fin n) :
    extendIncreasingTail h π (Fin.castLE h i) = Fin.castLE h (π i) := by
  rw [extendIncreasingTail_of_lt h π i.isLt]
  rfl

/-- `extendIncreasingTail h π` fixes every tail index `j` with `n ≤ j.1`. -/
@[simp] theorem extendIncreasingTail_of_ge {n m : ℕ} (h : n ≤ m) (π : Equiv.Perm (Fin n))
    {j : Fin m} (hj : n ≤ j.1) :
    extendIncreasingTail h π j = j := by
  rw [extendIncreasingTail_def]
  simp [Nat.not_lt.mpr hj]

/-- Compatibility of `extendIncreasingTail` with `.symm`. -/
@[simp] theorem extendIncreasingTail_symm {n m : ℕ} (h : n ≤ m) (π : Equiv.Perm (Fin n)) :
    (extendIncreasingTail h π).symm = extendIncreasingTail h π.symm := by
  rfl

/-- Injectivity of `extendIncreasingTail h` in `π`. -/
theorem extendIncreasingTail_injective {n m : ℕ} (h : n ≤ m) :
    Function.Injective (extendIncreasingTail h) := by
  intro π₁ π₂ heq
  ext i
  have hi := congrArg (fun σ : Equiv.Perm (Fin m) ↦ (σ (Fin.castLE h i)).1) heq
  simpa using hi

/-! ### Worked examples of permutations with an increasing tail -/

/-- The permutation `4231` in `S_4`, encoded 0-indexed on `Fin 4` as `![3, 1, 2, 0]`. -/
def example4231Perm : Equiv.Perm (Fin 4) where
  toFun := ![3, 1, 2, 0]
  invFun := ![3, 1, 2, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Unfolding formula for `example4231Perm`. -/
theorem example4231Perm_def : (example4231Perm : Fin 4 → Fin 4) = ![3, 1, 2, 0] := by rfl

@[simp] theorem example4231Perm_apply (i : Fin 4) :
    example4231Perm i = (![3, 1, 2, 0] : Fin 4 → Fin 4) i := by rfl

/-- Extending `4231 ∈ S_4` to `S_8` yields `42315678` (`![3, 1, 2, 0, 4, 5, 6, 7]`). -/
theorem coe_extendIncreasingTail_example4231Perm :
    (extendIncreasingTail (by decide : 4 ≤ 8) example4231Perm : Fin 8 → Fin 8) =
      ![3, 1, 2, 0, 4, 5, 6, 7] := by
  funext j
  rw [extendIncreasingTail_def]
  fin_cases j <;> rfl

/-- The permutation `21543` in `S_5`, encoded 0-indexed on `Fin 5` as `![1, 0, 4, 3, 2]`. -/
def example21543Perm : Equiv.Perm (Fin 5) where
  toFun := ![1, 0, 4, 3, 2]
  invFun := ![1, 0, 4, 3, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Unfolding formula for `example21543Perm`. -/
theorem example21543Perm_def : (example21543Perm : Fin 5 → Fin 5) = ![1, 0, 4, 3, 2] := by rfl

@[simp] theorem example21543Perm_apply (i : Fin 5) :
    example21543Perm i = (![1, 0, 4, 3, 2] : Fin 5 → Fin 5) i := by rfl

/-- Extending `21543 ∈ S_5` to `S_7` yields `2154367` (`![1, 0, 4, 3, 2, 5, 6]`). -/
theorem coe_extendIncreasingTail_example21543Perm :
    (extendIncreasingTail (by decide : 5 ≤ 7) example21543Perm : Fin 7 → Fin 7) =
      ![1, 0, 4, 3, 2, 5, 6] := by
  funext j
  rw [extendIncreasingTail_def]
  fin_cases j <;> rfl

/-! ### Allowed spots and preference extension on an increasing tail -/

/-- Every tail spot `j` (`n ≤ j.1`) of `extendIncreasingTail h π` has singleton allowed-spot set
`{j}`. -/
theorem allowedSpots_extendIncreasingTail_of_ge {n m : ℕ} (h : n ≤ m) (π : Equiv.Perm (Fin n))
    {j : Fin m} (hj : n ≤ j.1) :
    allowedSpots (extendIncreasingTail h π) j = {j} := by
  ext k
  rw [mem_allowedSpots_iff, Finset.mem_singleton]
  refine ⟨?_, fun hk ↦ Or.inl hk⟩
  rintro (rfl | ⟨hkj, hlt⟩)
  · rfl
  · exfalso
    rw [extendIncreasingTail_of_ge h π hj] at hlt
    by_cases hkn : k.1 < n
    · rw [extendIncreasingTail_of_lt h π hkn, Fin.lt_def] at hlt
      have : (π ⟨k.1, hkn⟩).1 < n := (π ⟨k.1, hkn⟩).isLt
      change j.1 < (π ⟨k.1, hkn⟩).1 at hlt
      omega
    · rw [extendIncreasingTail_of_ge h π (Nat.not_lt.mp hkn)] at hlt
      exact lt_asymm hkj hlt

/-- Extending a preference vector `α : Fin n → Fin n` to `Fin m → Fin m` by setting each tail car
`c` (`n ≤ c.1`) to prefer its own spot `c`. -/
def extendPrefIncreasingTail {n m : ℕ} (h : n ≤ m) (α : Fin n → Fin n) : Fin m → Fin m :=
  fun c ↦ if hc : c.1 < n then Fin.castLE h (α ⟨c.1, hc⟩) else c

/-- Unfolding formula for `extendPrefIncreasingTail`. -/
theorem extendPrefIncreasingTail_def {n m : ℕ} (h : n ≤ m) (α : Fin n → Fin n) :
    extendPrefIncreasingTail h α =
      fun c ↦ if hc : c.1 < n then Fin.castLE h (α ⟨c.1, hc⟩) else c := by
  rfl

/-- Evaluation of `extendPrefIncreasingTail h α` at `c` with `c.1 < n`. -/
theorem extendPrefIncreasingTail_of_lt {n m : ℕ} (h : n ≤ m) (α : Fin n → Fin n) {c : Fin m}
    (hc : c.1 < n) :
    extendPrefIncreasingTail h α c = Fin.castLE h (α ⟨c.1, hc⟩) := by
  rw [extendPrefIncreasingTail_def]
  simp [hc]

/-- Evaluation of `extendPrefIncreasingTail h α` on `Fin.castLE h c`. -/
@[simp] theorem extendPrefIncreasingTail_castLE {n m : ℕ} (h : n ≤ m) (α : Fin n → Fin n)
    (c : Fin n) :
    extendPrefIncreasingTail h α (Fin.castLE h c) = Fin.castLE h (α c) := by
  rw [extendPrefIncreasingTail_of_lt h α c.isLt]
  rfl

/-- `extendPrefIncreasingTail h α` maps every tail car `c` (`n ≤ c.1`) to `c`. -/
@[simp] theorem extendPrefIncreasingTail_of_ge {n m : ℕ} (h : n ≤ m) (α : Fin n → Fin n)
    {c : Fin m} (hc : n ≤ c.1) :
    extendPrefIncreasingTail h α c = c := by
  rw [extendPrefIncreasingTail_def]
  simp [Nat.not_lt.mpr hc]

/-- Injectivity of `extendPrefIncreasingTail h` in `α`. -/
theorem extendPrefIncreasingTail_injective {n m : ℕ} (h : n ≤ m) :
    Function.Injective (extendPrefIncreasingTail h) := by
  intro α₁ α₂ heq
  funext c
  apply Fin.ext
  have hc := congrArg (fun f : Fin m → Fin m ↦ (f (Fin.castLE h c)).1) heq
  simpa using hc

/-! ### Operational `mvpStreet` coupling on an increasing tail -/

private theorem mvpStreet_extendPrefIncreasingTail_le {n m : ℕ} (h : n ≤ m)
    {α : Fin n → Fin n} (hα : IsMVPParkingFunction α) :
    ∀ t ≤ n, ∀ j : Fin m,
      mvpStreet (extendPrefIncreasingTail h α) t j =
        if hj : j.1 < n then (mvpStreet α t ⟨j.1, hj⟩).map (Fin.castLE h) else none
  | 0, _, j => by simp
  | t + 1, ht, j => by
    have htn : t < n := Nat.lt_of_succ_le ht
    have htm : t < m := lt_of_lt_of_le htn h
    have ih := mvpStreet_extendPrefIncreasingTail_le h hα t htn.le
    let c : Fin n := ⟨t, htn⟩
    let p : Fin n := α c
    let p' : Fin m := Fin.castLE h p
    have hc_eq : (⟨t, htm⟩ : Fin m) = Fin.castLE h c := Fin.ext rfl
    have hp'_street : mvpStreet (extendPrefIncreasingTail h α) t p' =
        (mvpStreet α t p).map (Fin.castLE h) := by
      simpa [p'] using ih p'
    rw [mvpStreet_succ_of_lt (extendPrefIncreasingTail h α) htm, hc_eq,
      extendPrefIncreasingTail_castLE]
    cases hs : mvpStreet α t p with
    | none =>
      have hs' : mvpStreet (extendPrefIncreasingTail h α) t p' = none := by
        simpa [hs] using hp'_street
      rw [mvpStep_of_eq_none hs']
      by_cases hj : j.1 < n
      · simp only [hj, ↓reduceDIte]
        rw [mvpStreet_succ_of_lt α htn, show (⟨t, htn⟩ : Fin n) = c from rfl,
          show α c = p from rfl, mvpStep_of_eq_none hs]
        by_cases hjp : (⟨j.1, hj⟩ : Fin n) = p
        · have hjp' : j = p' := Fin.ext (congrArg (Fin.val : Fin n → ℕ) hjp)
          rw [hjp, hjp', Function.update_self, Function.update_self, Option.map_some]
        · have hjp' : j ≠ p' := fun heq ↦ hjp (Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq))
          rw [Function.update_of_ne hjp', Function.update_of_ne hjp, ih j]
          simp [hj]
      · have hjp' : j ≠ p' := fun heq ↦ hj (heq ▸ p.isLt)
        rw [Function.update_of_ne hjp', ih j]
        simp [hj]
    | some old =>
      have hs' : mvpStreet (extendPrefIncreasingTail h α) t p' = some (Fin.castLE h old) := by
        simpa [hs] using hp'_street
      have hgt_some : (firstEmptyGt (mvpStreet α t) p).isSome = true := by
        rcases (isMVPParkingFunction_iff.mp hα) c with hnone | his
        · rw [show mvpStreet α c.1 (α c) = mvpStreet α t p from rfl, hs] at hnone
          cases hnone
        · exact his
      obtain ⟨k, hgt⟩ := Option.isSome_iff_exists.mp hgt_some
      obtain ⟨hpk, hk_none, hk_min⟩ := firstEmptyGt_eq_some_iff.mp hgt
      let k' : Fin m := Fin.castLE h k
      have hk'_none : mvpStreet (extendPrefIncreasingTail h α) t k' = none := by
        have hk' := ih k'
        simpa [k', hk_none] using hk'
      have hgt' : firstEmptyGt (mvpStreet (extendPrefIncreasingTail h α) t) p' = some k' := by
        refine firstEmptyGt_eq_some_iff.mpr ⟨Fin.lt_def.mpr (Fin.lt_def.mp hpk), hk'_none, ?_⟩
        intro q' hp'q' hq'k'
        have hq'n : q'.1 < n := lt_trans (Fin.lt_def.mp hq'k') k.isLt
        have his_q := hk_min ⟨q'.1, hq'n⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hp'q'))
          (Fin.lt_def.mpr (Fin.lt_def.mp hq'k'))
        rw [ih q']
        simp only [hq'n, ↓reduceDIte]
        obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp his_q
        simp [hd]
      rw [mvpStep_of_eq_some_of_eq_some hs' hgt']
      by_cases hj : j.1 < n
      · simp only [hj, ↓reduceDIte]
        rw [mvpStreet_succ_of_lt α htn, show (⟨t, htn⟩ : Fin n) = c from rfl,
          show α c = p from rfl, mvpStep_of_eq_some_of_eq_some hs hgt]
        by_cases hjk : (⟨j.1, hj⟩ : Fin n) = k
        · have hjk' : j = k' := Fin.ext (congrArg (Fin.val : Fin n → ℕ) hjk)
          rw [hjk, hjk', Function.update_self, Function.update_self, Option.map_some]
        · have hjk' : j ≠ k' := fun heq ↦ hjk (Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq))
          rw [Function.update_of_ne hjk', Function.update_of_ne hjk]
          by_cases hjp : (⟨j.1, hj⟩ : Fin n) = p
          · have hjp' : j = p' := Fin.ext (congrArg (Fin.val : Fin n → ℕ) hjp)
            rw [hjp, hjp', Function.update_self, Function.update_self, Option.map_some]
          · have hjp' : j ≠ p' := fun heq ↦ hjp (Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq))
            rw [Function.update_of_ne hjp', Function.update_of_ne hjp, ih j]
            simp [hj]
      · have hjk' : j ≠ k' := fun heq ↦ hj (heq ▸ k.isLt)
        have hjp' : j ≠ p' := fun heq ↦ hj (heq ▸ p.isLt)
        rw [Function.update_of_ne hjk', Function.update_of_ne hjp', ih j]
        simp [hj]

private theorem mvpStreet_extendPrefIncreasingTail_add {n m : ℕ} (h : n ≤ m)
    {α : Fin n → Fin n} (hα : IsMVPParkingFunction α) :
    ∀ d : ℕ, n + d ≤ m → ∀ j : Fin m,
      mvpStreet (extendPrefIncreasingTail h α) (n + d) j =
        if hj : j.1 < n then (mvpStreet α n ⟨j.1, hj⟩).map (Fin.castLE h)
        else if j.1 < n + d then some j else none
  | 0, _, j => by
    rw [Nat.add_zero, mvpStreet_extendPrefIncreasingTail_le h hα n le_rfl j]
    by_cases hj : j.1 < n <;> simp [hj]
  | d + 1, hd, j => by
    have htm : n + d < m := Nat.lt_of_succ_le hd
    have ih := mvpStreet_extendPrefIncreasingTail_add h hα d htm.le
    let c' : Fin m := ⟨n + d, htm⟩
    have hc'_ge : n ≤ c'.1 := Nat.le_add_right n d
    have hc'_pref : extendPrefIncreasingTail h α c' = c' :=
      extendPrefIncreasingTail_of_ge h α hc'_ge
    have hc'_none : mvpStreet (extendPrefIncreasingTail h α) (n + d) c' = none := by
      rw [ih c']
      simp [Nat.not_lt.mpr hc'_ge, c']
    rw [show n + (d + 1) = (n + d) + 1 by omega,
      mvpStreet_succ_of_lt (extendPrefIncreasingTail h α) htm,
      show (⟨n + d, htm⟩ : Fin m) = c' from rfl, hc'_pref, mvpStep_of_eq_none hc'_none]
    by_cases hj : j.1 < n
    · have hjc' : j ≠ c' := fun heq ↦ Nat.not_lt.mpr hc'_ge (heq ▸ hj)
      rw [Function.update_of_ne hjc', ih j]
      simp [hj]
    · by_cases hjc' : j = c'
      · subst hjc'
        simp [Nat.not_lt.mpr hc'_ge, c']
      · rw [Function.update_of_ne hjc', ih j]
        have hne_val : j.1 ≠ n + d := Fin.val_ne_of_ne hjc'
        by_cases hjlt : j.1 < n + d
        · simp [hj, hjlt]
          omega
        · simp [hj, hjlt]
          omega

/-- Final street state of `extendPrefIncreasingTail h α` when `α` is an MVP parking function:
spots `j.1 < n` match `mvpStreet α n` (via `Fin.castLE h`), and spots `n ≤ j.1` hold `j`. -/
theorem mvpStreet_extendPrefIncreasingTail_final {n m : ℕ} (h : n ≤ m)
    {α : Fin n → Fin n} (hα : IsMVPParkingFunction α) (j : Fin m) :
    mvpStreet (extendPrefIncreasingTail h α) m j =
      if hj : j.1 < n then (mvpStreet α n ⟨j.1, hj⟩).map (Fin.castLE h) else some j := by
  have hm : n + (m - n) = m := Nat.add_sub_of_le h
  have hstep := mvpStreet_extendPrefIncreasingTail_add h hα (m - n) hm.le j
  rw [hm] at hstep
  rw [hstep]
  by_cases hj : j.1 < n
  · simp [hj]
  · simp [hj, j.isLt]

/-- For an MVP parking function `α`, `extendPrefIncreasingTail h α` has MVP outcome
`extendIncreasingTail h π` if and only if `α` has MVP outcome `π`. -/
theorem isMVPOutcome_extendPrefIncreasingTail_iff {n m : ℕ} (h : n ≤ m) (π : Equiv.Perm (Fin n))
    {α : Fin n → Fin n} (hα : IsMVPParkingFunction α) :
    IsMVPOutcome (extendPrefIncreasingTail h α) (extendIncreasingTail h π) ↔
      IsMVPOutcome α π := by
  rw [isMVPOutcome_iff, isMVPOutcome_iff]
  constructor
  · intro hout i
    have hi := hout (Fin.castLE h i)
    rw [mvpStreet_extendPrefIncreasingTail_final h hα (Fin.castLE h i),
      extendIncreasingTail_castLE] at hi
    have hi_lt : (Fin.castLE h i).1 < n := i.isLt
    simp only [hi_lt, ↓reduceDIte] at hi
    have hmk : (⟨(Fin.castLE h i).1, hi_lt⟩ : Fin n) = i := Fin.ext rfl
    rw [hmk] at hi
    cases hs : mvpStreet α n i with
    | none => simp [hs] at hi
    | some c =>
      simp only [hs, Option.map_some, Option.some.injEq] at hi
      exact congrArg some (Fin.ext (congrArg (Fin.val : Fin m → ℕ) hi))
  · intro hout j
    rw [mvpStreet_extendPrefIncreasingTail_final h hα j]
    by_cases hj : j.1 < n
    · simp only [hj, ↓reduceDIte, hout ⟨j.1, hj⟩, Option.map_some,
        extendIncreasingTail_of_lt h π hj]
    · simp only [hj, ↓reduceDIte, extendIncreasingTail_of_ge h π (Nat.not_lt.mp hj)]

/-! ### Explicit MVP fiber equivalence and fiber cardinality invariance -/

private theorem allowedPref_extendIncreasingTail_split {n m : ℕ} (h : n ≤ m)
    (π : Equiv.Perm (Fin n)) {β : Fin m → Fin m}
    (hβ : β ∈ allowedPrefs (extendIncreasingTail h π)) :
    (∀ j : Fin m, n ≤ j.1 → β j = j) ∧
      ∀ c : Fin n, (β (Fin.castLE h c)).1 < n := by
  refine ⟨fun j hj ↦ ?_, fun c ↦ ?_⟩
  · have hmem := mem_allowedPrefs_iff.mp hβ j
    rw [extendIncreasingTail_of_ge h π hj,
      allowedSpots_extendIncreasingTail_of_ge h π hj, Finset.mem_singleton] at hmem
    exact hmem
  · let i : Fin n := π.symm c
    have hmem := mem_allowedPrefs_iff.mp hβ (Fin.castLE h i)
    rw [extendIncreasingTail_castLE, π.apply_symm_apply] at hmem
    have hle := le_of_mem_allowedSpots hmem
    exact lt_of_le_of_lt (Fin.le_def.mp hle) i.isLt

private theorem exists_mem_mvpFiber_extendPref_eq {n m : ℕ} (h : n ≤ m)
    (π : Equiv.Perm (Fin n)) {β : Fin m → Fin m}
    (hβ : β ∈ mvpFiber (extendIncreasingTail h π)) :
    ∃ α ∈ mvpFiber π, extendPrefIncreasingTail h α = β := by
  have hβ_allowed : β ∈ allowedPrefs (extendIncreasingTail h π) :=
    mvpFiber_subset_allowedPrefs (extendIncreasingTail h π) hβ
  obtain ⟨htail, hpref_lt⟩ := allowedPref_extendIncreasingTail_split h π hβ_allowed
  let α : Fin n → Fin n := fun c ↦ ⟨(β (Fin.castLE h c)).1, hpref_lt c⟩
  have hext : extendPrefIncreasingTail h α = β := by
    funext x
    by_cases hx : x.1 < n
    · rw [extendPrefIncreasingTail_of_lt h α hx]
      exact Fin.ext rfl
    · rw [extendPrefIncreasingTail_of_ge h α (Nat.not_lt.mp hx), htail x (Nat.not_lt.mp hx)]
  have hpf_α : IsMVPParkingFunction α := by
    refine (isMVPParkingFunction_iff_exists_perm_le α).mpr ⟨π, fun i ↦ ?_⟩
    have hmem := mem_allowedPrefs_iff.mp hβ_allowed (Fin.castLE h i)
    rw [extendIncreasingTail_castLE] at hmem
    have hle := le_of_mem_allowedSpots hmem
    exact Fin.le_def.mpr (Fin.le_def.mp hle)
  have hout_β : IsMVPOutcome (extendPrefIncreasingTail h α) (extendIncreasingTail h π) := by
    rw [hext]
    exact mem_mvpFiber.mp hβ
  have hout_α : IsMVPOutcome α π :=
    (isMVPOutcome_extendPrefIncreasingTail_iff h π hpf_α).mp hout_β
  exact ⟨α, mem_mvpFiber.mpr hout_α, hext⟩

/-- Explicit bijection $\psi : \mathcal{O}_{\mathrm{MVP}_n}^{-1}(\pi) \simeq
\mathcal{O}_{\mathrm{MVP}_m}^{-1}(\pi (n + 1) \cdots m)$ between MVP outcome fibers for
`h : n ≤ m`, extending each `α ∈ mvpFiber π` by `extendPrefIncreasingTail h α`. -/
def mvpFiberExtendIncreasingTailEquiv {n m : ℕ} (h : n ≤ m) (π : Equiv.Perm (Fin n)) :
    {α : Fin n → Fin n // α ∈ mvpFiber π} ≃
      {β : Fin m → Fin m // β ∈ mvpFiber (extendIncreasingTail h π)} where
  toFun α := ⟨extendPrefIncreasingTail h α.1, mem_mvpFiber.mpr
    ((isMVPOutcome_extendPrefIncreasingTail_iff h π
      (isMVPParkingFunction_of_isMVPOutcome (mem_mvpFiber.mp α.2))).mpr (mem_mvpFiber.mp α.2))⟩
  invFun β :=
    have hlt := (allowedPref_extendIncreasingTail_split h π
      (mvpFiber_subset_allowedPrefs (extendIncreasingTail h π) β.2)).2
    ⟨fun c ↦ ⟨(β.1 (Fin.castLE h c)).1, hlt c⟩, by
      obtain ⟨α', hα'_mem, hext⟩ := exists_mem_mvpFiber_extendPref_eq h π β.2
      have heq : (fun c : Fin n ↦ (⟨(β.1 (Fin.castLE h c)).1, hlt c⟩ : Fin n)) = α' := by
        funext c
        apply Fin.ext
        have hc := congrArg (fun f : Fin m → Fin m ↦ (f (Fin.castLE h c)).1) hext.symm
        simpa using hc
      rwa [heq]⟩
  left_inv α := by
    ext c
    simp
  right_inv β := by
    obtain ⟨α', _, hext⟩ := exists_mem_mvpFiber_extendPref_eq h π β.2
    apply Subtype.ext
    funext x
    dsimp only
    have hx := congrFun hext.symm x
    by_cases hxn : x.1 < n
    · rw [extendPrefIncreasingTail_of_lt h _ hxn]
      exact Fin.ext rfl
    · rw [extendPrefIncreasingTail_of_ge h _ (Nat.not_lt.mp hxn)]
      rw [hx, extendPrefIncreasingTail_of_ge h _ (Nat.not_lt.mp hxn)]

/-- Forward action of `mvpFiberExtendIncreasingTailEquiv`. -/
@[simp] theorem coe_mvpFiberExtendIncreasingTailEquiv_apply {n m : ℕ} (h : n ≤ m)
    (π : Equiv.Perm (Fin n)) (α : {α : Fin n → Fin n // α ∈ mvpFiber π}) :
    (mvpFiberExtendIncreasingTailEquiv h π α : Fin m → Fin m) =
      extendPrefIncreasingTail h α.1 := by
  rfl

/-- Inverse action of `mvpFiberExtendIncreasingTailEquiv` evaluated via `Fin.castLE h`. -/
@[simp] theorem castLE_mvpFiberExtendIncreasingTailEquiv_symm_apply {n m : ℕ} (h : n ≤ m)
    (π : Equiv.Perm (Fin n))
    (β : {β : Fin m → Fin m // β ∈ mvpFiber (extendIncreasingTail h π)}) (c : Fin n) :
    Fin.castLE h (((mvpFiberExtendIncreasingTailEquiv h π).symm β : Fin n → Fin n) c) =
      β.1 (Fin.castLE h c) := by
  exact Fin.ext rfl

/-- Appending an increasing fixed tail preserves the MVP outcome fiber cardinality:
$|\mathcal{O}_{\mathrm{MVP}_m}^{-1}(\pi (n + 1) \cdots m)| =
  |\mathcal{O}_{\mathrm{MVP}_n}^{-1}(\pi)|$. -/
theorem card_mvpFiber_extendIncreasingTail {n m : ℕ} (h : n ≤ m) (π : Equiv.Perm (Fin n)) :
    (mvpFiber (extendIncreasingTail h π)).card = (mvpFiber π).card := by
  rw [← Fintype.card_coe (mvpFiber (extendIncreasingTail h π)),
    ← Fintype.card_coe (mvpFiber π)]
  exact (Fintype.card_congr (mvpFiberExtendIncreasingTailEquiv h π)).symm

/-- Explicit bijection between the MVP outcome fiber of the longest permutation
$w_0 \in \mathfrak{S}_n$ extended by an increasing tail to $\mathfrak{S}_m$ (`h : n ≤ m`) and the
type `MotzkinPath n` of Motzkin paths of length `n`. -/
def mvpFiberExtendIncreasingTailRevPermEquivMotzkinPath {n m : ℕ} (h : n ≤ m) :
    {β : Fin m → Fin m //
      β ∈ mvpFiber (extendIncreasingTail h (Fin.revPerm : Equiv.Perm (Fin n)))} ≃
      MotzkinPath n :=
  (mvpFiberExtendIncreasingTailEquiv h (Fin.revPerm : Equiv.Perm (Fin n))).symm.trans
    (mvpFiberRevPermEquivMotzkinPath n)

/-- If $\pi' = w_0 (n + 1)(n + 2) \cdots m \in \mathfrak{S}_m$ (`h : n ≤ m`) extends the longest
word $w_0 \in \mathfrak{S}_n$ by an increasing tail, then $|\mathcal{O}_{\mathrm{MVP}_m}^{-1}(\pi')|
= |\mathcal{M}_n|$. -/
theorem card_mvpFiber_extendIncreasingTail_revPerm_eq_card_motzkinPath {n m : ℕ} (h : n ≤ m) :
    (mvpFiber (extendIncreasingTail h (Fin.revPerm : Equiv.Perm (Fin n)))).card =
      Fintype.card (MotzkinPath n) := by
  rw [card_mvpFiber_extendIncreasingTail, card_mvpFiber_revPerm_eq_card_motzkinPath]

/-- If $\pi' = w_0 (n + 1)(n + 2) \cdots m \in \mathfrak{S}_m$ (`h : n ≤ m`) extends the longest
word $w_0 \in \mathfrak{S}_n$ by an increasing tail, then the fiber cardinality
$|\mathcal{O}_{\mathrm{MVP}_m}^{-1}(\pi')|$ equals the `n`th Motzkin number `Nat.motzkin n`. -/
theorem card_mvpFiber_extendIncreasingTail_revPerm {n m : ℕ} (h : n ≤ m) :
    (mvpFiber (extendIncreasingTail h (Fin.revPerm : Equiv.Perm (Fin n)))).card =
      Nat.motzkin n := by
  rw [card_mvpFiber_extendIncreasingTail, card_mvpFiber_revPerm]

end Papers.arxiv_2207_13041
