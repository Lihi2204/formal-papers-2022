module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Devulapalli, Eddie Schoute, Aniruddha
   Bapat, Andrew M. Childs, Alexey V. Gorshkov, "Quantum Routing with Teleportation",
   arXiv:2204.04185, https://arxiv.org/abs/2204.04185, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033313. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04185.CompleteAndBoxProd

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd-Even Transposition Sort on Paths and `d`-Dimensional Grids (Section 6.2)

Formalizes the grid-graph results of Section 6.2 (`main.tex` L750–762) of *Quantum Routing with
Teleportation* (`arXiv:2204.04185`):
- **Odd-even transposition sort on `pathGraph n`**: `rt_swap(P_n) ≤ n` with zero ancillas via
  Habermann's 0–1 sorting principle (`swapRoutingTime_pathGraph_le`).
- **`d`-dimensional grids `P_n^{□ d}` (`gridGraph n d`)**:
  - `rt_swap(P_n^{□ d}) ≤ (2d - 1) n` by iterating `worstSwapRoutingTime_boxProd_le`,
  - hyperplane cut expansion `c(P_n^{□ d}) ≤ 2 / n` for even `n ≥ 2` and sharp `2 / (n - 1)` for
    odd `n ≥ 3`, with an explicit counterexample on `P_3` (`c(P_3) = 1 > 2 / 3`),
  - LOCC lower bounds `n - 1 ≤ rt_LOCC` (even `n`) and `n - 2 ≤ rt_LOCC` (odd `n`), and
  - constant teleportation advantage `adv(P_n^{□ d}) ≤ 6 d` for fixed `d`.

## Main results

* `Papers.arxiv_2204_04185.swapRoutingTime_pathGraph_le`: `rt_swap(P_n, π) ≤ n` (`a = 0`).
* `Papers.arxiv_2204_04185.worstSwapRoutingTime_gridGraph_le`: `rt_swap(P_n^{□ d}) ≤ (2d - 1)n`.
* `Papers.arxiv_2204_04185.vertexExpansion_gridGraph_le_even`: `c(P_n^{□ d}) ≤ 2 / n` (even `n`).
* `Papers.arxiv_2204_04185.vertexExpansion_gridGraph_le_odd`: `c(P_n^{□ d}) ≤ 2 / (n - 1)` (odd).
* `Papers.arxiv_2204_04185.gridGraph_odd_expansion_counterexample`: `c(P_3) = 1 > 2 / 3`.
* `Papers.arxiv_2204_04185.worstLOCCRoutingTime_gridGraph_ge_even`: `n - 1 ≤ rt_LOCC` (even `n`).
* `Papers.arxiv_2204_04185.worstLOCCRoutingTime_gridGraph_ge_odd`: `n - 2 ≤ rt_LOCC` (odd `n`).
* `Papers.arxiv_2204_04185.teleAdvantage_gridGraph_le`: `adv(P_n^{□ d}) ≤ 6 d`.
-/

public section

namespace Papers.arxiv_2204_04185

open SimpleGraph

/-! ### 1. Odd-Even Transposition Sort on `pathGraph n` (`rt_swap(P_n) ≤ n`) -/

section OddEvenSort

/-- One odd-even compare-swap permutation on `Fin n` at step parity `t % 2` for array `arr`. -/
private def oeStepFun (n t : ℕ) (arr : Fin n → ℕ) (i : Fin n) : Fin n :=
  if h1 : i.1 % 2 = t % 2 ∧ i.1 + 1 < n then
    if arr ⟨i.1 + 1, h1.2⟩ < arr i then ⟨i.1 + 1, h1.2⟩ else i
  else if h2 : 0 < i.1 ∧ (i.1 - 1) % 2 = t % 2 then
    if arr i < arr ⟨i.1 - 1, by omega⟩ then ⟨i.1 - 1, by omega⟩ else i
  else i

private theorem oeStepFun_involutive (n t : ℕ) (arr : Fin n → ℕ) :
    Function.Involutive (oeStepFun n t arr) := by
  intro i
  dsimp only [oeStepFun]
  by_cases h1 : i.1 % 2 = t % 2 ∧ i.1 + 1 < n
  · simp only [h1, and_self, ↓reduceDIte]
    by_cases hlt : arr ⟨i.1 + 1, h1.2⟩ < arr i
    · simp only [hlt, ↓reduceIte]
      have hnot1 : ¬((i.1 + 1) % 2 = t % 2 ∧ i.1 + 1 + 1 < n) := by rintro ⟨hp, _⟩; omega
      have hy2 : 0 < i.1 + 1 ∧ (i.1 + 1 - 1) % 2 = t % 2 := ⟨by omega, by simpa using h1.1⟩
      simp only [hnot1, hy2, and_self, ↓reduceDIte]
      have heq : (⟨i.1 + 1 - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp)
      rw [heq]
      simp only [hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte, h1, and_self, ↓reduceDIte]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : 0 < i.1 ∧ (i.1 - 1) % 2 = t % 2
    · simp only [h2, and_self, ↓reduceDIte]
      by_cases hlt : arr i < arr ⟨i.1 - 1, by omega⟩
      · simp only [hlt, ↓reduceIte]
        have hy1 : (i.1 - 1) % 2 = t % 2 ∧ i.1 - 1 + 1 < n := ⟨h2.2, by omega⟩
        simp only [hy1, and_self, ↓reduceDIte]
        have heq : (⟨i.1 - 1 + 1, hy1.2⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        rw [heq]
        simp only [hlt, ↓reduceIte]
      · simp only [hlt, ↓reduceIte, h1, h2, and_self, ↓reduceDIte]
    · simp only [h2, ↓reduceDIte, h1]

private def oeLayer (n t : ℕ) (arr : Fin n → ℕ) : SwapLayer (pathGraph n) where
  perm := (oeStepFun_involutive n t arr).toPerm (oeStepFun n t arr)
  involutive := oeStepFun_involutive n t arr
  adj_of_ne i hne := by
    change oeStepFun n t arr i ≠ i at hne
    change (pathGraph n).Adj i (oeStepFun n t arr i)
    dsimp only [oeStepFun] at hne ⊢
    by_cases h1 : i.1 % 2 = t % 2 ∧ i.1 + 1 < n
    · simp only [h1, and_self, ↓reduceDIte] at hne ⊢
      by_cases hlt : arr ⟨i.1 + 1, h1.2⟩ < arr i
      · simp only [hlt, ↓reduceIte]
        exact pathGraph_adj.mpr (Or.inl rfl)
      · simp only [hlt, ↓reduceIte] at hne
        exact (hne rfl).elim
    · simp only [h1, ↓reduceDIte] at hne ⊢
      by_cases h2 : 0 < i.1 ∧ (i.1 - 1) % 2 = t % 2
      · simp only [h2, and_self, ↓reduceDIte] at hne ⊢
        by_cases hlt : arr i < arr ⟨i.1 - 1, by omega⟩
        · simp only [hlt, ↓reduceIte]
          exact pathGraph_adj.mpr (Or.inr (by dsimp; omega))
        · simp only [hlt, ↓reduceIte] at hne
          exact (hne rfl).elim
      · simp only [h2, ↓reduceDIte] at hne
        exact (hne rfl).elim

/-- One odd-even compare-swap update on a Boolean array (`false < true`). -/
private def oeBoolStep (n t : ℕ) (v : Fin n → Bool) (i : Fin n) : Bool :=
  if h1 : i.1 % 2 = t % 2 ∧ i.1 + 1 < n then
    v i && v ⟨i.1 + 1, h1.2⟩
  else if h2 : 0 < i.1 ∧ (i.1 - 1) % 2 = t % 2 then
    v ⟨i.1 - 1, by omega⟩ || v i
  else v i

/-- Thresholding a numeric odd-even step by `θ ≤ ·` commutes with `oeBoolStep`. -/
private theorem oeStepFun_threshold (n t θ : ℕ) (arr : Fin n → ℕ) (i : Fin n) :
    decide (θ ≤ arr (oeStepFun n t arr i)) =
      oeBoolStep n t (fun j ↦ decide (θ ≤ arr j)) i := by
  dsimp only [oeStepFun, oeBoolStep]
  by_cases hp1 : i.1 % 2 = t % 2 ∧ i.1 + 1 < n
  · simp only [hp1, and_self, ↓reduceDIte]
    by_cases hlt : arr ⟨i.1 + 1, hp1.2⟩ < arr i
    · simp only [hlt, ↓reduceIte]
      by_cases h1 : θ ≤ arr ⟨i.1 + 1, hp1.2⟩
      · have h2 : θ ≤ arr i := by omega
        simp [h1, h2]
      · simp [h1]
    · simp only [hlt, ↓reduceIte]
      by_cases h1 : θ ≤ arr i
      · have h2 : θ ≤ arr ⟨i.1 + 1, hp1.2⟩ := by omega
        simp [h1, h2]
      · simp [h1]
  · simp only [hp1, ↓reduceDIte]
    by_cases hp2 : 0 < i.1 ∧ (i.1 - 1) % 2 = t % 2
    · simp only [hp2, and_self, ↓reduceDIte]
      by_cases hlt : arr i < arr ⟨i.1 - 1, by omega⟩
      · simp only [hlt, ↓reduceIte]
        by_cases h1 : θ ≤ arr ⟨i.1 - 1, by omega⟩
        · simp [h1]
        · have h2 : ¬(θ ≤ arr i) := by omega
          simp [h1, h2]
      · simp only [hlt, ↓reduceIte]
        by_cases h1 : θ ≤ arr i
        · simp [h1]
        · have h2 : ¬(θ ≤ arr ⟨i.1 - 1, by omega⟩) := by omega
          simp [h1, h2]
    · simp only [hp2, ↓reduceDIte]

/-- Prefix count of `false`s in `v : Fin n → Bool` up to index `b` (`< b`). -/
private def countFalsePrefix {n : ℕ} (v : Fin n → Bool) (b : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ i.1 < b ∧ v i = false).card

private theorem countFalsePrefix_succ {n : ℕ} (w : Fin n → Bool) (x : ℕ) (hx : x < n) :
    countFalsePrefix w (x + 1) =
      countFalsePrefix w x + (if w ⟨x, hx⟩ = false then 1 else 0) := by
  unfold countFalsePrefix
  cases hv : w ⟨x, hx⟩
  · simp only [↓reduceIte]
    have heq : (Finset.univ.filter fun i : Fin n ↦ i.1 < x + 1 ∧ w i = false) =
        insert ⟨x, hx⟩ (Finset.univ.filter fun i : Fin n ↦ i.1 < x ∧ w i = false) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · intro ⟨hlt, hwi⟩
        by_cases hlt' : i.1 < x
        · exact Or.inr ⟨hlt', hwi⟩
        · exact Or.inl (by omega)
      · rintro (hix | ⟨hlt, hwi⟩)
        · have heqi : i = ⟨x, hx⟩ := Fin.ext hix
          rw [heqi]; exact ⟨by dsimp; omega, hv⟩
        · exact ⟨by omega, hwi⟩
    rw [heq, Finset.card_insert_of_notMem]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h; exact lt_irrefl x h.1
  · simp only [Bool.true_eq_false, ↓reduceIte, add_zero]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hlt, hwi⟩
      have hne : i.1 ≠ x := fun h ↦ Bool.false_ne_true.symm (hv.symm.trans (by
        rwa [show (⟨x, hx⟩ : Fin n) = i from Fin.ext h.symm]))
      exact ⟨by omega, hwi⟩
    · intro ⟨hlt, hwi⟩; exact ⟨by omega, hwi⟩

private theorem countFalsePrefix_oeBoolStep_ge {n : ℕ} (t : ℕ) (v : Fin n → Bool) (b : ℕ) :
    countFalsePrefix v b ≤ countFalsePrefix (oeBoolStep n t v) b := by
  classical
  -- Pair indices `(j, j + 1)` with `j % 2 = t % 2`: each pair either lies inside `< b`
  -- (preserving its false count), outside `≥ b`, or straddles `(b - 1, b)`.
  let pairInv (i : Fin n) : Fin n :=
    if h1 : i.1 % 2 = t % 2 ∧ i.1 + 1 < n then ⟨i.1 + 1, h1.2⟩
    else if h2 : 0 < i.1 ∧ (i.1 - 1) % 2 = t % 2 then ⟨i.1 - 1, by omega⟩
    else i
  have hswap_step : ∀ j : Fin n, j.1 % 2 = t % 2 → ∀ hlt : j.1 + 1 < n,
      ((if v j = false then 1 else 0) + (if v ⟨j.1 + 1, hlt⟩ = false then 1 else 0)) =
      ((if oeBoolStep n t v j = false then 1 else 0) +
        (if oeBoolStep n t v ⟨j.1 + 1, hlt⟩ = false then 1 else 0)) := by
    intro j hj hlt
    have h1 : oeBoolStep n t v j = (v j && v ⟨j.1 + 1, hlt⟩) := by
      dsimp only [oeBoolStep]; simp only [hj, hlt, and_self, ↓reduceDIte]
    have h2 : oeBoolStep n t v ⟨j.1 + 1, hlt⟩ = (v j || v ⟨j.1 + 1, hlt⟩) := by
      dsimp only [oeBoolStep]
      have hn : ¬((j.1 + 1) % 2 = t % 2 ∧ j.1 + 1 + 1 < n) := by rintro ⟨h, _⟩; omega
      have hy : 0 < j.1 + 1 ∧ (j.1 + 1 - 1) % 2 = t % 2 := ⟨by omega, by simpa using hj⟩
      simp only [hn, hy, and_self, ↓reduceDIte]
      have heq : (⟨j.1 + 1 - 1, by omega⟩ : Fin n) = j := Fin.ext (by simp)
      rw [heq]
    rw [h1, h2]
    cases v j <;> cases v ⟨j.1 + 1, hlt⟩ <;> rfl
  -- Prove by induction on `b`
  induction b with
  | zero => simp [countFalsePrefix]
  | succ b ih =>
    by_cases hbn : b < n
    · by_cases hpair : b % 2 = t % 2 ∧ b + 1 < n
      · -- `b` is the left endpoint of `(b, b + 1)`: `oeBoolStep v b = v b && v (b + 1) ≤ v b`
        have hinc1 := countFalsePrefix_succ v b hbn
        have hinc2 := countFalsePrefix_succ (oeBoolStep n t v) b hbn
        have hbit : (if v ⟨b, hbn⟩ = false then 1 else 0) ≤
            (if oeBoolStep n t v ⟨b, hbn⟩ = false then 1 else 0) := by
          dsimp only [oeBoolStep]
          simp only [hpair, and_self, ↓reduceDIte]
          cases v ⟨b, hbn⟩ <;> cases v ⟨b + 1, hpair.2⟩ <;> decide
        omega
      · -- `b` is either the right endpoint of `(b - 1, b)` or unpaired: the whole prefix `< b + 1`
        -- is closed under `oeBoolStep` pairing, so the count of `false`s is EXACTLY preserved!
        have hclosed : ∀ i : Fin n, i.1 < b + 1 → (pairInv i).1 < b + 1 := by
          intro i hi
          dsimp only [pairInv]
          by_cases h1 : i.1 % 2 = t % 2 ∧ i.1 + 1 < n
          · simp only [h1, and_self, ↓reduceDIte]
            by_cases hib : i.1 = b
            · exfalso; exact hpair ⟨hib ▸ h1.1, hib ▸ h1.2⟩
            · omega
          · simp only [h1, ↓reduceDIte]
            split_ifs
            · dsimp; omega
            · omega
        -- Sum indicator `1_{v i = false}` over `i < b + 1` equals same for `oeBoolStep`
        have heq_sum : ∀ w : Fin n → Bool,
            countFalsePrefix w (b + 1) =
              ∑ i : Fin n, if i.1 < b + 1 then (if w i = false then 1 else 0) else 0 := by
          intro w; unfold countFalsePrefix
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp_all
        rw [heq_sum v, heq_sum (oeBoolStep n t v)]
        -- Double-sum via `pairInv` involution: `2 * ∑ f(i) = ∑ (f(i) + f(pairInv i))`
        have hpinv : Function.Involutive pairInv := by
          intro i; dsimp only [pairInv]
          by_cases h1 : i.1 % 2 = t % 2 ∧ i.1 + 1 < n
          · simp only [h1, and_self, ↓reduceDIte]
            have hn : ¬((i.1 + 1) % 2 = t % 2 ∧ i.1 + 1 + 1 < n) := by rintro ⟨h, _⟩; omega
            have hy : 0 < i.1 + 1 ∧ (i.1 + 1 - 1) % 2 = t % 2 := ⟨by omega, by simpa using h1.1⟩
            simp only [hn, hy, and_self, ↓reduceDIte]; exact Fin.ext (by simp)
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : 0 < i.1 ∧ (i.1 - 1) % 2 = t % 2
            · simp only [h2, and_self, ↓reduceDIte]
              have hy : (i.1 - 1) % 2 = t % 2 ∧ i.1 - 1 + 1 < n := ⟨h2.2, by omega⟩
              simp only [hy, and_self, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
            · simp only [h2, ↓reduceDIte, h1]
        have hdouble : ∀ w : Fin n → Bool,
            2 * (∑ i : Fin n, if i.1 < b + 1 then (if w i = false then 1 else 0) else 0) =
              ∑ i : Fin n, ((if i.1 < b + 1 then (if w i = false then 1 else 0) else 0) +
                (if (pairInv i).1 < b + 1 then
                  (if w (pairInv i) = false then 1 else 0) else 0)) := by
          intro w
          rw [two_mul, Finset.sum_add_distrib]
          congr 1
          exact (Equiv.sum_comp (hpinv.toPerm pairInv) _).symm
        suffices heq :
            ∑ i : Fin n, ((if i.1 < b + 1 then (if v i = false then 1 else 0) else 0) +
              (if (pairInv i).1 < b + 1 then
                (if v (pairInv i) = false then 1 else 0) else 0)) =
            ∑ i : Fin n,
              ((if i.1 < b + 1 then (if oeBoolStep n t v i = false then 1 else 0) else 0) +
              (if (pairInv i).1 < b + 1 then
                (if oeBoolStep n t v (pairInv i) = false then 1 else 0) else 0)) by
          have h1 := hdouble v
          have h2 := hdouble (oeBoolStep n t v)
          omega
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i.1 < b + 1
        · have hpi := hclosed i hi
          simp only [hi, hpi, ↓reduceIte]
          dsimp only [pairInv]
          by_cases h1 : i.1 % 2 = t % 2 ∧ i.1 + 1 < n
          · simp only [h1, and_self, ↓reduceDIte]
            exact hswap_step i h1.1 h1.2
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : 0 < i.1 ∧ (i.1 - 1) % 2 = t % 2
            · simp only [h2, and_self, ↓reduceDIte]
              have hsw := hswap_step ⟨i.1 - 1, by omega⟩ h2.2 (by dsimp; omega)
              have heqi : (⟨(⟨i.1 - 1, by omega⟩ : Fin n).1 + 1, by dsimp; omega⟩ : Fin n) = i :=
                Fin.ext (by dsimp; omega)
              rw [heqi] at hsw; omega
            · simp only [h2, ↓reduceDIte]
              have hfix : oeBoolStep n t v i = v i := by
                dsimp only [oeBoolStep]; simp only [h1, h2, ↓reduceDIte]
              rw [hfix]
        · have hpi : ¬((pairInv i).1 < b + 1) := fun h ↦ by
            have := hclosed (pairInv i) h; rw [hpinv i] at this; exact hi this
          simp [hi, hpi]
    · have heq : ∀ w : Fin n → Bool, countFalsePrefix w (b + 1) = countFalsePrefix w b := by
        intro w; unfold countFalsePrefix; congr 1; ext i; simp only [Finset.mem_filter,
          Finset.mem_univ, true_and]
        have := i.isLt; constructor <;> intro ⟨_, h⟩ <;> exact ⟨by omega, h⟩
      rw [heq v, heq (oeBoolStep n t v)]; exact ih

private theorem countFalsePrefix_oeBoolStep_total {n : ℕ} (t : ℕ) (v : Fin n → Bool) :
    countFalsePrefix (oeBoolStep n t v) n = countFalsePrefix v n := by
  have hle1 := countFalsePrefix_oeBoolStep_ge t v n
  have hle2 : countFalsePrefix (oeBoolStep n t v) n ≤ countFalsePrefix v n := by
    have hpair : ∀ j : Fin n, j.1 % 2 = t % 2 → ∀ hlt : j.1 + 1 < n,
        ((if v j = false then 1 else 0) + (if v ⟨j.1 + 1, hlt⟩ = false then 1 else 0)) =
        ((if oeBoolStep n t v j = false then 1 else 0) +
          (if oeBoolStep n t v ⟨j.1 + 1, hlt⟩ = false then 1 else 0)) := by
      intro j hj hlt
      have h1 : oeBoolStep n t v j = (v j && v ⟨j.1 + 1, hlt⟩) := by
        dsimp only [oeBoolStep]; simp only [hj, hlt, and_self, ↓reduceDIte]
      have h2 : oeBoolStep n t v ⟨j.1 + 1, hlt⟩ = (v j || v ⟨j.1 + 1, hlt⟩) := by
        dsimp only [oeBoolStep]
        have hn : ¬((j.1 + 1) % 2 = t % 2 ∧ j.1 + 1 + 1 < n) := by rintro ⟨h, _⟩; omega
        have hy : 0 < j.1 + 1 ∧ (j.1 + 1 - 1) % 2 = t % 2 := ⟨by omega, by simpa using hj⟩
        simp only [hn, hy, and_self, ↓reduceDIte]
        have heq : (⟨j.1 + 1 - 1, by omega⟩ : Fin n) = j := Fin.ext (by simp)
        rw [heq]
      rw [h1, h2]; cases v j <;> cases v ⟨j.1 + 1, hlt⟩ <;> rfl
    let pairInv (i : Fin n) : Fin n :=
      if h1 : i.1 % 2 = t % 2 ∧ i.1 + 1 < n then ⟨i.1 + 1, h1.2⟩
      else if h2 : 0 < i.1 ∧ (i.1 - 1) % 2 = t % 2 then ⟨i.1 - 1, by omega⟩
      else i
    have hpinv : Function.Involutive pairInv := by
      intro i; dsimp only [pairInv]
      by_cases h1 : i.1 % 2 = t % 2 ∧ i.1 + 1 < n
      · simp only [h1, and_self, ↓reduceDIte]
        have hn : ¬((i.1 + 1) % 2 = t % 2 ∧ i.1 + 1 + 1 < n) := by rintro ⟨h, _⟩; omega
        have hy : 0 < i.1 + 1 ∧ (i.1 + 1 - 1) % 2 = t % 2 := ⟨by omega, by simpa using h1.1⟩
        simp only [hn, hy, and_self, ↓reduceDIte]; exact Fin.ext (by simp)
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : 0 < i.1 ∧ (i.1 - 1) % 2 = t % 2
        · simp only [h2, and_self, ↓reduceDIte]
          have hy : (i.1 - 1) % 2 = t % 2 ∧ i.1 - 1 + 1 < n := ⟨h2.2, by omega⟩
          simp only [hy, and_self, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
        · simp only [h2, ↓reduceDIte, h1]
    have hsum : ∀ w : Fin n → Bool,
        2 * countFalsePrefix w n =
          ∑ i : Fin n, ((if w i = false then 1 else 0) +
            (if w (pairInv i) = false then 1 else 0)) := by
      intro w
      have hc : countFalsePrefix w n = ∑ i : Fin n, if w i = false then 1 else 0 := by
        unfold countFalsePrefix
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
      rw [hc, two_mul, Finset.sum_add_distrib]
      congr 1; exact (Equiv.sum_comp (hpinv.toPerm pairInv) _).symm
    have h1 := hsum v
    have h2 := hsum (oeBoolStep n t v)
    have h3 : (∑ i : Fin n, ((if v i = false then 1 else 0) +
        (if v (pairInv i) = false then 1 else 0))) =
      ∑ i : Fin n, ((if oeBoolStep n t v i = false then 1 else 0) +
        (if oeBoolStep n t v (pairInv i) = false then 1 else 0)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [pairInv]
      by_cases h1 : i.1 % 2 = t % 2 ∧ i.1 + 1 < n
      · simp only [h1, and_self, ↓reduceDIte]; exact hpair i h1.1 h1.2
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : 0 < i.1 ∧ (i.1 - 1) % 2 = t % 2
        · simp only [h2, and_self, ↓reduceDIte]
          have hsw := hpair ⟨i.1 - 1, by omega⟩ h2.2 (by dsimp; omega)
          have heqi : (⟨(⟨i.1 - 1, by omega⟩ : Fin n).1 + 1, by dsimp; omega⟩ : Fin n) = i :=
            Fin.ext (by dsimp; omega)
          rw [heqi] at hsw; omega
        · simp only [h2, ↓reduceDIte]
          have hfix : oeBoolStep n t v i = v i := by
            dsimp only [oeBoolStep]; simp only [h1, h2, ↓reduceDIte]
          rw [hfix]
    omega
  exact le_antisymm hle2 hle1

/-- Key Habermann 0–1 sorting lemma: running `n` alternating odd-even compare-swap steps on any
Boolean array `v₀ : Fin n → Bool` moves all `m` occurrences of `false` into `{0, ..., m - 1}`. -/
private theorem oeBoolStep_sorts {n : ℕ} (v₀ : Fin n → Bool) :
    let v : ℕ → Fin n → Bool := fun t ↦ Nat.rec v₀ (fun s cur ↦ oeBoolStep n s cur) t
    let m : ℕ := countFalsePrefix v₀ n
    countFalsePrefix (v n) m = m := by
  intro v m
  have hm_eq : ∀ t : ℕ, countFalsePrefix (v t) n = m := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => exact (countFalsePrefix_oeBoolStep_total t (v t)).trans ih
  have hm_le : m ≤ n := by
    dsimp only [m, countFalsePrefix]
    exact (Finset.card_le_univ _).trans (by simp)
  -- For each `t` and `k < m`, let `pos t k` be the `k`-th smallest `false` position in `v t`
  have hpos_ex : ∀ t (k : ℕ), k < m → ∃ x : ℕ, x < n ∧ k + 1 ≤ countFalsePrefix (v t) (x + 1) := by
    intro t k hk
    by_cases hn : n = 0
    · omega
    · refine ⟨n - 1, by omega, ?_⟩
      have : n - 1 + 1 = n := by omega
      rw [this, hm_eq t]; omega
  let pos (t k : ℕ) (hk : k < m) : ℕ := Nat.find (hpos_ex t k hk)
  have hpos_spec : ∀ t k (hk : k < m),
      pos t k hk < n ∧
      k + 1 ≤ countFalsePrefix (v t) (pos t k hk + 1) ∧
      (∀ x < pos t k hk, countFalsePrefix (v t) (x + 1) ≤ k) := fun t k hk ↦ by
    have hs := Nat.find_spec (hpos_ex t k hk)
    refine ⟨hs.1, hs.2, fun x hx ↦ ?_⟩
    have hmin := Nat.find_min (hpos_ex t k hk) hx
    push Not at hmin
    have hx_lt : x < n := lt_trans hx hs.1
    have := hmin hx_lt
    omega
  have hpos_val : ∀ t k (hk : k < m),
      v t ⟨pos t k hk, (hpos_spec t k hk).1⟩ = false ∧
      countFalsePrefix (v t) (pos t k hk) = k ∧
      countFalsePrefix (v t) (pos t k hk + 1) = k + 1 := by
    intro t k hk
    have hs := hpos_spec t k hk
    have hprev : countFalsePrefix (v t) (pos t k hk) ≤ k := by
      by_cases h0 : pos t k hk = 0
      · rw [h0]; simp [countFalsePrefix]
      · have hlt := hs.2.2 (pos t k hk - 1) (by omega)
        rwa [show pos t k hk - 1 + 1 = pos t k hk by omega] at hlt
    have hstep := countFalsePrefix_succ (v t) (pos t k hk) hs.1
    cases hf : v t ⟨pos t k hk, hs.1⟩
    · simp only [hf, ↓reduceIte] at hstep
      exact ⟨rfl, by omega, by omega⟩
    · simp only [hf, Bool.true_eq_false, ↓reduceIte, add_zero] at hstep; omega
  have hpos_ge_k : ∀ t k (hk : k < m), k ≤ pos t k hk := by
    intro t k hk
    have h1 := (hpos_val t k hk).2.1
    have h2 : countFalsePrefix (v t) (pos t k hk) ≤ pos t k hk := by
      unfold countFalsePrefix
      have hsub : (Finset.univ.filter fun i : Fin n ↦ i.1 < pos t k hk ∧ v t i = false) ⊆
          (Finset.range (pos t k hk)).attach.image fun j ↦
            ⟨j.1, by have := Finset.mem_range.mp j.2; have := (hpos_spec t k hk).1; omega⟩ := by
        intro i hi
        have hlt := (Finset.mem_filter.mp hi).2.1
        exact Finset.mem_image.mpr ⟨⟨i.1, Finset.mem_range.mpr hlt⟩, Finset.mem_attach _ _,
          Fin.ext rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    omega
  have hpos_le_init : ∀ k (hk : k < m), pos 0 k hk ≤ n - m + k := by
    intro k hk
    have h1 := (hpos_val 0 k hk).2.1
    have hrem : m - k ≤ n - pos 0 k hk := by
      have htot := hm_eq 0
      have hsub : (Finset.univ.filter fun i : Fin n ↦ i.1 < n ∧ v 0 i = false) \
          (Finset.univ.filter fun i : Fin n ↦ i.1 < pos 0 k hk ∧ v 0 i = false) ⊆
          Finset.univ.filter fun i : Fin n ↦ pos 0 k hk ≤ i.1 := by
        intro i hi
        rcases Finset.mem_sdiff.mp hi with ⟨h1', h2'⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hlt; push Not at hlt
        exact h2' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, (Finset.mem_filter.mp h1').2.2⟩)
      have hsub_card : (Finset.univ.filter fun i : Fin n ↦ pos 0 k hk ≤ i.1).card ≤
          n - pos 0 k hk := by
        have himg : (Finset.univ.filter fun i : Fin n ↦ pos 0 k hk ≤ i.1) ⊆
            (Finset.range (n - pos 0 k hk)).attach.image fun j ↦
              ⟨pos 0 k hk + j.1, by have := Finset.mem_range.mp j.2; omega⟩ := by
          intro i hi
          have hge := (Finset.mem_filter.mp hi).2
          exact Finset.mem_image.mpr
            ⟨⟨i.1 - pos 0 k hk, Finset.mem_range.mpr (by have := i.isLt; omega)⟩,
              Finset.mem_attach _ _, Fin.ext (by dsimp; omega)⟩
        exact (Finset.card_le_card himg).trans (Finset.card_image_le.trans (by simp))
      have hle_diff : countFalsePrefix (v 0) n - countFalsePrefix (v 0) (pos 0 k hk) ≤
          ((Finset.univ.filter fun i : Fin n ↦ i.1 < n ∧ v 0 i = false) \
            (Finset.univ.filter fun i : Fin n ↦ i.1 < pos 0 k hk ∧ v 0 i = false)).card :=
        Finset.le_card_sdiff _ _
      have := (hle_diff.trans (Finset.card_le_card hsub)).trans hsub_card
      omega
    omega
  have hpos_mono : ∀ t k (hk : k < m), pos (t + 1) k hk ≤ pos t k hk := by
    intro t k hk
    have hge := countFalsePrefix_oeBoolStep_ge t (v t) (pos t k hk + 1)
    have h1 := (hpos_spec t k hk).2.1
    exact Nat.find_min' (hpos_ex (t + 1) k hk) ⟨(hpos_spec t k hk).1, h1.trans hge⟩
  -- Main Habermann parity invariant by induction on `t`
  have hinv : ∀ t k (hk : k < m),
      pos t k hk = k ∨
      pos t k hk + (if pos t k hk % 2 = t % 2 then 1 else 0) + t ≤ n - m + 1 + 2 * k := by
    intro t
    induction t with
    | zero =>
      intro k hk
      right
      have h0 := hpos_le_init k hk
      split_ifs <;> omega
    | succ t ih =>
      intro k hk
      by_cases hdone : pos (t + 1) k hk = k
      · exact Or.inl hdone
      · right
        have hmono := hpos_mono t k hk
        have hge_k := hpos_ge_k (t + 1) k hk
        set x := pos t k hk
        set y := pos (t + 1) k hk
        have hx_gt : k < x := by omega
        have hx_inv : x + (if x % 2 = t % 2 then 1 else 0) + t ≤ n - m + 1 + 2 * k :=
          (ih k hk).resolve_left (by omega)
        by_cases hpar : x % 2 = t % 2
        · simp only [hpar, ↓reduceIte] at hx_inv
          by_cases hyx : y = x
          · have hpar' : y % 2 ≠ (t + 1) % 2 := by omega
            simp only [hpar', ↓reduceIte]; omega
          · split_ifs <;> omega
        · simp only [hpar, ↓reduceIte, add_zero] at hx_inv
          have hx_pos : 0 < x := by omega
          have hx_lt := (hpos_spec t k hk).1
          by_cases hprev_true : v t ⟨x - 1, by omega⟩ = true
          · -- Pair `(x - 1, x)` swaps `false` into `x - 1`, so `y ≤ x - 1`!
            have hcnt_x : k + 1 ≤ countFalsePrefix (v (t + 1)) x := by
              have hstep_b := countFalsePrefix_succ (v (t + 1)) (x - 1) (by omega)
              have h1 : countFalsePrefix (v t) (x - 1) ≤
                  countFalsePrefix (v (t + 1)) (x - 1) :=
                countFalsePrefix_oeBoolStep_ge t (v t) (x - 1)
              have hcnt_prev : countFalsePrefix (v t) (x - 1) = k := by
                have hs1 := countFalsePrefix_succ (v t) (x - 1) (by omega)
                have hvx : countFalsePrefix (v t) x = k := (hpos_val t k hk).2.1
                rw [show x - 1 + 1 = x by omega] at hs1
                simp only [hprev_true, Bool.true_eq_false, ↓reduceIte, add_zero] at hs1
                omega
              have hbit : v (t + 1) ⟨x - 1, by omega⟩ = false := by
                change oeBoolStep n t (v t) ⟨x - 1, by omega⟩ = false
                dsimp only [oeBoolStep]
                have hcond : (x - 1) % 2 = t % 2 ∧ x - 1 + 1 < n := ⟨by omega, by omega⟩
                simp only [hcond, and_self, ↓reduceDIte]
                have hxeq : (⟨x - 1 + 1, hcond.2⟩ : Fin n) = ⟨x, hx_lt⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hxeq, (hpos_val t k hk).1]
                simp
              rw [show x - 1 + 1 = x by omega] at hstep_b
              simp only [hbit, ↓reduceIte] at hstep_b
              omega
            have hy_le : y ≤ x - 1 :=
              Nat.find_min' (m := x - 1) (hpos_ex (t + 1) k hk)
                ⟨by omega, by rwa [show x - 1 + 1 = x by omega]⟩
            by_cases hyx1 : y = x - 1
            · have hpar' : y % 2 ≠ (t + 1) % 2 := by omega
              simp only [hpar', ↓reduceIte]; omega
            · split_ifs <;> omega
          · -- Blocked by `v t (x - 1) = false`: hence `k ≥ 1` and `pos t (k - 1) = x - 1`!
            have hprev_false : v t ⟨x - 1, by omega⟩ = false := by
              cases h : v t ⟨x - 1, by omega⟩
              · rfl
              · exact (hprev_true h).elim
            have hcnt_prev : countFalsePrefix (v t) (x - 1) + 1 = k := by
              have hs1 := countFalsePrefix_succ (v t) (x - 1) (by omega)
              have hvx : countFalsePrefix (v t) x = k := (hpos_val t k hk).2.1
              rw [show x - 1 + 1 = x by omega] at hs1
              simp only [hprev_false, ↓reduceIte] at hs1
              omega
            have hk_pos : 1 ≤ k := by omega
            have hprev_pos : pos t (k - 1) (by omega) = x - 1 := by
              apply le_antisymm
              · refine Nat.find_min' (hpos_ex t (k - 1) (by omega)) ⟨by omega, ?_⟩
                rw [show x - 1 + 1 = x by omega, (hpos_val t k hk).2.1]; omega
              · by_contra hlt
                push Not at hlt
                have h1 := (hpos_spec t (k - 1) (by omega)).2.1
                have h2 : countFalsePrefix (v t) (pos t (k - 1) (by omega) + 1) ≤
                    countFalsePrefix (v t) (x - 1) := by
                  unfold countFalsePrefix
                  refine Finset.card_le_card fun i hi ↦ ?_
                  rcases Finset.mem_filter.mp hi with ⟨_, hlt', hvi⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hvi⟩
                omega
            have hih_prev := ih (k - 1) (by omega)
            rw [hprev_pos] at hih_prev
            have hprev_inv : (x - 1) + (if (x - 1) % 2 = t % 2 then 1 else 0) + t ≤
                n - m + 1 + 2 * (k - 1) := hih_prev.resolve_left (by omega)
            have hpar_prev : (x - 1) % 2 = t % 2 := by omega
            simp only [hpar_prev, ↓reduceIte] at hprev_inv
            split_ifs <;> omega
  -- Evaluate at `t = n`: every `k < m` satisfies `pos n k = k`!
  by_cases hm0 : m = 0
  · rw [hm0]; simp [countFalsePrefix]
  · have hlast := hinv n (m - 1) (by omega)
    have hpos_last : pos n (m - 1) (by omega) = m - 1 := by
      rcases hlast with h | h
      · exact h
      · have hge := hpos_ge_k n (m - 1) (by omega)
        split_ifs at h <;> omega
    have hv_cnt := (hpos_val n (m - 1) (by omega)).2.2
    rw [hpos_last, show m - 1 + 1 = m by omega] at hv_cnt
    exact hv_cnt

/-- **Odd-even transposition sort on `P_n`**: every permutation on `pathGraph n` can be swap-routed
in depth `≤ n` (for all `a : ℕ`, including zero ancillas). -/
theorem swapRoutingTime_pathGraph_le (n a : ℕ) (π : Equiv.Perm (Fin n)) :
    swapRoutingTime (pathGraph n) a π ≤ n := by
  let state : ℕ → (Fin n → ℕ) × SwapProtocol (pathGraph n) a :=
    Nat.rec (fun i ↦ (π i).1, SwapProtocol.id (pathGraph n) a) fun t st ↦
      let L := oeLayer n t st.1
      (fun i ↦ st.1 (L.perm i), st.2.append (SwapProtocol.ofLayer L a))
  have hdepth : ∀ t : ℕ, (state t).2.depth = t := by
    intro t
    induction t with
    | zero => simp [state]
    | succ t ih => simp [state, ih]
  have hinv : ∀ (t : ℕ) (v : Fin n),
      (state t).2.eval (v, 0) = (((state t).2.eval (v, 0)).1, 0) ∧
      (state t).1 ((state t).2.eval (v, 0)).1 = (π v).1 := by
    intro t
    induction t with
    | zero => intro v; simp [state]
    | succ t ih =>
      intro v
      rcases ih v with ⟨hzero, hval⟩
      dsimp only [state]
      rw [SwapProtocol.eval_append, Equiv.trans_apply, hzero,
        SwapProtocol.eval_ofLayer, SwapLayer.toSitePerm_zero]
      refine ⟨rfl, ?_⟩
      dsimp only
      rw [(oeLayer n t (state t).1).involutive, hval]
  -- Threshold invariant: for every `θ`, `decide (θ ≤ (state t).1 i)` evolves via `oeBoolStep`
  have hthresh : ∀ (θ t : ℕ) (i : Fin n),
      decide (θ ≤ (state t).1 i) =
        Nat.rec (fun j : Fin n ↦ decide (θ ≤ (π j).1)) (fun s cur ↦ oeBoolStep n s cur) t i := by
    intro θ t
    induction t with
    | zero => intro i; rfl
    | succ t ih =>
      intro i
      change decide (θ ≤ (state t).1 (oeStepFun n t (state t).1 i)) = _
      rw [oeStepFun_threshold]
      have hfun : (fun j : Fin n ↦ decide (θ ≤ (state t).1 j)) =
          Nat.rec (fun j : Fin n ↦ decide (θ ≤ (π j).1)) (fun s cur ↦ oeBoolStep n s cur) t :=
        funext ih
      rw [hfun]
  -- Therefore `(state n).1` is strictly sorted: `(state n).1 i = i.1` for every `i : Fin n`
  have hsorted : ∀ i : Fin n, (state n).1 i = i.1 := by
    have hlt_iff : ∀ (θ : ℕ), θ ≤ n → ∀ i : Fin n, i.1 < θ → (state n).1 i < θ := by
      intro θ hθ
      have hcnt0 : countFalsePrefix (fun j : Fin n ↦ decide (θ ≤ (π j).1)) n = θ := by
        unfold countFalsePrefix
        have heq : (Finset.univ.filter fun j : Fin n ↦ j.1 < n ∧ decide (θ ≤ (π j).1) = false) =
            (Finset.range θ).attach.image fun k ↦
              π.symm ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists]
          constructor
          · intro ⟨_, hdec⟩
            have hlt : (π j).1 < θ := by simpa using hdec
            exact ⟨(π j).1, Finset.mem_range.mpr hlt, by simp⟩
          · rintro ⟨k, hk, rfl⟩
            refine ⟨(π.symm _).isLt, ?_⟩
            have := Finset.mem_range.mp hk
            simp [this]
        rw [heq, Finset.card_image_of_injective]
        · simp
        · intro a b hab
          have := π.symm.injective hab
          exact Subtype.ext (congrArg Fin.val this)
      have hsorts := oeBoolStep_sorts (fun j : Fin n ↦ decide (θ ≤ (π j).1))
      dsimp only at hsorts
      rw [hcnt0] at hsorts
      have hsub : (Finset.univ.filter fun j : Fin n ↦ j.1 < θ ∧
          decide (θ ≤ (state n).1 j) = false) =
          Finset.univ.filter fun j : Fin n ↦ j.1 < θ := by
        apply Finset.eq_of_subset_of_card_le
        · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
        · have hcard_rhs : (Finset.univ.filter fun j : Fin n ↦ j.1 < θ).card = θ := by
            have himg : (Finset.univ.filter fun j : Fin n ↦ j.1 < θ) =
                (Finset.range θ).attach.image fun k ↦
                  ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists]
              constructor
              · intro hlt; exact ⟨j.1, Finset.mem_range.mpr hlt, Fin.ext rfl⟩
              · rintro ⟨k, hk, rfl⟩; exact Finset.mem_range.mp hk
            rw [himg, Finset.card_image_of_injective]
            · simp
            · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
          rw [hcard_rhs]
          have hfun_eq : (fun j : Fin n ↦ decide (θ ≤ (state n).1 j)) =
              Nat.rec (motive := fun _ ↦ Fin n → Bool)
                (fun j : Fin n ↦ decide (θ ≤ (π j).1)) (fun s cur ↦ oeBoolStep n s cur) n :=
            funext (hthresh θ n)
          change θ ≤ countFalsePrefix (fun j : Fin n ↦ decide (θ ≤ (state n).1 j)) θ
          rw [hfun_eq]
          exact hsorts.ge
      intro i hi
      have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < θ ∧
          decide (θ ≤ (state n).1 j) = false := by
        rw [hsub]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hdec := (Finset.mem_filter.mp hmem).2.2
      simpa using hdec
    intro i
    have hupper : (state n).1 i < i.1 + 1 := hlt_iff (i.1 + 1) i.isLt i (Nat.lt_succ_self i.1)
    by_contra hne
    have hlt : (state n).1 i < i.1 := by omega
    -- `(state n).1` is injective (a permutation of `π`), so it cannot map `i + 1` items to `< i`.
    have hinj_st : Function.Injective (state n).1 := by
      intro u₁ u₂ heq
      have hsurj : ∀ u : Fin n, ∃ v : Fin n, ((state n).2.eval (v, 0)).1 = u := by
        have hbij : Function.Bijective (fun v : Fin n ↦ ((state n).2.eval (v, 0)).1) := by
          refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun v₁ v₂ h ↦ ?_, rfl⟩
          have h1 := (hinv n v₁).1
          have h2 := (hinv n v₂).1
          have heval : (state n).2.eval (v₁, 0) = (state n).2.eval (v₂, 0) := by
            dsimp only at h
            rw [h1, h2, h]
          exact congrArg Prod.fst ((state n).2.eval.injective heval)
        exact hbij.2
      obtain ⟨v₁, hv₁⟩ := hsurj u₁
      obtain ⟨v₂, hv₂⟩ := hsurj u₂
      have hv : (π v₁).1 = (π v₂).1 := by
        rw [← (hinv n v₁).2, ← (hinv n v₂).2, hv₁, hv₂, heq]
      have hv_eq : v₁ = v₂ := π.injective (Fin.ext hv)
      rw [← hv₁, ← hv₂, hv_eq]
    have hsub : (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ i.1).image (state n).1 ⊆
        Finset.range i.1 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have hjle := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_range]
      by_cases hji : j = i
      · rwa [hji]
      · exact hlt_iff i.1 (le_of_lt i.isLt) j (by have := Fin.val_ne_of_ne hji; omega)
    have hcard_le := (Finset.card_le_card hsub).trans (by simp : (Finset.range i.1).card ≤ i.1)
    rw [Finset.card_image_of_injective _ hinj_st] at hcard_le
    have hcard_lhs : (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ i.1).card = i.1 + 1 := by
      have himg : (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ i.1) =
          (Finset.range (i.1 + 1)).attach.image fun k ↦
            ⟨k.1, by have := Finset.mem_range.mp k.2; have := i.isLt; omega⟩ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists]
        constructor
        · intro hle; exact ⟨j.1, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
        · rintro ⟨k, hk, rfl⟩; have := Finset.mem_range.mp hk; dsimp; omega
      rw [himg, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    omega
  have himp : (state n).2.Implements π := by
    rw [SwapProtocol.implements_iff]
    intro v
    rcases hinv n v with ⟨hzero, hval⟩
    rw [hsorted _] at hval
    have hfst : ((state n).2.eval (v, 0)).1 = π v := Fin.ext hval
    rw [hzero, hfst]
  exact (swapRoutingTime_le_of_implements (state n).2 himp).trans (hdepth n).le

theorem worstSwapRoutingTime_pathGraph_le (n a : ℕ) :
    worstSwapRoutingTime (pathGraph n) a ≤ n :=
  worstSwapRoutingTime_le fun π ↦ swapRoutingTime_pathGraph_le n a π

end OddEvenSort

/-! ### 2. `d`-Dimensional Grids `P_n^{□ d}` (Section 6.2, `main.tex` L750–762) -/

section GridGraphs

/-- Canonical graph isomorphism between the 1-dimensional grid `P_n^{□ 1}` and `P_n`. -/
def gridGraph_one_iso (n : ℕ) : gridGraph n 1 ≃g pathGraph n where
  toFun x := x 0
  invFun i _ := i
  left_inv x := funext fun j ↦ by have : j = 0 := Fin.ext (by omega); rw [this]
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    change (pathGraph n).Adj (x 0) (y 0) ↔ (gridGraph n 1).Adj x y
    rw [gridGraph_adj_iff]
    constructor
    · intro h
      exact ⟨0, h, fun j hj ↦ (hj (Fin.ext (by omega))).elim⟩
    · rintro ⟨i, hi, _⟩
      have : i = 0 := Fin.ext (by omega)
      rwa [this] at hi

/-- Canonical graph isomorphism splitting off the first coordinate:
`P_n^{□ (d + 1)} ≃g P_n □ P_n^{□ d}`. -/
def gridGraph_succ_iso (n d : ℕ) : gridGraph n (d + 1) ≃g pathGraph n □ gridGraph n d where
  toFun x := (x 0, fun j : Fin d ↦ x j.succ)
  invFun p i := Fin.cases p.1 p.2 i
  left_inv x := funext fun i ↦ by refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
  right_inv p := Prod.ext rfl (funext fun j ↦ rfl)
  map_rel_iff' := by
    intro x y
    rw [SimpleGraph.boxProd_adj, gridGraph_adj_iff, gridGraph_adj_iff]
    constructor
    · rintro (⟨h0, hrest⟩ | ⟨⟨j, hj, hother⟩, h0⟩)
      · refine ⟨0, h0, fun k hk ↦ ?_⟩
        refine Fin.cases (fun h ↦ (h rfl).elim) (fun j' _ ↦ congrFun hrest j') k hk
      · refine ⟨j.succ, hj, fun k hk ↦ ?_⟩
        refine Fin.cases (fun _ ↦ h0) (fun j' hj' ↦ hother j' (fun h ↦ hj' (congrArg Fin.succ h)))
          k hk
    · rintro ⟨i, hi, hother⟩
      refine Fin.cases (motive := fun i ↦ (pathGraph n).Adj (x i) (y i) →
          (∀ k, k ≠ i → x k = y k) → _) ?_ ?_ i hi hother
      · intro h0 hrest
        exact Or.inl ⟨h0, funext fun j ↦ hrest j.succ (Fin.succ_ne_zero j)⟩
      · intro j hj hrest
        exact Or.inr ⟨⟨j, hj, fun k hk ↦ hrest k.succ (fun h ↦ hk (Fin.succ_inj.mp h))⟩,
          hrest 0 (Fin.succ_ne_zero j).symm⟩

private theorem pathGraph_connected_of_pos {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).Connected := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact SimpleGraph.connected_pathGraph_add_one m

theorem gridGraph_connected {n d : ℕ} (hn : 1 ≤ n) : (gridGraph n d).Connected := by
  induction d with
  | zero =>
    refine ⟨fun x y ↦ ?_⟩
    have : x = y := funext fun i ↦ i.elim0
    subst this; exact Reachable.refl _
  | succ d ih =>
    have hconnP : (pathGraph n).Connected := pathGraph_connected_of_pos hn
    exact (gridGraph_succ_iso n d).connected_iff.mpr (hconnP.boxProd ih)

/-- **Section 6.2 (`main.tex` L760)**: the `d`-dimensional grid `P_n^{□ d}` has swap routing time
at most `(2 * d - 1) * n` (for all `n ≥ 1`, `d ≥ 1`, and all ancilla counts `a`). -/
theorem worstSwapRoutingTime_gridGraph_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (a : ℕ) :
    worstSwapRoutingTime (gridGraph n d) a ≤ (2 * d - 1) * n := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      rw [← worstSwapRoutingTime_iso (gridGraph_one_iso n) (gridGraph_connected hn) a]
      simpa using worstSwapRoutingTime_pathGraph_le n a
    | succ d =>
      have hconnP := pathGraph_connected_of_pos hn
      have hconnD := gridGraph_connected (d := d + 1) hn
      rw [← worstSwapRoutingTime_iso (gridGraph_succ_iso n (d + 1)) (gridGraph_connected hn) a]
      have hbox := worstSwapRoutingTime_boxProd_le hconnP hconnD a
      have hp := worstSwapRoutingTime_pathGraph_le n a
      have hd' := ih (by omega)
      have : (2 * (d + 1 + 1) - 1) * n = 2 * n + (2 * (d + 1) - 1) * n := by
        have h1 : 2 * (d + 1 + 1) - 1 = 2 + (2 * (d + 1) - 1) := by omega
        rw [h1, add_mul]
      omega

/-- Hyperplane bisection cut bound on `gridGraph n d`: for `1 ≤ m < n`, taking
`X = {x | (x 0).1 < m}` gives `|X| = m * n^(d - 1)` and `|δ X| = n^(d - 1)`. -/
private theorem gridGraph_hyperplane_cut {n d m : ℕ} (hd : 1 ≤ d) (hm1 : 1 ≤ m) (hmn : m < n) :
    let X : Finset (Fin d → Fin n) := Finset.univ.filter fun x ↦ (x ⟨0, by omega⟩).1 < m
    X.card = m * n ^ (d - 1) ∧
    Xᶜ.card = (n - m) * n ^ (d - 1) ∧
    (vertexBoundary (gridGraph n d) X).card = n ^ (d - 1) := by
  intro X
  have hd_eq : d = (d - 1) + 1 := by omega
  -- Equiv `(Fin d → Fin n) ≃ Fin n × (Fin (d - 1) → Fin n)` splitting coordinate `0`
  let e : (Fin d → Fin n) ≃ Fin n × (Fin (d - 1) → Fin n) :=
    { toFun := fun x ↦ (x ⟨0, by omega⟩, fun j ↦ x ⟨j.1 + 1, by omega⟩)
      invFun := fun p i ↦ if h : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
      left_inv := fun x ↦ funext fun i ↦ by
        by_cases h0 : i.1 = 0
        · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext h0.symm
        · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨a, r⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp) }
  have hX_eq : X =
      (Finset.univ.filter fun p : Fin n × (Fin (d - 1) → Fin n) ↦ p.1.1 < m).map
        e.symm.toEmbedding := by
    ext x
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro hx; exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨p, hp, rfl⟩; simpa [e] using hp
  have hX_card : X.card = m * n ^ (d - 1) := by
    rw [hX_eq, Finset.card_map]
    have hprod : (Finset.univ.filter fun p : Fin n × (Fin (d - 1) → Fin n) ↦ p.1.1 < m) =
        (Finset.univ.filter fun a : Fin n ↦ a.1 < m) ×ˢ Finset.univ := by
      ext ⟨a, r⟩; simp
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    have hm_card : (Finset.univ.filter fun a : Fin n ↦ a.1 < m).card = m := by
      have himg : (Finset.univ.filter fun a : Fin n ↦ a.1 < m) =
          (Finset.range m).attach.image fun k ↦
            ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists]
        constructor
        · intro hlt; exact ⟨a.1, Finset.mem_range.mpr hlt, Fin.ext rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact Finset.mem_range.mp hk
      rw [himg, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    rw [hm_card]
  have hXc_card : Xᶜ.card = (n - m) * n ^ (d - 1) := by
    have htot := Finset.card_add_card_compl X
    have hcard : Fintype.card (Fin d → Fin n) = n * n ^ (d - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      conv_lhs => rw [hd_eq, pow_succ']
    rw [hX_card, hcard] at htot
    have hsub : n * n ^ (d - 1) = m * n ^ (d - 1) + (n - m) * n ^ (d - 1) := by
      rw [← add_mul, Nat.add_sub_of_le (le_of_lt hmn)]
    omega
  have hbd_eq : vertexBoundary (gridGraph n d) X =
      Finset.univ.image (fun r : Fin (d - 1) → Fin n ↦ e.symm (⟨m, hmn⟩, r)) := by
    ext y
    rw [mem_vertexBoundary_iff]
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_image]
    constructor
    · rintro ⟨hy_ge, x, hx_lt, hadj⟩
      rw [gridGraph_adj_iff] at hadj
      rcases hadj with ⟨i, hi, hother⟩
      have hi0 : i = ⟨0, by omega⟩ := by
        by_contra hne
        have := hother ⟨0, by omega⟩ (Ne.symm hne)
        omega
      subst hi0
      rcases pathGraph_adj.mp hi with h1 | h2
      · have hy0 : (y ⟨0, by omega⟩).1 = m := by omega
        refine ⟨(e y).2, ?_⟩
        have heq : (⟨m, hmn⟩, (e y).2) = e y := Prod.ext (Fin.ext hy0.symm) rfl
        rw [heq, e.symm_apply_apply]
      · omega
    · rintro ⟨r, rfl⟩
      refine ⟨by simp [e], e.symm (⟨m - 1, by omega⟩, r), by simp [e]; omega, ?_⟩
      rw [gridGraph_adj_iff]
      refine ⟨⟨0, by omega⟩, ?_, ?_⟩
      · simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte, pathGraph_adj]
        left; omega
      · intro j hj
        have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [e, hj0]
  have hbd_card : (vertexBoundary (gridGraph n d) X).card = n ^ (d - 1) := by
    rw [hbd_eq, Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ h
      have := e.symm.injective h
      exact congrArg Prod.snd this
  exact ⟨hX_card, hXc_card, hbd_card⟩

/-- **Section 6.2 (`main.tex` L755, even `n`)**: for even `n ≥ 2` and `d ≥ 1`,
`c(P_n^{□ d}) ≤ 2 / n`. -/
theorem vertexExpansion_gridGraph_le_even {n d : ℕ} (hn : 2 ≤ n) (heven : Even n) (hd : 1 ≤ d) :
    vertexExpansion (gridGraph n d) ≤ 2 / (n : ℝ) := by
  rcases heven with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hcut := gridGraph_hyperplane_cut (n := k + k) (d := d) (m := k) hd hk1 (by omega)
  let X : Finset (Fin d → Fin (k + k)) := Finset.univ.filter fun x ↦ (x ⟨0, by omega⟩).1 < k
  have hpow_pos : 0 < (k + k) ^ (d - 1) := pow_pos (by omega) _
  have hXne : X.Nonempty := Finset.card_pos.mp (by rw [hcut.1]; exact Nat.mul_pos hk1 hpow_pos)
  have hXcne : Xᶜ.Nonempty := Finset.card_pos.mp (by
    rw [hcut.2.1, show k + k - k = k by omega]; exact Nat.mul_pos hk1 hpow_pos)
  have hle := vertexExpansion_le_div (G := gridGraph (k + k) d) hXne hXcne
  rw [hcut.1, hcut.2.1, hcut.2.2, show k + k - k = k by omega, min_self] at hle
  refine hle.trans_eq ?_
  have hpowR : (0 : ℝ) < (((k + k) ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hpow_pos
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  push_cast
  field_simp
  ring

/-- **Section 6.2 (sharp odd-`n` repair)**: for odd `n ≥ 3` and `d ≥ 1`,
`c(P_n^{□ d}) ≤ 2 / (n - 1)`. -/
theorem vertexExpansion_gridGraph_le_odd {n d : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (hd : 1 ≤ d) :
    vertexExpansion (gridGraph n d) ≤ 2 / ((n - 1 : ℕ) : ℝ) := by
  rcases hodd with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hcut := gridGraph_hyperplane_cut (n := 2 * k + 1) (d := d) (m := k) hd hk1 (by omega)
  let X : Finset (Fin d → Fin (2 * k + 1)) := Finset.univ.filter fun x ↦ (x ⟨0, by omega⟩).1 < k
  have hpow_pos : 0 < (2 * k + 1) ^ (d - 1) := pow_pos (by omega) _
  have hXne : X.Nonempty := Finset.card_pos.mp (by rw [hcut.1]; exact Nat.mul_pos hk1 hpow_pos)
  have hXcne : Xᶜ.Nonempty := Finset.card_pos.mp (by
    rw [hcut.2.1]; exact Nat.mul_pos (by omega) hpow_pos)
  have hle := vertexExpansion_le_div (G := gridGraph (2 * k + 1) d) hXne hXcne
  have hmin : min X.card Xᶜ.card = k * (2 * k + 1) ^ (d - 1) := by
    rw [hcut.1, hcut.2.1]
    exact min_eq_left (Nat.mul_le_mul_right _ (by omega))
  rw [hmin, hcut.2.2] at hle
  refine hle.trans_eq ?_
  have hpowR : (0 : ℝ) < (((2 * k + 1) ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hpow_pos
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  rw [show 2 * k + 1 - 1 = 2 * k by omega]
  push_cast
  field_simp

/-- **Disproof of literal `c(P_n^{□ d}) ≤ 2 / n` for odd `n` (`main.tex` L755)**: on the 1D grid
`P_3 = gridGraph 3 1`, every nontrivial cut has `min |X| |Xᶜ| = 1` and `|δ X| ≥ 1`, so
`c(P_3) = 1 > 2 / 3`. -/
theorem gridGraph_odd_expansion_counterexample :
    vertexExpansion (gridGraph 3 1) = 1 ∧
      (2 : ℝ) / (3 : ℝ) < vertexExpansion (gridGraph 3 1) := by
  have hconn := gridGraph_connected (n := 3) (d := 1) (by omega)
  have hcard : Fintype.card (Fin 1 → Fin 3) = 3 := by simp
  have hle1 : vertexExpansion (gridGraph 3 1) ≤ 1 := vertexExpansion_le_one _ (by omega)
  have hge1 : 1 ≤ vertexExpansion (gridGraph 3 1) := by
    obtain ⟨X, hX, hXc, hEq⟩ := exists_vertexExpansion_eq (gridGraph 3 1) (by omega)
    rw [hEq]
    have hbd : (1 : ℝ) ≤ (vertexBoundary (gridGraph 3 1) X).card := by
      exact_mod_cast (vertexBoundary_nonempty_of_connected hconn hX hXc).card_pos
    have hsum := Finset.card_add_card_compl X
    rw [hcard] at hsum
    have hmin1 : min X.card Xᶜ.card = 1 := by
      have h1 := hX.card_pos; have h2 := hXc.card_pos; omega
    rw [hmin1]
    simpa using hbd
  have heq : vertexExpansion (gridGraph 3 1) = 1 := le_antisymm hle1 hge1
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- **Section 6.2 Eq. (22) (even `n ≥ 2`)**: `n - 1 ≤ rt_LOCC(P_n^{□ d})`. -/
theorem worstLOCCRoutingTime_gridGraph_ge_even {n d : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (hd : 1 ≤ d) (a : ℕ) :
    (n : ℝ) - 1 ≤ (worstLOCCRoutingTime (gridGraph n d) a : ℝ) := by
  have hconn := gridGraph_connected (n := n) (d := d) (by omega)
  have hcard : 2 ≤ Fintype.card (Fin d → Fin n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact le_trans hn (Nat.le_self_pow (by omega) n)
  have hcut := two_div_vertexExpansion_sub_one_le_worstLOCCRoutingTime hconn hcard a
  have hc_pos := vertexExpansion_pos hconn hcard
  have hc_le := vertexExpansion_gridGraph_le_even hn heven hd
  have hdiv : (n : ℝ) ≤ 2 / vertexExpansion (gridGraph n d) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [le_div_iff₀ hc_pos]
    have := mul_le_mul_of_nonneg_left hc_le hn_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne'] at this
    linarith
  linarith

/-- **Section 6.2 Eq. (22) (odd `n ≥ 3`)**: `n - 2 ≤ rt_LOCC(P_n^{□ d})`. -/
theorem worstLOCCRoutingTime_gridGraph_ge_odd {n d : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (hd : 1 ≤ d) (a : ℕ) :
    (n : ℝ) - 2 ≤ (worstLOCCRoutingTime (gridGraph n d) a : ℝ) := by
  have hconn := gridGraph_connected (n := n) (d := d) (by omega)
  have hcard : 2 ≤ Fintype.card (Fin d → Fin n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact le_trans (by omega : 2 ≤ n) (Nat.le_self_pow (by omega) n)
  have hcut := two_div_vertexExpansion_sub_one_le_worstLOCCRoutingTime hconn hcard a
  have hc_pos := vertexExpansion_pos hconn hcard
  have hc_le := vertexExpansion_gridGraph_le_odd hn hodd hd
  have hdiv : ((n - 1 : ℕ) : ℝ) ≤ 2 / vertexExpansion (gridGraph n d) := by
    have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    rw [le_div_iff₀ hc_pos]
    have := mul_le_mul_of_nonneg_left hc_le hm_pos.le
    rw [mul_div_cancel₀ _ hm_pos.ne'] at this
    linarith
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  linarith

/-- **Section 6.2 (`main.tex` L760–762)**: on every `d`-dimensional grid `P_n^{□ d}` (`n ≥ 2`,
`d ≥ 1`), the worst-case teleportation advantage is `≤ 6 * d` (`O(1)` for fixed dimension `d`,
valid for all `a : ℕ`). -/
theorem teleAdvantage_gridGraph_le {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (a : ℕ) :
    teleAdvantage (gridGraph n d) a ≤ 6 * (d : ℝ) := by
  have hconn := gridGraph_connected (n := n) (d := d) (by omega)
  have hswap : (worstSwapRoutingTime (gridGraph n d) a : ℝ) ≤ ((2 * d - 1) * n : ℕ) := by
    exact_mod_cast worstSwapRoutingTime_gridGraph_le (by omega) hd a
  have htele_ge : (n : ℝ) / 3 ≤ (worstTeleRoutingTime (gridGraph n d) a : ℝ) := by
    have hlo_le : (worstLOCCRoutingTime (gridGraph n d) a : ℝ) ≤
        (worstTeleRoutingTime (gridGraph n d) a : ℝ) := by
      exact_mod_cast worstLOCCRoutingTime_le_worstTeleRoutingTime hconn a
    rcases Nat.even_or_odd n with heven | hodd
    · have h := worstLOCCRoutingTime_gridGraph_ge_even hn heven hd a
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    · have hn3 : 3 ≤ n := by
        rcases hodd with ⟨k, rfl⟩; omega
      have h := worstLOCCRoutingTime_gridGraph_ge_odd hn3 hodd hd a
      have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
  have htele_pos : (0 : ℝ) < (worstTeleRoutingTime (gridGraph n d) a : ℝ) := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    linarith
  rw [teleAdvantage_eq, div_le_iff₀ htele_pos]
  have hswap' : (worstSwapRoutingTime (gridGraph n d) a : ℝ) ≤ 2 * (d : ℝ) * (n : ℝ) := by
    have hnat : (2 * d - 1) * n ≤ 2 * d * n := Nat.mul_le_mul_right n (by omega)
    have hnatR : (((2 * d - 1) * n : ℕ) : ℝ) ≤ (2 * d * n : ℕ) := by exact_mod_cast hnat
    push_cast at hswap hnatR
    linarith
  have hdR : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  nlinarith

end GridGraphs

end Papers.arxiv_2204_04185
