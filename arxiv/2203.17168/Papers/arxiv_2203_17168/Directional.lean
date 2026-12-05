module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos Leonardos, "Lower bounds for uniform
   read-once threshold formulae in the randomized decision tree model", arXiv:2203.17168,
   https://arxiv.org/abs/2203.17168. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_17168.Defs
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Computability.DecisionTree.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The directional randomized algorithm for read-once threshold formulae

This module formalizes Section 4.1 of `arXiv:2203.17168`: the directional randomized decision tree
algorithm on any valid `ThresholdTree`, its exact expected-cost recurrence over a uniformly random
permutation of children, and the resulting matrix recurrences `Δ_{k,n}` for uniform threshold trees
$F^d_{k,n}$ (Equation (6), `eq:recurrence`) and `Γ_{n,n}, Γ_{1,n}` for alternating $n$-ary AND-OR
trees $F^d_{\wedge,n}, F^d_{\vee,n}$ (Equations (7)–(8), `eq:andorrec` and `eq:andor`).

## Main definitions

* `Papers.arxiv_2203_17168.ThresholdTree.DirectionalCoins`: the finite coin space for the
  directional algorithm on a `ThresholdTree`.
* `Papers.arxiv_2203_17168.ThresholdTree.directionalTree`: the deterministic decision tree
  selected by a fixed coin realization.
* `Papers.arxiv_2203_17168.ThresholdTree.directional`: the zero-error randomized directional
  algorithm (uniform mixture over `DirectionalCoins T`).
* `Papers.arxiv_2203_17168.dirRecPhi`, `dirRecPsi`: the uniform threshold recurrence
  $(\Phi_d, \Psi_d) = \Delta_{k,n}^d (1, 1)$.
* `Papers.arxiv_2203_17168.andOrPhi`, `andOrPsi`: the alternating AND-OR recurrence
  $(\Phi^\wedge_d, \Psi^\wedge_d)$ and $(\Phi^\vee_d, \Psi^\vee_d)$.

## Main results

* `Papers.arxiv_2203_17168.ThresholdTree.directional_computes`: the directional algorithm
  computes `T.eval` with zero error for every valid `ThresholdTree`.
* `Papers.arxiv_2203_17168.ThresholdTree.expectedCost_directional_uniformTree_le`: for
  `1 ≤ k ≤ n`, the directional algorithm makes at most `dirRecPhi k n d` expected queries on
  `true`-inputs and at most `dirRecPsi k n d` expected queries on `false`-inputs of $F^d_{k,n}$.
* `Papers.arxiv_2203_17168.ThresholdTree.expectedCost_directional_andOrTree_le`: matching
  upper bounds `andOrPhi` / `andOrPsi` on $F^d_{\wedge,n}$ and $F^d_{\vee,n}$.
-/

public section

namespace Papers.arxiv_2203_17168

open Cslib Convexity Finset RandomizedDecisionTree
open scoped BigOperators

/-! ### Short-circuit list evaluation for a threshold gate -/

/-- Sequentially evaluate the subroutines `sub j` along the index list `l`, stopping as soon as
`tNeed` of them return `true` (returning `true`) or `fNeed` of them return `false` (returning
`false`). -/
def evalThresholdList {ι : Type*} {n : ℕ} (sub : Fin n → DecisionTree ι Bool) :
    List (Fin n) → ℕ → ℕ → DecisionTree ι Bool
  | _, 0, _ => .leaf true
  | _, _, 0 => .leaf false
  | [], _, _ => .leaf false
  | j :: js, tNeed + 1, fNeed + 1 =>
    (sub j).bind fun b ↦
      cond b (evalThresholdList sub js tNeed (fNeed + 1))
        (evalThresholdList sub js (tNeed + 1) fNeed)

private theorem eval_evalThresholdList {ι : Type*} {n : ℕ} (sub : Fin n → DecisionTree ι Bool)
    (x : ι → Bool) :
    ∀ (l : List (Fin n)) (tNeed fNeed : ℕ), tNeed + fNeed = l.length + 1 →
      (evalThresholdList sub l tNeed fNeed).eval x =
        decide (tNeed ≤ (l.filter fun j ↦ (sub j).eval x).length)
  | l, 0, _, _ => by simp [evalThresholdList]
  | l, tNeed + 1, 0, hinv => by
    simp only [evalThresholdList, DecisionTree.eval_leaf]
    have hle : (l.filter fun j ↦ (sub j).eval x).length ≤ l.length := List.length_filter_le _ _
    symm
    rw [decide_eq_false_iff_not]
    omega
  | [], tNeed + 1, fNeed + 1, hinv => by simp at hinv; omega
  | j :: js, tNeed + 1, fNeed + 1, hinv => by
    simp only [evalThresholdList, DecisionTree.eval_bind]
    cases hv : (sub j).eval x with
    | true =>
      simp only [Bool.cond_true]
      rw [eval_evalThresholdList sub x js tNeed (fNeed + 1) (by simp at hinv; omega)]
      simp [hv]
    | false =>
      simp only [Bool.cond_false]
      rw [eval_evalThresholdList sub x js (tNeed + 1) fNeed (by simp at hinv; omega)]
      simp [hv]

private theorem cost_evalThresholdList {ι : Type*} {n : ℕ} (sub : Fin n → DecisionTree ι Bool)
    (x : ι → Bool) :
    ∀ (l : List (Fin n)) (tNeed fNeed : ℕ),
      ((evalThresholdList sub l tNeed fNeed).cost x : ℝ) =
        ∑ p : Fin l.length,
          if (l.take p.val |>.filter fun j ↦ (sub j).eval x).length < tNeed ∧
              (l.take p.val |>.filter fun j ↦ !(sub j).eval x).length < fNeed
          then ((sub (l.get p)).cost x : ℝ) else 0
  | l, 0, _ => by simp [evalThresholdList]
  | l, _ + 1, 0 => by simp [evalThresholdList]
  | [], _ + 1, _ + 1 => by simp [evalThresholdList]
  | j :: js, tNeed + 1, fNeed + 1 => by
    simp only [evalThresholdList]
    have hbind : (DecisionTree.bind (sub j) (fun b ↦
        cond b (evalThresholdList sub js tNeed (fNeed + 1))
          (evalThresholdList sub js (tNeed + 1) fNeed))).cost x =
        (sub j).cost x +
          (cond ((sub j).eval x) (evalThresholdList sub js tNeed (fNeed + 1))
            (evalThresholdList sub js (tNeed + 1) fNeed)).cost x :=
      DecisionTree.weightedCost_bind _ _ _ _
    rw [hbind, Nat.cast_add]
    have hsum :
        ∑ p : Fin (j :: js).length,
          (if ((j :: js).take p.val |>.filter fun i ↦ (sub i).eval x).length < tNeed + 1 ∧
              ((j :: js).take p.val |>.filter fun i ↦ !(sub i).eval x).length < fNeed + 1
          then ((sub ((j :: js).get p)).cost x : ℝ) else 0) =
        ((sub j).cost x : ℝ) +
          ∑ q : Fin js.length,
            if ((j :: js).take (q.val + 1) |>.filter fun i ↦ (sub i).eval x).length < tNeed + 1 ∧
                ((j :: js).take (q.val + 1) |>.filter fun i ↦ !(sub i).eval x).length < fNeed + 1
            then ((sub (js.get q)).cost x : ℝ) else 0 := by
      change (∑ p : Fin (js.length + 1),
          if ((j :: js).take p.val |>.filter fun i ↦ (sub i).eval x).length < tNeed + 1 ∧
              ((j :: js).take p.val |>.filter fun i ↦ !(sub i).eval x).length < fNeed + 1
          then ((sub ((j :: js).get p)).cost x : ℝ) else 0) = _
      rw [Fin.sum_univ_succ]
      simp
    rw [hsum]
    congr 1
    cases hv : (sub j).eval x with
    | true =>
      simp only [Bool.cond_true]
      change ((evalThresholdList sub js tNeed (fNeed + 1)).cost x : ℝ) = _
      rw [cost_evalThresholdList sub x js tNeed (fNeed + 1)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [List.take_succ_cons, hv]
    | false =>
      simp only [Bool.cond_false]
      change ((evalThresholdList sub js (tNeed + 1) fNeed).cost x : ℝ) = _
      rw [cost_evalThresholdList sub x js (tNeed + 1) fNeed]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [List.take_succ_cons, hv]

/-! ### Uniform permutation rank probability lemma -/

/-- Number of elements of `S` appearing strictly before `a` under the permutation order `π`. -/
private def rankIn {n : ℕ} (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (a : Fin n) : ℕ :=
  (S.filter fun b ↦ π.symm b < π.symm a).card

private theorem card_rankIn_lt {n : ℕ} (S : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    {m : ℕ} (hm : m ≤ S.card) :
    (S.filter fun a ↦ rankIn S π a < m).card = m := by
  -- Induction on `S.card` removing the element maximizing `π.symm`
  induction hcard : S.card generalizing S m with
  | zero =>
    have : m = 0 := by omega
    subst this
    simp
  | succ c ih =>
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨aMax, haMax, hmax⟩ := Finset.exists_max_image S (fun a ↦ π.symm a) hSne
    let S' : Finset (Fin n) := S.erase aMax
    have hS'card : S'.card = c := by
      rw [Finset.card_erase_of_mem haMax, hcard]; omega
    have hrank_max : rankIn S π aMax = c := by
      have hfilt : S.filter (fun b ↦ π.symm b < π.symm aMax) = S' := by
        ext b
        simp only [Finset.mem_filter, S', Finset.mem_erase]
        constructor
        · rintro ⟨hb, hlt⟩
          exact ⟨fun heq ↦ lt_irrefl _ (heq ▸ hlt), hb⟩
        · rintro ⟨hne, hb⟩
          refine ⟨hb, lt_of_le_of_ne (hmax b hb) ?_⟩
          intro heq
          exact hne (π.symm.injective heq)
      rw [rankIn, hfilt, hS'card]
    have hrank_mem : ∀ a ∈ S', rankIn S π a = rankIn S' π a := by
      intro a ha
      have haS : a ∈ S := Finset.mem_of_mem_erase ha
      have hne : a ≠ aMax := (Finset.mem_erase.mp ha).1
      unfold rankIn
      congr 1
      ext b
      simp only [Finset.mem_filter, S', Finset.mem_erase]
      constructor
      · rintro ⟨hb, hlt⟩
        refine ⟨⟨?_, hb⟩, hlt⟩
        intro heq
        subst heq
        have := hmax a haS
        exact not_lt_of_ge this hlt
      · rintro ⟨⟨_, hb⟩, hlt⟩
        exact ⟨hb, hlt⟩
    by_cases hmc : m ≤ c
    · have hfilt : S.filter (fun a ↦ rankIn S π a < m) =
          S'.filter (fun a ↦ rankIn S' π a < m) := by
        ext a
        simp only [Finset.mem_filter, S', Finset.mem_erase]
        constructor
        · rintro ⟨haS, hlt⟩
          have hne : a ≠ aMax := by
            intro heq; subst heq; rw [hrank_max] at hlt; omega
          have ha' : a ∈ S' := Finset.mem_erase.mpr ⟨hne, haS⟩
          exact ⟨⟨hne, haS⟩, by rwa [← hrank_mem a ha']⟩
        · rintro ⟨⟨hne, haS⟩, hlt⟩
          have ha' : a ∈ S' := Finset.mem_erase.mpr ⟨hne, haS⟩
          exact ⟨haS, by rwa [hrank_mem a ha']⟩
      rw [hfilt]
      exact ih S' (by rw [hS'card]; exact hmc) hS'card
    · have hmeq : m = c + 1 := by omega
      subst hmeq
      have hall : S.filter (fun a ↦ rankIn S π a < c + 1) = S := by
        rw [Finset.filter_eq_self]
        intro a ha
        have hsub : S.filter (fun b ↦ π.symm b < π.symm a) ⊆ S.erase a := by
          intro b hb
          rw [Finset.mem_filter] at hb
          rw [Finset.mem_erase]
          exact ⟨fun heq ↦ lt_irrefl _ (heq ▸ hb.2), hb.1⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ha, hcard] at hle
        unfold rankIn
        omega
      rw [hall, hcard]

private theorem expect_rankIn_lt {n : ℕ} (S : Finset (Fin n)) {a₀ : Fin n} (ha₀ : a₀ ∈ S)
    {m : ℕ} (hm : m ≤ S.card) :
    (𝔼 π : Equiv.Perm (Fin n), if rankIn S π a₀ < m then (1 : ℝ) else 0) =
      (m : ℝ) / (S.card : ℝ) := by
  classical
  -- Symmetry via `Equiv.swap a₀ a`: count of `π` with `rankIn S π a < m` is independent of `a ∈ S`
  have hsym (a : Fin n) (ha : a ∈ S) :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ rankIn S π a < m).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ rankIn S π a₀ < m).card := by
    let sw : Equiv.Perm (Fin n) := Equiv.swap a₀ a
    have hsw_symm (π : Equiv.Perm (Fin n)) (x : Fin n) :
        (sw * π).symm x = π.symm (sw x) := by
      change (sw * π)⁻¹ x = π⁻¹ (sw x)
      rw [mul_inv_rev, Equiv.Perm.mul_apply]
      simp [sw]
    refine Finset.card_bij (fun π _ ↦ sw * π) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hrank : rankIn S (sw * π) a₀ = rankIn S π a := by
        unfold rankIn
        refine Finset.card_bij (fun b _ ↦ sw b) ?_ ?_ ?_
        · intro b hb
          rw [Finset.mem_filter] at hb ⊢
          have hsw_mem : sw b ∈ S := by
            dsimp [sw]
            by_cases h1 : b = a₀
            · subst h1; simpa using ha
            · by_cases h2 : b = a
              · subst h2; simpa using ha₀
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hb.1
          refine ⟨hsw_mem, ?_⟩
          have hsymm1 := hsw_symm π b
          have hsymm2 : (sw * π).symm a₀ = π.symm a := by
            rw [hsw_symm]; simp [sw]
          rw [hsymm1, hsymm2] at hb
          exact hb.2
        · intro b₁ _ b₂ _ heq; exact sw.injective heq
        · intro c hc
          rw [Finset.mem_filter] at hc
          refine ⟨sw c, ?_, by simp [sw]⟩
          rw [Finset.mem_filter]
          have hsw_mem : sw c ∈ S := by
            dsimp [sw]
            by_cases h1 : c = a₀
            · subst h1; simpa using ha
            · by_cases h2 : c = a
              · subst h2; simpa using ha₀
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hc.1
          refine ⟨hsw_mem, ?_⟩
          have hsymm1 : (sw * π).symm (sw c) = π.symm c := by
            rw [hsw_symm]; simp [sw]
          have hsymm2 : (sw * π).symm a₀ = π.symm a := by
            rw [hsw_symm]; simp [sw]
          rw [hsymm1, hsymm2]
          exact hc.2
      rw [hrank]
      exact hπ.2
    · intro π₁ _ π₂ _ heq; exact mul_left_cancel heq
    · intro π hπ
      rw [Finset.mem_filter] at hπ
      refine ⟨sw * π, ?_, by simp [sw, ← mul_assoc]⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hrank : rankIn S (sw * π) a = rankIn S π a₀ := by
        unfold rankIn
        refine Finset.card_bij (fun b _ ↦ sw b) ?_ ?_ ?_
        · intro b hb
          rw [Finset.mem_filter] at hb ⊢
          have hsw_mem : sw b ∈ S := by
            dsimp [sw]
            by_cases h1 : b = a₀
            · subst h1; simpa using ha
            · by_cases h2 : b = a
              · subst h2; simpa using ha₀
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hb.1
          refine ⟨hsw_mem, ?_⟩
          have hsymm1 := hsw_symm π b
          have hsymm2 : (sw * π).symm a = π.symm a₀ := by
            rw [hsw_symm]; simp [sw]
          rw [hsymm1, hsymm2] at hb
          exact hb.2
        · intro b₁ _ b₂ _ heq; exact sw.injective heq
        · intro c hc
          rw [Finset.mem_filter] at hc
          refine ⟨sw c, ?_, by simp [sw]⟩
          rw [Finset.mem_filter]
          have hsw_mem : sw c ∈ S := by
            dsimp [sw]
            by_cases h1 : c = a₀
            · subst h1; simpa using ha
            · by_cases h2 : c = a
              · subst h2; simpa using ha₀
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hc.1
          refine ⟨hsw_mem, ?_⟩
          have hsymm1 : (sw * π).symm (sw c) = π.symm c := by
            rw [hsw_symm]; simp [sw]
          have hsymm2 : (sw * π).symm a = π.symm a₀ := by
            rw [hsw_symm]; simp [sw]
          rw [hsymm1, hsymm2]
          exact hc.2
      rw [hrank]
      exact hπ.2
  -- Double counting over `a ∈ S` and `π : Equiv.Perm (Fin n)`
  have hdc :
      S.card * (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ rankIn S π a₀ < m).card =
        Fintype.card (Equiv.Perm (Fin n)) * m := by
    calc S.card * (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ rankIn S π a₀ < m).card
        = ∑ a ∈ S, (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ rankIn S π a < m).card := by
            rw [Finset.sum_congr rfl fun a ha ↦ hsym a ha, Finset.sum_const, smul_eq_mul]
      _ = ∑ a ∈ S, ∑ π : Equiv.Perm (Fin n), if rankIn S π a < m then 1 else 0 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.card_filter]
      _ = ∑ π : Equiv.Perm (Fin n), ∑ a ∈ S, if rankIn S π a < m then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ π : Equiv.Perm (Fin n), m := by
            refine Finset.sum_congr rfl fun π _ ↦ ?_
            rw [← Finset.card_filter, card_rankIn_lt S π hm]
      _ = Fintype.card (Equiv.Perm (Fin n)) * m := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Fintype.expect_eq_sum_div_card]
  have hsum_cast :
      (∑ π : Equiv.Perm (Fin n), if rankIn S π a₀ < m then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ rankIn S π a₀ < m).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    split_ifs <;> simp
  rw [hsum_cast]
  have hScard_ne : (S.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨a₀, ha₀⟩).ne'
  have hPcard_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hdcR :
      (S.card : ℝ) *
        ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ rankIn S π a₀ < m).card : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (m : ℝ) := by
    exact_mod_cast hdc
  field_simp [hScard_ne, hPcard_ne]
  linarith

/-! ### Directional algorithm on any valid `ThresholdTree` -/

namespace ThresholdTree

/-- Coin space of the directional algorithm on a `ThresholdTree`: a uniform permutation of
children at each internal gate, together with independent coins for each child subtree. -/
@[expose] def DirectionalCoins : ThresholdTree → Type
  | .leaf => Unit
  | .gate n _ children => Equiv.Perm (Fin n) × ((j : Fin n) → DirectionalCoins (children j))

instance instFintypeDirectionalCoins : (T : ThresholdTree) → Fintype (DirectionalCoins T)
  | .leaf => inferInstanceAs (Fintype Unit)
  | .gate n _ children =>
    let _ := fun j ↦ instFintypeDirectionalCoins (children j)
    inferInstanceAs (Fintype (Equiv.Perm (Fin n) × ((j : Fin n) → DirectionalCoins (children j))))

instance instNonemptyDirectionalCoins : (T : ThresholdTree) → Nonempty (DirectionalCoins T)
  | .leaf => ⟨()⟩
  | .gate _n _ children =>
    ⟨⟨Equiv.refl _, fun j ↦ Classical.choice (instNonemptyDirectionalCoins (children j))⟩⟩

/-- Deterministic decision tree selected by coin realization `ω` of the directional algorithm. -/
def directionalTree : (T : ThresholdTree) → DirectionalCoins T → DecisionTree T.Leaf Bool
  | .leaf, _ => .node () (.leaf false) (.leaf true)
  | .gate n k children, (π, subCoins) =>
    evalThresholdList
      (fun j ↦ (directionalTree (children j) (subCoins j)).mapQueries (Sigma.mk j))
      (List.ofFn π) k (n - k + 1)

/-- For every choice of coins, `directionalTree T ω` computes `T.eval` with zero error. -/
theorem directionalTree_computes :
    ∀ {T : ThresholdTree}, T.Valid → ∀ (ω : DirectionalCoins T),
      (directionalTree T ω).Computes T.eval
  | .leaf, _, _, x => by
    simp only [directionalTree, eval_leaf, DecisionTree.eval]
    cases x () <;> rfl
  | .gate n k children, ⟨hk1, hkn, hch⟩, (π, subCoins), x => by
    simp only [directionalTree, eval_gate]
    rw [eval_evalThresholdList _ x (List.ofFn π) k (n - k + 1) (by rw [List.length_ofFn]; omega)]
    have hfilt :
        ((List.ofFn π).filter fun j ↦
          ((directionalTree (children j) (subCoins j)).mapQueries (Sigma.mk j)).eval x).length =
        BitString.weight fun j ↦ (children j).eval fun l ↦ x ⟨j, l⟩ := by
      have heval : ∀ j,
          ((directionalTree (children j) (subCoins j)).mapQueries (Sigma.mk j)).eval x =
            (children j).eval fun l ↦ x ⟨j, l⟩ := fun j ↦ by
        have hmap : ((directionalTree (children j) (subCoins j)).mapQueries (Sigma.mk j)).eval x =
            (directionalTree (children j) (subCoins j)).eval (fun l ↦ x ⟨j, l⟩) :=
          DecisionTree.eval_mapQueries (Sigma.mk j) (directionalTree (children j) (subCoins j)) x
        rw [hmap]
        exact directionalTree_computes (hch j) (subCoins j) _
      simp_rw [heval]
      rw [BitString.weight]
      have hperm : ((List.ofFn π).filter fun j ↦ (children j).eval fun l ↦ x ⟨j, l⟩).toFinset =
          Finset.univ.filter fun j ↦ (children j).eval fun l ↦ x ⟨j, l⟩ := by
        ext j
        simp only [List.mem_toFinset, List.mem_filter, List.mem_ofFn, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨π.symm j, π.apply_symm_apply j⟩, h⟩⟩
      have hnodup : ((List.ofFn π).filter fun j ↦ (children j).eval fun l ↦ x ⟨j, l⟩).Nodup :=
        (List.nodup_ofFn.mpr π.injective).filter _
      rw [← hperm, List.toFinset_card_of_nodup hnodup]
    exact congrArg (fun m ↦ decide (k ≤ m)) hfilt

/-- The randomized directional algorithm on a `ThresholdTree`: draw coins uniformly and run
`directionalTree T ω`. -/
noncomputable def directional (T : ThresholdTree) : RandomizedDecisionTree T.Leaf Bool :=
  uniformMixture (directionalTree T)

/-- The directional algorithm computes `T.eval` with zero error on every valid threshold tree. -/
theorem directional_computes {T : ThresholdTree} (hT : T.Valid) :
    (directional T).Computes 0 T.eval :=
  computes_uniformMixture (directionalTree_computes hT)

/-- At a single leaf, the directional algorithm makes exactly `1` query. -/
theorem expectedCost_directional_leaf (x : Leaf .leaf → Bool) :
    (directional .leaf).expectedCost x = 1 := by
  simp only [directional, expectedCost_uniformMixture, directionalTree]
  change (𝔼 _ : Unit,
    ((DecisionTree.node (β := Bool) () (DecisionTree.leaf false)
      (DecisionTree.leaf true)).cost (x : Unit → Bool) : ℝ)) = 1
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_unique, Fintype.card_unique,
    Nat.cast_one, div_one]
  cases x () <;> simp [DecisionTree.cost, DecisionTree.weightedCost]

/-- Exact expected-cost recurrence for the directional algorithm at an internal gate `T^n_k`:
if `r = weight v ≥ k` (gate outputs `true`), each `true`-child contributes factor `k / r` and each
`false`-child contributes factor `k / (r + 1)`; if `r < k` (gate outputs `false`, `s = n - r`),
each `false`-child contributes `(n - k + 1) / s` and each `true`-child contributes
`(n - k + 1) / (s + 1)`. -/
theorem expectedCost_directional_gate {n k : ℕ} {children : Fin n → ThresholdTree}
    (hT : (gate n k children).Valid) (x : (gate n k children).Leaf → Bool) :
    let v : Fin n → Bool := fun j ↦ (children j).eval fun l ↦ x ⟨j, l⟩
    let E : Fin n → ℝ := fun j ↦ (directional (children j)).expectedCost fun l ↦ x ⟨j, l⟩
    let r : ℕ := BitString.weight v
    (directional (gate n k children)).expectedCost x =
      if k ≤ r then
        (∑ j ∈ Finset.univ.filter (fun j ↦ v j = true), ((k : ℝ) / (r : ℝ)) * E j) +
          (∑ j ∈ Finset.univ.filter (fun j ↦ v j = false), ((k : ℝ) / ((r : ℝ) + 1)) * E j)
      else
        (∑ j ∈ Finset.univ.filter (fun j ↦ v j = false),
            (((n - k + 1 : ℕ) : ℝ) / ((n - r : ℕ) : ℝ)) * E j) +
          (∑ j ∈ Finset.univ.filter (fun j ↦ v j = true),
            (((n - k + 1 : ℕ) : ℝ) / (((n - r : ℕ) : ℝ) + 1)) * E j) := by
  classical
  rcases hT with ⟨hk1, hkn, hch⟩
  intro v E r
  simp only [directional, expectedCost_uniformMixture]
  -- Split expectation over `π : Perm (Fin n)` and `subCoins : ∀ j, DirectionalCoins (children j)`
  have hsplit :
      (𝔼 c : DirectionalCoins (gate n k children),
        ((directionalTree (gate n k children) c).cost x : ℝ)) =
      𝔼 π : Equiv.Perm (Fin n), 𝔼 subCoins : (j : Fin n) → DirectionalCoins (children j),
        ((directionalTree (gate n k children) (π, subCoins)).cost x : ℝ) := by
    change (𝔼 p : Equiv.Perm (Fin n) × ((j : Fin n) → DirectionalCoins (children j)),
      ((directionalTree (gate n k children) p).cost x : ℝ)) = _
    rw [← Finset.univ_product_univ, Finset.expect_product]
  rw [hsplit]
  -- Evaluate inner expectation over `subCoins` for fixed `π`
  have hinner (π : Equiv.Perm (Fin n)) :
      (𝔼 subCoins : (j : Fin n) → DirectionalCoins (children j),
        ((directionalTree (gate n k children) (π, subCoins)).cost x : ℝ)) =
      ∑ j : Fin n,
        if rankIn (Finset.univ.filter fun i ↦ v i = true) π j < k ∧
            rankIn (Finset.univ.filter fun i ↦ v i = false) π j < n - k + 1
        then E j else 0 := by
    have hcost (subCoins : (j : Fin n) → DirectionalCoins (children j)) :
        ((directionalTree (gate n k children) (π, subCoins)).cost x : ℝ) =
          ∑ j : Fin n,
            if rankIn (Finset.univ.filter fun i ↦ v i = true) π j < k ∧
                rankIn (Finset.univ.filter fun i ↦ v i = false) π j < n - k + 1
            then ((directionalTree (children j) (subCoins j)).cost (fun l ↦ x ⟨j, l⟩) : ℝ)
            else 0 := by
      simp only [directionalTree]
      rw [cost_evalThresholdList]
      -- Reindex `p : Fin (List.ofFn π).length` to `j = π p` via equivalence `Fin.cast` + `π`
      have hlen : (List.ofFn π).length = n := List.length_ofFn
      refine Finset.sum_bij (fun p _ ↦ π (Fin.cast hlen p)) (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ _ p₂ _ h ↦ Fin.cast_injective hlen (π.injective h))
        (fun j _ ↦ ⟨Fin.cast hlen.symm (π.symm j), Finset.mem_univ _, by simp⟩) fun p _ ↦ ?_
      have heval : ∀ i,
          ((directionalTree (children i) (subCoins i)).mapQueries (Sigma.mk i)).eval x = v i :=
        fun i ↦
          (DecisionTree.eval_mapQueries (Sigma.mk i)
            (directionalTree (children i) (subCoins i)) x).trans
            (directionalTree_computes (hch i) (subCoins i) _)
      have hget : (List.ofFn π).get p = π (Fin.cast hlen p) := by
        simp only [List.get_eq_getElem, List.getElem_ofFn]
        exact congrArg π (Fin.ext rfl)
      have hlen_take : ((List.ofFn π).take p.val).length = p.val := by
        rw [List.length_take, min_eq_left p.isLt.le]
      have htake_true :
          (((List.ofFn π).take p.val).filter fun i ↦
            ((directionalTree (children i) (subCoins i)).mapQueries (Sigma.mk i)).eval x).length =
          rankIn (Finset.univ.filter fun i ↦ v i = true) π (π (Fin.cast hlen p)) := by
        simp_rw [heval]
        unfold rankIn
        have hnodup : (((List.ofFn π).take p.val).filter fun i ↦ v i).Nodup :=
          ((List.nodup_ofFn.mpr π.injective).take).filter _
        rw [← List.toFinset_card_of_nodup hnodup]
        congr 1
        ext b
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, Finset.mem_univ,
          true_and, Equiv.symm_apply_apply]
        constructor
        · rintro ⟨hb, hvb⟩
          rw [List.mem_iff_getElem] at hb
          obtain ⟨idx, hidx, hgetb⟩ := hb
          rw [hlen_take] at hidx
          have hidxn : idx < n := by have hp := p.isLt; omega
          rw [List.getElem_take, List.getElem_ofFn] at hgetb
          have hsymm : π.symm b = ⟨idx, hidxn⟩ := by rw [← hgetb]; exact π.symm_apply_apply _
          exact ⟨hvb, by rw [hsymm]; exact hidx⟩
        · rintro ⟨hvb, hlt⟩
          refine ⟨?_, hvb⟩
          rw [List.mem_iff_getElem]
          refine ⟨(π.symm b).val, ?_, ?_⟩
          · rw [hlen_take]; exact hlt
          · rw [List.getElem_take, List.getElem_ofFn]
            exact π.apply_symm_apply b
      have htake_false :
          (((List.ofFn π).take p.val).filter fun i ↦
            !((directionalTree (children i) (subCoins i)).mapQueries (Sigma.mk i)).eval x).length =
          rankIn (Finset.univ.filter fun i ↦ v i = false) π (π (Fin.cast hlen p)) := by
        simp_rw [heval]
        unfold rankIn
        have hnodup : (((List.ofFn π).take p.val).filter fun i ↦ !v i).Nodup :=
          ((List.nodup_ofFn.mpr π.injective).take).filter _
        rw [← List.toFinset_card_of_nodup hnodup]
        congr 1
        ext b
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, Finset.mem_univ,
          true_and, Equiv.symm_apply_apply, Bool.not_eq_true']
        constructor
        · rintro ⟨hb, hvb⟩
          rw [List.mem_iff_getElem] at hb
          obtain ⟨idx, hidx, hgetb⟩ := hb
          rw [hlen_take] at hidx
          have hidxn : idx < n := by have hp := p.isLt; omega
          rw [List.getElem_take, List.getElem_ofFn] at hgetb
          have hsymm : π.symm b = ⟨idx, hidxn⟩ := by rw [← hgetb]; exact π.symm_apply_apply _
          exact ⟨hvb, by rw [hsymm]; exact hidx⟩
        · rintro ⟨hvb, hlt⟩
          refine ⟨?_, hvb⟩
          rw [List.mem_iff_getElem]
          refine ⟨(π.symm b).val, ?_, ?_⟩
          · rw [hlen_take]; exact hlt
          · rw [List.getElem_take, List.getElem_ofFn]
            exact π.apply_symm_apply b
      have hcost_map :
          ((directionalTree (children ((List.ofFn π).get p))
            (subCoins ((List.ofFn π).get p))).mapQueries
              (Sigma.mk ((List.ofFn π).get p))).cost x =
          (directionalTree (children (π (Fin.cast hlen p)))
            (subCoins (π (Fin.cast hlen p)))).cost
              (fun l ↦ x ⟨π (Fin.cast hlen p), l⟩) := by
        have hm := DecisionTree.cost_mapQueries (Sigma.mk ((List.ofFn π).get p))
          (directionalTree (children ((List.ofFn π).get p)) (subCoins ((List.ofFn π).get p))) x
        have hfn : ∀ a b : Fin n, a = b →
            (directionalTree (children a) (subCoins a)).cost (fun l ↦ x ⟨a, l⟩) =
              (directionalTree (children b) (subCoins b)).cost (fun l ↦ x ⟨b, l⟩) := by
          intro a b hab; subst hab; rfl
        exact hm.trans (hfn _ _ hget)
      exact ite_congr
        (propext (and_congr (congrArg (· < k) htake_true).to_iff
          (congrArg (· < n - k + 1) htake_false).to_iff))
        (fun _ ↦ congrArg Nat.cast hcost_map)
        (fun _ ↦ rfl)
    simp_rw [hcost]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hcond
    · -- Expectation of a function depending only on coordinate `j` of a product type equals `E j`
      dsimp only [E, directional]
      rw [expectedCost_uniformMixture]
      let g (c : DirectionalCoins (children j)) : ℝ :=
        ((directionalTree (children j) c).cost (fun l ↦ x ⟨j, l⟩) : ℝ)
      change (𝔼 f : (i : Fin n) → DirectionalCoins (children i), g (f j)) = 𝔼 c, g c
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
      -- Fiber sum over `f j = c`
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun f : (i : Fin n) → DirectionalCoins (children i) ↦ f j)
        (fun _ _ ↦ Finset.mem_univ _)]
      have hfiber (c : DirectionalCoins (children j)) :
          ∑ f ∈ Finset.univ.filter
              (fun f : (i : Fin n) → DirectionalCoins (children i) ↦ f j = c), g (f j) =
          (Fintype.card ((i : {i : Fin n // i ≠ j}) → DirectionalCoins (children i.1)) : ℝ) *
            g c := by
        have hcongr :
            ∑ f ∈ Finset.univ.filter
                (fun f : (i : Fin n) → DirectionalCoins (children i) ↦ f j = c), g (f j) =
            ∑ _f ∈ Finset.univ.filter
                (fun f : (i : Fin n) → DirectionalCoins (children i) ↦ f j = c), g c :=
          Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        congr 1
        norm_cast
        refine Finset.card_bij
          (fun f _ i ↦ f i.1)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun f₁ hf₁ f₂ hf₂ heq ↦ funext fun i ↦ by
            by_cases hi : i = j
            · subst hi; rw [(Finset.mem_filter.mp hf₁).2, (Finset.mem_filter.mp hf₂).2]
            · exact congrFun heq ⟨i, hi⟩)
          (fun h _ ↦ ⟨fun i ↦ if hi : i = j then hi ▸ c else h ⟨i, hi⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
            funext fun ⟨i, hi⟩ ↦ by simp [hi]⟩)
      simp_rw [hfiber, ← Finset.mul_sum]
      have hcard_prod :
          Fintype.card ((i : Fin n) → DirectionalCoins (children i)) =
            Fintype.card ((i : {i : Fin n // i ≠ j}) → DirectionalCoins (children i.1)) *
              Fintype.card (DirectionalCoins (children j)) := by
        rw [Fintype.card_pi, Fintype.card_pi,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
        congr 1
        symm
        refine Finset.prod_bij (fun (i : {i : Fin n // i ≠ j}) _ ↦ i.1)
          (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hcard_prod, Nat.cast_mul]
      have hne :
          (Fintype.card ((i : {i : Fin n // i ≠ j}) → DirectionalCoins (children i.1)) : ℝ) ≠
            0 := by
        exact_mod_cast Fintype.card_ne_zero
      rw [mul_div_mul_left _ _ hne]
    · simp
  simp_rw [hinner]
  rw [Finset.expect_sum_comm]
  -- Split `Finset.univ` into `v j = true` and `v j = false`
  set Tset : Finset (Fin n) := Finset.univ.filter fun i ↦ v i = true
  set Fset : Finset (Fin n) := Finset.univ.filter fun i ↦ v i = false
  have hTcard : Tset.card = r := rfl
  have hFcard : Fset.card = n - r := by
    simpa [Fset, r] using BitString.card_filter_eq_false_eq_card_sub_weight v
  have hsplit_univ (f : Fin n → ℝ) :
      ∑ j : Fin n, f j = (∑ j ∈ Tset, f j) + (∑ j ∈ Fset, f j) := by
    have hF : Finset.univ.filter (fun j ↦ ¬ v j = true) = Fset := by
      ext j; simp [Fset]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ v j = true), hF]
  split_ifs with hkr
  · -- Case `r ≥ k`: `Fset.card = n - r ≤ n - k < n - k + 1`, so false-rank is always `< n - k + 1`
    have hrankF_lt (π : Equiv.Perm (Fin n)) (j : Fin n) : rankIn Fset π j < n - k + 1 := by
      have hle : rankIn Fset π j ≤ Fset.card := Finset.card_filter_le _ _
      omega
    rw [hsplit_univ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hcond (π : Equiv.Perm (Fin n)) :
          (if rankIn Tset π j < k ∧ rankIn Fset π j < n - k + 1 then E j else 0) =
            (if rankIn Tset π j < k then (1 : ℝ) else 0) * E j := by
        simp only [hrankF_lt π j, and_true]; split_ifs <;> ring
      simp_rw [hcond]
      rw [← Finset.expect_mul, expect_rankIn_lt Tset hj (by rw [hTcard]; exact hkr), hTcard]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_not : j ∉ Tset := by
        have hv : v j = false := (Finset.mem_filter.mp hj).2
        simp [Tset, hv]
      have hrank_ins (π : Equiv.Perm (Fin n)) :
          rankIn (insert j Tset) π j = rankIn Tset π j := by
        unfold rankIn
        congr 1
        ext b
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hb, hlt⟩
          · exact (lt_irrefl _ hlt).elim
          · exact ⟨hb, hlt⟩
        · rintro ⟨hb, hlt⟩
          exact ⟨Or.inr hb, hlt⟩
      have hcond (π : Equiv.Perm (Fin n)) :
          (if rankIn Tset π j < k ∧ rankIn Fset π j < n - k + 1 then E j else 0) =
            (if rankIn (insert j Tset) π j < k then (1 : ℝ) else 0) * E j := by
        simp only [hrankF_lt π j, and_true, hrank_ins]; split_ifs <;> ring
      simp_rw [hcond]
      have hcard_ins : (insert j Tset).card = r + 1 := by
        rw [Finset.card_insert_of_notMem hj_not, hTcard]
      rw [← Finset.expect_mul, expect_rankIn_lt (insert j Tset) (Finset.mem_insert_self j Tset)
        (by omega), hcard_ins]
      push_cast; rfl
  · -- Case `r < k`: `Tset.card = r < k`, so true-rank is always `< k`
    have hrankT_lt (π : Equiv.Perm (Fin n)) (j : Fin n) : rankIn Tset π j < k := by
      have hle : rankIn Tset π j ≤ Tset.card := Finset.card_filter_le _ _
      omega
    rw [hsplit_univ, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hcond (π : Equiv.Perm (Fin n)) :
          (if rankIn Tset π j < k ∧ rankIn Fset π j < n - k + 1 then E j else 0) =
            (if rankIn Fset π j < n - k + 1 then (1 : ℝ) else 0) * E j := by
        simp only [hrankT_lt π j, true_and]; split_ifs <;> ring
      simp_rw [hcond]
      rw [← Finset.expect_mul, expect_rankIn_lt Fset hj (by rw [hFcard]; omega), hFcard]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_not : j ∉ Fset := by
        have hv : v j = true := (Finset.mem_filter.mp hj).2
        simp [Fset, hv]
      have hrank_ins (π : Equiv.Perm (Fin n)) :
          rankIn (insert j Fset) π j = rankIn Fset π j := by
        unfold rankIn
        congr 1
        ext b
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hb, hlt⟩
          · exact (lt_irrefl _ hlt).elim
          · exact ⟨hb, hlt⟩
        · rintro ⟨hb, hlt⟩
          exact ⟨Or.inr hb, hlt⟩
      have hcond (π : Equiv.Perm (Fin n)) :
          (if rankIn Tset π j < k ∧ rankIn Fset π j < n - k + 1 then E j else 0) =
            (if rankIn (insert j Fset) π j < n - k + 1 then (1 : ℝ) else 0) * E j := by
        simp only [hrankT_lt π j, true_and, hrank_ins]; split_ifs <;> ring
      simp_rw [hcond]
      have hcard_ins : (insert j Fset).card = n - r + 1 := by
        rw [Finset.card_insert_of_notMem hj_not, hFcard]
      rw [← Finset.expect_mul, expect_rankIn_lt (insert j Fset) (Finset.mem_insert_self j Fset)
        (by omega), hcard_ins]
      push_cast; rfl

end ThresholdTree

/-! ### Directional recurrences for uniform threshold and alternating AND-OR trees -/

/-- Directional recurrence pair `(Φ_d, Ψ_d)` for the uniform threshold formula `F^d_{k,n}`
(Equation (6), `eq:recurrence`, `arxiv.tex:819-827`). -/
@[expose] noncomputable def dirRecPair (k n : ℕ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | d + 1 =>
    let p := dirRecPair k n d
    ((k : ℝ) * p.1 + ((n - k : ℝ) * ((k : ℝ) / ((k : ℝ) + 1))) * p.2,
     (((k : ℝ) - 1) * (((n : ℝ) - k + 1) / ((n : ℝ) - k + 2))) * p.1 + ((n : ℝ) - k + 1) * p.2)

/-- Expected query upper bound `Φ_d` for `true`-inputs of `F^d_{k,n}`. -/
noncomputable abbrev dirRecPhi (k n d : ℕ) : ℝ := (dirRecPair k n d).1

/-- Expected query upper bound `Ψ_d` for `false`-inputs of `F^d_{k,n}`. -/
noncomputable abbrev dirRecPsi (k n d : ℕ) : ℝ := (dirRecPair k n d).2

@[simp]
theorem dirRecPair_zero (k n : ℕ) : dirRecPair k n 0 = (1, 1) := rfl

theorem dirRecPair_succ (k n d : ℕ) :
    dirRecPair k n (d + 1) =
      ((k : ℝ) * dirRecPhi k n d +
        ((n - k : ℝ) * ((k : ℝ) / ((k : ℝ) + 1))) * dirRecPsi k n d,
       (((k : ℝ) - 1) * (((n : ℝ) - k + 1) / ((n : ℝ) - k + 2))) * dirRecPhi k n d +
        ((n : ℝ) - k + 1) * dirRecPsi k n d) := rfl

theorem dirRecPair_fst (k n d : ℕ) : (dirRecPair k n d).1 = dirRecPhi k n d := rfl

theorem dirRecPair_snd (k n d : ℕ) : (dirRecPair k n d).2 = dirRecPsi k n d := rfl

theorem dirRecPair_nonneg {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∀ d, 0 ≤ dirRecPhi k n d ∧ 0 ≤ dirRecPsi k n d
  | 0 => ⟨zero_le_one, zero_le_one⟩
  | d + 1 => by
    obtain ⟨h1, h2⟩ := dirRecPair_nonneg hk1 hkn d
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    constructor
    · dsimp [dirRecPhi, dirRecPair]
      have ha : 0 ≤ (n - k : ℝ) * ((k : ℝ) / ((k : ℝ) + 1)) :=
        mul_nonneg (by linarith) (div_nonneg (by positivity) (by positivity))
      nlinarith
    · dsimp [dirRecPsi, dirRecPair]
      have hb : 0 ≤ ((k : ℝ) - 1) * (((n : ℝ) - k + 1) / ((n : ℝ) - k + 2)) :=
        mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith))
      nlinarith

/-- Worst-case expected query upper bound for the directional algorithm on `F^d_{k,n}`:
at most `Φ_d` on every `true`-input and at most `Ψ_d` on every `false`-input. -/
theorem ThresholdTree.expectedCost_directional_uniformTree_le {k n : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∀ (d : ℕ) (x : (ThresholdTree.uniformTree k n d).Leaf → Bool),
      (ThresholdTree.directional (ThresholdTree.uniformTree k n d)).expectedCost x ≤
        cond ((ThresholdTree.uniformTree k n d).eval x) (dirRecPhi k n d) (dirRecPsi k n d)
  | 0, x => by
    dsimp only [ThresholdTree.uniformTree] at x ⊢
    rw [ThresholdTree.expectedCost_directional_leaf]
    cases x () <;> simp [dirRecPhi, dirRecPsi, dirRecPair]
  | d + 1, x => by
    dsimp only [ThresholdTree.uniformTree] at x ⊢
    have hT : (ThresholdTree.gate n k fun _ ↦ ThresholdTree.uniformTree k n d).Valid :=
      ThresholdTree.valid_uniformTree hk1 hkn (d + 1)
    rw [ThresholdTree.expectedCost_directional_gate hT x]
    set v : Fin n → Bool := fun j ↦ (ThresholdTree.uniformTree k n d).eval fun l ↦ x ⟨j, l⟩
    set r : ℕ := BitString.weight v
    have hr_le : r ≤ n := BitString.weight_le_length v
    obtain ⟨hΦ0, hΨ0⟩ := dirRecPair_nonneg hk1 hkn d
    have hih : ∀ j : Fin n,
        (ThresholdTree.directional (ThresholdTree.uniformTree k n d)).expectedCost
          (fun l ↦ x ⟨j, l⟩) ≤ cond (v j) (dirRecPhi k n d) (dirRecPsi k n d) :=
      fun j ↦ expectedCost_directional_uniformTree_le hk1 hkn d _
    have hTcard : (Finset.univ.filter fun j ↦ v j = true).card = r := rfl
    have hFcard : (Finset.univ.filter fun j ↦ v j = false).card = n - r := by
      simpa [r] using BitString.card_filter_eq_false_eq_card_sub_weight v
    rw [ThresholdTree.eval_gate, Cslib.threshold]
    split_ifs with hkr
    · -- Gate outputs `true` (`k ≤ r`)
      have heval : decide (k ≤ r) = true := decide_eq_true hkr
      rw [heval, Bool.cond_true]
      have h1 :
          ∑ j ∈ Finset.univ.filter (fun j ↦ v j = true),
            ((k : ℝ) / (r : ℝ)) *
              (ThresholdTree.directional (ThresholdTree.uniformTree k n d)).expectedCost
                (fun l ↦ x ⟨j, l⟩) ≤
          (k : ℝ) * dirRecPhi k n d := by
        calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j ↦ v j = true),
              ((k : ℝ) / (r : ℝ)) * dirRecPhi k n d :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
              (by simpa [(Finset.mem_filter.mp hj).2] using hih j) (by positivity)
          _ = (r : ℝ) * (((k : ℝ) / (r : ℝ)) * dirRecPhi k n d) := by
            rw [Finset.sum_const, hTcard, nsmul_eq_mul]
          _ = (k : ℝ) * dirRecPhi k n d := by
            have hrpos : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
            field_simp [hrpos]
      have h2 :
          ∑ j ∈ Finset.univ.filter (fun j ↦ v j = false),
            ((k : ℝ) / ((r : ℝ) + 1)) *
              (ThresholdTree.directional (ThresholdTree.uniformTree k n d)).expectedCost
                (fun l ↦ x ⟨j, l⟩) ≤
          ((n - k : ℝ) * ((k : ℝ) / ((k : ℝ) + 1))) * dirRecPsi k n d := by
        calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j ↦ v j = false),
              ((k : ℝ) / ((r : ℝ) + 1)) * dirRecPsi k n d :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
              (by simpa [(Finset.mem_filter.mp hj).2] using hih j) (by positivity)
          _ = (((n - r : ℕ) : ℝ) * ((k : ℝ) / ((r : ℝ) + 1))) * dirRecPsi k n d := by
            rw [Finset.sum_const, hFcard, nsmul_eq_mul]; ring
          _ ≤ ((n - k : ℝ) * ((k : ℝ) / ((k : ℝ) + 1))) * dirRecPsi k n d := by
            refine mul_le_mul_of_nonneg_right ?_ hΨ0
            rw [Nat.cast_sub hr_le]
            have hkrR : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
            have hrnR : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr_le
            have hfrac : (k : ℝ) / ((r : ℝ) + 1) ≤ (k : ℝ) / ((k : ℝ) + 1) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
            exact mul_le_mul (by linarith) hfrac (by positivity) (by linarith)
      dsimp only [dirRecPhi, dirRecPair]
      linarith
    · -- Gate outputs `false` (`r < k`)
      have heval : decide (k ≤ r) = false := decide_eq_false hkr
      rw [heval, Bool.cond_false]
      have h1 :
          ∑ j ∈ Finset.univ.filter (fun j ↦ v j = false),
            (((n - k + 1 : ℕ) : ℝ) / ((n - r : ℕ) : ℝ)) *
              (ThresholdTree.directional (ThresholdTree.uniformTree k n d)).expectedCost
                (fun l ↦ x ⟨j, l⟩) ≤
          ((n : ℝ) - k + 1) * dirRecPsi k n d := by
        calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j ↦ v j = false),
              (((n - k + 1 : ℕ) : ℝ) / ((n - r : ℕ) : ℝ)) * dirRecPsi k n d :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
              (by simpa [(Finset.mem_filter.mp hj).2] using hih j) (by positivity)
          _ = (((n - r : ℕ) : ℝ) * ((((n - k + 1 : ℕ) : ℝ) / ((n - r : ℕ) : ℝ)) *
              dirRecPsi k n d)) := by
            rw [Finset.sum_const, hFcard, nsmul_eq_mul]
          _ = ((n : ℝ) - k + 1) * dirRecPsi k n d := by
            have hnrpos : ((n - r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - r ≠ 0)
            have hcast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - k + 1 := by
              rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one]
            rw [hcast]
            field_simp [hnrpos]
      have h2 :
          ∑ j ∈ Finset.univ.filter (fun j ↦ v j = true),
            (((n - k + 1 : ℕ) : ℝ) / (((n - r : ℕ) : ℝ) + 1)) *
              (ThresholdTree.directional (ThresholdTree.uniformTree k n d)).expectedCost
                (fun l ↦ x ⟨j, l⟩) ≤
          (((k : ℝ) - 1) * (((n : ℝ) - k + 1) / ((n : ℝ) - k + 2))) * dirRecPhi k n d := by
        calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j ↦ v j = true),
              (((n - k + 1 : ℕ) : ℝ) / (((n - r : ℕ) : ℝ) + 1)) * dirRecPhi k n d :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
              (by simpa [(Finset.mem_filter.mp hj).2] using hih j) (by positivity)
          _ = ((r : ℝ) * (((n - k + 1 : ℕ) : ℝ) / (((n - r : ℕ) : ℝ) + 1))) * dirRecPhi k n d := by
            rw [Finset.sum_const, hTcard, nsmul_eq_mul]; ring
          _ ≤ (((k : ℝ) - 1) * (((n : ℝ) - k + 1) / ((n : ℝ) - k + 2))) * dirRecPhi k n d := by
            refine mul_le_mul_of_nonneg_right ?_ hΦ0
            have hcast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - k + 1 := by
              rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one]
            rw [hcast, Nat.cast_sub hr_le]
            have hrle : (r : ℝ) ≤ (k : ℝ) - 1 := by
              have : r ≤ k - 1 := by omega
              have hR : (r : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
              rwa [Nat.cast_sub hk1, Nat.cast_one] at hR
            have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
            have hfrac : ((n : ℝ) - k + 1) / (((n : ℝ) - r) + 1) ≤
                ((n : ℝ) - k + 1) / ((n : ℝ) - k + 2) :=
              div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
            exact mul_le_mul hrle hfrac (div_nonneg (by linarith) (by linarith)) (by linarith)
      dsimp only [dirRecPsi, dirRecPair]
      linarith

/-- Directional / generalized-cost recurrence pair `(Φ_d, Ψ_d)` for the alternating `n`-ary
AND-OR trees `F^d_{\wedge,n}` (`rootAnd = true`) and `F^d_{\vee,n}` (`rootAnd = false`)
(Equation (7), `eq:andorrec`, `arxiv.tex:848-864`). -/
@[expose] noncomputable def andOrPair (n : ℕ) : Bool → ℕ → ℝ × ℝ
  | _, 0 => (1, 1)
  | true, d + 1 =>
    let p := andOrPair n false d
    ((n : ℝ) * p.1, (((n : ℝ) - 1) / 2) * p.1 + p.2)
  | false, d + 1 =>
    let p := andOrPair n true d
    (p.1 + (((n : ℝ) - 1) / 2) * p.2, (n : ℝ) * p.2)

/-- Expected query bound `Φ^∧_d` / `Φ^∨_d` on `true`-inputs of `F^d_{∧,n}` / `F^d_{∨,n}`. -/
noncomputable abbrev andOrPhi (rootAnd : Bool) (n d : ℕ) : ℝ := (andOrPair n rootAnd d).1

/-- Expected query bound `Ψ^∧_d` / `Ψ^∨_d` on `false`-inputs of `F^d_{∧,n}` / `F^d_{∨,n}`. -/
noncomputable abbrev andOrPsi (rootAnd : Bool) (n d : ℕ) : ℝ := (andOrPair n rootAnd d).2

@[simp]
theorem andOrPair_zero (rootAnd : Bool) (n : ℕ) : andOrPair n rootAnd 0 = (1, 1) := rfl

theorem andOrPair_true_succ (n d : ℕ) :
    andOrPair n true (d + 1) =
      ((n : ℝ) * andOrPhi false n d,
       (((n : ℝ) - 1) / 2) * andOrPhi false n d + andOrPsi false n d) := rfl

theorem andOrPair_false_succ (n d : ℕ) :
    andOrPair n false (d + 1) =
      (andOrPhi true n d + (((n : ℝ) - 1) / 2) * andOrPsi true n d,
       (n : ℝ) * andOrPsi true n d) := rfl

theorem andOrPair_fst (rootAnd : Bool) (n d : ℕ) :
    (andOrPair n rootAnd d).1 = andOrPhi rootAnd n d := rfl

theorem andOrPair_snd (rootAnd : Bool) (n d : ℕ) :
    (andOrPair n rootAnd d).2 = andOrPsi rootAnd n d := rfl

theorem andOrPhi_true_succ (n d : ℕ) :
    andOrPhi true n (d + 1) = (n : ℝ) * andOrPhi false n d := rfl

theorem andOrPsi_true_succ (n d : ℕ) :
    andOrPsi true n (d + 1) = (((n : ℝ) - 1) / 2) * andOrPhi false n d + andOrPsi false n d := rfl

theorem andOrPhi_false_succ (n d : ℕ) :
    andOrPhi false n (d + 1) = andOrPhi true n d + (((n : ℝ) - 1) / 2) * andOrPsi true n d := rfl

theorem andOrPsi_false_succ (n d : ℕ) :
    andOrPsi false n (d + 1) = (n : ℝ) * andOrPsi true n d := rfl

theorem andOrPair_nonneg {n : ℕ} (hn : 1 ≤ n) :
    ∀ (rootAnd : Bool) (d : ℕ), 0 ≤ andOrPhi rootAnd n d ∧ 0 ≤ andOrPsi rootAnd n d
  | _, 0 => ⟨zero_le_one, zero_le_one⟩
  | true, d + 1 => by
    obtain ⟨h1, h2⟩ := andOrPair_nonneg hn false d
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ⟨by dsimp [andOrPhi, andOrPair]; positivity, by dsimp [andOrPsi, andOrPair]; nlinarith⟩
  | false, d + 1 => by
    obtain ⟨h1, h2⟩ := andOrPair_nonneg hn true d
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ⟨by dsimp [andOrPhi, andOrPair]; nlinarith, by dsimp [andOrPsi, andOrPair]; positivity⟩

/-- Worst-case expected query upper bound for the directional algorithm on alternating `n`-ary
AND-OR trees `F^d_{\wedge,n}` and `F^d_{\vee,n}`. -/
theorem ThresholdTree.expectedCost_directional_andOrTree_le {n : ℕ} (hn : 1 ≤ n) :
    ∀ (rootAnd : Bool) (d : ℕ) (x : (ThresholdTree.andOrTree rootAnd n d).Leaf → Bool),
      (ThresholdTree.directional (ThresholdTree.andOrTree rootAnd n d)).expectedCost x ≤
        cond ((ThresholdTree.andOrTree rootAnd n d).eval x)
          (andOrPhi rootAnd n d) (andOrPsi rootAnd n d)
  | _, 0, x => by
    dsimp only [ThresholdTree.andOrTree] at x ⊢
    rw [ThresholdTree.expectedCost_directional_leaf]
    cases x () <;> simp [andOrPhi, andOrPsi, andOrPair]
  | true, d + 1, x => by
    -- AND gate (`k = n`)
    let x' : (ThresholdTree.gate n n fun _ ↦ ThresholdTree.andOrTree false n d).Leaf → Bool := x
    have hT : (ThresholdTree.gate n n fun _ ↦ ThresholdTree.andOrTree false n d).Valid :=
      ThresholdTree.valid_andOrTree hn true (d + 1)
    change (ThresholdTree.directional
      (ThresholdTree.gate n n fun _ ↦ ThresholdTree.andOrTree false n d)).expectedCost x' ≤
      cond (ThresholdTree.eval
        (ThresholdTree.gate n n fun _ ↦ ThresholdTree.andOrTree false n d) x')
        (andOrPhi true n (d + 1)) (andOrPsi true n (d + 1))
    rw [ThresholdTree.expectedCost_directional_gate hT x']
    set v : Fin n → Bool := fun j ↦ (ThresholdTree.andOrTree false n d).eval fun l ↦ x' ⟨j, l⟩
    set r : ℕ := BitString.weight v
    have hr_le : r ≤ n := BitString.weight_le_length v
    obtain ⟨hΦ0, hΨ0⟩ := andOrPair_nonneg hn false d
    have hih : ∀ j : Fin n,
        (ThresholdTree.directional (ThresholdTree.andOrTree false n d)).expectedCost
          (fun l ↦ x' ⟨j, l⟩) ≤ cond (v j) (andOrPhi false n d) (andOrPsi false n d) :=
      fun j ↦ expectedCost_directional_andOrTree_le hn false d _
    have hTcard : (Finset.univ.filter fun j ↦ v j = true).card = r := rfl
    have hFcard : (Finset.univ.filter fun j ↦ v j = false).card = n - r := by
      simpa [r] using BitString.card_filter_eq_false_eq_card_sub_weight v
    rw [ThresholdTree.eval_gate, Cslib.threshold]
    split_ifs with hnr
    · have heval : decide (n ≤ r) = true := decide_eq_true hnr
      rw [heval, Bool.cond_true]
      have hr_eq : r = n := le_antisymm hr_le hnr
      have hFemp : Finset.univ.filter (fun j ↦ v j = false) = ∅ := by
        rw [← Finset.card_eq_zero, hFcard, hr_eq, Nat.sub_self]
      rw [hFemp, Finset.sum_empty, add_zero]
      calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j ↦ v j = true),
            ((n : ℝ) / (r : ℝ)) * andOrPhi false n d :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            (by simpa [(Finset.mem_filter.mp hj).2] using hih j) (by positivity)
        _ = (n : ℝ) * andOrPhi false n d := by
          rw [Finset.sum_const, hTcard, hr_eq, nsmul_eq_mul]
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          field_simp [hn0]
    · have heval : decide (n ≤ r) = false := decide_eq_false hnr
      rw [heval, Bool.cond_false]
      have h1 :
          ∑ j ∈ Finset.univ.filter (fun j ↦ v j = false),
            (((n - n + 1 : ℕ) : ℝ) / ((n - r : ℕ) : ℝ)) *
              (ThresholdTree.directional (ThresholdTree.andOrTree false n d)).expectedCost
                (fun l ↦ x' ⟨j, l⟩) ≤ andOrPsi false n d := by
        calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j ↦ v j = false),
              (1 / ((n - r : ℕ) : ℝ)) * andOrPsi false n d :=
            Finset.sum_le_sum fun j hj ↦ by
              have hsub : ((n - n + 1 : ℕ) : ℝ) = 1 := by simp
              rw [hsub]
              exact mul_le_mul_of_nonneg_left
                (by simpa [(Finset.mem_filter.mp hj).2] using hih j) (by positivity)
          _ = andOrPsi false n d := by
            rw [Finset.sum_const, hFcard, nsmul_eq_mul]
            have hnr0 : ((n - r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - r ≠ 0)
            field_simp [hnr0]
      have h2 :
          ∑ j ∈ Finset.univ.filter (fun j ↦ v j = true),
            (((n - n + 1 : ℕ) : ℝ) / (((n - r : ℕ) : ℝ) + 1)) *
              (ThresholdTree.directional (ThresholdTree.andOrTree false n d)).expectedCost
                (fun l ↦ x' ⟨j, l⟩) ≤ (((n : ℝ) - 1) / 2) * andOrPhi false n d := by
        calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j ↦ v j = true),
              (1 / (((n - r : ℕ) : ℝ) + 1)) * andOrPhi false n d :=
            Finset.sum_le_sum fun j hj ↦ by
              have hsub : ((n - n + 1 : ℕ) : ℝ) = 1 := by simp
              rw [hsub]
              exact mul_le_mul_of_nonneg_left
                (by simpa [(Finset.mem_filter.mp hj).2] using hih j) (by positivity)
          _ = ((r : ℝ) / (((n - r : ℕ) : ℝ) + 1)) * andOrPhi false n d := by
            rw [Finset.sum_const, hTcard, nsmul_eq_mul]; ring
          _ ≤ (((n : ℝ) - 1) / 2) * andOrPhi false n d := by
            refine mul_le_mul_of_nonneg_right ?_ hΦ0
            rw [Nat.cast_sub hr_le]
            have hr1 : (r : ℝ) ≤ (n : ℝ) - 1 := by
              have : r ≤ n - 1 := by omega
              have hR : (r : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
              rwa [Nat.cast_sub hn, Nat.cast_one] at hR
            have hden : (2 : ℝ) ≤ ((n : ℝ) - r) + 1 := by linarith
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            nlinarith
      dsimp only [andOrPsi, andOrPair]
      linarith
  | false, d + 1, x => by
    -- OR gate (`k = 1`)
    let x' : (ThresholdTree.gate n 1 fun _ ↦ ThresholdTree.andOrTree true n d).Leaf → Bool := x
    have hT : (ThresholdTree.gate n 1 fun _ ↦ ThresholdTree.andOrTree true n d).Valid :=
      ThresholdTree.valid_andOrTree hn false (d + 1)
    change (ThresholdTree.directional
      (ThresholdTree.gate n 1 fun _ ↦ ThresholdTree.andOrTree true n d)).expectedCost x' ≤
      cond (ThresholdTree.eval
        (ThresholdTree.gate n 1 fun _ ↦ ThresholdTree.andOrTree true n d) x')
        (andOrPhi false n (d + 1)) (andOrPsi false n (d + 1))
    rw [ThresholdTree.expectedCost_directional_gate hT x']
    set v : Fin n → Bool := fun j ↦ (ThresholdTree.andOrTree true n d).eval fun l ↦ x' ⟨j, l⟩
    set r : ℕ := BitString.weight v
    have hr_le : r ≤ n := BitString.weight_le_length v
    obtain ⟨hΦ0, hΨ0⟩ := andOrPair_nonneg hn true d
    have hih : ∀ j : Fin n,
        (ThresholdTree.directional (ThresholdTree.andOrTree true n d)).expectedCost
          (fun l ↦ x' ⟨j, l⟩) ≤ cond (v j) (andOrPhi true n d) (andOrPsi true n d) :=
      fun j ↦ expectedCost_directional_andOrTree_le hn true d _
    have hTcard : (Finset.univ.filter fun j ↦ v j = true).card = r := rfl
    have hFcard : (Finset.univ.filter fun j ↦ v j = false).card = n - r := by
      simpa [r] using BitString.card_filter_eq_false_eq_card_sub_weight v
    rw [ThresholdTree.eval_gate, Cslib.threshold]
    split_ifs with h1r
    · have heval : decide (1 ≤ r) = true := decide_eq_true h1r
      rw [heval, Bool.cond_true]
      have h1 :
          ∑ j ∈ Finset.univ.filter (fun j ↦ v j = true),
            ((1 : ℝ) / (r : ℝ)) *
              (ThresholdTree.directional (ThresholdTree.andOrTree true n d)).expectedCost
                (fun l ↦ x' ⟨j, l⟩) ≤ andOrPhi true n d := by
        calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j ↦ v j = true),
              ((1 : ℝ) / (r : ℝ)) * andOrPhi true n d :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
              (by simpa [(Finset.mem_filter.mp hj).2] using hih j) (by positivity)
          _ = andOrPhi true n d := by
            rw [Finset.sum_const, hTcard, nsmul_eq_mul]
            have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
            field_simp [hr0]
      have h2 :
          ∑ j ∈ Finset.univ.filter (fun j ↦ v j = false),
            ((1 : ℝ) / ((r : ℝ) + 1)) *
              (ThresholdTree.directional (ThresholdTree.andOrTree true n d)).expectedCost
                (fun l ↦ x' ⟨j, l⟩) ≤ (((n : ℝ) - 1) / 2) * andOrPsi true n d := by
        calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j ↦ v j = false),
              ((1 : ℝ) / ((r : ℝ) + 1)) * andOrPsi true n d :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
              (by simpa [(Finset.mem_filter.mp hj).2] using hih j) (by positivity)
          _ = (((n - r : ℕ) : ℝ) / ((r : ℝ) + 1)) * andOrPsi true n d := by
            rw [Finset.sum_const, hFcard, nsmul_eq_mul]; ring
          _ ≤ (((n : ℝ) - 1) / 2) * andOrPsi true n d := by
            refine mul_le_mul_of_nonneg_right ?_ hΨ0
            rw [Nat.cast_sub hr_le]
            have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1r
            have hrn : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr_le
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            nlinarith
      dsimp only [andOrPhi, andOrPair]
      simp only [Nat.cast_one]
      linarith
    · have heval : decide (1 ≤ r) = false := decide_eq_false h1r
      rw [heval, Bool.cond_false]
      have hr0 : r = 0 := by omega
      have hTemp : Finset.univ.filter (fun j ↦ v j = true) = ∅ := by
        rw [← Finset.card_eq_zero, hTcard, hr0]
      rw [hTemp, Finset.sum_empty, add_zero]
      calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j ↦ v j = false),
            (((n - 1 + 1 : ℕ) : ℝ) / ((n - 0 : ℕ) : ℝ)) * andOrPsi true n d :=
          Finset.sum_le_sum fun j hj ↦ by
            rw [hr0]
            exact mul_le_mul_of_nonneg_left
              (by simpa [(Finset.mem_filter.mp hj).2] using hih j) (by positivity)
        _ = (n : ℝ) * andOrPsi true n d := by
          rw [Finset.sum_const, hFcard, hr0, Nat.sub_zero, nsmul_eq_mul]
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          have hsub : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by
            exact_mod_cast (by omega : n - 1 + 1 = n)
          rw [hsub]
          field_simp [hn0]

/-- Upper bound on `zeroErrorComplexity` of `F^d_{k,n}` from the directional algorithm. -/
theorem zeroErrorComplexity_uniformTree_le_directional {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (d : ℕ) :
    QueryComplexity.zeroErrorComplexity (ThresholdTree.uniformTree k n d).eval ≤
      max (dirRecPhi k n d) (dirRecPsi k n d) := by
  refine QueryComplexity.zeroErrorComplexity_le
    (ThresholdTree.directional_computes (ThresholdTree.valid_uniformTree hk1 hkn d)) fun x ↦ ?_
  refine (ThresholdTree.expectedCost_directional_uniformTree_le hk1 hkn d x).trans ?_
  cases (ThresholdTree.uniformTree k n d).eval x
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- Upper bound on `zeroErrorComplexity` of `F^d_{\wedge,n}` and `F^d_{\vee,n}` from the
directional algorithm. -/
theorem zeroErrorComplexity_andOrTree_le_directional {n : ℕ} (hn : 1 ≤ n)
    (rootAnd : Bool) (d : ℕ) :
    QueryComplexity.zeroErrorComplexity (ThresholdTree.andOrTree rootAnd n d).eval ≤
      max (andOrPhi rootAnd n d) (andOrPsi rootAnd n d) := by
  refine QueryComplexity.zeroErrorComplexity_le
    (ThresholdTree.directional_computes (ThresholdTree.valid_andOrTree hn rootAnd d)) fun x ↦ ?_
  refine (ThresholdTree.expectedCost_directional_andOrTree_le hn rootAnd d x).trans ?_
  cases (ThresholdTree.andOrTree rootAnd n d).eval x
  · exact le_max_right _ _
  · exact le_max_left _ _

end Papers.arxiv_2203_17168
