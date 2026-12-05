module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miranda Christ, Mihalis Yannakakis, "The
   Smoothed Complexity of Policy Iteration for Markov Decision Processes", arXiv:2212.00083,
   https://arxiv.org/abs/2212.00083. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Simplex.Dantzig
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import PaperLib.Optimization.LinearProgramming.MdpSimplex
public import PaperLib.Probability.Control.AbsorbingMDP
public import Papers.arxiv_2212_00083.Melekopoglou
public import Papers.arxiv_2212_00083.MelekopoglouDiff
public import Papers.arxiv_2212_00083.Perturbation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: MDP-Smoothed Lower Bounds for Simplex (Bland's & Dantzig's Rules) (`arXiv:2212.00083`)

Formalizes the two simplex lower bounds of Section 6 (`simplex.tex:1-64`) using the MDP-to-LP
dictionary correspondence of `PaperLib.Optimization.LinearProgramming.MdpSimplex`:
* **Bland's pivoting rule (`simplex.tex:30-40`)**: on the primal MDP LP of the perturbed basic graph
  with `p_k = 1/2`, cost `1` at `1*`, and any structurally preserving (MDP-smoothed) perturbation
  of radius `σ < 1/2`, Bland's rule (`Dictionary.run`) takes **exact** `2^n - 1 = 2^(Ω(N))`
  pivots on an `N = 2n + 3`-vertex (`2n + 1`-dimensional, `≤ 2N`-constraint) LP.
* **Dantzig's pivoting rule (`simplex.tex:50-64`)**: on the primal MDP LP of the perturbed
  difference gadget graph with `q_i = r_i = p_k = 1/2 + 1/(2n)`, cost `1` at `1*`, `n ≥ 7`, and
  any MDP-smoothed perturbation of radius `σ < 1/(2n)` (in particular `σ = 1/N` since `N > 2n`),
  Dantzig's rule (`Dictionary.dantzigRun`) takes **exact** `2^n - 1 = 2^(Ω(√N))` pivots on an
  `N ≤ 4040 n^2 + 2n + 3`-vertex (`≤ 2N`-constraint) LP.
-/

public section

namespace Papers.arxiv_2212_00083

open PaperLib.Probability.Control
open PaperLib.Optimization.LinearProgramming
open Cslib.Algorithms.Lean.Simplex

/-! ### Abstract run-existence & deterministic `Dictionary.runWith` bridges -/

/-- Existence counterpart of `mc_lemma_switch2`: whenever `step` can always execute the highest
switchable bit flip, there exists a valid `(2^r - 1)`-step bit-flip trajectory. -/
theorem mc_exists_run {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i : Fin n, 0 < i.val → 0 < p i) (hp1 : ∀ i : Fin n, 0 < i.val → p i < 1)
    (d : (Fin n → Bool) → Fin n → ℝ)
    (hd0 : ∀ b (h0 : 0 < n), d b ⟨0, h0⟩ < 0)
    (hd : ∀ b (m : ℕ) (hm : m + 1 < n),
      d b ⟨m + 1, hm⟩ = (p ⟨m + 1, hm⟩ - if b ⟨m, by omega⟩ then 1 else 0) * d b ⟨m, by omega⟩)
    (step : (Fin n → Bool) → (Fin n → Bool) → Prop)
    (hstep : ∀ b b', step b b' →
      ∃ k : Fin n,
        ((b k = false ∧ d b k < 0) ∨ (b k = true ∧ 0 < d b k)) ∧
        (∀ j : Fin n, k < j → ¬((b j = false ∧ d b j < 0) ∨ (b j = true ∧ 0 < d b j))) ∧
        b' k = !b k ∧ ∀ j : Fin n, j ≠ k → b' j = b j)
    (hmk : ∀ (b : Fin n → Bool) (k : Fin n),
      ((b k = false ∧ d b k < 0) ∨ (b k = true ∧ 0 < d b k)) →
      (∀ j : Fin n, k < j → ¬((b j = false ∧ d b j < 0) ∨ (b j = true ∧ 0 < d b j))) →
      step b (Function.update b k (!b k))) :
    ∀ (r : ℕ) (k : Fin n), n - k.val = r →
      ∀ (b₀ : Fin n → Bool),
        (∀ j : Fin n, k < j → b₀ j = false) →
        (∀ j : Fin n, k ≤ j → (b₀ j = false ∧ d b₀ j < 0) ∨ (b₀ j = true ∧ 0 < d b₀ j)) →
        ∃ bs : ℕ → Fin n → Bool, bs 0 = b₀ ∧ ∀ t < 2 ^ r - 1, step (bs t) (bs (t + 1)) := by
  intro r
  induction r with
  | zero => intro k hk; have := k.isLt; omega
  | succ r ih =>
    intro k hk b₀ hsuf0 hall
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨fun t ↦ if t = 0 then b₀ else Function.update b₀ k (!b₀ k), rfl, fun t ht ↦ ?_⟩
      have ht0 : t = 0 := by omega
      subst ht0
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      exact hmk b₀ k (hall k le_rfl) (fun j hj ↦ by
        have := j.isLt; have : k.val < j.val := hj; omega)
    · have hk1 : k.val + 1 < n := by have := k.isLt; omega
      let k1 : Fin n := ⟨k.val + 1, hk1⟩
      have hk1_rem : n - k1.val = r := by dsimp [k1]; omega
      have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      have hkk1 : k < k1 := by change k.val < k.val + 1; omega
      have hkk1_le : k ≤ k1 := hkk1.le
      obtain ⟨bs1, hbs1_0, hrun1⟩ := ih k1 hk1_rem b₀
        (fun j hj ↦ hsuf0 j (lt_trans hkk1 hj))
        (fun j hj ↦ hall j (le_trans hkk1_le hj))
      obtain ⟨_, hfix1, hflip_k1, hsuf1_zero⟩ := mc_lemma_switch2 hp0 hp1 d hd0 hd step hstep
        r k1 hk1_rem bs1 hrun1
        (fun j hj ↦ by rw [hbs1_0]; exact hsuf0 j (lt_trans hkk1 hj))
        (fun j hj ↦ by rw [hbs1_0]; exact hall j (le_trans hkk1_le hj))
      have hmid_k1 : bs1 (2 ^ r - 1) k1 = true := by
        rw [hflip_k1, hbs1_0, hsuf0 k1 (by change k.val < k.val + 1; omega)]; rfl
      have hmid_k : bs1 (2 ^ r - 1) k = b₀ k := by
        rw [hfix1 (2 ^ r - 1) le_rfl k (by change k.val < k.val + 1; omega), hbs1_0]
      have hsame_k : ∀ (m : ℕ) (hm : m ≤ k.val),
          (0 < d b₀ ⟨m, lt_of_le_of_lt hm k.isLt⟩ ↔
            0 < d (bs1 (2 ^ r - 1)) ⟨m, lt_of_le_of_lt hm k.isLt⟩) ∧
          (d b₀ ⟨m, lt_of_le_of_lt hm k.isLt⟩ < 0 ↔
            d (bs1 (2 ^ r - 1)) ⟨m, lt_of_le_of_lt hm k.isLt⟩ < 0) := by
        have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) k.isLt
        intro m; induction m with
        | zero =>
          intro _
          exact ⟨⟨fun h ↦ absurd h (not_lt.mpr (hd0 _ hn0).le),
                  fun h ↦ absurd h (not_lt.mpr (hd0 _ hn0).le)⟩,
            ⟨fun _ ↦ hd0 _ hn0, fun _ ↦ hd0 _ hn0⟩⟩
        | succ m ihm =>
          intro hm
          have hlt : m + 1 < n := lt_of_le_of_lt hm k.isLt
          have hmlt : (⟨m, by omega⟩ : Fin n) < k1 := by change m < k.val + 1; omega
          have hih := ihm (by omega)
          rw [hd _ m hlt, hd _ m hlt, hfix1 (2 ^ r - 1) le_rfl ⟨m, by omega⟩ hmlt, hbs1_0]
          cases b₀ ⟨m, by omega⟩ with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
            have hp : 0 < p ⟨m + 1, hlt⟩ := hp0 _ (by dsimp; omega)
            exact ⟨⟨fun h ↦ mul_pos hp (hih.1.mp (pos_of_mul_pos_right h hp.le)),
                    fun h ↦ mul_pos hp (hih.1.mpr (pos_of_mul_pos_right h hp.le))⟩,
                   ⟨fun h ↦ mul_neg_of_pos_of_neg hp (hih.2.mp (neg_of_mul_neg_right h hp.le)),
                    fun h ↦ mul_neg_of_pos_of_neg hp (hih.2.mpr (neg_of_mul_neg_right h hp.le))⟩⟩
          | true =>
            simp only [↓reduceIte]
            have hp : p ⟨m + 1, hlt⟩ - 1 < 0 := sub_neg.mpr (hp1 _ (by dsimp; omega))
            exact ⟨⟨fun h ↦ mul_pos_of_neg_of_neg hp (hih.2.mp (neg_of_mul_pos_right h hp.le)),
                    fun h ↦ mul_pos_of_neg_of_neg hp (hih.2.mpr (neg_of_mul_pos_right h hp.le))⟩,
                   ⟨fun h ↦ mul_neg_of_neg_of_pos hp (hih.1.mp (pos_of_mul_neg_right h hp.le)),
                    fun h ↦ mul_neg_of_neg_of_pos hp (hih.1.mpr (pos_of_mul_neg_right h hp.le))⟩⟩
      have hsw_mid_k : (bs1 (2 ^ r - 1) k = false ∧ d (bs1 (2 ^ r - 1)) k < 0) ∨
          (bs1 (2 ^ r - 1) k = true ∧ 0 < d (bs1 (2 ^ r - 1)) k) := by
        rw [hmid_k]
        rcases hall k le_rfl with ⟨hb0, hneg⟩ | ⟨hb1, hpos⟩
        · exact .inl ⟨hb0, (hsame_k k.val le_rfl).2.mp hneg⟩
        · exact .inr ⟨hb1, (hsame_k k.val le_rfl).1.mp hpos⟩
      have hnosw_mid : ∀ j : Fin n, k < j →
          ¬((bs1 (2 ^ r - 1) j = false ∧ d (bs1 (2 ^ r - 1)) j < 0) ∨
            (bs1 (2 ^ r - 1) j = true ∧ 0 < d (bs1 (2 ^ r - 1)) j)) := by
        have hd_k1_neg : d (bs1 (2 ^ r - 1)) k1 < 0 := by
          rw [hd _ k.val hk1]
          rcases hsw_mid_k with ⟨hb0, hneg⟩ | ⟨hb1, hpos⟩
          · rw [hb0]; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
            exact mul_neg_of_pos_of_neg (hp0 _ (by dsimp; omega)) hneg
          · rw [hb1]; simp only [↓reduceIte]
            exact mul_neg_of_neg_of_pos (sub_neg.mpr (hp1 _ (by dsimp; omega))) hpos
        have hd_gt_pos : ∀ (m : ℕ) (hm : m < n), k.val + 1 < m →
            0 < d (bs1 (2 ^ r - 1)) ⟨m, hm⟩ := by
          intro m; induction m with
          | zero => intro _ h; omega
          | succ m ihm =>
            intro hm hlt
            rcases eq_or_lt_of_le (show k.val + 2 ≤ m + 1 by omega) with heq2 | hgt2
            · have hm1 : m = k.val + 1 := by omega
              subst hm1
              rw [hd _ (k.val + 1) hm, hmid_k1]
              simp only [↓reduceIte]
              exact mul_pos_of_neg_of_neg (sub_neg.mpr (hp1 _ (by dsimp; omega))) hd_k1_neg
            · rw [hd _ m hm, hsuf1_zero ⟨m, by omega⟩ (by change k.val + 1 < m; omega)]
              simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
              exact mul_pos (hp0 _ (by dsimp; omega)) (ihm (by omega) (by omega))
        intro j hj
        rcases eq_or_lt_of_le (show k.val + 1 ≤ j.val from hj) with heq | hgt
        · have hjeq : j = k1 := Fin.ext heq.symm
          rw [hjeq, hmid_k1]
          rintro (⟨h, _⟩ | ⟨_, hpos⟩)
          · exact Bool.noConfusion h
          · linarith
        · rw [hsuf1_zero j hgt]
          rintro (⟨_, hneg⟩ | ⟨h, _⟩)
          · linarith [hd_gt_pos j.val j.isLt hgt]
          · exact Bool.noConfusion h
      let mid' : Fin n → Bool := Function.update (bs1 (2 ^ r - 1)) k (!bs1 (2 ^ r - 1) k)
      have hmid_step : step (bs1 (2 ^ r - 1)) mid' := hmk _ k hsw_mid_k hnosw_mid
      have hk1_ne_k : k1 ≠ k := fun h ↦
        absurd (congr_arg Fin.val h) (by dsimp [k1]; omega)
      have hall2 : ∀ j : Fin n, k1 ≤ j →
          (mid' j = false ∧ d mid' j < 0) ∨ (mid' j = true ∧ 0 < d mid' j) := fun j hj ↦
        mc_lemma_switch1 hp0 hp1 (hd0 _) (hd0 _) (hd _) (hd _) k hsw_mid_k
          (by simp [mid'])
          (fun u hu ↦ by simp [mid', ne_of_lt hu]) hk1
          (by dsimp only [mid']; rw [Function.update_of_ne hk1_ne_k, hmid_k1])
          (fun u hu ↦ by
            dsimp only [mid']
            rw [Function.update_of_ne (fun h ↦ absurd (congr_arg Fin.val h) (by omega)),
              hsuf1_zero u hu]) j (by change k.val < j.val; have : k.val + 1 ≤ j.val := hj; omega)
      obtain ⟨bs2, hbs2_0, hrun2⟩ := ih k1 hk1_rem mid'
        (fun j hj ↦ by
          simp [mid', show j ≠
            k by intro h; exact absurd (congr_arg Fin.val h) (by dsimp [k1] at hj; omega),
            hsuf1_zero j hj])
        hall2
      refine ⟨fun t ↦ if t ≤ 2 ^ r - 1 then bs1 t else bs2 (t - 2 ^ r),
        by simp [hbs1_0], fun t ht ↦ ?_⟩
      have hpow_eq : 2 ^ (r + 1) - 1 = (2 ^ r - 1) + 1 + (2 ^ r - 1) := by
        have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
        omega
      rcases lt_trichotomy t (2 ^ r - 1) with hlt | heq | hgt
      · have hle1 : t ≤ 2 ^ r - 1 := hlt.le
        have hle2 : t + 1 ≤ 2 ^ r - 1 := by omega
        simp only [hle1, hle2, ↓reduceIte]; exact hrun1 t hlt
      · subst heq
        have hle2 : ¬((2 ^ r - 1) + 1 ≤ 2 ^ r - 1) := by omega
        simp only [le_rfl, hle2, ↓reduceIte]
        have hsub0 : (2 ^ r - 1) + 1 - 2 ^ r = 0 := by omega
        rw [hsub0, hbs2_0]; exact hmid_step
      · have hle1 : ¬(t ≤ 2 ^ r - 1) := by omega
        have hle2 : ¬(t + 1 ≤ 2 ^ r - 1) := by omega
        simp only [hle1, hle2, ↓reduceIte]
        have hsub1 : t + 1 - 2 ^ r = (t - 2 ^ r) + 1 := by omega
        rw [hsub1]; exact hrun2 (t - 2 ^ r) (by omega)

/-- General `Dictionary.runWith` execution lemma for MDP policy dictionaries:
given a sequence `πs : ℕ → Policy S A` of proper policies such that for every `t < T`, `step`
pivots `policyDictionary M (πs t)` into `policyDictionary M (πs (t + 1))`, and at `t = T`
`step` returns `.optimal`:
* for every `fuel < T`, `runWith step (policyDictionary M (πs 0)) fuel = .outOfFuel _`
  (so the simplex run requires at least `T` pivots);
* for every `fuel ≥ T`,
  `runWith step (policyDictionary M (πs 0)) fuel = .optimal (policyDictionary M (πs T))`
  (so it reaches optimality in exact `T` pivots). -/
theorem runWith_policyDictionary_exact {S : Type*} {A : S → Type*} [Fintype S] [DecidableEq S]
    [∀ s, DecidableEq (A s)] {M : AbsorbingMDP S A ℝ}
    {step : Dictionary (ActionVar M) ℝ → Step (ActionVar M)}
    {T : ℕ} {πs : ℕ → AbsorbingMDP.Policy S A}
    (hpiv : ∀ t < T, ∃ r s, step (policyDictionary M (πs t)) = .pivot r s ∧
      (policyDictionary M (πs t)).pivot r s = policyDictionary M (πs (t + 1)))
    [LinearOrder (ActionVar M)]
    (hopt : step (policyDictionary M (πs T)) = .optimal) :
    (∀ fuel < T,
      (policyDictionary M (πs 0)).runWith step fuel =
        .outOfFuel (policyDictionary M (πs fuel))) ∧
    (∀ fuel ≥ T,
      (policyDictionary M (πs 0)).runWith step fuel =
        .optimal (policyDictionary M (πs T))) := by
  suffices hgen : ∀ (k : ℕ) (t₀ : ℕ), t₀ + k ≤ T →
      (∀ fuel, fuel < k →
        (policyDictionary M (πs t₀)).runWith step fuel =
          .outOfFuel (policyDictionary M (πs (t₀ + fuel)))) ∧
      (t₀ + k = T → ∀ fuel ≥ k,
        (policyDictionary M (πs t₀)).runWith step fuel =
          .optimal (policyDictionary M (πs T))) by
    have h := hgen T 0 (by omega)
    exact ⟨fun fuel hfuel ↦ by simpa using h.1 fuel hfuel,
      fun fuel hfuel ↦ h.2 (by omega) fuel hfuel⟩
  intro k
  induction k with
  | zero =>
    intro t₀ ht₀
    refine ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun heq fuel _ ↦ ?_⟩
    have htT : t₀ = T := by omega
    subst htT
    cases fuel with
    | zero => simp [Dictionary.runWith, hopt]
    | succ f => simp [Dictionary.runWith, hopt]
  | succ k ih =>
    intro t₀ ht₀
    obtain ⟨r, s, hst, hnext⟩ := hpiv t₀ (by omega)
    have hih := ih (t₀ + 1) (by omega)
    constructor
    · intro fuel hfuel
      cases fuel with
      | zero => simp [Dictionary.runWith, hst]
      | succ f =>
        simp only [Dictionary.runWith, hst]
        have h1 := hih.1 f (by omega)
        rw [show t₀ + 1 + f = t₀ + (f + 1) by omega] at h1
        have hdec : (LinearOrder.toDecidableEq : DecidableEq (ActionVar M)) =
            Sigma.instDecidableEqSigma := Subsingleton.elim _ _
        convert h1 using 2
        rw [hdec]
        exact hnext
    · intro heq fuel hfuel
      cases fuel with
      | zero => omega
      | succ f =>
        simp only [Dictionary.runWith, hst]
        have h1 := hih.2 (by omega) f (by omega)
        have hdec : (LinearOrder.toDecidableEq : DecidableEq (ActionVar M)) =
            Sigma.instDecidableEqSigma := Subsingleton.elim _ _
        convert h1 using 2
        rw [hdec]
        exact hnext

/-! ### Section 6.1: Bland's Pivoting Rule (`simplex.tex:27-40`) -/

/-- Reverse-state linear order on `ActionVar (basicMDP ...)` placing higher-numbered min-vertices
`minV (n - 1) < minV (n - 2) < … < minV 0` FIRST, so Bland's smallest-subscript rule coincides
with Simple Policy Improvement (`simplex.tex:27-28`). -/
def basicActionVarOrd {n : ℕ} {M : AbsorbingMDP (BasicState n) (BasicAction n) ℝ}
    (x : ActionVar M) : ℕ :=
  match x.1.1, x.2 with
  | .minV k, b => 2 * (n - 1 - k.val) + (if b then 1 else 0)
  | .randV k, _ => 2 * n + k.val
  | .sink0, _ => 4 * n + 10
  | .sink1, _ => 4 * n + 11

theorem basicActionVarOrd_injective {n : ℕ} {M : AbsorbingMDP (BasicState n) (BasicAction n) ℝ} :
    Function.Injective (@basicActionVarOrd n M) := by
  rintro ⟨⟨s₁, hs₁⟩, a₁⟩ ⟨⟨s₂, hs₂⟩, a₂⟩ h
  cases s₁ <;> cases s₂ <;> simp only [basicActionVarOrd] at h
  · have h1 : a₁ = a₂ := rfl; subst h1; rfl
  · omega
  · rename_i k; have := k.isLt; omega
  · rename_i k; have :=
    k.isLt; cases a₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega
  · omega
  · have h1 : a₁ = a₂ := rfl; subst h1; rfl
  · rename_i k; have := k.isLt; omega
  · rename_i k; have :=
    k.isLt; cases a₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega
  · rename_i k; have := k.isLt; omega
  · rename_i k; have := k.isLt; omega
  · rename_i k₁ k₂
    have hk : k₁ = k₂ := Fin.ext (by omega)
    subst hk
    have ha : a₁ = a₂ := rfl; subst ha; rfl
  · rename_i k₁ k₂; have := k₁.isLt; have := k₂.isLt
    cases a₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega
  · rename_i k; have :=
    k.isLt; cases a₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega
  · rename_i k; have :=
    k.isLt; cases a₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega
  · rename_i k₁ k₂; have := k₁.isLt; have := k₂.isLt
    cases a₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega
  · rename_i k₁ k₂
    have hk : k₁ = k₂ := Fin.ext (by
      have := k₁.isLt; have := k₂.isLt
      cases a₁ <;> cases a₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega)
    subst hk
    have ha : a₁ = a₂ := by
      cases a₁ <;> cases a₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega
    subst ha; rfl

/-- Linear ordering on `ActionVar M` for any basic-graph MDP placing higher `minV` first. -/
@[instance_reducible]
def instLinearOrderBasicActionVar {n : ℕ} (M : AbsorbingMDP (BasicState n) (BasicAction n) ℝ) :
    LinearOrder (ActionVar M) :=
  LinearOrder.lift' basicActionVarOrd basicActionVarOrd_injective

/-- **Bland's Rule MDP-Smoothed Lower Bound (`simplex.tex:30-40`)**:
on the primal MDP LP of the basic graph with base probabilities `p_k = 1/2` and sink cost `c = 1`,
for EVERY structurally preserving (MDP-smoothed) perturbation of radius `σ < 1/2`:
1. The LP has `N = 2n + 3` vertices (`2n + 1` non-sink equations / dimension) and `3n + 1 ≤ 2N`
   variables/constraints.
2. Its starting dictionary `policyDictionary M' π₀` is feasible and represents the LP.
3. Bland's rule (`Dictionary.run`) takes **exact** `2^n - 1` pivots (`2^n = 2^(Ω(N))` iterations):
   every `fuel < 2^n - 1` returns `.outOfFuel`, and every `fuel ≥ 2^n - 1` returns `.optimal`. -/
theorem theorem_simplex_bland {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : σ < 1 / 2)
    (R' : AbsorbingMDP (BasicState n) (BasicAction n) ℝ)
    (hR' : WithinPerturbationRadius
      (basicRawMDP n (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)) R' σ)
    (c' : ℝ) (hc' : |c' - 1| ≤ σ) :
    let M' := R'.withReachabilityReward .sink1 (-c')
    let _ : LinearOrder (ActionVar M') := instLinearOrderBasicActionVar M'
    let π₀ : AbsorbingMDP.Policy (BasicState n) (BasicAction n) :=
      basicAllZeroPolicy n
    let D₀ := policyDictionary M' π₀
    Fintype.card (BasicState n) = 2 * n + 3 ∧
    Fintype.card (ActionVar M') ≤ 2 * Fintype.card (BasicState n) ∧
    D₀.Feasible ∧
    D₀.Represents (mdpMatrix M') (mdpRhs M') (mdpObj M') ∧
    (∃ D_opt,
      (∀ fuel < 2 ^ n - 1, ∃ D_f, D₀.run fuel = .outOfFuel D_f) ∧
      (∀ fuel ≥ 2 ^ n - 1, D₀.run fuel = .optimal D_opt)) := by
  -- Extract perturbed parameters `p' : Fin n → ℝ` with `p' k ∈ (0, 1)` and `c' > 0`!
  have hc'_pos : 0 < c' := by linarith [(abs_le.mp hc').1]
  let p' : Fin n → ℝ := fun k ↦
    if _hk0 : k.val = 0 then R'.prob (.randV ⟨1, by omega⟩) () .sink0
    else R'.prob (.randV k.succ) () (.randV ⟨k.val, by omega⟩)
  have hp'0 : ∀ k, 0 < p' k := fun k ↦ by
    dsimp only [p']; split_ifs with hk0
    · have h := hR'.2.2.2.2.2 (.randV ⟨1, by omega⟩) () .sink0
      rw [basicRawMDP_prob_randV_one _ _ _ _ rfl] at h
      simp only [↓reduceIte, show (BasicState.sink0 : BasicState n) ≠ .sink1 by simp, add_zero] at h
      linarith [(abs_le.mp h).1]
    · have h := hR'.2.2.2.2.2 (.randV k.succ) () (.randV ⟨k.val, by omega⟩)
      have hne1 : k.succ.val ≠ 0 := by rw [Fin.val_succ]; omega
      have hne2 : k.succ.val ≠ 1 := by rw [Fin.val_succ]; omega
      rw [basicRawMDP_prob_randV_gt_one _ _ _ _ hne1 hne2] at h
      have hne3 := basicChild0_ne_randV_pos (n := n) ⟨k.val + 1 - 2, by have := k.isLt; omega⟩
        (m := ⟨k.val, by omega⟩) (by dsimp; omega)
      simp only [Fin.val_succ, Nat.add_sub_cancel, ↓reduceIte] at h
      rw [ite_eq_right hne3, add_zero] at h
      linarith [(abs_le.mp h).1]
  have hp'1 : ∀ k, p' k < 1 := fun k ↦ by
    dsimp only [p']; split_ifs with hk0
    · have h := hR'.2.2.2.2.2 (.randV ⟨1, by omega⟩) () .sink0
      rw [basicRawMDP_prob_randV_one _ _ _ _ rfl] at h
      simp only [↓reduceIte, show (BasicState.sink0 : BasicState n) ≠ .sink1 by simp, add_zero] at h
      linarith [(abs_le.mp h).2]
    · have h := hR'.2.2.2.2.2 (.randV k.succ) () (.randV ⟨k.val, by omega⟩)
      have hne1 : k.succ.val ≠ 0 := by rw [Fin.val_succ]; omega
      have hne2 : k.succ.val ≠ 1 := by rw [Fin.val_succ]; omega
      rw [basicRawMDP_prob_randV_gt_one _ _ _ _ hne1 hne2] at h
      have hne3 := basicChild0_ne_randV_pos (n := n) ⟨k.val + 1 - 2, by have := k.isLt; omega⟩
        (m := ⟨k.val, by omega⟩) (by dsimp; omega)
      simp only [Fin.val_succ, Nat.add_sub_cancel, ↓reduceIte] at h
      rw [ite_eq_right hne3, add_zero] at h
      linarith [(abs_le.mp h).2]
  -- Prove `R' = basicRawMDP n p' ...` by structural preservation + `prob_sum`!
  have hR'_eq : R' = basicRawMDP n p' (fun k ↦ (hp'0 k).le) (fun k ↦ (hp'1 k).le) := by
    have hsinks : R'.sinks = (basicRawMDP n p' (fun k ↦ (hp'0 k).le) (fun k ↦ (hp'1 k).le)).sinks :=
      hR'.1
    have hrew : ∀ s a, R'.reward s a =
        (basicRawMDP n p' (fun k ↦ (hp'0 k).le) (fun k ↦ (hp'1 k).le)).reward s a :=
      fun s a ↦ hR'.2.1 s a rfl
    have hprob : ∀ s a s', R'.prob s a s' =
        (basicRawMDP n p' (fun k ↦ (hp'0 k).le) (fun k ↦ (hp'1 k).le)).prob s a s' := by
      intro s a s'
      cases s with
      | sink0 =>
        rw [R'.prob_sink _ (by rw [hR'.1, basicRawMDP_sinks]; simp),
          (basicRawMDP _ _ _ _).prob_sink _ (by rw [basicRawMDP_sinks]; simp)]
      | sink1 =>
        rw [R'.prob_sink _ (by rw [hR'.1, basicRawMDP_sinks]; simp),
          (basicRawMDP _ _ _ _).prob_sink _ (by rw [basicRawMDP_sinks]; simp)]
      | minV k =>
        cases a
        · rw [basicRawMDP_prob_minV_false]
          split_ifs with h
          · exact hR'.2.2.2.2.1 _ _ _ (by rw [basicRawMDP_prob_minV_false, ite_eq_left h])
          · exact hR'.2.2.2.1 _ _ _ (by rw [basicRawMDP_prob_minV_false, ite_eq_right h])
        · rw [basicRawMDP_prob_minV_true]
          split_ifs with h
          · exact hR'.2.2.2.2.1 _ _ _ (by rw [basicRawMDP_prob_minV_true, ite_eq_left h])
          · exact hR'.2.2.2.1 _ _ _ (by rw [basicRawMDP_prob_minV_true, ite_eq_right h])
      | randV k =>
        cases a
        by_cases hk0 : k.val = 0
        · rw [basicRawMDP_prob_randV_zero _ _ _ _ hk0]
          split_ifs with h
          · exact hR'.2.2.2.2.1 _ _ _ (by rw [basicRawMDP_prob_randV_zero _ _ _ _ hk0,
              ite_eq_left h])
          · exact hR'.2.2.2.1 _ _ _ (by rw [basicRawMDP_prob_randV_zero _ _ _ _ hk0,
              ite_eq_right h])
        · by_cases hk1 : k.val = 1
          · have hzero : ∀ u, u ≠ .sink0 → u ≠ .sink1 → R'.prob (.randV k) () u = 0 :=
            fun u hu0 hu1 ↦ hR'.2.2.2.1 _ _ _ (by
              rw [basicRawMDP_prob_randV_one _ _ _ _ hk1]; simp [hu0, hu1])
            have hsum := R'.prob_sum (.randV k) (by rw [hR'.1, basicRawMDP_sinks]; simp) ()
            have h2 : R'.prob (.randV k) () .sink0 + R'.prob (.randV k) () .sink1 = 1 := by
              rw [← hsum]
              rw [← Finset.sum_subset (s₁ := {.sink0, .sink1}) (Finset.subset_univ _)]
              · simp
              · intro u _ hu; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
                exact hzero u hu.1 hu.2
            have hp0_eq : R'.prob (.randV k) () .sink0 = p' ⟨0, by omega⟩ := by
              have hkeq : k = ⟨1, by omega⟩ := Fin.ext hk1
              rw [hkeq]; dsimp only [p']; simp
            rw [basicRawMDP_prob_randV_one _ _ _ _ hk1]
            by_cases hs0 : s' = .sink0
            · subst hs0; simp [hp0_eq]
            · by_cases hs1 : s' = .sink1
              · subst hs1; rw [ite_eq_right hs0, ite_eq_left rfl, zero_add]; linarith
              · rw [ite_eq_right hs0, ite_eq_right hs1, add_zero]
                exact hzero s' hs0 hs1
          · let t1 : BasicState n := .randV ⟨k.val - 1, by omega⟩
            let t2 : BasicState n := basicChild0 ⟨k.val - 2, by omega⟩
            have ht12 : t1 ≠ t2 :=
              basicChild0_ne_randV_pos (n := n) ⟨k.val - 2, by omega⟩ (m := ⟨k.val - 1, by omega⟩)
                (by dsimp; omega)
            have hzero : ∀ u, u ≠ t1 → u ≠ t2 → R'.prob (.randV k) () u = 0 := fun u hu1 hu2 ↦
              hR'.2.2.2.1 _ _ _ (by
                rw [basicRawMDP_prob_randV_gt_one _ _ _ _ hk0 hk1]
                dsimp only [t1, t2] at hu1 hu2; simp [hu1, hu2])
            have hsum := R'.prob_sum (.randV k) (by rw [hR'.1, basicRawMDP_sinks]; simp) ()
            have h2 : R'.prob (.randV k) () t1 + R'.prob (.randV k) () t2 = 1 := by
              rw [← hsum]
              rw [← Finset.sum_subset (s₁ := {t1, t2}) (Finset.subset_univ _)]
              · rw [Finset.sum_pair ht12]
              · intro u _ hu; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
                exact hzero u hu.1 hu.2
            have hpk_eq : R'.prob (.randV k) () t1 = p' ⟨k.val - 1, by omega⟩ := by
              have hne0 : (k.val - 1 : ℕ) ≠ 0 := by omega
              dsimp only [p', t1]; rw [dite_eq_right hne0]
              have hsucc : (⟨k.val - 1, by omega⟩ : Fin n).succ = k := Fin.ext (by simp; omega)
              rw [hsucc]
            rw [basicRawMDP_prob_randV_gt_one _ _ _ _ hk0 hk1]
            by_cases hs1 : s' = t1
            · subst hs1
              rw [ite_eq_left rfl, ite_eq_right ht12, add_zero]; exact hpk_eq
            · by_cases hs2 : s' = t2
              · subst hs2
                rw [ite_eq_right (Ne.symm ht12), ite_eq_left rfl, zero_add]; linarith
              · rw [ite_eq_right hs1, ite_eq_right hs2, add_zero]
                exact hzero s' hs1 hs2
    exact AbsorbingMDP.ext hsinks (funext₂ fun s a ↦ funext (hprob s a)) (funext₂ hrew)
  dsimp only
  rw [hR'_eq]
  clear hR' hR'_eq
  set M' := (basicRawMDP n p' (fun k ↦ (hp'0 k).le) (fun k ↦ (hp'1 k).le)).withReachabilityReward
    .sink1 (-c')
  let _ : LinearOrder (ActionVar M') := instLinearOrderBasicActionVar M'
  set π₀ : AbsorbingMDP.Policy (BasicState n) (BasicAction n) :=
    basicAllZeroPolicy n
  have hprop : ∀ π, M'.IsProper π := fun π ↦ basicMDP_isProper n p' hp'0 hp'1 c' π
  -- Cardinality bounds: `Fintype.card (BasicState n) = 2n + 3` and `card (ActionVar M') ≤ 2 * N`!
  have hcard_act : Fintype.card (ActionVar M') ≤ 2 * Fintype.card (BasicState n) := by
    calc Fintype.card (ActionVar M')
        = ∑ s : NonSink M', Fintype.card (BasicAction n s.1) := Fintype.card_sigma
      _ ≤ ∑ _s : NonSink M', 2 := Finset.sum_le_sum fun s _ ↦ card_basicAction_le s.1
      _ = 2 * Fintype.card (NonSink M') := by simp [mul_comm]
      _ ≤ 2 * Fintype.card (BasicState n) := by
            have hle := Fintype.card_subtype_le (fun s : BasicState n ↦ s ∉ M'.sinks)
            change Fintype.card (NonSink M') ≤ Fintype.card (BasicState n) at hle
            omega
  -- Construct the exact `(2^n - 1)`-step Simple PI run via `mc_exists_run`, then apply
  -- `theorem_simple`
  -- and `blandStep_policyDictionary` + `runWith_policyDictionary_exact`!
  let lift : (Fin n → Bool) → AbsorbingMDP.Policy (BasicState n) (BasicAction n) :=
    basicLiftPolicy
  let _proj : AbsorbingMDP.Policy (BasicState n) (BasicAction n) → Fin n → Bool :=
    fun π k ↦ π (.minV k)
  let d : (Fin n → Bool) → Fin n → ℝ :=
    fun b k ↦ basicDiff (fun j ↦ (hp'0 j).le) (fun j ↦ (hp'1 j).le) c' (lift b) k
  have hrun_ex : ∃ πs : ℕ → AbsorbingMDP.Policy (BasicState n) (BasicAction n),
      AbsorbingMDP.IsRun M'.IsSimpleStep π₀ (2 ^ n - 1) πs := by
    obtain ⟨bs, hbs0, hbs⟩ := mc_exists_run (fun i _ ↦ hp'0 i) (fun i _ ↦ hp'1 i) d
      (fun b h0 ↦ by
        dsimp only [d]; rw [(lemma_diff_basic hp'0 hp'1 c' (lift b)).1 h0]
        nlinarith [hp'0 ⟨0, h0⟩])
      (fun b m hm ↦ (lemma_diff_basic hp'0 hp'1 c' (lift b)).2 m hm)
      (fun b b' ↦ M'.IsSimpleStep (lift b) (lift b'))
      (fun b b' hs ↦ by
        rw [AbsorbingMDP.isSimpleStep_iff] at hs
        obtain ⟨s, hsw, hmax, himp, hfix⟩ := hs
        obtain ⟨hnon, hmin⟩ := basicMDP_switchable_iff hp'0 hp'1 c' (lift b)
        have hs_min : ∃ k : Fin n, s = .minV k := by
          by_contra hno; push Not at hno; exact hnon s hno hsw
        obtain ⟨k, rfl⟩ := hs_min
        refine ⟨k, (hmin k).mp hsw, fun j hj hswj ↦ ?_, ?_, fun j hjk ↦ ?_⟩
        · have hle := hmax (.minV j) ((hmin j).mpr hswj)
          exact absurd hj (not_lt.mpr ((basicState_minV_le_iff j k).mp hle))
        · cases h1 : b k <;> cases h2 : b' k <;> try rfl
          all_goals
            have hEq : lift b' (.minV k) = lift b (.minV k) := by
              change b' k = b k; rw [h1, h2]
            rw [hEq, (hprop (lift b)).appeal_self] at himp
            exact absurd himp (lt_irrefl _)
        · exact hfix (.minV j) (fun h ↦ hjk (BasicState.minV.inj h)))
      (fun b k hswk hmaxk ↦ by
        rw [AbsorbingMDP.isSimpleStep_iff]
        obtain ⟨hnon, hmin⟩ := basicMDP_switchable_iff hp'0 hp'1 c' (lift b)
        refine ⟨.minV k, (hmin k).mpr hswk, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
        · have ht_min : ∃ j : Fin n, t = .minV j := by
            by_contra hno; push Not at hno; exact hnon t hno ht
          obtain ⟨j, rfl⟩ := ht_min
          by_contra hgt
          have hkj : k < j := not_le.mp (mt (basicState_minV_le_iff j k).mpr hgt)
          exact hmaxk j hkj ((hmin j).mp ht)
        · have hπ := hprop (lift b)
          have happ_f : M'.appeal (lift b) (.minV k) false = M'.val (lift b) (basicChild0 k) :=
            basicMDP_appeal_minV_false ..
          have happ_t : M'.appeal (lift b) (.minV k) true = M'.val (lift b) (.randV k.succ) :=
            basicMDP_appeal_minV_true ..
          change M'.val (lift b) (.minV k) < M'.appeal (lift b) (.minV k)
            (Function.update b k (!b k) k)
          rw [Function.update_self]
          rcases hswk with ⟨hb0, hneg⟩ | ⟨hb1, hpos⟩
          · rw [hb0, Bool.not_false, ← hπ.appeal_self, show lift b (.minV k) = false from hb0,
              happ_f, happ_t]
            change M'.val (lift b) (basicChild0 k) - M'.val (lift b) (.randV k.succ) < 0 at hneg
            linarith
          · rw [hb1, Bool.not_true, ← hπ.appeal_self, show lift b (.minV k) = true from hb1,
              happ_t, happ_f]
            change 0 < M'.val (lift b) (basicChild0 k) - M'.val (lift b) (.randV k.succ) at hpos
            linarith
        · cases t with
          | minV j =>
            have hjk : j ≠ k := fun h ↦ ht (by rw [h])
            change Function.update b k (!b k) j = b j; exact Function.update_of_ne hjk _ _
          | _ => rfl)
      n ⟨0, hn⟩ (by simp) (fun _ ↦ false) (fun _ _ ↦ rfl) (fun j _ ↦ by
        left; refine ⟨rfl, ?_⟩
        change basicDiff (fun u ↦ (hp'0 u).le) (fun u ↦ (hp'1 u).le) c' (lift (fun _ ↦ false)) j < 0
        rw [lemma_diff_prod hp'0 hp'1 c' _ j]
        refine mul_neg_of_neg_of_pos (by nlinarith [hp'0 ⟨0,
          lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩])
          (Finset.prod_pos fun i _ ↦ by
            rw [show lift (fun _ ↦ false) (.minV ⟨i.val - 1, by omega⟩) = false from rfl]
            simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]; exact hp'0 i))
    refine ⟨fun t ↦ lift (bs t), ?_⟩
    rw [AbsorbingMDP.isRun_iff]
    refine ⟨?_, hbs⟩
    dsimp only [lift, π₀]; rw [hbs0, basicLiftPolicy_false]
  obtain ⟨πs, hrun⟩ := hrun_ex
  obtain ⟨_hsw_all, _, hopt_end⟩ := theorem_simple hn hp'0 hp'1 hc'_pos πs hrun
  -- Verify `blandStep` pivots `policyDictionary M' (πs t)` into `policyDictionary M' (πs (t+1))`!
  have hpiv : ∀ t < 2 ^ n - 1, ∃ r s,
      (policyDictionary M' (πs t)).blandStep = .pivot r s ∧
      (policyDictionary M' (πs t)).pivot r s = policyDictionary M' (πs (t + 1)) := by
    intro t ht
    have hstep := (AbsorbingMDP.isRun_iff ..).mp hrun |>.2 t ht
    rw [AbsorbingMDP.isSimpleStep_iff] at hstep
    obtain ⟨s, hsw, hmax, himp, hfix⟩ := hstep
    have hs_ns : s ∉ M'.sinks := ((AbsorbingMDP.switchable_iff M' (πs t) s).mp hsw).1
    have hs_min : ∃ k : Fin n, s = .minV k := by
      by_contra hno; push Not at hno
      exact (basicMDP_switchable_iff hp'0 hp'1 c' (πs t)).1 s hno hsw
    obtain ⟨k, rfl⟩ := hs_min
    let sNS : NonSink M' := ⟨.minV k, hs_ns⟩
    let a : BasicAction n sNS.1 := πs (t + 1) (.minV k)
    have hbland := blandStep_policyDictionary (hprop (πs t)) (fun _ _ ↦ hprop _)
    have hcond : M'.val (πs t) sNS.1 < M'.appeal (πs t) sNS.1 a ∧
        ∀ (u : NonSink M') (b : BasicAction n u.1),
          M'.val (πs t) u.1 < M'.appeal (πs t) u.1 b →
            (⟨sNS, a⟩ : ActionVar M') ≤ ⟨u, b⟩ := by
      refine ⟨himp, fun u b hub ↦ ?_⟩
      have hu_sw : M'.Switchable (πs t) u.1 :=
        (AbsorbingMDP.switchable_iff M' (πs t) u.1).mpr ⟨u.2, b, hub⟩
      have hu_min : ∃ j : Fin n, u.1 = .minV j := by
        by_contra hno; push Not at hno
        exact (basicMDP_switchable_iff hp'0 hp'1 c' (πs t)).1 u.1 hno hu_sw
      obtain ⟨j, huj⟩ := hu_min
      have hle_ord := hmax u.1 hu_sw
      have hjk : j.val ≤ k.val := by
        rw [huj] at hle_ord
        exact (basicState_minV_le_iff j k).mp hle_ord
      rcases lt_or_eq_of_le hjk with hlt | heq
      · change basicActionVarOrd ⟨sNS, a⟩ ≤ basicActionVarOrd ⟨u, b⟩
        rcases u with ⟨u1, hu1⟩; dsimp only at huj; subst huj
        dsimp only [basicActionVarOrd, sNS]
        cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · have hjeq : j = k := Fin.ext heq
        have hueq : u = sNS := Subtype.ext (by rw [huj, hjeq])
        subst hueq
        have hb_eq : b = a := by
          have hb_ne : b ≠ πs t (.minV k) := fun h ↦ by
            rw [h, (hprop (πs t)).appeal_self] at hub; exact lt_irrefl _ hub
          have ha_ne : a ≠ πs t (.minV k) := fun h ↦ by
            dsimp [a] at h; rw [h, (hprop (πs t)).appeal_self] at himp; exact lt_irrefl _ himp
          cases h1 : πs t (.minV k) <;> cases ha : a <;>
            (rw [h1] at hb_ne ha_ne; rw [ha] at ha_ne) <;>
            cases b <;> first | rfl | exact absurd rfl hb_ne | exact absurd rfl ha_ne
        subst hb_eq; exact le_rfl
    refine ⟨⟨sNS, πs t sNS.1⟩, ⟨sNS, a⟩, (hbland.2 sNS a).1.mpr hcond, ?_⟩
    · have hupd : Function.update (πs t) sNS.1 a = πs (t + 1) := by
        funext u
        by_cases hu : u = .minV k
        · subst hu; simp [sNS, a]
        · rw [Function.update_of_ne hu]; exact (hfix u hu).symm
      rw [← hupd]
      exact (hbland.2 sNS a).2 ((hbland.2 sNS a).1.mpr hcond)
  have hopt_dict : (policyDictionary M' (πs (2 ^ n - 1))).blandStep = .optimal :=
    (blandStep_policyDictionary (hprop (πs (2 ^ n - 1))) (fun _ _ ↦ hprop _)).1.mpr hopt_end
  have hrun_dict := runWith_policyDictionary_exact hpiv hopt_dict
  have hπ0 : πs 0 = π₀ := (AbsorbingMDP.isRun_iff ..).mp hrun |>.1
  rw [hπ0] at hrun_dict
  refine ⟨card_basicState n, hcard_act, policyDictionary_feasible (hprop π₀),
    policyDictionary_represents (hprop π₀),
    ⟨policyDictionary M' (πs (2 ^ n - 1)),
      fun fuel hfuel ↦ ⟨_, hrun_dict.1 fuel hfuel⟩,
      fun fuel hfuel ↦ hrun_dict.2 fuel hfuel⟩⟩

/-! ### Section 6.2: Dantzig's Pivoting Rule (`simplex.tex:47-64`) -/

/-- Arithmetic bound `1/2 + 1/(2n) ≤ 1` for `n ≥ 7`. -/
theorem half_add_inv2n_lt_one {n : ℕ} (hn : 7 ≤ n) :
    (1 / 2 + 1 / (2 * (n : ℝ)) : ℝ) ≤ 1 := by
  have : (1 : ℝ) / (2 * (n : ℝ)) ≤ 1 / 14 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by
      have h7 : (7 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
  linarith

/-- Helper 1 for `theorem_simplex_dantzig`: extracts perturbed `p', q', r'` and proves
`R' = differenceRawMDP n p' q' r' ...`. -/
private theorem dantzig_extract_perturbed {n : ℕ} (hn : 7 ≤ n) {σ : ℝ} (hσ : σ < 1 / (2 * (n : ℝ)))
    (R' : AbsorbingMDP (DiffState n) (DiffAction n) ℝ)
    (hR' : WithinPerturbationRadius
      (differenceRawMDP n (fun _ ↦ 1 / 2 + 1 / (2 * (n : ℝ)))
        (fun _ _ ↦ 1 / 2 + 1 / (2 * (n : ℝ))) (fun _ _ ↦ 1 / 2 + 1 / (2 * (n : ℝ)))
        (fun _ ↦ by positivity) (fun _ ↦ half_add_inv2n_lt_one hn)
        (fun _ _ ↦ by positivity) (fun _ _ ↦ half_add_inv2n_lt_one hn)
        (fun _ _ ↦ by positivity) (fun _ _ ↦ half_add_inv2n_lt_one hn)) R' σ) :
    ∃ (p' : Fin n → ℝ) (q' r' : (k : Fin n) → Fin (diffGadgetLen n k) → ℝ)
      (hp'0 : ∀ k, 0 < p' k) (hp'1 : ∀ k, p' k < 1)
      (hq'0 : ∀ k i, 0 < q' k i) (hq'1 : ∀ k i, q' k i < 1)
      (hr'0 : ∀ k i, 0 < r' k i) (hr'1 : ∀ k i, r' k i < 1),
      (∀ k, 1 / 2 < p' k ∧ p' k < 1 / 2 + 1 / (n : ℝ)) ∧
      (∀ k i, 1 / 2 < q' k i ∧ q' k i < 1 / 2 + 1 / (n : ℝ)) ∧
      (∀ k i, 1 / 2 < r' k i ∧ r' k i < 1 / 2 + 1 / (n : ℝ)) ∧
      R' = differenceRawMDP n p' q' r' (fun k ↦ (hp'0 k).le) (fun k ↦ (hp'1 k).le)
        (fun k i ↦ (hq'0 k i).le) (fun k i ↦ (hq'1 k i).le)
        (fun k i ↦ (hr'0 k i).le) (fun k i ↦ (hr'1 k i).le) := by
  have _hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1_14 : (1 : ℝ) / (2 * (n : ℝ)) ≤ 1 / 14 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by
      have h7 : (7 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
  have h2n_eq : (1 / 2 + 1 / (2 * (n : ℝ)) : ℝ) + 1 / (2 * (n : ℝ)) = 1 / 2 + 1 / (n : ℝ) := by
    field_simp; ring
  let p' : Fin n → ℝ := fun k ↦
    if _hk0 : k.val = 0 then R'.prob (.base (.randV ⟨1, by omega⟩)) () (.base .sink0)
    else R'.prob (.base (.randV k.succ)) () (.base (.randV ⟨k.val, by omega⟩))
  let q' : (k : Fin n) → Fin (diffGadgetLen n k) → ℝ := fun k i ↦
    R'.prob (.gadget k false i) () (diffChainNext k false i)
  let r' : (k : Fin n) → Fin (diffGadgetLen n k) → ℝ := fun k i ↦
    R'.prob (.gadget k true i) () (diffChainNext k true i)
  have hq'_bnd : ∀ k i, 1 / 2 < q' k i ∧ q' k i < 1 / 2 + 1 / (n : ℝ) := fun k i ↦ by
    have h := hR'.2.2.2.2.2 (.gadget k false i) () (diffChainNext k false i)
    rw [differenceRawMDP_prob_gadget] at h
    simp only [Bool.false_eq_true, ↓reduceIte, diffChainNext_ne_minV, add_zero] at h
    exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
  have hr'_bnd : ∀ k i, 1 / 2 < r' k i ∧ r' k i < 1 / 2 + 1 / (n : ℝ) := fun k i ↦ by
    have h := hR'.2.2.2.2.2 (.gadget k true i) () (diffChainNext k true i)
    rw [differenceRawMDP_prob_gadget] at h
    simp only [↓reduceIte, diffChainNext_ne_minV, add_zero] at h
    exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
  have hp'_bnd : ∀ k, 1 / 2 < p' k ∧ p' k < 1 / 2 + 1 / (n : ℝ) := fun k ↦ by
    dsimp only [p']; split_ifs with hk0
    · have h := hR'.2.2.2.2.2 (.base (.randV ⟨1, by omega⟩)) () (.base .sink0)
      rw [differenceRawMDP_prob_randV_base, basicRawMDP_prob_randV_one _ _ _ _ rfl] at h
      simp only [↓reduceIte, show (BasicState.sink0 : BasicState n) ≠ .sink1 by simp, add_zero] at h
      exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
    · have h := hR'.2.2.2.2.2 (.base (.randV k.succ)) () (.base (.randV ⟨k.val, by omega⟩))
      have hne1 : k.succ.val ≠ 0 := by rw [Fin.val_succ]; omega
      have hne2 : k.succ.val ≠ 1 := by rw [Fin.val_succ]; omega
      rw [differenceRawMDP_prob_randV_base, basicRawMDP_prob_randV_gt_one _ _ _ _ hne1 hne2] at h
      have hne3 := basicChild0_ne_randV_pos (n := n) ⟨k.val + 1 - 2, by have := k.isLt; omega⟩
        (m := ⟨k.val, by omega⟩) (by dsimp; omega)
      simp only [Fin.val_succ, Nat.add_sub_cancel, ↓reduceIte] at h
      rw [ite_eq_right hne3, add_zero] at h
      exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
  have _h1_lt : (1 : ℝ) / (n : ℝ) ≤ 1 / 7 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hp'0 : ∀ k, 0 < p' k := fun k ↦ lt_trans (by norm_num) (hp'_bnd k).1
  have hp'1 : ∀ k, p' k < 1 := fun k ↦ lt_of_lt_of_le (hp'_bnd k).2 (by linarith)
  have hq'0 : ∀ k i, 0 < q' k i := fun k i ↦ lt_trans (by norm_num) (hq'_bnd k i).1
  have hq'1 : ∀ k i, q' k i < 1 := fun k i ↦ lt_of_lt_of_le (hq'_bnd k i).2 (by linarith)
  have hr'0 : ∀ k i, 0 < r' k i := fun k i ↦ lt_trans (by norm_num) (hr'_bnd k i).1
  have hr'1 : ∀ k i, r' k i < 1 := fun k i ↦ lt_of_lt_of_le (hr'_bnd k i).2 (by linarith)
  have hR'_eq : R' = differenceRawMDP n p' q' r' (fun k ↦ (hp'0 k).le) (fun k ↦ (hp'1 k).le)
      (fun k i ↦ (hq'0 k i).le) (fun k i ↦ (hq'1 k i).le)
      (fun k i ↦ (hr'0 k i).le) (fun k i ↦ (hr'1 k i).le) := by
    have hsinks : R'.sinks =
      (differenceRawMDP n p' q' r' (fun k ↦ (hp'0 k).le) (fun k ↦ (hp'1 k).le)
        (fun k i ↦ (hq'0 k i).le) (fun k i ↦ (hq'1 k i).le)
        (fun k i ↦ (hr'0 k i).le) (fun k i ↦ (hr'1 k i).le)).sinks := hR'.1
    have hrew : ∀ s a, R'.reward s a =
        (differenceRawMDP n p' q' r' (fun k ↦ (hp'0 k).le) (fun k ↦ (hp'1 k).le)
          (fun k i ↦ (hq'0 k i).le) (fun k i ↦ (hq'1 k i).le)
          (fun k i ↦ (hr'0 k i).le) (fun k i ↦ (hr'1 k i).le)).reward s a :=
      fun s a ↦ hR'.2.1 s a rfl
    have hprob : ∀ s a s', R'.prob s a s' =
        (differenceRawMDP n p' q' r' (fun k ↦ (hp'0 k).le) (fun k ↦ (hp'1 k).le)
          (fun k i ↦ (hq'0 k i).le) (fun k i ↦ (hq'1 k i).le)
          (fun k i ↦ (hr'0 k i).le) (fun k i ↦ (hr'1 k i).le)).prob s a s' := by
      intro s a s'
      cases s with
      | gadget k side idx =>
        let t1 := diffChainNext k side idx
        let t2 : DiffState n := .base (.minV k)
        have ht12 : t1 ≠ t2 := diffChainNext_ne_minV k side idx
        have hzero : ∀ u, u ≠ t1 → u ≠ t2 → R'.prob (.gadget k side idx) () u = 0 :=
          fun u hu1 hu2 ↦ hR'.2.2.2.1 _ _ _ (by
            rw [differenceRawMDP_prob_gadget]; dsimp only [t1, t2] at hu1 hu2; simp [hu1, hu2])
        have hsum := R'.prob_sum (.gadget k side idx)
          (by rw [hR'.1, differenceRawMDP_sinks]; simp) ()
        have h2 : R'.prob (.gadget k side idx) () t1 + R'.prob (.gadget k side idx) () t2 = 1 := by
          rw [← hsum, ← Finset.sum_subset (s₁ := {t1, t2}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair ht12]
          · intro u _ hu; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
            exact hzero u hu.1 hu.2
        cases a
        rw [differenceRawMDP_prob_gadget]
        by_cases hs1 : s' = t1
        · subst hs1; rw [ite_eq_left rfl, ite_eq_right ht12, add_zero]; cases side <;> rfl
        · by_cases hs2 : s' = t2
          · subst hs2; rw [ite_eq_right (Ne.symm ht12), ite_eq_left rfl, zero_add]
            cases side <;> dsimp [q', r', t1] at h2 ⊢ <;> linarith
          · rw [ite_eq_right hs1, ite_eq_right hs2, add_zero]; exact hzero s' hs1 hs2
      | base b =>
        cases b with
        | sink0 =>
          rw [R'.prob_sink _ (by rw [hR'.1, differenceRawMDP_sinks]; simp),
            (differenceRawMDP ..).prob_sink _ (by rw [differenceRawMDP_sinks]; simp)]
        | sink1 =>
          rw [R'.prob_sink _ (by rw [hR'.1, differenceRawMDP_sinks]; simp),
            (differenceRawMDP ..).prob_sink _ (by rw [differenceRawMDP_sinks]; simp)]
        | minV k =>
          cases a
          · rw [differenceRawMDP_prob_minV_false]
            split_ifs with h
            · exact hR'.2.2.2.2.1 _ _ _ (by rw [differenceRawMDP_prob_minV_false, ite_eq_left h])
            · exact hR'.2.2.2.1 _ _ _ (by rw [differenceRawMDP_prob_minV_false, ite_eq_right h])
          · rw [differenceRawMDP_prob_minV_true]
            split_ifs with h
            · exact hR'.2.2.2.2.1 _ _ _ (by rw [differenceRawMDP_prob_minV_true, ite_eq_left h])
            · exact hR'.2.2.2.1 _ _ _ (by rw [differenceRawMDP_prob_minV_true, ite_eq_right h])
        | randV k =>
          cases a
          cases s' with
          | gadget _ _ _ =>
            exact hR'.2.2.2.1 _ _ _ (by rw [differenceRawMDP_prob_randV_gadget])
          | base b' =>
            rw [differenceRawMDP_prob_randV_base]
            by_cases hk0 : k.val = 0
            · rw [basicRawMDP_prob_randV_zero _ _ _ _ hk0]
              split_ifs with h
              · exact hR'.2.2.2.2.1 _ _ _ (by
                  rw [differenceRawMDP_prob_randV_base,
                    basicRawMDP_prob_randV_zero _ _ _ _ hk0, ite_eq_left h])
              · exact hR'.2.2.2.1 _ _ _ (by
                  rw [differenceRawMDP_prob_randV_base,
                    basicRawMDP_prob_randV_zero _ _ _ _ hk0, ite_eq_right h])
            · by_cases hk1 : k.val = 1
              · have hzero : ∀ u, u ≠ .base .sink0 → u ≠ .base .sink1 →
                    R'.prob (.base (.randV k)) () u = 0 := fun u hu0 hu1 ↦ by
                  cases u with
                  | gadget _ _ _ =>
                    exact hR'.2.2.2.1 _ _ _ (by rw [differenceRawMDP_prob_randV_gadget])
                  | base bu =>
                    exact hR'.2.2.2.1 _ _ _ (by
                      rw [differenceRawMDP_prob_randV_base,
                        basicRawMDP_prob_randV_one _ _ _ _ hk1]
                      simp [show bu ≠ .sink0 from fun h ↦ hu0 (by rw [h]),
                        show bu ≠ .sink1 from fun h ↦ hu1 (by rw [h])])
                have hsum := R'.prob_sum (.base (.randV k))
                  (by rw [hR'.1, differenceRawMDP_sinks]; simp) ()
                have h2 : R'.prob (.base (.randV k)) () (.base .sink0) +
                    R'.prob (.base (.randV k)) () (.base .sink1) = 1 := by
                  rw [← hsum, ← Finset.sum_subset (s₁ := {.base .sink0, .base .sink1})
                    (Finset.subset_univ _)]
                  · simp
                  · intro u _ hu; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
                    exact hzero u hu.1 hu.2
                have hp0_eq : R'.prob (.base (.randV k)) () (.base .sink0) = p' ⟨0, by omega⟩ := by
                  have hkeq : k = ⟨1, by omega⟩ := Fin.ext hk1
                  rw [hkeq]; dsimp only [p']; simp
                rw [basicRawMDP_prob_randV_one _ _ _ _ hk1]
                by_cases hs0 : b' = .sink0
                · subst hs0; simp [hp0_eq]
                · by_cases hs1 : b' = .sink1
                  · subst hs1; rw [ite_eq_right hs0, ite_eq_left rfl, zero_add]; linarith
                  · rw [ite_eq_right hs0, ite_eq_right hs1, add_zero]
                    exact hzero (.base b') (fun h ↦ hs0 (DiffState.base.inj h))
                      (fun h ↦ hs1 (DiffState.base.inj h))
              · let t1 : BasicState n := .randV ⟨k.val - 1, by omega⟩
                let t2 : BasicState n := basicChild0 ⟨k.val - 2, by omega⟩
                have ht12 : t1 ≠ t2 :=
                  basicChild0_ne_randV_pos (n := n) ⟨k.val - 2, by omega⟩
                    (m := ⟨k.val - 1, by omega⟩) (by dsimp; omega)
                have hzero : ∀ u, u ≠ .base t1 → u ≠ .base t2 →
                    R'.prob (.base (.randV k)) () u = 0 := fun u hu1 hu2 ↦ by
                  cases u with
                  | gadget _ _ _ =>
                    exact hR'.2.2.2.1 _ _ _ (by rw [differenceRawMDP_prob_randV_gadget])
                  | base bu =>
                    exact hR'.2.2.2.1 _ _ _ (by
                      rw [differenceRawMDP_prob_randV_base,
                        basicRawMDP_prob_randV_gt_one _ _ _ _ hk0 hk1]
                      dsimp only [t1, t2] at hu1 hu2
                      simp [show bu ≠ .randV ⟨k.val - 1, by omega⟩ from
                        fun h ↦ hu1 (by rw [h]),
                        show bu ≠ basicChild0 ⟨k.val - 2, by omega⟩ from
                        fun h ↦ hu2 (by rw [h])])
                have hsum := R'.prob_sum (.base (.randV k))
                  (by rw [hR'.1, differenceRawMDP_sinks]; simp) ()
                have h2 : R'.prob (.base (.randV k)) () (.base t1) +
                    R'.prob (.base (.randV k)) () (.base t2) = 1 := by
                  rw [← hsum, ← Finset.sum_subset (s₁ := {.base t1, .base t2})
                    (Finset.subset_univ _)]
                  · rw [Finset.sum_pair (fun h ↦ ht12 (DiffState.base.inj h))]
                  · intro u _ hu; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
                    exact hzero u hu.1 hu.2
                have hpk_eq : R'.prob (.base (.randV k)) () (.base t1) =
                    p' ⟨k.val - 1, by omega⟩ := by
                  have hne0 : (k.val - 1 : ℕ) ≠ 0 := by omega
                  dsimp only [p', t1]; rw [dite_eq_right hne0]
                  have hsucc : (⟨k.val - 1, by omega⟩ : Fin n).succ = k := Fin.ext (by simp; omega)
                  rw [hsucc]
                rw [basicRawMDP_prob_randV_gt_one _ _ _ _ hk0 hk1]
                by_cases hs1 : b' = t1
                · subst hs1; rw [ite_eq_left rfl, ite_eq_right ht12, add_zero]; exact hpk_eq
                · by_cases hs2 : b' = t2
                  · subst hs2; rw [ite_eq_right (Ne.symm ht12), ite_eq_left rfl, zero_add]; linarith
                  · rw [ite_eq_right hs1, ite_eq_right hs2, add_zero]
                    exact hzero (.base b') (fun h ↦ hs1 (DiffState.base.inj h))
                      (fun h ↦ hs2 (DiffState.base.inj h))
    exact AbsorbingMDP.ext hsinks (funext₂ fun s a ↦ funext (hprob s a)) (funext₂ hrew)
  exact ⟨p', q', r', hp'0, hp'1, hq'0, hq'1, hr'0, hr'1, hp'_bnd, hq'_bnd, hr'_bnd, hR'_eq⟩

/-- Helper 2 for `theorem_simplex_dantzig`: strict monotonicity of `|diff'|` and existence of the
`(2^n - 1)`-step Difference PI run on `differenceMDP`. -/
private theorem dantzig_exists_diff_run {n : ℕ} (hn : 7 ≤ n) {p' : Fin n → ℝ}
    {q' r' : (k : Fin n) → Fin (diffGadgetLen n k) → ℝ}
    (hp'0 : ∀ k, 0 < p' k) (hp'1 : ∀ k, p' k < 1)
    (hq'0 : ∀ k i, 0 < q' k i) (hq'1 : ∀ k i, q' k i < 1)
    (hr'0 : ∀ k i, 0 < r' k i) (hr'1 : ∀ k i, r' k i < 1)
    (hp'_bnd : ∀ k, 1 / 2 < p' k ∧ p' k < 1 / 2 + 1 / (n : ℝ))
    (hq'_bnd : ∀ k i, 1 / 2 < q' k i ∧ q' k i < 1 / 2 + 1 / (n : ℝ))
    (hr'_bnd : ∀ k i, 1 / 2 < r' k i ∧ r' k i < 1 / 2 + 1 / (n : ℝ))
    {c' : ℝ} (hc'_pos : 0 < c') :
    let M' := differenceMDP n p' q' r' (fun k ↦ (hp'0 k).le) (fun k ↦ (hp'1 k).le)
      (fun k i ↦ (hq'0 k i).le) (fun k i ↦ (hq'1 k i).le)
      (fun k i ↦ (hr'0 k i).le) (fun k i ↦ (hr'1 k i).le) c'
    (∀ (b : Fin n → Bool) (j k : Fin n), j < k →
      |M'.appeal (diffLiftPolicy b) (.base (.minV j)) false -
        M'.appeal (diffLiftPolicy b) (.base (.minV j)) true| <
      |M'.appeal (diffLiftPolicy b) (.base (.minV k)) false -
        M'.appeal (diffLiftPolicy b) (.base (.minV k)) true|) ∧
    (∃ πs : ℕ → AbsorbingMDP.Policy (DiffState n) (DiffAction n),
      AbsorbingMDP.IsRun M'.IsDifferenceStep (diffAllZeroPolicy n) (2 ^ n - 1) πs) := by
  set M' := differenceMDP n p' q' r' (fun k ↦ (hp'0 k).le) (fun k ↦ (hp'1 k).le)
    (fun k i ↦ (hq'0 k i).le) (fun k i ↦ (hq'1 k i).le)
    (fun k i ↦ (hr'0 k i).le) (fun k i ↦ (hr'1 k i).le) c'
  have hprop : ∀ π, M'.IsProper π := fun π ↦
    differenceMDP_isProper n p' q' r' hp'0 hp'1 hq'0 hq'1 hr'0 hr'1 c' π
  have hp'_lo : ∀ k : Fin n, 0 < k.val → (1 / 3 : ℝ) < p' k := fun k _ ↦
    lt_trans (by norm_num) (hp'_bnd k).1
  have hp'_hi : ∀ k : Fin n, 0 < k.val → p' k < 2 / 3 := fun k _ ↦ by
    have h2 : (1 : ℝ) / (n : ℝ) ≤ 1 / 7 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn)
    linarith [(hp'_bnd k).2]
  let d : (Fin n → Bool) → Fin n → ℝ :=
    fun b k ↦ basicDiff (fun j ↦ (hp'0 j).le) (fun j ↦ (hp'1 j).le) c' (basicLiftPolicy b) k
  have hdiff'_strict : ∀ (b : Fin n → Bool) (k : ℕ) (hk : k + 1 < n),
      |M'.appeal (diffLiftPolicy b) (.base (.minV ⟨k, by omega⟩)) false -
        M'.appeal (diffLiftPolicy b) (.base (.minV ⟨k, by omega⟩)) true| <
      |M'.appeal (diffLiftPolicy b) (.base (.minV ⟨k + 1, hk⟩)) false -
        M'.appeal (diffLiftPolicy b) (.base (.minV ⟨k + 1, hk⟩)) true| := by
    intro b k hk
    obtain ⟨_, hdb⟩ := lemma_diffbound hp'0 hp'1 hq'0 hq'1 hr'0 hr'1 c' (diffLiftPolicy b)
    have hdb_k := hdb ⟨k, by omega⟩
    have hdb_k1 := hdb ⟨k + 1, hk⟩
    rw [diffProjPolicy_diffLiftPolicy, diffLiftPolicy_minV] at hdb_k hdb_k1
    change M'.appeal (diffLiftPolicy b) (.base (.minV ⟨k, by omega⟩)) false -
        M'.appeal (diffLiftPolicy b) (.base (.minV ⟨k, by omega⟩)) true = _ at hdb_k
    change M'.appeal (diffLiftPolicy b) (.base (.minV ⟨k + 1, hk⟩)) false -
        M'.appeal (diffLiftPolicy b) (.base (.minV ⟨k + 1, hk⟩)) true = _ at hdb_k1
    rw [hdb_k, hdb_k1, (lemma_diff_basic hp'0 hp'1 c' (basicLiftPolicy b)).2 k hk,
      basicLiftPolicy_minV]
    have hdk_ne : d b ⟨k, by omega⟩ ≠ 0 := by
      have h0 : ∀ h0 : 0 < n, d b ⟨0, h0⟩ < 0 := fun h0 ↦ by
        dsimp only [d]; rw [(lemma_diff_basic hp'0 hp'1 c' (basicLiftPolicy b)).1 h0]
        nlinarith [hp'0 ⟨0, h0⟩]
      exact mc_diff_sign (fun i _ ↦ hp'0 i) (fun i _ ↦ hp'1 i) h0
        (lemma_diff_basic hp'0 hp'1 c' (basicLiftPolicy b)).2 ⟨k, by omega⟩
    have hdk_pos : 0 < |d b ⟨k, by omega⟩| := abs_pos.mpr hdk_ne
    have hp_gap : (1 / 3 : ℝ) < |p' ⟨k + 1, hk⟩ - if b ⟨k, by omega⟩ then 1 else 0| := by
      cases b ⟨k, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, abs_of_pos (hp'0 _)]
        exact hp'_lo ⟨k + 1, hk⟩ (by dsimp; omega)
      · simp only [↓reduceIte, abs_of_neg (sub_neg.mpr (hp'1 _))]
        linarith [hp'_hi ⟨k + 1, hk⟩ (by dsimp; omega)]
    have hprod_lo : (1 / 2 : ℝ) ^ (diffGadgetLen n ⟨k + 1, hk⟩) ≤
        |if b ⟨k + 1, hk⟩ then ∏ i, q' ⟨k + 1, hk⟩ i else ∏ i, r' ⟨k + 1, hk⟩ i| := by
      have hpos : 0 < (if b ⟨k + 1, hk⟩ then ∏ i, q' ⟨k + 1, hk⟩ i else ∏ i, r' ⟨k + 1, hk⟩ i) := by
        split_ifs <;> apply Finset.prod_pos <;> intro i _ <;> simp [hq'0, hr'0]
      rw [abs_of_pos hpos]; split_ifs
      · calc (1 / 2 : ℝ) ^ _ = ∏ _i : Fin (diffGadgetLen n ⟨k + 1, hk⟩), (1 / 2 : ℝ) := by simp
          _ ≤ ∏ i, q' ⟨k + 1, hk⟩ i :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) (fun i _ ↦ (hq'_bnd _ i).1.le)
      · calc (1 / 2 : ℝ) ^ _ = ∏ _i : Fin (diffGadgetLen n ⟨k + 1, hk⟩), (1 / 2 : ℝ) := by simp
          _ ≤ ∏ i, r' ⟨k + 1, hk⟩ i :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) (fun i _ ↦ (hr'_bnd _ i).1.le)
    have hprod_hi :
        |if b ⟨k, by omega⟩ then ∏ i, q' ⟨k, by omega⟩ i else ∏ i, r' ⟨k, by omega⟩ i| ≤
        (1 / 2 + 1 / (n : ℝ)) ^ (diffGadgetLen n ⟨k, by omega⟩) := by
      have hpos : 0 < (if b ⟨k, by omega⟩ then ∏ i, q' ⟨k, by omega⟩ i
          else ∏ i, r' ⟨k, by omega⟩ i) := by
        split_ifs <;> apply Finset.prod_pos <;> intro i _ <;> simp [hq'0, hr'0]
      rw [abs_of_pos hpos]; split_ifs
      · calc ∏ i, q' ⟨k, by omega⟩ i
            ≤ ∏ _i : Fin (diffGadgetLen n ⟨k, by omega⟩), (1 / 2 + 1 / (n : ℝ)) :=
              Finset.prod_le_prod₀ (fun i _ ↦ (hq'0 _ i).le) (fun i _ ↦ (hq'_bnd _ i).2.le)
          _ = (1 / 2 + 1 / (n : ℝ)) ^ _ := by simp
      · calc ∏ i, r' ⟨k, by omega⟩ i
            ≤ ∏ _i : Fin (diffGadgetLen n ⟨k, by omega⟩), (1 / 2 + 1 / (n : ℝ)) :=
              Finset.prod_le_prod₀ (fun i _ ↦ (hr'0 _ i).le) (fun i _ ↦ (hr'_bnd _ i).2.le)
          _ = (1 / 2 + 1 / (n : ℝ)) ^ _ := by simp
    have hpow_key : (1 / 2 + 1 / (n : ℝ)) ^ (diffGadgetLen n ⟨k, by omega⟩) ≤
        (1 / 2 : ℝ) ^ (diffGadgetLen n ⟨k + 1, hk⟩) * (1 / 3) := by
      have heq : n - 1 - k = (n - 1 - (k + 1)) + 1 := by omega
      rw [diffGadgetLen_eq, diffGadgetLen_eq, heq]; exact diffGadgetLenDist_pow_le (by omega) _
    rw [abs_mul, abs_mul, abs_mul]
    have h1 := lt_of_le_of_lt hpow_key (mul_lt_mul_of_pos_left hp_gap (by positivity))
    have h2 := lt_of_le_of_lt hprod_hi
      (lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hprod_lo (abs_nonneg _)))
    have hfin := mul_lt_mul_of_pos_right h2 hdk_pos
    rw [mul_assoc] at hfin
    exact hfin
  have hdiff'_mono : ∀ (b : Fin n → Bool) (j k : Fin n), j < k →
      |M'.appeal (diffLiftPolicy b) (.base (.minV j)) false -
        M'.appeal (diffLiftPolicy b) (.base (.minV j)) true| <
      |M'.appeal (diffLiftPolicy b) (.base (.minV k)) false -
        M'.appeal (diffLiftPolicy b) (.base (.minV k)) true| := by
    intro b j k hjk
    suffices h : ∀ m (k : Fin n), k.val = j.val + 1 + m →
        |M'.appeal (diffLiftPolicy b) (.base (.minV j)) false -
          M'.appeal (diffLiftPolicy b) (.base (.minV j)) true| <
        |M'.appeal (diffLiftPolicy b) (.base (.minV k)) false -
          M'.appeal (diffLiftPolicy b) (.base (.minV k)) true| from
      h (k.val - j.val - 1) k (by have : j.val < k.val := hjk; omega)
    intro m; induction m with
    | zero =>
      intro k hk
      have hlt : j.val + 1 < n := by rw [← hk]; exact k.isLt
      rw [show k = ⟨j.val + 1, hlt⟩ from Fin.ext hk]; exact hdiff'_strict b j.val hlt
    | succ m ih =>
      intro k hk
      have hk' : k.val = j.val + 1 + m + 1 := by omega
      have hlt1 : j.val + 1 + m < n := by omega
      have hlt2 : (j.val + 1 + m) + 1 < n := by rw [← hk']; exact k.isLt
      rw [show k = ⟨(j.val + 1 + m) + 1, hlt2⟩ from Fin.ext hk']
      exact lt_trans (ih ⟨j.val + 1 + m, hlt1⟩ rfl) (hdiff'_strict b (j.val + 1 + m) hlt2)
  refine ⟨hdiff'_mono, ?_⟩
  obtain ⟨bs, hbs0, hbs⟩ := mc_exists_run (fun i _ ↦ hp'0 i) (fun i _ ↦ hp'1 i) d
    (fun b h0 ↦ by
      dsimp only [d]; rw [(lemma_diff_basic hp'0 hp'1 c' (basicLiftPolicy b)).1 h0]
      nlinarith [hp'0 ⟨0, h0⟩])
    (fun b m hm ↦ (lemma_diff_basic hp'0 hp'1 c' (basicLiftPolicy b)).2 m hm)
    (fun b b' ↦ M'.IsDifferenceStep (diffLiftPolicy b) (diffLiftPolicy b'))
    (fun b b' hds ↦ by
      rw [AbsorbingMDP.isDifferenceStep_iff] at hds
      obtain ⟨s, hsw, himp, hmax, hfix⟩ := hds
      obtain ⟨_, hdb⟩ := lemma_diffbound hp'0 hp'1 hq'0 hq'1 hr'0 hr'1 c' (diffLiftPolicy b)
      have hprod_pos : ∀ k : Fin n, 0 < (if b k then ∏ i, q' k i else ∏ i, r' k i) :=
        fun k ↦ by split_ifs <;> apply Finset.prod_pos <;> intro i _ <;> simp [hq'0, hr'0]
      have hs_min : ∃ k : Fin n, s = .base (.minV k) := by
        by_contra hno; push Not at hno
        rw [AbsorbingMDP.switchable_iff] at hsw; obtain ⟨hns, a, ha⟩ := hsw
        cases s with
        | gadget _ _ _ =>
          have : diffLiftPolicy b _ = a := rfl
          rw [← this, (hprop _).appeal_self] at ha; exact lt_irrefl _ ha
        | base u =>
          cases u with
          | minV k => exact hno k rfl
          | sink0 | sink1 => exact hns (by rw [differenceMDP_sinks]; simp)
          | randV _ =>
            have : diffLiftPolicy b _ = a := rfl
            rw [← this, (hprop _).appeal_self] at ha; exact lt_irrefl _ ha
      obtain ⟨k, rfl⟩ := hs_min
      have hflip : b' k = !b k := by
        cases h1 : b k <;> cases h2 : b' k <;> try rfl
        · have hEq : diffLiftPolicy b' (.base (.minV k)) = diffLiftPolicy b (.base (.minV k)) := by
            rw [diffLiftPolicy_minV, diffLiftPolicy_minV, h1, h2]
          rw [hEq, (hprop _).appeal_self] at himp; exact absurd himp (lt_irrefl _)
        · have hEq : diffLiftPolicy b' (.base (.minV k)) = diffLiftPolicy b (.base (.minV k)) := by
            rw [diffLiftPolicy_minV, diffLiftPolicy_minV, h1, h2]
          rw [hEq, (hprop _).appeal_self] at himp; exact absurd himp (lt_irrefl _)
      have hsw_k : (b k = false ∧ d b k < 0) ∨ (b k = true ∧ 0 < d b k) := by
        cases h1 : b k with
        | false =>
          have h2 : b' k = true := by rw [hflip, h1]; rfl
          have h3 := hdb k
          rw [diffProjPolicy_diffLiftPolicy, diffLiftPolicy_minV, h1] at h3
          simp only [Bool.false_eq_true, ↓reduceIte] at h3
          rw [show diffLiftPolicy b' (.base (.minV k)) = true from h2,
            ← (hprop _).appeal_self, show diffLiftPolicy b (.base (.minV k)) =
              false from h1] at himp
          have hneg : M'.appeal (diffLiftPolicy b) (.base (.minV k)) false -
              M'.appeal (diffLiftPolicy b) (.base (.minV k)) true < 0 := by linarith
          change M'.appeal (diffLiftPolicy b) (.base (.minV k)) false -
              M'.appeal (diffLiftPolicy b) (.base (.minV k)) true = _ at h3
          rw [h3] at hneg
          exact .inl ⟨rfl, neg_of_mul_neg_right hneg (by simpa [h1] using (hprod_pos k).le)⟩
        | true =>
          have h2 : b' k = false := by rw [hflip, h1]; rfl
          have h3 := hdb k
          rw [diffProjPolicy_diffLiftPolicy, diffLiftPolicy_minV, h1] at h3
          simp only [↓reduceIte] at h3
          rw [show diffLiftPolicy b' (.base (.minV k)) = false from h2,
            ← (hprop _).appeal_self, show diffLiftPolicy b (.base (.minV k)) = true from h1] at himp
          have hpos : 0 < M'.appeal (diffLiftPolicy b) (.base (.minV k)) false -
              M'.appeal (diffLiftPolicy b) (.base (.minV k)) true := by linarith
          change M'.appeal (diffLiftPolicy b) (.base (.minV k)) false -
              M'.appeal (diffLiftPolicy b) (.base (.minV k)) true = _ at h3
          rw [h3] at hpos
          exact .inr ⟨rfl, pos_of_mul_pos_right hpos (by simpa [h1] using (hprod_pos k).le)⟩
      refine ⟨k, hsw_k, fun j hj hswj ↦ ?_, hflip,
        fun j hjk ↦ hfix (.base (.minV j)) (fun h ↦ hjk (by cases h; rfl))⟩
      have hgap_eq : ∀ u : Fin n, ((b u = false ∧ d b u < 0) ∨ (b u = true ∧ 0 < d b u)) →
          M'.appeal (diffLiftPolicy b) (.base (.minV u)) (!b u) -
            M'.val (diffLiftPolicy b) (.base (.minV u)) =
          |M'.appeal (diffLiftPolicy b) (.base (.minV u)) false -
            M'.appeal (diffLiftPolicy b) (.base (.minV u)) true| := by
        intro u hu
        rcases hu with ⟨hu0, hneg⟩ | ⟨hu1, hpos⟩
        · have h3 := hdb u
          rw [diffProjPolicy_diffLiftPolicy, diffLiftPolicy_minV, hu0] at h3
          simp only [Bool.false_eq_true, ↓reduceIte] at h3
          change M'.appeal (diffLiftPolicy b) (.base (.minV u)) false -
              M'.appeal (diffLiftPolicy b) (.base (.minV u)) true = _ at h3
          have hlt0 : M'.appeal (diffLiftPolicy b) (.base (.minV u)) false -
              M'.appeal (diffLiftPolicy b) (.base (.minV u)) true < 0 := by
            rw [h3]; exact mul_neg_of_pos_of_neg (by simpa [hu0] using hprod_pos u) hneg
          rw [← (hprop _).appeal_self, show diffLiftPolicy b (.base (.minV u)) = false from hu0,
            hu0, Bool.not_false, abs_of_neg hlt0]; ring
        · have h3 := hdb u
          rw [diffProjPolicy_diffLiftPolicy, diffLiftPolicy_minV, hu1] at h3
          simp only [↓reduceIte] at h3
          change M'.appeal (diffLiftPolicy b) (.base (.minV u)) false -
              M'.appeal (diffLiftPolicy b) (.base (.minV u)) true = _ at h3
          have hgt0 : 0 < M'.appeal (diffLiftPolicy b) (.base (.minV u)) false -
              M'.appeal (diffLiftPolicy b) (.base (.minV u)) true := by
            rw [h3]; exact mul_pos (by simpa [hu1] using hprod_pos u) hpos
          rw [← (hprop _).appeal_self, show diffLiftPolicy b (.base (.minV u)) = true from hu1,
            hu1, Bool.not_true, abs_of_pos hgt0]
      have hle := hmax (.base (.minV j)) (!b j)
      rw [show diffLiftPolicy b' (.base (.minV k)) = !b k from hflip,
        hgap_eq k hsw_k, hgap_eq j hswj] at hle
      linarith [hdiff'_mono b k j hj])
    (fun b k hswk hmaxk ↦ by
      rw [AbsorbingMDP.isDifferenceStep_iff]
      obtain ⟨_, hdb⟩ := lemma_diffbound hp'0 hp'1 hq'0 hq'1 hr'0 hr'1 c' (diffLiftPolicy b)
      have hprod_pos : ∀ u : Fin n, 0 < (if b u then ∏ i, q' u i else ∏ i, r' u i) :=
        fun u ↦ by split_ifs <;> apply Finset.prod_pos <;> intro i _ <;> simp [hq'0, hr'0]
      have hgap_k : 0 < M'.appeal (diffLiftPolicy b) (.base (.minV k)) (!b k) -
          M'.val (diffLiftPolicy b) (.base (.minV k)) ∧
          M'.appeal (diffLiftPolicy b) (.base (.minV k)) (!b k) -
            M'.val (diffLiftPolicy b) (.base (.minV k)) =
          |M'.appeal (diffLiftPolicy b) (.base (.minV k)) false -
            M'.appeal (diffLiftPolicy b) (.base (.minV k)) true| := by
        rcases hswk with ⟨hk0, hneg⟩ | ⟨hk1, hpos⟩
        · have h3 := hdb k
          rw [diffProjPolicy_diffLiftPolicy, diffLiftPolicy_minV, hk0] at h3
          simp only [Bool.false_eq_true, ↓reduceIte] at h3
          change M'.appeal (diffLiftPolicy b) (.base (.minV k)) false -
              M'.appeal (diffLiftPolicy b) (.base (.minV k)) true = _ at h3
          have hlt0 : M'.appeal (diffLiftPolicy b) (.base (.minV k)) false -
              M'.appeal (diffLiftPolicy b) (.base (.minV k)) true < 0 := by
            rw [h3]; exact mul_neg_of_pos_of_neg (by simpa [hk0] using hprod_pos k) hneg
          rw [← (hprop _).appeal_self, show diffLiftPolicy b (.base (.minV k)) = false from hk0,
            hk0, Bool.not_false, abs_of_neg hlt0]; exact ⟨by linarith, by ring⟩
        · have h3 := hdb k
          rw [diffProjPolicy_diffLiftPolicy, diffLiftPolicy_minV, hk1] at h3
          simp only [↓reduceIte] at h3
          change M'.appeal (diffLiftPolicy b) (.base (.minV k)) false -
              M'.appeal (diffLiftPolicy b) (.base (.minV k)) true = _ at h3
          have hgt0 : 0 < M'.appeal (diffLiftPolicy b) (.base (.minV k)) false -
              M'.appeal (diffLiftPolicy b) (.base (.minV k)) true := by
            rw [h3]; exact mul_pos (by simpa [hk1] using hprod_pos k) hpos
          rw [← (hprop _).appeal_self, show diffLiftPolicy b (.base (.minV k)) = true from hk1,
            hk1, Bool.not_true, abs_of_pos hgt0]; exact ⟨by linarith, rfl⟩
      refine ⟨.base (.minV k), ?_, ?_, ?_, ?_⟩
      · rw [AbsorbingMDP.switchable_iff]
        exact ⟨by rw [differenceMDP_sinks]; simp, !b k, by linarith [hgap_k.1]⟩
      · rw [diffLiftPolicy_minV, Function.update_self]; linarith [hgap_k.1]
      · intro t a
        rw [diffLiftPolicy_minV, Function.update_self]
        cases t with
        | gadget _ _ _ =>
          have : a = diffLiftPolicy b _ := rfl
          rw [this, (hprop _).appeal_self, sub_self]; exact hgap_k.1.le
        | base u =>
          cases u with
          | sink0 | sink1 | randV _ =>
            have : a = diffLiftPolicy b _ := rfl
            rw [this, (hprop _).appeal_self, sub_self]; exact hgap_k.1.le
          | minV j =>
            by_cases hact : a = b j
            · rw [hact, show b j = diffLiftPolicy b (.base (.minV j)) from rfl,
                (hprop _).appeal_self, sub_self]; exact hgap_k.1.le
            · have ha_eq : a = !b j := by cases h1 : b j <;> cases a <;> simp_all
              rw [ha_eq]
              by_cases hswj : (b j = false ∧ d b j < 0) ∨ (b j = true ∧ 0 < d b j)
              · have hjk : j ≤ k := by by_contra hlt; exact hmaxk j (not_le.mp hlt) hswj
                have hgap_j : M'.appeal (diffLiftPolicy b) (.base (.minV j)) (!b j) -
                    M'.val (diffLiftPolicy b) (.base (.minV j)) =
                    |M'.appeal (diffLiftPolicy b) (.base (.minV j)) false -
                      M'.appeal (diffLiftPolicy b) (.base (.minV j)) true| := by
                  rcases hswj with ⟨hj0, hneg⟩ | ⟨hj1, hpos⟩
                  · have h3 := hdb j
                    rw [diffProjPolicy_diffLiftPolicy, diffLiftPolicy_minV, hj0] at h3
                    simp only [Bool.false_eq_true, ↓reduceIte] at h3
                    change M'.appeal (diffLiftPolicy b) (.base (.minV j)) false -
                        M'.appeal (diffLiftPolicy b) (.base (.minV j)) true = _ at h3
                    have hlt0 : M'.appeal (diffLiftPolicy b) (.base (.minV j)) false -
                        M'.appeal (diffLiftPolicy b) (.base (.minV j)) true < 0 := by
                      rw [h3]; exact mul_neg_of_pos_of_neg (by simpa [hj0] using hprod_pos j) hneg
                    rw [← (hprop _).appeal_self,
                      show diffLiftPolicy b (.base (.minV j)) = false from hj0,
                      hj0, Bool.not_false, abs_of_neg hlt0]; ring
                  · have h3 := hdb j
                    rw [diffProjPolicy_diffLiftPolicy, diffLiftPolicy_minV, hj1] at h3
                    simp only [↓reduceIte] at h3
                    change M'.appeal (diffLiftPolicy b) (.base (.minV j)) false -
                        M'.appeal (diffLiftPolicy b) (.base (.minV j)) true = _ at h3
                    have hgt0 : 0 < M'.appeal (diffLiftPolicy b) (.base (.minV j)) false -
                        M'.appeal (diffLiftPolicy b) (.base (.minV j)) true := by
                      rw [h3]; exact mul_pos (by simpa [hj1] using hprod_pos j) hpos
                    rw [← (hprop _).appeal_self,
                      show diffLiftPolicy b (.base (.minV j)) = true from hj1,
                      hj1, Bool.not_true, abs_of_pos hgt0]
                rw [hgap_j, hgap_k.2]
                rcases eq_or_lt_of_le hjk with rfl | hlt
                · exact le_rfl
                · exact (hdiff'_mono b j k hlt).le
              · have hle0 : M'.appeal (diffLiftPolicy b) (.base (.minV j)) (!b j) -
                    M'.val (diffLiftPolicy b) (.base (.minV j)) ≤ 0 := by
                  have hne_d : d b j ≠ 0 := by
                    have h0 : ∀ h0 : 0 < n, d b ⟨0, h0⟩ < 0 := fun h0 ↦ by
                      dsimp only [d]
                      rw [(lemma_diff_basic hp'0 hp'1 c' (basicLiftPolicy b)).1 h0]
                      nlinarith [hp'0 ⟨0, h0⟩]
                    exact mc_diff_sign (fun i _ ↦ hp'0 i) (fun i _ ↦ hp'1 i) h0
                      (lemma_diff_basic hp'0 hp'1 c' (basicLiftPolicy b)).2 j
                  cases hj : b j
                  · have h3 := hdb j
                    rw [diffProjPolicy_diffLiftPolicy, diffLiftPolicy_minV, hj] at h3
                    simp only [Bool.false_eq_true, ↓reduceIte] at h3
                    change M'.appeal (diffLiftPolicy b) (.base (.minV j)) false -
                        M'.appeal (diffLiftPolicy b) (.base (.minV j)) true = _ at h3
                    have hpos : 0 < d b j := by
                      rcases lt_or_gt_of_ne hne_d with h | h
                      · exact absurd (.inl ⟨hj, h⟩) hswj
                      · exact h
                    have hgt0 : 0 < M'.appeal (diffLiftPolicy b) (.base (.minV j)) false -
                        M'.appeal (diffLiftPolicy b) (.base (.minV j)) true := by
                      rw [h3]; exact mul_pos (by simpa [hj] using hprod_pos j) hpos
                    rw [← (hprop _).appeal_self,
                      show diffLiftPolicy b (.base (.minV j)) = false from hj,
                      Bool.not_false]; linarith
                  · have h3 := hdb j
                    rw [diffProjPolicy_diffLiftPolicy, diffLiftPolicy_minV, hj] at h3
                    simp only [↓reduceIte] at h3
                    change M'.appeal (diffLiftPolicy b) (.base (.minV j)) false -
                        M'.appeal (diffLiftPolicy b) (.base (.minV j)) true = _ at h3
                    have hneg : d b j < 0 := by
                      rcases lt_or_gt_of_ne hne_d with h | h
                      · exact h
                      · exact absurd (.inr ⟨hj, h⟩) hswj
                    have hlt0 : M'.appeal (diffLiftPolicy b) (.base (.minV j)) false -
                        M'.appeal (diffLiftPolicy b) (.base (.minV j)) true < 0 := by
                      rw [h3]; exact mul_neg_of_pos_of_neg (by simpa [hj] using hprod_pos j) hneg
                    rw [← (hprop _).appeal_self,
                      show diffLiftPolicy b (.base (.minV j)) = true from hj,
                      Bool.not_true]; linarith
                linarith [hgap_k.1]
      · intro t ht
        cases t with
        | gadget _ _ _ => rfl
        | base u =>
          cases u with
          | minV j =>
            have hjk : j ≠ k := fun h ↦ ht (by rw [h])
            rw [diffLiftPolicy_minV, diffLiftPolicy_minV]; exact Function.update_of_ne hjk _ _
          | _ => rfl)
    n ⟨0, by omega⟩ (by simp) (fun _ ↦ false) (fun _ _ ↦ rfl) (fun j _ ↦ by
      left; refine ⟨rfl, ?_⟩
      change basicDiff (fun u ↦ (hp'0 u).le) (fun u ↦ (hp'1 u).le) c'
        (basicLiftPolicy (fun _ ↦ false)) j < 0
      rw [lemma_diff_prod hp'0 hp'1 c' _ j]
      refine mul_neg_of_neg_of_pos (by nlinarith [hp'0 ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩])
        (Finset.prod_pos fun i _ ↦ by
          rw [basicLiftPolicy_minV]
          simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]; exact hp'0 i))
  refine ⟨fun t ↦ diffLiftPolicy (bs t), ?_⟩
  rw [AbsorbingMDP.isRun_iff]; refine ⟨?_, hbs⟩
  rw [hbs0, diffLiftPolicy_false]

/-- **Dantzig's Rule MDP-Smoothed Lower Bound (`simplex.tex:41-64`)**:
on the primal MDP LP of the difference gadget graph (`differenceRawMDP`) with base probabilities
`1/2 + 1/(2n)` and sink cost `c = 1`, for `n ≥ 7` and EVERY structurally preserving (MDP-smoothed)
perturbation of radius `σ < 1 / (2 * n)` (which strictly exceeds `1 / N` since `N > 2n`):
1. The LP has `N ≤ 4040 n^2 + 2n + 3` vertices (`O(n^2)` dimension) and at most `2N` variables.
2. Its starting dictionary `policyDictionary M' π₀` is feasible and represents the LP.
3. Dantzig's rule (`Dictionary.dantzigRun`, for ANY tie-breaking linear order on `ActionVar M'`)
   takes **exact** `2^n - 1` pivots (`2^n = 2^(Ω(√N))` iterations): every `fuel < 2^n - 1` returns
   `.outOfFuel`, and every `fuel ≥ 2^n - 1` returns `.optimal`. -/
theorem theorem_simplex_dantzig {n : ℕ} (hn : 7 ≤ n) {σ : ℝ}
    (hσ : σ < 1 / (2 * (n : ℝ)))
    (R' : AbsorbingMDP (DiffState n) (DiffAction n) ℝ)
    (hR' : WithinPerturbationRadius
      (differenceRawMDP n (fun _ ↦ 1 / 2 + 1 / (2 * (n : ℝ)))
        (fun _ _ ↦ 1 / 2 + 1 / (2 * (n : ℝ))) (fun _ _ ↦ 1 / 2 + 1 / (2 * (n : ℝ)))
        (fun _ ↦ by positivity) (fun _ ↦ half_add_inv2n_lt_one hn)
        (fun _ _ ↦ by positivity) (fun _ _ ↦ half_add_inv2n_lt_one hn)
        (fun _ _ ↦ by positivity) (fun _ _ ↦ half_add_inv2n_lt_one hn)) R' σ)
    (c' : ℝ) (hc' : |c' - 1| ≤ σ)
    [LinearOrder (ActionVar (R'.withReachabilityReward (.base .sink1) (-c')))] :
    let M' := R'.withReachabilityReward (.base .sink1) (-c')
    let π₀ : AbsorbingMDP.Policy (DiffState n) (DiffAction n) :=
      diffAllZeroPolicy n
    let D₀ := policyDictionary M' π₀
    Fintype.card (DiffState n) ≤ 4040 * n ^ 2 + 2 * n + 3 ∧
    1 / (Fintype.card (DiffState n) : ℝ) < 1 / (2 * (n : ℝ)) ∧
    Fintype.card (ActionVar M') ≤ 2 * Fintype.card (DiffState n) ∧
    D₀.Feasible ∧
    D₀.Represents (mdpMatrix M') (mdpRhs M') (mdpObj M') ∧
    (∃ D_opt,
      (∀ fuel < 2 ^ n - 1, ∃ D_f, D₀.dantzigRun fuel = .outOfFuel D_f) ∧
      (∀ fuel ≥ 2 ^ n - 1, D₀.dantzigRun fuel = .optimal D_opt)) := by
  have _hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1_14 : (1 : ℝ) / (2 * (n : ℝ)) ≤ 1 / 14 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by
      have h7 : (7 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
  have hc'_pos : 0 < c' := by linarith [(abs_le.mp hc').1]
  obtain ⟨p', q', r', hp'0, hp'1, hq'0, hq'1, hr'0, hr'1, hp'_bnd, hq'_bnd, hr'_bnd, hR'_eq⟩ :=
    dantzig_extract_perturbed hn hσ R' hR'
  clear hR'
  revert ‹LinearOrder (ActionVar (R'.withReachabilityReward (.base .sink1) (-c')))›
  rw [hR'_eq]
  intro instLO
  set M' := differenceMDP n p' q' r' (fun k ↦ (hp'0 k).le) (fun k ↦ (hp'1 k).le)
    (fun k i ↦ (hq'0 k i).le) (fun k i ↦ (hq'1 k i).le)
    (fun k i ↦ (hr'0 k i).le) (fun k i ↦ (hr'1 k i).le) c'
  let _ : LinearOrder (ActionVar M') := instLO
  set π₀ : AbsorbingMDP.Policy (DiffState n) (DiffAction n) := diffAllZeroPolicy n
  have hprop : ∀ π, M'.IsProper π := fun π ↦
    differenceMDP_isProper n p' q' r' hp'0 hp'1 hq'0 hq'1 hr'0 hr'1 c' π
  have hcard_le := (card_diffState_le (by omega : 3 ≤ n)).2
  have hcard_ge : 2 * n + 3 ≤ Fintype.card (DiffState n) := by
    rw [(card_diffState_le (by omega : 3 ≤ n)).1]; omega
  have hN_gt : (2 * (n : ℝ)) < (Fintype.card (DiffState n) : ℝ) := by
    have : (2 * n + 3 : ℝ) ≤ (Fintype.card (DiffState n) : ℝ) := by exact_mod_cast hcard_ge
    linarith
  have h1N_lt : 1 / (Fintype.card (DiffState n) : ℝ) < 1 / (2 * (n : ℝ)) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) hN_gt
  have hcard_act : Fintype.card (ActionVar M') ≤ 2 * Fintype.card (DiffState n) := by
    calc Fintype.card (ActionVar M')
        = ∑ s : NonSink M', Fintype.card (DiffAction n s.1) := Fintype.card_sigma
      _ ≤ ∑ _s : NonSink M', 2 := Finset.sum_le_sum fun s _ ↦ card_diffAction_le s.1
      _ = 2 * Fintype.card (NonSink M') := by simp [mul_comm]
      _ ≤ 2 * Fintype.card (DiffState n) := by
            have hle := Fintype.card_subtype_le (fun s : DiffState n ↦ s ∉ M'.sinks)
            change Fintype.card (NonSink M') ≤ Fintype.card (DiffState n) at hle
            omega
  obtain ⟨hdiff'_mono, πs, hrun⟩ :=
    dantzig_exists_diff_run hn hp'0 hp'1 hq'0 hq'1 hr'0 hr'1 hp'_bnd hq'_bnd hr'_bnd hc'_pos
  have hp'_lo : ∀ k : Fin n, 0 < k.val → (1 / 3 : ℝ) < p' k := fun k _ ↦
    lt_trans (by norm_num) (hp'_bnd k).1
  have hp'_hi : ∀ k : Fin n, 0 < k.val → p' k < 2 / 3 := fun k _ ↦ by
    have h2 : (1 : ℝ) / (n : ℝ) ≤ 1 / 7 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn)
    linarith [(hp'_bnd k).2]
  obtain ⟨_, _, hopt_end⟩ := theorem_difference (by omega : 3 ≤ n) hp'0 hp'1 hp'_lo hp'_hi
    (fun k i ↦ (hq'_bnd k i).1) (fun k i ↦ (hq'_bnd k i).2)
    (fun k i ↦ (hr'_bnd k i).1) (fun k i ↦ (hr'_bnd k i).2) hc'_pos πs hrun
  have hpiv : ∀ t < 2 ^ n - 1, ∃ r s,
      (policyDictionary M' (πs t)).dantzigStep = .pivot r s ∧
      (policyDictionary M' (πs t)).pivot r s = policyDictionary M' (πs (t + 1)) := by
    intro t ht
    have hstep := (AbsorbingMDP.isRun_iff ..).mp hrun |>.2 t ht
    rw [AbsorbingMDP.isDifferenceStep_iff] at hstep
    obtain ⟨s, hsw, himp, hmax, hfix⟩ := hstep
    have hs_ns : s ∉ M'.sinks := ((AbsorbingMDP.switchable_iff M' (πs t) s).mp hsw).1
    have hs_min : ∃ k : Fin n, s = .base (.minV k) := by
      by_contra hno; push Not at hno
      rw [AbsorbingMDP.switchable_iff] at hsw; obtain ⟨hns, a, ha⟩ := hsw
      cases s with
      | gadget _ _ _ =>
        have : πs t _ = a := rfl; rw [← this, (hprop _).appeal_self] at ha; exact lt_irrefl _ ha
      | base u =>
        cases u with
        | minV k => exact hno k rfl
        | sink0 | sink1 => exact hns (by rw [differenceMDP_sinks]; simp)
        | randV _ =>
          have : πs t _ = a := rfl; rw [← this, (hprop _).appeal_self] at ha; exact lt_irrefl _ ha
    obtain ⟨k, rfl⟩ := hs_min
    let sNS : NonSink M' := ⟨.base (.minV k), hs_ns⟩
    let a : DiffAction n sNS.1 := πs (t + 1) (.base (.minV k))
    have hdantzig := dantzigStep_policyDictionary (hprop (πs t)) (fun _ _ ↦ hprop _)
    have htie : ∀ (u : NonSink M') (b : DiffAction n u.1),
        M'.appeal (πs t) u.1 b - M'.val (πs t) u.1 =
        M'.appeal (πs t) sNS.1 a - M'.val (πs t) sNS.1 →
        (⟨sNS, a⟩ : ActionVar M') ≤ ⟨u, b⟩ := by
      intro u b heq
      have hub : M'.val (πs t) u.1 < M'.appeal (πs t) u.1 b := by linarith
      have hu_min : ∃ j : Fin n, u.1 = .base (.minV j) := by
        by_contra hno; push Not at hno
        rcases u with ⟨u1, hu1⟩; dsimp only at hub
        cases u1 with
        | gadget _ _ _ =>
          have : πs t _ = b := rfl
          rw [← this, (hprop _).appeal_self] at hub; exact lt_irrefl _ hub
        | base bu =>
          cases bu with
          | minV j => exact hno j rfl
          | sink0 | sink1 => exact hu1 (by rw [differenceMDP_sinks]; simp)
          | randV _ =>
            have : πs t _ = b := rfl
            rw [← this, (hprop _).appeal_self] at hub; exact lt_irrefl _ hub
      obtain ⟨j, huj⟩ := hu_min
      have hjk : j = k := by
        by_contra hne
        let bv : Fin n → Bool := fun i ↦ πs t (.base (.minV i))
        have hlift_eq : diffLiftPolicy bv = πs t := by
          funext x; cases x with
          | gadget _ _ _ => rfl
          | base bx => cases bx <;> rfl
        have hgap_abs : ∀ (i : Fin n) (act : Bool),
            M'.val (πs t) (.base (.minV i)) < M'.appeal (πs t) (.base (.minV i)) act →
            M'.appeal (πs t) (.base (.minV i)) act - M'.val (πs t) (.base (.minV i)) =
            |M'.appeal (diffLiftPolicy bv) (.base (.minV i)) false -
              M'.appeal (diffLiftPolicy bv) (.base (.minV i)) true| := by
          intro i act hlt
          rw [hlift_eq]
          cases hpi : πs t (.base (.minV i)) <;> cases act
          · rw [← hpi, (hprop _).appeal_self] at hlt; exact absurd hlt (lt_irrefl _)
          · rw [← (hprop _).appeal_self, hpi] at hlt ⊢
            rw [abs_of_neg (by linarith)]; ring
          · rw [← (hprop _).appeal_self, hpi] at hlt ⊢
            rw [abs_of_pos (by linarith)]
          · rw [← hpi, (hprop _).appeal_self] at hlt; exact absurd hlt (lt_irrefl _)
        have hle1 : M'.appeal (πs t) u.1 b - M'.val (πs t) u.1 =
            |M'.appeal (diffLiftPolicy bv) (.base (.minV j)) false -
              M'.appeal (diffLiftPolicy bv) (.base (.minV j)) true| := by
          rcases u with ⟨u1, hu1⟩; dsimp only at huj; subst huj; exact hgap_abs j b hub
        have hle2 : M'.appeal (πs t) sNS.1 a - M'.val (πs t) sNS.1 =
            |M'.appeal (diffLiftPolicy bv) (.base (.minV k)) false -
              M'.appeal (diffLiftPolicy bv) (.base (.minV k)) true| := hgap_abs k a himp
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [hdiff'_mono bv j k hlt]
        · linarith [hdiff'_mono bv k j hgt]
      rw [hjk] at huj
      have hueq : u = sNS := Subtype.ext huj
      subst hueq
      have hb_eq : b = a := by
        have hb_ne : b ≠ πs t (.base (.minV k)) := fun h ↦ by
          rw [h, (hprop _).appeal_self] at hub; exact lt_irrefl _ hub
        have ha_ne : a ≠ πs t (.base (.minV k)) := fun h ↦ by
          dsimp [a] at h; rw [h, (hprop _).appeal_self] at himp; exact lt_irrefl _ himp
        cases h1 : πs t (.base (.minV k)) <;> cases ha : a <;>
          (rw [h1] at hb_ne ha_ne; rw [ha] at ha_ne) <;>
          cases b <;> first | rfl | exact absurd rfl hb_ne | exact absurd rfl ha_ne
      subst hb_eq; exact le_rfl
    refine ⟨⟨sNS, πs t sNS.1⟩, ⟨sNS, a⟩, ?_, ?_⟩
    · rw [(hdantzig.2 sNS a).1]
      exact ⟨himp, fun u b ↦ hmax u.1 b, htie⟩
    · have hupd : Function.update (πs t) sNS.1 a = πs (t + 1) := by
        funext u
        by_cases hu : u = .base (.minV k)
        · subst hu; simp [sNS, a]
        · rw [Function.update_of_ne hu]; exact (hfix u hu).symm
      rw [← hupd]
      exact (hdantzig.2 sNS a).2 ((hdantzig.2 sNS a).1.mpr ⟨himp, fun u b ↦ hmax u.1 b, htie⟩)
  have hopt_dict : (policyDictionary M' (πs (2 ^ n - 1))).dantzigStep = .optimal :=
    (dantzigStep_policyDictionary (hprop (πs (2 ^ n - 1))) (fun _ _ ↦ hprop _)).1.mpr hopt_end
  have hrun_dict := runWith_policyDictionary_exact hpiv hopt_dict
  have hπ0 : πs 0 = π₀ := (AbsorbingMDP.isRun_iff ..).mp hrun |>.1
  rw [hπ0] at hrun_dict
  refine ⟨hcard_le, h1N_lt, hcard_act, policyDictionary_feasible (hprop π₀),
    policyDictionary_represents (hprop π₀),
    ⟨policyDictionary M' (πs (2 ^ n - 1)),
      fun fuel hfuel ↦ ⟨_, hrun_dict.1 fuel hfuel⟩,
      fun fuel hfuel ↦ hrun_dict.2 fuel hfuel⟩⟩

end Papers.arxiv_2212_00083
