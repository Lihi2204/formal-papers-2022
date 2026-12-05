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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import PaperLib.Probability.Control.AbsorbingMDP
public import Papers.arxiv_2212_00083.Perturbation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1–5.2: Smoothed Lower Bounds for Simple & Topological PI (`arXiv:2212.00083`)

Formalizes the smoothed Melekopoglou–Condon constructions of Sections 5.1 and 5.2
(`melekopoglou.tex:1-138`):
* Section 5.1: Basic graph, `lemma:diff`, `lemma:switch1`, `lemma:switch2`, and `thm:simple`.
* Section 5.2: Topological graph and `thm:topological`.
(Section 5.3, Difference PI, lives in `MelekopoglouDiff.lean`.)
-/

public section

namespace Papers.arxiv_2212_00083

open PaperLib.Probability.Control
open Matrix

/-! ### Abstract Melekopoglou–Condon switching-sequence engine -/

/-- An abstract bit-flip sequence on `Fin n` obeys the Melekopoglou–Condon sign dynamics whenever
each bit `k` is switchable iff `bits k = false ∧ diff k < 0` or `bits k = true ∧ diff k > 0`, and
`diff` obeys the product recurrence with `diff 0 < 0` and `p i ∈ (0, 1)` for `i > 0`. -/
theorem mc_diff_sign {n : ℕ} {p : Fin n → ℝ} (hp0 : ∀ i : Fin n, 0 < i.val → 0 < p i)
    (hp1 : ∀ i : Fin n, 0 < i.val → p i < 1) {bits : Fin n → Bool} {d : Fin n → ℝ}
    (hd0 : ∀ h0 : 0 < n, d ⟨0, h0⟩ < 0)
    (hd : ∀ (k : ℕ) (hk : k + 1 < n),
      d ⟨k + 1, hk⟩ = (p ⟨k + 1, hk⟩ - if bits ⟨k, by omega⟩ then 1 else 0) *
        d ⟨k, by omega⟩) :
    ∀ k : Fin n, d k ≠ 0 := by
  intro k
  induction hkval : k.val generalizing k with
  | zero =>
    have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hk0 : k = ⟨0, hn0⟩ := Fin.ext hkval
    rw [hk0]; exact ne_of_lt (hd0 hn0)
  | succ m ih =>
    have hlt : m + 1 < n := by rw [← hkval]; exact k.isLt
    have heq : k = ⟨m + 1, hlt⟩ := Fin.ext hkval
    rw [heq, hd m hlt]
    apply mul_ne_zero
    · cases bits ⟨m, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
        exact ne_of_gt (hp0 ⟨m + 1, hlt⟩ (by dsimp; omega))
      · simp only [↓reduceIte]
        exact ne_of_lt (sub_neg.mpr (hp1 ⟨m + 1, hlt⟩ (by dsimp; omega)))
    · exact ih ⟨m, by omega⟩ rfl

/-- **Lemma 2 (`lemma:switch1`, `melekopoglou.tex:63-74`)** in abstract form:
if `k` is flipped (from a switchable configuration) and the suffix above `k` is `0 … 0 1`
(i.e. `bits (k+1) = true` and `bits j = false` for `j > k+1`), then every bit `j > k` becomes
switchable after flipping `k`. -/
theorem mc_lemma_switch1 {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i : Fin n, 0 < i.val → 0 < p i) (hp1 : ∀ i : Fin n, 0 < i.val → p i < 1)
    {bits bits' : Fin n → Bool} {d d' : Fin n → ℝ}
    (hd0 : ∀ h0 : 0 < n, d ⟨0, h0⟩ < 0) (hd'0 : ∀ h0 : 0 < n, d' ⟨0, h0⟩ < 0)
    (hd : ∀ (m : ℕ) (hm : m + 1 < n),
      d ⟨m + 1, hm⟩ = (p ⟨m + 1, hm⟩ - if bits ⟨m, by omega⟩ then 1 else 0) * d ⟨m, by omega⟩)
    (hd' : ∀ (m : ℕ) (hm : m + 1 < n),
      d' ⟨m + 1, hm⟩ = (p ⟨m + 1, hm⟩ - if bits' ⟨m, by omega⟩ then 1 else 0) * d' ⟨m, by omega⟩)
    (k : Fin n)
    (hsw_k : (bits k = false ∧ d k < 0) ∨ (bits k = true ∧ 0 < d k))
    (hflip : bits' k = !bits k) (hbelow : ∀ j : Fin n, j < k → bits' j = bits j)
    (hk1 : k.val + 1 < n) (hsuf1 : bits' ⟨k.val + 1, hk1⟩ = true)
    (hsuf0 : ∀ j : Fin n, k.val + 1 < j.val → bits' j = false) :
    ∀ j : Fin n, k < j → (bits' j = false ∧ d' j < 0) ∨ (bits' j = true ∧ 0 < d' j) := by
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) k.isLt
  -- First show `sgn(d' k) = sgn(d k)` because `d' 0, d 0 < 0` and `bits' = bits` below `k`.
  have hsame : ∀ (m : ℕ) (hm : m ≤ k.val),
      (0 < d ⟨m, lt_of_le_of_lt hm k.isLt⟩ ↔ 0 < d' ⟨m, lt_of_le_of_lt hm k.isLt⟩) ∧
      (d ⟨m, lt_of_le_of_lt hm k.isLt⟩ < 0 ↔ d' ⟨m, lt_of_le_of_lt hm k.isLt⟩ < 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨⟨fun h ↦ absurd h (not_lt.mpr (hd0 hn0).le),
              fun h ↦ absurd h (not_lt.mpr (hd'0 hn0).le)⟩,
        ⟨fun _ ↦ hd'0 hn0, fun _ ↦ hd0 hn0⟩⟩
    | succ m ih =>
      intro hm
      have hlt : m + 1 < n := lt_of_le_of_lt hm k.isLt
      have hmlt : (⟨m, by omega⟩ : Fin n) < k := by change m < k.val; omega
      have hih := ih (by omega)
      rw [hd m hlt, hd' m hlt, hbelow ⟨m, by omega⟩ hmlt]
      cases bits ⟨m, by omega⟩ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
        have hp : 0 < p ⟨m + 1, hlt⟩ := hp0 ⟨m + 1, hlt⟩ (by dsimp; omega)
        exact ⟨⟨fun h ↦ mul_pos hp (hih.1.mp (pos_of_mul_pos_right h hp.le)),
                fun h ↦ mul_pos hp (hih.1.mpr (pos_of_mul_pos_right h hp.le))⟩,
               ⟨fun h ↦ mul_neg_of_pos_of_neg hp (hih.2.mp (neg_of_mul_neg_right h hp.le)),
                fun h ↦ mul_neg_of_pos_of_neg hp (hih.2.mpr (neg_of_mul_neg_right h hp.le))⟩⟩
      | true =>
        simp only [↓reduceIte]
        have hp : p ⟨m + 1, hlt⟩ - 1 < 0 := sub_neg.mpr (hp1 ⟨m + 1, hlt⟩ (by dsimp; omega))
        exact ⟨⟨fun h ↦ mul_pos_of_neg_of_neg hp (hih.2.mp (neg_of_mul_pos_right h hp.le)),
                fun h ↦ mul_pos_of_neg_of_neg hp (hih.2.mpr (neg_of_mul_pos_right h hp.le))⟩,
               ⟨fun h ↦ mul_neg_of_neg_of_pos hp (hih.1.mp (pos_of_mul_neg_right h hp.le)),
                fun h ↦ mul_neg_of_neg_of_pos hp (hih.1.mpr (pos_of_mul_neg_right h hp.le))⟩⟩
  have hdk_pos : 0 < d k ↔ 0 < d' k := (hsame k.val le_rfl).1
  have hdk_neg : d k < 0 ↔ d' k < 0 := (hsame k.val le_rfl).2
  have hk1_pos : 0 < d' ⟨k.val + 1, hk1⟩ := by
    rw [hd' k.val hk1, hflip]
    rcases hsw_k with ⟨hb0, hneg⟩ | ⟨hb1, hpos⟩
    · rw [hb0]; simp only [Bool.not_false, ↓reduceIte]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr (hp1 _ (by dsimp; omega))) (hdk_neg.mp hneg)
    · rw [hb1]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, sub_zero]
      exact mul_pos (hp0 _ (by dsimp; omega)) (hdk_pos.mp hpos)
  intro j hj
  rcases eq_or_lt_of_le (show k.val + 1 ≤ j.val from hj) with heq | hgt
  · have hjeq : j = ⟨k.val + 1, hk1⟩ := Fin.ext heq.symm
    rw [hjeq]; exact .inr ⟨hsuf1, hk1_pos⟩
  · refine .inl ⟨hsuf0 j hgt, ?_⟩
    suffices hneg : ∀ (m : ℕ) (hm : m < n), k.val + 1 < m → d' ⟨m, hm⟩ < 0 from
      hneg j.val j.isLt hgt
    intro m
    induction m with
    | zero => intro _ h; omega
    | succ m ih =>
      intro hm hlt
      rcases eq_or_lt_of_le (show k.val + 2 ≤ m + 1 by omega) with heq2 | hgt2
      · have hm1 : m = k.val + 1 := by omega
        subst hm1
        rw [hd' (k.val + 1) hm, hsuf1]
        simp only [↓reduceIte]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr (hp1 _ (by dsimp; omega))) hk1_pos
      · rw [hd' m hm, hsuf0 ⟨m, by omega⟩ (by change k.val + 1 < m; omega)]
        simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
        exact mul_neg_of_pos_of_neg (hp0 _ (by dsimp; omega)) (ih (by omega) (by omega))

/-- **Lemma 3 (`lemma:switch2`, `melekopoglou.tex:76-95`)** in abstract form:
given a deterministic step relation `step` on bit vectors `Fin n → Bool` that always flips the
highest switchable bit (according to `d`), from any suffix configuration `0 … 0 1` or `0 … 0 0`
where all bits `≥ k` are switchable, `2^(n - k) - 1` steps flip only bits `≥ k` and reach
`0 … 0 0` or `0 … 0 1` respectively (and every intermediate state has a switchable bit `≥ k`). -/
theorem mc_lemma_switch2 {n : ℕ} {p : Fin n → ℝ}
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
        b' k = !b k ∧ ∀ j : Fin n, j ≠ k → b' j = b j) :
    ∀ (r : ℕ) (k : Fin n), n - k.val = r →
      ∀ (bs : ℕ → Fin n → Bool),
        (∀ t < 2 ^ r - 1, step (bs t) (bs (t + 1))) →
        (∀ j : Fin n, k < j → bs 0 j = false) →
        (∀ j : Fin n, k ≤ j →
          (bs 0 j = false ∧ d (bs 0) j < 0) ∨ (bs 0 j = true ∧ 0 < d (bs 0) j)) →
        (∀ t < 2 ^ r - 1, ∃ j : Fin n, k ≤ j ∧
          ((bs t j = false ∧ d (bs t) j < 0) ∨ (bs t j = true ∧ 0 < d (bs t) j))) ∧
        (∀ t ≤ 2 ^ r - 1, ∀ j : Fin n, j < k → bs t j = bs 0 j) ∧
        bs (2 ^ r - 1) k = !bs 0 k ∧
        (∀ j : Fin n, k < j → bs (2 ^ r - 1) j = false) := by
  intro r
  induction r with
  | zero =>
    intro k hk; have := k.isLt; omega
  | succ r ih =>
    intro k hk bs hrun hsuf0 hall
    by_cases hr0 : r = 0
    · subst hr0
      have hkn : k.val = n - 1 := by have := k.isLt; omega
      have hpow : 2 ^ 1 - 1 = 1 := by norm_num
      rw [hpow] at hrun ⊢
      obtain ⟨m, hsw_m, hmax_m, hflip_m, hfix_m⟩ := hstep (bs 0) (bs 1) (hrun 0 (by omega))
      have hmk : m = k := by
        rcases lt_trichotomy m k with hlt | rfl | hgt
        · exact absurd (hall k le_rfl) (hmax_m k hlt)
        · rfl
        · have : k.val < m.val := hgt; have := m.isLt; omega
      subst m
      refine ⟨fun t ht ↦ ?_, fun t ht j hj ↦ ?_, hflip_m, fun j hj ↦ by
        have := j.isLt; have : k.val < j.val := hj; omega⟩
      · have ht0 : t = 0 := by omega
        subst ht0; exact ⟨k, le_rfl, hsw_m⟩
      · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
        · rfl
        · exact hfix_m j (ne_of_lt hj)
    · have hk1 : k.val + 1 < n := by have := k.isLt; omega
      let k1 : Fin n := ⟨k.val + 1, hk1⟩
      have hk1_rem : n - k1.val = r := by dsimp [k1]; omega
      have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      have hpow_eq : 2 ^ (r + 1) - 1 = (2 ^ r - 1) + 1 + (2 ^ r - 1) := by
        have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
        omega
      have hsub1 := ih k1 hk1_rem bs
        (fun t ht ↦ hrun t (by omega))
        (fun j hj ↦ hsuf0 j (lt_trans (show k < k1 by change k.val < k.val + 1; omega) hj))
        (fun j hj ↦ hall j (le_trans (show k ≤ k1 by change k.val ≤ k.val + 1; omega) hj))
      obtain ⟨hsw1, hfix1, hflip_k1, hsuf1_zero⟩ := hsub1
      have hmid_k1 : bs (2 ^ r - 1) k1 = true := by
        rw [hflip_k1, hsuf0 k1 (by change k.val < k.val + 1; omega)]; rfl
      have hmid_k : bs (2 ^ r - 1) k = bs 0 k :=
        hfix1 (2 ^ r - 1) le_rfl k (by change k.val < k.val + 1; omega)
      have hsame_k : ∀ (m : ℕ) (hm : m ≤ k.val),
          (0 < d (bs 0) ⟨m, lt_of_le_of_lt hm k.isLt⟩ ↔
            0 < d (bs (2 ^ r - 1)) ⟨m, lt_of_le_of_lt hm k.isLt⟩) ∧
          (d (bs 0) ⟨m, lt_of_le_of_lt hm k.isLt⟩ < 0 ↔
            d (bs (2 ^ r - 1)) ⟨m, lt_of_le_of_lt hm k.isLt⟩ < 0) := by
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
          rw [hd _ m hlt, hd _ m hlt, hfix1 (2 ^ r - 1) le_rfl ⟨m, by omega⟩ hmlt]
          cases bs 0 ⟨m, by omega⟩ with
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
      have hsw_mid_k : (bs (2 ^ r - 1) k = false ∧ d (bs (2 ^ r - 1)) k < 0) ∨
          (bs (2 ^ r - 1) k = true ∧ 0 < d (bs (2 ^ r - 1)) k) := by
        rw [hmid_k]
        rcases hall k le_rfl with ⟨hb0, hneg⟩ | ⟨hb1, hpos⟩
        · exact .inl ⟨hb0, (hsame_k k.val le_rfl).2.mp hneg⟩
        · exact .inr ⟨hb1, (hsame_k k.val le_rfl).1.mp hpos⟩
      have hnosw_mid : ∀ j : Fin n, k < j →
          ¬((bs (2 ^ r - 1) j = false ∧ d (bs (2 ^ r - 1)) j < 0) ∨
            (bs (2 ^ r - 1) j = true ∧ 0 < d (bs (2 ^ r - 1)) j)) := by
        have hd_k1_neg : d (bs (2 ^ r - 1)) k1 < 0 := by
          rw [hd _ k.val hk1]
          rcases hsw_mid_k with ⟨hb0, hneg⟩ | ⟨hb1, hpos⟩
          · rw [hb0]; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
            exact mul_neg_of_pos_of_neg (hp0 _ (by dsimp; omega)) hneg
          · rw [hb1]; simp only [↓reduceIte]
            exact mul_neg_of_neg_of_pos (sub_neg.mpr (hp1 _ (by dsimp; omega))) hpos
        have hd_gt_pos : ∀ (m : ℕ) (hm : m < n), k.val + 1 < m →
            0 < d (bs (2 ^ r - 1)) ⟨m, hm⟩ := by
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
      obtain ⟨m, hsw_m, hmax_m, hflip_m, hfix_m⟩ :=
        hstep (bs (2 ^ r - 1)) (bs (2 ^ r)) (by
          have := hrun (2 ^ r - 1) (by omega)
          rwa [show 2 ^ r - 1 + 1 = 2 ^ r by omega] at this)
      have hmk : m = k := by
        rcases lt_trichotomy m k with hlt | rfl | hgt
        · exact absurd hsw_mid_k (hmax_m k hlt)
        · rfl
        · exact absurd hsw_m (hnosw_mid m hgt)
      subst m
      have hall2 : ∀ j : Fin n, k1 ≤ j →
          (bs (2 ^ r) j = false ∧ d (bs (2 ^ r)) j < 0) ∨
          (bs (2 ^ r) j = true ∧ 0 < d (bs (2 ^ r)) j) := fun j hj ↦
        mc_lemma_switch1 hp0 hp1 (hd0 _) (hd0 _) (hd _) (hd _) k hsw_mid_k hflip_m
          (fun u hu ↦ hfix_m u (ne_of_lt hu)) hk1
          (by rw [hfix_m k1 (by intro h; exact absurd (congr_arg Fin.val h) (by dsimp [k1]; omega)),
                  hmid_k1])
          (fun u hu ↦ by
            rw [hfix_m u (by intro h; exact absurd (congr_arg Fin.val h) (by omega))]
            exact hsuf1_zero u hu) j
            (by change k.val < j.val; have : k.val + 1 ≤ j.val := hj; omega)
      -- Second sub-run of length `2^r - 1` starting at `t = 2^r`:
      have hsub2 := ih k1 hk1_rem (fun t ↦ bs (2 ^ r + t))
        (fun t ht ↦ by
          have := hrun (2 ^ r + t) (by omega)
          rwa [show 2 ^ r + t + 1 = 2 ^ r + (t + 1) by omega] at this)
        (fun j hj ↦ by
          rw [add_zero, hfix_m j
            (by intro h; exact absurd (congr_arg Fin.val h) (by dsimp [k1] at hj; omega))]
          exact hsuf1_zero j hj)
        hall2
      obtain ⟨hsw2, hfix2, hflip2_k1, hsuf2_zero⟩ := hsub2
      have htot_idx : 2 ^ r + (2 ^ r - 1) = 2 ^ (r + 1) - 1 := by omega
      refine ⟨fun t ht ↦ ?_, fun t ht j hj ↦ ?_, ?_, ?_⟩
      · rcases lt_trichotomy t (2 ^ r - 1) with hlt | rfl | hgt
        · obtain ⟨j, hj, hswj⟩ := hsw1 t hlt
          exact ⟨j, le_trans (by change k.val ≤ k.val + 1; omega) hj, hswj⟩
        · exact ⟨k, le_rfl, hsw_mid_k⟩
        · obtain ⟨j, hj, hswj⟩ := hsw2 (t - 2 ^ r) (by omega)
          have hteq : 2 ^ r + (t - 2 ^ r) = t := by omega
          rw [hteq] at hswj
          exact ⟨j, le_trans (by change k.val ≤ k.val + 1; omega) hj, hswj⟩
      · rcases le_or_gt t (2 ^ r - 1) with hle | hgt
        · exact hfix1 t hle j (lt_trans hj (by change k.val < k.val + 1; omega))
        · have hle2 : t - 2 ^ r ≤ 2 ^ r - 1 := by omega
          have hteq : 2 ^ r + (t - 2 ^ r) = t := by omega
          have h1 := hfix2 (t - 2 ^ r) hle2 j (lt_trans hj (by change k.val < k.val + 1; omega))
          rw [hteq, add_zero] at h1
          rw [h1, hfix_m j (ne_of_lt hj), hfix1 (2 ^ r - 1) le_rfl j
            (lt_trans hj (by change k.val < k.val + 1; omega))]
      · have hk_eq := hfix2 (2 ^ r - 1) le_rfl k (by change k.val < k.val + 1; omega)
        rw [htot_idx, add_zero] at hk_eq
        rw [hk_eq, hflip_m, hmid_k]
      · intro j hj
        rcases eq_or_lt_of_le (show k1.val ≤ j.val from hj) with heq | hgt
        · have hjeq : j = k1 := Fin.ext heq.symm
          rw [hjeq, ← htot_idx, hflip2_k1, add_zero,
            hfix_m k1 (by intro h; exact absurd (congr_arg Fin.val h) (by dsimp [k1]; omega)),
            hmid_k1]; rfl
        · rw [← htot_idx]; exact hsuf2_zero j hgt

/-! ### Section 5.1: The Basic Graph and Simple PI (`melekopoglou.tex:12-112`) -/

/-- States of the Melekopoglou–Condon basic and topological graphs (`2n + 3` vertices total). -/
inductive BasicState (n : ℕ) : Type
  | sink0
  | sink1
  | randV (k : Fin (n + 1))
  | minV (k : Fin n)
  deriving DecidableEq

/-- Equivalence packaging `BasicState n` as a finite sum type (cardinality `2n + 3`). -/
def basicStateEquiv (n : ℕ) :
    BasicState n ≃ Fin 2 ⊕ Fin (n + 1) ⊕ Fin n where
  toFun | .sink0 => .inl 0 | .sink1 => .inl 1
        | .randV k => .inr (.inl k) | .minV k => .inr (.inr k)
  invFun | .inl ⟨0, _⟩ => .sink0 | .inl ⟨1, _⟩ => .sink1
         | .inr (.inl k) => .randV k | .inr (.inr k) => .minV k
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with ⟨k, hk⟩ | k | k
    · match k, hk with | 0, _ => rfl | 1, _ => rfl
    · rfl
    · rfl

instance instFintypeBasicState (n : ℕ) : Fintype (BasicState n) :=
  Fintype.ofEquiv _ (basicStateEquiv n).symm

theorem card_basicState (n : ℕ) : Fintype.card (BasicState n) = 2 * n + 3 := by
  rw [Fintype.card_congr (basicStateEquiv n), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

/-- Linear ordering on `BasicState n` placing `minV 0 < minV 1 < … < minV (n - 1)` above all
non-choice states (`melekopoglou.tex:29`). -/
@[expose] def basicOrd {n : ℕ} : BasicState n → ℕ
  | .sink0 => 0
  | .sink1 => 1
  | .randV k => k.val + 2
  | .minV k => k.val + n + 3

theorem basicOrd_minV {n : ℕ} (k : Fin n) : basicOrd (.minV k) = k.val + n + 3 := rfl

theorem basicOrd_injective {n : ℕ} : Function.Injective (@basicOrd n) := by
  intro a b h
  cases a <;> cases b <;> simp only [basicOrd] at h <;>
    first | rfl | omega | (congr 1; exact Fin.ext (by omega))

instance instLinearOrderBasicState (n : ℕ) : LinearOrder (BasicState n) :=
  LinearOrder.lift' basicOrd basicOrd_injective

theorem basicState_minV_le_iff {n : ℕ} (j k : Fin n) :
    (BasicState.minV j : BasicState n) ≤ .minV k ↔ j ≤ k := by
  change basicOrd (.minV j) ≤ basicOrd (.minV k) ↔ j.val ≤ k.val
  simp only [basicOrd]; omega

/-- Actions of `BasicState n`: `Bool` at min-vertices (`false` = 0, `true` = 1),
`Unit` elsewhere. -/
abbrev BasicAction (n : ℕ) : BasicState n → Type
  | .minV _ => Bool
  | _ => Unit

instance instDecidableEqBasicAction (n : ℕ) (s : BasicState n) : DecidableEq (BasicAction n s) := by
  cases s <;> dsimp [BasicAction] <;> infer_instance

instance instFintypeBasicAction (n : ℕ) (s : BasicState n) : Fintype (BasicAction n s) := by
  cases s <;> dsimp [BasicAction] <;> infer_instance

theorem card_basicAction_le {n : ℕ} (s : BasicState n) :
    Fintype.card (BasicAction n s) ≤ 2 := by
  cases s <;> simp [BasicAction]

/-- Action-0 child of min-vertex `k` (`k - 1` in 1-based indexing, with `0 := 0'`). -/
@[expose] def basicChild0 {n : ℕ} (k : Fin n) : BasicState n :=
  if _h : k.val = 0 then .randV 0 else .minV ⟨k.val - 1, by omega⟩

theorem basicChild0_zero {n : ℕ} {k : Fin n} (h : k.val = 0) :
    basicChild0 k = .randV 0 := by simp [basicChild0, h]

theorem basicChild0_pos {n : ℕ} {k : Fin n} (h : 0 < k.val) :
    basicChild0 k = .minV ⟨k.val - 1, by omega⟩ := by
  simp [basicChild0, show k.val ≠ 0 by omega]

theorem basicChild0_succ {n : ℕ} (m : ℕ) (hm : m + 1 < n) :
    basicChild0 (⟨m + 1, hm⟩ : Fin n) = .minV ⟨m, by omega⟩ := by
  simp [basicChild0]

theorem basicChild0_ne_sink1 {n : ℕ} (k : Fin n) :
    (BasicState.sink1 : BasicState n) ≠ basicChild0 k := by
  unfold basicChild0; split_ifs <;> simp

theorem basicChild0_ne_minV_self {n : ℕ} (k : Fin n) :
    basicChild0 k ≠ .minV k := by
  unfold basicChild0; split_ifs
  · simp
  · simp only [ne_eq, BasicState.minV.injEq, Fin.ext_iff]; omega

theorem basicChild0_ne_randV_pos {n : ℕ} (k : Fin n) {m : Fin (n + 1)} (hm : 0 < m.val) :
    (BasicState.randV m : BasicState n) ≠ basicChild0 k := by
  unfold basicChild0; split_ifs
  · simp only [ne_eq, BasicState.randV.injEq, Fin.ext_iff, Fin.val_zero]; omega
  · simp

/-- Underlying raw transition MDP of the basic graph (`melekopoglou.tex:31-35`). -/
@[expose] def basicRawMDP (n : ℕ) (p : Fin n → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) :
    AbsorbingMDP (BasicState n) (BasicAction n) ℝ where
  sinks := {.sink0, .sink1}
  prob s a s' :=
    match s with
    | .sink0 | .sink1 => 0
    | .minV k =>
      match a with
      | false => if s' = basicChild0 k then 1 else 0
      | true => if s' = .randV k.succ then 1 else 0
    | .randV k =>
      if hk0 : k.val = 0 then
        if s' = .sink1 then 1 else 0
      else if hk1 : k.val = 1 then
        (if s' = .sink0 then p ⟨0, by omega⟩ else 0) +
          (if s' = .sink1 then 1 - p ⟨0, by omega⟩ else 0)
      else
        (if s' = .randV ⟨k.val - 1, by omega⟩ then p ⟨k.val - 1, by omega⟩ else 0) +
          (if s' = basicChild0 ⟨k.val - 2, by omega⟩ then 1 - p ⟨k.val - 1, by omega⟩ else 0)
  reward _ _ := 0
  prob_nonneg s a s' := by
    cases s with
    | sink0 => exact le_rfl
    | sink1 => exact le_rfl
    | minV k => cases a <;> dsimp only <;> split_ifs <;> norm_num
    | randV k =>
      dsimp only
      by_cases h0 : k.val = 0
      · simp only [h0, ↓reduceDIte]; split_ifs <;> norm_num
      · by_cases h1 : k.val = 1
        · simp only [h1, ↓reduceDIte]
          apply add_nonneg <;> split_ifs
          · exact hp0 _
          · exact le_rfl
          · linarith [hp1 ⟨0, by omega⟩]
          · exact le_rfl
        · simp only [h0, h1, ↓reduceDIte]
          apply add_nonneg <;> split_ifs
          · exact hp0 _
          · exact le_rfl
          · linarith [hp1 ⟨k.val - 1, by omega⟩]
          · exact le_rfl
  prob_sum s hs a := by
    cases s with
    | sink0 => exact absurd (by simp) hs
    | sink1 => exact absurd (by simp) hs
    | minV k => cases a <;> simp
    | randV k =>
      dsimp only
      by_cases h0 : k.val = 0
      · simp [h0]
      · by_cases h1 : k.val = 1
        · simp only [h1, Nat.one_ne_zero, ↓reduceDIte]; rw [Finset.sum_add_distrib]; simp
        · simp only [h0, h1, ↓reduceDIte]; rw [Finset.sum_add_distrib]; simp
  prob_sink s hs _ _ := by
    rcases (by simpa using hs : s = .sink0 ∨ s = .sink1) with rfl | rfl <;> rfl
  reward_sink _ _ _ := rfl

/-- Basic graph MDP maximizing `-c * Pr[reach 1*]` (equivalently minimizing cost
`c * Pr[reach 1*]`). -/
@[expose] def basicMDP (n : ℕ) (p : Fin n → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (c : ℝ) :
    AbsorbingMDP (BasicState n) (BasicAction n) ℝ :=
  (basicRawMDP n p hp0 hp1).withReachabilityReward .sink1 (-c)

/-- Acyclicity rank certifying properness of every policy on `basicMDP` and `topologicalMDP`. -/
@[expose] def basicRank {n : ℕ} : BasicState n → ℕ
  | .sink0 => 0
  | .sink1 => 0
  | .randV k => if k.val ≤ 1 then 1 else 2 * (k.val - 1) + 1
  | .minV k => 2 * k.val + 2

theorem basicRank_sink0 {n : ℕ} : basicRank (n := n) .sink0 = 0 := rfl
theorem basicRank_sink1 {n : ℕ} : basicRank (n := n) .sink1 = 0 := rfl
theorem basicRank_minV {n : ℕ} (k : Fin n) : basicRank (.minV k) = 2 * k.val + 2 := rfl
theorem basicRank_randV {n : ℕ} (k : Fin (n + 1)) :
    basicRank (.randV k) = if k.val ≤ 1 then 1 else 2 * (k.val - 1) + 1 := rfl
theorem basicRank_basicChild0_le {n : ℕ} (k : Fin n) :
    basicRank (basicChild0 k) ≤ 2 * k.val + 1 := by
  unfold basicChild0; split_ifs <;> simp [basicRank]; omega
theorem basicRank_basicChild0_lt {n : ℕ} (k : Fin n) :
    basicRank (basicChild0 k) < basicRank (.minV k) := by
  have := basicRank_basicChild0_le k; rw [basicRank_minV]; omega

@[simp] theorem basicRawMDP_sinks (n : ℕ) (p : Fin n → ℝ) (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∀ k, p k ≤ 1) : (basicRawMDP n p hp0 hp1).sinks = {.sink0, .sink1} := rfl
@[simp] theorem basicRawMDP_reward (n : ℕ) (p : Fin n → ℝ) (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∀ k, p k ≤ 1) (s : BasicState n) (a : BasicAction n s) :
    (basicRawMDP n p hp0 hp1).reward s a = 0 := rfl
theorem basicRawMDP_prob_minV_false (n : ℕ) (p : Fin n → ℝ) (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∀ k, p k ≤ 1) (k : Fin n) (s' : BasicState n) :
    (basicRawMDP n p hp0 hp1).prob (.minV k) false s' =
      if s' = basicChild0 k then 1 else 0 := rfl
theorem basicRawMDP_prob_minV_true (n : ℕ) (p : Fin n → ℝ) (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∀ k, p k ≤ 1) (k : Fin n) (s' : BasicState n) :
    (basicRawMDP n p hp0 hp1).prob (.minV k) true s' =
      if s' = .randV k.succ then 1 else 0 := rfl
theorem basicRawMDP_prob_randV_zero (n : ℕ) (p : Fin n → ℝ) (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∀ k, p k ≤ 1) {k : Fin (n + 1)} (hk0 : k.val = 0) (s' : BasicState n) :
    (basicRawMDP n p hp0 hp1).prob (.randV k) () s' = if s' = .sink1 then 1 else 0 := by
  dsimp only [basicRawMDP]; simp only [hk0, ↓reduceDIte]
theorem basicRawMDP_prob_randV_one (n : ℕ) (p : Fin n → ℝ) (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∀ k, p k ≤ 1) {k : Fin (n + 1)} (hk1 : k.val = 1) (s' : BasicState n) :
    (basicRawMDP n p hp0 hp1).prob (.randV k) () s' =
      (if s' = .sink0 then p ⟨0, by omega⟩ else 0) +
        (if s' = .sink1 then 1 - p ⟨0, by omega⟩ else 0) := by
  dsimp only [basicRawMDP]; simp only [hk1, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte]
theorem basicRawMDP_prob_randV_gt_one (n : ℕ) (p : Fin n → ℝ) (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∀ k, p k ≤ 1) {k : Fin (n + 1)} (hk0 : k.val ≠ 0) (hk1 : k.val ≠ 1)
    (s' : BasicState n) :
    (basicRawMDP n p hp0 hp1).prob (.randV k) () s' =
      (if s' = .randV ⟨k.val - 1, by omega⟩ then p ⟨k.val - 1, by omega⟩ else 0) +
        (if s' = basicChild0 ⟨k.val - 2, by omega⟩ then
          1 - p ⟨k.val - 1, by omega⟩ else 0) := by
  dsimp only [basicRawMDP]; simp only [hk0, hk1, ↓reduceDIte]

@[simp] theorem basicMDP_sinks (n : ℕ) (p : Fin n → ℝ) (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∀ k, p k ≤ 1) (c : ℝ) : (basicMDP n p hp0 hp1 c).sinks = {.sink0, .sink1} := rfl
theorem basicMDP_prob_eq (n : ℕ) (p : Fin n → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (c : ℝ) (s : BasicState n) (a : BasicAction n s) (s' : BasicState n) :
    (basicMDP n p hp0 hp1 c).prob s a s' = (basicRawMDP n p hp0 hp1).prob s a s' := rfl
theorem basicMDP_reward_minV_false (n : ℕ) (p : Fin n → ℝ) (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∀ k, p k ≤ 1) (c : ℝ) (k : Fin n) :
    (basicMDP n p hp0 hp1 c).reward (.minV k) false = 0 := by
  simp [basicMDP, basicRawMDP, basicChild0_ne_sink1]
theorem basicMDP_reward_minV_true (n : ℕ) (p : Fin n → ℝ) (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∀ k, p k ≤ 1) (c : ℝ) (k : Fin n) :
    (basicMDP n p hp0 hp1 c).reward (.minV k) true = 0 := by
  simp [basicMDP, basicRawMDP]
theorem basicMDP_reward_randV_eq (n : ℕ) (p : Fin n → ℝ) (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∀ k, p k ≤ 1) (c : ℝ) (k : Fin (n + 1)) :
    (basicMDP n p hp0 hp1 c).reward (.randV k) () =
      (basicRawMDP n p hp0 hp1).prob (.randV k) () .sink1 * (-c) := by
  simp [basicMDP, basicRawMDP]
theorem basicMDP_appeal_minV_false (n : ℕ) (p : Fin n → ℝ) (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∀ k, p k ≤ 1) (c : ℝ) (π : AbsorbingMDP.Policy (BasicState n) (BasicAction n))
    (k : Fin n) :
    (basicMDP n p hp0 hp1 c).appeal π (.minV k) false =
      (basicMDP n p hp0 hp1 c).val π (basicChild0 k) := by
  rw [AbsorbingMDP.appeal_eq, basicMDP_reward_minV_false, zero_add]
  simp [basicMDP_prob_eq, basicRawMDP_prob_minV_false]
theorem basicMDP_appeal_minV_true (n : ℕ) (p : Fin n → ℝ) (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∀ k, p k ≤ 1) (c : ℝ) (π : AbsorbingMDP.Policy (BasicState n) (BasicAction n))
    (k : Fin n) :
    (basicMDP n p hp0 hp1 c).appeal π (.minV k) true =
      (basicMDP n p hp0 hp1 c).val π (.randV k.succ) := by
  rw [AbsorbingMDP.appeal_eq, basicMDP_reward_minV_true, zero_add]
  simp [basicMDP_prob_eq, basicRawMDP_prob_minV_true]

theorem basicMDP_isProper (n : ℕ) (p : Fin n → ℝ) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (c : ℝ) (π : AbsorbingMDP.Policy (BasicState n) (BasicAction n)) :
    (basicMDP n p (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) c).IsProper π := by
  refine (basicMDP n p (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) c).isProper_of_rank
    π basicRank fun s hs ↦ ?_
  cases s with
  | sink0 => exact absurd (by simp [basicMDP, basicRawMDP]) hs
  | sink1 => exact absurd (by simp [basicMDP, basicRawMDP]) hs
  | minV k =>
    cases hpi : π (.minV k) with
    | false =>
      refine ⟨basicChild0 k, ?_, .inr ?_⟩
      · simp [basicMDP, basicRawMDP]
      · unfold basicChild0; split_ifs <;> simp [basicRank]; omega
    | true =>
      refine ⟨.randV k.succ, ?_, .inr ?_⟩
      · simp [basicMDP, basicRawMDP]
      · simp only [basicRank, Fin.val_succ]; split_ifs <;> omega
  | randV k =>
    by_cases hk0 : k.val = 0
    · refine ⟨.sink1, ?_, .inl (by simp [basicMDP, basicRawMDP])⟩
      simp only [basicMDP, AbsorbingMDP.withReachabilityReward_prob, basicRawMDP, hk0, ↓reduceDIte,
        ↓reduceIte]
      norm_num
    · by_cases hk1 : k.val = 1
      · refine ⟨.sink0, ?_, .inl (by simp [basicMDP, basicRawMDP])⟩
        simp only [basicMDP, AbsorbingMDP.withReachabilityReward_prob, basicRawMDP, hk1,
          Nat.one_ne_zero, ↓reduceDIte, ↓reduceIte, reduceCtorEq, add_zero]
        exact hp0 _
      · refine ⟨.randV ⟨k.val - 1, by omega⟩, ?_, .inr ?_⟩
        · simp only [basicMDP, AbsorbingMDP.withReachabilityReward_prob, basicRawMDP, hk0, hk1,
            ↓reduceDIte, ↓reduceIte]
          have hne : (BasicState.randV ⟨k.val - 1, by omega⟩ : BasicState n) ≠
              basicChild0 ⟨k.val - 2, by omega⟩ := by
            unfold basicChild0; split_ifs with h2
            · intro h; have := Fin.ext_iff.mp (BasicState.randV.inj h); dsimp at this; omega
            · intro h; cases h
          rw [ite_eq_right hne, add_zero]
          exact hp0 _
        · simp only [basicRank]; split_ifs <;> omega

/-- Value difference `diff(k) = V(k') - V(k - 1) = val(k - 1) - val(k')` on `basicMDP`. -/
@[expose] noncomputable def basicDiff {n : ℕ} {p : Fin n → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∀ k, p k ≤ 1) (c : ℝ) (π : AbsorbingMDP.Policy (BasicState n) (BasicAction n))
    (k : Fin n) : ℝ :=
  (basicMDP n p hp0 hp1 c).val π (basicChild0 k) -
    (basicMDP n p hp0 hp1 c).val π (.randV k.succ)

theorem basicDiff_eq {n : ℕ} {p : Fin n → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (c : ℝ) (π : AbsorbingMDP.Policy (BasicState n) (BasicAction n)) (k : Fin n) :
    basicDiff hp0 hp1 c π k =
      (basicMDP n p hp0 hp1 c).val π (basicChild0 k) -
        (basicMDP n p hp0 hp1 c).val π (.randV k.succ) := rfl

/-- **Lemma 1 (`lemma:diff`, `melekopoglou.tex:39-57`)** for the basic graph:
`diff(1) = -p_1 * c` and `diff(k + 1) = (p_{k+1} - S_k) * diff(k)`. -/
theorem lemma_diff_basic {n : ℕ} {p : Fin n → ℝ} (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (c : ℝ) (π : AbsorbingMDP.Policy (BasicState n) (BasicAction n)) :
    (∀ h0 : 0 < n,
      basicDiff (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) c π ⟨0, h0⟩ = -p ⟨0, h0⟩ * c) ∧
    (∀ (k : ℕ) (hk : k + 1 < n),
      basicDiff (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c π ⟨k + 1, hk⟩ =
        (p ⟨k + 1, hk⟩ - if π (.minV ⟨k, by omega⟩) then 1 else 0) *
          basicDiff (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c π ⟨k, by omega⟩) := by
  set M := basicMDP n p (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) c
  have hπ : M.IsProper π := basicMDP_isProper n p hp0 hp1 c π
  have hv0 : M.val π .sink0 = 0 := hπ.val_sink (by simp [M, basicMDP, basicRawMDP])
  have hv1 : M.val π .sink1 = 0 := hπ.val_sink (by simp [M, basicMDP, basicRawMDP])
  have hval_r0 : M.val π (.randV 0) = -c := by
    have hpi : π (.randV 0) = () := rfl
    have hr : M.reward (.randV 0) () = -c := by
      simp [M, basicMDP, basicRawMDP]
    have hp : ∀ s', M.prob (.randV 0) () s' = if s' = .sink1 then 1 else 0 := fun s' ↦ by
      simp [M, basicMDP, basicRawMDP]
    rw [hπ.val_eq_bellman, hpi, hr]
    simp [hp, hv1]
  have hval_r1 : ∀ h0 : 0 < n, M.val π (.randV ⟨1, by omega⟩) = -(1 - p ⟨0, h0⟩) * c := by
    intro h0
    have hpi : π (.randV ⟨1, by omega⟩) = () := rfl
    have hr : M.reward (.randV ⟨1, by omega⟩) () = (1 - p ⟨0, h0⟩) * (-c) := by
      simp [M, basicMDP, basicRawMDP]
    have hp : ∀ s', M.prob (.randV ⟨1, by omega⟩) () s' =
        (if s' = .sink0 then p ⟨0, h0⟩ else 0) + (if s' = .sink1 then 1 - p ⟨0, h0⟩ else 0) :=
      fun s' ↦ by simp [M, basicMDP, basicRawMDP]
    rw [hπ.val_eq_bellman, hpi, hr]
    simp only [hp, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hv0, hv1, mul_zero, add_zero]
    ring
  constructor
  · intro h0
    change M.val π (basicChild0 ⟨0, h0⟩) - M.val π (.randV (⟨0, h0⟩ : Fin n).succ) = _
    have hc0 : basicChild0 ⟨0, h0⟩ = .randV 0 := by simp [basicChild0]
    have hs0 : (⟨0, h0⟩ : Fin n).succ = ⟨1, by omega⟩ := by ext; simp
    rw [hc0, hs0, hval_r0, hval_r1 h0]; ring
  · intro k hk
    have hvr : M.val π (.randV ⟨k + 2, by omega⟩) =
        p ⟨k + 1, hk⟩ * M.val π (.randV ⟨k + 1, by omega⟩) +
          (1 - p ⟨k + 1, hk⟩) * M.val π (basicChild0 ⟨k, by omega⟩) := by
      have hpi : π (.randV ⟨k + 2, by omega⟩) = () := rfl
      have hne1 : (k + 2 : ℕ) ≠ 1 := by omega
      have hns1 : (BasicState.sink1 : BasicState n) ≠ .randV ⟨k + 1, by omega⟩ := by simp
      have hns2 : (BasicState.sink1 : BasicState n) ≠ basicChild0 ⟨k, by omega⟩ := by
        unfold basicChild0; split_ifs <;> simp
      have hr : M.reward (.randV ⟨k + 2, by omega⟩) () = 0 := by
        simp [M, basicMDP, basicRawMDP, hne1, hns1, hns2]
      have hp : ∀ s', M.prob (.randV ⟨k + 2, by omega⟩) () s' =
          (if s' = .randV ⟨k + 1, by omega⟩ then p ⟨k + 1, hk⟩ else 0) +
            (if s' = basicChild0 ⟨k, by omega⟩ then 1 - p ⟨k + 1, hk⟩ else 0) := fun s' ↦ by
        simp [M, basicMDP, basicRawMDP, hne1]
      rw [hπ.val_eq_bellman, hpi, hr, zero_add]
      simp only [hp, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hvm : M.val π (.minV ⟨k, by omega⟩) =
        (if π (.minV ⟨k, by omega⟩) then 1 else 0) * M.val π (.randV ⟨k + 1, by omega⟩) +
          (1 - if π (.minV ⟨k, by omega⟩) then 1 else 0) * M.val π (basicChild0 ⟨k, by omega⟩) := by
      have hns1 : (BasicState.sink1 : BasicState n) ≠ basicChild0 ⟨k, by omega⟩ := by
        unfold basicChild0; split_ifs <;> simp
      cases hpi : π (.minV ⟨k, by omega⟩)
      · have hr : M.reward (.minV ⟨k, by omega⟩) false = 0 := by
          simp [M, basicMDP, basicRawMDP, hns1]
        have hp : ∀ s', M.prob (.minV ⟨k, by omega⟩) false s' =
            if s' = basicChild0 ⟨k, by omega⟩ then 1 else 0 := fun s' ↦ by
          simp [M, basicMDP, basicRawMDP]
        rw [hπ.val_eq_bellman, hpi, hr, zero_add]
        simp [hp]
      · have hr : M.reward (.minV ⟨k, by omega⟩) true = 0 := by
          simp [M, basicMDP, basicRawMDP]
        have hp : ∀ s', M.prob (.minV ⟨k, by omega⟩) true s' =
            if s' = .randV (⟨k, by omega⟩ : Fin n).succ then 1 else 0 := fun s' ↦ by
          simp [M, basicMDP, basicRawMDP]
        have hs0 : (⟨k, by omega⟩ : Fin n).succ = ⟨k + 1, by omega⟩ := by ext; simp
        rw [hπ.val_eq_bellman, hpi, hr, zero_add]
        simp [hp, hs0]
    have hc1 : basicChild0 ⟨k + 1, hk⟩ = .minV ⟨k, by omega⟩ := by
      simp [basicChild0]
    have hs1 : (⟨k + 1, hk⟩ : Fin n).succ = ⟨k + 2, by omega⟩ := by ext; simp
    have hs0 : (⟨k, by omega⟩ : Fin n).succ = ⟨k + 1, by omega⟩ := by ext; simp
    change M.val π (basicChild0 ⟨k + 1, hk⟩) - M.val π (.randV (⟨k + 1, hk⟩ : Fin n).succ) =
      (p ⟨k + 1, hk⟩ - if π (.minV ⟨k, by omega⟩) then 1 else 0) *
        (M.val π (basicChild0 ⟨k, by omega⟩) - M.val π (.randV (⟨k, by omega⟩ : Fin n).succ))
    rw [hc1, hs1, hs0, hvr, hvm]; ring

/-- Closed-form product expression of `lemma:diff` (`melekopoglou.tex:40`). -/
theorem lemma_diff_prod {n : ℕ} {p : Fin n → ℝ} (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (c : ℝ) (π : AbsorbingMDP.Policy (BasicState n) (BasicAction n)) (k : Fin n) :
    basicDiff (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c π k =
      (-p ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ * c) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i ≤ k),
          (p i - if π (.minV ⟨i.val - 1, by omega⟩) then 1 else 0) := by
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) k.isLt
  obtain ⟨h0, hstep⟩ := lemma_diff_basic hp0 hp1 c π
  suffices hgen : ∀ (m : ℕ) (hm : m < n),
      basicDiff (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c π ⟨m, hm⟩ =
        (-p ⟨0, hn0⟩ * c) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i ≤ ⟨m, hm⟩),
            (p i - if π (.minV ⟨i.val - 1, by omega⟩) then 1 else 0) from hgen k.val k.isLt
  intro m
  induction m with
  | zero =>
    intro _
    rw [h0 hn0]
    have hempty : Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i ≤ ⟨0, hn0⟩) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]; intro hpos hle; have := Fin.le_def.mp hle; dsimp at this; omega
    rw [hempty, Finset.prod_empty, mul_one]
  | succ m ih =>
    intro hm
    rw [hstep m hm, ih (by omega)]
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i ≤ ⟨m + 1, hm⟩) =
        insert ⟨m + 1, hm⟩
          (Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i ≤ ⟨m, by omega⟩)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff]
      omega
    rw [hfilt, Finset.prod_insert (by simp [Fin.le_def])]
    have hm_eq : (⟨(⟨m + 1, hm⟩ : Fin n).val - 1, by omega⟩ : Fin n) = ⟨m, by omega⟩ :=
      Fin.ext (by simp)
    rw [hm_eq]; ring

/-- Helper: on `basicMDP`, only `minV` states can be switchable, and `minV k` is switchable iff
`(S_k = false ∧ diff(k) < 0) ∨ (S_k = true ∧ diff(k) > 0)`. -/
theorem basicMDP_switchable_iff {n : ℕ} {p : Fin n → ℝ} (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (c : ℝ) (π : AbsorbingMDP.Policy (BasicState n) (BasicAction n)) :
    let M := basicMDP n p (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) c
    (∀ s : BasicState n, (∀ k, s ≠ .minV k) → ¬M.Switchable π s) ∧
    (∀ k : Fin n, M.Switchable π (.minV k) ↔
      (π (.minV k) = false ∧ basicDiff (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c π k < 0) ∨
      (π (.minV k) = true ∧ 0 < basicDiff (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c π k)) := by
  set M := basicMDP n p (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) c
  have hπ := basicMDP_isProper n p hp0 hp1 c π
  constructor
  · intro s hs
    rw [AbsorbingMDP.switchable_iff]; rintro ⟨hns, a, ha⟩
    cases s with
    | minV k => exact hs k rfl
    | sink0 => exact hns (by simp [M, basicMDP, basicRawMDP])
    | sink1 => exact hns (by simp [M, basicMDP, basicRawMDP])
    | randV k =>
      have hpi : π (.randV k) = a := rfl
      rw [← hpi, hπ.appeal_self] at ha; exact lt_irrefl _ ha
  · intro k
    have hns : BasicState.minV k ∉ M.sinks := by
      simp [M, basicMDP, basicRawMDP]
    have happ_f : M.appeal π (.minV k) false = M.val π (basicChild0 k) := by
      rw [AbsorbingMDP.appeal_eq]
      have hns1 : BasicState.sink1 ≠ basicChild0 k := by unfold basicChild0; split_ifs <;> simp
      simp [M, basicMDP, basicRawMDP, hns1]
    have happ_t : M.appeal π (.minV k) true = M.val π (.randV k.succ) := by
      rw [AbsorbingMDP.appeal_eq]
      simp [M, basicMDP, basicRawMDP]
    rw [AbsorbingMDP.switchable_iff]
    constructor
    · rintro ⟨_, a, ha⟩
      cases hpi : π (.minV k) with
      | false =>
        cases a with
        | false => rw [← hpi, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
        | true =>
          rw [← hπ.appeal_self, hpi, happ_f, happ_t] at ha
          exact .inl ⟨rfl, by unfold basicDiff; linarith⟩
      | true =>
        cases a with
        | true => rw [← hpi, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
        | false =>
          rw [← hπ.appeal_self, hpi, happ_f, happ_t] at ha
          exact .inr ⟨rfl, by unfold basicDiff; linarith⟩
    · rintro (⟨hpi, hneg⟩ | ⟨hpi, hpos⟩)
      · refine ⟨hns, true, ?_⟩
        have hv : M.val π (.minV k) = M.val π (basicChild0 k) := by
          rw [← hπ.appeal_self, hpi, happ_f]
        rw [hv, happ_t]; unfold basicDiff at hneg; linarith
      · refine ⟨hns, false, ?_⟩
        have hv : M.val π (.minV k) = M.val π (.randV k.succ) := by
          rw [← hπ.appeal_self, hpi, happ_t]
        rw [hv, happ_f]; unfold basicDiff at hpos; linarith

/-- All-zero policy on `BasicState n` (`false` at every min-vertex, `()` elsewhere). -/
@[expose] def basicAllZeroPolicy (n : ℕ) : AbsorbingMDP.Policy (BasicState n) (BasicAction n)
  | .sink0 => ()
  | .sink1 => ()
  | .randV _ => ()
  | .minV _ => false

@[simp] theorem basicAllZeroPolicy_minV (n : ℕ) (k : Fin n) :
    basicAllZeroPolicy n (.minV k) = false := rfl

/-- Lift a bit vector `Fin n → Bool` to a policy on `BasicState n`. -/
@[expose] def basicLiftPolicy {n : ℕ} (b : Fin n → Bool) :
    AbsorbingMDP.Policy (BasicState n) (BasicAction n)
  | .sink0 => ()
  | .sink1 => ()
  | .randV _ => ()
  | .minV k => b k

@[simp] theorem basicLiftPolicy_minV {n : ℕ} (b : Fin n → Bool) (k : Fin n) :
    basicLiftPolicy b (.minV k) = b k := rfl

theorem basicLiftPolicy_eq_self {n : ℕ} (π : AbsorbingMDP.Policy (BasicState n) (BasicAction n)) :
    basicLiftPolicy (fun k ↦ π (.minV k)) = π := by
  funext s; cases s <;> rfl

theorem basicLiftPolicy_false (n : ℕ) :
    basicLiftPolicy (fun _ : Fin n ↦ false) = basicAllZeroPolicy n := by
  funext s; cases s <;> rfl

/-- **Theorem 4 (`thm:simple`, `melekopoglou.tex:98-112`)**:
on the basic graph with `n ≥ 1`, any probabilities `p_k ∈ (0, 1)`, and any positive cost `c > 0`,
Simple Policy Iteration starting from `00…0` executes exactly `2^n - 1` switches (`2^n` iterations)
to reach the optimal policy `00…01`. -/
theorem theorem_simple {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℝ}
    (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) {c : ℝ} (hc : 0 < c)
    (πs : ℕ → AbsorbingMDP.Policy (BasicState n) (BasicAction n))
    (hrun : AbsorbingMDP.IsRun
      (basicMDP n p (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) c).IsSimpleStep
      (basicAllZeroPolicy n) (2 ^ n - 1) πs) :
    (∀ t < 2 ^ n - 1, ∃ s, (basicMDP n p (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) c).Switchable
      (πs t) s) ∧
    (∀ k : Fin n, πs (2 ^ n - 1) (.minV k) = (k.val == 0)) ∧
    (basicMDP n p (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) c).IsLocallyOptimal
      (πs (2 ^ n - 1)) := by
  set M := basicMDP n p (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) c
  rw [AbsorbingMDP.isRun_iff] at hrun
  let proj : AbsorbingMDP.Policy (BasicState n) (BasicAction n) → Fin n → Bool :=
    fun π k ↦ π (.minV k)
  let lift : (Fin n → Bool) → AbsorbingMDP.Policy (BasicState n) (BasicAction n) := basicLiftPolicy
  have hlift_proj : ∀ π, lift (proj π) = π := by
    intro π; funext s; cases s <;> rfl
  let d : (Fin n → Bool) → Fin n → ℝ :=
    fun b k ↦ basicDiff (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c (lift b) k
  have hproj_step : ∀ π π', M.IsSimpleStep π π' →
      ∃ k : Fin n,
        ((proj π k = false ∧ d (proj π) k < 0) ∨ (proj π k = true ∧ 0 < d (proj π) k)) ∧
        (∀ j : Fin n, k < j →
          ¬((proj π j = false ∧ d (proj π) j < 0) ∨ (proj π j = true ∧ 0 < d (proj π) j))) ∧
        proj π' k = !proj π k ∧ ∀ j : Fin n, j ≠ k → proj π' j = proj π j := by
    intro π π' hs
    rw [AbsorbingMDP.isSimpleStep_iff] at hs
    obtain ⟨s, hsw, hmax, himp, hfix⟩ := hs
    obtain ⟨hnon, hmin⟩ := basicMDP_switchable_iff hp0 hp1 c π
    have hs_min : ∃ k : Fin n, s = .minV k := by
      by_contra hno; push Not at hno; exact hnon s hno hsw
    obtain ⟨k, rfl⟩ := hs_min
    refine ⟨k, ?_, ?_, ?_, ?_⟩
    · have := (hmin k).mp hsw; dsimp only [proj, d]; rwa [hlift_proj]
    · intro j hj hswj
      have hswj' : M.Switchable π (.minV j) :=
        (hmin j).mpr (by dsimp only [proj, d] at hswj; rwa [hlift_proj] at hswj)
      have hle := hmax (.minV j) hswj'
      have : j.val ≤ k.val := by
        change basicOrd (BasicState.minV j) ≤ basicOrd (BasicState.minV k) at hle
        simp only [basicOrd] at hle; omega
      have : k.val < j.val := hj; omega
    · dsimp [proj]
      cases hpi : π (.minV k) with
      | false =>
        cases hpi' : π' (.minV k) with
        | true => rfl
        | false =>
          rw [hpi', ← hpi, (basicMDP_isProper n p hp0 hp1 c π).appeal_self] at himp
          exact absurd himp (lt_irrefl _)
      | true =>
        cases hpi' : π' (.minV k) with
        | false => rfl
        | true =>
          rw [hpi', ← hpi, (basicMDP_isProper n p hp0 hp1 c π).appeal_self] at himp
          exact absurd himp (lt_irrefl _)
    · intro j hjk; exact hfix (.minV j) (fun h ↦ hjk (BasicState.minV.inj h))
  have hd0 : ∀ b (h0 : 0 < n), d b ⟨0, h0⟩ < 0 := fun b h0 ↦ by
    have := (lemma_diff_basic hp0 hp1 c (lift b)).1 h0
    change basicDiff (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c (lift b) ⟨0, h0⟩ < 0
    rw [this]; nlinarith [hp0 ⟨0, h0⟩]
  have hd_step : ∀ b (m : ℕ) (hm : m + 1 < n),
      d b ⟨m + 1, hm⟩ = (p ⟨m + 1, hm⟩ - if b ⟨m, by omega⟩ then 1 else 0) * d b ⟨m, by omega⟩ :=
    fun b m hm ↦ (lemma_diff_basic hp0 hp1 c (lift b)).2 m hm
  have hmc := mc_lemma_switch2 (fun i _ ↦ hp0 i) (fun i _ ↦ hp1 i) d hd0 hd_step
    (fun b b' ↦ M.IsSimpleStep (lift b) (lift b'))
    (fun b b' hs ↦ by
      have := hproj_step (lift b) (lift b') hs
      simpa [proj, lift, basicLiftPolicy] using this)
    n ⟨0, hn⟩ (by simp) (fun t ↦ proj (πs t))
    (fun t ht ↦ by simpa [hlift_proj] using hrun.2 t ht)
    (fun j _ ↦ by rw [hrun.1]; rfl)
    (fun j _ ↦ by
      left; refine ⟨by rw [hrun.1]; rfl, ?_⟩
      change basicDiff (fun u ↦ (hp0 u).le) (fun u ↦ (hp1 u).le) c (lift (proj (πs 0))) j < 0
      rw [hlift_proj, lemma_diff_prod hp0 hp1 c (πs 0) j]
      have hprod_pos : 0 < ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i ≤ j),
          (p i - if πs 0 (.minV ⟨i.val - 1, by omega⟩) then 1 else 0) := by
        apply Finset.prod_pos; intro i _
        rw [hrun.1]; simp only [basicAllZeroPolicy, Bool.false_eq_true, ↓reduceIte, sub_zero]
        exact hp0 i
      have hbase_neg : -p ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩ * c < 0 := by
        nlinarith [hp0 ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩]
      exact mul_neg_of_neg_of_pos hbase_neg hprod_pos)
  obtain ⟨hsw_all, _, hflip0, hsuf0⟩ := hmc
  have hbits_end : ∀ k : Fin n, πs (2 ^ n - 1) (.minV k) = (k.val == 0) := by
    intro k
    by_cases hk0 : k.val = 0
    · have heq : k = ⟨0, hn⟩ := Fin.ext hk0
      rw [heq]; change proj (πs (2 ^ n - 1)) ⟨0, hn⟩ = true
      rw [hflip0, hrun.1]; rfl
    · have hgt : (⟨0, hn⟩ : Fin n) < k := by change 0 < k.val; omega
      have := hsuf0 k hgt
      dsimp only [proj] at this
      rw [this]; simp [hk0]
  refine ⟨fun t ht ↦ ?_, hbits_end, ?_⟩
  · obtain ⟨j, _, hswj⟩ := hsw_all t ht
    refine ⟨.minV j, ((basicMDP_switchable_iff hp0 hp1 c (πs t)).2 j).mpr ?_⟩
    simpa [proj, d, hlift_proj] using hswj
  · rw [AbsorbingMDP.isLocallyOptimal_iff]
    obtain ⟨hnon, hmin⟩ := basicMDP_switchable_iff hp0 hp1 c (πs (2 ^ n - 1))
    intro s
    cases s with
    | minV k =>
      rw [hmin k]
      have h0_neg : basicDiff (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c
          (πs (2 ^ n - 1)) ⟨0, hn⟩ < 0 := by
        rw [(lemma_diff_basic hp0 hp1 c _).1 hn]; nlinarith [hp0 ⟨0, hn⟩]
      by_cases hk0 : k.val = 0
      · have heq : k = ⟨0, hn⟩ := Fin.ext hk0
        rw [heq, hbits_end ⟨0, hn⟩]; simpa using h0_neg.le
      · rw [hbits_end k]; simp only [beq_eq_false_iff_ne.mpr hk0, Bool.false_eq_true, false_and,
          or_false, true_and, not_lt]
        rw [lemma_diff_prod hp0 hp1 c _ k]
        have hbase_neg : -p ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ * c < 0 := by
          nlinarith [hp0 ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩]
        have hprod_neg : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i ≤ k),
            (p i - if πs (2 ^ n - 1) (.minV ⟨i.val - 1, by omega⟩) then 1 else 0) < 0 := by
          have hk1 : (⟨1, by omega⟩ : Fin n) ∈
              Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i ≤ k) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
            omega
          rw [← Finset.mul_prod_erase _ _ hk1]
          have h1 : p ⟨1, by omega⟩ -
              (if πs (2 ^ n - 1) (.minV ⟨0, hn⟩) then 1 else 0) < 0 := by
            rw [hbits_end ⟨0, hn⟩]; simpa using hp1 ⟨1, by omega⟩
          have hrest : 0 < ∏ i ∈ (Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i ≤ k)).erase
              ⟨1, by omega⟩,
              (p i - if πs (2 ^ n - 1) (.minV ⟨i.val - 1, by omega⟩) then 1 else 0) := by
            apply Finset.prod_pos; intro i hi
            have hne1 : i ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hi).1
            have hpos_i : 0 < i.val := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2.1
            have hgt0 : (i.val - 1 : ℕ) ≠ 0 := by
              intro hz; apply hne1; ext; dsimp; omega
            rw [hbits_end ⟨i.val - 1, by omega⟩]; simp only [beq_iff_eq, hgt0, ↓reduceIte, sub_zero]
            exact hp0 i
          exact mul_neg_of_neg_of_pos h1 hrest
        exact (mul_pos_of_neg_of_neg hbase_neg hprod_neg).le
    | _ => exact hnon _ (by intro k; simp)

/-! ### Section 5.2: The Topological Graph and Topological PI (`melekopoglou.tex:114-138`) -/

/-- Underlying raw transition MDP of the topological graph (`melekopoglou.tex:124-126`),
which adds back the edge `0' → n` with probability `1 - p₀` (`0' → 1*` with probability `p₀`). -/
@[expose] def topologicalRawMDP (n : ℕ) (hn : 1 ≤ n) (p0 : ℝ) (p : Fin n → ℝ)
    (hp00 : 0 ≤ p0) (hp01 : p0 ≤ 1) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) :
    AbsorbingMDP (BasicState n) (BasicAction n) ℝ where
  sinks := {.sink0, .sink1}
  prob s a s' :=
    match s with
    | .sink0 => 0
    | .sink1 => 0
    | .minV k => (basicRawMDP n p hp0 hp1).prob (.minV k) a s'
    | .randV k =>
      if k.val = 0 then
        (if s' = .sink1 then p0 else 0) +
          (if s' = .minV ⟨n - 1, by omega⟩ then 1 - p0 else 0)
      else (basicRawMDP n p hp0 hp1).prob (.randV k) a s'
  reward _ _ := 0
  prob_nonneg s a s' := by
    cases s with
    | sink0 => exact le_rfl
    | sink1 => exact le_rfl
    | minV k => exact (basicRawMDP n p hp0 hp1).prob_nonneg (.minV k) a s'
    | randV k =>
      dsimp only
      by_cases h0 : k.val = 0
      · simp only [h0, ↓reduceIte]
        apply add_nonneg <;> split_ifs <;> linarith
      · simp only [h0, ↓reduceIte]
        exact (basicRawMDP n p hp0 hp1).prob_nonneg (.randV k) a s'
  prob_sum s hs a := by
    cases s with
    | sink0 => exact absurd (by simp) hs
    | sink1 => exact absurd (by simp) hs
    | minV k => exact (basicRawMDP n p hp0 hp1).prob_sum (.minV k) hs a
    | randV k =>
      dsimp only
      by_cases h0 : k.val = 0
      · simp only [h0, ↓reduceIte]; rw [Finset.sum_add_distrib]; simp
      · simp only [h0, ↓reduceIte]
        exact (basicRawMDP n p hp0 hp1).prob_sum (.randV k) hs a
  prob_sink s hs a s' := by
    rcases (by simpa using hs : s = .sink0 ∨ s = .sink1) with rfl | rfl <;> rfl
  reward_sink _ _ _ := rfl

/-- Topological graph MDP maximizing `-c * Pr[reach 1*]`. -/
@[expose] def topologicalMDP (n : ℕ) (hn : 1 ≤ n) (p0 : ℝ) (p : Fin n → ℝ)
    (hp00 : 0 ≤ p0) (hp01 : p0 ≤ 1) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (c : ℝ) :
    AbsorbingMDP (BasicState n) (BasicAction n) ℝ :=
  (topologicalRawMDP n hn p0 p hp00 hp01 hp0 hp1).withReachabilityReward .sink1 (-c)

theorem topologicalMDP_isProper (n : ℕ) (hn : 1 ≤ n) (p0 : ℝ) (p : Fin n → ℝ)
    (hp00 : 0 < p0) (hp01 : p0 < 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (c : ℝ) (π : AbsorbingMDP.Policy (BasicState n) (BasicAction n)) :
    (topologicalMDP n hn p0 p hp00.le hp01.le (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) c).IsProper
      π := by
  set M := topologicalMDP n hn p0 p hp00.le hp01.le (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) c
  refine M.isProper_of_rank π basicRank fun s hs ↦ ?_
  cases s with
  | sink0 => exact absurd (by simp [M, topologicalMDP, topologicalRawMDP]) hs
  | sink1 => exact absurd (by simp [M, topologicalMDP, topologicalRawMDP]) hs
  | minV k =>
    cases hpi : π (.minV k) with
    | false =>
      refine ⟨basicChild0 k, ?_, .inr ?_⟩
      · simp [M, topologicalMDP, topologicalRawMDP, basicRawMDP]
      · unfold basicChild0; split_ifs <;> simp [basicRank]; omega
    | true =>
      refine ⟨.randV k.succ, ?_, .inr ?_⟩
      · simp [M, topologicalMDP, topologicalRawMDP, basicRawMDP]
      · simp only [basicRank, Fin.val_succ]; split_ifs <;> omega
  | randV k =>
    by_cases hk0 : k.val = 0
    · refine ⟨.sink1, ?_, .inl (by simp [M, topologicalMDP, topologicalRawMDP])⟩
      simp only [M, topologicalMDP, AbsorbingMDP.withReachabilityReward_prob, topologicalRawMDP,
        hk0,
        ↓reduceIte, reduceCtorEq, add_zero]
      exact hp00
    · by_cases hk1 : k.val = 1
      · refine ⟨.sink0, ?_, .inl (by simp [M, topologicalMDP, topologicalRawMDP])⟩
        simp only [M, topologicalMDP, AbsorbingMDP.withReachabilityReward_prob, topologicalRawMDP,
          basicRawMDP, hk1, Nat.one_ne_zero, ↓reduceIte, ↓reduceDIte, reduceCtorEq, add_zero]
        exact hp0 _
      · refine ⟨.randV ⟨k.val - 1, by omega⟩, ?_, .inr ?_⟩
        · simp only [M, topologicalMDP, AbsorbingMDP.withReachabilityReward_prob, topologicalRawMDP,
            basicRawMDP, hk0, hk1, ↓reduceIte, ↓reduceDIte]
          have hne : (BasicState.randV ⟨k.val - 1, by omega⟩ : BasicState n) ≠
              basicChild0 ⟨k.val - 2, by omega⟩ := by
            unfold basicChild0; split_ifs with h2
            · intro h; have := Fin.ext_iff.mp (BasicState.randV.inj h); dsimp at this; omega
            · intro h; cases h
          rw [ite_eq_right hne, add_zero]
          exact hp0 _
        · simp only [basicRank]; split_ifs <;> omega

/-- Value difference on `topologicalMDP`. -/
@[expose] noncomputable def topoDiff {n : ℕ} (hn : 1 ≤ n) {p0 : ℝ} {p : Fin n → ℝ}
    (hp00 : 0 ≤ p0) (hp01 : p0 ≤ 1) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (c : ℝ) (π : AbsorbingMDP.Policy (BasicState n) (BasicAction n)) (k : Fin n) : ℝ :=
  (topologicalMDP n hn p0 p hp00 hp01 hp0 hp1 c).val π (basicChild0 k) -
    (topologicalMDP n hn p0 p hp00 hp01 hp0 hp1 c).val π (.randV k.succ)

@[simp] theorem topologicalMDP_sinks (n : ℕ) (hn : 1 ≤ n) (p0 : ℝ) (p : Fin n → ℝ)
    (hp00 : 0 ≤ p0) (hp01 : p0 ≤ 1) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (c : ℝ) :
    (topologicalMDP n hn p0 p hp00 hp01 hp0 hp1 c).sinks = {.sink0, .sink1} := rfl

theorem topoDiff_eq {n : ℕ} (hn : 1 ≤ n) {p0 : ℝ} {p : Fin n → ℝ}
    (hp00 : 0 ≤ p0) (hp01 : p0 ≤ 1) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (c : ℝ) (π : AbsorbingMDP.Policy (BasicState n) (BasicAction n)) (k : Fin n) :
    topoDiff hn hp00 hp01 hp0 hp1 c π k =
      (topologicalMDP n hn p0 p hp00 hp01 hp0 hp1 c).val π (basicChild0 k) -
        (topologicalMDP n hn p0 p hp00 hp01 hp0 hp1 c).val π (.randV k.succ) := rfl

theorem topologicalMDP_appeal_minV_false (n : ℕ) (hn : 1 ≤ n) (p0 : ℝ) (p : Fin n → ℝ)
    (hp00 : 0 ≤ p0) (hp01 : p0 ≤ 1) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (c : ℝ)
    (π : AbsorbingMDP.Policy (BasicState n) (BasicAction n)) (k : Fin n) :
    (topologicalMDP n hn p0 p hp00 hp01 hp0 hp1 c).appeal π (.minV k) false =
      (topologicalMDP n hn p0 p hp00 hp01 hp0 hp1 c).val π (basicChild0 k) := by
  rw [AbsorbingMDP.appeal_eq]
  simp [topologicalMDP, topologicalRawMDP, basicRawMDP, basicChild0_ne_sink1]

theorem topologicalMDP_appeal_minV_true (n : ℕ) (hn : 1 ≤ n) (p0 : ℝ) (p : Fin n → ℝ)
    (hp00 : 0 ≤ p0) (hp01 : p0 ≤ 1) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (c : ℝ)
    (π : AbsorbingMDP.Policy (BasicState n) (BasicAction n)) (k : Fin n) :
    (topologicalMDP n hn p0 p hp00 hp01 hp0 hp1 c).appeal π (.minV k) true =
      (topologicalMDP n hn p0 p hp00 hp01 hp0 hp1 c).val π (.randV k.succ) := by
  rw [AbsorbingMDP.appeal_eq]
  simp [topologicalMDP, topologicalRawMDP, basicRawMDP]

/-- Base negativity, recurrence, and switchability characterization on `topologicalMDP`. -/
theorem topologicalMDP_diff_and_switchable {n : ℕ} (hn : 1 ≤ n) {p0 : ℝ} {p : Fin n → ℝ}
    (hp00 : 0 < p0) (hp01 : p0 < 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (hsum : 1 - p ⟨0, hn⟩ < p0) {c : ℝ} (hc : 0 < c) :
    let M := topologicalMDP n hn p0 p hp00.le hp01.le (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) c
    (∀ π, topoDiff hn hp00.le hp01.le (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) c π ⟨0, hn⟩ < 0) ∧
    (∀ π (k : ℕ) (hk : k + 1 < n),
      topoDiff hn hp00.le hp01.le (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c π ⟨k + 1, hk⟩ =
        (p ⟨k + 1, hk⟩ - if π (.minV ⟨k, by omega⟩) then 1 else 0) *
          topoDiff hn hp00.le hp01.le (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c π
            ⟨k, by omega⟩) ∧
    (∀ π, (∀ s : BasicState n, (∀ k, s ≠ .minV k) → ¬M.Switchable π s) ∧
      (∀ k : Fin n, M.Switchable π (.minV k) ↔
        (π (.minV k) = false ∧ topoDiff hn hp00.le hp01.le (fun j ↦ (hp0 j).le)
          (fun j ↦ (hp1 j).le) c π k < 0) ∨
        (π (.minV k) = true ∧ 0 < topoDiff hn hp00.le hp01.le (fun j ↦ (hp0 j).le)
          (fun j ↦ (hp1 j).le) c π k))) := by
  set M := topologicalMDP n hn p0 p hp00.le hp01.le (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) c
  have hval_nonpos : ∀ π (s : BasicState n), M.val π s ≤ 0 := by
    intro π s
    have hπ : M.IsProper π := topologicalMDP_isProper n hn p0 p hp00 hp01 hp0 hp1 c π
    refine hπ.ge_val_of_bellman_ge (v := 0) (fun u ↦ ?_) s
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    dsimp only [M, topologicalMDP]
    rw [AbsorbingMDP.withReachabilityReward_reward]
    split_ifs
    · exact le_rfl
    · have hpn := (topologicalRawMDP n hn p0 p hp00.le hp01.le (fun k ↦ (hp0 k).le)
        (fun k ↦ (hp1 k).le)).prob_nonneg u (π u) .sink1
      nlinarith
  have hdiff0_neg : ∀ π, topoDiff hn hp00.le hp01.le (fun k ↦ (hp0 k).le)
      (fun k ↦ (hp1 k).le) c π ⟨0, hn⟩ < 0 := by
    intro π
    have hπ : M.IsProper π := topologicalMDP_isProper n hn p0 p hp00 hp01 hp0 hp1 c π
    have hv0 : M.val π .sink0 = 0 := hπ.val_sink (by simp [M, topologicalMDP, topologicalRawMDP])
    have hv1 : M.val π .sink1 = 0 := hπ.val_sink (by simp [M, topologicalMDP, topologicalRawMDP])
    have hvr0 : M.val π (.randV 0) = -p0 * c + (1 - p0) * M.val π (.minV ⟨n - 1, by omega⟩) := by
      have hpi : π (.randV 0) = () := rfl
      have hr : M.reward (.randV 0) () = p0 * (-c) := by
        simp [M, topologicalMDP, topologicalRawMDP]
      have hp : ∀ s', M.prob (.randV 0) () s' =
          (if s' = .sink1 then p0 else 0) +
            (if s' = .minV ⟨n - 1, by omega⟩ then 1 - p0 else 0) := fun s' ↦ by
        simp [M, topologicalMDP, topologicalRawMDP]
      rw [hπ.val_eq_bellman, hpi, hr]
      simp only [hp, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hv1, mul_zero, zero_add]
      ring
    have hvr1 : M.val π (.randV ⟨1, by omega⟩) = -(1 - p ⟨0, hn⟩) * c := by
      have hpi : π (.randV ⟨1, by omega⟩) = () := rfl
      have hr : M.reward (.randV ⟨1, by omega⟩) () = (1 - p ⟨0, hn⟩) * (-c) := by
        simp [M, topologicalMDP, topologicalRawMDP, basicRawMDP]
      have hp : ∀ s', M.prob (.randV ⟨1, by omega⟩) () s' =
          (if s' = .sink0 then p ⟨0, hn⟩ else 0) +
            (if s' = .sink1 then 1 - p ⟨0, hn⟩ else 0) := fun s' ↦ by
        simp [M, topologicalMDP, topologicalRawMDP, basicRawMDP]
      rw [hπ.val_eq_bellman, hpi, hr]
      simp only [hp, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hv0, hv1, mul_zero, add_zero]
      ring
    change M.val π (basicChild0 ⟨0, hn⟩) - M.val π (.randV (⟨0, hn⟩ : Fin n).succ) < 0
    have hc0 : basicChild0 ⟨0, hn⟩ = .randV 0 := by simp [basicChild0]
    have hs0 : (⟨0, hn⟩ : Fin n).succ = ⟨1, by omega⟩ := by ext; simp
    rw [hc0, hs0, hvr0, hvr1]
    have hvn := hval_nonpos π (.minV ⟨n - 1, by omega⟩)
    nlinarith
  have hdiff_step : ∀ π (k : ℕ) (hk : k + 1 < n),
      topoDiff hn hp00.le hp01.le (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c π ⟨k + 1, hk⟩ =
        (p ⟨k + 1, hk⟩ - if π (.minV ⟨k, by omega⟩) then 1 else 0) *
          topoDiff hn hp00.le hp01.le (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c π
            ⟨k, by omega⟩ := by
    intro π k hk
    have hπ : M.IsProper π := topologicalMDP_isProper n hn p0 p hp00 hp01 hp0 hp1 c π
    have hvr : M.val π (.randV ⟨k + 2, by omega⟩) =
        p ⟨k + 1, hk⟩ * M.val π (.randV ⟨k + 1, by omega⟩) +
          (1 - p ⟨k + 1, hk⟩) * M.val π (basicChild0 ⟨k, by omega⟩) := by
      have hpi : π (.randV ⟨k + 2, by omega⟩) = () := rfl
      have hne1 : (k + 2 : ℕ) ≠ 1 := by omega
      have hns1 : (BasicState.sink1 : BasicState n) ≠ .randV ⟨k + 1, by omega⟩ := by simp
      have hns2 : (BasicState.sink1 : BasicState n) ≠ basicChild0 ⟨k, by omega⟩ :=
        basicChild0_ne_sink1 _
      have hr : M.reward (.randV ⟨k + 2, by omega⟩) () = 0 := by
        simp [M, topologicalMDP, topologicalRawMDP, basicRawMDP, hne1, hns1, hns2]
      have hp : ∀ s', M.prob (.randV ⟨k + 2, by omega⟩) () s' =
          (if s' = .randV ⟨k + 1, by omega⟩ then p ⟨k + 1, hk⟩ else 0) +
            (if s' = basicChild0 ⟨k, by omega⟩ then 1 - p ⟨k + 1, hk⟩ else 0) := fun s' ↦ by
        simp [M, topologicalMDP, topologicalRawMDP, basicRawMDP, hne1]
      rw [hπ.val_eq_bellman, hpi, hr, zero_add]
      simp only [hp, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hvm : M.val π (.minV ⟨k, by omega⟩) =
        (if π (.minV ⟨k, by omega⟩) then 1 else 0) * M.val π (.randV ⟨k + 1, by omega⟩) +
          (1 - if π (.minV ⟨k, by omega⟩) then 1 else 0) * M.val π (basicChild0 ⟨k, by omega⟩) := by
      have hns1 : (BasicState.sink1 : BasicState n) ≠ basicChild0 ⟨k, by omega⟩ :=
        basicChild0_ne_sink1 _
      cases hpi : π (.minV ⟨k, by omega⟩)
      · have hr : M.reward (.minV ⟨k, by omega⟩) false = 0 := by
          simp [M, topologicalMDP, topologicalRawMDP, basicRawMDP, hns1]
        have hp : ∀ s', M.prob (.minV ⟨k, by omega⟩) false s' =
            if s' = basicChild0 ⟨k, by omega⟩ then 1 else 0 := fun s' ↦ by
          simp [M, topologicalMDP, topologicalRawMDP, basicRawMDP]
        rw [hπ.val_eq_bellman, hpi, hr, zero_add]
        simp [hp]
      · have hr : M.reward (.minV ⟨k, by omega⟩) true = 0 := by
          simp [M, topologicalMDP, topologicalRawMDP, basicRawMDP]
        have hp : ∀ s', M.prob (.minV ⟨k, by omega⟩) true s' =
            if s' = .randV (⟨k, by omega⟩ : Fin n).succ then 1 else 0 := fun s' ↦ by
          simp [M, topologicalMDP, topologicalRawMDP, basicRawMDP]
        have hs0 : (⟨k, by omega⟩ : Fin n).succ = ⟨k + 1, by omega⟩ := by ext; simp
        rw [hπ.val_eq_bellman, hpi, hr, zero_add]
        simp [hp, hs0]
    have hc1 : basicChild0 ⟨k + 1, hk⟩ = .minV ⟨k, by omega⟩ := by simp [basicChild0]
    have hs1 : (⟨k + 1, hk⟩ : Fin n).succ = ⟨k + 2, by omega⟩ := by ext; simp
    have hs0 : (⟨k, by omega⟩ : Fin n).succ = ⟨k + 1, by omega⟩ := by ext; simp
    change M.val π (basicChild0 ⟨k + 1, hk⟩) - M.val π (.randV (⟨k + 1, hk⟩ : Fin n).succ) =
      (p ⟨k + 1, hk⟩ - if π (.minV ⟨k, by omega⟩) then 1 else 0) *
        (M.val π (basicChild0 ⟨k, by omega⟩) - M.val π (.randV (⟨k, by omega⟩ : Fin n).succ))
    rw [hc1, hs1, hs0, hvr, hvm]; ring
  refine ⟨hdiff0_neg, hdiff_step, fun π ↦ ?_⟩
  have hπ := topologicalMDP_isProper n hn p0 p hp00 hp01 hp0 hp1 c π
  constructor
  · intro s hs; rw [AbsorbingMDP.switchable_iff]; rintro ⟨hns, a, ha⟩
    cases s with
    | minV k => exact hs k rfl
    | sink0 => exact hns (by simp [M, topologicalMDP, topologicalRawMDP])
    | sink1 => exact hns (by simp [M, topologicalMDP, topologicalRawMDP])
    | randV k =>
      have hpi : π (.randV k) = a := rfl
      rw [← hpi, hπ.appeal_self] at ha; exact lt_irrefl _ ha
  · intro k
    have hns : BasicState.minV k ∉ M.sinks := by simp [M, topologicalMDP, topologicalRawMDP]
    have happ_f : M.appeal π (.minV k) false = M.val π (basicChild0 k) :=
      topologicalMDP_appeal_minV_false n hn p0 p _ _ _ _ c π k
    have happ_t : M.appeal π (.minV k) true = M.val π (.randV k.succ) :=
      topologicalMDP_appeal_minV_true n hn p0 p _ _ _ _ c π k
    rw [AbsorbingMDP.switchable_iff]; constructor
    · rintro ⟨_, a, ha⟩
      cases hpi : π (.minV k) with
      | false =>
        cases a with
        | false => rw [← hpi, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
        | true =>
          rw [← hπ.appeal_self, hpi, happ_f, happ_t] at ha
          exact .inl ⟨rfl, by unfold topoDiff; linarith⟩
      | true =>
        cases a with
        | true => rw [← hpi, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
        | false =>
          rw [← hπ.appeal_self, hpi, happ_f, happ_t] at ha
          exact .inr ⟨rfl, by unfold topoDiff; linarith⟩
    · rintro (⟨hpi, hneg⟩ | ⟨hpi, hpos⟩)
      · refine ⟨hns, true, ?_⟩
        rw [← hπ.appeal_self, hpi, happ_f, happ_t]; unfold topoDiff at hneg; linarith
      · refine ⟨hns, false, ?_⟩
        rw [← hπ.appeal_self, hpi, happ_t, happ_f]; unfold topoDiff at hpos; linarith

/-- **Theorem 5 (`thm:topological`, `melekopoglou.tex:128-138`)**:
on the topological graph with `p₀, p₁, …, p_n ∈ (0, 1)`, `p₀ > 1 - p₁`, and `c > 0`, Topological PI
(with constant topological order on the single non-sink SCC) makes the exact same `2^n - 1`
switches (`2^n` iterations) as Simple PI starting from `00…0`. -/
theorem theorem_topological {n : ℕ} (hn : 1 ≤ n) {p0 : ℝ} {p : Fin n → ℝ}
    (hp00 : 0 < p0) (hp01 : p0 < 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (hsum : 1 - p ⟨0, hn⟩ < p0) {c : ℝ} (hc : 0 < c)
    (ord : BasicState n → ℕ)
    (hord : ∀ s t : BasicState n, s ∉ ({.sink0, .sink1} : Finset (BasicState n)) →
      t ∉ ({.sink0, .sink1} : Finset (BasicState n)) → ord s = ord t)
    (πs : ℕ → AbsorbingMDP.Policy (BasicState n) (BasicAction n))
    (hrun : AbsorbingMDP.IsRun
      ((topologicalMDP n hn p0 p hp00.le hp01.le (fun k ↦ (hp0 k).le)
        (fun k ↦ (hp1 k).le) c).IsTopologicalStep ord)
      (basicAllZeroPolicy n) (2 ^ n - 1) πs) :
    (∀ t < 2 ^ n - 1, ∃ s,
      (topologicalMDP n hn p0 p hp00.le hp01.le (fun k ↦ (hp0 k).le)
        (fun k ↦ (hp1 k).le) c).Switchable (πs t) s) ∧
    (∀ k : Fin n, πs (2 ^ n - 1) (.minV k) = (k.val == 0)) ∧
    (topologicalMDP n hn p0 p hp00.le hp01.le (fun k ↦ (hp0 k).le)
      (fun k ↦ (hp1 k).le) c).IsLocallyOptimal (πs (2 ^ n - 1)) := by
  set M := topologicalMDP n hn p0 p hp00.le hp01.le (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) c
  have htopo_eq_simple : ∀ π π', M.IsTopologicalStep ord π π' → M.IsSimpleStep π π' := by
    intro π π' ht
    rw [AbsorbingMDP.isTopologicalStep_iff] at ht
    rw [AbsorbingMDP.isSimpleStep_iff]
    obtain ⟨s, hsw, _, htie, himp, hfix⟩ := ht
    refine ⟨s, hsw, fun t ht ↦ htie t ht ?_, himp, hfix⟩
    exact hord t s ((AbsorbingMDP.switchable_iff M π t).mp ht).1
      ((AbsorbingMDP.switchable_iff M π s).mp hsw).1
  obtain ⟨hdiff0_neg, hdiff_step, hsw_iff⟩ :=
    topologicalMDP_diff_and_switchable hn hp00 hp01 hp0 hp1 hsum hc
  rw [AbsorbingMDP.isRun_iff] at hrun
  let proj : AbsorbingMDP.Policy (BasicState n) (BasicAction n) → Fin n → Bool :=
    fun π k ↦ π (.minV k)
  let lift : (Fin n → Bool) → AbsorbingMDP.Policy (BasicState n) (BasicAction n) := basicLiftPolicy
  have hlift_proj : ∀ π, lift (proj π) = π := fun π ↦ by funext s; cases s <;> rfl
  let d : (Fin n → Bool) → Fin n → ℝ :=
    fun b k ↦ topoDiff hn hp00.le hp01.le (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c (lift b) k
  have hprod_eq : ∀ π (k : Fin n),
      topoDiff hn hp00.le hp01.le (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c π k =
        topoDiff hn hp00.le hp01.le (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c π ⟨0, hn⟩ *
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i ≤ k),
            (p i - if π (.minV ⟨i.val - 1, by omega⟩) then 1 else 0) := by
    intro π k
    suffices hgen : ∀ (m : ℕ) (hm : m < n),
        topoDiff hn hp00.le hp01.le (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c π ⟨m, hm⟩ =
          topoDiff hn hp00.le hp01.le (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c π ⟨0, hn⟩ *
            ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i ≤ ⟨m, hm⟩),
              (p i - if π (.minV ⟨i.val - 1, by omega⟩) then 1 else 0) from hgen k.val k.isLt
    intro m; induction m with
    | zero =>
      intro _
      have hempty : Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i ≤ ⟨0, hn⟩) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; intro hpos hle; have := Fin.le_def.mp hle; dsimp at this; omega
      rw [hempty, Finset.prod_empty, mul_one]
    | succ m ih =>
      intro hm
      rw [hdiff_step π m hm, ih (by omega)]
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i ≤ ⟨m + 1, hm⟩) =
          insert ⟨m + 1, hm⟩
            (Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i ≤ ⟨m, by omega⟩)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff]; omega
      rw [hfilt, Finset.prod_insert (by simp [Fin.le_def])]
      have hm_eq : (⟨(⟨m + 1, hm⟩ : Fin n).val - 1, by omega⟩ : Fin n) = ⟨m, by omega⟩ :=
        Fin.ext (by simp)
      rw [hm_eq]; ring
  have hmc := mc_lemma_switch2 (fun i _ ↦ hp0 i) (fun i _ ↦ hp1 i) d (fun b _ ↦ hdiff0_neg (lift b))
    (fun b m hm ↦ hdiff_step (lift b) m hm)
    (fun b b' ↦ M.IsSimpleStep (lift b) (lift b'))
    (fun b b' hs ↦ by
      rw [AbsorbingMDP.isSimpleStep_iff] at hs
      obtain ⟨s, hsw, hmax, himp, hfix⟩ := hs
      obtain ⟨hnon, hmin⟩ := hsw_iff (lift b)
      have hs_min : ∃ k : Fin n, s = .minV k := by
        by_contra hno; push Not at hno; exact hnon s hno hsw
      obtain ⟨k, rfl⟩ := hs_min
      refine ⟨k, (hmin k).mp hsw, fun j hj hswj ↦ ?_, ?_, fun j hjk ↦ ?_⟩
      · have hle := hmax (.minV j) ((hmin j).mpr hswj)
        have : j.val ≤ k.val := by
          change basicOrd (BasicState.minV j) ≤ basicOrd (BasicState.minV k) at hle
          simp only [basicOrd] at hle; omega
        have : k.val < j.val := hj; omega
      · cases hbk : b k with
        | false =>
          cases hbk' : b' k with
          | true => rfl
          | false =>
            have h1 : lift b' (.minV k) = lift b (.minV k) := by
              simp [lift, hbk, hbk']
            have hp' := topologicalMDP_isProper n hn p0 p hp00 hp01 hp0 hp1 c (lift b)
            rw [h1, hp'.appeal_self] at himp
            exact absurd himp (lt_irrefl _)
        | true =>
          cases hbk' : b' k with
          | false => rfl
          | true =>
            have h1 : lift b' (.minV k) = lift b (.minV k) := by
              simp [lift, hbk, hbk']
            have hp' := topologicalMDP_isProper n hn p0 p hp00 hp01 hp0 hp1 c (lift b)
            rw [h1, hp'.appeal_self] at himp
            exact absurd himp (lt_irrefl _)
      · exact hfix (.minV j) (fun h ↦ hjk (BasicState.minV.inj h)))
    n ⟨0, hn⟩ (by simp) (fun t ↦ proj (πs t))
    (fun t ht ↦ by simpa [hlift_proj] using htopo_eq_simple _ _ (hrun.2 t ht))
    (fun j _ ↦ by rw [hrun.1]; rfl)
    (fun j _ ↦ by
      left; refine ⟨by rw [hrun.1]; rfl, ?_⟩
      change topoDiff hn hp00.le hp01.le _ _ c (lift (proj (πs 0))) j < 0
      rw [hlift_proj, hprod_eq (πs 0) j]
      refine mul_neg_of_neg_of_pos (hdiff0_neg _) (Finset.prod_pos fun i _ ↦ ?_)
      rw [hrun.1]; simp only [basicAllZeroPolicy, Bool.false_eq_true, ↓reduceIte, sub_zero]
      exact hp0 i)
  obtain ⟨hsw_all, _, hflip0, hsuf0⟩ := hmc
  have hbits_end : ∀ k : Fin n, πs (2 ^ n - 1) (.minV k) = (k.val == 0) := fun k ↦ by
    by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, hn⟩ from Fin.ext hk0]
      change proj (πs (2 ^ n - 1)) ⟨0, hn⟩ = true; rw [hflip0, hrun.1]; rfl
    · have := hsuf0 k (by change 0 < k.val; omega)
      dsimp only [proj] at this; rw [this]; simp [hk0]
  refine ⟨fun t ht ↦ ?_, hbits_end, ?_⟩
  · obtain ⟨j, _, hswj⟩ := hsw_all t ht
    refine ⟨.minV j, ((hsw_iff (πs t)).2 j).mpr ?_⟩
    simpa [proj, d, hlift_proj] using hswj
  · rw [AbsorbingMDP.isLocallyOptimal_iff]
    obtain ⟨hnon, hmin⟩ := hsw_iff (πs (2 ^ n - 1))
    intro s; cases s with
    | minV k =>
      rw [hmin k]
      by_cases hk0 : k.val = 0
      · rw [show k = ⟨0, hn⟩ from Fin.ext hk0, hbits_end ⟨0, hn⟩]
        simpa using (hdiff0_neg _).le
      · rw [hbits_end k]; simp only [beq_eq_false_iff_ne.mpr hk0, Bool.false_eq_true, false_and,
          or_false, true_and, not_lt, hprod_eq _ k]
        have hprod_neg : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i ≤ k),
            (p i - if πs (2 ^ n - 1) (.minV ⟨i.val - 1, by omega⟩) then 1 else 0) < 0 := by
          have hk1 : (⟨1, by omega⟩ : Fin n) ∈
              Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i ≤ k) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
          rw [← Finset.mul_prod_erase _ _ hk1]
          have h1 : p ⟨1, by omega⟩ - (if πs (2 ^ n - 1) (.minV ⟨0, hn⟩) then 1 else 0) < 0 := by
            rw [hbits_end ⟨0, hn⟩]; simpa using hp1 ⟨1, by omega⟩
          have hrest : 0 < ∏ i ∈ (Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i ≤ k)).erase
              ⟨1, by omega⟩,
              (p i - if πs (2 ^ n - 1) (.minV ⟨i.val - 1, by omega⟩) then 1 else 0) := by
            apply Finset.prod_pos; intro i hi
            have hne1 := (Finset.mem_erase.mp hi).1
            have hpos_i : 0 < i.val := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2.1
            have hgt0 : (i.val - 1 : ℕ) ≠ 0 := by intro hz; apply hne1; ext; dsimp; omega
            rw [hbits_end ⟨i.val - 1, by omega⟩]; simp only [beq_eq_false_iff_ne.mpr hgt0,
              Bool.false_eq_true, ↓reduceIte, sub_zero]; exact hp0 i
          exact mul_neg_of_neg_of_pos h1 hrest
        exact (mul_pos_of_neg_of_neg (hdiff0_neg _) hprod_neg).le
    | _ => exact hnon _ (by intro k; simp)

end Papers.arxiv_2212_00083
